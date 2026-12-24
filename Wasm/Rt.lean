import Wasm.Mem
/-!
# The Lean runtime, written in Lean

Compiled Lean code expects a runtime that allocates objects, counts references, applies closures and handles arrays and strings. The official one is C++. This one is Lean code over raw memory, and it is compiled by the same backend that uses it. Objects are plain addresses (`UInt32`) here, so the compiler adds no reference counting to these functions.

Every object starts with an 8 byte header:

* bytes 0 to 3 hold the reference count, where 0 means persistent
* byte 4 holds the tag and byte 5 holds the number of object fields
* bytes 6 and 7 hold the size class that `free` needs

A function named `Rt.lean_xyz` implements the C symbol `lean_xyz`. Natural numbers are limited to 31 bits, and arithmetic that would need more traps.
-/
namespace Rt
open Mem

/-- Shifts with a fixed result type, so that literals next to them are read as `UInt32`. -/
@[inline] def shr (a b : UInt32) : UInt32 := a >>> b
@[inline] def shl (a b : UInt32) : UInt32 := a <<< b

def tClosure : UInt32 := 245
def tArray : UInt32 := 246
def tSArray : UInt32 := 248
def tString : UInt32 := 249

def pHeap : UInt32 := 64
def pLive : UInt32 := 68

partial def ensure (top : UInt32) : BaseIO Unit := do
  let have_ := (← Mem.size) <<< 16
  if top > have_ then
    let need := ((top - have_) >>> 16) + 1
    let r ← Mem.grow (if need < 256 then 256 else need)
    if r == 0xFFFFFFFF then Mem.trap

def bump (sz : UInt32) : BaseIO UInt32 := do
  let h ← load32 pHeap
  ensure (h + sz)
  store32 pHeap (h + sz)
  return h

partial def log2up (sz k : UInt32) : UInt32 :=
  if ((1 : UInt32) <<< k) ≥ sz then k else log2up sz (k + 1)

def allocLarge (size : UInt32) : BaseIO UInt32 := do
  let k := log2up size 12
  let slot := 3584 + k * 4
  let h ← load32 slot
  let p ← if h != 0 then do store32 slot (← load32 h); pure h else bump ((1 : UInt32) <<< k)
  store32 p 1
  store16 (p + 6) (0x8000 ||| k)
  return p

@[inline] def alloc (size : UInt32) : BaseIO UInt32 := do
  let sz := (size + 7) &&& 0xFFFFFFF8
  if sz ≤ 4096 then
    let slot := 1024 + (shr sz 1)
    let h ← load32 slot
    if h != 0 then
      store32 slot (← load32 h)
      store32 h 1
      store16 (h + 6) (shr sz 3)
      return h
    else
      let h ← bump sz
      store32 h 1
      store16 (h + 6) (shr sz 3)
      return h
  else allocLarge size

@[inline] def free (p : UInt32) : BaseIO Unit := do
  let c ← load16 (p + 6)
  let slot := if c &&& 0x8000 != 0 then 3584 + (c &&& 0x7FFF) * 4 else 1024 + c * 4
  store32 p (← load32 slot)
  store32 slot p

def allocCtor (tag num bytes : UInt32) : BaseIO UInt32 := do
  let p ← alloc bytes
  store16 (p + 4) (tag ||| (num <<< 8))
  return p

@[inline] def inc (p : UInt32) : BaseIO Unit := do
  if p &&& 1 == 0 then
    let r ← load32 p
    if r != 0 then store32 p (r + 1)

mutual
partial def dec (p : UInt32) : BaseIO Unit := do
  if p &&& 1 == 0 then
    let r ← load32 p
    if r == 1 then del p
    else if r != 0 then store32 p (r - 1)

partial def decRange (p e : UInt32) : BaseIO Unit := do
  if p < e then
    dec (← load32 p)
    decRange (p + 4) e

partial def del (p : UInt32) : BaseIO Unit := do
  let t ← load8 (p + 4)
  if t < 245 then
    let n ← load8 (p + 5)
    if n != 0 then decRange (p + 8) (p + 8 + n * 4)
  else if t == 246 then
    let n ← load32 (p + 8)
    decRange (p + 16) (p + 16 + n * 4)
  else if t == 245 then
    let n ← load16 (p + 14)
    decRange (p + 16) (p + 16 + n * 4)
  free p
end

mutual
partial def persistRange (p e : UInt32) : BaseIO Unit := do
  if p < e then
    persist (← load32 p)
    persistRange (p + 4) e

/-- Mark a global constant and all it points to as persistent. -/
partial def persist (p : UInt32) : BaseIO Unit := do
  if p &&& 1 == 0 then
    if (← load32 p) != 0 then
      store32 p 0
      let t ← load8 (p + 4)
      if t < 245 then
        persistRange (p + 8) (p + 8 + (← load8 (p + 5)) * 4)
      else if t == 246 then
        persistRange (p + 16) (p + 16 + (← load32 (p + 8)) * 4)
      else if t == 245 then
        persistRange (p + 16) (p + 16 + (← load16 (p + 14)) * 4)
end

partial def incRange (p e : UInt32) : BaseIO Unit := do
  if p < e then
    inc (← load32 p)
    incRange (p + 4) e

def allocClosure (fn arity fixed : UInt32) : BaseIO UInt32 := do
  let p ← alloc (16 + fixed * 4)
  store16 (p + 4) tClosure
  store32 (p + 8) fn
  store16 (p + 12) arity
  store16 (p + 14) fixed
  return p

/-- Apply closure `f` to `n` arguments stored at `args`. -/
partial def applyM (f n args : UInt32) : BaseIO UInt32 := do
  let arity ← load16 (f + 12)
  let fixed ← load16 (f + 14)
  let fn ← load32 (f + 8)
  if fixed + n < arity then
    let g ← allocClosure fn arity (fixed + n)
    copy (g + 16) (f + 16) (fixed * 4)
    copy (g + 16 + fixed * 4) args (n * 4)
    incRange (f + 16) (f + 16 + fixed * 4)
    dec f
    return g
  else
    let used := arity - fixed
    let sp ← getSP
    copy sp (f + 16) (fixed * 4)
    copy (sp + fixed * 4) args (used * 4)
    setSP (sp + arity * 4)
    incRange sp (sp + fixed * 4)
    dec f
    let r ← callTramp fn sp
    setSP sp
    if used == n then return r
    else applyM r (n - used) (args + used * 4)

/-! ## Natural numbers -/

def lean_nat_add (a b : UInt32) : BaseIO UInt32 := do
  let r := a + b - 1
  if r < a then Mem.trap
  return r

def lean_nat_sub (a b : UInt32) : UInt32 := if a < b then 1 else a - b + 1

def lean_nat_mul (a b : UInt32) : BaseIO UInt32 := do
  let r := (a >>> 1).toUInt64 * (b >>> 1).toUInt64
  if r ≥ 0x80000000 then Mem.trap
  return (r.toUInt32 <<< 1) ||| 1

def lean_nat_div (a b : UInt32) : UInt32 := if b == 1 then 1 else ((divu (shr a 1) (shr b 1)) <<< 1) ||| 1
def lean_nat_mod (a b : UInt32) : UInt32 := if b == 1 then a else ((remu (shr a 1) (shr b 1)) <<< 1) ||| 1

def lean_uint32_to_nat (a : UInt32) : BaseIO UInt32 := do
  if a ≥ 0x80000000 then Mem.trap
  return (a <<< 1) ||| 1

def lean_nat_shiftl (a b : UInt32) : BaseIO UInt32 := do
  let r := (a >>> 1).toUInt64 <<< (b >>> 1).toUInt64
  if r ≥ 0x80000000 then Mem.trap
  return (r.toUInt32 <<< 1) ||| 1

partial def powGo (b e acc : UInt64) : UInt64 :=
  if e == 0 then acc else powGo b (e - 1) (acc * b)

def lean_nat_pow (a b : UInt32) : BaseIO UInt32 := do
  let r := powGo (a >>> 1).toUInt64 (b >>> 1).toUInt64 1
  if r ≥ 0x80000000 then Mem.trap
  return (r.toUInt32 <<< 1) ||| 1

def lean_uint32_div (a b : UInt32) : UInt32 := if b == 0 then 0 else divu a b
def lean_uint32_mod (a b : UInt32) : UInt32 := if b == 0 then a else remu a b
def lean_usize_div (a b : UInt32) : UInt32 := if b == 0 then 0 else divu a b
def lean_usize_mod (a b : UInt32) : UInt32 := if b == 0 then a else remu a b

partial def log2Go (n acc : UInt32) : UInt32 := if n < 2 then acc else log2Go (shr n 1) (acc + 1)
def lean_nat_log2 (n : UInt32) : UInt32 := (log2Go (shr n 1) 0 <<< 1) ||| 1

partial def pow10 (e : UInt32) (acc : Float) : Float := if e == 0 then acc else pow10 (e - 1) (acc * 10)
def ofScientific (m : UInt32) (neg : Bool) (e : UInt32) : Float :=
  let x := (shr m 1).toFloat
  if e == 1 then x else if neg then x / pow10 (shr e 1) 1 else x * pow10 (shr e 1) 1

def lean_usize_to_nat (a : UInt32) : BaseIO UInt32 := lean_uint32_to_nat a
/-- Constructor number of a value, which may be a boxed constant. -/
def lean_obj_tag_nat (p : UInt32) : BaseIO UInt32 := do
  if p &&& 1 == 1 then return p else return ((← load8 (p + 4)) <<< 1) ||| 1

/-! ## Boxed scalars -/

def boxU32 (v : UInt32) : BaseIO UInt32 := do
  if v < 0x80000000 then return (v <<< 1) ||| 1
  let p ← allocCtor 0 0 12
  store32 (p + 8) v
  return p

def unboxU32 (p : UInt32) : BaseIO UInt32 := do
  if p &&& 1 == 1 then return p >>> 1 else load32 (p + 8)

def boxF64 (v : Float) : BaseIO UInt32 := do
  let p ← allocCtor 0 0 16
  storeF64 (p + 8) v
  return p

/-! ## Arrays of objects -/

def mkArr (tag cap bytes : UInt32) : BaseIO UInt32 := do
  let p ← alloc (16 + bytes)
  store16 (p + 4) tag
  store32 (p + 8) 0
  store32 (p + 12) cap
  return p

def lean_mk_empty_array_with_capacity (c : UInt32) : BaseIO UInt32 := mkArr tArray (shr c 1) ((shr c 1) * 4)

/-- A copy of `a` with room for `cap` elements. Consumes `a`. -/
def arrCopy (a cap : UInt32) : BaseIO UInt32 := do
  let n ← load32 (a + 8)
  let b ← mkArr tArray cap (cap * 4)
  store32 (b + 8) n
  copy (b + 16) (a + 16) (n * 4)
  if (← load32 a) == 1 then
    free a
  else
    incRange (b + 16) (b + 16 + n * 4)
    dec a
  return b

@[inline] def ensureExcl (a : UInt32) : BaseIO UInt32 := do
  if (← load32 a) == 1 then return a else arrCopy a (← load32 (a + 12))

def lean_array_push (a v : UInt32) : BaseIO UInt32 := do
  let n ← load32 (a + 8)
  let c ← load32 (a + 12)
  let a ← if n < c then ensureExcl a else arrCopy a (c * 2 + 4)
  store32 (a + 16 + n * 4) v
  store32 (a + 8) (n + 1)
  return a

def lean_array_get_size (a : UInt32) : BaseIO UInt32 := return ((← load32 (a + 8)) <<< 1) ||| 1
def lean_array_size (a : UInt32) : BaseIO UInt32 := load32 (a + 8)

def lean_array_uget_borrowed (a i : UInt32) : BaseIO UInt32 := load32 (a + 16 + i * 4)
def lean_array_uget (a i : UInt32) : BaseIO UInt32 := do
  let v ← load32 (a + 16 + i * 4)
  inc v
  return v
def lean_array_fget_borrowed (a i : UInt32) : BaseIO UInt32 := lean_array_uget_borrowed a (shr i 1)
def lean_array_fget (a i : UInt32) : BaseIO UInt32 := lean_array_uget a (shr i 1)

def lean_array_get_borrowed (d a i : UInt32) : BaseIO UInt32 := do
  if (shr i 1) < (← load32 (a + 8)) then lean_array_uget_borrowed a (shr i 1)
  else return d
def lean_array_get (d a i : UInt32) : BaseIO UInt32 := do
  let r ← lean_array_get_borrowed d a i
  inc r
  return r

def lean_array_uset (a i v : UInt32) : BaseIO UInt32 := do
  let a ← ensureExcl a
  let p := a + 16 + i * 4
  let old ← load32 p
  store32 p v
  dec old
  return a
def lean_array_fset (a i v : UInt32) : BaseIO UInt32 := lean_array_uset a (shr i 1) v
def lean_array_set (a i v : UInt32) : BaseIO UInt32 := do
  if (shr i 1) < (← load32 (a + 8)) then lean_array_uset a (shr i 1) v
  else
    dec v
    return a

partial def toListGo (a i acc : UInt32) : BaseIO UInt32 := do
  if i == 0 then return acc
  let c ← allocCtor 1 2 16
  let v ← load32 (a + 12 + i * 4)
  inc v
  store32 (c + 8) v
  store32 (c + 12) acc
  toListGo a (i - 1) c
def lean_array_to_list (a : UInt32) : BaseIO UInt32 := do
  let r ← toListGo a (← load32 (a + 8)) 1
  dec a
  return r

partial def ofListGo (a l : UInt32) : BaseIO UInt32 := do
  if l &&& 1 == 1 then return a
  let v ← load32 (l + 8)
  inc v
  ofListGo (← lean_array_push a v) (← load32 (l + 12))
def lean_array_mk (l : UInt32) : BaseIO UInt32 := do
  let a ← ofListGo (← mkArr tArray 8 32) l
  dec l
  return a

def lean_array_pop (a : UInt32) : BaseIO UInt32 := do
  let a ← ensureExcl a
  let n ← load32 (a + 8)
  if n != 0 then
    store32 (a + 8) (n - 1)
    dec (← load32 (a + 12 + n * 4))
  return a

def lean_array_fswap (a i j : UInt32) : BaseIO UInt32 := do
  let a ← ensureExcl a
  let p := a + 16 + (shr i 1) * 4
  let q := a + 16 + (shr j 1) * 4
  let x ← load32 p
  store32 p (← load32 q)
  store32 q x
  return a
def lean_array_swap (a i j : UInt32) : BaseIO UInt32 := do
  let n ← load32 (a + 8)
  if (shr i 1) < n && (shr j 1) < n then lean_array_fswap a i j else return a

partial def fill32 (p e v : UInt32) : BaseIO Unit := do
  if p < e then
    store32 p v
    inc v
    fill32 (p + 4) e v

def lean_mk_array (n v : UInt32) : BaseIO UInt32 := do
  let k := n >>> 1
  let a ← mkArr tArray k (k * 4)
  store32 (a + 8) k
  fill32 (a + 16) (a + 16 + k * 4) v
  dec v
  return a

/-! ## Arrays of floats and bytes -/

def lean_mk_empty_float_array (c : UInt32) : BaseIO UInt32 := mkArr tSArray (shr c 1) ((shr c 1) * 8)
def lean_mk_empty_byte_array (c : UInt32) : BaseIO UInt32 := mkArr tSArray (shr c 1) (shr c 1)

def sarrCopy (a cap sh : UInt32) : BaseIO UInt32 := do
  let n ← load32 (a + 8)
  let b ← mkArr tSArray cap (cap <<< sh)
  store32 (b + 8) n
  copy (b + 16) (a + 16) (n <<< sh)
  dec a
  return b

@[inline] def sEnsure (a sh : UInt32) : BaseIO UInt32 := do
  if (← load32 a) == 1 then return a else sarrCopy a (← load32 (a + 12)) sh

def lean_float_array_push (a : UInt32) (v : Float) : BaseIO UInt32 := do
  let n ← load32 (a + 8)
  let c ← load32 (a + 12)
  let a ← if n < c then sEnsure a 3 else sarrCopy a (c * 2 + 4) 3
  storeF64 (a + 16 + n * 8) v
  store32 (a + 8) (n + 1)
  return a
def lean_float_array_size (a : UInt32) : BaseIO UInt32 := return ((← load32 (a + 8)) <<< 1) ||| 1
def lean_sarray_size (a : UInt32) : BaseIO UInt32 := load32 (a + 8)
def lean_float_array_uget (a i : UInt32) : BaseIO Float := loadF64 (a + 16 + i * 8)
def lean_float_array_fget (a i : UInt32) : BaseIO Float := loadF64 (a + 16 + (shr i 1) * 8)
def lean_float_array_get (a i : UInt32) : BaseIO Float := do
  if (shr i 1) < (← load32 (a + 8)) then loadF64 (a + 16 + (shr i 1) * 8) else return 0
def lean_float_array_uset (a i : UInt32) (v : Float) : BaseIO UInt32 := do
  let a ← sEnsure a 3
  storeF64 (a + 16 + i * 8) v
  return a
def lean_float_array_fset (a i : UInt32) (v : Float) : BaseIO UInt32 := lean_float_array_uset a (shr i 1) v
def lean_float_array_set (a i : UInt32) (v : Float) : BaseIO UInt32 := do
  if (shr i 1) < (← load32 (a + 8)) then lean_float_array_uset a (shr i 1) v else return a

def lean_byte_array_push (a : UInt32) (v : UInt8) : BaseIO UInt32 := do
  let n ← load32 (a + 8)
  let c ← load32 (a + 12)
  let a ← if n < c then sEnsure a 0 else sarrCopy a (c * 2 + 4) 0
  store8 (a + 16 + n) v.toUInt32
  store32 (a + 8) (n + 1)
  return a
def lean_byte_array_size (a : UInt32) : BaseIO UInt32 := return ((← load32 (a + 8)) <<< 1) ||| 1
def lean_byte_array_uget (a i : UInt32) : BaseIO UInt8 := return (← load8 (a + 16 + i)).toUInt8
def lean_byte_array_get (a i : UInt32) : BaseIO UInt8 := do
  if (shr i 1) < (← load32 (a + 8)) then return (← load8 (a + 16 + (shr i 1))).toUInt8 else return 0
def lean_byte_array_set (a i : UInt32) (v : UInt8) : BaseIO UInt32 := do
  if (shr i 1) < (← load32 (a + 8)) then
    let a ← sEnsure a 0
    store8 (a + 16 + (shr i 1)) v.toUInt32
    return a
  else return a

/-! ## Strings: size with the final zero at 8, capacity at 12, length at 16, bytes from 20 -/

def mkStr (bytes len cap : UInt32) : BaseIO UInt32 := do
  let p ← alloc (20 + cap)
  store16 (p + 4) tString
  store32 (p + 8) bytes
  store32 (p + 12) cap
  store32 (p + 16) len
  return p

def lean_string_append (a b : UInt32) : BaseIO UInt32 := do
  let na ← load32 (a + 8)
  let nb ← load32 (b + 8)
  let la ← load32 (a + 16)
  let lb ← load32 (b + 16)
  let n := na + nb - 1
  if (← load32 a) == 1 && n ≤ (← load32 (a + 12)) then
    copy (a + 19 + na) (b + 20) nb
    store32 (a + 8) n
    store32 (a + 16) (la + lb)
    return a
  else
    let c ← mkStr n (la + lb) (n * 2 + 8)
    copy (c + 20) (a + 20) (na - 1)
    copy (c + 19 + na) (b + 20) nb
    dec a
    return c

def lean_string_push (a : UInt32) (ch : UInt32) : BaseIO UInt32 := do
  let na ← load32 (a + 8)
  let la ← load32 (a + 16)
  let a ← if (← load32 a) == 1 && na + 4 ≤ (← load32 (a + 12)) then pure a else do
    let c ← mkStr na la (na * 2 + 12)
    copy (c + 20) (a + 20) na
    dec a
    pure c
  let p := a + 19 + na
  let k ← if ch < 0x80 then do store8 p ch; pure (1 : UInt32)
    else if ch < 0x800 then do
      store8 p (0xC0 ||| (shr ch 6)); store8 (p + 1) (0x80 ||| (ch &&& 63)); pure 2
    else do
      store8 p (0xE0 ||| ((shr ch 12) &&& 15)); store8 (p + 1) (0x80 ||| ((shr ch 6) &&& 63))
      store8 (p + 2) (0x80 ||| (ch &&& 63)); pure 3
  store8 (p + k) 0
  store32 (a + 8) (na + k)
  store32 (a + 16) (la + 1)
  return a

/-- One byte of a string, without a bounds check. All text in the game is ASCII. -/
def ax_str_byte (a i : UInt32) : BaseIO UInt32 := load8 (a + 20 + i)
def lean_string_length (a : UInt32) : BaseIO UInt32 := return ((← load32 (a + 16)) <<< 1) ||| 1
def lean_string_utf8_byte_size (a : UInt32) : BaseIO UInt32 := return (((← load32 (a + 8)) - 1) <<< 1) ||| 1

partial def eqBytes (a b n : UInt32) : BaseIO Bool := do
  if n == 0 then return true
  if (← load8 a) != (← load8 b) then return false
  eqBytes (a + 1) (b + 1) (n - 1)

def lean_string_dec_eq (a b : UInt32) : BaseIO Bool := do
  if a == b then return true
  let n ← load32 (a + 8)
  if n != (← load32 (b + 8)) then return false
  eqBytes (a + 20) (b + 20) n

partial def natDigits (n : UInt32) (s : UInt32) : BaseIO UInt32 := do
  let s ← if n < 10 then pure s else natDigits (divu n 10) s
  lean_string_push s (48 + remu n 10)

/-- Decimal digits of a natural number. It replaces the slow list based version of the library. -/
def natRepr (n : UInt32) : BaseIO UInt32 := do
  let s ← mkStr 1 0 12
  store8 (s + 20) 0
  natDigits (shr n 1) s

/-! ## A slot that keeps the game state alive between frames -/

def ax_root_put (v : UInt32) : BaseIO Unit := store32 72 v
def ax_root_take (_u : UInt32) : BaseIO UInt32 := load32 72

/-- Memory outside of the counted heap, used for vertex and command buffers. -/
def ax_raw_alloc (n : UInt32) : BaseIO UInt32 := bump ((n + 15) &&& 0xFFFFFFF0)

end Rt
