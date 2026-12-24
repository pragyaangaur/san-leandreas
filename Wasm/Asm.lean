import Std.Data.HashMap
/-!
# A small WebAssembly assembler

Instructions are a Lean inductive type. Labels and functions are symbolic, and `encode` resolves them to the numeric indices of the binary format.
-/
namespace Wasm

inductive VT where
  | i32 | i64 | f32 | f64
  deriving BEq, Hashable, Repr, Inhabited

def VT.code : VT → UInt8
  | .i32 => 0x7F | .i64 => 0x7E | .f32 => 0x7D | .f64 => 0x7C

structure FnTy where
  params : Array VT
  res : Option VT
  deriving BEq, Hashable, Inhabited

inductive I where
  | op (bytes : Array UInt8)
  | i32c (n : UInt32)
  | i64c (n : UInt64)
  | f64c (x : Float)
  | f32c (x : Float32)
  | lget (n : Nat)
  | lset (n : Nat)
  | gget (n : Nat)
  | gset (n : Nat)
  | call (f : Lean.Name)
  | callInd (ty : FnTy)
  /-- memory access: opcode, alignment exponent, constant offset -/
  | mem (opc : UInt8) (align : Nat) (off : Nat)
  | block (label : Nat) (body : Array I)
  | loop (label : Nat) (body : Array I)
  | ite (t e : Array I)
  | br (label : Nat)
  | brTable (labels : Array Nat) (dflt : Nat)
  | ret
  | unreach
  deriving Inhabited

abbrev Bytes := ByteArray

partial def leb (b : Bytes) (n : Nat) : Bytes :=
  if n < 128 then b.push n.toUInt8
  else leb (b.push (n % 128 + 128).toUInt8) (n / 128)

/-- signed LEB128 -/
partial def sleb (b : Bytes) (n : Int) : Bytes :=
  let lo := (n.emod 128).toNat
  let rest := (n - lo) / 128
  if (rest == 0 && lo < 64) || (rest == -1 && lo ≥ 64) then b.push lo.toUInt8
  else sleb (b.push (lo + 128).toUInt8) rest

def signed32 (n : UInt32) : Int := if n.toNat < 2^31 then n.toNat else (n.toNat : Int) - 2^32
def signed64 (n : UInt64) : Int := if n.toNat < 2^63 then n.toNat else (n.toNat : Int) - 2^64

def le (b : Bytes) (n : Nat) (k : Nat) : Bytes := Id.run do
  let mut b := b
  let mut n := n
  for _ in [0:k] do
    b := b.push (n % 256).toUInt8
    n := n / 256
  return b

structure EncCtx where
  fnIdx : Lean.Name → Nat
  tyIdx : FnTy → Nat

partial def encI (c : EncCtx) (ls : List Nat) (b : Bytes) : I → Bytes
  | .op bs => bs.foldl (·.push ·) b
  | .i32c n => sleb (b.push 0x41) (signed32 n)
  | .i64c n => sleb (b.push 0x42) (signed64 n)
  | .f64c x => le (b.push 0x44) x.toBits.toNat 8
  | .f32c x => le (b.push 0x43) x.toBits.toNat 4
  | .lget n => leb (b.push 0x20) n
  | .lset n => leb (b.push 0x21) n
  | .gget n => leb (b.push 0x23) n
  | .gset n => leb (b.push 0x24) n
  | .call f => leb (b.push 0x10) (c.fnIdx f)
  | .callInd t => leb (leb (b.push 0x11) (c.tyIdx t)) 0
  | .mem o a off => leb (leb (b.push o) a) off
  | .block l body => (body.foldl (encI c (l :: ls)) (b.push 0x02 |>.push 0x40)).push 0x0B
  | .loop l body => (body.foldl (encI c (l :: ls)) (b.push 0x03 |>.push 0x40)).push 0x0B
  | .ite t e =>
    let b := t.foldl (encI c (0 :: ls)) (b.push 0x04 |>.push 0x40)
    let b := if e.isEmpty then b else e.foldl (encI c (0 :: ls)) (b.push 0x05)
    b.push 0x0B
  | .br l => leb (b.push 0x0C) (depth l)
  | .brTable ts d =>
    let b := leb (b.push 0x0E) ts.size
    leb (ts.foldl (fun b l => leb b (depth l)) b) (depth d)
  | .ret => b.push 0x0F
  | .unreach => b.push 0x00
where
  depth (l : Nat) : Nat := (ls.findIdx? (· == l)).getD 9999

structure Fn where
  name : Lean.Name
  ty : FnTy
  locals : Array VT
  body : Array I
  deriving Inhabited

structure Import where
  name : Lean.Name
  field : String
  ty : FnTy
  deriving Inhabited

structure Global where
  ty : VT
  init : UInt32 := 0

structure Module where
  imports : Array Import
  fns : Array Fn
  globals : Array Global
  table : Array Lean.Name
  exports : Array (String × Lean.Name)
  data : Array (Nat × Bytes)
  memPages : Nat

def str (b : Bytes) (s : String) : Bytes :=
  let u := s.toUTF8
  leb b u.size ++ u

def sect (out : Bytes) (id : UInt8) (n : Nat) (body : Bytes) : Bytes :=
  let c := leb .empty n ++ body
  leb (out.push id) c.size ++ c

partial def collectTys (acc : Array FnTy) : I → Array FnTy
  | .callInd t => if acc.contains t then acc else acc.push t
  | .block _ b | .loop _ b => b.foldl collectTys acc
  | .ite t e => e.foldl collectTys (t.foldl collectTys acc)
  | _ => acc

def Module.encode (m : Module) : Bytes := Id.run do
  let mut tys : Array FnTy := #[]
  for i in m.imports do unless tys.contains i.ty do tys := tys.push i.ty
  for f in m.fns do
    unless tys.contains f.ty do tys := tys.push f.ty
    tys := f.body.foldl collectTys tys
  let mut tyMap : Std.HashMap FnTy Nat := {}
  for h : i in [0:tys.size] do tyMap := tyMap.insert tys[i] i
  let mut fnMap : Std.HashMap Lean.Name Nat := {}
  for i in m.imports do fnMap := fnMap.insert i.name fnMap.size
  for f in m.fns do fnMap := fnMap.insert f.name fnMap.size
  let c : EncCtx := { fnIdx := fun n => fnMap.getD n 99999999, tyIdx := fun t => tyMap.getD t 0 }
  let mut out : Bytes := ⟨#[0x00, 0x61, 0x73, 0x6D, 1, 0, 0, 0]⟩
  -- types
  let mut b : Bytes := .empty
  for t in tys do
    b := leb (b.push 0x60) t.params.size
    for p in t.params do b := b.push p.code
    b := match t.res with
      | none => b.push 0
      | some r => (b.push 1).push r.code
  out := sect out 1 tys.size b
  b := .empty
  for i in m.imports do
    b := leb ((str (str b "js") i.field).push 0) (c.tyIdx i.ty)
  out := sect out 2 m.imports.size b
  b := .empty
  for f in m.fns do b := leb b (c.tyIdx f.ty)
  out := sect out 3 m.fns.size b
  -- one function table
  out := sect out 4 1 (leb ((ByteArray.push .empty 0x70).push 0x00) (m.table.size + 1))
  out := sect out 5 1 (leb (ByteArray.push .empty 0x00) m.memPages)
  b := .empty
  for g in m.globals do
    b := (b.push g.ty.code).push 1
    b := match g.ty with
      | .i32 => sleb (b.push 0x41) (signed32 g.init)
      | .i64 => b.push 0x42 |>.push 0
      | .f32 => le (b.push 0x43) 0 4
      | .f64 => le (b.push 0x44) 0 8
    b := b.push 0x0B
  out := sect out 6 m.globals.size b
  b := (str .empty "memory").push 2 |>.push 0
  for (n, f) in m.exports do b := leb ((str b n).push 0) (c.fnIdx f)
  out := sect out 7 (m.exports.size + 1) b
  if m.table.size > 0 then
    b := leb (((ByteArray.push .empty 0).push 0x41).push 1 |>.push 0x0B) m.table.size
    for f in m.table do b := leb b (c.fnIdx f)
    out := sect out 9 1 b
  b := .empty
  for f in m.fns do
    -- run-length encode the local declarations
    let mut runs : Array (Nat × VT) := #[]
    for t in f.locals do
      match runs.back? with
      | some (n, t') => if t == t' then runs := runs.pop.push (n+1, t) else runs := runs.push (1, t)
      | none => runs := runs.push (1, t)
    let mut fb := leb .empty runs.size
    for (n, t) in runs do fb := (leb fb n).push t.code
    fb := (f.body.foldl (encI c []) fb).push 0x0B
    b := leb b fb.size ++ fb
  out := sect out 10 m.fns.size b
  b := .empty
  for (addr, bs) in m.data do
    b := (sleb ((b.push 0).push 0x41) addr).push 0x0B
    b := leb b bs.size ++ bs
  out := sect out 11 m.data.size b
  -- function names, so that browser profiles stay readable
  b := .empty
  for i in m.imports do b := str (leb b (c.fnIdx i.name)) i.field
  for f in m.fns do b := str (leb b (c.fnIdx f.name)) (f.name.toString (escape := false))
  let names := leb .empty (m.imports.size + m.fns.size) ++ b
  let sub := leb (ByteArray.push .empty 1) names.size ++ names
  let custom := str .empty "name" ++ sub
  return leb (out.push 0) custom.size ++ custom

end Wasm
