import Lean
import Wasm.Asm
/-!
# From Lean IR to WebAssembly

Lean compiles every definition to a small reference counted language, `Lean.IR`. This file walks that IR from a list of root functions and emits one WebAssembly function for each definition it reaches, including those of the core library. No C is involved.
-/
open Lean IR
namespace Wasm

inductive CVal where
  | nat (n : Nat)
  | flt (x : Float)
  deriving Inhabited

inductive Target where
  /-- a constant: global index and initialiser -/
  | global (i : Nat)
  | const (v : CVal)

structure St where
  env : Environment
  fns : Array Fn := #[]
  imports : Array Import := #[]
  seen : NameSet := {}
  work : Array Name := #[]
  globals : Array Global := #[{ ty := .i32 }]
  gmap : Std.HashMap Name Nat := {}
  gorder : Array Name := #[]
  table : Array Name := #[]
  tmap : Std.HashMap Name Nat := {}
  strs : Std.HashMap String Nat := {}
  data : Bytes := .empty
  missing : Array (String × Name) := #[]
  consts : Std.HashMap Name (Option CVal) := {}

abbrev M := StateM St

def dataBase : Nat := 8192

def vt : IRType → VT
  | .float => .f64 | .float32 => .f32 | .uint64 => .i64 | _ => .i32

def getDecl? (n : Name) : M (Option Decl) := return findEnvDecl (← get).env n

def request (n : Name) : M Unit := modify fun s =>
  if s.seen.contains n then s else { s with seen := s.seen.insert n, work := s.work.push n }

def tableIdx (n : Name) : M Nat := do
  if let some i := (← get).tmap[n]? then return i
  let i := (← get).table.size + 1
  modify fun s => { s with table := s.table.push (n ++ `tramp), tmap := s.tmap.insert n i }
  request n
  return i

def strLit (v : String) : M Nat := do
  if let some a := (← get).strs[v]? then return a
  let s ← get
  let addr := dataBase + s.data.size
  let u := v.toUTF8
  let mut b := le s.data 0 4
  b := b.push 249 |>.push 0 |>.push 0 |>.push 0
  b := le (le (le b (u.size + 1) 4) (u.size + 1) 4) v.length 4
  b := (b ++ u).push 0
  while b.size % 8 != 0 do b := b.push 0
  modify fun s => { s with data := b, strs := s.strs.insert v addr }
  return addr

/-! ## Constant folding of float expressions -/

def foldOp (c : Name) (a : Array CVal) : Option CVal :=
  match c, a with
  | ``Float.ofScientific, #[.nat m, .nat s, .nat e] => some (.flt (Float.ofScientific m (s == 1) e))
  | ``Float.ofNat, #[.nat n] => some (.flt (Float.ofNat n))
  | ``Float.neg, #[.flt x] => some (.flt (-x))
  | ``Float.add, #[.flt x, .flt y] => some (.flt (x + y))
  | ``Float.sub, #[.flt x, .flt y] => some (.flt (x - y))
  | ``Float.mul, #[.flt x, .flt y] => some (.flt (x * y))
  | ``Float.div, #[.flt x, .flt y] => some (.flt (x / y))
  | ``Float.sqrt, #[.flt x] => some (.flt x.sqrt)
  | ``Float.sin, #[.flt x] => some (.flt x.sin)
  | ``Float.cos, #[.flt x] => some (.flt x.cos)
  | _, _ => none

mutual
partial def constOf (n : Name) : M (Option CVal) := do
  if let some r := (← get).consts[n]? then return r
  let r ← match ← getDecl? n with
    | some (.fdecl (xs := #[]) (type := .float) (body := b) ..) => evalBody {} b
    | _ => pure none
  modify fun s => { s with consts := s.consts.insert n r }
  return r

partial def evalBody (env : Std.HashMap Nat CVal) : FnBody → M (Option CVal)
  | .vdecl x _ e b => do
    match ← evalExpr env e with
    | some v => evalBody (env.insert x.idx v) b
    | none => return none
  | .ret (.var x) => return env[x.idx]?
  | _ => return none

partial def evalExpr (env : Std.HashMap Nat CVal) : IR.Expr → M (Option CVal)
  | .lit (.num n) => return some (.nat n)
  | .fap c #[] => constOf c
  | .fap c ys => return do
    let vs ← ys.mapM fun | .var x => env[x.idx]? | .erased => none
    foldOp c vs
  | _ => return none
end

/-! ## Primitive operations -/

def o (b : UInt8) : I := .op #[b]

/-- WebAssembly code for a C symbol whose arguments are already on the stack. -/
def primTable : String → Array I
  | "lean_float_add" => #[o 0xA0] | "lean_float_sub" => #[o 0xA1]
  | "lean_float_mul" => #[o 0xA2] | "lean_float_div" => #[o 0xA3]
  | "lean_float_negate" => #[o 0x9A] | "sqrt" => #[o 0x9F]
  | "floor" => #[o 0x9C] | "ceil" => #[o 0x9B] | "fabs" => #[o 0x99]
  | "wasm_fmin" => #[o 0xA4] | "wasm_fmax" => #[o 0xA5]
  | "lean_float_beq" => #[o 0x61] | "lean_float_decLt" => #[o 0x63] | "lean_float_decLe" => #[o 0x65]
  | "lean_float_to_uint32" | "lean_float_to_usize" => #[.op #[0xFC, 3]]
  | "lean_float_to_uint8" => #[.op #[0xFC, 3], .i32c 255, o 0x71]
  | "lean_float_to_uint16" => #[.op #[0xFC, 3], .i32c 65535, o 0x71]
  | "lean_float_to_uint64" => #[.op #[0xFC, 7]]
  | "lean_uint32_to_float" | "lean_uint8_to_float" | "lean_uint16_to_float" | "lean_usize_to_float" => #[o 0xB8]
  | "lean_uint64_to_float" => #[o 0xBA]
  | "wasm_i32_to_float" => #[o 0xB7] | "wasm_float_to_i32" => #[.op #[0xFC, 2]]
  | "lean_float_of_nat" => #[.i32c 1, o 0x76, o 0xB8]
  | "lean_float_to_bits" => #[o 0xBD] | "lean_float_of_bits" => #[o 0xBF]
  | "lean_float_to_float32" => #[o 0xB6] | "lean_float32_to_float" => #[o 0xBB]
  | "lean_uint32_add" | "lean_usize_add" => #[o 0x6A]
  | "lean_uint32_sub" | "lean_usize_sub" => #[o 0x6B]
  | "lean_uint32_mul" | "lean_usize_mul" => #[o 0x6C]
  | "wasm_divu" => #[o 0x6E] | "wasm_remu" => #[o 0x70]
  | "lean_uint32_land" | "lean_uint8_land" | "lean_usize_land" => #[o 0x71]
  | "lean_uint32_lor" | "lean_uint8_lor" | "lean_usize_lor" => #[o 0x72]
  | "lean_uint32_xor" | "lean_uint8_xor" | "lean_usize_xor" => #[o 0x73]
  | "lean_uint32_shift_left" | "lean_usize_shift_left" => #[o 0x74]
  | "lean_uint32_shift_right" | "lean_usize_shift_right" => #[o 0x76]
  | "lean_uint32_dec_eq" | "lean_uint8_dec_eq" | "lean_uint16_dec_eq" | "lean_usize_dec_eq" => #[o 0x46]
  | "lean_uint32_dec_lt" | "lean_uint8_dec_lt" | "lean_usize_dec_lt" => #[o 0x49]
  | "lean_uint32_dec_le" | "lean_uint8_dec_le" | "lean_usize_dec_le" => #[o 0x4D]
  | "lean_uint8_add" => #[o 0x6A, .i32c 255, o 0x71] | "lean_uint8_sub" => #[o 0x6B, .i32c 255, o 0x71]
  | "lean_uint64_add" => #[o 0x7C] | "lean_uint64_sub" => #[o 0x7D] | "lean_uint64_mul" => #[o 0x7E]
  | "lean_uint64_land" => #[o 0x83] | "lean_uint64_lor" => #[o 0x84] | "lean_uint64_xor" => #[o 0x85]
  | "lean_uint64_shift_left" => #[o 0x86] | "lean_uint64_shift_right" => #[o 0x88]
  | "lean_uint64_dec_eq" => #[o 0x51] | "lean_uint64_dec_lt" => #[o 0x54] | "lean_uint64_dec_le" => #[o 0x58]
  | "lean_uint32_to_uint8" | "lean_usize_to_uint8" => #[.i32c 255, o 0x71]
  | "lean_uint32_to_uint16" => #[.i32c 65535, o 0x71]
  | "lean_uint8_to_uint32" | "lean_uint16_to_uint32" | "lean_uint32_to_usize" | "lean_usize_to_uint32"
  | "lean_uint8_to_usize" | "lean_bool_to_uint32" => #[]
  | "lean_uint32_to_uint64" | "lean_uint8_to_uint64" | "lean_usize_to_uint64" | "lean_bool_to_uint64" => #[o 0xAD]
  | "lean_uint64_to_uint32" | "lean_uint64_to_usize" => #[o 0xA7]
  | "lean_uint32_of_nat" | "lean_usize_of_nat" | "lean_uint32_of_nat_mk" | "lean_usize_of_nat_mk" => #[.i32c 1, o 0x76]
  | "lean_uint8_of_nat" | "lean_uint8_of_nat_mk" => #[.i32c 1, o 0x76, .i32c 255, o 0x71]
  | "lean_uint16_of_nat" => #[.i32c 1, o 0x76, .i32c 65535, o 0x71]
  | "lean_uint64_of_nat" | "lean_uint64_of_nat_mk" => #[.i32c 1, o 0x76, o 0xAD]
  | "lean_uint8_to_nat" | "lean_uint16_to_nat" => #[.i32c 1, o 0x74, .i32c 1, o 0x72]
  | "lean_nat_dec_eq" => #[o 0x46] | "lean_nat_dec_lt" => #[o 0x49] | "lean_nat_dec_le" => #[o 0x4D]
  | "lean_nat_shiftr" => #[.i32c 1, o 0x76, o 0x76, .i32c 1, o 0x72]
  | "lean_nat_land" => #[o 0x71] | "lean_nat_lor" => #[o 0x72]
  | "lean_ptr_addr" => #[]
  | "wasm_load8" => #[.mem 0x2D 0 0] | "wasm_load16" => #[.mem 0x2F 0 0] | "wasm_load32" => #[.mem 0x28 0 0]
  | "wasm_loadf32" => #[.mem 0x2A 0 0, o 0xBB] | "wasm_loadf64" => #[.mem 0x2B 0 0]
  | "wasm_store8" => #[.mem 0x3A 0 0, .i32c 1] | "wasm_store16" => #[.mem 0x3B 0 0, .i32c 1]
  | "wasm_store32" => #[.mem 0x36 0 0, .i32c 1]
  | "wasm_storef32" => #[o 0xB6, .mem 0x38 0 0, .i32c 1] | "wasm_storef64" => #[.mem 0x39 0 0, .i32c 1]
  | "wasm_copy" => #[.op #[0xFC, 10, 0, 0], .i32c 1] | "wasm_fill" => #[.op #[0xFC, 11, 0], .i32c 1]
  | "wasm_memsize" => #[.op #[0x3F, 0]] | "wasm_memgrow" => #[.op #[0x40, 0]]
  | "wasm_trap" => #[.unreach]
  | "wasm_getsp" => #[.gget 0] | "wasm_setsp" => #[.gset 0, .i32c 1]
  | "wasm_heapbase" => #[.gget 0]
  | _ => #[.unreach, .unreach]

def prim (s : String) : Option (Array I) :=
  match primTable s with
  | #[.unreach, .unreach] => none
  | r => some r

/-- Functions with one name in the library that get a faster version here. -/
def overrides : Name → Option Name
  | ``Nat.reprFast => some `Rt.natRepr
  | ``Nat.repr => some `Rt.natRepr
  | ``Float.ofScientific => some `Rt.ofScientific
  | _ => none

/-! ## Function bodies -/

structure FnCtx where
  self : Name
  params : Array Param

structure FnSt where
  locals : Array VT := #[]
  vars : Std.HashMap Nat Nat := {}
  tys : Std.HashMap Nat IRType := {}
  jps : Std.HashMap Nat (Array Nat) := {}
  cv : Std.HashMap Nat CVal := {}
  nParams : Nat := 0

abbrev F := ReaderT FnCtx (StateT FnSt M)

def newLocal (t : VT) : F Nat := modifyGet fun s =>
  (s.nParams + s.locals.size, { s with locals := s.locals.push t })

def bindVar (x : VarId) (ty : IRType) : F Nat := do
  let i ← newLocal (vt ty)
  modify fun s => { s with vars := s.vars.insert x.idx i, tys := s.tys.insert x.idx ty }
  return i

def getVar (x : VarId) : F I := do
  match (← get).cv[x.idx]? with
  | some (.flt v) => return .f64c v
  | some (.nat n) =>
    -- a number too big for a small `Nat` only traps when it is really used, since most of them are folded away
    let ty := (← get).tys.getD x.idx .object
    if n ≥ 2^31 && !ty.isScalar then return .unreach
    return .lget ((← get).vars.getD x.idx 99999)
  | _ => return .lget ((← get).vars.getD x.idx 99999)

def getArg : Arg → F I
  | .var x => getVar x
  | .erased => return .i32c 1

def rt (n : String) : F I := do
  let f := `Rt ++ n.toName
  request f
  return .call f

def paramsOf (d : Decl) : Array Param := d.params.filter (!·.ty.isVoid)

def fnTyOf (d : Decl) : FnTy := { params := (paramsOf d).map (vt ·.ty), res := some (vt d.resultType) }

def liveArgs (d : Decl) (ys : Array Arg) : F (Array I) := do
  let mut r := #[]
  for (p, y) in d.params.zip ys do unless p.ty.isVoid do r := r.push (← getArg y)
  return r

/-- Is this C symbol one of the two memory accesses whose address may carry a constant offset? -/
def emitCall (c : Name) (ys : Array Arg) : F (Array I) := do
  let c := (overrides c).getD c
  let some d ← getDecl? c
    | modifyThe St fun s => { s with missing := s.missing.push (s!"(no IR) {c}", (`_ : Name)) }
      return #[.unreach]
  let env := (← getThe St).env
  let ext := (getExternAttrData? env c).bind (getExternEntryFor · `c)
  match ext with
  | some (.standard _ sym) =>
    let args ← (d.params.zip ys).filterMapM fun (p, y) => do
      if p.ty.isVoid || p.ty.isErased then return none else return some (← getArg y)
    if let some ops := prim sym then return args ++ ops
    if sym == "wasm_calltramp" then
      let some a := args[0]? | return #[]
      let some b := args[1]? | return #[]
      return #[b, a, .callInd { params := #[.i32], res := some .i32 }]
    let math := ["sin", "cos", "tan", "asin", "acos", "atan", "atan2", "exp", "pow", "round", "exp2", "log2", "tanh"].contains sym
    let sym := if math then "js_" ++ sym else if sym == "log" then "js_ln" else sym
    if sym.startsWith "js_" then
      let unit := d.resultType matches .tagged
      unless (← getThe St).seen.contains c do
        let live := d.params.filter fun p => !p.ty.isVoid && !p.ty.isErased
        let fty : FnTy := { params := live.map (fun p => vt p.ty), res := if unit then none else some (vt d.resultType) }
        let imp : Import := { name := c, field := (sym.drop 3).toString, ty := fty }
        modifyThe St fun s => { s with seen := s.seen.insert c, imports := s.imports.push imp }
      return args.push (.call c) ++ (if unit then #[.i32c 1] else #[])
    let r := `Rt ++ sym.toName
    if (findEnvDecl env r).isSome then
      request r
      return args.push (.call r)
    -- An extern of the library that also has a Lean body can use that body.
    match d with
    | .fdecl .. =>
      request c
      return (← liveArgs d ys).push (.call c)
    | _ =>
      let me := (← read).self
      modifyThe St fun s => { s with missing := s.missing.push (sym, me) }
      return args.push .unreach
  | _ =>
    if d.params.isEmpty then
      if let some i := (← getThe St).gmap[c]? then return #[.gget i]
      let i := (← getThe St).globals.size
      modifyThe St fun s => { s with globals := s.globals.push { ty := vt d.resultType }, gmap := s.gmap.insert c i }
      request c
      return #[.gget i]
    request c
    return (← liveArgs d ys).push (.call c)

def storeOp : IRType → I × Nat
  | .float => (.mem 0x39 0 0, 8) | .float32 => (.mem 0x38 0 0, 4) | .uint64 => (.mem 0x37 0 0, 8)
  | .uint8 => (.mem 0x3A 0 0, 1) | .uint16 => (.mem 0x3B 0 0, 2) | _ => (.mem 0x36 0 0, 4)
def withOff (off : Nat) : I → I
  | .mem op a _ => .mem op a off
  | i => i
def loadOp : IRType → I
  | .float => .mem 0x2B 0 0 | .float32 => .mem 0x2A 0 0 | .uint64 => .mem 0x29 0 0
  | .uint8 => .mem 0x2D 0 0 | .uint16 => .mem 0x2F 0 0 | _ => .mem 0x28 0 0

def allocCtor (dst : Nat) (i : CtorInfo) (ys : Array Arg) : F (Array I) := do
  let mut r := #[.i32c i.cidx.toUInt32, .i32c (i.size + i.usize).toUInt32,
    .i32c (8 + 4 * (i.size + i.usize) + i.ssize).toUInt32, ← rt "allocCtor", .lset dst]
  for h : k in [0:ys.size] do
    r := r ++ #[.lget dst, ← getArg ys[k], .mem 0x36 2 (8 + 4 * k)]
  return r

def emitExpr (dst : Nat) (ty : IRType) (e : IR.Expr) : F (Array I) := do
  match e with
  | .ctor i ys =>
    if ty.isScalar then return #[.i32c i.cidx.toUInt32, .lset dst]
    if i.isScalar then return #[.i32c (2 * i.cidx + 1).toUInt32, .lset dst]
    allocCtor dst i ys
  | .reset n x =>
    let v ← getVar x
    let mut rel := #[]
    for k in [0:n] do rel := rel ++ #[v, .mem 0x28 2 (8 + 4 * k), ← rt "dec", .op #[0x1A]]
    return #[v, .mem 0x28 2 0, .i32c 1, o 0x46,
      .ite (rel ++ #[v, .lset dst]) #[v, ← rt "dec", .op #[0x1A], .i32c 1, .lset dst]]
  | .reuse x i upd ys =>
    let v ← getVar x
    let mut keep := #[v, .lset dst]
    if upd then keep := keep ++ #[v, .i32c i.cidx.toUInt32, .mem 0x3A 0 4]
    for h : k in [0:ys.size] do keep := keep ++ #[.lget dst, ← getArg ys[k], .mem 0x36 2 (8 + 4 * k)]
    return #[v, .i32c 1, o 0x71, .ite (← allocCtor dst i ys) keep]
  | .proj i x => return #[← getVar x, .mem 0x28 2 (8 + 4 * i), .lset dst]
  | .uproj i x => return #[← getVar x, .mem 0x28 2 (8 + 4 * i), .lset dst]
  | .sproj n off x => return #[← getVar x, withOff (8 + 4 * n + off) (loadOp ty), .lset dst]
  | .fap ``Float.ofScientific #[.var m, .var s, .var e] =>
    -- Lean may pass a truth value from an outer `if` as the sign of the exponent, so only the sign is unknown here
    let cv := (← get).cv
    match cv[m.idx]?, cv[e.idx]? with
    | some (.nat m), some (.nat e) =>
      return #[.f64c (Float.ofScientific m true e), .f64c (Float.ofScientific m false e), ← getVar s, o 0x1B, .lset dst]
    | _, _ => return (← emitCall ``Float.ofScientific #[.var m, .var s, .var e]).push (.lset dst)
  | .fap c ys => return (← emitCall c ys).push (.lset dst)
  | .pap c ys =>
    let some d ← getDecl? c | return #[.unreach]
    let idx ← tableIdx c
    let mut r := #[.i32c idx.toUInt32, .i32c d.params.size.toUInt32, .i32c ys.size.toUInt32, ← rt "allocClosure", .lset dst]
    for h : k in [0:ys.size] do r := r ++ #[.lget dst, ← getArg ys[k], .mem 0x36 2 (16 + 4 * k)]
    return r
  | .ap x ys =>
    -- arguments go to the side stack, then the runtime applies the closure
    let mut r := #[]
    for h : k in [0:ys.size] do r := r ++ #[.gget 0, ← getArg ys[k], .mem 0x36 2 (4 * k)]
    let base ← newLocal .i32
    r := #[.gget 0, .lset base] ++ r ++ #[.gget 0, .i32c (4 * ys.size).toUInt32, o 0x6A, .gset 0,
      ← getVar x, .i32c ys.size.toUInt32, .lget base, ← rt "applyM", .lset dst, .lget base, .gset 0]
    return r
  | .box t x =>
    let v ← getVar x
    match t with
    | .float => return #[v, ← rt "boxF64", .lset dst]
    | .uint32 | .usize => return #[v, ← rt "boxU32", .lset dst]
    | .uint64 => return #[v, .op #[0xBF], ← rt "boxF64", .lset dst]
    | _ => return #[v, .i32c 1, o 0x74, .i32c 1, o 0x72, .lset dst]
  | .unbox x =>
    let v ← getVar x
    match ty with
    | .float => return #[v, .mem 0x2B 0 8, .lset dst]
    | .uint64 => return #[v, .mem 0x29 0 8, .lset dst]
    | .uint32 | .usize => return #[v, ← rt "unboxU32", .lset dst]
    | _ => return #[v, .i32c 1, o 0x76, .lset dst]
  | .lit (.num n) =>
    match ty with
    | .uint64 => return #[.i64c n.toUInt64, .lset dst]
    | .float => return #[.f64c (Float.ofNat n), .lset dst]
    | .uint8 | .uint16 | .uint32 | .usize => return #[.i32c n.toUInt32, .lset dst]
    | _ => if n < 2^31 then return #[.i32c (2 * n + 1).toUInt32, .lset dst] else return #[]
  | .lit (.str s) => return #[.i32c (← strLit s).toUInt32, .lset dst]
  | .isShared x => return #[← getVar x, .mem 0x28 2 0, .i32c 1, o 0x47, .lset dst]

partial def emitBody : FnBody → F (Array I)
  | b@(.vdecl x ty e k) => do
    -- self tail call becomes a jump
    if let .fap c ys := e then
      if let .ret (.var y) := k then
        if y == x && c == (← read).self then
          let ps := (← read).params
          let mut push := #[]
          let mut pop := #[]
          let mut i := 0
          let vars := (← get).vars
          for (p, a) in ps.zip ys do
            unless p.ty.isVoid do
              let same := match a with | .var v => vars[v.idx]? == some i | _ => false
              unless same do
                push := push.push (← getArg a)
                pop := pop.push (.lset i)
              i := i + 1
          return push ++ pop.reverse ++ #[.br 1]
    let _ := b
    if let some v ← (evalExpr (← get).cv e : M _) then
      match v with
      | .flt _ =>
        modify fun s => { s with cv := s.cv.insert x.idx v }
        return ← emitBody k
      | .nat _ => modify fun s => { s with cv := s.cv.insert x.idx v }
    let dst ← bindVar x ty
    let c ← emitExpr dst ty e
    return c ++ (← emitBody k)
  | .jdecl j xs v k => do
    let ls ← xs.mapM fun p => bindVar p.x p.ty
    modify fun s => { s with jps := s.jps.insert j.idx ls }
    let kk ← emitBody k
    let vv ← emitBody v
    return #[.block (j.idx + 10) (kk.push .unreach)] ++ vv
  | .set x i y k => return #[← getVar x, ← getArg y, .mem 0x36 2 (8 + 4 * i)] ++ (← emitBody k)
  | .setTag x c k => return #[← getVar x, .i32c c.toUInt32, .mem 0x3A 0 4] ++ (← emitBody k)
  | .uset x i y k => return #[← getVar x, ← getVar y, .mem 0x36 2 (8 + 4 * i)] ++ (← emitBody k)
  | .sset x n off y ty k =>
    return #[← getVar x, ← getVar y, withOff (8 + 4 * n + off) (storeOp ty).1] ++ (← emitBody k)
  | .inc x n _ _ k => do
    let mut r := #[]
    for _ in [0:n] do r := r ++ #[← getVar x, ← rt "inc", .op #[0x1A]]
    return r ++ (← emitBody k)
  | .dec x _ _ _ k => return #[← getVar x, ← rt "dec", .op #[0x1A]] ++ (← emitBody k)
  | .del x k => return #[← getVar x, ← rt "free", .op #[0x1A]] ++ (← emitBody k)
  | .case _ x xty cs => do
    let v ← getVar x
    if h : cs.size = 1 then return ← emitBody cs[0].body
    let tag : Array I ← if xty.isScalar then pure #[v] else do
      let t ← newLocal .i32
      pure #[v, .i32c 1, o 0x71, .ite #[v, .i32c 1, o 0x76, .lset t] #[v, .mem 0x2D 0 4, .lset t], .lget t]
    if cs.size == 2 then
      let some a := cs[0]? | return #[]
      let some b := cs[1]? | return #[]
      let idx := fun | Alt.ctor i _ => some i.cidx | _ => none
      let (c, a, b, d) := match a, b with
        | .ctor i a, b => (i.cidx, a, b.body, idx b)
        | a, .ctor i b => (i.cidx, b, a.body, idx a)
        | a, b => (0, a.body, b.body, none)
      -- The compiler reuses the tested variable as a constant inside a branch, so its value must be known there.
      let known := fun (k : Option Nat) (e : FnBody) => do
        let old := (← get).cv[x.idx]?
        if xty.isScalar then
          if let some k := k then modify fun s => { s with cv := s.cv.insert x.idx (.nat k) }
        let r ← emitBody e
        modify fun s => { s with cv := match old with | some v => s.cv.insert x.idx v | none => s.cv.erase x.idx }
        return r
      return tag ++ #[.i32c c.toUInt32, o 0x46, .ite (← known (some c) a) (← known d b), .unreach]
    -- a jump table over nested blocks
    let base := 1000000 + (← get).locals.size * 1000
    let _ ← newLocal .i32
    let dflt := (cs.findIdx? Alt.isDefault).getD (cs.size - 1)
    let maxTag := cs.foldl (fun m a => match a with | .ctor i _ => max m i.cidx | _ => m) 0
    let mut tbl := #[]
    for t in [0:maxTag + 1] do
      let k := (cs.findIdx? fun | .ctor i _ => i.cidx == t | _ => false).getD dflt
      tbl := tbl.push (base + k)
    let mut acc : Array I := tag.push (.brTable tbl (base + dflt))
    for h : k in [0:cs.size] do
      acc := #[.block (base + k) acc] ++ (← emitBody cs[k].body).push .unreach
    return acc
  | .ret a => return #[← getArg a, .ret]
  | .jmp j ys => do
    let ls := (← get).jps.getD j.idx #[]
    let vs ← ys.mapM getArg
    -- a number that does not fit would only fail at run time here, so it is reported now
    if vs.any (· matches .unreach) then
      let me := (← read).self
      modifyThe St fun s => { s with missing := s.missing.push ("(big number in a join point)", me) }
    return vs ++ (ls.reverse.map .lset) ++ #[.br (j.idx + 10)]
  | .unreachable => return #[.unreach]

def compileFn (n : Name) : M Unit := do
  match ← getDecl? n with
  | some d@(.fdecl f xs _ body _) =>
    let ps := paramsOf d
    let mut st0 : FnSt := { nParams := ps.size }
    for h : i in [0:ps.size] do
      st0 := { st0 with vars := st0.vars.insert ps[i].x.idx i, tys := st0.tys.insert ps[i].x.idx ps[i].ty }
    let (code, st) ← (emitBody body |>.run { self := f, params := xs }).run st0
    modify fun s => { s with fns := s.fns.push {
      name := f, ty := fnTyOf d, locals := st.locals, body := #[.loop 1 code, .unreach] } }
  | _ => modify fun s => { s with missing := s.missing.push (s!"body of {n}", n) }

/-- The entry point that closures use: it reads all arguments from memory. -/
def compileTramp (n : Name) : M Unit := do
  let some d ← getDecl? n | return
  let mut body := #[]
  let mut i := 0
  for p in d.params do
    unless p.ty.isVoid do body := body ++ #[.lget 0, .mem 0x28 2 (4 * i)]
    i := i + 1
  modify fun s => { s with fns := s.fns.push {
    name := n ++ `tramp, ty := { params := #[.i32], res := some .i32 }, locals := #[], body := body ++ #[.call n, .ret, .unreach] } }

partial def refsBody (acc : Array Name) : FnBody → Array Name
  | .vdecl _ _ (.fap c _) k | .vdecl _ _ (.pap c _) k => refsBody (acc.push c) k
  | .jdecl _ _ v k => refsBody (refsBody acc v) k
  | .case _ _ _ cs => cs.foldl (fun a c => refsBody a c.body) acc
  | b => if b.isTerminal then acc else refsBody acc b.body

/-- Order the constants so that each one is initialised after the ones it reads. -/
partial def visitConst (n : Name) (seen : NameSet) (out : Array Name) : M (NameSet × Array Name) := do
  if seen.contains n then return (seen, out)
  let mut seen := seen.insert n
  let mut out := out
  match ← getDecl? n with
  | some (.fdecl (xs := xs) (body := b) ..) =>
    for r in refsBody #[] b do
      let (s, o) ← visitConst ((overrides r).getD r) seen out
      seen := s; out := o
    if xs.isEmpty && (← get).gmap.contains n then out := out.push n
  | _ => pure ()
  return (seen, out)

partial def drain : M Unit := do
  let w := (← get).work
  if w.isEmpty then return
  modify fun s => { s with work := #[] }
  for n in w do compileFn n
  drain

def compile (env : Environment) (roots : Array (String × Name)) : Except String (Bytes × String) := Id.run do
  let ((), st) := (do
    for (_, r) in roots do request r
    request `Rt.persist
    drain
    let mut k := 0
    while k < (← get).table.size do
      let some (n, _) := (← get).tmap.toArray.find? (·.2 == k + 1) | break
      compileTramp n
      drain
      k := k + 1
    -- one function initialises all constants in dependency order
    let mut seen : NameSet := {}
    let mut out := #[]
    for (_, r) in roots do
      let (s, o) ← visitConst r seen out
      seen := s; out := o
    let mut body : Array I := #[]
    for c in out do
      let some i := (← get).gmap[c]? | continue
      let some d ← getDecl? c | continue
      body := body ++ #[.call c, .gset i]
      if d.resultType.isObj then body := body ++ #[.gget i, .call `Rt.persist, .op #[0x1A]]
    modify fun s => { s with fns := s.fns.push {
      name := `_constants, ty := { params := #[], res := none }, locals := #[], body := body } }
    : M Unit).run { env }
  unless st.missing.isEmpty do
    let lines := st.missing.toList.map fun (a, b) => s!"  {a}   used by {b}"
    return .error ("missing runtime symbols:\n" ++ "\n".intercalate lines.eraseDups)
  let dataEnd := (dataBase + st.data.size + 15) / 16 * 16
  let stackSize := 1 <<< 20
  let heap := dataEnd + stackSize
  let globals := st.globals.set! 0 { ty := .i32, init := dataEnd.toUInt32 }
  let m : Module := {
    imports := st.imports, fns := st.fns, globals, table := st.table
    exports := roots.push ("constants", `_constants)
    data := #[(64, le .empty heap 4), (dataBase, st.data)]
    memPages := 2048 }
  return .ok (m.encode, s!"{st.fns.size} functions, {st.imports.size} imports, {st.gmap.size} constants, {st.data.size} bytes of literals")

end Wasm
