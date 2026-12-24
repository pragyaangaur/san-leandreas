import Lean
/-!
# A typed shader language inside Lean

A shader is an ordinary Lean value. `E t` is a GPU expression of type `t`, and Lean's own type checker rejects a sum of a matrix and a vector. The `Sh` monad records statements. `glsl%` runs a shader at compile time and leaves only the final source text in the program.
-/
set_option linter.constructorNameAsVariable false
namespace Sh

inductive Ty where
  | f | i | u | b | v2 | v3 | v4 | m3 | m4 | s2 | s2a | sh | s3 | iv2 | void
  deriving BEq

def Ty.glsl : Ty → String
  | f => "float" | i => "int" | u => "uint" | b => "bool" | v2 => "vec2" | v3 => "vec3" | v4 => "vec4"
  | m3 => "mat3" | m4 => "mat4" | s2 => "sampler2D" | s2a => "sampler2DArray" | sh => "sampler2DArrayShadow"
  | s3 => "sampler3D" | iv2 => "ivec2" | void => "void"

/-- A global definition with everything it depends on. -/
inductive Def where
  | mk (name code : String) (deps : Array Def)
  deriving Inhabited

def Def.name : Def → String | mk n _ _ => n

def mergeDefs (a b : Array Def) : Array Def :=
  if b.isEmpty then a else if a.isEmpty then b
  else b.foldl (fun a d => if a.any (·.name == d.name) then a else a.push d) a

structure E (t : Ty) where
  s : String
  d : Array Def := #[]
  deriving Inhabited

/-- A float literal with seven significant digits. -/
partial def fmt (x : Float) : String :=
  if x == 0 then "0.0" else if x < 0 then "(-" ++ fmt (-x) ++ ")"
  else if x == x.floor && x < 100000 then s!"{x.toUInt64}.0"
  else
    let rec go (y : Float) (k : Int) (fuel : Nat) : Float × Int :=
      match fuel with
      | 0 => (y, k)
      | n + 1 => if y < 1e6 then go (y * 10) (k - 1) n else if y ≥ 1e7 then go (y / 10) (k + 1) n else (y, k)
    let (m, k) := go x 0 60
    s!"{(m + 0.5).toUInt64}e{k}"

def lit (t : Ty) (x : Float) : E t :=
  match t with
  | .f => { s := fmt x }
  | .i => { s := if x < 0 then s!"(-{(-x).toUInt64})" else s!"{x.toUInt64}" }
  | .u => { s := s!"{x.toUInt64}u" }
  | t => { s := s!"{t.glsl}({fmt x})" }

instance {t} : OfScientific (E t) := ⟨fun m s e => lit t (OfScientific.ofScientific m s e)⟩
instance {t n} : OfNat (E t) n := ⟨lit t n.toFloat⟩
instance {t} : Coe Float (E t) := ⟨lit t⟩

def op2 {a b r : Ty} (o : String) (x : E a) (y : E b) : E r := { s := s!"({x.s} {o} {y.s})", d := mergeDefs x.d y.d }
def call {r : Ty} (f : String) (xs : List (String × Array Def)) : E r :=
  { s := s!"{f}({", ".intercalate (xs.map (·.1))})", d := xs.foldl (fun a x => mergeDefs a x.2) #[] }
def E.a {t} (x : E t) : String × Array Def := (x.s, x.d)

instance {t} : HAdd (E t) (E t) (E t) := ⟨op2 "+"⟩
instance {t} : HSub (E t) (E t) (E t) := ⟨op2 "-"⟩
instance {t} : HMul (E t) (E t) (E t) := ⟨op2 "*"⟩
instance {t} : HDiv (E t) (E t) (E t) := ⟨op2 "/"⟩
instance {t} : Add (E t) := ⟨op2 "+"⟩
instance {t} : Sub (E t) := ⟨op2 "-"⟩
instance {t} : Mul (E t) := ⟨op2 "*"⟩
instance {t} : Div (E t) := ⟨op2 "/"⟩
instance {t} : Neg (E t) := ⟨fun x => { x with s := s!"(-{x.s})" }⟩
instance {t} : HAdd (E t) (E .f) (E t) := ⟨op2 "+"⟩
instance {t} : HSub (E t) (E .f) (E t) := ⟨op2 "-"⟩
instance {t} : HMul (E t) (E .f) (E t) := ⟨op2 "*"⟩
instance {t} : HDiv (E t) (E .f) (E t) := ⟨op2 "/"⟩
instance {t} : HAdd (E .f) (E t) (E t) := ⟨op2 "+"⟩
instance {t} : HSub (E .f) (E t) (E t) := ⟨op2 "-"⟩
instance {t} : HMul (E .f) (E t) (E t) := ⟨op2 "*"⟩
instance {t} : HDiv (E .f) (E t) (E t) := ⟨op2 "/"⟩
instance {t} : HAdd (E t) Float (E t) := ⟨fun x y => op2 "+" x (lit .f y)⟩
instance {t} : HSub (E t) Float (E t) := ⟨fun x y => op2 "-" x (lit .f y)⟩
instance {t} : HMul (E t) Float (E t) := ⟨fun x y => op2 "*" x (lit .f y)⟩
instance {t} : HDiv (E t) Float (E t) := ⟨fun x y => op2 "/" x (lit .f y)⟩
instance {t} : HAdd Float (E t) (E t) := ⟨fun x y => op2 "+" (lit .f x) y⟩
instance {t} : HSub Float (E t) (E t) := ⟨fun x y => op2 "-" (lit .f x) y⟩
instance {t} : HMul Float (E t) (E t) := ⟨fun x y => op2 "*" (lit .f x) y⟩
instance {t} : HDiv Float (E t) (E t) := ⟨fun x y => op2 "/" (lit .f x) y⟩
instance : HMul (E .m4) (E .v4) (E .v4) := ⟨op2 "*"⟩
instance : HMul (E .m3) (E .v3) (E .v3) := ⟨op2 "*"⟩

section Swizzle
variable {t : Ty}
def sw {r : Ty} (n : String) (x : E t) : E r := { x with s := s!"{x.s}.{n}" }
def E.x : E t → E .f := sw "x"
def E.y : E t → E .f := sw "y"
def E.z : E t → E .f := sw "z"
def E.w : E t → E .f := sw "w"
def E.xy : E t → E .v2 := sw "xy"
def E.yx : E t → E .v2 := sw "yx"
def E.xz : E t → E .v2 := sw "xz"
def E.yz : E t → E .v2 := sw "yz"
def E.zw : E t → E .v2 := sw "zw"
def E.xyz : E t → E .v3 := sw "xyz"
def E.yzx : E t → E .v3 := sw "yzx"
def E.yzw : E t → E .v3 := sw "yzw"
def E.zxy : E t → E .v3 := sw "zxy"
def E.yxz : E t → E .v3 := sw "yxz"
def E.xyx : E t → E .v3 := sw "xyx"
def E.yyx : E t → E .v3 := sw "yyx"
def E.xxx : E t → E .v3 := sw "xxx"
def E.xx : E t → E .v2 := sw "xx"
def E.yy : E t → E .v2 := sw "yy"
end Swizzle

def vec2 (x y : E .f) : E .v2 := call "vec2" [x.a, y.a]
def vec3 (x y z : E .f) : E .v3 := call "vec3" [x.a, y.a, z.a]
def vec4 (x y z w : E .f) : E .v4 := call "vec4" [x.a, y.a, z.a, w.a]
def v2z (p : E .v2) (z : E .f) : E .v3 := call "vec3" [p.a, z.a]
def v3w (p : E .v3) (w : E .f) : E .v4 := call "vec4" [p.a, w.a]
def v22 (p q : E .v2) : E .v4 := call "vec4" [p.a, q.a]
def spl (x : E .f) : E .v3 := call "vec3" [x.a]
def mat3 (a b c : E .v3) : E .m3 := call "mat3" [a.a, b.a, c.a]
def toF {t} (x : E t) : E .f := call "float" [x.a]
def toI {t} (x : E t) : E .i := call "int" [x.a]
def toU {t} (x : E t) : E .u := call "uint" [x.a]
def ivec2 {t} (x : E t) : E .iv2 := call "ivec2" [x.a]

section Builtins
variable {t : Ty}
def f1 (n : String) (x : E t) : E t := call n [x.a]
def sin : E t → E t := f1 "sin"
def cos : E t → E t := f1 "cos"
def exp : E t → E t := f1 "exp"
def exp2 : E t → E t := f1 "exp2"
def log2 : E t → E t := f1 "log2"
def log : E t → E t := f1 "log"
def sqrt : E t → E t := f1 "sqrt"
def abs : E t → E t := f1 "abs"
def floor : E t → E t := f1 "floor"
def fract : E t → E t := f1 "fract"
def sign : E t → E t := f1 "sign"
def fwidth : E t → E t := f1 "fwidth"
def dFdx : E t → E t := f1 "dFdx"
def dFdy : E t → E t := f1 "dFdy"
def acos : E t → E t := f1 "acos"
def normalize : E t → E t := f1 "normalize"
def transpose : E t → E t := f1 "transpose"
def length (x : E t) : E .f := call "length" [x.a]
def dot (x y : E t) : E .f := call "dot" [x.a, y.a]
def distance (x y : E t) : E .f := call "distance" [x.a, y.a]
def atan2 (y x : E .f) : E .f := call "atan" [y.a, x.a]
def cross (x y : E .v3) : E .v3 := call "cross" [x.a, y.a]
def reflect (x y : E .v3) : E .v3 := call "reflect" [x.a, y.a]
def min (x y : E t) : E t := call "min" [x.a, y.a]
def max (x y : E t) : E t := call "max" [x.a, y.a]
def mod (x : E t) (y : E .f) : E t := call "mod" [x.a, y.a]
def pow (x y : E t) : E t := call "pow" [x.a, y.a]
def clamp (x a b : E t) : E t := call "clamp" [x.a, a.a, b.a]
def sat (x : E t) : E t := clamp x 0 1
def mix (x y : E t) (k : E .f) : E t := call "mix" [x.a, y.a, k.a]
def mixv (x y k : E t) : E t := call "mix" [x.a, y.a, k.a]
def step (e x : E t) : E t := call "step" [e.a, x.a]
def smooth (a b : E .f) (x : E t) : E t := call "smoothstep" [a.a, b.a, x.a]
def tex (s : E .s2) (uv : E .v2) : E .v4 := call "texture" [s.a, uv.a]
def texL (s : E .s2) (uv : E .v2) (l : E .f) : E .v4 := call "textureLod" [s.a, uv.a, l.a]
def tex3 (s : E .s3) (p : E .v3) : E .v4 := call "textureLod" [s.a, p.a, ("0.0", #[])]
def texSh (s : E .sh) (p : E .v4) : E .f := call "texture" [s.a, p.a]
def fetch (s : E .s2) (p : E .iv2) : E .v4 := call "texelFetch" [s.a, p.a, ("0", #[])]
def texSize (s : E .s2) : E .v2 := { s := s!"vec2(textureSize({s.s}, 0))", d := s.d }
def sel (c : E .b) (x y : E t) : E t := { s := s!"({c.s} ? {x.s} : {y.s})", d := mergeDefs c.d (mergeDefs x.d y.d) }
def lt (x y : E t) : E .b := op2 "<" x y
def gt (x y : E t) : E .b := op2 ">" x y
def eq (x y : E t) : E .b := op2 "==" x y
end Builtins

infix:50 " <. " => lt
infix:50 " >. " => gt
infix:50 " ==. " => eq
def and (x y : E .b) : E .b := op2 "&&" x y
def or (x y : E .b) : E .b := op2 "||" x y
def not (x : E .b) : E .b := { x with s := s!"(!{x.s})" }
infixl:35 " &&. " => and
infixl:30 " ||. " => or

/-! ## Statements -/

structure St where
  code : Array String := #[]
  deps : Array Def := #[]
  n : Nat := 0

abbrev Sh := StateM St

def emit (l : String) (d : Array Def := #[]) : Sh Unit :=
  modify fun s => { s with code := s.code.push l, deps := mergeDefs s.deps d }

/-- Store an expression in a local variable. The result can also be assigned to. -/
def v {t : Ty} (e : E t) : Sh (E t) := do
  let n := (← get).n
  modify fun s => { s with n := n + 1 }
  emit s!"{t.glsl} x{n} = {e.s};" e.d
  return { s := s!"x{n}" }

def assign {t : Ty} (x y : E t) : Sh Unit := emit s!"{x.s} = {y.s};" (mergeDefs x.d y.d)
def assignOp {t r : Ty} (o : String) (x : E t) (y : E r) : Sh Unit := emit s!"{x.s} {o}= {y.s};" (mergeDefs x.d y.d)
infix:20 " ≔ " => assign
infix:20 " +≔ " => assignOp "+"
infix:20 " -≔ " => assignOp "-"
infix:20 " *≔ " => assignOp "*"

def iff (c : E .b) (b : Sh Unit) : Sh Unit := do emit s!"if ({c.s}) \{" c.d; b; emit "}"
def ifel (c : E .b) (a b : Sh Unit) : Sh Unit := do emit s!"if ({c.s}) \{" c.d; a; emit "} else {"; b; emit "}"
def forN (n : Nat) (b : E .i → Sh Unit) : Sh Unit := do
  let k := (← get).n
  modify fun s => { s with n := k + 1 }
  emit s!"for (int i{k} = 0; i{k} < {n}; i{k}++) \{"
  b { s := s!"i{k}" }
  emit "}"
def brk : Sh Unit := emit "break;"
def discard : Sh Unit := emit "discard;"
def ret {t : Ty} (e : E t) : Sh Unit := emit s!"return {e.s};" e.d

/-! ## Functions -/

def mkFn (name : String) (ps : List (Ty × String)) (r : Ty) (body : Sh (E r)) : Def :=
  let (e, st) := (do let e ← body; emit s!"return {e.s};" e.d; pure e : Sh (E r)).run {}
  let _ := e
  let args := ", ".intercalate (ps.map fun (t, n) => s!"{t.glsl} {n}")
  .mk name (s!"{r.glsl} {name}({args}) \{\n" ++ "\n".intercalate st.code.toList ++ "\n}\n") st.deps

structure Fn1 (a r : Ty) where d : Def
structure Fn2 (a b r : Ty) where d : Def
structure Fn3 (a b c r : Ty) where d : Def
structure Fn4 (a b c e r : Ty) where d : Def

variable {a b c e r : Ty}
def ap (d : Def) (xs : List (String × Array Def)) : E r :=
  let x : E r := call d.name xs
  { x with d := mergeDefs x.d #[d] }
instance : CoeFun (Fn1 a r) fun _ => E a → E r := ⟨fun f x => ap f.d [x.a]⟩
instance : CoeFun (Fn2 a b r) fun _ => E a → E b → E r := ⟨fun f x y => ap f.d [x.a, y.a]⟩
instance : CoeFun (Fn3 a b c r) fun _ => E a → E b → E c → E r := ⟨fun f x y z => ap f.d [x.a, y.a, z.a]⟩
instance : CoeFun (Fn4 a b c e r) fun _ => E a → E b → E c → E e → E r := ⟨fun f x y z w => ap f.d [x.a, y.a, z.a, w.a]⟩

def fn1 (n : String) (f : E a → Sh (E r)) : Fn1 a r := ⟨mkFn n [(a, "a")] r (f { s := "a" })⟩
def fn2 (n : String) (f : E a → E b → Sh (E r)) : Fn2 a b r := ⟨mkFn n [(a, "a"), (b, "b")] r (f { s := "a" } { s := "b" })⟩
def fn3 (n : String) (f : E a → E b → E c → Sh (E r)) : Fn3 a b c r :=
  ⟨mkFn n [(a, "a"), (b, "b"), (c, "c")] r (f { s := "a" } { s := "b" } { s := "c" })⟩
def fn4 (n : String) (f : E a → E b → E c → E e → Sh (E r)) : Fn4 a b c e r :=
  ⟨mkFn n [(a, "a"), (b, "b"), (c, "c"), (e, "e")] r (f { s := "a" } { s := "b" } { s := "c" } { s := "e" })⟩

/-! ## Inputs and outputs -/

def global (t : Ty) (n decl : String) : E t := { s := n, d := #[.mk n decl #[]] }
def uni (t : Ty) (n : String) : E t := global t n s!"uniform {t.glsl} {n};\n"
def samp (n : String) : E .s2 := uni .s2 n
def attr (l : Nat) (t : Ty) (n : String) : E t := global t n s!"layout(location={l}) in {t.glsl} {n};\n"
def outp (l : Nat) (t : Ty) (n : String) : E t := global t n s!"layout(location={l}) out {t.glsl} {n};\n"
def vOut (t : Ty) (n : String) : E t := global t n s!"out {t.glsl} {n};\n"
def vIn (t : Ty) (n : String) : E t := global t n s!"in {t.glsl} {n};\n"
def fOut (t : Ty) (n : String) : E t := global t n s!"flat out {t.glsl} {n};\n"
def fIn (t : Ty) (n : String) : E t := global t n s!"flat in {t.glsl} {n};\n"
def glPosition : E .v4 := { s := "gl_Position" }
def fragCoord : E .v4 := { s := "gl_FragCoord" }
def vertexID : E .i := { s := "gl_VertexID" }
def frontFacing : E .b := { s := "gl_FrontFacing" }

partial def writeDefs (ds : Array Def) (acc : Array String × String) : Array String × String :=
  ds.foldl (init := acc) fun acc d =>
    match d with
    | .mk n code deps => if acc.1.contains n then acc else
      let (seen, out) := writeDefs deps (acc.1.push n, acc.2)
      (seen, out ++ code)

def shader (m : Sh Unit) : String :=
  let (_, st) := m.run {}
  let head := "#version 300 es\nprecision highp float;\nprecision highp int;\nprecision highp sampler2DArray;\nprecision highp sampler2DArrayShadow;\nprecision highp sampler3D;\n"
  let (_, defs) := writeDefs st.deps (#[], "")
  head ++ defs ++ "void main() {\n" ++ "\n".intercalate st.code.toList ++ "\n}\n"

/-! ## Evaluation at compile time -/
open Lean Elab Term Meta in
/-- `glsl% s` runs the shader `s` during compilation and yields its GLSL text as a literal. -/
elab "glsl% " t:term : term => do
  let e ← elabTermEnsuringType t (mkApp (mkConst ``Sh) (mkConst ``Unit))
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (mkApp (mkConst ``shader) e)
  let s ← unsafe evalExpr String (mkConst ``String) e
  return mkStrLit s

end Sh
