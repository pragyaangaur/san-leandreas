import SL.Engine.GL
/-! # Vectors, matrices and noise -/

structure V3 where
  x : Float
  y : Float
  z : Float
  deriving Inhabited

namespace V3
@[inline] def add (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
@[inline] def sub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
@[inline] def smul (k : Float) (a : V3) : V3 := ⟨k * a.x, k * a.y, k * a.z⟩
@[inline] def dot (a b : V3) : Float := a.x * b.x + a.y * b.y + a.z * b.z
@[inline] def cross (a b : V3) : V3 := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
@[inline] def len (a : V3) : Float := (dot a a).sqrt
@[inline] def len2 (a : V3) : Float := a.x * a.x + a.z * a.z
@[inline] def norm (a : V3) : V3 := let l := 1.0 / fmax a.len 1e-9; ⟨a.x * l, a.y * l, a.z * l⟩
@[inline] def neg (a : V3) : V3 := ⟨-a.x, -a.y, -a.z⟩
@[inline] def lerp (a b : V3) (t : Float) : V3 := ⟨a.x + (b.x - a.x) * t, a.y + (b.y - a.y) * t, a.z + (b.z - a.z) * t⟩
@[inline] def mul (a b : V3) : V3 := ⟨a.x * b.x, a.y * b.y, a.z * b.z⟩
def zero : V3 := ⟨0, 0, 0⟩
def up : V3 := ⟨0, 1, 0⟩
end V3
@[inline] instance : Add V3 := ⟨V3.add⟩
@[inline] instance : Sub V3 := ⟨V3.sub⟩
@[inline] instance : Neg V3 := ⟨V3.neg⟩
@[inline] instance : HMul Float V3 V3 := ⟨V3.smul⟩
@[inline] instance : HSMul Float V3 V3 := ⟨V3.smul⟩

def pi : Float := 3.14159265358979
@[inline] def clampF (x a b : Float) : Float := fmin (fmax x a) b
@[inline] def sat (x : Float) : Float := fmin (fmax x 0.0) 1.0
@[inline] def lerpF (a b t : Float) : Float := a + (b - a) * t
@[inline] def smoothF (a b x : Float) : Float := let t := sat ((x - a) / (b - a)); t * t * (3.0 - 2.0 * t)
@[inline] def fractF (x : Float) : Float := x - x.floor
@[inline] def modF (x m : Float) : Float := x - m * (x / m).floor
@[inline] def signF (x : Float) : Float := if x < 0 then -1.0 else 1.0
/-- wrap an angle to (-pi, pi] -/
@[inline] def wrapA (a : Float) : Float := a - 2.0 * pi * ((a + pi) / (2.0 * pi)).floor
/-- exponential approach that does not depend on the frame rate -/
@[inline] def damp (a b rate dt : Float) : Float := b + (a - b) * Float.exp (-(rate * dt))
def dampV (a b : V3) (rate dt : Float) : V3 := let k := 1.0 - Float.exp (-(rate * dt)); a.lerp b k
def dampA (a b rate dt : Float) : Float := a + wrapA (b - a) * (1.0 - Float.exp (-(rate * dt)))
/-- move towards a target at a bounded speed -/
@[inline] def approach (a b d : Float) : Float := if a < b then fmin (a + d) b else fmax (a - d) b

/-- A unit quaternion. -/
structure Quat where
  x : Float
  y : Float
  z : Float
  w : Float
  deriving Inhabited

namespace Quat
def one : Quat := ⟨0, 0, 0, 1⟩
def mul (a b : Quat) : Quat :=
  ⟨a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y, a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w, a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z⟩
def norm (a : Quat) : Quat :=
  let l := 1.0 / fmax (a.x * a.x + a.y * a.y + a.z * a.z + a.w * a.w).sqrt 1e-9
  ⟨a.x * l, a.y * l, a.z * l, a.w * l⟩
@[inline] def rot (q : Quat) (v : V3) : V3 :=
  let tx := 2.0 * (q.y * v.z - q.z * v.y)
  let ty := 2.0 * (q.z * v.x - q.x * v.z)
  let tz := 2.0 * (q.x * v.y - q.y * v.x)
  ⟨v.x + q.w * tx + q.y * tz - q.z * ty, v.y + q.w * ty + q.z * tx - q.x * tz, v.z + q.w * tz + q.x * ty - q.y * tx⟩
@[inline] def conj (q : Quat) : Quat := ⟨-q.x, -q.y, -q.z, q.w⟩
def yaw (a : Float) : Quat := ⟨0, (a * 0.5).sin, 0, (a * 0.5).cos⟩
def axis (n : V3) (a : Float) : Quat := let s := (a * 0.5).sin; ⟨n.x * s, n.y * s, n.z * s, (a * 0.5).cos⟩
/-- advance by an angular velocity in world space -/
def integrate (q : Quat) (w : V3) (dt : Float) : Quat :=
  let h := 0.5 * dt
  let d := mul ⟨w.x * h, w.y * h, w.z * h, 0⟩ q
  norm ⟨q.x + d.x, q.y + d.y, q.z + d.z, q.w + d.w⟩
end Quat

/-! ## Hash based random numbers -/

@[inline] def hashU (n : UInt32) : UInt32 :=
  let n := (n ^^^ (n >>> 16)) * 0x7feb352d
  let n := (n ^^^ (n >>> 15)) * 0x846ca68b
  n ^^^ (n >>> 16)
@[inline] def hash2 (a b : UInt32) : UInt32 := hashU (a * 0x9E3779B1 + hashU (b + 0x85EBCA77))
-- 2^-32. It has a name because its digits do not fit in a small number, and the compiler may otherwise pass them around at run time.
@[noinline] def tiny : Float := 2.3283064365386963e-10
/-- random number in [0, 1) from two integers -/
@[inline] def rnd (a b : UInt32) : Float := (hash2 a b).toFloat * tiny
@[inline] def rndR (a b : UInt32) (lo hi : Float) : Float := lo + (hi - lo) * rnd a b
@[inline] def rndI (a b n : UInt32) : UInt32 := (rnd a b * n.toFloat).toUInt32

def vnoise (x y : Float) : Float :=
  let ix := x.floor; let iy := y.floor
  let fx := x - ix; let fy := y - iy
  let ux := fx * fx * (3.0 - 2.0 * fx); let uy := fy * fy * (3.0 - 2.0 * fy)
  let a := f2i ix; let b := f2i iy
  let h := fun (p q : UInt32) => rnd (p + 5381) (q * 7919 + 77)
  lerpF (lerpF (h a b) (h (a + 1) b) ux) (lerpF (h a (b + 1)) (h (a + 1) (b + 1)) ux) uy

def fbm (x y : Float) : Float :=
  0.5 * vnoise x y + 0.25 * vnoise (x * 2.03 + 17.0) (y * 2.03) + 0.125 * vnoise (x * 4.1) (y * 4.1 + 31.0) + 0.0625 * vnoise (x * 8.3 + 5.0) (y * 8.3)

/-! ## 4 by 4 matrices in linear memory, column major, 32 bit floats -/
namespace M4
open Mem

@[inline] def set (p i : UInt32) (x : Float) : BaseIO Unit := storeF32 (p + i * 4) x
@[inline] def get (p i : UInt32) : BaseIO Float := loadF32 (p + i * 4)

def alloc : BaseIO UInt32 := Root.rawAlloc 64

partial def mulGo (d a b i : UInt32) : BaseIO Unit := do
  if i < 16 then
    let r := i &&& 3; let c := i &&& 12
    let x := (← get a r) * (← get b c) + (← get a (r + 4)) * (← get b (c + 1)) + (← get a (r + 8)) * (← get b (c + 2)) + (← get a (r + 12)) * (← get b (c + 3))
    set d i x
    mulGo d a b (i + 1)
def mul (d a b : UInt32) : BaseIO Unit := mulGo d a b 0

def persp (p : UInt32) (fovy aspect near far : Float) : BaseIO Unit := do
  Mem.fill p 0 64
  let f := 1.0 / (fovy * 0.5).tan
  set p 0 (f / aspect); set p 5 f
  set p 10 ((far + near) / (near - far)); set p 11 (-1.0)
  set p 14 (2.0 * far * near / (near - far))

def ortho (p : UInt32) (w h near far : Float) : BaseIO Unit := do
  Mem.fill p 0 64
  set p 0 (1.0 / w); set p 5 (1.0 / h); set p 10 (-2.0 / (far - near))
  set p 14 (-(far + near) / (far - near)); set p 15 1.0

/-- view matrix from an eye and an orthonormal basis (right, up, back) -/
def view (p : UInt32) (eye r u b : V3) : BaseIO Unit := do
  set p 0 r.x; set p 4 r.y; set p 8 r.z; set p 12 (-(r.dot eye))
  set p 1 u.x; set p 5 u.y; set p 9 u.z; set p 13 (-(u.dot eye))
  set p 2 b.x; set p 6 b.y; set p 10 b.z; set p 14 (-(b.dot eye))
  set p 3 0.0; set p 7 0.0; set p 11 0.0; set p 15 1.0

end M4
