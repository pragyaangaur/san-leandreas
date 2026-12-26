import SL.Engine.Math
/-!
# Mesh builder

Vertices go straight into linear memory in the layout that the surface shader reads. A vertex has 32 bytes: position (12), packed normal (4), texture position (8), colour (4) and material (4).
-/
open Mem

/-! Engine variables live at fixed addresses below the free lists of the allocator. -/
namespace Cell
def vBase : UInt32 := 80
def vCount : UInt32 := 84
def iBase : UInt32 := 88
def iCount : UInt32 := 92
end Cell

namespace Mat
def plain (rough metal : UInt32) : UInt32 := (rough <<< 8) ||| (metal <<< 16)
def mk (id a b c : UInt32) : UInt32 := id ||| (a <<< 8) ||| (b <<< 16) ||| (c <<< 24)
def road (hw10 kind : UInt32) : UInt32 := mk 1 hw10 kind 0
def walk : UInt32 := 2
def facade (style seed : UInt32) : UInt32 := mk 3 style (seed &&& 255) 0
def roof : UInt32 := 4
def ground : UInt32 := 5
def shop (seed : UInt32) : UInt32 := mk 6 0 (seed &&& 255) 0
def glyph : UInt32 := 7
/-- light source: strength in tenths, share that also glows by day -/
def glow (k day : UInt32) : UInt32 := mk 8 k day 0
def leaf (n seed : UInt32) : UInt32 := mk 9 n (seed &&& 255) 0
def bark : UInt32 := 10
def corr (seed : UInt32) : UInt32 := mk 12 0 (seed &&& 255) 0
def conc : UInt32 := 14
def brick : UInt32 := 15
def wood : UInt32 := 16
def fence : UInt32 := 17
def tile : UInt32 := 18
def paint : UInt32 := 20
def glass : UInt32 := 21
def rubber : UInt32 := 22
def chrome (rough : UInt32) : UInt32 := mk 23 rough 0 0
def head : UInt32 := 24
def tail : UInt32 := 25
def dark : UInt32 := 26
def siren : UInt32 := 27
def plate : UInt32 := 28
end Mat

/-- pack a colour from 0..255 components -/
@[inline] def rgb (r g b : UInt32) : UInt32 := r ||| (g <<< 8) ||| (b <<< 16)
def rgbF (r g b : Float) : UInt32 := rgb (sat r * 255.0).toUInt32 (sat g * 255.0).toUInt32 (sat b * 255.0).toUInt32
def shade (c : UInt32) (k : Float) : UInt32 :=
  let f := fun (s : UInt32) => fmin 255.0 (((c >>> s) &&& 255).toFloat * k)
  rgb (f 0).toUInt32 (f 8).toUInt32 (f 16).toUInt32

namespace B

@[inline] def pk (x : Float) : UInt32 := f2i (clampF x (-1.0) 1.0 * 127.0) &&& 255
@[inline] def packN (x y z : Float) : UInt32 := pk x ||| (pk y <<< 8) ||| (pk z <<< 16)

@[inline] def count : BaseIO UInt32 := load32 Cell.vCount
@[inline] def icount : BaseIO UInt32 := load32 Cell.iCount

def vert (x y z nx ny nz u v : Float) (col mat : UInt32) : BaseIO Unit := do
  let n ← load32 Cell.vCount
  let p := (← load32 Cell.vBase) + n * 32
  storeF32 p x; storeF32 (p + 4) y; storeF32 (p + 8) z
  store32 (p + 12) (packN nx ny nz)
  storeF32 (p + 16) u; storeF32 (p + 20) v
  store32 (p + 24) col; store32 (p + 28) mat
  store32 Cell.vCount (n + 1)

def tri (a b c : UInt32) : BaseIO Unit := do
  let n ← load32 Cell.iCount
  let p := (← load32 Cell.iBase) + n * 4
  store32 p a; store32 (p + 4) b; store32 (p + 8) c
  store32 Cell.iCount (n + 3)

@[inline] def quadIdx (b : UInt32) : BaseIO Unit := do
  tri b (b + 1) (b + 2); tri b (b + 2) (b + 3)

/-- Flat quad with corners in counterclockwise order and texture coordinates from (u0, v0) to (u1, v1). -/
def quadUV (a b c d : V3) (u0 v0 u1 v1 : Float) (col mat : UInt32) : BaseIO Unit := do
  let n := ((b - a).cross (d - a)).norm
  let k ← count
  vert a.x a.y a.z n.x n.y n.z u0 v0 col mat
  vert b.x b.y b.z n.x n.y n.z u1 v0 col mat
  vert c.x c.y c.z n.x n.y n.z u1 v1 col mat
  vert d.x d.y d.z n.x n.y n.z u0 v1 col mat
  quadIdx k
/-- Quad whose texture coordinates are its size in metres. -/
def quad (a b c d : V3) (col mat : UInt32) : BaseIO Unit := quadUV a b c d 0 0 (b - a).len (d - a).len col mat

/-- Horizontal rectangle, facing up, textured with world coordinates. -/
def floorAt (x0 z0 x1 z1 y : Float) (col mat : UInt32) : BaseIO Unit := do
  let k ← count
  vert x0 y z1 0 1 0 x0 z1 col mat
  vert x1 y z1 0 1 0 x1 z1 col mat
  vert x1 y z0 0 1 0 x1 z0 col mat
  vert x0 y z0 0 1 0 x0 z0 col mat
  quadIdx k

/-- Box from its centre on the ground, half sizes and height, turned by `yaw`. Bit 0 of `caps` draws the top and bit 1 the bottom. -/
def box (cx y0 cz hx h hz yaw : Float) (col mat topCol topMat caps : UInt32) : BaseIO Unit := do
  let c := yaw.cos; let s := yaw.sin
  let p := fun (x y z : Float) => (⟨cx + x * c + z * s, y0 + y, cz - x * s + z * c⟩ : V3)
  let v0 := y0; let v1 := y0 + h
  quadUV (p (-hx) 0 hz) (p hx 0 hz) (p hx h hz) (p (-hx) h hz) 0 v0 (2.0 * hx) v1 col mat
  quadUV (p hx 0 hz) (p hx 0 (-hz)) (p hx h (-hz)) (p hx h hz) (2.0 * hx) v0 (2.0 * hx + 2.0 * hz) v1 col mat
  quadUV (p hx 0 (-hz)) (p (-hx) 0 (-hz)) (p (-hx) h (-hz)) (p hx h (-hz)) (2.0 * hx + 2.0 * hz) v0 (4.0 * hx + 2.0 * hz) v1 col mat
  quadUV (p (-hx) 0 (-hz)) (p (-hx) 0 hz) (p (-hx) h hz) (p (-hx) h (-hz)) (4.0 * hx + 2.0 * hz) v0 (4.0 * hx + 4.0 * hz) v1 col mat
  if caps &&& 1 != 0 then quad (p (-hx) h hz) (p hx h hz) (p hx h (-hz)) (p (-hx) h (-hz)) topCol topMat
  if caps &&& 2 != 0 then quad (p (-hx) 0 (-hz)) (p hx 0 (-hz)) (p hx 0 hz) (p (-hx) 0 hz) topCol topMat

@[inline] def bx (cx y0 cz hx h hz : Float) (col mat : UInt32) : BaseIO Unit := box cx y0 cz hx h hz 0 col mat col mat 3

/-- Walls over a closed outline given counterclockwise from above, with wall positions in metres. -/
def walls (pts : Array V3) (y0 y1 : Float) (col mat : UInt32) (smooth : Bool) : BaseIO Unit := do
  let n := pts.size
  let mut u := 0.0
  let mid := (1.0 / n.toFloat) * pts.foldl (· + ·) V3.zero
  for i in [0:n] do
    let a := pts[i]!
    let b := pts[(i + 1) % n]!
    let l := (b - a).len
    if smooth then
      let na := (a - mid).norm; let nb := (b - mid).norm
      let k ← count
      vert a.x y0 a.z na.x 0 na.z u y0 col mat
      vert b.x y0 b.z nb.x 0 nb.z (u + l) y0 col mat
      vert b.x y1 b.z nb.x 0 nb.z (u + l) y1 col mat
      vert a.x y1 a.z na.x 0 na.z u y1 col mat
      quadIdx k
    else
      quadUV ⟨a.x, y0, a.z⟩ ⟨b.x, y0, b.z⟩ ⟨b.x, y1, b.z⟩ ⟨a.x, y1, a.z⟩ u y0 (u + l) y1 col mat
    u := u + l

/-- Flat lid over a convex outline. -/
def lid (pts : Array V3) (y : Float) (col mat : UInt32) : BaseIO Unit := do
  let k ← count
  for p in pts do vert p.x y p.z 0 1 0 p.x p.z col mat
  for i in [2:pts.size] do tri k (k + (i - 1).toUInt32) (k + i.toUInt32)

/-- Upright cylinder or cone. -/
def cyl (cx y0 cz r0 r1 h : Float) (n : Nat) (col mat : UInt32) (cap : Bool) : BaseIO Unit := do
  let k ← count
  let sl := (r0 - r1) / fmax h 0.01
  for i in [0:n + 1] do
    let a := i.toFloat / n.toFloat * 2.0 * pi
    let c := a.cos; let s := -a.sin
    vert (cx + r0 * c) y0 (cz + r0 * s) c sl s (a * r0) y0 col mat
    vert (cx + r1 * c) (y0 + h) (cz + r1 * s) c sl s (a * r0) (y0 + h) col mat
  for i in [0:n] do
    let j := k + (2 * i).toUInt32
    tri j (j + 2) (j + 3); tri j (j + 3) (j + 1)
  if cap then lid ((Array.range n).map fun i => let a := i.toFloat / n.toFloat * 2.0 * pi; ⟨cx + r1 * a.cos, 0, cz - r1 * a.sin⟩) (y0 + h) col mat

/-- Tube between two points -/
def beam (a b : V3) (r : Float) (n : Nat) (col mat : UInt32) : BaseIO Unit := do
  let d := (b - a).norm
  let s := (if d.y.abs > 0.9 then (⟨1, 0, 0⟩ : V3) else V3.up).cross d |>.norm
  let t := d.cross s
  let l := (b - a).len
  let k ← count
  for i in [0:n + 1] do
    let q := i.toFloat / n.toFloat * 2.0 * pi
    let m := q.cos * s + q.sin * t
    let p := a + r * m; let p' := b + r * m
    vert p.x p.y p.z m.x m.y m.z (q * r) 0 col mat
    vert p'.x p'.y p'.z m.x m.y m.z (q * r) l col mat
  for i in [0:n] do
    let j := k + (2 * i).toUInt32
    tri j (j + 2) (j + 3); tri j (j + 3) (j + 1)

/-- Smooth surface over a grid of points. The material of cell (i, j) comes from `f i j`, because flat values are taken from the last corner of each triangle. Texture x and colour are free for the caller. -/
def grid (nu nv : Nat) (pos : Nat → Nat → V3) (f : Nat → Nat → (UInt32 × UInt32 × Float)) (flip : Bool) : BaseIO Unit := do
  let k ← count
  let w := nv + 1
  for i in [0:nu + 1] do
    for j in [0:w] do
      let p := pos i j
      let a := pos (if i == 0 then 0 else i - 1) j
      let b := pos (if i == nu then nu else i + 1) j
      let c := pos i (if j == 0 then 0 else j - 1)
      let d := pos i (if j == nv then nv else j + 1)
      let n := ((b - a).cross (d - c)).norm
      let n := if flip then -n else n
      let (col, mat, u) := f i j
      vert p.x p.y p.z n.x n.y n.z u (j.toFloat) col mat
  for i in [0:nu] do
    for j in [0:nv] do
      let a := k + (i * w + j).toUInt32
      let b := a + w.toUInt32
      if flip then
        tri (a + 1) (b + 1) a
        tri (b + 1) b a
      else
        tri (b + 1) (a + 1) a
        tri b (b + 1) a

/-- Ball made of latitude rings, squashed by `s`. -/
def ball (c s : V3) (n : Nat) (col mat : UInt32) : BaseIO Unit := do
  let k ← count
  let m := n * 2
  for i in [0:n + 1] do
    let t := i.toFloat / n.toFloat * pi
    for j in [0:m + 1] do
      let a := j.toFloat / m.toFloat * 2.0 * pi
      let d : V3 := ⟨t.sin * a.cos, t.cos, -(t.sin * a.sin)⟩
      let nn := (⟨d.x / s.x, d.y / s.y, d.z / s.z⟩ : V3).norm
      vert (c.x + d.x * s.x) (c.y + d.y * s.y) (c.z + d.z * s.z) nn.x nn.y nn.z (j.toFloat / m.toFloat) (i.toFloat / n.toFloat) col mat
  for i in [0:n] do
    for j in [0:m] do
      let a := k + (i * (m + 1) + j).toUInt32
      let b := a + (m + 1).toUInt32
      tri a b (b + 1); tri a (b + 1) (a + 1)

/-- Text made of glyph quads. `o` is the lower left corner, `r` and `u` are unit directions and `h` is the letter height. `adv` holds the glyph widths. -/
def text (adv : UInt32) (s : String) (o r u : V3) (h : Float) (face col mat : UInt32) : BaseIO Unit := do
  let mut x := 0.0
  let sc := h * 1.4
  for i in [0:s.utf8ByteSize] do
    let c ← Root.strByte s i.toUInt32
    let k := (if c ≥ 32 && c < 128 then c - 32 else 31) + face * 96
    let w ← loadF32 (adv + k * 4)
    if c != 32 then
      let gx := (k &&& 15).toFloat / 16.0; let gy := (k >>> 4).toFloat / 12.0
      let e := 0.0039
      let p := o + (x - 0.125) * sc * r + (-0.28 * sc) * u
      let n := r.cross u
      let q ← count
      let a := p; let b := p + sc * r; let cc := b + sc * u; let d := a + sc * u
      vert a.x a.y a.z n.x n.y n.z (gx + e) (gy + 1.0 / 12.0 - e) col mat
      vert b.x b.y b.z n.x n.y n.z (gx + 0.0625 - e) (gy + 1.0 / 12.0 - e) col mat
      vert cc.x cc.y cc.z n.x n.y n.z (gx + 0.0625 - e) (gy + e) col mat
      vert d.x d.y d.z n.x n.y n.z (gx + e) (gy + e) col mat
      quadIdx q
    x := x + w
def textW (adv : UInt32) (s : String) (h : Float) (face : UInt32) : BaseIO Float := do
  let mut x := 0.0
  for i in [0:s.utf8ByteSize] do
    let c ← Root.strByte s i.toUInt32
    x := x + (← loadF32 (adv + ((if c ≥ 32 && c < 128 then c - 32 else 31) + face * 96) * 4))
  return x * h * 1.4

end B

/-- A mesh on the GPU: vertex array, index count and first index. -/
structure Mesh where
  vao : UInt32
  count : UInt32
  inst : UInt32
  deriving Inhabited

namespace Mesh
def stride : UInt32 := 128

def attribs (vb : UInt32) : BaseIO Unit := do
  GL.attrib vb 0 3 0 32 0 0
  GL.attrib vb 1 4 1 32 12 0
  GL.attrib vb 2 2 0 32 16 0
  GL.attrib vb 3 4 2 32 24 0
  GL.attrib vb 4 4 3 32 28 0

/-- Start a new mesh in the shared build buffers. -/
def start : BaseIO Unit := do store32 Cell.vCount 0; store32 Cell.iCount 0

/-- Send the build buffers to the GPU. With `inst` the mesh also gets a per instance buffer. -/
def finish (inst : Bool) : BaseIO Mesh := do
  let vao ← GL.vao
  let vb ← GL.buffer
  let ib ← GL.buffer
  GL.bufData vb 0 (← load32 Cell.vBase) ((← B.count) * 32) 0
  GL.bufData ib 1 (← load32 Cell.iBase) ((← B.icount) * 4) 0
  GL.bindVao vao
  attribs vb
  let mut ins := 0
  if inst then
    ins ← GL.buffer
    for i in [0:8] do GL.attrib ins (5 + i.toUInt32) 4 0 stride (i.toUInt32 * 16) 1
  GL.elemBuf ib
  GL.bindVao 0
  return ⟨vao, ← B.icount, ins⟩
end Mesh
