import SL.Shaders.Post
import SL.World.City
import SL.World.Cars
import SL.World.Human
/-!
# Renderer

This file owns the GPU objects and runs the passes of a frame in order. Shader texts are literals that were computed while compiling.
-/
open Mem

structure Progs where
  sky : UInt32
  gStatic : UInt32
  gInst : UInt32
  gPlant : UInt32
  gPed : UInt32
  sStatic : UInt32
  sInst : UInt32
  sPlant : UInt32
  sPed : UInt32
  ao : UInt32
  aoBlur : UInt32
  light : UInt32
  lamp : UInt32
  shaft : UInt32
  sea : UInt32
  puff : UInt32
  rib : UInt32
  taa : UInt32
  down : UInt32
  up : UInt32
  lum : UInt32
  final : UInt32
  ui : UInt32
  deriving Inhabited

/-- screen sized textures and their framebuffers -/
structure Targets where
  w : UInt32 := 0
  h : UInt32 := 0
  g0 : UInt32 := 0
  g1 : UInt32 := 0
  g2 : UInt32 := 0
  g3 : UInt32 := 0
  depth : UInt32 := 0
  fG : UInt32 := 0
  aoA : UInt32 := 0
  fAoA : UInt32 := 0
  aoB : UInt32 := 0
  fAoB : UInt32 := 0
  shaft : UInt32 := 0
  fShaft : UInt32 := 0
  hdrA : UInt32 := 0
  fHdrA : UInt32 := 0
  hdrB : UInt32 := 0
  fHdrB : UInt32 := 0
  hist : Array UInt32 := #[]
  fHist : Array UInt32 := #[]
  /-- bloom chain: texture, framebuffer, width, height -/
  bloom : Array (UInt32 × UInt32 × UInt32 × UInt32) := #[]
  deriving Inhabited

/-- fixed GPU objects -/
structure Gfx where
  pr : Progs
  shadow : UInt32
  fShadow : Array UInt32
  dome : Array UInt32
  fDome : Array UInt32
  lumT : Array UInt32
  fLum : Array UInt32
  empty : UInt32
  black : UInt32
  city : Mesh
  chunks : Array Chunk
  props : Array Mesh
  cars : Array Mesh
  wheel : Mesh
  heli : Mesh
  rotor : Mesh
  blade : Mesh
  peds : Array Mesh
  bones : UInt32
  font : UInt32
  fontAdv : UInt32
  map : UInt32
  lampVao : UInt32
  lampBuf : UInt32
  puffVao : UInt32
  puffBuf : UInt32
  ribVao : UInt32
  ribBuf : UInt32
  uiVao : UInt32
  uiBuf : UInt32
  deriving Inhabited

namespace R

/-! ## Staging memory. Each list is a base address with a counter in front of it. -/
structure Stage where
  /-- uniform block -/
  ubo : UInt32
  /-- per mesh instance lists: 22 props, 8 cars, wheel, helicopter, rotor, blade, 8 people at two detail levels -/
  inst : UInt32
  bones : UInt32
  lamps : UInt32
  puffs : UInt32
  ribs : UInt32
  ui : UInt32
  mats : UInt32
  deriving Inhabited

def lists : UInt32 := Props.nProps.toUInt32 + 28
def listCap : UInt32 := 1500
def listBytes : UInt32 := 16 + listCap * 128
def carBase : UInt32 := Props.nProps.toUInt32
def wheelL : UInt32 := carBase + 8
def heliL : UInt32 := carBase + 9
def rotorL : UInt32 := carBase + 10
def bladeL : UInt32 := carBase + 11
def pedL : UInt32 := carBase + 12

def mkStage : BaseIO Stage := do
  return { ubo := ← Root.rawAlloc 1024, inst := ← Root.rawAlloc (lists * listBytes), bones := ← Root.rawAlloc (16 + 128 * 40 * 16),
           lamps := ← Root.rawAlloc (16 + 1024 * 48), puffs := ← Root.rawAlloc (16 + 4096 * 48), ribs := ← Root.rawAlloc (16 + 8192 * 28 * 6),
           ui := ← Root.rawAlloc (16 + 4096 * 64), mats := ← Root.rawAlloc 2048 }

@[inline] def put4 (p : UInt32) (a b c d : Float) : BaseIO Unit := do
  storeF32 p a; storeF32 (p + 4) b; storeF32 (p + 8) c; storeF32 (p + 12) d

/-- reserve one record of `size` bytes in a counted list; 0 when it is full -/
@[inline] def slot (list size cap : UInt32) : BaseIO UInt32 := do
  let n ← load32 list
  if n ≥ cap then return 0
  store32 list (n + 1)
  return list + 16 + n * size

@[inline] def instSlot (s : Stage) (l : UInt32) : BaseIO UInt32 := slot (s.inst + l * listBytes) 128 listCap

/-- write rows of a rotation, scale and translation matrix -/
@[inline] def rows (p : UInt32) (x y z t : V3) : BaseIO Unit := do
  put4 p x.x y.x z.x t.x; put4 (p + 16) x.y y.y z.y t.y; put4 (p + 32) x.z y.z z.z t.z

/-- add an instance from its axes, position, previous position, colour and parameters -/
def add (s : Stage) (l : UInt32) (x y z t dt : V3) (cr cg cb ca pa pb pc pd : Float) : BaseIO Unit := do
  let p ← instSlot s l
  if p != 0 then
    rows p x y z t
    rows (p + 48) x y z (t - dt)
    put4 (p + 96) cr cg cb ca
    put4 (p + 112) pa pb pc pd

def lamp (s : Stage) (p : V3) (r : Float) (c : V3) (d : V3) (cone : Float) : BaseIO Unit := do
  let q ← slot s.lamps 48 1000
  if q != 0 then
    put4 q p.x p.y p.z r; put4 (q + 16) c.x c.y c.z 0; put4 (q + 32) d.x d.y d.z cone
/-- kind 0 smoke, 1 glow, 2 fire -/
def puff (s : Stage) (p : V3) (r : Float) (c : V3) (a rot kind soft seed : Float) : BaseIO Unit := do
  let q ← slot s.puffs 48 4000
  if q != 0 then
    put4 q p.x p.y p.z r; put4 (q + 16) c.x c.y c.z a; put4 (q + 32) rot kind soft seed
def rib (s : Stage) (a b w : V3) (c : V3) (al : Float) : BaseIO Unit := do
  let n ← load32 s.ribs
  if n + 6 < 40000 then
    let q := fun (i : UInt32) (v : V3) (k : Float) => do
      let p := s.ribs + 16 + (n + i) * 28
      storeF32 p v.x; storeF32 (p + 4) v.y; storeF32 (p + 8) v.z
      put4 (p + 12) (c.x * al) (c.y * al) (c.z * al) k
    q 0 (a - w) al; q 1 (a + w) al; q 2 (b + w) al; q 3 (a - w) al; q 4 (b + w) al; q 5 (b - w) al
    store32 s.ribs (n + 6)

/-- A tapered additive beam. Intensity falls to zero on both sides and at the far end. -/
def shaft (s : Stage) (a b side : V3) (radius : Float) (col : V3) (power : Float) : BaseIO Unit := do
  let n ← load32 s.ribs
  if n + 12 ≥ 40000 then return
  let vertex := fun (i : UInt32) (p : V3) (k : Float) => do
    let q := s.ribs + 16 + (n + i) * 28
    storeF32 q p.x; storeF32 (q + 4) p.y; storeF32 (q + 8) p.z
    put4 (q + 12) (col.x * k) (col.y * k) (col.z * k) 0
  for i in [0:2] do
    let j := i.toUInt32 * 6
    let w := if i == 0 then side else -side
    let p := a + (0.55 : Float) • w
    let q := b + radius • w
    vertex j a power; vertex (j + 1) p 0; vertex (j + 2) b 0
    vertex (j + 3) p 0; vertex (j + 4) q 0; vertex (j + 5) b 0
  store32 s.ribs (n + 12)

/-! ## Creation -/

def mkProgs : BaseIO Progs := do
  return {
    sky := ← GL.prog "sky" (glsl% Sh.vsFull) (glsl% Sh.skyFS)
    gStatic := ← GL.prog "gStatic" (glsl% (Sh.surfVS .static)) (glsl% (Sh.surfFS .static))
    gInst := ← GL.prog "gInst" (glsl% (Sh.surfVS .inst)) (glsl% (Sh.surfFS .inst))
    gPlant := ← GL.prog "gPlant" (glsl% (Sh.surfVS .plant)) (glsl% (Sh.surfFS .plant))
    gPed := ← GL.prog "gPed" (glsl% (Sh.surfVS .ped)) (glsl% (Sh.surfFS .ped))
    sStatic := ← GL.prog "sStatic" (glsl% (Sh.shadowVS .static)) (glsl% (Sh.shadowFS .static))
    sInst := ← GL.prog "sInst" (glsl% (Sh.shadowVS .inst)) (glsl% (Sh.shadowFS .inst))
    sPlant := ← GL.prog "sPlant" (glsl% (Sh.shadowVS .plant)) (glsl% (Sh.shadowFS .plant))
    sPed := ← GL.prog "sPed" (glsl% (Sh.shadowVS .ped)) (glsl% (Sh.shadowFS .ped))
    ao := ← GL.prog "ao" (glsl% Sh.vsFull) (glsl% Sh.aoFS)
    aoBlur := ← GL.prog "aoBlur" (glsl% Sh.vsFull) (glsl% Sh.aoBlurFS)
    light := ← GL.prog "light" (glsl% Sh.vsFull) (glsl% Sh.lightFS)
    lamp := ← GL.prog "lamp" (glsl% Sh.lampVS) (glsl% Sh.lampFS)
    shaft := ← GL.prog "shaft" (glsl% Sh.vsFull) (glsl% Sh.shaftFS)
    sea := ← GL.prog "sea" (glsl% Sh.vsFull) (glsl% Sh.seaFS)
    puff := ← GL.prog "puff" (glsl% Sh.puffVS) (glsl% Sh.puffFS)
    rib := ← GL.prog "rib" (glsl% Sh.ribVS) (glsl% Sh.ribFS)
    taa := ← GL.prog "taa" (glsl% Sh.vsFull) (glsl% Sh.taaFS)
    down := ← GL.prog "down" (glsl% Sh.vsFull) (glsl% Sh.downFS)
    up := ← GL.prog "up" (glsl% Sh.vsFull) (glsl% Sh.upFS)
    lum := ← GL.prog "lum" (glsl% Sh.vsFull) (glsl% Sh.lumFS)
    final := ← GL.prog "final" (glsl% Sh.vsFull) (glsl% Sh.finalFS)
    ui := ← GL.prog "ui" (glsl% Sh.uiVS) (glsl% Sh.uiFS) }

def smN : UInt32 := 2048
def domeN : UInt32 := 768
def noLayer : UInt32 := 0xFFFFFFFF

def freeTargets (t : Targets) : BaseIO Unit := do
  if t.w != 0 then
    for x in [t.g0, t.g1, t.g2, t.g3, t.depth, t.aoA, t.aoB, t.shaft, t.hdrA, t.hdrB] do GL.delTex x
    for x in [t.fG, t.fAoA, t.fAoB, t.fShaft, t.fHdrA, t.fHdrB] do GL.delFbo x
    for x in t.hist do GL.delTex x
    for x in t.fHist do GL.delFbo x
    for (a, b, _, _) in t.bloom do GL.delTex a; GL.delFbo b

def mkTargets (w h : UInt32) : BaseIO Targets := do
  let tex := fun (w h f filt : UInt32) => GL.texture w h 0 f filt 0 0
  let one := fun (t : UInt32) => GL.fbo t 0 0 0 0 noLayer 0
  let hw := (w + 1) / 2; let hh := (h + 1) / 2
  let g0 ← tex w h 0 0; let g1 ← tex w h 1 0; let g2 ← tex w h 2 0; let g3 ← tex w h 3 0
  let depth ← tex w h 5 0
  let aoA ← tex hw hh 1 0; let aoB ← tex hw hh 1 1
  let shaft ← tex hw hh 1 1
  let hdrA ← tex w h 1 1; let hdrB ← tex w h 1 1
  -- the average brightness reads a small mip of the history
  let hA ← GL.texture w h 0 1 1 0 0; let hB ← GL.texture w h 0 1 1 0 0
  let mut bloom := #[]
  let mut bw := hw; let mut bh := hh
  for _ in [0:6] do
    let t ← tex bw bh 2 1
    bloom := bloom.push (t, ← one t, bw, bh)
    bw := if bw > 2 then (bw + 1) / 2 else 1
    bh := if bh > 2 then (bh + 1) / 2 else 1
  return { w, h, g0, g1, g2, g3, depth, fG := ← GL.fbo g0 g1 g2 g3 depth noLayer 0, aoA, fAoA := ← one aoA, aoB, fAoB := ← one aoB,
           shaft, fShaft := ← one shaft, hdrA, fHdrA := ← one hdrA, hdrB, fHdrB := ← one hdrB, hist := #[hA, hB], fHist := #[← one hA, ← one hB], bloom }

/-- vertex layouts for the simple instanced quads -/
def quadVao (attrs stride : UInt32) (div : UInt32) : BaseIO (UInt32 × UInt32) := do
  let v ← GL.vao
  let b ← GL.buffer
  GL.bindVao v
  for i in [0:attrs.toNat] do GL.attrib b i.toUInt32 4 0 stride (i.toUInt32 * 16) div
  GL.bindVao 0
  return (v, b)
def ribVao : BaseIO (UInt32 × UInt32) := do
  let v ← GL.vao
  let b ← GL.buffer
  GL.bindVao v
  GL.attrib b 0 3 0 28 0 0
  GL.attrib b 1 4 0 28 12 0
  GL.bindVao 0
  return (v, b)

/-! ## Frame data -/

/-- What the renderer needs to know about the camera and the sky for one frame. -/
structure View where
  eye : V3
  right : V3
  up : V3
  back : V3
  fov : Float
  /-- time of day in hours -/
  hour : Float
  rain : Float
  wet : Float
  cover : Float
  wind : Float
  time : Float
  dt : Float
  frame : UInt32
  player : V3
  /-- saturation, exposure, hurt, fade to black -/
  focus : Float := 0
  grade : Float × Float × Float × Float
  scale : Float
  deriving Inhabited

/-- direction to the sun for an hour of the day -/
def sunAt (h : Float) : V3 :=
  let a := (h - 6.0) / 12.0 * pi
  (⟨a.cos * 0.86, a.sin * 0.88, 0.42 + 0.12 * a.cos⟩ : V3).norm

/-- colour of the sun after its way through the air -/
def sunTint (y : Float) : V3 :=
  let m := 1.0 / (fmax y 0.0 + 0.15 * (3.885 + Float.asin (clampF y 0.0 1.0) * 57.3).pow (-1.253))
  let k := smoothF (-0.045) 0.05 y
  ⟨k * (-0.052 * m).exp, k * (-0.112 * m).exp, k * (-0.245 * m).exp⟩

def halton (i b : UInt32) : Float := Id.run do
  let mut f := 1.0; let mut r := 0.0; let mut i := i
  for _ in [0:8] do
    if i == 0 then break
    f := f / b.toFloat
    r := r + f * (i % b).toFloat
    i := i / b
  return r

def splits : Array Float := #[13.0, 48.0, 170.0, 700.0]

/-- One shadow cascade: a square around the view slice that moves in whole texels. -/
def cascade (dst tmp : UInt32) (v : View) (l : V3) (i : Nat) : BaseIO Unit := do
  let far := splits[i]!
  let near := if i == 0 then 0.0 else splits[i - 1]!
  let mid := (near + far) * 0.5
  let r := (far * 0.5 - near * 0.5) + mid * 0.62
  let r := if i == 3 then 520.0 else r
  let c := v.eye - (if i == 3 then 300.0 else mid) * v.back
  let r1 := (⟨l.z, 0, -l.x⟩ : V3).norm
  let u1 := l.cross r1
  let q := 2.0 * r / smN.toFloat
  let sx := (c.dot r1 / q).floor * q; let sy := (c.dot u1 / q).floor * q
  let depth := if i < 2 then 300.0 else 700.0
  let e := sx * r1 + sy * u1 + (c.dot l + depth) * l
  M4.view tmp e r1 u1 l
  M4.ortho (tmp + 64) r r 0.0 (depth * 2.0)
  M4.mul dst (tmp + 64) tmp

/-- general inverse of the view projection, from the parts that built it -/
def invVP (dst : UInt32) (v : View) (tx ty near far jx jy : Float) : BaseIO Unit := do
  -- clip (x, y, z, w) to world for a symmetric frustum with a small jitter
  let a := (far + near) / (near - far); let b := 2.0 * far * near / (near - far)
  -- eye = (x' tx, y' ty, -1) w with x' = x + jx ; 1/w depends linearly on z
  let col := fun (i : UInt32) (d : V3) (w : Float) (ew : Float) => do
    let p := d + ew * v.eye
    M4.set dst (i * 4) p.x; M4.set dst (i * 4 + 1) p.y; M4.set dst (i * 4 + 2) p.z; M4.set dst (i * 4 + 3) w
  col 0 (tx * v.right) 0 0
  col 1 (ty * v.up) 0 0
  -- z_clip = a z + b w_eye with w_clip = -z, so w_eye = (z_clip + a w_clip) / b
  col 2 V3.zero (1.0 / b) (1.0 / b)
  col 3 ((jx * tx) * v.right + (jy * ty) * v.up - v.back) (a / b) (a / b)

/-- planes of the view frustum as (normal, offset) -/
def frustum (v : View) (tx ty : Float) : Array (V3 × Float) :=
  let f := -v.back
  let pl := fun (n : V3) => let n := n.norm; (n, n.dot v.eye)
  #[pl (v.right + tx * f), pl (tx * f - v.right), pl (v.up + ty * f), pl (ty * f - v.up)]
@[inline] def boxVis (fr : Array (V3 × Float)) (lo hi : V3) : Bool :=
  fr.all fun (n, d) => (if n.x > 0 then n.x * hi.x else n.x * lo.x) + (if n.y > 0 then n.y * hi.y else n.y * lo.y) + (if n.z > 0 then n.z * hi.z else n.z * lo.z) > d
@[inline] def ballVis (fr : Array (V3 × Float)) (p : V3) (r : Float) : Bool := fr.all fun (n, d) => n.dot p + r > d

def uploadInst (s : Stage) (l : UInt32) (m : Mesh) : BaseIO UInt32 := do
  let p := s.inst + l * listBytes
  let n ← load32 p
  if n > 0 then GL.bufData m.inst 0 (p + 16) (n * 128) 1
  return n
def drawInst (s : Stage) (l : UInt32) (m : Mesh) : BaseIO Unit := do
  let n ← load32 (s.inst + l * listBytes)
  if n > 0 then
    GL.bindVao m.vao
    GL.drawElems m.count 0 n

/-- meshes that use the plain instanced shader, with their list numbers -/
def instMeshes (g : Gfx) : Array (UInt32 × Mesh) := Id.run do
  let mut r := #[]
  for h : i in [0:g.props.size] do if !Props.isPlant i then r := r.push (i.toUInt32, g.props[i])
  for h : i in [0:g.cars.size] do r := r.push (carBase + i.toUInt32, g.cars[i])
  return r ++ #[(wheelL, g.wheel), (heliL, g.heli), (rotorL, g.rotor), (bladeL, g.blade)]
def plantMeshes (g : Gfx) : Array (UInt32 × Mesh) := Id.run do
  let mut r := #[]
  for h : i in [0:g.props.size] do if Props.isPlant i then r := r.push (i.toUInt32, g.props[i])
  return r

def full : BaseIO Unit := GL.drawArrays 0 0 3 0

/-- Draw a frame. All lists in `s` have been filled for this frame and are cleared at the end. -/
def frame (g : Gfx) (t : Targets) (s : Stage) (v : View) (scrW scrH : UInt32) : BaseIO Unit := do
  let p := g.pr
  let w := t.w.toFloat; let h := t.h.toFloat
  let near := 0.22; let far := 7000.0
  let ty := (v.fov * 0.5).tan; let tx := ty * w / h
  let cur := (v.frame &&& 1).toNat; let old := 1 - cur
  -- jitter in clip units
  let jx := (halton (v.frame % 16 + 1) 2 - 0.5) * 2.0 / w; let jy := (halton (v.frame % 16 + 1) 3 - 0.5) * 2.0 / h
  let u := s.ubo; let m := s.mats
  let U := fun (i : UInt32) => u + i * 64
  -- matrices: 0 VP jittered, 1 VP, 2 previous VP, 3 inverse, 4 view, 5 to 8 shadows
  Mem.copy (U 2) (U 1) 64
  M4.view (U 4) v.eye v.right v.up v.back
  M4.persp m v.fov (w / h) near far
  M4.mul (U 1) m (U 4)
  if v.frame < 2 then Mem.copy (U 2) (U 1) 64
  M4.set m 8 (-jx); M4.set m 9 (-jy)
  M4.mul (U 0) m (U 4)
  invVP (U 3) v tx ty near far (-jx) (-jy)
  let sun := sunAt v.hour
  let nightK := smoothF 0.06 (-0.12) sun.y
  -- at night the moon takes over as the light with shadows
  let light := if sun.y > -0.06 then (⟨sun.x, fmax sun.y 0.035, sun.z⟩ : V3).norm else (⟨-sun.x, fmax (-sun.y) 0.3, -sun.z + 0.35⟩ : V3).norm
  let tint := sunTint sun.y
  let dim := (1.0 - 0.78 * smoothF 0.62 1.0 v.cover) * (1.0 - 0.6 * v.rain)
  let sunC := if sun.y > -0.06 then (11.5 * dim) * (⟨tint.x, tint.y * 0.96, tint.z * 0.90⟩ : V3) else (0.11 * dim * smoothF (-0.06) (-0.16) sun.y) * (⟨0.62, 0.78, 1.0⟩ : V3)
  let dayK := smoothF (-0.16) 0.35 sun.y
  let amb := (1.0 - 0.4 * v.rain) * dayK * (⟨0.62, 0.82, 1.15⟩ : V3) + (⟨0.022, 0.026, 0.04⟩ : V3) + ((1.0 - (sun.y * 4.0).abs |> sat) * 0.16) * (⟨1.0, 0.6, 0.5⟩ : V3)
  for i in [0:4] do cascade (U (5 + i.toUInt32)) (m + 128) v light i
  let q := U 9
  put4 q v.eye.x v.eye.y v.eye.z v.time
  put4 (q + 16) light.x light.y light.z nightK
  put4 (q + 32) sunC.x sunC.y sunC.z sun.y
  put4 (q + 48) w h (1.0 / w) (1.0 / h)
  put4 (q + 64) near far v.frame.toFloat v.dt
  put4 (q + 80) v.rain v.wet v.cover v.wind
  put4 (q + 96) splits[0]! splits[1]! splits[2]! splits[3]!
  put4 (q + 112) jx jy sun.x sun.z
  put4 (q + 128) amb.x amb.y amb.z 0
  put4 (q + 144) v.player.x v.player.y v.player.z 0
  GL.ubo u (64 * 9 + 160)
  GL.bindVao g.empty
  -- sky dome: a sixteenth per frame into the back picture, then swap
  let sl := v.frame % 16; let dcur := ((v.frame / 16) &&& 1).toNat
  let band := domeN / 16
  GL.state 0 0 0
  GL.useProg p.sky
  if v.frame < 2 then
    for k in [0:2] do
      GL.bindFbo g.fDome[k]! domeN domeN; full; GL.genMips g.dome[k]!
  else
    GL.bindFbo g.fDome[dcur]! domeN domeN
    GL.scissor 0 (sl * band) domeN band; full; GL.scissor 0 0 0 0
    if sl == 15 then GL.genMips g.dome[dcur]!
  let dome := g.dome[1 - dcur]!
  -- people's bones and instance buffers
  let np := (← load32 s.bones)
  if np > 0 then GL.texUpload g.bones 40 128 7 (s.bones + 16)
  for (l, me) in instMeshes g do let _ ← uploadInst s l me
  for (l, me) in plantMeshes g do let _ ← uploadInst s l me
  for i in [0:g.peds.size] do let _ ← uploadInst s (pedL + i.toUInt32) g.peds[i]!
  -- shadow cascades; the two far ones take turns
  GL.state 1 0 0
  GL.polyOffset 1.6 2.0
  for i in [0:4] do
    let due := i < 2 || v.frame < 8 || (i == 2 && v.frame % 2 == 0) || (i == 3 && v.frame % 4 == 1)
    if due then
      -- a cascade keeps the matrix it was drawn with
      Mem.copy (m + 512 + i.toUInt32 * 64) (U (5 + i.toUInt32)) 64
      GL.bindFbo g.fShadow[i]! smN smN
      GL.clear 2 0 0 0 0
      let sm := U (5 + i.toUInt32)
      GL.useProg p.sStatic; GL.um4 "uSM" sm
      GL.bindVao g.city.vao
      let mid := v.eye - (if i == 3 then 300.0 else splits[i]! * 0.5) * v.back
      let rad := if i == 3 then 560.0 else splits[i]! * 1.1 + 20.0
      for c in g.chunks do
        -- sideways distance between the area and the light's column
        let cc := (0.5 : Float) * (c.lo + c.hi); let hr := (c.hi - c.lo).len * 0.5
        let d := cc - mid
        let along := d.dot light
        let off := (d - along * light).len
        if off < rad * 1.45 + hr && along > -(rad * 1.5 + hr) then GL.drawElems c.count (c.first * 4) 0
      if i < 3 then
        GL.useProg p.sInst; GL.um4 "uSM" sm
        for (l, me) in instMeshes g do if l != Props.lamp.toUInt32 || i < 2 then drawInst s l me
        GL.useProg p.sPed; GL.um4 "uSM" sm; GL.bindTex "tBones" 3 g.bones
        if i < 2 then for k in [0:g.peds.size] do drawInst s (pedL + k.toUInt32) g.peds[k]!
      GL.useProg p.sPlant; GL.um4 "uSM" sm
      for (l, me) in plantMeshes g do drawInst s l me
    else Mem.copy (U (5 + i.toUInt32)) (m + 512 + i.toUInt32 * 64) 64
  GL.polyOffset 0 0
  GL.ubo u (64 * 9 + 160)
  -- geometry buffer
  GL.bindFbo t.fG t.w t.h
  GL.clear 3 0 0 0 0
  GL.state 1 1 0
  let fr := frustum v tx ty
  GL.useProg p.gInst; GL.bindTex "tFont" 0 g.font
  for (l, me) in instMeshes g do drawInst s l me
  GL.useProg p.gPed; GL.bindTex "tBones" 3 g.bones
  for k in [0:g.peds.size] do drawInst s (pedL + k.toUInt32) g.peds[k]!
  GL.useProg p.gStatic; GL.bindTex "tFont" 0 g.font
  GL.bindVao g.city.vao
  for c in g.chunks do if boxVis fr c.lo c.hi then GL.drawElems c.count (c.first * 4) 0
  GL.state 1 0 0
  GL.useProg p.gPlant
  for (l, me) in plantMeshes g do drawInst s l me
  -- ambient occlusion
  GL.bindVao g.empty
  GL.state 0 0 0
  let hw := (t.w + 1) / 2; let hh := (t.h + 1) / 2
  GL.bindFbo t.fAoA hw hh
  GL.useProg p.ao; GL.bindTex "tDepth" 0 t.depth; GL.bindTex "t1" 1 t.g1; full
  GL.bindFbo t.fAoB hw hh
  GL.useProg p.aoBlur; GL.bindTex "t0" 0 t.aoA; full
  -- light shafts
  GL.bindFbo t.fShaft hw hh
  GL.useProg p.shaft; GL.bindTex "tDepth" 0 t.depth; GL.bindTex "tShadow" 5 g.shadow; full
  -- lighting
  GL.bindFbo t.fHdrA t.w t.h
  GL.useProg p.light
  GL.bindTex "tDepth" 0 t.depth; GL.bindTex "t0" 1 t.g0; GL.bindTex "t1" 2 t.g1; GL.bindTex "t2" 3 t.g2; GL.bindTex "tAO" 4 t.aoB
  GL.bindTex "tShadow" 5 g.shadow; GL.bindTex "tDome" 6 dome; GL.bindTex "tPrev" 7 t.hist[old]!
  full
  let nl ← load32 s.lamps
  if nl > 0 then
    GL.bufData g.lampBuf 0 (s.lamps + 16) (nl * 48) 1
    GL.state 0 2 2
    GL.useProg p.lamp
    GL.bindTex "tDepth" 0 t.depth; GL.bindTex "t0" 1 t.g0; GL.bindTex "t1" 2 t.g1
    GL.bindVao g.lampVao
    GL.drawArrays 1 0 14 nl
  -- sea and shafts
  GL.bindVao g.empty
  GL.state 0 0 0
  GL.bindFbo t.fHdrB t.w t.h
  GL.useProg p.sea
  GL.bindTex "tDepth" 0 t.depth; GL.bindTex "t0" 1 t.hdrA; GL.bindTex "t1" 2 t.shaft; GL.bindTex "tDome" 6 dome; GL.bindTex "tPrev" 7 t.hist[old]!
  full
  -- particles
  let nr ← load32 s.ribs
  GL.state 0 0 3
  if nr > 0 then
    GL.bufData g.ribBuf 0 (s.ribs + 16) (nr * 28) 1
    GL.useProg p.rib; GL.bindTex "tDepth" 0 t.depth
    GL.bindVao g.ribVao
    GL.drawArrays 0 0 nr 0
  let nq ← load32 s.puffs
  if nq > 0 then
    GL.bufData g.puffBuf 0 (s.puffs + 16) (nq * 48) 1
    GL.useProg p.puff; GL.bindTex "tDepth" 0 t.depth
    GL.bindVao g.puffVao
    GL.drawArrays 1 0 4 nq
  -- temporal filter
  GL.bindVao g.empty
  GL.state 0 0 0
  GL.bindFbo t.fHist[cur]! t.w t.h
  GL.useProg p.taa
  GL.bindTex "t0" 0 t.hdrB; GL.bindTex "t1" 1 t.g3; GL.bindTex "tDepth" 2 t.depth; GL.bindTex "tHist" 3 t.hist[old]!
  full
  -- bloom
  GL.useProg p.down
  let mut src := t.hist[cur]!
  for (tx', f, bw, bh) in t.bloom do
    GL.bindFbo f bw bh; GL.bindTex "t0" 0 src; full
    src := tx'
  GL.useProg p.up
  GL.state 0 0 2
  for i in [0:5] do
    let (_, f, bw, bh) := t.bloom[4 - i]!
    let (st, _, _, _) := t.bloom[5 - i]!
    GL.bindFbo f bw bh; GL.bindTex "t0" 0 st; GL.u1f "uK" 0.85; full
  GL.state 0 0 0
  -- exposure from the third bloom level
  let (lt, _, _, _) := t.bloom[3]!
  GL.bindFbo g.fLum[cur]! 1 1
  GL.useProg p.lum; GL.bindTex "t0" 0 lt; GL.bindTex "tLum" 1 g.lumT[old]!; GL.u1f "uK" (1.0 - (-(v.dt * 1.6)).exp); full
  -- to the screen
  GL.bindFbo 0 scrW scrH
  GL.useProg p.final
  let (ga, gb, gc, gd) := v.grade
  let (bt, _, _, _) := t.bloom[0]!
  GL.bindTex "t0" 0 t.hist[cur]!; GL.bindTex "t1" 1 t.g3; GL.bindTex "tDepth" 2 t.depth; GL.bindTex "tBloom" 3 bt; GL.bindTex "tLum" 4 g.lumT[cur]!
  GL.u1f "uFocus" v.focus
  GL.u4f "uGrade" ga gb gc gd
  full
  -- interface
  let ni ← load32 s.ui
  if ni > 0 then
    GL.state 0 0 1
    GL.bufData g.uiBuf 0 (s.ui + 16) (ni * 64) 1
    GL.useProg p.ui
    GL.bindTex "tFont" 0 g.font; GL.bindTex "tMap" 1 g.map
    GL.u2f "uScr" scrW.toFloat scrH.toFloat
    GL.bindVao g.uiVao
    GL.drawArrays 1 0 4 ni
  -- empty the lists
  for l in [0:lists.toNat] do store32 (s.inst + l.toUInt32 * listBytes) 0
  for l in [s.lamps, s.puffs, s.ribs, s.ui, s.bones] do store32 l 0

end R
