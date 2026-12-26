import SL.Render
/-! # Loading: every step is one call, so the page can draw its progress bar in between -/
open Mem

structure Loaded where
  gfx : Gfx := default
  stage : R.Stage := default
  plan : City.Plan := default
  chunks : Array Chunk := #[]
  pixels : UInt32 := 0
  deriving Inhabited

namespace Load

def vCap : UInt32 := 3400000
def iCap : UInt32 := 7000000

def buildBlades : BaseIO Unit := do
  for i in [0:3] do
    let a := i.toFloat * 2.0944
    B.beam ⟨0, 0, 0⟩ ⟨a.cos * 0.2, a.sin * 0.2, 0⟩ 0.028 8 (rgb 240 242 242) (Mat.plain 110 0)
    let d : V3 := ⟨a.cos, a.sin, 0⟩; let n : V3 := ⟨-a.sin, a.cos, 0⟩
    for s in [1.0, -1.0] do
      let p := fun (r w z : Float) => r * d + w * n + (⟨0, 0, z * s⟩ : V3)
      let q := (p 0.12 (-0.02) 0.012, p 0.3 (-0.055) 0.012, p 1.0 (-0.012) 0.003, p 1.0 0.008 0.003, p 0.3 0.02 0.012, p 0.12 0.02 0.012)
      if s > 0 then B.quad q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 (rgb 244 246 246) (Mat.plain 110 0); B.quad q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 (rgb 244 246 246) (Mat.plain 110 0)
      else B.quad q.2.2.2.2.2 q.2.2.2.2.1 q.2.1 q.1 (rgb 244 246 246) (Mat.plain 110 0); B.quad q.2.2.2.2.1 q.2.2.2.1 q.2.2.1 q.2.1 (rgb 244 246 246) (Mat.plain 110 0)
  B.ball ⟨0, 0, 0⟩ ⟨0.045, 0.045, 0.07⟩ 8 (rgb 240 242 242) (Mat.plain 110 0)

def single (b : BaseIO Unit) : BaseIO Mesh := do Mesh.start; b; Mesh.finish true

def step (l : Loaded) (i : Nat) : BaseIO (Loaded × Bool) := do
  if i == 0 then
    GL.progress "Compiling shaders" 0.02
    Map.init
    store32 Cell.vBase (← Root.rawAlloc (vCap * 32))
    store32 Cell.iBase (← Root.rawAlloc (iCap * 4))
    let stage ← R.mkStage
    let adv ← Root.rawAlloc 1024
    let font ← GL.fontAtlas adv
    let pr ← R.mkProgs
    let shadow ← GL.texture R.smN R.smN 4 5 1 0 0
    let mut fs := #[]
    for k in [0:4] do fs := fs.push (← GL.fbo 0 0 0 0 shadow k.toUInt32 0)
    let mut dome := #[]; let mut fd := #[]; let mut lt := #[]; let mut fl := #[]
    for _ in [0:2] do
      let t ← GL.texture R.domeN R.domeN 0 1 1 0 1
      dome := dome.push t; fd := fd.push (← GL.fbo t 0 0 0 0 R.noLayer 0)
      let t ← GL.texture 1 1 0 1 0 0 0
      lt := lt.push t; fl := fl.push (← GL.fbo t 0 0 0 0 R.noLayer 0)
    let bones ← GL.texture 40 128 0 7 0 0 0
    let (lv, lb) ← R.quadVao 3 48 1
    let (pv, pb) ← R.quadVao 3 48 1
    let (rv, rb) ← R.ribVao
    let (uv, ub) ← R.quadVao 4 64 1
    let gfx : Gfx := { (default : Gfx) with
      pr, shadow, fShadow := fs, dome, fDome := fd, lumT := lt, fLum := fl, empty := ← GL.vao, bones, font, fontAdv := adv,
      lampVao := lv, lampBuf := lb, puffVao := pv, puffBuf := pb, ribVao := rv, ribBuf := rb, uiVao := uv, uiBuf := ub }
    return ({ l with gfx, stage }, true)
  if i ≤ 8 then
    GL.progress "Raising the hills" (0.05 + 0.03 * i.toFloat)
    Map.fillTerrain ((i - 1) * 47) (i * 47)
    return (l, true)
  if i == 9 then
    GL.progress "Building cars" 0.32
    let mut cars := #[]
    for c in Cars.shapes do cars := cars.push (← single (Cars.buildCar c))
    let wheel ← single Cars.buildWheel
    let heli ← single Cars.buildHeli
    let rotor ← single Cars.buildRotor
    let blade ← single buildBlades
    let mut props := #[]
    for b in Props.builders do props := props.push (← single b)
    return ({ l with gfx := { l.gfx with cars, wheel, heli, rotor, blade, props } }, true)
  if i ≤ 17 then
    GL.progress "Shaping people" (0.36 + 0.015 * (i - 10).toFloat)
    let work ← if l.pixels == 0 then Root.rawAlloc 3000000 else pure l.pixels
    let m ← single (Human.build (i - 10) work false)
    let far ← single (Human.build (i - 10) work true)
    return ({ l with pixels := work, gfx := { l.gfx with peds := (l.gfx.peds.push m).push far } }, true)
  if i ≤ 21 then
    GL.progress "Drawing up the city" (0.5 + 0.04 * (i - 18).toFloat)
    let ((), plan) ← (City.plan l.gfx.fontAdv (i - 18)).run l.plan
    return ({ l with plan }, true)
  if i ≤ 30 then
    GL.progress "Pouring concrete" (0.66 + 0.025 * (i - 22).toFloat)
    if i == 22 then Mesh.start
    let chunks ← City.emitChunks l.plan ((i - 22) * 49) ((i - 21) * 49) l.chunks
    return ({ l with chunks }, true)
  if i == 31 then
    GL.progress "Sending it to the graphics card" 0.9
    GL.log s!"city: {l.chunks.size} areas, {(← B.count).toNat} vertices, {(← B.icount).toNat / 3} triangles, {l.plan.spots.size} objects"
    let city ← Mesh.finish false
    return ({ l with gfx := { l.gfx with city, chunks := l.chunks } }, true)
  if i ≤ 35 then
    GL.progress "Printing the map" (0.92 + 0.02 * (i - 32).toFloat)
    City.mapRows l.pixels ((i - 32) * 192) ((i - 31) * 192)
    return (l, true)
  City.mapMarks l.pixels l.plan
  let map ← GL.texture City.mapN City.mapN 0 0 1 0 1
  GL.texUpload map City.mapN City.mapN 0 l.pixels
  GL.genMips map
  GL.progress "Ready" 1
  -- the closures are no longer needed
  return ({ l with gfx := { l.gfx with map }, plan := { l.plan with geo := #[], marks := #[] } }, false)
end Load
