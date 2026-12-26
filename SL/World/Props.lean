import SL.World.Mesh
/-! # Trees, street furniture and other repeated objects -/
namespace Props
open B

/-- numbers of the instanced meshes -/
def oak : Nat := 0
def palm : Nat := 1
def pine : Nat := 2
def lamp : Nat := 3
def signal : Nat := 4
def hydrant : Nat := 5
def bench : Nat := 6
def bin : Nat := 7
def cone : Nat := 8
def crate : Nat := 9
def barrel : Nat := 10
def ramp : Nat := 11
def bush : Nat := 12
def parasol : Nat := 13
def boxM : Nat := 14
def gem : Nat := 15
def bus : Nat := 16
def pistol : Nat := 17
def rifle : Nat := 18
def tube : Nat := 19
def wheel : Nat := 20
def gondola : Nat := 21
def nProps : Nat := 22
def radius : Float := 30.0
def cabins : Nat := 20
def nPlants : Nat := 3

def leafCard (c : V3) (s yaw tilt : Float) (col : UInt32) (seed : UInt32) (n' : UInt32) : BaseIO Unit := do
  let r : V3 := ⟨yaw.cos, 0, -yaw.sin⟩
  let u : V3 := ⟨yaw.sin * tilt.sin, tilt.cos, yaw.cos * tilt.sin⟩
  -- normals point away from the centre of the crown, which gives soft shading
  let k ← count
  let col : UInt32 := col ||| ((200 : UInt32) <<< 24)
  for (a, b, tu, tv) in [(-1.0, -1.0, 0.0, 0.0), (1.0, -1.0, 1.0, 0.0), (1.0, 1.0, 1.0, 1.0), (-1.0, 1.0, 0.0, 1.0)] do
    let p := c + (a * s) * r + (b * s) * u
    let n := (⟨p.x, (p.y - 3.2) * 1.1 + 0.6, p.z⟩ : V3).norm
    vert p.x p.y p.z n.x n.y n.z tu tv col (Mat.leaf n' seed)
  quadIdx k

def buildOak (seed : UInt32) : BaseIO Unit := do
  let bark := rgb 120 98 78
  beam ⟨0, -0.2, 0⟩ ⟨0.06, 2.3, 0.03⟩ 0.17 8 bark Mat.bark
  for i in [0:6] do
    let a := i.toFloat * 1.05 + rnd seed i.toUInt32
    let r := 1.3 + 0.6 * rnd seed (i.toUInt32 + 9)
    beam ⟨0.06, 2.0 + 0.1 * i.toFloat, 0.03⟩ ⟨r * a.cos, 3.4 + 1.1 * rnd seed (i.toUInt32 + 19), r * a.sin⟩ 0.065 5 bark Mat.bark
  for i in [0:86] do
    let q := i.toUInt32
    let a := rnd seed (q + 100) * 2.0 * pi
    let cy := rnd seed (q + 200) * 2.0 - 1.0
    let rr := 0.55 + 0.45 * rnd seed (q + 300)
    let s := (1.0 - cy * cy).sqrt * rr
    let g := 0.42 + 0.14 * rnd seed (q + 400)
    leafCard ⟨2.05 * s * a.cos, 4.15 + 1.55 * cy * rr, 2.05 * s * a.sin⟩ (0.8 + 0.36 * rnd seed (q + 500)) (rnd seed (q + 600) * 6.28) (rnd seed (q + 700) * 1.6 - 0.8) (rgbF (0.22 + 0.13 * rnd seed (q + 800)) (g + 0.08) 0.2) q 7

def buildPine (seed : UInt32) : BaseIO Unit := do
  beam ⟨0, -0.2, 0⟩ ⟨0, 7.4, 0⟩ 0.13 7 (rgb 105 82 62) Mat.bark
  for i in [0:9] do
    let y := 1.3 + i.toFloat * 0.72
    let r := 1.75 * (1.0 - i.toFloat / 10.5)
    for j in [0:7] do
      let a := j.toFloat * 0.9 + i.toFloat * 0.5 + 0.3 * rnd seed (i * 10 + j).toUInt32
      leafCard ⟨r * 0.55 * a.cos, y - 0.1 * r, r * 0.55 * a.sin⟩ (r * 0.62 + 0.12) (-a + pi * 0.5) 1.15 (rgbF 0.27 (0.40 + 0.08 * rnd seed j.toUInt32) 0.24) (i * 9 + j).toUInt32 9
  for j in [0:2] do leafCard ⟨0, 7.5, 0⟩ 0.42 (j.toFloat * 1.57) 0 (rgbF 0.27 0.42 0.24) j.toUInt32 9

def buildPalm (seed : UInt32) : BaseIO Unit := do
  -- a leaning trunk with rings, then arching fronds folded along the rib
  let tr := fun (t : Float) => (⟨0.55 * t * t, 7.2 * t, 0.12 * t⟩ : V3)
  for i in [0:9] do
    let t := i.toFloat / 9.0
    beam (tr t) (tr (t + 0.1111)) (0.17 - 0.06 * t) 8 (if i % 2 == 0 then rgb 150 128 104 else rgb 136 115 92) Mat.bark
  let top := tr 1.0
  for i in [0:16] do
    let a := i.toFloat * 2.399 + rnd seed i.toUInt32 * 0.3
    let lift := 1.03 - 1.42 * (i.toFloat / 16.0)
    let len := 3.18 + 0.65 * rnd seed (i.toUInt32 + 40)
    let d : V3 := ⟨a.cos, 0, a.sin⟩
    let sd : V3 := ⟨-a.sin, 0, a.cos⟩
    let rib := fun (t : Float) => top + (len * t * (1.0 - 0.12 * t)) * d + (⟨0, len * (lift * t - 0.95 * t * t), 0⟩ : V3)
    let col : UInt32 := (rgbF (0.23 + 0.12 * rnd seed (i.toUInt32 + 70)) (0.39 + 0.17 * rnd seed (i.toUInt32 + 80)) 0.25) ||| ((255 : UInt32) <<< 24)
    for j in [0:22] do
      let t := j.toFloat / 22.0
      let p := rib t
      let q := rib (t + 1.0 / 22.0)
      let w := 0.86 * (1.0 - (2.0 * t - 0.85) * (2.0 * t - 0.85) * 0.62)
      for s in [1.0, -1.0] do
        let reach := w * (0.8 + 0.29 * rnd (i.toUInt32 + seed) j.toUInt32)
        let e := q + (s * reach) * sd + (⟨0, -0.46 * reach - 0.2 * t, 0⟩ : V3) + (0.46 * reach) * d
        let tip := e + (0.28 : Float) * (q - p)
        let k ← count
        for v in [p, q, tip, e] do vert v.x v.y v.z (sd.x * s * 0.35) 0.93 (sd.z * s * 0.35) 0 0 col (Mat.plain 110 0)
        if s > 0 then quadIdx k else
          tri k (k + 2) (k + 1)
          tri k (k + 3) (k + 2)
  for i in [0:4] do ball ⟨top.x + 0.17 * (i.toFloat * 1.6).cos, top.y - 0.18, top.z + 0.17 * (i.toFloat * 1.6).sin⟩ ⟨0.12, 0.13, 0.12⟩ 6 (rgb 110 88 50) (Mat.plain 170 0)

def steel : UInt32 := rgb 92 96 100
def buildLamp : BaseIO Unit := do
  cyl 0 0 0 0.13 0.10 0.5 10 steel (Mat.plain 110 160) false
  cyl 0 0.5 0 0.075 0.055 6.6 10 steel (Mat.plain 110 160) false
  beam ⟨0, 7.0, 0⟩ ⟨0, 7.45, 1.0⟩ 0.045 8 steel (Mat.plain 110 160)
  beam ⟨0, 7.45, 1.0⟩ ⟨0, 7.5, 2.2⟩ 0.04 8 steel (Mat.plain 110 160)
  box 0 7.44 2.45 0.15 0.10 0.42 0 steel (Mat.plain 110 160) steel (Mat.plain 110 160) 1
  quad ⟨-0.12, 7.435, 2.08⟩ ⟨0.12, 7.435, 2.08⟩ ⟨0.12, 7.435, 2.82⟩ ⟨-0.12, 7.435, 2.82⟩ (rgb 255 214 150) (Mat.glow 90 0)
def buildSignal : BaseIO Unit := do
  cyl 0 0 0 0.11 0.08 6.0 10 (rgb 50 54 52) (Mat.plain 110 120) true
  beam ⟨0, 5.8, 0⟩ ⟨0, 6.0, 5.6⟩ 0.055 8 (rgb 50 54 52) (Mat.plain 110 120)
  for z in [3.0, 5.4] do bx 0 5.25 z 0.17 1.05 0.15 (rgb 32 34 34) (Mat.plain 130 0)
  bx 0 2.6 0.2 0.15 0.9 0.13 (rgb 32 34 34) (Mat.plain 130 0)
def buildHydrant : BaseIO Unit := do
  let r := rgb 206 60 44
  cyl 0 0 0 0.17 0.17 0.06 14 r (Mat.plain 90 0) true
  cyl 0 0.06 0 0.115 0.115 0.52 14 r (Mat.plain 90 0) false
  ball ⟨0, 0.60, 0⟩ ⟨0.13, 0.12, 0.13⟩ 7 r (Mat.plain 90 0)
  beam ⟨-0.21, 0.42, 0⟩ ⟨0.21, 0.42, 0⟩ 0.055 10 (rgb 225 190 70) (Mat.plain 90 0)
  beam ⟨0, 0.40, 0⟩ ⟨0, 0.40, 0.2⟩ 0.07 10 (rgb 225 190 70) (Mat.plain 90 0)
def buildBench : BaseIO Unit := do
  let w := rgb 150 104 66
  for i in [0:4] do bx 0 0.44 (-0.18 + i.toFloat * 0.12) 0.85 0.035 0.05 w Mat.wood
  for i in [0:3] do bx 0 (0.56 + i.toFloat * 0.13) (-0.26 - i.toFloat * 0.03) 0.85 0.10 0.018 w Mat.wood
  for s in [0.7, -0.7] do bx s 0 (-0.02) 0.03 0.46 0.22 (rgb 44 46 48) (Mat.plain 110 100)
def buildBin : BaseIO Unit := do
  cyl 0 0 0 0.26 0.31 0.85 16 (rgb 62 92 78) (Mat.plain 120 40) false
  cyl 0 0.85 0 0.34 0.20 0.16 16 (rgb 44 62 54) (Mat.plain 120 40) true
def buildCone : BaseIO Unit := do
  bx 0 0 0 0.2 0.035 0.2 (rgb 240 110 40) (Mat.plain 150 0)
  cyl 0 0.03 0 0.14 0.09 0.27 14 (rgb 240 110 40) (Mat.plain 150 0) false
  cyl 0 0.30 0 0.09 0.06 0.14 14 (rgb 240 240 235) (Mat.plain 150 0) false
  cyl 0 0.44 0 0.06 0.025 0.18 14 (rgb 240 110 40) (Mat.plain 150 0) true
/-- unit crate centred at the origin with half size 0.5 -/
def buildCrate : BaseIO Unit := do
  let w := rgb 190 146 98
  bx 0 (-0.47) 0 0.47 0.94 0.47 w Mat.wood
  for s in [0.46, -0.46] do for t in [0.46, -0.46] do
    bx s (-0.5) t 0.045 1.0 0.045 (rgb 164 120 78) Mat.wood
    bx 0 (s - 0.04) t 0.5 0.08 0.045 (rgb 164 120 78) Mat.wood
    bx s (t - 0.04) 0 0.045 0.08 0.5 (rgb 164 120 78) Mat.wood
def buildBarrel : BaseIO Unit := do
  cyl 0 (-0.45) 0 0.30 0.30 0.9 20 (rgb 214 70 40) (Mat.plain 100 60) true
  for y in [-0.45, -0.15, 0.13, 0.41] do cyl 0 y 0 0.318 0.318 0.035 20 (rgb 120 36 24) (Mat.plain 100 80) true
  for i in [0:3] do let a := i.toFloat * 2.09; box (0.302 * a.sin) (-0.08) (0.302 * a.cos) 0.1 0.18 0.006 a (rgb 250 220 60) (Mat.plain 120 0) (rgb 250 220 60) (Mat.plain 120 0) 0
/-- stunt ramp: 4 wide, 7 long and 2 high, rising towards +z -/
def buildRamp : BaseIO Unit := do
  let y := rgb 232 180 60; let s := rgb 70 74 80
  quad ⟨-2, 0.02, -3.5⟩ ⟨-2, 2, 3.5⟩ ⟨2, 2, 3.5⟩ ⟨2, 0.02, -3.5⟩ y (Mat.plain 150 20)
  quad ⟨-2, 0, 3.5⟩ ⟨2, 0, 3.5⟩ ⟨2, 2, 3.5⟩ ⟨-2, 2, 3.5⟩ s (Mat.plain 130 100)
  for x in [-2.0, 2.0] do
    beam ⟨x, 0, 3.4⟩ ⟨x, 2, 3.4⟩ 0.07 8 s (Mat.plain 110 120)
    beam ⟨x, 0.02, -3.5⟩ ⟨x, 2, 3.5⟩ 0.06 8 s (Mat.plain 110 120)
    beam ⟨x, 0.05, -1⟩ ⟨x, 1.8, 3.3⟩ 0.05 8 s (Mat.plain 110 120)
def buildBush : BaseIO Unit := do
  for i in [0:26] do
    let q := i.toUInt32
    let a := rnd 5 q * 6.28; let r := 0.45 * (rnd 6 q).sqrt
    leafCard ⟨r * a.cos, 0.35 + 0.35 * rnd 7 q, r * a.sin⟩ 0.36 (rnd 8 q * 6.28) (rnd 9 q - 0.5) (rgbF 0.36 (0.46 + 0.1 * rnd 10 q) 0.2) q 7
def buildParasol : BaseIO Unit := do
  cyl 0 0 0 0.025 0.025 2.3 8 (rgb 235 235 230) (Mat.plain 110 0) false
  for i in [0:10] do
    let a := i.toFloat / 10.0 * 2.0 * pi; let b := (i.toFloat + 1.0) / 10.0 * 2.0 * pi
    let c := if i % 2 == 0 then rgb 255 255 255 else rgb 245 240 225
    let k ← count
    for (p : V3) in [⟨0, 2.45, 0⟩, ⟨1.45 * b.cos, 1.95, 1.45 * b.sin⟩, ⟨1.45 * a.cos, 1.95, 1.45 * a.sin⟩] do vert p.x p.y p.z (p.x * 0.3) 0.9 (p.z * 0.3) 0 0 c (Mat.plain 190 0)
    tri k (k + 1) (k + 2); tri k (k + 2) (k + 1)
  -- a towel and a lounger beside it
  bx 1.3 0.02 0.2 0.45 0.02 0.95 (rgb 255 255 255) (Mat.plain 220 0)
def buildUnit : BaseIO Unit := bx 0 (-0.5) 0 0.5 1 0.5 (rgb 255 255 255) (Mat.plain 150 0)
/-- collectible: a bright double pyramid -/
def buildGem : BaseIO Unit := do
  for i in [0:6] do
    let a := i.toFloat / 6.0 * 2.0 * pi; let b := (i.toFloat + 1.0) / 6.0 * 2.0 * pi
    let p : V3 := ⟨0.34 * a.cos, 0, -0.34 * a.sin⟩; let q : V3 := ⟨0.34 * b.cos, 0, -0.34 * b.sin⟩
    for (y : Float) in [0.5, -0.5] do
      let k ← count
      let n := (⟨p.x + q.x, 0.25 * signF y, p.z + q.z⟩ : V3).norm
      for (v : V3) in [p, q, ⟨0, y, 0⟩] do vert v.x v.y v.z n.x n.y n.z 0 0 (rgb 255 255 255) (Mat.glow 10 255)
      if y > 0 then tri k (k + 1) (k + 2) else tri (k + 1) k (k + 2)
def buildBus : BaseIO Unit := do
  -- bus shelter
  for x in [-1.6, 1.6] do bx x 0 (-0.6) 0.04 2.4 0.04 steel (Mat.plain 100 150)
  bx 0 2.4 (-0.1) 1.8 0.08 0.75 steel (Mat.plain 100 150)
  bx 0 0.35 (-0.62) 1.55 1.9 0.012 0 Mat.glass
  bx 0 0.42 (-0.35) 1.2 0.05 0.17 (rgb 150 104 66) Mat.wood
  box 1.72 0.25 0.05 0.04 1.9 0.5 0 (rgb 255 190 110) (Mat.glow 16 60) steel (Mat.plain 100 150) 1
def gun : UInt32 := rgb 52 54 58
def buildPistol : BaseIO Unit := do
  bx 0 0 0.09 0.014 0.034 0.10 gun (Mat.chrome 100)
  box 0 (-0.09) 0.02 0.013 0.10 0.024 0 (rgb 34 34 36) (Mat.plain 170 0) (rgb 34 34 36) (Mat.plain 170 0) 3
def buildRifle : BaseIO Unit := do
  bx 0 0 0.16 0.02 0.06 0.24 gun (Mat.chrome 110)
  beam ⟨0, 0.035, 0.4⟩ ⟨0, 0.035, 0.68⟩ 0.012 8 gun (Mat.chrome 80)
  bx 0 (-0.12) 0.2 0.014 0.13 0.03 (rgb 34 34 36) (Mat.plain 170 0)
  bx 0 (-0.03) (-0.17) 0.016 0.08 0.11 (rgb 34 34 36) (Mat.plain 170 0)
  bx 0 (-0.09) 0.02 0.013 0.10 0.024 (rgb 34 34 36) (Mat.plain 170 0)
def buildTube : BaseIO Unit := do
  beam ⟨0, 0.03, -0.45⟩ ⟨0, 0.03, 0.55⟩ 0.055 12 (rgb 86 96 70) (Mat.plain 130 60)
  cyl 0 0.03 0 0.0 0.0 0.01 6 gun (Mat.plain 100 0) false
  bx 0 (-0.12) 0.05 0.013 0.12 0.024 gun (Mat.plain 170 0)

/-- The pier wheel turns as a single rigid mesh. Cabins hang independently. -/
def buildWheel : BaseIO Unit := do
  let white := rgb 226 229 218
  let steel := Mat.plain 105 65
  let point := fun (t r z : Float) => (⟨r * t.cos, r * t.sin, z⟩ : V3)
  for i in [0:80] do
    let a := pi * i.toFloat / 40.0
    let b := a + pi / 40.0
    for z in [-1.85, 1.85] do
      beam (point a radius z) (point b radius z) 0.21 6 white steel
      beam (point a 28.0 z) (point b 28.0 z) 0.13 6 white steel
      beam (point a 28.0 z) (point b radius z) 0.086 5 white steel
      let c := if i % 16 < 8 then rgb 255 67 93 else rgb 255 190 83
      beam (point a radius (z * 1.12)) (point b radius (z * 1.12)) 0.125 5 c (Mat.glow 22 0)
      if i % 4 == 0 then
        beam (point a 1 z) (point a 28 z) 0.12 6 white steel
        beam (point a 1 (z * 1.11)) (point a 27 (z * 1.11)) 0.067 5 (rgb 81 195 255) (Mat.glow 16 0)
        beam (point a 3 z) (point (a + pi / 10) 28 z) 0.058 5 white steel
    if i % 4 == 0 then beam (point a radius (-2)) (point a radius 2) 0.13 6 white steel
  beam ⟨0,0,-3⟩ ⟨0,0,3⟩ 2.7 24 (rgb 254 166 66) (Mat.glow 23 0)

def buildGondola : BaseIO Unit := do
  let white := rgb 255 255 255
  bx 0 (-2.8) 0 1.42 1.05 1.34 white (Mat.plain 80 50)
  bx 0 (-1.75) 0 1.34 1.22 1.26 0 Mat.glass
  bx 0 (-0.58) 0 1.5 0.2 1.42 white (Mat.plain 110 0)
  bx 0 (-0.5) 0 0.16 0.51 0.16 white (Mat.plain 90 80)
  for z in [-1.29, 1.29] do
    for x in [-1.31, 0.0, 1.31] do bx x (-1.75) z 0.054 1.2 0.046 white (Mat.plain 100 40)
    bx 0 (-2.53) (z * 1.05) 1.32 0.09 0.03 (rgb 255 195 80) (Mat.glow 21 0)

def builders : Array (BaseIO Unit) := #[buildOak 3, buildPalm 4, buildPine 5, buildLamp, buildSignal, buildHydrant, buildBench, buildBin, buildCone, buildCrate, buildBarrel,
  buildRamp, buildBush, buildParasol, buildUnit, buildGem, buildBus, buildPistol, buildRifle, buildTube, buildWheel, buildGondola]
/-- foliage uses the shader with wind and leaf cutouts -/
def isPlant (k : Nat) : Bool := k ≤ 2 || k == 12
end Props
