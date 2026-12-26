import SL.World.Mesh
/-!
# Vehicle bodies

A car is lofted from a few measurements. The side panels follow the wheel arches, a shell runs from the front bumper over the bonnet to the tail, and a cabin sits on top. All designs are made up for this game.
-/
structure CarShape where
  len : Float
  wid : Float
  /-- wheel radius, front and rear axle position -/
  wr : Float
  zf : Float
  zr : Float
  sill : Float
  /-- heights: nose, base of the windscreen, roof, base of the rear window, tail -/
  nose : Float
  cowl : Float
  roof : Float
  deck : Float
  tail : Float
  /-- cabin stations along z: windscreen base, roof front, roof rear, rear window base -/
  za : Float
  zb : Float
  zc : Float
  zd : Float
  /-- 0 car, 1 pickup bed, 2 closed van -/
  kind : Nat
  spoiler : Bool := false
  /-- 0 none, 1 patrol light bar, 2 taxi sign -/
  topper : Nat := 0
  deriving Inhabited

namespace Cars
open B

def shapes : Array CarShape := #[
  -- 0 family saloon
  { len := 4.75, wid := 1.86, wr := 0.335, zf := 1.42, zr := -1.40, sill := 0.24, nose := 0.70, cowl := 0.98, roof := 1.43, deck := 1.06, tail := 1.02, za := 0.98, zb := 0.22, zc := -0.92, zd := -1.72, kind := 0 },
  -- 1 low sports coupe
  { len := 4.45, wid := 1.96, wr := 0.355, zf := 1.36, zr := -1.32, sill := 0.17, nose := 0.55, cowl := 0.80, roof := 1.17, deck := 0.93, tail := 0.92, za := 0.92, zb := 0.05, zc := -0.62, zd := -1.72, kind := 0, spoiler := true },
  -- 2 off-road wagon
  { len := 4.85, wid := 1.98, wr := 0.40, zf := 1.48, zr := -1.45, sill := 0.36, nose := 1.0, cowl := 1.16, roof := 1.80, deck := 1.16, tail := 1.12, za := 1.02, zb := 0.42, zc := -1.98, zd := -2.28, kind := 0 },
  -- 3 pickup
  { len := 5.45, wid := 1.98, wr := 0.41, zf := 1.75, zr := -1.72, sill := 0.38, nose := 1.02, cowl := 1.15, roof := 1.80, deck := 1.10, tail := 1.08, za := 1.18, zb := 0.60, zc := -0.52, zd := -0.70, kind := 1 },
  -- 4 delivery van
  { len := 5.35, wid := 2.04, wr := 0.36, zf := 1.80, zr := -1.60, sill := 0.30, nose := 0.95, cowl := 1.22, roof := 2.28, deck := 1.22, tail := 1.2, za := 1.95, zb := 1.18, zc := -2.52, zd := -2.60, kind := 2 },
  -- 5 patrol car
  { len := 4.9, wid := 1.90, wr := 0.35, zf := 1.48, zr := -1.46, sill := 0.24, nose := 0.76, cowl := 1.02, roof := 1.47, deck := 1.08, tail := 1.05, za := 1.0, zb := 0.25, zc := -0.95, zd := -1.75, kind := 0, topper := 1 },
  -- 6 taxi
  { len := 4.75, wid := 1.86, wr := 0.335, zf := 1.42, zr := -1.40, sill := 0.24, nose := 0.72, cowl := 1.0, roof := 1.47, deck := 1.06, tail := 1.02, za := 1.0, zb := 0.28, zc := -0.98, zd := -1.74, kind := 0, topper := 2 },
  -- 7 long-nosed muscle car
  { len := 4.95, wid := 1.94, wr := 0.36, zf := 1.55, zr := -1.42, sill := 0.23, nose := 0.80, cowl := 0.96, roof := 1.32, deck := 1.0, tail := 0.98, za := 0.62, zb := -0.10, zc := -0.80, zd := -1.85, kind := 0, spoiler := true }]

/-- half width of the body at station z -/
def halfW (c : CarShape) (z : Float) : Float :=
  let t := z.abs / (c.len * 0.5)
  c.wid * 0.5 * (1.0 - 0.02 * t * t - 0.10 * smoothF 0.72 1.0 t)

/-- height of the shoulder line along the car, without the cabin -/
def topY (c : CarShape) (z : Float) : Float :=
  let h := c.len * 0.5
  if z > c.za then lerpF c.cowl c.nose (let t := (z - c.za) / (h - c.za); t * t * 0.75 + t * 0.25)
  else if z > c.zd then lerpF c.cowl c.deck ((c.za - z) / (c.za - c.zd))
  else lerpF c.deck c.tail ((c.zd - z) / fmax (c.zd + h) 0.05)

def black : UInt32 := rgb 40 40 42

/-- mix of body colour: alpha 0 takes the instance paint -/
def paintC : UInt32 := 0

def buildCar (c : CarShape) : BaseIO Unit := do
  let h := c.len * 0.5
  let nz := 84
  let sideZ := fun (i : Nat) => lerpF (-h + 0.16) (h - 0.20) (i.toFloat / nz.toFloat)
  -- side panels with wheel arches, wider at the hips
  let arch := fun (z : Float) =>
    let f := fun (a : Float) => let R := c.wr + 0.075; let d := z - a; if d.abs < R then c.wr + (R * R - d * d).sqrt else 0.0
    fmax c.sill (fmax (f c.zf) (f c.zr))
  let flare := fun (z : Float) => 0.035 * (Float.exp (-((z - c.zf) * (z - c.zf) * 3.2)) + Float.exp (-((z - c.zr) * (z - c.zr) * 3.2)))
  for side in [1.0, -1.0] do
    let pos := fun (i j : Nat) =>
      let z := sideZ i
      let lo := arch z
      let hi := topY c z - 0.055
      let t := j.toFloat / 10.0
      let y := lerpF lo hi t
      let v := (y - c.sill) / (hi - c.sill)
      let crease := 0.022 * Float.exp (-((v - 0.72) * (v - 0.72) * 90.0))
      let bulge := 1.0 - 0.10 * (1.0 - v) * (1.0 - v) - 0.055 * v * v * v
      (⟨side * (halfW c z * bulge + flare z * (1.0 - v) + crease), y, z⟩ : V3)
    let doorA := lerpF c.za c.zb 0.35
    let doorB := (c.zb + c.zc) * 0.5 - 0.08
    let doorC := c.zc - 0.18
    let mat := fun (i j : Nat) =>
      let z := sideZ i
      let near := fun (a : Float) => (z - a).abs < 0.031
      let g := if j > 0 && (near doorA || near doorC || (near doorB && c.kind != 1)) then 1.0 else 0.0
      let g := if c.kind == 1 && near (c.zd - 0.08) then 1.0 else g
      (paintC, Mat.paint, g)
    grid nz 10 pos mat (side > 0)
    -- dark trim along the sill, handle and mirror
    bx (side * (halfW c 0 * 0.915)) (c.sill - 0.05) 0 0.03 0.07 (c.zf - c.wr - 0.12) black (Mat.plain 150 0)
    bx (side * (halfW c 0 * 0.965)) (c.cowl * 0.86) (doorB + 0.12) 0.022 0.028 0.085 (rgb 200 200 205) (Mat.chrome 60)
    if c.kind != 1 then bx (side * (halfW c 0 * 0.965)) (c.cowl * 0.86) (doorC + 0.16) 0.022 0.028 0.085 (rgb 200 200 205) (Mat.chrome 60)
    ball ⟨side * (halfW c 0 + 0.10), c.cowl + 0.10, c.za - 0.28⟩ ⟨0.11, 0.075, 0.06⟩ 7 paintC Mat.paint
    bx (side * (halfW c 0 + 0.0)) (c.cowl + 0.03) (c.za - 0.28) 0.06 0.03 0.03 black (Mat.plain 150 0)
  -- shell from the front bumper over the top to the rear bumper
  let nNose := 9; let nTop := 40; let nTail := 9
  let nu := nNose + nTop + nTail
  let hx := h - 0.20
  let station := fun (i : Nat) =>
    if i ≤ nNose then
      let t := i.toFloat / nNose.toFloat
      let y := lerpF (c.sill - 0.02) (topY c hx - 0.055) t
      -- the bumper sticks out and the grille leans back
      let out := 0.045 * Float.exp (-((t - 0.32) * (t - 0.32) * 22.0)) - 0.07 * t * t
      (hx + out, y, 1.0)
    else if i < nNose + nTop then
      let t := (i - nNose).toFloat / nTop.toFloat
      let z := lerpF hx (-h + 0.16) t
      (z, topY c z, 0.0)
    else
      let t := (i - nNose - nTop).toFloat / nTail.toFloat
      let y := lerpF (topY c (-h) - 0.055) (c.sill + 0.04) t
      let out := 0.05 * Float.exp (-((t - 0.70) * (t - 0.70) * 22.0)) - 0.03 * (1.0 - t)
      (-h + 0.16 - out, y, -1.0)
  let nv := 20
  let shell := fun (i j : Nat) =>
    let (z, y, e) := station i
    let s := j.toFloat / nv.toFloat * 2.0 - 1.0
    let w := halfW c (clampF z (-h + 0.16) hx) * 0.945
    let a := s.abs
    if e != 0.0 then
      -- plan curvature of bumper
      let bow := (if e > 0 then 0.20 else 0.14) * (1.0 - a * a * a)
      (⟨s * w, y, z + e * bow⟩ : V3)
    else
      let edge := a * a * a * a * a * a
      let bow := (if i == nNose then 0.20 * (1.0 - a * a * a) else 0.0)
      -- two soft ridges on the bonnet
      let ridge := if z > c.za then 0.016 * Float.exp (-((a - 0.62) * (a - 0.62) * 60.0)) else 0.0
      let bed := if c.kind == 1 && z < c.zd - 0.1 && z > -h + 0.26 && a < 0.86 then -0.48 else 0.0
      ⟨s * w, y - 0.055 * edge + ridge + bed, z + bow⟩
  let shellM := fun (i j : Nat) =>
    let s := (j.toFloat + 0.5) / nv.toFloat * 2.0 - 1.0
    let a := s.abs
    if i < nNose then
      if i == 0 then (black, Mat.plain 150 0, 0.0)
      else if i ≤ 2 && a < 0.72 then (rgb 26 26 28, Mat.plain 160 0, 0.0)
      else if i ≥ 6 && i ≤ 7 && a > 0.58 then (rgb 39 48 62, Mat.chrome 84, 0.0)
      else if i ≥ 5 && i ≤ 7 && a < 0.5 then (rgb 29 31 36, Mat.chrome 124, 0.0)
      else (paintC, Mat.paint, 0.0)
    else if i ≥ nNose + nTop then
      let k := i - nNose - nTop
      if k ≥ 7 then (black, Mat.plain 150 0, 0.0)
      else if k ≥ 1 && k ≤ 2 then (black, Mat.dark, 0.0)
      else (paintC, Mat.paint, 0.0)
    else
      let (z, _, _) := station i
      if c.kind == 1 && z < c.zd - 0.1 && z > -h + 0.26 && a < 0.86 then (rgb 44 44 46, Mat.plain 190 0, 0.0)
      else (paintC, Mat.paint, if (z - (c.zd - 0.08)).abs < 0.05 && a < 0.8 && c.kind == 0 then 0.9 else 0.0)
  grid nu nv shell shellM true
  -- Follow the bumper loft so the running lights wrap around the corners.
  let lens := fun (i j : Nat) (t : Float) => (1.0-t) * shell i j + t * shell (i+1) j + (⟨0,0,0.012⟩ : V3)
  for j in [0:20] do
    if j < 4 || j ≥ 16 then
      beam (lens 7 j 0.81) (lens 7 (j+1) 0.81) 0.013 6 0 Mat.head
      if j == 0 || j == 19 then
        let k := if j == 0 then 1 else 19
        beam (lens 6 k 0.08) (lens 7 k 0.81) 0.012 6 0 Mat.head
      else
        let a := lens 6 j 0.74
        let b := lens 6 (j+1) 0.74
        ball ((0.5 : Float) * (a + b)) ⟨0.034,0.029,0.029⟩ 5 0 Mat.head
    if j ≥ 5 && j < 15 then
      for i in [5:8] do
        beam (lens i j 0.42) (lens i (j+1) 0.42) 0.009 5 (rgb 144 154 167) (Mat.chrome 78)
  let badge := lens 6 10 0.42
  ball badge ⟨0.067,0.052,0.025⟩ 7 (rgb 193 201 216) (Mat.chrome 58)
  ball (badge + ⟨0,0,0.014⟩) ⟨0.051,0.039,0.019⟩ 7 black Mat.dark
  -- cabin: windscreen, roof and rear window as one loft
  let nc := 30
  let rail := fun (z : Float) =>
    if z > c.zb then lerpF c.roof (topY c c.za - 0.02) (let t := (z - c.zb) / (c.za - c.zb); t * 0.82 + 0.18 * t * t)
    else if z > c.zc then c.roof - 0.035 * (let t := (z - c.zb) / (c.zc - c.zb); t * t)
    else lerpF (c.roof - 0.035) (topY c c.zd - 0.02) (let t := (c.zc - z) / fmax (c.zc - c.zd) 0.01; t * 0.85 + 0.15 * t * t)
  let cz := fun (i : Nat) =>
    if i ≤ 8 then lerpF c.za c.zb (i.toFloat / 8.0)
    else if i ≤ 20 then lerpF c.zb c.zc ((i.toFloat - 8.0) / 12.0)
    else lerpF c.zc c.zd ((i.toFloat - 20.0) / 10.0)
  -- half width of the cabin at height y, narrower towards the roof
  let cw := fun (z y : Float) =>
    let base := topY c z
    let t := sat ((y - base) / fmax (c.roof - base) 0.1)
    halfW c 0 * (0.90 - (if c.kind == 2 then 0.05 else 0.17) * t)
  let cab := fun (i j : Nat) =>
    let z := cz i
    let s := j.toFloat / 12.0 * 2.0 - 1.0
    let y := rail z
    let w := cw z y
    let a := s.abs
    let out := if i ≤ 8 then 0.07 * (1.0 - a * a) * (1.0 - i.toFloat / 8.0) else if i > 20 then -0.05 * (1.0 - a * a) * ((i.toFloat - 20.0) / 10.0) else 0.0
    (⟨s * w, y + 0.035 * (1.0 - a * a * a) , z + out⟩ : V3)
  let cabM := fun (i j : Nat) =>
    let e := j == 0 || j == 11
    if i ≥ 1 && i < 8 && !e then (0, Mat.glass, 0.0)
    else if i ≥ 21 && i < 29 && !e && c.kind != 2 then (0, Mat.glass, 0.0)
    else if i == 0 || (i == 29 && c.kind != 2) then (black, Mat.plain 120 0, 0.0)
    else (paintC, Mat.paint, 0.0)
  grid nc 12 cab cabM true
  for side in [1.0, -1.0] do
    let sideP := fun (i j : Nat) =>
      let z := cz i
      let top := rail z
      let base := fmin (topY c z - 0.06) top
      let y := lerpF base top (j.toFloat / 6.0)
      (⟨side * cw z y, y, z⟩ : V3)
    let mid := (c.zb + c.zc) * 0.5 - 0.08
    let sideM := fun (i j : Nat) =>
      let z := (cz i + cz (i + 1)) * 0.5
      let frameZ := i < 2 || i ≥ 26 || (i ≥ 19 && i ≤ 21 && c.kind != 1) || (z - mid).abs < 0.055
      let solid := c.kind == 2 && z < 0.55
      if j == 0 || j == 5 || frameZ || solid then (if frameZ && !solid && (z - mid).abs < 0.055 then (black, Mat.plain 60 0, 0.0) else (paintC, Mat.paint, 0.0))
      else (0, Mat.glass, 0.0)
    grid nc 6 sideP sideM (side < 0)
  -- dark underside and wheel wells
  bx 0 (c.sill - 0.04) 0 (c.wid * 0.5 - 0.27) (c.nose * 0.62) (h - 0.42) (rgb 10 10 11) Mat.dark
  -- Recessed tail panel. The lenses sit just proud of the curved bumper.
  let lampY := c.tail - 0.055 - (c.tail - c.sill - 0.095) * 0.22
  let chrome := Mat.chrome 54
  let metal := rgb 230 232 236
  let sport := c.spoiler
  bx 0 (lampY - 0.085) (-h + 0.082) 0.793 0.175 0.076 black Mat.dark
  bx 0 (lampY - 0.012) (-h + 0.003) 0.135 0.024 0.009 metal chrome
  for side in [1.0, -1.0] do
    let n := if sport then 3 else 2
    let w := 0.42 / n.toFloat
    for i in [0:n] do
      let x := side * (0.34 + w * (i.toFloat + 0.5))
      let ht := if sport then 0.14 - 0.014 * i.toFloat else 0.092
      bx x (lampY - ht * 0.5) (-h) (w * 0.39) ht 0.012 0 Mat.tail
      bx x (lampY - ht * 0.27) (-h - 0.013) (w * 0.24) (ht * 0.54) 0.003 black Mat.dark
    bx (side * 0.289) (lampY - 0.027) (-h) 0.028 0.054 0.009 metal chrome
    -- Reflector and exhaust rim with a dark bore
    bx (side * 0.65) (c.sill + 0.157) (-h + 0.007) 0.101 0.027 0.014 0 Mat.tail
    let x := side * 0.57
    let y := c.sill + 0.055
    beam ⟨x, y, -h - 0.083⟩ ⟨x, y, -h + 0.29⟩ 0.071 14 metal chrome
    beam ⟨x, y, -h - 0.086⟩ ⟨x, y, -h - 0.081⟩ 0.053 14 black Mat.dark
  let py := c.sill + 0.185
  bx 0 (py - 0.021) (-h - 0.015) 0.252 0.189 0.041 black Mat.dark
  quadUV ⟨0.226, py, -h - 0.058⟩ ⟨-0.226, py, -h - 0.058⟩
    ⟨-0.226, py + 0.145, -h - 0.058⟩ ⟨0.226, py + 0.145, -h - 0.058⟩ 0 0 1 1 metal Mat.plate
  if sport then
    let y := topY c (-h + 0.2)
    bx 0 (y + 0.11) (-h + 0.2) (c.wid * 0.43) 0.035 0.118 black Mat.dark
    bx 0 (y + 0.105) (-h + 0.078) 0.192 0.025 0.008 0 Mat.tail
    for side in [1.0, -1.0] do
      bx (side * c.wid * 0.32) (y - 0.02) (-h + 0.24) 0.022 0.16 0.07 black Mat.dark
      bx (side * c.wid * 0.43) (y + 0.089) (-h + 0.21) 0.018 0.097 0.148 paintC Mat.paint
      bx (side * 0.255) (c.sill - 0.023) (-h + 0.015) 0.017 0.146 0.132 black Mat.dark
  if c.kind == 1 then
    bx 0 (c.deck - 0.02) (-h + 0.17) (c.wid * 0.44) 0.03 0.03 black (Mat.plain 100 0)
  if c.topper == 1 then
    let y := c.roof + 0.03
    bx 0 y (-0.28) 0.56 0.05 0.13 black (Mat.plain 100 0)
    for s in [1.0, -1.0] do box (s * 0.32) (y + 0.05) (-0.28) 0.22 0.09 0.11 0 0 Mat.siren 0 Mat.siren 1
    -- push bar
    for s in [1.0, -1.0] do beam ⟨s * 0.42, c.sill, h + 0.10⟩ ⟨s * 0.42, c.nose - 0.06, h + 0.10⟩ 0.028 8 black (Mat.plain 90 0)
    beam ⟨-0.46, c.nose - 0.10, h + 0.10⟩ ⟨0.46, c.nose - 0.10, h + 0.10⟩ 0.028 8 black (Mat.plain 90 0)
  if c.topper == 2 then
    box 0 (c.roof + 0.02) (-0.25) 0.34 0.17 0.10 0 (rgb 255 214 90) (Mat.glow 14 90) (rgb 255 214 90) (Mat.glow 14 90) 1

/-- A wheel of radius 1 and width 0.68, with its axle along x. The rim faces +x. -/
def buildWheel : BaseIO Unit := do
  -- tyre profile turned around the axle
  let prof : Array (Float × Float) := #[(0.20, 0.66), (0.33, 0.70), (0.34, 0.86), (0.28, 0.97), (0.14, 1.0), (-0.14, 1.0), (-0.28, 0.97), (-0.34, 0.86), (-0.33, 0.62)]
  grid 36 8 (fun i j => let a := i.toFloat / 36.0 * 2.0 * pi; let (x, r) := prof[j]!; ⟨x, r * a.cos, r * a.sin⟩) (fun _ _ => (rgb 30 30 32, Mat.rubber, 0.0)) true
  -- rim barrel, disc and five twin spokes
  grid 30 2 (fun i j => let a := i.toFloat / 30.0 * 2.0 * pi; let r := #[0.70, 0.62, 0.60][j]!; let x := #[0.31, 0.27, -0.15][j]!; ⟨x, r * a.cos, r * a.sin⟩) (fun _ _ => (rgb 190 192 198, Mat.chrome 70, 0.0)) false
  let k ← count
  vert (-0.02) 0 0 1 0 0 0 0 (rgb 40 40 42) (Mat.chrome 130)
  for i in [0:25] do
    let a := i.toFloat / 24.0 * 2.0 * pi
    vert (-0.02) (0.60 * a.cos) (0.60 * a.sin) 1 0 0 0 0 (rgb 40 40 42) (Mat.chrome 130)
  for i in [0:24] do tri k (k + i.toUInt32 + 1) (k + i.toUInt32 + 2)
  for i in [0:5] do
    for o in [-0.13, 0.13] do
      let a := i.toFloat / 5.0 * 2.0 * pi
      let b := a + o
      let p := fun (r an x w : Float) => (⟨x, r * an.cos - w * an.sin, r * an.sin + w * an.cos⟩ : V3)
      quad (p 0.10 a 0.24 (-0.05)) (p 0.66 b 0.27 (-0.045)) (p 0.66 b 0.27 0.045) (p 0.10 a 0.24 0.05) (rgb 205 207 212) (Mat.chrome 60)
      quad (p 0.10 a 0.24 0.05) (p 0.66 b 0.27 0.045) (p 0.66 b 0.10 0.045) (p 0.10 a 0.08 0.05) (rgb 150 152 158) (Mat.chrome 90)
      quad (p 0.10 a 0.08 (-0.05)) (p 0.66 b 0.10 (-0.045)) (p 0.66 b 0.27 (-0.045)) (p 0.10 a 0.24 (-0.05)) (rgb 150 152 158) (Mat.chrome 90)
    let angle := (i.toFloat + 0.5) * 2.0 * pi / 5.0
    let point := fun (x r : Float) => (⟨x, r * angle.cos, r * angle.sin⟩ : V3)
    beam (point 0.23 0.158) (point 0.29 0.158) 0.032 6 (rgb 61 64 71) (Mat.chrome 68)
  ball ⟨0.22, 0, 0⟩ ⟨0.06, 0.13, 0.13⟩ 8 (rgb 210 212 216) (Mat.chrome 50)

/-- A light helicopter with a bubble cabin, facing +z. The rotors are separate meshes. -/
def buildHeli : BaseIO Unit := do
  let dk := rgb 48 50 54
  -- fuselage of revolution, squashed
  let prof : Array (Float × Float × Float) := #[(2.55, 0.02, -0.25), (2.40, 0.42, -0.18), (1.95, 0.78, -0.02), (1.2, 1.0, 0.1), (0.3, 1.06, 0.14), (-0.6, 0.96, 0.18), (-1.3, 0.66, 0.32), (-1.9, 0.34, 0.46), (-3.4, 0.21, 0.56), (-5.2, 0.14, 0.66), (-5.6, 0.02, 0.68)]
  grid 10 24 (fun i j =>
      let a := j.toFloat / 24.0 * 2.0 * pi
      let (z, r, y) := prof[i]!
      ⟨r * 0.92 * a.sin, 1.45 + y + r * a.cos * (if a.cos < 0 then 0.86 else 1.0), z⟩)
    (fun i j => let front := i < 4; let up := j ≤ 7 || j ≥ 16
                if front && up && i ≥ 0 && !(j == 0 && i == 3) then (0, Mat.glass, 0.0) else (0, Mat.paint, 0.0)) false
  bx 0 2.5 (-0.35) 0.34 0.34 0.85 0 Mat.paint
  beam ⟨0, 2.75, -0.25⟩ ⟨0, 3.12, -0.25⟩ 0.08 10 dk (Mat.chrome 90)
  -- tail fins
  bx 0 1.95 (-5.25) 0.035 1.15 0.26 0 Mat.paint
  bx 0 2.12 (-4.5) 0.85 0.045 0.2 0 Mat.paint
  -- Exhaust shrouds, tail bands and navigation lights.
  let white := rgb 221 221 210
  let alloy := Mat.chrome 94
  for i in [0:3] do
    let z := -3.72 - 0.21 * i.toFloat
    let y := 2.01 + 0.055 * (-z - 3.4)
    let r := 0.217 - 0.039 * (-z - 3.4)
    beam ⟨0,y,z⟩ ⟨0,y + 0.006,z - 0.112⟩ r 18 (if i == 1 then dk else white) (Mat.plain 106 42)
  for side in [1.0,-1.0] do
    let x := side * 0.38
    let nav := if side > 0 then rgb 253 24 21 else rgb 29 255 114
    ball ⟨side * 0.855,2.15,-4.5⟩ ⟨0.062,0.048,0.083⟩ 5 nav (Mat.glow 55 90)
    beam ⟨x,2.52,-0.15⟩ ⟨x,2.48,-1.39⟩ 0.185 12 dk alloy
    beam ⟨x,2.48,-1.38⟩ ⟨x,2.48,-1.48⟩ 0.187 12 white alloy
    beam ⟨x,2.48,-1.475⟩ ⟨x,2.48,-1.49⟩ 0.143 12 (rgb 12 12 15) Mat.dark
    for i in [0:5] do
      let z := -0.39 - i.toFloat * 0.09
      beam ⟨x,2.52,z⟩ ⟨x,2.52,z - 0.029⟩ 0.194 12 (rgb 86 91 98) alloy
    beam ⟨side * 0.77,1.49,1.92⟩ ⟨side * 0.95,1.62,1.22⟩ 0.027 6 dk alloy
    beam ⟨side * 0.95,1.62,1.22⟩ ⟨side * 1.0,1.64,0.31⟩ 0.027 6 dk alloy
    beam ⟨side * 0.951,1.62,1.22⟩ ⟨side * 0.73,2.23,1.19⟩ 0.039 6 dk alloy
  -- skids
  for s in [1.0, -1.0] do
    beam ⟨s * 1.05, 0.06, 1.7⟩ ⟨s * 1.05, 0.06, -1.5⟩ 0.05 8 dk (Mat.chrome 100)
    beam ⟨s * 1.05, 0.06, 1.7⟩ ⟨s * 1.05, 0.3, 2.05⟩ 0.05 8 dk (Mat.chrome 100)
    for z in [0.9, -0.8] do beam ⟨s * 1.05, 0.06, z⟩ ⟨s * 0.4, 0.75, z⟩ 0.045 8 dk (Mat.chrome 100)
  ball ⟨0, 0.62, 1.75⟩ ⟨0.12, 0.12, 0.12⟩ 7 0 Mat.head
  ball ⟨0, 3.12, -5.3⟩ ⟨0.06, 0.06, 0.06⟩ 5 0 Mat.tail

/-- Rotor of radius 1 in the horizontal plane -/
def buildRotor : BaseIO Unit := do
  for i in [0:4] do box 0 (-0.006) 0 1.0 0.012 0.026 (i.toFloat * pi / 2.0) (rgb 40 40 44) (Mat.plain 120 0) (rgb 40 40 44) (Mat.plain 120 0) 3
  cyl 0 (-0.02) 0 0.05 0.04 0.05 12 (rgb 60 60 64) (Mat.chrome 90) true
end Cars
