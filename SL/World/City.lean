import SL.World.Map
import SL.World.Props
/-!
# City builder

Every block gets buildings, gardens or yards that fit its district. Geometry is queued by area as closures, so that the finished mesh is split into pieces that can be culled one by one.
-/
open Mem

structure Chunk where
  first : UInt32
  count : UInt32
  lo : V3
  hi : V3
  deriving Inhabited

/-- one placed tree or prop -/
structure Spot where
  kind : UInt32
  pos : V3
  yaw : Float
  scale : Float
  deriving Inhabited

namespace City
open B Map

def chunkSize : Float := 150.0
def nch : Nat := 21

/-- Plan of the city: geometry actions by area, plus the things that stay individual objects. -/
structure Plan where
  geo : Array (Array (BaseIO Unit)) := Array.replicate (21 * 21) #[]
  spots : Array Spot := #[]
  towers : Array (V3 × Float) := #[]
  signs : Array (V3 × UInt32) := #[]
  parked : Array (V3 × Float) := #[]
  /-- building rectangles for the paper map -/
  marks : Array (V3 × V3 × UInt32) := #[]

instance : Inhabited Plan := ⟨{}⟩

abbrev P := StateT Plan BaseIO

def chunkOf (x z : Float) : Nat :=
  let f := fun (v : Float) => (clampF ((v + 1600.0) / chunkSize) 0.0 20.0).toUInt32.toNat
  let g := fun (v : Float) => (clampF ((v + 1950.0) / chunkSize) 0.0 20.0).toUInt32.toNat
  g z * nch + f x

def geo (x z : Float) (a : BaseIO Unit) : P Unit := modify fun s => { s with geo := s.geo.modify (chunkOf x z) (·.push a) }
def spot (k : Nat) (x y z yaw scale : Float) : P Unit := modify fun s => { s with spots := s.spots.push ⟨k.toUInt32, ⟨x, y, z⟩, yaw, scale⟩ }
def solid (cx cz hx hz y0 y1 yaw : Float) : P Unit := addBox cx cz hx hz y0 y1 yaw
/-- A solid round shape. Boxes turned around the same centre follow the circle to a few centimetres. -/
def disc (cx cz r y0 y1 : Float) : P Unit := do
  let n : Nat := if r > 12.0 then 14 else if r > 5.0 then 10 else if r > 1.5 then 6 else 3
  let a := pi / (2.0 * n.toFloat)
  -- half of the error lies outside and half inside
  let q := r * (1.0 + (1.0 - a.cos) * 0.5)
  for k in [0:n] do solid cx cz (q * a.cos) (q * a.sin) y0 y1 (2.0 * a * k.toFloat)

/-- A solid rectangle with cut corners. -/
def cut (cx cz hx hz c y0 y1 : Float) : P Unit := do
  solid cx cz hx (hz - c) y0 y1 0
  solid cx cz (hx - c) hz y0 y1 0
  let w := c * 0.70711
  for sx in [1.0, -1.0] do for sz in [1.0, -1.0] do
    -- each corner gets a box that lies on the cut edge
    let ex := cx + sx * (hx - c * 0.5 - w * 0.5 * 0.70711); let ez := cz + sz * (hz - c * 0.5 - w * 0.5 * 0.70711)
    if sx * sz > 0.0 then solid ex ez w (w * 0.5) y0 y1 (pi * 0.25) else solid ex ez (w * 0.5) w y0 y1 (pi * 0.25)

def mark (x0 z0 x1 z1 : Float) (c : UInt32) : P Unit := modify fun s => { s with marks := s.marks.push (⟨x0, 0, z0⟩, ⟨x1, 0, z1⟩, c) }

def B0 : Float := G + 0.15

def rect (x0 z0 x1 z1 : Float) : Array V3 := #[⟨x0, 0, z1⟩, ⟨x1, 0, z1⟩, ⟨x1, 0, z0⟩, ⟨x0, 0, z0⟩]
/-- rectangle with cut corners -/
def octo (x0 z0 x1 z1 c : Float) : Array V3 :=
  #[⟨x0 + c, 0, z1⟩, ⟨x1 - c, 0, z1⟩, ⟨x1, 0, z1 - c⟩, ⟨x1, 0, z0 + c⟩, ⟨x1 - c, 0, z0⟩, ⟨x0 + c, 0, z0⟩, ⟨x0, 0, z0 + c⟩, ⟨x0, 0, z1 - c⟩]
def circ (cx cz r : Float) (n : Nat) : Array V3 := (Array.range n).map fun i => let a := i.toFloat / n.toFloat * 2.0 * pi; ⟨cx + r * a.cos, 0, cz - r * a.sin⟩
def scaleAbout (cx cz k : Float) (ps : Array V3) : Array V3 := ps.map fun p => ⟨cx + (p.x - cx) * k, 0, cz + (p.z - cz) * k⟩

def pickC (a b : UInt32) (cs : Array UInt32) : UInt32 := cs[(rndI a b cs.size.toUInt32).toNat]!
def concretes : Array UInt32 := #[rgb 196 188 176, rgb 178 176 172, rgb 206 196 180, rgb 160 158 156, rgb 188 172 154, rgb 212 206 196]
def bricks : Array UInt32 := #[rgb 176 104 82, rgb 154 88 70, rgb 190 126 98, rgb 142 98 84, rgb 200 160 124]
def pastels : Array UInt32 := #[rgb 246 200 178, rgb 178 222 212, rgb 250 226 170, rgb 236 178 190, rgb 190 212 238, rgb 246 238 222]
def sidings : Array UInt32 := #[rgb 226 220 206, rgb 176 196 204, rgb 216 196 160, rgb 170 186 160, rgb 206 170 150, rgb 238 234 226]

/-- shop names, all invented -/
def names : Array String := #["SIMP & SONS DELI", "OMEGA PAWN", "TACTIC TACOS", "LEMMA NADE", "HOLE IN THE PROOF DONUTS", "MONAD BURRITO", "NO GOALS BAR", "DECIDE & CO LAW",
  "SORRY MOTORS", "THE LAZY LIST", "INTRO COFFEE", "EXACT CHANGE", "RING CLEANERS", "FUNCTOR FITNESS", "CURRY IN A HURRY", "CASES LIQUOR", "HAVE BOOKS", "NORM'S GYM", "TYPE O NOODLES", "UNIT PRICE MART",
  "INFER NO PIZZA", "RECURSION RECORDS", "ZORN'S LEMONADE", "WELL FOUNDED BANK", "PARTIAL TAILORS", "CHURCH OF SUSHI"]
def neon : Array UInt32 := #[rgb 255 92 120, rgb 90 210 255, rgb 255 196 70, rgb 130 255 170, rgb 214 130 255, rgb 255 246 230]

/-- things on a roof: parapet, vents, cooling boxes and tanks -/
def roofBits (x0 z0 x1 z1 y : Float) (sd col : UInt32) : BaseIO Unit := do
  let w := x1 - x0; let d := z1 - z0
  let p := 0.22
  for (a, b, hx, hz) in [((x0 + x1) * 0.5, z0 + p, w * 0.5, p), ((x0 + x1) * 0.5, z1 - p, w * 0.5, p), (x0 + p, (z0 + z1) * 0.5, p, d * 0.5 - 2.0 * p), (x1 - p, (z0 + z1) * 0.5, p, d * 0.5 - 2.0 * p)] do
    box a y b hx 0.9 hz 0 (shade col 0.95) Mat.conc (shade col 0.95) Mat.conc 1
  let n := 2 + (rndI sd 41 5).toNat
  for i in [0:n] do
    let q := i.toUInt32 * 7
    let x := lerpF (x0 + 3.0) (x1 - 3.0) (rnd sd (q + 50)); let z := lerpF (z0 + 3.0) (z1 - 3.0) (rnd sd (q + 51))
    let s := 0.8 + 1.1 * rnd sd (q + 52)
    box x y z s (0.9 + 0.8 * rnd sd (q + 53)) (0.7 + 0.8 * rnd sd (q + 54)) 0 (rgb 168 170 170) (Mat.corr sd) (rgb 90 92 94) (Mat.plain 160 80) 1
  if rnd sd 60 < 0.35 && w > 12.0 && d > 12.0 then
    let x := lerpF (x0 + 4.0) (x1 - 4.0) (rnd sd 61); let z := lerpF (z0 + 4.0) (z1 - 4.0) (rnd sd 62)
    for (a, b) in [(-1.0, -1.0), (1.0, -1.0), (-1.0, 1.0), (1.0, 1.0)] do beam ⟨x + a, y, z + b⟩ ⟨x + a, y + 2.6, z + b⟩ 0.08 6 (rgb 80 74 70) (Mat.plain 150 80)
    cyl x (y + 2.6) z 1.6 1.6 2.6 16 (rgb 140 104 78) Mat.wood false
    cyl x (y + 5.2) z 1.75 0.1 1.1 16 (rgb 92 74 62) (Mat.plain 190 0) false

/-- sign with lit letters on a wall; `o` is the wall point, `r` runs along the wall -/
def sign (adv : UInt32) (o r : V3) (w : Float) (sd : UInt32) : BaseIO Unit := do
  let s := names[(rndI sd 70 names.size.toUInt32).toNat]!
  let c := pickC sd 71 neon
  let n := r.cross V3.up
  let h0 := 0.62
  let tw ← textW adv s h0 1
  let h := fmin h0 (h0 * (w - 1.0) / tw)
  let tw := tw * h / h0
  let bg := if rnd sd 72 < 0.5 then rgb 30 32 38 else rgb 226 218 200
  let m := o + (w * 0.5) * r
  box m.x m.y m.z (w * 0.5 - 0.2) (h + 0.5) 0.09 (Float.atan2 n.x n.z) bg (Mat.plain 120 30) bg (Mat.plain 120 30) 3
  text adv s (m + (-tw * 0.5) * r + (0.12 : Float) * n + ⟨0, 0.27, 0⟩) r V3.up h 1 c Mat.glyph

/-- Ground floor with shops, awnings and signs around a rectangle -/
def shops (adv : UInt32) (x0 z0 x1 z1 y1 : Float) (sd col : UInt32) : BaseIO Unit := do
  walls (rect x0 z0 x1 z1) 0 0 col (Mat.shop sd) false
  -- the shop material measures height from the pavement, so the walls carry their own coordinates
  let mut u := 0.0
  let ps := rect x0 z0 x1 z1
  for i in [0:4] do
    let a := ps[i]!; let b := ps[(i + 1) % 4]!
    let l := (b - a).len
    quadUV ⟨a.x, B0, a.z⟩ ⟨b.x, B0, b.z⟩ ⟨b.x, y1, b.z⟩ ⟨a.x, y1, a.z⟩ u 0 (u + l) (y1 - B0) col (Mat.shop (sd + i.toUInt32 * 3))
    u := u + l
    let r := (b - a).norm
    let n := r.cross V3.up
    let k := (l / 12.6).floor
    if k ≥ 1.0 then
      let w := l / k
      for j in [0:k.toUInt32.toNat] do
        let q := sd + (i * 17 + j * 5).toUInt32
        let o := a + (j.toFloat * w) * r + (0.12 : Float) * n
        sign adv ⟨o.x, B0 + 3.32, o.z⟩ r w q
        if rnd q 80 < 0.5 then
          -- striped awning
          let c := pickC q 81 #[rgb 190 60 56, rgb 48 104 92, rgb 52 78 130, rgb 220 170 70]
          for t in [0:8] do
            let f := t.toFloat / 8.0; let g := (t.toFloat + 1.0) / 8.0
            let p0 := o + (w * 0.12 + w * 0.76 * f) * r; let p1 := o + (w * 0.12 + w * 0.76 * g) * r
            let cc := if t % 2 == 0 then c else rgb 238 234 224
            quad (⟨p0.x, B0 + 2.65, p0.z⟩ + 1.5 * n) (⟨p1.x, B0 + 2.65, p1.z⟩ + 1.5 * n) ⟨p1.x, B0 + 3.3, p1.z⟩ ⟨p0.x, B0 + 3.3, p0.z⟩ cc (Mat.plain 220 0)
            quad ⟨p0.x, B0 + 3.28, p0.z⟩ ⟨p1.x, B0 + 3.28, p1.z⟩ (⟨p1.x, B0 + 2.63, p1.z⟩ + 1.5 * n) (⟨p0.x, B0 + 2.63, p0.z⟩ + 1.5 * n) (shade cc 0.6) (Mat.plain 220 0)

/-- Mid-rise block with shops below, a cornice and roof equipment -/
def midrise (adv : UInt32) (x0 z0 x1 z1 h : Float) (sd : UInt32) (style col : UInt32) : P Unit := do
  let cx := (x0 + x1) * 0.5; let cz := (z0 + z1) * 0.5
  solid cx cz ((x1 - x0) * 0.5) ((z1 - z0) * 0.5) (G - 1.0) (B0 + h) 0
  mark x0 z0 x1 z1 (rgb 196 190 178)
  geo cx cz do
    let y1 := B0 + 4.3
    shops adv x0 z0 x1 z1 y1 sd col
    let w := x1 - x0; let d := z1 - z0
    box cx y1 cz (w * 0.5 + 0.25) 0.35 (d * 0.5 + 0.25) 0 (shade col 0.85) Mat.conc (shade col 0.85) Mat.conc 3
    walls (rect x0 z0 x1 z1) (y1 + 0.35) (B0 + h) col (Mat.facade style sd) false
    lid (rect x0 z0 x1 z1) (B0 + h) (rgb 120 116 110) Mat.roof
    box cx (B0 + h - 0.6) cz (w * 0.5 + 0.35) 0.5 (d * 0.5 + 0.35) 0 (shade col 0.9) Mat.conc (shade col 0.9) Mat.conc 3
    roofBits x0 z0 x1 z1 (B0 + h - 0.1) sd col
    if style == 4 then
      -- balconies and a vertical neon fin for beach hotels
      for i in [1:((h - 4.0) / 3.3).floor.toUInt32.toNat] do
        let y := y1 + i.toFloat * 3.3
        for (z, s) in [(z1, 1.0), (z0, -1.0)] do
          box cx y (z + s * 0.75) (w * 0.36) 0.14 0.75 0 (rgb 240 236 226) Mat.conc (rgb 240 236 226) Mat.conc 3
          box cx (y + 0.14) (z + s * 1.46) (w * 0.36) 0.85 0.03 0 0 Mat.glass 0 Mat.glass 0
      let c := pickC sd 90 neon
      -- Double-sided hotel blade facing traffic along the strip.
      let name := #[#["P", "A", "L", "M", "S"], #["T", "I", "D", "A", "L"], #["S", "O", "L"], #["L", "U", "N", "A"], #["W", "A", "V", "E"], #["S", "U", "R", "F"]][(rndI sd 94 6).toNat]!
      let sx := x0 + 1.0
      let sz := z1 + 1.56
      let ht := fmin 1.55 ((h - 6.0) / name.size.toFloat)
      let high := name.size.toFloat * ht + 0.72
      bx sx (y1 + 1.0) sz 0.18 high 0.85 (rgb 24 28 47) (Mat.plain 90 25)
      bx sx (y1 + 1.0) (sz + 0.86) 0.2 high 0.046 c (Mat.glow 26 30)
      for h : i in [0:name.size] do
        let str := name[i]
        let w ← textW adv str ht 1
        let y := y1 + 1.42 + (name.size - i - 1).toFloat * ht
        for side in [-1.0, 1.0] do
          text adv str ⟨sx + side * 0.2, y, sz + side * w * 0.5⟩ ⟨0,0,-side⟩ V3.up ht 1 c Mat.glyph
      box (x0 + 1.0) (y1 + 1.0) (z1 + 0.5) 0.12 (h - 3.0) 0.5 0 c (Mat.glow 30 40) c (Mat.glow 30 40) 1

/-- Portrait displays mounted on the street-facing side of a tower. The supporting
rails and text live in the city mesh, the panel artwork runs in the material. -/
def marquee (adv : UInt32) (cx cz hx hz h : Float) (normal : V3) (sd : UInt32) : P Unit := do
  let id := rndI sd 213 5
  let colour := #[rgb 250 50 105, rgb 31 191 255, rgb 255 150 41, rgb 153 85 255, rgb 20 241 195][id.toNat]!
  let brand := #["SORRY FM", "AXIOM", "TACTIC", "OMEGA", "LEAN"][id.toNat]!
  let line := #["104.0   /   ON AIR", "CITY  TRANSIT", "TACOS  24H", "AFTER  DARK", "BUILD   TOMORROW"][id.toNat]!
  let r := V3.up.cross normal
  let w := fmin 13.0 (0.96 * (if normal.x == 0 then hx else hz))
  let ht := fmin (h * 0.40) (w * 1.68)
  let dep := if normal.x == 0 then hz else hx
  let o := (⟨cx, B0 + 7.1, cz⟩ : V3) + (dep + 0.63) * normal
  let pos := fun (u v d : Float) => o + u * r + v * V3.up + d * normal
  let yaw := Float.atan2 normal.x normal.z
  let light := pos 0 (-3.2) 4.0
  modify fun s => { s with signs := s.signs.push (light, colour) }
  geo cx cz do
    let panel := fun (u v d width height depth : Float) (c mat : UInt32) => do
      let a := pos u v d
      box a.x a.y a.z (width * 0.5) height depth yaw c mat c mat 3
    let grey := rgb 43 50 65
    let steel := Mat.plain 90 92
    panel 0 (-0.31) (-0.42) (w + 0.6) (ht + 0.62) 0.4 grey steel
    for side in [-1.0,1.0] do
      let x := side * (w * 0.5 + 0.32)
      panel x (-0.54) (-0.2) 0.32 (ht + 1.1) 0.39 grey steel
      panel x 0 0.21 0.10 ht 0.025 colour (Mat.glow 24 34)
      for j in [0:4] do
        let y := j.toFloat * ht / 3.0
        panel (x * 0.83) y (-1.49) 0.21 0.28 1.58 grey steel
    quadUV (pos (-w * 0.5) 0 0) (pos (w * 0.5) 0 0) (pos (w * 0.5) ht 0) (pos (-w * 0.5) ht 0) 0 0 1 1 colour (Mat.mk 29 id (sd &&& 255) 0)
    let caption := fun (str : String) (v size : Float) (col : UInt32) => do
      let tw ← textW adv str 1 1
      let sc := fmin (size * ht) (0.87 * w / tw)
      text adv str (pos (-0.5 * tw * sc) (v * ht) 0.038) r V3.up sc 1 col Mat.glyph
    caption brand 0.19 0.158 (rgb 255 241 209)
    caption line 0.077 0.054 colour
    -- Double doors, backlit fascia and a two-sided blade sign at pavement level.
    let ivory := rgb 235 236 216
    let trim := rgb 102 116 132
    let glow := Mat.glow 21 56
    let wall := -0.63 - 0.07 * dep
    let word := #[#["B","A","R"], #["H","U","B"], #["E","A","T"], #["I","N","N"], #["L","A","B"]][id.toNat]!
    let name := #["STEREO", "METRO", "TACTIC", "HOTEL", "TYPE"][id.toNat]!
    let wide := fmin 4.1 (w * 0.37)
    panel 0 (-3.68) (wall + 0.95) (2*wide) 0.31 1.67 grey steel
    panel 0 (-3.49) (wall + 2.64) (2*wide) 0.058 0.036 colour glow
    panel 0 (-3.38) (wall + 0.14) (2 * wide - 0.18) 1.39 0.29 grey steel
    let tw ← textW adv name 1 1
    let sc := fmin 0.83 ((2 * wide - 0.52) / tw)
    text adv name (pos (-0.5 * tw * sc) (-3.14) (wall + 0.46)) r V3.up sc 1 ivory Mat.glyph
    for side in [-1.0,1.0] do
      panel (side * 1.42) (-7.10) (wall + 0.018) 0.16 3.44 0.31 trim steel
      panel (side * 1.42) (-6.65) (wall + 0.34) 0.049 2.57 0.018 colour glow
      panel (side * 0.67) (-7.10) (wall + 0.07) 1.31 3.42 0.046 (rgb 37 55 76) (Mat.plain 27 176)
      for y in [-6.56,-4.29] do panel (side * 0.67) y (wall + 0.13) 1.31 0.057 0.014 trim steel
      panel (side * 0.21) (-6.4) (wall + 0.18) 0.044 1.1 0.034 ivory steel
      panel (side * wide * 0.75) (-3.712) (wall + 1.26) 0.09 0.041 0.95 ivory glow
      beam (pos (side * wide * 0.92) (-2.06) (wall - 0.43)) (pos (side * wide * 0.92) (-3.38) (wall + 2.34)) 0.038 5 trim steel
    let u := wide + 0.24
    panel u (-4.25) (wall + 1.31) 0.18 3.47 1.77 grey steel
    panel u (-4.25) (wall + 3.09) 0.20 3.47 0.035 colour glow
    for side in [-1.0,1.0] do
      let right := (-side) * normal
      for i in [0:3] do
        let txt := word[i]!
        let width ← textW adv txt 0.82 1
        let anchor := pos (u + 0.107 * side) (-1.81 - i.toFloat * 1.02) (wall + 2.1)
        text adv txt (anchor - (0.5 * width) * right) right V3.up 0.82 1 colour Mat.glyph

/-- Downtown tower in tiers. The outline, number of tiers and crown vary with the seed. -/
def tower (adv : UInt32) (cx cz hx hz h : Float) (sd : UInt32) : P Unit := do
  modify fun s => { s with towers := s.towers.push (⟨cx,0,cz⟩, fmin hx hz) }
  let shape := rndI sd 1 4
  let style := #[(0 : UInt32), 7, 3, 0, 1, 7][(rndI sd 2 6).toNat]!
  let col := if style == 1 then pickC sd 3 concretes else pickC sd 3 #[rgb 120 124 130, rgb 196 192 184, rgb 74 78 86, rgb 168 150 128]
  let outline := if shape == 0 then rect (cx - hx) (cz - hz) (cx + hx) (cz + hz)
    else if shape == 1 then octo (cx - hx) (cz - hz) (cx + hx) (cz + hz) (fmin hx hz * 0.36)
    else if shape == 2 then circ cx cz (fmin hx hz) 36
    else octo (cx - hx) (cz - hz) (cx + hx) (cz + hz) (fmin hx hz * 0.14)
  let r := if shape == 2 then fmin hx hz else 0.0
  let (bx', bz') := if shape == 2 then (r * 0.9, r * 0.9) else (hx, hz)
  let tiers := if h > 110.0 then 3 else if h > 60.0 then 2 else 1
  -- the solid shape follows the drawn outline: a lobby that stands back, then the tiers
  let body := fun (k y0 y1 : Float) =>
    if shape == 0 then solid cx cz (hx * k) (hz * k) y0 y1 0
    else if shape == 2 then disc cx cz (r * k) y0 y1
    else cut cx cz (hx * k) (hz * k) (fmin hx hz * k * (if shape == 1 then 0.36 else 0.14)) y0 y1
  body 0.93 (G - 1.0) (B0 + 6.6)
  for i in [0:outline.size] do
    if shape != 2 || i % 3 == 0 then
      let p := (0.97 : Float) * (outline[i]! - ⟨cx, 0, cz⟩) + ⟨cx, 0, cz⟩
      solid p.x p.z 0.46 0.46 (G - 1.0) (B0 + 6.6) 0
  let tops : Array Float := if tiers == 1 then #[1.0] else if tiers == 2 then #[0.62, 1.0] else #[0.5, 0.8, 1.0]
  for t in [0:tiers] do body (1.0 - 0.14 * t.toFloat) (if t == 0 then B0 + 6.4 else B0 + h * tops[t - 1]! - 0.5) (B0 + h * tops[t]!)
  let kTop := 1.0 - 0.14 * (tiers - 1).toFloat
  if rndI sd 4 4 == 1 then body (kTop * 0.62) (B0 + h - 0.5) (B0 + h + 7.0)
  if rndI sd 4 4 == 2 then disc cx cz 7.5 (B0 + h - 0.5) (B0 + h + 0.5)
  if rndI sd 4 4 == 3 then solid cx cz (bx' * kTop * 0.55) (bz' * kTop * 0.55) (B0 + h - 0.5) (B0 + h + 5.0) 0
  mark (cx - bx') (cz - bz') (cx + bx') (cz + bz') (rgb 178 182 192)
  geo cx cz do
    -- lobby with columns
    walls (scaleAbout cx cz 0.93 outline) B0 (B0 + 6.6) (rgb 190 186 176) (Mat.facade 0 sd) (shape == 2)
    for i in [0:outline.size] do
      if shape != 2 || i % 3 == 0 then
        let p := (0.97 : Float) * (outline[i]! - ⟨cx, 0, cz⟩) + ⟨cx, 0, cz⟩
        cyl p.x B0 p.z 0.55 0.55 6.6 14 (rgb 206 200 188) Mat.conc false
    let mut y := B0 + 6.6
    lid (scaleAbout cx cz 1.02 outline) y (rgb 150 148 142) Mat.roof
    for t in [0:tiers] do
      let k := 1.0 - 0.14 * t.toFloat
      let top := B0 + h * (if tiers == 1 then 1.0 else if tiers == 2 then #[0.62, 1.0][t]! else #[0.5, 0.8, 1.0][t]!)
      let o := scaleAbout cx cz k outline
      walls o y top col (Mat.facade style (sd + t.toUInt32)) (shape == 2)
      lid o top (rgb 128 126 122) Mat.roof
      let e := scaleAbout cx cz (k * 1.012) outline
      walls e (top - 1.2) (top + 1.1) (shade col 0.7) (Mat.plain 80 150) (shape == 2)
      -- Light reveals and corner fins give the towers a silhouette at street level.
      if h > 65.0 then
        let accent := pickC sd 67 #[rgb 252 172 94, rgb 59 204 234, rgb 255 95 102]
        walls (scaleAbout cx cz (k * 1.014) outline) (top - 0.96) (top - 0.66) accent (Mat.glow 22 5) (shape == 2)
        if shape != 2 then
          for p in o do
            bx p.x y p.z 0.33 (top - y + 1.5) 0.33 (shade col 1.15) (Mat.plain 100 88)
      -- inside of the parapet
      walls (scaleAbout cx cz (k * 0.985) outline).reverse (top - 0.1) (top + 1.1) (shade col 0.7) Mat.conc (shape == 2)
      y := top
    let k := 1.0 - 0.14 * (tiers - 1).toFloat
    let crown := rndI sd 4 4
    if crown == 0 then
      beam ⟨cx, y, cz⟩ ⟨cx, y + h * 0.17 + 6.0, cz⟩ 0.42 8 (rgb 200 202 206) (Mat.chrome 80)
      ball ⟨cx, y + h * 0.17 + 6.2, cz⟩ ⟨0.5, 0.5, 0.5⟩ 6 (rgb 255 60 50) (Mat.glow 90 40)
    else if crown == 1 then
      let o := scaleAbout cx cz (k * 0.62) outline
      walls o y (y + 7.0) (rgb 46 63 80) (Mat.facade 3 sd) (shape == 2)
      for b in [0:3] do
        let yy := y + 4.5 + b.toFloat * 0.84
        walls (scaleAbout cx cz (k * 0.625) outline) yy (yy + 0.37) (pickC sd 5 neon) (Mat.glow 28 12) (shape == 2)
      lid o (y + 7.0) (rgb 90 90 94) Mat.roof
    else if crown == 2 then
      cyl cx y cz 7.5 7.5 0.5 28 (rgb 90 94 98) Mat.conc true
      quad ⟨cx - 2.2, y + 0.52, cz + 0.5⟩ ⟨cx + 2.2, y + 0.52, cz + 0.5⟩ ⟨cx + 2.2, y + 0.52, cz - 0.5⟩ ⟨cx - 2.2, y + 0.52, cz - 0.5⟩ (rgb 250 220 90) (Mat.plain 150 0)
      for s in [-2.2, 2.2] do quad ⟨cx + s - 0.5, y + 0.53, cz + 3⟩ ⟨cx + s + 0.5, y + 0.53, cz + 3⟩ ⟨cx + s + 0.5, y + 0.53, cz - 3⟩ ⟨cx + s - 0.5, y + 0.53, cz - 3⟩ (rgb 250 220 90) (Mat.plain 150 0)
    else
      box cx y cz (bx' * k * 0.55) 5.0 (bz' * k * 0.55) 0 (rgb 150 152 154) (Mat.corr sd) (rgb 110 110 110) Mat.roof 1
      let s := #["LAKE BANK", "TURNSTILE", "AXIOM", "MATHLIB", "PROP INC", "AESOP"][(rndI sd 6 6).toNat]!
      let ht := 3.6
      let w ← textW adv s ht 1
      let c := pickC sd 7 neon
      text adv s ⟨cx - w * 0.5, y + 1.0, cz + bz' * k * 0.55 + 0.3⟩ ⟨1, 0, 0⟩ V3.up ht 1 c Mat.glyph
      text adv s ⟨cx + w * 0.5, y + 1.0, cz - bz' * k * 0.55 - 0.3⟩ ⟨-1, 0, 0⟩ V3.up ht 1 c Mat.glyph

/-- House with a gable roof, porch, drive and garden. `f` is +1 when it faces +z and -1 when it faces -z. -/
def house (cx cz f : Float) (sd : UInt32) : P Unit := do
  let w := rndR sd 1 5.2 6.6; let d := rndR sd 2 4.2 5.2
  let two := rnd sd 3 < 0.45
  let h := if two then 6.0 else 3.2
  let col := pickC sd 4 sidings
  let rc := pickC sd 5 #[rgb 150 84 64, rgb 96 92 92, rgb 122 98 80, rgb 84 96 106]
  solid cx cz w d (G - 1.0) (B0 + h) 0
  -- the roof can be walked on, and the porch is a step with two posts
  for s in [1.0, -1.0] do addDeck ⟨cx, B0 + h + 2.3, cz⟩ ⟨cx, B0 + h - 0.2, cz + s * (d + 0.55)⟩ (w + 0.55)
  solid (cx - 1.0) (cz + f * (d + 1.1)) 2.0 1.1 (G - 1.0) (B0 + 0.25) 0
  for s in [-2.8, 0.8] do solid (cx + s) (cz + f * (d + 2.0)) 0.09 0.09 G (B0 + 2.65) 0
  mark (cx - w) (cz - d) (cx + w) (cz + d) (rgb 214 190 160)
  spot (if rnd sd 6 < 0.6 then Props.oak else Props.palm) (cx + w + 1.6) B0 (cz + f * (d + 3.0)) (rnd sd 7 * 6.0) (rndR sd 8 0.75 1.05)
  for i in [0:4] do spot Props.bush (cx - w * 0.8 + i.toFloat * 1.3) B0 (cz + f * (d + 0.7)) (rnd sd (i.toUInt32 + 20) * 6.0) (rndR sd (i.toUInt32 + 30) 0.8 1.2)
  geo cx cz do
    walls (rect (cx - w) (cz - d) (cx + w) (cz + d)) B0 (B0 + h) col (Mat.facade 5 sd) false
    -- gable roof along x
    let y := B0 + h; let r := 2.3; let o := 0.55
    let e := fun (x z y : Float) => (⟨cx + x, y, cz + z⟩ : V3)
    quad (e (-w - o) (d + o) (y - 0.2)) (e (w + o) (d + o) (y - 0.2)) (e (w + o) 0 (y + r)) (e (-w - o) 0 (y + r)) rc Mat.tile
    quad (e (w + o) (-d - o) (y - 0.2)) (e (-w - o) (-d - o) (y - 0.2)) (e (-w - o) 0 (y + r)) (e (w + o) 0 (y + r)) rc Mat.tile
    quad (e (-w - o) (-d - o) (y - 0.22)) (e (w + o) (-d - o) (y - 0.22)) (e (w + o) (d + o) (y - 0.22)) (e (-w - o) (d + o) (y - 0.22)) (rgb 230 226 216) (Mat.plain 200 0)
    for s in [1.0, -1.0] do
      let k ← count
      let x := cx + s * w
      for (z, yy) in [(d, y), (-d, y), (0.0, y + r * 0.92)] do vert x yy (cz + z) s 0 0 z yy col (Mat.plain 200 0)
      if s > 0 then tri k (k + 1) (k + 2) else tri (k + 1) k (k + 2)
    -- porch, door, garage and chimney
    let zf := cz + f * (d + 1.1)
    box (cx - 1.0) B0 zf 2.0 0.25 1.1 0 (rgb 170 162 150) Mat.wood (rgb 170 162 150) Mat.wood 1
    for s in [-2.8, 0.8] do bx (cx + s) (B0 + 0.25) (cz + f * (d + 2.0)) 0.09 2.4 0.09 (rgb 240 236 228) (Mat.plain 150 0)
    box (cx - 1.0) (B0 + 2.65) zf 2.2 0.16 1.25 0 rc (Mat.plain 190 0) rc (Mat.plain 190 0) 3
    bx (cx - 1.0) (B0 + 0.25) (cz + f * (d + 0.03)) 0.5 2.1 0.05 (pickC sd 9 #[rgb 150 50 44, rgb 40 74 92, rgb 60 88 66, rgb 90 60 40]) (Mat.plain 110 0)
    bx (cx + w - 1.7) B0 (cz + f * (d + 0.03)) 1.35 2.2 0.05 (rgb 236 232 224) (Mat.corr 3)
    bx (cx + w * 0.4) (y + 0.4) (cz - f * d * 0.4) 0.42 2.7 0.42 (rgb 160 96 76) Mat.brick
    -- drive and garden path
    floorAt (cx + w - 3.2) (fmin (cz + f * d) (cz + f * (d + 9.0))) (cx + w - 0.2) (fmax (cz + f * d) (cz + f * (d + 9.0))) (B0 + 0.03) (rgb 176 172 164) Mat.conc

/-- Ground of a block: kerb, pavement and the inside -/
def blockBase (x0 z0 x1 z1 : Float) (inner innerMat walkCol : UInt32) : P Unit := do
  let s := side
  let cx := (x0 + x1) * 0.5; let cz := (z0 + z1) * 0.5
  geo cx cz do
    walls (rect x0 z0 x1 z1) (G - 0.1) B0 (rgb 168 164 156) Mat.conc false
    for (a, b, c, d) in [(x0, z0, x1, z0 + s), (x0, z1 - s, x1, z1), (x0, z0 + s, x0 + s, z1 - s), (x1 - s, z0 + s, x1, z1 - s)] do
      floorAt a b c d B0 walkCol Mat.walk
    floorAt (x0 + s) (z0 + s) (x1 - s) (z1 - s) B0 inner innerMat

/-- Split a rectangle into lots until each side is short enough. -/
partial def lots (x0 z0 x1 z1 mx : Float) (sd : UInt32) (acc : Array (Float × Float × Float × Float)) : Array (Float × Float × Float × Float) :=
  let w := x1 - x0; let d := z1 - z0
  if w < mx && d < mx then acc.push (x0, z0, x1, z1)
  else
    let t := rndR sd 1 0.40 0.60
    if w > d then lots (x0 + w * t) z0 x1 z1 mx (sd * 3 + 1) (lots x0 z0 (x0 + w * t) z1 mx (sd * 3 + 2) acc)
    else lots x0 (z0 + d * t) x1 z1 mx (sd * 3 + 1) (lots x0 z0 x1 (z0 + d * t) mx (sd * 3 + 2) acc)

def containers (x0 z0 x1 z1 : Float) (sd : UInt32) : P Unit := do
  -- rows of stacked shipping containers, 12.2 by 2.44 by 2.6 metres
  let nx := ((x1 - x0) / 14.0).floor.toUInt32.toNat; let nz := ((z1 - z0) / 9.0).floor.toUInt32.toNat
  for i in [0:nx] do for j in [0:nz] do
    let q := sd + (i * 31 + j * 7).toUInt32
    let n := (rndI q 1 4).toNat
    let x := x0 + 7.0 + i.toFloat * 14.0; let z := z0 + 4.0 + j.toFloat * 9.0
    if n > 0 then
      solid x z 6.1 1.22 (G - 1.0) (B0 + n.toFloat * 2.6) 0
      geo x z do
        for k in [0:n] do
          let c := pickC q (k.toUInt32 + 10) #[rgb 186 74 52, rgb 46 104 150, rgb 206 160 60, rgb 66 124 92, rgb 200 200 196, rgb 120 60 90, rgb 226 122 50]
          box (x + rndR q (k.toUInt32 + 20) (-0.15) 0.15) (B0 + k.toFloat * 2.6) z 6.1 2.55 1.22 0 c (Mat.corr (q + k.toUInt32)) c (Mat.corr q) 1

def block (adv : UInt32) (i j : Nat) : P Unit := do
  let x0 := xs[i]! + hw; let x1 := xs[i + 1]! - hw
  let z0 := zs[j]! + hw; let z1 := zs[j + 1]! - hw
  let cx := (x0 + x1) * 0.5; let cz := (z0 + z1) * 0.5
  let sd := hash2 (i * 57 + 11).toUInt32 (j * 131 + 5).toUInt32
  let grey := rgb 170 166 158
  let s := side + 0.8
  let (a0, b0, a1, b1) := (x0 + s, z0 + s, x1 - s, z1 - s)
  match district cx cz with
  | .downtown => do
    blockBase x0 z0 x1 z1 (rgb 178 172 162) Mat.walk grey
    let near := 1.0 - sat ((((cx - 110.0) * (cx - 110.0) + (cz + 90.0) * (cz + 90.0)).sqrt) / 330.0)
    let one := rnd sd 1 < 0.4
    let tl := if one then #[(a0 + 9.0, b0 + 9.0, a1 - 9.0, b1 - 9.0)] else lots a0 b0 a1 b1 62.0 sd #[]
    for h : k in [0:tl.size] do
      let (p, q, r, t) := tl[k]
      let e := sd + k.toUInt32 * 13
      let hx := fmin ((r - p) * 0.5 - 3.0) 24.0; let hz := fmin ((t - q) * 0.5 - 3.0) 24.0
      let ht := (28.0 + 52.0 * rnd e 1 + 165.0 * near * near * (0.35 + 0.65 * rnd e 2)) * (if one then 1.18 else 0.85)
      if ht < 38.0 then midrise adv (p + 2.0) (q + 2.0) (r - 2.0) (t - 2.0) (ht * 0.7) e 3 (pickC e 3 concretes)
      else
        let x := (p + r) * 0.5; let z := (q + t) * 0.5
        tower adv x z hx hz ht e
        let alongX := fmin (p - a0) (a1 - r) < 1.0
        let alongZ := fmin (q - b0) (b1 - t) < 1.0
        let radius := fmin hx hz
        let round := rndI e 1 4 == 2
        let rx := if round then radius else hx
        let rz := if round then radius else hz
        if alongX && rnd e 53 < 0.67 then
          marquee adv x z rx rz ht ⟨if x < cx then -1 else 1,0,0⟩ (e + 35)
        if alongZ && rnd e 52 < 0.66 then
          marquee adv x z rx rz ht ⟨0,0,if z < cz then -1 else 1⟩ (e + 81)
    for k in [0:6] do
      let u := (k.toFloat + 0.5) / 6.0
      if k % 2 == 0 then
        for x in [x0 + 3.4, x1 - 3.4] do
          spot Props.palm x B0 (lerpF z0 z1 u) (u * 19.0) (rndR sd (k.toUInt32 + 310) 1.15 1.84)
      spot Props.oak (lerpF x0 x1 u) B0 (z0 + 2.2) (u * 40.0) 0.72
      spot Props.oak (lerpF x0 x1 u) B0 (z1 - 2.2) (u * 50.0) 0.72
  | .midtown => do
    blockBase x0 z0 x1 z1 (rgb 128 124 118) Mat.conc grey
    let ls := lots a0 b0 a1 b1 36.0 sd #[]
    for h : k in [0:ls.size] do
      let (p, q, r, t) := ls[k]
      let e := sd + k.toUInt32 * 29
      let brick := rnd e 1 < 0.55
      if rnd e 9 < 0.08 then
        -- a parking lot instead of a building
        geo ((p + r) * 0.5) ((q + t) * 0.5) do
          quadUV ⟨p, B0 + 0.03, t⟩ ⟨r, B0 + 0.03, t⟩ ⟨r, B0 + 0.03, q⟩ ⟨p, B0 + 0.03, q⟩ 0 0 (r - p) (t - q) 0 (Mat.road 0 5)
        modify fun s => { s with parked := s.parked.push (⟨p + 6.0, B0, (q + t) * 0.5⟩, 0.0) }
      else
        midrise adv (p + 0.15) (q + 0.15) (r - 0.15) (t - 0.15) (9.0 + 20.0 * rnd e 2 * rnd e 3 + 9.0 * rnd e 4) e (if brick then 2 else 1) (pickC e 5 (if brick then bricks else concretes))
    for k in [0:5] do
      let u := (k.toFloat + 0.5) / 5.0
      spot Props.oak (x0 + 2.2) B0 (lerpF z0 z1 u) (u * 40.0) 0.7
      spot Props.oak (x1 - 2.2) B0 (lerpF z0 z1 u) (u * 50.0) 0.7
  | .beach => do
    blockBase x0 z0 x1 z1 (rgb 206 186 160) Mat.walk (rgb 214 188 168)
    let ls := lots a0 b0 a1 b1 44.0 sd #[]
    for h : k in [0:ls.size] do
      let (p, q, r, t) := ls[k]
      let e := sd + k.toUInt32 * 29
      let g := if t > b1 - 1.0 then 7.0 else 1.6
      midrise adv (p + 1.6) (q + 1.6) (r - 1.6) (t - g) (11.0 + 20.0 * rnd e 2) e 4 (pickC e 5 pastels)
      if g > 2.0 then
        for m in [0:3] do spot Props.parasol (lerpF p r ((m.toFloat + 0.5) / 3.0)) B0 (t - 3.4) (m.toFloat) 0.9
    for k in [0:7] do
      let u := (k.toFloat + 0.5) / 7.0
      spot Props.palm (lerpF x0 x1 u) B0 (z1 - 2.0) (u * 40.0) (rndR sd (k.toUInt32 + 3) 0.95 1.25)
      spot Props.palm (lerpF x0 x1 u) B0 (z0 + 2.0) (u * 50.0) (rndR sd (k.toUInt32 + 13) 0.95 1.25)
  | .homes => do
    blockBase x0 z0 x1 z1 (rgb 120 150 80) Mat.ground (rgb 186 182 172)
    let n := ((x1 - x0) / 17.5).floor
    for k in [0:n.toUInt32.toNat] do
      let x := x0 + (k.toFloat + 0.5) * (x1 - x0) / n
      house x (z0 + 15.5) (-1.0) (sd + k.toUInt32 * 3)
      house x (z1 - 15.5) 1.0 (sd + k.toUInt32 * 3 + 100)
      if rnd sd (k.toUInt32 + 50) < 0.5 then
        spot Props.oak (x + 4.0) B0 (cz + rndR sd (k.toUInt32 + 60) (-9.0) 9.0) k.toFloat (rndR sd (k.toUInt32 + 70) 0.8 1.2)
      -- back fences
      geo x cz do
        let fx := x + (x1 - x0) / n * 0.5
        bx fx B0 cz 0.04 1.5 14.0 (rgb 176 140 104) Mat.wood
      solid (x + (x1 - x0) / n * 0.5) cz 0.05 14.0 G (B0 + 1.5) 0
    solid cx cz ((x1 - x0) * 0.5 - 8.0) 0.08 G (B0 + 1.5) 0
    geo cx cz do bx cx B0 cz ((x1 - x0) * 0.5 - 8.0) 1.5 0.05 (rgb 176 140 104) Mat.wood
  | .docks => do
    blockBase x0 z0 x1 z1 (rgb 134 130 124) Mat.conc grey
    if rnd sd 1 < 0.45 then containers (a0 + 3.0) (b0 + 3.0) (a1 - 3.0) (b1 - 3.0) sd
    else if rnd sd 1 < 0.6 then
      -- tank farm
      for k in [0:2] do for m in [0:2] do
        let x := lerpF a0 a1 (0.28 + 0.44 * k.toFloat); let z := lerpF b0 b1 (0.28 + 0.44 * m.toFloat)
        let r := rndR sd (k * 2 + m).toUInt32 10.0 15.0; let h := rndR sd (k * 2 + m + 9).toUInt32 9.0 15.0
        disc x z r G (B0 + h)
        mark (x - r * 0.8) (z - r * 0.8) (x + r * 0.8) (z + r * 0.8) (rgb 214 212 204)
        geo x z do
          cyl x B0 z r r h 40 (rgb 224 220 210) (Mat.plain 110 60) false
          cyl x (B0 + h) z r 0.5 1.8 40 (rgb 206 202 194) (Mat.plain 120 60) false
          cyl x (B0 + h * 0.62) z (r + 0.04) (r + 0.04) (h * 0.14) 40 (pickC sd 8 #[rgb 206 80 50, rgb 50 110 150]) (Mat.plain 110 60) false
          for q in [0:18] do
            let a := q.toFloat * 0.12
            bx (x + (r + 0.6) * a.cos) (B0 + q.toFloat * h / 18.0) (z + (r + 0.6) * a.sin) 0.5 0.08 0.5 (rgb 90 94 96) (Mat.plain 120 120)
    else
      for h : k in [0:(lots a0 b0 a1 b1 70.0 sd #[]).size] do
        let (p, q, r, t) := (lots a0 b0 a1 b1 70.0 sd #[])[k]!
        let e := sd + k.toUInt32
        let h' := rndR e 3 8.0 13.0
        let (hx, hz) := ((r - p) * 0.5 - 4.0, (t - q) * 0.5 - 4.0)
        let (mx, mz) := ((p + r) * 0.5, (q + t) * 0.5)
        solid mx mz hx hz (G - 1.0) (B0 + h') 0
        mark (mx - hx) (mz - hz) (mx + hx) (mz + hz) (rgb 176 160 140)
        geo mx mz do
          let c := pickC e 4 #[rgb 176 170 158, rgb 128 144 152, rgb 172 132 100, rgb 150 154 138]
          walls (rect (mx - hx) (mz - hz) (mx + hx) (mz + hz)) B0 (B0 + h') c (Mat.facade 6 e) false
          -- saw-tooth roof
          let n := (hx * 2.0 / 9.0).ceil
          for m in [0:n.toUInt32.toNat] do
            let u0 := mx - hx + m.toFloat * (2.0 * hx / n); let u1 := u0 + 2.0 * hx / n
            let y := B0 + h'
            quad ⟨u0, y, mz + hz⟩ ⟨u1, y + 2.6, mz + hz⟩ ⟨u1, y + 2.6, mz - hz⟩ ⟨u0, y, mz - hz⟩ (rgb 140 140 136) (Mat.corr e)
            quad ⟨u1, y, mz + hz⟩ ⟨u1, y, mz - hz⟩ ⟨u1, y + 2.6, mz - hz⟩ ⟨u1, y + 2.6, mz + hz⟩ 0 Mat.glass
            for z in [mz + hz, mz - hz] do
              let k ← count
              let nz := signF (z - mz)
              for (a, b) in [(u0, y), (u1, y), (u1, y + 2.6)] do vert a b z 0 0 nz a b c (Mat.corr e)
              if nz > 0 then tri k (k + 1) (k + 2) else tri (k + 1) k (k + 2)
          for m in [0:3] do bx (lerpF (mx - hx) (mx + hx) ((m.toFloat + 0.5) / 3.0)) B0 (mz + hz + 0.02) 2.4 4.6 0.05 (rgb 196 198 194) (Mat.corr 9)
  | .park => pure ()

/-- The park covers four blocks: paths, a lake with an island and a bandstand. -/
def parkArea : P Unit := do
  let i := 6; let j := 5
  for a in [0:2] do for b in [0:2] do
    let x0 := xs[i + a]! + hw; let x1 := xs[i + a + 1]! - hw; let z0 := zs[j + b]! + hw; let z1 := zs[j + b + 1]! - hw
    let sd := (a * 7 + b * 3 + 90).toUInt32
    blockBase x0 z0 x1 z1 (rgb 110 150 70) Mat.ground (rgb 190 184 172)
    mark (x0 + 4.0) (z0 + 4.0) (x1 - 4.0) (z1 - 4.0) (rgb 122 160 92)
    let cx := (x0 + x1) * 0.5; let cz := (z0 + z1) * 0.5
    geo cx cz do
      floorAt (cx - 1.6) (z0 + 4.0) (cx + 1.6) (z1 - 4.0) (B0 + 0.03) (rgb 206 184 150) Mat.conc
      floorAt (x0 + 4.0) (cz - 1.6) (x1 - 4.0) (cz + 1.6) (B0 + 0.031) (rgb 206 184 150) Mat.conc
      -- fountain
      cyl cx B0 cz 5.0 5.0 0.55 36 (rgb 196 188 174) Mat.conc false
      cyl cx (B0 + 0.42) cz 4.6 4.6 0.02 36 (rgb 40 80 90) (Mat.mk 23 8 0 0) true
      cyl cx B0 cz 0.8 0.5 1.5 18 (rgb 206 198 184) Mat.conc true
      cyl cx (B0 + 1.5) cz 1.7 1.9 0.25 24 (rgb 206 198 184) Mat.conc true
      cyl cx (B0 + 1.7) cz 0.4 0.25 0.9 14 (rgb 206 198 184) Mat.conc true
    disc cx cz 5.0 G (B0 + 0.55)
    disc cx cz 0.8 G (B0 + 1.75)
    -- Twin avenues, with gaps at the park entrances and ground cover at the trunks.
    for x in [x0 + 6.8, x1 - 6.8] do
      for k in [0:8] do
        let z := z0 + 6.0 + 13.4 * k.toFloat + (if k == 1 then 7.6 else 0.0)
        let seed := sd + k.toUInt32
        spot Props.palm x B0 z (rndR seed 120 0 6.28) (rndR seed 121 1.13 1.88)
        for l in [0:3] do
          let a := l.toFloat * 2.09 + rnd seed 123
          spot Props.bush (x + 0.88 * a.sin) B0 (z + 0.88 * a.cos) a (rndR seed (l.toUInt32 + 212) 0.84 1.52)
    for k in [0:38] do
      let q := k.toUInt32
      let x := lerpF (x0 + 6.0) (x1 - 6.0) (rnd sd (q + 1)); let z := lerpF (z0 + 6.0) (z1 - 6.0) (rnd sd (q + 50))
      if (x - cx).abs > 4.0 && (z - cz).abs > 4.0 then
        spot (if k % 5 == 0 then Props.pine else Props.oak) x B0 z (rnd sd (q + 90) * 6.0) (rndR sd (q + 130) 0.87 1.86)
    for k in [0:4] do spot Props.bench (cx + 2.6) B0 (lerpF (z0 + 12.0) (z1 - 12.0) (k.toFloat / 3.0)) (-pi / 2.0) 1.0
    spot Props.gem cx (B0 + 3.4) cz 0 0.0001

/-- Straight pieces of road, crossings and junctions of the street grid -/
def streets : P Unit := do
  let strip := fun (a d : V3) (l y v0 v1 : Float) (m : UInt32) => do
    let r := d.cross V3.up
    let p := a + (-hw) * r; let q := a + hw * r
    let k ← count
    for (c, u, v) in [(p, -hw, v0), (q, hw, v0), (q + l * d, hw, v1), (p + l * d, -hw, v1)] do vert c.x y c.z 0 1 0 u v 0 m
    quadIdx k
  let cw := 6.0
  for j in [0:nz] do for i in [0:nx] do
    let x := xs[i]!; let z := zs[j]!
    geo x z do floorAt (x - hw) (z - hw) (x + hw) (z + hw) G 0 (Mat.road 70 3)
    let run := fun (d : V3) (len : Float) => do
      let a : V3 := (⟨x, 0, z⟩ : V3) + hw * d
      let l := len - 2.0 * hw
      let m := a + (l * 0.5) * d
      geo m.x m.z do
        strip a d cw G 0 cw (Mat.road 70 2)
        strip (a + cw * d) d (l - 2.0 * cw) G 0 (l - 2.0 * cw) (Mat.road 70 1)
        strip (a + l * d) (-d) cw G 0 cw (Mat.road 70 2)
      -- lamps and small objects on both pavements
      let r := d.cross V3.up
      let n := (l / 34.0).floor
      for k in [0:n.toUInt32.toNat] do
        for s in [1.0, -1.0] do
          let p := a + ((k.toFloat + (if s > 0 then 0.3 else 0.8)) * l / n) * d + (s * (hw + 0.9)) * r
          -- the arm points at the road
          spot Props.lamp p.x B0 p.z (Float.atan2 (-s * r.x) (-s * r.z)) 1.0
          let q := (i * 100 + j * 10 + k).toUInt32
          let t := rnd q (if s > 0 then 1 else 2)
          let o := p + (6.0 : Float) * d
          let yaw := Float.atan2 (-s * r.x) (-s * r.z)
          if t < 0.22 then spot Props.hydrant o.x B0 o.z yaw 1.0
          else if t < 0.5 then spot Props.bin o.x B0 o.z yaw 1.0
          else if t < 0.68 then spot Props.bench (o.x + s * 1.6 * r.x) B0 (o.z + s * 1.6 * r.z) yaw 1.0
          else if t < 0.74 then
            spot Props.bus (o.x + s * 1.2 * r.x) B0 (o.z + s * 1.2 * r.z) yaw 1.0
          if t > 0.45 then
            let c := a + ((k.toFloat + 0.55) * l / n) * d + (s * (hw - 1.15)) * r
            modify fun st => { st with parked := st.parked.push (⟨c.x, G, c.z⟩, Float.atan2 (s * d.x) (s * d.z)) }
    if i + 1 < nx then run ⟨1, 0, 0⟩ (xs[i + 1]! - x)
    if j + 1 < nz then run ⟨0, 0, 1⟩ (zs[j + 1]! - z)
    -- a signal on each corner
    for (dx, dz, yaw) in [(1.0, 1.0, -pi / 2.0), (-1.0, 1.0, pi), (-1.0, -1.0, pi / 2.0), (1.0, -1.0, 0.0)] do
      spot Props.signal (x + dx * (hw + 0.8)) B0 (z + dz * (hw + 0.8)) yaw 1.0

/-- Ribbon road along a curve with walls, and pillars where it is high above the ground -/
def ribbon (c : Array V3) (w : Float) (kind : UInt32) (walls' : Bool) : P Unit := do
  let n := c.size
  let dir := fun (i : Nat) => let d := c[min (i + 1) (n - 1)]! - c[i - 1]!; (⟨d.x, 0, d.z⟩ : V3).norm
  let mut s := 0.0
  for i in [0:n - 1] do
    let a := c[i]!; let b := c[i + 1]!
    let l := (b - a).len
    let ra := (dir i).cross V3.up; let rb := (dir (i + 1)).cross V3.up
    let s0 := s
    addDeck a b w
    let mid := (0.5 : Float) * (a + b)
    let yaw := Float.atan2 (b.x - a.x) (b.z - a.z)
    let gy ← terrain mid.x mid.z
    let high := mid.y - gy > 1.6
    let guard := walls' && i > 5 && i + 7 < n
    if guard || (kind == 1 && i > 8 && i + 9 < n) then
      for t in [1.0, -1.0] do
        if guard || t < 0 then
          let q := mid + (t * (w - 0.1)) * (dir i).cross V3.up
          solid q.x q.z 0.25 (l * 0.55) (fmin a.y b.y - 1.0) (fmax a.y b.y + 0.95) yaw
    geo mid.x mid.z do
      let k ← count
      for (p, r, u, v) in [(a, ra, -w, s0), (a, ra, w, s0), (b, rb, w, s0 + l), (b, rb, -w, s0 + l)] do
        let q := p + u * r
        vert q.x (q.y + 0.02) q.z 0 1 0 u v 0 (Mat.road (w * 10.0).toUInt32 (if kind == 2 then 4 else 1))
      quadIdx k
      if guard then
        for t in [1.0, -1.0] do
          let o := t * w
          let p := fun (c r : V3) (off y : Float) => (c + (o + t * off) * r) + (⟨0, y, 0⟩ : V3)
          let (a, b, ra, rb) := if t > 0 then (a, b, ra, rb) else (b, a, rb, ra)
          let cc := rgb 188 184 174
          quad (p b rb (-0.35) 0) (p a ra (-0.35) 0) (p a ra (-0.2) 0.95) (p b rb (-0.2) 0.95) cc Mat.conc
          quad (p b rb (-0.2) 0.95) (p a ra (-0.2) 0.95) (p a ra 0.1 0.95) (p b rb 0.1 0.95) cc Mat.conc
          quad (p a ra 0.1 (-1.3)) (p b rb 0.1 (-1.3)) (p b rb 0.1 0.95) (p a ra 0.1 0.95) cc Mat.conc
        -- underside
        let p := fun (c r : V3) (o : Float) => c + o * r + (⟨0, -1.3, 0⟩ : V3)
        quad (p b rb (-w - 0.1)) (p b rb (w + 0.1)) (p a ra (w + 0.1)) (p a ra (-w - 0.1)) (rgb 150 146 138) Mat.conc
      if kind == 1 && i % 1 == 0 && i > 8 && i + 9 < n then
        -- crash barrier on the outside of the hill road
        let q := a + (-(w - 0.1)) * ra; let e := b + (-(w - 0.1)) * rb
        beam (q + ⟨0, 0.62, 0⟩) (e + ⟨0, 0.62, 0⟩) 0.13 6 (rgb 190 192 194) (Mat.chrome 110)
        beam q (q + ⟨0, 0.7, 0⟩) 0.06 6 (rgb 130 126 120) (Mat.plain 150 80)
      if high && i % 3 == 0 then
        cyl mid.x (gy - 1.0) mid.z 1.0 1.0 (mid.y - gy - 0.6) 16 (rgb 176 172 162) Mat.conc false
        box mid.x (mid.y - 2.2) mid.z (w * 0.8) 1.0 0.9 yaw (rgb 176 172 162) Mat.conc (rgb 176 172 162) Mat.conc 3
    if high && i % 3 == 0 then disc mid.x mid.z 1.0 (gy - 1.0) (mid.y - 1.4)
    if i % 6 == 3 && kind == 2 then
      let q := mid + (w + 0.0) * (dir i).cross V3.up
      spot Props.lamp q.x (mid.y - 0.5) q.z (yaw - pi / 2.0 + pi) 1.0
    s := s + l

/-- Centre of the Ferris wheel above the pier extension. -/
def wheelHub : V3 := ⟨168, 40, 867⟩

def wheelPier : P Unit := do
  let y := G + 1.4
  let x := wheelHub.x; let z := wheelHub.z
  addDeck ⟨134, y, z⟩ ⟨192, y, z⟩ 11
  mark 134 (z - 11) 192 (z + 11) (rgb 186 150 112)
  geo x z do
    floorAt 134 (z - 11) 192 (z + 11) y (rgb 178 140 104) Mat.wood
    walls (rect 134 (z - 11) 192 (z + 11)) (y - 0.77) y (rgb 130 100 76) Mat.wood false
    beam (wheelHub - ⟨0,0,5⟩) (wheelHub + ⟨0,0,5⟩) 1.15 14 (rgb 234 227 214) (Mat.plain 120 50)
  for side in [-1.0, 1.0] do
    let rail := z + side * 10.85
    solid 163 rail 29 0.055 y (y + 1.1) 0
    geo x z do
      beam ⟨134, y + 1.06, rail⟩ ⟨192, y + 1.06, rail⟩ 0.052 6 (rgb 237 224 204) (Mat.plain 110 0)
      for i in [0:13] do
        let px := 134.0 + i.toFloat * 58.0 / 12.0
        cyl px y rail 0.07 0.07 1.1 6 (rgb 232 222 208) (Mat.plain 110 0) true
        ball ⟨px,y + 1.21,rail⟩ ⟨0.145,0.145,0.145⟩ 5 (rgb 255 169 82) (Mat.glow 42 20)
    let edge := z + side * 9.2
    for i in [0:6] do
      let px := 137.0 + i.toFloat * 10.4
      disc px edge 0.43 (-16) (y - 0.7)
      geo x z do cyl px (-16) edge 0.44 0.44 (y + 15.3) 9 (rgb 127 98 76) Mat.bark false
    for dx in [-14.0, 14.0] do
      let p : V3 := ⟨x + dx, y, edge⟩
      let top := wheelHub + ⟨0,0,side * 4.2⟩
      geo x z do
        beam p top 0.74 10 (rgb 228 226 217) (Mat.plain 128 60)
        bx p.x y edge 1.3 1.25 1.3 (rgb 152 155 163) Mat.conc
      solid p.x edge 1.3 1.3 y (y + 1.25) 0
      for i in [0:20] do
        let v := p + ((i.toFloat + 0.5) / 20.0) * (top - p)
        solid v.x v.z 0.85 0.75 (v.y - 0.9) (v.y + 0.9) 0

def beach (adv : UInt32) : P Unit := do
  geo (-300) 645 do
    floorAt (-771) 631 841 650 (G + 0.05) (rgb 176 142 108) Mat.wood
  -- the railing has gaps to walk through and leaves the way to the pier open
  let rail := fun (i : Nat) => i != 43 && i != 44
  for i in [0:80] do if rail i then solid (-759.0 + i.toFloat * 20.0) 649.6 6.0 0.05 G (G + 1.05) 0
  geo 300 645 do
    for i in [0:80] do if rail i then
      let x := -765.0 + i.toFloat * 20.0
      bx x (G + 0.05) 649.6 0.05 1.0 0.05 (rgb 236 234 228) (Mat.plain 130 0)
      beam ⟨x, G + 1.0, 649.6⟩ ⟨x + 12.0, G + 1.0, 649.6⟩ 0.04 6 (rgb 236 234 228) (Mat.plain 130 0)
  for i in [0:62] do spot Props.palm (-760.0 + i.toFloat * 25.7) (G + 0.05) (640.0 + 5.0 * rnd 5 i.toUInt32) i.toFloat (rndR 8 i.toUInt32 1.0 1.35)
  for i in [0:130] do
    let q := i.toUInt32
    let x := rndR 21 q (-700.0) 780.0; let z := rndR 22 q 668.0 730.0
    if (x - 110.0).abs > 16.0 then spot Props.parasol x (← terrain x z) z (rnd 23 q * 6.0) (rndR 24 q 0.9 1.1)
  for i in [0:6] do
    let x := -600.0 + i.toFloat * 240.0; let z := 722.0
    let y ← terrain x z
    -- the hut stands on posts, and there is room under it
    for (a, b) in [(-1.3, -1.3), (1.3, -1.3), (-1.3, 1.3), (1.3, 1.3)] do solid (x + a) (z + b) 0.09 0.09 (y - 0.5) (y + 1.8) 0
    solid x z 2.1 2.1 (y + 1.8) (y + 1.94) 0
    solid x (z - 0.4) 1.4 1.2 (y + 1.9) (y + 4.0) 0
    geo x z do
      let c := pickC i.toUInt32 4 #[rgb 240 120 90, rgb 90 190 200, rgb 250 210 100]
      for (a, b) in [(-1.3, -1.3), (1.3, -1.3), (-1.3, 1.3), (1.3, 1.3)] do beam ⟨x + a, y - 0.5, z + b⟩ ⟨x + a, y + 1.8, z + b⟩ 0.09 6 (rgb 236 232 222) (Mat.plain 160 0)
      bx x (y + 1.8) z 2.1 0.14 2.1 (rgb 236 232 222) Mat.wood
      box x (y + 1.94) (z - 0.4) 1.4 2.0 1.2 0 c Mat.wood c Mat.wood 1
      bx x (y + 3.94) (z - 0.2) 1.8 0.12 1.8 (rgb 250 248 240) (Mat.plain 170 0)
  -- pier
  wheelPier
  let px := 110.0
  addDeck ⟨px, G + 0.06, 640⟩ ⟨px, G + 1.4, 675⟩ 9.0
  addDeck ⟨px, G + 1.4, 675⟩ ⟨px, G + 1.4, 905⟩ 9.0
  addDeck ⟨px - 24.0, G + 1.4, 880⟩ ⟨px + 24.0, G + 1.4, 880⟩ 25.0
  mark (px - 9.0) 650 (px + 9.0) 905 (rgb 186 150 112)
  mark (px - 24.0) 855 (px + 24.0) 905 (rgb 186 150 112)
  -- the railing starts where it is drawn, and the space between the piles under the deck is open
  for s in [1.0, -1.0] do
    solid (px + s * 8.95) 765.5 0.06 89.5 (G + 1.35) (G + 2.45) 0
    solid (px + s * 8.6) 676 0.3 0.3 (G + 1.0) (G + 8.4) 0
    for i in [0:24] do solid (px + s * 7.8) (680.0 + i.toFloat * 7.6) 0.3 0.3 (-12.0) (G + 0.8) 0
  geo px 760 do
    let y := G + 1.4; let w := rgb 178 140 104
    quadUV ⟨px - 9, G + 0.06, 640⟩ ⟨px - 9, y, 675⟩ ⟨px + 9, y, 675⟩ ⟨px + 9, G + 0.06, 640⟩ 0 0 35 18 w Mat.wood
    quadUV ⟨px - 9, y, 675⟩ ⟨px - 9, y, 905⟩ ⟨px + 9, y, 905⟩ ⟨px + 9, y, 675⟩ 0 0 230 18 w Mat.wood
    for s in [1.0, -1.0] do
      quad ⟨px + s * 9, y - 0.8, 675 + (if s > 0 then 230 else 0)⟩ ⟨px + s * 9, y - 0.8, 675 + (if s > 0 then 0 else 230)⟩ ⟨px + s * 9, y, 675 + (if s > 0 then 0 else 230)⟩ ⟨px + s * 9, y, 675 + (if s > 0 then 230 else 0)⟩ (rgb 130 100 76) Mat.wood
      beam ⟨px + s * 8.9, y + 1.05, 676⟩ ⟨px + s * 8.9, y + 1.05, 855⟩ 0.05 6 (rgb 240 238 230) (Mat.plain 130 0)
      for i in [0:24] do
        let z := 678.0 + i.toFloat * 7.6
        beam ⟨px + s * 8.9, y, z⟩ ⟨px + s * 8.9, y + 1.05, z⟩ 0.04 5 (rgb 240 238 230) (Mat.plain 130 0)
        cyl (px + s * 7.8) (-12.0) (z + 2.0) 0.32 0.32 (y + 11.4) 8 (rgb 116 96 78) Mat.bark false
        ball ⟨px + s * 8.9, y + 1.25, z⟩ ⟨0.13, 0.13, 0.13⟩ 5 (rgb 255 214 140) (Mat.glow 70 30)
  geo px 885 do
    let y := G + 1.4
    floorAt (px - 24) 855 (px + 24) 905 (y + 0.01) (rgb 178 140 104) Mat.wood
    walls (rect (px - 24) 855 (px + 24) 905) (y - 0.8) y (rgb 130 100 76) Mat.wood false
    for i in [0:5] do for j in [0:5] do cyl (px - 22.0 + i.toFloat * 11.0) (-15.0) (857.0 + j.toFloat * 11.5) 0.4 0.4 (y + 14.4) 8 (rgb 116 96 78) Mat.bark false
    let s := "COERCION PIER"
    let tw ← textW adv s 2.4 1
    for a in [-8.6, 8.6] do bx (px + a) (G + 1.0) 676 0.3 7.4 0.3 (rgb 236 90 84) (Mat.plain 120 20)
    bx px (G + 6.6) 676 (tw * 0.5 + 0.8) 3.0 0.18 (rgb 28 40 62) (Mat.plain 110 20)
    text adv s ⟨px + tw * 0.5, G + 7.0, 675.78⟩ ⟨-1, 0, 0⟩ V3.up 2.4 1 (rgb 255 200 90) Mat.glyph
    text adv s ⟨px - tw * 0.5, G + 7.0, 676.22⟩ ⟨1, 0, 0⟩ V3.up 2.4 1 (rgb 255 200 90) Mat.glyph
    -- lighthouse with spiral stripes; its beam is drawn by the renderer
    for i in [0:12] do
      let h := i.toFloat * 2.2
      cyl (px + 12.0) (y + h) 884 (4.6 - 0.17 * i.toFloat) (4.43 - 0.17 * i.toFloat) 2.2 32 (if i % 2 == 0 then rgb 40 130 140 else rgb 244 236 220) (Mat.plain 130 0) false
    cyl (px + 12.0) (y + 26.4) 884 4.0 4.0 0.5 32 (rgb 60 64 70) (Mat.plain 110 100) true
    cyl (px + 12.0) (y + 26.9) 884 1.5 1.5 2.8 24 (rgb 255 226 170) (Mat.glow 90 40) false
    for i in [0:10] do
      let a := i.toFloat * 0.628
      beam ⟨px + 12.0 + 2.4 * a.cos, y + 26.9, 884.0 + 2.4 * a.sin⟩ ⟨px + 12.0 + 2.4 * a.cos, y + 29.7, 884.0 + 2.4 * a.sin⟩ 0.07 6 (rgb 60 64 70) (Mat.plain 110 100)
    cyl (px + 12.0) (y + 29.7) 884 3.0 0.2 2.2 32 (rgb 206 92 58) (Mat.plain 120 30) false
  for i in [0:4] do disc (px + 12.0) 884 (4.6 - 0.51 * i.toFloat) (if i == 0 then G + 1.0 else G + 1.4 + 6.6 * i.toFloat) (G + 8.0 + 6.6 * i.toFloat)
  solid (px - 14.0) 884 6 5 (G + 1.0) (G + 5.6) 0
  solid (px - 14.0) 884 6.4 5.4 (G + 5.6) (G + 7.1) 0
  -- arcade hall on the pier
  geo (px - 14.0) 884 do
    let y := G + 1.4
    quadUV ⟨px - 20, y, 889⟩ ⟨px - 8, y, 889⟩ ⟨px - 8, y + 4.2, 889⟩ ⟨px - 20, y + 4.2, 889⟩ 0 0 12 4.2 (rgb 240 200 190) (Mat.shop 7)
    quadUV ⟨px - 8, y, 889⟩ ⟨px - 8, y, 879⟩ ⟨px - 8, y + 4.2, 879⟩ ⟨px - 8, y + 4.2, 889⟩ 0 0 10 4.2 (rgb 240 200 190) (Mat.shop 9)
    quadUV ⟨px - 8, y, 879⟩ ⟨px - 20, y, 879⟩ ⟨px - 20, y + 4.2, 879⟩ ⟨px - 8, y + 4.2, 879⟩ 0 0 12 4.2 (rgb 240 200 190) (Mat.shop 11)
    quadUV ⟨px - 20, y, 879⟩ ⟨px - 20, y, 889⟩ ⟨px - 20, y + 4.2, 889⟩ ⟨px - 20, y + 4.2, 879⟩ 0 0 10 4.2 (rgb 240 200 190) (Mat.shop 13)
    bx (px - 14.0) (y + 4.2) 884 6.4 1.5 5.4 (rgb 220 80 110) (Mat.plain 120 10)
    text adv "WHILE LOOP ARCADE" ⟨px - 7.5, y + 4.6, 889.5⟩ ⟨0, 0, -1⟩ V3.up 0.8 1 (rgb 120 255 220) Mat.glyph

/-- Quay with cranes and a moored cargo ship -/
def harbour : P Unit := do
  geo 870 100 do
    floorAt 841 (-441) 899.5 640 (G + 0.03) (rgb 140 136 130) Mat.conc
    quad ⟨899.5, -10, 640⟩ ⟨899.5, -10, -441⟩ ⟨899.5, G + 0.03, -441⟩ ⟨899.5, G + 0.03, 640⟩ (rgb 120 114 106) Mat.conc
  for i in [0:4] do
    let z := -260.0 + i.toFloat * 230.0
    let x := 884.0
    for (a, b) in [(-9.0, -8.0), (9.0, -8.0), (-9.0, 8.0), (9.0, 8.0)] do solid (x + a) (z + b) 0.7 0.7 G (G + 27.0) 0
    mark (x - 9.0) (z - 8.0) (x + 9.0) (z + 8.0) (rgb 206 120 80)
    geo x z do
      let c := if i % 2 == 0 then rgb 222 96 50 else rgb 60 120 160
      let m := Mat.plain 110 60
      for (a, b) in [(-9.0, -8.0), (9.0, -8.0), (-9.0, 8.0), (9.0, 8.0)] do bx (x + a) G (z + b) 0.7 27.0 0.7 c m
      for b in [-8.0, 8.0] do
        bx x (G + 14.0) (z + b) 9.0 0.9 0.5 c m
        beam ⟨x - 9.0, G + 1.0, z + b⟩ ⟨x + 9.0, G + 14.0, z + b⟩ 0.25 8 c m
      for b in [-2.2, 2.2] do bx (x + 14.0) (G + 27.0) (z + b) 36.0 1.7 0.45 c m
      for k in [0:12] do bx (x - 20.0 + k.toFloat * 6.0) (G + 28.0) z 0.2 0.3 2.2 c m
      beam ⟨x - 4.0, G + 28.0, z⟩ ⟨x - 4.0, G + 43.0, z⟩ 0.6 8 c m
      beam ⟨x - 4.0, G + 43.0, z⟩ ⟨x + 44.0, G + 28.6, z⟩ 0.14 6 (rgb 60 62 66) m
      beam ⟨x - 4.0, G + 43.0, z⟩ ⟨x - 20.0, G + 28.6, z⟩ 0.14 6 (rgb 60 62 66) m
      bx (x + 18.0) (G + 24.4) z 1.6 2.4 1.8 (rgb 230 228 220) (Mat.plain 110 0)
      for s in [-1.0, 1.0] do beam ⟨x + 22.0 + s, G + 27.0, z⟩ ⟨x + 22.0 + s, G + 12.0, z⟩ 0.05 5 (rgb 40 40 42) m
      box (x + 22.0) (G + 9.4) z 1.22 2.55 6.1 0 (rgb 200 160 60) (Mat.corr 4) (rgb 200 160 60) (Mat.corr 4) 3
  -- the ship "Halting Problem"
  let sx := 925.0; let sz := 120.0
  solid sx (sz + 12.0) 13 72 (-6) 8.6 0
  -- the bow and the stern get narrower, so they are cut into slices
  for (za, wa, zb, wb, n) in [(-60.0, 13.0, -84.0, 7.0, 16), (-84.0, 7.0, -98.0, 0.0, 18), (84.0, 13.0, 90.0, 9.0, 6)] do
    let k : Nat := n
    for i in [0:k] do
      let t := (i.toFloat + 0.5) / k.toFloat
      solid sx (sz + lerpF za zb t) (lerpF wa wb t) ((zb - za).abs * 0.5 / k.toFloat) (-6) 8.6 0
  solid sx (sz + 70.0) 11 8 8 28 0
  for k in [0:7] do for r in [0:8] do
    solid (sx - 9.5 + r.toFloat * 2.7) (sz - 62.0 + k.toFloat * 17.0) 1.22 6.1 8 (8.55 + 2.6 * (1.0 + (rndI (k * 11 + r).toUInt32 3 4).toFloat)) 0
  mark (sx - 13.0) (sz - 88.0) (sx + 13.0) (sz + 88.0) (rgb 150 80 70)
  geo sx sz do
    let hull : Array V3 := #[⟨sx - 13, 0, sz - 60⟩, ⟨sx - 13, 0, sz + 84⟩, ⟨sx - 9, 0, sz + 90⟩, ⟨sx + 9, 0, sz + 90⟩, ⟨sx + 13, 0, sz + 84⟩, ⟨sx + 13, 0, sz - 60⟩, ⟨sx + 7, 0, sz - 84⟩, ⟨sx, 0, sz - 98⟩, ⟨sx - 7, 0, sz - 84⟩]
    walls hull (-3) 1.6 (rgb 150 56 46) (Mat.plain 150 40) false
    walls hull 1.6 9 (rgb 40 52 70) (Mat.corr 80) false
    lid hull 8.6 (rgb 120 82 66) (Mat.plain 180 20)
    for k in [0:7] do for r in [0:8] do
      let q := (k * 11 + r).toUInt32
      for l in [0:1 + (rndI q 3 4).toNat] do
        let c := pickC q (l.toUInt32 + 30) #[rgb 186 74 52, rgb 46 104 150, rgb 206 160 60, rgb 66 124 92, rgb 200 200 196, rgb 226 122 50]
        box (sx - 9.5 + r.toFloat * 2.7) (8.6 + l.toFloat * 2.6) (sz - 62.0 + k.toFloat * 17.0) 1.22 2.55 6.1 0 c (Mat.corr q) c (Mat.corr q) 1
    walls (rect (sx - 11) (sz + 62) (sx + 11) (sz + 78)) 8.6 28 (rgb 236 232 222) (Mat.facade 1 3) false
    lid (rect (sx - 11) (sz + 62) (sx + 11) (sz + 78)) 28 (rgb 210 206 196) Mat.conc
    bx sx 28 (sz + 66.0) 14 3 3 (rgb 236 232 222) (Mat.plain 130 0)
    cyl sx 28 (sz + 74.0) 2.4 2.0 8 20 (rgb 200 70 50) (Mat.plain 120 30) true

/-- Radio telescope on the hilltop, a mast, and forests -/
def hills : P Unit := do
  let x := 110.0; let z := -1105.0; let y := 146.0
  disc x z 8.8 (y - 2.0) (y + 7.0)
  disc x z 4.8 (y + 6.5) (y + 12.0)
  mark (x - 14.0) (z - 14.0) (x + 14.0) (z + 14.0) (rgb 230 226 214)
  addDeck ⟨90, 137, -1040⟩ ⟨98, 146, -1078⟩ 5.0
  geo x z do
    let c := rgb 232 226 210
    quadUV ⟨85, 137.1, -1040⟩ ⟨95, 137.1, -1040⟩ ⟨103, 146.1, -1078⟩ ⟨93, 146.1, -1078⟩ (-5) 0 5 40 0 (Mat.road 50 3)
    cyl x (y - 3.0) z 32 32 3.12 48 (rgb 186 178 164) Mat.walk true
    -- control house, turning mount and a dish that looks at the southern sky
    cyl x y z 9 8 7 32 c Mat.conc true
    cyl x (y + 7.0) z 5 4 5 28 (rgb 210 212 214) (Mat.plain 110 60) true
    let axis := (⟨0, 0.78, 0.62⟩ : V3).norm
    let r1 : V3 := ⟨1, 0, 0⟩
    let u1 := axis.cross r1
    let o : V3 := ⟨x, y + 14.0, z⟩
    let dish := fun (off : Float) (i j : Nat) =>
      let r := 24.0 * i.toFloat / 14.0; let t := j.toFloat / 48.0 * 2.0 * pi
      o + (r * t.cos) * r1 + (r * t.sin) * u1 + (off + r * r / 62.0) * axis
    grid 14 48 (dish 0.0) (fun i _ => (if i % 3 == 0 then rgb 214 218 222 else rgb 240 242 244, Mat.plain 100 30, 0.0)) false
    grid 14 48 (dish (-0.5)) (fun _ _ => (rgb 170 176 182, Mat.plain 130 60, 0.0)) true
    for i in [0:3] do
      let t := i.toFloat * 2.094
      beam (o + (22.0 * t.cos) * r1 + (22.0 * t.sin) * u1 + (8.0 : Float) * axis) (o + (24.0 : Float) * axis) 0.28 8 (rgb 226 96 60) (Mat.plain 110 60)
    ball (o + (24.0 : Float) * axis) ⟨1.5, 1.5, 1.5⟩ 9 (rgb 226 96 60) (Mat.plain 100 60)
  let mx := -380.0; let mz := -1080.0
  let my ← terrain mx mz
  geo mx mz do
    for (a, b) in [(-3.0, -3.0), (3.0, -3.0), (3.0, 3.0), (-3.0, 3.0)] do beam ⟨mx + a, my - 1.0, mz + b⟩ ⟨mx, my + 74.0, mz⟩ 0.22 6 (rgb 220 70 56) (Mat.plain 130 60)
    for k in [0:14] do
      let h := k.toFloat * 5.0; let r := 3.0 * (1.0 - h / 75.0)
      let c := if k % 2 == 0 then rgb 236 232 226 else rgb 220 70 56
      for (a, b, p, q) in [(-r, -r, r, -r), (r, -r, r, r), (r, r, -r, r), (-r, r, -r, -r)] do beam ⟨mx + a, my + h, mz + b⟩ ⟨mx + p, my + h + 2.5, mz + q⟩ 0.1 5 c (Mat.plain 130 60)
    ball ⟨mx, my + 74.5, mz⟩ ⟨0.6, 0.6, 0.6⟩ 6 (rgb 255 60 50) (Mat.glow 120 40)
  -- woods; trees keep away from roads and steep rock
  for i in [0:3400] do
    let q := i.toUInt32
    let x := rndR 301 q (-1250.0) 1250.0; let z := rndR 302 q (-1650.0) (-470.0)
    let y ← terrain x z
    let clear := hill.all fun p => let dx := p.x - x; let dz := p.z - z; dx * dx + dz * dz > 170.0
    let clear := clear && (sky.all fun p => let dx := p.x - x; let dz := p.z - z; dx * dx + dz * dz > 150.0)
    let dens := fbm (x * 0.006) (z * 0.006)
    let ox := x - 110.0; let oz := z + 1105.0
    if y > 3.4 && clear && dens > 0.44 && ox * ox + oz * oz > 1700.0 then
      let slope := ((← terrain (x + 4.0) z) - y).abs + ((← terrain x (z + 4.0)) - y).abs
      if slope < 5.0 then
        let k := if y > 55.0 then (if rnd 303 q < 0.8 then Props.pine else Props.oak) else if rnd 303 q < 0.75 then Props.oak else Props.bush
        spot k x (y - 0.15) z (rnd 304 q * 6.0) (rndR 305 q 0.8 1.7)

/-- Wind turbine towers on the western ridge. The rotors turn, so the renderer draws them. -/
def turbines : Array (Float × Float) := #[(-640, -900), (-760, -980), (-560, -1060), (-860, -860), (-700, -1160), (-500, -1220)]
def turbineH : Float := 58.0
/-- street kiosks: the place where the clerk stands, on the pavement of these crossings -/
def kiosks : Array V3 := #[(5, 3, 20.0), (7, 4, 60.0), (3, 5, 20.0), (8, 6, 65.0), (10, 5, 20.0), (5, 7, 60.0)].map fun ((i, j, dz) : Nat × Nat × Float) => ⟨xs[i]! + 9.8, B0, zs[j]! + dz⟩

/-- A small stand with a counter towards the road, shelves behind the clerk and a striped roof. -/
def kiosk (p : V3) (k : Nat) : P Unit := do
  let x := p.x; let y := p.y; let z := p.z
  solid (x - 0.85) z 0.28 1.25 (y - 0.5) (y + 1.05) 0
  solid (x + 0.80) z 0.10 1.25 (y - 0.5) (y + 2.4) 0
  let c := (#[rgb 206 60 48, rgb 40 110 160, rgb 40 140 96] : Array UInt32)[k % 3]!
  let w := rgb 244 240 228
  geo x z do
    bx (x - 0.85) y z 0.25 1.0 1.25 c (Mat.plain 150 0)
    bx (x - 0.87) (y + 1.0) z 0.33 0.05 1.32 (rgb 150 104 66) Mat.wood
    bx (x + 0.80) y z 0.05 2.35 1.25 w (Mat.plain 170 0)
    for s in [1.22, -1.22] do
      bx (x - 1.05) y (z + s) 0.035 2.35 0.035 Props.steel (Mat.plain 110 160)
      bx (x + 0.60) y (z + s) 0.20 2.35 0.03 w (Mat.plain 170 0)
    for i in [0:8] do bx (x - 0.18) (y + 2.35) (z - 1.225 + i.toFloat * 0.35) 1.30 0.09 0.175 (if i % 2 == 0 then c else w) (Mat.plain 170 0)
    bx (x - 1.44) (y + 2.10) z 0.03 0.30 1.40 c (Mat.plain 170 0)
    -- a lamp under the roof
    bx (x - 0.2) (y + 2.28) z 0.08 0.05 0.8 (rgb 255 226 170) (Mat.glow 70 10)
    -- goods on three shelves, and the till
    for r in [0:3] do
      let q := y + 0.75 + r.toFloat * 0.5
      bx (x + 0.62) q z 0.14 0.03 1.2 (rgb 150 104 66) Mat.wood
      for i in [0:9] do
        let g := pickC (k * 31 + r * 9 + i).toUInt32 7 #[rgb 226 84 60, rgb 240 190 70, rgb 80 150 200, rgb 90 170 100, rgb 236 232 220]
        bx (x + 0.62) (q + 0.03) (z - 1.0 + i.toFloat * 0.25) 0.07 (0.16 + 0.14 * rnd (k * 31 + r * 9 + i).toUInt32 8) 0.08 g (Mat.plain 120 0)
    bx (x - 0.85) (y + 1.05) (z + 0.7) 0.16 0.22 0.2 (rgb 60 64 70) (Mat.plain 110 40)
    for i in [0:5] do bx (x - 0.92) (y + 1.05) (z - 1.05 + i.toFloat * 0.22) 0.09 0.12 0.09 (pickC (k * 5 + i).toUInt32 9 #[rgb 226 84 60, rgb 240 190 70, rgb 90 170 100]) (Mat.plain 120 0)

def extras : P Unit := do
  for h : k in [0:kiosks.size] do kiosk kiosks[k] k
  for (x, z) in turbines do
    let y ← terrain x z
    disc x z 1.95 (y - 2.0) (y + 12.0)
    disc x z 1.6 (y + 12.0) (y + turbineH)
    geo x z do
      cyl x (y - 2.0) z 2.0 1.05 (turbineH + 2.0) 24 (rgb 240 242 242) (Mat.plain 110 0) false
      box x (y + turbineH - 1.0) (z + 1.0) 1.3 2.4 3.6 0 (rgb 240 242 242) (Mat.plain 110 0) (rgb 240 242 242) (Mat.plain 110 0) 3

/-- The terrain mesh, cut into the same areas as the buildings. The part under the city lies lower, because blocks and streets cover it. -/
def terrainMesh : P Unit := do
  let step := 15
  for cj in [0:25] do for ci in [0:25] do
    let i0 := ci * step; let j0 := cj * step
    let x := tx0 + (i0.toFloat + 7.0) * ts; let z := tz0 + (j0.toFloat + 7.0) * ts
    geo x z do
      let h := fun (i j : Nat) => tAt (min i 375).toUInt32 (min j 375).toUInt32
      let mut any := false
      for (a, b) in [(0, 0), (15, 0), (0, 15), (15, 15), (7, 7), (4, 11), (11, 4)] do if (← h (i0 + a) (j0 + b)) > -13.0 then any := true
      if any then
        let k ← count
        for j in [0:step + 1] do for i in [0:step + 1] do
          let gi := min (i0 + i) 375; let gj := min (j0 + j) 375
          let x := tx0 + gi.toFloat * ts; let z := tz0 + gj.toFloat * ts
          let y ← h gi gj
          let inside := x > cityX0 + 1.0 && x < 899.0 && z > cityZ0 + 1.0 && z < 640.0
          let l ← h (gi - 1) gj; let r ← h (gi + 1) gj; let u ← h gi (gj - 1); let d ← h gi (gj + 1)
          let n := (⟨l - r, 2.0 * ts, u - d⟩ : V3).norm
          let sand := if z > 640.0 && z < 900.0 && x > -800.0 && x < 870.0 then 255 else 0
          vert x (if inside then y - 0.6 else y) z n.x n.y n.z x z (rgb sand 0 0) Mat.ground
        for j in [0:step] do for i in [0:step] do
          let a := k + (j * (step + 1) + i).toUInt32; let c := a + (step + 1).toUInt32
          tri a c (a + 1)
          tri (a + 1) c (c + 1)

/-- Enclosed pedestrian links across downtown avenues. A link needs a tower
on either side, and its roof is solid for aircraft and rooftop landings. -/
def skywalk (a b : V3) (sd : UInt32) : P Unit := do
  let centre := (0.5 : Float) * (a + b)
  let len := (a - b).len
  let along := (b - a).norm
  let normal := along.cross V3.up
  let yaw := Float.atan2 normal.x normal.z
  let y := a.y
  let steel := rgb 46 55 73
  let edge := rgb 159 174 182
  let metal := Mat.plain 94 116
  let accent := pickC sd 102 neon
  solid centre.x centre.z (len * 0.5) 2.45 y (y + 4.8) yaw
  geo centre.x centre.z do
    let slab := fun (h ht w : Float) (col mat : UInt32) =>
      box centre.x (y + h) centre.z (len * 0.5) ht w yaw col mat col mat 3
    slab 0 0.74 2.45 steel metal
    slab 0.74 3.56 2.03 (rgb 57 78 92) (Mat.facade 0 sd)
    slab 4.3 0.5 2.45 steel metal
    slab 0.53 0.11 2.51 accent (Mat.glow 22 48)
    slab 4.32 0.10 2.51 accent (Mat.glow 22 48)
    let n := (len / 3.2).ceil.toUInt32.toNat
    let step := len / n.toFloat
    let pos := fun (u v z : Float) => a + (u * step) * along + v * V3.up + z * normal
    for i in [0:n] do
      let k := i.toFloat
      for side in [-2.28,2.28] do
        let h := if i % 2 == 0 then 0.63 else 4.36
        beam (pos k h side) (pos (k+1) (4.99 - h) side) 0.14 6 edge metal
        beam (pos k 0.7 side) (pos k 4.34 side) 0.075 6 steel metal
      beam (pos k 0 (-2.45)) (pos k 0 2.45) 0.092 6 edge metal
      if i % 2 == 0 then
        beam (pos (k+0.4) (-0.026) (-1.65)) (pos (k+0.4) (-0.026) 1.65) 0.06 5 (rgb 228 243 255) (Mat.glow 24 18)
    -- Strung conduits droop below the truss.
    for j in [0:3] do
      let offset := 1.7 + j.toFloat * 0.24
      let point := fun (i : Nat) =>
        let u := i.toFloat / 16.0
        pos (u * n.toFloat) (-u * (1.0 - u) * (6.0 + j.toFloat * 1.75)) offset
      for i in [0:16] do beam (point i) (point (i+1)) 0.044 5 steel metal

def skywalks : P Unit := do
  let towers := (← get).towers
  for axis in [true,false] do
    let rot := fun (p : V3) => if axis then p else (⟨p.z, p.y, p.x⟩ : V3)
    let roads := if axis then xs else zs
    for road in roads do
      let mut last := -10000.0
      for (p, r) in towers do
        let a := rot p
        if a.x < road && a.x > road - 51.0 && (a.z - last).abs > 104.0 then
          for (q, s) in towers do
            let b := rot q
            if b.x > road && b.x < road + 51.0 && (a.z - b.z).abs < 8.0 && (a.z - last).abs > 104.0 then
              let sd := ((a.z + 450.0) * 12.5 + road + 800.0).toUInt32
              let covered := (← get).signs.any fun (p,_) =>
                let l := rot p
                (l.x - road).abs < 23.0 && (l.z - a.z).abs < 19.0
              let y := G + (if covered then 30.6 else rndR sd 52 12.8 22.0)
              let z := (a.z + b.z) * 0.5
              if rnd sd 131 < 0.62 then
                skywalk (rot ⟨a.x + r * 0.55, y, z⟩) (rot ⟨b.x - s * 0.55, y, z⟩) sd
                last := a.z

def plan (adv : UInt32) (part : Nat) : P Unit := do
  match part with
  | 0 => terrainMesh; streets
  | 1 => for j in [0:nz - 1] do for i in [0:nx - 1] do block adv i j
  | 2 => skywalks; parkArea; beach adv; harbour
  | _ =>
    ribbon hill 5.2 1 false
    ribbon sky 7.6 2 true
    hills
    extras

/-- Run the queued geometry of areas `a` to `b` and record their extents. -/
def emitChunks (p : Plan) (a b : Nat) (acc : Array Chunk) : BaseIO (Array Chunk) := do
  let mut acc := acc
  for c in [a:b] do
    let acts := p.geo[c]!
    if acts.size > 0 then
      let i0 ← icount; let v0 ← count
      for f in acts do f
      let i1 ← icount; let v1 ← count
      if i1 > i0 then
        let base ← load32 Cell.vBase
        let mut lo : V3 := ⟨1e9, 1e9, 1e9⟩; let mut hi : V3 := ⟨-1e9, -1e9, -1e9⟩
        for k in [v0.toNat:v1.toNat] do
          let q := base + k.toUInt32 * 32
          let x ← loadF32 q; let y ← loadF32 (q + 4); let z ← loadF32 (q + 8)
          lo := ⟨fmin lo.x x, fmin lo.y y, fmin lo.z z⟩
          hi := ⟨fmax hi.x x, fmax hi.y y, fmax hi.z z⟩
        acc := acc.push ⟨i0, i1 - i0, lo, hi⟩
  return acc

/-! ## The paper map: a small picture of the world for the radar and the pause screen -/
def mapN : UInt32 := 768
/-- half width of the mapped square, centred at (0, -350) -/
def mapR : Float := 1500.0
def mapCz : Float := -350.0

def putMap (p : UInt32) (x z : Float) (c : UInt32) : BaseIO Unit := do
  let i := (x + mapR) / (2.0 * mapR) * mapN.toFloat; let j := (z - mapCz + mapR) / (2.0 * mapR) * mapN.toFloat
  if i ≥ 0.0 && j ≥ 0.0 && i < mapN.toFloat && j < mapN.toFloat then
    store32 (p + (j.toUInt32 * mapN + i.toUInt32) * 4) (c ||| 0xFF000000)

def mapRows (p : UInt32) (r0 r1 : Nat) : BaseIO Unit := do
  for j in [r0:r1] do for i in [0:mapN.toNat] do
    let x := (i.toFloat + 0.5) / mapN.toFloat * 2.0 * mapR - mapR
    let z := (j.toFloat + 0.5) / mapN.toFloat * 2.0 * mapR - mapR + mapCz
    let h ← terrain x z
    let e ← terrain (x + 6.0) (z + 6.0)
    let c := if inCity x z then (if roadDist x z < hw + 1.0 then rgb 250 246 236 else if district x z == .park then rgb 122 160 92 else rgb 92 96 108)
      else if h < 0.05 then rgbF (0.12 + 0.012 * h) (0.30 + 0.014 * h) (0.42 + 0.012 * h)
      else if z > 632.0 && h < 3.2 then rgb 226 204 156
      else if x > 841.0 && z > -441.0 && z < 640.0 then rgb 120 120 124
      else
        let s := clampF (0.82 + (e - h) * 0.035) 0.55 1.2
        rgbF ((0.42 + h * 0.0012) * s) ((0.50 - h * 0.0002) * s) (0.32 * s)
    putMap p x z c

def mapMarks (p : UInt32) (pl : Plan) : BaseIO Unit := do
  let px := 2.0 * mapR / mapN.toFloat
  for (a, b, c) in pl.marks do
    let nx := ((b.x - a.x) / px).ceil.toUInt32.toNat; let nz := ((b.z - a.z) / px).ceil.toUInt32.toNat
    for j in [0:nz] do for i in [0:nx] do putMap p (a.x + (i.toFloat + 0.4) * px) (a.z + (j.toFloat + 0.4) * px) c
  for (c, w) in [(hill, 7.0), (sky, 9.0)] do
    for i in [0:c.size - 1] do for k in [0:4] do
      let q := c[i]!.lerp c[i + 1]! (k.toFloat / 4.0)
      let n := (w / px).ceil.toUInt32.toNat
      for u in [0:n] do for v in [0:n] do putMap p (q.x - w * 0.5 + u.toFloat * px) (q.z - w * 0.5 + v.toFloat * px) (if w > 8.0 then rgb 255 206 120 else rgb 246 240 226)
end City
