import SL.World.Mesh
/-!
# Map data and collision queries

The street grid is a pair of coordinate lists. Terrain is a height grid, and everything solid is a box in a uniform grid of cells. The same height data feeds the terrain mesh and the wheels, so a car always touches what the player sees.
-/
open Mem

namespace Map

/-- x of the avenues and z of the streets, in metres. North is towards negative z. -/
def xs : Array Float := #[-760, -650, -540, -430, -310, -190, -70, 50, 170, 290, 410, 540, 680, 830]
def zs : Array Float := #[-430, -320, -210, -100, 20, 140, 260, 380, 500, 620]
def hw : Float := 7.0
def side : Float := 4.0
/-- height of the streets above the sea -/
def G : Float := 3.0
def cityX0 : Float := -771.0
def cityX1 : Float := 841.0
def cityZ0 : Float := -441.0
def cityZ1 : Float := 631.0

inductive District | downtown | midtown | beach | homes | docks | park
  deriving BEq

def district (x z : Float) : District :=
  if x > 540 then .docks
  else if z > 500 then .beach
  else if x > -70 && x < 170 && z > 140 && z < 380 then .park
  else if x > -190 && x < 410 && z > -320 && z < 140 then .downtown
  else if x < -430 then .homes
  else .midtown

/-- district names shown on screen -/
def areaName (x z : Float) : String :=
  if z < -520 then (if x > 150 then "KERNEL HEIGHTS" else "UNIVERSE HILLS")
  else if (z ≥ 675 && z ≤ 905 && (x - 110).abs ≤ 9) ||
      (z ≥ 855 && z ≤ 905 && (x - 110).abs ≤ 24) ||
      (z ≥ 856 && z ≤ 878 && x ≥ 134 && x ≤ 192) then "COERCION PIER"
  else if x > 850 || x < -860 || z > 800 then "THE PACIFIC UNKNOWN"
  else if z > 640 then "COERCION BEACH"
  else match district x z with
    | .downtown => "DOWNTOWN MATHLIB" | .midtown => "SIMP CITY" | .beach => "OMEGA STRIP"
    | .homes => "INDUCTION GARDENS" | .docks => "PORT DECIDABLE" | .park => "QUOTIENT PARK"

/-! ## Terrain -/
def tn : UInt32 := 376
def ts : Float := 8.0
def tx0 : Float := -1500.0
def tz0 : Float := -1900.0

/-- The hill road, from the north edge of the city around the observatory and back. -/
def hillPts : Array V3 := #[⟨50, 3, -430⟩, ⟨50, 4, -500⟩, ⟨30, 12, -570⟩, ⟨-60, 28, -640⟩, ⟨-170, 47, -690⟩, ⟨-260, 66, -780⟩, ⟨-250, 86, -890⟩, ⟨-150, 104, -960⟩, ⟨-30, 122, -1010⟩,
  ⟨90, 137, -1040⟩, ⟨200, 141, -1010⟩, ⟨290, 128, -940⟩, ⟨300, 108, -850⟩, ⟨380, 88, -780⟩, ⟨490, 66, -760⟩, ⟨560, 44, -690⟩, ⟨540, 24, -600⟩, ⟨540, 8, -510⟩, ⟨540, 3, -430⟩]

def crom (a b c d t : Float) : Float :=
  0.5 * (2.0 * b + (c - a) * t + (2.0 * a - 5.0 * b + 4.0 * c - d) * t * t + (3.0 * b - a - 3.0 * c + d) * t * t * t)
/-- sample a curve through the points about every `step` metres -/
def sampleCurve (ps : Array V3) (n : Nat) : Array V3 := Id.run do
  let mut r := #[]
  for i in [0:ps.size - 1] do
    let a := ps[i - 1]!; let b := ps[i]!; let c := ps[i + 1]!; let d := ps[min (i + 2) (ps.size - 1)]!
    for k in [0:n] do
      let t := k.toFloat / n.toFloat
      r := r.push (⟨crom a.x b.x c.x d.x t, crom a.y b.y c.y d.y t, crom a.z b.z c.z d.z t⟩ : V3)
  return r.push ps.back!
def hill : Array V3 := sampleCurve hillPts 12

/-- The expressway on stilts along the north side of the city. -/
def skyPts : Array V3 := #[⟨-760, 3, -430⟩, ⟨-745, 4.5, -480⟩, ⟨-690, 8, -512⟩, ⟨-600, 11, -516⟩, ⟨-400, 12, -500⟩, ⟨-150, 12, -486⟩, ⟨100, 12.5, -488⟩, ⟨350, 13, -492⟩, ⟨560, 13, -500⟩, ⟨720, 11, -508⟩, ⟨800, 7.5, -496⟩, ⟨830, 4.2, -468⟩, ⟨830, 3, -430⟩]
def sky : Array V3 := sampleCurve skyPts 12

def natural (x z : Float) : Float :=
  -- island outline with a noisy coast
  let nx := x / 1250.0; let nz := (z + 480.0) / 1330.0
  let r := (nx * nx * nx * nx + nz * nz * nz * nz).sqrt.sqrt + (fbm (x * 0.0021 + 9.0) (z * 0.0021 + 3.0) - 0.47) * 0.35
  let land := smoothF 1.02 0.86 r
  let hillM := smoothF (-500.0) (-860.0) z
  let ridge := 1.0 - (2.0 * vnoise (x * 0.0033 + 40.0) (z * 0.0033 + 8.0) - 1.0).abs
  let h := hillM * (30.0 + 120.0 * fbm (x * 0.0026 + 3.0) (z * 0.0026 + 1.0) + 62.0 * ridge * ridge + 9.0 * fbm (x * 0.021) (z * 0.021))
  let flat := 2.6 + 5.0 * (fbm (x * 0.008) (z * 0.008) - 0.47) * smoothF (-440.0) (-560.0) z
  lerpF (-14.0) (flat + h * smoothF 1.0 0.72 r) land

/-- terrain height before it is stored; the city, the beach and the roads shape it -/
def rawHeight (x z : Float) : Float := Id.run do
  let mut h := natural x z
  -- the city stands on a flat plate
  let dx := fmax (fmax (cityX0 - x) (x - cityX1)) 0.0
  let dz := fmax (fmax (cityZ0 - z) (z - cityZ1)) 0.0
  let d := (dx * dx + dz * dz).sqrt
  if x > 841.0 && z > -441.0 && z < 640.0 then
    -- the harbour wall drops into deep water
    h := if x < 900.0 then G else -9.0
  else if z > cityZ1 && x > -800.0 && x < 870.0 then
    -- boardwalk, then a long beach that slopes into the sea
    let q := z - 662.0
    let b := if q < 0 then G - 0.05 else if q < 100 then lerpF 2.9 0.0 (q / 100.0) else lerpF 0.0 (-14.0) (sat ((q - 100.0) / 190.0))
    let e := smoothF 870.0 780.0 x * smoothF (-800.0) (-720.0) x
    h := lerpF (fmin h b) b e
  else
    h := lerpF (G - 0.02) h (smoothF 0.0 70.0 d)
  if z < -432.0 then
    -- cut and fill along the hill road
    let mut best := 1e9
    let mut hy := 0.0
    for p in hill do
      let ex := p.x - x; let ez := p.z - z
      let e := ex * ex + ez * ez
      if e < best then best := e; hy := p.y
    let e := best.sqrt
    if e < 62.0 then h := lerpF (hy - 0.35) h (smoothF 11.0 60.0 e)
  -- the hilltop plateau of the observatory
  let ox := x - 110.0; let oz := z + 1105.0
  let od := (ox * ox + oz * oz).sqrt
  return lerpF 146.0 h (smoothF 38.0 95.0 od)

/-! ## Cells with colliders -/
def cn : UInt32 := 128
def cs : Float := 30.0
def cx0 : Float := -1920.0
def cz0 : Float := -2100.0

/-- addresses of the map tables -/
def pTables : UInt32 := 96
@[inline] def hgt : BaseIO UInt32 := load32 96
@[inline] def boxHead : BaseIO UInt32 := load32 100
@[inline] def deckHead : BaseIO UInt32 := load32 104

def init : BaseIO Unit := do
  store32 96 (← Root.rawAlloc (tn * tn * 4))
  store32 100 (← Root.rawAlloc (cn * cn * 4))
  store32 104 (← Root.rawAlloc (cn * cn * 4))
  Mem.fill (← boxHead) 0 (cn * cn * 4)
  Mem.fill (← deckHead) 0 (cn * cn * 4)

def fillTerrain (z0 z1 : Nat) : BaseIO Unit := do
  let p ← hgt
  for j in [z0:z1] do for i in [0:tn.toNat] do
    storeF32 (p + (j.toUInt32 * tn + i.toUInt32) * 4) (rawHeight (tx0 + i.toFloat * ts) (tz0 + j.toFloat * ts))

@[inline] def tAt (i j : UInt32) : BaseIO Float := do loadF32 ((← hgt) + (j * tn + i) * 4)

/-- terrain height with the same triangles as the mesh -/
def terrain (x z : Float) : BaseIO Float := do
  let fx := (x - tx0) / ts; let fz := (z - tz0) / ts
  if fx < 0.0 || fz < 0.0 || fx ≥ tn.toFloat - 1.001 || fz ≥ tn.toFloat - 1.001 then return -14.0
  let i := fx.toUInt32; let j := fz.toUInt32
  let u := fx - i.toFloat; let v := fz - j.toFloat
  let a ← tAt i j; let b ← tAt (i + 1) j; let c ← tAt i (j + 1); let d ← tAt (i + 1) (j + 1)
  if u + v < 1.0 then return a + (b - a) * u + (c - a) * v
  else return d + (c - d) * (1.0 - u) + (b - d) * (1.0 - v)

partial def nearGo (a : Array Float) (x : Float) (i : USize) (best : Float) : Float :=
  if h : i.toNat < a.size then
    let d := (a.uget i h - x).abs
    nearGo a x (i + 1) (fmin best d)
  else best
/-- distance to the closest avenue or street -/
@[inline] def roadDist (x z : Float) : Float := fmin (nearGo xs x 0 1e9) (nearGo zs z 0 1e9)
@[inline] def inCity (x z : Float) : Bool := x > cityX0 && x < cityX1 && z > cityZ0 && z < cityZ1

@[inline] def cellIdx (x z : Float) : UInt32 :=
  let i := (clampF ((x - cx0) / cs) 0.0 (cn.toFloat - 1.0)).toUInt32
  let j := (clampF ((z - cz0) / cs) 0.0 (cn.toFloat - 1.0)).toUInt32
  j * cn + i

def link (head : UInt32) (obj : UInt32) (x0 z0 x1 z1 : Float) : BaseIO Unit := do
  let c := fun (v o : Float) => (clampF ((v - o) / cs) 0.0 (cn.toFloat - 1.0)).toUInt32
  let i0 := c x0 cx0; let i1 := c x1 cx0; let j0 := c z0 cz0; let j1 := c z1 cz0
  for j in [j0.toNat:j1.toNat + 1] do for i in [i0.toNat:i1.toNat + 1] do
    let h := head + (j.toUInt32 * cn + i.toUInt32) * 4
    let n ← Root.rawAlloc 8
    store32 n (← load32 h); store32 (n + 4) obj
    store32 h n

/-- A solid box: centre, half sizes, height range and yaw. -/
def addBox (cx cz hx hz y0 y1 yaw : Float) : BaseIO Unit := do
  let p ← Root.rawAlloc 32
  for (v, i) in [cx, cz, hx, hz, y0, y1, yaw.cos, yaw.sin].zipIdx do storeF32 (p + i.toUInt32 * 4) v
  let r := if yaw == 0.0 then 0.0 else (hx * hx + hz * hz).sqrt
  let ex := if yaw == 0.0 then hx else r; let ez := if yaw == 0.0 then hz else r
  link (← boxHead) p (cx - ex - 1.0) (cz - ez - 1.0) (cx + ex + 1.0) (cz + ez + 1.0)

/-- A road deck between two points, which can slope. The answer is its record; a negative width at offset 24 switches it off. -/
def newDeck (a b : V3) (w : Float) : BaseIO UInt32 := do
  let p ← Root.rawAlloc 32
  for (v, i) in [a.x, a.y, a.z, b.x, b.y, b.z, w].zipIdx do storeF32 (p + i.toUInt32 * 4) v
  link (← deckHead) p (fmin a.x b.x - w) (fmin a.z b.z - w) (fmax a.x b.x + w) (fmax a.z b.z + w)
  return p
def addDeck (a b : V3) (w : Float) : BaseIO Unit := do let _ ← newDeck a b w

partial def deckGo (n : UInt32) (x z yref best : Float) : BaseIO Float := do
  if n == 0 then return best
  let p ← load32 (n + 4)
  let ax ← loadF32 p; let az ← loadF32 (p + 8)
  let dx := (← loadF32 (p + 12)) - ax; let dz := (← loadF32 (p + 20)) - az
  let l2 := dx * dx + dz * dz
  let t := ((x - ax) * dx + (z - az) * dz) / l2
  let mut best := best
  -- the ends overlap a little, so that bends have no gap, and never far enough to stand on air
  let over := fmin 0.02 (0.35 / l2.sqrt)
  if t ≥ -over && t ≤ 1.0 + over then
    let s := ((x - ax) * dz - (z - az) * dx) / l2.sqrt
    if s.abs < (← loadF32 (p + 24)) then
      let ay ← loadF32 (p + 4)
      let y := ay + ((← loadF32 (p + 16)) - ay) * t
      if y > best && y < yref + 1.1 then best := y
  deckGo (← load32 n) x z yref best

/-- height of the surface under (x, z) for something that is at height `yref` -/
def groundY (x z yref : Float) : BaseIO Float := do
  let base ← if inCity x z then pure (if roadDist x z < hw then G else G + 0.15) else terrain x z
  let head ← load32 ((← deckHead) + cellIdx x z * 4)
  if head == 0 then return base else deckGo head x z yref base

/-- Push a circle of radius `r` between heights `y0` and `y1` out of all boxes. Returns the new position, and y holds 1 when something was hit. -/
partial def pushGo (n : UInt32) (p : V3) (r y0 y1 : Float) : BaseIO V3 := do
  if n == 0 then return p
  let b ← load32 (n + 4)
  let mut p := p
  if y1 > (← loadF32 (b + 16)) && y0 < (← loadF32 (b + 20)) then
    let dx := p.x - (← loadF32 b); let dz := p.z - (← loadF32 (b + 4))
    let hx ← loadF32 (b + 8); let hz ← loadF32 (b + 12)
    let c ← loadF32 (b + 24); let s ← loadF32 (b + 28)
    let lx := dx * c - dz * s; let lz := dx * s + dz * c
    let qx := clampF lx (-hx) hx; let qz := clampF lz (-hz) hz
    let ex := lx - qx; let ez := lz - qz
    let d2 := ex * ex + ez * ez
    if d2 < r * r then
      let (ox, oz) :=
        if d2 > 1e-8 then let d := d2.sqrt; let k := (r - d) / d; (ex * k, ez * k)
        else -- centre is inside: leave through the closest wall
          let px := hx - lx.abs; let pz := hz - lz.abs
          if px < pz then (signF lx * (px + r), 0.0) else (0.0, signF lz * (pz + r))
      p := ⟨p.x + ox * c + oz * s, 1.0, p.z - ox * s + oz * c⟩
  pushGo (← load32 n) p r y0 y1
def pushOut (x z r y0 y1 : Float) : BaseIO V3 := do
  pushGo (← load32 ((← boxHead) + cellIdx x z * 4)) ⟨x, 0, z⟩ r y0 y1

/-- highest box top under a point, for landing on roofs -/
partial def roofGo (n : UInt32) (x z yref best : Float) : BaseIO Float := do
  if n == 0 then return best
  let b ← load32 (n + 4)
  let top ← loadF32 (b + 20)
  let mut best := best
  if top > best && top < yref + 0.6 then
    let dx := x - (← loadF32 b); let dz := z - (← loadF32 (b + 4))
    let c ← loadF32 (b + 24); let s ← loadF32 (b + 28)
    if (dx * c - dz * s).abs < (← loadF32 (b + 8)) && (dx * s + dz * c).abs < (← loadF32 (b + 12)) then best := top
  roofGo (← load32 n) x z yref best
def floorY (x z yref : Float) : BaseIO Float := do
  roofGo (← load32 ((← boxHead) + cellIdx x z * 4)) x z yref (← groundY x z yref)

/-- The floor for somebody on foot at height y who can step up by `up`. Higher edges stay walls, so nobody jumps onto them by magic. -/
def stepY (x z y up : Float) : BaseIO Float := do
  let base ← if inCity x z then pure (if roadDist x z < hw then G else G + 0.15) else terrain x z
  let head ← load32 ((← deckHead) + cellIdx x z * 4)
  let g ← if head == 0 then pure base else deckGo head x z (y + up - 1.1) base
  roofGo (← load32 ((← boxHead) + cellIdx x z * 4)) x z (y + up - 0.6) g

/-- distance along a ray to the first box, limited by `best` -/
partial def rayCell (n : UInt32) (o d : V3) (best : Float) : BaseIO Float := do
  if n == 0 then return best
  let b ← load32 (n + 4)
  let dx := o.x - (← loadF32 b); let dz := o.z - (← loadF32 (b + 4))
  let c ← loadF32 (b + 24); let s ← loadF32 (b + 28)
  let inv := fun (v : Float) => 1.0 / (if v.abs < 1e-7 then 1e-7 else v)
  let ix := inv (d.x * c - d.z * s); let iz := inv (d.x * s + d.z * c); let iy := inv d.y
  let lx := dx * c - dz * s; let lz := dx * s + dz * c
  let hx ← loadF32 (b + 8); let hz ← loadF32 (b + 12)
  let ax := (-hx - lx) * ix; let bx := (hx - lx) * ix
  let az := (-hz - lz) * iz; let bz := (hz - lz) * iz
  let ay := ((← loadF32 (b + 16)) - o.y) * iy; let yb := ((← loadF32 (b + 20)) - o.y) * iy
  let t0 := fmax (fmax (fmin ax bx) (fmin az bz)) (fmin ay yb)
  let t1 := fmin (fmin (fmax ax bx) (fmax az bz)) (fmax ay yb)
  rayCell (← load32 n) o d (if t0 < t1 && t0 > 0.0 && t0 < best then t0 else best)
partial def rayGo (o d : V3) (t max best : Float) : BaseIO Float := do
  -- written so that a broken number ends the walk as well
  if !(t ≤ fmin max (best + cs)) then return best
  let b ← rayCell (← load32 ((← boxHead) + cellIdx (o.x + d.x * t) (o.z + d.z * t) * 4)) o d best
  rayGo o d (t + cs * 0.45) max b
def rayBoxes (o d : V3) (max : Float) : BaseIO Float := rayGo o d 0.0 max max
partial def rayGround (o d : V3) (t step max : Float) : BaseIO Float := do
  if !(t < max) then return max
  let y := o.y + d.y * t
  if y < 260.0 && y < (← groundY (o.x + d.x * t) (o.z + d.z * t) (y + 1.0)) then return t
  rayGround o d (t + step) (step * 1.06) max
/-- first solid thing along a ray -/
def ray (o d : V3) (max : Float) : BaseIO Float := do
  let t ← rayBoxes o d max
  rayGround o d 0.4 0.5 t

/-! ## Road graph -/
structure Road where
  to : UInt32
  /-- 0 street, 1 hill road, 2 expressway -/
  kind : UInt32
  deriving Inhabited
def nx : Nat := xs.size
def nz : Nat := zs.size
def nGrid : Nat := nx * nz
def hillN : Array V3 := (Array.range 72).map fun i => hill[(i + 1) * 3 - 1]!
def skyN : Array V3 := (Array.range 47).map fun i => sky[(i + 1) * 3]!
def nodes : Array V3 :=
  ((Array.range nGrid).map fun k => ⟨xs[k % nx]!, G, zs[k / nx]!⟩) ++ hillN ++ skyN
def adj : Array (Array Road) := Id.run do
  let mut a : Array (Array Road) := Array.replicate nodes.size #[]
  let link := fun (a : Array (Array Road)) (i j : Nat) (k : UInt32) => (a.modify i (·.push ⟨j.toUInt32, k⟩)).modify j (·.push ⟨i.toUInt32, k⟩)
  for j in [0:nz] do for i in [0:nx] do
    let k := j * nx + i
    if i + 1 < nx then a := link a k (k + 1) 0
    if j + 1 < nz then a := link a k (k + nx) 0
  let chain := fun (a : Array (Array Road)) (s e first n : Nat) (kind : UInt32) => Id.run do
    let mut a := link a s first kind
    for i in [0:n - 1] do a := link a (first + i) (first + i + 1) kind
    return link a (first + n - 1) e kind
  -- the hill road leaves at x = 50 and returns at x = 540, the expressway joins the corners
  a := chain a 7 11 nGrid hillN.size 1
  a := chain a 0 13 (nGrid + hillN.size) skyN.size 2
  return a

/-- Signals: which direction of an intersection has green. 0 north-south, 1 east-west, 2 all red (or amber). -/
def phase (node : UInt32) (t : Float) : Nat × Bool :=
  let c := modF (t + (node % 5).toFloat * 3.7) 24.0
  if c < 9.5 then (0, false) else if c < 11.5 then (0, true) else if c < 12.0 then (2, false)
  else if c < 21.5 then (1, false) else if c < 23.5 then (1, true) else (2, false)

end Map
