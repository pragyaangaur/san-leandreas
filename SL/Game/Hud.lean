import SL.Game.Jobs
/-! # Interface: every box, letter and dial is one quad -/
open Mem World Story

namespace Hud

structure Ui where
  st : R.Stage
  adv : UInt32
  w : Float
  h : Float
  /-- one unit is a pixel on a screen that is 800 high -/
  u : Float

def white : V3 := ⟨1, 1, 1⟩
def gold : V3 := ⟨1.0, 0.74, 0.25⟩
def mint : V3 := ⟨0.36, 0.86, 0.62⟩
def coral : V3 := ⟨1.0, 0.36, 0.26⟩
def sky : V3 := ⟨0.38, 0.68, 1.0⟩
def ink : V3 := ⟨0.03, 0.04, 0.06⟩

variable (c : Ui)

def quad (x y w h u0 v0 u1 v1 : Float) (col : V3) (a k ky kz rot : Float) : BaseIO Unit := do
  let p ← R.slot c.st.ui 64 4096
  if p != 0 then
    R.put4 p x y w h; R.put4 (p + 16) u0 v0 u1 v1; R.put4 (p + 32) col.x col.y col.z a; R.put4 (p + 48) k ky kz rot
def box (x y w h r : Float) (col : V3) (a : Float) : BaseIO Unit := quad c x y w h 0 0 1 1 col a 0 r 0 0
def ring (x y r wid frac : Float) (col : V3) (a : Float) : BaseIO Unit := quad c (x - r) (y - r) (2.0 * r) (2.0 * r) 0 0 1 1 col a 2 frac wid 0
def arrow (x y r yaw : Float) (col : V3) (a : Float) : BaseIO Unit := quad c (x - r * 0.8) (y - r) (1.6 * r) (2.0 * r) 0 0 1 1 col a 4 0 0 yaw
/-- a line between two points of the screen -/
def seg (x0 y0 x1 y1 w : Float) (col : V3) (a : Float) : BaseIO Unit := do
  let dx := x1 - x0; let dy := y1 - y0
  let l := (dx * dx + dy * dy).sqrt + w * 0.6
  quad c ((x0 + x1) * 0.5 - l * 0.5) ((y0 + y1) * 0.5 - w * 0.5) l w 0 0 1 1 col a 0 (w * 0.5) 0 (Float.atan2 dy dx)

def textW (s : String) (face : UInt32) (size : Float) : BaseIO Float := do
  let n := s.utf8ByteSize.toUInt32
  let mut w := 0.0
  for i in [0:n.toNat] do
    let b ← Root.strByte s i.toUInt32
    w := w + ((← loadF32 (c.adv + (face * 96 + (b - 32) % 96) * 4)) + 0.022 * face.toFloat) * size * 1.5
  return w
/-- text with its left end at x and its baseline at y -/
def text (s : String) (x y size : Float) (face : UInt32) (col : V3) (a : Float) : BaseIO Unit := do
  let n := s.utf8ByteSize.toUInt32
  let cell := size * 1.5
  let mut x := x
  for i in [0:n.toNat] do
    let b ← Root.strByte s i.toUInt32
    let k := face * 96 + (b - 32) % 96
    if b != 32 then
      let u := (k % 16).toFloat / 16.0; let v := (k / 16).toFloat / 12.0
      quad c (x - 0.125 * cell) (y - 0.72 * cell) cell cell u v (u + 1.0 / 16.0) (v + 1.0 / 12.0) col a 1 0 0 0
    x := x + ((← loadF32 (c.adv + k * 4)) + 0.022 * face.toFloat) * cell
/-- align: 0 left, 1 centre, 2 right; a soft shadow keeps it readable on any background -/
def label (s : String) (x y size : Float) (face : UInt32) (col : V3) (a : Float) (align : Nat) : BaseIO Unit := do
  let w ← if align == 0 then pure 0.0 else textW c s face size
  let x := if align == 1 then x - w * 0.5 else if align == 2 then x - w else x
  let o := fmax 1.0 (size * 0.055)
  text c s (x + o) (y + o) size face ink (a * 0.7)
  text c s x y size face col a

/-- Text that wraps at `maxW`. Returns the y of the last line. With `show' := false` it only measures. -/
def para (s : String) (x y size : Float) (face : UInt32) (col : V3) (a maxW : Float) (show' : Bool) : BaseIO Float := do
  let n := s.utf8ByteSize.toUInt32
  let cell := size * 1.5
  let adv := fun (i : UInt32) => (do
    let b ← Root.strByte s i
    return ((← loadF32 (c.adv + (face * 96 + (b - 32) % 96) * 4)) + 0.022 * face.toFloat) * cell : BaseIO Float)
  let mut cx := x
  let mut y := y
  let o := fmax 1.0 (size * 0.055)
  for i in [0:n.toNat] do
    let i := i.toUInt32
    let b ← Root.strByte s i
    let start := i == 0 || (← Root.strByte s (i - 1)) == 32
    if start && b != 32 then
      let mut w := 0.0
      for j in [i.toNat:n.toNat] do
        if (← Root.strByte s j.toUInt32) == 32 then break
        w := w + (← adv j.toUInt32)
      if cx + w > x + maxW && cx > x then
        cx := x
        y := y + size * 1.32
    if b != 32 && show' then
      let k := face * 96 + (b - 32) % 96
      let u := (k % 16).toFloat / 16.0; let v := (k / 16).toFloat / 12.0
      quad c (cx - 0.125 * cell + o) (y - 0.72 * cell + o) cell cell u v (u + 1.0 / 16.0) (v + 1.0 / 12.0) ink (a * 0.7) 1 0 0 0
      quad c (cx - 0.125 * cell) (y - 0.72 * cell) cell cell u v (u + 1.0 / 16.0) (v + 1.0 / 12.0) col a 1 0 0 0
    cx := cx + (← adv i)
  return y

/-- a square that stands on its corner -/
def diamond (x y r : Float) (col : V3) (a : Float) : BaseIO Unit := quad c (x - r) (y - r) (2.0 * r) (2.0 * r) 0 0 1 1 col a 0 (r * 0.25) 0 (pi * 0.25)

/-- position on the map picture -/
def mapUv (x z : Float) : Float × Float := ((x + City.mapR) / (2.0 * City.mapR), (z - City.mapCz + City.mapR) / (2.0 * City.mapR))

/-- everything that shows on the radar and on the big map: colour, size, place and whether it sticks to the edge -/
def blips (s : World) : Array (V3 × Float × V3 × Bool) := Id.run do
  let mut r := #[]
  if s.job == 0 then
    for h : k in [0:Story.list.size] do
      if Jobs.doneBit s k then r := r.push (mint, 3.2, Story.list[k].at', false)
  if s.job == 0 then for p in Jobs.tills do r := r.push (⟨0.35, 0.9, 0.45⟩, 3.0, p, false)
  if s.tipId != 0 && fractF (s.time * 3.0) < 0.6 then
    if let some w := s.peds.find? (·.id == s.tipId) then r := r.push (white, 4.0, w.p, true)
  for (kind, p) in Jobs.shops do r := r.push (if kind == 0 then sky else coral, 3.6, p, false)
  for q in s.cars do
    if q.role == 3 && !q.dead then r := r.push (if fractF (s.time * 2.0) < 0.5 then ⟨1, 0.2, 0.2⟩ else ⟨0.2, 0.4, 1⟩, 3.8, q.b.p, false)
    if q.role == 4 then r := r.push (⟨0.9, 0.5, 1⟩, 3.6, q.b.p, false)
  for q in s.peds do if q.role == 1 && q.act != .down || q.role == 2 && q.hp > 0.0 then r := r.push (if q.role == 1 then ⟨0.35, 0.55, 1⟩ else coral, 3.0, q.p, false)
  if let some (p, _, _) := s.chop then r := r.push (⟨0.2, 0.4, 1⟩, 5.0, p, false)
  if let some t := s.target then r := r.push (gold, 6.0, t, true)
  return r

def radar (s : World) : BaseIO Unit := do
  let u := c.u
  let r := 86.0 * u
  let cx := 30.0 * u + r; let cy := c.h - 34.0 * u - r
  let driving := s.inCar != 0
  let view := if driving then 190.0 + 2.2 * s.me.v.len else 130.0
  let (mu, mv) := mapUv s.me.p.x s.me.p.z
  let d := view / (2.0 * City.mapR)
  let rot := s.cyaw + pi
  ring c cx cy (r + 9.0 * u) (9.0 * u) 1 ink 0.55
  quad c (cx - r) (cy - r) (2.0 * r) (2.0 * r) (mu - d) (mv - d) (mu + d) (mv + d) ⟨0.92, 0.92, 0.92⟩ 0.94 3 1 0 rot
  let sn := rot.sin; let cs := rot.cos
  let onto := fun (p : V3) =>
    let x := (p.x - s.me.p.x) / view * r; let y := (p.z - s.me.p.z) / view * r
    (x * cs - y * sn, x * sn + y * cs)
  -- the way to go, cut at the edge of the dial
  for i in [1:s.route.size] do
    let (x0, y0) := onto s.route[i - 1]!; let (x1, y1) := onto s.route[i]!
    let n := 8
    for k in [0:n] do
      let t0 := k.toFloat / n.toFloat; let t1 := (k.toFloat + 1.0) / n.toFloat
      let ax := lerpF x0 x1 t0; let ay := lerpF y0 y1 t0; let bx := lerpF x0 x1 t1; let by' := lerpF y0 y1 t1
      let m := r - 3.0 * u
      if ax * ax + ay * ay < m * m && bx * bx + by' * by' < m * m then seg c (cx + ax) (cy + ay) (cx + bx) (cy + by') (4.6 * u) ⟨1, 0.55, 0.1⟩ 1
  -- while they search, a fan shows where each officer looks
  if s.heat ≥ 1.0 && !s.spot then
    let fan := fun (p f : V3) (reach : Float) => (do
      for k in [0:5] do
        let a := reach * k.toFloat / 5.0; let b := reach * (k.toFloat + 1.0) / 5.0
        let (x0, y0) := onto (p + a • f); let (x1, y1) := onto (p + b • f)
        let m := r - 6.0 * u
        if x0 * x0 + y0 * y0 < m * m && x1 * x1 + y1 * y1 < m * m then
          seg c (cx + x0) (cy + y0) (cx + x1) (cy + y1) ((0.55 * (a + b)) / view * r) ⟨0.45, 0.65, 1⟩ (0.42 - 0.06 * k.toFloat) : BaseIO Unit)
    for q in s.cars do if q.role == 3 && !q.dead then fan q.b.p q.b.fwd.flat.norm 48.0
    for q in s.peds do if q.role == 1 && q.act != .down then fan q.p (dirY q.yaw) 36.0
  for (col, size, p, stick) in blips s do
    let (x, y) := onto p
    let l := (x * x + y * y).sqrt
    let m := r - 5.0 * u
    if l < m || stick then
      let k := if l > m then m / l else 1.0
      let z := size * u
      box c (cx + x * k - z - 1.2 * u) (cy + y * k - z - 1.2 * u) (2.0 * z + 2.4 * u) (2.0 * z + 2.4 * u) (z + 1.2 * u) ink 0.85
      box c (cx + x * k - z) (cy + y * k - z) (2.0 * z) (2.0 * z) z col 1
  arrow c cx cy (14.0 * u) (s.cyaw - s.me.yaw) ink 1
  arrow c cx cy (10.0 * u) (s.cyaw - s.me.yaw) white 1
  -- north, health and armour
  let (nx, ny) := (sn * (0.0 - 1.0) * -1.0, cs * -1.0)
  label c "N" (cx + nx * (r - 9.0 * u)) (cy + ny * (r - 9.0 * u) + 5.0 * u) (13.0 * u) 1 white 0.9 1
  let hp := sat (s.me.hp * 0.01)
  ring c cx cy (r + 7.0 * u) (2.6 * u) hp (if hp < 0.3 then (if fractF (s.time * 2.0) < 0.5 then white else coral) else mint) 0.95
  if s.armour > 0.0 then ring c cx cy (r + 13.0 * u) (2.0 * u) (sat (s.armour * 0.01)) sky 0.95

def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else s!"{n}"

def dash (s : World) : BaseIO Unit := do
  let u := c.u
  let some k := s.carIdx s.inCar | return
  let q := s.cars[k]!
  let r := 62.0 * u
  let cx := c.w - 40.0 * u - r; let cy := c.h - 42.0 * u - r
  let kmh := q.b.v.len * 3.6
  let heli := q.shape == 8
  let f := if heli then sat (q.b.p.y / 340.0) else q.rpm
  let polar := fun (t radius : Float) =>
    let angle := (t * 1.5 - 0.75) * pi
    (cx + angle.sin * radius * u, cy - angle.cos * radius * u)
  box c (cx - 72*u) (cy - 72*u) (144*u) (144*u) (72*u) ink 0.76
  ring c cx cy (72*u) (1*u) 1 white 0.28
  -- A three-quarter tachometer, with a fixed redline and a live needle.
  for i in [0:41] do
    let t := i.toFloat / 40
    let major := i % 5 == 0
    let (x,y) := polar t (if major then 49 else 54)
    let (a,b) := polar t 60
    let col := if !heli && i ≥ 35 then coral else if t ≤ f then gold else white
    seg c x y a b ((if major then 3.5 else 2.2) * u) col (if t ≤ f || i ≥ 35 then 1 else 0.36)
  let (x,y) := polar (sat f) 46
  let (a,b) := polar (sat f) 61
  seg c x y a b (3.4*u) white 1
  label c s!"{kmh.toUInt32}" cx (cy + 11*u) (39*u) 1 white 1 1
  label c "KM/H" cx (cy + 27*u) (12*u) 0 white 0.84 1
  if !heli then box c (cx-12*u) (cy-41*u) (24*u) (20*u) (4*u) gold 0.94
  label c (if heli then s!"{q.b.p.y.toUInt32} M" else if q.b.v.dot q.b.fwd < -0.6 then "R" else s!"{q.gear}") cx (cy - 25*u) (15*u) 1 (if heli then gold else ink) 1 1
  if !heli then
    for i in [0:24] do
      let (x,y) := polar (i.toFloat / 24) 66
      let (a,b) := polar ((i.toFloat + 0.8) / 24) 66
      seg c x y a b (4*u) (if q.burn then white else sky) (if i.toFloat < q.turbo*24 then 1 else 0.22)
    label c "BOOST" cx (cy+56*u) (11*u) 1 (if q.burn then white else sky) 1 1
    if q.flats != 0 then label c "TYRE BURST" cx (cy - r - 18.0 * u) (14.0 * u) 1 (if fractF (s.time * 2.0) < 0.5 then coral else white) 1 1
  let hp := sat (q.hp * 0.01)
  box c (cx - 34.0 * u) (cy + 36.0 * u) (68.0 * u) (4.0 * u) (2.0 * u) white 0.2
  box c (cx - 34.0 * u) (cy + 36.0 * u) (68.0 * u * hp) (4.0 * u) (2.0 * u) (if hp < 0.35 then coral else mint) 1

def corner (s : World) : BaseIO Unit := do
  let u := c.u
  let x := c.w - 30.0 * u
  let hh := s.hour.toUInt32.toNat; let mm := (fractF s.hour * 60.0).toUInt32.toNat
  label c s!"{pad2 hh}:{pad2 mm}" x (40.0 * u) (20.0 * u) 1 white 0.9 2
  label c s!"${s.cash}" x (72.0 * u) (30.0 * u) 1 (if s.cashShow > 0.0 then mint else white) 1 2
  -- the police record as five tombstones
  if s.heat > 0.0 || s.grab > 0.0 then
    let blink := !s.spot && s.heat ≥ 1.0 && fractF (s.time * 1.6) < 0.5
    for i in [0:5] do
      let on := s.heat ≥ i.toFloat + 1.0 || i == 0 && s.heat > 0.05
      let y := 84.0 * u
      let bx := x - (5.0 - i.toFloat) * 23.0 * u + 5.0 * u
      box c (bx - 1.5 * u) (y - 1.5 * u) (19.0 * u) (23.0 * u) (3.0 * u) ink 0.6
      box c bx y (16.0 * u) (20.0 * u) (2.0 * u) (if on then (if blink then ⟨0.6, 0.6, 0.65⟩ else coral) else ⟨0.35, 0.36, 0.4⟩) (if on then 1 else 0.5)
    -- a bar shows how long the player must stay out of sight
    if s.heat ≥ 1.0 then
      let w := 110.0 * u
      let full := 7.0 + 5.0 * s.heat.floor
      label c (if s.spot then "SEEN" else "SEARCHING") (x - w - 10.0 * u) (99.0 * u) (13.0 * u) 1 (if s.spot then coral else white) 0.95 2
      box c (x - w) (112.0 * u) w (4.0 * u) (2.0 * u) ink 0.6
      box c (x - w) (112.0 * u) (w * sat (s.seen / full)) (4.0 * u) (2.0 * u) (if s.spot then coral else sky) 1
  let y := 142.0 * u
  let usable := s.inCar == 0 || Fight.oneHand s.gun
  if usable then
    label c Fight.gunNames[s.gun]! x y (17.0 * u) 1 white 0.95 2
    if s.gun > 0 && s.gun != 5 then
      let all := s.ammo[s.gun]!; let now := s.mag[s.gun]!
      let rest := if s.freeAmmo then "FREE" else s!"{all - min now all}"
      let w ← textW c rest 0 (15.0 * u)
      if s.reload > 0.0 then
        label c "RELOADING" x (y + 24.0 * u) (14.0 * u) 1 gold 0.95 2
        box c (x - 92.0 * u) (y + 30.0 * u) (92.0 * u) (3.0 * u) 1 ink 0.6
        box c (x - 92.0 * u) (y + 30.0 * u) (92.0 * u * sat (1.0 - s.reload / Fight.loadTime[s.gun]!)) (3.0 * u) 1 gold 1
      else
        label c rest x (y + 24.0 * u) (15.0 * u) 0 white 0.7 2
        label c s!"{now}" (x - w - 9.0 * u) (y + 24.0 * u) (22.0 * u) 1 (if now * 4 ≤ Fight.magSize[s.gun]! then coral else gold) 1 2
    if s.inCar == 0 then label c s!"G  GRENADES {s.nades}" x (y + 46.0 * u) (12.0 * u) 1 white 0.55 2
  -- the list of weapons shows up for a moment after a change
  if s.gunShow > 0.0 then
    let al := sat (s.gunShow * 3.0)
    for k in [0:8] do
      let yy := y + (72.0 + 24.0 * k.toFloat) * u
      let on := k == s.gun
      let empty := k != 0 && k != 5 && s.ammo[k]! == 0
      box c (x - 150.0 * u) (yy - 15.0 * u) (156.0 * u) (21.0 * u) (4.0 * u) (if on then gold else ink) ((if on then 0.95 else 0.55) * al)
      text c s!"{k + 1}" (x - 143.0 * u) yy (13.0 * u) 1 (if on then ink else white) (0.7 * al)
      let tw ← textW c Fight.gunNames[k]! 1 (13.0 * u)
      text c Fight.gunNames[k]! (x - tw) yy (13.0 * u) 1 (if on then ink else if empty then coral else white) al
  if s.heat ≥ 1.0 && !s.spot && s.inCar != 0 && s.inCar != s.known then label c "THEY DO NOT KNOW THIS CAR" x (126.0 * u) (11.0 * u) 1 mint 0.95 2
  if s.grab > 0.2 then label c "MOVE!" (c.w * 0.5) (c.h * 0.36) (34.0 * u) 1 coral 1 1

def cross (s : World) : BaseIO Unit := do
  let u := c.u
  let x := c.w * 0.5; let y := c.h * 0.5
  let col := if s.aimAt == 1 then coral else if s.aimAt == 2 then sky else white
  if s.gun == 7 && s.zoom < 0.4 && s.inCar == 0 then
    -- telescopic sight
    let r := c.h * 0.42
    ring c x y (r + c.w) (c.w * 0.5) 1 ⟨0, 0, 0⟩ 0.96
    ring c x y r (2.0 * u) 1 ink 1
    box c (x - r) (y - 0.6 * u) (2.0 * r) (1.2 * u) 0 ⟨0, 0, 0⟩ 0.8
    box c (x - 0.6 * u) (y - r) (1.2 * u) (2.0 * r) 0 ⟨0, 0, 0⟩ 0.8
    box c (x - 2.0 * u) (y - 2.0 * u) (4.0 * u) (4.0 * u) (2.0 * u) col 1
  else if s.gun > 0 && s.over ≤ 0.0 && (s.inCar == 0 || Fight.oneHand s.gun) then
    box c (x - 2.2 * u) (y - 2.2 * u) (4.4 * u) (4.4 * u) (2.2 * u) ink 0.5
    box c (x - 1.4 * u) (y - 1.4 * u) (2.8 * u) (2.8 * u) (1.4 * u) col 0.95
    if (s.aiming > 0.3 || s.cool > 0.0) && s.gun != 5 then
      let gap := (4.0 + 90.0 * s.recoil + 6.0 * (1.0 - s.aiming) + (if s.gun == 3 then 12.0 else 0.0)) * u
      let l := 7.0 * u; let t := 2.0 * u
      for (dx, dy) in [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0)] do
        let w := if dx != 0.0 then l else t; let h := if dx != 0.0 then t else l
        box c (x + dx * (gap + l * 0.5) - w * 0.5) (y + dy * (gap + l * 0.5) - h * 0.5) w h 1 col 0.9
  if s.hitmark > 0.0 then
    let (hc, big) : V3 × Float := if s.hitKind == 2 then (coral, 1.5) else if s.hitKind == 1 then (gold, 1.2) else (white, 1.0)
    for k in [0:4] do
      let a := pi * 0.25 + k.toFloat * pi * 0.5
      seg c (x + 7.0 * big * u * a.cos) (y + 7.0 * big * u * a.sin) (x + 14.0 * big * u * a.cos) (y + 14.0 * big * u * a.sin) (2.2 * big * u) hc 1

/-- a text on a dark plate, for messages -/
def plate (s : String) (cx y size : Float) (col : V3) (a : Float) : BaseIO Unit := do
  let w ← textW c s 0 size
  box c (cx - w * 0.5 - size * 0.8) (y - size * 1.15) (w + size * 1.6) (size * 1.75) (size * 0.4) ink (0.62 * a)
  text c s (cx - w * 0.5) y size 0 col a

/-- the task panel: which job, which step, what to do, and which key helps -/
def task (s : World) : BaseIO Unit := do
  let u := c.u
  let x := 30.0 * u; let y := 28.0 * u; let w := 372.0 * u; let pad := 16.0 * u
  let (head, sub, main, tip) := match current s with
    | some (j, _) =>
      -- lines and scenes do not count as steps
      let real := fun (q : Step) => Jobs.isCheckpoint q && (match q with | .heat .. => false | _ => true) || (match q with | .lose .. => true | _ => false)
      let n := (j.steps.filter real).size
      let k := ((j.steps.extract 0 (s.step + 1)).filter real).size
      (j.name, s!"{k} / {n}", Jobs.label s, Jobs.coach s)
    | none => match Jobs.nextJob s with
      | some k =>
        let j := Story.list[k]!
        ("NEXT IN THE STORY", s!"{k + 1} / {Story.list.size}", s!"Go to {people[j.who]!.name}: {j.brief}",
          if s.heat ≥ 1.0 then (if s.spot then "First lose the police: turn corners until they cannot see you" else s!"Hidden. Stay out of sight for {s.seen.ceil.toUInt32} more seconds")
          else if s.inCar == 0 && j.at'.distF s.me.p ≥ 8.0 && j.at'.distF s.me.p < 60.0 then "Walk to the gold diamond"
          else if j.at'.distF s.me.p < 8.0 then (if s.inCar != 0 then "Stop and press E" else "Press E to talk") else if s.inCar == 0 then "Get in a car with F and follow the gold diamond" else "Follow the gold arrows on the road")
      | none => ("SAN LEANDREAS", "", "", "")
  if main == "" then return
  let tw := w - 2.0 * pad
  let y1 ← para c main (x + pad) (y + 52.0 * u) (20.0 * u) 0 white 1 tw false
  let y2 ← para c tip (x + pad) (y1 + 25.0 * u) (14.5 * u) 0 white 1 tw false
  let bar := match current s with | some (_, .tail ..) => true | _ => false
  let hh := y2 - y + (if s.jobT > 0.0 then 40.0 * u else 0.0) + (if bar then 14.0 * u else 0.0) + 14.0 * u
  box c x y w hh (5.0 * u) ink 0.74
  box c x y (4.0 * u) hh (1.5 * u) gold 1
  label c head (x + pad) (y + 24.0 * u) (14.0 * u) 1 gold 1 0
  label c sub (x + w - pad) (y + 24.0 * u) (14.0 * u) 1 white 0.7 2
  let _ ← para c main (x + pad) (y + 52.0 * u) (20.0 * u) 0 white 1 tw true
  let _ ← para c tip (x + pad) (y1 + 25.0 * u) (14.5 * u) 0 ⟨0.78, 0.84, 0.9⟩ 1 tw true
  if s.jobT > 0.0 then
    let t := s.jobT.ceil.toUInt32.toNat
    label c s!"{t / 60}:{pad2 (t % 60)}" (x + pad) (y2 + 34.0 * u) (28.0 * u) 1 (if s.jobT < 12.0 && !bar then coral else gold) 1 0
  if bar then
    box c (x + pad) (y2 + 44.0 * u) tw (5.0 * u) (2.5 * u) white 0.2
    box c (x + pad) (y2 + 44.0 * u) (tw * sat s.susp) (5.0 * u) (2.5 * u) (if s.susp > 0.6 then coral else gold) 1

/-- A gold diamond over the target with the distance. It sits on the edge of the screen when the target is out of view. -/
def marker (s : World) : BaseIO Unit := do
  let u := c.u
  let some g := s.target | return
  let ring := match current s with | some (_, .rings ..) => true | _ => false
  let p := g + ⟨0, if ring then 0.0 else 2.9, 0⟩
  let e := p - s.v.eye
  let z := -(e.dot s.v.back)
  let t := (s.v.fov * 0.5).tan
  let ax := e.dot s.v.right; let ay := e.dot s.v.up
  let hw := c.w * 0.5; let hh := c.h * 0.5
  let zz := fmax z.abs 0.05
  let sx := ax / (zz * t) * hh; let sy := -(ay / (zz * t)) * hh
  let mx := hw - 60.0 * u; let my := hh - 70.0 * u
  let out := z < 0.05 || sx.abs > mx || sy.abs > my
  -- a target behind the camera is shown below, on its side
  let sy := if z < 0.05 then fmax sy.abs (0.6 * hh) else sy
  let k := if out then fmin 1.0 (fmin (mx / fmax sx.abs 1.0) (my / fmax sy.abs 1.0)) else 1.0
  let k := if z < 0.05 then fmin (mx / fmax sx.abs 1.0) (my / fmax sy.abs 1.0) else k
  let x := hw + sx * k; let y := hh + sy * k
  -- Keep the off-screen direction and its distance clear of the radar,
  -- speedometer, district caption and the two lines of driving hints.
  let y := if !out then y
    else if x < 244*u || x > c.w - (if s.areaT > 0 then 398 else 210)*u then
      fmin y (c.h - 260*u)
    else if s.noteT > 0 && (x - hw).abs < 414*u then fmin y (c.h - 165*u)
    else y
  let d := g.distF s.me.p
  let r := (if out then 9.0 else 8.0 + 1.0 * (s.time * 4.0).sin) * u
  diamond c x y (r + 2.5 * u) ink 0.8
  diamond c x y r gold 1
  if out then arrow c (x + 22.0 * u * signF sx) y (8.0 * u) (if sx > 0.0 then pi * 0.5 else -(pi * 0.5)) gold 0.95
  label c s!"{d.toUInt32} m" x (y + 27.0 * u) (14.0 * u) 1 white 0.95 1

/-- dialogue: the name of the speaker above the line -/
def speech (s : World) : BaseIO Unit := do
  let u := c.u
  let some (w, t) := s.lines[0]? | return
  let q := people[w]!
  let size := (if s.scene then 23.0 else 19.0) * u
  let maxW := fmin (c.w * 0.62) (720.0 * u)
  let one ← textW c t 0 size
  let tw := fmin one maxW
  let x := (c.w - tw) * 0.5
  let y := c.h - (if s.scene then 96.0 else 176.0) * u
  let y2 ← para c t x y size 0 white 1 (maxW + 2.0) false
  let pad := 18.0 * u
  let a := sat (s.lineT * 6.0)
  if !s.scene then box c (x - pad) (y - size * 2.45) (tw + 2.0 * pad) (y2 - y + size * 3.1) (8.0 * u) ink (0.66 * a)
  label c q.name x (y - size * 1.32) (size * 0.76) 1 q.col a 0
  if !s.scene then label c "PHONE" (x + tw) (y - size * 1.32) (size * 0.55) 1 white (0.45 * a) 2
  let _ ← para c t x y size 0 white a (maxW + 2.0) true

/-- black bars and the dialogue of a scene -/
def scene (s : World) : BaseIO Unit := do
  let u := c.u
  let b := 78.0 * u
  box c 0 0 c.w b 0 ⟨0, 0, 0⟩ 1
  box c 0 (c.h - 150.0 * u) c.w (150.0 * u) 0 ⟨0, 0, 0⟩ 0.94
  if let some (j, _) := current s then
    if s.step == 0 then
      label c acts[j.act]! (40.0 * u) (36.0 * u) (13.0 * u) 1 gold 0.9 0
      label c j.name (40.0 * u) (60.0 * u) (22.0 * u) 1 white 1 0
  label c "E  NEXT" (c.w - 40.0 * u) (50.0 * u) (14.0 * u) 1 white 0.7 2
  speech c s

def messages (s : World) (hint : String) : BaseIO Unit := do
  let u := c.u
  let mid := c.w * 0.5
  if s.noteT > 0.0 then plate c s.note mid (c.h - 60.0 * u) (18.0 * u) white (sat (s.noteT * 2.0))
  if hint != "" then plate c hint mid (c.h - 108.0 * u) (18.0 * u) gold 1
  if s.areaT > 0.0 then
    let a := sat (s.areaT * 1.5) * sat ((4.0 - s.areaT) * 2.0)
    let px := c.w - (34.0 - 12.0 * (1.0 - a)) * u
    let py := c.h - 208.0 * u
    label c s.area px py (30.0 * u) 1 white a 2
    box c (px - 64.0*u*a) (py + 9*u) (64.0*u*a) (3*u) 0 gold a
  if s.lines.size > 0 then speech c s
  if s.count > 0.0 then label c (if s.count < 0.6 then "GO" else s!"{s.count.ceil.toUInt32 - 1}") mid (c.h * 0.42) (120.0 * u) 1 (if s.count < 0.6 then mint else white) 1 1
  let b := s.banner
  if b.t > 0.0 then
    let a := sat (b.t * 1.4)
    box c 0 (c.h * 0.30) c.w (128.0 * u) 0 ink (0.5 * a)
    label c b.big mid (c.h * 0.30 + 72.0 * u) (66.0 * u) 1 (if b.good then gold else coral) a 1
    label c b.small mid (c.h * 0.30 + 106.0 * u) (19.0 * u) 0 white a 1

/-! ## Full screen map, help and the sandbox menu -/

def bigMap (s : World) : BaseIO Unit := do
  let u := c.u
  box c 0 0 c.w c.h 0 ink 0.75
  let z := fmin (c.h - 90.0 * u) (c.w - 60.0 * u)
  let x0 := (c.w - z) * 0.5; let y0 := 60.0 * u
  -- the picture is cut to the island with the city and the hills
  let lo := 0.13; let hi := 0.87
  quad c x0 y0 z z lo lo hi hi ⟨0.95, 0.95, 0.95⟩ 1 3 0 0 0
  let onto := fun (p : V3) => let (a, b) := mapUv p.x p.z; (x0 + (a - lo) / (hi - lo) * z, y0 + (b - lo) / (hi - lo) * z)
  for i in [1:s.route.size] do
    let (ax, ay) := onto s.route[i - 1]!; let (bx, by') := onto s.route[i]!
    seg c ax ay bx by' (4.0 * u) ⟨1, 0.5, 0.05⟩ 1
  for (col, size, p, _) in blips s do
    let (x, y) := onto p
    let q := size * u
    box c (x - q - 1.5 * u) (y - q - 1.5 * u) (2.0 * q + 3.0 * u) (2.0 * q + 3.0 * u) (q + 1.5 * u) ink 1
    box c (x - q) (y - q) (2.0 * q) (2.0 * q) q col 1
  if s.job == 0 then
    for h : k in [0:Story.list.size] do
      if Jobs.unlocked s k then
        let j := Story.list[k]
        let (x, y) := onto j.at'
        label c j.name x (y - 9.0 * u) (12.0 * u) 1 white 1 1
  let (x, y) := onto s.me.p
  arrow c x y (12.0 * u) (pi - s.me.yaw) white 1
  label c "SAN LEANDREAS" (c.w * 0.5) (42.0 * u) (30.0 * u) 1 gold 1 1
  label c "M closes the map. Gold is the story, green is a finished job, blue is paint, red is ammo, small green points are tills." (c.w * 0.5) (c.h - 10.0 * u) (14.0 * u) 0 white 0.9 1

def helpRows : Array (String × String) := #[("W A S D", "walk or drive"), ("MOUSE", "look around"), ("F", "get in or out of any vehicle"), ("SHIFT / SPACE", "run / jump, and in a car turbo / handbrake"), ("LEFT / RIGHT MOUSE", "shoot / aim"),
  ("1 TO 8 OR WHEEL", "choose a weapon"), ("R / G", "reload / throw a grenade, and R is the radio in a car"), ("E", "talk, use a shop, next line"), ("TAB", "sandbox menu"), ("M", "map"), ("C / H", "camera / horn"), ("X", "crouch"), ("COPTERM", "SPACE up, SHIFT down, W A S D fly"), ("P", "pause and show this list")]

def help (s : World) : BaseIO Unit := do
  let u := c.u
  box c 0 0 c.w c.h 0 ink 0.6
  let w := 620.0 * u
  let x := (c.w - w) * 0.5; let y := c.h * 0.5 - 250.0 * u
  box c x y w (500.0 * u) (14.0 * u) ink 0.82
  label c "PAUSED" (x + 34.0 * u) (y + 54.0 * u) (36.0 * u) 1 gold 1 0
  label c "P goes on" (x + w - 34.0 * u) (y + 50.0 * u) (16.0 * u) 0 white 0.8 2
  for h : i in [0:helpRows.size] do
    let (a, b) := helpRows[i]
    let yy := y + (90.0 + 24.5 * i.toFloat) * u
    label c a (x + 34.0 * u) yy (15.0 * u) 1 white 1 0
    label c b (x + 250.0 * u) yy (15.0 * u) 0 white 0.85 0
  let n := (List.range Story.list.size).foldl (init := 0) fun n k => if Jobs.doneBit s k then n + 1 else n
  let g := (List.range 30).foldl (init := 0) fun n k => if s.gems.toUInt32 &&& ((1 : UInt32) <<< k.toUInt32) != 0 then n + 1 else n
  label c s!"Jobs {n} of {Story.list.size}     Gems {g} of 30     Longest jump {s.bestJump.toUInt32} m" (x + 34.0 * u) (y + 460.0 * u) (16.0 * u) 0 mint 1 0

def onOff (b : Bool) : String := if b then "ON" else "OFF"
def slowNames : Array (String × Float) := #[("1/4", 0.25), ("1/2", 0.5), ("NORMAL", 1.0)]
def gravNames : Array (String × Float) := #[("MOON", 0.17), ("HALF", 0.5), ("EARTH", 1.0), ("HEAVY", 1.8)]
def rows (s : World) : Array (String × String) := #[
  ("Spawn vehicle", Phys.carNames[s.opt[0]!]!), ("Place object", (Jobs.objects[s.opt[1]!]!).1), ("Go to", (Jobs.places[s.opt[2]!]!).1), ("Weather", (Jobs.weathers[s.opt[3]!]!).1),
  ("Time of day", s!"{pad2 s.hour.toUInt32.toNat}:00"), ("Gravity", (gravNames.find? fun g => (g.2 - s.grav).abs < 0.01).elim "?" (·.1)), ("Speed of time", (slowNames.find? fun g => (g.2 - s.slow).abs < 0.01).elim "?" (·.1)),
  ("Police", onOff !s.noHeat), ("Damage to me", onOff !s.noHurt), ("Free ammo", onOff s.freeAmmo), ("Angry drivers", onOff s.angry), ("Repair and heal", "ENTER"), ("Remove my objects", "ENTER"),
  ("Picture size", if s.auto then "AUTO" else s!"{(s.scale * 100.0).round.toUInt32}%"), ("Volume", s!"{(s.volume * 100.0).round.toUInt32}%"),
  ("Give up this job", if s.job == 0 then "NO JOB" else "ENTER"), ("Skip this job", match Jobs.toSkip s with | some k => s!"JOB {k + 1}, ENTER" | none => "NO JOB"),
  ("Frame limit", if s.capped then "60 FPS" else "OFF")]

def sandbox (s : World) : BaseIO Unit := do
  let u := c.u
  let w := 400.0 * u; let x := 30.0 * u; let y := 70.0 * u
  let rs := rows s
  let rh := 27.0 * u
  box c x y w (64.0 * u + rh * rs.size.toFloat + 40.0 * u) (12.0 * u) ink 0.8
  label c "SANDBOX" (x + 22.0 * u) (y + 42.0 * u) (30.0 * u) 1 gold 1 0
  for h : i in [0:rs.size] do
    let (a, b) := rs[i]
    let yy := y + 64.0 * u + rh * i.toFloat
    let on := i == s.sel
    if on then box c (x + 8.0 * u) yy (w - 16.0 * u) (rh - 2.0 * u) (6.0 * u) gold 0.95
    let col := if on then ink else white
    text c a (x + 22.0 * u) (yy + 18.0 * u) (15.0 * u) 0 col 1
    let v := if on && (i < 15 || i == 17) && b != "ENTER" then s!"< {b} >" else b
    let tw ← textW c v 1 (15.0 * u)
    text c v (x + w - 22.0 * u - tw) (yy + 18.0 * u) (15.0 * u) 1 col 1
  text c "Arrows choose, ENTER does it, TAB closes" (x + 22.0 * u) (y + 64.0 * u + rh * rs.size.toFloat + 24.0 * u) (13.0 * u) 0 white 0.7

def title (s : World) : BaseIO Unit := do
  let u := c.u
  let x := 66.0 * u
  let y := c.h * 0.50
  let navy : V3 := ⟨0.018, 0.036, 0.082⟩
  quad c 0 0 (c.w * 0.7) c.h 0 0 1 1 navy 0.84 5 0 0 0
  -- A striped sun echoed on the back of the player's jacket.
  for i in [0:12] do
    let f := (i.toFloat + 0.5) / 12.0
    let w := 34.0 * (1.0 - (2.0 * f - 1.0) * (2.0 * f - 1.0)).sqrt
    box c (x + (35.0 - w) * u) (y + (-148.0 + i.toFloat * 5.6) * u) (w * 2.0 * u) ((5.8 - 2.2 * f) * u) u ⟨1, 0.8 - 0.53 * f, 0.29⟩ 1
  let word := fun (s : String) (dx dy size : Float) (col : V3) => do
    for (a,b) in [(-3.0,0.0), (3.0,0.0), (0.0,-3.0), (0.0,3.0), (3.0,7.0)] do
      text c s (x + (dx + a) * u) (y + (dy + b) * u) (size * u) 1 navy 1
    text c s (x + dx * u) (y + dy * u) (size * u) 1 col 1
  word "SAN" 83 (-81) 91 white
  word "LEANDREAS" 0 30 120 gold
  box c x (y + 82 * u) (270 * u) (53 * u) (5 * u) white (0.94 + 0.06 * (s.time * 3.0).sin)
  text c "CLICK OR PRESS ENTER" (x + 20 * u) (y + 117 * u) (23 * u) 1 navy 1
  label c "WASD  Move     Mouse  Look     F  Enter car     TAB  Sandbox     P  Controls" x (c.h - 50 * u) (17 * u) 0 white 0.93 0

def draw (hint : String) (w h : Float) : G Unit := do
  let s ← get
  let c : Ui := { st := s.l.stage, adv := s.l.gfx.fontAdv, w, h, u := fmin (h / 800.0) (w / 1000.0) }
  if !s.started then title c s; return
  if s.menu == 2 then bigMap c s; return
  if s.scene then scene c s; return
  if s.over ≤ 0.0 then
    marker c s; dash c s; corner c s; cross c s
    if s.menu != 1 then radar c s
    if s.menu != 1 then task c s
  messages c s hint
  if s.menu == 1 then sandbox c s
  if s.menu == 3 then help c s
end Hud
