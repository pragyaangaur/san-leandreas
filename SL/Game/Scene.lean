import SL.Game.Player
/-! # From the game state to the lists of the renderer -/
open Mem World

namespace Scene

def glow (s : R.Stage) (p : V3) (r : Float) (c : V3) (a : Float) : BaseIO Unit := R.puff s p r c a 0 1 0.6 0

def spots (w : World) (st : R.Stage) (night : Float) : G Unit := do
  let eye := w.ceye
  let sp := w.l.plan.spots
  let far : Float := 330.0
  let gone := w.gone
  let mut back := #[]
  for h : i in [0:sp.size] do
    let q := sp[i]
    let dx := q.pos.x - eye.x; let dz := q.pos.z - eye.z
    let d2 := dx * dx + dz * dz
    let g := gone.getD i 0.0
    if g > 0.0 then
      if d2 > 62500.0 then back := back.push i
      else if q.kind == 5 && d2 < 8100.0 && w.time - g < 40.0 then
        -- water from a broken hydrant
        for k in [0:7] do
          let t := fractF (w.time * 0.9 + k.toFloat / 7.0)
          let a := rnd i.toUInt32 (k.toUInt32 + (w.time * 0.9 + k.toFloat / 7.0).toUInt32 * 8) * 6.28
          R.puff st (q.pos + ⟨a.sin * t * 1.1, 0.2 + 6.2 * t - 5.0 * t * t, a.cos * t * 1.1⟩) (0.22 + 0.75 * t) ⟨0.85, 0.92, 1⟩ (0.55 * (1.0 - t)) a 0 0.3 (k.toFloat * 0.13)
    else
      let small := q.kind ≥ 5 && q.kind != 11 && q.kind != 12
      if d2 < (if small then 19600.0 else if q.kind ≤ 2 then 160000.0 else far * far) then
        let c := q.yaw.cos * q.scale; let s := q.yaw.sin * q.scale
        let col : V3 := if q.kind == 13 then (#[⟨1, 0.55, 0.45⟩, ⟨0.45, 0.8, 0.85⟩, ⟨1, 0.85, 0.4⟩, ⟨1, 1, 1⟩] : Array V3)[i % 4]! else ⟨1, 1, 1⟩
        R.add st q.kind ⟨c, 0, -s⟩ ⟨0, q.scale, 0⟩ ⟨s, 0, c⟩ q.pos V3.zero col.x col.y col.z 0 0 0 night 0
        if q.kind == 3 && night > 0.02 && d2 < 24000.0 then
          let o := q.pos + (⟨2.4 * s, 7.35, 2.4 * c⟩ : V3)
          R.lamp st o 19.0 ((95.0 * night) • (⟨1.0, 0.70, 0.40⟩ : V3)) ⟨0, -1, 0⟩ 0.12
          glow st o 0.7 ⟨1, 0.7, 0.4⟩ (0.5 * night)
        if q.kind == 4 && d2 < 26000.0 then
          -- find the junction, then show the light for this arm
          let gx := (Map.xs.findIdx? fun x => (x - q.pos.x).abs < 9.0).getD 0
          let gz := (Map.zs.findIdx? fun z => (z - q.pos.z).abs < 9.0).getD 0
          let (ph, amber) := Map.phase (gz * Map.nx + gx).toUInt32 w.time
          let mine := if s.abs > c.abs then 0 else 1
          let (y, cl) : Float × V3 := if ph != mine then (6.10, ⟨1, 0.06, 0.03⟩) else if amber then (5.78, ⟨1, 0.55, 0.05⟩) else (5.46, ⟨0.05, 1, 0.45⟩)
          for z in [3.0, 5.4] do
            glow st (q.pos + ⟨0.24 * c + z * s, y, -0.24 * s + z * c⟩) 0.30 cl (2.2 + 1.2 * night)
  if back.size > 0 then modify fun s => { s with gone := back.foldl (init := s.gone) fun g i => g.set! i 0.0 }

def car (w : World) (st : R.Stage) (c : Car) (dt night : Float) : BaseIO Unit := do
  let e := c.b.p - w.ceye
  let d := e.len
  if d > 420.0 then return
  let b := c.b
  let x := b.left; let y := b.up; let z := b.fwd
  let mv := dt • b.v
  let dmg := sat ((100.0 - c.hp) * 0.011)
  let driven := (c.role ≥ 1 && c.role ≤ 5 || c.role == 7) && !c.dead
  let beams := driven && (night > 0.25 || w.rain > 0.5)
  let braking := driven && (c.d.brake > 0.1 || c.d.gas < -0.05 && b.v.dot z > 0.5 || c.d.hand)
  let siren := c.role == 3 && w.heat ≥ 1.0 && !c.dead || c.shape == 5 && c.role == 2 && w.siren > 0.5
  let flags := (if beams then 1.0 else 0.0) + (if braking then 2.0 else 0.0) + (if siren then 4.0 else 0.0)
  if c.shape == 8 then
    let o := b.p - (1.45 : Float) • y
    R.add st R.heliL x y z o mv c.col.x c.col.y c.col.z 0.35 dmg flags 0 0
    if beams && d < 115.0 then
      let nose := o + (0.52 : Float) • y + (1.8 : Float) • z
      let aim := (z - (0.82 : Float) • y).norm
      R.lamp st nose 58 ⟨480,526,600⟩ aim 0.946
      if fractF (w.time * 1.16) < 0.13 then
        glow st (o + (3.16 : Float) • y - (5.3 : Float) • z) 0.51 ⟨1,0.022,0.011⟩ 2.1
      for side in [-1.0,1.0] do
        let nav := o + (side * 0.855) • x + (2.15 : Float) • y - (4.5 : Float) • z
        glow st nav 0.26 (if side > 0 then ⟨1,0.03,0.012⟩ else ⟨0.025,1,0.18⟩) 0.87
    let a := c.spin
    let r := b.q.mul (Quat.yaw a)
    let r0 := b.q.mul (Quat.yaw (a - dt * c.rpm * 34.0))
    let k := 4.6
    let q := o + (3.10 : Float) • y - (0.25 : Float) • z
    let _ := r0
    R.add st R.rotorL (k • r.rot ⟨1, 0, 0⟩) y (k • r.rot ⟨0, 0, 1⟩) q mv 1 1 1 0 0 0 1 0
    let t := b.q.mul ((Quat.axis ⟨0, 0, 1⟩ (pi * 0.5)).mul (Quat.yaw (a * 1.7)))
    R.add st R.rotorL (0.85 • t.rot ⟨1, 0, 0⟩) (t.rot ⟨0, 1, 0⟩) (0.85 • t.rot ⟨0, 0, 1⟩) (o + (2.35 : Float) • y - (5.35 : Float) • z + (0.16 : Float) • x) mv 1 1 1 0 0 0 1 0
  else
    let sh := Cars.shapes[c.shape]!
    let o := b.p - Phys.comY • y
    R.add st (R.carBase + c.shape.toUInt32) x y z o mv c.col.x c.col.y c.col.z (if c.dead then 0.0 else 0.35) (if c.dead then 1.0 else dmg) flags (if c.shape == 7 then 1 else 0) (rnd c.id.toUInt32 1)
    if d < 190.0 then
      for i in [0:4] do
        let s := if i % 2 == 0 then 1.0 else -1.0
        let front := i < 2
        if !(c.dead && i == 1) then
          let cp := #[c.c0, c.c1, c.c2, c.c3][i]!
          let hub := o + (s * (sh.wid * 0.5 - 0.14)) • x + (sh.wr + fmin cp 0.10) • y + (if front then sh.zf else sh.zr) • z
          let q := b.q.mul ((if front then Quat.yaw c.steer else Quat.one).mul (Person.rx (if front then c.spin else c.spinR)))
          let k := s * sh.wr
          R.add st R.wheelL (k • q.rot ⟨1, 0, 0⟩) (sh.wr • q.rot ⟨0, 1, 0⟩) (k • q.rot ⟨0, 0, 1⟩) hub mv 1 1 1 0 0 0 1 0
    let h := b.h.z
    if beams && d < 150.0 then
      let near := d < 80.0
      for s in (if near then [1.0, -1.0] else [0.0]) do
        let p := o + (s * 0.62) • x + (sh.nose * 0.85) • y + (h - 0.1) • z
        R.lamp st p (if near then 34.0 else 24.0) ((if near then 190.0 else 220.0) • (⟨1, 0.93, 0.8⟩ : V3)) (z - (0.13 : Float) • y).norm 0.86
        if (-(z.dot e)) > 0.0 then glow st (p + (0.15 : Float) • z) (0.35 + 0.004 * d) ⟨1, 0.93, 0.82⟩ (1.5 * sat (-(z.dot e) / d))
      if near then R.lamp st (o + (sh.tail * 0.8) • y - (h + 0.35) • z) 5.0 ((if braking then 5.0 else 1.4) • (⟨1, 0.05, 0.03⟩ : V3)) V3.zero (-1)
    if c.burn && d < 65.0 then
      let jet := o + (sh.sill + 0.055) • y - (sh.len * 0.5 + 0.18) • z
      R.lamp st jet 3.2 ⟨0.42, 1.45, 4.6⟩ V3.zero (-1)
    if siren then
      let on := fractF (w.time * 2.2) < 0.5
      let cl : V3 := if on then ⟨1, 0.05, 0.05⟩ else ⟨0.06, 0.18, 1⟩
      let p := o + (sh.roof + 0.35) • y + (if on then 0.35 else -0.35) • x
      R.lamp st p 24.0 ((22.0 * (0.35 + 0.65 * night)) • cl) V3.zero (-1)
      glow st p 0.9 cl 2.2

def rain (w : World) (st : R.Stage) : BaseIO Unit := do
  if w.rain < 0.05 then return
  let n := (900.0 * w.rain).toUInt32.toNat
  let eye := w.ceye
  let v := (⟨1.6, -17.0, 0.7⟩ : V3) - (0.35 : Float) • w.me.v
  let dir := v.norm
  for i in [0:n] do
    let q := i.toUInt32
    -- drops wrap around in a box that moves with the camera
    let wrap := fun (o e s : Float) => e + s * (fractF ((o - e) / s + 0.5) - 0.5)
    let x := wrap (rnd q 1 * 22.0 + v.x * w.time) eye.x 22.0
    let y := wrap (rnd q 2 * 14.0 + v.y * w.time) eye.y 14.0
    let z := wrap (rnd q 3 * 22.0 + v.z * w.time) eye.z 22.0
    let a : V3 := ⟨x, y, z⟩
    let wd := (0.0055 : Float) • ((a - eye).cross dir).norm
    let l := 0.55 + 0.3 * rnd q 4
    R.rib st a (a + l • dir) wd (0.4 • (⟨0.7, 0.78, 0.9⟩ : V3)) (0.30 * w.rain)

/-- Rotate the rim around the axle and translate the cabins without rolling them. -/
def ferris (w : World) (st : R.Stage) (night dt : Float) : BaseIO Unit := do
  if (w.ceye - City.wheelHub).len > 1700 then return
  let a := w.time * 0.077
  R.add st Props.wheel.toUInt32 ⟨a.cos,a.sin,0⟩ ⟨-a.sin,a.cos,0⟩ ⟨0,0,1⟩ City.wheelHub V3.zero 1 1 1 0 0 0 night 0
  for i in [0:Props.cabins] do
    let t := a + 2.0 * pi * i.toFloat / Props.cabins.toFloat
    let p := City.wheelHub + ⟨Props.radius * t.cos, Props.radius * t.sin, 0⟩
    let c : V3 := if i % 2 == 0 then ⟨1, 0.25, 0.18⟩ else ⟨0.05, 0.71, 0.77⟩
    let motion := (dt * 0.077 * Props.radius) • (⟨-t.sin, t.cos, 0⟩ : V3)
    R.add st Props.gondola.toUInt32 ⟨1,0,0⟩ V3.up ⟨0,0,1⟩ p motion c.x c.y c.z 0 0 0 night 0

def build (dt : Float) : G Unit := do
  let w ← get
  let st := w.l.stage
  let sun := R.sunAt w.renderHour
  let night := smoothF 0.10 (-0.06) sun.y
  spots w st night
  ferris w st night dt
  -- A soft key and cool edge light follow the focus point of dialogue shots.
  if w.scene && w.v.focus > 0.0 then
    let subject := w.ceye - w.v.focus • w.v.back
    let key := subject + (1.05 : Float) • w.v.back - (0.72 : Float) • w.v.right + ⟨0,0.65,0⟩
    let rim := subject - (0.65 : Float) • w.v.back + (0.92 : Float) • w.v.right + ⟨0,0.52,0⟩
    R.lamp st key 3.2 ⟨0.88,0.76,0.68⟩ V3.zero (-1)
    R.lamp st rim 2.5 ⟨0.36,0.91,1.34⟩ V3.zero (-1)
  -- Advertising light spills over the pavement, with distance fade at the edge of the block.
  if night > 0.001 || w.rain > 0.1 then
    for (p, c) in w.l.plan.signs do
      let d := p.dist w.ceye
      if d < 105 then
        let colour : V3 := ⟨(c &&& 255).toFloat / 255, ((c >>> 8) &&& 255).toFloat / 255, ((c >>> 16) &&& 255).toFloat / 255⟩
        let intensity := 44.0 * fmax night (w.rain * 0.4) * smoothF 105 74 d
        R.lamp st p 16 (intensity • colour) V3.zero (-1)
  for c in w.cars do car w st c dt night
  let eye := w.ceye
  for p in w.peds do
    let d := (p.p - eye).len
    if p.act != .sit && d < 150.0 then
      Person.draw st p (Quat.yaw p.yaw) dt w.time (d > 29.0 && w.v.fov > 0.65)
  if w.inCar == 0 && !(w.gun == 7 && w.zoom < 0.4) then
    let behind := (w.ceye - w.me.p - ⟨0, 1.5, 0⟩).len
    let speaking := w.scene && (match w.lines[0]? with | some (q, _) => q == 0 | none => false)
    if behind > 0.55 then Person.draw st { w.me with talk := if speaking then 1 else 0 } (Quat.yaw w.me.yaw) dt w.time
  for j in w.junk do
    let q := j.b.q; let k := j.scale
    let o := j.b.p - j.off • j.b.up
    R.add st j.kind (k • q.rot ⟨1, 0, 0⟩) (k • q.rot ⟨0, 1, 0⟩) (k • q.rot ⟨0, 0, 1⟩) o (dt • j.b.v) j.col.x j.col.y j.col.z 0 0 0 0 0
  for r in w.rockets do
    if r.fuse > 0.0 then
      let q := (Quat.yaw (r.t * 5.0)).mul (Person.rx (r.t * 9.0))
      R.add st 10 (0.13 • q.rot ⟨1, 0, 0⟩) (0.10 • q.rot ⟨0, 1, 0⟩) (0.13 • q.rot ⟨0, 0, 1⟩) r.p (dt • r.v) 0.12 0.16 0.10 0 0 0 0 0
      if fractF (r.t * r.t * 3.0) < 0.4 then glow st r.p 0.16 ⟨1, 0.1, 0.05⟩ 2.5
      continue
    let q := Quat.yaw (yawOf r.v)
    R.add st Props.tube.toUInt32 (0.6 • q.rot ⟨1, 0, 0⟩) (0.6 • V3.up) (0.6 • q.rot ⟨0, 0, 1⟩) r.p (dt • r.v) 1 1 1 0 0 0 1 0
    R.lamp st r.p 14 ⟨30, 14, 4⟩ V3.zero (-1)
  -- wind turbines, facing the sea
  for (x, z) in City.turbines do
    let d := (⟨x, 0, z⟩ - eye : V3).flat.len
    if d < 2600.0 then
      let y ← Map.terrain x z
      let a := w.time * (0.9 + 0.5 * w.rain) + x
      let c := a.cos; let s := a.sin
      R.add st R.bladeL (27.0 • (⟨c, s, 0⟩ : V3)) (27.0 • (⟨-s, c, 0⟩ : V3)) ⟨0, 0, 27⟩ ⟨x, y + City.turbineH + 0.2, z + 5.0⟩ V3.zero 1 1 1 0 0 0 1 0
  -- the lamp of the lighthouse sweeps over the bay
  if night > 0.05 then
    let o : V3 := ⟨122, Map.G + 1.4 + 28.3, 884⟩
    for k in [0:2] do
      let a := w.time * 0.55 + k.toFloat * pi
      let d := dirY a
      let sd := (d.cross (o - eye)).norm
      R.shaft st o (o + (155.0 : Float) • d) sd 6.8 ⟨0.9, 0.8, 0.55⟩ (0.12 * night)
    glow st o 4.0 ⟨1, 0.85, 0.55⟩ (3.0 * night)
  if let some (p, v, _) := w.chop then
    let yaw := yawOf (w.me.p - p)
    let q := (Quat.yaw yaw).mul (Person.rx (clampF (v.len * 0.012) 0 0.35))
    R.add st R.heliL (q.rot ⟨1, 0, 0⟩) (q.rot ⟨0, 1, 0⟩) (q.rot ⟨0, 0, 1⟩) p (dt • v) 0.10 0.12 0.17 0.4 0 1 0 0
    let r := q.mul (Quat.yaw (w.time * 34.0))
    R.add st R.rotorL (4.6 • r.rot ⟨1, 0, 0⟩) (q.rot ⟨0, 1, 0⟩) (4.6 • r.rot ⟨0, 0, 1⟩) (p + q.rot ⟨0, 3.1, -0.25⟩) (dt • v) 1 1 1 0 0 0 1 0
    let o := p + ⟨0, 0.4, 0⟩
    let d := (w.me.p - o).norm
    if night > 0.1 then
      R.lamp st o 95.0 ((700.0 * night) • (⟨0.85, 0.93, 1⟩ : V3)) d 0.984
      let e := o + (o.dist w.me.p) • d
      R.shaft st o e (d.cross (o - eye)).norm 4.1 ⟨0.6, 0.7, 0.85⟩ (0.13 * night)
    let on := fractF (w.time * 2.0) < 0.5
    glow st (p + ⟨0, 0.3, 0⟩) 0.8 (if on then ⟨1, 0.05, 0.05⟩ else ⟨0.06, 0.18, 1⟩) 2.5
  -- short lived things
  for p in w.puffs do
    if p.t ≥ 0.0 then
      let k := p.t / p.life
      let r := lerpF p.r0 p.r1 (k * (2.0 - k))
      let a := p.a * (if p.kind == 0.0 then (1.0 - k) * sat (p.t * 9.0 + 0.25) else 1.0 - k * k)
      R.puff st p.p r p.c a (p.seed * 6.28 + k * 0.6) p.kind (if p.kind == 0.0 then 0.4 + r * 0.6 else 0.25) p.seed
  for t in w.tracers do
    let d := (t.b - t.a).norm
    let l := t.a.dist t.b
    let k := t.t / 0.09
    let a := t.a + (l * k * 0.7) • d; let b := t.a + (l * fmin 1.0 (k * 0.7 + 0.35)) • d
    R.rib st a b (0.014 • (d.cross (a - eye)).norm) ⟨5, 3.2, 1.2⟩ 0.6
  if w.flash > 0.0 then R.lamp st (w.me.p + ⟨0, 2, 0⟩) 40 ((300.0 * w.flash) • (⟨1, 0.6, 0.25⟩ : V3)) V3.zero (-1)
  if w.bolt > 0.05 then R.lamp st (eye + ⟨60, 90, 40⟩) 420 ((26000.0 * w.bolt * w.bolt) • (⟨0.75, 0.85, 1⟩ : V3)) V3.zero (-1)
  for m in w.marks do
    if (m.a - eye).len < 110.0 then R.rib st m.a m.b m.w V3.zero (0.5 * m.k)
  -- spike strips: a dark band with bright teeth
  for (p, d, t) in w.spikes do
    let r := (3.0 * sat (t * 2.0)) • d.cross V3.up
    R.rib st (p + ⟨0, 0.05, 0⟩ - r) (p + ⟨0, 0.05, 0⟩ + r) ((0.22 : Float) • d) V3.zero 0.95
    for k in [0:13] do
      let q := p - r + (k.toFloat / 6.0) • r
      R.rib st q (q + ⟨0, 0.16, 0⟩) ((0.03 : Float) • d.cross V3.up) ⟨1.4, 1.45, 1.6⟩ 0.9
    glow st (p - r + ⟨0, 0.15, 0⟩) 0.3 ⟨1, 0.1, 0.05⟩ 1.6
    glow st (p + r + ⟨0, 0.15, 0⟩) 0.3 ⟨1, 0.1, 0.05⟩ 1.6
  rain w st
end Scene
