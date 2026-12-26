import SL.Game.Types
/-! # Rigid bodies and vehicles -/
open Map

namespace Phys

/-- Contact of a point with the ground or a roof: a push out and an impulse with friction. Returns the body and the strength of the hit. -/
def pointGround (b : Body) (r : V3) (bounce fric : Float) : BaseIO (Body × Float) := do
  let p := b.p + r
  let g ← floorY p.x p.z (p.y + 0.7)
  let pen := g - p.y
  if pen ≤ 0.0 then return (b, 0.0)
  let n := V3.up
  let v := b.velAt r
  let b := { b with p := ⟨b.p.x, b.p.y + pen * 0.4, b.p.z⟩ }
  if v.y ≥ 0.0 then return (b, 0.0)
  let j := -(1.0 + (if v.y < -1.0 then bounce else 0.0)) * v.y / b.effm r n
  let t := v.flat
  let tl := t.len
  let jt := if tl < 1e-4 then V3.zero else
    let d := (1.0 / tl) * t
    (-(fmin (fric * j) (tl / b.effm r d))) * d
  return (b.hit r (⟨jt.x, j, jt.z⟩ : V3), -v.y)

/-- Eight corners against the ground. -/
def boxGround (b : Body) (bounce fric : Float) : BaseIO (Body × Float) := do
  let mut b := b
  let mut hard := 0.0
  let x := b.q.rot ⟨b.h.x, 0, 0⟩; let y := b.q.rot ⟨0, b.h.y, 0⟩; let z := b.q.rot ⟨0, 0, b.h.z⟩
  for k in [0:8] do
    let s := fun (i : Nat) (a : V3) => if (k / i) % 2 == 0 then a else -a
    let (b', f) ← pointGround b (s 1 x + s 2 y + s 4 z) bounce fric
    b := b'
    hard := fmax hard f
  return (b, hard)

/-- Resolve a sideways push `d` of a circle whose centre is at offset `r`. -/
def wallHit (b : Body) (r d : V3) (bounce fric : Float) : Body × Float :=
  let l := d.len
  if l < 1e-5 then (b, 0.0) else
  let n := (1.0 / l) * d
  let b := { b with p := b.p + d }
  let v := b.velAt r
  let vn := v.dot n
  if vn ≥ 0.0 then (b, 0.0) else
  let j := -(1.0 + bounce) * vn / b.effm r n
  let t := v - vn * n
  let tl := t.len
  let jt := if tl < 1e-4 then V3.zero else let e := (1.0 / tl) * t; (-(fmin (fric * j) (tl / b.effm r e))) * e
  (b.hit r (j * n + jt), -vn)

/-! ## Cars -/

/-- mass, engine force, power, grip -/
def spec (s : Nat) : Float × Float × Float × Float :=
  #[(1400.0, 8200.0, 150000.0, 1.12), (1250.0, 12500.0, 380000.0, 1.38), (1950.0, 11500.0, 190000.0, 1.05), (2050.0, 11500.0, 180000.0, 1.0),
    (2300.0, 10500.0, 140000.0, 0.96), (1650.0, 12800.0, 300000.0, 1.24), (1500.0, 8600.0, 150000.0, 1.10), (1550.0, 13200.0, 340000.0, 1.10)].getD s (1200.0, 0.0, 0.0, 1.0)
def topSpeed (s : Nat) : Float := #[46.0, 68.0, 42.0, 41.0, 36.0, 60.0, 45.0, 61.0].getD s 40.0
def carNames : Array String := #["LEMMA", "INFINITA GT", "FIELD EXTENSION", "PACKAGE", "MONOID VAN", "POLICE INTERCEPTOR", "TAXI", "BIG THEOREM", "COPTERM"]

/-- height of the centre of mass above the ground when the car stands still -/
def comY : Float := 0.52

def newBody (shape : Nat) (p : V3) (yaw : Float) : Body :=
  if shape == 8 then { p := p + ⟨0, 1.5, 0⟩, q := Quat.yaw yaw, h := ⟨1.0, 1.45, 2.6⟩, m := 1100 } else
  let c := Cars.shapes[shape]!
  let (m, _, _, _) := spec shape
  { p := p + ⟨0, comY, 0⟩, q := Quat.yaw yaw, h := ⟨c.wid * 0.5, 0.55, c.len * 0.5⟩, m }

/-- speed at the red line in each gear, as a part of the top speed -/
def gearTop : Array Float := #[0.21, 0.37, 0.56, 0.78, 1.06]

/-- share of the engine force on the rear axle: 0 pulls, 1 pushes -/
def rearShare (s : Nat) : Float := #[0.0, 0.74, 0.5, 0.75, 0.0, 0.62, 0.66, 0.9].getD s 0.5

/-- grip of the ground: sand and grass hold less than asphalt, and off-road tyres care less -/
def surface (shape : Nat) (p : V3) : Float :=
  let soft := if p.z > 638.0 && !(p.x > 88.0 && p.x < 134.0) then 0.66 else if district p.x p.z == .park && p.z < 380.0 then 0.80 else 1.0
  if shape == 2 || shape == 3 then 0.5 + 0.5 * soft else soft

/-- One step of a car with four sprung wheels. -/
def carStep (c : Car) (dt grav wet : Float) : BaseIO (Car × Float) := do
  let sh := Cars.shapes[c.shape]!
  let (_, force, power, grip) := spec c.shape
  let mut b := c.b
  let m := b.m
  let mu := grip * (1.0 - 0.24 * wet) * surface c.shape b.p
  -- a wreck pulls to one side and has less power
  let health := 0.5 + 0.5 * smoothF 0.0 65.0 c.hp
  let f := b.fwd; let u := b.up; let l := b.left
  let vf := b.v.dot f
  let top := topSpeed c.shape
  -- steering is quick at low speed and narrow at high speed
  let lim := 0.62 / (1.0 + vf.abs * 0.052)
  let bent := (1.0 - health) * 0.05 * (if c.id % 2 == 0 then 1.0 else -1.0) * sat (vf.abs * 0.1)
  -- The player steers through a spring, because a key is either up or down. The largest angle follows the grip that the tyres have at this speed.
  let side := Float.atan2 (b.v.dot l) (fmax vf.abs 0.1)
  -- Keep enough lock for city turns. The extra lock tapers at motorway speed.
  let most := 0.11 + 0.48 / (1.0 + 0.0045 * vf * vf)
  let drift := if vf > 5.0 then clampF (side - clampF side (-0.05) 0.05) (-0.5) 0.5 else 0.0
  let (st, stV) := if c.role != 2 then (approach c.steer (c.d.steer * lim + bent) (dt * (if c.d.steer.abs < 0.05 then 3.4 else 2.3)), 0.0) else
    -- in a slide the front wheels turn a little towards the way the car really goes
    let goal := clampF (c.d.steer * most * (if c.d.hand then 1.35 else 1.0) + drift * (if c.d.hand then 0.35 else 0.75) + bent) (-0.6) 0.6
    let k := if goal.abs < c.steer.abs || goal * c.steer < 0.0 then 30.0 else 17.5
    let a := k * k * (goal - c.steer) - 2.0 * k * c.steerV
    let v := c.steerV + a * dt
    (c.steer + v * dt, v)
  let droop := 0.11
  let kS := m * 9.81 / 4.0 / droop
  let kD := 0.95 * (kS * m / 4.0).sqrt
  -- contact heights of the four wheels
  let hub := fun (i : Nat) =>
    let x := (if i % 2 == 0 then 1.0 else -1.0) * (sh.wid * 0.5 - 0.14)
    let z := if i < 2 then sh.zf else sh.zr
    (x * l + (sh.wr - comY) * u + z * f : V3)
  let mut gs := #[0.0, 0.0, 0.0, 0.0]
  for i in [0:4] do
    let p := b.p + hub i
    gs := gs.set! i (← groundY p.x p.z (p.y + 0.45))
  -- slope of the ground under the car
  let gp := fun (i : Nat) => let p := b.p + hub i; (⟨p.x, gs[i]!, p.z⟩ : V3)
  let n0 := ((gp 0 + gp 1) - (gp 2 + gp 3)).cross ((gp 0 + gp 2) - (gp 1 + gp 3))
  let n := n0.norm
  let n := if n.y < 0.0 then -n else n
  let n := if n.y < 0.5 then V3.up else n
  let gas := c.d.gas
  let reverse := gas < 0.0 && vf < 1.5
  let braking := fmax c.d.brake (if gas < 0.0 && vf ≥ 1.5 then -gas else if gas > 0.0 && vf < -1.5 then gas else 0.0)
  -- gearbox: the engine loses its pull for a moment while the gear changes
  let g := if c.gear < 1 || c.gear > 5 then 1 else c.gear
  let rev := vf.abs / (top * gearTop[g - 1]!)
  let shift := fmax 0.0 (c.shift - dt)
  let (g, shift) := if shift > 0.0 then (g, shift) else
    if rev > 0.97 && g < 5 && gas > 0.0 then (g + 1, 0.20)
    else if g > 1 && vf.abs < top * gearTop[g - 2]! * (if gas > 0.9 then 0.80 else 0.60) then (g - 1, 0.10) else (g, 0.0)
  let rev := vf.abs / (top * gearTop[g - 1]!)
  let torque := (0.74 + 0.26 * smoothF 0.1 0.6 rev) * (1.0 - 0.22 * smoothF 0.88 1.05 rev) * (if shift > 0.0 then 0.12 else 1.0)
  -- turbo: earned by drifting and jumping, spent with a key
  let burn := c.d.boost && c.turbo > 0.02 && gas > 0.1 && vf > -1.0
  let kb := if burn then 1.75 else 1.0
  let drive := if braking > 0.0 then 0.0 else if reverse then fmax (gas * force * 0.62) (if vf < -11.0 then 0.0 else -1e9)
    else gas * fmin (force * (if burn then 1.35 else 1.0)) (kb * power / fmax vf 4.0) * torque * health * (if vf > top * (if burn then 1.14 else 1.0) then 0.0 else 1.0)
  let share := rearShare c.shape
  let mut comp := #[c.c0, c.c1, c.c2, c.c3]
  let old := comp
  let mut touch := 0
  let mut slip := 0.0
  let mut spinR := c.spinR
  -- All wheels read the same velocity. If each one saw the push of the wheel before it, the car would pull to one side.
  let still := b
  let mut deep := 0.0
  for i in [0:4] do
    let r := hub i
    let p := b.p + r
    let flat := (c.flats >>> i.toUInt32) &&& 1 != 0
    let x := gs[i]! + sh.wr - p.y - (if flat then 0.06 else 0.0)
    let x0 := comp[i]!
    let xc := clampF x (-droop) 0.16
    comp := comp.set! i xc
    if x > -droop && u.y > 0.25 then
      touch := touch + 1
      let rate := clampF ((xc - x0) / dt) (-6.0) 6.0
      -- the bump stop pushes hard on the way in and gives little back, so a car does not bounce like a ball
      deep := fmax deep x
      let extra := if x > 0.12 then (x - 0.12) * kS * (if (still.velAt r).dot n > 0.0 then 0.8 else 5.0) else 0.0
      -- the anti-roll bar moves load to the outer wheel
      let bar := 0.45 * kS * (xc - old[if i % 2 == 0 then i + 1 else i - 1]!)
      let nf := clampF (kS * (xc + droop) + bar + kD * rate + extra) 0.0 (m * 45.0)
      b := b.hit r ((nf * dt) * n)
      -- tyre forces in the plane of the road
      let fd := if i < 2 then st.cos * f + st.sin * l else f
      let fd := (fd - (fd.dot n) * n).norm
      let sd := n.cross fd
      let rc := r + (-sh.wr) * u
      let v := still.velAt rc
      let vl := v.dot fd; let vs := v.dot sd
      let a := Float.atan2 vs.abs (vl.abs + 0.6)
      let rear := i ≥ 2
      let locked := c.d.hand && rear
      -- grip falls away once the tyre slides
      let mUse := mu * (if rear then 1.03 else 1.0) * (1.0 - 0.30 * smoothF 0.16 0.7 a) * (if locked then 0.55 else 1.0) * (if flat then 0.58 else 1.0)
      let cap := mUse * nf
      let want := if locked then clampF (-vl * m * 0.25 / dt * 0.5) (-cap * 0.8) (cap * 0.8)
        else if braking > 0.0 then 
          -- the front brakes do more of the work, which keeps the tail behind the nose
          let hold := braking * cap * (if rear then 0.72 else 0.97)
          clampF (-vl * m * 0.25 / dt * 0.5) (-hold) hold
        else (if rear then share else 1.0 - share) * drive * 0.5 - (if gas.abs < 0.05 then vl * m * 0.035 else 0.0) - vl * m * (if flat then 0.05 else 0.004)
      let over := want.abs / fmax cap 1.0
      let fl := clampF want (-cap) cap
      -- the friction circle shares grip between both directions
      let left := (fmax (cap * cap - fl * fl * 0.72) (cap * cap * 0.12)).sqrt
      let fs := clampF (-vs * m * 0.25 / dt * 0.42) (-left) left
      b := b.hit rc (dt * (fl * fd + fs * sd))
      if rear then
        slip := fmax slip (fmax (smoothF 1.6 5.5 vs.abs) (fmax (if over > 1.05 && drive.abs > 0.0 then sat ((over - 1.0) * 1.4) else 0.0) (if locked && vl.abs > 3.0 then 0.9 else 0.0)))
        if braking > 0.8 && vl > 9.0 then slip := fmax slip 0.35
  -- a very hard landing must not push the car through the road
  if deep > 0.24 then b := { b with p := b.p + ⟨0, deep - 0.24, 0⟩ }
  -- air, turning resistance and a little help against spins
  let sp := b.v.len
  b := { b with v := b.v + (dt * (-(0.36 + (power / (top * top * top) - 0.36) * 0.75) * sp / m)) * b.v }
  b := { b with v := ⟨b.v.x, b.v.y - 9.81 * grav * dt, b.v.z⟩ }
  if touch ≥ 2 then
    b := { b with w := (1.0 - 1.1 * dt) • b.w }
    -- stability control: damp a spin that the driver did not ask for with the handbrake
    if !c.d.hand && c.d.steer * b.w.y ≤ 0.02 then b := { b with w := ⟨b.w.x, b.w.y * (1.0 - 1.9 * dt), b.w.z⟩ }
    -- Active roll damping while cornering. Work about the longitudinal
    -- axis only, leaving suspension pitch and flight unconstrained.
    if c.role == 2 && !c.d.hand && u.dot n > 0.72 && vf > 3 then
      let roll := b.w.dot f
      let level := 12.0 * (u.cross n).dot f
      let gain := smoothF 3 9 vf * smoothF 0.72 0.94 (u.dot n)
      b := { b with w := b.w + (damp roll level (23.0 * gain) dt - roll) * f }
    -- Arcade cornering for the player. Steer the ground velocity around
    -- the road normal as well as the chassis. Pure yaw assistance on its
    -- own makes the car face the exit while sliding into the far kerb.
    if c.role == 2 && !c.d.hand && touch ≥ 3 && vf > 3.0 && u.dot n > 0.82 then
      let request := clampF ((st - bent - 0.75 * drift) / most) (-1) 1
      let traction := sat (mu / 1.32) * (if c.flats == 0 then 1.0 else 0.46)
      let authority := smoothF 3.0 8.0 vf * smoothF 0.83 0.32 side.abs
      let rate := fmin (vf * 0.215) (2.34 - 1.36 * smoothF 15.0 47.0 vf)
      let target := request * rate * (0.46 + 0.54 * traction) * (2.72 / (sh.zf - sh.zr))
      let yaw := b.w.dot n
      let turn := damp yaw target ((if request.abs < 0.25 then 24.0 else 19.0) * authority) dt
      let w := b.w + (turn - yaw) * n
      let slipAngle := Float.atan2 (b.v.dot l) (fmax 0.1 (b.v.dot f))
      let lag := -turn * 0.065
      let correction := clampF (wrapA (lag - slipAngle) * 10.0 + turn) (-2.60) 2.60
      let arc := dt * authority * (0.52 + 0.48 * traction) * correction
      let v := (Quat.axis n arc).rot b.v
      b := { b with w, v }
    b := { b with v := b.v + (-dt * 0.022 * sp * grav) * n }
  else
    b := { b with w := (1.0 - 0.5 * dt) • b.w }
    if c.role == 2 then
      -- the driver can trim the car in the air
      b := { b with w := b.w + (dt * 0.7 * gas) * l + (dt * -1.6 * c.d.steer) * f }
      -- a gentle pull towards level flight makes jumps land on their wheels
      if u.y > -0.2 then b := { b with w := (1.0 - 1.2 * dt) • b.w + (dt * 4.5) • u.cross V3.up }
  let wl := b.w.len
  if wl > 7.0 then b := { b with w := (7.0 / wl) • b.w }
  b := { b with p := b.p + dt * b.v, q := b.q.integrate b.w dt }
  let mut hard := 0.0
  -- the shell touches the ground only when the car lies on its side or lands badly
  if touch < 4 then
    let (b', h) ← boxGround { b with h := ⟨b.h.x, 0.38, b.h.z⟩ } 0.12 0.45
    b := { b' with h := b.h }
    hard := h * 0.6
  -- walls, against three circles along the car
  let r0 := sh.wid * 0.5
  for z in [sh.len * 0.5 - r0, 0.0, -(sh.len * 0.5 - r0)] do
    let r := z * b.fwd
    let p := b.p + r
    let q ← pushOut p.x p.z r0 (p.y - 0.12) (p.y + 0.8)
    if q.y > 0.5 then
      let d : V3 := ⟨q.x - p.x, 0, q.z - p.z⟩
      let (b', h) := wallHit b (r - (0.999 * r0) • d.norm) d 0.22 0.32
      b := b'
      hard := fmax hard h
  let rpm := clampF (0.18 + 0.82 * rev) 0.0 1.0
  let rpm := if shift > 0.0 then rpm * 0.8 else rpm
  let earn := if touch == 0 then 0.22 else if slip > 0.45 && vf.abs > 8.0 then 0.16 else 0.035
  let turbo := sat (c.turbo + dt * (if burn then -0.30 else earn))
  let rpm := if drive.abs > 1.0 && slip > 0.4 then fmin 1.0 (rpm + 0.3 * slip) else rpm
  spinR := spinR + dt * (if c.d.hand then 0.0 else if slip > 0.4 && drive > 0.0 && braking == 0.0 then fmax (vf / sh.wr) 40.0 else vf / sh.wr)
  return ({ c with b, steer := st, steerV := stV, c0 := comp[0]!, c1 := comp[1]!, c2 := comp[2]!, c3 := comp[3]!, slip := if touch > 1 then slip else 0.0, gear := g, shift, turbo, burn,
                   rpm := damp c.rpm rpm 9.0 dt, spin := c.spin + dt * vf / sh.wr, spinR, ground := touch ≥ 2, air := if touch == 0 then c.air + dt else 0.0 }, hard)

/-- Helicopter: gas lifts, the brake axis lowers, and tilt moves it. `d.gas` is climb, `d.steer` is turn, and `aim` holds the wanted tilt (x sideways, z forward). -/
def heliStep (c : Car) (dt grav : Float) : BaseIO (Car × Float) := do
  let mut b := c.b
  let g ← floorY b.p.x b.p.z b.p.y
  let alt := b.p.y - 1.45 - g
  let on := c.role == 2 || c.role == 3
  let rp := approach c.rpm (if on then 1.0 else 0.0) (dt * 0.45)
  let u := b.up; let f := b.fwd
  let hdg := yawOf f
  let live := rp > 0.7 && alt > 0.12
  -- wanted attitude as a rotation, reached by a spring on the body
  let want := if live then (Quat.yaw hdg).mul ((Quat.axis ⟨1, 0, 0⟩ (c.aim.z * 0.46)).mul (Quat.axis ⟨0, 0, 1⟩ (c.aim.x * -0.42))) else Quat.yaw hdg
  let up' := want.rot V3.up
  let err := u.cross up'
  let k := if live then 7.0 else 12.0
  let yawRate := b.w.y
  let w := b.w + dt • ((k * err) - 3.4 • (⟨b.w.x, 0, b.w.z⟩ : V3) + (⟨0, 3.0 * ((if live then c.d.steer * 1.5 else 0.0) - yawRate), 0⟩ : V3))
  let climb := c.d.gas * 11.0
  let lift := if rp < 0.7 then 0.0 else if !live && c.d.gas ≤ 0.0 then 4.0 else 9.81 * grav + 1.9 * (climb - b.v.y)
  let lift := clampF lift 0.0 24.0
  let v := b.v + dt • (lift • (⟨u.x * 2.1, 1.0, u.z * 2.1⟩ : V3) + (⟨0, -9.81 * grav, 0⟩ : V3))
  let v := ⟨v.x * (1.0 - 0.23 * dt), v.y, v.z * (1.0 - 0.23 * dt)⟩
  b := { b with v := v, w := w }
  b := { b with p := b.p + dt * b.v, q := b.q.integrate b.w dt }
  if b.p.y > 340.0 then b := { b with p := ⟨b.p.x, 340.0, b.p.z⟩, v := ⟨b.v.x, fmin b.v.y 0.0, b.v.z⟩ }
  let (b', h) ← boxGround b 0.05 0.9
  b := b'
  let mut hard := if h > 4.0 then h else 0.0
  for z in [1.5, -0.8, -4.6] do
    let r := z * b.fwd
    let p := b.p + r
    let rr := if z < -2.0 then 0.5 else 1.3
    let q ← pushOut p.x p.z rr (p.y - 1.2) (p.y + 1.3)
    if q.y > 0.5 then
      let d : V3 := ⟨q.x - p.x, 0, q.z - p.z⟩
      let (b', h) := wallHit b (r - (0.99 * rr) • d.norm) d 0.35 0.3
      b := b'
      hard := fmax hard h
  return ({ c with b, rpm := rp, spin := c.spin + dt * rp * 34.0, ground := alt < 0.4, air := 0 }, hard)

/-- Two vehicles as rows of circles. Returns both bodies and the closing speed. -/
def carCar (a b : Car) : Car × Car × Float × V3 := Id.run do
  let mut x := a.b; let mut y := b.b
  let reach := x.h.z + y.h.z
  let d0 := y.p - x.p
  if d0.x * d0.x + d0.z * d0.z > reach * reach || d0.y.abs > 1.9 then return (a, b, 0.0, V3.zero)
  let mut hard := 0.0
  let mut at_ := V3.zero
  let ra := x.h.x; let rb := y.h.x
  for i in [0:3] do for j in [0:3] do
    let oa := ((i.toFloat - 1.0) * (x.h.z - ra)) • x.fwd
    let ob := ((j.toFloat - 1.0) * (y.h.z - rb)) • y.fwd
    let pa := x.p + oa; let pb := y.p + ob
    let e := (pb - pa).flat
    let l := e.len
    let pen := ra + rb - l
    if pen > 0.0 && l > 1e-4 then
      let n := (1.0 / l) • e
      let ta := y.m / (x.m + y.m)
      x := { x with p := x.p - (pen * ta) • n }
      y := { y with p := y.p + (pen * (1.0 - ta)) • n }
      let qa := oa + ra • n; let qb := ob - rb • n
      let rel := y.velAt qb - x.velAt qa
      let vn := rel.dot n
      if vn < 0.0 then
        let jn := -1.18 * vn / (x.effm qa n + y.effm qb n)
        let t := rel - vn • n
        let tl := t.len
        let jt := if tl < 1e-4 then V3.zero else (-(fmin (0.25 * jn) (tl / (x.effm qa n + y.effm qb n)))) • ((1.0 / tl) • t)
        let imp := jn • n + jt
        x := x.hit qa (-imp); y := y.hit qb imp
        if -vn > hard then hard := -vn; at_ := pa + ra • n
  return ({ a with b := x }, { b with b := y }, hard, at_)

/-- free box for debris and crates -/
def junkStep (j : Junk) (dt grav : Float) : BaseIO (Junk × Float) := do
  if j.rest > 1.2 then return (j, 0.0)
  let mut b := j.b
  b := { b with v := ⟨b.v.x, b.v.y - 9.81 * grav * dt, b.v.z⟩ }
  -- things float on the sea
  if b.p.y < 0.1 && (← groundY b.p.x b.p.z 0.0) < -0.3 then
    b := { b with v := ⟨b.v.x * (1.0 - 1.5 * dt), b.v.y + (fmin 30.0 (30.0 * (0.1 - b.p.y)) - 3.0 * b.v.y) * dt, b.v.z * (1.0 - 1.5 * dt)⟩, w := (1.0 - 1.5 * dt) • b.w }
  b := { b with p := b.p + dt * b.v, q := b.q.integrate b.w dt, w := (1.0 - 0.6 * dt) • b.w }
  let (b', h) ← boxGround b 0.3 0.55
  b := b'
  let r := fmin b.h.x b.h.z
  let q ← pushOut b.p.x b.p.z r (b.p.y - 0.2) (b.p.y + 0.2)
  if q.y > 0.5 then
    let d : V3 := ⟨q.x - b.p.x, 0, q.z - b.p.z⟩
    let (b', _) := wallHit b V3.zero d 0.35 0.3
    b := b'
  let still := b.v.len < 0.35 && b.w.len < 0.5
  if still && j.rest > 0.4 then b := { b with v := V3.zero, w := V3.zero }
  return ({ j with b, rest := if still then j.rest + dt else 0.0 }, h)

/-- half sizes of a loose thing along the world axes; tumbling things count as cubes -/
def extent (b : Body) : V3 :=
  let u := b.up.y.abs
  if u > 0.86 then
    let f := b.fwd
    let a := f.x.abs; let c := f.z.abs
    -- a square box that is turned a little keeps its width, so that stacks stay together
    ⟨b.h.x * fmax a c + b.h.z * fmin a c * 0.25, b.h.y, b.h.z * fmax a c + b.h.x * fmin a c * 0.25⟩
  else let r := (b.h.x + b.h.y + b.h.z) / 3.0; ⟨r, r, r⟩

/-- Two loose things: push them apart along the axis with the smallest overlap. The answer is none when they do not touch. -/
def junkPair (a b : Junk) : Option (Junk × Junk) :=
  let ea := extent a.b; let eb := extent b.b
  let d := b.b.p - a.b.p
  let ox := ea.x + eb.x - d.x.abs; let oy := ea.y + eb.y - d.y.abs; let oz := ea.z + eb.z - d.z.abs
  if ox ≤ 0.0 || oy ≤ 0.0 || oz ≤ 0.0 then none else
  let up := oy < fmin ox oz + 0.12
  let n : V3 := if up then ⟨0, signF d.y, 0⟩ else if ox < oz then ⟨signF d.x, 0, 0⟩ else ⟨0, 0, signF d.z⟩
  let pen := if up then oy else fmin ox oz
  let rel := b.b.v - a.b.v
  let vn := rel.dot n
  let k := a.b.m / (a.b.m + b.b.m)
  -- a thing that lies still carries the one on top of it
  let k := if up && a.rest > 0.4 && d.y > 0.0 then 1.0 else if up && b.rest > 0.4 && d.y < 0.0 then 0.0 else k
  let j := if vn < 0.0 then -1.15 * vn else 0.0
  let slide := if up then (0.12 : Float) • rel.flat else V3.zero
  let fix := fmax (pen - 0.01) 0.0 * 0.6
  let wake := fun (r : Float) => if vn < -0.9 || (!up && rel.len > 0.6) then 0.0 else r
  let calm := if up then 0.9 else 1.0
  some ({ a with rest := wake a.rest, b := { a.b with p := a.b.p - (fix * (1.0 - k)) • n, v := a.b.v - (j * (1.0 - k)) • n + (1.0 - k) • slide, w := calm • a.b.w } },
        { b with rest := wake b.rest, b := { b.b with p := b.b.p + (fix * k) • n, v := b.b.v + (j * k) • n - k • slide, w := calm • b.b.w } })

end Phys
