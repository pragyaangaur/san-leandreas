import SL.Game.Loop
/-! # Entry points that the page calls -/

@[extern "ax_root_put"] opaque rootPut (g : World) : BaseIO Unit
@[extern "ax_root_take"] opaque rootTake (u : UInt32) : BaseIO World

namespace Export
/-- run loading step `i`; the answer is 0 when the game is ready -/
def load (i : UInt32) : BaseIO UInt32 := do
  let g ← if i == 0 then pure default else rootTake 0
  let (l, more) ← Load.step g.l i.toNat
  let g := { g with l }
  if more then
    rootPut g
    return 1
  let ((), g) ← Loop.setup.run g
  rootPut g
  return 0

def frame (dt : Float) : BaseIO Unit := do
  let ((), g) ← (Loop.frame dt).run (← rootTake 0)
  rootPut g

/-- Browser refresh callback. Return the elapsed time rendered, or zero when waiting.
Keep fractional refresh intervals across frames (e.g. 144 Hz), but never catch up after a stall.
Input stays queued on skipped refreshes. The frame export still steps exact test intervals. -/
def tick (dt : Float) : BaseIO Float := do
  let g ← rootTake 0
  let elapsed := g.pendingTime + dt
  let budget := elapsed + g.frameLead
  let period := 1.0 / 60.0
  if g.capped && budget < period - 0.00075 then
    rootPut { g with pendingTime := elapsed }
    return 0
  let lead := if !g.capped || dt ≥ period then 0.0 else clampF (budget - period) (-0.00075) (0.75 * period)
  let ((), g) ← (Loop.frame elapsed).run { g with pendingTime := 0, frameLead := lead }
  rootPut g
  return elapsed

/-- for tests: move the player and set the clock -/
def put (x z yaw pitch hour : Float) : BaseIO Unit := do
  let g ← rootTake 0
  let y ← Map.floorY x z 400
  rootPut { g with me := { g.me with p := ⟨x, y, z⟩, v := V3.zero }, cyaw := yaw, cpitch := pitch, hour }

/-- for tests: put the player or the car that they drive somewhere, start a job, set the police record -/
def move (x z yaw : Float) : BaseIO Unit := do
  let g ← rootTake 0
  let y ← Map.floorY x z 400
  let p : V3 := ⟨x, y, z⟩
  let cars := g.cars.map fun c => if c.id == g.inCar && g.inCar != 0 then { c with b := { c.b with p := p + ⟨0, if c.shape == 8 then 1.5 else 0.55, 0⟩, v := V3.zero, w := V3.zero, q := Quat.yaw yaw } } else c
  rootPut { g with airT := 0, cars, me := { g.me with p, v := V3.zero }, cyaw := yaw }
/-- for tests: sit in a new vehicle on an empty road -/
def ride (shape : UInt32) : BaseIO Unit := do
  let g ← rootTake 0
  let act : G Unit := do
    modify fun s => { s with cars := #[], inCar := 0 }
    let id ← Crowd.spawnCar shape.toNat g.me.p 0 2
    modify fun s => { s with inCar := id, me := { s.me with act := .sit } }
  let ((), g) ← act.run g
  rootPut g
def job (k : UInt32) : BaseIO Unit := do
  let ((), g) ← (Jobs.begin' k.toNat).run (← rootTake 0)
  rootPut g
/-- for tests: finish off the gang and the car of the job -/
def cheat (u : UInt32) : BaseIO Unit := do
  let g ← rootTake 0
  let ring : Option V3 := match Story.current g with | some (_, .rings ..) => (Jobs.goal g).map (·.1) | _ => none
  let g : World := match ring with
    | some p => if u == 1 then { g with cars := g.cars.map fun c => if c.id == g.inCar then { c with b := { c.b with p, v := V3.zero } } else c } else g
    | none => g
  rootPut { g with peds := g.peds.map fun p => if p.role == 2 then { p with hp := 0, act := .down } else p,
                   cars := g.cars.map fun c => if c.id == g.jobCar && c.role == 5 then { c with hp := 0, fire := 0.05 } else c, lastJump := 40 }
def heat (h hp : Float) : BaseIO Unit := do
  let g ← rootTake 0
  rootPut { g with heat := h, seen := 20, lastSeen := g.me.p, known := g.inCar, me := { g.me with hp } }

/-- for tests: play one sound, or choose a radio station with k from 100 -/
def play (k : UInt32) (v : Float) : BaseIO Unit := do
  let g ← rootTake 0
  let ((), g) ← (if k ≥ 100 then modify fun s => { s with radio := (k - 100).toNat } else World.sound k v : G Unit).run g
  rootPut g

/-- for tests: is somebody on foot at this place stopped, and how high is the floor -/
def hit (x z y : Float) : BaseIO Float := return (← Map.pushOut x z 0.02 (y + 0.42) (y + 1.65)).y
def floor (x z y : Float) : BaseIO Float := Map.stepY x z y 0.42

/-- for tests: a roadblock at a place on a road that runs along z -/
def block (x z : Float) : BaseIO Unit := do
  let ((), g) ← (Crowd.block ⟨x, 0, z⟩ ⟨0, 0, 1⟩).run (← rootTake 0)
  rootPut g

/-- for tests: which jobs count as done -/
def story (bits : UInt32) : BaseIO Unit := do
  let g ← rootTake 0
  rootPut { g with done := bits.toNat }

/-- for tests: one number of the state -/
def peek (k : UInt32) : BaseIO Float := do
  let g ← rootTake 0
  let car := (g.carIdx g.inCar).map fun i => g.cars[i]!
  -- the closest citizen on foot, for tests
  let (near, _) := g.peds.foldl (init := ((none, 1e9) : Option Ped × Float)) fun (b : Option Ped × Float) q =>
    let d := q.p.dist g.me.p
    if q.role == 0 && q.act != .down && q.act != .sit && d < b.2 then (some q, d) else b
  let who := g.peds.find? (·.id == g.tipId)
  let r := match k.toNat with
    | 0 => g.me.p.x | 1 => g.me.p.y | 2 => g.me.p.z | 3 => g.me.v.len | 4 => g.me.hp | 5 => g.heat
    | 6 => g.cars.size.toFloat | 7 => g.peds.size.toFloat | 8 => g.junk.size.toFloat | 9 => g.inCar.toFloat
    | 10 => car.elim 0 (·.hp) | 11 => g.cash.toFloat | 12 => g.puffs.size.toFloat | 13 => (g.cars.filter (·.role == 1)).size.toFloat
    | 14 => (g.cars.filter fun c => c.role == 1 && c.b.v.len > 1.0).size.toFloat | 15 => g.over | 16 => g.cyaw | 17 => car.elim 0 fun c => c.b.up.y
    | 18 => (g.cars.filter (·.role == 3)).size.toFloat | 19 => (g.peds.filter fun p => p.act == .down).size.toFloat | 20 => g.job.toFloat | 21 => g.step.toFloat
    | 22 => g.hour | 23 => car.elim 0 fun c => yawOf c.b.fwd | 24 => (g.cars.filter fun c => !(c.b.p.len < 1e5 && c.b.v.len < 1e4 && c.b.w.len < 1e4 && c.b.q.x.abs ≤ 1.1)).size.toFloat
    | 25 => (g.peds.filter fun p => !(p.p.len < 1e5 && p.v.len < 1e4 && p.yaw.abs < 1e4)).size.toFloat
    | 26 => (g.junk.filter fun p => !(p.b.p.len < 1e5 && p.b.v.len < 1e4)).size.toFloat
    | 27 => (g.target.getD V3.zero).x | 28 => (g.target.getD V3.zero).z | 29 => g.sub.toFloat | 30 => g.place.toFloat | 31 => g.scale | 32 => g.route.size.toFloat | 33 => (g.route[1]?.getD V3.zero).x | 34 => (g.route[1]?.getD V3.zero).z
    | 35 => g.jobT | 36 => g.lastJump
    | 37 => car.elim 0 (·.gear.toFloat) | 38 => car.elim 0 (·.rpm) | 39 => car.elim 0 (·.turbo) | 40 => car.elim 0 (·.flats.toFloat) | 41 => if g.spot then 1 else 0 | 42 => g.seen | 43 => car.elim 0 (·.slip)
    | 44 => (g.cars.filter fun c => c.role == 3 && c.b.p.dist g.me.p < 40.0).size.toFloat | 45 => g.spikes.size.toFloat | 46 => if g.scene then 1 else 0 | 47 => g.susp | 48 => g.done.toFloat | 49 => g.count | 50 => g.retryT
    | 51 => g.tipId.toFloat | 52 => g.drops.size.toFloat | 53 => (g.mag.getD g.gun 0).toFloat | 54 => car.elim 0 (·.steer) | 55 => g.reload | 56 => g.robT | 57 => g.nades.toFloat | 58 => g.aimAt.toFloat | 59 => g.gun.toFloat | 60 => (g.peds.filter fun p => p.act == .hands).size.toFloat
    | 61 => near.elim 0 (·.p.x) | 62 => near.elim 0 (·.p.z) | 63 => who.elim 0 (·.p.x) | 64 => who.elim 0 (·.p.z) | 65 => near.elim 0 (·.held) | 66 => near.elim 0 (·.p.y)
    | 67 => (g.peds.filter fun p => p.role == 2 && p.act != .down).size.toFloat | 68 => (g.cars.filter (·.panic > 0.0)).size.toFloat | 69 => g.known.toFloat | 70 => g.rockets.size.toFloat
    | n => if n ≥ 100 then (let p := Jobs.tills.getD ((n - 100) / 2) V3.zero; if n % 2 == 0 then p.x else p.z) else 0
  rootPut g
  return r
end Export
