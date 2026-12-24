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

/-- for tests: move the player and set the clock -/
def put (x z yaw pitch hour : Float) : BaseIO Unit := do
  let g ← rootTake 0
  let y ← Map.floorY x z 400
  rootPut { g with me := { g.me with p := ⟨x, y, z⟩, v := V3.zero }, cyaw := yaw, cpitch := pitch, hour }

/-- for tests: one number of the state -/
def peek (k : UInt32) : BaseIO Float := do
  let g ← rootTake 0
  let car := (g.carIdx g.inCar).map fun i => g.cars[i]!
  let r := match k.toNat with
    | 0 => g.me.p.x | 1 => g.me.p.y | 2 => g.me.p.z | 3 => g.me.v.len | 4 => g.me.hp | 5 => g.heat
    | 6 => g.cars.size.toFloat | 7 => g.peds.size.toFloat | 8 => g.junk.size.toFloat | 9 => g.inCar.toFloat
    | 10 => car.elim 0 (·.hp) | 11 => g.cash.toFloat | 12 => g.puffs.size.toFloat | 13 => (g.cars.filter (·.role == 1)).size.toFloat
    | 14 => (g.cars.filter fun c => c.role == 1 && c.b.v.len > 1.0).size.toFloat | 15 => g.over | 16 => g.cyaw | 17 => car.elim 0 fun c => c.b.up.y
    | 18 => (g.cars.filter (·.role == 3)).size.toFloat | 19 => (g.peds.filter fun p => p.act == .down).size.toFloat | 20 => g.job.toFloat | 21 => g.step.toFloat
    | 22 => g.hour | 23 => car.elim 0 fun c => yawOf c.b.fwd | _ => 0
  rootPut g
  return r
end Export
