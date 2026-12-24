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
end Export
