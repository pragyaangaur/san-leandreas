import SL.Load
/-! # Entry points that the page calls -/
open Mem

structure Game where
  l : Loaded := default
  t : Targets := {}
  v : R.View := default
  yaw : Float := 0
  pitch : Float := 0
  deriving Inhabited

@[extern "ax_root_put"] opaque rootPut (g : Game) : BaseIO Unit
@[extern "ax_root_take"] opaque rootTake (u : UInt32) : BaseIO Game

namespace Export
def load (i : UInt32) : BaseIO UInt32 := do
  let g ← if i == 0 then pure default else rootTake 0
  let (l, more) ← Load.step g.l i.toNat
  rootPut { g with l, v := { (default : R.View) with eye := ⟨20, 6, 60⟩, fov := 1.05, hour := 15.5, cover := 0.45, grade := (1, 1, 0, 0), scale := 1 } }
  return if more then 1 else 0

/-- debugging camera -/
def cam (x y z yaw pitch hour : Float) : BaseIO Unit := do
  let g ← rootTake 0
  rootPut { g with yaw, pitch, v := { g.v with eye := ⟨x, y, z⟩, hour } }

def frame (dt : Float) : BaseIO Unit := do
  let g ← rootTake 0
  let s := g.l.stage
  let inp := s.mats + 1024
  GL.input inp
  let w ← loadF32 (inp + 532); let h ← loadF32 (inp + 536)
  let sc := 0.75
  let tw := (w * sc).toUInt32; let th := (h * sc).toUInt32
  let t ← if g.t.w == tw && g.t.h == th then pure g.t else do R.freeTargets g.t; R.mkTargets tw th
  let cy := g.yaw.cos; let sy := g.yaw.sin; let cp := g.pitch.cos; let sp := g.pitch.sin
  let f : V3 := ⟨sy * cp, sp, cy * cp⟩
  let r := (f.cross V3.up).norm
  let v := { g.v with right := r, up := r.cross f, back := -f, time := g.v.time + dt, dt, frame := g.v.frame + 1, wind := g.v.wind + dt }
  for sp in g.l.plan.spots do
    let d := sp.pos - v.eye
    if d.dot d < 90000.0 then
      let q := Quat.yaw sp.yaw
      let k := sp.scale
      R.add s sp.kind (k * q.rot ⟨1, 0, 0⟩) (k * V3.up) (k * q.rot ⟨0, 0, 1⟩) sp.pos V3.zero 1 1 1 0 0 0 1 0
  for i in [0:8] do
    let q := Quat.yaw 0.5
    let p : V3 := ⟨20.0 + 4.0 * i.toFloat, 3, 36⟩
    R.add s (R.carBase + i.toUInt32) (q.rot ⟨1,0,0⟩) V3.up (q.rot ⟨0,0,1⟩) p V3.zero (rnd 1 i.toUInt32) (rnd 2 i.toUInt32) (rnd 3 i.toUInt32) 0.4 0 1 1 0
    let c := Cars.shapes[i]!
    for (x, z) in [(1.0, c.zf), (-1.0, c.zf), (1.0, c.zr), (-1.0, c.zr)] do
      let o := p + q.rot ⟨x * (c.wid * 0.5 - 0.13), c.wr, z⟩
      R.add s R.wheelL ((x * c.wr) * q.rot ⟨1,0,0⟩) (c.wr * V3.up) ((x * c.wr) * q.rot ⟨0,0,1⟩) o V3.zero 1 1 1 0 0 0 1 0
  R.frame g.l.gfx t s v w.toUInt32 h.toUInt32
  rootPut { g with t, v }
end Export
