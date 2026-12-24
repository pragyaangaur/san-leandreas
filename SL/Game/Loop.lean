import SL.Game.Scene
/-! # One frame of the game -/
open Mem World

namespace Loop

def setup : G Unit := do
  Player.initCells
  modify fun s => { s with
    me := { Person.hero with p := ⟨59.5, Map.G + 0.15, 149.5⟩, yaw := 0.6 }, cyaw := 0.6, cpitch := -0.08, fade := 1.0,
    v := { (default : R.View) with eye := ⟨60, 5, 140⟩, back := ⟨0, 0, -1⟩, right := ⟨-1, 0, 0⟩, up := ⟨0, 1, 0⟩, fov := 1.02, hour := 16.6, cover := 0.42, grade := (1, 1, 0, 1), scale := 1 } }
  let _ ← Crowd.spawnCar 7 ⟨55.1, Map.G, 158⟩ 0 0
  let _ ← Crowd.spawnCar 1 ⟨55.1, Map.G, 167⟩ 0 0
  modify fun s => { s with cars := s.cars.map fun c => { c with col := if c.shape == 7 then ⟨0.86, 0.36, 0.12⟩ else ⟨0.10, 0.45, 0.50⟩ } }
  for _ in [0:40] do
    Crowd.populate
    modify fun s => { s with tick := s.tick + 1 }

def weather (dt : Float) : G Unit := modify fun s =>
  let rain := approach s.rain s.rainTo (dt * 0.08)
  let hour := s.hour + dt * s.hourRate
  { s with rain, cover := approach s.cover s.coverTo (dt * 0.03), wet := approach s.wet (if rain > 0.15 then 1.0 else 0.0) (dt * (if rain > 0.15 then 0.06 else 0.012)), hour := if hour ≥ 24.0 then hour - 24.0 else hour }

def frame (dt0 : Float) : G Unit := do
  let s ← get
  let st := s.l.stage
  let i ← Input.read (st.mats + 1024)
  let dt0 := clampF dt0 0.0001 0.05
  let dt := dt0 * s.slow
  modify fun s => { s with time := s.time + dt, tick := s.tick + 1, snd := 0, sndV := 0, fade := fmax 0.0 (s.fade - dt0 * 0.7), noteT := s.noteT - dt0, cashShow := s.cashShow - dt0, hurt := fmax 0.0 (s.hurt - dt0 * 0.7) }
  weather dt
  Player.camera i dt0
  Player.doors i
  if (← get).inCar == 0 then Player.onFoot i dt else Player.driving i dt
  Player.shooting i dt
  Player.vehicles dt #[]
  for k in [0:(← get).peds.size] do Crowd.stepPed k dt
  if (← get).tick % 6 == 0 then Crowd.populate
  Crowd.police dt
  Player.effects dt
  Scene.build dt
  -- render
  let s ← get
  let tw := (i.w * s.scale).toUInt32; let th := (i.h * s.scale).toUInt32
  if s.t.w != tw || s.t.h != th then
    R.freeTargets s.t
    let t ← R.mkTargets tw th
    modify fun s => { s with t, v := { s.v with frame := 0 } }
  let s ← get
  let v := { s.v with time := s.time, dt := dt0, frame := s.v.frame + 1, wind := s.time, hour := s.hour, rain := s.rain, wet := s.wet, cover := s.cover, grade := (1.0, 1.0, s.hurt, s.fade) }
  R.frame s.l.gfx s.t st v i.w.toUInt32 i.h.toUInt32
  modify fun s => { s with v }
end Loop
