import SL.Game.Types
/-!
# Sound, computed sample by sample

The page asks for blocks of 1470 stereo samples. A block is made of ten slices of 147 samples (a three hundredth of a second). Game values change once per slice, and the inner loops only read and write a small table of 32 bit floats, so they allocate nothing.
-/
open Mem

namespace Audio

def rate : Float := 44100.0
def frames : UInt32 := 1470
def slice : UInt32 := 147

/-- layout: 0 state cells, 4096 sine table, then the block, then the echo line -/
def tab : UInt32 := 4096
def buf : UInt32 := 4096 + 8192
def echo : UInt32 := buf + 1470 * 8
def echoN : UInt32 := 16384

def init : BaseIO UInt32 := do
  let a ← Root.rawAlloc (echo + echoN * 4)
  for i in [0:(echo.toNat + echoN.toNat * 4) / 4] do storeF32 (a + i.toUInt32 * 4) 0
  for i in [0:2048] do storeF32 (a + tab + i.toUInt32 * 4) (2.0 * pi * i.toFloat / 2048.0).sin
  store32 (a + 4) 12345
  return a

variable (a : UInt32)
@[inline] def g (k : UInt32) : BaseIO Float := loadF32 (a + k * 4)
@[inline] def s (k : UInt32) (v : Float) : BaseIO Unit := storeF32 (a + k * 4) v
/-- sine of a phase counted in turns -/
@[inline] def wave (ph : Float) : BaseIO Float := loadF32 (a + tab + ((ph * 2048.0).toUInt32 &&& 2047) * 4)
/-- noise from -1 to 1 -/
@[inline] def noise : BaseIO Float := do
  let x := (← load32 (a + 4)) * 1664525 + 1013904223
  store32 (a + 4) x
  return (x >>> 8).toFloat * 1.1920929e-7 - 1.0
@[inline] def add (i : UInt32) (l r : Float) : BaseIO Unit := do
  let p := a + buf + i * 4
  storeF32 p ((← loadF32 p) + l)
  let q := p + 1470 * 4
  storeF32 q ((← loadF32 q) + r)
/-- advance the phase in cell k -/
@[inline] def ph (k : UInt32) (step : Float) : BaseIO Float := do
  let x := (← g a k) + step
  let x := if x ≥ 1.0 then x - 1.0 else x
  s a k x
  return x
/-- one pole low pass in cell k -/
@[inline] def lp (k : UInt32) (x c : Float) : BaseIO Float := do
  let y ← g a k
  let y := y + c * (x - y)
  s a k y
  return y

/-! Cells: 10 to 29 vehicles, 30 to 49 noise beds, 50 to 89 events, 100 to 180 music -/

/-- engine: a few harmonics of the firing rate, driven into soft clipping -/
def engine (i0 : UInt32) (freq load vol : Float) : BaseIO Unit := do
  let st := freq / rate
  for i in [0:slice.toNat] do
    let p ← ph a 10 (st * 0.5)
    let p2 := 2.0 * p
    let v ← ph a 11 st
    let n ← noise a
    let saw := 1.0 - 2.0 * v
    let x := 0.55 * (← wave a p) + 0.5 * (← wave a (p2 - p2.floor)) + (0.18 + 0.4 * load) * saw + 0.18 * (← wave a (v * 3.0 - (v * 3.0).floor)) + 0.12 * load * n
    let x := x * (0.8 + 1.6 * load)
    let x := x / (1.0 + x.abs)
    let y ← lp a 12 x (0.05 + 0.20 * load)
    let y ← lp a 13 y 0.35
    let vv ← lp a 14 vol 0.0015
    add a (i0 + i.toUInt32) (y * vv) (y * vv)

/-- beds: wind and rain, tyres, helicopter, siren, city hum -/
def beds (i0 : UInt32) (wind rain skid chop sir hum sirF : Float) : BaseIO Unit := do
  for i in [0:slice.toNat] do
    let n ← noise a
    let w ← lp a 30 n 0.035
    let w2 ← lp a 31 n 0.30
    let r := n - w2
    let vw ← lp a 32 wind 0.001; let vr ← lp a 33 rain 0.001; let vk ← lp a 34 skid 0.004; let vc ← lp a 35 chop 0.001; let vs ← lp a 36 sir 0.002; let vh ← lp a 37 hum 0.0005
    -- a screeching tyre is noise around a wandering tone
    let wob ← lp a 38 n 0.002
    let p ← ph a 39 ((880.0 + 5000.0 * wob) / rate)
    let p' ← ph a 40 ((1210.0 + 4000.0 * wob) / rate)
    let sk := (0.6 * (← wave a p) + 0.4 * (← wave a p')) * (0.55 + 0.45 * w2) + 0.35 * r
    let cp ← ph a 41 (11.5 / rate)
    let blade := (1.0 - cp) * (1.0 - cp) * (1.0 - cp)
    let ch := blade * (w * 5.0 + 0.6 * (← wave a (cp * 6.0 - (cp * 6.0).floor)))
    let sp ← ph a 42 (sirF / rate)
    let sq ← wave a sp
    let sq := sq * 2.4 / (1.0 + (sq * 2.4).abs)
    let hm ← lp a 43 w 0.02
    let common := w * 3.4 * vw + sk * vk * 0.34 + ch * vc + hm * 9.0 * vh
    let x := r * vr * 0.32
    add a (i0 + i.toUInt32) (common + x + sq * vs * 0.8) (common + w2 * vr * 0.32 + sq * vs)

/-- events with their age in cell 50 + k and volume in 65 + k -/
def event (i0 : UInt32) (k : UInt32) : BaseIO Unit := do
  let vol ← g a (65 + k)
  if vol ≤ 0.0 then return
  let len := #[0.55, 2.6, 0.7, 0.35, 0.9, 0.22, 0.09, 0.2, 0.55, 0.9, 3.5, 0.05][k.toNat]!
  let t0 ← g a (50 + k)
  for i in [0:slice.toNat] do
    let t := t0 + i.toFloat / rate
    let n ← noise a
    let x ← match k with
      | 0 => do
        let l ← lp a 80 n (0.10 + 0.8 * (-(t * 30.0)).exp)
        pure ((n * (-(t * 70.0)).exp + 2.4 * l * (-(t * 11.0)).exp) * 0.8)
      | 1 => do
        let l ← lp a 81 n (0.012 + 0.35 * (-(t * 9.0)).exp)
        let p := 46.0 * t + 1.6 * (1.0 - (-(t * 9.0)).exp)
        pure ((6.5 * l * (-(t * 1.9)).exp + 1.1 * (← wave a (p - p.floor)) * (-(t * 3.0)).exp + n * (-(t * 26.0)).exp))
      | 2 => do
        let l ← lp a 82 n 0.22
        let p := 310.0 * t; let q := 487.0 * t
        pure (1.7 * l * (-(t * 11.0)).exp + 0.22 * ((← wave a (p - p.floor)) + (← wave a (q - q.floor))) * (-(t * 9.0)).exp + 0.5 * n * (-(t * 45.0)).exp)
      | 3 => do
        let f := if t < 0.09 then 660.0 else 990.0
        let p := f * t
        pure (0.45 * (← wave a (p - p.floor)) * (-(t * 8.0)).exp)
      | 4 => do
        let j := fmin (t * 9.0).floor 4.0
        let f := 523.25 * (if j == 0.0 then 1.0 else if j == 1.0 then 1.25 else if j == 2.0 then 1.5 else if j == 3.0 then 1.875 else 2.0)
        let p := f * t; let q := 2.0 * p
        pure ((0.4 * (← wave a (p - p.floor)) + 0.12 * (← wave a (q - q.floor))) * (-(t * 3.6)).exp)
      | 5 => do
        let l ← lp a 83 n 0.12
        pure (2.6 * l * (-(t * 34.0)).exp + 0.4 * n * (-(((t - 0.07).abs) * 160.0)).exp)
      | 6 => do
        let l ← lp a 84 n 0.16
        pure (1.6 * l * (-(t * 60.0)).exp)
      | 7 => do
        let l ← lp a 85 n 0.09
        let p := 95.0 * t
        pure (3.0 * l * (-(t * 30.0)).exp + 0.7 * (← wave a (p - p.floor)) * (-(t * 24.0)).exp)
      | 8 => do
        let p := 392.0 * t; let q := 494.0 * t
        let x := (← wave a (p - p.floor)) + (← wave a (q - q.floor))
        pure (0.45 * (x * 2.0) / (1.0 + (x * 2.0).abs) * sat (t * 80.0) * sat ((0.5 - t) * 40.0))
      | 9 => do
        let f := if t < 0.22 then 311.0 else if t < 0.44 then 277.0 else 207.0
        let p := f * t
        let x := 1.0 - 2.0 * (p - p.floor)
        let l ← lp a 86 x 0.10
        pure (0.6 * l * (-(t * 2.2)).exp)
      | 10 => do
        let l ← lp a 87 n (0.006 + 0.03 * (-(t * 2.0)).exp)
        pure (11.0 * l * (-(t * 0.9)).exp * sat (t * 6.0))
      | _ => pure (0.5 * n * (-(t * 150.0)).exp)
    let x := x * vol * 0.55
    add a (i0 + i.toUInt32) x x
  let t1 := t0 + slice.toFloat / rate
  s a (50 + k) t1
  if t1 > len then s a (65 + k) 0

/-! ## Radio: three stations, each from a bar of chords, a bass pattern and a drum grid -/

structure Station where
  bpm : Float
  /-- four chords as roots in half tones above A1 (55 Hz), each with a minor or major third -/
  roots : Array Float
  thirds : Array Float
  bass : Array Nat
  kick : Array Nat
  snare : Array Nat
  hat : Array Nat
  arp : Array Nat
  bright : Float
  deriving Inhabited

def stations : Array Station := #[
  { bpm := 104, roots := #[0, 8, 3, 10], thirds := #[3, 4, 4, 4], bass := #[1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 2], kick := #[1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
    snare := #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], hat := #[1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1], arp := #[1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 4, 3, 2, 3], bright := 0.22 },
  { bpm := 78, roots := #[5, 3, 1, 0], thirds := #[4, 3, 4, 3], bass := #[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0], kick := #[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    snare := #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], hat := #[1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0], arp := #[3, 0, 0, 2, 0, 0, 4, 0, 1, 0, 0, 3, 0, 2, 0, 0], bright := 0.08 },
  { bpm := 142, roots := #[0, 0, 5, 3], thirds := #[3, 3, 3, 4], bass := #[1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2], kick := #[1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0],
    snare := #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], hat := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], arp := #[4, 0, 4, 3, 0, 4, 2, 0, 4, 0, 1, 2, 0, 3, 0, 4], bright := 0.34 }]

def hz (half : Float) : Float := 55.0 * (2.0 : Float).pow (half / 12.0)

/-- cells: 100 clock in steps, 101 last step, 102 to 105 pad phases, 106 bass phase, 107 bass freq, 108 bass level, 109 arp phase, 110 arp freq, 111 arp level, 112 to 115 pad freqs, 116 kick time, 117 snare level, 118 hat level -/
def music (i0 : UInt32) (st : Station) (vol : Float) : BaseIO Unit := do
  let clock := (← g a 100) + st.bpm / 60.0 * 4.0 * slice.toFloat / rate
  s a 100 (if clock ≥ 1024.0 then clock - 1024.0 else clock)
  let n := clock.floor
  if n != (← g a 101) then
    s a 101 n
    let k := n.toUInt32.toNat
    let q := k % 16; let bar := (k / 16) % 4; let part := (k / 64) % 4
    let root := st.roots[bar]!; let third := st.thirds[bar]!
    let chord := #[root, root + third, root + 7.0, root + 12.0]
    for i in [0:4] do s a (112 + i.toUInt32) (hz (24.0 + chord[i]! - (if i == 3 then 5.0 - third else 0.0)))
    let b := st.bass[q]!
    if b > 0 && part != 3 then s a 107 (hz (root + (if b == 2 then 12.0 else 0.0))); s a 108 1.0
    let r := st.arp[q]!
    if r > 0 && part != 0 then s a 110 (hz (36.0 + chord[r - 1]! + (if (k / 32) % 2 == 1 && q % 5 == 0 then 12.0 else 0.0))); s a 111 1.0
    if st.kick[q]! > 0 && part != 3 then s a 116 0.0
    if st.snare[q]! > 0 && part != 0 then s a 117 1.0
    if st.hat[q]! > 0 then s a 118 (if q % 4 == 2 then 1.0 else 0.55)
  let f0 ← g a 112; let f1 ← g a 113; let f2 ← g a 114; let f3 ← g a 115
  let fb ← g a 107; let fr ← g a 110
  let br := st.bright
  for i in [0:slice.toNat] do
    let kt ← g a 116
    s a 116 (kt + 1.0 / rate)
    let duck := sat (0.35 + kt * 4.0)
    let p0 ← ph a 102 (f0 / rate); let p1 ← ph a 103 (f1 * 1.003 / rate); let p2 ← ph a 104 (f2 * 0.997 / rate); let p3 ← ph a 105 (f3 / rate)
    let pad ← lp a 119 (p0 + p1 + p2 + p3 - 2.0) (br * 0.35)
    let pb ← ph a 106 (fb / rate)
    let lb := (← g a 108) * 0.99985
    s a 108 lb
    let bass ← lp a 120 ((if pb < 0.5 then 0.7 else -0.7) + 0.5 * (1.0 - 2.0 * pb)) (0.03 + 0.12 * lb * lb)
    let pr ← ph a 109 (fr / rate)
    let lr := (← g a 111) * 0.99978
    s a 111 lr
    let arp ← lp a 121 (if pr < 0.28 then 1.0 else -0.4) (br * (0.25 + lr))
    let kp := 48.0 * kt + 3.2 * (1.0 - (-(kt * 32.0)).exp)
    let kick := (← wave a (kp - kp.floor)) * (-(kt * 9.0)).exp
    let ns ← noise a
    let ls := (← g a 117) * 0.99972
    s a 117 ls
    let lh := (← g a 118) * 0.9986
    s a 118 lh
    let hi := ns - (← lp a 122 ns 0.45)
    let sn := (0.6 * hi + 0.5 * (← lp a 123 ns 0.25)) * ls * ls
    -- an echo of the lead crosses the two channels
    let e := (load32 (a + 8))
    let e ← e
    let ep := a + echo + (e &&& (echoN - 1)) * 4
    let old ← loadF32 ep
    storeF32 ep (arp * lr * 0.5 + old * 0.42)
    store32 (a + 8) (if e + 1 ≥ (rate * 60.0 / st.bpm * 0.75 * 0.66).toUInt32 % echoN then 0 else e + 1)
    let mid := pad * 0.085 * duck + bass * 0.34 * lb * duck + kick * 0.62 + sn * 0.34 + hi * lh * 0.09
    let v ← lp a 124 vol 0.0005
    add a (i0 + i.toUInt32) ((mid + arp * lr * 0.13 + old * 0.10) * v) ((mid + arp * lr * 0.10 + old * 0.20) * v)

/-- soft limit at the end -/
def limit (vol : Float) : BaseIO Unit := do
  for i in [0:2940] do
    let p := a + buf + i.toUInt32 * 4
    let x ← loadF32 p
    storeF32 p (vol * x / (1.0 + 0.55 * x.abs))

def run : G Unit := do
  let w ← get
  let a ← if w.audio == 0 then init else pure w.audio
  if w.audio == 0 then set { w with audio := a }
  -- events are noted every frame, also when no block is due
  if w.snd != 0 then
    for k in [0:12] do
      if w.snd &&& ((1 : UInt32) <<< k.toUInt32) != 0 then
        s a (50 + k.toUInt32) 0; s a (65 + k.toUInt32) (fmin 1.0 w.sndV)
  if (← GL.audioNeed) == 0 then return
  for i in [0:2940] do storeF32 (a + buf + i.toUInt32 * 4) 0
  let car := (w.carIdx w.inCar).map fun i => w.cars[i]!
  let still := w.menu ≥ 2 || !w.started
  let v := w.me.v.len
  let me := w.me.p
  let sirens := w.cars.foldl (init := 0.0) fun m c => if c.role == 3 && !c.dead && w.heat ≥ 1.0 then fmax m (sat (1.1 - c.b.p.dist me / 130.0)) else m
  let chopD := match w.chop with | some (p, _, _) => sat (1.3 - p.dist me / 160.0) | none => 0.0
  -- other cars are heard as a soft hum of traffic
  let near := w.cars.foldl (init := 0.0) fun m c => if c.role == 1 || c.role == 3 || c.role == 4 then m + sat (1.0 - c.b.p.dist me / 55.0) * (0.3 + 0.03 * c.b.v.len) else m
  let inCity := if Map.inCity me.x me.z then 1.0 else 0.4
  for k in [0:10] do
    let i0 := k.toUInt32 * slice
    match car with
    | some c =>
      if c.shape == 8 then engine a i0 (60.0 + 40.0 * c.rpm) 0.2 (if still then 0.0 else 0.12)
      else engine a i0 (#[34.0, 44.0, 32.0, 32.0, 30.0, 40.0, 34.0, 30.0][c.shape]! * (0.9 + 3.6 * c.rpm)) (sat (0.25 + 0.75 * c.d.gas.abs)) (if still || c.dead then 0.0 else 0.20 + 0.10 * c.d.gas.abs)
    | none => engine a i0 40 0 0
    let isHeli := car.elim false (·.shape == 8)
    let skid := car.elim 0.0 fun c => if c.shape == 8 || !c.ground then 0.0 else sat ((c.slip - 0.25) * 1.5) * sat (v * 0.15) * (1.0 - 0.7 * w.wet)
    let tt := w.time + k.toFloat * 0.00333
    let q := (tt * 0.55).sin
    beds a i0 (if still then 0.02 else 0.03 + sat (v / 60.0) * 0.42) (w.rain * 0.8) (if still then 0.0 else skid) (if still then 0.0 else fmax (chopD * 0.7) (if isHeli then 0.6 else 0.0))
      (if still then 0.0 else sirens * 0.16) (inCity * (0.05 + 0.06 * fmin near 2.0)) (720.0 + 330.0 * q)
    for e in [0:12] do event a i0 e.toUInt32
    let on := w.radio > 0 && (car.isSome || !w.started)
    if on || (← g a 124) > 0.001 then music a i0 stations[(fmax (w.radio.toFloat - 1.0) 0.0).toUInt32.toNat]! (if on then (if w.menu ≥ 2 then 0.25 else 0.5) else 0.0)
  limit a (w.volume * w.volume)
  GL.audio (a + buf) frames
end Audio
