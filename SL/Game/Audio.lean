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
-- A dotted eighth at the slowest station (78 BPM) takes 25,442 samples.
def echoN : UInt32 := 32768
/-- what the world sends into the room, one slice long, and the four delay lines of the room -/
def send : UInt32 := echo + echoN * 4
def room : UInt32 := send + 147 * 4
def roomN : UInt32 := 4096
/-- voices for short sounds: how many, and the first cell -/
def voices : Nat := 16
def voice0 : UInt32 := 210

def init : BaseIO UInt32 := do
  let a ← Root.rawAlloc (room + roomN * 16)
  for i in [0:(room.toNat + roomN.toNat * 16) / 4] do storeF32 (a + i.toUInt32 * 4) 0
  for i in [0:2048] do storeF32 (a + tab + i.toUInt32 * 4) (2.0 * pi * i.toFloat / 2048.0).sin
  store32 (a + 4) 12345
  return a

variable (a : UInt32)
@[inline] def g (k : UInt32) : BaseIO Float := loadF32 (a + k * 4)
@[inline] def s (k : UInt32) (v : Float) : BaseIO Unit := storeF32 (a + k * 4) v
/-- sine of a phase counted in turns -/
@[inline] def wave (ph : Float) : BaseIO Float := do
  let x := ph * 2048.0
  let i := x.toUInt32
  let y0 ← loadF32 (a + tab + (i &&& 2047) * 4)
  let y1 ← loadF32 (a + tab + ((i + 1) &&& 2047) * 4)
  return y0 + (x - i.toFloat) * (y1 - y0)
/-- A saw wave falls in one sample, and that sounds sharp and false. This rounds the corner over two samples. -/
@[inline] def corner (p d : Float) : Float :=
  if p < d then (let x := p / d; x + x - x * x - 1.0) else if p > 1.0 - d then (let x := (p - 1.0) / d; x * x + x + x + 1.0) else 0.0
@[inline] def saw (p d : Float) : Float := 2.0 * p - 1.0 - corner p d
/-- a pulse of width w from two saws -/
@[inline] def pulse (p d w : Float) : Float := let q := p + 1.0 - w; let q := if q ≥ 1.0 then q - 1.0 else q; saw p d - saw q d + 1.0 - 2.0 * w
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

/-! Cells: 10 to 29 vehicles, 30 to 49 noise beds, 50 to 79 street and drivetrain, 100 to 129 music, 160 to 174 master and room, 180 to 337 short sounds -/

/-- engine: a few harmonics of the firing rate with a soft edge, and air through the intake -/
def engine (i0 : UInt32) (freq load vol growl boost shift : Float) : BaseIO Unit := do
  -- revs and gas glide, because a gear change in one step sounds like a fault
  let f ← lp a 16 freq 0.045
  let load ← lp a 17 load 0.03
  let st := f / rate
  -- Clutch cut, followed by a short burst of air as the throttle closes.
  let clutch ← lp a 50 shift 0.22
  let spool ← lp a 51 boost 0.026
  let vent := fmax (spool - boost) 0.0
  let body ← lp a 52 growl 0.04
  for i in [0:slice.toNat] do
    let n ← noise a
    -- no engine turns perfectly evenly
    let un ← lp a 18 n 0.0012
    let st := st * (1.0 + 0.5 * un)
    let p ← ph a 10 (st * 0.5)
    let v ← ph a 11 st
    let p2 := 2.0 * v
    let p3 := 3.0 * p
    let x := 0.40 * (← wave a p) + 0.55 * (← wave a v) + 0.22 * (← wave a (p3 - p3.floor)) + 0.20 * (← wave a (p2 - p2.floor)) - (0.07 + 0.20 * load) * saw v st
    -- Unequal exhaust pulses for the larger engines, a brighter overtone for the coupe.
    let bank := pulse p (st * 0.5) 0.38
    let rasp := (← wave a (3.0 * v)) + 0.48 * (← wave a (5.0 * v))
    let x := x + load * (0.16 * body * bank + (0.15 - 0.095 * body) * rasp)
    let x := x * (0.7 + 0.7 * load) * (1.0 - 0.63 * clutch)
    let x := x / (1.0 + 0.6 * x.abs)
    let air ← lp a 15 n 0.09
    let y ← lp a 12 (x + 0.55 * load * air) (0.05 + 0.10 * load)
    let y ← lp a 13 y 0.22
    let vv ← lp a 14 vol 0.0012
    let turbine ← ph a 53 ((490.0 + 740.0 * spool + 1.9 * f) / rate)
    let hiss ← lp a 54 n 0.32
    let valve ← lp a 55 vent 0.005
    let whine := (← wave a turbine) * spool * 0.044
    let jet := (hiss - air) * (0.28 * spool + 0.91 * valve)
    add a (i0 + i.toUInt32) ((y + jet + whine) * vv) ((y + 0.78 * jet + whine) * vv)

/-- beds: wind and rain, tyres, helicopter, siren, city hum -/
def beds (i0 : UInt32) (wind rain skid chop sir hum sirF sirPan surf traffic pitch pan : Float) : BaseIO Unit := do
  for i in [0:slice.toNat] do
    let n ← noise a
    let w ← lp a 30 n 0.035
    let w2 ← lp a 31 n 0.30
    let vw ← lp a 32 wind 0.001; let vr ← lp a 33 rain 0.001; let vk ← lp a 34 skid 0.004; let vc ← lp a 35 chop 0.001; let vs ← lp a 36 sir 0.002; let vh ← lp a 37 hum 0.0005
    -- a screeching tyre is noise in two narrow bands that wander a little
    let wob ← lp a 38 n 0.0015
    let f1 := 0.128 + 0.5 * wob
    let l1 := (← g a 20) + f1 * (← g a 21)
    let b1 := (← g a 21) + f1 * (0.30 * w2 - l1 - 0.10 * (← g a 21))
    s a 20 l1; s a 21 b1
    let f2 := 0.215 + 0.7 * wob
    let l2 := (← g a 22) + f2 * (← g a 23)
    let b2 := (← g a 23) + f2 * (0.30 * w2 - l2 - 0.16 * (← g a 23))
    s a 22 l2; s a 23 b2
    let sk := 0.8 * b1 + 0.35 * b2 + 1.1 * w
    let cp ← ph a 41 (11.5 / rate)
    let blade := (1.0 - cp) * (1.0 - cp) * (1.0 - cp) * sat (cp * 22.0)
    let ch := blade * (w * 5.0 + 0.6 * (← wave a (cp * 6.0 - (cp * 6.0).floor)))
    let sp ← ph a 42 (sirF / rate)
    let sq ← wave a sp
    let sq ← lp a 44 (sq * 1.5 / (1.0 + 0.7 * sq.abs)) 0.16
    let hm ← lp a 43 w 0.02
    let common := w * 3.4 * vw + sk * vk * 0.30 + ch * vc + hm * 9.0 * vh
    -- Independent spray on each side and a slower, low-passed wave wash.
    let nr ← noise a
    let right ← lp a 56 nr 0.30
    let swell ← lp a 57 nr 0.035
    let wash ← lp a 58 surf 0.0006
    let leftBed := (w2 - w) * vr * 0.35 + (w * 2.3 + w2 * 0.44) * wash
    let rightBed := (right - swell) * vr * 0.35 + (swell * 2.3 + right * 0.44) * wash
    -- Pan is smoothed per sample so the closest car can change without a click.
    let side ← lp a 59 pan 0.0008
    let police ← lp a 60 sirPan 0.0008
    let mot ← lp a 61 traffic 0.0008
    let hz ← lp a 62 pitch 0.0009
    let rev ← ph a 63 (hz / rate)
    let passBy := mot * (0.45 * (← wave a rev) + 0.19 * (← wave a (2.0 * rev)) + w2 - w)
    let left := common + leftBed + passBy * (1.0 - side) + sq * vs * (1.0 - police)
    let right := common + rightBed + passBy * (1.0 + side) + sq * vs * (1.0 + police)
    add a (i0 + i.toUInt32) left right

/-- length of each short sound in seconds, and the shortest pause before it may start again -/
def lengths : Array Float := #[0.75, 3.0, 0.8, 0.7, 1.7, 0.3, 0.14, 0.3, 0.6, 1.6, 4.5, 0.06]
def pauses : Array Float := #[0.03, 0.08, 0.11, 0.06, 0.2, 0.08, 0.09, 0.05, 0.3, 0.4, 0.5, 0.04]
/-- how much of each sound goes into the room -/
def wet : Array Float := #[0.55, 0.6, 0.35, 0.0, 0.0, 0.12, 0.05, 0.12, 0.35, 0.0, 0.4, 0.0]

/-- Start a short sound on a free voice, or on the oldest one. A voice has the cells kind, age, volume, pitch and three filters. -/
def strike (k : Nat) (vol now : Float) : BaseIO Unit := do
  let kc := k.toUInt32
  -- a scrape along a wall reports a crash in every frame, and only a much louder one may cut in
  let since := now - (← g a (180 + kc))
  if since ≥ 0.0 && since < pauses[k]! && vol < 1.6 * (← g a (195 + kc)) then return
  s a (180 + kc) now; s a (195 + kc) vol
  let mut best := voice0; let mut age := -1.0
  for v in [0:voices] do
    let c := voice0 + v.toUInt32 * 8
    let busy ← g a (c + 2); let old ← g a (c + 1)
    let t := if busy ≤ 0.0 then 1e6 else old
    if t > age then best := c; age := t
  let r ← noise a
  s a best k.toFloat; s a (best + 1) 0.0; s a (best + 2) vol
  -- every hit gets a slightly different pitch
  s a (best + 3) (1.0 + 0.09 * r)
  for i in [4:8] do s a (best + i.toUInt32) 0.0

/-- a soft bell note that starts at time t0 -/
@[inline] def bell (t t0 f decay : Float) : BaseIO Float := do
  if t < t0 then return 0.0
  let u := t - t0
  let p := f * u; let q := 2.0 * p
  return ((← wave a (p - p.floor)) + 0.22 * (← wave a (q - q.floor)) * (-(u * 9.0)).exp) * sat (u * 220.0) * (-(u * decay)).exp

def event (i0 c : UInt32) : BaseIO Unit := do
  let vol ← g a (c + 2)
  if vol ≤ 0.0 then return
  let k := (← g a c).toUInt32
  let pit ← g a (c + 3)
  let len := lengths[k.toNat]!
  let wt := wet[k.toNat]!
  let t0 ← g a (c + 1)
  for i in [0:slice.toNat] do
    let t := t0 + i.toFloat / rate
    let n ← noise a
    let x ← match k with
      | 0 => do
        -- shot: a short crack, the pressure wave and a low push
        let h ← lp a (c + 4) n 0.42
        let l ← lp a (c + 5) n (0.05 + 0.30 * (-(t * 38.0)).exp)
        let p := pit * (58.0 * t + 3.4 * (1.0 - (-(t * 34.0)).exp))
        pure (0.85 * (0.95 * h * (-(t * 75.0)).exp + 2.0 * l * (-(t * 13.0)).exp + 0.75 * (← wave a (p - p.floor)) * (-(t * 19.0)).exp) * sat (t * 1600.0))
      | 1 => do
        let l ← lp a (c + 4) n (0.012 + 0.22 * (-(t * 8.0)).exp)
        let l ← lp a (c + 5) l 0.5
        let p := pit * (40.0 * t + 1.8 * (1.0 - (-(t * 9.0)).exp))
        pure ((6.0 * l * (-(t * 1.9)).exp + 1.0 * (← wave a (p - p.floor)) * (-(t * 2.8)).exp) * sat (t * 500.0))
      | 2 => do
        -- crash: a dull thud, bending metal and a little glass
        let l ← lp a (c + 4) n (0.05 + 0.12 * (-(t * 16.0)).exp)
        let h ← lp a (c + 5) n 0.35
        let p := pit * 214.0 * t; let q := pit * 347.0 * t; let r := pit * 571.0 * t
        pure ((2.6 * l * (-(t * 10.0)).exp + 0.15 * (← wave a (p - p.floor)) * (-(t * 12.0)).exp + 0.11 * (← wave a (q - q.floor)) * (-(t * 15.0)).exp + 0.07 * (← wave a (r - r.floor)) * (-(t * 19.0)).exp
          + 0.16 * h * (-(t * 9.0)).exp) * sat (t * 700.0))
      | 3 => pure (0.30 * ((← bell a t 0.0 659.26 11.0) + (← bell a t 0.075 987.77 8.0)))
      | 4 => pure (0.24 * ((← bell a t 0.0 523.25 5.0) + (← bell a t 0.11 659.26 5.0) + (← bell a t 0.22 783.99 5.0) + (← bell a t 0.33 987.77 4.5) + (← bell a t 0.44 1046.5 3.6)))
      | 5 => do
        -- car door and magazine: two dull knocks
        let l ← lp a (c + 4) n 0.10
        let u := fmax (t - 0.075) 0.0
        pure (2.3 * l * ((-(t * 42.0)).exp * sat (t * 500.0) + 0.55 * (-(u * 55.0)).exp * sat (u * 700.0)))
      | 6 => do
        let l ← lp a (c + 4) n (0.055 + 0.03 * pit)
        let heel := (← wave a (pit * t * 115.0)) * 0.27
        let toe := fmax 0.0 (t - 0.051)
        let scuff ← lp a (c + 5) n 0.26
        pure ((1.8 * l + heel) * (-(t * 48.0)).exp * sat (t * 260.0) +
          0.43 * scuff * (-(toe * 56.0)).exp * sat (toe * 320.0))
      | 7 => do
        let l ← lp a (c + 4) n 0.075
        let p := pit * (78.0 * t + 0.7 * (1.0 - (-(t * 40.0)).exp))
        pure ((2.6 * l * (-(t * 30.0)).exp + 0.7 * (← wave a (p - p.floor)) * (-(t * 22.0)).exp) * sat (t * 600.0))
      | 8 => do
        let p := 370.0 * t; let q := 466.2 * t
        let x := (← wave a (p - p.floor)) + 0.9 * (← wave a (q - q.floor))
        let x ← lp a (c + 4) (x / (1.0 + 0.5 * x.abs)) 0.16
        pure (0.42 * x * sat (t * 45.0) * sat ((0.52 - t) * 14.0))
      | 9 => pure (0.34 * ((← bell a t 0.0 311.13 5.0) + (← bell a t 0.20 277.18 5.0) + (← bell a t 0.40 207.65 3.0)))
      | 10 => do
        let l ← lp a (c + 4) n (0.006 + 0.022 * (-(t * 2.0)).exp)
        let l ← lp a (c + 5) l 0.12
        pure (11.0 * l * (-(t * 0.8)).exp * sat (t * 5.0))
      | _ => do
        let p := 1500.0 * t
        pure (0.22 * (← wave a (p - p.floor)) * (-(t * 95.0)).exp * sat (t * 900.0))
    -- the end of every sound fades to nothing
    let x := x * vol * 0.55 * sat ((len - t) * 14.0)
    add a (i0 + i.toUInt32) x x
    let q := a + send + i.toUInt32 * 4
    storeF32 q ((← loadF32 q) + x * wt)
  let t1 := t0 + slice.toFloat / rate
  s a (c + 1) t1
  if t1 > len then s a (c + 2) 0.0

/-- The room: four delay lines that feed each other, so shots and crashes ring between the houses. Cell 170 is the place in the lines. -/
def reverb (i0 : UInt32) (size : Float) : BaseIO Unit := do
  let mut w ← load32 (a + 170 * 4)
  for i in [0:slice.toNat] do
    let q := a + send + i.toUInt32 * 4
    let x ← loadF32 q
    storeF32 q 0.0
    let rd := fun (k len : UInt32) => loadF32 (a + room + (k * roomN + ((w - len) &&& (roomN - 1))) * 4)
    let d0 ← rd 0 1559; let d1 ← rd 1 2203; let d2 ← rd 2 2971; let d3 ← rd 3 3907
    let d0 ← lp a 171 d0 0.30; let d1 ← lp a 172 d1 0.28; let d2 ← lp a 173 d2 0.25; let d3 ← lp a 174 d3 0.22
    let h := 0.5 * (d0 + d1 + d2 + d3)
    let wr := fun (k : UInt32) (v : Float) => storeF32 (a + room + (k * roomN + (w &&& (roomN - 1))) * 4) (x + size * v)
    wr 0 (h - d1); wr 1 (h - d0); wr 2 (h - d3); wr 3 (h - d2)
    add a (i0 + i.toUInt32) (0.34 * (d0 + d2)) (0.34 * (d1 + d3))
    w := w + 1
  store32 (a + 170 * 4) (w &&& (roomN - 1))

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
  /-- Two bars of call and response in chord degrees. Zero sustains the tail. -/
  hook : Array Nat
  bright : Float
  deriving Inhabited

def stations : Array Station := #[
  { bpm := 104, roots := #[0, 8, 3, 10], thirds := #[3, 4, 4, 4], bass := #[1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 2], kick := #[1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
    snare := #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], hat := #[1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1], arp := #[1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 4, 3, 2, 3],
    hook := #[3,0,0,0,2,0,1,0,0,0,3,0,4,0,0,0, 0,0,2,0,0,0,3,0,1,0,0,0,0,0,0,0], bright := 0.22 },
  { bpm := 78, roots := #[5, 3, 1, 0], thirds := #[4, 3, 4, 3], bass := #[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0], kick := #[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0],
    snare := #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], hat := #[1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0], arp := #[3, 0, 0, 2, 0, 0, 4, 0, 1, 0, 0, 3, 0, 2, 0, 0],
    hook := #[0,0,2,0,0,0,0,0,0,0,3,0,2,0,0,0, 1,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0], bright := 0.08 },
  { bpm := 142, roots := #[0, 0, 5, 3], thirds := #[3, 3, 3, 4], bass := #[1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2], kick := #[1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0],
    snare := #[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], hat := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], arp := #[4, 0, 4, 3, 0, 4, 2, 0, 4, 0, 1, 2, 0, 3, 0, 4],
    hook := #[1,0,0,3,0,0,1,0,4,0,0,0,3,0,0,0, 0,0,2,0,0,0,1,0,3,0,0,2,0,0,1,0], bright := 0.34 }]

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
    -- The lead trades phrases with the arpeggiator, then rings over the breakdown.
    let degree := st.hook[k % 32]!
    if degree > 0 && (part == 2 || (part == 3 && bar < 2)) then
      s a 130 (hz (24.0 + chord[degree - 1]!))
      s a 131 1
    if st.kick[q]! > 0 && part != 3 then s a 116 0.0
    if st.snare[q]! > 0 && part != 0 then s a 117 1.0
    if st.hat[q]! > 0 then s a 118 (if q % 4 == 2 then 1.0 else 0.55)
  let f0 ← g a 112; let f1 ← g a 113; let f2 ← g a 114; let f3 ← g a 115
  let fb ← g a 107; let fr ← g a 110
  let br := st.bright
  let target ← g a 130
  let delay := (rate * 45.0 / st.bpm).toUInt32
  for i in [0:slice.toNat] do
    let kt ← g a 116
    s a 116 (kt + 1.0 / rate)
    -- the kick pushes the other instruments down, and the glide keeps this free of clicks
    let duck ← lp a 125 (sat (0.45 + kt * 3.5)) 0.006
    let p0 ← ph a 102 (f0 / rate); let p1 ← ph a 103 (f1 * 1.003 / rate); let p2 ← ph a 104 (f2 * 0.997 / rate); let p3 ← ph a 105 (f3 / rate)
    let pad ← lp a 119 (0.5 * (saw p0 (f0 / rate) + saw p1 (f1 * 1.003 / rate) + saw p2 (f2 * 0.997 / rate) + saw p3 (f3 / rate))) (br * 0.28)
    let pb ← ph a 106 (fb / rate)
    let lb := (← g a 108) * 0.99985
    s a 108 lb
    let lb ← lp a 126 lb 0.012
    let bass ← lp a 120 (0.7 * pulse pb (fb / rate) 0.5 - 0.5 * saw pb (fb / rate)) (0.025 + 0.08 * lb * lb)
    let pr ← ph a 109 (fr / rate)
    let lr := (← g a 111) * 0.99978
    s a 111 lr
    let lr ← lp a 127 lr 0.010
    let arp ← lp a 121 (0.62 * pulse pr (fr / rate) 0.28) (br * (0.18 + 0.75 * lr))
    let arp ← lp a 128 arp 0.45
    let kp := 48.0 * kt + 3.2 * (1.0 - (-(kt * 32.0)).exp)
    let kick := (← wave a (kp - kp.floor)) * (-(kt * 9.0)).exp
    let ns ← noise a
    let ls := (← g a 117) * 0.99972
    s a 117 ls
    let lh := (← g a 118) * 0.9986
    s a 118 lh
    -- white noise is sharp, so the cymbals lose their top
    let soft ← lp a 129 ns 0.60
    let hi := soft - (← lp a 122 soft 0.35)
    let sn := (0.45 * hi + 0.75 * (← lp a 123 ns 0.20)) * ls * ls
    -- A soft electric key with a short metallic attack and detuned sustain.
    -- Cells 130–136 hold the target, envelope, pitch, phases and delay filter.
    let env := (← g a 131) * 0.999914
    s a 131 env
    let level ← lp a 132 env 0.004
    let freq ← lp a 133 target 0.003
    let body ← ph a 134 (freq / rate)
    let overtone ← ph a 135 (2.006 * freq / rate)
    let bell := (← wave a body) + (← wave a overtone) * level * (0.25 + br)
    let lead := bell * level * duck
    -- Tempo-synced echo. The write head runs continuously across station changes.
    let e ← load32 (a + 8)
    let tap := (e + echoN - delay) &&& (echoN - 1)
    let old ← lp a 136 (← loadF32 (a + echo + tap * 4)) 0.28
    storeF32 (a + echo + e * 4) (arp * lr * 0.5 + lead * 0.27 + old * 0.42)
    store32 (a + 8) ((e + 1) &&& (echoN - 1))
    let mid := pad * 0.085 * duck + bass * 0.34 * lb * duck + kick * 0.55 + sn * 0.30 + hi * lh * 0.075
    let v ← lp a 124 vol 0.0005
    add a (i0 + i.toUInt32) ((mid + lead * 0.106 + arp * lr * 0.13 + old * 0.10) * v) ((mid + lead * 0.082 + arp * lr * 0.10 + old * 0.20) * v)

/-- The master: it removes the part below hearing, turns loud moments down smoothly, and rounds what is left above the limit. Cells 160 to 165. -/
def master (vol : Float) : BaseIO Unit := do
  for i in [0:frames.toNat] do
    let p := a + buf + i.toUInt32 * 4; let q := p + frames * 4
    let l ← loadF32 p; let r ← loadF32 q
    let l := l - (← lp a 160 l 0.0035); let r := r - (← lp a 161 r 0.0035)
    let k := fmax l.abs r.abs
    let e ← g a 162
    let e := e + (if k > e then 0.02 else 0.00015) * (k - e)
    s a 162 e
    let gain := (if e > 0.55 then (0.55 + 0.25 * (e - 0.55)) / e else 1.0) * (← lp a 163 vol 0.001)
    let top := fun (x : Float) =>
      let y := x.abs
      if y < 0.6 then x else (let z := (y - 0.6) / 0.35; let y := 0.6 + 0.35 * z / (1.0 + z); if x < 0.0 then 0.0 - y else y)
    storeF32 p (top (l * gain)); storeF32 q (top (r * gain))

def run : G Unit := do
  let w ← get
  let a ← if w.audio == 0 then init else pure w.audio
  if w.audio == 0 then set { w with audio := a }
  -- events are noted every frame, also when no block is due
  if w.snd != 0 then
    for k in [0:12] do
      if w.snd &&& ((1 : UInt32) <<< k.toUInt32) != 0 then
        strike a k (fmin 1.0 w.sndV[k]!) w.time
  if (← GL.audioNeed) == 0 then return
  for i in [0:2940] do storeF32 (a + buf + i.toUInt32 * 4) 0
  let car := (w.carIdx w.inCar).map fun i => w.cars[i]!
  let still := w.menu ≥ 2 || !w.started
  let v := w.me.v.len
  let me := w.me.p
  let chopD := match w.chop with | some (p, _, _) => sat (1.3 - p.dist me / 160.0) | none => 0.0
  let mut near := 0.0
  let mut sirens := 0.0
  let mut sirPan := 0.0
  let mut sirDoppler := 1.0
  let mut traffic := 0.0
  let mut pitch := 80.0
  let mut pan := 0.0
  for c in w.cars do
    if c.id != w.inCar && !c.dead && (c.role == 1 || c.role == 3 || c.role == 4) then
      let delta := c.b.p - me
      let d := delta.len
      if d < 145.0 then
        let ray := delta.norm
        let side := (ray.dot w.v.right) * 0.68
        let radial := (c.b.v - w.me.v).dot ray
        let doppler := 343.0 / (343.0 + clampF radial (-70) 70)
        let speed := c.b.v.len
        let level := sat (1.0 - d / 40.0) * sat (speed / 13.0)
        near := near + sat (1.0 - d / 55.0) * (0.3 + 0.03 * speed)
        if level > traffic then
          traffic := level
          pitch := (63.0 + 3.6 * speed) * doppler
          pan := side
        if c.role == 3 && w.heat ≥ 1.0 && sat (1.1 - d / 130.0) > sirens then
          sirens := sat (1.1 - d / 130.0)
          sirPan := side
          sirDoppler := doppler
  let beach := sat (1.0 - (me.z - 762.0).abs / 148.0) * sat ((845.0 - me.x.abs) / 85.0)
  let inCity := if Map.inCity me.x me.z then 1.0 else 0.4
  for k in [0:10] do
    let i0 := k.toUInt32 * slice
    match car with
    | some c =>
      if c.shape == 8 then engine a i0 (60.0 + 40.0 * c.rpm) 0.2 (if still then 0.0 else 0.12) 0 0 0
      else
        engine a i0 (#[34.0, 44.0, 32.0, 32.0, 30.0, 40.0, 34.0, 30.0][c.shape]! * (0.9 + 3.6 * c.rpm)) (sat (0.25 + 0.75 * c.d.gas.abs)) (if still || c.dead then 0.0 else 0.15 + 0.10 * c.d.gas.abs)
          (if c.shape == 7 || c.shape == 3 then 1.0 else if c.shape == 1 then 0.0 else 0.45)
          (if c.burn then 1 else 0) (if c.shift > 0.0 then 1 else 0)
    | none => engine a i0 40 0 0 0 0 0
    let isHeli := car.elim false (·.shape == 8)
    let skid := car.elim 0.0 fun c => if c.shape == 8 || !c.ground then 0.0 else sat ((c.slip - 0.25) * 1.5) * sat (v * 0.15) * (1.0 - 0.7 * w.wet)
    let tt := w.time + k.toFloat * 0.00333
    let q := (tt * 0.55).sin
    beds a i0 (if still then 0.02 else 0.03 + sat (v / 60.0) * 0.42) (w.rain * 0.8) (if still then 0.0 else skid) (if still then 0.0 else fmax (chopD * 0.7) (if isHeli then 0.6 else 0.0))
      (if still then 0.0 else sirens * 0.085) (inCity * (0.05 + 0.06 * fmin near 2.0)) ((690.0 + 250.0 * q) * sirDoppler)
      sirPan (beach * (0.115 + 0.052 * (tt * 1.17).sin + 0.028 * (tt * 1.74).sin))
      (if still then 0.0 else traffic * 0.095) pitch pan
    for v in [0:voices] do event a i0 (voice0 + v.toUInt32 * 8)
    reverb a i0 (if Map.inCity me.x me.z then 0.74 else 0.55)
    let on := w.radio > 0 && (car.isSome || !w.started)
    if on || (← g a 124) > 0.001 then music a i0 stations[(fmax (w.radio.toFloat - 1.0) 0.0).toUInt32.toNat]! (if on then (if w.menu ≥ 2 then 0.25 else 0.5 - 0.12 * sirens) else 0.0)
  master a (w.volume * w.volume * 1.05)
  GL.audio (a + buf) frames
end Audio
