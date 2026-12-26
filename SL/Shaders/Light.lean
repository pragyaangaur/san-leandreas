import SL.Shaders.Sky
/-! # Deferred lighting: shadows, ambient occlusion, reflections, lamps, haze and water -/
set_option linter.constructorNameAsVariable false
namespace Sh

def t0 : E .s2 := samp "t0"
def t1 : E .s2 := samp "t1"
def t2 : E .s2 := samp "t2"
def tDepth : E .s2 := samp "tDepth"
def tPrev : E .s2 := samp "tPrev"
def tAO : E .s2 := samp "tAO"
def tShadow : E .sh := uni .sh "tShadow"

/-- distance along the view axis from a depth buffer value -/
def linZ : Fn1 .f .f := fn1 "linZ" fun d => do
  let mm : E .v4 := fr "uMisc"
  return 2.0 * mm.x * mm.y / (mm.y + mm.x - (d * 2.0 - 1.0) * (mm.y - mm.x))

def smPos : Fn2 .v3 .f .v3 := fn2 "smPos" fun p c => do
  let q ← v <| v3w p 1
  let r ← v <| sel (c <. 0.5) ((fr "uSM0" : E .m4) * q) (sel (c <. 1.5) ((fr "uSM1" : E .m4) * q) (sel (c <. 2.5) ((fr "uSM2" : E .m4) * q) ((fr "uSM3" : E .m4) * q)))
  return r.xyz * 0.5 + 0.5

def cascade : Fn1 .f .f := fn1 "cascade" fun z =>
  return sel (z <. uSplit.x) (0 : E .f) (sel (z <. uSplit.y) 1 (sel (z <. uSplit.z) 2 3))

/-- Shadow of clouds that drift over the map. -/
def cloudShadow : Fn1 .v3 .f := fn1 "cloudShadow" fun p => do
  let q ← v <| (p + sunDir * ((1500.0 - p.y) / max sunDir.y 0.08)) * 0.00042 + vec3 (wind * 0.012) 0 (wind * 0.005)
  let n ← v <| noise3 q * 0.55 + noise3 (q * 2.3 + 4.1) * 0.27 + 0.065
  return 1.0 - 0.8 * smooth 0.0 0.14 (n - (0.62 - cover * 0.42))

/-- Soft sun shadow with twelve taps on a spiral. -/
def sunShadow : Fn4 .v3 .v3 .f .f .f := fn4 "sunShadow" fun p n z j => do
  let c ← v (cascade z)
  iff (z >. uSplit.w) do ret (1 : E .f)
  let texel ← v <| sel (c <. 0.5) (0.018 : E .f) (sel (c <. 1.5) 0.06 (sel (c <. 2.5) 0.2 0.75))
  let nl ← v <| sat (dot n sunDir)
  let q ← v (smPos (p + n * (texel * (1.2 + 2.2 * (1.0 - nl)))) c)
  let s ← v (0 : E .f)
  let rad ← v <| sel (c <. 0.5) (2.6 : E .f) (sel (c <. 1.5) 1.7 1.2) / 2048.0
  let a0 ← v <| j * 6.2832
  forN 12 fun i => do
    let r ← v <| sqrt ((toF i + 0.5) / 12.0) * rad
    let a ← v <| toF i * 2.39996 + a0
    s +≔ texSh tShadow (vec4 (q.x + cos a * r) (q.y + sin a * r) c (q.z - 0.0004))
  return s / 12.0

/-! ## Ambient occlusion at half resolution: horizon search in four directions -/
def aoFS : Sh Unit := do
  let d ← v (texL tDepth uv 0).x
  iff (d >. 0.99999) do o0 ≔ (1 : E .v4); emit "return;"
  let p ← v (worldAt uv d)
  let n ← v (octD (texL t1 uv 0).xy)
  let z ← v (linZ d)
  let j ← v (ign fragCoord.xy)
  let j2 ← v (hash21 (fragCoord.xy + frameNo * 1.7))
  let occ ← v (0 : E .f)
  let rad ← v (1.7 : E .f)
  let rs ← v <| clamp (rad * 0.9 / z) 0.004 0.16
  forN 3 fun a => do
    let an ← v <| (toF a + j) * 1.0472 * 2.0
    let dir ← v <| vec2 (cos an) (sin an * res.x / res.y) * rs
    forN 5 fun i => do
      let t ← v <| (toF i + j2 * 0.9 + 0.1) / 5.0
      let q ← v <| uv + dir * (t * t)
      let pd ← v <| worldAt q (texL tDepth q 0).x - p
      let l2 ← v <| dot pd pd
      let c ← v <| max (dot pd n - 0.02 - z * 0.0012) 0 / (sqrt l2 + 0.0001)
      occ +≔ c * smooth (rad * rad) 0 l2
  let ao ← v <| sat (1.0 - occ / 15.0 * 2.7)
  o0 ≔ vec4 ao (z / 1000.0) 0 1

/-- Depth aware blur -/
def aoBlurFS : Sh Unit := do
  let c ← v (texL t0 uv 0)
  let s ← v (0 : E .f)
  let w ← v (0 : E .f)
  forN 5 fun i => forN 5 fun k => do
    let q ← v (texL t0 (uv + vec2 (toF i - 2.0) (toF k - 2.0) * res.zw * 2.0) 0)
    let ww ← v <| exp (-(abs (q.y - c.y) * 1000.0 / (0.15 + c.y * 25.0) * 4.0))
    s +≔ q.x * ww
    w +≔ ww
  o0 ≔ vec4 (s / w) c.y 0 1

/-! ## Screen space reflections from the last frame -/
def ssr : Fn3 .v3 .v3 .f .v4 := fn3 "ssr" fun p r j => do
  let far ← v <| min (distance p camPos * 0.9 + 14.0) 160
  let hit ← v (0 : E .v4)
  let tp ← v (0 : E .f)
  forN 22 fun i => do
    let k ← v <| (toF i + j) / 22.0
    let t ← v <| far * k * k + 0.08
    let q ← v <| uVP * v3w (p + r * t) 1
    iff (q.w <. 0.1) brk
    let s ← v <| q.xyz / q.w * 0.5 + 0.5
    iff (s.x <. 0 ||. (s.x >. 1 ||. (s.y <. 0 ||. s.y >. 1))) brk
    let zs ← v (linZ (texL tDepth s.xy 0).x)
    let dz ← v <| q.w - zs
    iff (dz >. 0.0 &&. dz <. (t - tp) * 1.6 + 0.12) do
      -- one step of refinement, then read the colour of that point in the last frame
      let m ← v <| mix tp t 0.6
      let qm ← v <| uVP * v3w (p + r * m) 1
      let sm ← v <| qm.xy / qm.w * 0.5 + 0.5
      let zm ← v (linZ (texL tDepth sm 0).x)
      let u ← v <| sel (qm.w >. zm) sm s.xy
      let wp ← v (worldAt u (texL tDepth u 0).x)
      let pc ← v <| uPrevVP * v3w wp 1
      let pu ← v <| pc.xy / pc.w * 0.5 + 0.5
      let e ← v <| smooth (0 : E .f) 0.1 (min (min u.x (1.0 - u.x)) (min u.y (1.0 - u.y)))
      hit ≔ v3w (min (texL tPrev pu 0).xyz 12) (e * smooth 1 0.75 k)
      brk
    tp ≔ t
  return hit

/-- Haze: the air takes on the colour of the horizon behind it. -/
def haze : Fn3 .v3 .v3 .f .v3 := fn3 "haze" fun c d l => do
  let dens ← v <| 0.00052 + 0.00135 * rain + 0.00021 * cover
  let hy ← v <| max camPos.y 0 / 260.0
  let k ← v <| d.y * l / 260.0
  let f ← v <| dens * l * exp (-hy) * sel (abs k <. 0.001) (1 : E .f) ((1.0 - exp (-k)) / k)
  let sky ← v (dome (normalize (vec3 d.x (max d.y 0.04) d.z)) 4).xyz
  let air ← v <| mix (sky * vec3 0.68 0.78 0.94) (vec3 0.036 0.065 0.129) night
  return mix c air (1.0 - exp (-f * smooth 0 92 l))

def lightFS : Sh Unit := do
  let d ← v (texL tDepth uv 0).x
  let p ← v (worldAt uv d)
  let toP ← v <| p - camPos
  let dist ← v (length toP)
  let dir ← v <| toP / dist
  ifel (d >. 0.99999) (do o0 ≔ v3w (skyLook (normalize toP)) 1) do
    let a ← v (texL t0 uv 0)
    let b ← v (texL t1 uv 0)
    let emi ← v (texL t2 uv 0).xyz
    let alb ← v <| a.xyz * a.xyz
    let trans ← v a.w
    let n ← v (octD b.xy)
    let rough ← v b.z
    let metal ← v b.w
    let vv ← v (-dir)
    let nv ← v <| max (dot n vv) 0.001
    let ao ← v (texL tAO uv 0).x
    let z ← v (linZ d)
    let j ← v (ign fragCoord.xy)
    let f0 ← v <| mix (0.04 : E .v3) alb metal
    let diff ← v <| alb * (1.0 - metal)
    -- sun or moon
    let nl ← v (dot n sunDir)
    let sh ← v (0 : E .f)
    iff (nl >. 0 ||. trans >. 0.01) do sh ≔ sunShadow p n z j * cloudShadow p
    let hh ← v (normalize (vv + sunDir))
    let nh ← v (sat (dot n hh))
    let vh ← v (sat (dot vv hh))
    let al ← v <| max (rough * rough) 0.002
    let F ← v <| f0 + (1.0 - f0) * pow (1.0 - vh) 5
    let spec ← v <| F * (dGGX nh al * vSmith nv (sat nl) al)
    let col ← v <| (diff * 0.3183 + min spec 40) * (sunCol * (sat nl * sh))
    -- light that passes through leaves and skin
    col +≔ diff * sunCol * (trans * sh * (0.16 * sat (-nl * 0.6 + 0.4) + 0.3 * pow (sat (dot dir sunDir)) 5))
    -- light from the sky, and light bounced from the ground
    let up ← v <| normalize (n + vec3 0 0.35 0)
    let irr ← v <| (texL tDome (domeUV up) 6.5).xyz * 0.62 + (texL tDome (domeUV (vec3 0 1 0)) 8).xyz * 0.5
    -- eyes adapt to the blue of the sky, so part of it is taken out
    irr ≔ mix irr (spl (lum irr)) 0.27
    let bounce ← v <| (sunCol * max sunDir.y 0 * 0.055 * (1.0 - cover * 0.5) + ambCol * 0.2) * vec3 1 0.92 0.82
    let amb ← v <| mix bounce irr (sat (n.y * 0.5 + 0.58))
    let multi ← v <| mix (spl ao) (spl (sqrt ao)) 0.3 * mix (vec3 1 1 1) (alb * 0.5 + 0.7) (1.0 - ao)
    -- Keep contact shadows visible in the fill from the sky.
    col +≔ diff * amb * multi * (0.68 + 0.19 * ao + 0.16 * night)
    -- reflections
    let r ← v (reflect dir n)
    let es ← v (envSpec r rough p.y)
    let so ← v <| sat (pow (nv + ao) (exp2 ((-16.0) * rough - 1.0)) - 1.0 + ao)
    let k ← v (envBRDF f0 rough nv)
    iff (rough <. 0.4 &&. (dist <. 260)) do
      let rr ← v <| normalize (r + (vec3 (hash21 (fragCoord.xy + frameNo)) (hash21 (fragCoord.yx + frameNo * 1.3)) j - 0.5) * (rough * rough * 0.9))
      let s ← v (ssr (p + n * 0.03) rr j)
      es ≔ mix es s.xyz (s.w * smooth 0.4 0.28 rough)
      so ≔ mix so 1 (s.w * 0.7)
    col +≔ es * k * so
    col +≔ emi
    o0 ≔ v3w (min (haze col dir dist) 200) 1

/-! ## Lamps: each light is a box that shades the pixels inside its reach -/
def lampVS : Sh Unit := do
  let pr := attr 0 .v4 "lPos"
  let c := attr 1 .v4 "lCol"
  let dr := attr 2 .v4 "lDir"
  let i ← v vertexID
  let bit (k : Nat) : E .f := { s := s!"float((0x{["287a", "02af", "31e3"].getD k "0"} >> {i.s}) & 1)" }
  let q ← v <| vec3 (bit 0) (bit 1) (bit 2) * 2.0 - 1.0
  fOut .v4 "fPos" ≔ pr
  fOut .v4 "fCol" ≔ c
  fOut .v4 "fDir" ≔ dr
  glPosition ≔ uVP * v3w (pr.xyz + q * pr.w) 1
  glPosition.z ≔ min glPosition.z (glPosition.w * 0.99999)
def lampFS : Sh Unit := do
  let lp := fIn .v4 "fPos"
  let lc := fIn .v4 "fCol"
  let ld := fIn .v4 "fDir"
  let q ← v <| fragCoord.xy * res.zw
  let d ← v (texL tDepth q 0).x
  let p ← v (worldAt q d)
  let l ← v <| lp.xyz - p
  let r2 ← v (dot l l)
  iff (r2 >. lp.w * lp.w) discard
  let a ← v (texL t0 q 0)
  let b ← v (texL t1 q 0)
  let n ← v (octD b.xy)
  let dl ← v (sqrt r2)
  l ≔ l / dl
  let vv ← v (normalize (camPos - p))
  let h ← v (normalize (l + vv))
  let nl ← v (sat (dot n l))
  let win ← v <| 1.0 - r2 * r2 / (lp.w * lp.w * lp.w * lp.w)
  let att ← v <| win * win / (r2 + 0.6)
  -- a cone when the light has a direction
  let cone ← v <| sel (ld.w >. (-0.99)) (smooth ld.w (mix ld.w 1 0.35) (dot (-l) ld.xyz)) 1
  let alb ← v <| a.xyz * a.xyz
  let f0 ← v <| mix (0.04 : E .v3) alb b.w
  let al ← v <| max (b.z * b.z) 0.012
  let F ← v <| f0 + (1.0 - f0) * pow (1.0 - sat (dot vv h)) 5
  let spec ← v <| F * min (dGGX (sat (dot n h)) al * vSmith (max (dot n vv) 0.01) nl al) 30
  -- asphalt is so dark that the diffuse part gets a push, or lamps would only show as reflections
  o0 ≔ v3w ((alb * (1.0 - b.w) * 0.95 + spec) * lc.xyz * (nl * att * cone)) 0

/-! ## Light shafts: march through the shadow map at half resolution -/
def shaftFS : Sh Unit := do
  let d ← v (texL tDepth uv 0).x
  let p ← v (worldAt uv d)
  let toP ← v <| p - camPos
  let l ← v (min (length toP) 420)
  let dir ← v (normalize toP)
  let j ← v (ign fragCoord.xy)
  let s ← v (0 : E .f)
  forN 16 fun i => do
    let k ← v <| (toF i + j) / 16.0
    let t ← v <| l * k * k
    let q ← v <| camPos + dir * t
    let c ← v (cascade t)
    let sp ← v (smPos q c)
    let vis ← v (sel (t >. uSplit.w) (1 : E .f) (texSh tShadow (vec4 sp.x sp.y c (sp.z - 0.0005))))
    s +≔ vis * exp (-(max q.y 0 / 55.0)) * l * (2.0 * k) / 16.0
  let mu ← v (dot dir sunDir)
  let ph ← v <| 0.035 + 0.5 * pow (sat (mu * 0.5 + 0.5)) 14
  let dens ← v <| 0.00055 + 0.0016 * rain + 0.0004 * cover
  o0 ≔ v3w (sunCol * (s * dens * ph)) 1

/-! ## Sea: every pixel whose ray meets the water before the scene -/
def seaH : Fn1 .v2 .f := fn1 "seaH" fun p => do
  let t ← v time
  let h ← v (0 : E .f)
  h +≔ sin (dot p (vec2 0.12 0.05) + t * 0.9) * 0.16
  h +≔ sin (dot p (vec2 (-0.07) 0.19) + t * 1.2) * 0.11
  h +≔ (noise2 (p * 0.35 + vec2 (t * 0.55) (t * 0.2)) - 0.5) * 0.5
  h +≔ (noise2 (p * 0.9 + vec2 (-t * 0.5) (t * 0.8)) - 0.5) * 0.24
  h +≔ (noise2 (p * 2.4 + vec2 (t * 0.9) (-t * 0.7)) - 0.5) * 0.09
  h +≔ (noise2 (p * 6.1 + vec2 (-t * 1.3) (-t * 0.9)) - 0.5) * 0.035
  return h

def seaFS : Sh Unit := do
  let d ← v (texL tDepth uv 0).x
  let col ← v (texL t0 uv 0).xyz
  let p ← v (worldAt uv d)
  let toP ← v <| p - camPos
  let dist ← v (length toP)
  let dir ← v (toP / dist)
  let tw ← v <| -camPos.y / sel (abs dir.y <. 0.00001) (-0.00001) dir.y
  iff (tw >. 0 &&. (tw <. dist ||. d >. 0.99999) &&. (tw <. 9000)) do
    let w ← v <| camPos + dir * tw
    let e ← v <| 0.05 + tw * 0.0012
    let h0 ← v (seaH w.xz)
    let hx ← v (seaH (w.xz + vec2 e 0))
    let hz ← v (seaH (w.xz + vec2 0 e))
    let k ← v <| 1.0 / (1.0 + tw * 0.0035)
    let n ← v <| normalize (vec3 ((h0 - hx) / e * k) 1 ((h0 - hz) / e * k))
    -- look through the surface with a small bend
    let depth0 ← v <| sel (d >. 0.99999) (60 : E .f) (max (-p.y) 0)
    let ru ← v <| uv + n.xz * (0.04 * sat (depth0 * 0.6) / (1.0 + tw * 0.03))
    let rd ← v (texL tDepth ru 0).x
    let rp ← v (worldAt ru rd)
    let useR ← v (step rp.y 0)
    let bed ← v <| mix col (texL t0 ru 0).xyz useR
    let depth ← v <| mix depth0 (sel (rd >. 0.99999) (60 : E .f) (max (-rp.y) 0)) useR
    let path ← v <| depth / max (-dir.y) 0.12
    let absb ← v <| exp (-(vec3 0.42 0.11 0.075 * path))
    let lightIn ← v <| sunCol * max sunDir.y 0 * 0.05 + ambCol * 0.16
    let body ← v <| vec3 0.012 0.1 0.115 * lightIn * 2.4 + vec3 0.03 0.16 0.14 * lightIn * (pow (sat (dot dir sunDir)) 4 * 2.0 + max h0 0 * 1.5)
    let under ← v <| bed * absb + body * (1.0 - absb)
    let r ← v (reflect dir n)
    r.y ≔ abs r.y
    let j ← v (ign fragCoord.xy)
    let refl ← v (dome r (0.8 + 1.5 * smooth 60 900 tw)).xyz
    iff (tw <. 700) do
      let s ← v (ssr w r j)
      refl ≔ mix refl s.xyz s.w
    let F ← v <| 0.02 + 0.98 * pow (1.0 - sat (dot n (-dir))) 5
    let c ← v (mix under refl F)
    -- glitter
    let hh ← v (normalize (sunDir - dir))
    c +≔ sunCol * (min (dGGX (sat (dot n hh)) (0.02 + 0.05 * smooth 0 1500 tw)) 90 * 0.05 * F * 6.0)
    -- foam on crests and where the waves run up the beach
    let run ← v <| sin (depth * 3.2 - time * 1.1 + noise2 (w.xz * 0.11) * 6.0) * 0.5 + 0.5
    let fn ← v <| noise2 (w.xz * 1.9 + time * 0.12) * 0.6 + noise2 (w.xz * 5.3 - time * 0.2) * 0.4
    let foam ← v <| smooth 1.6 0.0 depth * smooth 0.35 0.72 (fn * 0.7 + run * 0.5) + smooth 0.27 0.42 h0 * smooth 0.45 0.7 fn * 0.55 * k
    c ≔ mix c (vec3 0.85 0.88 0.9 * (lightIn * 4.6)) (sat foam * 0.85)
    col ≔ haze c dir tw
    -- the edge blends into the sand
    col ≔ mix (texL t0 uv 0).xyz col (smooth 0 0.12 depth0)
  col +≔ (texL t1 uv 0).xyz
  o0 ≔ v3w col 1

/-! ## Particles, tracers, glow sprites and tyre smoke -/
def puffVS : Sh Unit := do
  let pr := attr 0 .v4 "qPos"
  let c := attr 1 .v4 "qCol"
  let pa := attr 2 .v4 "qPar"
  let q ← v <| vec2 (toF (sel (eq (mod' vertexID) 0) (-1 : E .f) 1)) (toF (sel (vertexID <. 2) (-1 : E .f) 1))
  let right ← v <| (⟨"vec3(uView[0].x, uView[1].x, uView[2].x)", #[frameBlock]⟩ : E .v3)
  let up ← v <| (⟨"vec3(uView[0].y, uView[1].y, uView[2].y)", #[frameBlock]⟩ : E .v3)
  let cs ← v (cos pa.x)
  let sn ← v (sin pa.x)
  let r ← v <| vec2 (q.x * cs - q.y * sn) (q.x * sn + q.y * cs)
  let w ← v <| pr.xyz + (right * r.x + up * r.y) * pr.w
  -- kind 2 is a streak along the direction stored in the colour of the second vertex pair
  vOut .v2 "uv" ≔ q
  fOut .v4 "fc" ≔ c
  fOut .v4 "fp" ≔ pa
  vOut .v3 "wp" ≔ w
  glPosition ≔ uVP * v3w w 1
where mod' (i : E .i) : E .i := { s := s!"({i.s} & 1)" }
def puffFS : Sh Unit := do
  let c := fIn .v4 "fc"
  let pa := fIn .v4 "fp"
  let w := vIn .v3 "wp"
  let r ← v (length uv)
  iff (r >. 1) discard
  let z ← v (linZ (texL tDepth (fragCoord.xy * res.zw) 0).x)
  let zz ← v (linZ fragCoord.z)
  let soft ← v (sat ((z - zz) / pa.z))
  iff (soft <. 0.001) discard
  ifel (pa.y <. 0.5) (do
    -- smoke: a lit ball broken up by noise
    let n ← v <| fbm2 (uv * 1.6 + pa.w * 37.0) * 0.8 + noise2 (uv * 5.0 + pa.w * 11.0) * 0.25
    let a ← v <| c.w * smooth 1 0.15 (r + (n - 0.45) * 0.8) * soft
    let l ← v <| ambCol * 0.3 + sunCol * (0.06 + 0.05 * uv.y)
    o0 ≔ v3w (c.xyz * l * a) a) (ifel (pa.y <. 1.5) (do
    -- glow
    let g ← v <| pow (1.0 - r) 3 + 0.35 * smooth 0.25 0 r
    o0 ≔ v3w (c.xyz * (g * c.w * soft)) 0) (do
    -- fire
    let n ← v <| fbm2 (uv * 2.2 + vec2 (pa.w * 31.0) (pa.w * 17.0 - time * 1.5))
    let f ← v <| smooth 0.95 0.1 (r + (n - 0.4) * 1.1) * c.w * soft
    o0 ≔ v3w (mix (vec3 5 0.9 0.12) (vec3 14 7 2) (f * f) * (f * 1.2)) (f * 0.35)))
  let _ := w

/-- Straight ribbons: bullet tracers, rain streaks and skid marks. -/
def ribVS : Sh Unit := do
  let p := attr 0 .v3 "aP"
  let c := attr 1 .v4 "aC"
  vOut .v4 "rc" ≔ c
  glPosition ≔ uVP * v3w p 1
def ribFS : Sh Unit := do
  let c := vIn .v4 "rc"
  let z ← v (linZ (texL tDepth (fragCoord.xy * res.zw) 0).x)
  let zz ← v (linZ fragCoord.z)
  iff (zz >. z + 0.06 + z * 0.004) discard
  o0 ≔ c
end Sh
