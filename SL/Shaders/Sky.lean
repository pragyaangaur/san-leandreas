import SL.Shaders.Common
/-! # Atmosphere and volumetric clouds, baked into the sky dome a slice at a time -/
set_option linter.constructorNameAsVariable false
namespace Sh

/-- The shadow caster switches to the moon at dusk. Scattering still needs the sun. -/
def solar : E .v3 := vec3 (fr "uJit" : E .v4).z (fr "uSunCol" : E .v4).w (fr "uJit" : E .v4).w

def raySphere : Fn3 .v3 .v3 .f .v2 := fn3 "raySphere" fun o d r => do
  let b ← v <| dot o d
  let c ← v <| dot o o - r * r
  let h ← v <| b * b - c
  let q ← v <| sqrt (max h 0)
  return sel (h <. 0) (vec2 1000000 (-1)) (vec2 (-b - q) (-b + q))

/-- Single scattering with Rayleigh, Mie and ozone terms. Distances are in kilometres. -/
def atmosphere : Fn2 .v3 .v3 .v3 := fn2 "atmosphere" fun d s => do
  let o ← v <| vec3 0 6360.3 0
  let far ← v <| (raySphere o d 6440).y
  let dt ← v <| far / 18.0
  let odR ← v (0 : E .f)
  let odM ← v (0 : E .f)
  let odO ← v (0 : E .f)
  let sR ← v (0 : E .v3)
  let sM ← v (0 : E .v3)
  let bR ← v <| vec3 0.0058 0.0135 0.0331
  let bM ← v <| (0.0045 : E .f)
  let bO ← v <| vec3 0.00065 0.00188 0.000085
  forN 18 fun i => do
    let p ← v <| o + d * ((toF i + 0.4) * dt)
    let h ← v <| max (length p - 6360.0) 0
    let dR ← v <| exp (-h / 8.0) * dt
    let dM ← v <| exp (-h / 1.2) * dt
    odR +≔ dR
    odM +≔ dM
    odO +≔ max (0 : E .f) (1.0 - abs (h - 25.0) / 15.0) * dt
    let ls ← v <| (raySphere p s 6440).y / 6.0
    let lR ← v (0 : E .f)
    let lM ← v (0 : E .f)
    let lO ← v (0 : E .f)
    forN 6 fun j => do
      let q ← v <| p + s * ((toF j + 0.5) * ls)
      let hq ← v <| max (length q - 6360.0) 0
      lR +≔ exp (-hq / 8.0) * ls
      lM +≔ exp (-hq / 1.2) * ls
      lO +≔ max (0 : E .f) (1.0 - abs (hq - 25.0) / 15.0) * ls
    -- the planet's shadow
    let sh ← v <| smooth (-0.13) 0.02 (dot (normalize p) s)
    let t ← v <| exp (-(bR * (odR + lR) + bM * 1.1 * (odM + lM) + bO * (odO + lO))) * sh
    sR +≔ t * dR
    sM +≔ t * dM
  let mu ← v <| dot d s
  let g : E .f := 0.78
  let pR ← v <| 0.0597 * (1.0 + mu * mu)
  let pM ← v <| 0.1194 * ((1.0 - g * g) * (1.0 + mu * mu)) / ((2.0 + g * g) * pow (max (1.0 + g * g - 2.0 * g * mu) 0.0001) 1.5)
  -- a small isotropic term stands in for multiple scattering
  return (sR * bR * (pR + 0.028) + sM * bM * (pM + 0.02)) * 21.0

def cloudDens : Fn2 .v3 .f .f := fn2 "cloudDens" fun p h => do
  let q ← v <| p * 0.00042 + vec3 (wind * 0.012) 0 (wind * 0.005)
  let base ← v <| noise3 q * 0.55 + noise3 (q * 2.3 + 4.1) * 0.27 + noise3 (q * 5.1 + 1.7) * 0.13
  let prof ← v <| smooth 0 0.16 h * smooth 1 0.35 h
  let d ← v <| base * prof - (0.62 - cover * 0.42)
  iff (d >. 0) do d -≔ (0.5 - 0.5 * noise3 (q * 13.0 + vec3 0 (wind * 0.02) 0)) * 0.13 + noise3 (q * 31.0) * 0.045
  return max d 0

/-- Sky with clouds. Alpha holds how much of the sun disc shows through. -/
def skyFS : Sh Unit := do
  let d ← v <| normalize (domeDir uv)
  d.y ≔ max d.y 0.003
  d ≔ normalize d
  let s ← v solar
  let col ← v <| atmosphere d s
  -- night: a faint blue base, the glow of the city and the moon's halo
  let moon ← v <| normalize (vec3 (-s.x) (max (-s.y) 0.25) (-s.z + 0.35))
  let md ← v <| max (dot d moon) 0
  let nightCol ← v <| vec3 0.0055 0.0085 0.018 * (1.0 + 1.5 * (1.0 - d.y)) + vec3 0.075 0.042 0.024 * exp ((-7.0) * d.y) + vec3 0.02 0.024 0.03 * pow md 24
  let dusk ← v <| smooth 0.41 0.02 s.y * (1.0 - night)
  let belt ← v <| exp ((-4.0) * d.y)
  -- A rose band opposite the sun, fading through violet into the zenith.
  col ≔ mix col (col * vec3 1.06 0.65 0.73 + vec3 0.35 0.051 0.095 * belt) dusk
  col *≔ mix (vec3 1 1 1) (vec3 0.55 0.91 1.18) (smooth 0.06 0.46 d.y)
  col +≔ nightCol * night
  -- clouds between 900 and 2300 metres
  let o ← v <| vec3 (uCamXZ.x) 0 (uCamXZ.y)
  let t0 ← v <| 900.0 / max d.y 0.02
  let t1 ← v <| 2300.0 / max d.y 0.02
  let trans ← v (1 : E .f)
  let acc ← v (0 : E .v3)
  let dist ← v <| min (t1 - t0) 9000
  let ds ← v <| dist / 26.0
  let j ← v <| hash21 (fragCoord.xy + frameNo)
  let mu ← v <| dot d s
  let phase ← v <| 0.22 + 0.9 * pow (max mu 0) 10 + 0.45 * pow (max mu 0) 3
  let sunL ← v <| sunCol * vec3 1 0.87 0.85 * 0.27
  let ambL ← v <| atmosphere (vec3 0.05 0.95 0.1) s * vec3 0.86 0.99 1.22 + nightCol * night * 1.6
  forN 26 fun i => do
    let t ← v <| t0 + (toF i + j) * ds
    let p ← v <| o + d * t
    let h ← v <| (p.y - 900.0) / 1400.0
    let dens ← v <| cloudDens p h
    iff (dens >. 0) do
      -- a few steps towards the sun give the self shadow
      let od ← v (0 : E .f)
      forN 4 fun k => do
        let lp ← v <| p + sel (s.y >. (-0.02)) s moon * (70.0 + 130.0 * toF k)
        od +≔ cloudDens lp ((lp.y - 900.0) / 1400.0) * (0.7 + 0.5 * toF k)
      let beer ← v <| exp ((-5.0) * od) * 0.8 + exp ((-1.1) * od) * 0.2
      let powder ← v <| 1.0 - exp ((-9.0) * dens) * 0.6
      let l ← v <| sunL * (beer * phase * powder * 2.1) + ambL * (0.35 + 0.65 * h)
      let a ← v <| 1.0 - exp (-(dens * ds * 0.021))
      acc +≔ l * (a * trans)
      trans *≔ 1.0 - a
      iff (trans <. 0.01) brk
  -- far clouds fade into the haze
  let fade ← v <| exp (-(t0 / 16000.0))
  let tr ← v <| mix 1 trans fade
  let hazy ← v <| col * tr + acc * fade
  -- rain clouds take the colour out of the whole sky
  hazy ≔ mix hazy (vec3 0.80 0.93 1.06 * (dot hazy (vec3 0.3 0.5 0.2) * 0.5)) (rain * 0.88)
  o0 ≔ v3w (max hazy 0) (tr * (1.0 - rain * 0.9))
where
  uCamXZ : E .v3 := vec3 (camPos.x) (camPos.z) 0

/-- Shows the dome behind the world, with sharp sun, moon and stars that the dome is too coarse for. -/
def skyLook : Fn1 .v3 .v3 := fn1 "skyLook" fun d => do
  let c ← v <| texL tDome (domeUV d) 0
  let mu ← v <| dot d solar
  let col ← v c.xyz
  let up ← v <| smooth (-0.01) 0.02 d.y
  col +≔ sunCol * (smooth 0.99988 0.99996 mu * 60.0 + pow (max mu 0) 900 * 0.5) * (pow (max c.w 0) 3 * up)
  iff (night >. 0.02) do
    let moon ← v <| normalize (vec3 (-solar.x) (max (-solar.y) 0.25) (-solar.z + 0.35))
    let mm ← v <| dot d moon
    let disc ← v <| smooth 0.99984 0.99990 mm
    let tex ← v <| 0.75 + 0.5 * noise2 (d.xz * 260.0)
    col +≔ vec3 0.95 0.97 1 * (disc * tex * 1.6 * night * c.w * up)
    let q ← v <| d * 210.0
    let cell ← v <| floor q
    let h ← v <| hash31 cell
    let r ← v <| length (fract q - 0.5)
    let tw ← v <| 0.6 + 0.4 * sin (time * (2.0 + 4.0 * h) + h * 80.0)
    col +≔ mix (vec3 1 0.8 0.6) (vec3 0.7 0.85 1) (fract (h * 57.0)) * (step 0.986 h * smooth 0.28 0.02 r * tw * 0.5 * night * c.w * smooth 0.02 0.3 d.y)
  return col
end Sh
