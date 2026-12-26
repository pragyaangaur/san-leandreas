import SL.Shaders.Light
import SL.Shaders.Surface
/-! # Temporal filter, bloom, exposure, colour and user interface -/
set_option linter.constructorNameAsVariable false
namespace Sh
def tHist : E .s2 := samp "tHist"
def tBloom : E .s2 := samp "tBloom"
def tLum : E .s2 := samp "tLum"

def ycc : Fn1 .v3 .v3 := fn1 "ycc" fun c => return vec3 (dot c (vec3 0.25 0.5 0.25)) (dot c (vec3 0.5 0 (-0.5))) (dot c (vec3 (-0.25) 0.5 (-0.25)))
def unycc : Fn1 .v3 .v3 := fn1 "unycc" fun c => return vec3 (c.x + c.y - c.z) (c.x + c.z) (c.x - c.y - c.z)
/-- compress bright values so that single sparks do not flicker -/
def tmap : Fn1 .v3 .v3 := fn1 "tmap" fun c => return c / (1.0 + max c.x (max c.y c.z))
def untmap : Fn1 .v3 .v3 := fn1 "untmap" fun c => return c / max (1.0 - max c.x (max c.y c.z)) (0.002 : E .f)

/-- History filter with a Catmull-Rom read and clipping to the local colours. -/
def taaFS : Sh Unit := do
  let px ← v res.zw
  let c ← v (ycc (tmap (texL t0 uv 0).xyz))
  let m1 ← v c
  let m2 ← v (c * c)
  let best ← v (texL tDepth uv 0).x
  let off ← v (0 : E .v2)
  for (x, y) in [(-1.0, 0.0), (1.0, 0.0), (0.0, -1.0), (0.0, 1.0), (-1.0, -1.0), (1.0, 1.0), (-1.0, 1.0), (1.0, -1.0)] do
    let o := vec2 (lit .f x) (lit .f y) * px
    let s ← v (ycc (tmap (texL t0 (uv + o) 0).xyz))
    m1 +≔ s
    m2 +≔ s * s
    let d ← v (texL tDepth (uv + o) 0).x
    iff (d <. best) do best ≔ d; off ≔ o
  m1 ≔ m1 / 9.0
  let sd ← v (sqrt (max (m2 / 9.0 - m1 * m1) 0))
  -- sky and still scenery move with the camera, other things store their own motion
  let vel ← v (texL t1 (uv + off) 0).xy
  iff (best >. 0.99999) do
    let q ← v <| uPrevVP * v3w (camPos + normalize (worldAt uv 0.9999 - camPos) * 4000.0) 1
    vel ≔ uv - (q.xy / q.w * 0.5 + 0.5)
  let hu ← v (uv - vel)
  let sz ← v res.xy
  let sp ← v (hu * sz)
  let tc ← v (floor (sp - 0.5) + 0.5)
  let f ← v (sp - tc)
  let w0 ← v (f * (-0.5 + f * (1.0 - 0.5 * f)))
  let w1 ← v (1.0 + f * f * (-2.5 + 1.5 * f))
  let w2 ← v (f * (0.5 + f * (2.0 - 1.5 * f)))
  let w3 ← v (f * f * (-0.5 + 0.5 * f))
  let w12 ← v (w1 + w2)
  let p0 ← v ((tc - 1.0) * px)
  let p3 ← v ((tc + 2.0) * px)
  let p12 ← v ((tc + w2 / w12) * px)
  let hs ← v <| (texL tHist (vec2 p12.x p0.y) 0).xyz * (w12.x * w0.y) + (texL tHist (vec2 p0.x p12.y) 0).xyz * (w0.x * w12.y)
    + (texL tHist p12 0).xyz * (w12.x * w12.y) + (texL tHist (vec2 p3.x p12.y) 0).xyz * (w3.x * w12.y) + (texL tHist (vec2 p12.x p3.y) 0).xyz * (w12.x * w3.y)
  let hw ← v <| w12.x * w0.y + w0.x * w12.y + w12.x * w12.y + w3.x * w12.y + w12.x * w3.y
  let h ← v (ycc (tmap (max (hs / hw) 0)))
  let e ← v (sd * 1.15 + 0.0004)
  let dd ← v (h - m1)
  let a ← v (abs (dd / e))
  let mx ← v (max a.x (max a.y a.z))
  h ≔ m1 + dd / max mx 1
  let sp2 ← v (length (vel * sz))
  let k ← v (mix (0.07 : E .f) 0.2 (sat (sp2 / 24.0)))
  iff (hu.x <. 0 ||. (hu.x >. 1 ||. (hu.y <. 0 ||. (hu.y >. 1 ||. frameNo <. 2)))) do k ≔ (1 : E .f)
  o0 ≔ v3w (max (untmap (unycc (mix h c k))) 0) 1

def downFS : Sh Unit := do
  let q ← v (1.0 / texSize t0)
  let s (x y : Float) : E .v3 := (texL t0 (uv + vec2 (lit .f x) (lit .f y) * q) 0).xyz
  let a ← v (s (-1) (-1) + s 1 (-1) + s (-1) 1 + s 1 1)
  let b ← v (s (-2) 0 + s 2 0 + s 0 (-2) + s 0 2)
  let c ← v (s (-2) (-2) + s 2 (-2) + s (-2) 2 + s 2 2)
  o0 ≔ v3w (min (s 0 0 * 0.125 + a * 0.125 + b * 0.0625 + c * 0.03125) 60) 1
def uK : E .f := uni .f "uK"
def upFS : Sh Unit := do
  let q ← v (1.0 / texSize t0)
  let s (x y : Float) : E .v3 := (texL t0 (uv + vec2 (lit .f x) (lit .f y) * q) 0).xyz
  o0 ≔ v3w (((s 0 0) * 4.0 + (s (-1) 0 + s 1 0 + s 0 (-1) + s 0 1) * 2.0 + s (-1) (-1) + s 1 (-1) + s (-1) 1 + s 1 1) / 16.0 * uK) 1

/-- Average brightness, which follows the scene slowly like an eye. -/
def lumFS : Sh Unit := do
  let s ← v (0 : E .f)
  let w ← v (0 : E .f)
  forN 8 fun i => forN 8 fun k => do
    let q ← v <| vec2 (toF i + 0.5) (toF k + 0.5) / 8.0
    let ww ← v <| 1.0 - 0.7 * length (q - vec2 0.5 0.42)
    s +≔ log2 (max (lum (texL t0 q 2).xyz) 0.0005) * ww
    w +≔ ww
  let old ← v (texL tLum (vec2 0.5 0.5) 0).x
  let now ← v (s / w)
  o0 ≔ v3w (spl (sel (frameNo <. 3) now (mix old now uK))) 1

/-- Filmic curve with soft shoulders per channel and gentle desaturation of highlights. -/
def film : Fn1 .v3 .v3 := fn1 "film" fun x => do
  let l ← v (lum x)
  let c ← v (mix x (spl l) (smooth 1.2 9.0 l * 0.45))
  return sat (1.0 - exp (c * (-1.65)))

def finalFS : Sh Unit := do
  let grade := uni .v4 "uGrade"
  let vel ← v (texL t1 uv 0).xy
  let d ← v (texL tDepth uv 0).x
  let sz ← v (texSize t0)
  -- motion blur along the velocity of the pixel
  let vl ← v (vel * 0.32)
  let ln ← v (length (vl * sz))
  vl *≔ min (1 : E .f) (16.0 / max ln 0.001)
  let c ← v (texL t0 uv 0).xyz
  iff (ln >. 2.0 &&. d >. 0.0) do
    let j ← v (ign fragCoord.xy)
    let s ← v c
    let w ← v (1 : E .f)
    forN 7 fun i => do
      let q ← v (uv + vl * ((toF i + j) / 7.0 - 0.5))
      s +≔ min (texL t0 q 0).xyz 40
      w +≔ (1 : E .f)
    c ≔ s / w
  -- sharpen what the temporal filter softened
  let e ← v (0.75 / sz)
  let bl ← v <| ((texL t0 (uv + vec2 e.x 0) 0).xyz + (texL t0 (uv - vec2 e.x 0) 0).xyz + (texL t0 (uv + vec2 0 e.y) 0).xyz + (texL t0 (uv - vec2 0 e.y) 0).xyz) * 0.25
  c ≔ max (c + clamp (c - bl) (-0.25 * (c + 0.02)) (0.25 * (c + 0.02)) * (1.1 * smooth 6 1 ln)) 0
  -- Only dialogue shots pay for a depth-aware lens. Reject nearer taps so a face
  -- stays crisp against defocused signs. The aperture is measured in screen heights.
  let focus := uni .f "uFocus"
  iff (focus >. 0.1) do
    let z ← v (linZ d)
    let coc ← v (sat ((1.0 - focus / z - 0.14) * 1.35))
    iff (coc >. 0.025) do
      let sum ← v c
      let weight ← v (1 : E .f)
      let phi ← v (ign fragCoord.xy * 6.283)
      forN 16 fun i => do
        let a ← v (phi + toF i * 2.39996)
        let r ← v (sqrt ((toF i + 0.5) / 16.0) * coc * 0.013)
        let at' ← v (uv + vec2 (cos a * sz.y / sz.x) (sin a) * r)
        let w ← v (smooth 1.13 1.49 (linZ (texL tDepth at' 0).x / focus))
        sum +≔ min (texL t0 at' 0).xyz 15 * w
        weight +≔ w
      c ≔ sum / weight
  c ≔ mix c (texL tBloom uv 0).xyz (0.035 + 0.065 * night + 0.03 * rain)
  let l ← v (exp2 (texL tLum (vec2 0.5 0.5) 0).x)
  -- partial adaptation keeps the night dark
  let ex ← v <| 0.275 / pow (max l 0.004) 0.74 * mix (1 : E .f) 0.51 night
  c *≔ ex * grade.y
  let q ← v (uv - 0.5)
  c *≔ 1.0 - dot q q * 0.55
  c ≔ film c
  -- warm highlights and cool shadows
  let ll ← v (lum c)
  c ≔ c * mix (vec3 0.83 0.99 1.17) (vec3 1.065 1.0 0.928) (smooth 0.05 0.7 ll)
  c ≔ mix (spl ll) c (1.19 * grade.x)
  c ≔ pow (sat c) (0.4545 : E .v3)
  -- a soft S curve in display space adds contrast without cutting off the shadows
  c ≔ mix c (c * c * (3.0 - 2.0 * c)) 0.62
  c +≔ (hash21 (fragCoord.xy + frameNo * 3.1) - 0.5) * 0.007
  -- red pulse when hurt
  c ≔ mix c (vec3 0.5 0.02 0.02) (sat (dot q q * 1.7) * grade.z * 0.8)
  c *≔ 1.0 - grade.w
  o0 ≔ v3w c 1

/-! ## Interface: rounded boxes, rings, glyphs and the map, all from one quad shader -/
def uiVS : Sh Unit := do
  let p := attr 0 .v4 "aR"
  let t := attr 1 .v4 "aT"
  let c := attr 2 .v4 "aC"
  let k := attr 3 .v4 "aK"
  let q ← v <| vec2 (toF (⟨"(gl_VertexID & 1)", #[]⟩ : E .i)) (toF (⟨"(gl_VertexID >> 1)", #[]⟩ : E .i))
  let sz := uni .v2 "uScr"
  let cs ← v (cos k.w)
  let sn ← v (sin k.w)
  let l ← v <| (q - 0.5) * p.zw
  let w ← v <| p.xy + p.zw * 0.5 + vec2 (l.x * cs - l.y * sn) (l.x * sn + l.y * cs)
  vOut .v2 "uv" ≔ mixv t.xy t.zw q
  vOut .v2 "lp" ≔ l
  fOut .v2 "hs" ≔ p.zw * 0.5
  fOut .v4 "fc" ≔ c
  fOut .v4 "fk" ≔ k
  glPosition ≔ v3w (v2z ((w / sz * 2.0 - 1.0) * vec2 1 (-1)) 0) 1
def uiFS : Sh Unit := do
  let c := fIn .v4 "fc"
  let k := fIn .v4 "fk"
  let l := vIn .v2 "lp"
  let hs := fIn .v2 "hs"
  let a ← v (1 : E .f)
  let col ← v c.xyz
  let ty ← v (floor (k.x + 0.5))
  (ifel (ty ==. 0) (do
    let q ← v (abs l - hs + k.y)
    let d ← v <| length (max q 0) + min (max q.x q.y) 0 - k.y
    a ≔ sel (k.z >. 0) (smooth 0.75 (-0.75) (abs (d + k.z) - k.z)) (smooth 0.75 (-0.75) d)) do
  ifel (ty ==. 1) (do
    let s ← v (tex tFont uv).x
    let w ← v (max (fwidth uv.x * 600.0) 0.05)
    a ≔ smooth (0.45 - sat w * 0.45) (0.55 + sat w * 0.45) s) do
  ifel (ty ==. 2) (do
    -- ring gauge: k.y is the fraction and k.z the width
    let r ← v (length l)
    let an ← v <| fract (atan2 l.x (-l.y) / 6.28318 + 1.0)
    a ≔ smooth 0.75 (-0.75) (abs (r - hs.x + k.z) - k.z) * step an k.y) do
  ifel (ty ==. 5) (do
    -- Left edge of the title screen fades under the lettering.
    a ≔ 1.0 - smooth 0 1 uv.x) do
  ifel (ty ==. 4) (do
    -- arrow head that points up
    let q ← v (l / hs)
    let d ← v <| max (abs q.x * 1.75 - (q.y + 1.0) * 0.9) (q.y - 0.95 + (1.0 - abs q.x) * 0.55)
    a ≔ smooth 0.10 (-0.04) d) do
    -- city map in a round or square frame; uv is in world map coordinates
    let m ← v (tex (samp "tMap") uv).xyz
    let r ← v (length l)
    a ≔ sel (k.y >. 0.5) (smooth 0.75 (-0.75) (r - hs.x)) 1
    col ≔ m * c.xyz
    -- Keep the atlas in daylight colours on the full map. On the radar,
    -- separate the lit streets from muted block footprints and green space.
    iff (k.y >. 0.5) do
      let land ← v (mix (vec3 0.055 0.076 0.12) (vec3 0.22 0.28 0.37) (smooth 0.36 0.78 m.x))
      let park ← v (smooth 0.065 0.16 (m.y - m.z))
      let sea ← v (smooth 0.07 0.21 (m.z - m.x))
      land ≔ mix land (vec3 0.075 0.29 0.24) park
      land ≔ mix land (vec3 0.06 0.21 0.37) sea
      let streets ← v (smooth 0.79 0.945 (min m.x m.y))
      col ≔ mix land (vec3 0.75 0.82 0.88) streets)
  o0 ≔ v3w col (a * c.w)

end Sh
