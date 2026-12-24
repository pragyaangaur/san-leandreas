import Wasm.Mem
/-!
# WebGL 2 and browser bindings

Each declaration becomes one WebAssembly import. The page in `web/host.js` answers them with a few lines each, and it holds no game logic. Objects of WebGL are small numbers, and 0 is the null object.
-/

@[extern "wasm_fmin"] opaque fmin (a b : Float) : Float
@[extern "wasm_fmax"] opaque fmax (a b : Float) : Float
@[extern "wasm_float_to_i32"] opaque f2i (a : Float) : UInt32
@[extern "wasm_i32_to_float"] opaque i2f (a : UInt32) : Float

namespace Root
@[extern "ax_raw_alloc"] opaque rawAlloc (n : UInt32) : BaseIO UInt32
/-- byte `i` of a string, without a bounds check -/
@[extern "ax_str_byte"] opaque strByte (s : @& String) (i : UInt32) : BaseIO UInt32
end Root

namespace GL
abbrev Id := UInt32

@[extern "js_log"] opaque log (s : @& String) : BaseIO Unit
@[extern "js_prog"] opaque prog (name vs fs : @& String) : BaseIO Id
@[extern "js_useProg"] opaque useProg (p : Id) : BaseIO Unit
/-- Uniform location by name in the current program. -/
@[extern "js_u1i"] opaque u1i (n : @& String) (x : UInt32) : BaseIO Unit
@[extern "js_u1f"] opaque u1f (n : @& String) (x : Float) : BaseIO Unit
@[extern "js_u2f"] opaque u2f (n : @& String) (x y : Float) : BaseIO Unit
@[extern "js_u3f"] opaque u3f (n : @& String) (x y z : Float) : BaseIO Unit
@[extern "js_u4f"] opaque u4f (n : @& String) (x y z w : Float) : BaseIO Unit
@[extern "js_um4"] opaque um4 (n : @& String) (ptr : UInt32) : BaseIO Unit
/-- Bind texture `t` to unit `u` and point the sampler `n` of the current program at it. -/
@[extern "js_bindTex"] opaque bindTex (n : @& String) (u t : UInt32) : BaseIO Unit
@[extern "js_ubo"] opaque ubo (ptr len : UInt32) : BaseIO Unit

@[extern "js_buffer"] opaque buffer : BaseIO Id
/-- target 0 is vertices and 1 is indices -/
@[extern "js_bufData"] opaque bufData (b target ptr len dyn : UInt32) : BaseIO Unit
@[extern "js_vao"] opaque vao : BaseIO Id
@[extern "js_bindVao"] opaque bindVao (v : Id) : BaseIO Unit
/-- kind: 0 float, 1 normalised i8, 2 normalised u8, 3 integer u8 -/
@[extern "js_attrib"] opaque attrib (b loc size kind stride off div : UInt32) : BaseIO Unit
@[extern "js_elemBuf"] opaque elemBuf (b : Id) : BaseIO Unit

/-- fmt: 0 rgba8, 1 rgba16f, 2 r11g11b10f, 3 rg16f, 4 r8, 5 depth32f, 6 r16f, 7 rgba32f -/
@[extern "js_texture"] opaque texture (w h layers fmt filter wrap mips : UInt32) : BaseIO Id
@[extern "js_texUpload"] opaque texUpload (t w h fmt ptr : UInt32) : BaseIO Unit
@[extern "js_genMips"] opaque genMips (t : Id) : BaseIO Unit
@[extern "js_delTex"] opaque delTex (t : Id) : BaseIO Unit
/-- framebuffer with up to four colour targets and a depth target (layer or -1) -/
@[extern "js_fbo"] opaque fbo (c0 c1 c2 c3 depth layer mip : UInt32) : BaseIO Id
@[extern "js_delFbo"] opaque delFbo (t : Id) : BaseIO Unit
@[extern "js_bindFbo"] opaque bindFbo (f w h : UInt32) : BaseIO Unit
@[extern "js_viewport"] opaque viewport (x y w h : UInt32) : BaseIO Unit
@[extern "js_scissor"] opaque scissor (x y w h : UInt32) : BaseIO Unit
@[extern "js_clear"] opaque clear (bits : UInt32) (r g b a : Float) : BaseIO Unit
/-- depth test (0 off, 1 less, 2 less without writes), culling (0 none, 1 back, 2 front), blending (0 off, 1 alpha, 2 add, 3 premultiplied) -/
@[extern "js_state"] opaque state (depth cull blend : UInt32) : BaseIO Unit
@[extern "js_polyOffset"] opaque polyOffset (a b : Float) : BaseIO Unit
@[extern "js_drawArrays"] opaque drawArrays (mode first count inst : UInt32) : BaseIO Unit
@[extern "js_drawElems"] opaque drawElems (count byteOff inst : UInt32) : BaseIO Unit

/-- Draw the glyph atlas with the browser's text engine. Metrics are written at `ptr`. -/
@[extern "js_fontAtlas"] opaque fontAtlas (ptr : UInt32) : BaseIO Id
@[extern "js_input"] opaque input (ptr : UInt32) : BaseIO Unit
@[extern "js_audio"] opaque audio (ptr frames : UInt32) : BaseIO Unit
/-- how many audio frames the page wants now -/
@[extern "js_audioNeed"] opaque audioNeed : BaseIO UInt32
@[extern "js_save"] opaque save (slot : UInt32) (x : Float) : BaseIO Unit
@[extern "js_load"] opaque load (slot : UInt32) : BaseIO Float
@[extern "js_now"] opaque now : BaseIO Float
@[extern "js_progress"] opaque progress (s : @& String) (x : Float) : BaseIO Unit
end GL
