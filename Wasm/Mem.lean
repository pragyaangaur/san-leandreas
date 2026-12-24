/-!
# Raw linear memory

These are the only primitives the runtime and the renderer need. The backend in `Wasm.Emit` turns each one into a single WebAssembly instruction. They have no native implementation, so code that uses them runs only in WebAssembly.
-/
namespace Mem

@[extern "wasm_load8"] opaque load8 (p : UInt32) : BaseIO UInt32
@[extern "wasm_load16"] opaque load16 (p : UInt32) : BaseIO UInt32
@[extern "wasm_load32"] opaque load32 (p : UInt32) : BaseIO UInt32
@[extern "wasm_loadf32"] opaque loadF32 (p : UInt32) : BaseIO Float
@[extern "wasm_loadf64"] opaque loadF64 (p : UInt32) : BaseIO Float
@[extern "wasm_store8"] opaque store8 (p v : UInt32) : BaseIO Unit
@[extern "wasm_store16"] opaque store16 (p v : UInt32) : BaseIO Unit
@[extern "wasm_store32"] opaque store32 (p v : UInt32) : BaseIO Unit
@[extern "wasm_storef32"] opaque storeF32 (p : UInt32) (v : Float) : BaseIO Unit
@[extern "wasm_storef64"] opaque storeF64 (p : UInt32) (v : Float) : BaseIO Unit
@[extern "wasm_copy"] opaque copy (dst src n : UInt32) : BaseIO Unit
@[extern "wasm_fill"] opaque fill (dst v n : UInt32) : BaseIO Unit
@[extern "wasm_memsize"] opaque size : BaseIO UInt32
@[extern "wasm_memgrow"] opaque grow (pages : UInt32) : BaseIO UInt32
@[extern "wasm_trap"] opaque trap : BaseIO Unit
/-- Stack pointer of the small side stack that holds closure arguments. -/
@[extern "wasm_getsp"] opaque getSP : BaseIO UInt32
@[extern "wasm_setsp"] opaque setSP (p : UInt32) : BaseIO Unit
/-- Call entry `f` of the function table with a pointer to its arguments. -/
@[extern "wasm_calltramp"] opaque callTramp (f args : UInt32) : BaseIO UInt32
@[extern "wasm_heapbase"] opaque heapBase : BaseIO UInt32

/-- Machine division, which traps when the divisor is zero. -/
@[extern "wasm_divu"] opaque divu (a b : UInt32) : UInt32
@[extern "wasm_remu"] opaque remu (a b : UInt32) : UInt32

end Mem
