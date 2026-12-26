// The browser side of San Leandreas. WebAssembly cannot reach WebGL, the keyboard or the speakers by itself, so this file
// passes calls through. It holds no game code: the game, its shaders and its sound all come from Lean.
const canvas = document.getElementById('view');
const gl = canvas.getContext('webgl2', { antialias: false, alpha: false, depth: false, stencil: false, powerPreference: 'high-performance', preserveDrawingBuffer: false });
const boot = document.getElementById('boot'), bar = document.getElementById('bar'), msg = document.getElementById('msg');
const fail = t => { msg.textContent = t; msg.classList.add('bad'); console.error(t); };
canvas.addEventListener('webglcontextlost', () => { window.pause && window.pause(true); boot.classList.remove('done'); fail('The graphics card dropped the game. Reload the page to go on.'); });
if (!gl) fail('This browser does not offer WebGL 2, which the game needs.');
gl.getExtension('EXT_color_buffer_float'); gl.getExtension('OES_texture_float_linear');
// Flat values come from the last corner of a triangle in WebGL and from the first one in Metal. Without this extension the driver
// keeps a rewritten copy of the index buffer for every draw call, which cost gigabytes. With it, indices are rotated once at upload.
const pv = gl.getExtension('WEBGL_provoking_vertex'); if (pv) pv.provokingVertexWEBGL(pv.FIRST_VERTEX_CONVENTION_WEBGL);
const aniso = gl.getExtension('EXT_texture_filter_anisotropic');

let mem, ex, U8;
const H = [null]; const put = o => (H.push(o), H.length - 1);
const heap = () => (U8 && U8.buffer === mem.buffer) ? U8 : (U8 = new Uint8Array(mem.buffer));
const dec = new TextDecoder(); const cache = new Map();
const text = p => { const b = heap(); const n = (b[p + 8] | b[p + 9] << 8 | b[p + 10] << 16 | b[p + 11] << 24) - 1; return dec.decode(b.subarray(p + 20, p + 20 + n)); };
// Names of uniforms are literals at fixed addresses, so the address itself is a good cache key.
const name = p => { let s = cache.get(p); if (s === undefined) { s = text(p); cache.set(p, s); } return s; };
let cur = null, curTex = [];
const loc = n => { const s = name(n); let l = cur.locs.get(s); if (l === undefined) { l = gl.getUniformLocation(cur.p, s); cur.locs.set(s, l); } return l; };

const F = [
  [gl.RGBA8, gl.RGBA, gl.UNSIGNED_BYTE], [gl.RGBA16F, gl.RGBA, gl.HALF_FLOAT], [gl.R11F_G11F_B10F, gl.RGB, gl.HALF_FLOAT],
  [gl.RG16F, gl.RG, gl.HALF_FLOAT], [gl.R8, gl.RED, gl.UNSIGNED_BYTE], [gl.DEPTH_COMPONENT32F, gl.DEPTH_COMPONENT, gl.FLOAT],
  [gl.R16F, gl.RED, gl.HALF_FLOAT], [gl.RGBA32F, gl.RGBA, gl.FLOAT]];
const progs = [];
// Every byte handed to the graphics card, so that a leak shows up as a number.
const vram = window.vram = { buf: 0, tex: 0, up: 0 }; const BPP = [4, 8, 4, 4, 1, 4, 2, 16];

// ---- input ----
const keys = new Uint8Array(256); const pressed = new Uint8Array(256);
let mdx = 0, mdy = 0, wheel = 0, btn = 0, clicked = 0, mx = 0, my = 0;
const code = e => { const c = e.code;
  if (c.startsWith('Key')) return c.charCodeAt(3); if (c.startsWith('Digit')) return c.charCodeAt(5);
  return { Space: 32, ShiftLeft: 16, ShiftRight: 16, ControlLeft: 17, ControlRight: 17, AltLeft: 18, Tab: 9, Escape: 27, Enter: 13, ArrowLeft: 37, ArrowUp: 38, ArrowRight: 39, ArrowDown: 40, Backquote: 192, Minus: 189, Equal: 187, BracketLeft: 219, BracketRight: 221, Comma: 188, Period: 190, Backspace: 8, F1: 112, F2: 113 }[c] || 0; };
addEventListener('keydown', e => { const k = code(e); if (k) { if (!keys[k]) pressed[k] = 1; keys[k] = 1; if (!e.metaKey) e.preventDefault(); } wake(); });
addEventListener('keyup', e => { const k = code(e); if (k) keys[k] = 0; });
addEventListener('blur', () => { keys.fill(0); btn = 0; });
canvas.addEventListener('mousedown', e => { btn |= 1 << e.button; clicked |= 1 << e.button; if (document.pointerLockElement !== canvas) { try { const p = canvas.requestPointerLock(); if (p && p.catch) p.catch(() => {}); } catch (_) {} } wake(); });
addEventListener('mouseup', e => { btn &= ~(1 << e.button); });
addEventListener('mousemove', e => { mx = e.clientX; my = e.clientY; if (document.pointerLockElement === canvas) { mdx += e.movementX; mdy += e.movementY; } });
addEventListener('wheel', e => { wheel += Math.sign(e.deltaY); }, { passive: true });
addEventListener('contextmenu', e => e.preventDefault());

// ---- sound: Lean writes stereo samples and the page queues them ----
let ac = null, nextT = 0;
// Test pages opened with ?hold never make a sound. They can read the samples through window.tapAudio.
function wake() { if (location.search.includes('hold')) return; if (!ac) { ac = new (window.AudioContext || window.webkitAudioContext)({ sampleRate: 44100 }); } if (ac.state === 'suspended') ac.resume(); }

const cached = { depth: -1, cull: -1, blend: -1 };
const js = {
  log: p => console.log('[lean]', text(p)),
  sin: Math.sin, cos: Math.cos, tan: Math.tan, asin: Math.asin, acos: Math.acos, atan: Math.atan, atan2: Math.atan2, exp: Math.exp, log_: Math.log, pow: Math.pow, round: Math.round, exp2: x => 2 ** x, log2: Math.log2, tanh: Math.tanh,
  now: () => performance.now() / 1000,
  progress: (p, x) => { msg.textContent = text(p); bar.style.width = (100 * x) + '%'; },
  prog(n, vs, fs) {
    const p = gl.createProgram(), nm = text(n);
    const mk = (t, s) => { const o = gl.createShader(t); gl.shaderSource(o, s); gl.compileShader(o); gl.attachShader(p, o); return o; };
    const src = [text(vs), text(fs)]; const a = mk(gl.VERTEX_SHADER, src[0]), b = mk(gl.FRAGMENT_SHADER, src[1]); gl.linkProgram(p);
    const r = { p, locs: new Map(), nm, a, b, src, ok: false }; progs.push(r); return put(r); },
  useProg(i) { cur = H[i];
    if (!cur.ok) { cur.ok = true;
      if (!gl.getProgramParameter(cur.p, gl.LINK_STATUS)) { fail('shader ' + cur.nm + ': ' + (gl.getShaderInfoLog(cur.a) || '') + (gl.getShaderInfoLog(cur.b) || '') + (gl.getProgramInfoLog(cur.p) || '')); window.badShader = cur; }
      const bi = gl.getUniformBlockIndex(cur.p, 'Frame'); if (bi !== gl.INVALID_INDEX) gl.uniformBlockBinding(cur.p, bi, 0); }
    gl.useProgram(cur.p); },
  u1i: (n, x) => gl.uniform1i(loc(n), x), u1f: (n, x) => gl.uniform1f(loc(n), x), u2f: (n, x, y) => gl.uniform2f(loc(n), x, y),
  u3f: (n, x, y, z) => gl.uniform3f(loc(n), x, y, z), u4f: (n, x, y, z, w) => gl.uniform4f(loc(n), x, y, z, w),
  um4: (n, p) => gl.uniformMatrix4fv(loc(n), false, new Float32Array(mem.buffer, p, 16)),
  bindTex(n, u, t) { const o = H[t]; gl.activeTexture(gl.TEXTURE0 + u); gl.bindTexture(o.target, o.t); gl.uniform1i(loc(n), u); },
  ubo(p, n) { if (!js.ub) { js.ub = gl.createBuffer(); gl.bindBuffer(gl.UNIFORM_BUFFER, js.ub); gl.bufferData(gl.UNIFORM_BUFFER, n, gl.DYNAMIC_DRAW); } gl.bindBufferBase(gl.UNIFORM_BUFFER, 0, js.ub); gl.bufferSubData(gl.UNIFORM_BUFFER, 0, heap(), p, n); },
  buffer: () => put(gl.createBuffer()),
  bufData(b, t, p, n, d) { if (t) gl.bindVertexArray(null); const T = t ? gl.ELEMENT_ARRAY_BUFFER : gl.ARRAY_BUFFER, B = H[b]; gl.bindBuffer(T, B); vram.up += n;
    // A buffer that changes every frame keeps its storage. Asking for new storage each time made the driver hold gigabytes.
    if (d && B.cap >= n) { gl.bufferSubData(T, 0, heap(), p, n); return; }
    if (d) { const cap = Math.ceil(n * 1.5 / 4096) * 4096; vram.buf += cap - (B.cap || 0); B.cap = cap; gl.bufferData(T, cap, gl.DYNAMIC_DRAW); gl.bufferSubData(T, 0, heap(), p, n); }
    else { vram.buf += n;
      if (t && pv) { const s = new Uint32Array(mem.buffer, p, n / 4), r = new Uint32Array(n / 4); for (let i = 0; i < r.length; i += 3) { r[i] = s[i + 2]; r[i + 1] = s[i]; r[i + 2] = s[i + 1]; } gl.bufferData(T, r, gl.STATIC_DRAW); }
      else gl.bufferData(T, heap(), gl.STATIC_DRAW, p, n); } },
  vao: () => put(gl.createVertexArray()), bindVao: v => gl.bindVertexArray(H[v]),
  attrib(b, l, s, k, st, off, div) { gl.bindBuffer(gl.ARRAY_BUFFER, H[b]); gl.enableVertexAttribArray(l);
    if (k === 3) gl.vertexAttribIPointer(l, s, gl.UNSIGNED_BYTE, st, off); else gl.vertexAttribPointer(l, s, [gl.FLOAT, gl.BYTE, gl.UNSIGNED_BYTE][k], k > 0, st, off);
    gl.vertexAttribDivisor(l, div); },
  elemBuf: b => gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, H[b]),
  texture(w, h, layers, f, filter, wrap, mips) {
    const T = layers ? gl.TEXTURE_2D_ARRAY : gl.TEXTURE_2D, t = gl.createTexture(), [i] = F[f]; gl.activeTexture(gl.TEXTURE15); gl.bindTexture(T, t);
    if (layers) gl.texStorage3D(T, 1, i, w, h, layers); else gl.texStorage2D(T, mips ? Math.floor(Math.log2(Math.max(w, h))) + 1 : 1, i, w, h);
    gl.texParameteri(T, gl.TEXTURE_MAG_FILTER, filter ? gl.LINEAR : gl.NEAREST); gl.texParameteri(T, gl.TEXTURE_MIN_FILTER, mips ? gl.LINEAR_MIPMAP_LINEAR : filter ? gl.LINEAR : gl.NEAREST);
    const W = wrap ? gl.REPEAT : gl.CLAMP_TO_EDGE; gl.texParameteri(T, gl.TEXTURE_WRAP_S, W); gl.texParameteri(T, gl.TEXTURE_WRAP_T, W);
    if (layers) { gl.texParameteri(T, gl.TEXTURE_COMPARE_MODE, gl.COMPARE_REF_TO_TEXTURE); gl.texParameteri(T, gl.TEXTURE_COMPARE_FUNC, gl.LEQUAL); }
    const bytes = w * h * (layers || 1) * BPP[f] * (mips ? 4 / 3 : 1); vram.tex += bytes;
    return put({ target: T, t, w, h, f, bytes }); },
  texUpload(t, w, h, f, p) { const o = H[t]; gl.activeTexture(gl.TEXTURE15); gl.bindTexture(o.target, o.t); gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
    const n = w * h * (f === 7 ? 4 : f === 4 ? 1 : 4); gl.texSubImage2D(o.target, 0, 0, 0, w, h, F[f][1], F[f][2], f === 7 ? new Float32Array(mem.buffer, p, n) : new Uint8Array(mem.buffer, p, n)); },
  genMips(t) { const o = H[t]; gl.activeTexture(gl.TEXTURE15); gl.bindTexture(o.target, o.t); gl.generateMipmap(o.target); },
  delTex(t) { if (H[t]) { gl.deleteTexture(H[t].t); vram.tex -= H[t].bytes; } H[t] = null; }, delFbo(t) { if (H[t]) gl.deleteFramebuffer(H[t]); H[t] = null; },
  fbo(a, b, c, d, depth, layer, mip) { const f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f); const bufs = [];
    [a, b, c, d].forEach((t, i) => { if (t) { gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0 + i, gl.TEXTURE_2D, H[t].t, mip); bufs.push(gl.COLOR_ATTACHMENT0 + i); } });
    if (depth) { if (layer !== -1) gl.framebufferTextureLayer(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, H[depth].t, 0, layer); else gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.DEPTH_ATTACHMENT, gl.TEXTURE_2D, H[depth].t, 0); }
    if (bufs.length) gl.drawBuffers(bufs); else { gl.drawBuffers([gl.NONE]); gl.readBuffer(gl.NONE); }
    const s = gl.checkFramebufferStatus(gl.FRAMEBUFFER); if (s !== gl.FRAMEBUFFER_COMPLETE) fail('framebuffer is incomplete: 0x' + s.toString(16));
    return put(f); },
  bindFbo(f, w, h) { gl.bindFramebuffer(gl.FRAMEBUFFER, H[f]); gl.viewport(0, 0, w, h); },
  viewport: (x, y, w, h) => gl.viewport(x, y, w, h),
  scissor(x, y, w, h) { if (w) { gl.enable(gl.SCISSOR_TEST); gl.scissor(x, y, w, h); } else gl.disable(gl.SCISSOR_TEST); },
  clear(bits, r, g, b, a) { gl.depthMask(true); cached.depth = -1; gl.clearColor(r, g, b, a); gl.clear((bits & 1 ? gl.COLOR_BUFFER_BIT : 0) | (bits & 2 ? gl.DEPTH_BUFFER_BIT : 0)); },
  state(d, c, b) {
    if (d !== cached.depth) { cached.depth = d; if (d) { gl.enable(gl.DEPTH_TEST); gl.depthFunc(gl.LEQUAL); gl.depthMask(d === 1); } else gl.disable(gl.DEPTH_TEST); }
    if (c !== cached.cull) { cached.cull = c; if (c) { gl.enable(gl.CULL_FACE); gl.cullFace(c === 1 ? gl.BACK : gl.FRONT); } else gl.disable(gl.CULL_FACE); }
    if (b !== cached.blend) { cached.blend = b; if (b) { gl.enable(gl.BLEND); if (b === 1) gl.blendFuncSeparate(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA, gl.ONE, gl.ONE_MINUS_SRC_ALPHA); else if (b === 2) gl.blendFunc(gl.ONE, gl.ONE); else gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA); } else gl.disable(gl.BLEND); } },
  polyOffset(a, b) { if (a || b) { gl.enable(gl.POLYGON_OFFSET_FILL); gl.polygonOffset(a, b); } else gl.disable(gl.POLYGON_OFFSET_FILL); },
  drawArrays(m, f, n, i) { const M = m === 0 ? gl.TRIANGLES : m === 1 ? gl.TRIANGLE_STRIP : m === 2 ? gl.POINTS : gl.LINES; if (i) gl.drawArraysInstanced(M, f, n, i); else gl.drawArrays(M, f, n); },
  drawElems(n, off, i) { if (i) gl.drawElementsInstanced(gl.TRIANGLES, n, gl.UNSIGNED_INT, off, i); else gl.drawElements(gl.TRIANGLES, n, gl.UNSIGNED_INT, off); },
  // Printable ASCII in two faces, 16 by 12 cells of 64 pixels. The advance widths go back to Lean.
  fontAtlas(ptr) {
    const c = document.createElement('canvas'); c.width = 1024; c.height = 768; const g = c.getContext('2d', { willReadFrequently: true }); g.fillStyle = '#fff'; g.textBaseline = 'alphabetic';
    const out = new Float32Array(mem.buffer, ptr, 192);
    for (let face = 0; face < 2; face++) { g.font = face ? '900 44px "Avenir Next Condensed", "Arial Narrow", Impact, sans-serif' : '600 42px "Avenir Next", "Segoe UI", Helvetica, Arial, sans-serif';
      for (let i = 0; i < 96; i++) { const ch = String.fromCharCode(32 + i), k = i + face * 96; g.fillText(ch, (k % 16) * 64 + 8, (k >> 4) * 64 + 46); out[k] = g.measureText(ch).width / 64; } }
    const d = g.getImageData(0, 0, 1024, 768).data, a = new Uint8Array(1024 * 768); for (let i = 0; i < a.length; i++) a[i] = d[i * 4 + 3];
    const id = js.texture(1024, 768, 0, 4, 1, 0, 1); gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1); gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, 1024, 768, gl.RED, gl.UNSIGNED_BYTE, a); gl.generateMipmap(gl.TEXTURE_2D);
    if (aniso) gl.texParameterf(gl.TEXTURE_2D, aniso.TEXTURE_MAX_ANISOTROPY_EXT, 8); return id; },
  input(p) { const b = heap(); b.set(keys, p); b.set(pressed, p + 256); const f = new Float32Array(mem.buffer, p + 512, 32);
    const fs = window.forceSize, w = fs ? fs[0] : Math.max(320, Math.round(canvas.clientWidth * Math.min(devicePixelRatio, 2))), h = fs ? fs[1] : Math.max(200, Math.round(canvas.clientHeight * Math.min(devicePixelRatio, 2)));
    if (canvas.width !== w || canvas.height !== h) { canvas.width = w; canvas.height = h; }
    f[0] = mdx; f[1] = mdy; f[2] = wheel; f[3] = btn; f[4] = clicked; f[5] = w; f[6] = h; f[7] = mx * w / canvas.clientWidth; f[8] = my * h / canvas.clientHeight; f[9] = document.pointerLockElement === canvas ? 1 : 0;
    const pad = navigator.getGamepads && [...navigator.getGamepads()].find(x => x); f[10] = pad ? 1 : 0;
    if (pad) { for (let i = 0; i < 4; i++) { const a = pad.axes[i] || 0; f[11 + i] = Math.abs(a) < .12 ? 0 : a; } for (let i = 0; i < 16; i++) f[15 + i] = pad.buttons[i] ? pad.buttons[i].value : 0; } else f.fill(0, 11);
    pressed.fill(0); mdx = mdy = wheel = clicked = 0; },
  audioNeed() { if (window.tapAudio) return 1470; if (!ac || ac.state !== 'running') return 0; const lead = nextT - ac.currentTime; if (lead < 0) nextT = ac.currentTime + 0.02; return lead < 0.09 ? 1470 : 0; },
  audio(p, n) { if (window.tapAudio) return tapAudio(new Float32Array(mem.buffer, p, n * 2).slice()); const b = ac.createBuffer(2, n, 44100), f = new Float32Array(mem.buffer, p, n * 2); b.getChannelData(0).set(f.subarray(0, n)); b.getChannelData(1).set(f.subarray(n, 2 * n)); const s = ac.createBufferSource(); s.buffer = b; s.connect(ac.destination); s.start(nextT); nextT += n / 44100; },
  save(i, x) { try { localStorage.setItem('sl.' + i, x); } catch (_) {} }, load(i) { try { const s = localStorage.getItem('sl.' + i); return s === null ? NaN : +s; } catch (_) { return NaN; } },
};
js.ln = Math.log;

const sleep = () => new Promise(r => setTimeout(r));
(async () => {
  const bytes = window.WASM_B64 ? Uint8Array.from(atob(window.WASM_B64), c => c.charCodeAt(0)) : await (await fetch('game.wasm', { cache: 'no-store' })).arrayBuffer();
  const { instance } = await WebAssembly.instantiate(bytes, { js }); ex = instance.exports; mem = ex.memory; window.game = ex; window.gl = gl; window.H = H;
  ex.constants();
  // Loading runs in steps so that the page can paint its progress bar.
  for (let i = 0; ex.load(i); i++) await sleep();
  boot.classList.add('done');
  let last = performance.now(), hold = location.search.includes('hold'); window.pause = b => { hold = b; };
  const stats = window.stats = { ms: 0, cpu: 0, n: 0 };
  // Waiting for the graphics card after each frame keeps a long test from piling up work and losing the context.
  const px = new Uint8Array(4), drain = () => { gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.readPixels(0, 0, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, px); };
  window.stepGame = (dt = 1 / 60, n = 1) => { const t = performance.now(); for (let i = 0; i < n; i++) { ex.frame(dt); drain(); } return (performance.now() - t) / n; };
  window.press = (k, n = 1, dt = 1 / 60) => { const ks = [].concat(k); ks.forEach(c => { keys[c] = 1; pressed[c] = 1; }); window.stepGame(dt, n); ks.forEach(c => keys[c] = 0); };
  // Test helper: run each function, then paste the frames into one picture and hand it to the local test server.
  window.sheet = async (n, fs, w = 900, cols = 2) => { const c = document.createElement('canvas'), h = Math.round(w * canvas.height / canvas.width); c.width = w * Math.min(cols, fs.length); c.height = h * Math.ceil(fs.length / cols); const g = c.getContext('2d');
    for (let i = 0; i < fs.length; i++) { await fs[i](); ex.frame(1e-4); g.drawImage(canvas, (i % cols) * w, Math.floor(i / cols) * h, w, h); }
    await fetch('/' + n + '.jpg', { method: 'POST', body: await new Promise(r => c.toBlob(r, 'image/jpeg', .9)) }); return n; };
  window.look = (x, y) => { mdx += x; mdy += y; };
  const tick = t => {
    requestAnimationFrame(tick);
    if (hold) return;
    const dt = Math.min(0.1, Math.max(0, (t - last) / 1000));
    last = t;
    const a = performance.now(), elapsed = ex.tick(dt);
    if (!elapsed) return;
    stats.cpu += (performance.now() - a - stats.cpu) * .05;
    stats.ms += (elapsed * 1000 - stats.ms) * .05;
    stats.n++;
  };
  requestAnimationFrame(tick);
})().catch(e => { console.error(e); fail(String(e)); });
