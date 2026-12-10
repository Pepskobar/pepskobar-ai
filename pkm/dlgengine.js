// Round-12 L(AB) dialogue model, inference in plain JavaScript (same computation as dlg.py, float32 arithmetic).
// Research project author and initiator: Pepeyn Velthuyse. Confidential working research.
(function (root) {
  function f16(b64, n) {
    const bin = typeof atob === 'function' ? atob(b64) : Buffer.from(b64, 'base64').toString('binary');
    const u = new Uint16Array(n), out = new Float32Array(n);
    for (let i = 0; i < n; i++) u[i] = bin.charCodeAt(2 * i) | (bin.charCodeAt(2 * i + 1) << 8);
    for (let i = 0; i < n; i++) {
      const h = u[i], s = h & 0x8000 ? -1 : 1, e = (h >> 10) & 31, f = h & 1023;
      out[i] = e === 0 ? s * f * 5.960464477539063e-8 : e === 31 ? (f ? NaN : s * Infinity) : s * Math.pow(2, e - 15) * (1 + f / 1024);
    }
    return out;
  }
  function Model(J) {
    const M = J.meta, W = {};
    for (const k in J.W) { const t = J.W[k]; const n = t.shape.reduce((a, b) => a * b, 1); W[k] = { a: f16(t.b64, n), shape: t.shape }; }
    this.M = M; this.W = W; this.d = M.d;
    this.wid = new Map(); M.words.forEach((w, i) => this.wid.set(w, i));
    this.cidx = {}; [...M.chars].forEach((c, i) => this.cidx[c] = i + 1);
    this.bound = new Set(M.bound.map(w => this.wid.get(w)));
    this.cache = new Map();
  }
  const P = Model.prototype;
  function lin(W, b, x, nin, nout) {           // y = W x + b, W [nout, nin]
    const y = new Float32Array(nout);
    for (let o = 0; o < nout; o++) { let s = b ? b[o] : 0; const r = o * nin; for (let i = 0; i < nin; i++) s += W[r + i] * x[i]; y[o] = s; }
    return y;
  }
  function ln(x, w, b) {
    const n = x.length; let m = 0; for (let i = 0; i < n; i++) m += x[i]; m /= n;
    let v = 0; for (let i = 0; i < n; i++) v += (x[i] - m) ** 2; v /= n;
    const r = 1 / Math.sqrt(v + 1e-5), y = new Float32Array(n);
    for (let i = 0; i < n; i++) y[i] = (x[i] - m) * r * w[i] + b[i];
    return y;
  }
  function erf(x) { const s = Math.sign(x); x = Math.abs(x); const t = 1 / (1 + 0.3275911 * x);
    return s * (1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-x * x)); }
  const gelu = x => 0.5 * x * (1 + erf(x / Math.SQRT2));
  const slog = x => Math.sign(x) * Math.log1p(Math.abs(x));
  P.L = function (name, x, nin, nout) { return lin(this.W[name + '.weight'].a, this.W[name + '.bias'] ? this.W[name + '.bias'].a : null, x, nin, nout); };
  P.LN = function (name, x) { return ln(x, this.W[name + '.weight'].a, this.W[name + '.bias'].a); };
  P.mlp = function (pre, x, d) {
    const h = this.L(pre + '.0', x, d, 4 * d).map(gelu); return this.L(pre + '.2', h, 4 * d, d);
  };
  // L(AB) automata over a sequence; resetMask[t] true -> channels < Hs restart at the root before step t
  P.labRun = function (pre, xs, H, Hs, z0, resetMask, d, tr) {
    const T = xs.length, outs = [];
    if (tr) { tr.g0 = []; tr.g1 = []; tr.layerS = []; tr.reset = resetMask; }
    let z = new Float32Array(5 * H);
    for (let h = 0; h < H; h++) for (let k = 0; k < 5; k++) z[h * 5 + k] = z0(h, k);
    for (let t = 0; t < T; t++) {
      const s = this.L(pre + '.sym', xs[t], d, 4 * H), nz = new Float32Array(5 * H);
      for (let h = 0; h < H; h++) {
        let u = z[h * 5], v = z[h * 5 + 1], ss = z[h * 5 + 2], tt = z[h * 5 + 3], i = z[h * 5 + 4];
        if (resetMask && resetMask[t] && h < Hs) { u = 1; v = 1; ss = 0; tt = 0; i = 0; }
        const l0 = s[h * 4], l1 = s[h * 4 + 1], l2 = s[h * 4 + 2], mx = Math.max(l0, l1, l2);
        const e0 = Math.exp(l0 - mx), e1 = Math.exp(l1 - mx), e2 = Math.exp(l2 - mx), Z = e0 + e1 + e2;
        const a0 = e0 / Z, a1 = e1 / Z, ag = e2 / Z, b = 0.75 * Math.tanh(s[h * 4 + 3]) - 0.25;
        nz[h * 5] = a1 * (u + 2 * ss + tt) + ag * b * u;
        nz[h * 5 + 1] = a1 * (v + tt) + ag * v;
        nz[h * 5 + 2] = a0 * ss + ag * ((b + 1) * ss + b * tt);
        nz[h * 5 + 3] = a0 * (v + tt + i) + a1 * i + ag * (tt + i);
        nz[h * 5 + 4] = 0;
      }
      if (tr) { let s0 = 0, s1 = 0, sS = 0; for (let h = 0; h < H; h++) { const l0 = s[h * 4], l1 = s[h * 4 + 1], l2 = s[h * 4 + 2], mx = Math.max(l0, l1, l2);
          const e0 = Math.exp(l0 - mx), e1 = Math.exp(l1 - mx), e2 = Math.exp(l2 - mx), Z = e0 + e1 + e2; s0 += e0 / Z; s1 += e1 / Z;
          sS += Math.abs(nz[h * 5 + 3]) > Math.abs(nz[h * 5 + 1]) ? 1 : 0; }
        tr.g0.push(s0 / H); tr.g1.push(s1 / H); tr.layerS.push(sS / H); }
      z = nz; outs.push(this.L(pre + '.out', this.LN(pre + '.norm', z.map(slog)), 5 * H, d));
    }
    return outs;
  };
  P.charBeta = function (w) {                 // balance from the letters, starting at the root (1, C)
    const cs = [...w.slice(0, this.M.maxc)].map(c => this.cidx[c] || 0), d = this.d;
    if (!cs.length) return new Float32Array(d);
    const E = this.W['chars.emb.weight'], dc = E.shape[1], Hc = this.W['chars.blocks.0.mix.z0'].shape[0];
    let xs = cs.map(c => E.a.slice(c * dc, (c + 1) * dc));
    for (let k = 0; this.W['chars.blocks.' + k + '.ln1.weight']; k++) {
      const pre = 'chars.blocks.' + k, z0 = this.W[pre + '.mix.z0'].a;
      const ys = this.labRun(pre + '.mix', xs.map(x => this.LN(pre + '.ln1', x)), Hc, 0, (h, j) => z0[h * 5 + j], null, dc);
      xs = xs.map((x, t) => { const a = x.map((v, i) => v + ys[t][i]); const m = this.mlp(pre + '.mlp', this.LN(pre + '.ln2', a), dc); return a.map((v, i) => v + m[i]); });
    }
    return this.L('chars.out', this.LN('chars.ln', xs[xs.length - 1]), dc, d);
  };
  P.beta = function (w) {                     // learned balance of a word (cached)
    if (this.cache.has(w)) return this.cache.get(w);
    const d = this.d, id = this.wid.has(w) ? this.wid.get(w) : -1; let b;
    if (id >= 0 && id < this.M.V) b = this.W.bout.a.slice(id * d, (id + 1) * d);
    else { b = this.charBeta(w); if (id >= 0 && id < this.M.G) { const g = this.W.g_rest.a, o = (id - this.M.V) * d; b = b.map((v, i) => v + g[o + i]); } }
    this.cache.set(w, b); return b;
  };
  P.cvals = function (words) {                // block C over the whole conversation (exact keys of 1, 2, 3 words)
    const N = words.length, out = words.map(() => [null, null, null]);
    [1, 2, 3].forEach((n, k) => { const last = new Map();
      for (let t = n - 1; t < N; t++) { const key = words.slice(t - n + 1, t + 1).join('\u0001');
        if (last.has(key)) out[t][k] = words[last.get(key) + 1]; last.set(key, t); } });
    return out;
  };
  // logits for the next word after the conversation `words`.
  // opt.zero: Set of window positions put back to 1 (balance 0); opt.noC / opt.noD: switch a block off; opt.skip: skip layer k;
  // opt.trace: object that receives what each part computed (for the transparency panel).
  P.next = function (words, opt = {}) {
    const d = this.d, H = this.M.H, Hs = this.M.Hs, Wn = 64, all = this.cvals(words), tr = opt.trace;
    const ws = words.slice(-Wn), cv = all.slice(-Wn), T = ws.length;
    let h = ws.map((w, t) => opt.zero && opt.zero.has(t) ? new Float32Array(d) : this.beta(w));
    if (tr) { tr.words = ws; tr.dist = h.map(b => Math.hypot(...b)); }
    const reset = ws.map((w, t) => t === 0 || this.bound.has(this.wid.get(ws[t - 1])));
    for (let k = 0; k < this.M.layers; k++) {
      const pre = 'blocks.' + k;
      if (opt.skip === k) continue;
      const ys = this.labRun(pre + '.mix', h.map(x => this.LN(pre + '.ln1', x)), H, Hs, (hh, j) => (j < 2 ? 1 : 0), reset, d, tr && k === 0 ? tr : null);
      h = h.map((x, t) => { const a = x.map((v, i) => v + ys[t][i]); const m = this.mlp(pre + '.mlp', this.LN(pre + '.ln2', a), d); return a.map((v, i) => v + m[i]); });
    }
    // block D: causal attention, last position only needs keys/values of all positions
    const nh = this.M.dheads, dh = d / nh, qkv = h.map(x => this.L('dqkv', this.LN('dln', x), d, 3 * d));
    const att = new Float32Array(d), q = qkv[T - 1];
    for (let a = 0; a < nh; a++) {
      const sc = []; let mx = -1e30;
      for (let t = 0; t < T; t++) { let s = 0; for (let i = 0; i < dh; i++) s += q[a * dh + i] * qkv[t][d + a * dh + i]; s /= Math.sqrt(dh); sc.push(s); mx = Math.max(mx, s); }
      let Z = 0; const e = sc.map(s => { const v = Math.exp(s - mx); Z += v; return v; });
      for (let t = 0; t < T; t++) for (let i = 0; i < dh; i++) att[a * dh + i] += e[t] / Z * qkv[t][2 * d + a * dh + i];
      if (tr) { tr.att = tr.att || new Float32Array(T); for (let t = 0; t < T; t++) tr.att[t] += e[t] / Z / nh; }
    }
    let x = h[T - 1];
    if (!opt.noD) { const ao = this.L('dout', att, d, d); x = x.map((v, i) => v + ao[i]); }
    // block C
    const c = opt.noC ? [null, null, null] : cv[T - 1], gl = this.L('cgate', x, d, 3), sum = new Float32Array(d);
    if (tr) { tr.cvals = cv[T - 1]; tr.cgate = Array.from(gl).map(v => 1 / (1 + Math.exp(-v))); }
    c.forEach((w, k) => { if (w !== null) { const g = 1 / (1 + Math.exp(-gl[k])), b = this.beta(w); for (let i = 0; i < d; i++) sum[i] += g * b[i]; } });
    const cp = this.L('cproj', sum, d, d); x = x.map((v, i) => v + cp[i]);
    const hq = this.L('q', this.LN('ln', x), d, d), B = this.W.bout.a, bias = this.W.bias.a, V = this.M.V, lg = new Float32Array(V);
    for (let w = 0; w < V; w++) { let s = bias[w]; const o = w * d; for (let i = 0; i < d; i++) s += hq[i] * B[o + i]; lg[w] = s; }
    const cc = this.L('ccopy', x, d, 3);
    c.forEach((w, k) => { if (w !== null) { const id = this.wid.has(w) ? this.wid.get(w) : V; if (id < V) lg[id] += cc[k]; } });
    return lg;
  };
  P.nearest = function (w, k = 3) {          // known words whose balance points the same way (cosine)
    const b = this.beta(w), d = this.d, B = this.W.bout.a, V = this.M.V, nb = Math.hypot(...b) || 1, res = [];
    for (let i = 4; i < V; i++) { let s = 0, n = 0; for (let j = 0; j < d; j++) { s += b[j] * B[i * d + j]; n += B[i * d + j] ** 2; }
      res.push([s / nb / (Math.sqrt(n) || 1), i]); }
    res.sort((a, b2) => b2[0] - a[0]); return res.filter(r => this.M.words[r[1]] !== w).slice(0, k).map(r => [this.M.words[r[1]], r[0]]);
  };
  P.known = function (w) { const id = this.wid.has(w) ? this.wid.get(w) : -1; return id >= 0 && id < this.M.G; };
  // causal explanation of word `target` following `ctx`: every effect is a real intervention on the computation
  P.explain = function (ctx, target, J = 16) {
    const id = this.wid.get(target), lp = o => { const l = this.next(ctx, o); let mx = -1e30; for (const v of l) mx = Math.max(mx, v);
      let Z = 0; for (const v of l) Z += Math.exp(v - mx); return l[id] - mx - Math.log(Z); };
    const tr = {}, base = lp({ trace: tr }), T = tr.words.length, words = [];
    for (let t = Math.max(0, T - J); t < T; t++) words.push({ t, w: tr.words[t], effect: base - lp({ zero: new Set([t]) }), dist: tr.dist[t],
      g0: tr.g0[t], g1: tr.g1[t], layerS: tr.layerS[t], att: tr.att[t], reset: tr.reset[t] });
    const blocks = { 'C (gesprek-geheugen)': base - lp({ noC: true }), 'D (invoer-aandacht)': base - lp({ noD: true }) };
    for (let k = 0; k < this.M.layers; k++) blocks['A laag ' + (k + 1)] = base - lp({ skip: k });
    return { base, prob: Math.exp(base), words, blocks, cvals: tr.cvals, cgate: tr.cgate };
  };
  P.norm = function (t) {
    return t.toLowerCase().replace(/`/g, "'").replace(/[^a-z0-9'.,!?\- ]/g, ' ').replace(/([.,!?])/g, ' $1 ').split(/\s+/).filter(Boolean);
  };
  P.reply = function (conv, text, rnd, temp = 0.8, topk = 40) {   // conv: array of words (starts with <c>)
    conv.push(...this.norm(text), '<t>'); const out = [], words = this.M.words;
    for (let n = 0; n < 30; n++) {
      const lg = this.next(conv); lg[0] = lg[1] = lg[2] = -1e9;
      out.slice(-3).forEach(w => { if (!'.,?!'.includes(w)) lg[this.wid.get(w)] = -1e9; });
      const idx = Array.from(lg.keys()).sort((a, b) => lg[b] - lg[a]).slice(0, topk);
      const mx = lg[idx[0]], p = idx.map(i => Math.exp((lg[i] - mx) / temp)), Z = p.reduce((a, b) => a + b);
      let r = rnd() * Z, k = 0; while (r > p[k] && k < p.length - 1) { r -= p[k]; k++; }
      const w = words[idx[k]]; conv.push(w); if (w === '<t>') return out.join(' '); out.push(w);
    }
    conv.push('<t>'); return out.join(' ');
  };
  root.LabDialogue = Model;
  if (typeof module !== 'undefined') module.exports = Model;
})(typeof window !== 'undefined' ? window : globalThis);
