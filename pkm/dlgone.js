// One system (round 12b): the same dialogue weights read a question, make ONE hard choice of an exact engine law (or none),
// hard-assign each word a role, and the law runs exactly (PKLaws = engine-laws/lab_laws.js, unchanged).
// Research project author and initiator: Pepeyn Velthuyse. Confidential working research.
(function (root) {
  const Model = root.LabDialogue || (typeof require !== 'undefined' ? require('./dlgengine.js') : null);
  const P = Model.prototype;
  const LAWS = ['none', 'sMul', 'cMul', 'contrast', 'atoms', 'questionLaw', 'binary', 'assoc', 'probe', 'connector',
    'genFilter', 'vModel', 'run', 'growth', 'ambiguity', 'reset'];
  const ROLES = ['o', 'a1', 'a2', 'a3', 'a4', 'item', 'layer'];
  const SYMW = { '⊗': 'otimes', '·': 'cdot', '^': 'pow', '+': 'plus', '=': 'equals', '?': '?', ',': ',' };
  P.LAWS = LAWS; P.ROLES = ROLES;
  P.qtok = function (s) {                     // fixed character normalisation, identical to dlglaw_data.tokenize
    return (s.match(/\d+|[A-Za-z]+|⊗|·|[()^=+?,]/g) || []).filter(t => t !== '(' && t !== ')').map(t => SYMW[t] || t.toLowerCase());
  };
  // hidden state after blocks A, D and C at EVERY position (training reads the law at the last one, roles at all)
  P.hiddenAll = function (words, opt = {}) {
    const d = this.d, H = this.M.H, Hs = this.M.Hs, T = words.length, cv = this.cvals(words);
    let h = words.map((w, t) => opt.zero && opt.zero.has(t) ? new Float32Array(d) : this.beta(w));
    const reset = words.map((w, t) => t === 0 || this.bound.has(this.wid.get(words[t - 1])));
    for (let k = 0; k < this.M.layers; k++) {
      const pre = 'blocks.' + k;
      const ys = this.labRun(pre + '.mix', h.map(x => this.LN(pre + '.ln1', x)), H, Hs, (hh, j) => (j < 2 ? 1 : 0), reset, d, null);
      h = h.map((x, t) => { const a = x.map((v, i) => v + ys[t][i]); const m = this.mlp(pre + '.mlp', this.LN(pre + '.ln2', a), d); return a.map((v, i) => v + m[i]); });
    }
    const nh = this.M.dheads, dh = d / nh, qkv = h.map(x => this.L('dqkv', this.LN('dln', x), d, 3 * d));
    const out = [];
    for (let t = 0; t < T; t++) {
      const att = new Float32Array(d), q = qkv[t];
      for (let a = 0; a < nh; a++) {
        const sc = []; let mx = -1e30;
        for (let s = 0; s <= t; s++) { let v = 0; for (let i = 0; i < dh; i++) v += q[a * dh + i] * qkv[s][d + a * dh + i]; v /= Math.sqrt(dh); sc.push(v); mx = Math.max(mx, v); }
        let Z = 0; const e = sc.map(v => { const x = Math.exp(v - mx); Z += x; return x; });
        for (let s = 0; s <= t; s++) for (let i = 0; i < dh; i++) att[a * dh + i] += e[s] / Z * qkv[s][2 * d + a * dh + i];
      }
      const ao = this.L('dout', att, d, d); let x = h[t].map((v, i) => v + ao[i]);
      const gl = this.L('cgate', x, d, 3), sum = new Float32Array(d);
      cv[t].forEach((w, k) => { if (w !== null) { const g = 1 / (1 + Math.exp(-gl[k])), b = this.beta(w); for (let i = 0; i < d; i++) sum[i] += g * b[i]; } });
      const cp = this.L('cproj', sum, d, d); out.push(x.map((v, i) => v + cp[i]));
    }
    return out;
  };
  P.lawHeads = function (seq, opt) {
    const d = this.d, h = this.hiddenAll(seq, opt), he = h[h.length - 1];
    const law = this.L('lawheads.law', he, d, LAWS.length);
    const role = h.map(x => { const z = new Float32Array(2 * d); z.set(x); z.set(he, d);
      const a = this.L('lawheads.role.0', z, 2 * d, d).map(v => 0.5 * v * (1 + erfJS(v / Math.SQRT2))); return this.L('lawheads.role.2', a, d, ROLES.length); });
    return { law, role };
  };
  function erfJS(x) { const s = Math.sign(x); x = Math.abs(x); const t = 1 / (1 + 0.3275911 * x);
    return s * (1 - (((((1.061405429 * t - 1.453152027) * t) + 1.421413741) * t - 0.284496736) * t + 0.254829592) * t * Math.exp(-x * x)); }
  const softmax = a => { const m = Math.max(...a); const e = Array.from(a, v => Math.exp(v - m)); const Z = e.reduce((x, y) => x + y); return e.map(v => v / Z); };
  // HARD reading (same rule as dlglaw.decide)
  P.readLaw = function (text, opt = {}) {
    const words = this.qtok(text), seq = ['<c>', ...words, '<t>'], { law, role } = this.lawHeads(seq, opt);
    const pl = softmax(law), li = pl.indexOf(Math.max(...pl)), name = LAWS[li];
    const pr = role.slice(1, 1 + words.length).map(r => softmax(r)), args = {}, roles = pr.map(p => ROLES[p.indexOf(Math.max(...p))]);
    const col = k => { const j = ROLES.indexOf(k); let b = 0; pr.forEach((p, t) => { if (p[j] > pr[b][j]) b = t; }); return b; };
    for (const k of ['a1', 'a2', 'a3', 'a4']) { const t = col(k); args[k] = /^\d+$/.test(words[t]) ? words[t] : null; }
    args.items = words.filter((w, t) => roles[t] === 'item' && /^\d+$/.test(w)).map(Number);
    const lt = col('layer'); args.layer = (words[lt] === 'c' || words[lt] === 's') ? words[lt].toUpperCase() : 'C';
    return { words, law: name, p: pl[li], probs: pl, roles, args, slotWord: Object.fromEntries(['a1', 'a2', 'a3', 'a4', 'layer'].map(k => [k, col(k)])) };
  };
  P.lawCall = function (law, a) {             // engine argument order (same as dlglaw_data.law_args)
    const n = v => v === null ? null : BigInt(v);
    switch (law) {
      case 'sMul': case 'cMul': case 'contrast': case 'assoc': case 'probe': return [n(a.a1), n(a.a2)];
      case 'atoms': case 'questionLaw': case 'binary': return [n(a.a1)];
      case 'connector': return [a.a1, a.a2, a.a3].map(Number);
      case 'genFilter': return [n(a.a4), n(a.a2), n(a.a3), n(a.a1)];
      case 'vModel': return [a.a3, a.a4, a.a2, a.a1].map(Number);
      case 'run': return [[n(a.a1), a.layer], a.items];
      case 'growth': case 'reset': return [a.items];
      case 'ambiguity': return [n(a.a1), a.items];
    }
  };
  // which words made the model choose this law: each word put back to 1 (balance 0), drop in log-probability of the law
  P.explainLaw = function (text) {
    const r = this.readLaw(text), li = LAWS.indexOf(r.law), seq = ['<c>', ...r.words, '<t>'], base = Math.log(r.p);
    r.because = r.words.map((w, t) => { const z = this.lawHeads(seq, { zero: new Set([t + 1]) }).law, p = softmax(z);
      return { w, effect: base - Math.log(p[li]), flips: LAWS[p.indexOf(Math.max(...p))] !== r.law }; });
    return r;
  };
  P.solve = function (text, Laws) {
    const r = this.explainLaw(text);
    if (r.law === 'none') return r;
    try { r.call = this.lawCall(r.law, r.args); const o = Laws.LAWS[r.law].fn(...r.call); r.value = o.value; r.steps = o.steps; r.ref = Laws.LAWS[r.law].ref; r.formula = Laws.LAWS[r.law].formula; }
    catch (e) { r.error = String(e && e.message || e); }
    return r;
  };
})(typeof window !== 'undefined' ? window : globalThis);
