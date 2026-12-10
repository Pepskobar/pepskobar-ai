// BLOCK B: executable L(AB) structure.
// Every law here is the exact mathematical rule from the L(AB) sources, implemented with BigInt
// (no floating point) wherever the law is arithmetic. Each law returns { value, steps }:
// `steps` is the computation itself, recorded as it happens, not a description written afterwards.
// The `ref` field of each law names the knowledge item (block A) whose statement it implements.
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.PKLaws = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';
  const B = (x) => BigInt(x);
  const S = (x) => x.toString();
  const st = (q) => '(' + S(q[0]) + ',' + q[1] + ')';

  // ---------------------------------------------------------------- core transition (Definition 1)
  function step(q, b) {
    const [x, l] = q; b = B(b);
    if (l === 'C') {
      const v = x * b;
      const guard = (x === 0n || b === 0n);
      return { q: [v, guard ? 'S' : 'C'], guard, op: S(x) + '·' + S(b) + ' = ' + S(v), rule: guard ? 'guard C→S (x=0 or b=0)' : 'stay C' };
    }
    const v = x * b + x + b;
    const guard = (x === 1n || b === 1n);
    return { q: [v, guard ? 'C' : 'S'], guard, op: S(x) + '⊗' + S(b) + ' = ' + S(x) + '·' + S(b) + '+' + S(x) + '+' + S(b) + ' = ' + S(v), rule: guard ? 'guard S→C (x=1 or b=1)' : 'stay S' };
  }
  function run(q0, word) {
    let q = [B(q0[0]), q0[1]];
    const steps = [{ kind: 'start', state: st(q) }];
    for (const b of word) {
      const r = step(q, b);
      steps.push({ kind: 'transition', operand: S(B(b)), layer: q[1], op: r.op, rule: r.rule, to: st(r.q) });
      q = r.q;
    }
    return { value: { state: st(q), x: S(q[0]), layer: q[1] }, steps, final: q };
  }

  // ---------------------------------------------------------------- layer operations
  function sMul(a, b) { a = B(a); b = B(b); const v = a * b + a + b; return { value: S(v), steps: [{ kind: 'law', law: 'x⊗b = xb+x+b = (x+1)(b+1)−1', op: S(a) + '⊗' + S(b) + ' = ' + S(v) + ' ; check (' + S(a + 1n) + ')(' + S(b + 1n) + ')−1 = ' + S((a + 1n) * (b + 1n) - 1n) }] }; }
  function cMul(a, b) { a = B(a); b = B(b); return { value: S(a * b), steps: [{ kind: 'law', law: 'x·b', op: S(a) + '·' + S(b) + ' = ' + S(a * b) }] }; }

  // ---------------------------------------------------------------- one-probe observability (Thm 3)
  function probeLayer(x, y) {
    x = B(x); y = B(y);
    const steps = [{ kind: 'law', law: 'T_1(x,C) = (x,C) ; T_1(x,S) = (2x+1,C)', op: 'observed value ' + S(x) + ', after operand 1: ' + S(y) }];
    let layer = null;
    if (y === x && y === 2n * x + 1n) layer = 'ambiguous';
    else if (y === x) layer = 'C';
    else if (y === 2n * x + 1n) layer = 'S';
    steps.push({ kind: 'decision', op: layer ? ('consistent only with layer ' + layer) : 'inconsistent with both layers (no state of L(AB) produces this pair)' });
    return { value: { layer }, steps };
  }

  // ---------------------------------------------------------------- reset laws (Thm 5, Thm 7, Reset Law 1, Reset Law 2)
  function resetRecurrent(word) { // contains a 1 followed later by a 0
    const w = word.map(B); let seen1 = -1;
    for (let i = 0; i < w.length; i++) { if (w[i] === 1n && seen1 < 0) seen1 = i; if (w[i] === 0n && seen1 >= 0) return { holds: true, witness: [seen1, i] }; }
    return { holds: false };
  }
  function resetFull(word) { // begins with (1,0) or exists 2<=i<j (1-indexed) with b_i=1, b_j=0
    const w = word.map(B);
    if (w.length >= 2 && w[0] === 1n && w[1] === 0n) return { holds: true, witness: 'starts with (1,0)' };
    for (let i = 1; i < w.length; i++) if (w[i] === 1n) for (let j = i + 1; j < w.length; j++) if (w[j] === 0n) return { holds: true, witness: '1 at position ' + (i + 1) + ', later 0 at position ' + (j + 1) };
    return { holds: false };
  }
  // 5-state minimal DFA of Reset Law 2 (states I, A0, B, E, F; accepting F).
  const DFA = { I: { 0: 'A0', 1: 'B', d: 'A0' }, A0: { 0: 'A0', 1: 'E', d: 'A0' }, B: { 0: 'F', 1: 'E', d: 'A0' }, E: { 0: 'F', 1: 'E', d: 'E' }, F: { 0: 'F', 1: 'F', d: 'F' } };
  function resetDFA(word) {
    let s = 'I'; const path = ['I'];
    for (const b0 of word) { const b = B(b0); s = DFA[s][b === 0n ? 0 : b === 1n ? 1 : 'd']; path.push(s); }
    return { accept: s === 'F', path };
  }
  const SAMPLE_STATES = [[0n, 'C'], [1n, 'C'], [2n, 'C'], [3n, 'C'], [5n, 'C'], [0n, 'S'], [1n, 'S'], [2n, 'S'], [3n, 'S'], [4n, 'S'], [7n, 'S']];
  function isReset(word) {
    const steps = [];
    const lawFull = resetFull(word), lawRec = resetRecurrent(word), dfa = resetDFA(word);
    steps.push({ kind: 'law', law: 'Reset Law 1 (full carrier X): constant iff word starts with (1,0) or has a 1 at position ≥2 followed later by a 0', op: lawFull.holds ? 'holds: ' + lawFull.witness : 'condition fails' });
    steps.push({ kind: 'law', law: 'Theorem 7 (recurrent domain R+): constant iff a 1 is followed later by a 0', op: lawRec.holds ? 'holds' : 'condition fails' });
    steps.push({ kind: 'law', law: 'Reset Law 2: minimal 5-state recognizer I,A0,B,E,F', op: 'path ' + dfa.path.join('→') + (dfa.accept ? ' (accept)' : ' (reject)') });
    // independent route: direct simulation on a finite sample of states (a check, not a proof)
    const finals = SAMPLE_STATES.map(q => st(run(q, word).final));
    const constOnSample = finals.every(f => f === finals[0]);
    const recSample = SAMPLE_STATES.filter(q => !((q[0] === 0n && q[1] === 'C') || (q[0] === 1n && q[1] === 'S')));
    const finalsRec = recSample.map(q => st(run(q, word).final));
    const constOnRec = finalsRec.every(f => f === finalsRec[0]);
    steps.push({ kind: 'simulation', op: 'direct simulation on ' + SAMPLE_STATES.length + ' sample states: ' + (constOnSample ? 'all end in ' + finals[0] : 'distinct end states, e.g. ' + finals.slice(0, 4).join(', ')) });
    const consistent = (lawFull.holds === dfa.accept) && (!lawFull.holds || constOnSample) && (!lawRec.holds || constOnRec) && (lawFull.holds || !constOnSample || true);
    steps.push({ kind: 'check', op: consistent ? 'law, recognizer and simulation agree' : 'DISAGREEMENT between law and simulation' });
    return { value: { full: lawFull.holds, recurrent: lawRec.holds, dfaAccept: dfa.accept, sampleConstant: constOnSample, endState: constOnSample ? finals[0] : null, consistent }, steps };
  }

  // ---------------------------------------------------------------- number laws
  function isPrime(n) { n = B(n); if (n < 2n) return false; if (n < 4n) return true; if (n % 2n === 0n) return false; for (let d = 3n; d * d <= n; d += 2n) if (n % d === 0n) return false; return true; }
  function factor(n) { n = B(n); const f = []; for (let d = 2n; d * d <= n; d += (d === 2n ? 1n : 2n)) { while (n % d === 0n) { f.push(d); n /= d; } } if (n > 1n) f.push(n); return f; }
  function atoms(n) {
    n = B(n);
    const steps = [];
    const cAtom = n >= 2n && isPrime(n);
    const sAtom = n >= 1n && isPrime(n + 1n);
    steps.push({ kind: 'law', law: 'Number Law 3: classical atom ⇔ n prime (n ≥ 2)', op: S(n) + (cAtom ? ' is prime' : ' = ' + (n >= 2n ? factor(n).map(S).join('·') : 'not ≥ 2')) });
    steps.push({ kind: 'law', law: 'Number Law 3: shifted atom ⇔ n+1 prime', op: S(n) + '+1 = ' + S(n + 1n) + (sAtom ? ' is prime' : ' = ' + factor(n + 1n).map(S).join('·')) });
    let sFactor = null;
    if (!sAtom && n >= 1n) { const fs = factor(n + 1n); const a = fs[0] - 1n, b = (n + 1n) / fs[0] - 1n; sFactor = S(a) + '⊗' + S(b); steps.push({ kind: 'law', law: 'shifted factorization via n+1 = (a+1)(b+1)', op: S(n) + ' = ' + sFactor + ' since ' + S(n + 1n) + ' = ' + S(a + 1n) + '·' + S(b + 1n) }); }
    if (n >= 2n) steps.push({ kind: 'law', law: 'shared_atom: atom in both layers ⇔ n = 2', op: (cAtom && sAtom) ? 'both (n = 2)' : 'not both' });
    return { value: { n: S(n), classicalAtom: cAtom, shiftedAtom: sAtom, shiftedFactorization: sFactor }, steps };
  }
  function associativity(lam, k) {
    lam = B(lam); k = B(k);
    const coef = lam * lam - lam - k;
    const steps = [{ kind: 'law', law: 'Theorem 9: P(P(a,b),c) − P(a,P(b,c)) = (λ²−λ−k)(a−c)', op: 'λ²−λ−k = ' + S(lam * lam) + '−' + S(lam) + '−' + S(k) + ' = ' + S(coef) }];
    // independent numeric check on a grid
    const P = (a, b) => a * b + lam * (a + b) + k;
    let bad = null;
    for (let a = -3n; a <= 3n && !bad; a++) for (let b = -3n; b <= 3n && !bad; b++) for (let c = -3n; c <= 3n && !bad; c++) if (P(P(a, b), c) !== P(a, P(b, c))) bad = [a, b, c];
    steps.push({ kind: 'simulation', op: bad ? 'counterexample a,b,c = ' + bad.map(S).join(',') : 'associative on all 343 triples in [−3,3]³' });
    steps.push({ kind: 'check', op: ((coef === 0n) === !bad) ? 'law and grid check agree' : 'DISAGREEMENT' });
    return { value: { associative: coef === 0n, identity: coef === 0n ? S(1n - lam) : null }, steps };
  }
  function contrast(x, b) { x = B(x); b = B(b); const c = (x * b + x + b) - x * b; return { value: S(c), steps: [{ kind: 'law', law: 'Number Law 2: val T_b(x,S) − val T_b(x,C) = x + b', op: '(' + S(x * b + x + b) + ') − (' + S(x * b) + ') = ' + S(c) + ' = ' + S(x) + '+' + S(b) }] }; }

  // ---------------------------------------------------------------- growth / capacity (paper, Thm growth & capacity)
  function primeVec(n) { const m = new Map(); for (const p of factor(n)) m.set(S(p), (m.get(S(p)) || 0n) + 1n); return m; }
  function rankOf(vecs) { // exact rank by fraction-free Gaussian elimination over Z
    const keys = [...new Set(vecs.flatMap(v => [...v.keys()]))];
    const M = vecs.map(v => keys.map(k => v.get(k) || 0n));
    let r = 0; const rows = M.length, cols = keys.length;
    for (let c = 0; c < cols && r < rows; c++) {
      let p = r; while (p < rows && M[p][c] === 0n) p++;
      if (p === rows) continue;
      [M[r], M[p]] = [M[p], M[r]];
      for (let i = 0; i < rows; i++) if (i !== r && M[i][c] !== 0n) { const f = M[i][c], g = M[r][c]; for (let j = 0; j < cols; j++) M[i][j] = M[i][j] * g - M[r][j] * f; }
      r++;
    }
    return r;
  }
  function growth(A) {
    A = [...new Set(A.map(B))].sort((a, b) => (a < b ? -1 : 1));
    if (!A.length || A.some(a => a < 2n)) return { value: { error: 'A must be a nonempty set of integers ≥ 2' }, steps: [{ kind: 'check', op: 'precondition A ⊂ {2,3,…} violated' }] };
    const vC = A.map(primeVec), vS = A.map(a => primeVec(a + 1n));
    const vJ = A.map((a, i) => { const m = new Map(); vC[i].forEach((e, p) => m.set('c' + p, e)); vS[i].forEach((e, p) => m.set('s' + p, e)); return m; });
    const rC = rankOf(vC), rS = rankOf(vS), rJ = rankOf(vJ);
    const D = Math.max(rC + rJ, rC + 2 * rS);
    const steps = [
      { kind: 'law', law: 'ranks of prime-exponent vectors ν(a), ν(a+1), (ν(a),ν(a+1))', op: 'A = {' + A.map(S).join(',') + '}: ' + A.map(a => S(a) + '=' + factor(a).map(S).join('·') + ', ' + S(a + 1n) + '=' + factor(a + 1n).map(S).join('·')).join(' ; ') },
      { kind: 'computation', op: 'r_C = ' + rC + ', r_S = ' + rS + ', r_J = ' + rJ + ' (exact rational elimination)' },
      { kind: 'law', law: 'Growth theorem: N(L) = Θ(L^D), D(A) = max(r_C + r_J, r_C + 2 r_S)', op: 'D = max(' + (rC + rJ) + ', ' + (rC + 2 * rS) + ') = ' + D }];
    let cap = null;
    if (Math.min(rC, rS) === 1) { cap = 2 * A.length - 1; steps.push({ kind: 'law', law: 'Capacity theorem: min(r_C,r_S) = 1 ⇒ D(A) ≥ 2|A| − 1', op: 'check D = ' + D + ' ≥ ' + cap + ': ' + (D >= cap ? 'yes' : 'VIOLATED') }); }
    return { value: { A: A.map(S), rC, rS, rJ, D, capacityBound: cap, maxAlphabetForD: Math.floor((D + 1) / 2) }, steps };
  }
  // exact count of distinct maps restricted to sample states for words up to length L (bounded empirical check of growth)
  function countMaps(A, L) {
    const alph = [0n, 1n, ...A.map(B)];
    const states = [[1n, 'C'], [2n, 'S'], [3n, 'S'], [0n, 'C'], [2n, 'C']];
    let frontier = new Map([[states.map(st).join('|'), states]]); const seen = new Set(frontier.keys()); const counts = [1];
    for (let l = 1; l <= L; l++) {
      const next = new Map();
      for (const qs of frontier.values()) for (const b of alph) { const n = qs.map(q => step(q, b).q); const key = n.map(st).join('|'); if (!seen.has(key)) { seen.add(key); next.set(key, n); } }
      frontier = next; counts.push(seen.size);
    }
    return counts;
  }

  // ---------------------------------------------------------------- ambiguity law (paper Thm ambiguity, Lean ambiguity_values)
  function inMonoid(n, gens, memo = new Map()) { // n ∈ monoid generated by gens (all ≥ 2); returns a factor list or null
    n = B(n); if (n === 1n) return []; const key = S(n); if (memo.has(key)) return memo.get(key);
    for (const g of gens) if (n % g === 0n) { const r = inMonoid(n / g, gens, memo); if (r) { const out = [g, ...r]; memo.set(key, out); return out; } }
    memo.set(key, null); return null;
  }
  function ambiguity(n, A) {
    n = B(n); A = [...new Set(A.map(B))].sort((a, b) => (a < b ? -1 : 1));
    const A1 = A.map(a => a + 1n);
    const steps = [{ kind: 'law', law: 'Ambiguity law: from ρ = (0,S) the reachable classical values are exactly u(2v−1), u ∈ ⟨A⟩, v ∈ ⟨A+1⟩', op: 'n = ' + S(n) + ', A = {' + A.map(S).join(',') + '}, A+1 = {' + A1.map(S).join(',') + '}' }];
    const reps = [];
    for (let d = 1n; d <= n; d += 2n) { // d = 2v−1 is odd and divides n
      if (n % d !== 0n) continue;
      const v = (d + 1n) / 2n; const fv = inMonoid(v, A1); if (!fv) continue;
      const u = n / d; const fu = inMonoid(u, A); if (!fu) continue;
      // witness word α 1 β with v(α) = v, u(β) = u, replayed from ρ (independent check)
      const alpha = fv.map(x => x - 1n), beta = fu; const word = [...alpha, 1n, ...beta];
      const r = run([0n, 'S'], word);
      reps.push({ u: S(u), v: S(v), word: word.map(S), replay: r.value.state, ok: r.value.state === '(' + S(n) + ',C)' });
    }
    reps.forEach(r => steps.push({ kind: 'computation', op: S(n) + ' = ' + r.u + '·(2·' + r.v + '−1) ; witness word ' + r.word.join(',') + ' from (0,S) → ' + r.replay + (r.ok ? ' ✓' : ' ✗') }));
    const D = reps.length;
    const reserveBits = D <= 1 ? 0 : Math.ceil(Math.log2(D));
    steps.push({ kind: 'law', law: 'D_A(n) = number of representations; all histories end in the same state, so they are indistinguishable afterwards', op: 'D_A(' + S(n) + ') = ' + D });
    steps.push({ kind: 'law', law: 'Minimal reserve capacity: an injective lift of a fibre of size M needs ⌈log₂ M⌉ reserve bits', op: D === 0 ? 'unreachable: nothing to reserve' : 'to reconstruct which history produced (' + S(n) + ',C) you must keep ' + reserveBits + ' extra bit(s)' });
    return { value: { n: S(n), A: A.map(S), reachable: D > 0, representations: reps, D, reserveBits }, steps };
  }

  // ---------------------------------------------------------------- linear realization (Thm 8, dim 5), independent second route for runs
  function linearRun(q0, word) {
    let [x, l] = [B(q0[0]), q0[1]];
    let z = (l === 'C' && x > 0n) ? [x, 1n, 0n, 0n, 0n] : (l === 'S') ? [0n, 0n, x, 1n, 0n] : [0n, 0n, 0n, 0n, 1n];
    if (l === 'S' && x === 1n) return null; // (1,S) is outside R; the realization covers classical starts and their reachable states
    for (const b0 of word) {
      const b = B(b0); const [u, v, s, t, i] = z;
      if (b === 0n) z = [0n, 0n, s, t + v + i, 0n];
      else if (b === 1n) z = [u + 2n * s + t, v + t, 0n, i, 0n];
      else z = [b * u, v, (b + 1n) * s + b * t, t + i, 0n];
    }
    return { out: S(z[0] + z[2]), z: z.map(S) };
  }

  // ---------------------------------------------------------------- generator filter (x+c)^d = A in F_p (Lean genfilter_card_le)
  function genFilter(p, c, d, Aval) {
    p = B(p); c = B(c); d = B(d); Aval = ((B(Aval) % p) + p) % p;
    if (!isPrime(p) || p > 200000n) return { value: { error: 'p must be a prime ≤ 200000 for direct enumeration' }, steps: [{ kind: 'check', op: 'precondition failed' }] };
    const pw = (b, e) => { let r = 1n; b %= p; while (e > 0n) { if (e & 1n) r = r * b % p; b = b * b % p; e >>= 1n; } return r; };
    const sols = [];
    for (let x = 0n; x < p; x++) if (pw(((x + c) % p + p) % p, d) === Aval) sols.push(S(x));
    const steps = [{ kind: 'law', law: 'Generator filter: (x+c)^d = A has at most d solutions in F_p', op: 'enumerated all ' + S(p) + ' residues: ' + sols.length + ' solution(s)' + (sols.length ? ' {' + sols.slice(0, 12).join(',') + (sols.length > 12 ? ',…' : '') + '}' : '') },
    { kind: 'check', op: sols.length <= Number(d) ? 'bound respected (' + sols.length + ' ≤ ' + S(d) + ')' : 'BOUND VIOLATED' }];
    return { value: { solutions: sols, count: sols.length, bound: S(d) }, steps };
  }

  // ---------------------------------------------------------------- root filter (Lean root_filter_lossless / lossy)
  function rootFilter(a, roots) {
    a = Number(a);
    const lost = roots.filter(([re, im]) => { const r = Math.hypot(re, im); return r > 1 && r < a; });
    return { value: { lossless: lost.length === 0, lost }, steps: [{ kind: 'law', law: 'Root filter: no information lost in the strip ⇔ no root z with 1 < |z| < a', op: roots.map(([re, im]) => '|' + re + (im ? (im > 0 ? '+' : '') + im + 'i' : '') + '| = ' + Math.hypot(re, im).toFixed(4)).join(', ') + ' ; ring (1,' + a + ')' }, { kind: 'decision', op: lost.length ? 'lossy: ' + lost.length + ' root(s) in the ring' : 'lossless' }] };
  }

  // ---------------------------------------------------------------- connector and V-geometry (dossier §06, §07)
  function connector(a, b, h) { a = Number(a); b = Number(b); h = Number(h); const D = (a + b) ** 2 + h ** 2; const P = D === 0 ? 0 : 4 * a * b / D; return { value: P, steps: [{ kind: 'law', law: 'Connector P(a,b,h) = 4ab/((a+b)²+h²), 0 ≤ P ≤ 1', op: 'P(' + a + ',' + b + ',' + h + ') = ' + P.toFixed(4) }] }; }
  function vModel(H, W, h, x) { H = Number(H); W = Number(W); h = Number(h); x = Number(x); const v = h + (2 * H / W) * Math.abs(x); const th = 2 * Math.atan(W / (2 * H)); return { value: { v, angleRad: th, angleDeg: th * 180 / Math.PI }, steps: [{ kind: 'law', law: 'V-model v(x) = h + (2H/W)|x| on |x| ≤ W/2 ; Θ = 2 arctan(W/(2H))', op: 'v(' + x + ') = ' + v.toFixed(4) + ', Θ = ' + (th * 180 / Math.PI).toFixed(2) + '°' }] }; }

  // ---------------------------------------------------------------- question law (Collatz), bounded numeric check only
  function questionLaw(n, limit = 100000) {
    n = B(n); const T = (m) => (m % 2n === 0n ? m / 2n : (3n * m + 1n) / 2n);
    const reaches = (m) => { let k = 0; while (m !== 1n && k < limit) { m = T(m); k++; } return m === 1n ? k : -1; };
    const k1 = reaches(n), m2 = n * 2n + n + 2n, k2 = reaches(m2);
    return { value: { n: S(n), image: S(m2), nReaches: k1 >= 0, imageReaches: k2 >= 0 }, steps: [
      { kind: 'law', law: 'Question law (Collatz bridge): for odd n, if n reaches 1 then n⊗2 = 3n+2 reaches 1', op: 'n⊗2 = ' + S(n) + '·2+' + S(n) + '+2 = ' + S(m2) },
      { kind: 'simulation', op: 'shortcut map T: ' + S(n) + (k1 >= 0 ? ' reaches 1 in ' + k1 + ' steps' : ' not within limit') + ' ; ' + S(m2) + (k2 >= 0 ? ' reaches 1 in ' + k2 + ' steps' : ' not within limit') },
      { kind: 'check', op: 'a single instance is a numerical test, not a proof; collatz_iff_question_law shows the law is equivalent to Collatz itself' }] };
  }

  // ---------------------------------------------------------------- binary formula representation (dossier §05)
  function binaryFormula(n) {
    n = B(n); if (n < 1n) return { value: null, steps: [{ kind: 'check', op: 'n must be ≥ 1' }] };
    const bits = n.toString(2); let x = 1n; const steps = [{ kind: 'law', law: 'D₀(x) = L₀(x,2) = 2x ; D₁(x) = Lₛ(x,1) = 2x+1 (free layer choice, not the guarded fold)', op: S(n) + ' = binary ' + bits }];
    for (const c of bits.slice(1)) { const nx = c === '0' ? 2n * x : x * 1n + x + 1n; steps.push({ kind: 'computation', op: (c === '0' ? 'D₀: ' + S(x) + '·2' : 'D₁: ' + S(x) + '⊗1') + ' = ' + S(nx) }); x = nx; }
    steps.push({ kind: 'check', op: x === n ? 'reconstructs ' + S(n) + ' ✓' : 'mismatch' });
    return { value: { bits, ok: x === n }, steps };
  }

  // ---------------------------------------------------------------- run with two independent routes (definition vs linear realization)
  function runChecked(q0, word) {
    const r = run(q0, word);
    const lin = linearRun(q0, word);
    if (lin) r.steps.push({ kind: 'check', op: 'second route, 5-dim linear realization (Thm 8): output u+s = ' + lin.out + (lin.out === r.value.x ? ' = direct value ✓' : ' ≠ direct value ✗') });
    const n = word.length;
    if (q0[1] === 'C' && B(q0[0]) !== 0n && !word.some(b => B(b) === 0n)) {
      const prod = word.reduce((a, b) => a * B(b), B(q0[0]));
      r.steps.push({ kind: 'check', op: 'third route, Theorem 10 (zero-free word from classical start): value = a·∏b = ' + S(prod) + (S(prod) === r.value.x ? ' ✓' : ' ✗') });
    }
    const rf = resetFull(word);
    if (rf.holds) r.steps.push({ kind: 'law', law: 'Reset Law 1', op: 'this word resets every state; the start state is forgotten (' + rf.witness + ')' });
    r.value.routesAgree = !lin || lin.out === r.value.x;
    r.value.length = n;
    return r;
  }

  const LAWS = {
    run: { fn: runChecked, ref: 'def.guarded_arithmetic', formula: 'T_b(x,C), T_b(x,S) per Definition 1' },
    sMul: { fn: sMul, ref: 'def.shifted_operation', formula: 'x⊗b = xb+x+b' },
    cMul: { fn: cMul, ref: 'def.guarded_arithmetic', formula: 'x·b' },
    probe: { fn: probeLayer, ref: 'thm.one_step_observability', formula: 'q ↦ (val q, val T_1 q) injective' },
    reset: { fn: isReset, ref: 'law.reset_full_carrier', formula: 'Reset Law 1 / Thm 7 / Reset Law 2' },
    atoms: { fn: atoms, ref: 'law.layer_factorization', formula: 'C-atom ⇔ prime ; S-atom ⇔ n+1 prime' },
    assoc: { fn: associativity, ref: 'thm.associativity_classification', formula: 'P_{λ,k} associative ⇔ k = λ²−λ' },
    contrast: { fn: contrast, ref: 'law.interaction_contrast', formula: 'D(x,b) = x+b' },
    growth: { fn: growth, ref: 'thm.growth', formula: 'D(A) = max(r_C+r_J, r_C+2r_S)' },
    ambiguity: { fn: ambiguity, ref: 'thm.ambiguity', formula: 'n = u(2v−1)' },
    genFilter: { fn: genFilter, ref: 'law.generator_filter', formula: '(x+c)^d = A, ≤ d solutions' },
    rootFilter: { fn: rootFilter, ref: 'law.root_filter_lossless', formula: 'lossless ⇔ no root in 1<|z|<a' },
    connector: { fn: connector, ref: 'law.connector', formula: 'P = 4ab/((a+b)²+h²)' },
    vModel: { fn: vModel, ref: 'def.v_model', formula: 'v(x) = h+(2H/W)|x|' },
    questionLaw: { fn: questionLaw, ref: 'law.question_law', formula: 'n odd: n→1 ⇒ 3n+2→1' },
    binary: { fn: binaryFormula, ref: 'prop.binary_generation', formula: 'D₀=2x, D₁=2x+1' },
  };
  return { LAWS, step, run, runChecked, linearRun, resetFull, resetRecurrent, resetDFA, isPrime, factor, rankOf, growth, countMaps, ambiguity, inMonoid, connector };
});
