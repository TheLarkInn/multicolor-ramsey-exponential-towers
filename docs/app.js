'use strict';

const REPO = 'https://github.com/TheLarkInn/multicolor-ramsey-exponential-towers/blob/main/';
const $ = (id) => document.getElementById(id);
const still = matchMedia('(prefers-reduced-motion: reduce)').matches;
const VELLUM = '#F6F1E7';
const INKS = ['#C4341C', '#1F4E9E', '#13705A', '#C98A12', '#6A3D9A'];
const INK_NAMES = ['Vermilion', 'Cobalt', 'Viridian', 'Amber', 'Violet'];
const icon = (n) => `<svg class="icon" aria-hidden="true"><use href="#i-${n}"/></svg>`;
const sub = (s) => s.replace(/_\{([^}]+)\}/g, '<sub>$1</sub>').replace(/_(\d+|[a-z])(?![a-z_])/g, '<sub>$1</sub>');
const fmt = (x) => x.toString().replace(/\B(?=(\d{3})+(?!\d))/g, ',');

/* ---------- mathematics ---------- */

function residueClasses(p, k) {
  const order = (g) => { let x = g, e = 1; while (x !== 1) { x = x * g % p; e++; } return e; };
  let g = 2;
  while (order(g) !== p - 1) g++;
  const c = new Uint8Array(p);
  for (let e = 0, x = 1; e < p - 1; e++) { c[x] = e % k; x = x * g % p; }
  return c;
}

function fromSets(n, sets) {
  const c = new Uint8Array(n);
  for (let d = 1; d < n; d++) {
    const s = Math.min(d, n - d);
    const i = sets.findIndex((S) => S.has(s));
    c[d] = i < 0 ? sets.length : i;
  }
  return c;
}

const K342_HALF = '113313331122233133322113311222122222221222113311223331332221133313000000000000000000000000000000000000000000000000000000000000000000000011331333112223313332211331122212222';
const fromHalf = (n, half) => {
  const c = new Uint8Array(n);
  for (let d = 1; d < n; d++) c[d] = +half[Math.min(d, n - d) - 1];
  return c;
};

const HOSTS = [
  { id: 'K127', n: 127, k: 3, q: 4, d: () => residueClasses(127, 3), title: 'Cubic residues modulo 127',
    note: 'Two vertices get the color of their difference: its class modulo the cubes. Hill and Irving, 1982. It has no one-color K₄, but its neighborhoods contain odd cycles.' },
  { id: 'K241', n: 241, k: 3, q: 5, d: () => residueClasses(241, 3), title: 'Cubic residues modulo 241',
    note: 'The same rule modulo 241. It has no one-color K₅. The best known three-color bound for K₅ is much larger, 454.' },
  { id: 'K101', n: 101, k: 2, q: 6, d: () => residueClasses(101, 2), title: 'Quadratic residues modulo 101',
    note: 'A Paley coloring in two colors with no one-color K₆. The order 101 goes back to Kalbfleisch, 1965.' },
  { id: 'K70', n: 70, k: 3, q: 4, d: () => fromSets(70, [new Set([1, 3, 4, 6, 8, 11, 15, 22, 23, 27, 30]), new Set([7, 10, 14, 17, 20, 26, 29, 31, 32, 33, 34, 35])]), title: 'A locally bipartite coloring of order 70',
    note: 'Every neighborhood splits into two sides with no edge inside a side. This is the starting point of the 5M − 2 tower.' },
  { id: 'K342', n: 342, k: 4, q: 4, d: () => fromHalf(342, K342_HALF), title: 'A locally bipartite coloring of order 342',
    note: 'Found by a solver. The 5M − 2 lift of the coloring of order 70 has 348 vertices and replaced it.' }
];

const chung = [1n, 2n, 5n, 16n];
while (chung.length < 16) chung.push(3n * chung[chung.length - 1] + chung[chung.length - 3]);
const L = (k) => k === 1 ? 3n : k === 2 ? 13n : (139n * 5n ** BigInt(k - 3) + 1n) / 2n;
const M4 = (k) => 5n ** BigInt(k % 3) * 127n ** BigInt(Math.floor(k / 3));
const M5 = (k) => 241n ** BigInt(Math.floor(k / 3)) * [1n, 4n, 37n][k % 3];
const step5 = (k) => 127n * 5n ** BigInt(k - 3);
function best4(k) {
  if (k === 4) return 635n;
  let b = 0n;
  for (let a = 0; a * 3 <= k; a++) for (let c = 0; a * 3 + c * 2 <= k; c++) {
    const r = k - 3 * a - 2 * c;
    const v = (253n ** BigInt(a) * 33n ** BigInt(c) * 5n ** BigInt(r) + 1n) / 2n;
    if (v > b) b = v;
  }
  return b;
}
const BEST3 = { 2: 5n, 3: 16n, 4: 50n, 5: 161n, 6: 537n, 7: 1697n, 8: 5287n, 9: 17804n };

/* neighbors of the hub in one color, their adjacency, and either a bipartition or a shortest odd cycle */
function neighborhood(d, n, hub, c) {
  const vs = [];
  for (let x = 1; x < n; x++) if (d[x] === c) vs.push((hub + x) % n);
  vs.sort((a, b) => a - b);
  const adj = vs.map((u) => vs.map((v, j) => (u !== v && d[(v - u + n) % n] === c ? j : -1)).filter((j) => j >= 0));
  const side = new Int8Array(vs.length).fill(-1);
  let bip = true;
  for (let s = 0; s < vs.length && bip; s++) {
    if (side[s] >= 0) continue;
    side[s] = 0;
    const q = [s];
    for (let i = 0; i < q.length && bip; i++) for (const v of adj[q[i]]) {
      if (side[v] < 0) { side[v] = 1 - side[q[i]]; q.push(v); } else if (side[v] === side[q[i]]) bip = false;
    }
  }
  return { vs, adj, side, bip, edges: adj.reduce((s, a) => s + a.length, 0) / 2 };
}

function shortestOddCycle(adj) {
  let best = null;
  const m = adj.length;
  for (let r = 0; r < m; r++) {
    const dist = new Int16Array(m).fill(-1), par = new Int16Array(m).fill(-1), q = [r];
    dist[r] = 0;
    for (let i = 0; i < q.length; i++) {
      const u = q[i];
      if (best && 2 * dist[u] + 1 >= best.length) break;
      for (const v of adj[u]) {
        if (dist[v] < 0) { dist[v] = dist[u] + 1; par[v] = u; q.push(v); }
        else if (dist[v] === dist[u]) {
          const up = (x) => { const p = []; while (x >= 0) { p.push(x); x = par[x]; } return p; };
          const cyc = [...up(u).reverse(), ...up(v).slice(0, -1)];
          if (!best || cyc.length < best.length) best = cyc;
          i = q.length;
          break;
        }
      }
    }
  }
  return best;
}

/* counts K_{q-1} and looks for K_q in color c with least vertex u */
function cliquesFrom(rows, W, u, q, out) {
  const rec = (cand, need) => {
    for (let w = 0; w < W; w++) {
      let b = cand[w];
      while (b) {
        const t = b & -b, v = w * 32 + 31 - Math.clz32(t);
        b ^= t;
        if (need === 1) { out.top++; return true; }
        if (need === 2) out.sub++;
        const nx = new Uint32Array(W), r = rows[v];
        let any = 0;
        for (let x = w; x < W; x++) { nx[x] = cand[x] & r[x]; }
        nx[w] &= ~((t - 1) | t);
        for (let x = w; x < W; x++) any |= nx[x];
        if (any && rec(nx, need - 1)) return true;
      }
    }
    return false;
  };
  const start = new Uint32Array(W);
  for (let x = 0; x < W; x++) start[x] = rows[u][x];
  for (let v = 0; v <= u; v++) start[v >> 5] &= ~(1 << (v & 31));
  return rec(start, q - 1);
}

/* ---------- drawing helpers ---------- */

function fit(cv, draw) {
  const run = () => {
    const w = cv.clientWidth, h = cv.clientHeight;
    if (!w || !h) return;
    const r = Math.min(devicePixelRatio || 1, 2);
    if (cv.width !== Math.round(w * r) || cv.height !== Math.round(h * r)) { cv.width = Math.round(w * r); cv.height = Math.round(h * r); }
    const g = cv.getContext('2d');
    g.setTransform(r, 0, 0, r, 0, 0);
    draw(g, w, h, r);
  };
  new ResizeObserver(run).observe(cv);
  return run;
}
const ringPoint = (i, n, cx, cy, R) => { const a = 2 * Math.PI * i / n - Math.PI / 2; return [cx + R * Math.cos(a), cy + R * Math.sin(a)]; };
const dot = (g, x, y, r, fill, line) => { g.beginPath(); g.arc(x, y, r, 0, 7); if (fill) { g.fillStyle = fill; g.fill(); } if (line) { g.strokeStyle = line; g.stroke(); } };

function printPlate(n, d, c, size, ratio, ink, alpha, width) {
  const cv = document.createElement('canvas');
  cv.width = cv.height = Math.round(size * ratio);
  const g = cv.getContext('2d');
  g.scale(ratio, ratio);
  g.strokeStyle = ink;
  g.globalAlpha = alpha;
  g.lineWidth = width;
  const R = size / 2 - 7;
  g.beginPath();
  let batch = 0;
  for (let u = 0; u < n; u++) for (let v = u + 1; v < n; v++) {
    if (d[v - u] !== c) continue;
    g.moveTo(...ringPoint(u, n, size / 2, size / 2, R));
    g.lineTo(...ringPoint(v, n, size / 2, size / 2, R));
    if (++batch % 12 === 0) { g.stroke(); g.beginPath(); }
  }
  g.stroke();
  return cv;
}

/* ---------- hero ---------- */

(function separation() {
  const cv = $('separation'), pull = $('pull');
  const d = residueClasses(127, 3);
  const REST = pull.value / 100;
  let t = still ? REST : 0.06, plates = null, key = '';
  const draw = fit(cv, (g, w, h, r) => {
    const size = Math.min(w, h) * 0.97;
    if (key !== `${size}|${r}`) {
      key = `${size}|${r}`;
      plates = [0, 1, 2].map((c) => printPlate(127, d, c, size, r, INKS[c], Math.min(0.3, 0.3 * size / 760), 0.62));
    }
    g.globalCompositeOperation = 'source-over';
    g.fillStyle = VELLUM;
    g.fillRect(0, 0, w, h);
    g.globalCompositeOperation = 'multiply';
    const s = 1 - 0.49 * t, half = size / 2;
    const away = [[-0.255, -0.24], [0.255, -0.24], [0, 0.25]];
    for (let c = 0; c < 3; c++) {
      const cx = w / 2 + away[c][0] * w * t, cy = h / 2 + away[c][1] * h * t, S = size * s;
      g.drawImage(plates[c], cx - S / 2, cy - S / 2, S, S);
      g.strokeStyle = INKS[c];
      g.lineWidth = 1;
      for (const [sx, sy] of [[-1, -1], [1, -1], [-1, 1], [1, 1]]) {
        const x = cx + sx * half * s * 0.93, y = cy + sy * half * s * 0.93;
        g.beginPath();
        g.moveTo(x - 9, y); g.lineTo(x + 9, y); g.moveTo(x, y - 9); g.lineTo(x, y + 9);
        g.stroke();
        g.beginPath(); g.arc(x, y, 5, 0, 7); g.stroke();
      }
    }
    g.globalCompositeOperation = 'source-over';
  });
  let auto = 0;
  if (!still) {
    const t0 = performance.now(), from = t;
    const tick = (now) => {
      const x = Math.min(1, Math.max(0, (now - t0 - 350) / 2100));
      t = from + (REST - from) * (x === 1 ? 1 : 1 - Math.pow(2, -10 * x));
      draw();
      if (x < 1) auto = requestAnimationFrame(tick);
    };
    auto = requestAnimationFrame(tick);
  }
  pull.addEventListener('input', () => { cancelAnimationFrame(auto); t = pull.value / 100; draw(); });
})();

/* ---------- coloring explorer ---------- */

(function hosts() {
  const ring = $('host-ring'), nb = $('host-nbhd');
  let H = HOSTS[0], c = 0, hub = 0, token = 0;
  const cache = new Map();
  const dist = (h) => (h.table ||= h.d());
  let geo = null;

  const drawRing = fit(ring, (g, w, h, r) => {
    const d = dist(H), n = H.n, size = Math.min(w, h), R = size / 2 - 7;
    const key = `${H.id}|${c}|${Math.round(size)}|${r}`;
    if (!cache.has(key)) {
      if (cache.size > 24) cache.clear();
      cache.set(key, printPlate(n, d, c, size, r, INKS[c], n > 300 ? 0.085 : n > 200 ? 0.13 : n > 100 ? 0.24 : 0.36, 0.6));
    }
    g.clearRect(0, 0, w, h);
    const ox = (w - size) / 2, oy = (h - size) / 2, cx = w / 2, cy = h / 2;
    geo = { cx, cy, n };
    g.drawImage(cache.get(key), ox, oy, size, size);
    const [hx, hy] = ringPoint(hub, n, cx, cy, R);
    g.strokeStyle = INKS[c];
    g.lineWidth = n > 200 ? 0.9 : 1.3;
    g.beginPath();
    for (let v = 0; v < n; v++) if (v !== hub && d[(v - hub + n) % n] === c) { g.moveTo(hx, hy); g.lineTo(...ringPoint(v, n, cx, cy, R)); }
    g.stroke();
    const pr = n > 300 ? 1.5 : n > 200 ? 1.9 : n > 100 ? 2.6 : 3.4;
    for (let v = 0; v < n; v++) {
      const on = v !== hub && d[(v - hub + n) % n] === c, [x, y] = ringPoint(v, n, cx, cy, R);
      g.lineWidth = 1;
      dot(g, x, y, on ? pr * 1.35 : pr * 0.8, on ? INKS[c] : '#8d8571');
    }
    dot(g, hx, hy, 6.5, '#1B1F3B');
    dot(g, hx, hy, 2.4, VELLUM);
  });

  let N = null, odd = null;
  const drawNb = fit(nb, (g, w, h) => {
    g.clearRect(0, 0, w, h);
    if (!N) return;
    const { vs, adj, side, bip } = N, m = vs.length, P = [];
    g.lineWidth = m > 60 ? 0.6 : 0.9;
    if (bip) {
      const cols = [[], []], lone = [];
      for (let i = 0; i < m; i++) (adj[i].length ? cols[side[i]] : lone).push(i);
      const top = 16, bot = h - (lone.length ? 40 : 16);
      cols.forEach((col, s) => col.forEach((i, j) => {
        const f = col.length > 1 ? j / (col.length - 1) : 0.5;
        const bow = Math.sin(Math.PI * f) * w * 0.09;
        P[i] = [s ? w * 0.84 + bow : w * 0.16 - bow, top + f * (bot - top)];
      }));
      lone.forEach((i, j) => { P[i] = [w * (0.1 + 0.8 * (lone.length > 1 ? j / (lone.length - 1) : 0.5)), h - 12]; });
    } else for (let i = 0; i < m; i++) P[i] = ringPoint(i, m, w / 2, h / 2, Math.min(w, h) / 2 - 12);
    g.strokeStyle = INKS[c];
    g.globalAlpha = bip ? 0.55 : 0.22;
    g.beginPath();
    for (let i = 0; i < m; i++) for (const j of adj[i]) if (j > i) { g.moveTo(...P[i]); g.lineTo(...P[j]); }
    g.stroke();
    g.globalAlpha = 1;
    if (!bip && odd) {
      g.lineWidth = 3;
      g.strokeStyle = '#1B1F3B';
      g.beginPath();
      odd.forEach((i, j) => (j ? g.lineTo(...P[i]) : g.moveTo(...P[i])));
      g.closePath();
      g.stroke();
    }
    const pr = m > 60 ? 2.6 : 4;
    for (let i = 0; i < m; i++) {
      g.lineWidth = 1.3;
      const hot = !bip && odd && odd.includes(i);
      if (bip && side[i] && adj[i].length) dot(g, ...P[i], pr, VELLUM, INKS[c]);
      else dot(g, ...P[i], hot ? pr * 1.6 : pr, hot ? '#1B1F3B' : INKS[c]);
    }
  });

  function look() {
    const d = dist(H);
    N = neighborhood(d, H.n, hub, c);
    odd = N.bip ? null : shortestOddCycle(N.adj);
    const deg = N.vs.length;
    $('host-read').textContent = `Vertex ${hub} has ${deg} ${INK_NAMES[c].toLowerCase()} neighbors, with ${N.edges} ${INK_NAMES[c].toLowerCase()} edges among them. ` +
      (N.bip ? 'They split into two sides, drawn filled and open.' : `They contain a cycle of length ${odd.length}, drawn in black. With the vertex as hub it is a wheel on ${odd.length + 1} vertices.`);
    drawRing(); drawNb();
  }
  function inks() {
    $('host-inks').innerHTML = Array.from({ length: H.k }, (_, i) =>
      `<button type="button" class="ink" style="--c:${INKS[i]}" data-c="${i}" aria-pressed="${i === c}"><i></i>${INK_NAMES[i]}</button>`).join('');
  }
  function pick(h) {
    token++;
    H = h; c = 0; hub = 0;
    $('host-title').textContent = h.title;
    $('host-note').textContent = h.note;
    $('host-result').textContent = '';
    $('run-clique').innerHTML = `Check for a one-color K<sub>${h.q}</sub>`;
    $('run-clique').disabled = $('run-bip').disabled = false;
    inks(); look();
  }
  $('host-tabs').insertAdjacentHTML('beforeend', HOSTS.map((h, i) =>
    `<label><input type="radio" name="host" value="${i}"${i ? '' : ' checked'}><span>K<sub>${h.n}</sub></span></label>`).join(''));
  $('host-tabs').addEventListener('change', (e) => pick(HOSTS[+e.target.value]));
  $('host-inks').addEventListener('click', (e) => {
    const b = e.target.closest('button');
    if (!b) return;
    c = +b.dataset.c; inks(); look();
    $('host-inks').querySelector(`[data-c="${c}"]`).focus();
  });
  const point = (e) => {
    const b = ring.getBoundingClientRect();
    const a = Math.atan2(e.clientY - b.top - geo.cy, e.clientX - b.left - geo.cx) + Math.PI / 2;
    const v = ((Math.round(a / (2 * Math.PI) * H.n) % H.n) + H.n) % H.n;
    if (v !== hub) { hub = v; look(); }
  };
  ring.addEventListener('pointerdown', point);
  ring.addEventListener('pointermove', (e) => { if (e.buttons) point(e); });
  ring.addEventListener('keydown', (e) => {
    const s = { ArrowRight: 1, ArrowDown: 1, ArrowLeft: -1, ArrowUp: -1 }[e.key];
    if (s) { e.preventDefault(); hub = (hub + s + H.n) % H.n; look(); }
  });

  function sweep(work, done) {
    const mine = ++token, out = $('host-result'), n = H.n, k = H.k, t0 = performance.now();
    $('run-clique').disabled = $('run-bip').disabled = true;
    let i = 0;
    const slice = () => {
      if (mine !== token) return;
      const s = performance.now();
      while (i < n * k && performance.now() - s < 24) { if (work(i % n, Math.floor(i / n)) === false) { i = Infinity; break; } i++; }
      if (i < n * k) { out.textContent = `Checked ${fmt(i)} of ${fmt(n * k)} vertex and color pairs.`; setTimeout(slice); return; }
      out.innerHTML = done(Math.max(1, Math.round(performance.now() - t0)));
      $('run-clique').disabled = $('run-bip').disabled = false;
    };
    slice();
  }
  $('run-clique').addEventListener('click', () => {
    const d = dist(H), { n, k, q } = H, W = Math.ceil(n / 32), tally = { sub: 0, top: 0 };
    const rows = Array.from({ length: k }, (_, col) => Array.from({ length: n }, (_, u) => {
      const r = new Uint32Array(W);
      for (let v = 0; v < n; v++) if (v !== u && d[(v - u + n) % n] === col) r[v >> 5] |= 1 << (v & 31);
      return r;
    }));
    sweep((u, col) => !cliquesFrom(rows[col], W, u, q, tally), (ms) => tally.top
      ? `<span class="no">${icon('fail')}A one-color K${q} exists.</span>`
      : `<span class="ok">${icon('pass')}No one-color K<sub>${q}</sub>.</span> The search met ${fmt(tally.sub)} one-color copies of K<sub>${q - 1}</sub>, and none extends. ${fmt(n * (n - 1) / 2)} edges, ${ms} ms.`);
  });
  $('run-bip').addEventListener('click', () => {
    const d = dist(H), { n, k } = H;
    let bad = null;
    sweep((u, col) => { const x = neighborhood(d, n, u, col); if (!x.bip) { bad = { u, col, len: shortestOddCycle(x.adj).length }; return false; } }, (ms) => bad
      ? `<span class="no">${icon('fail')}Not locally bipartite.</span> The ${INK_NAMES[bad.col].toLowerCase()} neighborhood of vertex ${bad.u} contains a cycle of length ${bad.len}, so the color class contains the wheel W<sub>${bad.len + 1}</sub>. ${ms} ms.`
      : `<span class="ok">${icon('pass')}Every neighborhood is bipartite.</span> All ${fmt(n * k)} were two-colored. No color contains K₄, W₆, W₈ or any larger even-order wheel. ${ms} ms.`);
  });
  pick(HOSTS[0]);
})();

/* ---------- growth ---------- */

(function growth() {
  const S = [
    { g: 0, name: 'Lift 5M − 2, order 70 at three colors', f: (k) => L(k), from: 2, ink: '#FF8A6B', w: 3.2 },
    { g: 0, name: 'Products of a triangle, 3ᵏ', src: 'Li, Kashima and Mao 2026', f: (k) => 3n ** BigInt(k), from: 2, ink: '#FF8A6B', dash: true },
    { g: 1, name: 'Powers of 127 with 5M steps', src: 'Hill and Irving’s coloring, iterated by products', f: M4, from: 3, ink: '#FFC861', w: 3.2 },
    { g: 1, name: 'Step 5M alone from order 127', f: step5, from: 3, ink: '#FFC861', w: 1.2 },
    { g: 1, name: 'Best known', src: 'Rowley’s product 2017; Beisel 2026 at four colors', f: best4, from: 2, ink: '#FFC861', dash: true },
    { g: 2, name: 'Chung’s recursion, 3.104ᵏ', src: 'Chung 1973', f: (k) => chung[k], from: 2, ink: '#8FD8BE', w: 3.2 },
    { g: 2, name: 'Best known', src: 'Survey Table XIa, up to nine colors', f: (k) => BEST3[k], from: 2, to: 9, ink: '#8FD8BE', dash: true }
  ];
  const G = ['Locally bipartite: no even-order wheel in one color', 'No K₄ in one color', 'No triangle in one color'];
  const cv = $('growth'), sl = $('lad-k');
  const lg = (b) => { const s = b.toString(); return s.length - 1 + Math.log10(+('0.' + s.slice(0, 15)) * 10); };
  const draw = fit(cv, (g, w, h) => {
    const k0 = +sl.value, l = 46, r = 14, t = 12, b = 34, X = (k) => l + (k - 2) / 10 * (w - l - r), Y = (v) => h - b - v / 10 * (h - t - b);
    g.clearRect(0, 0, w, h);
    g.font = '13px "IBM Plex Mono", monospace';
    g.lineWidth = 1;
    for (let e = 0; e <= 10; e++) {
      g.strokeStyle = 'rgba(244,238,223,.16)';
      g.beginPath(); g.moveTo(l, Y(e)); g.lineTo(w - r, Y(e)); g.stroke();
      g.fillStyle = '#C9D6EE'; g.textAlign = 'right'; g.textBaseline = 'middle';
      if (e % 3 === 0) g.fillText(['1', '10³', '10⁶', '10⁹'][e / 3], l - 9, Y(e));
    }
    g.textAlign = 'center'; g.textBaseline = 'top';
    for (let k = 2; k <= 12; k++) { g.fillStyle = k === k0 ? '#F4EEDF' : '#C9D6EE'; g.fillText(k, X(k), h - b + 11); }
    g.strokeStyle = 'rgba(244,238,223,.6)';
    g.beginPath(); g.moveTo(X(k0), t); g.lineTo(X(k0), h - b); g.stroke();
    for (const s of S) {
      const pts = [];
      for (let k = s.from; k <= (s.to || 12); k++) pts.push([X(k), Y(lg(s.f(k))), k]);
      g.strokeStyle = s.ink; g.lineWidth = s.w || 1.7; g.lineJoin = 'round';
      g.setLineDash(s.dash ? [7, 5] : []);
      g.beginPath(); pts.forEach((p, i) => (i ? g.lineTo(p[0], p[1]) : g.moveTo(p[0], p[1]))); g.stroke();
      g.setLineDash([]);
      for (const p of pts) if (p[2] === k0) { g.lineWidth = 2; dot(g, p[0], p[1], 5, '#16315F', s.ink); }
    }
  });
  function table() {
    const k = +sl.value;
    $('lad-k-out').textContent = k;
    $('lad-table').innerHTML = G.map((t, i) => `<p class="lad-group">${t}</p>` + S.filter((s) => s.g === i).map((s) => {
      const v = k >= s.from && k <= (s.to || 12) ? fmt(s.f(k)) : 'not listed';
      return `<div class="lad-row"><svg viewBox="0 0 30 12" aria-hidden="true"><path d="M1 6h28" fill="none" stroke="${s.ink}" stroke-width="${s.w || 1.7}"${s.dash ? ' stroke-dasharray="6 4"' : ''}/></svg><span>${s.name}</span><b>${v}</b>${s.src ? `<small>${s.src}</small>` : ''}</div>`;
    }).join('')).join('');
    draw();
  }
  sl.addEventListener('input', table);
  cv.addEventListener('pointermove', (e) => {
    const b = cv.getBoundingClientRect(), k = Math.round((e.clientX - b.left - 46) / (b.width - 60) * 10) + 2;
    if (k >= 2 && k <= 12 && k !== +sl.value) { sl.value = k; table(); }
  });
  table();
})();

/* ---------- books ---------- */

(function books() {
  const FIELDS = [[1, 5, 1], [2, 3, 2], [3, 13, 1], [5, 17, 1], [6, 5, 2], [8, 29, 1], [9, 37, 1], [11, 41, 1], [14, 7, 2], [17, 61, 1], [21, 73, 1], [24, 89, 1], [29, 101, 1], [33, 11, 2], [38, 137, 1], [44, 157, 1], [48, 181, 1], [56, 197, 1], [64, 229, 1]];
  const PRIMES = [[284, 257], [320, 281], [356, 317], [400, 353], [452, 397], [512, 449], [580, 509], [656, 577], [736, 653], [832, 733], [944, 829], [1040, 941]];
  function choose(n) {
    if (n <= 64) { const f = FIELDS.find((x) => n <= x[0]); return { p: f[1], e: f[2], q: f[1] ** f[2], r: 0, order: f[1] ** f[2] }; }
    let r = 0;
    while (4 * n >= 260 * 4 ** (r + 1)) r++;
    const q = PRIMES.find((x) => 4 * n < x[0] * 4 ** r)[1];
    return { p: q, e: 1, q, r, order: q * 4 ** r };
  }
  function primePower(limit) {
    for (let q = limit; q > 4; q--) {
      if (q % 4 !== 1) continue;
      let p = q;
      for (let i = 3; i * i <= q; i += 2) if (q % i === 0) { p = i; break; }
      let x = q;
      while (x % p === 0) x /= p;
      if (x === 1) return q;
    }
    return 5;
  }
  function field(p, e) {
    const q = p ** e, sq = new Uint8Array(q);
    let nr = 2;
    if (e === 1) for (let x = 1; x < q; x++) sq[x * x % q] = 1;
    else {
      const s = new Set(); for (let i = 1; i < p; i++) s.add(i * i % p);
      while (s.has(nr)) nr++;
      for (let x = 1; x < q; x++) { const a = x % p, b = Math.floor(x / p); sq[(a * a + nr * b * b) % p + p * (2 * a * b % p)] = 1; }
    }
    const sub = e === 1 ? (u, v) => (v - u + q) % q : (u, v) => (v % p - u % p + p) % p + p * ((Math.floor(v / p) - Math.floor(u / p) + p) % p);
    return { q, col: (u, v) => (sq[sub(u, v)] ? 0 : 1) };
  }
  let F = null, C = null, edge = [0, 1], common = [], shown = '';
  const commons = (u, v) => { const c = F.col(u, v), o = []; for (let w = 0; w < F.q; w++) if (w !== u && w !== v && F.col(u, w) === c && F.col(v, w) === c) o.push(w); return o; };
  const draw = fit($('paley'), (g, w, h) => {
    if (!F) return;
    const q = F.q, R = Math.min(w, h) / 2 - 10, P = (i) => ringPoint(i, q, w / 2, h / 2, R), [u, v] = edge, c = F.col(u, v);
    g.clearRect(0, 0, w, h);
    if (q <= 130) {
      g.lineWidth = 0.55;
      for (const k of [0, 1]) {
        g.strokeStyle = INKS[k]; g.globalAlpha = q > 60 ? 0.11 : 0.22; g.beginPath();
        for (let a = 0; a < q; a++) for (let b = a + 1; b < q; b++) if (F.col(a, b) === k) { g.moveTo(...P(a)); g.lineTo(...P(b)); }
        g.stroke();
      }
      g.globalAlpha = 1;
    }
    g.strokeStyle = INKS[c]; g.lineWidth = q > 200 ? 0.9 : 1.4;
    g.beginPath();
    for (const x of common) { g.moveTo(...P(u)); g.lineTo(...P(x)); g.lineTo(...P(v)); }
    g.stroke();
    g.lineWidth = 4.5; g.strokeStyle = '#1B1F3B';
    g.beginPath(); g.moveTo(...P(u)); g.lineTo(...P(v)); g.stroke();
    for (let i = 0; i < q; i++) dot(g, ...P(i), q > 300 ? 1.2 : 2, '#8d8571');
    for (const x of common) dot(g, ...P(x), q > 300 ? 2.6 : 4.4, INKS[c]);
    dot(g, ...P(u), 7, '#1B1F3B'); dot(g, ...P(v), 7, '#1B1F3B');
  });
  function audit() {
    const q = F.q;
    if (q > 260) return `Checked on the edge shown. The proof covers all ${fmt(q * (q - 1) / 2)} edges by the field identity.`;
    let lo = q, hi = 0;
    for (let v = 1; v < q; v++) { const m = commons(0, v).length; lo = Math.min(lo, m); hi = Math.max(hi, m); }
    return `All ${fmt(q - 1)} edges at one vertex were counted: every one has ${lo === hi ? lo : `${lo} to ${hi}`} common neighbors in its color. Translation carries this to every edge.`;
  }
  function pickEdge() {
    common = commons(...edge);
    $('bk-result').innerHTML = `The marked edge is ${INK_NAMES[F.col(...edge)].toLowerCase()} and has ${common.length} common ${INK_NAMES[F.col(...edge)].toLowerCase()} neighbors. ${F.audit}`;
    draw();
  }
  function calc() {
    const n = Math.min(1e6, Math.max(1, Math.round(+$('bk-n-num').value || 1))), k = +$('bk-k').value;
    $('bk-k-out').textContent = k;
    C = choose(n);
    const two = BigInt(Math.floor(7 * n / 2)), f = k === 2 ? 1n : chung[k - 2], pp = primePower(4 * n + 1);
    const lam = (C.q - 5) / 4;
    const colr = C.r ? `H₄${C.r > 1 ? `<sup>⊗${C.r}</sup>` : ''} ⊗ Paley, field of ${fmt(C.q)}` : `Paley, field of ${C.e > 1 ? `${C.p}<sup>${C.e}</sup> = ` : ''}${fmt(C.q)}`;
    $('bk-calc').innerHTML = [
      ['Coloring chosen in the proof', colr],
      ['Its order', fmt(C.order)],
      [C.r ? 'Common neighbors in the Paley factor' : `Common neighbors, fewer than ${fmt(n)}`, fmt(lam)],
      ['Two colors', `R(B<sub>${fmt(n)}</sub>, B<sub>${fmt(n)}</sub>) ≥ ${fmt(two + 1n)}`],
      [k === 2 ? 'Formal bound' : `Formal bound, ${k} colors: ${fmt(f)} × ${fmt(two)} + 1`, fmt(f * two + 1n), 'big'],
      [`With the largest field up to 4n + 1, of ${fmt(pp)} elements`, fmt(f * BigInt(pp) + 1n)]
    ].map(([a, b, c]) => `<div${c ? ` class="${c}"` : ''}><dt>${a}</dt><dd>${b}</dd></div>`).join('');
    if (shown !== `${C.p}^${C.e}`) { shown = `${C.p}^${C.e}`; F = field(C.p, C.e); F.audit = audit(); edge = [0, 1]; pickEdge(); }
  }
  $('bk-n').addEventListener('input', () => { $('bk-n-num').value = $('bk-n').value; calc(); });
  $('bk-n-num').addEventListener('input', () => { $('bk-n').value = Math.min(200, +$('bk-n-num').value || 1); calc(); });
  $('bk-n-num').addEventListener('change', () => { $('bk-n-num').value = Math.min(1e6, Math.max(1, Math.round(+$('bk-n-num').value || 1))); calc(); });
  $('bk-k').addEventListener('input', calc);
  $('bk-edge').addEventListener('click', () => { const u = Math.floor(Math.random() * F.q); edge = [u, (u + 1 + Math.floor(Math.random() * (F.q - 1))) % F.q]; pickEdge(); });
  calc();
})();

/* ---------- stepping up ---------- */

(function stepping() {
  const A = '#FFC861', B = '#FF9C82', CREAM = '#F4EEDF';
  const hb = (x) => 31 - Math.clz32(x), pent = (a, b) => ((Math.abs(a - b) % 5 === 1 || Math.abs(a - b) === 4) ? 0 : 1);
  const color = (x, y, z) => { const a = hb(x ^ y), b = hb(y ^ z); return 2 * pent(a, b) + (a > b ? 1 : 0); };
  let T = [5, 12, 24], turn = 0;
  const sorted = () => [...T].sort((a, b) => a - b);
  const bits = (x) => x.toString(2).padStart(5, '0');
  let geo = null;
  const drawTree = fit($('tree'), (g, w, h) => {
    const pad = 16, top = 18, bot = h - 40, X = (lev, i) => pad + ((i + 0.5) * 2 ** lev) / 32 * (w - 2 * pad), Y = (lev) => bot - lev / 5 * (bot - top);
    geo = { pad, w };
    g.clearRect(0, 0, w, h);
    g.strokeStyle = 'rgba(244,238,223,.3)'; g.lineWidth = 1;
    g.beginPath();
    for (let lev = 0; lev < 5; lev++) for (let i = 0; i < 2 ** (5 - lev); i++) { g.moveTo(X(lev, i), Y(lev)); g.lineTo(X(lev + 1, i >> 1), Y(lev + 1)); }
    g.stroke();
    const [x, y, z] = sorted(), a = hb(x ^ y), b = hb(y ^ z), ink = [A, B][pent(a, b)];
    const path = (v, upto) => { g.beginPath(); g.moveTo(X(0, v), Y(0)); for (let lev = 1; lev <= upto; lev++) g.lineTo(X(lev, v >> lev), Y(lev)); g.stroke(); };
    g.strokeStyle = ink; g.lineWidth = 3;
    path(x, a + 1); path(y, Math.max(a, b) + 1); path(z, b + 1);
    for (let i = 0; i < 32; i++) dot(g, X(0, i), Y(0), T.includes(i) ? 6 : 2.3, T.includes(i) ? CREAM : 'rgba(244,238,223,.65)');
    g.font = '500 13px "IBM Plex Mono", monospace'; g.textAlign = 'center';
    const seen = [];
    for (const [v, nm] of [[x, 'x'], [y, 'y'], [z, 'z']]) {
      let px = Math.min(w - 26, Math.max(26, X(0, v)));
      const row = seen.some((s) => Math.abs(s - px) < 50) ? 1 : 0;
      seen.push(px);
      g.fillStyle = CREAM; g.textBaseline = 'top';
      g.fillText(w < 520 ? nm : bits(v), px, Y(0) + 11 + row * 14);
    }
    for (const [lev, v, nm] of [[a, x, 'a'], [b, z, 'b']]) {
      const px = X(lev + 1, v >> (lev + 1)), py = Y(lev + 1);
      dot(g, px, py, 12, '#0E4338', ink);
      g.fillStyle = CREAM; g.textBaseline = 'middle'; g.fillText(lev, px, py + 1);
    }
  });
  const drawPent = fit($('pent'), (g, w, h) => {
    const R = Math.min(w, h) / 2 - 20, P = (i) => ringPoint(i, 5, w / 2, h / 2 + 6, R), [x, y, z] = sorted(), a = hb(x ^ y), b = hb(y ^ z);
    g.clearRect(0, 0, w, h);
    for (let i = 0; i < 5; i++) for (let j = i + 1; j < 5; j++) {
      const on = (i === a && j === b) || (i === b && j === a);
      g.strokeStyle = [A, B][pent(i, j)]; g.globalAlpha = on ? 1 : 0.4; g.lineWidth = on ? 5 : 1.6;
      g.beginPath(); g.moveTo(...P(i)); g.lineTo(...P(j)); g.stroke();
    }
    g.globalAlpha = 1; g.lineWidth = 1.5;
    g.font = '500 14px "IBM Plex Mono", monospace'; g.textAlign = 'center'; g.textBaseline = 'middle';
    for (let i = 0; i < 5; i++) { const on = i === a || i === b; dot(g, ...P(i), 13, on ? CREAM : '#0E4338', CREAM); g.fillStyle = on ? '#0E4338' : CREAM; const p = P(i); g.fillText(i, p[0], p[1] + 1); }
  });
  function show() {
    const [x, y, z] = sorted(), a = hb(x ^ y), b = hb(y ^ z);
    $('step-read').textContent = `x = ${bits(x)}, y = ${bits(y)}, z = ${bits(z)}. The first pair branches at bit ${a}, the second at bit ${b}. In the pentagon that pair is ${['amber', 'coral'][pent(a, b)]}, and the first position is the ${a > b ? 'higher' : 'lower'} one. The triple gets color ${color(x, y, z) + 1} of 4.`;
    drawTree(); drawPent();
  }
  $('tree').addEventListener('pointerdown', (e) => {
    const b = $('tree').getBoundingClientRect(), i = Math.min(31, Math.max(0, Math.floor((e.clientX - b.left - geo.pad) / (geo.w - 2 * geo.pad) * 32)));
    if (T.includes(i)) return;
    T[turn] = i; turn = (turn + 1) % 3; show();
  });
  $('step-next').addEventListener('click', () => { const s = new Set(); while (s.size < 3) s.add(Math.floor(Math.random() * 32)); T = [...s]; show(); });
  $('step-check').addEventListener('click', () => {
    const t0 = performance.now(), cnt = [0, 0, 0, 0];
    let quads = 0, bad = 0;
    for (let x = 0; x < 32; x++) for (let y = x + 1; y < 32; y++) for (let z = y + 1; z < 32; z++) {
      const c = color(x, y, z);
      cnt[c]++;
      for (let w = z + 1; w < 32; w++) { quads++; if (color(x, y, w) === c && color(x, z, w) === c && color(y, z, w) === c) bad++; }
    }
    const ms = Math.max(1, Math.round(performance.now() - t0));
    $('step-result').innerHTML = bad ? `<span class="no">${icon('fail')}${bad} quadruples are one-color.</span>`
      : `<span class="ok">${icon('pass')}No quadruple has all four triples in one color.</span> ${fmt(quads)} quadruples of the 4,960 triples, which split ${cnt.map(fmt).join(', ')} by color. ${ms} ms.`;
  });
  function tower() {
    const k = +$('tw-k').value;
    $('tw-k-out').textContent = k;
    const row = (q, e, how, from) => {
      if (k < from) return `<div class="tw-row"><span>R<sub>${2 * k}</sub>(${q}; 3)</span><span>starts at k = ${from}</span><span></span></div>`;
      const digits = Math.floor(Number(e) * Math.log10(2)) + 1;
      const v = e <= 40n ? `2<sup>${fmt(e)}</sup> + 1 = ${fmt(2n ** e + 1n)}` : `2<sup>${fmt(e)}</sup> + 1`;
      return `<div class="tw-row"><span>R<sub>${2 * k}</sub>(${q}; 3) ≥</span><span>${v}</span><span>${e <= 40n ? how : `${fmt(digits)} digits. ${how}`}</span></div>`;
    };
    $('tw-table').innerHTML = row(4, chung[k], 'From Chung’s recursion.', 1) + row(5, M4(k), 'From the K₄-free tower.', 3) + row(6, M5(k), 'From the K₅-free tower.', 1);
  }
  $('tw-k').addEventListener('input', tower);
  show(); tower();
})();

/* ---------- ledger ---------- */

(async function ledger() {
  const T = { new: ['new', 'No earlier statement'], classical: ['classical', 'Known, formalized'], uniform: ['uniform', 'Explicit, larger known'], superseded: ['superseded', 'Improved here'] };
  const B = { above: ['above', 'Above earlier bounds'], equal: ['equal', 'Equal to earlier'], below: ['below', 'Below earlier'] };
  const KEY = {
    theorems: { new: 'We found no earlier statement in the sources listed in the dossier.', classical: 'A published or elementary result, formalized here.', uniform: 'Explicit for all listed parameters. Larger values are known or implied for some or all of them.', superseded: 'A later theorem in this archive is stronger.' },
    bounds: { above: 'Larger than any earlier bound we found or could derive.', equal: 'Equal to an earlier or directly implied bound.', below: 'Smaller than an earlier or directly implied bound.' }
  };
  let cat;
  try {
    const r = await fetch('./ramsey_catalog.json');
    if (!r.ok) throw new Error(r.status);
    cat = await r.json();
  } catch (e) {
    $('led-count').innerHTML = 'The catalog did not load. Reload the page, or open <a href="./ramsey_catalog.json">ramsey_catalog.json</a> directly.';
    return;
  }
  // KaTeX sets \text{} as one unbreakable box, so split it at word boundaries.
  const breakable = (s) => s.replace(/\\text\{([^{}]*)\}/g, (_, t) => t.split(/(?<=\s)(?=\S)/).map((w) => `\\text{${w}}`).join('\\allowbreak '));
  const math = (s) => { try { return katex.renderToString(breakable(s), { throwOnError: false }); } catch { return s; } };
  let set = 'theorems';
  const html = new Map();
  const tag = (m) => `<span class="tag t-${m[0]}">${icon(m[0])}${m[1]}</span>`;
  const rowT = (t) => `<tr><td>${t.id}</td><td>${math(t.tex)}<br><a href="${REPO}lean/${t.module}.lean#L${t.line}"><code>${t.name}</code></a></td><td class="st">${tag(T[t.standing])}</td><td class="nt">${/_[a-z0-9]+_/.test(t.note) ? t.note.replace(/\b[a-z0-9]+(?:_[a-z0-9]+){2,}\b/g, (m) => `<code>${m}</code>`) : sub(t.note)}</td></tr>`;
  const rowB = (b, i) => `<tr><td><a href="${REPO}verifiers/data/manifest.tsv#L${i + 2}">${b.id}</a></td><td>${b.tex.split(',\\; ').map((x) => `<span class="ln">${math(x)}</span>`).join('')}</td><td>${sub(b.construction)}, ${fmt(b.order)} vertices</td><td class="st">${tag(B[b.standing])}</td><td class="nt">${b.standing === 'equal' ? 'Earlier bound' : 'Best earlier bound'} ${fmt(b.prior)} (${sub(b.prior_basis)}).${b.meets_upper_bound ? ' The value is exact.' : ''}${b.superseded_by ? ` Improved by ${sub(b.superseded_by)}.` : ''}</td></tr>`;
  function fill() {
    const st = set === 'theorems' ? T : B;
    $('led-f').innerHTML = '<option value="">All families</option>' + [...new Set(cat[set].map((x) => x.family))].sort().map((f) => `<option>${f}</option>`).join('');
    $('led-s').innerHTML = '<option value="">All</option>' + Object.entries(st).map(([k, v]) => `<option value="${k}">${v[1]} (${cat[set].filter((x) => x.standing === k).length})</option>`).join('');
    $('led-keys').innerHTML = Object.entries(st).map(([k, v]) => `<p>${tag(v)}<br>${KEY[set][k]}</p>`).join('');
  }
  function render() {
    const q = $('led-q').value.trim().toLowerCase().split(/\s+/).filter(Boolean), f = $('led-f').value, s = $('led-s').value;
    const hay = (x) => (x.hay ||= [x.id, x.name, x.module, x.text, x.family, x.note, x.construction, x.prior_basis, x.tex].join(' ').toLowerCase());
    const rows = cat[set].map((x, i) => [x, i]).filter(([x]) => (!f || x.family === f) && (!s || x.standing === s) && q.every((w) => hay(x).includes(w)));
    $('led-count').textContent = `${rows.length} of ${cat[set].length} ${set === 'theorems' ? 'theorems' : 'bounds'}`;
    const head = set === 'theorems' ? ['No.', 'Statement and Lean name', 'Standing', 'Remark'] : ['No.', 'Bound', 'Coloring', 'Standing', 'Comparison'];
    $('led-table').innerHTML = `<thead><tr>${head.map((h) => `<th scope="col">${h}</th>`).join('')}</tr></thead><tbody>` + (rows.length ? rows.map(([x, i]) => {
      if (!html.has(x.id)) html.set(x.id, set === 'theorems' ? rowT(x) : rowB(x, i));
      return html.get(x.id);
    }).join('') : `<tr><td class="empty" colspan="5">Nothing matches. Clear the search or choose another family.</td></tr>`) + '</tbody>';
    $('led-scroll').scrollTop = 0;
  }
  document.querySelector('.switch').addEventListener('click', (e) => {
    const b = e.target.closest('button');
    if (!b || b.dataset.set === set) return;
    set = b.dataset.set;
    document.querySelectorAll('.switch button').forEach((x) => x.setAttribute('aria-pressed', x === b));
    fill(); render();
  });
  $('led-q').addEventListener('input', render);
  $('led-f').addEventListener('change', render);
  $('led-s').addEventListener('change', render);
  fill(); render();
  $('receipt').innerHTML = '<thead><tr><th scope="col">Module</th><th scope="col">Theorems</th><th scope="col">Lines</th><th scope="col">SHA-256</th></tr></thead><tbody>' +
    cat.receipt.map((r) => `<tr><td><a href="${REPO}lean/${r.module}.lean">${r.module}</a></td><td>${r.theorems}</td><td>${fmt(r.lines)}</td><td><code>${r.sha256.slice(0, 10)}</code></td></tr>`).join('') + '</tbody>';
})();

/* ---------- typesetting and navigation ---------- */

document.querySelectorAll('.tex').forEach((e) => {
  try { katex.render(e.dataset.tex, e, { displayMode: 'display' in e.dataset, throwOnError: false }); } catch { /* the plain text stays */ }
});

const links = new Map([...document.querySelectorAll('.mast nav a')].map((a) => [a.hash.slice(1), a]));
const spy = new IntersectionObserver((es) => es.forEach((e) => {
  if (!e.isIntersecting) return;
  links.forEach((a, id) => (id === e.target.id ? a.setAttribute('aria-current', 'true') : a.removeAttribute('aria-current')));
}), { rootMargin: '-45% 0px -50% 0px' });
links.forEach((_, id) => spy.observe($(id)));
