/* Pocket Slicer core: STL parse, mesh tools, slicing, G-code. Needs ClipperLib. */
const PS = (() => {
  const CL = (typeof ClipperLib !== 'undefined') ? ClipperLib : require('clipper-lib');
  const SC = 1000, PI = Math.PI;
  const FILA = PI * 0.875 * 0.875;

  /* ---------- mesh ---------- */
  function parseSTL(buf) {
    const dv = new DataView(buf);
    if (buf.byteLength >= 84) {
      const n = dv.getUint32(80, true);
      if (84 + n * 50 === buf.byteLength) {
        const t = new Float32Array(n * 9); let o = 84;
        for (let i = 0; i < n; i++) { o += 12; for (let j = 0; j < 9; j++) { t[i * 9 + j] = dv.getFloat32(o, true); o += 4; } o += 2; }
        return t;
      }
    }
    const txt = new TextDecoder().decode(buf);
    const re = /vertex\s+([-+\d.eE]+)\s+([-+\d.eE]+)\s+([-+\d.eE]+)/g; const a = []; let m;
    while ((m = re.exec(txt))) a.push(+m[1], +m[2], +m[3]);
    a.length -= a.length % 9;
    if (!a.length) throw new Error('That file does not look like an STL.');
    return new Float32Array(a);
  }
  function bounds(t) {
    const b = [Infinity, Infinity, Infinity, -Infinity, -Infinity, -Infinity];
    for (let i = 0; i < t.length; i += 3) for (let k = 0; k < 3; k++) { const v = t[i + k]; if (v < b[k]) b[k] = v; if (v > b[k + 3]) b[k + 3] = v; }
    return b;
  }
  function normalize(t) { // centre XY on 0, floor at z=0
    const b = bounds(t), cx = (b[0] + b[3]) / 2, cy = (b[1] + b[4]) / 2, o = new Float32Array(t.length);
    for (let i = 0; i < t.length; i += 3) { o[i] = t[i] - cx; o[i + 1] = t[i + 1] - cy; o[i + 2] = t[i + 2] - b[2]; }
    return o;
  }
  function rotate(t, axis, deg) {
    const a = deg * PI / 180, c = Math.cos(a), s = Math.sin(a), o = new Float32Array(t.length);
    const [i1, i2] = axis === 'x' ? [1, 2] : axis === 'y' ? [2, 0] : [0, 1];
    for (let i = 0; i < t.length; i += 3) {
      o[i] = t[i]; o[i + 1] = t[i + 1]; o[i + 2] = t[i + 2];
      const u = t[i + i1], v = t[i + i2]; o[i + i1] = u * c - v * s; o[i + i2] = u * s + v * c;
    }
    return normalize(o);
  }
  function scale(t, f) { const o = new Float32Array(t.length); for (let i = 0; i < t.length; i++) o[i] = t[i] * f; return normalize(o); }
  function arrange(t, copies, cx, cy, gap) { // t normalized; returns placed mesh in bed coords
    const b = bounds(t), w = b[3] - b[0] + gap, d = b[4] - b[1] + gap;
    const cols = Math.ceil(Math.sqrt(copies)), rows = Math.ceil(copies / cols), o = new Float32Array(t.length * copies);
    for (let k = 0; k < copies; k++) {
      const ox = cx + ((k % cols) - (cols - 1) / 2) * w, oy = cy + (Math.floor(k / cols) - (rows - 1) / 2) * d, base = k * t.length;
      for (let i = 0; i < t.length; i += 3) { o[base + i] = t[i] + ox; o[base + i + 1] = t[i + 1] + oy; o[base + i + 2] = t[i + 2]; }
    }
    return o;
  }
  function toSTL(t) {
    const n = t.length / 9, buf = new ArrayBuffer(84 + n * 50), dv = new DataView(buf); dv.setUint32(80, n, true); let o = 84;
    for (let i = 0; i < n; i++) {
      const p = i * 9, ux = t[p + 3] - t[p], uy = t[p + 4] - t[p + 1], uz = t[p + 5] - t[p + 2], vx = t[p + 6] - t[p], vy = t[p + 7] - t[p + 1], vz = t[p + 8] - t[p + 2];
      let nx = uy * vz - uz * vy, ny = uz * vx - ux * vz, nz = ux * vy - uy * vx; const l = Math.hypot(nx, ny, nz) || 1;
      dv.setFloat32(o, nx / l, true); dv.setFloat32(o + 4, ny / l, true); dv.setFloat32(o + 8, nz / l, true); o += 12;
      for (let j = 0; j < 9; j++) { dv.setFloat32(o, t[p + j], true); o += 4; }
      o += 2;
    }
    return buf;
  }
  /* Slip-on cup spacer: square tube of `tube` mm, lift `lift` mm. */
  function spacer({ tube, lift, clr, wall, sleeve }) {
    const pocket = tube + 2 * clr, outer = pocket + 2 * wall, H = lift + Math.max(0, sleeve);
    const ring = (w, r, N = 8) => { const p = [], h = w / 2 - r; const cs = [[h, h], [-h, h], [-h, -h], [h, -h]];
      cs.forEach(([x, y], q) => { for (let k = 0; k <= N; k++) { const a = (q + k / N) * PI / 2; p.push([x + r * Math.cos(a), y + r * Math.sin(a)]); } }); return p; };
    const O = ring(outer, Math.min(4, outer / 4)), Q = ring(pocket, Math.min(1, pocket / 4)), n = O.length, T = [];
    const tri = (a, b, c) => T.push(...a, ...b, ...c);
    const at = (p, z) => [p[0], p[1], z];
    for (let i = 0; i < n; i++) {
      const j = (i + 1) % n;
      tri([0, 0, 0], at(O[j], 0), at(O[i], 0));
      tri(at(O[i], 0), at(O[j], 0), at(O[j], H)); tri(at(O[i], 0), at(O[j], H), at(O[i], H));
      if (sleeve > 0) {
        tri(at(O[i], H), at(O[j], H), at(Q[j], H)); tri(at(O[i], H), at(Q[j], H), at(Q[i], H));
        tri(at(Q[i], lift), at(Q[j], H), at(Q[j], lift)); tri(at(Q[i], lift), at(Q[i], H), at(Q[j], H));
        tri([0, 0, lift], at(Q[i], lift), at(Q[j], lift));
      } else tri([0, 0, H], at(O[i], H), at(O[j], H));
    }
    return new Float32Array(T);
  }

  /* ---------- polygon helpers (ints, µm) ---------- */
  const NZ = CL.PolyFillType.pftNonZero;
  function off(p, d, join) {
    if (!p.length) return [];
    const co = new CL.ClipperOffset(2, 10); co.AddPaths(p, join ?? CL.JoinType.jtMiter, CL.EndType.etClosedPolygon);
    const o = new CL.Paths(); co.Execute(o, d * SC); return o;
  }
  function bop(type, a, b) {
    if (!a.length) return [];
    if (!b.length) return type === CL.ClipType.ctIntersection ? [] : a;
    const c = new CL.Clipper(); c.AddPaths(a, CL.PolyType.ptSubject, true); c.AddPaths(b, CL.PolyType.ptClip, true);
    const o = new CL.Paths(); c.Execute(type, o, NZ, NZ); return o;
  }
  const inter = (a, b) => bop(CL.ClipType.ctIntersection, a, b), diff = (a, b) => bop(CL.ClipType.ctDifference, a, b);
  const union = (a) => { if (!a.length) return []; const c = new CL.Clipper(); c.AddPaths(a, CL.PolyType.ptSubject, true); const o = new CL.Paths(); c.Execute(CL.ClipType.ctUnion, o, NZ, NZ); return o; };
  function islands(p) {
    const c = new CL.Clipper(); c.AddPaths(p, CL.PolyType.ptSubject, true); const pt = new CL.PolyTree();
    c.Execute(CL.ClipType.ctUnion, pt, NZ, NZ); return CL.JS.PolyTreeToExPolygons(pt).map(e => [e.outer, ...e.holes]);
  }
  function lines(area, deg, sp) {
    if (!area.length) return [];
    const a = deg * PI / 180, c = Math.cos(a), s = Math.sin(a);
    let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
    const r = area.map(p => p.map(q => { const X = Math.round(q.X * c + q.Y * s), Y = Math.round(-q.X * s + q.Y * c);
      if (X < x0) x0 = X; if (X > x1) x1 = X; if (Y < y0) y0 = Y; if (Y > y1) y1 = Y; return { X, Y }; }));
    const S = sp * SC, L = [];
    for (let y = Math.ceil(y0 / S) * S; y <= y1; y += S) L.push([{ X: x0 - 10, Y: Math.round(y) }, { X: x1 + 10, Y: Math.round(y) }]);
    if (!L.length) return [];
    const cl = new CL.Clipper(); cl.AddPaths(L, CL.PolyType.ptSubject, false); cl.AddPaths(r, CL.PolyType.ptClip, true);
    const pt = new CL.PolyTree(); cl.Execute(CL.ClipType.ctIntersection, pt, NZ, NZ);
    return CL.Clipper.OpenPathsFromPolyTree(pt).map(p => p.map(q => ({ X: Math.round(q.X * c - q.Y * s), Y: Math.round(q.X * s + q.Y * c) })));
  }

  /* ---------- slicing ---------- */
  function sliceMesh(t, zs) {
    const n = t.length / 9, zmin = new Float32Array(n), zmax = new Float32Array(n);
    for (let i = 0; i < n; i++) { const p = i * 9; zmin[i] = Math.min(t[p + 2], t[p + 5], t[p + 8]); zmax[i] = Math.max(t[p + 2], t[p + 5], t[p + 8]); }
    const idx = Array.from({ length: n }, (_, i) => i).sort((a, b) => zmin[a] - zmin[b]);
    let ptr = 0, act = []; const out = [];
    for (const z of zs) {
      while (ptr < n && zmin[idx[ptr]] <= z) act.push(idx[ptr++]);
      act = act.filter(i => zmax[i] >= z);
      const segs = [];
      for (const i of act) {
        const p = i * 9, pts = [];
        for (let e = 0; e < 3; e++) {
          let a = p + e * 3, b = p + ((e + 1) % 3) * 3;
          const za = t[a + 2] >= z, zb = t[b + 2] >= z;
          if (za === zb) continue;
          if (t[a + 2] > t[b + 2] || (t[a + 2] === t[b + 2] && a > b)) [a, b] = [b, a];
          const f = (z - t[a + 2]) / (t[b + 2] - t[a + 2]);
          pts.push(Math.round((t[a] + (t[b] - t[a]) * f) * SC), Math.round((t[a + 1] + (t[b + 1] - t[a + 1]) * f) * SC));
        }
        if (pts.length === 4 && (pts[0] !== pts[2] || pts[1] !== pts[3])) segs.push(pts);
      }
      out.push(chain(segs));
    }
    return out;
  }
  function chain(segs) {
    const m = new Map(), key = (x, y) => x + ',' + y;
    segs.forEach((s, i) => { for (const k of [key(s[0], s[1]), key(s[2], s[3])]) { const l = m.get(k); l ? l.push(i) : m.set(k, [i]); } });
    const used = new Uint8Array(segs.length), polys = [];
    for (let s = 0; s < segs.length; s++) {
      if (used[s]) continue; used[s] = 1;
      const g = segs[s], start = key(g[0], g[1]), path = [{ X: g[0], Y: g[1] }]; let cx = g[2], cy = g[3];
      for (let guard = 0; guard < segs.length; guard++) {
        const k = key(cx, cy); path.push({ X: cx, Y: cy });
        if (k === start) break;
        const nx = (m.get(k) || []).find(j => !used[j]); if (nx === undefined) break; used[nx] = 1;
        const h = segs[nx]; if (key(h[0], h[1]) === k) { cx = h[2]; cy = h[3]; } else { cx = h[0]; cy = h[1]; }
      }
      if (path.length >= 3) polys.push(path);
    }
    let r = CL.Clipper.SimplifyPolygons(polys, CL.PolyFillType.pftEvenOdd);
    r = CL.Clipper.CleanPolygons(r, 5);
    return r.filter(p => Math.abs(CL.Clipper.Area(p)) > 2e4);
  }

  const DEF = { lh: .2, first: .2, w: .45, walls: 4, top: 5, bottom: 5, infill: .3, pattern: 'grid', brim: 0, efc: .15,
    nozzle: 220, bed: 60, fan: 100, maxvol: 21, retract: .8, rspeed: 40, zhop: .4, speed: 1, minLayer: 6, pla: true, iron: false };
  /* ironing: a last, nearly dry pass of the hot nozzle over the topmost surfaces */
  const IRON = { sp: .15, flow: .1, v: 30 };

  async function slice(mesh, cfgIn, progress) {
    const cfg = { ...DEF, ...cfgIn }, b = bounds(mesh), H = b[5];
    if (!(H > 0)) throw new Error('The model has no height.');
    const tops = []; for (let z = cfg.first; z - cfg.lh * .5 < H - 1e-6; z += cfg.lh) tops.push(+z.toFixed(4));
    const planes = tops.map((z, i) => z - (i ? cfg.lh : cfg.first) / 2);
    const tick = () => new Promise(r => setTimeout(r, 0));
    progress?.(0.02, 'Cutting layers');
    const raw = sliceMesh(mesh, planes);
    while (raw.length && !raw[raw.length - 1].length) { raw.pop(); tops.pop(); }
    const L = [];
    for (let i = 0; i < raw.length; i++) {
      const w = i ? cfg.w : cfg.w * 1.1, h = i ? cfg.lh : cfg.first, sp = w - h * (1 - PI / 4);
      let region = raw[i]; if (i === 0 && cfg.efc) region = off(region, -cfg.efc);
      const isl = islands(region).map(island => {
        const loops = [];
        for (let k = 0; k < cfg.walls; k++) { const l = off(island, -(w / 2 + k * sp)); if (!l.length) break; loops.push(l); }
        const inner = loops.length === cfg.walls ? off(island, -(cfg.walls * sp - .15 * w)) : [];
        return { loops, inner };
      });
      L.push({ z: tops[i], h, w, sp, region, isl, inner: union(isl.flatMap(s => s.inner)) });
      if (i % 8 === 0) { progress?.(.05 + .45 * i / raw.length, 'Walls ' + (i + 1) + ' of ' + raw.length); await tick(); }
    }
    const n = L.length;
    for (let i = 0; i < n; i++) {
      const Li = L[i];
      if (!Li.inner.length) { Li.solid = []; Li.sparse = []; continue; }
      let solid;
      if (i < cfg.bottom || i >= n - cfg.top || cfg.infill >= .999) solid = Li.inner;
      else {
        let core = Li.region;
        for (let j = i - cfg.bottom; j <= i + cfg.top && core.length; j++) if (j !== i) core = inter(core, L[j].region);
        solid = diff(Li.inner, core);
        solid = inter(off(off(solid, -Li.w * .6), Li.w * .6 + Li.w), Li.inner);
      }
      let sparse = diff(Li.inner, solid);
      if (sparse.length && solid !== Li.inner) { sparse = off(off(sparse, -Li.w), Li.w); solid = diff(Li.inner, sparse); }
      Li.solid = solid; Li.sparse = cfg.infill > 0 ? sparse : [];
      if (i % 8 === 0) { progress?.(.5 + .25 * i / n, 'Infill ' + (i + 1) + ' of ' + n); await tick(); }
    }
    /* ironing: only surfaces with open sky above them, so the bottoms of pockets and holes are skipped */
    if (cfg.iron) {
      let cover = [];
      for (let i = n - 1; i >= 0; i--) {
        const Li = L[i];
        let t = cover.length ? diff(Li.region, cover) : Li.region;
        t = t.length ? off(off(t, -Li.w), Li.w * .5) : [];
        Li.iron = t.filter(q => Math.abs(CL.Clipper.Area(q)) > 1e6);   // skip bits under 1 mm²
        cover = union([...cover, ...islands(Li.region).map(e => e[0])]);
        if (i % 8 === 0) { progress?.(.72 + .03 * (n - i) / n, 'Smoothing tops'); await tick(); }
      }
    }
    /* paths per layer */
    for (let i = 0; i < n; i++) {
      const Li = L[i], P = [];
      if (i === 0 && cfg.brim > 0) {
        const lp = Math.ceil(cfg.brim / Li.sp);
        for (let k = lp; k >= 1; k--) off(Li.region, (k - .5) * Li.sp, CL.JoinType.jtRound).forEach(p => P.push({ t: 'brim', p, c: 1 }));
      }
      for (const s of Li.isl) for (let k = s.loops.length - 1; k >= 0; k--) s.loops[k].forEach(p => P.push({ t: k ? 'inner' : 'outer', p, c: 1 }));
      const ang = i % 2 ? 135 : 45;
      lines(Li.solid, ang, Li.sp).forEach(p => P.push({ t: 'solid', p, c: 0 }));
      if (Li.sparse.length) {
        const d = Math.max(.05, cfg.infill);
        if (cfg.pattern === 'grid') [45, 135].forEach(a => lines(Li.sparse, a, 2 * Li.sp / d).forEach(p => P.push({ t: 'sparse', p, c: 0 })));
        else lines(Li.sparse, ang, Li.sp / d).forEach(p => P.push({ t: 'sparse', p, c: 0 }));
      }
      if (Li.iron) lines(Li.iron, (ang + 45) % 180, IRON.sp).forEach(p => P.push({ t: 'iron', p, c: 0 }));
      Li.paths = P;
      if (i % 8 === 0) { progress?.(.75 + .2 * i / n, 'Paths ' + (i + 1) + ' of ' + n); await tick(); }
    }
    progress?.(.97, 'Writing G-code');
    return { layers: L, cfg, bounds: b };
  }

  /* ---------- G-code ---------- */
  function fmtTime(s) { s = Math.round(s); const h = Math.floor(s / 3600), m = Math.floor(s % 3600 / 60); return (h ? h + 'h ' : '') + m + 'm ' + (s % 60) + 's'; }
  /* ---------- printer profiles (start/end G-code from Elegoo's OrcaSlicer profiles) ---------- */
  const PRINTERS = {
    cc: { name: 'Elegoo Centauri Carbon', short: 'Centauri Carbon', bed: [256, 256, 256], net: 'sdcp', accel: 5000,
      V: { outer: 120, inner: 180, solid: 180, sparse: 220, brim: 50, first: 50, travel: 300 }, retract: .8, rspeed: 40, maxvol: 21,
      layerCmd: true, thumb: true,
      gc(cfg, n, L) {
        const pla = cfg.pla, f3 = v => +v.toFixed(3);
        const start = `;===== CC_START_GCODE (Pocket Slicer, from Elegoo Centauri Carbon profile) =====
;printer_model:Elegoo Centauri Carbon
;initial_filament:${pla ? 'PLA' : 'PETG'}
M400
M220 S100
M221 S100
M104 S140
M140 S${cfg.bed}
G90
M83
G28 ;home
M729 ;Clean Nozzle
M190 S${cfg.bed}
M109 S${cfg.nozzle}
M6211 A1 L200 T0 Q${cfg.nozzle} R${cfg.nozzle} S${cfg.nozzle}
T0
${pla && cfg.bed > 45 ? 'M106 P3 S' + (cfg.bed > 50 ? 255 : 180) + ' ;chamber fan, prevents PLA jamming' : ';no chamber fan'}
M204 S5000
G1 X128 Y-1.2 F20000
G1 Z0.3 F900
G90
M83
G92 E0
G1 F6000
G1 X0 E10.156 ;purge line
G1 Y98.8 E7.934
G1 X0.9 Y100 E0.1
G1 Y-0.3 E7.934
G1 X78 E6.284
G1 F1680
G1 X98 E2
G1 F8400
G1 X118 E2
G1 F1680
G1 X138 E2
G1 F8400
G1 X158 E2
G1 X178 E2
G3 I-1 J0 Z0.6 F1200.0
G1 F20000
G92 E0
SET_PRINT_STATS_INFO TOTAL_LAYER=${n} CURRENT_LAYER=0
;LAYER_COUNT:${n}`;
        const end = `;===== CC_END_GCODE =====
M400
M140 S0
M106 S255
M83
G92 E0
G1 E-0.8 F1800
G2 I1 J0 Z${f3(L[n - 1].z + .5)} F3000
G90
G1 Z${f3(Math.min(256, Math.max(100, L[n - 1].z + 50)))} F20000
M204 S5000
M749
M204 S5000
M400
M83
G1 X202 F20000
M400
G1 Y250 F20000
G1 Y264.5 F1200
M400
G92 E0
M104 S0
M140 S0
M106 S0
M106 P2 S0
M106 P3 S0
M84`;
        return [start, end];
      } },
    n4max: { name: 'Elegoo Neptune 4 Max', short: 'Neptune 4 Max', bed: [426, 426, 480], net: 'moonraker', accel: 5000,
      V: { outer: 100, inner: 160, solid: 160, sparse: 200, brim: 40, first: 40, travel: 250 }, retract: .8, rspeed: 60, maxvol: 18,
      layerCmd: false, thumb: true,
      gc(cfg, n, L) { const cx = 213, f3 = v => +v.toFixed(3); return [`;===== Neptune 4 Max start (Pocket Slicer, from Elegoo profile) =====
;Elegoo Neptune 4 Max
;initial_filament:${cfg.pla ? 'PLA' : 'PETG'}
M400
M220 S100
M221 S100
M104 S140
M190 S${cfg.bed}
G90
M83
G28 ;home
G1 Z10 F300
G1 X${cx - 50} Y0.5 F6000
G1 Z0.4 F300
M109 S${cfg.nozzle}
G92 E0
G1 X${cx + 50} E30 F400 ;purge line
G1 Z0.6 F120.0
G1 X${cx + 47} F3000
G92 E0
;LAYER_COUNT:${n}`, `;PRINT_END
G90
M83
G92 E0
G1 E-1.5 F1800
G2 I1 J0 Z${f3(L[n - 1].z + .5)} F3000
G90
G1 X10 Y340.8 Z${f3(Math.min(L[n - 1].z + 50, 480))} E-5 F15000
M106 S0
M104 S0
M140 S0
M84 X Y E`]; } },
    n3pro: { name: 'Elegoo Neptune 3 Pro', short: 'Neptune 3 Pro', bed: [230, 230, 280], net: 'none', accel: 1000,
      V: { outer: 60, inner: 100, solid: 100, sparse: 120, brim: 30, first: 30, travel: 150 }, retract: 1.5, rspeed: 30, maxvol: 12,
      layerCmd: false, thumb: false,
      gc(cfg, n, L) { const cx = 115, f3 = v => +v.toFixed(3); return [`;===== Neptune 3 Pro start (Pocket Slicer, from Elegoo profile) =====
;Elegoo Neptune 3 Pro
;initial_filament:${cfg.pla ? 'PLA' : 'PETG'}
M400
M220 S100
M221 S100
M104 S140
M190 S${cfg.bed}
G90
M83
G28 ;home
M420 S1 ;load bed mesh
G1 Z10 F300
G1 X${cx - 50} Y0.5 F6000
G1 Z0.4 F300
M109 S${cfg.nozzle}
G92 E0
G1 X${cx + 50} E30 F400 ;purge line
G1 Z0.6 F120.0
G1 X${cx + 47} F3000
G92 E0
;LAYER_COUNT:${n}`, `;PRINT_END
G90
M83
G1 X10 Y184 Z${f3(Math.min(L[n - 1].z + 50, 280))} E-5 F9000
M106 S0
M104 S0
M140 S0
M84 X Y E`]; } },
  };

  function gcode(res, opts = {}) {
    const { layers: L, cfg } = res, n = L.length, out = [], P = PRINTERS[cfg.printer] || PRINTERS.cc;
    const sp = cfg.speed, V = Object.fromEntries(Object.entries(P.V).map(([k, v]) => [k, ['brim', 'first', 'travel'].includes(k) ? v : v * sp]));
    let x = P.bed[0] / 2, y = 0, z = .6, totalE = 0, time = 150; const f3 = v => +v.toFixed(3);
    const [start, end] = P.gc(cfg, n, L);
    let retracted = false;
    for (let i = 0; i < n; i++) {
      const Li = L[i], h = Li.h, ops = [];
      const area = (Li.w - h) * h + PI * h * h / 4, epm = area / FILA, vcap = Math.min(cfg.maxvol, P.maxvol) / area;
      let px = x, py = y;
      const travel = (tx, ty) => { const d = Math.hypot(tx - px, ty - py); if (d < .01) return; ops.push({ k: d > 2 ? 'tr' : 'tn', x: tx, y: ty, d }); px = tx; py = ty; };
      const ext = (tx, ty, v, fl = 1) => { const d = Math.hypot(tx - px, ty - py); if (d < .005) return; ops.push({ k: 'ex', x: tx, y: ty, e: d * epm * fl, v: Math.min(v, vcap), d }); px = tx; py = ty; };
      /* order: loops first (rear seam), then infill nearest-neighbour */
      const loops = Li.paths.filter(q => q.c), fills = Li.paths.filter(q => !q.c && q.t !== 'iron'), irons = Li.paths.filter(q => q.t === 'iron');
      for (const q of loops) {
        const p = q.p.map(v => [v.X / SC, v.Y / SC]); let s = 0, best = -Infinity;
        p.forEach((v, j) => { const sc = v[1] - .001 * Math.abs(v[0] - P.bed[0] / 2); if (sc > best) { best = sc; s = j; } });
        const v = i === 0 ? (q.t === 'brim' ? V.brim : V.first) : V[q.t];
        travel(p[s][0], p[s][1]); ops.push({ k: 'type', t: q.t });
        for (let j = 1; j <= p.length; j++) { const u = p[(s + j) % p.length]; ext(u[0], u[1], v); }
      }
      const rem = fills.map(q => ({ t: q.t, p: q.p.map(v => [v.X / SC, v.Y / SC]) }));
      let lastT = '';
      while (rem.length) {
        let bi = 0, br = false, bd = Infinity;
        rem.forEach((q, j) => { const a = q.p[0], b = q.p[q.p.length - 1];
          const da = (a[0] - px) ** 2 + (a[1] - py) ** 2, db = (b[0] - px) ** 2 + (b[1] - py) ** 2;
          if (da < bd) { bd = da; bi = j; br = false; } if (db < bd) { bd = db; bi = j; br = true; } });
        const q = rem.splice(bi, 1)[0]; const p = br ? q.p.reverse() : q.p;
        const v = i === 0 ? V.first : V[q.t];
        travel(p[0][0], p[0][1]); if (q.t !== lastT) { ops.push({ k: 'type', t: q.t }); lastT = q.t; }
        for (let j = 1; j < p.length; j++) ext(p[j][0], p[j][1], v);
      }
      /* ironing goes last, after everything else on the layer, back and forth across the surface */
      const ir = irons.map(q => q.p.map(v => [v.X / SC, v.Y / SC]));
      if (ir.length) ops.push({ k: 'type', t: 'iron' });
      while (ir.length) {
        let bi = 0, br = false, bd = Infinity;
        ir.forEach((p, j) => { const a = p[0], b = p[p.length - 1];
          const da = (a[0] - px) ** 2 + (a[1] - py) ** 2, db = (b[0] - px) ** 2 + (b[1] - py) ** 2;
          if (da < bd) { bd = da; bi = j; br = false; } if (db < bd) { bd = db; bi = j; br = true; } });
        const p0 = ir.splice(bi, 1)[0], p = br ? p0.reverse() : p0;
        travel(p[0][0], p[0][1]);
        for (let j = 1; j < p.length; j++) ext(p[j][0], p[j][1], IRON.v, IRON.flow);
      }
      /* layer time & slowdown */
      const mt = (d, v) => { const a = P.accel; return d > v * v / a ? d / v + v / a : 2 * Math.sqrt(d / a); };
      let lt = 0; for (const o of ops) if (o.k === 'ex') lt += mt(o.d, o.v); else if (o.d) lt += mt(o.d, V.travel) + (o.k === 'tr' ? .25 : 0);
      const slow = lt > 0 && lt < cfg.minLayer ? lt / cfg.minLayer : 1;
      time += lt / slow + .5;
      out.push(';LAYER_CHANGE', ';Z:' + f3(Li.z), ';HEIGHT:' + f3(h), ';LAYER:' + i); if (P.layerCmd) out.push(`SET_PRINT_STATS_INFO TOTAL_LAYER=${n} CURRENT_LAYER=${i + 1}`);
      if (!retracted) { out.push(`G1 E-${P.retract} F${P.rspeed * 60}`); retracted = true; }
      out.push(`G1 Z${f3(Li.z)} F900`); z = Li.z;
      if (i === 1) out.push(`M106 S${Math.round(cfg.fan * 2.55)}`);
      if (i === 0) out.push('M106 S0');
      for (const o of ops) {
        if (o.k === 'type') { out.push(';TYPE:' + { outer: 'Outer wall', inner: 'Inner wall', solid: 'Solid infill', sparse: 'Sparse infill', brim: 'Brim', iron: 'Ironing' }[o.t]); continue; }
        if (o.k === 'tr') {
          if (!retracted) { out.push(`G1 E-${P.retract} F${P.rspeed * 60}`); retracted = true; }
          if (cfg.zhop) out.push(`G1 Z${f3(z + cfg.zhop)} F1200`);
          out.push(`G1 X${f3(o.x)} Y${f3(o.y)} F${V.travel * 60}`);
          if (cfg.zhop) out.push(`G1 Z${f3(z)} F1200`);
        } else if (o.k === 'tn') out.push(`G1 X${f3(o.x)} Y${f3(o.y)} F${V.travel * 60}`);
        else {
          if (retracted) { out.push(`G1 E${P.retract} F${P.rspeed * 60}`); retracted = false; }
          out.push(`G1 X${f3(o.x)} Y${f3(o.y)} E${o.e.toFixed(5)} F${Math.round(o.v * slow * 60)}`); totalE += o.e;
        }
      }
      x = px; y = py;
    }
    time *= 1.05;
    const grams = totalE * FILA / 1000 * (cfg.pla ? 1.24 : 1.27);
    const head = [';HEADER_BLOCK_START', '; generated by Pocket Slicer for ' + P.name, `; total layer number: ${n}`, `; estimated printing time (normal mode): ${fmtTime(time)}`,
      `; total filament length [mm] : ${totalE.toFixed(0)}`, `; total filament weight [g] : ${grams.toFixed(2)}`, ';HEADER_BLOCK_END'];
    if (opts.thumb && P.thumb) { const b64 = opts.thumb; head.push('', '; THUMBNAIL_BLOCK_START', `; thumbnail begin 144x144 ${b64.length}`);
      for (let k = 0; k < b64.length; k += 78) head.push('; ' + b64.slice(k, k + 78)); head.push('; thumbnail end', '; THUMBNAIL_BLOCK_END'); }
    const tail = [`; filament used [mm] = ${totalE.toFixed(2)}`, `; filament used [g] = ${grams.toFixed(2)}`, `; estimated printing time (normal mode) = ${fmtTime(time)}`,
      `; layer_height = ${cfg.lh}`, `; nozzle_temperature = ${cfg.nozzle}`, `; bed_temperature = ${cfg.bed}`];
    return { text: [...head, '', start, ...out, end, ...tail, ''].join('\n'), time, grams, meters: totalE / 1000, layers: n };
  }

  return { PRINTERS, parseSTL, bounds, normalize, rotate, scale, arrange, toSTL, spacer, slice, gcode, fmtTime, SC };
})();
if (typeof module !== 'undefined') module.exports = PS;
