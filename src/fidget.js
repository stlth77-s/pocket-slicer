/* Fidget clicker maker: a base that holds MX-style keyboard switches, and keycaps to fit. */
const FIDGET = (() => {
  const EC = (typeof earcut !== 'undefined') ? earcut : require('earcut');
  const PI = Math.PI;
  /* ---- tiny mesh builder: rings are [[x,y],...]; every surface keeps outward-facing winding ---- */
  function Mesh() { this.t = []; }
  const area = r => { let a = 0; for (let i = 0; i < r.length; i++) { const p = r[i], q = r[(i + 1) % r.length]; a += p[0] * q[1] - q[0] * p[1]; } return a / 2; };
  const ccw = r => area(r) < 0 ? r.slice().reverse() : r;
  Mesh.prototype.tri = function (a, b, c) { this.t.push(a[0], a[1], a[2], b[0], b[1], b[2], c[0], c[1], c[2]); };
  /* flat face at height z: outer ring minus hole rings, facing up or down */
  Mesh.prototype.cap = function (outer, holes, z, up) {
    const flat = [], holeIdx = [];
    ccw(outer).forEach(p => flat.push(p[0], p[1]));
    for (const h of holes) { holeIdx.push(flat.length / 2); ccw(h).slice().reverse().forEach(p => flat.push(p[0], p[1])); }
    const ix = EC(flat, holeIdx, 2), P = i => [flat[i * 2], flat[i * 2 + 1], z];
    for (let i = 0; i < ix.length; i += 3) {
      let a = P(ix[i]), b = P(ix[i + 1]), c = P(ix[i + 2]);
      const nz = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
      if ((nz > 0) !== up) [b, c] = [c, b];
      this.tri(a, b, c);
    }
  };
  /* side wall between ring r0 at z0 and ring r1 at z1 (same point count); outward=true faces away from the ring's inside */
  Mesh.prototype.wall = function (r0, z0, r1, z1, outward) {
    const n = r0.length;
    let cx = 0, cy = 0; r0.forEach(p => { cx += p[0]; cy += p[1]; }); cx /= n; cy /= n;
    for (let i = 0; i < n; i++) {
      const j = (i + 1) % n, a = [r0[i][0], r0[i][1], z0], b = [r0[j][0], r0[j][1], z0], c = [r1[j][0], r1[j][1], z1], d = [r1[i][0], r1[i][1], z1];
      /* face away from the ring's centre for an outside wall, towards it for a hole or pocket */
      const u = [b[0] - a[0], b[1] - a[1], b[2] - a[2]], v = [c[0] - a[0], c[1] - a[1], c[2] - a[2]];
      const nx = u[1] * v[2] - u[2] * v[1], ny = u[2] * v[0] - u[0] * v[2];
      const rx = (a[0] + b[0]) / 2 - cx, ry = (a[1] + b[1]) / 2 - cy;
      if ((nx * rx + ny * ry > 0) === outward) { this.tri(a, b, c); this.tri(a, c, d); } else { this.tri(a, c, b); this.tri(a, d, c); }
    }
  };
  /* ---- shapes ---- */
  const sq = (cx, cy, w, h = w) => [[cx - w / 2, cy - h / 2], [cx + w / 2, cy - h / 2], [cx + w / 2, cy + h / 2], [cx - w / 2, cy + h / 2]];
  function rrect(cx, cy, w, h, r, seg = 6) {
    const p = [], hw = w / 2 - r, hh = h / 2 - r;
    [[hw, hh], [-hw, hh], [-hw, -hh], [hw, -hh]].forEach(([x, y], q) => { for (let k = 0; k <= seg; k++) { const a = (q + k / seg) * PI / 2; p.push([cx + x + r * Math.cos(a), cy + y + r * Math.sin(a)]); } });
    return p;
  }
  const circle = (cx, cy, r, n = 32) => Array.from({ length: n }, (_, i) => [cx + r * Math.cos(2 * PI * i / n), cy + r * Math.sin(2 * PI * i / n)]);
  const cross = (cx, cy, L, W) => { const a = L / 2, b = W / 2;
    return [[cx + b, cy + b], [cx + b, cy + a], [cx - b, cy + a], [cx - b, cy + b], [cx - a, cy + b], [cx - a, cy - b], [cx - b, cy - b], [cx - b, cy - a], [cx + b, cy - a], [cx + b, cy - b], [cx + a, cy - b], [cx + a, cy + b]]; };
  const FIT = { snug: 0, normal: .1, loose: .25 };
  const PITCH = 19.05;

  /* Base: a block with one pocket per switch. A 1.5 mm plate on top with 14 mm holes holds the switch clips;
     the pocket under it leaves room for the switch body and pins. Prints flat side down with no supports. */
  /* triangles between two nested rings that both go round the same centre (outer star-shaped, inner convex) */
  Mesh.prototype.zip = function (O, I, z, up, cx = 0, cy = 0) {
    const ang = p => Math.atan2(p[1] - cy, p[0] - cx);
    const start = r => { let k = 0; r.forEach((p, i) => { if (ang(p) < ang(r[k])) k = i; }); return r.slice(k).concat(r.slice(0, k)); };
    const unwrap = r => { const a = r.map(ang); for (let i = 1; i < a.length; i++) while (a[i] < a[i - 1]) a[i] += 2 * PI; return a; };
    const o = start(ccw(O)), n = start(ccw(I)), ao = unwrap(o), an = unwrap(n);
    ao.push(ao[0] + 2 * PI); an.push(an[0] + 2 * PI);
    let i = 0, j = 0;
    const P = (r, k) => [r[k % r.length][0], r[k % r.length][1], z];
    const put = (a, b, c) => { const nz = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]); if ((nz > 0) !== up) [b, c] = [c, b]; this.tri(a, b, c); };
    while (i < o.length || j < n.length) {
      if (j >= n.length || (i < o.length && ao[i + 1] <= an[j + 1])) { put(P(o, i), P(o, i + 1), P(n, j)); i++; }
      else { put(P(o, i), P(n, j + 1), P(n, j)); j++; }
    }
  };

  /* Base: a block with one pocket per switch. A 1.5 mm plate on top with 14 mm holes holds the switch clips;
     the pocket under it leaves room for the switch body and pins. Prints flat side down with no supports. */
  function base({ rows = 2, cols = 2, fit = 'normal', loop = true, margin = 4, floor = 2, pocket = 9, plate = 1.5 } = {}) {
    rows = Math.max(1, Math.min(8, rows | 0)); cols = Math.max(1, Math.min(8, cols | 0));
    const hole = 14 + (FIT[fit] ?? .1), pk = 15.6 + (FIT[fit] ?? .1), m = new Mesh();
    const GW = cols * PITCH, GD = rows * PITCH, W = GW + 2 * margin, D = GD + 2 * margin, H = floor + pocket + plate;
    const z1 = floor, z2 = floor + pocket, z3 = H;
    const body = rrect(0, 0, W, D, 4), tr = 6, tx = W / 2 + 4;
    let outline = body, strip = body, tab = null, ring = null;
    if (loop) {   /* rounded tab on the right with a keyring hole */
      const arc = []; for (let k = 1; k < 16; k++) { const a = -PI / 2 + PI * k / 16; arc.push([tx + tr * Math.cos(a), tr * Math.sin(a)]); }
      tab = [[W / 2, -tr], [tx, -tr], ...arc, [tx, tr], [W / 2, tr]];
      outline = body.concat(tab);                       // the right edge of the body runs from (W/2,-hh) round the tab back to (W/2,hh)
      strip = body.concat([[W / 2, -tr], [W / 2, tr]]);  // the body's own top edge, with the seam to the tab
      ring = circle(tx, 0, 3, 24);
    }
    /* grid of cells; the inner edge of the border strip has a point at every cell corner so nothing is left unjoined */
    const xs = Array.from({ length: cols + 1 }, (_, c) => -GW / 2 + c * PITCH), ys = Array.from({ length: rows + 1 }, (_, r) => -GD / 2 + r * PITCH);
    const grid = [...xs.map(x => [x, ys[0]]), ...ys.slice(1).map(y => [xs[cols], y]), ...xs.slice(0, -1).reverse().map(x => [x, ys[rows]]), ...ys.slice(1, -1).reverse().map(y => [xs[0], y])];
    m.cap(outline, ring ? [ring] : [], 0, false);              // bottom
    m.wall(outline, 0, outline, z3, true);                     // outside
    m.zip(strip, grid, z3, true);                              // top: border around the switch grid
    if (tab) { m.cap(tab, [ring], z3, true); m.wall(ring, 0, ring, z3, false); }
    for (let r = 0; r < rows; r++) for (let c = 0; c < cols; c++) {
      const cx = (xs[c] + xs[c + 1]) / 2, cy = (ys[r] + ys[r + 1]) / 2;
      const cell = [[xs[c], ys[r]], [xs[c + 1], ys[r]], [xs[c + 1], ys[r + 1]], [xs[c], ys[r + 1]]], h = sq(cx, cy, hole), p = sq(cx, cy, pk);
      for (let k = 0; k < 4; k++) {                            // top of the plate around this hole
        const a = [cell[k][0], cell[k][1], z3], b = [cell[(k + 1) % 4][0], cell[(k + 1) % 4][1], z3], hb = [h[(k + 1) % 4][0], h[(k + 1) % 4][1], z3], ha = [h[k][0], h[k][1], z3];
        m.tri(a, b, hb); m.tri(a, hb, ha);
      }
      m.wall(h, z2, h, z3, false);                             // plate hole
      m.cap(p, [h], z2, false);                                // underside of the plate
      m.wall(p, z1, p, z2, false);                             // pocket sides
      m.cap(p, [], z1, true);                                  // pocket floor
    }
    return { tris: new Float32Array(m.t), size: [W + (loop ? 10 : 0), D, H], count: rows * cols };
  }
  function dedupe(r) { return r.filter((p, i) => { const q = r[(i + 1) % r.length]; return Math.hypot(p[0] - q[0], p[1] - q[1]) > 1e-4; }); }

  /* Keycap. Shell 18 mm at the skirt, 14.5 mm on top; the stem has a + socket for the MX cross.
     Textured finish: top face down on the textured bed, the stem pointing up.
     Smooth finish (up): turned over so the top faces up and can be ironed; the skirt is 0.5 mm
     shorter so the stem end sits flush with it and stands on the bed. */
  function keycap(m, cx, cy, { fit = 'normal', height = 8, wall = 1.2, top = 1.5, up = false } = {}) {
    const f = FIT[fit] ?? .1, BOT = 18, TOP = 14.5, recess = up ? 0 : .5, H = height - (up ? .5 : 0);
    const crossL = 4.05 + f, crossW = 1.25 + f, socket = 3.8, stemR = 2.75, start = m.t.length;
    const o0 = rrect(cx, cy, TOP, TOP, 2), o1 = rrect(cx, cy, BOT, BOT, 2.5);            // outside at top face (z=0) and skirt (z=H)
    const taper = (BOT - TOP) / H, inAt = z => TOP + taper * z - 2 * wall;
    const iT = rrect(cx, cy, inAt(top), inAt(top), 1.2), iH = rrect(cx, cy, inAt(H), inAt(H), 1.5);
    const S = H - recess, stem = circle(cx, cy, stemR, 32), crs = cross(cx, cy, crossL, crossW);
    m.cap(o0, [], 0, false);                       // keycap top (on the bed)
    m.wall(o0, 0, o1, H, true);                    // outside
    m.cap(o1, [iH], H, true);                      // skirt rim
    m.wall(iH, H, iT, top, false);                 // inside of the shell
    m.cap(iT, [stem], top, true);                  // inside ceiling around the stem
    m.wall(stem, top, stem, S, true);              // stem
    m.cap(stem, [crs], S, true);                   // stem end
    m.wall(crs, S, crs, S - socket, false);        // + socket
    m.cap(crs, [], S - socket, true);              // socket bottom
    if (up) for (let k = start; k < m.t.length; k += 9) {   // turn it over: z -> H - z, and swap two corners to keep the faces pointing out
      for (let v = 2; v < 9; v += 3) m.t[k + v] = H - m.t[k + v];
      for (let v = 0; v < 3; v++) { const a = m.t[k + 3 + v]; m.t[k + 3 + v] = m.t[k + 6 + v]; m.t[k + 6 + v] = a; }
    }
  }
  function keycaps(n, opts = {}) {
    const m = new Mesh(), cols = Math.ceil(Math.sqrt(n)), gap = 22;
    for (let i = 0; i < n; i++) keycap(m, (i % cols) * gap, Math.floor(i / cols) * gap, opts);
    return { tris: new Float32Array(m.t), count: n };
  }
  /* Everything on one plate: the base, with its keycaps in rows in front of it. Returns null if it won't fit the bed. */
  function plate(opts = {}, bed = [256, 256]) {
    const b = base(opts), n = b.count, gap = 22, m = new Mesh();
    const baseW = b.size[0], baseD = b.size[1];
    /* keycap rows no wider than the base if they fit the bed that way, wider only when they have to be */
    let cols = Math.max(1, Math.min(n, Math.floor((baseW + 4) / gap)));
    const fits = c => { const r = Math.ceil(n / c); return Math.max(baseW, (c - 1) * gap + 18) <= bed[0] - 2 && baseD + 6 + (r - 1) * gap + 18 <= bed[1] - 2; };
    while (!fits(cols) && cols < n) cols++;
    const rows = Math.ceil(n / cols), capsW = (cols - 1) * gap + 18, capsD = (rows - 1) * gap + 18;
    const x0 = -(cols - 1) * gap / 2, y0 = -baseD / 2 - 6 - 9;
    for (let i = 0; i < n; i++) keycap(m, x0 + (i % cols) * gap, y0 - Math.floor(i / cols) * gap, { fit: opts.fit, up: !!opts.smooth });
    const W = Math.max(baseW, capsW), D = baseD + 6 + capsD;
    if (W > bed[0] - 2 || D > bed[1] - 2) return null;
    const caps = new Float32Array(m.t), all = new Float32Array(b.tris.length + caps.length);
    all.set(b.tris); all.set(caps, b.tris.length);
    return { tris: all, size: [W, D, b.size[2]], count: n };
  }
  /* check a mesh is closed: every edge used exactly twice, once each way */
  function closed(t) {
    const e = new Map(), k = (a, b) => a.map(v => v.toFixed(4)).join(',') + '|' + b.map(v => v.toFixed(4)).join(',');
    for (let i = 0; i < t.length; i += 9) {
      const v = [[t[i], t[i + 1], t[i + 2]], [t[i + 3], t[i + 4], t[i + 5]], [t[i + 6], t[i + 7], t[i + 8]]];
      for (let j = 0; j < 3; j++) { const key = k(v[j], v[(j + 1) % 3]); e.set(key, (e.get(key) || 0) + 1); }
    }
    let bad = 0;
    for (const [key, n] of e) { const [a, b] = key.split('|'); if (n !== 1 || e.get(b + '|' + a) !== 1) bad++; }
    return bad;
  }
  return { base, keycaps, plate, closed, PITCH };
})();
if (typeof module !== 'undefined') module.exports = FIDGET;
