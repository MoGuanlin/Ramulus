// Delaunay triangulation, shortest paths and stretch factor of a small point set.
// Points are arrays [x, y]. Needs Delaunator (js/delaunator.min.js).
const Geometry = (() => {
  // Edges and triangles of the Delaunay triangulation.
  function triangulate(pts) {
    const d = Delaunator.from(pts), edges = [], tris = [];
    for (let e = 0; e < d.triangles.length; e++) {
      if (e > d.halfedges[e]) edges.push([d.triangles[e], d.triangles[e % 3 === 2 ? e - 2 : e + 1]]);
    }
    for (let t = 0; t < d.triangles.length; t += 3) tris.push([...d.triangles.slice(t, t + 3)]);
    // All points on one line: the triangulation is the path through the sorted points.
    if (!tris.length) for (let i = 1; i < d.hull.length; i++) edges.push([d.hull[i - 1], d.hull[i]]);
    return { edges, tris };
  }

  const dist = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);

  // Shortest paths from point s to all points along the edges (Dijkstra).
  function paths(pts, nb, s) {
    const n = pts.length, len = Array(n).fill(Infinity), prev = Array(n).fill(-1), done = Array(n).fill(false);
    len[s] = 0;
    for (;;) {
      let a = -1;
      for (let i = 0; i < n; i++) if (!done[i] && len[i] < Infinity && (a < 0 || len[i] < len[a])) a = i;
      if (a < 0) return { len, prev };
      done[a] = true;
      for (const [b, w] of nb[a]) if (len[a] + w < len[b]) { len[b] = len[a] + w; prev[b] = a; }
    }
  }

  // The pair of points with the largest ratio of path length to distance.
  function stretch(pts) {
    const { edges, tris } = triangulate(pts), nb = pts.map(() => []);
    for (const [a, b] of edges) { const w = dist(pts[a], pts[b]); nb[a].push([b, w]); nb[b].push([a, w]); }
    let best = { ratio: 1, path: [] };
    for (let s = 0; s < pts.length; s++) {
      const { len, prev } = paths(pts, nb, s);
      for (let t = 0; t < s; t++) {
        const r = len[t] / dist(pts[s], pts[t]);
        if (r > best.ratio && r < Infinity) {
          const path = [t];
          while (path[0] !== s) path.unshift(prev[path[0]]);
          best = { ratio: r, path };
        }
      }
    }
    return { ...best, edges, tris };
  }

  function circumcircle(a, b, c) {
    const bx = b[0] - a[0], by = b[1] - a[1], cx = c[0] - a[0], cy = c[1] - a[1], d = 2 * (bx * cy - by * cx);
    const x = (cy * (bx * bx + by * by) - by * (cx * cx + cy * cy)) / d, y = (bx * (cx * cx + cy * cy) - cx * (bx * bx + by * by)) / d;
    return { x: a[0] + x, y: a[1] + y, r: Math.hypot(x, y) };
  }

  // The triangles that the open segment from u to v crosses.
  function crossed(pts, tris, u, v) {
    const side = (p, q, r) => (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]);
    return tris.filter(t => {
      const s = t.map(i => (i === u || i === v ? 0 : side(pts[u], pts[v], pts[i])));
      const x = t.map(i => (pts[i][0] - pts[u][0]) * (pts[v][0] - pts[u][0]) + (pts[i][1] - pts[u][1]) * (pts[v][1] - pts[u][1]));
      const L = dist(pts[u], pts[v]) ** 2, cut = [];
      for (let k = 0; k < 3; k++) {
        const m = (k + 1) % 3;
        if (s[k] === 0) cut.push(x[k]);
        if (s[k] * s[m] < 0) cut.push(x[k] + (x[m] - x[k]) * s[k] / (s[k] - s[m]));
      }
      if (cut.length < 2) return false;
      return Math.min(L, Math.max(...cut)) - Math.max(0, Math.min(...cut)) > 1e-9 * L;
    });
  }
  return { triangulate, stretch, circumcircle, crossed, dist };
})();
if (typeof module !== 'undefined') module.exports = Geometry;
