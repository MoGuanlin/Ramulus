// The interactive figure: a Delaunay triangulation whose points the reader can move.
(() => {
  const root = document.querySelector('.stretch');
  if (!root) return;
  const $ = s => root.querySelector(s), svg = $('.plane'), NS = 'http://www.w3.org/2000/svg';
  const layer = Object.fromEntries(['disks', 'edges', 'segment', 'path', 'points', 'ends'].map(n => [n, svg.appendChild(document.createElementNS(NS, 'g'))]));
  for (const n in layer) layer[n].setAttribute('class', n);
  const { ui: UI, sets: SETS } = JSON.parse($('.sets').textContent), WORST = 1.5934986, TOP = 1.6;
  const el = (name, attrs, parent) => { const e = document.createElementNS(NS, name); for (const k in attrs) e.setAttribute(k, attrs[k]); if (parent) parent.append(e); return e; };
  let pts = [], dots = [], size = 6, view = { s: 1, x: 0, y: 0, w: 0, h: 0 }, result = null;

  const px = p => [view.x + view.s * p[0], view.y - view.s * p[1]];
  const back = (x, y) => [(x - view.x) / view.s, (view.y - y) / view.s];

  // Twelve points that keep some distance from each other and from the border.
  function random() {
    for (;;) {
      const out = [];
      while (out.length < 12) {
        let best = null, d = -1;
        for (let k = 0; k < 8; k++) {
          const c = [Math.random() * 1.36, Math.random()], e = Math.min(...out.map(q => Geometry.dist(c, q)), 9);
          if (e > d) { d = e; best = c; }
        }
        out.push(best);
      }
      const r = Geometry.stretch(out);
      if (r.path.length > 3) return out;
    }
  }

  // Scale and position that show the whole point set.
  function fit() {
    const r = svg.getBoundingClientRect(), pad = Math.max(24, Math.min(44, r.width * .07));
    if (!r.width) return;
    const xs = pts.map(p => p[0]), ys = pts.map(p => p[1]);
    const box = [Math.min(...xs), Math.max(...xs), Math.min(...ys), Math.max(...ys)], s = Math.min((r.width - 2 * pad) / (box[1] - box[0] || 1), (r.height - 2 * pad) / (box[3] - box[2] || 1));
    view = { s, w: r.width, h: r.height, x: r.width / 2 - s * (box[0] + box[1]) / 2, y: r.height / 2 + s * (box[2] + box[3]) / 2 };
    svg.setAttribute('viewBox', `0 0 ${r.width} ${r.height}`);
  }

  function draw() {
    const P = pts.map(px), r = result = Geometry.stretch(pts), line = ids => ids.map(i => P[i].map(v => v.toFixed(2)).join(' ')).join('L');
    const u = r.path[0], v = r.path[r.path.length - 1];
    layer.edges.innerHTML = `<path d="${r.edges.map(e => 'M' + line(e)).join('')}"/>`;
    layer.path.innerHTML = r.path.length ? `<path d="M${line(r.path)}"/>` : '';
    layer.segment.innerHTML = r.path.length ? `<path d="M${line([u, v])}"/>` : '';
    const disks = $('.show-disks').checked && r.path.length ? Geometry.crossed(pts, r.tris, u, v).map(t => Geometry.circumcircle(...t.map(i => P[i])))
      .filter(c => c.r < 40 * view.w).map(c => `<circle cx="${c.x.toFixed(2)}" cy="${c.y.toFixed(2)}" r="${c.r.toFixed(2)}"/>`).join('') : '';
    layer.disks.innerHTML = `<g class="area">${disks}</g><g class="rim">${disks}</g>`;
    layer.ends.innerHTML = r.path.length ? [u, v].map(i => `<circle cx="${P[i][0].toFixed(2)}" cy="${P[i][1].toFixed(2)}" r="${(size + 1).toFixed(1)}"/>`).join('') : '';
    dots.forEach((d, i) => {
      d.setAttribute('transform', `translate(${P[i][0].toFixed(2)} ${P[i][1].toFixed(2)})`);
      d.setAttribute('class', r.path.includes(i) ? 'pt on' : 'pt');
    });
    $('.value').textContent = r.ratio.toFixed(4);
    $('.gap').textContent = (WORST - r.ratio).toFixed(4);
    $('.gauge .now').style.left = Math.min(100, (r.ratio - 1) / (TOP - 1) * 100) + '%';
  }

  let timer = 0;
  const say = () => { clearTimeout(timer); timer = setTimeout(() => { $('.live').textContent = UI.say.replace('{v}', result.ratio.toFixed(4)); }, 500); };

  function load(name, first) {
    const set = SETS[name];
    pts = (set.points && (first || !set.random) ? set.points : random()).map(p => [...p]);
    $('.show-disks').checked = !!set.disks;
    layer.points.replaceChildren();
    fit();
    const near = pts.map((p, i) => Math.min(...pts.map((q, k) => (k === i ? 9e9 : Geometry.dist(p, q)))) * view.s).sort((a, b) => a - b);
    size = Math.max(3, Math.min(7.5, near[near.length >> 2] * .42));
    dots = pts.map((_, i) => {
      const g = el('g', { class: 'pt', tabindex: i ? -1 : 0, role: 'button', 'aria-label': UI.point.replace('{i}', i + 1).replace('{n}', pts.length) }, layer.points);
      el('circle', { class: 'hit', r: 22 }, g); el('circle', { class: 'dot', r: size.toFixed(1) }, g);
      return g;
    });
    root.querySelectorAll('[data-set]').forEach(b => b.setAttribute('aria-pressed', b.dataset.set === name));
    $('.note').textContent = set.note;
    draw();
  }

  // A point stays inside the figure and never falls on another point.
  function move(i, x, y) {
    const q = [Math.max(9, Math.min(view.w - 9, x)), Math.max(9, Math.min(view.h - 9, y))];
    if (pts.some((p, k) => k !== i && Math.hypot(px(p)[0] - q[0], px(p)[1] - q[1]) < 2)) return;
    pts[i] = back(...q);
    draw();
  }

  let drag = null;
  const at = e => { const r = svg.getBoundingClientRect(); return [(e.clientX - r.left) * view.w / r.width, (e.clientY - r.top) * view.h / r.height]; };
  svg.addEventListener('pointerdown', e => {
    if (e.button || !e.target.closest('.pt')) return;
    const [x, y] = at(e), P = pts.map(px);
    let i = 0;
    P.forEach((p, k) => { if (Math.hypot(p[0] - x, p[1] - y) < Math.hypot(P[i][0] - x, P[i][1] - y)) i = k; });
    drag = { i, dx: P[i][0] - x, dy: P[i][1] - y };
    svg.setPointerCapture(e.pointerId); svg.classList.add('dragging'); dots[i].parentNode.append(dots[i]);
    e.preventDefault();
  });
  // A finger on a point moves the point, a finger anywhere else scrolls the page.
  svg.addEventListener('touchstart', e => { if (e.target.closest('.pt')) e.preventDefault(); }, { passive: false });
  svg.addEventListener('pointermove', e => { if (drag) { const [x, y] = at(e); move(drag.i, x + drag.dx, y + drag.dy); } });
  for (const t of ['pointerup', 'pointercancel']) svg.addEventListener(t, () => { if (drag) { drag = null; svg.classList.remove('dragging'); say(); } });

  layer.points.addEventListener('keydown', e => {
    const i = dots.indexOf(e.target.closest('.pt')), step = e.shiftKey ? 1 : 8, d = { ArrowLeft: [-step, 0], ArrowRight: [step, 0], ArrowUp: [0, -step], ArrowDown: [0, step] }[e.key];
    if (i < 0) return;
    if (d) { const p = px(pts[i]); move(i, p[0] + d[0], p[1] + d[1]); say(); e.preventDefault(); }
    const go = { PageDown: 1, PageUp: -1 }[e.key];
    if (go) { dots[i].setAttribute('tabindex', -1); const k = (i + go + dots.length) % dots.length; dots[k].setAttribute('tabindex', 0); dots[k].focus(); e.preventDefault(); }
  });

  root.querySelectorAll('[data-set]').forEach(b => b.addEventListener('click', () => { load(b.dataset.set); say(); }));
  $('.show-disks').addEventListener('change', draw);
  let width = 0;
  new ResizeObserver(() => { const w = svg.getBoundingClientRect().width; if (w && Math.abs(w - width) > .5) { width = w; fit(); draw(); } }).observe(svg);
  root.classList.add('ready');
  load('random', true);
  width = svg.getBoundingClientRect().width;
})();
