// Theme switch. A short script in the head of the page applies a saved choice.
(() => {
  const root = document.documentElement, btn = document.querySelector('.theme-btn'), system = matchMedia('(prefers-color-scheme: dark)');
  if (!btn) return;
  const dark = () => root.dataset.theme ? root.dataset.theme === 'dark' : system.matches;
  const sync = () => btn.setAttribute('aria-pressed', String(dark()));
  btn.hidden = false; sync(); system.addEventListener('change', sync);
  btn.addEventListener('click', () => {
    root.dataset.theme = dark() ? 'light' : 'dark';
    try { localStorage.setItem('ramulux-theme', root.dataset.theme); } catch {}
    sync();
  });
})();

// Copy buttons.
document.querySelectorAll('.copy').forEach(b => b.addEventListener('click', async () => {
  const code = b.closest('.code').querySelector('code'), name = b.dataset.name ||= b.textContent;
  try { await navigator.clipboard.writeText(code.textContent); b.textContent = b.dataset.done; b.classList.add('done'); } catch {
    const r = document.createRange(); r.selectNodeContents(code); const s = getSelection(); s.removeAllRanges(); s.addRange(r); b.textContent = b.dataset.sel;
  }
  setTimeout(() => { b.textContent = name; b.classList.remove('done'); }, 1800);
}));

// The best chain is drawn when it comes into view, and again on request.
(() => {
  const best = document.querySelector('.best');
  if (!best || !window.IntersectionObserver || !matchMedia('(prefers-reduced-motion: no-preference)').matches) return;
  const again = best.querySelector('.again');
  best.classList.add('wait');
  new IntersectionObserver((e, o) => {
    if (!e.some(x => x.isIntersecting)) return;
    o.disconnect(); best.classList.replace('wait', 'play'); again.hidden = false;
  }, { threshold: .3 }).observe(best);
  again.addEventListener('click', () => { best.classList.remove('play'); best.getBoundingClientRect(); best.classList.add('play'); });
})();

// The menu on small screens closes after a choice.
document.querySelectorAll('.menu a').forEach(a => a.addEventListener('click', () => { a.closest('details').open = false; }));
