"""Verify all inequalities that Section 8 of the paper lists.

    python -I verify.py                (Python 3, python-flint; a few minutes on 4 processors)

It prints one line for each assertion. The exit code is 0 if all of them are proved."""
import multiprocessing as mp
import sys
import time

sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import checks
import contact
import signs
from functions import *

LINES, GOOD = [], True


def claim(name, ok, note=''):
    global GOOD
    GOOD = GOOD and bool(ok)
    print('%-7s %-46s %s' % ('proved' if ok else 'FAILED', name, note), flush=True)


def between(lo, x, hi): return dec(lo) < x and x < dec(hi)


def profile_all(sol, name, end=END):
    """Proposition 4.2 for all C in the ball sol.C."""
    dom = []
    k = 0
    while not dom or dom[-1].upper() <= end.upper():
        dom.append(hull(T.lower() if k == 0 else T + k*STEP, T + (k + 1)*STEP))
        k += 1
    val = [sol(r) for r in dom]
    ok = all(v[0] > 0 and v[0] < PI/2 and v[2] > dec('0.0025') and abs(v[3]) < dec('0.22') and v[4] > 0
             and v[4] < dec('0.8') and sol.C*r.sin() + v[3] > dec('0.95') and sol.C*r.sin() + v[3] < dec('1.6')
             for r, v in zip(dom, val))
    claim(name, ok and dom[-1].upper() > end.upper(), '%d intervals' % len(dom))
    return dom, val


def part_one():
    """The solution for all C in I, and the point of contact."""
    sol = Solution(I)
    profile_all(sol, 'Proposition 4.2')
    ok, z = contact.solve(sol)
    C, x, s = z
    claim('Proposition 4.3 (b)', ok and C_LO < C and C < C_HI,
          'C = %s, x = %s, s = %s' % tuple(a.str(20) for a in z))
    e = eta(s)
    y = PI - x - s + e
    claim('the numbers in (4.12)', between('1.28688', x, '1.28689') and between('0.71225', s, '0.71226')
          and between('0.02935', e, '0.02936') and between('1.17180', y, '1.17181')
          and between('0.0449', e.sin()/s.sin(), '0.0450'), 'y = %s, eta = %s' % (y.str(12), e.str(10)))
    bx, by = sol(x, (0,))[0], sol(y, (0,))[0]
    claim('Proposition 4.4: beta at x_* and at y_*', between('0.595', bx, '0.596') and between('0.688', by, '0.689'),
          '%s, %s' % (bx.str(8), by.str(8)))
    box = [arb(contact.R0.mid(), contact.RAD), arb(contact.S0.mid(), contact.RAD)]
    ok, n, deep, _ = cover(grid((box[0].lower(), box[0].upper(), 1), (box[1].lower(), box[1].upper(), 1)),
                           contact.convex(sol, dec('0.001')))
    claim('Proposition 4.3 (a)', ok, '%d boxes, %d halvings' % (n, deep))


def numbers(fn):
    """Proposition 4.4 and the constants in the proofs."""
    sol = fn.sol
    dom, val = profile_all(sol, 'the same bounds for C between C_LO and C_HI')
    claim('Proposition 4.4: R, V(R)', between('1.8740123', fn.R, '1.87401231') and between('0.0026', fn.VR, '0.00262'),
          'R = %s, V(R) = %s' % (fn.R.str(12), fn.VR.str(8)))
    m = [v for r, v in zip(dom, val) if r.lower() < dec('1.35')]
    claim('Proposition 4.4: beta, beta\' on [T, 1.35]', all(v[1] < 0 and 1 + v[0].cos()*v[1] > dec('0.2') for v in m), '')
    claim('Proposition 4.4: b, r_1', between('1.0692', fn.b, '1.0693') and between('1.0190416', fn.r1, '1.0190425'),
          'b = %s, r_1 = %s' % (fn.b.str(10), fn.r1.str(12)))
    C, b = fn.C, fn.b
    k = PI/2 - b + b.sin() - C*(T + b).sin() + 2*b.sin()*(C*T.cos() - 1)
    claim('Lemma 5.5: k(T, b) < 0', k < 0, 'k(T, b) = %s' % k.str(6))
    claim('the constants in (V1), (V2) and Lemma 4.5', between('0.8317', T, '0.8318') and between('2.3098', F, '2.3099')
          and C*T.cos() - 1 < dec('0.074') and fn.curv > -dec('0.03') and 1 + C*fn.R.cos() < dec('0.53')
          and F - fn.R > dec('0.43') and C*C - 1 > dec('1.24')**2, '')


def cover_job(job):
    i, k, n = job
    name, test, boxes = JOBS[i]
    return i, cover(boxes[k::n], test)


def sign_job(i):
    case, box = SIGNS[i]
    ctx.prec = 64
    cnt = signs.Count()
    try:
        signs.search(box, case, cnt)
    except ArithmeticError as e:
        return case, False, str(e), cnt.depth, 0, 0
    return case, True, cnt.boxes, cnt.depth, cnt.times, cnt.corner


JOBS = SIGNS = None


def main():
    global JOBS, SIGNS
    t0 = time.time()
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else mp.cpu_count()
    part_one()
    fn = Functions(Solution(hull(C_LO, C_HI)))
    checks.fn = signs.fn = fn
    numbers(fn)
    JOBS = checks.tasks()
    SIGNS = signs.first_boxes()
    n = 4
    with mp.get_context('fork').Pool(procs) as pool:
        got = {}
        for i, (ok, count, deep, open_) in pool.imap_unordered(
                cover_job, [(i, k, n) for i, j in enumerate(JOBS) for k in range(n) if j[2][k::n]]):
            g = got.setdefault(i, [True, 0, 0, ''])
            got[i] = [g[0] and ok, g[1] + count, max(g[2], deep), g[3] or open_]
        for i in sorted(got):
            g = got[i]
            claim(JOBS[i][0], g[0], '%d boxes, %d halvings' % (g[1], g[2]) if g[0] else 'open box %s' % g[3])
        for name, ok in signs.corner():
            claim('Lemma 6.8: ' + name, ok, '')
        tot = {c: [True, 0, 0, 0, 0] for c in range(3)}
        for case, ok, count, deep, times, corner in pool.imap_unordered(sign_job, range(len(SIGNS))):
            g = tot[case]
            if not ok:
                g[0] = False
                print(count)
                continue
            tot[case] = [g[0], g[1] + count, max(g[2], deep), g[3] + times, g[4] + corner]
        for case, name in ((0, 'T <= y <= F'), (1, 'F <= y <= pi'), (2, 'y = F')):
            g = tot[case]
            claim('Proposition 6.7, ' + name, g[0],
                  '%d boxes, %d halvings, %d intervals for t, %d in the corner' % tuple(g[1:]))
    print('%s, %.0f s' % ('all proved' if GOOD else 'NOT ALL PROVED', time.time() - t0))
    return 0 if GOOD else 1


if __name__ == '__main__':
    sys.exit(main())
