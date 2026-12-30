"""Closed integer-interval certificate for the limiting figure and label slope (Appendix A.4–A.5)."""
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
from collections import Counter

HERE = Path(__file__).resolve().parent
S = 10**42


def require(ok, *why):
    if not ok:
        raise ArithmeticError(why)


def up(n, d):
    return -((-n)//d)


class IV:
    """Endpoints in units 1/S. No implicit conversion from float."""
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, 'bad endpoints', lo, hi)
        self.lo, self.hi = lo, hi

    def __repr__(self):
        return '[' + str(self.lo) + ',' + str(self.hi) + ']e-42'

    def bounds(self, digits=13):
        require(0 <= digits <= 42, 'output precision')
        d = 10**(42-digits)
        return self.lo//d, up(self.hi, d)

    def __add__(self, b):
        b = iv(b)
        return IV(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __sub__(self, b):
        b = iv(b)
        return IV(self.lo - b.hi, self.hi - b.lo)

    def __rsub__(self, b):
        return iv(b) - self

    def __mul__(self, b):
        if type(b) is int:
            x, y = self.lo*b, self.hi*b
            return IV(min(x, y), max(x, y))
        b = iv(b)
        p = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return IV(min(p)//S, up(max(p), S))

    __rmul__ = __mul__

    def inv(self):
        if self.hi < 0:
            return -((-self).inv())
        require(self.lo > 0, 'division by a box meeting zero', self)
        return IV(S*S//self.hi, up(S*S, self.lo))

    def __truediv__(self, b):
        if type(b) is int and b > 0:
            return IV(self.lo//b, up(self.hi, b))
        return self * iv(b).inv()

    def __rtruediv__(self, b):
        return self.inv() * b

    def __abs__(self):
        return IV(max(0, self.lo, -self.hi), max(-self.lo, self.hi))

    def mid(self):
        return raw((self.lo + self.hi)//2)


def raw(n):
    return IV(n, n)


@lru_cache(None)
def const(x):
    require(type(x) in (int, str, Fraction), 'nonrational', x)
    z = Fraction(x)*S
    return IV(z.numerator//z.denominator, up(z.numerator, z.denominator))


def iv(x):
    return x if isinstance(x, IV) else const(x)


def span(l, h):
    return IV(iv(l).lo, iv(h).hi)


def hull(*xs):
    return IV(min(x.lo for x in xs), max(x.hi for x in xs))


def sq(x):
    a = abs(iv(x))
    return a*a


def sqrt(x):
    require(x.lo >= 0, 'sqrt domain', x)
    return IV(isqrt(x.lo*S), isqrt(x.hi*S)+1)


def check(name, x, l, h):
    require(iv(l).hi < x.lo and x.hi < iv(h).lo, name, x, 'outside', l, h)


def positive(name, x):
    require(x.lo > 0, name, x)


ZERO, ONE = iv(0), iv(1)
UNIT = IV(-1, 1)
ORDER_TRIG = 50
require(S*2**ORDER_TRIG < factorial(ORDER_TRIG), 'trig remainder')
COEFF = [iv(Fraction((-1)**(i//2), factorial(i))) for i in range(ORDER_TRIG)]


def cs(x):
    """(cos x, sin x), polynomials through degree 49 plus both errors."""
    x = iv(x)
    require(abs(x).hi <= 2*S, 'trig range', x)
    y = sq(x)
    c, s = COEFF[-2:]
    for k in range(ORDER_TRIG-4, -1, -2):
        c, s = COEFF[k]+y*c, COEFF[k+1]+y*s
    return c+UNIT, x*s+UNIT


class Vec:
    __slots__ = ('x', 'y')

    def __init__(self, x, y):
        self.x, self.y = iv(x), iv(y)

    def __add__(self, b):
        return Vec(self.x+b.x, self.y+b.y)

    def __sub__(self, b):
        return Vec(self.x-b.x, self.y-b.y)

    def __mul__(self, k):
        return Vec(self.x*k, self.y*k)

    def __neg__(self):
        return Vec(-self.x, -self.y)

    def J(self):
        return Vec(self.x, -self.y)

    def I(self):
        return Vec(-self.y, self.x)

    def dot(self, b):
        return self.x*b.x + self.y*b.y

    def norm(self):
        return sqrt(sq(self.x)+sq(self.y))

    def mid(self):
        return Vec(self.x.mid(), self.y.mid())


def e(x):
    return Vec(*cs(x))


def isolate(f, l, r, count=100):
    """Increase through zero. Retain both signed ends."""
    l, r = iv(l), iv(r)
    require(l.lo == l.hi and r.lo == r.hi and l.lo < r.lo, 'initial bracket')
    positive('negative left residual', -f(l))
    positive('positive right residual', f(r))
    for _ in range(count):
        m = span(l, r).mid()
        v = f(m)
        if v.hi < 0:
            l = m
        elif v.lo > 0:
            r = m
        else:
            raise ArithmeticError(('bisection sign', m, v))
    return span(l, r)


C0, g0, q0 = map(iv, ('1.593498601846173', '-.283907624539494', '.712253165880650'))
H = isolate(lambda x: x-cs(x)[0], 0, 1, 126)
check('H', H, '.73908', '.73909')
positive('cos 1.5', cs('1.5')[0])
positive('-cos 1.6', -cs('1.6')[0])


def wz(C, x, t):
    cf, sf = cs(x)
    a, b = C*cf, C*sf
    tt = sq(t)
    c = sqrt(1-tt)
    V = (1-2*tt+a*t*tt)/(c*(1-tt)) + b/c
    return V+1+b, V-1-b


def data(C, x, t):
    cf, sf = cs(x)
    a, b = C*cf, C*sf
    tt = sq(t)
    Q = 1-b-3*a*t+(2+b)*tt
    positive('negative Q', -Q)
    return Q, (1-tt)*(1-b-a*t)/Q, cf, sf


def anchor(C):
    t = span('.8768', '.8769')
    data(C, -H, t)
    cf, sf = cs(-H)
    c = sqrt(1-sq(t))
    positive('partial W in C at anchor', cf*t*sq(t)/(c*(1-sq(t)))+sf*(1+1/c))
    # W is affine in C at a given t.
    return hull(*(isolate(lambda z: wz(raw(k), -H, z)[0], '.8768', '.8769')
                  for k in sorted(set((C.lo, C.hi)))))


def switch(q):
    def one(qi):
        k = qi-cs(qi)[1]
        return isolate(lambda z: z+cs(z)[1]-k, '.0293', '.0294')
    return hull(*(one(raw(k)) for k in sorted(set((q.lo, q.hi)))))


def conv(a, b, m, first=0):
    return sum((a[i]*b[m-i] for i in range(first, m+1)), ZERO)


def jets(C, x, t0, h0, n):
    """Rows 1..n for t,h,Re A,Im A,F_A in run M. x is the base argument."""
    cf, sf = cs(x)
    X, Y, t, h = [cf], [sf], [t0], [h0]
    a, b, B2, tt, Q, num, dt = [], [], [], [], [], [], []
    cc, c, r, rc, v, sa, ca = [], [], [], [], [], [], []
    rows = []
    for k in range(n):
        z = ONE if k == 0 else ZERO
        a.append(C*X[k])
        b.append(C*Y[k])
        B2.append(2*z+b[k])
        tt.append(conv(t, t, k))
        cc.append(z-tt[k])
        at = conv(a, t, k)
        Q.append(z-b[k]-3*at+conv(B2, tt, k))
        num.append(z-b[k]-at)
        if not k:
            positive('jets Q', -Q[0])
            positive('jets t', t[0])
            positive('jets c^2', cc[0])
            c.append(sqrt(cc[0]))
        else:
            c.append((cc[k]-sum((c[i]*c[k-i] for i in range(1, k)), ZERO))/(2*c[0]))
        dt.append((conv(cc, num, k)-conv(Q, dt, k, 1))/Q[0])
        r.append((h[k]-conv(t, r, k, 1))/t[0])
        rc.append((r[k]-conv(c, rc, k, 1))/c[0])
        v.append(rc[k]-r[k])
        sa.append(conv(Y, c, k)+conv(X, t, k))
        ca.append(conv(X, c, k)-conv(Y, t, k))
        t.append(dt[k]/(k+1))
        h.append(-r[k]/(k+1))
        rows.append((t[-1], h[-1], conv(v, sa, k)/(k+1), -conv(v, ca, k)/(k+1), v[k]/(k+1)))
        X.append(-Y[k]/(k+1))
        Y.append(X[k]/(k+1))
    return rows


def polynomial(rows, y):
    out = rows[-1]
    for r in reversed(rows[:-1]):
        out = tuple(r[i]+y*out[i] for i in range(5))
    return out


STEPS, DT, ORDER = 228, iv('.002'), 14
END = DT*STEPS
require(DT.lo == DT.hi and END.lo == iv('.456').lo == END.hi, 'time mesh')
P = e(-2*H).I()


class Flow:
    def __init__(self, C):
        self.C = C
        self.rows = []
        row = (anchor(C), H, P.x, P.y, 2*H)
        for k in range(STEPS):
            left = -H + k*DT
            xs = left + span(0, DT)
            ts = row[0]+span('-.004', '.002')
            check('t tube', ts, 0, 1)
            vel = data(C, xs, ts)[1]
            enclosed = row[0] + span(0, DT)*vel
            require(ts.lo < enclosed.lo <= enclosed.hi < ts.hi, 'first exit', k, ts, enclosed)
            positive('h left', row[1])
            hs = span(0, row[1])
            coeff = [row] + jets(C, left, row[0], row[1], ORDER-1)
            coeff.append(jets(C, xs, ts, hs, ORDER)[-1])
            require(len(coeff) == ORDER+1, 'Taylor rows')
            self.rows.append(coeff)
            row = polynomial(coeff, DT)
        require(len(self.rows) == STEPS, 'time steps')

    def at(self, x):
        # Queries concern the true part in [-H, -H+.456]. At joins the
        # enclosures may protrude very slightly by repeated use of H.
        y = x+H
        lo, hi = max(0, y.lo), min(END.hi, y.hi)
        require(lo <= hi, 'no valid time', x)
        first, last = min(lo//DT.lo, STEPS-1), min(hi//DT.lo, STEPS-1)
        values = []
        for i in range(first, last+1):
            dx = IV(max(0, lo-i*DT.lo), min(DT.hi, hi-i*DT.lo))
            values.append(polynomial(self.rows[i], dx))
        return tuple(hull(*v) for v in zip(*values))

    def shape(self):
        part = 8
        for i, coeff in enumerate(self.rows):
            for m in range(part):
                y = span(DT*m/part, DT*(m+1)/part)
                x = -H+i*DT+y
                t = polynomial(coeff, y)[0]
                Q, tp, cf, sf = data(self.C, x, t)
                check('control', t, '.56', '.88')
                check('t prime', tp, '-.78', '-.62')
                positive('Q slack', iv('-.2')-Q)
                c = sqrt(1-sq(t))
                check('sin alpha', sf*c+cf*t, '.25', '.34')
                positive('cos alpha', cf*c-sf*t-iv('.93'))
                positive('minus sin beta', cf*t-sf*c-iv('.7'))
                if x.hi >= iv('-.400').lo:
                    positive('cos beta U', cf*c+sf*t-iv('.4'))
        print('profile range tests', STEPS*part, 'closed intervals')


class Model:
    def __init__(self, flow, g, q):
        self.flow, self.C, self.g, self.q = flow, flow.C, g, q
        w = self.w = switch(q)
        u = self.u = g+q-w
        self.j = -u
        check('u', u, '.3989', '.399')
        positive('j>-H', H-u)
        positive('j<g', g+u)
        positive('end coverage', END-(g+H))
        self.cq, self.sq = cs(q)
        self.cw, self.sw = cs(w)
        self.rho = self.sw/self.sq
        check('rho', self.rho, 0, '.05')

    def values(self, x, W):
        # value, first and second x derivatives, anchored C and Cx derivatives.
        C = self.C
        t, h, ax, _, _ = self.flow.at(x)
        cf, sf = cs(x)
        a, b = C*cf, C*sf
        cc = 1-sq(t)
        c = sqrt(cc)
        w, z = wz(C, x, t)
        z1 = -t/(cc*c)+b*t/c+a*(1/(cc*c)-1)
        z2 = a*t/c-b*(1/(cc*c)-1)-(1-b-a*t)/(cc*c)
        zd = ax/h
        z1d = (zd+(1/c-1)*(sf*c+cf*t))/t
        if W:
            return w, z1+2*a, z2-2*b, zd+2*sf, z1d+2*cf
        return z, z1, z2, zd, z1d

    def stationary(self, central=False):
        r, sq0, cq, sw, cw = self.rho, self.sq, self.cq, self.sw, self.cw
        wp = (1-cq)/(1+cw)
        wpp = (sq0+sw*sq(wp))/(1+cw)
        jp = wp-1
        rp = (cw*wp-r*cq)/sq0
        rpp = (cw*wpp-sw*sq(wp)-2*rp*cq+r*sq0)/sq0
        z, z1, z2, zd, z1d = self.values(self.g, False)
        w, w1, w2, wd, w1d = self.values(self.j, True)
        D, dg, dq = z-r*w, z1+r*w1, -rp*w-r*w1*jp
        dc, dcg, dcq = zd-r*wd, z1d+r*w1d, -rp*wd-r*w1d*jp
        dgg, dgq = z2-r*w2, rp*w1+r*w2*jp
        dqq = -rpp*w-2*rp*w1*jp-r*(w2*sq(jp)+w1*wpp)
        if central:
            print('center D, Dg, Dq in 1e-18', [v.bounds(18) for v in (D, dg, dq)])
            positive('central residual', iv('1e-13')-abs(D))
            positive('central gradient', iv('1e-24')-sq(dg)-sq(dq))
        else:
            gap = iv('.003')
            det = (dgg-gap)*(dqq-gap)-sq(dgq)
            print('box DC, DCg, DCq in 1e-10', [v.bounds(10) for v in (dc, dcg, dcq)])
            print('box Dgg, Dgq, Dqq, shifted determinant in 1e-10',
                  [v.bounds(10) for v in (dgg, dgq, dqq, det)])
            check('DC', dc, 2, 3)
            positive('mixed norm', 100-sq(dcg)-sq(dcq))
            positive('first minor', dgg-gap)
            positive('second minor', det)


def full_box():
    return Model(Flow(C0+span('-1e-8', '1e-8')), g0+span('-1e-6', '1e-6'), q0+span('-1e-6', '1e-6'))


def xy(name, z, xl, xh, yl, yh):
    check(name+' x', z.x, xl, xh)
    check(name+' y', z.y, yl, yh)


class Figure:
    def __init__(self, m):
        self.m = m
        g, q, w, u = m.g, m.q, m.w, m.u
        self.E, self.B, self.D = e(g+q), e(g-q), e(u-w)
        _, self.hj, x, y, self.fj = m.flow.at(m.j)
        self.aj = Vec(x, y)
        self.scale = m.sw/self.hj
        # End of M and U, respectively.
        (A, F, _), _, h, _, _, _ = self.run(False, ONE)
        self.R, self.F0 = h/m.sq, F
        self.O = A-self.E*self.R
        (A, f, _), _, h, _, _, _ = self.run(True, ONE)
        self.k, self.f = h/m.sq, f
        self.d = A-self.E.J()*self.k
        self.tau = Vec(self.d.x/(1-self.k), self.d.y/(1+self.k))
        self.Linf = f/(1-self.k)
        self.T = self.O+self.tau*self.R
        self.L = F+self.R*self.Linf
        self.scales = [self.R]
        for _ in range(4):
            self.scales.append(self.scales[-1]*self.k)

    def run(self, U, s):
        """M or native U. Return point/label/forward unit tangent for A and Y,
        followed by h, center, radius and profile value."""
        m = self.m
        start = m.j if U else -H
        x = start + (m.g-start)*s
        t, h, xx, yy, F = m.flow.at(x)
        A = Vec(xx, yy)
        if U:
            h = h*self.scale
            A = self.D+(A-self.aj).J()*self.scale
            F = 2*m.sw+(F-self.fj)*self.scale
        c = sqrt(1-sq(t))
        n = e(x)
        alpha, beta = n*c+n.I()*t, n*c-n.I()*t
        va, vy = -alpha.I(), beta.I()
        gap = n.I()*(2*h)
        if U:
            alpha, va, vy, gap = alpha.J(), va.J(), vy.J(), gap.J()
        r = h/t
        return (A, F, va), (A-gap, F-2*h, vy), h, A-alpha*r, r, t

    def geometry(self):
        m = self.m
        check('w', m.w, '.0293', '.0294')
        check('sin g', cs(m.g)[1], '-.281', '-.28')
        check('arc start', m.g-m.q, -1, 0)
        check('arc end', m.u-m.w, 0, '.37')
        check('switch span', 2*(m.q-m.w), 0, 2)
        xy('P', P, '.995', '.996', '.092', '.093')
        xy('E', self.E, '.909', '.910', '.4153', '.4154')
        xy('B', self.B, '.543', '.544', '-.840', '-.839')
        xy('D', self.D, '.932', '.933', '.361', '.362')
        M0, M1 = self.run(False, ZERO), self.run(False, ONE)
        U0, U1 = self.run(True, ZERO), self.run(True, ONE)
        xy('AM', M1[0][0], '1.046', '1.047', '-.076', '-.075')
        xy('YM', M1[1][0], '.830', '.831', '-.818', '-.817')
        xy('AU', U1[0][0], '.932', '.933', '.362', '.363')
        xy('YU', U1[1][0], '.919', '.920', '.408', '.409')
        for run in (U0, U1):
            xy('oU', run[3], '.888', '.892', '.374', '.376')
        xy('O', self.O, '.509', '.510', '-.322', '-.321')
        xy('d', self.d, '.899', '.900', '.377', '.378')
        xy('tau', self.tau, '.9337', '.9338', '.3643', '.3644')
        xy('T', self.T, '1.061', '1.062', '-.107', '-.105')
        positive('p end < q', m.sq-M1[-1])
        positive('p start U > w', U0[-1]-m.sw)
        t0 = M0[-1]
        positive('initial center coefficient', cs(H)[1]-H*sqrt(1-sq(t0))/t0)
        check('initial radius U', U0[-2], 0, '.047')
        check('R', self.R, '.591', '.592')
        check('kappa', self.k, '.037', '.0371')
        check('norm tau', self.tau.norm(), '1.0022', '1.0025')
        positive('tip projection', (self.tau-self.E).dot(e(m.g))-iv('.037'))
        positive('tip determinant', self.D.I().dot(self.tau)-iv('.0023'))
        check('F0', self.F0, 0, 2)
        check('f', self.f, 0, '.1')
        check('Linf', self.Linf, 0, '.11')
        check('L', self.L, 0, 2)
        check('2 sin q', 2*m.sq, 0, '1.4')
        print('R, kappa, tau.x, tau.y, T.x, L in 1e-10',
              [v.bounds(10) for v in (self.R, self.k, self.tau.x, self.tau.y, self.T.x, self.L)])

    @lru_cache(None)
    def point(self, piece, s):
        """s a rational in [0,1]. Return physical point, label and forward unit tangent."""
        require(0 <= s <= 1, 'normalized argument', s)
        tag, level = piece
        s = iv(s)
        if tag == 'Z':
            require(level == -1, 'central arc')
            a = 2*H*s
            v = e(-a)
            return v.I(), a, v
        if tag == 'W':
            require(level >= 0, 'switch arc')
            m = self.m
            turn = 2*(m.q-m.w)*s
            z = e(m.g-m.q+turn)
            f, v = turn-2*m.sq, z.I()
        else:
            require(tag in ('A', 'Y'), 'run curve', tag)
            z, f, v = self.run(level >= 0, s)[0 if tag == 'A' else 1]
        if level == -1:
            return z, f, v
        require(0 <= level <= 3, 'period index')
        z = z-self.tau
        if level % 2:
            z, v = z.J(), v.J()
        k = self.scales[level]
        return self.T+z*k, self.L+(f-self.Linf)*k, v


def follows(a, b):
    t, i = a
    s, j = b
    return (((t, s) == ('Z', 'A') and i == j == -1) or
            ((t, s) == ('W', 'A') and i == j and i >= 0) or
            ((t, s) in (('A', 'Y'), ('Y', 'W')) and j == i+1))


def rays(z):
    y = 1-abs(z.y)
    return sqrt(sq(z.x)+sq(IV(max(0, y.lo), max(0, y.hi))))


def products(fig):
    K = iv('1.30')
    count = Counter()
    tailrad = 2*fig.scales[4]
    positive('tail vs axis', K*(rays(fig.T)-tailrad)-abs(fig.L)-tailrad)

    @lru_cache(None)
    def ball(a, l, r):
        z, f, _ = fig.point(a, (l+r)/2)
        radius = max((f-fig.point(a, l)[1]).hi, (fig.point(a, r)[1]-f).hi)
        require(radius >= 0, 'radius')
        return z, f, raw(radius)

    def proj(parts, horizontal=False):
        mid = [fig.point(a, (l+r)/2)[2] for a, l, r in parts]
        d = Vec(1, 0) if horizontal else sum(mid, Vec(0, 0)).mid()
        length = d.norm()
        # The angle changes by <= 2 * distance in normalized parameter.
        return length.lo > 0 and all(
            (K*(v.dot(d)-length*iv(r-l))-length).lo > 0
            for v, (_, l, r) in zip(mid, parts))

    def cover(a, b, l=Fraction(0), r=Fraction(1), u=Fraction(0), v=Fraction(1), depth=0):
        count['max depth'] = max(count['max depth'], depth)
        require(depth < 64, 'unresolved product', a, b, l, r, u, v)
        z, f, ra = ball(a, l, r)
        if b == 'axis':
            if l == 0 and a in (('Z', -1), ('Y', -1)) and proj([(a, l, r)], True):
                count['axis projection'] += 1
                return
            dist, diff, rb = rays(z), abs(f), ZERO
        elif b == 'tail':
            dist, diff, rb = (z-fig.T).norm(), abs(f-fig.L), tailrad
        else:
            if a == b and proj([(a, min(l, u), max(r, v))]):
                count['diagonal'] += 1
                return
            if ((follows(a, b) and proj([(a, l, 1), (b, 0, v)])) or
                    (follows(b, a) and proj([(b, u, 1), (a, 0, r)]))):
                count['join'] += 1
                return
            y, g, rb = ball(b, u, v)
            dist, diff = (z-y).norm(), abs(f-g)
        if (K*(dist-ra-rb)-diff-ra-rb).lo > 0:
            count['ball'] += 1
            return
        count['splits'] += 1
        if b in ('axis', 'tail') or ra.hi >= rb.hi:
            w = (l+r)/2
            cover(a, b, l, w, u, v, depth+1)
            cover(a, b, w, r, u, v, depth+1)
        else:
            w = (u+v)/2
            cover(a, b, l, r, u, w, depth+1)
            cover(a, b, l, r, w, v, depth+1)

    root = [(s, -1) for s in 'ZAY']
    levels = [[(s, j) for s in 'WAY'] for j in range(4)]
    tasks = []
    for start, family in enumerate((root, levels[0])):
        for i, a in enumerate(family):
            tasks.extend((a, b) for b in family[i:])
            for group in levels[start:]:
                tasks.extend((a, b) for b in group)
            tasks.append((a, 'tail'))
    tasks.extend((a, 'axis') for family in [root]+levels for a in family)
    require(len(set(tasks)) == len(tasks) == 96, 'coverage')
    for a, b in tasks:
        cover(a, b)
    require(sum(count[k] for k in ('diagonal', 'join', 'axis projection', 'ball'))
            == len(tasks)+count['splits'], 'leaf count')
    print('products', len(tasks), 'plus tail vs axis', dict(count))


def main():
    Model(Flow(C0), g0, q0).stationary(True)
    m = full_box()
    m.flow.shape()
    m.stationary()
    small = Model(Flow(C0+span('-1e-13', '1e-13')),
                  g0+span('-1e-9', '1e-9'), q0+span('-1e-9', '1e-9'))
    fig = Figure(small)
    fig.geometry()
    products(fig)
    print('PASS')


if __name__ == '__main__':
    main()
