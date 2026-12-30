"""Validated shooting and profile enclosures (Appendix A.1–A.2). Use verify.py for the full check."""
from pathlib import Path
from flint import arb as R, arb_series as Series, arb_mat, ctx

HERE = Path(__file__).resolve().parent
ctx.prec = 200
N = 18
ctx.cap = N + 3
zero, one = R(0), R(1)
L = R.pi()/2
X0 = list(map(R, ('1.593498601846173', '-.283907624539494',
                  '.712253165880650', '.561160971069982')))
hinge = R('-.82')
lo, hi = R('-.88'), R('.31')


def need(ok, *message):
    if not ok:
        raise ArithmeticError(*message)


def symmetric(r):
    return R(0, r.abs_upper())


def cosine_root():
    y = zero.union(one)
    for _ in range(8):
        m = y.mid()
        y = y.intersection(m-(m-m.cos())/(1+y.sin()))
    need(y > R('.739'), y, 'H lower')
    need(y < R('.740') and y.rad() < R('1e-50'), y, 'H upper/precision')
    return y


H = cosine_root()
a = L-H
end = L+H


def w_at(q):
    # q denotes a known nonnegative point, possibly enclosed by a ball.
    need(q >= 0 and q < R('2.32'), 'small-angle inverse domain', q)
    v = q-q.sin()
    need(v < 1+one.sin(), 'w < 1', q)
    y = zero.union(one)
    for _ in range(7):
        m = y.mid()
        y = y.intersection(m-(m+m.sin()-v)/(1+y.cos()))
    need(y.is_finite(), 'w', q)
    return y


def geometry(q, w):
    """Requires sin(q)>0. Supply enclosures for both arguments."""
    s, c = q.sin_cos()
    v, y = w.sin_cos()
    need(s > 0 and y > 0, 'angle denominator', q, w)
    d = q-w
    wd = (1-c)/(1+y)
    wdd = (s+v*wd*wd)/(1+y)
    r = v/s
    rd = (y*wd-r*c)/s
    rdd = (y*wdd-v*wd*wd-2*rd*c+r*s)/s
    return d, 1-wd, -wdd, r, rd, rdd


def rhs(g, t, C):
    s, c = g.sin_cos()
    A, B = C*c, C*s
    Q = 1-B-3*A*t+(2+B)*t*t
    need(0 < t and t < 1 and Q < 0, 'regular domain', g, t, Q)
    return (1-t*t)*(1-B-A*t)/Q


def raw(g, t, C):
    """V0, V0', V0'', A, B, before the hinge correction."""
    s, c = g.sin_cos()
    A, B = C*c, C*s
    l = (1-t*t).sqrt()
    need(l > 0, 'profile ell', g, t)
    l3 = l*l*l
    return ((1-2*t*t+A*t*t*t)/l3+B/l, (A-t)/l3+B*t/l,
            (A*t*(2-t*t)-1)/l3, A, B)


def jets(g, state, C, n):
    """Coefficients through order n. Optional last two components U, Yc."""
    s, c = Series([g, 1], prec=n+1).sin_cos()
    A, B = c*C, s*C
    u = [state[0]]
    for i in range(n):
        t = Series(u, prec=i+1)
        t2 = t*t
        p = (1-t2)*(1-B-A*t)/(1-B-3*A*t+(2+B)*t2)
        need(p.prec > i and p[i].is_finite(), 'T coefficient', g, i)
        u.append(p[i]/(i+1))
    if len(state) == 1:
        return [u]
    t = Series(u, prec=n+1)
    l = (1-t*t).sqrt()
    E = (1/t).integral().exp()
    U = E*state[1]
    Y = E*(state[2]+((c/l-s*l/t)/E).integral())
    need(U.prec > n and Y.prec > n, 'sensitivity precision')
    return [u, [U[i] for i in range(n+1)], [Y[i] for i in range(n+1)]]


def step(g, state, C, radius, n=N):
    """Taylor model on the closed interval [g-radius,g+radius]."""
    need(radius > 0, 'step radius')
    G = g+symmetric(radius)
    box = [state[0]+symmetric(2*radius)]
    t = box[0]
    need(abs(rhs(G,t,C)) < 2, 'flow tube', G, t)
    if len(state) == 3:
        U, Y = (z+symmetric(12*radius) for z in state[1:])
        s, c = G.sin_cos()
        l = (1-t*t).sqrt()
        need(abs(U/t) < 12 and abs(Y/t+c/l-s*l/t) < 12, 'variation tube')
        box += [U, Y]
    at = jets(g,state,C,n-1)
    over = jets(G,box,C,n)
    for v, wide in zip(at, over, strict=True):
        need(wide[n].is_finite(), 'Taylor residual')
        v.append(wide[n])
    return at


def evaluate(coefs, h):
    value = coefs[-1]
    for c in reversed(coefs[:-1]):
        value = value*h+c
    need(value.is_finite(), 'polynomial evaluation')
    return value


def advance(g, t, C, target, count, variations):
    v = [t, one, zero] if variations else [t]
    h = (target-g)/count
    radius = abs(h).upper()
    for i in range(count):
        M = step(g+i*h, v, C, radius, 11 if variations else N)
        v = [evaluate(row, h) for row in M]
    return v


def matches(X, jac):
    C, g, q, t = X
    d, dp, dd, r, rp, rr = geometry(q, w_at(q))
    j = -g-d
    need(hinge < -H and -H < j and j < g and g < hi, 'match domains')
    state_h = advance(g,t,C,-H,160,jac)
    state_j = advance(g,t,C,j,48,jac)
    V, P, V2, A, B = raw(g,t,C)
    v, p, v2, aj, bj = raw(j,state_j[0],C)
    vh, ph, _, _, bh = raw(-H,state_h[0],C)
    W, W1 = v+1+bj, p+aj
    F = [vh+1+bh, V-1-B-r*W, P-A+r*W1, -rp*W+r*W1*dp]
    if not jac:
        return F
    # Fixed-argument V sensitivities, followed by the moving evaluations.
    l = (1-t*t).sqrt()
    Q = 1-B-3*A*t+(2+B)*t*t
    VT, VC = -t*Q/(l**5), g.cos()*t**3/l**3+g.sin()/l
    tg = rhs(g,t,C)
    cols = []
    for i in range(4):
        dc, dg, dq, dt = [int(m==i) for m in range(4)]
        dj = -dg-dp*dq
        Y0 = VT*(dt-tg*dg)+VC*dc

        def vary(x, state, slope, second, dx):
            tx, U, K = state
            y = U*Y0+K*dc
            l = (1-tx*tx).sqrt()
            s, c = x.sin_cos()
            dv = y+slope*dx
            dv1 = y/tx+(c/l-s*l/tx)*dc+second*dx
            db, da = s*dc+C*c*dx, c*dc-C*s*dx
            return dv, dv1, db, da

        dV, dP, dB, dA = vary(g,[t,one,zero],P,V2,dg)
        dv, dpj, db, da = vary(j,state_j,p,v2,dj)
        dW, dW1 = dv+db, dpj+da
        dvh, _, dbh, _ = vary(-H,state_h,ph,zero,0)
        cols.append([dvh+dbh, dV-dB-rp*dq*W-r*dW,
                     dP-dA+rp*dq*W1+r*dW1,
                     -rr*dq*W-rp*dW+(rp*dp+r*dd)*dq*W1+r*dp*dW1])
    return arb_mat(cols).transpose()


def column(v):
    return arb_mat([[x] for x in v])


def midmatrix(A):
    return arb_mat([[A[i,j].mid() for j in range(A.ncols())] for i in range(A.nrows())])


def norm(A):
    need(all(A[i,j].is_finite() for i in range(A.nrows()) for j in range(A.ncols())),
         'nonfinite matrix')
    return max(sum(abs(A[i,j]).upper() for j in range(A.ncols())).upper()
               for i in range(A.nrows()))


def isolate():
    radius = R('1e-10')
    X = [x+symmetric(radius) for x in X0]
    J = matches(X, True)
    M = midmatrix(midmatrix(J).inv())
    I = arb_mat([[int(i==j) for i in range(4)] for j in range(4)])
    rate = norm(I-M*J)
    f0 = column(matches(X0, False))
    shift = norm(M*f0)
    print('initial contraction rate <=',rate.str(6),'center step <=',shift.str(6))
    need(rate < R('1e-5') and shift < R('6e-12'), 'initial contraction', rate, shift)
    # Use the same derivative enclosure on the segment to the root.
    point = column(X0)-M*f0
    reply = [point[i,0].mid() for i in range(4)]
    need(all(abs(x-y) < radius for x,y in zip(reply,X0)), 'iterate outside')
    error = norm(M*column(matches(reply,False)))/(1-rate)
    print('root sup error <=',error.str(6))
    need(error < R('2e-22'), 'narrowing',error)
    X = [x+symmetric(R('1e-21')) for x in reply]
    floor18 = (1593498601846181497, -283907624545059410,
               712253165885382071, 561160971073498774)
    for name, x, n in zip(('C','g*','q*','t*'),X,floor18,strict=True):
        need(n < x*10**18 and x*10**18 < n+1, 'decimal enclosure',name,x)
        print(name,x.str(23))
    need(X[0] > L and X[0] < R('1.593498602'), 'level range')
    return X


class Profile:
    def __init__(self, X):
        self.C, g, self.qstar, t = X
        self.gstar = g
        self.nodes = {}
        anchor = -145*one/512
        t0 = advance(g, t, self.C, anchor, 1, False)[0]
        self.fill(512, -145, 160, 1, t0)
        t1 = self.fill(512, -145, -384, -1, t0)
        t2 = self.fill(2048, -1536, -1760, -1, t1)
        self.fill(8192, -7040, -7224, -1, t2)
        need(len(self.nodes)==955, 'profile mesh size')
        print('Taylor nodes checked', len(self.nodes))
        b0, b1 = R('-.8793242643'), R('-.8793242639')
        need(lo < b0 and b1 < R('-.878') and self.point(b0)[0] < 0
             and self.point(b1)[0] > 0, 'zero bracket', self.point(b0), self.point(b1))
        self.b = b0.union(b1)
        need(0 < self.point(self.b)[1] and self.point(self.b)[1] < self.point(self.b)[3],
             'initial slope')
        need(self.point(hi)[1] > self.point(hi)[3], 'final slope')
        need(1+self.C*self.b.sin() < 0, 'W(b)')
        print('zero b', self.b, 'slope at right', (self.point(hi)[1]/self.point(hi)[3]).str(12))

    def fill(self, scale, first, last, direction, t):
        h, C = one/scale, self.C
        for i in range(first, last+direction, direction):
            g = i*h
            coeff = step(g,[t],C,h)[0]
            self.nodes[scale,i] = coeff
            # On the full symmetric cell verify all shape bounds by Taylor.
            delta = symmetric(h)
            G = g+delta
            T = evaluate(coeff,delta)
            need(rhs(G,T,C) < 0, "T decreasing",G,T)
            V, P, _, A, B = raw(g,t,C)
            _, _, Vpp, AG, BG = raw(G,T,C)
            PG = P+delta*Vpp
            need(AG > 1 and BG < 1 and PG > one/50, 'shape', G, PG)
            need(V-1-B+delta*(P-A+delta*(Vpp+BG)/2) > one/250,
                 'Z0', G)
            for r in (zero, one/50):
                need(Vpp+BG*(PG-r)/AG > 0, 'u increasing',G,T,Vpp,PG)
            if i != last:
                t = evaluate(coeff, direction*h)
        return t

    def t_at(self, g):
        # g must be a point or a very narrow ball. The mesh overlaps.
        x = g.mid()
        scale = 512 if x >= -3*one/4 else (2048 if x >= -55*one/64 else 8192)
        i = int((x*scale+one/2).floor().unique_fmpz())
        off = g-i*one/scale
        need(abs(off) <= one/scale, 'lookup exceeds proved cell', g, i)
        return evaluate(self.nodes[scale,i],off)

    def point(self, g, correction=None):
        t = self.t_at(g)
        V, P, Vpp, A, B = raw(g,t,self.C)
        if correction is None:
            need(g < hinge or g > hinge, 'specify side at hinge')
            correction = (g < hinge)
        if correction:
            return V+(hinge-g)/50, P-one/50, Vpp, A, B
        return V, P, Vpp, A, B
