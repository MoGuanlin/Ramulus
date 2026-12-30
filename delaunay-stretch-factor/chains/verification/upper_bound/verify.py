"""Full upper-bound and shooting interval check (Appendix A.1–A.3). Run with python3 -B verify.py."""
from pathlib import Path
from functools import cached_property
from collections import Counter
from shooting import (R, zero, one, L, H, a, end, hinge, lo, hi, need,
                     raw, geometry, w_at, Profile, isolate)

HERE = Path(__file__).resolve().parent


class Span:
    def __init__(self, left, right):
        need(left < right, 'unordered endpoints', left,right)
        self.l, self.r = left, right
        self.m = (left+right)/2
        self.h = (right-left)/2
        self.I = left.union(right)

    @cached_property
    def halves(self):
        return type(self)(self.l,self.m), type(self)(self.m,self.r)


class Angle(Span):
    @cached_property
    def center(self):
        return geometry(self.m, w_at(self.m))

    @cached_property
    def full(self):
        w0, w1 = w_at(self.l), w_at(self.r)
        _, dp, dd, r, rp, rr = geometry(self.I, w0.union(w1))
        d = (self.l-w0).union(self.r-w1)
        return d, dp, dd, r, rp, rr


def mesh(cls, low, high, n):
    y = [low+(high-low)*i/n for i in range(n+1)]
    return [cls(u,v) for u,v in zip(y,y[1:])]


def cover(test, x, y, counts, depth=0):
    outcome = test(x,y)
    if outcome:
        counts[outcome] += 1
        counts['depth'] = max(counts['depth'],depth)
        return
    need(depth < 52, 'unresolved rectangle', x.I, y.I, counts)
    if x.h.mid() > y.h.mid():
        for z in x.halves:
            cover(test,z,y,counts,depth+1)
    else:
        for z in y.halves:
            cover(test,x,z,counts,depth+1)


def line(test,q,counts,depth=0):
    outcome = test(q)
    if outcome:
        counts[outcome] += 1
        counts['depth'] = max(counts['depth'],depth)
        return
    need(depth < 35, 'unresolved line',q.I,counts)
    for z in q.halves:
        line(test,z,counts,depth+1)


class Global(Profile):
    def slope(self, g, left=False):
        _, P, _, A, _ = self.point(g,left)
        return P/A

    def W(self, g):
        V, _, _, _, B = self.point(g,False)
        return V+1+B+(hinge-g).max(zero)/50

    def We(self, s):
        if s < -H:
            return zero
        return self.W(s.max(-H).min(hi))+2*self.C*(s.max(hi).sin()-hi.sin())

    def We_range(self, s):
        need(s > -2 and s < 1, 'extended W range',s)
        if s < -H:
            return zero, zero
        i, j = s.lower(), s.upper()
        val = self.We(i).union(self.We(j))
        if s > hi:
            return val, 2*self.C*s.cos()
        i, j = i.max(-H).min(hi), j.max(-H).min(hi)
        deriv = self.C*i.union(j).cos()*(1+self.slope(i).union(self.slope(j)))
        if not s > -H:
            deriv = deriv.union(zero)
        if not s < hi:
            deriv = deriv.union(2*self.C*s.cos())
        return val, deriv

    def W_range(self, g):
        i, j = g.lower(), g.upper()
        val = self.W(i).union(self.W(j))
        deriv = self.C*g.cos()*(1+self.slope(i).union(self.slope(j)))
        if g < hinge:
            deriv -= one/50
        elif not g > hinge:
            deriv -= zero.union(one/50)
        return val, deriv

    def smooth(self, g):
        need(g > hinge and g < hi, 'smooth domain',g)
        t = self.t_at(g.lower()).union(self.t_at(g.upper()))
        V, P, V2, A, B = raw(g,t,self.C)
        return V+1+B, P+A, V2-B, V2+B

    def convex_delta(self, k, q):
        K = k.union(self.gstar)
        Q = q.union(self.qstar)
        w = w_at(Q.lower()).union(w_at(Q.upper()))
        d, dp, dd, r, rp, rr = geometry(Q,w)
        s = -K-d
        need(s > -H and s < hi, 'Delta branch',s)
        _, _, _, Z2 = self.smooth(K)
        W, W1, W2, _ = self.smooth(s)
        gg = Z2-r*W2
        gq = rp*W1-r*W2*dp
        qq = -rr*W+(2*rp*dp+r*dd)*W1-r*W2*dp*dp
        return gg > 0 and gg*qq-gq*gq > 0

    def outer(self):
        need(self.We(-lo) < 5 and 5*250 < 1535,'small q')
        need(R('1.28') < L-w_at(L) and L-w_at(L) < R('1.29'),'d(L)')
        counts = Counter()
        angles = mesh(Angle,one/16,L,32)
        for left, k0, k1 in ((True,lo,hinge),(False,hinge,hi)):
            def test(k,q):
                d, dp, _, r, rp, _ = q.full
                S = -k.I-d
                W, W1 = self.We_range(S)
                dm, _, _, rm, _, _ = q.center
                V, _, _, _, B = self.point(k.m,left)
                value = V-1-B-rm*self.We(-k.m-dm)
                U = self.slope(k.l,left).union(self.slope(k.r,left))
                kg = self.C*k.I.cos()*(U-1)+r*W1
                qg = -rp*W+r*W1*dp
                if value > k.h*abs(kg)+q.h*abs(qg):
                    return 'mean value'
                if (abs(k.I-self.gstar) < one/64 and abs(q.I-self.qstar) < one/64
                        and self.convex_delta(k.I,q.I)):
                    return 'convexity'

            for k in mesh(Span,k0,k1,1 if left else 8):
                for q in angles:
                    cover(test,k,q,counts)
        need(counts['convexity'] > 0,'missing outer contact')
        print('(8.9) small q and',dict(counts))

    def central1(self):
        def test(q):
            d, dp, dd, r, rp, rr = q.full
            k0 = (q.I-a)/2-d
            k = k0.max(self.b)
            s = ((a-q.I)/2).min(-d-self.b)
            _, Wk1 = self.W_range(k)
            W, W1 = self.W_range(s)
            kp = one/2-dp
            if k0 < self.b:
                kp = zero
            elif not k0 > self.b:
                kp = kp.union(zero)
            slope = -Wk1*kp-rp*W+r*W1*(dp+kp)
            dm, _, _, rm, _, _ = q.center
            km = ((q.m-a)/2-dm).max(self.b)
            value = -self.W(km)-rm*self.W(-dm-km)
            if value > q.h*abs(slope):
                return 'mean value'
            if q.I > end-one/32:
                Q = q.I.union(end)
                w = w_at(Q.lower()).union(w_at(Q.upper()))
                d, dp, dd, r, rp, rr = geometry(Q,w)
                k = (Q-a)/2-d
                kp = one/2-dp
                s = (a-Q)/2
                need(k > self.b, 'G1 clipped contact')
                _, K1, K2, _ = self.smooth(k)
                W, W1, W2, _ = self.smooth(s)
                if -K2*kp*kp+K1*dd-rr*W+rp*W1-r*W2/4 > 0:
                    return 'convexity'

        counts = Counter()
        for q in mesh(Angle,L,end,32):
            line(test,q,counts)
        need(counts['convexity'] > 0,'missing central contact')
        print('(8.13)',dict(counts))

    def knots(self):
        b = self.b
        data = [(zero,zero,-1-self.C*b.sin())]
        for start, finish, left, n in ((b,hinge,True,32), (hinge,hi,False,96)):
            for i in range(n+1):
                g = ((n-i)*start+i*finish)/n
                V, P, _, A, B = self.point(g,left)
                u, p = P/A, -1-B
                D = (zero if left and i == 0 else V)+p*u
                need(data[-1][0] < u, 'knot order', g, u)
                data.append((u,D,p))
        need(len(data)==131 and data[-1][0] > 1, 'height coverage')
        print('height intervals',len(data)-1)
        return data

    def cubic(self):
        data = self.knots()
        C = self.C
        xs = mesh(Span,zero,one,8)
        qs = mesh(Angle,L,end,16)
        slides, wedges = Counter(), Counter()

        for (u0,D0,p0),(u1,D1,p1) in zip(data,data[1:]):
            dp = p0.union(p1)
            m = (D1-D0)/(u1-u0)

            def slide(x,z):
                U, X = z.I, x.I
                D = (D0+(U-u0)*dp).intersection(D1+(U-u1)*dp)
                t = ((1-X)*(1+X)).nonnegative_part().sqrt()
                e = 1-X*X*X
                ratio = (1+X+X*X)/(1+X)
                r2 = C*C-(1+e*dp)**2
                if r2 > 0 and ((1+X*U)*r2.sqrt()-t
                               +t*ratio*X*((X+U)*dp-D)-3*t*X*X*D > 0):
                    return 'direct'

            def wedge(q,u):
                dm, _, _, rm, _, _ = q.center
                xm = -q.m.cos()
                km = (H-dm).min(-one*41/40+3*(q.m-L)/4+63*u.m/100)
                value = ((1-xm**3)*(D0+(u.m-u0)*m)
                         -(1-u.m)*(1+C*km.sin())-rm*self.W(-dm-km))
                U, Q = u.I, q.I
                d, dq, _, r, rq, _ = q.full
                sQ, cQ = Q.sin_cos()
                x, e = -cQ, 1+cQ*cQ*cQ
                k1 = -one*41/40+3*(Q-L)/4+63*U/100
                k = k1.min(H-d)
                s = (-d-k1).max(-H)
                W, W1 = self.W_range(s)
                kq, ku = -dq, zero
                if k1 < H-d:
                    kq, ku = 3*one/4, 63*one/100
                elif not k1 > H-d:
                    kq, ku = kq.union(3*one/4), ku.union(63*one/100)
                D = D0+(U-u0)*m
                sk, ck = k.sin_cos()
                Fk = r*W1-(1-U)*C*ck
                Fq = -3*x*x*sQ*D-rq*W+r*W1*dq+Fk*kq
                Fu = e*m+1+C*sk+Fk*ku
                if value > q.h*abs(Fq)+u.h*abs(Fu):
                    return 'mean value'

            span = Span(u0,u1)
            for x in xs:
                cover(slide,x,span,slides)
            for q in qs:
                cover(wedge,q,span,wedges)
        need(slides['direct'] >= 8*130 and wedges['mean value'] >= 16*130,
             'incomplete cubic checks')
        print('(7.12)',dict(slides))
        print('(8.15)',dict(wedges))


def main():
    p = Global(isolate())
    p.outer()
    p.central1()
    p.cubic()
    print('PASS')


if __name__ == '__main__':
    main()
