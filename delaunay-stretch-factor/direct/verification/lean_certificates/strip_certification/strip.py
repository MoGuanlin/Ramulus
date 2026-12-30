"""Outward interval certificates for strip saturation and delayed exits. Run with python3 -B strip.py."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / 'profile_continuation'))
from profile import (R as A, R0 as T, PI, ZERO, Profile, ctx, need,
                     L, H, I as LEVELS)
from scalar import sinc, inv, cover, X0, S0
from faces import mu, sincp

def box(lo, hi):
    return A(lo).union(A(hi))

P = PI/2
a = T.sin()
b = A('.88')
F = PI-T
C = box('1.593498601845181', '1.593498601847181')
RL, RH = A('1.8740123'), A('1.87401231')
R = RL.union(RH)
X = box('1.28688', '1.28690')
trials = ZERO.union(b)
labels = box(-1, 1)
bd = box('.95', '1.6')
pmax = A('.003')


class Prices:
    def __init__(self):
        self.pr = Profile()
        need(LEVELS.contains(C) and T > A('.8317') and T < A('.8318'))
        need(self.pr.eval(RL,C)[1] < 0 and self.pr.eval(RH,C)[1] > 0)
        self.VR = self.pr.eval(R,C)[0]
        print("R in", R, "V(R) in", self.VR, flush=True)
        self.signs()

    def signs(self):
        d0 = inv(S0-S0.sin(),7)
        y0 = PI-X0-S0+d0
        need(X0 > A('1.28688') and X0 < A('1.28690'))
        need(y0 > A('1.17180') and y0 < A('1.17182'))
        need(d0 > 0 and S0 > d0 and S0 < T and S0 < 1)
        v = self.VR
        need(v > A('.0026') and v < A('.00262'))
        need(T < b and b < P and a > A('.739') and a < A('.740'))
        need(R > P and R < H and PI-R > T and F > H)
        need(C*T.cos()-1 < A('.074') and C*b.cos() > A('1.013'))
        need(2*v/(F-R) < A('.013') and 2*v/(F-R)**2 < A('.03'))
        need(C*a-A('.013') > A('.95') and C < A('1.6'))
        need(-1-C*A('2.1').cos()+A('.074') < 0)
        need(F+b < 2*PI-A('2.5'))
        need(-1-C*A('2.5').cos()-A('.22') > 0)
        need(2*C*box('2.1','2.5').sin()-A('.074')-2*A('.22')-A('.03') > 0)
        fc = (-1/C).acos()
        need(fc > R and fc < F and 1+C*R.cos() > 0)
        need(C*fc.sin()/(1+C*R.cos()) > 1/(F-R))
        need(A('.95')*(PI-R-T) > A('.074'))
        need(v/(F-R) > pmax*A('1.6'))
        vx, dx = self.pr.eval(X,C)[:2]
        need(vx+dx*(R-X) < 0)
        need(A('.074')+A('.22')*X < C-1)
        need(C*T.union(X+T).sin() > A('1.1'))
        need(2*a*A('.22')*P < A('.59'))
        need(b.sin()-a < A('.04') and P-A('.04') > A('1.31'))
        need(C*(1-(PI-A('2.1'))**2/6)-1 > A('.28'))
        need(2*a*A('.074')/(F-R) < A('.26') and 4*a*v/(F-R) < A('.26'))
        need(T > PI/4 and C > P)
        need((A('.90')-A('.975')*A('.90').sin()) < A('.08')+A('.08').sin())
        need(A('1.31')+A('.08') < R and A('1.31')+A('.90') < PI)
        print("scalar signs passed", flush=True)

    def pair(self, x, g):
        parts = []
        if not x > T:
            if g:
                parts.append((ZERO,ZERO))
            else:
                parts.append((C*x.cos()-1,-C*x.sin()))
        if not x < T and not x > R:
            y = x.intersection(T.union(R))
            val, dp = self.pr.eval(y,C)[:2]
            if g:
                val, dp = 1-C*y.cos()+val, C*y.sin()+dp
            parts.append((val,dp))
        if not x < R and not x > F:
            y = x.intersection(R.union(F))
            f = (y-R)/(F-R)
            val, dp = self.VR*(1-f*f), -2*self.VR*f/(F-R)
            if g:
                val, dp = 1-C*y.cos()+val, C*y.sin()+dp
            parts.append((val,dp))
        if not x < F:
            if g:
                parts.append((1-C*x.cos(),C*x.sin()))
            else:
                parts.append((ZERO,ZERO))
        v,d = parts[0]
        for val,der in parts[1:]:
            v,d = v.union(val),d.union(der)
        need(v.is_finite() and d.is_finite())
        return v,d

    def G(self,x):
        return self.pair(x,True)

    def B(self,x):
        return self.pair(x,False)[0]


def saturation(pr):
    def tight(x,s):
        al = x+s.sin()
        if al >= L and al <= H:
            return True
        st = sinc(s)
        d = inv(s-s.sin())
        sd = sinc(d)
        ratio = (1-st)*sd/((1+sd)*st)
        y = PI-al-d.sin()
        return pr.B(x) > ratio*pr.G(y)[0]
    cover((ZERO.union(R),trials),tight,(1,1),55)


def delayed(pr):
    def partials(g,gp,z,s,cs,st,j,sj,cj,se,p):
        js = (1+z*cs)/(1+cj)
        ps = (-sincp(s)*se/(st*st*(1+se))
              +(1/st+z)*sincp(j)*js/((1+se)*(1+se)))
        return (p*gp, (cj*g+sj*gp)/(1+cj), ps*g+p*(js-1)*gp)

    def midval(phi,z,s,ss):
        j = inv(s+z*ss,7)
        return j.sin()/ss*pr.G(phi-s+j)[0]

    def exclude(phi,z,s):
        ss,cs = s.sin_cos()
        u = phi-s
        al = phi+z*ss
        if (s>A('.53') and s<A('.87') and z<A('-.975') and
            u>A('1.02') and u<A('1.28') and al>A('1.14') and al<A('1.31')):
            return True
        j = inv(s+z*ss)
        r = u+j
        if r<T or r>F or r+j>A('2.5'):
            return True
        sj,cj = j.sin_cos()
        st,se = sinc(s),sinc(j)
        p = (1/st+z)*se/(1+se)
        if p < pmax and phi < PI-R:
            return True
        g,gp = pr.G(r)
        dp = gp.intersection(bd)
        if cj*g+sj*dp > 1+cj:
            return True
        k = (1+z*st)/(1+se)
        D = s*(sinc(s/2)**2/2+cs*k*k*sinc(j/2)**2/2-(1-k)**2*mu(s-j))
        if g*D-k*se*dp*(sinc(s-j)+cs) < 0:
            return True
        val = p*g
        si,co = phi.sin_cos()
        if val < pr.B(PI-phi) or val < z-C*co+pr.B(phi):
            return True
        j2 = inv(s-z*ss)
        sj2,cj2 = j2.sin_cos()
        se2 = sinc(j2)
        p2 = (1/st-z)*se2/(1+se2)
        g2,gp2 = pr.G(PI-phi-s+j2)
        if val-p2*g2-z+C*co < 0:
            return True
        fp,fz,fs = partials(g,gp,z,s,cs,st,j,sj,cj,se,p)
        op,oz,os = partials(g2,gp2,-z,s,cs,st,j2,sj2,cj2,se2,p2)
        m,n,t = phi.mid(),z.mid(),s.mid()
        if not (t>0 and t<b and n>-1 and n<1 and m>T and m<PI):
            return False
        at = t.sin()
        gain = midval(m,n,t,at)-midval(PI-m,-n,t,at)-n+C*m.cos()
        return (gain+(phi-m)*(fp+op-C*si)+(z-n)*(fz+oz-1)+(s-t)*(fs-os))<0
    cover((T.union(PI),labels,trials),exclude,(1,1,1),64)

if __name__ == "__main__":
    print("strip_certification, Arb precision", ctx.prec, flush=True)
    pr = Prices()
    saturation(pr)
    delayed(pr)
    print("PASS strip_certification")
