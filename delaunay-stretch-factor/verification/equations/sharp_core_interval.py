"""Interval Taylor integration of the characteristic at the matching root, and
interval jets of second order in two variables.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

from flint import arb, arb_series, ctx
import certify_coupled_contact as match

a, interval, encode = match.a, match.interval, match.encode
ROOT = Path(__file__).resolve().parent


def decode(x):
    if isinstance(x, dict) and 'mid' in x and 'rad' in x:
        m,e=x['mid'];r,f=x['rad']
        return a(Q(int(m))*Q(2)**e)+arb(0,a(Q(int(r))*Q(2)**f).upper())
    if isinstance(x,dict): return {k:decode(v) for k,v in x.items()}
    if isinstance(x,list): return [decode(v) for v in x]
    return x


def rational(x):
    m,e=x.man_exp()
    return Q(int(m))*Q(2)**int(e)


def coefficients(tau,s,U,D,T,n):
    assert ctx.cap>=n+1
    cs=[s]
    for k in range(n):
        ts=arb_series([tau,1],prec=k+1)
        ss=arb_series(cs,prec=k+1)
        rhs=T*match.field(-D+T*ts,ss,U)[0]
        cs.append(rhs[k]/(k+1))
    return cs


def horner(cs,x):
    v=cs[-1]
    for c in reversed(cs[:-1]):v=c+x*v
    return v


class Core:
    def __init__(self,bits=256,count=512,order=12):
        ctx.prec=bits;ctx.cap=order+2
        path=ROOT/f'results/coupled_contact_{bits}.json'
        raw=json.loads(path.read_text())
        assert raw['status']=='PASS_UNIQUE_COUPLED_MATCHING_ROOT'
        for name,sha in raw['sources'].items():
            src=ROOT/name if name.endswith('.py') else ROOT/'results'/name
            assert hashlib.sha256(src.read_bytes()).hexdigest()==sha
        data=decode(raw)
        self.U,self.s0,self.end,self.sw_s,self.sw_t=data['krawczyk_image']
        self.D=data['D'];self.start=-self.D
        # Integrate to a fixed rational phase, slightly beyond the contact.
        self.integration_end=a('-.2838');self.T=self.integration_end+self.D
        assert self.integration_end>self.end
        self.restart=-self.end-self.sw_s-self.sw_t
        self.a_contact=(self.sw_s+self.sw_t)/2
        self.count=count;self.order=order;self.bits=bits
        self.source_certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest()
        h=a(Q(1,count));zh=interval(0,Q(1,count));s=self.s0
        self.cells=[]
        for i in range(count):
            tau=a(Q(i,count));tb=interval(Q(i,count),Q(i+1,count))
            fs=self.T*match.field(self.start+self.T*tau,s,self.U)[0]
            speed=abs(fs).upper()+1
            for attempt in range(12):
                tube=s+arb(0,(h*speed).upper())
                assert tube>0 and tube<1
                pp=self.start+self.T*tb
                den=1+2*tube*tube-self.U*(3*tube*pp.cos()+(1-tube*tube)*pp.sin())
                assert den<0
                ft=self.T*match.field(pp,tube,self.U)[0]
                reach=s+zh*ft
                if tube.lower()<reach.lower() and reach.upper()<tube.upper():break
                speed*=2
            else:raise AssertionError('scalar Picard inclusion')
            mid=s.mid()
            cs=coefficients(tau,mid,self.U,self.D,self.T,order)
            rem=coefficients(tb,tube,self.U,self.D,self.T,order+1)[-1]
            gs=self.T*match.field(pp,tube,self.U)[1]
            initial_deviation=s-mid
            final=(horner(cs,h)+h**(order+1)*rem
                   +(h*gs).exp()*initial_deviation).intersection(s+h*ft)
            self.cells.append(dict(tau=tau,coefficients=cs,remainder=rem,
                                   tube=tube,final=final,denominator=den,
                                   initial_deviation=initial_deviation,gs=gs))
            s=final
        self.final=s

    def control(self,p):
        tau=(p+self.D)/self.T
        lo=max(Q(0),rational(tau.lower()));hi=min(Q(1),rational(tau.upper()))
        assert lo<=hi, ('outside certified phase interval',str(p))
        first=max(0,int(lo*self.count));last=min(self.count-1,int(hi*self.count))
        answer=None
        for i in range(first,last+1):
            cell=self.cells[i]
            left=max(lo,Q(i,self.count));right=min(hi,Q(i+1,self.count))
            if left>right:continue
            dt=interval(left-Q(i,self.count),right-Q(i,self.count))
            value=(horner(cell['coefficients'],dt)+dt**(self.order+1)*cell['remainder']
                   +(dt*cell['gs']).exp()*cell['initial_deviation'])
            value=value.intersection(cell['tube'])
            answer=value if answer is None else answer.union(value)
        assert answer is not None
        return answer

    def fields(self,p):
        s=self.control(p);d=(1-s*s).sqrt()
        f,fp=match.fields(p,s,self.U)
        fpp=(fp-self.U*(s*p.sin()/d+d*p.cos()))/s
        return f,fp,fpp


class Jet:
    """Two independent variables; full Hessian and interval chain rule."""
    def __init__(self,v,g=None,h=None):
        self.v=a(v);self.g=list(map(a,g or [0,0]))
        self.h=[[a(x) for x in row] for row in (h or [[0,0],[0,0]])]
    @staticmethod
    def cast(x):return x if isinstance(x,Jet) else Jet(x)
    def __add__(self,b):
        b=self.cast(b)
        return Jet(self.v+b.v,[self.g[i]+b.g[i] for i in range(2)],
                   [[self.h[i][j]+b.h[i][j] for j in range(2)] for i in range(2)])
    __radd__=__add__
    def __neg__(self):return Jet(-self.v,[-x for x in self.g],[[-x for x in row] for row in self.h])
    def __sub__(self,b):return self+-self.cast(b)
    def __rsub__(self,b):return self.cast(b)+-self
    def __mul__(self,b):
        b=self.cast(b)
        return Jet(self.v*b.v,[self.g[i]*b.v+self.v*b.g[i] for i in range(2)],
            [[self.h[i][j]*b.v+self.g[i]*b.g[j]+self.g[j]*b.g[i]+self.v*b.h[i][j]
              for j in range(2)] for i in range(2)])
    __rmul__=__mul__
    def compose(self,v,d,dd):
        return Jet(v,[d*x for x in self.g],
                   [[dd*self.g[i]*self.g[j]+d*self.h[i][j] for j in range(2)] for i in range(2)])
    def reciprocal(self):
        assert not self.v.contains(0)
        return self.compose(1/self.v,-1/self.v**2,2/self.v**3)
    def __truediv__(self,b):return self*self.cast(b).reciprocal()
    def __rtruediv__(self,b):return self.cast(b)*self.reciprocal()
    def sin(self):return self.compose(self.v.sin(),self.v.cos(),-self.v.sin())
    def cos(self):return self.compose(self.v.cos(),-self.v.sin(),-self.v.cos())
    def sqrt(self):
        assert self.v>0
        v=self.v.sqrt();return self.compose(v,1/(2*v),-1/(4*v**3))
    def asin(self):
        d=(1-self.v*self.v).sqrt();assert d>0
        return self.compose(self.v.asin(),1/d,self.v/d**3)


def contact_residual(core,p,aa):
    p=Jet(p,[1,0]);aa=Jet(aa,[0,1]);q=-p-2*aa
    bb=(aa/aa.cos()).asin()
    ss=(bb+aa).sin();tt=(bb-aa).sin()
    delta=(2*aa).sin()*(bb-p-aa).sin()
    fp=p.compose(*core.fields(p.v));fq=q.compose(*core.fields(q.v))
    return 2*aa-core.U*delta+tt*fq-ss*fp


def cap_residual_xy(core,x,y):
    """The residual at the point (x,y) of the unit square. The caps are the points with a<=a_max."""
    span=core.end+core.D
    p=-core.D+span*Jet(x,[1,0]);q=-core.D+span*Jet(y,[0,1])
    aa=-(p+q)/2
    bb=(aa/aa.cos()).asin()
    ss=(bb+aa).sin();tt=(bb-aa).sin()
    delta=(2*aa).sin()*(bb-p-aa).sin()
    fp=p.compose(*core.fields(p.v));fq=q.compose(*core.fields(q.v))
    return 2*aa-core.U*delta+tt*fq-ss*fp
