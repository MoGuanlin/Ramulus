#!/usr/bin/env python3
"""Interval Taylor integration of the characteristic and its sensitivities."""
from fractions import Fraction as Q
from flint import arb, arb_series, ctx
def a(x):
    if isinstance(x, arb):
        return x
    x = Q(x)
    return arb(x.numerator)/x.denominator


def interval(lo, hi):
    return a(lo).union(a(hi))


def encode(x):
    if isinstance(x, arb):
        assert x.is_finite()
        m,e=x.mid().man_exp(); r,f=x.rad().man_exp()
        return dict(mid=[str(m),int(e)],rad=[str(r),int(f)],display=str(x))
    if isinstance(x,dict): return {k:encode(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)): return [encode(v) for v in x]
    return x


class Dual:
    def __init__(self,v,ds=None):
        self.v=a(v)
        self.ds=[a(0)]*5 if ds is None else list(map(a,ds))
    @staticmethod
    def cast(v): return v if isinstance(v,Dual) else Dual(v)
    def __add__(self,b):
        b=self.cast(b); return Dual(self.v+b.v,[x+y for x,y in zip(self.ds,b.ds)])
    __radd__=__add__
    def __neg__(self): return Dual(-self.v,[-x for x in self.ds])
    def __sub__(self,b): return self+-self.cast(b)
    def __rsub__(self,b): return self.cast(b)+-self
    def __mul__(self,b):
        b=self.cast(b)
        return Dual(self.v*b.v,[x*b.v+self.v*y for x,y in zip(self.ds,b.ds)])
    __rmul__=__mul__
    def reciprocal(self):
        assert not self.v.contains(0)
        return Dual(1/self.v,[-x/(self.v*self.v) for x in self.ds])
    def __truediv__(self,b): return self*self.cast(b).reciprocal()
    def __rtruediv__(self,b): return self.cast(b)*self.reciprocal()
    def sin(self): return Dual(self.v.sin(),[x*self.v.cos() for x in self.ds])
    def cos(self): return Dual(self.v.cos(),[-x*self.v.sin() for x in self.ds])
    def sqrt(self):
        assert self.v>0
        q=self.v.sqrt(); return Dual(q,[x/(2*q) for x in self.ds])
    def asin(self):
        q=(1-self.v*self.v).sqrt()
        assert q>0
        return Dual(self.v.asin(),[x/q for x in self.ds])


def field(p,s,U):
    ss=1-s*s; cp=p.cos(); sp=p.sin()
    n=ss*(1-U*(s*cp+sp))
    d=1+2*s*s-U*(3*s*cp+ss*sp)
    ns=-2*s*(1-U*(s*cp+sp))-U*ss*cp
    ds=4*s-U*(3*cp-2*s*sp)
    nu=-ss*(s*cp+sp)
    du=-(3*s*cp+ss*sp)
    return n/d,(ns*d-n*ds)/(d*d),(nu*d-n*du)/(d*d)


def rhs(tau,y,U,D,T):
    p=-D+tau*T
    f,fs,fu=field(p,y[0],U)
    return [T*f,T*(fs*y[1]+fu),T*fs*y[2]]


def coefficients(tau,y,U,D,T,order):
    assert ctx.cap >= order+1
    coeff=[[v] for v in y]
    for n in range(order):
        ys=[arb_series(row,prec=n+1) for row in coeff]
        ts=arb_series([tau,1],prec=n+1)
        deriv=rhs(ts,ys,U,D,T)
        for row,v in zip(coeff,deriv):
            row.append(v[n]/(n+1))
    return coeff


def flow(U,s0,end,D,count=512,order=12):
    T=end+D
    assert T>0
    y=[s0,a(0),a(1)]
    h=a(Q(1,count)); zh=interval(0,Q(1,count))
    tubes=[]
    for i in range(count):
        tau=a(Q(i,count)); tb=interval(Q(i,count),Q(i+1,count))
        f0=rhs(tau,y,U,D,T)
        speed=[abs(v).upper()+1 for v in f0]
        for _ in range(12):
            tube=[v+arb(0,(h*b).upper()) for v,b in zip(y,speed)]
            assert tube[0]>0 and tube[0]<1
            pb=-D+tb*T
            den=1+2*tube[0]*tube[0]-U*(3*tube[0]*pb.cos()+(1-tube[0]*tube[0])*pb.sin())
            assert den<0
            ft=rhs(tb,tube,U,D,T)
            inclusion=[v+zh*f for v,f in zip(y,ft)]
            if all(b.lower()<v.lower() and v.upper()<b.upper()
                   for b,v in zip(tube,inclusion)):
                break
            speed=[2*b for b in speed]
        else:
            raise AssertionError('Picard inclusion failed')
        cs=coefficients(tau,y,U,D,T,order)
        rs=coefficients(tb,tube,U,D,T,order+1)
        nxt=[]
        for row,rem,yp,fp in zip(cs,rs,y,ft):
            v=row[-1]
            for c in reversed(row[:-1]): v=c+h*v
            v+=h**(order+1)*rem[-1]
            nxt.append(v.intersection(yp+h*fp))
        tubes.append(dict(tau=[str(Q(i,count)),str(Q(i+1,count))],
                          state=tube,denominator=den,strict_picard=True))
        y=nxt
    return y,dict(steps=count,order=order,tubes=tubes,final=y)


def fields(p,s,U):
    d=(1-s*s).sqrt()
    F=(1-U*s*p.cos())/d+U*d*p.sin()
    Fs=(s-U*p.cos()-U*s*(1-s*s)*p.sin())/(d*d*d)
    return F-s*Fs,-Fs

