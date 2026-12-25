#!/usr/bin/env python3
"""Interval enclosure of the solution of the five equations.

Arb interval Taylor integration encloses the differential equation and its
variational equations. An interval Krawczyk operator with a fixed rational
preconditioner proves existence and uniqueness of the solution in a box.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

from flint import arb, arb_series, ctx

ROOT = Path(__file__).resolve().parent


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


def equations(xs,D,count=512,order=12):
    U,s0,p,s,t=[Dual(x,[int(i==j) for j in range(5)]) for i,x in enumerate(xs)]
    q=-p-s-t
    ends=[]; reports=[]
    for endpoint in (p,q):
        yy,report=flow(U.v,s0.v,endpoint.v,D,count,order)
        se,AU,Bs=yy
        fe=field(endpoint.v,se,U.v)[0]
        gradient=[AU*du+Bs*ds+fe*dp for du,ds,dp in zip(U.ds,s0.ds,endpoint.ds)]
        ends.append(Dual(se,gradient)); reports.append(report)
    sp,sq=ends
    fp,dp=fields(p,sp,U); fq,dq=fields(q,sq,U)
    f0,_=fields(Dual(-D),s0,U)
    ds=(1-s*s).sqrt(); dt=(1-t*t).sqrt()
    angle=p+s+t
    N=s.asin()-t.asin()-U*(dt*angle.cos()-ds*p.cos())+t*fq-s*fp
    Np=U*dt*angle.sin()-U*ds*p.sin()-t*dq-s*dp
    Ns=1/ds+U*dt*angle.sin()-U*s*p.cos()/ds-t*dq-fp
    Nt=-1/dt+U*t*angle.cos()/dt+U*dt*angle.sin()+fq-t*dq
    gs,gt=1/ds-1,-1/dt-1
    eq=[f0-U*D.sin()+1,s.asin()-t.asin()-s-t,N,Np,Ns*gt-Nt*gs]
    return [e.v for e in eq],[e.ds for e in eq],reports


def geometry_checks(box,D,flows):
    """Bounds on the full integration tubes and at their endpoints."""
    U,s0,p,s,t=box
    q=-p-s-t
    assert -D<q and q<p and p<0
    minima={}
    for endpoint,fl in zip((p,q),flows):
        T=endpoint+D
        for cell in fl['tubes']:
            phase=-D+interval(*cell['tau'])*T
            control=cell['state'][0]
            _,fp=fields(phase,control,U)
            conditions=dict(query_margin=phase.cos()-abs(fp/U),
                radius_decrease=1+field(phase,control,U)[0],
                control_ceiling=a('0.9')-control)
            for key,v in conditions.items():
                assert v>0, (key,cell['tau'],str(v))
                minima[key]=v.lower() if key not in minima else min(minima[key],v.lower())
    sp,sq=[fl['final'][0] for fl in flows]
    fp,dp=fields(p,sp,U);fq,dq=fields(q,sq,U)
    f0,d0=fields(-D,s0,U)
    z0,zp,zq=d0/U,dp/U,dq/U
    y0=-D.sin()**2+D*z0
    root_height_margins=dict(lower=y0+1,upper=2*D*D-1-y0)
    assert all(v>0 for v in root_height_margins.values())
    ds=(1-s*s).sqrt();dt=(1-t*t).sqrt()
    Ns=1/ds+U*dt*(p+s+t).sin()-U*s*p.cos()/ds-t*dq-fp
    multiplier=-Ns/(1/ds-1)
    interfaces=dict(root=s0-D,switch_entry=s-sp,switch_exit=sq-t)
    assert all(v>0 for v in interfaces.values()) and multiplier>0
    assert s<a('0.9') and t>0 and t<s
    # The circle before the terminal circle has the control sigma(q) or t.
    assert sq<a(Q(2,3)) and t<a(Q(2,3))
    assert q>a(Q(-2,5)) and q<a(Q(-199,500))
    assert zq>a(Q(407,500)) and zq<a(Q(817,1000))
    assert t/s<a('0.045')
    # Enclosure of lambda from the whole control tube.
    controls=[cell['state'][0] for cell in flows[0]['tubes']]
    cmin=min(v.lower() for v in controls);cmax=max(v.upper() for v in controls)
    lam_lo=(t/s*(-(p-q)/cmin).exp()).lower()
    lam_hi=(t/s*(-(p-q)/cmax).exp()).upper()
    assert lam_lo>a('0.036') and lam_hi<a('0.040')
    return dict(status='PASS_FULL_TRAJECTORY_GEOMETRY_AND_TERMINAL_BOX',
        minimum_tube_margins=minima,interfaces=interfaces,
        phases=dict(root=-D,restart=q,switch=p),
        controls=dict(root=s0,restart=sq,switch=sp),
        heights=dict(root=z0,restart=zq,switch=zp),
        root_query_height=y0,root_height_margins=root_height_margins,
        switch_multiplier=multiplier,lambda_enclosure=lam_lo.union(lam_hi),
        terminal_box_strict=True,
        scope='Bounds along the characteristic for all parameters in the box.')


def produce(bits=256,count=512,order=12):
    ctx.prec=bits
    ctx.cap=order+2
    inp=json.loads((ROOT/'results/coupled_contact_inputs.json').read_text())
    D=interval(inp['D_bracket'][0],inp['D_bracket'][1])
    dlo,dhi=map(a,inp['D_bracket'])
    assert dlo.cos()>dlo and dhi.cos()<dhi
    center=list(map(a,inp['center']))
    radii=list(map(a,inp['radii']))
    box=[v+arb(0,r.upper()) for v,r in zip(center,radii)]
    pre=[[a(v) for v in row] for row in inp['preconditioner']]
    f0,j0,flow0=equations(center,D,count,order)
    fx,jx,flowx=equations(box,D,count,order)
    defect=[[a(int(i==j))-sum(pre[i][k]*jx[k][j] for k in range(5))
             for j in range(5)] for i in range(5)]
    correction=[-sum(pre[i][k]*f0[k] for k in range(5)) for i in range(5)]
    weighted_rows=[sum(abs(defect[i][j])*radii[j]/radii[i] for j in range(5))
                   for i in range(5)]
    image=[center[i]+correction[i]+sum(defect[i][j]*(box[j]-center[j])
                                    for j in range(5)) for i in range(5)]
    inclusion=[(b.lower()<k.lower() and k.upper()<b.upper()) for b,k in zip(box,image)]
    contraction=all(v<1 for v in weighted_rows)
    certified_U_bracket=['1.59349860184618','1.59349860184619']
    assert image[0]>a(certified_U_bracket[0]) and image[0]<a(certified_U_bracket[1])
    geometry=geometry_checks(box,D,flowx)
    paths=[Path(__file__),ROOT/'results/coupled_contact_inputs.json']
    return dict(status=('PASS_UNIQUE_COUPLED_MATCHING_ROOT' if all(inclusion) and contraction
                        else 'FAIL_KRAWCZYK_INCLUSION'),bits=bits,count=count,order=order,
        scope='Existence and uniqueness of the solution of the five equations in the box.',
        D=D,center=center,box=box,center_residual=f0,jacobian_box=jx,
        krawczyk_defect=defect,weighted_row_bounds=weighted_rows,
        krawczyk_image=image,strict_inclusion=inclusion,contraction=contraction,
        certified_U_bracket=certified_U_bracket,
        geometry=geometry,
        center_flows=flow0,box_flows=flowx,
        sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths})


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bits',type=int,default=256)
    ap.add_argument('--count',type=int,default=512)
    ap.add_argument('--order',type=int,default=12)
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    result=produce(args.bits,args.count,args.order)
    out=encode(result)
    print(json.dumps({k:v for k,v in out.items() if k not in ('center_flows','box_flows')},indent=2))
    assert result['status']=='PASS_UNIQUE_COUPLED_MATCHING_ROOT'
    if args.output:
        with args.output.open('x') as f: json.dump(out,f,indent=2)


if __name__=='__main__': main()
