"""Rigorous continuation of the profile ODE with outward-rounded python-flint Arb."""
from pathlib import Path
from flint import arb as R, arb_series as Series, ctx

HERE = Path(__file__).resolve().parent
ctx.prec = 160
N = 14
ctx.cap = N + 2
PI = R.pi()
T,H = R("1.08"),R("2.04")
L = PI-H
CL,CR = R("1.59349860"),R("1.59349861")
I = CL.union(CR)
CS = R("1.59349860184618")
UNIT = R(0,1)
ZERO = R(0)
ONE = R(1)
M = 1024
STEP = ONE/M
DH = ZERO.union(STEP)

def need(test,*msg):
    if not test:
        raise ArithmeticError(*msg)

def root0():
    a = R(".7").union(R(".75"))
    need(R(".7").cos()>R(".7") and R(".75").cos()<R(".75"))
    for i in range(7):
        m = a.mid()
        a = a.intersection(m - (m-m.cos())/(1+a.sin()))
    need(a.rad()<R("1e-40"))
    return PI/2-a

R0 = root0()

def obj(v,a,b,p):
    q=p*p
    d=1-q
    return v*(p+1/p)/2-p*(1+a)/2+q*(b-p)/d

def fp(v,a,b,p):
    q=p*p
    d=1-q
    return v*(1-1/q)/2-(1+a)/2+p*(2*b-3*p+p*q)/(d*d)

def fpp(v,b,p):
    q=p*p
    d=1-q
    return v/(q*p)+2*(b*(1+3*q)-p*(3+q))/(d*d*d)

def isolate(v,a,b):
    lo,hi=R(1)/16,R(3)/4
    need(v>0 and b>1 and fp(v,a,b,lo)<0 and fp(v,a,b,hi)>0)
    for i in range(10):
        m=(lo+hi)/2
        z=fp(v,a,b,m)
        if z<0:
            lo=m
        elif z>0:
            hi=m
        else:
            break
    p=lo.union(hi)
    for i in range(6):
        m=p.mid()
        g=fpp(v,b,p)
        need(g>0)
        p=p.intersection(m-fp(v,a,b,m)/g)
    return p

def coefficients(v,r,p):
    b,a=Series([r,1]).sin_cos()
    b,a=b*CS,a*CS
    deriv=fpp(v,b[0],p)
    need(deriv>0)
    vc=[v]
    pc=[p]
    for k in range(1,N+1):
        pp=Series(pc,k+1)
        vv=Series(vc,k+1)
        rhs=obj(vv,a,b,pp)
        need(rhs.prec>=k)
        vc.append(rhs[k-1]/k)
        if k<N:
            stat=fp(Series(vc,k+1),a,b,pp)
            need(stat.prec>k)
            pc.append(-stat[k]/deriv)
    return vc

def polynomial(co,x):
    out=co[-1]
    for a in reversed(co[:-1]):
        out=out*x+a
    return out

class Profile:
    def __init__(self):
        self.rows=[]
        self.upper=R0
        v=CS*R0.cos()-1
        z=R0.cos()
        while not self.upper>H:
            i=len(self.rows)
            need(i<2*M)
            r=R0+i*STEP
            b,a=r.sin_cos()
            p=isolate(v,CS*a,CS*b)
            need(abs(z)<40)
            vt=v+UNIT*R(".0009")
            rt=r+DH
            bt,at=rt.sin_cos()
            at,bt=I*at,I*bt
            pl,ph=p.mid()-R(".012"),p.mid()+R(".012")
            need(vt>0 and bt>R("1.1") and pl>R(".05") and ph<R(".8") and
                 fp(vt,at,bt,pl)<0 and fp(vt,at,bt,ph)>0,"tube p",i,p,vt)
            pt=pl.union(ph)
            ht=obj(vt,at,bt,pt)
            need(abs(ht)*STEP+abs(I-CS)*40<R(".0009"),"existence",i,ht)
            zz=z+UNIT*(abs(z)+1)*STEP*8
            hv=(pt+1/pt)/2
            hc=-pt*rt.cos()/2+pt*pt*rt.sin()/(1-pt*pt)
            zp=hv*zz+hc
            need(zz.contains_interior(z+DH*zp) and abs(zz)<40,"Z",i,z,zz,zp)
            vt=v+DH*ht+(I-CS)*z
            for _ in range(3):
                m=pt.mid()
                gp=fpp(vt,bt,pt)
                need(gp>0)
                pt=pt.intersection(m-fp(vt,at,bt,m)/gp)
            vc=coefficients(v,r,p)[:-1]+[coefficients(vt,rt,pt)[N]]
            dc=[j*vc[j] for j in range(1,N+1)]
            vm=polynomial(vc,DH)+(I-CS)*zz
            vp=polynomial(dc,DH)+(I-CS)*zp
            for j in range(3):
                m=pt.mid()
                gp=fpp(vm,bt,pt)
                need(gp>0)
                pt=pt.intersection(m-fp(vm,at,bt,m)/gp)
            vpp=bt*pt/2+at*pt*pt/(1-pt*pt)+(pt+1/pt)*vp/2
            need(vm>R(".0025") and abs(vp)<R(".22") and vpp>0 and
                 vpp<R(".8") and bt+vp>R(".95") and bt+vp<R("1.6")
                 and abs(at+vpp)<R("1.9"),"profile bounds",i,vm,vp,vpp,bt+vp)
            self.rows.append((vc,dc,zz,zp,vpp,pt))
            v=polynomial(vc,STEP)
            z=z+zp*STEP
            self.upper=R0+(i+1)*STEP
            need(v.rad()<R("1e-17"),"width",i,v)
        self.n=len(self.rows)
        self.vpp=self.tree(4)
        self.z=self.tree(2)
        self.zp=self.tree(3)
        self.p=self.tree(5)
        print("validated profile",self.n,"steps, final V at CS",v,"final Z",z,flush=True)

    def tree(self,j):
        a=[[row[j] for row in self.rows]]
        while 2**len(a)<=self.n:
            h=2**(len(a)-1)
            a.append([x.union(y) for x,y in zip(a[-1],a[-1][h:])])
        return a

    @staticmethod
    def hull(a,i,j):
        b=(j-i+1).bit_length()-1
        return a[b][i].union(a[b][j+1-(1<<b)])

    def indices(self,r):
        y=(r-R0)*M
        i=max(0,min(self.n-1,int(y.lower().floor().unique_fmpz())))
        j=max(0,min(self.n-1,int(y.upper().floor().unique_fmpz())))
        return i,j

    def eval(self,r,c=I,sharp=False):
        need(not r<R0 and not r>self.upper,"eval outside",r)
        i,j=self.indices(r)
        vpp=self.hull(self.vpp,i,j)
        z=self.hull(self.z,i,j)
        zp=self.hull(self.zp,i,j)
        y=(r.mid()-R0)*M
        k=max(i,min(j,int(y.mid().floor().unique_fmpz())))
        h=(y.mid()-k).max(ZERO).min(ONE)*STEP
        need(h>=0 and h<=STEP and i<=k<=j,"center",r,h)
        rk=R0+k*STEP+h
        vc,dc=self.rows[k][:2]
        dv=polynomial(dc,h)+(c-CS)*zp
        off=r-rk
        v=polynomial(vc,h)+(c-CS)*z+off*(dv+off*vpp/2)
        vp=dv+off*vpp
        if sharp:
            p=self.hull(self.p,i,j)
            b,a=r.sin_cos()
            b,a=c*b,c*a
            for _ in range(3):
                m=p.mid()
                g=fpp(v,b,p)
                need(g>0)
                p=p.intersection(m-fp(v,a,b,m)/g)
            vpp=b*p/2+a*p*p/(1-p*p)+(p+1/p)*vp/2
        return v,vp,vpp,z,zp

    def G(self,r,c=I):
        if r<R0:
            return ZERO,ZERO,ZERO
        v,vp,vpp,_,_=self.eval(r,c)
        b,a=r.sin_cos()
        g=1-c*a+v
        gp=c*b+vp
        gpp=c*a+vpp
        if not r>R0:
            g=g.union(ZERO)
            gp=gp.union(ZERO)
            gpp=gpp.union(ZERO)
        return g,gp,gpp

if __name__=="__main__":
    prof=Profile()
    print("r0",R0)
    for r in ("1.28688870224","1.17180906195","2.04"):
        print(r,prof.eval(R(r),CS,True))
