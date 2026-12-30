"""Checks of the scalar inequality on the closed domain and of its stationary point."""
from profile import *

X=R("1.28688870224")
S=R(".71225316590")
RAD=R(".008")
HH=R("1e-4")
SMALL=R("1e-6")
X0=X+UNIT*SMALL
S0=S+UNIT*SMALL
XX=X+UNIT*RAD
SS=S+UNIT*RAD
SY=ZERO.union(T)
AS=L.union(H)
def sinc(x):
    need(abs(x)<R(2))
    return x.abs_lower().sinc().union(x.abs_upper().sinc())

def inv(q,steps=5):
    v=SY
    for i in range(steps):
        m=v.mid()
        v=v.intersection(m+(q-m-m.sin())/(1+v.cos()))
    return v

def motion(s):
    a,b=s.sin_cos()
    d=inv(s-a,7)
    h,c=d.sin_cos()
    k=(1-b)/(1+c)
    kk=(a+h*k*k)/(1+c)
    p=h/a
    dp=(c*k-p*b)/a
    ddp=(c*kk-h*k*k+p*a-2*dp*b)/a
    return d,p,k,dp,kk,ddp

def jet(pr,x,s,c):
    d,p,k,dp,kk,ddp=motion(s)
    y=PI-x-s+d
    need(x>R0 and y>R0 and x<H and y<H)
    v,vp,vpp,z,_=pr.eval(x,c,True)
    gy,gp,gpp,zy,_=pr.eval(y,c,True)
    h,b=y.sin_cos()
    gy=1-c*b+gy
    gp=c*h+gp
    gpp=c*b+gpp
    l=k-1
    j=v-p*gy
    jx=vp+p*gp
    js=-dp*gy-p*l*gp
    jc=z-p*(zy-b)
    jxx=vpp-p*gpp
    jxs=dp*gp+p*l*gpp
    jss=-ddp*gy-2*dp*l*gp-p*(l*l*gpp+kk*gp)
    return j,jx,js,jc,jxx,jxs,jss

def split(x):
    return x.lower().union(x.mid()),x.mid().union(x.upper())

def cover(box,test,weights,limit=40):
    stack=[(box,0)]
    count=0
    depth=0
    while stack:
        b,k=stack.pop()
        need(all(x.is_finite() for x in b),"nonfinite subdivision")
        if test(*b):
            count+=1
            depth=max(depth,k)
            continue
        need(k<limit,"failed subdivision",test.__name__,k,b)
        i=max(range(len(b)),key=lambda j:(b[j].rad()*weights[j]).upper())
        for t in split(b[i]):
            stack.append((b[:i]+(t,)+b[i+1:],k+1))
    print(test.__name__,count,"leaves, max depth",depth,flush=True)

def contact(pr):
    eta=R(".001")
    def local(x,s):
        j,jx,js,jc,a,b,d=jet(pr,x,s,I)
        return jc>1 and a>eta and (a-eta)*(d-eta)>b*b
    cover((XX,SS),local,(1,1))
    need(XX.contains_interior(R("1.28688").union(R("1.28690"))) and
         SS.contains_interior(R(".71224").union(R(".71227"))))
    need(X0>R("1.28688") and X0<R("1.28690") and
         S0>R(".71224") and S0<R(".71227") and XX+SS.sin()>L and XX+SS.sin()<H)
    delta=R("1e-11")
    cm=CS-delta
    cp=CS+delta
    need(cm>CL and cp<CR)
    j,jx,js,*_=jet(pr,X,S,cm.union(cp))
    grad2=jx*jx+js*js
    need(grad2<(eta*SMALL/2)**2,"gradient",jx,js)
    jm=jet(pr,X,S,cm)[0]
    jp=jet(pr,X,S,cp)[0]
    need(jm<0 and jp-grad2/(2*eta)>0,"crossing",jm,jp)
    y0=PI-X0-S0+inv(S0-S0.sin())
    need(y0>R("1.17180") and y0<R("1.17182"), "substitution",y0)
    print("contact bracket",cm,cp,"J at center",jm,jp,"gradient components",jx,js,flush=True)

def exterior(pr):
    def pieces(x,y,p):
        if x>R0:
            v,vp=pr.eval(x)[:2]
        else:
            g,gp,_=pr.G(x)
            v=g-1+I*x.cos()
            vp=gp-I*x.sin()
        gy,gpy,_=pr.G(y)
        return v-p*gy,vp,gy,gpy

    def outside(al,s):
        a,b=s.sin_cos()
        x=al-a
        if XX.contains(x) and SS.contains(s):
            return True
        d=inv(s-a)
        y=PI-al-d.sin()
        sd=sinc(d)
        st=sinc(s)
        p=(1-st)*sd/((1+sd)*st)
        j,vp,gy,gpy=pieces(x,y,p)
        req=HH*((x-X0)**2+(s-S0)**2)
        if j>req:
            return True
        if not s>R(".01"):
            return False
        k=(1-b)/(1+d.cos())
        dp=(d.cos()*k-p*b)/a
        jal=vp+p*gpy
        js=-b*vp-dp*gy+p*gpy*d.cos()*k
        sm=s.mid()
        am=al.mid()
        need(am>L and am<H and sm>0 and sm<T,"center",am,sm)
        dm=inv(sm-sm.sin(),7)
        jm=pieces(am-sm.sin(),PI-am-dm.sin(),dm.sin()/sm.sin())[0]
        return jm+(al-am)*jal+(s-sm)*js>req
    cover((AS,SY),outside,(1,1),52)

if __name__=="__main__":
    pr=Profile()
    print(jet(pr,X,S,CS))
    contact(pr)
    exterior(pr)
