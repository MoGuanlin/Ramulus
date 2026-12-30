"""Checks of the immediate and delayed faces on closed domains."""
from scalar import *

cutlo, cuthi = R(".53"),R(".89")
zcut=R("-.975")
umin,umax=R("1.02"),R("1.28")
amin,amax=R("1.14"),R("1.31")
both=R(-1).union(ONE)
THIRD=ONE/3

def immediate(pr):
    def mass(al,e):
        h,c=e.sin_cos()
        r=al-h
        g,gp,_=pr.G(r)
        return c*g+h*gp < 1+c
    cover((AS,SY),mass,(1,1))
    need(L-T-T.sin()>-R(".87") and R0<R(".87") and CL*R(".87").cos()>1)

def delayed(pr):
    def bends(sig,u,z,y):
        a=sig.sin()
        e=inv(sig+z*a)
        h,c=e.sin_cos()
        r=u+e
        need(r>R0 and r<H)
        g,gp,gpp=pr.G(r)
        m=(c*g+h*gp)/(1+c)
        w=h*g/a
        if not w>(1+z)*m:
            return False
        wp=h*gp/a
        wpp=h*gpp/a
        wpz=(c*gp+h*gpp)/(1+c)
        wzz=a*(-h*g+2*c*gp+h*gpp+m*h)/((1+c)*(1+c))
        t=sig*y
        s,b=t.sin_cos()
        n=1-z*b
        hess=(2*I*s*(u+sig*(1-y)).sin()-s*s*(w-z*m)-2*s*b*wp
              +s*s*wpp-2*s*n*wpz+n*n*wzz)
        return hess>0
    cover((R(".52").union(R(".90")),ONE.union(R("1.31")),R(-1).union(zcut),
           ZERO.union(ONE)),bends,(2,1,1,1))

def sincp(x):
    m=x.mid()
    t=(m.cos()-m.sinc())/m if not m.is_zero() else ZERO
    return t+UNIT*x.rad()*THIRD

def mu(x):
    need(abs(x)<2)
    y=x*x
    return ONE/6+y*(-ONE/120+y*(ONE/5040+y*(-ONE/362880+y*ZERO.union(ONE/39916800))))

def branch(pr,al,z,s,b,st,e):
    h,c=e.sin_cos()
    se=sinc(e)
    p=(1/st+z)*se/(1+se)
    g,gp,_=pr.G(al-h)
    de=(1+z*b)/(1+c)
    dp=-sincp(s)*se/(st*st*(1+se))+(1/st+z)*sincp(e)*de/((1+se)*(1+se))
    return p*g,p*gp,c*(g-h*gp)/(1+c),dp*g-p*c*de*gp

def center(pr,al,z,s,a):
    e=inv(s+z*a,6)
    h=e.sin()
    return h*pr.G(al-h)[0]/a

def locate(pr):
    def exclude(al,z,s):
        a,b=s.sin_cos()
        phi=al-z*a
        u=phi-s
        if (s>cutlo and s<cuthi and z<zcut and u>umin and u<umax
            and al>amin and al<amax):
            return True
        st=sinc(s)
        e=inv(s+z*a)
        h,c=e.sin_cos()
        r=al-h
        if r<R0:
            return True
        se=sinc(e)
        k=(1+z*st)/(1+se)
        diff=s*(sinc(s/2)**2/2+b*k*k*sinc(e/2)**2/2-(1-k)**2*mu(s-e))
        g,gp,_=pr.G(r)
        if not r>R0:
            gp=R(".95").union(R("1.6"))
        if g*diff-k*se*gp*(sinc(s-e)+b)<0:
            return True
        eb=inv(s-z*a)
        w,wa,wz,ws=branch(pr,al,z,s,b,st,e)
        f,fa,fz,fs=branch(pr,PI-al,-z,s,b,st,eb)
        si,co=phi.sin_cos()
        if w-f-z+I*co<0:
            return True
        da=wa+fa-I*si
        dz=wz+fz-1+I*si*a
        ds=ws-fs+I*si*z*b
        m,n,t=al.mid(),z.mid(),s.mid()
        need(m>L and m<H and n>-1 and n<1 and t>0 and t<T)
        at=t.sin()
        mid=center(pr,m,n,t,at)-center(pr,PI-m,-n,t,at)-n+I*(m-n*at).cos()
        return mid+(al-m)*da+(z-n)*dz+(s-t)*ds<0
    cover((AS,both,SY),exclude,(1,1,1),60)

if __name__=="__main__":
    print("profile_continuation, Arb precision",ctx.prec,flush=True)
    pr=Profile()
    contact(pr)
    exterior(pr)
    immediate(pr)
    delayed(pr)
    locate(pr)
    print("PASS profile_continuation")
