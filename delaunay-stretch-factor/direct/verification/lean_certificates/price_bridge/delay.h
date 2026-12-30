#pragma once
#include "base.h"
// mode 0 is the middle piece, mode 1 the upper tail, mode 2 the clip F.
Jet gj(I y,int mode){
    if(mode==0)return Gmid(y);
    if(mode==1)return {1-C*cs(y),C*sn(y),C*cs(y)};
    need(mode==2);return {1-C*cs(F),hull(Gmid(F).p,C*sn(F)),0};
}
struct State{
    Exit x;
    I y,phi,r,theta,v,w,st,ct,om,alpha,N,H,H0,HA,Hy,Hp,DA,Dy;
    Jet g;
    State(I A,I Y,I p,int mode):x(A),y(Y),phi(p),g(gj(Y,mode)){
        r=pi-x.d-y;theta=r-phi;
        auto f=sc(phi);v=f.s;w=f.c;
        f=sc(theta);st=f.s;ct=f.c;
        om=omc(theta);
        alpha=1-x.j;
        N=-cs(y-x.f)+2*x.v*g.p/C;
        H0=2*(x.k*g.v-x.l*g.p);
        H=H0-C*om*v;
        I jp=(x.s+x.v*sq(x.j))/(1+x.w);
        I kp=x.s*(x.v*(1-sq(x.j))+x.w*jp);
        I lp=(x.c*x.v+x.s*x.w*x.j)*alpha-x.s*x.v*jp;
        DA=2*(kp*g.v-lp*g.p);Dy=2*(x.k*g.p-x.l*g.q);
        HA=DA+C*st*alpha*v;Hy=Dy+C*st*v;Hp=C*(st*v-om*w);
    }
    bool height(I& u)const{
        if(y+x.f>pi || !H.zero())return false;
        I hh=x.c*w+x.s*u;
        if(!overlaps(hh*ct,N))return false;
        if(ct.mag()>=unit/100 && (ct>rat(1,200)||ct<rat(-1,200))){
            I h=N/ct;
            if(!overlaps(h,hh)||!overlaps(h,ball))return false;
            I q=(intersect(h,ball)-x.c*w)/x.s;
            if(!overlaps(q,u))return false;
            u=intersect(q,u);
        }
        return true;
    }
};
struct Face{
    I E,Et,Ey,EA,Ep,E0A,E0y,Z0;
    Face(const State& z,I t){
        auto [s,c]=sc(t);
        const Exit& x=z.x;auto [v,w]=sc(z.r+t);
        I G=z.g.v,g=z.g.p,gg=z.g.q;
        I cot=x.c/x.s,m=s+c*cot,n=c*sn(x.A-t)/x.s;
        Z0=m*z.v+n*z.w;
        I R=G+s*g;
        E=-(1-c)*(1+C*w)+2*c*x.p*R+C*z.om*Z0;
        E0A=-(1-c)*C*v*z.alpha+2*c*x.k*R/sq(x.s);
        E0y=-(1-c)*C*v+2*c*x.p*(g+s*gg);
        EA=E0A+C*(-z.st*z.alpha*Z0+z.om*c*(s*z.w-z.v)/sq(x.s));
        Ey=E0y-C*z.st*Z0;
        Ep=C*(-z.st*Z0+z.om*(m*z.w-n*z.v));
        Et=-s*(1+C*w)+(1-c)*C*v+2*x.p*(-s*G+(sq(c)-sq(s))*g)
               +C*z.om*((c-s*cot)*z.v+(-2*s*c-(sq(c)-sq(s))*cot)*z.w);
    }
};
const I eps=rat(1,10000);
const I cA=hull(F-eps,F),cy=hull(T,T+2*eps),cp=hull(T-10*eps,T+10*eps);
const I corner_t=range(2066,2079,1000);
void corner_check(){
    State z(cA,cy,cp,0);
    const Exit& x=z.x;
    I jp=(x.s+x.v*sq(x.j))/(1+x.w);
    need(jp<2&&x.c/x.s+cs(b)/sn(b)<rat(-3,10),"corner j");
    // sigma=min(b,pi-t), on the entire time box
    I sig=minI(b,pi-corner_t);
    need(x.c/x.s+cs(sig)/sn(sig)<rat(-3,10)&&z.v>rat(7,10)&&absI(x.c/x.s)<1);
    need(z.Dy>rat(18,10)&&z.DA<1,"corner H");
    for(int i=0;i<32;i++){
        Face e(z,section(corner_t,i,32));
        I q=e.E0y/z.Dy;
        I coef=-e.E0A+q*z.DA;
        I err=C*(e.Z0+q*z.v);
        // |phi-T| <= 10 xi, y-T <= xi, |theta|<=12 xi.
        if(!(coef+minI(err,0)*72*eps>0)){
            cerr<<"corner "<<coef<<" "<<err<<" "<<z.Dy<<" "<<z.DA<<endl;
            need(false);
        }
    }
    cout<<"corner passed"<<endl;
}
struct ExitVal{
    I L,LA,Lp,Lu;
    ExitVal(const State& z,I u){
        auto& x=z.x;
        I h=x.c*z.w+x.s*u;
        L=1-C*cs(z.r)+2*x.p*z.g.v+C*z.om*z.v*x.c/x.s+C*u*z.st;
        LA=z.H/sq(x.s)+C*z.alpha*(z.N-h*z.ct)/x.s;
        Lp=C*(x.c*(z.w-z.v*z.st)-h*z.ct)/x.s;Lu=C*z.st;
    }
};
// Upper bound from a single y in [T,F], and lower test on the base price.
// Sign j=1 compares L with a minimum W_t.  j=-1 compares L with
// minus the reflected W_t. Both use positivity of the displayed gap.
struct Compare{
    I p,u,t,s,c,v,w,h,vm,wm,hm,dl,dp,du,K;
    int j;
    Compare(const State& in,I u,I tau,int j):p(in.phi),u(u),t(tau),j(j){
        I Y=minI(F,maxI(T,in.y.mid()));
        State z(in.x.A,Y,p,0), m(in.x.A.mid(),Y,p.mid(),0);
        ExitVal a(z,u),b(m,u.mid());
        auto a1=sc(t);s=a1.s;c=a1.c;v=z.v;w=z.w;
        vm=m.v;wm=m.w;
        h=c*w+j*s*u;hm=c*wm+j*s*u.mid();
        K=s*b.L-j*(t-P+C*c*vm);
        dl=s*a.LA*(in.x.A-in.x.A.mid());
        dp=s*a.Lp-j*C*c*w;du=s*a.Lu;
    }
    I gap(const Freeze& g,const Freeze& m)const{
        auto [snth,csth]=sc(p+s-g.x);
        I value=K-j*m.k+j*C*hm*sn(p.mid()+s-m.x);
        I gp=dp+j*C*(-c*v*snth+h*csth),gu=du+C*s*snth;
        I gx=-j*(g.p+C*h*csth);
        return value+dl+gp*(p-p.mid())+gu*(u-u.mid())+gx*(g.x-m.x);
    }
    // j=-1: one point is enough. Try a center minimizer too.
    bool upper()const{
        auto at=[&](I q){
            Freeze g(q,minI(t,angle_d(q)));
            return gap(g,g)<=0;
        };
        if(at(T)||at(F))return true;
        I l=T,r=F;
        for(int k=0;k<10;k++){
            I q=(l+r)/2;
            Freeze g(q,minI(t,angle_d(q)));
            if((g.p+C*hm*cs(p.mid()+s-g.x)).m()>0)r=q;else l=q;
        }
        return at((l+r)/2);
    }
    // j=1: exclude every possible minimizer.
    bool lower(I q,int dep)const{
        Freeze g(q,minI(t,angle_d(q)));
        I slope=g.p+C*h*cs(p+s-g.x);
        if((q>T&&slope>0)||(q<F&&slope<0))return true;
        I r=q.mid();need(r>=T&&r<=F,"q midpoint");
        Freeze m(r,minI(t,angle_d(r)));
        if(gap(g,m)<=0)return true;
        if(dep>=16||q.width()*2<max(p.width(),u.width()))return false;
        auto [l,h]=halves(q);return lower(l,dep+1)&&lower(h,dep+1);
    }
};


struct Counter{
    Z visits=0,tvis=0,act=0,finish=0,corner=0,mixed=0,upper=0,lo=0;
    int depth=0;
};
bool via_time(const State& z,const State& m,I u,I t,int mode,Counter& cnt,int dep=0){
    need(++cnt.tvis<100000000,"time budget");
    I A=z.x.A, y=z.y, p=z.phi;
    if(t>A)return true;
    t=I::raw(t.l,min(t.h,A.h));
    if(mode==0 && A>=F-eps && absI(p-T)<=10*eps && y<=T+2*eps
       && t>=rat(2066,1000)&&t<=rat(2079,1000)){
        cnt.corner++;return true;
    }
    Face e(z,t);
    if(e.E>0)return true;
    I dt=t-t.mid(),da=A-A.mid(),dy=y-y.mid(),dp=p-p.mid();
    I dd=0;
    if(mode!=2){
        Face ec(m,t.mid());
        I q=0;
        if(z.Hy>rat(1,100)||z.Hy<rat(-1,100))q=ec.Ey/m.Hy.mid();
        dd=ec.E-q*m.H+(e.EA-q*z.HA)*da+(e.Ey-q*z.Hy)*dy
             +(e.Ep-q*z.Hp)*dp+e.Et*dt;
        if(dd>0)return true;
    }
    Z size=max({A.width(),p.width(),y.width()});
    if(size>unit/8)return false;
    if(t.width()>unit/4){
        auto [x,w]=halves(t);
        return via_time(z,m,u,x,mode,cnt,dep+1)&&via_time(z,m,u,w,mode,cnt,dep+1);
    }
    // Always test the reflected lower formula at a reflected time <= pi-t.
    I sig=minI(b,maxI(T,pi-t.hi()));
    cnt.act++;
    if(Compare(z,u,sig,-1).upper()){cnt.upper++;return true;}
    if(t.hi()<=pi-b){
        I tau=maxI(T,t.hi());
        cnt.lo++;
        if(Compare(z,u,tau,1).lower(hull(T,F),0)){cnt.mixed++;return true;}
    }
    if(t.width()<=size/2||dep>=32)return false;
    auto [x,w]=halves(t);
    return via_time(z,m,u,x,mode,cnt,dep+1)&&via_time(z,m,u,w,mode,cnt,dep+1);
}
void delayed(int mode){
    Counter cnt;
    I ay=hull(T,F),yy=mode==0?ay:mode==1?hull(F,pi):F;
    auto go=[&](auto& self,I A,I y,I p,int d)->void{
        need(++cnt.visits<30000000,"state budget");
        cnt.depth=max(cnt.depth,d);
        I U=sym(sn(p).mag());
        I t=hull(T,A.hi());
        for(int it=0;it<3;it++){
            State z(A,y,p,mode);
            if(!z.height(U))return;
            if(!(A.mid()>=T&&A.mid()<=F))break;
            if(mode==0&&!(y.mid()>=T&&y.mid()<=F))break;
            if(mode==1&&!(y.mid()>=F&&y.mid()<=pi))break;
            State m(A.mid(),y.mid(),p.mid(),mode);
            if(mode!=2){
                I h=m.H+z.HA*(A-A.mid())+z.Hp*(p-p.mid());
                if(!(h+z.Hy*(y-y.mid())).zero())return;
                if(it<2&&(z.Hy>rat(1,1000)||z.Hy<rat(-1,1000))){
                    I next=y.mid()-h/z.Hy;
                    if(!overlaps(next,y))return;
                    next=intersect(next,y);
                    if(next.width()*4<y.width()*3){y=next;continue;}
                }
            }
            if(via_time(z,m,U,t,mode,cnt)){cnt.finish++;return;}
            break;
        }
        if(d>110||max({A.width(),y.width(),p.width()})<unit/50000000){
            cerr<<"unresolved "<<mode<<" "<<A<<y<<p<<U<<endl;
            need(false);
        }
        if(A.width()>=p.width()&&A.width()>=y.width()){
            for(I sub:halves(A))self(self,sub,y,p,d+1);
        }else if(y.width()>=p.width()){
            for(I sub:halves(y))self(self,A,sub,p,d+1);
        }else{
            for(I sub:halves(p))self(self,A,y,sub,d+1);
        }
    };
    for(int i=0;i<8;i++){
        go(go,section(ay,i,8),yy,hull(0,pi),0);
        cout<<"mode "<<mode<<" slice "<<i<<" nodes "<<cnt.visits<<" depth "<<cnt.depth
            <<" t "<<cnt.tvis<<" final "<<cnt.finish<<" corner "<<cnt.corner<<" upper "<<cnt.upper
            <<" lower "<<cnt.mixed<<"/"<<cnt.lo<<endl;
    }
}

