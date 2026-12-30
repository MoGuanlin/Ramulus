#pragma once
#include "interval.h"
struct Prof{I v,p,q,b,bp;}; // value, slope, curvature and angle with derivative
I fp_num(I A,I B,I w,I x){
    I r=sq(x),z=1-r;
    return (A*r+w*z)*sq(z)+2*r*x*(3*x-2*B-r*x);
}
I opt(I A,I B,I w){
    // The numerator is increasing in A,w and decreasing in B.
    auto bound=[](I a,I b,I v,bool upper){
        Z l=unit/32,h=unit*3/4;
        need(fp_num(a,b,v,I::pt(l))>0&&fp_num(a,b,v,I::pt(h))<0,"root bracket");
        while(h-l>1){
            Z m=(l+h)/2;
            I y=fp_num(a,b,v,I::pt(m));
            if(y>0)l=m;
            else if(y<0)h=m;
            else {
                // Either endpoint of the remaining bracket is always safe.
                Z step=2;
                while(step<h-l){
                    Z i=max(l,m-step),j=min(h,m+step);
                    if(fp_num(a,b,v,I::pt(i))>0&&fp_num(a,b,v,I::pt(j))<0){l=i;h=j;break;}
                    step*=2;
                }
                break;
            }
        }
        return upper?h:l;
    };
    return I::raw(bound(A.lo(),B.hi(),w.lo(),false),bound(A.hi(),B.lo(),w.hi(),true));
}
Prof profile(I r,I w){
    auto [s,c]=sc(r);
    I A=1+C*c,B=C*s;need(B>1&&w>0,"positive profile");
    I x=opt(A,B,w),z=1-sq(x),v=(1+sq(x))/(2*x);
    I m=x.mid(),Q=1-sq(m);
    // Use a centered stationary evaluation.
    I p=(1+sq(m))*w/(2*m)-A*m/2+sq(m)*(B-m)/Q-
          (x-m)*fp_num(A,B,w,x)/(2*sq(x*z));
    I q=v*p+B*x/2+(A-1)*sq(x)/z;
    I beta=0,db=0;
    if(!(r>rat(106,100))){
        I N=2*((B-1)*(1+3*sq(x))+sq(1-x)*(1-x))/(sq(z)*z)+w/(sq(x)*x);
        db=2*(-B/2-2*(A-1)*x/sq(z)+z*p/(2*sq(x)))/N/(1+sq(x));
        beta=2*(arctanhalf+arctansmall((2*x-1)/(2+x),9));
    }
    return {w,p,q,beta,db};
}
constexpr Z step=unit/8192;
constexpr int cells=8560;
Prof anchor[cells+1],cell[cells];
I coord(int j){return T+I::pt(step*j);}
I b,r1,x0,xU,vr,k0,k0p;

Prof combine(Prof A,Prof B){
    return {hull(A.v,B.v),hull(A.p,B.p),hull(A.q,B.q),hull(A.b,B.b),hull(A.bp,B.bp)};
}
Prof blocks[14][cells+1];
Prof query(I x){
    I X=x-T;
    int i=max(Z(0),X.l/step),j=max(Z(0),X.h/step);
    need(i<=j&&j<cells,"grid");
    // Range of step data on all touched cells, including overhangs.
    int k=31-__builtin_clz(unsigned(j+1-i));
    Prof z=combine(blocks[k][i],blocks[k][j+1-(1<<k)]);
    auto ev=[](int i,I point){
        Prof a=anchor[i],g=cell[i];I d=maxI(0,minI(I::pt(step),point-coord(i)));
        I v=a.v+d*(a.p+d*g.q/2),p=a.p+d*g.q;
        I beta=a.b+d*g.bp;
        return Prof{v,p,g.q,beta,g.bp};
    };
    // End evaluations may straddle T+i*step due to T uncertainty.
    auto endpoint=[&](I x){
        int l=max(Z(0),(x-T).l/step),h=max(Z(0),(x-T).h/step);
        need(l<=h&&h-l<=1,"anchor");
        return combine(ev(l,x),ev(h,x));
    };
    Prof a=endpoint(x.lo()),c=endpoint(x.hi());
    // V' increases.  Integrate from the left using the full slope range.
    z.p=hull(a.p,c.p);
    z.v=intersect(z.v,a.v+I::raw(0,x.width())*z.p);
    if(x<rat(105,100))z.b=hull(a.b,c.b);
    return z;
}
void init_profile(){
    check_constants();
    need(T>rat(8317,10000)&&T<rat(8318,10000)&&F>R&&R<coord(cells)&&coord(cells)<rat(204,100));
    I delta=I::pt(step),val=C*cs(T)-1;
    for(int i=0;i<cells;i++){
        Prof a=anchor[i]=profile(coord(i),val);
        // |V'|<.22 on the integration interval (verified in strip_certification).
        I segment=hull(coord(i),coord(i+1));
        Prof g=profile(segment,val+delta*range(-22,22,100));
        need(g.q>0&&g.q<1,"curvature");
        if(segment<rat(105,100)){
            need(g.bp<0&&1+cs(g.b)*g.bp>rat(1,5),"clock");
        }
        g.p=intersect(g.p,a.p+I::raw(0,step)*g.q);
        g.v=intersect(g.v,val+I::raw(0,step)*g.p);
        blocks[0][i]=cell[i]=g;
        val=val+delta*(a.p+delta*g.q/2);
        need(val.width()<unit/1000000,"profile width");
    }
    for(int k=1;k<14;k++)
        for(int i=0;i+(1<<k)<=cells;i++)
            blocks[k][i]=combine(blocks[k-1][i],blocks[k-1][i+(1<<(k-1))]);
    need(query(rat(1)).b>T&&query(rat(104,100)).b<T,"r1");
    r1=hull(rat(10190417,10000000),rat(10190424,10000000));
    need(query(r1.lo()).b>T&&query(r1.hi()).b<T,"r1 bracket");
    vr=query(R).v;
    b=anchor[0].b;
    x0=T+sn(b);xU=F+a;
    k0=P-b+sn(b)-C*sn(T+b)+2*sn(b)*anchor[0].v;
    k0p=-C*cs(T+b)+2*sn(b)*anchor[0].p;
    need(b>rat(10692,10000)&&b<rat(10693,10000)&&k0<0&&k0p>0,"b,k");
    cout<<"Profile "<<cells<<" steps, V(R) "<<vr<<", b "<<b<<", k0 "<<k0<<", k0' "<<k0p<<endl;
}
// Values and incident derivatives from the middle (T to F).
struct Jet{I v,p,q;};
Jet Bmid(I x){
    x=intersect(x,hull(T,F));
    if(x<=R){auto z=query(x);return {z.v,z.p,z.q};}
    I scale=vr/sq(F-R);
    I d=intersect(x,hull(R,F))-R;
    Jet m{vr-scale*sq(d),-2*scale*d,-2*scale};
    if(!(x>R)){
        auto z=query(intersect(x,hull(T,R)));
        return {hull(m.v,z.v),hull(m.p,z.p),hull(m.q,z.q)};
    }
    return m;
}
Jet Gmid(I x){
    if(!(x>T))x=hull(x,T);
    Jet z=Bmid(x);auto [s,c]=sc(x);
    I v=1-C*c+z.v,p=C*s+z.p,q=C*c+z.q;
    if(!(x>T))v=intersect(v,hull(0,x.hi()-T)*p);
    return {v,p,q};
}
I G(I x){
    if(x<=T)return 0;
    I v;
    if(x>=F)v=1-C*cs(x);
    else{
        v=Gmid(intersect(x,hull(T,F))).v;
        if(!(x>T))v=hull(0,v);
        if(!(x<F))v=hull(v,1-C*cs(intersect(x,hull(F,pi))));
    }
    return maxI(0,v);
}
I angle_d(I r){
    if(r>r1)return T;
    return maxI(T,query(intersect(r,hull(T,r1))).b);
}
// f(A) on [T,F], with derivative in [0,1].
I f_for(I A){
    I J=hull(0,T);
    I b=minI(F,maxI(T,A.mid())),m=b-sn(b);
    for(int k=0;k<6;k++){
        I z=J.mid();
        J=intersect(J,z+(m-z-sn(z))/(1+cs(J)));
    }
    I D=hull(0,A-b); A=hull(A,b);
    J=intersect(J+D,hull(0,T)); // initial displacement range
    for(int k=0;k<2;k++){
        I z=J.mid();
        J=intersect(J,z+((m-z-sn(z))+D*omc(A))/(1+cs(J)));
    }
    return J;
}

