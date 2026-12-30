#pragma once
#include "profile.h"
template<size_t N> using Box=array<I,N>;
template<size_t N,class Test>
void cover(const char *label,Box<N> top,Test check,Z budget=20000000){
    Z pop=0,leaves=0;int dep=0;
    auto go=[&](auto& self,Box<N> x,int d)->void{
        need(++pop<budget,"cover budget");
        dep=max(dep,d);
        if(check(x)){leaves++;return;}
        int j=0;
        for(size_t i=1;i<N;i++)if(x[i].width()>x[j].width())j=int(i);
        if(d>124||x[j].width()<unit/100000000LL){
            cerr<<"incomplete "<<label<<" "<<pop<<" at ";for(I v:x)cerr<<v<<" ";cerr<<endl;
            need(false);
        }
        for(I v:halves(x[j])){x[j]=v;self(self,x,d+1);}
    };
    go(go,top,0);
    cout<<label<<" leaves "<<leaves<<" depth "<<dep<<endl;
}
I physical_s(I t){return intersect(sn(t),hull(a,1));}
struct Exit{
    I A,s,c,f,v,w,d,p,j,k,l;
    Exit(I A):A(A){
        s=physical_s(A);c=cs(A);
        f=f_for(A);auto [sf,cf]=sc(f);v=sf;w=cf;
        d=intersect(A-f,hull(T-f_for(T),2*a)); // monotone on [T,F]
        p=v/s;
        j=intersect((1-c)/(1+w),range(0,1));
        k=s*w*j-c*v; l=s*v*(1-j);
    }
};
I centered_sum(I r,const Exit& x,const Exit& z){
    I y=pi-r-x.d;
    I gp;
    if(y<=T)gp=0;
    else if(y>=F)gp=C*sn(y);
    else {
        gp=Gmid(intersect(y,hull(T,F))).p;
        if(!(y>T))gp=hull(gp,0);
        if(!(y<F))gp=hull(gp,C*sn(y));
    }
    return 1-C*cs(r)+2*z.p*G(pi-r-z.d)
          +2*((x.k*G(y)-x.l*gp)/sq(x.s))*(x.A-z.A);
}
I sum_bound(I r,const Exit& x){
    return 1-C*cs(r)+2*x.p*G(pi-x.d-r);
}
void compatibility(){
    I rset=hull(T,F);
    cover("cut",Box<2>{rset,rset},[](Box<2> box){
        auto [A,r]=box;
        if(A<rat(88,100))return true;
        Exit x(A);
        I y=pi-r-x.d;
        if(y<=T)return true;
        Jet z=Bmid(r);
        return z.v>x.p*G(y);
    });
    // Check whichever r looks best at the center, always on the whole box.
    cover("clamps",Box<2>{rset,rset},[](Box<2> box){
        auto [A,B]=box;
        if(A+B<pi||A>B)return true;
        if(A.width()>unit/4)return false;
        Exit x(A),y(B);
        auto ok=[&](I r){return sum_bound(r,x)+sum_bound(r,y)<0;};
        if(ok(T))return true;
        Exit xc(A.mid()),yc(B.mid());
        int i0=65,i1=100;
        auto val=[&](int i){
            I r=i*T/100;return (sum_bound(r,xc)+sum_bound(r,yc)).m();};
        while(i0<i1){
            int m=(i0+i1)/2;
            if(val(m)<val(m+1))i1=m;else i0=m+1;
        }
        I r=i0*T/100;
        return ok(r)||(A.mid()>=T&&B.mid()<=F&&A.mid()<=F&&B.mid()>=T&&
            centered_sum(r,x,xc)+centered_sum(r,y,yc)<0);
    });
    cover("unique",Box<1>{rset},[](Box<1> box){
        I y=box[0];Jet z=Bmid(y);
        // 2 sf/C [B'' sin(y+f) - B' cos(y+f)] > -sin^2 f
        // use sin(y+f)>=0 and |cos|<=1, on the admissible part.
        I S=intersect(sn(y+hull(0,T)),range(0,1)),D=cs(y+hull(0,T));
        if(y<R){
            // cot(y+f)>=cot(y+T), B'<=0
            auto [s,c]=sc(y+T);
            return z.q*s-z.p*c>0;
        }
        return z.q*S-z.p*D > -C*sn(f_for(T))/2;
    });
}
struct Freeze{
    I x,k,p,q;
    Freeze(I r,I d){
        Jet z=Bmid(r);auto [v,w]=sc(r+d);
        I s=sn(d);
        x=r+s;
        k=P-d+s-C*v+2*s*z.v;
        p=-C*w+2*s*z.p;
        q=C*v+2*s*z.q;
    }
};
struct Sign{
    I S,St,Stt,Sx;
    Sign(const Freeze& g,I t){
        auto [s,c]=sc(t);auto [v,w]=sc(g.x-s);
        I m=t-P+g.k;
        S=C*v-s+c*m-g.p*s*c;
        St=-C*w*c-s*m-g.p*(sq(c)-sq(s));
        Stt=C*(w*s-v*sq(c))-s-m*c+4*g.p*s*c;
        Sx=C*w+c*g.p-s*c*g.q;
    }
};
void freeze_checks(){
    cover("fixed start derivative",Box<1>{hull(r1,F)},[](Box<1> box){
        I r=box[0];
        Freeze g(r,T);
        return Sign(g,T).St>0||C*sn(r)*cs(T)-g.p*a-g.q*cs(2*T)>0;
    });
    cover("frozen sign",Box<2>{hull(T,F),hull(T,pi-b)},[](Box<2> box){
        auto [r,t]=box;
        I d=angle_d(r);
        if(t<d)return true;
        Freeze g(r,d);
        if(t-d<=rat(4,100))return Sign(g,hull(d,t)).Stt>0;
        Sign z(g,t);
        if(z.S>0)return true;
        if(r.width()>unit/8||t.width()>unit/8)return false;
        I m=r.mid();
        if(!(m>=T&&m<=F))return false;
        Freeze gc(m,angle_d(m));
        Sign h(gc,t.mid());
        return h.S+z.Sx*(g.x-gc.x)+z.St*(t-t.mid())>0;
    });
    cover("right edge",Box<1>{hull(T,P)},[](Box<1> box){
        I t=box[0];Freeze g(F,T);
        auto [s,c]=sc(t);
        return Sign(g,t).S+s*c*(g.p-C)>0;
    });
}
struct Polynomial{
    I D,Dp,Du,Dpp,Dpu,Duu;
    Polynomial(I p,I u){
        I q=p/P-1,ch=2*sq(q)-1;
        I a0=rat(-34577168,100000000),a1=rat(-157622784,100000000),a2=rat(56819470,100000000);
        I b0=rat(24447666,100000000),b1=rat(15554036,100000000),b2=rat(17220560,100000000);
        I A=a0+a1*q+a2*ch,B=b0+b1*q+b2*ch;
        I Ap=(a1+4*a2*q)/P,Bp=(b1+4*b2*q)/P;
        I z=4*sq(u)-3,dz=12*sq(u)-3;
        D=(A+B*z)*u;Dp=(Ap+Bp*z)*u;Du=A+B*dz;
        Dpp=4*(a2+b2*z)*u/sq(P); Dpu=Ap+Bp*dz;Duu=24*B*u;
    }
};
struct Polyface{
    I E,Et,Ep,Eu;
    Polyface(I t,I p,I u){
        auto [s,c]=sc(t);auto [v,w]=sc(p);Polynomial z(p,u);
        I j=s*w-sq(c)*v-c*u;
        E=-1+C*(sq(c)*w+s*v)+c*z.D-s*c*z.Dp+j*z.Du;
        Et=C*(-2*s*c*w+c*v)-s*z.D-(sq(c)-sq(s))*z.Dp+(c*w+2*c*s*v+s*u)*z.Du;
        Ep=C*(-sq(c)*v+s*w)+c*z.Dp-s*c*z.Dpp+(-s*v-sq(c)*w)*z.Du+j*z.Dpu;
        Eu=-s*c*z.Dpu+j*z.Duu;
    }
};
I cost(I t,I p,I u){
    return P-t-C*cs(t)*sn(p)+sn(t)*Polynomial(p,u).D;
}
I join_test(I p,I u,Freeze g){
    I h=cs(b)*cs(p)+sn(b)*u;
    return g.k-C*h*sn(p+sn(b)-g.x)-cost(b,p,u);
}
void center_checks(){
    I tp=hull(b,P),ph=hull(0,pi);
    cover("polynomial",Box<3>{tp,ph,ball},[](Box<3> box){
        auto [t,p,u]=box;
        I ss=sn(p);
        if(u>ss||u<-ss)return true;
        Polyface z(t,p,u);
        if(z.E>0)return true;
        if(t.width()>unit/4)return false;
        I E=Polyface(t.mid(),p.mid(),u.mid()).E;
        return E+z.Et*(t-t.mid())+z.Ep*(p-p.mid())+z.Eu*(u-u.mid())>0;
    });
    cover("central join",Box<3>{ph,ball,hull(T,F)},[](Box<3> box){
        auto [p,u,r]=box;
        auto [s,c]=sc(b);auto [v,w]=sc(p);
        if(u>v||u<-v)return true;
        Freeze g(r,angle_d(r));
        if(join_test(p,u,g)>0)return true;
        if(r.width()>unit/4)return false;
        I h=c*w+s*u;auto [snth,csth]=sc(p+s-g.x);
        Polynomial z(p,u);
        I fp=C*c*v*snth-C*h*csth+C*c*w-s*z.Dp;
        I fu=-C*s*snth-s*z.Du;
        I fx=g.p+C*h*csth;
        if(!(r.mid()>=T&&r.mid()<=F))return false;
        Freeze gc(r.mid(),angle_d(r.mid()));
        I V=join_test(p.mid(),u.mid(),gc);
        return V+fp*(p-p.mid())+fu*(u-u.mid())+fx*(g.x-gc.x)>0;
    });
    cover("conditional left edge",Box<3>{tp,ph,ball},[](Box<3> box){
        auto [t,p,u]=box;
        auto [s,c]=sc(t);auto [v,w]=sc(p);
        if(u>v||u<-v)return true;
        I h=c*w+s*u,th=p+s-x0;
        if(k0p<C*h*cs(th))return true;
        if(cost(t,p,u)<-k0-C*h*sn(th))return true;
        return C*sn(x0-s)-s-(P-t+k0)*c+s*c*C*h*cs(th)+C*omc(th)*v>0;
    });
}

