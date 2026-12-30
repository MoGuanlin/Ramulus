// Binary fixed point enclosures. All rounding is by integer arithmetic.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Z=int64_t;
using Wide=__int128;
constexpr int bits=44;
constexpr Z unit=Z(1)<<bits;
constexpr Z cap=Z(1)<<62;
void need(bool b,const char* what="test"){ if(!b){ cerr<<"FAIL "<<what<<"\n";abort(); } }
Z safe(Wide x){ need(-cap<x && x<cap,"range");return Z(x); }
Z floorQ(Wide a,Wide b){
    need(b>0,"division");
    return safe(a>=0 ? a/b : -((-a+b-1)/b));
}
struct I{
    Z l,h;
    I():l(0),h(0){}
    I(int n):l(safe(Wide(n)*unit)),h(l){}
    static I raw(Z l,Z h){need(-cap<l&&l<=h&&h<cap,"box");I r;r.l=l;r.h=h;return r;}
    static I pt(Z a){return raw(a,a);}
    Z width()const{return h-l;}
    Z m()const{return l+(h-l)/2;}
    I mid()const{return pt(m());}
    I lo()const{return pt(l);}
    I hi()const{return pt(h);}
    Z mag()const{return max(-l,h);}
    bool zero()const{return l<=0&&h>=0;}
};
ostream& operator<<(ostream&o,I a){ // for diagnostics only
    return o<<"["<<(double(a.l)/unit)<<","<<(double(a.h)/unit)<<"]";
}
I rat(Z n,Z d=1){return I::raw(floorQ(Wide(n)*unit,d),-floorQ(-Wide(n)*unit,d));}
I hull(I x,I y){return I::raw(min(x.l,y.l),max(x.h,y.h));}
I sym(Z b){return I::raw(-b,b);}
I absI(I a){return I::raw(max({Z(0),a.l,-a.h}),a.mag());}
I intersect(I x,I y){return I::raw(max(x.l,y.l),min(x.h,y.h));}
bool overlaps(I x,I y){return x.h>=y.l&&x.l<=y.h;}
bool inside(I x,I y){return x.l>=y.l&&x.h<=y.h;}
bool operator<(I x,I y){return x.h<y.l;}
bool operator>(I x,I y){return y<x;}
bool operator<=(I x,I y){return x.h<=y.l;}
bool operator>=(I x,I y){return y<=x;}
I operator-(I x){return I::raw(-x.h,-x.l);}
I operator+(I x,I y){return I::raw(x.l+y.l,x.h+y.h);}
I operator-(I x,I y){return I::raw(x.l-y.h,x.h-y.l);}
I operator*(I x,int n){return n<0 ? I::raw(safe(Wide(x.h)*n),safe(Wide(x.l)*n)) :
                                         I::raw(safe(Wide(x.l)*n),safe(Wide(x.h)*n));}
I operator*(int n,I x){return x*n;}
I scaleprod(Wide a,Wide b){return I::raw(floorQ(a,unit),-floorQ(-b,unit));}
I operator*(I x,I y){
    Wide a=Wide(x.l)*y.l,b=Wide(x.l)*y.h,c=Wide(x.h)*y.l,d=Wide(x.h)*y.h;
    return scaleprod(min(min(a,b),min(c,d)),max(max(a,b),max(c,d)));
}
I sq(I x){x=absI(x);return scaleprod(Wide(x.l)*x.l,Wide(x.h)*x.h);}
I operator/(I x,int n){need(n>0);return I::raw(floorQ(x.l,n),-floorQ(-x.h,n));}
I operator/(I x,I y){
    if(y.h<0)return (-x)/(-y);
    need(y.l>0,"divisor");
    return I::raw(floorQ(Wide(x.l)*unit,x.l>=0?y.h:y.l),
                   -floorQ(-Wide(x.h)*unit,x.h<=0?y.h:y.l));
}
I minI(I x,I y){return I::raw(min(x.l,y.l),min(x.h,y.h));}
I maxI(I x,I y){return -minI(-x,-y);}
I widen(I a,Z error){return a+sym(error);}
I frac(I a,int i,int n){return a.lo()+I::pt(a.width())*i/n;}
I section(I a,int i,int n){return hull(frac(a,i,n),frac(a,i+1,n));}
array<I,2> halves(I a){need(a.width()>1,"halves");return {I::raw(a.l,a.m()),I::raw(a.m(),a.h)};}
I range(int l,int h,int den=1){return hull(rat(l,den),rat(h,den));}
const I pi=rat(31415926535897932LL,10000000000000000LL)+I::raw(0,1);
const I P=pi/2;
const I a=rat(7390851332151606LL,10000000000000000LL)+I::raw(0,1);
const I T=P-a,F=pi-T;
const I C=hull(rat(1593498601845181LL,1000000000000000LL),rat(1593498601847181LL,1000000000000000LL));
const I R=hull(rat(18740123,10000000),rat(187401231,100000000));
struct SC{I s,c;};
SC smallsc(I x,int n){
    // Degrees 2n+1, 2n.  For n=9 use |x|<=1/2, for n=3 use |x|<=1/64.
    need((n==9&&x.mag()<=unit/2)||(n==3&&x.mag()<=unit/64),"sincos");
    I m=-sq(x),s=1,c=1;
    for(int j=n;j>=1;j--){
        s=1+s*m/((2*j)*(2*j+1)); c=1+c*m/((2*j)*(2*j-1));
    }
    return {widen(x*s,1),widen(c,1)};
}
SC tabtrig[1025];
void init_trig(){
    for(int j=0;j<=1024;j++){
        auto [s,c]=smallsc(rat(j,2048),9);
        for(int k=0;k<4;k++){I z=2*s*c;c=sq(c)-sq(s);s=z;}
        tabtrig[j]={s,c};
    }

}
SC scpt(Z m){
    if(m<0){auto [s,c]=scpt(-m);return {-s,c};}
    need(m<=8*unit,"trig range");
    constexpr Z d=unit/128;
    int j=(m+d/2)/d;
    auto [s,c]=tabtrig[j];auto [u,v]=smallsc(I::pt(m-j*d),3);
    return {s*v+c*u,c*v-s*u};
}
const I ball=range(-1,1);
SC sc(I x){
    auto [s,c]=scpt(x.m());
    if(x.width()==0)return {s,c};
    Z rad=x.h-x.m();
    // derivative estimate with 1-Lipschitz first derivatives
    I ds=intersect(widen(c,rad),ball),dc=intersect(widen(s,rad),ball);
    s=intersect(s+ds*sym(rad),ball);c=intersect(c+dc*sym(rad),ball);
    return {s,c};
}
I sn(I x){return sc(x).s;}
I cs(I x){return sc(x).c;}
I omc(I x){return 2*sq(sn(x/2));}
I arctansmall(I x,int n){
    need((n==26&&x.mag()<=unit/2)||(n==9&&x.mag()<=unit/5),"atan");
    I out=0;
    for(int j=n;j>=0;j--)out=rat(1,2*j+1)-sq(x)*out;
    return widen(out*x,1);
}
I arctanhalf;
void check_constants(){
    init_trig();
    constexpr Z d=1000000000000000000LL;
    auto ac=[](int q,int n){
        Wide u=q; Z y=0;
        for(int i=0;i<=n;i++,u*=q*q)
            y+=(i%2?-1:1)*floorQ(d,u*(2*i+1));
        need(u>d);
        return y;
    };
    Z p=safe(16*Wide(ac(5,13))-4*Wide(ac(239,3)));
    need(inside(hull(rat(p-300,d),rat(p+300,d)),pi),"Machin");
    arctanhalf=arctansmall(rat(1,2),26);
}
