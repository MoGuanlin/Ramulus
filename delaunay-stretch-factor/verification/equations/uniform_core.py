"""Interval integration of the scalar differential equation for all V, with the
support inequality on [-3/4,-0.2838] and the inequality at the corner."""
from fractions import Fraction as Q
from pathlib import Path
import json,hashlib
from flint import arb,arb_series,ctx
import certify_coupled_contact as m
from sharp_core_interval import a,interval,encode,decode,rational,horner,Jet,cap_residual_xy
ROOT=Path(__file__).resolve().parent

class Segment:
 def __init__(self,U,start,s0,end,count=512,order=12):
  self.U=U;self.start=start;self.end=end;self.T=end-start;self.count=count;self.order=order;self.cells=[]
  h=a(Q(1,count));zh=interval(0,Q(1,count));s=s0
  def coefficients(tau,sv,n):
   assert ctx.cap>=n+1
   cs=[sv]
   for k in range(n):
    ts=arb_series([tau,1],prec=k+1);ss=arb_series(cs,prec=k+1)
    rhs=self.T*m.field(start+self.T*ts,ss,U)[0];cs.append(rhs[k]/(k+1))
   return cs
  for i in range(count):
   tau=a(Q(i,count));tb=interval(Q(i,count),Q(i+1,count));pp=start+self.T*tb
   fs=self.T*m.field(start+self.T*tau,s,U)[0];speed=abs(fs).upper()+1
   for attempt in range(12):
    tube=s+arb(0,(h*speed).upper());assert tube>0 and tube<1
    den=1+2*tube*tube-U*(3*tube*pp.cos()+(1-tube*tube)*pp.sin());assert den<0
    ft=self.T*m.field(pp,tube,U)[0];reach=s+zh*ft
    if tube.lower()<reach.lower() and reach.upper()<tube.upper():break
    speed*=2
   else:raise AssertionError('Picard inclusion')
   mid=s.mid();cs=coefficients(tau,mid,order);rem=coefficients(tb,tube,order+1)[-1]
   gs=self.T*m.field(pp,tube,U)[1];dev=s-mid
   final=(horner(cs,h)+h**(order+1)*rem+(h*gs).exp()*dev).intersection(s+h*ft)
   self.cells.append(dict(tau=tau,phase=pp,coefficients=cs,remainder=rem,tube=tube,final=final,denominator=den,initial_deviation=dev,gs=gs))
   s=final
  self.final=s
 def control(self,p):
  tau=(p-self.start)/self.T
  lo=max(Q(0),rational(tau.lower()));hi=min(Q(1),rational(tau.upper()));assert lo<=hi
  first=max(0,int(lo*self.count));last=min(self.count-1,int(hi*self.count));answer=None
  for i in range(first,last+1):
   c=self.cells[i];left=max(lo,Q(i,self.count));right=min(hi,Q(i+1,self.count))
   if left>right:continue
   dt=interval(left-Q(i,self.count),right-Q(i,self.count))
   value=(horner(c['coefficients'],dt)+dt**(self.order+1)*c['remainder']+(dt*c['gs']).exp()*c['initial_deviation']).intersection(c['tube'])
   answer=value if answer is None else answer.union(value)
  assert answer is not None;return answer

class Core:
 def __init__(self,bits=256,count=512,order=12):
  ctx.prec=bits;ctx.cap=order+2
  path=ROOT/'results/price_branch_256.json';raw=json.loads(path.read_text());data=decode(raw)
  assert data['status']=='PASS_UNIFORM_FOUR_EQUATION_BRANCH'
  assert hashlib.sha256((ROOT/'certify_price_branch.py').read_bytes()).hexdigest()==data['source_sha256']
  assert hashlib.sha256((ROOT/'results/coupled_contact_256.json').read_bytes()).hexdigest()==data['source_root_sha256']
  self.U=data['V'];self.s0,self.end,self.sw_s,self.sw_t=data['branch_image'];self.rootD=data['D']
  self.start=a('-0.75');self.D=-self.start;self.integration_end=a('-.2838');self.T=self.integration_end-self.start
  assert self.integration_end>self.end
  self.restart=-self.end-self.sw_s-self.sw_t;self.count=count;self.order=order;self.bits=bits
  self.source_certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest()
  self.backward=Segment(self.U,-self.rootD,self.s0,self.start,512,order)
  self.forward=Segment(self.U,-self.rootD,self.s0,self.integration_end,count,order)
  self.cells=self.backward.cells+self.forward.cells;self.final=self.forward.final
  lower=-(1/self.U).acos()+data['eta']
  assert lower>self.start and lower<-self.rootD and -self.rootD<self.end
  self.requested_lower=lower
 def control(self,p):
  answer=None
  if p.lower()<=(-self.rootD).upper():answer=self.backward.control(p)
  if p.upper()>=(-self.rootD).lower():
   v=self.forward.control(p);answer=v if answer is None else answer.union(v)
  assert answer is not None;return answer
 def fields(self,p):
  s=self.control(p);d=(1-s*s).sqrt();f,fp=m.fields(p,s,self.U)
  fpp=(fp-self.U*(s*p.sin()/d+d*p.cos()))/s
  return f,fp,fpp

def support_and_corner(core):
 margins=[]
 for c in core.cells:
  p=c['phase'];s=c['tube'];U=core.U
  aa=2+U*p.sin();d0=1-U*p.sin();d1=3-3*U*p.cos();ds=aa*s*s-3*U*p.cos()*s+d0
  assert aa>0 and d0>0 and d1<0 and ds<0
  pm=p.mid();sm=s.mid();d=(1-s*s).sqrt()
  fm=m.fields(pm,sm,U)[0]-1-U*pm.sin()
  gs=-s*ds/d**5
  gp=-U*s**3*p.sin()/d**3+U*p.cos()*(1/d-1)
  gap=fm+gs*(s-sm)+gp*(p-pm)
  assert gap>0,('support gap',p,gap)
  assert 1+m.field(p,s,U)[0]>0
  margins.append(dict(phase=p,control=s,quadratic=aa,at_zero=d0,at_one=d1,at_control=ds,intercept_gap=gap,radius=1+m.field(p,s,U)[0]))
 P=core.end;A=core.start;L=-P-A;aa=L/2
 sc=aa+aa.tan()*(aa.cos()**2-aa**2).sqrt();tc=L-sc
 assert sc>0 and sc<1 and tc>0 and tc<sc and L>1
 fP=core.fields(P)[0];fA=core.fields(A)[0]
 def B(x,p):return (1-core.U*x*p.cos())/(1-x*x).sqrt()
 deriv=B(sc,P)+B(L-1,A)-fP-fA
 residual=sc.asin()-tc.asin()-core.U*((1-tc*tc).sqrt()*A.cos()-(1-sc*sc).sqrt()*P.cos())+tc*fA-sc*fP
 assert deriv<0 and residual<0
 return dict(support=margins,corner=dict(s=sc,t=tc,derivative_upper=deriv,residual=residual),requested_lower=core.requested_lower)

if __name__=='__main__':
 core=Core();result=support_and_corner(core)
 result.update(status='PASS_UNIFORM_SUPPORT_AND_CORNER',ode_cells=core.cells,price_branch_sha256=core.source_certificate_sha256,sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),ROOT/'certify_coupled_contact.py',ROOT/'sharp_core_interval.py']})
 (ROOT/'results/uniform_support_256.json').write_text(json.dumps(encode(result),indent=2));print(result['status']);print(result['corner'])
