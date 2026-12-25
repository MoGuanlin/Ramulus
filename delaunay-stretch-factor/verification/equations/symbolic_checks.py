"""Exact algebraic identities for the five equations and the reduction of the actions."""
from pathlib import Path
import json,hashlib
import sympy as S
ROOT=Path(__file__).resolve().parent
p,x,V,s,t=S.symbols('p x V s t', real=True)
f=S.Function('f');d=S.sqrt(1-x*x)
F=(1-V*x*S.cos(p))/d+V*d*S.sin(p)
Fx=S.diff(F,x);H=(2+V*S.sin(p))*x*x-3*V*S.cos(p)*x+1-V*S.sin(p)
G=(1-x*x)*(1-V*(x*S.cos(p)+S.sin(p)))/(1+2*x*x-V*(3*x*S.cos(p)+(1-x*x)*S.sin(p)))
cal=F-x*Fx
checks={
 'F_xx':S.diff(F,x,2)-H/d**5,
 'stationary_f_prime':S.diff(cal,p)+S.diff(cal,x)*G+Fx,
 'stationary_f_second':S.diff(-Fx,p)+S.diff(-Fx,x)*G-(-Fx-S.diff(F,p))/x,
 'intercept_x':S.diff(cal-1-V*S.sin(p),x)+x*H/d**5,
 'intercept_p':S.diff(cal-1-V*S.sin(p),p)-(-V*x**3*S.sin(p)/d**3+V*S.cos(p)*(1/d-1)),
}
W=f(p)-x*S.diff(f(p),p)-F
primitive=-S.asin(x)-V*d*S.cos(p)+x*f(p)
checks['same_sign_primitive']=S.diff(primitive,p)-S.diff(primitive,x)+W
q=-p-s-t;ds=S.sqrt(1-s*s);dt=S.sqrt(1-t*t)
N=S.asin(s)-S.asin(t)-V*(dt*S.cos(q)-ds*S.cos(p))+t*f(q)-s*f(p)
checks['input_trim']=S.diff(N,p)-S.diff(N,s)-W.subs(x,s)
checks['output_trim']=S.diff(N,t)-W.subs({p:q,x:t}, simultaneous=True)
checks['phase_derivative']=S.diff(N,p)-(V*dt*S.sin(p+s+t)-V*ds*S.sin(p)-t*S.Subs(S.Derivative(f(x),x),x,q)-s*S.diff(f(p),p))
results={}
for name,expr in checks.items():
 reduced=S.simplify(S.trigsimp(expr));assert reduced==0,(name,reduced);results[name]='EXACT_ZERO'
out=dict(status='PASS_EXACT_IDENTITIES',identities=results,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
(ROOT/'results/symbolic_checks.json').write_text(json.dumps(out,indent=2));print(out['status'])
