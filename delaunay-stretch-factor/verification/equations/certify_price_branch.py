"""Solution of the four contact equations for all V in a closed interval."""
from pathlib import Path
from fractions import Fraction as Q
import json,hashlib
import sympy as sp
from flint import arb,ctx
import certify_coupled_contact as m
from sharp_core_interval import decode,rational
ROOT=Path(__file__).resolve().parent

def produce():
 ctx.prec=256;ctx.cap=14
 raw=json.loads((ROOT/'results/coupled_contact_256.json').read_text());data=decode(raw)
 assert data['status']=='PASS_UNIQUE_COUPLED_MATCHING_ROOT'
 for name,sha in raw['sources'].items():
  source=ROOT/name if name.endswith('.py') else ROOT/'results'/name
  assert hashlib.sha256(source.read_bytes()).hexdigest()==sha
 D=data['D'];U=data['krawczyk_image'][0]
 V=m.interval('1.59349860184618','1.593498601847')
 assert V.lower()<U.lower() and V.upper()>(U/m.a(Q(1,1000000)).cos()).upper()
 inp=json.loads((ROOT/'results/coupled_contact_inputs.json').read_text())
 c=list(map(m.a,inp['center'][1:]));r=[m.a('1e-11')]*4
 box=[x+arb(0,rr.upper()) for x,rr in zip(c,r)]
 e,j,_=m.equations([V.mid()]+c,D)
 mat=sp.Matrix([[sp.Rational(str(rational(z.mid()))) for z in row[1:]] for row in j[1:]])
 inv=mat.inv();pre=[[m.a(str(inv[i,k])) for k in range(4)] for i in range(4)]
 rounds=[]
 for iteration in range(2):
  ec,jc,_=m.equations([V.mid()]+c,D)
  ev,jv,_=m.equations([V]+c,D)
  ex,jx,flows=m.equations([V]+box,D)
  J=[row[1:] for row in jx[1:]];E=ec[1:]
  defect=[[m.a(int(i==j))-sum(pre[i][k]*J[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
  parameter_slope=[-sum(pre[i][k]*jv[k+1][0] for k in range(4)) for i in range(4)]
  image=[c[i]-sum(pre[i][k]*E[k] for k in range(4))+parameter_slope[i]*(V-V.mid())+sum(defect[i][j]*(box[j]-c[j]) for j in range(4)) for i in range(4)]
  rows=[sum(abs(defect[i][j])*r[j]/r[i] for j in range(4)) for i in range(4)]
  assert all(z<1 for z in rows)
  assert all(b.lower()<k.lower() and k.upper()<b.upper() for b,k in zip(box,image)), (iteration,box,image,rows,parameter_slope)
  rounds.append(dict(box=box,center=c,preconditioner=pre,center_residual=E,jacobian=J,image=image,weighted_rows=rows,parameter_slope=parameter_slope))
  if iteration==0:
   # Keep a fixed rational box enclosing the entire first image and root.
   c=[z.mid() for z in image];r=[m.a('1e-11')]*4
   box=[z+arb(0,rr.upper()) for z,rr in zip(c,r)]
   assert all(b.contains(z) for b,z in zip(box,image))
 assert all(b.contains(z) for b,z in zip(rounds[0]['box'],data['krawczyk_image'][1:]))
 return dict(status='PASS_UNIFORM_FOUR_EQUATION_BRANCH',V=V,D=D,U=U,alpha=m.a(Q(1,1000000)),eta=m.a(Q(3,20)),branch_image=image,rounds=rounds,source_root_sha256=hashlib.sha256((ROOT/'results/coupled_contact_256.json').read_bytes()).hexdigest(),source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
 result=produce();(ROOT/'results/price_branch_256.json').write_text(json.dumps(m.encode(result),indent=2));print(result['status']);print(result['branch_image'])
