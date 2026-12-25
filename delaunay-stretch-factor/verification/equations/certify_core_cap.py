"""Sign of the residual of the zero-rail caps for all V and all phases in [-3/4,p_*(V)]."""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

from uniform_core import Core, a, interval, encode, arb, cap_residual_xy

ROOT=Path(__file__).resolve().parent


def produce(bits=256,max_nodes=200000):
    core=Core(bits)
    # cos^2(a)=a has its sole positive root below this rational upper bound.
    amax=a('0.642');assert amax.cos()**2<amax
    span=core.end+core.D
    ystar=(core.restart+core.D)/span
    # Near the contact the Hessian is negative definite, checked on small boxes.
    yl=Q(str(float(ystar.mid())-0.001))
    yr=Q(str(float(ystar.mid())+0.001))
    inner=(Q('0.999'),Q(1),yl,yr)
    assert a(yl)<ystar and a(yr)>ystar
    hessian_cells=[]
    for i in range(16):
        xl=inner[0]+(inner[1]-inner[0])*Q(i,16)
        xr=inner[0]+(inner[1]-inner[0])*Q(i+1,16)
        for j in range(32):
            y0=yl+(yr-yl)*Q(j,32);y1=yl+(yr-yl)*Q(j+1,32)
            hh=cap_residual_xy(core,interval(xl,xr),interval(y0,y1)).h
            determinant=hh[0][0]*hh[1][1]-hh[0][1]**2
            assert hh[0][0]<0 and determinant>0, (i,j,hh,str(determinant))
            hessian_cells.append(dict(box=list(map(str,(xl,xr,y0,y1))),hessian=hh,determinant=determinant))
    print('CONTACT_HESSIAN_COVER',len(hessian_cells),flush=True)
    pending=[(Q(0),Q(1),Q(0),Q(1))]
    leaves=[];visited=0
    while pending:
        box=pending.pop();visited+=1
        assert visited<=max_nodes, ('node budget',len(pending))
        if visited%10000==0:print('CAP_NODES',visited,'pending',len(pending),flush=True)
        xl,xr,ylb,yrb=box
        x=interval(xl,xr);y=interval(ylb,yrb)
        aa=core.D-span*(x+y)/2
        reason=None;bound=None
        if aa>amax:reason='outside_cap'
        elif xl>=inner[0] and xr<=inner[1] and ylb>=inner[2] and yrb<=inner[3]:
            reason='strict_concavity_at_exact_contact'
        elif aa<a('0.70'):
            rr=cap_residual_xy(core,x,y)
            bound=rr.v
            if bound<0:reason='negative_natural_interval'
            else:
                xc=a((xl+xr)/2);yc=a((ylb+yrb)/2)
                center=cap_residual_xy(core,xc,yc)
                mv=center.v+rr.g[0]*(x-xc)+rr.g[1]*(y-yc)
                bound=bound.intersection(mv)
                if bound<0:reason='negative_centered_interval'
        if reason:
            leaves.append(dict(box=list(map(str,box)),reason=reason,
                               upper=None if bound is None else bound.upper()))
            continue
        if xr-xl>=yrb-ylb:
            mid=(xl+xr)/2
            pending.append((xl,mid,ylb,yrb));pending.append((mid,xr,ylb,yrb))
        else:
            mid=(ylb+yrb)/2
            pending.append((xl,xr,ylb,mid));pending.append((xl,xr,mid,yrb))
    counts={}
    for leaf in leaves:counts[leaf['reason']]=counts.get(leaf['reason'],0)+1
    paths=[Path(__file__),ROOT/'uniform_core.py',ROOT/'sharp_core_interval.py',ROOT/'certify_coupled_contact.py',ROOT/'certify_price_branch.py']
    return dict(status='PASS_ALL_CORE_CAP_ACTIONS',bits=bits,nodes=visited,
        method='Dyadic unit-square partition; cap exclusion, interval negativity, or negative Hessian at the exact certified contact.',
        ystar=ystar,inner_local_box=list(map(str,inner)),local_hessian_cover=hessian_cells,leaf_counts=counts,leaves=leaves,
        ode=dict(steps=core.count,order=core.order,extended_end=core.integration_end,
                 final=core.final,matching_certificate_sha256=core.source_certificate_sha256),
        sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        scope='All zero-rail caps with both phases in [-3/4,p_star(V)].')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--bits',type=int,default=256)
    ap.add_argument('--max-nodes',type=int,default=200000)
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    result=produce(args.bits,args.max_nodes)
    print(json.dumps(encode({k:v for k,v in result.items() if k not in ('leaves','local_hessian_cover')}),indent=2))
    if args.output:
        with args.output.open('x') as f:json.dump(encode(result),f,indent=2)
