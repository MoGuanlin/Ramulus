#!/usr/bin/env python3
"""Interval certificate for Lemmas 5.2 and 5.3 of proof_chains.pdf.

Run python3 -B certify_geometry.py --replay to compare with results/ without writing.
"""
from pathlib import Path
from fractions import Fraction as Q
import argparse, json, hashlib
from flint import arb, ctx
from interval_flow import a,interval,encode,flow,field,fields
ROOT=Path(__file__).resolve().parent


def produce(bits=256):
    ctx.prec=bits;ctx.cap=14
    centers=['1.5934986018461821','0.87683692369486865','-0.28390762454509216','0.65354083008355601','0.029354059313043454']
    box=[a(c)+arb(0,a('1e-11').upper()) for c in centers]
    U,s0,p,s,t=box;q=-p-s-t
    D=interval('0.73908513321516064165531208767387340401341175890075','0.73908513321516064165531208767387340401341175890076')
    assert D.lower().cos()>D.lower() and D.upper().cos()<D.upper()
    assert -D<q and q<p and p<0 and D<a('0.75')
    fs=[];margins=[]
    for end in (p,q):
        _,fl=flow(U,s0,end,D,count=512,order=12);fs.append(fl)
        for cell in fl['tubes']:
            theta=-D+interval(*cell['tau'])*(end+D);sigma=cell['state'][0]
            gp=field(theta,sigma,U)[0];z=fields(theta,sigma,U)[1]/U
            tests={'sigma_lower':sigma-a('0.5'),'sigma_upper':a('0.89')-sigma,
                   'radius_monotone':1+gp-a('0.04'),'derivative_bound':2-abs(gp),
                   'query_margin':theta.cos()-abs(z)-a('0.05')}
            assert all(v>0 for v in tests.values()),(cell['tau'],tests)
            margins.append(tests)
    sp,sq=[f['final'][0] for f in fs]
    z0=fields(-D,s0,U)[1]/U;zq=fields(q,sq,U)[1]/U
    y0=-D.sin()**2+D*z0
    # The bounds at the endpoints, verified on the whole boxes.
    endtests={'root_interface':s0-D-a('0.13'),
        'switch_entry':s-sp-a('0.09'),'switch_exit':sq-t-a('0.60'),
        'parent_cap':a(Q(2,3))-sq,'switch_parent_cap':a(Q(2,3))-t,
        'q_lower':q+a('0.4')-a('0.0001'),'q_upper':a('-0.398')-q-a('0.0001'),
        'zq_lower':zq-a('0.814')-a('0.0001'),'zq_upper':a('0.817')-zq-a('0.0001'),
        'y0_lower':y0+a('0.107'),'y0_upper':a('-0.105')-y0,
        'root_contact_span':2*D.sin()*(1+y0)/D-a('1.6'),
        'switch_control':a('0.9')-s,'positive_t':t,
        'contraction':a('0.05')-t/s}
    assert all(v>0 for v in endtests.values()),endtests
    pp=interval('-0.4','-0.398')
    def T(x):return ((pp+x).sin()-(1-x*x).sqrt()*pp.sin())/x
    aa=a('0.7');bb=a('0.725')
    terminal={'lower_bracket':T(aa)-a('0.817')-a('0.0005'),
              'upper_bracket':a('0.814')-T(bb)-a('0.0005'),
              'slope':a('0.4').cos()*(aa.sin()-aa*aa.cos())/(bb*bb)-a('0.19')}
    assert all(v>0 for v in terminal.values()),terminal
    # Bounds for the terminal circle.
    xx=interval('0.7','0.725');dd=(1-xx*xx).sqrt()
    capmean=xx.asin()/xx
    capspan=(xx.cos()-dd)/(xx*pp.cos())
    assert capmean>0 and capmean<2 and capspan>0 and capspan<1
    report=dict(status='PASS_GEOMETRY',bits=bits,root_box=box,D=D,
      flow_p=fs[0],flow_q=fs[1],whole_tube_tests=margins,endpoint_tests=endtests,
      endpoint_values=dict(q=q,sigma_p=sp,sigma_q=sq,z0=z0,zq=zq,y0=y0),
      terminal_tests=terminal,capmean=capmean,capspan=capspan,
      source_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [ROOT/'interval_flow.py',Path(__file__)]})
    return encode(report)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--bits',type=int,default=256);ap.add_argument('--replay',action='store_true');args=ap.parse_args()
    result=produce(args.bits);out=ROOT/'results'/f'geometry_{args.bits}.json'
    if args.replay:
        assert json.loads(out.read_text())==result
        print('PASS exact replay',out)
    else:
        with out.open('x') as f:json.dump(result,f,indent=2)
        print('PASS wrote',out)
    print(json.dumps({k:result[k] for k in ('endpoint_values','endpoint_tests','terminal_tests','capmean','capspan')},indent=2))
