"""Interval certificate for the scalar inequalities of Section 12 of proof_chains.pdf.

Run python3 -B certify.py. The program recomputes the enclosures and the finite
closed covers and compares them with certificate.json. All comparisons use Arb
balls or integers.
"""
from pathlib import Path
import hashlib
import json
import sys
from functools import lru_cache
from flint import arb as R, arb_series as Series, ctx

HERE = Path(__file__).resolve().parent
PAYLOAD = HERE / 'certificate.json'
ctx.prec = 192
ORDER = 9
ctx.cap = ORDER + 3


def require(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def finite(*xs):
    require(all(x.is_finite() for x in xs), 'nonfinite', xs)


def exact(x):
    require(x.is_exact(), 'inexact encoding')
    return list(map(int, x.man_exp()))


def ball(x):
    finite(x)
    return [exact(x.mid()), exact(x.rad())]


def symmetric(x):
    return R(0, x)


def hull(x, y):
    finite(x, y)
    return x.union(y)


def show(name, *xs):
    print(name, *(x.str(10) if isinstance(x, R) else x for x in xs), flush=True)


U = hull(R('1.59349860184618'), R('1.59349860184619'))
dl = R('.73908513321516064165531208767387340401341175890')
dh = R('.73908513321516064165531208767387340401341175891')
require(dl.cos() > dl and dh.cos() < dh, 'D')
D = hull(dl, dh)
SIG0, P, S, T = [R(c) + symmetric(R('1e-11')) for c in
                 ('.87683692369486865', '-.28390762454509216',
                  '.65354083008355601', '.029354059313043454')]
QPH = -P-S-T
AL = R('-.81')
AR = R('.31')
JOIN = R('-.42')
ZLO = R('-.31')
ZHI = R('.806')
PI2 = R.pi()/2
A1, A2, A3, A4, A5 = map(R, ('1.23426', '.00289', '-.08949', '-.00161', '-.05408'))
LINE = R('1.18')
cert = {'precision': ctx.prec, 'order': ORDER,
        'root': [ball(x) for x in (D, U, SIG0, P, S, T, QPH)]}


def poly(v):
    return v*(A1+v*(A2+v*(A3+v*(A4+v*A5))))


def polyd(v):
    return A1+v*(2*A2+v*(3*A3+v*(4*A4+v*5*A5)))


def char(t, x):
    """f and Lambda evaluated at (t,sigma)"""
    s, c = t.sin_cos()
    b = 1-x*x
    d = b.sqrt()
    fprime = (U*c+U*x*b*s-x)/(b*d)
    f = (1-U*x*c)/d+U*d*s+x*fprime
    return f, fprime/(U*c)


def lamd(t, x, l):
    d = (1-x*x).sqrt()
    return (l-d)/x+(l-1/d)*t.tan()


def field(t, x):
    """G, denominator H and G_sigma"""
    s, c = t.sin_cos()
    b = 1-x*x
    a = 1-U*(x*c+s)
    h = 1+2*x*x-U*(3*x*c+b*s)
    require(h < 0, 'denominator', t, x, h)
    g = b*a/h
    gx = (-2*x*a-U*b*c-g*(4*x-U*(3*c-2*x*s)))/h
    finite(g, gx)
    return g, h, gx


def jets(t, x, k):
    """Taylor coefficients of sigma, including degree k."""
    s, c = Series([t, 1]).sin_cos()
    y = Series([x])
    for i in range(k):
        b = 1-y*y
        g = b*(1-U*(y*c+s))/(1+2*y*y-U*(3*y*c+b*s))
        require(g.prec > i and g[i].is_finite(), 'jet', t, x, i)
        y[i+1] = g[i]/(i+1)
    require(y.prec > k, 'cap')
    return [y[i] for i in range(k+1)]


# A patch around the given phase t, proved on [-.00105,+.00105].
STEP = R(1)/1000
SPAN = symmetric(R('.00105'))


def patch(t, x):
    tbox = t+SPAN
    tube = x+symmetric(R('.0016'))
    require(tube > 0 and tube < 1, 'tube', t)
    g, _, _ = field(tbox, tube)
    image = x+SPAN*g
    require(tube.contains_interior(image), 'Picard', t, tube, image)
    gg, h, gx = field(tbox, image)
    require(gg < 0, 'G sign', t, gg)
    # Both the solution and the one from the midpoint are in image.
    coeffs = jets(t, x.mid(), ORDER)
    coeffs.append(jets(tbox, image, ORDER+1)[-1])
    finite(*coeffs)
    f0, l0 = char(t, x)
    _, lwide = char(tbox, image)
    l = l0+SPAN*lamd(tbox, image, lwide)
    lp = lamd(tbox, image, l)
    sn, cs = tbox.sin_cos()
    margin = f0-1-U*t.sin()+SPAN*U*cs*(l-1)
    require(lp > 0 and margin > R('.005') and 2+U*sn > 0 and
            1-U*sn > 0 and 3-3*U*cs < 0, 'continuous', t, lp, margin, l)
    return (coeffs, x-x.mid(), gx), (image, h, gg, lp, margin)


def dense(pat, dt):
    coeffs, dx, gx = pat
    require(SPAN.contains(dt), 'phase offset', dt)
    z = coeffs[-1]
    for a in reversed(coeffs[:-1]):
        z = a + dt*z
    z += dx*(dt*gx).exp()
    finite(z)
    return z


grid = {}


def integrate():
    # One interval Newton enclosure using the matching equation at -D.
    f0, _ = char(-D, SIG0.mid())
    der = -SIG0*field(-D, SIG0)[1]/(1-SIG0*SIG0).sqrt()**5
    require(der > 0, 'initial derivative')
    sig = SIG0.mid() - (f0+1-U*D.sin())/der
    require(SIG0.contains_interior(sig), 'initial shrink', sig)
    first, tests = patch(-D, sig)
    start = -739
    x0 = dense(first, start*STEP+D)
    bounds = tests
    sha = hashlib.sha256()
    centers = {}
    for direction, end in ((-1, -812), (1, 312)):
        x = x0
        for i in range(start, end+direction, direction):
            data, tests = patch(i*STEP, x)
            bounds = tuple(hull(a,b) for a,b in zip(bounds,tests))
            grid[i] = data
            centers[i] = ball(x)
            sha.update(str([i, ball(x), *map(ball,tests)]).encode())
            if i != end:
                x = dense(data, direction*STEP)
    require(sorted(grid) == list(range(-812,313)), 'patch coverage')
    cert['integration'] = {'sigma0':ball(sig), 'grid_nodes':len(grid),
                           'centers_in_order': [centers[i] for i in sorted(grid)],
                           'global': list(map(ball,bounds)), 'sha256':sha.hexdigest()}
    show('sigma0', sig)
    show('sigma, H, G, Lambda prime, margin', *bounds)


def point(t):
    """sigma, f and Lambda at the phase t"""
    i = int((1000*t+R(1)/2).mid().floor().unique_fmpz())
    x = dense(grid[i], t-i*STEP)
    f, l = char(t, x)
    finite(f, l)
    return x, f, l


def along(t):
    """Ranges over a phase box by monotonicity of sigma and Lambda."""
    require(t > R('-.812') and t < R('.312'), 'phase box', t)
    x1, _, l1 = point(t.lower())
    x2, _, l2 = point(t.upper())
    return hull(x1,x2), hull(l1,l2)


def setup():
    integrate()
    global B, A0, LSTAR, YSTAR, ZSTAR
    _, f, B = point(AL)
    A0 = f-U*B*AL.sin()-poly(B)
    _, _, last = point(AR)
    require(B > R('.499') and B < R('.5') and last > 1, 'extension')
    LSTAR, YSTAR, ZSTAR = point(P)[2], T/S, -QPH
    ds, dt = (1-S*S).sqrt(), (1-T*T).sqrt()
    require((1/ds-1)/(1/dt+1) > YSTAR, 'regular coordinates')
    cert['parameters'] = list(map(ball,(B,A0,last,LSTAR,YSTAR,ZSTAR)))
    show('b*, a*, Lambda(.31)',B,A0,last)
    show('contact', LSTAR, YSTAR, ZSTAR)


def regular_price(l, line):
    if line:
        return A0+poly(JOIN)+LINE*(l-JOIN), LINE, R(0)
    return A0+poly(l), polyd(l), 2*A2+l*(6*A3+l*(12*A4+l*20*A5))


def cells(lo, hi, n):
    for i in range(n):
        yield lo+(hi-lo)*i/n, lo+(hi-lo)*(i+1)/n


def differential():
    # The analytic opposite sum is decreasing from B, since -U sin t < LINE.
    require(-U*AL.sin() < LINE and LINE < U and LINE > U*ZHI.sin(), 'line')
    slope_bounds, sum_bounds, tip_bounds = [], [], []
    for a,b in cells(JOIN, R('.5'), 256):
        l = hull(a,b)
        g,d,_ = regular_price(l,False)
        endpoint = 1-g+(l-1)*d
        require(d > U*ZHI.sin() and d < U and endpoint < -R('.001'),
                'polynomial endpoint/slope', l, d, endpoint)
        slope_bounds.append(d)
        tip_bounds.append(endpoint)
    endpoint = 1-regular_price(JOIN,True)[0]+(JOIN-1)*LINE
    require(endpoint < -R('.001'), 'line endpoint')
    tip_bounds.append(endpoint)
    # On [0,.42] cancel the odd part; on [.42,B] use the line for -l.
    for a,b in cells(R(0), -JOIN, 128):
        l = hull(a,b)
        val = 2*(A0+l*l*(A2+l*l*A4))
        require(val < -R('.0005'), 'opposite poly',l,val)
        sum_bounds.append(val)
    for a,b in cells(-JOIN, R('.5'), 1024):
        l = hull(a,b)
        val = 2*A0+poly(JOIN)+poly(l)+LINE*(-l-JOIN)
        require(val < -R('.0005'), 'opposite join',l,val)
        sum_bounds.append(val)
    for label,out in [('slopes',slope_bounds),('endpoint',tip_bounds),('sum',sum_bounds)]:
        cert[label] = [len(out),ball(min(x.lower() for x in out)),ball(max(x.upper() for x in out))]
    # For the line T is constant in l and the right side smallest at JOIN.
    for line in (False,True):
        counts = [0,0,0,0]
        sha = hashlib.sha256()

        program = []
        def test(a, b, u, v, depth):
            counts[0] += 1
            counts[3] = max(counts[3],depth)
            require(depth <= 36, 'D budget', a,b,u,v)
            l,c = hull(a,b),hull(u,v)
            g,d,d2 = regular_price(l,line)
            M = l*d-g
            val = 1+c*(M-c*d)
            if val < 0:
                program.append('T')
                sha.update(b'T')
                counts[1] += 1
                return
            lm, cm = (a+b)/2, (u+v)/2
            gm,dm,_ = regular_price(lm,line)
            tm = 1-cm*gm+cm*(lm-cm)*dm
            center = tm*tm-(1-cm*cm)*(1-cm*lm)**2*(U*U-dm*dm)
            h, j, k = 1-c*c, 1-c*l, U*U-d*d
            dl = 2*(val*c*(l-c)*d2+h*j*(c*k+j*d*d2))
            dc = 2*(val*(M-2*c*d)+j*k*(c*j+l*h))
            bound = center+dl*(l-lm)+dc*(c-cm)
            finite(val,bound)
            if bound < 0:
                program.append('S')
                sha.update(b'S')
                counts[2] += 1
                return
            if line or depth%2 == 0:
                program.append('c')
                sha.update(b'c')
                test(a,b,u,cm,depth+1)
                test(a,b,cm,v,depth+1)
            else:
                program.append('l')
                sha.update(b'l')
                test(a,lm,u,v,depth+1)
                test(lm,b,u,v,depth+1)
        test(JOIN, JOIN if line else R('.5'), R(0), R(1), 0)
        require(counts[0] == 2*(counts[1]+counts[2])-1, 'tree D')
        cert['D_line' if line else 'D_poly'] = [counts,sha.hexdigest(),''.join(program)]
        show('D line' if line else 'D polynomial', counts)


def smooth_A(z):
    return 1+point(-z)[1]-U*z.sin()


def small_y():
    bound = smooth_A(ZLO)+2*U*(ZLO.sin()+1)
    require(bound < 6, 'A maximum', bound)
    cert['maximum_A'] = ball(bound)
    show('maximum A',bound)


def geom(w):
    # B(w), where the exact relation is B(w)=1-r^2, r=(1-y)/(1+y).
    return (1-w.sinc()**2)/(w/2).cos()**2


def geom_jet(w, b):
    require(w > 0 and w < PI2, 'opening derivatives',w)
    sn,cs = w.sin_cos()
    si = sn/w
    sp = (cs-si)/w
    spp = -si-2*sp/w
    a = 1/(w/2).cos()**2
    t = (w/2).tan()
    bp = b*t-2*a*si*sp
    bpp = 2*bp*t+b*(a/2-t*t)-2*a*(sp*sp+si*spp)
    finite(bp,bpp)
    return bp,bpp


def Ajet(z):
    x,l = along(-z)
    sn,cs = z.sin_cos()
    return -U*cs*(1+l), U*(sn*(1+l)+cs*lamd(-z,x,l))


def center_u(r):
    """Enclose w/2 at a point r by bisection on w."""
    target = 1-r*r
    a,b = R('1.45'), R('1.49')
    require(geom(a) < target and geom(b) > target, 'central bracket')
    for _ in range(64):
        m = (a+b)/2
        val = geom(m)
        if val < target:
            a = m
        else:
            require(val > target, 'central bisection', r)
            b = m
    return hull(a,b)/2


def center_slab(a,b):
    r = hull(a,b)
    u = hull(center_u(a),center_u(b))
    bp,bpp = geom_jet(2*u,1-r*r)
    require(bp > 0, 'B prime', r,bp)
    up = -r/bp
    upp = -(1+2*bpp*up*up)/bp
    return r,u,up,upp


def central_first(n=512):
    maxima = []
    angles = []
    for a,b in cells(R(0),R(1)/7,n):
        r,u,up,upp = center_slab(a,b)
        dd = R(0)
        for e in (-1,1):
            z = u+e*r/2
            zp = up+R(e)/2
            require(z > ZLO and z < ZHI, 'Z angle',r,z)
            angles.append(z)
            p1,p2 = Ajet(z)
            dd += 2*e*p1*zp+(1+e*r)*(p2*zp*zp+p1*upp)
        require(dd < 0, 'central K',r,dd)
        maxima.append(dd.upper())
    cert['Z1'] = [n, ball(max(maxima)), ball(min(z.lower() for z in angles)),
                  ball(max(z.upper() for z in angles))]
    show('central K second upper',max(maxima))


def priced_point(piece, v):
    """Return l and g(l), using input v=l for line and poly, v=theta otherwise."""
    if piece == 2:
        _,f,l = point(v)
        return l, f-U*l*v.sin()
    return v, regular_price(v, piece == 0)[0]


def priced_range(piece, a,b):
    """l and g'(l) on a piece, with analytic branch possibly extended to AR."""
    v = hull(a,b)
    if piece == 2:
        return hull(point(a)[2],point(b)[2]), -U*v.sin()
    return v, regular_price(v,piece==0)[1]


def price_domains():
    return [(R(-1), JOIN), (JOIN,R('.5')), (AL,AR)]


def central_second(n=32):
    counts = [0,0,0]
    levels = [0,0,0]
    sha = hashlib.sha256()
    top = R(-100)
    program = []
    for a,b in cells(R(1)/7,R(1)/5,n):
        r,u,up,_ = center_slab(a,b)
        zp,zm = u+r/2,u-r/2
        require(zp > -PI2 and zp < PI2 and zm > ZLO and zm < ZHI, 'Z2 angles')
        # Midpoint and range of A(z_minus).
        rm = (a+b)/2
        um = center_u(rm)
        zpm,zmm = um+rm/2,um-rm/2
        am = smooth_A(zmm)
        ap = Ajet(zm)[0]
        amrange = am+ap*(zm-zmm)
        ym = (1-rm)/(1+rm)
        y = (1-r)/(1+r)
        yr = -2/(1+r)**2
        for piece,(left,right) in enumerate(price_domains()):
            def visit(lo,hi,depth):
                nonlocal top
                require(depth < 20,'Z2 budget',piece,lo,hi,a,b)
                lm,gm = priced_point(piece,(lo+hi)/2)
                l,d = priced_range(piece,lo,hi)
                val = 1+gm-U*(1+lm)*zpm.sin()+ym*am
                dl = d-U*zp.sin()
                dr = (-U*(1+l)*zp.cos()*(up+R(1)/2)
                      +yr*amrange+y*ap*(up-R(1)/2))
                bound = val+dl*(l-lm)+dr*(r-rm)
                finite(bound)
                if bound < 0:
                    counts[piece] += 1
                    levels[piece] = max(levels[piece],depth)
                    program.append('+')
                    sha.update(b'+')
                    top = max(top,bound.upper())
                    return
                program.append('*')
                sha.update(b'*')
                mid = (lo+hi)/2
                visit(lo,mid,depth+1)
                visit(mid,hi,depth+1)
            visit(left,right,0)
    cert['Z2'] = [n, counts, levels, ball(top),sha.hexdigest(),''.join(program)]
    show('Z2',counts,levels,top)


# The local (l,y) rectangle is the image of this rectangle in (theta,w).
TL, TR = R('-.2855'), R('-.2823')
WL, WR = R('.6816'), R('.6842')
WMIN, WMAX = R('.077'), R('1.4566')


def bw_data(w):
    b = geom(w)
    require(b > 0 and b < 1, 'opening point', w, b)
    r = (1-b).sqrt()
    return b,r,(1-r)/(1+r)


def local_hessian(n=32):
    require(P > TL and P < TR and S+T > WL and S+T < WR,
            'contact containment')
    require(point(TL)[2] > B and point(TR)[2] < 1,
            'contact piece')
    best,detmin = R(-1000), R(1000)
    alphas = []
    for a,b in cells(TL,TR,n):
        ph = hull(a,b)
        x,l = along(ph)
        lp = lamd(ph,x,l)
        require(lp > 0,'local analytic',lp)
        ngpp = U*ph.cos()/lp
        for c,d in cells(WL,WR,n):
            w = hull(c,d)
            v,r,y = map(hull,bw_data(c),bw_data(d))
            vp,vpp = geom_jet(w,v)
            require(vp > 0, 'B local prime')
            yp = vp/r/(1+r)/(1+r)
            ypp = yp*(vpp/vp+vp/(2*r)*(1/r+2/(1+r)))
            wy = 1/yp
            wyy = -ypp*wy**3
            z = ZSTAR + 14*(l-LSTAR) + 27*(y-YSTAR)
            require(z > ZLO and z < ZHI, 'affine angle',z)
            alphas.append(z)
            ap,app = Ajet(z)
            sn,cs = (w-z).sin_cos()
            # Basis (1,0), (-2,1). dz = 14,-1 and d(w-z) = -14,wy+1.
            def entry(i,j):
                h,k = i
                hh,kk = j
                dz,dzz = 14*h+27*k,14*hh+27*kk
                dv,dvv = wy*k-dz,wy*kk-dzz
                return (ngpp*h*hh+U*cs*(h*dvv+hh*dv)
                        +U*(1-l)*(sn*dv*dvv-cs*wyy*k*kk)
                        +ap*(k*dzz+kk*dz)+y*app*dz*dzz)
            e1,e2 = (1,0),(-2,1)
            aa,ab,bb = entry(e1,e1),entry(e1,e2),entry(e2,e2)
            det = aa*bb-ab*ab
            require(aa < 0 and det > 0, 'contact Hessian', ph,w,aa,ab,bb,det)
            best,detmin = max(best,aa.upper()),min(detmin,det.lower())
    cert['O_local'] = [n,n,ball(best),ball(detmin),
                       ball(min(z.lower() for z in alphas)),ball(max(z.upper() for z in alphas))]
    show('local Hessian',n,best,detmin)


# Approximate tangent and Lambda tables only suggest angles. All resulting
# angles, envelopes, and upper bounds are verified independently of this step.
def angle_table():
    out = []
    for j in range(-1570,807):
        z = j*STEP
        out.append((z.tan(), R(2) if j < -310 else 1+point(-z)[2]))
    return out


def suggest(table, l, w, y):
    sn,cs = w.sin_cos()
    a,b = (1-l)*cs,(1-l)*sn
    def score(j):
        t,u = table[j+1570]
        return (a+b*t-y*u).mid()
    i,j = -1570,806
    if score(j) <= 0:
        return j*100000
    if score(i) >= 0:
        return i*100000
    while i+1 < j:
        k = (i+j)//2
        if score(k) >= 0:
            j = k
        else:
            i = k
    low,high = score(i),score(j)
    q = -low*100000/(high-low)
    return i*100000+int(q.mid().floor().unique_fmpz())


@lru_cache(maxsize=65536)
def envelope(index):
    z = R(index)/100000000
    require(z > -PI2 and z < PI2 and index <= 80600000, 'off-domain angle',index)
    if index >= -31000000:
        value = smooth_A(z)
    else:
        value = smooth_A(ZLO)+2*U*(ZLO.sin()-z.sin())
    finite(z,value)
    return z,value


def wbox(a,b):
    w,wm = hull(a,b),(a+b)/2
    v,r,y = map(hull,bw_data(a),bw_data(b))
    vp,_ = geom_jet(w,v)
    yp = vp/r/(1+r)/(1+r)
    ym = bw_data(wm)[2]
    finite(yp,ym)
    return w,wm,ym,yp


def lbox(piece,a,b):
    lm,gm = priced_point(piece,(a+b)/2)
    l,d = priced_range(piece,a,b)
    return l,lm,gm,d


def outward(plans=None):
    require(bw_data(WMIN)[2] < R(1)/2000 and bw_data(WMAX)[2] > R(2)/3,
            'opening cover')
    require(WMIN > 0 and WMIN < WL and WL < WR and WR < WMAX and WMAX < PI2
            and AL < TL and TL < TR and TR < AR, 'splits')
    table = angle_table() if plans is None else None
    cert['angle_plans'] = {}
    results = []
    for piece,(left,right) in enumerate(price_domains()):
        vranges = [(left,right)] if piece != 2 else [(AL,TL),(TL,TR),(TR,AR)]
        wranges = [(WMIN,WL),(WL,WR),(WR,WMAX)]
        for i,(a,b) in enumerate(vranges):
            for j,(c,d) in enumerate(wranges):
                if (piece,i,j) == (2,1,1):
                    # Entirely covered by local_hessian.
                    continue
                sha = hashlib.sha256()
                key = f'{piece}_{i}_{j}'
                tree = [] if plans is None else plans[key]
                pos = 0
                counts = [0,0,0,0]
                top = R(-100)
                @lru_cache(None)
                def prices(idx):
                    level = idx.bit_length()-1
                    n = 1<<level
                    k = idx-n
                    return lbox(piece,a+(b-a)*k/n,a+(b-a)*(k+1)/n)

                @lru_cache(None)
                def widths(idx):
                    level = idx.bit_length()-1
                    n = 1<<level
                    k = idx-n
                    return wbox(c+(d-c)*k/n,c+(d-c)*(k+1)/n)

                def check(il,iw,depth):
                    nonlocal top,pos
                    counts[0] += 1
                    counts[3] = max(counts[3],depth)
                    require(depth <= 56 and counts[0] <= 1000000,
                            'O budget',piece,i,j,il,iw)
                    l,lm,gm,gd = prices(il)
                    w,wm,ym,yp = widths(iw)
                    # Each tree in preorder has 'l' and 'w' for internal
                    # nodes. A leaf gives the exact numerator for z.
                    if plans is not None:
                        cmd = tree[pos]
                        pos += 1
                        require(cmd in ('l','w') or type(cmd) is int, 'O instruction')
                    else:
                        cmd = suggest(table,lm,wm,ym)
                    if type(cmd) is int:
                        z,av = envelope(cmd)
                        val = 1-gm-U*(1-lm)*(wm-z).sin()+ym*av
                        sn,cs = (w-z).sin_cos()
                        dl = (U*sn-gd)*(l-lm)
                        dw = (yp*av-U*(1-l)*cs)*(w-wm)
                        bound = val+dl+dw
                        finite(bound)
                        if bound < 0:
                            counts[1] += 1
                            top = max(top,bound.upper())
                            sha.update(b'z'+cmd.to_bytes(4,'big',signed=True))
                            if plans is None:
                                tree.append(cmd)
                            return
                        require(plans is None,'O leaf failure', key,il,iw,cmd,bound)
                        cmd = 'l' if dl.abs_upper() > dw.abs_upper() else 'w'
                    if plans is None:
                        tree.append(cmd)
                    if cmd == 'l':
                        sha.update(b'l')
                        counts[2] += 1
                        check(2*il,iw,depth+1)
                        check(2*il+1,iw,depth+1)
                    else:
                        require(cmd == 'w','O split')
                        sha.update(b'w')
                        check(il,2*iw,depth+1)
                        check(il,2*iw+1,depth+1)
                check(1,1,0)
                require(len(tree) == counts[0] and (plans is None or pos == len(tree)),
                        'tree parsing')
                cert['angle_plans'][key] = tree
                require(counts[0] == 2*counts[1]-1, 'tree O')
                results.append([piece,i,j,counts,ball(top),sha.hexdigest()])
                show('O',piece,i,j,counts,top)
    require(len(results) == 14,'root rectangle count')
    cert['O_outside'] = results


def main():
    require(sys.argv[1:] in ([], ['--record']), 'usage')
    record = bool(sys.argv[1:])
    if record:
        require(not PAYLOAD.exists(), 'refusing to overwrite')
        plans = None
    else:
        saved = json.loads(PAYLOAD.read_text())
        plans = saved['angle_plans']
        require(isinstance(plans,dict), 'missing plans')
    cert['source'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    setup()
    differential()
    small_y()
    central_first()
    central_second()
    local_hessian()
    outward(plans)
    total = sum(r[3][1] for r in cert['O_outside'])
    show('strict O leaves',total)
    if record:
        with PAYLOAD.open('x') as dst:
            json.dump(cert, dst, sort_keys=True, separators=(',',':'))
            dst.write('\n')
        print('Recorded all tests.')
    else:
        require(cert == saved,'payload mismatch')
        print('PASS. Full replay and payload match.')


if __name__ == '__main__':
    main()
