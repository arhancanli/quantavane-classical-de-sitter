"""Exact checks for Section 14 of the paper (warp factor and dilaton that vary, O4-planes along a Killing field; inequality for smeared sources).
Arhan Canli, Quantavane, 2026.  Python 3.9 or newer, standard library only, fractions only.  Usage: python3 check_varying.py [seed]

 1  coefficients of L log a after the equations of motion
 2  Bochner's formula with the weight w, and the exterior derivative of the five-form J, at random second-order jets of a metric with a
    Killing field, of A, phi and of a four-form that is NOT invariant along the field
 3  the three brackets of d J are sums of squares
 4  the flat solution of O4/D4, with an arbitrary smooth source density, obeys the equations of the setting, component by component, and
    has J = 0; this tests the signs and the normalisation of the source terms
 5  the coefficients in the inequality for smeared sources, and the constant 3/50
Each part contains a control, a wrong statement that has to be rejected.  Not checked by program: the zeros of K, Stokes' theorem, the
behaviour of J at localised sources, the averages over the source planes."""
from fractions import Fraction as Q
from itertools import combinations
import random, sys
R = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 14)
N = 6; I = range(N); fails = []
def test(name, good, controls):
    ok = bool(good) and not any(controls)
    print(('ok   ' if ok else 'BAD  ') + name + '   controls rejected: %d of %d' % (sum(not c for c in controls), len(controls)))
    if not ok: fails.append(name)
def r(): return Q(R.randint(-6, 6), R.randint(1, 3))

# ---------- functions as second-order Taylor polynomials c + l_i x_i + q_ij x_i x_j / 2 ----------
class T:
    def __init__(s, c, l=None, q=None):
        s.c = Q(c); s.l = l or [Q(0)]*N; s.q = q or [[Q(0)]*N for _ in I]
    def __add__(s, o):
        o = tt(o); return T(s.c+o.c, [a+b for a, b in zip(s.l, o.l)], [[a+b for a, b in zip(u, v)] for u, v in zip(s.q, o.q)])
    __radd__ = __add__
    def __mul__(s, o):
        o = tt(o); return T(s.c*o.c, [s.c*o.l[i]+s.l[i]*o.c for i in I],
                            [[s.c*o.q[i][k]+s.q[i][k]*o.c+s.l[i]*o.l[k]+s.l[k]*o.l[i] for k in I] for i in I])
    __rmul__ = __mul__
    def __neg__(s): return s*(-1)
    def __sub__(s, o): return s+tt(o)*(-1)
    def __rsub__(s, o): return tt(o)-s
    def of(s, f0, f1, f2): return T(f0, [f1*a for a in s.l], [[f1*s.q[i][k]+f2*s.l[i]*s.l[k] for k in I] for i in I])
    def inv(s): return s.of(1/s.c, -1/s.c**2, 2/s.c**3)
    def exp(s): assert s.c == 0; return s.of(1, 1, 1)
    def d(s, i): return T(s.l[i], list(s.q[i]))        # exact up to first order, which is all that is used
    def root(s, v): assert v*v == s.c; return s.of(v, 1/(2*Q(v)), -1/(4*Q(v)**3))
def tt(o): return o if isinstance(o, T) else T(o)
def jet(c, var):
    q = [[Q(0)]*N for _ in I]
    for i in var:
        for k in var:
            if i <= k: q[i][k] = q[k][i] = r()
    return T(c, [r() if i in var else Q(0) for i in I], q)

# ---------- forms: {increasing index tuple: T or number} ----------
def wedge(u, v):
    z = {}
    for a, x in u.items():
        for b, y in v.items():
            if set(a) & set(b): continue
            m = a+b; s = (-1)**sum(m[i] > m[k] for i in range(len(m)) for k in range(i+1, len(m)))
            k = tuple(sorted(m)); z[k] = z.get(k, 0)+s*(x*y)
    return z
def ext(u):
    z = {}
    for a, x in u.items():
        for i in I:
            if i in a: continue
            k = tuple(sorted(a+(i,))); s = (-1)**k.index(i); z[k] = z.get(k, tt(0))+s*x.d(i)
    return z
scale = lambda u, c: {k: c*x for k, x in u.items()}
plus = lambda u, v: {k: tt(u.get(k, 0))+tt(v.get(k, 0)) for k in set(u) | set(v)}
top = lambda u: tt(u.get(tuple(I), 0))

def inverse(g):                                        # inverse matrix up to first order, from the value at the point
    n = len(g); M = [[Q(g[i][k].c) for k in range(n)]+[Q(int(i == k)) for k in range(n)] for i in range(n)]
    for i in range(n):
        p = next(m for m in range(i, n) if M[m][i] != 0); M[i], M[p] = M[p], M[i]
        M[i] = [x/M[i][i] for x in M[i]]
        for m in range(n):
            if m != i and M[m][i] != 0: M[m] = [x-M[m][i]*y for x, y in zip(M[m], M[i])]
    v = [row[n:] for row in M]
    return [[T(v[i][k], [-sum(v[i][a]*g[a][b].l[m]*v[b][k] for a in range(n) for b in range(n)) for m in I]) for k in range(n)] for i in range(n)]
def christoffel(g, gi):
    low = [[[Q(1, 2)*(g[d][a].d(b)+g[d][b].d(a)-g[a][b].d(d)) for b in I] for a in I] for d in I]
    return [[[sum((gi[c][d]*low[d][a][b] for d in I), tt(0)) for b in I] for a in I] for c in I]
def ricci(G):
    return [[sum(G[c][a][b].l[c]-G[c][a][c].l[b]+sum(G[c][c][d].c*G[d][a][b].c-G[c][b][d].c*G[d][a][c].c for d in I) for c in I) for b in I] for a in I]
def hess(f, G): return [[f.q[a][b]-sum(G[c][a][b].c*f.l[c] for c in I) for b in I] for a in I]
def divw(w, rg, gi, f):                                # div(w grad f) at the point
    s = rg.inv(); return sum((s*(rg*w*sum((gi[m][n]*f.d(n) for n in I), tt(0))).d(m)).c for m in I)

# ---------- 1. coefficients ----------
def coeff(q, k):                                       # of |E_{q,k}|^2 in L(4A - phi) - Ric_w(E,E)
    LA, Lphi, Ein = Q(1, 4), Q(5-q, 4), Q(k, 2)-Q(1, 4)
    return 4*LA-Lphi-Ein
def coeff_t(p, c): return 4*Q(-1, 4)+Q(p-3, 4)-(Q(c)/2-Q(1, 4))
def coeff_h(k): return Q(1, 2)-Q(k, 2)
want = {(0, 0): 0, (2, 0): Q(1, 2), (2, 1): 0, (4, 0): 1, (4, 1): Q(1, 2), (6, 1): 1}
good = all(coeff(*z) == v for z, v in want.items()) and coeff_h(0) == Q(1, 2) and coeff_h(1) == 0 and coeff_t(4, 1) == -1
for _ in range(40):
    x = r(); good &= all(coeff_t(p, x*x) == Q(p-6, 4)-x*x/2 for p in (4, 6, 8)) and -(coeff_t(4, x*x)+x) == (1-x)**2/2
test('1 coefficients of L log a and of the sources', good, [coeff_t(6, 1) >= 0, coeff_t(5, 1) == -1])

# ---------- 2. Bochner's formula and d J ----------
def geometry():
    """g = f^2 (dy + B)^2 + h with everything independent of y = x_0; K = d/dy; A, phi independent of y; F4 depends on y"""
    X = range(1, N); f = jet(R.choice([Q(1), Q(3, 2), Q(2), Q(2, 3)]), X); B = [tt(1)]+[jet(r(), X) for _ in X]
    h = [[None]*N for _ in I]
    for i in X:
        for k in X:
            if i <= k: h[i][k] = h[k][i] = jet(int(i == k), X)
    g = [[f*f*B[i]*B[k]+(h[i][k] if i and k else 0) for k in I] for i in I]
    hh = [[h[i][k] for k in X] for i in X]
    # determinant of h up to second order: h = 1 + e, det = 1 + tr e + (tr e)^2/2 - tr e^2/2
    e = [[hh[i][k]-int(i == k) for k in range(5)] for i in range(5)]; tr = sum((e[i][i] for i in range(5)), tt(0))
    det = 1+tr+Q(1, 2)*(tr*tr)-Q(1, 2)*sum((e[i][k]*e[k][i] for i in range(5) for k in range(5)), tt(0))
    return f, B, g, f*det.root(1)
def once(eps):
    f, B, g, rg = geometry(); gi = inverse(g); G = christoffel(g, gi); ric = ricci(G); X = range(1, N)
    A, ph = jet(0, X), jet(0, X); w = (4*A-2*ph).exp(); a = (4*A-ph).exp()*f; lw = 4*A-2*ph
    la = 4*A-ph+f.of(0, 1/f.c, -1/f.c**2)              # log a up to a constant
    Kb = {(i,): f*f*B[i] for i in I}; eta = {(i,): B[i] for i in I}; C = scale(ext(eta), f)
    hs = hess(lw, G); rww = (ric[0][0]-hs[0][0])/f.c**2  # Ric_w(E,E), E = K/|K|
    ginv = [[gi[i][k].c for k in I] for i in I]; c2 = [[Q(0)]*N for _ in I]
    for (i, k), x in C.items(): c2[i][k] = x.c; c2[k][i] = -x.c
    C2 = Q(1, 2)*sum(c2[i][k]*c2[m][n]*ginv[i][m]*ginv[k][n] for i in I for k in I if c2[i][k] for m in I for n in I if c2[m][n])
    lap = lambda u: divw(w, rg, gi, u)/w.c
    lf = f.of(0, 1/f.c, -1/f.c**2)
    boch = lap(lf) == C2/2-rww; boch_c = lap(lf) == C2-rww
    F4 = {k: jet(r(), I) for k in combinations(I, 4)}; H = {k: T(r()) for k in combinations(I, 3)}; F2 = {k: T(r()) for k in combinations(I, 2)}
    s = rg.c; Eb = scale(Kb, f.inv())
    dF = plus(ext(F4), scale(wedge(H, F2), -1)); t = eps*top(wedge(Kb, dF)).c/s/f.c      # t defined by the Bianchi identity, e^phi = 1 here
    dla = {(i,): la.d(i) for i in I}
    s1, s2, s3 = (top(z).c/s for z in (wedge(wedge(Eb, H), F2), wedge(C, F4), wedge(wedge(dla, Eb), F4)))
    da2 = sum(ginv[i][k]*la.l[i]*la.l[k] for i in I for k in I)
    curl = top(ext(scale(wedge(Kb, F4), (8*A-2*ph).exp()))).c/s
    dJ = divw(w, rg, gi, a)-eps*curl
    rhs = lambda e1, c: a.c*(lap(4*A-ph)-rww+C2/2+da2+t+eps*(e1*s1-s2-c*s3))
    b = (4*A-ph).exp(); wrong = divw(w, rg, gi, b)-eps*curl == b.c*(lap(4*A-ph)+da2+t+eps*(s1-s2-2*s3))   # |K| left out of the function a
    return boch, dJ == rhs(1, 2), [boch_c, dJ == rhs(-1, 2), dJ == rhs(1, 1), wrong]
out = [once(e) for e in (1, -1, 1)]
test('2 Bochner formula with weight, d J', all(o[0] and o[1] for o in out), [c for o in out for c in o[2]])

# ---------- 3. squares ----------
def norm2(u): return sum(x*x for x in u.values())
def rf(n): return {k: r() for k in combinations(range(1, 6), n)}   # forms transverse to E = e_0
def tp(u): return sum(u.values())
def star5(u): return {tuple(sorted(set(range(1, 6))-set(k))): x*list(wedge({k: Q(1)}, {tuple(sorted(set(range(1, 6))-set(k))): Q(1)}).values())[0] for k, x in u.items()}
good = True; ctl = []
for (m, n) in ((3, 2), (2, 3), (1, 4)):                # (H_0, E_{2,0}), (C, E_{4,1}), (d log a, E_{4,0})
    for eps in (1, -1):
        for _ in range(10):
            u, v = rf(m), rf(n); s = tp(wedge(u, v)); z = {k: u.get(k, 0)+eps*star5(v).get(k, 0)*(-1)**(m*n) for k in u}
            good &= norm2(u)+norm2(v)+2*eps*s == norm2(z) and s*s <= norm2(u)*norm2(v)
        u = {k: -eps*x*(-1)**(m*n) for k, x in star5(v).items()}; good &= norm2(u)+norm2(v)+2*eps*tp(wedge(u, v)) == 0
        ctl.append(norm2(u)+norm2(v)+Q(21, 10)*eps*tp(wedge(u, v)) >= 0)
test('3 the three brackets are sums of squares', good, ctl)

# ---------- 4. the flat O4/D4 solution: all fields are functions of one function h(x_1..x_5), h = 1 at the point, with source density t = Laplacian of h ----------
def flat(eps, power=Q(1, 4)):
    X = range(1, N); h = jet(1, X); t = sum(h.q[i][i] for i in X)
    pw = lambda s: h.of(1, s, s*(s-1)); g = [[(pw(Q(-1, 2)) if i == 0 else pw(Q(1, 2))) if i == k else tt(0) for k in I] for i in I]
    gi = inverse(g); G = christoffel(g, gi); ric = ricci(G); rg = pw(Q(1)); lh = h.of(0, 1, -1); A = Q(-1, 4)*lh; ph = -power*lh
    w = (4*A-2*ph).exp(); F4 = {}
    for i in X:
        k = tuple(m for m in X if m != i); F4[k] = eps*(-1)**(i-1)*h.d(i)
    E4 = sum(x.c**2 for x in F4.values()); hA, hw = hess(A, G), hess(4*A-2*ph, G); lap = lambda u: divw(w, rg, gi, u)
    bad = [4*lap(A)-E4+t, 4*lap(ph)-E4+t]+[x.c-(eps*t if k == tuple(X) else 0) for k, x in ext(F4).items()]     # (4d), dilaton, Bianchi
    for m in I:
        for n in I:
            ii = sum(F4.get(tuple(sorted(k+(m,))), tt(0)).c*(-1)**sorted(k+(m,)).index(m)*F4.get(tuple(sorted(k+(n,))), tt(0)).c*(-1)**sorted(k+(n,)).index(n)
                     for k in combinations(I, 3) if m not in k and n not in k)
            bad.append(ric[m][n]-hw[m][n]-4*A.l[m]*A.l[n]-Q(1, 2)*ii-(t/2 if m == n == 0 else 0)+((E4+t)/4 if m == n else 0))   # internal Einstein
    a = (4*A-ph).exp()*pw(Q(-1, 4)); K = {(0,): pw(Q(-1, 2))}
    da = [w.c*a.l[i] for i in I]; st = {tuple(m for m in I if m != i): (-1)**i*da[i] for i in I}       # * d a at the point, g = 1 there
    kf = scale(wedge(K, F4), (8*A-2*ph).exp()); J = {k: st.get(k, 0)-eps*tt(kf.get(k, 0)).c for k in set(st) | set(kf)}
    return all(x == 0 for x in bad), all(x == 0 for x in J.values())
fl = [flat(e) for e in (1, -1)]
test('4 the flat O4/D4 solution, with smooth source density, obeys all equations and has J = 0', all(a and b for a, b in fl), [flat(1, Q(1, 2))[0]])

# ---------- 5. the inequality for smeared sources ----------
# with 6-branes only, unknowns L = Lam<e^-2A>, h = <H^2>, e0, e2, e4, e6 = <E_q^2>, n = N: solve the two integrated equations for n and e0
def solve(L, h, e2, e4, e6):
    # 0 = 4 L - n + e0 + e2 + e4 + e6 ,  0 = -2 h + 5 e0 + 3 e2 + e4 - e6 - 3 n
    e0 = Q(1, 2)*(12*L+2*h+2*e4+4*e6); n = 4*L+e0+e2+e4+e6
    assert -2*h+5*e0+3*e2+e4-e6-3*n == 0
    return n, e0
def gap(C):                                            # coefficients of C n^2 - L e0 as a quadratic form in (L, h, e2, e4, e6)
    u = [[int(i == k) for k in range(5)] for i in range(5)]; f = lambda v: C*solve(*v)[0]**2-v[0]*solve(*v)[1]
    s = lambda i, k: [x+y for x, y in zip(u[i], u[k])]
    return [f(u[i]) for i in range(5)]+[f(s(i, k))-f(u[i])-f(u[k]) for i in range(5) for k in range(i)]
good = min(gap(Q(3, 50))) == 0 and solve(1, 1, 1, 1, 1) == (17, 10) and solve(1, 0, 0, 0, 0) == (10, 6)
test('5 the constant 3/50 (all coefficients >= 0, equality for H = F2 = F4 = F6 = 0)', good, [min(gap(Q(3, 51))) >= 0])
print('RESULT', 'ALL CHECKS PASSED' if not fails else 'CHECKS FAILED: '+'; '.join(fails)); sys.exit(1 if fails else 0)
