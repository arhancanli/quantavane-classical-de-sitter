"""Properties of the formal d = 5 zero: source currents, integrability of the D6 planes, second variation, size.  Floating point."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from math import pi, sqrt
from equations_a import Alg, form, add
mx = lambda F: max([abs(v) for v in F.values()] or [0.])
def tens(comps, q, n=5):
    from itertools import permutations
    from equations_b import sgn
    T = np.zeros((n,)*q)
    for k, v in comps.items():
        for p in permutations(range(q)): T[tuple(k[i]-1 for i in p)] = sgn(p)*v
    return T
def report(v):
    f = {}
    for a in (1, 2):
        for i in (1, 2): f[(3+a, 1, 1+i)] = v['B%d%d' % (a, i)]; f[(1+i, 1, 3+a)] = v['C%d%d' % (i, a)]
    A = Alg(5, f); s = sqrt(.5)
    va = form({(1, 4, 5): s, (3, 4, 5): s}); vb = form({(1, 4, 5): s, (3, 4, 5): -s})
    print('|d vol_perp|: O6 %.2g, D6 sets %.2f and %.2f, their sum %.2g' % (mx(A.d({(1, 2, 3): 1.})), mx(A.d(va)), mx(A.d(vb)), mx(A.d(add(va, vb)))))
    C = np.zeros((5, 5, 5))
    for (a, b, c), x in f.items(): C[a-1, b-1, c-1] += x; C[a-1, c-1, b-1] -= x
    I = np.eye(5); X1, X2, n = I[1], I[2], I[0]; planes = [np.array([X1, s*(n-X2)]), np.array([X1, s*(n+X2)])]
    for P in planes:
        w = np.einsum('abc,b,c->a', C, P[0], P[1]); w = w-P.T@(P@w); print('commutator of the two wrapped directions, part outside the D6 plane: %.2f' % np.linalg.norm(w))
    H = tens({(1, 2, 3): v['h'], (1, 4, 5): v['k']}, 3); F2 = tens({(1+i, 3+a): v['f%d%d' % (i, a)] for i in (1, 2) for a in (1, 2)}, 2); F4 = tens({(2, 3, 4, 5): v['g']}, 4)
    src = [(np.array([I[3], I[4]]), v['t']), (planes[0], -12.), (planes[1], -12.)]
    def V(y):                                   # Einstein-frame potential, metric g = 1 + even symmetric matrix, dilaton y[-1]
        g = np.eye(5); m = 0
        for i in range(5):
            for j in range(i, 5):
                if (i < 3) == (j < 3): g[i, j] += y[m]; g[j, i] = g[i, j]; m += 1
        gi = np.linalg.inv(g); vol = sqrt(np.linalg.det(g)); ph = y[-1]
        R = -.25*np.einsum('abc,xyz,ax,by,cz', C, C, g, gi, gi)-.5*np.einsum('acb,bda,cd', C, C, gi)
        H2 = np.einsum('abc,xyz,ax,by,cz', H, H, gi, gi, gi)/6; f2 = np.einsum('ab,xy,ax,by', F2, F2, gi, gi)/2
        K = np.einsum('abcd,ax,by->xycd', F4, gi, gi); f4 = np.einsum('xycd,xyzw,cz,dw', K, F4, gi, gi)/24
        pot = vol*(np.exp(-2*ph)*(-R+.5*H2)+.5*(v['F0']**2+f2+f4))-np.exp(-ph)*sum(t*sqrt(np.linalg.det(P@g@P.T)) for P, t in src)
        return (np.exp(2*ph)/vol)**(5/3.)*pot
    m = 10; E = np.eye(m); h = 1e-3
    gr = max(abs(V(1e-4*a)-V(-1e-4*a))/2e-4 for a in E)
    Hs = np.array([[(V(h*(a+b))-V(h*(a-b))-V(h*(b-a))+V(-h*(a+b)))/(4*h*h) for a in E] for b in E]); ev = np.linalg.eigvalsh(Hs)
    print('potential/3 = %.6f, largest first derivative %.1e, second variation (9 even metric moduli + dilaton): %d negative directions, lowest eigenvalue %.2f' % (V(np.zeros(m))/3, gr, sum(ev < -1e-2), ev[0]))
    M = np.array([[sum(v['C%d%d' % (i, a)]*v['B%d%d' % (a, j)] for a in (1, 2)) for j in (1, 2)] for i in (1, 2)]); w1 = min(np.sqrt(-np.linalg.eigvals(M).astype(complex)).real)
    T = 2*pi/w1; ar = v['F0']*(2*pi)**2*16/(v['t']*T)      # t*T*area = g_s 2 pi sqrt(alpha') N, F0 = g_s n0/(2 pi sqrt(alpha')), N <= 2*8
    print('area of the X torus <= %.1f alpha\'/n0, radius of a square torus <= %.2f string lengths' % (ar, sqrt(ar)/(2*pi)))
    print('RESULT properties computed')
