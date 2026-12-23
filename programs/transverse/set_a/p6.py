"""Set A, p = 6, Section 13.6, case d = 2. Part 1: the sum of the Ricci tensor over the span of V and E, equation (75), for metrics ds^2+g(s)
on the five-dimensional group: Gauss-Codazzi against the formula. Part 2: the same sum from the Einstein equation, equation (76), the bound for W
and the bounds for the Ricci tensor, at random points. Exact fractions."""
import random,sys
from fractions import Fraction as Q
rnd=random.Random(6); r=lambda:Q(rnd.randint(-5,5),rnd.choice([1,2,3]))
def inv(A):
    n=len(A); M=[list(A[i])+[Q(int(i==j)) for j in range(n)] for i in range(n)]
    for i in range(n):
        p=next(k for k in range(i,n) if M[k][i]!=0); M[i],M[p]=M[p],M[i]; f=M[i][i]; M[i]=[x/f for x in M[i]]
        for k in range(n):
            if k!=i and M[k][i]!=0: f=M[k][i]; M[k]=[a-f*b for a,b in zip(M[k],M[i])]
    return [m[n:] for m in M]
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
e3,V0,V1,E0,E1=range(5); n=5
def run(control=False):
    c0,c1=r(),r(); C=[[[Q(0)]*n for _ in range(n)] for _ in range(n)]   # C[a][b][c]
    def br(a,b,c,v): C[a][b][c]+=v; C[b][a][c]-=v
    br(e3,V0,E0,Q(1)); br(e3,V1,E1,Q(1)); br(e3,E1,V0,c0); br(e3,E1,V1,c1)
    if control: br(e3,V0,V0,Q(1))
    def posdef(k):
        B=[[r() for _ in range(k)] for _ in range(k)]; S=mm(B,[list(x) for x in zip(*B)])
        for i in range(k): S[i][i]+=1
        return S
    def sym(k):
        B=[[r() for _ in range(k)] for _ in range(k)]; return [[B[i][j]+B[j][i] for j in range(k)] for i in range(k)]
    def blk(A,B): return [[(A[i][j] if i<3 and j<3 else B[i-3][j-3] if i>2 and j>2 else Q(0)) for j in range(n)] for i in range(n)]
    g,g1,g2=blk(posdef(3),posdef(2)),blk(sym(3),sym(2)),blk(sym(3),sym(2)); gi=inv(g)
    # Ricci of the left-invariant metric g (not orthonormal basis): Koszul, Lam[x][y][z]=<D_x e_y,e_z>
    low=[[[sum(C[a][b][d]*g[d][c] for d in range(n)) for c in range(n)] for b in range(n)] for a in range(n)]
    L=[[[Q(1,2)*(low[x][y][z]-low[y][z][x]+low[z][x][y]) for z in range(n)] for y in range(n)] for x in range(n)]
    U=[mm(L[x],gi) for x in range(n)]    # D_x e_y = U[x][y][z] e_z
    def ric(x,y):
        t=Q(0)
        for a in range(n):
            t+=sum(U[x][y][m]*U[a][m][a]-U[a][y][m]*U[x][m][a] for m in range(n))-sum(C[a][x][m]*U[m][y][a] for m in range(n))
        return t
    K=[[x/2 for x in w] for w in g1]; K2=mm(mm(K,gi),K); th=sum(gi[i][j]*K[j][i] for i in range(n) for j in range(n))
    R=lambda x,y: ric(x,y)-g2[x][y]/2+2*K2[x][y]-th*K[x][y]
    # frame at s must have V0 orthogonal to E0 (block form)
    lhs=R(V0,V0)/g[V0][V0]+R(E0,E0)/g[E0][E0]
    l1=Q(1,2)*(g1[V0][V0]/g[V0][V0]+g1[E0][E0]/g[E0][E0]); l2=Q(1,2)*(g2[V0][V0]/g[V0][V0]-(g1[V0][V0]/g[V0][V0])**2+g2[E0][E0]/g[E0][E0]-(g1[E0][E0]/g[E0][E0])**2)
    # complement of j=<V0,E0> in g': X_a = e_a - proj; derivative of the projection coefficients
    comp=[e3,V1,E1]; P={a:{j:g[a][j]/g[j][j] for j in (V0,E0)} for a in comp}; dP={a:{j:(g1[a][j]*g[j][j]-g[a][j]*g1[j][j])/g[j][j]**2 for j in (V0,E0)} for a in comp}
    vec={a:[Q(int(i==a))-(P[a][i] if i in (V0,E0) else 0) for i in range(n)] for a in comp}
    def brk(u,w): return [sum(u[a]*w[b]*C[a][b][c] for a in range(n) for b in range(n)) for c in range(n)]
    def pj(u): return {j:sum(u[i]*g[i][j] for i in range(n))/g[j][j] for j in (V0,E0)}
    Gc=[[sum(vec[a][i]*g[i][j]*vec[b][j] for i in range(n) for j in range(n)) for b in comp] for a in comp]; Gi=inv(Gc)
    F={(a,b):pj(brk(vec[comp[a]],vec[comp[b]])) for a in range(3) for b in range(3)}
    s=Q(0)
    for j in (V0,E0):
        s+=g[j][j]*Q(1,2)*sum(Gi[a][c]*Gi[b][d]*F[a,b][j]*F[c,d][j] for a in range(3) for b in range(3) for c in range(3) for d in range(3))
        s+=g[j][j]*sum(Gi[a][b]*dP[comp[a]][j]*dP[comp[b]][j] for a in range(3) for b in range(3))
    return lhs, -(l2+th*l1)+s/2
res=[run() for _ in range(25)]; ctl=[run(True) for _ in range(6)]
one=all(a==b for a,b in res) and any(a!=0 for a,b in res); c1=all(a==b for a,b in ctl)
print("identity (75): 25 metrics, all equal:",one); print("control, an algebra in which the span of V and E is not acted on with determinant one is accepted:",c1)

# ---- part 2: pointwise algebra with random forms of the right parity. Frame: 0=V,1,2 transverse; 3=E,4,5 parallel
from itertools import combinations
from homog import con,ip,wedge
rnd=random.Random(7); r=lambda:Q(rnd.randint(-5,5),rnd.choice([1,2])); ok=True; bad=True; h=Q(1,2)
def rf(q,par): return {k:r() for k in combinations(range(6),q) if sum(i<3 for i in k)%2==par}
def part(F,n): return {k:v for k,v in F.items() if (0 in k)+(3 in k)==n}
n2=lambda F: ip(F,F)
for _ in range(60):
    H,F2,F4,F6,La=rf(3,1),rf(2,1),rf(4,0),rf(6,1),r()
    t=10*La+n2(H)+n2(F2)+2*n2(F4)+3*n2(F6); F0s=6*La+n2(H)+n2(F4)+2*n2(F6)
    s2=F0s+n2(F2)+n2(F4)+n2(F6); ok&=(4*La==t-s2) and (3*t+2*n2(H)-5*F0s-3*n2(F2)-n2(F4)+n2(F6)==0)
    rhs=lambda x:h*sum(n2(con(x,F)) for F in (H,F2,F4,F6))+h*t*(x>2)-Q(1,4)*(t+s2)
    rho2=n2(part(F2,2)); eta2=n2(part(H,2))
    claim=-3*La+h*(rho2+eta2)-h*n2(part(H,0))-h*n2(part(F2,0))-h*n2(part(F4,1))-n2(part(F4,0))-h*n2(F6)
    ok&=(rhs(0)+rhs(3)==claim); bad&=(rhs(0)+rhs(3)==claim+La)
    W=n2(part(H,1))+n2(part(F4,2))+n2(F6); ok&=(F0s-6*La-W>=eta2)
    # <V^E^F2,F4> uses only F2 without V,E and F4 with both; <V^E^F4,F6> only F4 without V,E
    VE={(0,3):Q(1)}; ok&=ip(wedge(VE,F2),F4)==ip(wedge(VE,part(F2,0)),part(F4,2)) and ip(wedge(VE,F4),F6)==ip(wedge(VE,part(F4,0)),F6)
    # Einstein bounds used: X transverse <= -4 Lam, Y parallel >= Lam
    ok&=all(rhs(x)<=-4*La for x in range(3)) and all(rhs(y)>=La for y in (3,4,5))
print("identity (76) and the bounds for W and Ric: 60 random points, all true:",ok); print("control, (76) with -2 Lambda in place of -3 Lambda is accepted:",bad)
good=one and not c1 and ok and not bad
print("RESULT ALL CHECKS PASSED" if good else "RESULT CHECKS FAILED")
sys.exit(0 if good else 1)

