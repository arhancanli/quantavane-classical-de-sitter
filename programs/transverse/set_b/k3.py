# Set B, the example K3 x T^2 of Section 13.1 at a point: 0..3 = K3 (Ricci-flat), 4 = y1, 5 = y2, w = a parallel self-dual Kaehler form with |w|^2 = 2.
# All fluxes are parallel, so only the algebraic equations are left; Lambda = 0
import sys
from cart import *
def test(m):
    om=F((1,(0,1)),(1,(2,3))); n=lambda A:ip(A,A); H=w(om,F((m,(4,)))); F2=om; src=w(H,F2); t=cv(2)
    one=[len(src)==1 and all(v==t or v==-t for v in src.values()), t-n(F2)==0, t+2*n(H)-3*n(F2)==0]
    ein=all((Q(-1,2)*t if a==b and a!=5 else cv(0))+Q(1,2)*(ip(io(a,H),io(b,H))+ip(io(a,F2),io(b,F2)))==0 for a in range(6) for b in range(a,6))
    return one+[ein]
r=test(1); c=test(2); print("source, (2), (3), (61):",r); print("control, H twice as large:",c); good=all(r) and not all(c)
print("RESULT ALL CHECKS PASSED" if good else "RESULT CHECKS FAILED")
sys.exit(0 if good else 1)
