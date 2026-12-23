"""Set A, the algebra after the equations, p = 4 and p = 5: the relations used at the end of Sections 13.4 and 13.5 of the paper are exact linear combinations
of the trace and Einstein equations, monomial by monomial. Then the last inequality of Section 13.5 at sample points (floating point, not a proof)."""
import random,sys,math
from fractions import Fraction as Q
def poly(s):  # "2*a*b - c*c + 4*L" -> dict
    o={}
    for tk in s.replace("- ","+ -").split("+"):
        tk=tk.strip()
        if not tk: continue
        c=Q(1); 
        if tk[0]=="-": c=-c; tk=tk[1:].strip()
        m=[]
        for f in tk.split("*"):
            f=f.strip()
            try: c*=Q(f)
            except ValueError: m.append(f)
        m=tuple(sorted(m)); o[m]=o.get(m,0)+c
    return {k:v for k,v in o.items() if v!=0}
def inspan(eqs,tgt):
    E=[poly(e) for e in eqs]; T=poly(tgt); ms=sorted(set(k for p in E+[T] for k in p))
    A=[[p.get(m,Q(0)) for p in E]+[T.get(m,Q(0))] for m in ms]; row=0; n=len(E)
    for c in range(n):
        p=next((i for i in range(row,len(A)) if A[i][c]!=0),None)
        if p is None: continue
        A[row],A[p]=A[p],A[row]; f=A[row][c]; A[row]=[x/f for x in A[row]]
        for i in range(len(A)):
            if i!=row and A[i][c]!=0: f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[row])]
        row+=1
    return all(any(x!=0 for x in r[:-1]) or r[-1]==0 for r in A)
S4="1/4*t + 1/4*f*f + 1/4*x*x + 1/4*y*y + 1/4*O2*O2 + 1/4*O3*O3 + 1/4*O0*O0"
eq4=["4*L - t + f*f + x*x + y*y + O2*O2 + O3*O3 + O0*O0","t + 2*h1*h1 + 2*h3*h3 + 2*h0*h0 - 3*f*f - 3*x*x - 3*y*y - O2*O2 - O3*O3 - O0*O0",
 "1/2*a2*a2 + 1/2*a3*a3 - 1/2*u*u - 1/2*O2*O2 - 1/2*O3*O3 - 1/2*O0*O0 - 1/2*t + "+S4,
 "1/2*u*u - 1/2*a2*a2 - 1/2*h0*h0 - 1/2*x*x - 1/2*O2*O2 - 1/2*O0*O0 + "+S4,
 "- 1/2*a3*a3 - 1/2*h3*h3 - 1/2*h0*h0 - 1/2*y*y - 1/2*O3*O3 - 1/2*O0*O0 + "+S4,
 "- 1/2*a2*a3 - 1/2*x*y - 1/2*O2*O3"]
T4=["a2*a2 + x*x - O3*O3 - u*u - h3*h3 - 4*L - h1*h1","a3*a3 + y*y - O2*O2 - 4*L - h1*h1","a2*a3 + x*y + O2*O3","h0*h0 + O0*O0 - f*f - 4*L - h1*h1"]
r4=[inspan(eq4,t) for t in T4]; c4=inspan(eq4,"h0*h0 + O0*O0 - f*f - 3*L - h1*h1")
print("p = 4, equations (67) and (68) are linear combinations of the trace and Einstein equations:",r4,"control, a wrong one:",c4)
# p=5; g=lam, m=gam, sg=q*s, monomials of c,s kept by names cc=c*c etc. with ss+cc=1 inserted by hand: qs=q^2 s^2, qc=q^2 c^2, fs=ph^2 s^2, fc=ph^2 c^2
S5="1/4*t + 1/4*fs + 1/4*fc + 1/2*a*a + 1/2*b*b + 1/4*F*F + 1/4*G*G"   # F=f_m, G=f_l
eq5=["4*L - t + fs + fc + 2*a*a + 2*b*b + F*F + G*G","2*t + 2*pm*pm + 2*pl*pl + 2*km*km + 2*kl*kl - 4*fs - 4*fc - 4*a*a - 4*b*b",
 "qs - l*l + 2*l*g - g*g - 1/2*pm*pm - 1/2*km*km - a*a - 1/2*F*F - 1/2*fc + "+S5,
 "qc - 1/2*pl*pl - 1/2*kl*kl - b*b - 1/2*G*G - 1/2*fs + "+S5,
 "1/2*g*g - 1/2*l*l - 1/2*qs - 1/2*qc - 2*l*sg - 1/2*pm*pm - 1/2*pl*pl - 1/2*a*a - 1/2*b*b - 1/2*F*F - 1/2*G*G + "+S5,
 "1/2*l*l - 1/2*g*g - 1/2*qs - 1/2*qc - 2*g*sg - 1/2*km*km - 1/2*kl*kl - 1/2*a*a - 1/2*b*b - 1/2*F*F - 1/2*G*G - 1/2*t + "+S5]
T5=["qs + qc + 2*sg*l + 2*sg*g - 2*L","l*l - 2*l*g + g*g - qs - qc - 4*L - a*a - b*b - F*F - G*G","2*l*g + 2*l*sg - 2*g*g - 2*g*sg - km*km - kl*kl + qs + qc",
 "2*qc + 6*L + pm*pm + km*km + 2*a*a + 2*F*F + G*G - fs","fs + fc - 4*L - pm*pm - pl*pl - km*km - kl*kl - F*F - G*G","t - 4*L - fs - fc - 2*a*a - 2*b*b - F*F - G*G"]
r5=[inspan(eq5,t) for t in T5]; c5=inspan(eq5,"qs + qc + 2*sg*l + 2*sg*g - 3*L")
print("p = 5, the same for (71) and the trace equations:",r5,"control, a wrong one:",c5)
# last inequality, sampled (the proof is by hand)
rnd=random.Random(1); mn=9e9; n=0
for _ in range(60000):
    q=math.exp(rnd.uniform(-5,4)); b=math.exp(rnd.uniform(-5,4)); Y=2+math.exp(rnd.uniform(-6,6)); s2=1-rnd.random()/(4+q*q); c2=1-s2; s=math.sqrt(s2)
    e=6-(8+2*q*q)*c2; 
    if e/2>=Y: continue
    D=math.sqrt(q*q+4+b*b); d=(q*q+4)/(D+b); Z=Y+d*d-q*q
    k2=Y+(d/b)*(Y+4)-d*d+2*D*q*s; up=Z*Z*(2*Y-e)/(Y*Y+Z*Z)+e-4; n+=1; mn=min(mn,(k2-up)/(1+Y+q*q))
print("p = 5, the last inequality, sampled in floating point (the proof is by hand): %d points, smallest value of (lower bound - upper bound)/(1+Y+q^2) = %.4f"%(n,mn))
good=all(r4) and all(r5) and not c4 and not c5 and n>1000 and mn>0
print("RESULT ALL CHECKS PASSED" if good else "RESULT CHECKS FAILED")
sys.exit(0 if good else 1)

