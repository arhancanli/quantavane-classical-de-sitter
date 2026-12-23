# Set B, p = 5, Section 13.5, with letters: the Jacobi identities for the general equivariant brackets, the reduced algebra, the most general
# invariant fluxes, all flux equations, and the relations (71)
# names: pm,pl = h_1,h_2; km,kl = k_1,k_2; 0,1 = e_1,e_2 after the reduction
import sys
from cart import *
# 0,1 = x,v ; 2,3=Z ; 4,5=Y ; 6=J. general K'-equivariant brackets, complex numbers written as pairs
a1,a2,b1,b2,c1,c2,d1,d2,q1,q2,k1,k2,k3=V("a1 a2 b1 b2 c1 c2 d1 d2 q1 q2 k1 k2 k3")
def cm(i,js,u,v): # [i, js.w]=(u+iv)w  on basis
    return lambda br,out:(br.__setitem__((i,js[0]),{out[0]:u,out[1]:v}),br.__setitem__((i,js[1]),{out[0]:-v,out[1]:u}))
br={}
cm(0,(2,3),a1,a2)(br,(4,5)); cm(1,(2,3),b1,b2)(br,(4,5))
cm(0,(4,5),-c1,-c2)(br,(2,3)); cm(1,(4,5),-d1,-d2)(br,(2,3))
br[0,1]={6:k1}; br[2,3]={6:k2}; br[4,5]={6:k3}
# [Y(w),Z(z)]=Re(conj(w) q z) v
br[4,2]={1:q1}; br[4,3]={1:-q2}; br[5,2]={1:q2}; br[5,3]={1:q1}
br[6,2]={3:1}; br[6,3]={2:-1}; br[6,4]={5:1}; br[6,5]={4:-1}
g=G(6,7,br); J=sorted({repr(v) if repr(v)[0]!="-" else repr(-v) for k,v in g.jac()}); print("Jacobi:",*J,sep="\n  ")
# reduced algebra, 0=em 1=el
la,ga,q,s,c,pm,pl,km,kl,a,b,A,B,fm,fl,ph,t,L=V("la ga q s c pm pl km kl a b A B fm fl ph t L")
def red(p):  # c*c -> 1-s*s
    p=cv(p)
    while True:
        r={}; ch=False
        for k,v in p.d.items():
            if k.count("c")>=2:
                m=list(k); m.remove("c"); m.remove("c"); ch=True
                for kk,vv in ((tuple(m),v),(tuple(sorted(m+["s","s"])),-v)): r[kk]=r.get(kk,0)+vv
            else: r[k]=r.get(k,0)+v
        p=P({k:v for k,v in r.items() if v})
        if not ch: return p
br={(0,2):{4:la},(0,3):{5:la},(4,0):{2:ga},(5,0):{3:ga},(4,2):{0:q*s,1:q*c},(5,3):{0:q*s,1:q*c},(2,3):{6:-la*q*s},(4,5):{6:-ga*q*s},(6,2):{3:1},(6,3):{2:-1},(6,4):{5:1},(6,5):{4:-1}}
g=G(6,7,br); ok=[g.jac()==[],g.unim()]; print("reduced algebra, Jacobi and unimodular:",ok)
wm=F((1,(2,5)),(-1,(3,4))); wp=F((1,(2,4)),(1,(3,5)))
H=F((pm,(0,2,3)),(pl,(1,2,3)),(km,(0,4,5)),(kl,(1,4,5)))
F1=F((ph*c,(0,)),(-ph*s,(1,)))
F3=ad(w(F((a,(0,)),(b,(1,))),wm),w(F((A,(0,)),(B,(1,))),wp))
F5=F((fm,(0,2,3,4,5)),(fl,(1,2,3,4,5)))
print("dH",g.d(H)," dF1",{k:red(v) for k,v in g.d(F1).items() if red(v)})
bi=ad(g.d(F3),w(H,F1),-1); pv,kv=s*pm+c*pl,s*km+c*kl
ok.append(same(list(g.d(H).values()),[kl*la-pl*ga]*2)); ok.append(same([red(v) for v in g.d(F1).values()],[]))
ok.append(same(list(bi.values()),[2*la*b-ph*pv,2*ga*b+ph*kv,2*q*(A*s+B*c)])); print("source components",bi)
bas2=[F((1,(2,3))),F((1,(4,5))),F((1,(0,1))),wm,wp]
e3=[ip(g.d(x),F3)-ip(w(H,x),F5) for x in bas2]; pf,kf=pm*fm+pl*fl,km*fm+kl*fl
ok.append(same(e3,[2*ga*a-kf,2*la*a+pf,2*q*(s*B-c*A)])); print("F_3 equation:",e3)
bas4=[F((1,(2,3,4,5)))]+[w(F((1,(0,1))),x) for x in (F((1,(2,3))),F((1,(4,5))),wm,wp)]
e5=[ip(g.d(x),F5) for x in bas4]; ok.append(same(e5,[2*q*(s*fl-c*fm)])); print("F_5 equation:",e5)
z={"A","B"}; F3=ad(w(F((a,(0,)),(b,(1,))),wm),{})
E=eins(g,g.ric(),H,[F1,F3,F5],(4,5),t,L); qq=lambda X:ip(X,X)
eq=[red(v) for v in E.values() if red(v)]+[red(4*L-t+qq(F1)+qq(F3)+qq(F5)),red(2*t+2*qq(H)-4*qq(F1)-2*qq(F3))]
kk=km*km+kl*kl; pp=pm*pm+pl*pl; ff=fm*fm+fl*fl; sg=q*s
T=[q*q+2*sg*(la+ga)-2*L,(la-ga)*(la-ga)-q*q-4*L-a*a-b*b-ff,2*(la-ga)*(ga+sg)-kk+q*q,ph*ph-4*L-pp-kk-ff,t-4*L-ph*ph-2*a*a-2*b*b-ff,
 2*q*q*c*c+6*L+pm*pm+km*km+2*a*a+2*fm*fm+fl*fl-ph*ph*s*s]
sp=[span(eq,red(x)) for x in T]; ct=span(eq,red(T[0]-L)); ok+=sp
print("the relations (71) follow:",sp,"control, a wrong one:",ct); good=all(ok) and not ct
print("RESULT ALL CHECKS PASSED" if good else "RESULT CHECKS FAILED")
sys.exit(0 if good else 1)
