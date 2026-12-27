# Independent cross-check (Python + sympy) of the C# family computation, using a
# DIFFERENT enumeration: CRT over the prime powers of R2 (3 options each) instead of R1.
# Usage: python fam_crosscheck.py AMAX   -> per-a family counts and W-candidates
import sys
from sympy import factorint
from itertools import product
def sR(x):
    e=(x & -x).bit_length()-1; s=1<<e; y=x>>e
    if y%3==0 and (y//3)%3!=0: s*=3; y//=3
    return s,y
def lucas_le(j,n,p):
    while j:
        if j%p>n%p: return False
        j//=p;n//=p
    return True
A=int(sys.argv[1]); tot=0; W=0; cex=0
for a in range(2,A+1):
    fam=0; m=1
    while m*m<=25<<a:
        n=m<<a
        if n>=8:
            s0,R0=sR(n); s1,R1=sR(n-1); s2,R2=sR(n-2)
            if 108*(R1*R2)**2<=s0**6:
                fam+=1
                f1=factorint(R1); f2=factorint(R2); f0=factorint(R0)
                for p,e in list(f0.items())+list(f1.items())+list(f2.items()):
                    assert p>=5 or (p==3 and e>=2)
                U=s0//2
                mods2=[(p**e,[0,(s0*pow(2,-1,p**e))%(p**e),s0%(p**e)]) for p,e in f2.items()]
                mods1=[(p**e,[0,s0%(p**e)]) for p,e in f1.items()]
                M=1
                for q,_ in mods2: M*=q
                assert M==R2
                for choice in product(*[o for _,o in mods2]):
                    r=0;MM=1
                    for (q,_),c in zip(mods2,choice):
                        t=((c-r)*pow(MM,-1,q))%q; r+=MM*t; MM*=q
                    u=r if r>0 else M
                    while u<U:
                        if all(u%q in o for q,o in mods1):
                            j=u*R0
                            if j>=4:
                                W+=1
                                ok=all(lucas_le(j,n,p) for p in list(f0)+list(f1)+list(f2))
                                print("W-candidate",n,j,"cex" if ok else "")
                                cex+=ok
                        u+=M
        m+=2
    tot+=fam
    print(f"a={a} family={fam} cumulative={tot} W={W} cex={cex}",flush=True)
