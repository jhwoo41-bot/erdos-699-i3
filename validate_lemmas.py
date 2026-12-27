# Independent brute-force validation of the structural lemmas for i=3 (Erdos #699).
# For every n<=N and 3<j<=n/2 we test the WEAK "local" condition W(n,j):
#   for every prime power q=p^e || (n-l), l in {0,1,2}, with p>=5, or p=3 and e>=2:
#       j mod q in {0,...,l}
# (W is implied by being a counterexample).  We also test the exact counterexample
# condition X(n,j): every prime p>=3 dividing C(n,3) fails to divide C(n,j).
# Claims checked:
#  (C1) X(n,j) => W(n,j)
#  (C2) W(n,j) and j=n/2  =>  n<8
#  (C3) W(n,j) and j<n/2  =>  4|n  and 108*(R0^3 R1 R2)^2 <= n^6  and R0^3R1R2 | j(n-j)(n-2j)
#  (C4) no X(n,j) at all for 8<=n<=N (the statement for i=3)
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
def fac(x):
    f={};d=2
    while d*d<=x:
        while x%d==0: f[d]=f.get(d,0)+1; x//=d
        d+=1
    if x>1: f[x]=f.get(x,0)+1
    return f
def v(p,x):
    c=0
    while x%p==0: x//=p;c+=1
    return c
def divides_binom(p,n,k):  # Lucas/Kummer
    while k:
        if k%p>n%p: return True
        k//=p;n//=p
    return False
from math import comb
cntW=0;cntX=0
for n in range(8,N+1):
    T=[p for p in fac(n*(n-1)*(n-2)) if p>=3 and comb(n,3)%p==0]
    mods=[];R=[1,1,1]
    for l in range(3):
        for p,e in fac(n-l).items():
            if p>=5 or (p==3 and e>=2):
                mods.append((p**e,l)); R[l]*=p**e
    # sanity: T equals set of primes of R0R1R2
    assert set(T)==set(fac(R[0]*R[1]*R[2]).keys()) if R[0]*R[1]*R[2]>1 else T==[] , n
    for j in range(4,n//2+1):
        W=all(j%q<=l for q,l in mods)
        X=all(not divides_binom(p,n,j) for p in T)
        if X: assert W,(n,j); cntX+=1
        if W:
            cntW+=1
            if 2*j==n: assert n<8,(n,j)
            else:
                assert n%4==0,(n,j)
                P=R[0]**3*R[1]*R[2]
                assert (j*(n-j)*(n-2*j))%P==0,(n,j)
                assert 108*P*P<=n**6,(n,j)
print("N=",N,"W-pairs:",cntW,"exact counterexamples:",cntX)
# Non-vacuous variant: drop the l=2 (resp. l=1) conditions; the corresponding partial
# divisibility R0^3*R1 | j(n-j)(n-2j)  (resp. R0^3*R2 | ...) must still hold.
cnt1=cnt2=0
for n in range(8,N+1):
    mods=[];R=[1,1,1]
    for l in range(3):
        for p,e in fac(n-l).items():
            if p>=5 or (p==3 and e>=2): mods.append((p**e,l)); R[l]*=p**e
    for j in range(4,n//2+1):
        F=j*(n-j)*(n-2*j)
        if all(j%q<=l for q,l in mods if l!=2):
            cnt1+=1; assert F%(R[0]**3*R[1])==0,(n,j)
        if all(j%q<=l for q,l in mods if l!=1):
            cnt2+=1; assert F%(R[0]**3*R[2])==0,(n,j)
print("partial-condition pairs checked:",cnt1,cnt2)
