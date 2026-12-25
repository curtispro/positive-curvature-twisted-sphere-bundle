"""Rational verification of the end data in Section 8 of Twisted-construction.tex."""
from fractions import Fraction as F
from math import comb

indices=[(3,-3),(3,3),(5,-5),(5,-3),(5,3),(5,5),
         (7,-5),(7,-3),(7,3),(7,5)]
c3=[F(39,560)]*2+[F(j,19040) for j in [-123,-923,923,123]]+[F(j,13888) for j in [129,165,165,129]]
c1=[F(0),F(0),F(111,7616),F(0),F(299,7616),F(0),F(387,34720),F(0),F(99,6944),F(0)]

def coefficient(n,r,h):
    a=(n+r)//2
    return sum(comb(a,p)*comb(n-a,h-p)*(-1)**(h-p) for p in range(h+1))

def column(n,r,ell):
    p=[F(coefficient(n,r,j),(n-2*j)**2) for j in range(n+1)]+[F(0)]
    z=[(n-2*j)**2*((-1)**((n-1)//2)*p[n-j]-(j+1)*p[j+1]-(n+1-j)*p[j-1]) for j in range(n+1)]
    meridian=[F(0)]*8
    for j,t in enumerate(z):
        meridian[(7-n)//2+j]=(-1)**j*coefficient(n,n-2*j,(n-ell)//2)*t/2**((n-1)//2)
    return meridian+[z[(n-ell)//2],(-1)**((n+ell)//2)*z[(n+ell)//2]]

def rank(A):
    B=[list(row) for row in A];h=0
    for i in range(len(B[0])):
        piv=next((j for j in range(h,len(B)) if B[j][i]),None)
        if piv is None: continue
        B[h],B[piv]=B[piv],B[h]
        for j in range(h+1,len(B)):
            s=B[j][i]/B[h][i]
            B[j]=[u-s*v for u,v in zip(B[j],B[h])]
        h+=1
    return h

for ell,coef,tar,dim in [(3,c3,[0,0,0,1,0,0,0,0,0,0],10),(1,c1,[0]*8+[1,1],8)]:
    A=[column(n,r,ell) for n,r in indices]
    assert rank(A)==dim
    cert=[sum(c*x for c,x in zip(coef,row)) for row in zip(*A)]
    assert cert==tar
    print('left weight',ell,'rank',dim,'normalized data',list(map(int,cert)))
