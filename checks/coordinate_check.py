"""Independent local curvature check for Twisted-construction, Section 6.
Run with radial_cert.py in the same folder. All checks use fractions.
Coordinates (t,u,v,z) use q=exp(iu) exp(jv) exp(kz).
The coordinate jet at u=v=z=0 is polynomial in the perturbation parameter.
"""
from fractions import Fraction as F
from radial_cert import A, B, W, U, V, P, s, y

# Polynomials of degree <= 2 in the four spatial increments.
# The metric parameter (not the polynomial s used below) is held fixed when computing jets of the metric for the two metric tensors.
class Jet(dict):
    def __init__(self, a):
        super().__init__(a if isinstance(a,dict) else {():F(a)})
    def __add__(self, b):
        r=Jet(self)
        for k,n in Jet(b).items():
            r[k]=r.get(k,0)+n
        return r
    __radd__=__add__
    def __neg__(self): return Jet({k:-n for k,n in self.items()})
    def __sub__(self,b): return self+(-b)
    def __rsub__(self,b): return (-self)+b
    def __mul__(self,b):
        r=Jet({})
        for k,m in self.items():
            for l,n in Jet(b).items():
                if len(k)+len(l)<=2:
                    key=tuple(sorted(k+l))
                    r[key]=r.get(key,0)+m*n
        return r
    __rmul__=__mul__
    def c(self,*idx):
        return self.get(tuple(sorted(idx)),0)*(2 if len(idx)==2 and idx[0]==idx[1] else 1)
    def inv(self):
        a=self.c()
        d=(self-a)*(1/a)
        return (1-d+d*d)*(1/a)

def check(x):
    t,u,v,z=[Jet({(j,):F(1)}) for j in range(4)]
    def jet(poly):
        deriv=s*poly.D()
        return poly.at(x)+t*F(deriv.at(x),2)+t*t*F((s*deriv.D()).at(x),8)
    f2,h2=jet(U)*jet(P).inv(),jet(V)*jet(P).inv()
    # phase 0, Y1=cos z, Y2=-sin z
    w1=2*jet(W)*F(1,5)*(1-z*z*F(1,2))
    w2=2*jet(W.at(y))*F(1,5)*z
    dt,I,J,K=([1,0,0,0],[0,(1-2*v*v)*(1-2*z*z),2*z,0],
              [0,-2*z,1-2*z*z,0],[0,2*v,0,1])
    r=range(4)
    def g(i,j):
        return (Jet(dt[i]*dt[j])+f2*I[i]*I[j]+h2*J[i]*J[j]+K[i]*K[j])
    def h(i,j):
        return w1*(K[i]*I[j]+K[j]*I[i])+w2*(K[i]*J[j]+K[j]*J[i])
    gg=[[g(i,j) for j in r] for i in r]
    hh=[[h(i,j) for j in r] for i in r]
    # inverse metric to order two in the parameter, by Neumann expansion
    d=[1/gg[i][i].c() for i in r]
    assert all(gg[i][j].c()==0 for i in r for j in r if i!=j)
    def inv(i,j):
        a=d[i]*d[j]
        return (d[i] if i==j else F(0),-a*hh[i][j].c(),
                a*sum(d[k]*hh[i][k].c()*hh[k][j].c() for k in r))
    gi=[[inv(i,j) for j in r] for i in r]
    def gamma(g,i,j,k):
        return F(g[i][k].c(j)+g[j][k].c(i)-g[i][j].c(k),2)
    gam=[[[[gamma(mat,i,j,k) for k in r] for j in r] for i in r] for mat in (gg,hh)]
    def pair(a,b,c,d,order):
        return sum(gam[m][a][b][i]*gi[i][j][order-m-n]*gam[n][c][d][j]
                   for m in (0,1) for n in (0,1) if m+n<=order for i in r for j in r)
    def cur(a,b,c,d,order):
        # <R(a,b)d,c>
        g=gg if order==0 else hh
        lin=F(g[b][c].c(a,d)+g[a][d].c(b,c)-g[b][d].c(a,c)-g[a][c].c(b,d),2)
        return (lin if order<2 else 0)+pair(a,d,b,c,order)-pair(a,c,b,d,order)
    # Tilted plane (T + s*(a J + b I)) ^ (K + s*(c I + d J)).
    flat=(0,3)
    tirs=[(2,3),(1,3),(0,1),(0,2)]
    assert cur(*flat,*flat,0)==cur(*flat,*flat,1)==0
    const=cur(*flat,*flat,2)
    slopes=[cur(*flat,*a,1) for a in tirs]
    assert slopes[1]==slopes[3]==0
    def quad(i,j):
        z=cur(*tirs[i],*tirs[j],0)
        if i<2 and j>=2:
            z+=cur(*flat,tirs[i][0],tirs[j][1],0)
        return z
    assert all(quad(i,j)==0 for i in range(4) for j in range(i+1,4) if i%2!=j%2)
    for i,j in [(0,2),(1,3)]:
        m,n,k=quad(i,i),quad(j,j),quad(i,j)
        det=m*n-k*k
        assert m>0 and det>0
        const-=(n*slopes[i]**2-2*k*slopes[i]*slopes[j]+m*slopes[j]**2)/det
    # area is 1 at order zero, and the lower order numerator terms vanish.
    assert 2*const/s.at(x)==A.at(x)/B.at(x), (x,float(2*const/s.at(x)),float(A.at(x)/B.at(x)))

assert max(len(A),len(B)) <= 45
for j in range(1,162):
    check(F(j,162))
print("Coordinate curvature with all four tilts gives the same minimum at 161 exact arguments.")

