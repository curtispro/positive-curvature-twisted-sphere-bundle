"""Section 6. Exact arithmetic for the eight cubic minorants.
Use python3 short_six.py, no packages needed. Coefficients are in ascending order.
"""
from fractions import Fraction
from math import comb

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return a

def add(a,b):
    n=max(len(a),len(b))
    return trim(x+y for x,y in zip(a+[0]*(n-len(a)),b+[0]*(n-len(b))))

def mul(a,b):
    if not a or not b: return []
    r=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b): r[i+j]+=c*d
    return trim(r)

def deriv(a):
    return trim(i*a[i] for i in range(1,len(a)))

def quotient(a,b):
    """Exact quotient in Z[x]."""
    a=trim(a)
    b=trim(b)
    assert b
    q=[0]*(len(a)-len(b)+1)
    while a:
        k=len(a)-len(b)
        assert k>=0
        q[k],r=divmod(a[-1],b[-1])
        assert r==0
        for i,c in enumerate(b): a[k+i]-=c*q[k]
        a=trim(a)
    return q

class Rat:
    """An unreduced rational function over the integers."""
    def __init__(self,n,d=None):
        if isinstance(n,Rat):
            self.n,self.d=n.n,n.d
        else:
            self.n=trim([n] if isinstance(n,int) else n)
            self.d=[1] if d is None else trim(d)
        assert self.d
    def __neg__(self): return Rat([-c for c in self.n],self.d)
    def __add__(self,o):
        u=Rat(o)
        if self.d==u.d: return Rat(add(self.n,u.n),self.d)
        return Rat(add(mul(self.n,u.d),mul(self.d,u.n)),mul(self.d,u.d))
    __radd__=__add__
    def __sub__(self,o): return self+(-Rat(o))
    def __rsub__(self,o): return (-self)+o
    def __mul__(self,o):
        u=Rat(o)
        return Rat(mul(self.n,u.n),mul(self.d,u.d))
    __rmul__=__mul__
    def __truediv__(self,o):
        u=Rat(o)
        return Rat(mul(self.n,u.d),mul(self.d,u.n))
    def __pow__(self,n):
        z=Rat(1)
        for _ in range(n): z*=self
        return z
    def dx(self):
        if self.d==[1]: return Rat(deriv(self.n))
        num=add(mul(deriv(self.n),self.d),mul(self.n,[-c for c in deriv(self.d)]))
        return Rat(num,mul(self.d,self.d))

def W(x,y):
    return -36*x**2*y**3/5-2*y*x**3*(1+4*y)-x**3*y**3*(23*y**3+150*x*y**2+30*x**2*y+13*x**3)

def data():
    x=Rat([0,1])
    y=1-x
    s=x*x+y*y
    def dot(f): return s*f.dx()/2
    F=x*x+4*y*y
    H=s*s+2*x*x*y*y
    a,b=x*x*F/H,y*y*(4*x*x+y*y)/H
    p,q=dot(a)/(2*a),dot(b)/(2*b)
    # R1, A1, and c=f1*f2*(C3-C1).
    R=-dot(p)-p*p
    A=(2*a*(b+1-a)-(a+1-b)*(a+b-1))/(a*b)
    c=-(a+1-b)*p-(b+1-a)*q-2*a*p+(a+b-1)*q
    det=R*A-c*c/(a*b)
    w,z=W(x,y),W(y,x)
    # e=f1*P', l=f2*L. dot(z) = -W'(pi-t).
    e=dot(dot(w))-p*dot(w)
    l=dot(z)+(4-(a+b-1)/a)*dot(w)-2*q*(z+2*w)
    loss=(A*e*e/a+R*l*l/b-2*c*e*l/(a*b))/det
    value=(dot(w)**2/a-loss)*2/s
    den_poly=sum(v*x**(2*k)*y**(12-2*k)
                 for k,v in enumerate([4,146,958,2258,2266,1232,336]))
    B=200*F**2*H*s*s*den_poly
    assert B.d==[1]
    N=quotient(mul(value.n,B.n),value.d)
    assert len(N)<=45 and len(B.n)<=45
    return N,B.n

def substitute(a,j):
    """[8(1+t)]^44 a((j+(j+1)t)/(8(1+t)))."""
    top=[j,j+1]
    bot=[8,8]
    answer=[]
    power=[1]
    for k in range(44,-1,-1):
        answer=add(mul(answer,top),mul(power,[a[k] if k<len(a) else 0]))
        power=mul(power,bot)
    return answer

rows=[
    [204,305,191,74],
    [78,-20,-58,-113],
    [-112,-162,-197,-230],
    [-231,-263,-303,-320],
    [-320,-337,-316,-271],
    [-271,-226,-170,-142],
    [-142,-112,-110,-131],
    [-138,-189,-106,-95]
]

def check():
    if not __debug__: raise SystemExit("Enable Python assertions.")
    n,b=data()
    for j,row in enumerate(rows):
        a=substitute(n,j)
        d=substitute(b,j)
        residual=add(mul([10,30,30,10],a),
                     mul([-comb(3,k)*v for k,v in enumerate(row)],d))
        assert len(residual)==48 and min(residual)>0
    bound=Fraction(72,5)+Fraction(sum(map(sum,rows)),320)
    assert bound==Fraction(75,64)
    print("All 384 integer coefficients are positive. J >",bound)

if __name__=="__main__": check()
