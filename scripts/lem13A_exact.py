import random, itertools
from fractions import Fraction as Fr

random.seed(1)
a1,b1,c1,a2,b2,c2,a3,b3,c3 = [random.randint(-5,5) for _ in range(9)]
f22,f23,f24,f33,f34,f44 = [random.randint(-5,5) for _ in range(6)]
G = {(1,1):f22,(1,2):f23,(1,3):f24,(2,2):f33,(2,3):f34,(3,3):f44}
def f(i,j): return G[(min(i,j),max(i,j))]
X = {(1,2):(a1,b1,c1),(1,3):(a2,b2,c2),(2,3):(a3,b3,c3)}
# basis indices 0..3 = e1..e4
def bprod(i,j):
    v=[0,0,0,0]
    if i==0: v[j]=1; return v
    if j==0: v[i]=1; return v
    v[0]=f(i,j)
    if i<j: c=X[(i,j)]; v[1],v[2],v[3]=c
    elif i>j: c=X[(j,i)]; v[1],v[2],v[3]=-c[0],-c[1],-c[2]
    return v
def mul(x,y):
    r=[0,0,0,0]
    for i in range(4):
        for j in range(4):
            if x[i] and y[j]:
                p=bprod(i,j)
                for k in range(4): r[k]+=x[i]*y[j]*p[k]
    return r
s=[1,-1,-1,-1]
def sg(x): return [s[i]*x[i] for i in range(4)]
def add(*vs): return [sum(t) for t in zip(*vs)]
def neg(v): return [-t for t in v]
def sc(c,v): return [c*t for t in v]
def ID(x,y,z,t):
    m=mul; S=sg
    L=[ m(z,m(m(x,S(y)),t)), m(z,m(m(t,S(y)),x)), neg(m(z,m(m(t,S(x)),y))), m(m(m(x,S(y)),t),z),
        m(m(m(t,S(y)),x),z), neg(m(m(m(t,S(x)),y),z)), neg(m(m(m(x,S(y)),t),S(z))),
        neg(m(m(m(t,S(y)),x),S(z))), m(m(m(t,S(x)),y),S(z)), neg(m(m(x,S(y)),m(z,t))),
        neg(m(m(x,S(y)),m(t,z))), m(m(x,S(y)),m(t,S(z))), neg(m(m(m(z,t),S(y)),x)),
        neg(m(m(m(t,z),S(y)),x)), m(m(m(t,S(z)),S(y)),x), m(m(m(z,t),S(x)),y),
        m(m(m(t,z),S(x)),y), neg(m(m(m(t,S(z)),S(x)),y)) ]
    R=[ m(m(m(z,x),S(y)),t), m(m(m(x,z),S(y)),t), neg(m(m(m(x,S(z)),S(y)),t)), m(m(t,S(y)),m(z,x)),
        m(m(t,S(y)),m(x,z)), neg(m(m(t,S(y)),m(x,S(z)))), neg(m(m(t,m(S(x),S(z))),y)),
        neg(m(m(t,m(S(z),S(x))),y)), m(m(t,m(z,S(x))),y), neg(m(m(x,m(S(y),z)),t)),
        neg(m(m(x,m(z,S(y))),t)), m(m(x,m(S(z),S(y))),t), neg(m(m(t,m(S(y),z)),x)),
        neg(m(m(t,m(z,S(y))),x)), m(m(t,m(S(z),S(y))),x), m(m(t,S(x)),m(S(z),y)),
        m(m(t,S(x)),m(y,S(z))), neg(m(m(t,S(x)),m(y,z))) ]
    return add(add(*L), neg(add(*R)))
def e(i): v=[0,0,0,0]; v[i]=1; return v
def cross(x,y):  # x,y in S, as 4-vectors with x[0]=0
    p=mul(x,y); return [0,p[1],p[2],p[3]]
def fb(x,y): return sum(x[i]*y[j]*f(i,j) for i in range(1,4) for j in range(1,4) if x[i] and y[j])
bad=0
for i,j,k in itertools.product(range(1,4),repeat=3):
    x,y,z=e(i),e(j),e(k)
    lhs=ID(e(0),x,y,z)
    rhs=add(sc(6*fb(y,z),x), sc(-6*fb(x,z),y), sc(-4,cross(cross(x,y),z)), sc(2,cross(cross(y,z),x)), sc(2,cross(cross(z,x),y)))
    if lhs!=rhs:
        bad+=1
        if bad<=6: print("e%d e%d e%d"%(i+1,j+1,k+1),"LHS",lhs,"RHS",rhs)
print("mismatches:",bad,"of 27")
# also test the example in the proof
x,y,z=e(1),e(2),e(1)
print("ID(e1,e2,e3,e2)=",ID(e(0),x,y,z),"expected",[0,6*(a1*b1+a2*c1+f23),6*(b1*b1+b2*c1-f22),6*c1*(b1+c2)])
