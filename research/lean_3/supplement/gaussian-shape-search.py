import math,random,sys
from itertools import product
from pathlib import Path
from math import erf,erfc,sqrt,exp,log,inf
def integral(a,b,c,d,x,l,h):
 q=a+b
 center=b*x/q
 lo=sqrt(q)*(l-center)
 hi=sqrt(q)*(h-center)
 if lo>=0: diff=erfc(lo)-erfc(hi)
 elif hi<=0:diff=erfc(-hi)-erfc(-lo)
 else:diff=erf(hi)-erf(lo)
 return sqrt(math.pi)/(2*sqrt(q))*exp(-c-d-a*b*x*x/q)*diff
def density(p,q,x):
 ah,al,pc=p;bh,bl,qc=q
 z=sqrt(pc/(ah-al)); y=sqrt(qc/(bh-bl))
 breaks=sorted([-inf,-z,z,x-y,x+y,inf])
 result=0
 for l,h in zip(breaks,breaks[1:]):
  mid=(l+h)/2
  a,c=(ah,0) if abs(mid)<z else (al,pc)
  b,d=(bh,0) if abs(mid-x)<y else (bl,qc)
  result+=integral(a,b,c,d,x,l,h)
 return result
def search(p,q):
 ah,al,pc=p;bh,bl,qc=q
 z=sqrt(pc/(ah-al)); y=sqrt(qc/(bh-bl))
 a=1/ah+1/bh
 grid=sorted(set([0]+[sqrt(a)*z0/15 for z0 in range(1,151)]+[v*z0/20 for v in [z,y,y+z,abs(y-z)] if v>0 for z0 in range(1,85)]))
 vals=[]
 for x in grid:
  val=density(p,q,x)
  if val>1e-190: vals.append((x,log(val)))
 worst=0;inds=None
 for (x,a),(y,b),(z,c) in zip(vals,vals[1:],vals[2:]):
  if min(y-x,z-y)<1e-9*max(1,z):continue
  excess=b-(a+(c-a)*(y*y-x*x)/(z*z-x*x))
  if excess>worst:worst=excess;inds=(x,y,z)
 return worst,inds
random.seed(3371)
best=(0,None)
for it in range(4000):
 p=(10**random.uniform(.2,2.4),1,10**random.uniform(-1.5,1.3)); l=10**random.uniform(-1.5,1.5)
 q=(l*10**random.uniform(.1,2.4),l,10**random.uniform(-1.5,1.3))
 h,g=search(p,q)
 if h>best[0]+1e-13:
  best=(h,(p,q,g));print(it,best,flush=True)
 if h>.00001:break
print('completed',it,best,flush=True)
