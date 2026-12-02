from functools import lru_cache
import math
@lru_cache(None)
def cyc(n):
 q=10**n-1
 for d in range(1,n):
  if n%d==0:q//=cyc(d)
 return q
def factors(n):
 d=2;out={}
 while d*d<=n:
  while n%d==0:n//=d;out[d]=out.get(d,0)+1
  d+=1
 if n>1:out[n]=1
 return out
def prime(n):
 if n<2:return False
 d=n-1;s=0
 while d%2==0:d//=2;s+=1
 for p in (2,3,5,7,11,13,17,19,23,29,31,37,41):
  if n==p:return True
  if n%p==0:return False
  v=pow(p,d,n)
  if v in (1,n-1):continue
  for _ in range(s-1):
   v=v*v%n
   if v==n-1:break
  else:return False
 return True

