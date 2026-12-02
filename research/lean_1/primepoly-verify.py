import math
from pathlib import Path
w=Path(__file__).parent
txt=(w/'primepoly-extension-best.txt').read_text();T=int(txt.split(' T ')[1].split()[0]);Q=list(map(int,txt.split('positive slopes:')[1].split()))
ds=[(q-1)//T for q in Q if q>1]
assert [1]+[d*T+1 for d in ds]==Q
mx=max(ds);base=1<<(mx.bit_length()+1)
def factors(n):
 d=2;res={}
 while d*d<=n:
  while n%d==0:res[d]=res.get(d,0)+1;n//=d
  d=3 if d==2 else d+2
 if n>1:res[n]=1
 return res
v=[0]*(mx+1);v[1]=1
for n in range(2,mx+1):
 fs=factors(n)
 if len(fs)==1 and n in fs:v[n]=base if n==2 else 1+v[n-1]
 else:v[n]=math.prod(v[p]**x for p,x in fs.items())
assert all(v[a]+v[b-a]==v[b] for i,a in enumerate(ds) for b in ds[i+1:])
tf=factors(T);pratts=[]
for d,q in zip(ds,Q[1:]):
 fs={p:e+tf.get(p,0) for p,e in factors(d).items()}
 for p,e in tf.items():fs.setdefault(p,e)
 assert math.prod(p**e for p,e in fs.items())==q-1
 a=2
 while not(pow(a,q-1,q)==1 and all(pow(a,(q-1)//p,q)!=1 for p in fs)):a+=1
 pratts.append((q,a))
print('Checked all',len(ds)*(len(ds)-1)//2,'base polynomial identities. T=',T,'factorization',tf)
print('Primitive-root Lucas certificates for q=Ts+1:',pratts)
print('All',len(Q)*(len(Q)-1)//2,'extended identities follow by complete multiplicativity and the prime recursion.')

