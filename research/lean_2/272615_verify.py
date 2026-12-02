from pathlib import Path
w=Path(__file__).resolve().parent
def digits(x,b):
 d=[]
 while x:x,r=divmod(x,b);d.append(r)
 return d
def desc(n,b):
 ds=digits(n,b)
 return all(a<=c for a,c in zip(ds,ds[1:]))
out=[]
for a in range(19):
 for b in range(a+1):
  n=2**a-2**b
  if not desc(n,3):continue
  digits3=digits(n,3)
  L=len(digits3);J=sum(x<2 for x in digits3);K=sum(x==0 for x in digits3)
  assert 2*n==2*3**L-3**J-3**K
  if desc(n,2) and desc(n,4):out.append(n)
print('All b<=a<=18:',sorted(set(out)))
print('Mersenne a<=18:',[a for a in range(19) if desc(2**a-1,3) and desc(2**a-1,4)])
