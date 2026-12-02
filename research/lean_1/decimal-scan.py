from pathlib import Path
import re,math
exec((Path(__file__).parent/'decimal-arith.py').read_text())
w=Path(__file__).parent
txt=(w/'cunningham-main.txt').read_text().split('Table 10+')[1].split('Table 11')[0]
txt=re.sub(re.escape(chr(92))+r'\n\s*','',txt)
rows={};cur=None
for line in txt.splitlines():
 m=re.match(r'\s{0,6}(\d+)\s+(.*)',line)
 if m:cur=int(m[1]);seg=m[2]
 elif cur:seg=line.strip()
 else:continue
 seg=re.sub(r'\([^)]*\)','',seg)
 rows.setdefault(cur,[]).extend(int(x) for x in re.findall(r'(?<![A-Z\d])\d+(?!\d)',seg))
exec((w/'decimal-appendix.py').read_text());insert(rows)
tot=0;sup=0;max_dig=0;miss=[];hit=[];exact=[]
for n in sorted(rows):
 if n%5:continue
 k=n//5
 q=cyc(2*n);fs=[]
 for z in rows[n]:
  if z<2 or q%z:continue
  if prime(z):
   fs.append(z)
   while q%z==0:q//=z
 if q>1:
  if prime(q):fs.append(q)
  else:miss.append((k,len(str(q))))
 else:pass
 for p in fs:
  if 10*k>=p-1 or pow(10,n,p)!=p-1 or any(pow(10,(2*n)//d,p)==1 for d in factors(2*n)):continue
  a=(10**n)//p
  word=str(a).zfill(n)
  stat=[sum(str.count(word,str(j)) for j in (d,9-d)) for d in range(5)]
  assert len(word)==n
  tot+=1; max_dig=max(max_dig,len(str(p)))
  if p>=200000:sup+=1
  if stat==[k]*5:hit.append((p,k))
 exact.append((k,n in rows and all(m[0]!=k for m in miss)))
print('known proper exact-order factors tested',tot,'p>=200000',sup,'largest decimal length',max_dig,'matching',hit)
print('exhaustive periods',','.join(str(10*k) for k,v in exact if v))
print('incomplete periods',miss)
for k in range(1,1):
 n=5*k;print(k,s.factorint(10**n+1))

