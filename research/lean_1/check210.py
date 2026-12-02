from itertools import combinations
from math import gcd
from functools import reduce
from collections import Counter
pts=[(i,j) for i in range(4) for j in range(4)]
lines=set()
for (i,(x,y)),(j,(u,v)) in combinations(enumerate(pts),2):
    lines.add(sum(1<<k for k,(s,t) in enumerate(pts) if (s-x)*(v-y)==(t-y)*(u-x)))
for n in [3,5,7,9,11,13,15]:
    ordinary=[]
    for subset in combinations(range(16),n):
        mask=sum(1<<i for i in subset)
        if any((line&mask)==mask for line in lines):continue
        ordinary.append(sum((line&mask).bit_count()==2 for line in lines))
    print(n,len(ordinary),min(ordinary),3*(n//4))
