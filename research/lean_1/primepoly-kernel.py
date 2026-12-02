import math
from pathlib import Path
w=Path(__file__).parent
A=[14,15,19,21,93,237,273,777,1641,7833];T=39227066340
g=[13,6,14,6,10,6,19,2,2,2]
def fac(n):
 d=2;res={}
 while d*d<=n:
  while n%d==0:res[d]=res.get(d,0)+1;n//=d
  d=3 if d==2 else d+2
 if n>1:res[n]=1
 return res
def mul(x,y):
 z=[0]*(len(x)+len(y)-1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):z[i+j]+=a*b
 return z
vals={1:[1],2:[0,1]};defs=[]
def horner(v):
 if len(v)==1:return str(v[0])
 tail=horner(v[1:]);m="X" if tail=="1" else "X*("+tail+")"
 return str(v[0])+"+"+m if v[0] else m
def lemma(n):return {1:"f_one",2:"f_two"}.get(n,"v"+str(n))
def walk(n):
 if n in vals:return
 p=next(iter(fac(n)))
 if p==n:
  walk(n-1);v=list(vals[n-1]);v[0]+=1
  expr=f"rw [f_prime {n} (by norm_num),if_neg (by decide),show {n}-1={n-1} by decide,{lemma(n-1)}]"
 else:
  j=n//p;walk(p);walk(j);v=mul(vals[p],vals[j])
  expr=f"rw [show {n}={p}*{j} by decide,f_mul (by decide) (by decide),{lemma(p)}"+(","+lemma(j) if j!=p else "")+"]"
 vals[n]=v;defs.append(f"  have v{n} : f {n} = {horner(v)} := by {expr} <;> ring")
for i,a in enumerate(A):
 walk(a)
 for b in A[i+1:]:walk(b-a)
setlit='{'+','.join(map(str,A))+'}'
out='''/-- Evaluate modular powers along binary digits using kernel arithmetic. -/
private lemma binary_power (p a e : ℕ) :
    (a:ZMod p)^e = (((Nat.digits 2 e).foldr (fun b t : ℕ => (a^b*t*t)%p) 1 : ℕ):ZMod p) := by
  have step (l : List ℕ) :
      (a:ZMod p)^(Nat.ofDigits 2 l) =
        ((l.foldr (fun b t : ℕ => (a^b*t*t)%p) 1 : ℕ):ZMod p) := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [Nat.ofDigits_cons,List.foldr_cons,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,
        pow_add,two_mul,ih]
      ring
  simpa only [Nat.ofDigits_digits] using step (Nat.digits 2 e)

'''
out+='set_option maxHeartbeats 2400000 in\nprivate lemma ten_slopes : ∀ a ∈ ('+setlit+':Finset ℕ), ∀ b ∈ ('+setlit+':Finset ℕ), a<b → f b=f a+f (b-a) := by\n'+'\n'.join(defs)+'\n'
out+='  intro a ha b hb ab\n  simp only [mem_insert,mem_singleton] at ha hb\n'
out+='  rcases ha with '+'|'.join(['rfl']*10)+' <;> rcases hb with '+'|'.join(['rfl']*10)+' <;> try omega\n'
wanted=sorted(set(A)|{b-a for i,a in enumerate(A) for b in A[i+1:]})
out+='  all_goals simp only [Nat.reduceSub,'+','.join(lemma(n) for n in wanted)+'] <;> ring\n\n'
for i,d in enumerate(A):
 q=T*d+1;fs=sorted(set(fac(T))|set(fac(d)))
 ss='{'+','.join(map(str,fs))+'}'
 out+=f"""set_option maxRecDepth 12000 in
private lemma lift_prime_{i} : Nat.Prime {q} := by
  apply lucas_primality {q} (({g[i]}:ℕ):ZMod {q})
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : {q}-1 ≠ 0)⟩
    have factors : ({q}-1 : ℕ).primeFactors = {ss} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with """+'|'.join(['rfl']*len(fs))+' <;> rw [binary_power] <;> decide +kernel\n\n'
out+='''/-- An explicit eleven-member family, certified by integer polynomial identities
and primitive-root witnesses for the ten new primes. -/
theorem eleven_slopes : ∃ B : Finset ℕ, B.card=11 ∧ (∀ a ∈ B, 0<a) ∧
    ∀ a ∈ B, ∀ b ∈ B, a<b → f b=f a+f (b-a) := by
'''
out+='  let A : Finset ℕ := '+setlit+'\n  let T : ℕ := '+str(T)+'\n'
out+='  have pos : ∀ a ∈ A, 0<a := by decide\n  have primes : ∀ a ∈ A, (T*a+1).Prime := by\n    intro a ha\n    simp only [A,mem_insert,mem_singleton] at ha\n    rcases ha with '+'|'.join(['rfl']*10)+'\n'
for i,a in enumerate(A):out+=f'    · change Nat.Prime ({T}*{a}+1)\n      rw [show {T}*{a}+1={T*a+1} by decide]\n      exact lift_prime_{i}\n'
out+='  obtain ⟨card,compat⟩ := lift_compatible A T (by decide) pos ten_slopes primes\n  refine ⟨_,card.trans (by decide),?_,compat⟩\n  intro x hx\n  rcases mem_insert.mp hx with rfl|hx\n  · decide\n  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx\n    exact Nat.succ_pos _\n\n'
(w/'primepoly-11-kernel.txt').write_text(out)
src=(w/'fc/PrimePoly.lean').read_text();target=src.index('lemma normalize_pair')
(w/'fc/PP11.lean').write_text(src[:target]+out+'\nend OMA.R_mo_484769_R1\n')
print('generated',len(defs),'polynomial certificates and',len(A),'Lucas witnesses in',len(out),'bytes')

