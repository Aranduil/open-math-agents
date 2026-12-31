import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1

-- Credit: @KoukiHama
/-!
For the first two incidence masks in the parent, separate the local symbols
from the curve calculations. H1 is a universal transfer lemma. It uses the
odd-prime formula, which is applied only at odd primes. Write the local
parameter as p^r times a unit w. Orders I and leading units U then give a
square test modulo p, without a bound on r. In H2 one set of leading terms
must work for BOTH masks, including at the exceptional primes. At 3 and 5
we set r=1 and test against 2 to the requested bit. At 7 and above there
is just a square test. The proof discards primes missing the whole support.

H3 is a dyadic congruence test on the odd units modulo 8 and the parities
of the valuations. We prove its adequacy below. The two geometric
certificates H2 and H3 remain separate obligations. No sampling assumption
on the size of the input or the prime is involved.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  let v := fun p a : ℕ => a.factorization p
  let u := fun p a : ℕ => a / p^(v p a)
  let h := fun p a b : ℕ =>
    jacobiSym (-1) p^(v p a * v p b) * jacobiSym (u p a) p^(v p b) *
      jacobiSym (u p b) p^(v p a)
  ∀ (p r mask d : ℕ) (L I : ℕ → ℕ) (U : ℕ → ℤ) (w z C : ℤ),
    Nat.Prime p → w.gcd p=1 → z.gcd p=1 →
    (∀ i<d, ∃ a : ℕ, L i=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) →
    (∏ i ∈ range d, ∏ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=(z^2*C)%p →
    (∏ i ∈ range d, ∏ j ∈ range (i+1),
      if mask.testBit (i*(i+1)/2+j) then h p (L i) (L j) else 1) = jacobiSym C p ^ r

def H2 : Prop :=
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,
     0,0x37fda79,0x20404048180810090081018120202041249,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,
     1,0x13f9279,0x40000000000020000000002004,0)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 →
    (p≤5 → (lcmInterval n 7).factorization p = (lcmInterval m 7).factorization p) →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  (∃ i<48, p ∣ L.getD i 1) →
  ∃ (r : ℕ) (I : ℕ → ℕ) (U : ℕ → ℤ) (w : ℤ), 0 < r ∧ (p≤5 → r=1) ∧ w.gcd p=1 ∧
    (∀ i<48, ∃ a : ℕ, L.getD i 1=p^(r*I i)*a ∧ ¬p∣a ∧
      (a:ℤ)%p=(w^(I i)*U i)%p) ∧
    ∀ t ∈ data, ∃ z : ℤ, z.gcd p=1 ∧
    (∏ i ∈ range 48, ∏ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j) then
      (-1)^(I i*I j)*U i^(I j)*U j^(I i) else (1:ℤ))%p=
      (z^2 * 2^(if p=3 then t.2.2.1/2^((X%9*12+Y%9)%27)%2 else if p=5 then
        t.2.2.2.1/2^((X%25*50+Y%25)%140)%2 else 0))%p

def H3 : Prop :=
  let data : List (ℕ × ℕ) := [(0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,1)]
  let F := fun x : ℕ => x*(x^2-1)*(x^2-4)*(x^2-9)
  ∀ n m : ℕ, n+7 ≤ m → F (m+4) = 4*F (n+4) →
  (lcmInterval n 7).factorization 2 = (lcmInterval m 7).factorization 2 →
  let X := n+4
  let Y := m+4
  let L : List ℕ := [2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]
  ∃ I U : ℕ → ℕ, (∀ i<48, U i<8 ∧ Odd (U i) ∧ ∃ a : ℕ,
      L.getD i 1=2^(I i)*(U i+8*a)) ∧
    ∀ t ∈ data, (∑ i ∈ range 48, ∑ j ∈ range (i+1), if t.1.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=t.2

theorem parity (n : ℕ) : (-1:ℤ)^n=(-1:ℤ)^(n%2) := by
  calc
    _ = (-1:ℤ)^(n%2+2*(n/2)) := congrArg (fun i : ℕ => (-1:ℤ)^i) (Nat.mod_add_div n 2).symm
    _ = _ := by rw [pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

theorem dyadUnit {a i u t : ℕ} (e : a=2^i*(u+8*t)) (lo : u<8) (od : Odd u) :
    a.factorization 2=i ∧ a / 2^(a.factorization 2)=u+8*t ∧ Odd (u+8*t) ∧
      jacobiSym 2 (u+8*t) = (-1) ^ ((u+1)/4) := by
  have m := Nat.odd_iff.mp od
  have o : Odd (u+8*t) := Nat.odd_iff.mpr (by omega)
  have k : a.factorization 2=i := by
    rw [e,Nat.factorization_mul (pow_ne_zero _ (by decide)) o.pos.ne']
    change (2^i).factorization 2 + (u+8*t).factorization 2 = i
    rw [Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬2∣u+8*t by omega),add_zero]
  refine ⟨k,by rw [k,e,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))],o,?_⟩
  rw [jacobiSym.at_two o,ZMod.χ₈_nat_eq_if_mod_eight,
    show (u+8*t)%2=1 by omega,show (u+8*t)%8=u by omega]
  have h : u=1 ∨ u=3 ∨ u=5 ∨ u=7 := by omega
  rcases h with h|h|h|h <;> subst u <;> decide

theorem dyadPair {a b i j u v t s : ℕ}
    (ea : a=2^i*(u+8*t)) (la : u<8) (oa : Odd u)
    (eb : b=2^j*(v+8*s)) (lb : v<8) (ob : Odd v) :
    let A := a / 2^(a.factorization 2)
    let B := b / 2^(b.factorization 2)
    qrSign A B * jacobiSym 2 A^(b.factorization 2) * jacobiSym 2 B^(a.factorization 2)
    = (-1)^(u/2*(v/2) + (u+1)/4*j + (v+1)/4*i) := by
  obtain ⟨ai,au,ao,ah⟩ := dyadUnit ea la oa
  obtain ⟨bj,bv,bo,bh⟩ := dyadUnit eb lb ob
  have m1 : (u+8*t)/2 ≡ u/2 [MOD 2] := by unfold Nat.ModEq;omega
  have m2 : (v+8*s)/2 ≡ v/2 [MOD 2] := by unfold Nat.ModEq;omega
  have mt : ((u+8*t)/2*((v+8*s)/2))%2=(u/2*(v/2))%2 := m1.mul m2
  dsimp only
  rw [au,bv,ai,bj,qrSign.neg_one_pow ao bo,ah,bh,←pow_mul,←pow_mul,
    ←pow_add,←pow_add]
  rw [parity,parity (u/2*(v/2) + (u+1)/4*j + (v+1)/4*i)]
  congr 1
  omega

theorem powers (s : Finset ℕ) (f : ℕ → ℕ) :
    ∏ i ∈ s, (-1:ℤ)^(f i) = (-1)^(∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha,sum_insert ha,ih,pow_add]

theorem dyadic (mask d : ℕ) (L I U : ℕ → ℕ) (b : ℕ)
    (dat : ∀ i<d, U i<8 ∧ Odd (U i) ∧ ∃ a : ℕ, L i=2^(I i)*(U i+8*a))
    (chk : (∑ i ∈ range d, ∑ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j)
      then U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0)%2=b) :
    let v := fun x : ℕ => x.factorization 2
    let u := fun x : ℕ => x/2^(v x)
    (∏ i ∈ range d, ∏ j ∈ range (i+1), if mask.testBit (i*(i+1)/2+j) then
      qrSign (u (L i)) (u (L j)) * jacobiSym 2 (u (L i))^(v (L j)) *
        jacobiSym 2 (u (L j))^(v (L i)) else 1) = (-1)^b := by
  let a := fun i j : ℕ => if mask.testBit (i*(i+1)/2+j) then
    U i/2*(U j/2) + (U i+1)/4*I j + (U j+1)/4*I i else 0
  dsimp only
  calc
    _ = ∏ i ∈ range d, ∏ j ∈ range (i+1), (-1:ℤ)^(a i j) := by
      refine prod_congr rfl (fun i hi => prod_congr rfl (fun j hj => ?_))
      obtain ⟨li,oi,t,ti⟩ := dat i (mem_range.mp hi)
      obtain ⟨lj,oj,s,sj⟩ := dat j (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) (mem_range.mp hi))
      unfold a
      split
      · exact dyadPair ti li oi sj lj oj
      · rw [pow_zero]
    _ = (-1:ℤ)^(∑ i ∈ range d, ∑ j ∈ range (i+1), a i j) := by simp only [powers]
    _ = _ := by rw [parity,show (∑ i ∈ range d, ∑ j ∈ range (i+1), a i j)%2=b from chk]

theorem smallJacobi (p b : ℕ) (hp : p=3 ∨ p=5) :
    jacobiSym ((2:ℤ)^b) p = (-1)^b := by
  have k : jacobiSym 2 p = -1 := by
    rcases hp with rfl|rfl
    · rw [jacobiSym.at_two (by decide : Odd 3),ZMod.χ₈_nat_eq_if_mod_eight];decide
    · rw [jacobiSym.at_two (by decide : Odd 5),ZMod.χ₈_nat_eq_if_mod_eight];decide
  rw [jacobiSym.pow_left,k]

theorem readLabel :
  let data : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,
     0,0x37fda79,0x20404048180810090081018120202041249,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,
     1,0x13f9279,0x40000000000020000000002004,0)]
  let dy : List (ℕ × ℕ) := [(0x968401540010e48025400000000000048008a108042008a04400010099ed000100d5da0000000001000414e1480082c9140008342d0002091744000c4372000c43700216a2c0084ab300c30f00000000008214184100062c20131c10130009a00008f4314b41532c52658d834981a0036080e595f42437c048779b28d6b9800,0),
    (0x800188d9050400184e505000000000000008010e822002004b4110000011a600000045340000000000000040745c0008098540000000000000000000000000000000000203e106041782180f0cc00000000000090a80040aa2060501090900001801260b4630140149803230902288110ce3180430b541400e028e71324cfbc400,1)]

  ∀ t ∈ data, (t.1,t.2.1) ∈ dy ∧ t.2.2.2.2=0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1.H2 := by
  intro param geom two
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1.H2
  intro v u h data F n m gap eq p hp lc X Y L t ht
  obtain ⟨dt,zero⟩ := readLabel t ht
  by_cases pe : p=2
  · subst p
    obtain ⟨I,U,dat,checksum⟩ := two n m gap eq (lc (by decide))
    have td := checksum (t.1,t.2.1) dt
    have direct := dyadic t.1 48 (fun i => L.getD i 1) I U t.2.1 dat td
    simp only [h,if_pos rfl]
    exact direct
  simp only [h,if_neg pe,zero,ite_self]
  by_cases hit : ∃ i<48, p ∣ L.getD i 1
  · obtain ⟨r,I,U,w,_,small,inv,dat,tests⟩ := geom n m gap eq p hp pe lc hit
    obtain ⟨z,iv,sq⟩ := tests t ht
    let k := if p=3 then t.2.2.1/2^((X%9*12+Y%9)%27)%2 else if p=5 then
      t.2.2.2.1/2^((X%25*50+Y%25)%140)%2 else 0
    have c := param p r t.1 48 (fun i => L.getD i 1) I U w z ((2:ℤ)^k) hp inv iv dat sq
    refine c.trans ?_
    change jacobiSym ((2:ℤ)^k) p ^ r = (-1)^k
    by_cases low : p=3 ∨ p=5
    · rw [small (low.elim (fun e => e ▸ (by decide : 3 ≤ 5)) (fun e => e ▸ (by decide : 5 ≤ 5))),pow_one,smallJacobi p k low]
    · have z0 : k=0 := by simp [k,(not_or.mp low).1,(not_or.mp low).2]
      rw [z0,pow_zero,jacobiSym.one_left,one_pow,pow_zero]
  · have p3 : p≠3 := by intro e;subst p;exact hit ⟨1,by decide,dvd_refl 3⟩
    have p5 : p≠5 := by intro e;subst p;exact hit ⟨2,by decide,dvd_refl 5⟩
    have unit : ∀ i<48, v p (L.getD i 1)=0 :=
      fun i hi => Nat.factorization_eq_zero_of_not_dvd (fun d => hit ⟨i,hi,d⟩)
    simp only [if_neg p3,if_neg p5,pow_zero]
    refine prod_eq_one (fun i hi => prod_eq_one (fun j hj => ?_))
    have vi := unit i (mem_range.mp hi)
    have vj := unit j (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) (mem_range.mp hi))
    simp only [vi,vj,zero_mul,pow_zero,one_mul,ite_self]
end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1
