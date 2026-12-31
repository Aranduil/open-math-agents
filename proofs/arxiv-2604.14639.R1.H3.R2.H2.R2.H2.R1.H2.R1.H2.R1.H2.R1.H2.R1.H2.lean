import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Unbounded comparison lemmas from @JinhyeokYun #363007 as reproduced by @GearoidDC #386553.
-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.lean
section
/-!
# Boundary rows of the unit-weight Glasby–Paseman problem

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
We work in the existing reduction to m = 3k+1, k ≥ 1 and integer l ≥ 4.
The other proposed reduction in PR #332275 handles the outside of a diagonal
strip. This approach also applies inside that strip.

The arithmetic input H1 only concerns fifth powers modulo nine. The reduction
lifts it to every l = 6j+5, taking care of the unique exceptional index k=2
by a separate argument modulo sixteen. H2 is a strict comparison at odd k.
The remaining H3 concerns even indices in the other exponent classes.
-/

namespace GPCase13

open Finset

private lemma pow_reduce (l : ℕ) (hl : l%6 = 5) (x : ZMod 9) : x^l = x^5 := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, l = 6*j+5 := ⟨l/6, by omega⟩
  clear hl
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 6*(j+1)+5 = 6*j+5+6 by omega,pow_add,ih,←pow_add]
    exact (show ∀ y : ZMod 9, y^(5+6) = y^5 from by decide) x

private lemma pow_reduce16 (l j : ℕ) (hj : 5 ≤ j) (h : j ≤ l) (hh : l%4=j%4)
    (x : ZMod 16) : x^l = x^j := by
  obtain ⟨r,rfl⟩ : ∃ r : ℕ, l = j+4*r := ⟨(l-j)/4, by omega⟩
  have v : x^(j+4)=x^j := by
    obtain ⟨b,rfl⟩ : ∃ b : ℕ, j=b+5 := ⟨j-5,by omega⟩
    rw [add_assoc,pow_add,pow_add x b 5]
    rw [(show ∀ y : ZMod 16, y^(5+4)=y^5 from by decide) x]
  clear h hh
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show j+4*(r+1)=j+4*r+4 by omega,pow_add,ih,←pow_add,v]

private lemma k_two (l : ℕ) (hl : l%6=5) :
    (∑ i ∈ range (2+1), ((3*2+1).choose i)^l) *
        (∑ i ∈ range (2+2), ((2+1).choose i)^l) ≠
      (∑ i ∈ range (2+2), ((3*2+1).choose i)^l) *
        (∑ i ∈ range (2+1), ((2:ℕ).choose i)^l) := by
  intro h
  have g := congrArg (fun n : ℕ => (n:ZMod 16)) h
  simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_pow] at g
  rcases (show l%4=1 ∨ l%4=3 by omega) with h1 | h3
  · simp only [pow_reduce16 l 5 (by decide) (by omega) (by omega)] at g
    exact (by decide : ¬ ((∑ i ∈ range 3, (((7:ℕ).choose i:ℕ):ZMod 16)^5) *
      (∑ i ∈ range 4, (((3:ℕ).choose i:ℕ):ZMod 16)^5) =
      (∑ i ∈ range 4, (((7:ℕ).choose i:ℕ):ZMod 16)^5) *
      (∑ i ∈ range 3, (((2:ℕ).choose i:ℕ):ZMod 16)^5))) g
  · simp only [pow_reduce16 l 7 (by decide) (by omega) (by omega)] at g
    exact (by decide : ¬ ((∑ i ∈ range 3, (((7:ℕ).choose i:ℕ):ZMod 16)^7) *
      (∑ i ∈ range 4, (((3:ℕ).choose i:ℕ):ZMod 16)^7) =
      (∑ i ∈ range 4, (((7:ℕ).choose i:ℕ):ZMod 16)^7) *
      (∑ i ∈ range 3, (((2:ℕ).choose i:ℕ):ZMod 16)^7))) g


def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 2 →
  (∑ i ∈ range (k+1), (((3*k+1).choose i : ℕ) : ZMod 9)^5) *
      (∑ i ∈ range (k+2), (((k+1).choose i : ℕ) : ZMod 9)^5) ≠
    (∑ i ∈ range (k+2), (((3*k+1).choose i : ℕ) : ZMod 9)^5) *
      (∑ i ∈ range (k+1), ((k.choose i : ℕ) : ZMod 9)^5)

def H2 : Prop := ∀ l k : ℕ, 4 ≤ l → 1 ≤ k → Odd k →
    (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) <
      (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l)
end GPCase13
end

-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H3.R1.lean
section
/-!
# Restricting the exceptional rows for the unit-weight boundary

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
Among even indices and odd powers not already excluded in the preceding
reduction, a tie forces the base-three index to begin with s ones and
then a two. The initial run has length at least three and its residue is
determined by the exponent. The even powers are a separate question.
-/

open Finset
namespace GPCase12

def H1 : Prop := ∀ l k : ℕ, 4 ≤ l → 2 ≤ k → Even k → Odd l → l%6 ≠ 5 →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l) →
    ∃ s u d : ℕ, 3 ≤ s ∧ s%6 + l%6 = 4 ∧ 2*u+1 = 3^s ∧
      (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d

def H2 : Prop := ∀ l k : ℕ, 4 ≤ l → 2 ≤ k → Even k → Even l →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) ≠
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l)
end GPCase12
end

-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from reductions/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H3.R1.H3.R1.lean
section
/-!
# At most one remaining exponent on each row

Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).
The preceding reduction fixes a ternary prefix of the even index k.
Write P_j for the sum up to k in row 3k+1 at power j.

The test in the residual problem H2 singles out at most one odd exponent
by the divisibility of P_j alone, without consulting the complete row sums.
There is a further obstruction at every power of three dividing l.
For instance, among the multiples of 3^v with v positive, no exponent
through 3^(3^v) remains.

The two real inequalities sharpen the exterior regions in the independent
approach of josephabickel in PR #332275. The arithmetic test works
inside its remaining range. No proof file is imported.
-/

open Finset
namespace GPCase11

def H1 : Prop := ∀ l k s u d : ℕ, 4 ≤ l → 2 ≤ k → Even k → Odd l →
    3 ≤ s → s%6 + l%6 = 4 → 2*u+1 = 3^s →
    (3*u+2)*3^d ≤ k → k < (3*u+3)*3^d →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l) →
    7 ≤ l ∧ k+1 < 2*l^2 ∧ 3*l < 5*(k+1) ∧
    (3^l ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^l) ∧
    (∀ j : ℕ, 7 ≤ j → Odd j → k+1 < 2*j^2 → 3*j < 5*(k+1) →
      (3^j ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^j) → j=l) ∧
    (∀ v : ℕ, 1 ≤ v → 3^v ∣ l → 3^(v+1) ∣ (s-1)/2+l ∧ 3^(3^v) < l)
end GPCase11
end

-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from proofs/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H1.lean
namespace GPLocal0
/-!
# A ternary certificate for the fifth powers in the boundary-row tie

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), at a=1 and
m=3k+1. The reduction shows how to apply this congruence to all exponents
equal to five modulo six. Here we prove the congruence for unbounded k.

Pascal's identity three times gives a block rule for binomial coefficients
modulo nine. After taking fifth powers, summing a complete group of three
columns multiplies the smaller coefficient by H, independent of the column.
The same rule transports any prefix, using two entries at its boundary.

The state for k stores the last two ternary digits, the prefix strictly
before floor(k/3), two boundary values and two complete sums. Appending a
ternary digit t replaces k by 3k+t. Appending 1 gives the desired comparison.
When the boundary disappears we have a nonzero prefix and the difference of
the complete sums is a unit. The remaining states form a closed list up to
transitions into that first case. The list check is internal to the kernel.
-/

open Finset

namespace GPBoundaryNine

abbrev R := ZMod 9

def C (n i : ℕ) : R := n.choose i
lemma pas (n i : ℕ) : C (n+1) (i+1) = C n i + C n (i+1) := by
  simp only [C,Nat.choose_succ_succ',Nat.cast_add]
lemma cz (n : ℕ) : C n 0 = 1 := by simp [C]
lemma cedge (n i : ℕ) : C n i * ((n:R)-i) = C n (i+1) * (i+1:R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.add_one_mul_choose_eq n i)
  simp only [Nat.choose_succ_succ',Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  unfold C
  linear_combination h
lemma triple (n i : ℕ) :
    C (n+3) (i+3) = C n i + 3*C n (i+1) + 3*C n (i+2) + C n (i+3) := by
  change C (n+1+1+1) (i+1+1+1) = _
  simp only [pas]
  ring
lemma nine : (9:R) = 0 := by decide
lemma block0 (n i : ℕ) :
    C (3*n) (3*i) = C n i ∧
    C (3*n) (3*i+1) = 3*((n:R)-i)*C n i ∧
    C (3*n) (3*i+2) = 3*((n:R)-i)*C n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [C]
    | succ i =>
      have h : ∀ j : ℕ, 0 < j → C 0 j = 0 := fun j hj => by
        simp [C,Nat.choose_eq_zero_of_lt hj]
      rw [mul_zero,h _ (by omega),h (i+1) (by omega),h _ (by omega),h _ (by omega)]
      simp
  | succ n ih =>
    rw [Nat.mul_succ]
    cases i with
    | zero =>
      obtain ⟨_,h1,h2⟩ := ih 0
      rw [mul_zero, Nat.cast_zero, sub_zero, Nat.cast_succ, cz, cz]
      simp only [mul_zero,Nat.cast_zero,sub_zero,cz] at h1 h2
      have hl (m : ℕ) : C (m+3) 1 = 3 + C m 1 := by
        change C (m+1+1+1) (0+1) = _
        simp only [pas,cz]
        ring
      have hr (m : ℕ) : C (m+3) 2 = 3 + 3 * C m 1 + C m 2 := by
        change C (m+1+1+1) (0+1+1) = _
        simp only [pas,cz]
        ring
      rw [hl,hr,h1,h2]
      exact ⟨rfl, by ring, by linear_combination (n:R)*nine⟩
    | succ i =>
      obtain ⟨ha,hb,hc⟩ := ih i
      obtain ⟨hd,he,hf⟩ := ih (i+1)
      rw [Nat.mul_succ] at hd he hf ⊢
      have tt (j : ℕ) : C (3*n+3) (3*i+3+j) =
          C (3*n) (3*i+j) + 3*C (3*n) (3*i+j+1) +
          3*C (3*n) (3*i+j+2) + C (3*n) (3*i+3+j) := by
        rw [show 3*i+3+j = 3*i+j+3 from by omega, triple]
      rw [tt 0,tt 1,tt 2]
      simp only [Nat.add_zero, show 3*i+1+1 = 3*i+2 by omega,
        show 3*i+2+1 = 3*i+3 by omega,
        show 3*i+2+2 = 3*i+3+1 by omega]
      rw [ha,hb,hc,hd,he,hf,pas,Nat.cast_succ,Nat.cast_succ]
      refine ⟨?_,?_,?_⟩
      · linear_combination (2*((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-(i+1))*C n (i+1))*nine

lemma block1 (n i : ℕ) :
    C (3*n+1) (3*i) = (1+3*(i:R))*C n i ∧
    C (3*n+1) (3*i+1) = (1+3*((n:R)-i))*C n i ∧
    C (3*n+1) (3*i+2) = 6*((n:R)-i)*C n i := by
  obtain ⟨a,b,c⟩ := block0 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1) (3*j+2+1) = _
      rw [pas, (block0 n j).2.2, a, Nat.cast_succ]
      linear_combination 3 * cedge n j
  · rw [pas,a,b]; ring
  · change C (3*n+1) (3*i+1+1) = _
    rw [pas,b,c]; ring
lemma block2 (n i : ℕ) :
    C (3*n+2) (3*i) = C n i ∧
    C (3*n+2) (3*i+1) = (2+3*(n:R))*C n i ∧
    C (3*n+2) (3*i+2) = C n i := by
  obtain ⟨a,b,c⟩ := block1 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1+1) (3*j+2+1) = _
      rw [pas, (block1 n j).2.2, a, Nat.cast_succ]
      linear_combination 6 * cedge n j + ((j+1:R)*C n (j+1))*nine
  · change C (3*n+1+1) (3*i+1) = _
    rw [pas,a,b]; ring
  · change C (3*n+1+1) (3*i+1+1) = _
    rw [pas,b,c]
    linear_combination (((n:R)-i)*C n i)*nine

def W (n i : ℕ) := C n i ^ 5
def P (n i : ℕ) := ∑ j ∈ range i, W n j
def F (n : ℕ) := P n (n+1)
def a (m i t s : ℕ) : R :=
  if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 0 then 1+6*(i:R) else if s = 1 then 1+6*((m:R)-i) else 0)
  else if s = 1 then 5+6*(m:R) else 1
def H (m t : ℕ) : R := if t = 0 then 1 else if t = 1 then 2+6*(m:R) else 7+6*(m:R)
def L (m i t r : ℕ) : R :=
  if r = 0 then 0 else if r = 1 then a m i t 0 else a m i t 0 + a m i t 1

lemma six_mod (n : ℕ) : 6*(n:R) = 6*((n%3:ℕ):R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.mod_add_div n 3)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  linear_combination (-6)*h + (2*((n/3:ℕ):R))*nine

lemma a_mod (m i t s : ℕ) : a m i t s = a (m%3) (i%3) t s := by
  simp only [a,mul_sub,six_mod m,six_mod i]

lemma H_mod (m t : ℕ) : H m t = H (m%3) t := by
  simp only [H,six_mod m]

lemma L_mod (m i t s : ℕ) : L m i t s = L (m%3) (i%3) t s := by
  simp only [L, a_mod m i]

lemma weights (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    W (3*n+t) (3*i+s) = a n i t s * W n i := by
  have aux : ∀ x : R, (3*x)^5 = 0 ∧ (6*x)^5 = 0 ∧
      (1+3*x)^5 = 1+6*x ∧ (2+3*x)^5 = 5+6*x := by decide
  obtain ⟨ha,hb,hc⟩ := block0 n i
  obtain ⟨hd,he,hf⟩ := block1 n i
  obtain ⟨hg,hh,hi⟩ := block2 n i
  interval_cases t <;> interval_cases s <;>
    simp only [W, Nat.add_zero, ha, hb, hc, hd, he, hf, hg, hh, hi, mul_pow, a,
      (aux ((n:R)-i)).1,(aux ((n:R)-i)).2.1,(aux (i:R)).2.2.1,
      (aux ((n:R)-i)).2.2.1,(aux (n:R)).2.2.2] <;> simp

lemma rowsum (n m t : ℕ) (ht : t < 3) :
    P (3*n+t) (3*m) = H n t * P n m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [Nat.mul_succ,show 3*m+3 = 3*m+1+1+1 from rfl]
    have h : a n m t 0 + a n m t 1 + a n m t 2 = H n t := by
      interval_cases t <;> simp [a,H] <;> ring
    unfold P at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show W (3*n+t) (3*m) = _ from weights n m t 0 ht (by decide),
        weights n m t 1 ht (by decide),show W (3*n+t) (3*m+1+1) = _ from
          weights n m t 2 ht (by decide)]
    linear_combination W n m * h

lemma partialSum (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    P (3*n+t) (3*i+r) = H n t * P n i + L n i t r * W n i := by
  have e (m j : ℕ) : P m (j+1) = P m j + W m j := sum_range_succ _ _
  have w : W (3*n+t) (3*i) = a n i t 0 * W n i := weights n i t 0 ht (by decide)
  interval_cases r
  · simp [rowsum n i t ht,L]
  · rw [e,rowsum n i t ht,w]; simp [L]
  · change P _ (3*i+1+1) = _
    rw [e,e,rowsum n i t ht,w,weights n i t 1 ht (by decide)]
    simp [L]; ring

lemma fullSum (n t : ℕ) (ht : t < 3) : F (3*n+t) = H n t * F n := by
  have h : P (3*n+t) (3*n+t+1) = P (3*n+t) (3*(n+1)) := by
    let m := 3*n+t
    have hh (j : ℕ) (hj : m < j) : P m (j+1) = P m j := by
      simp [P,sum_range_succ,W,C,Nat.choose_eq_zero_of_lt hj]
    have tail (j : ℕ) (hj : m+1 ≤ j) : P m (m+1) = P m j := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact ih.trans (hh j hj).symm
    exact tail _ (by unfold m; omega)
  exact h.trans (rowsum n (n+1) t ht)

structure St where
  i : ℕ
  r : ℕ
  p : R
  b : R
  z : R
  d : R
  e : R
  deriving DecidableEq

def st (k : ℕ) : St :=
  ⟨k/3%3,k%3,P k (k/3),W k (k/3),W k (k/3+1),F (k/3),F (k/3+1)⟩

def go (s : St) (t : ℕ) : St :=
  ⟨s.r,t,H s.r t*s.p + L s.r s.i t s.r*s.b,
   a s.r s.i t s.r*s.b,
   if s.r = 2 then a s.r ((s.i+1)%3) t 0*s.z else a s.r s.i t (s.r+1)*s.b,
   H s.i s.r*s.d, if s.r = 2 then s.e else H s.i (s.r+1)*s.d⟩

lemma st_go (k t : ℕ) (ht : t < 3) : st (3*k+t) = go (st k) t := by
  let i := k/3
  let r := k%3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hk : 3*i+r = k := by unfold i r; omega
  have h1 : P (3*k+t) k = H r t * P k i + L r (i%3) t r * W k i := by
    have h := partialSum k i t r ht hr
    rw [hk, H_mod, L_mod] at h
    exact h
  have h2 : W (3*k+t) k = a r (i%3) t r * W k i := by
    have h := weights k i t r ht hr
    rw [hk,a_mod] at h
    exact h
  have h3 : W (3*k+t) (k+1) =
      if r = 2 then a r ((i%3+1)%3) t 0*W k (i+1) else a r (i%3) t (r+1)*W k i := by
    split
    · have h := weights k (i+1) t 0 ht (by decide)
      rw [show 3*(i+1)+0=k+1 by omega,a_mod,show (i+1)%3=(i%3+1)%3 by omega] at h
      exact h
    · have h := weights k i t (r+1) ht (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,a_mod] at h
      exact h
  have h4 : F k = H (i%3) r * F i := by
    have h := fullSum i r hr
    rw [hk,H_mod] at h
    exact h
  have h5 : F (k+1) = if r = 2 then F (i+1) else H (i%3) (r+1)*F i := by
    split
    · have h := fullSum (i+1) 0 (by decide)
      rw [show 3*(i+1)+0=k+1 by omega] at h
      simpa [H] using h
    · have h := fullSum i (r+1) (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,H_mod] at h
      exact h
  unfold st go
  simp only [show (3*k+t)/3=k by omega,show (3*k+t)%3=t by omega]
  rw [h1,h2,h3,h5,h4]

def delta (s : St) : R :=
  (s.p+s.b)*(s.e-s.d) - s.z*s.d
def test (s : St) : R := delta (go s 1)
lemma expand_test (k : ℕ) : test (st k) =
    P (3*k+1) (k+1)*F (k+1) - P (3*k+1) (k+2)*F k := by
  rw [test, ← st_go k 1 (by decide)]
  unfold delta st
  simp only [show (3*k+1)/3 = k by omega]
  have h (n j : ℕ) : P n (j+1) = P n j + W n j := sum_range_succ _ _
  rw [h _ (k+1),h _ k]
  ring

def Clear (s : St) : Prop :=
  s.p ≠ 0 ∧ s.b = 0 ∧ (s.r = 2 → s.z = 0)

instance (s : St) : Decidable (Clear s) := by unfold Clear; infer_instance

lemma times_nonzero (x y : R) (hx : x^6 = 1) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  apply hy
  calc y = 1*y := (one_mul y).symm
       _ = x^5*(x*y) := by rw [←hx,pow_succ,mul_assoc]
       _ = 0 := by rw [h,mul_zero]

lemma H_unit (n t : ℕ) : (H n t)^6 = 1 := by
  have h : ∀ x : R, (2+6*x)^6 = 1 ∧ (7+6*x)^6 = 1 := by decide
  unfold H
  split
  · exact one_pow _
  · split
    · exact (h n).1
    · exact (h n).2

lemma clear_go (s : St) (hs : Clear s) (t : ℕ) :
    Clear (go s t) ∧ (go s t).z = 0 := by
  have hz : (go s t).z = 0 := by
    by_cases h : s.r = 2
    · simp [go,h,hs.2.2 h]
    · simp [go,h,hs.2.1]
  refine ⟨⟨?_,?_,fun _ => hz⟩,hz⟩
  · simpa [go,hs.2.1] using times_nonzero _ _ (H_unit s.r t) hs.1
  · simp [go,hs.2.1]

lemma full_three (k : ℕ) : (3:R)*F k = 3*2^k := by
  have h : ∀ x : R, 3*x^5 = 3*x := by decide
  change 3*(∑ i ∈ range (k+1), C k i ^ 5) = _
  rw [mul_sum]
  simp only [h,←mul_sum,C,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

lemma diff_unit (k : ℕ) : (F (k+1)-F k)^6 = 1 := by
  have h : (3:R)*(F (k+1)-F k) = 3*2^k := by
    rw [mul_sub,full_three,full_three,pow_succ]; ring
  have hh : (3:R)*2^k ≠ 0 := by
    clear h
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,←mul_assoc,mul_comm]
      exact times_nonzero _ _ (by decide) ih
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ (h ▸ hh)

lemma clear_test (k : ℕ) (hs : Clear (st k)) : test (st k) ≠ 0 := by
  obtain ⟨⟨hp,hb,_⟩,hz⟩ := clear_go _ hs 1
  have h : (go (st k) 1).e - (go (st k) 1).d = F (k+1) - F k := by
    rw [←st_go _ _ (by decide)]
    simp only [st,show (3*k+1)/3=k by omega]
  unfold test delta
  rw [hb,hz,add_zero,zero_mul,sub_zero,h,mul_comm]
  exact times_nonzero _ _ (diff_unit k) hp

def active : List St :=
  [⟨1,1,1,7,0,2,7⟩, ⟨1,2,1,2,1,2,7⟩, ⟨2,2,0,1,5,7,2⟩,
   ⟨1,1,3,7,0,7,8⟩, ⟨1,2,2,5,7,7,8⟩, ⟨2,2,1,2,1,8,7⟩,
   ⟨1,1,1,7,0,2,1⟩, ⟨1,2,1,5,7,2,1⟩, ⟨2,2,2,5,7,1,8⟩,
   ⟨2,2,1,5,7,8,1⟩]

lemma base_go (s : St) (hs : s = st 1 ∨ s = st 2) (t : ℕ) (ht : t < 3) :
    Clear (go s t) ∨ go s t ∈ active := by
  rcases hs with rfl | rfl <;> interval_cases t <;> decide

lemma active_go (s : St) (hs : s ∈ active) (t : ℕ) (ht : t < 3) :
    Clear (go s t) ∨ go s t ∈ active := by
  interval_cases t <;> revert s <;> decide +kernel

lemma active_test (s : St) (hs : s ∈ active) : test s ≠ 0 := by
  revert s
  decide +kernel

lemma reach (k : ℕ) (hk : 3 ≤ k) : Clear (st k) ∨ st k ∈ active := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let n := k / 3
    let t := k % 3
    have ht : t < 3 := Nat.mod_lt _ (by decide)
    have h : st k = go (st n) t := by
      rw [← st_go _ _ ht, show 3*n+t=k by unfold n t; omega]
    rw [h]
    by_cases hn : n < 3
    · apply base_go _ _ _ ht
      rcases (show n=1 ∨ n=2 by unfold n at *; omega) with hn | hn
      · exact Or.inl (congrArg st hn)
      · exact Or.inr (congrArg st hn)
    rcases ih n (by unfold n; omega) (by omega) with hs | hs
    · exact Or.inl (clear_go _ hs t).1
    · exact active_go _ hs _ ht

lemma test_ne (k : ℕ) (hk : 1 ≤ k) (hne : k ≠ 2) : test (st k) ≠ 0 := by
  by_cases h : k=1
  · subst k; decide
  rcases reach k (by omega) with hc | hc
  · exact clear_test k hc
  · exact active_test _ hc

end GPBoundaryNine

theorem result : GPCase13.H1 := by
  intro k hk hne
  have h := GPBoundaryNine.test_ne k hk hne
  rw [GPBoundaryNine.expand_test, Ne, sub_eq_zero] at h
  exact h
end GPLocal0

-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from proofs/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H2.lean
namespace GPLocal1
/-!
# Strict descent at odd candidate indices

The analytic input is a positive semidefinite Toeplitz matrix of cosine moments.
It compares the integer and half-integer samples of the continuous interpolation
of the central binomial row. The comparison holds for every positive integral
power. A separate finite variance estimate supplies the strict margin needed
by the peak comparison.

This proof was developed for Byun and Poznanović, arXiv:2604.14639, conjecture
1.1(c), after studying Scott Schubr's edition 7 of 22 December 2026,
https://doi.org/10.5281/zenodo.25515287, on the location and entropy questions.
The moment argument and the finite estimates below are proved here from
Mathlib. There is no assumption about the behavior of Rényi entropy.
-/

namespace OddGP
open Finset Real intervalIntegral
noncomputable section

/-- Cosine moments on half of the nonnegative central period. -/
def K (n s : ℕ) : ℝ := ∫ x in (0 : ℝ)..π / 2, cos x ^ n * cos ((s : ℝ) * x)

lemma cos_ge {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) : 0 ≤ cos x :=
  cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩

lemma Kpos (n : ℕ) : 0 < K n 0 := by
  unfold K
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one]
  exact intervalIntegral_pos_of_pos_on ((continuous_cos.pow n).intervalIntegrable _ _)
    (fun x hx => pow_pos (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩) n)
    (by positivity)

lemma Krec (n s : ℕ) :
    ((n : ℝ) + s + 2) * K n (s + 2) = ((n : ℝ) - s) * K n s := by
  let F (x : ℝ) := 2 * (cos x ^ (n+1) * sin (((s : ℝ) + 1) * x))
  let G (x : ℝ) := ((n : ℝ) + s + 2) * (cos x ^ n * cos (((s : ℝ) + 2) * x))
    - ((n : ℝ) - s) * (cos x ^ n * cos ((s : ℝ) * x))
  have hd (x : ℝ) (_ : x ∈ Set.uIcc 0 (π/2)) : HasDerivAt F (G x) x := by
    have dh := ((((hasDerivAt_cos x).pow (n+1)).mul
       (((hasDerivAt_id' x).const_mul ((s:ℝ) + 1)).sin))).const_mul (2:ℝ)
    apply dh.congr_deriv
    simp only [G, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ]
    rw [show ((s:ℝ)+2)*x = ((s:ℝ)+1)*x + x by ring, cos_add,
      show (s:ℝ)*x = ((s:ℝ)+1)*x - x by ring, cos_sub]
    ring
  have hG : Continuous G := by unfold G; fun_prop
  have h := integral_eq_sub_of_hasDerivAt hd (hG.intervalIntegrable _ _)
  simp only [F, cos_pi_div_two, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero,
    sin_zero, sub_zero] at h
  unfold G at h
  rw [integral_sub, integral_const_mul, integral_const_mul] at h
  · unfold K
    push_cast
    exact sub_eq_zero.mp h
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma Kbase (n : ℕ) :
    ((n:ℝ) + 1) * (K n 0 - K n 1) ≤ (1/2:ℝ) * K n 0 := by
  let F (x : ℝ) := cos x ^ (n+1) * (sin x / (1 + cos x))
  let G (x : ℝ) := cos x ^ n * (cos x / (1 + cos x))
  let H (x : ℝ) := ((n : ℝ) + 1) * (cos x ^ n - cos x ^ n * cos x)
  have hpi : 0 ≤ π / 2 := by positivity
  have hcos (x : ℝ) (hx : x ∈ Set.uIcc 0 (π/2)) : 0 < 1 + cos x := by
    rw [Set.uIcc_of_le hpi] at hx
    linarith [cos_ge hx]
  have hd (x : ℝ) (hx : x ∈ Set.uIcc 0 (π/2)) :
      HasDerivAt F (G x - H x) x := by
    have hden := (hcos x hx).ne'
    have dh := ((hasDerivAt_cos x).pow (n+1)).mul
      ((hasDerivAt_sin x).div ((hasDerivAt_cos x).const_add 1) hden)
    apply dh.congr_deriv
    simp only [Pi.div_apply, G, H, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ]
    field_simp
    rw [show sin x ^ 2 = 1 - cos x ^ 2 by linarith [sin_sq_add_cos_sq x]]
    ring
  have hG : IntervalIntegrable G MeasureTheory.volume 0 (π/2) := by
    apply ContinuousOn.intervalIntegrable
    exact (continuous_cos.pow n).continuousOn.mul (continuous_cos.continuousOn.div
      ((continuous_const.add continuous_cos).continuousOn) (fun x hx => (hcos x hx).ne'))
  have hH : IntervalIntegrable H MeasureTheory.volume 0 (π/2) :=
    Continuous.intervalIntegrable (by unfold H; fun_prop) _ _
  have h := integral_eq_sub_of_hasDerivAt hd (hG.sub hH)
  rw [integral_sub hG hH] at h
  simp only [F, cos_pi_div_two, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero,
    sin_zero, zero_div, sub_zero] at h
  have hu : (∫ x in (0:ℝ)..π/2, G x) ≤ ∫ x in (0:ℝ)..π/2, (1/2:ℝ)*cos x^n := by
    refine integral_mono_on hpi hG (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro x hx
    have hx0 := cos_ge hx
    unfold G
    rw [mul_comm (1/2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0 n)
    exact (div_le_iff₀ (by linarith : 0 < 1+cos x)).2 (by linarith [cos_le_one x])
  rw [sub_eq_zero.mp h, integral_const_mul] at hu
  rw [integral_const_mul, integral_sub] at hu
  · simpa only [K, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, cos_zero, mul_one] using hu
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma cosdist (i j : ℕ) (x : ℝ) :
    cos ((Nat.dist i j : ℝ) * x) = cos ((i:ℝ)*x) * cos ((j:ℝ)*x) +
      sin ((i:ℝ)*x) * sin ((j:ℝ)*x) := by
  rcases le_total i j with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_mul, cos_sub]; ring
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, sub_mul, cos_sub]

/-- Schur powers via the sine and cosine components of each new layer. -/
lemma Kpsd (n l B : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range B, ∑ j ∈ range B, v i * v j * K n (Nat.dist i j) ^ l := by
  induction l generalizing v with
  | zero =>
    simp only [pow_zero, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  | succ l ih =>
    let F (i j : ℕ) (x : ℝ) := v i * v j * K n (Nat.dist i j) ^ l *
      (cos x ^ n * cos ((Nat.dist i j : ℝ) * x))
    have hswap : (∫ x in (0:ℝ)..π/2, ∑ i ∈ range B, ∑ j ∈ range B, F i j x)
        = ∑ i ∈ range B, ∑ j ∈ range B, v i * v j * K n (Nat.dist i j) ^ (l + 1) := by
      have hF (i j : ℕ) : Continuous (F i j) := by unfold F; fun_prop
      rw [intervalIntegral.integral_finsetSum (f := fun i x => ∑ j ∈ range B, F i j x)
        (fun i _ => (continuous_finsetSum _ (fun j _ => hF i j)).intervalIntegrable _ _)]
      refine sum_congr rfl (fun i hi => ?_)
      rw [intervalIntegral.integral_finsetSum (f := F i)
        (fun j _ => (hF i j).intervalIntegrable _ _)]
      refine sum_congr rfl (fun j hj => ?_)
      unfold F
      rw [integral_const_mul, pow_succ, ← mul_assoc]
      rfl
    rw [← hswap]
    apply integral_nonneg (by positivity)
    intro x hx
    let a (i : ℕ) := v i * cos ((i:ℝ)*x)
    let b (i : ℕ) := v i * sin ((i:ℝ)*x)
    refine (mul_nonneg (pow_nonneg (cos_ge hx) n) (add_nonneg (ih a) (ih b))).trans_eq ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl (fun i hi => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl (fun j hj => ?_)
    unfold F a b
    rw [cosdist]
    ring

def form (w : ℕ → ℝ) (B : ℕ) : ℝ :=
  ∑ i ∈ range B, ∑ j ∈ range B, w (Nat.dist i j)

def edge (w : ℕ → ℝ) (B : ℕ) : ℝ := w 0 + 2 * ∑ j ∈ range B, w (j + 1)

lemma form_succ (w : ℕ → ℝ) (B : ℕ) : form w (B+1) = form w B + edge w B := by
  have h : (∑ j ∈ range B, w (Nat.dist j B)) = ∑ j ∈ range B, w (j+1) := by
    rw [← sum_range_reflect (fun j => w (j + 1)) B]
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [Nat.dist_eq_sub_of_le hj.le, show B - 1 - j + 1 = B - j by omega]
  have h' : (∑ j ∈ range B, w (Nat.dist B j)) = ∑ j ∈ range B, w (j+1) := by
    simpa only [Nat.dist_comm B] using h
  unfold form edge
  rw [sum_range_succ]
  simp only [sum_range_succ, sum_add_distrib, h, h', Nat.dist_self]
  ring

lemma edge_succ (w : ℕ → ℝ) (B : ℕ) :
    edge w (B+1) = edge w B + 2*w (B+1) := by
  unfold edge
  rw [sum_range_succ]
  ring

/-- Four consecutive rows absorb the alternating tail of the moment sequence. -/
lemma edge_nonneg (w : ℕ → ℝ) (n : ℕ) (hp : ∀ B, 0 ≤ form w B)
    (htail : ∀ j : ℕ, let B := n+4*j
      w (B+1) ≤ 0 ∧ w (B+2) = 0 ∧ w (B+1) + w (B+3) ≤ 0 ∧ w (B+4) = 0) :
    0 ≤ edge w n := by
  have h (j : ℕ) : edge w (n+4*j) ≤ edge w n ∧
      form w (n+4*j) ≤ form w n + j*(4*edge w n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      let B := n + 4*j
      obtain ⟨h₁,h₂,h₃,h₄⟩ := htail j
      rw [show n + 4*(j+1) = B + 4 by unfold B; omega]
      change w (B+1) ≤ 0 at h₁
      change w (B+2) = 0 at h₂
      change w (B+1) + w (B+3) ≤ 0 at h₃
      change w (B+4) = 0 at h₄
      change edge w B ≤ edge w n ∧ form w B ≤ _ at ih
      push_cast
      simp only [form_succ, edge_succ]
      constructor <;> linarith [ih.1, ih.2]
  by_contra! hneg
  obtain ⟨j,hj⟩ := exists_nat_gt (form w n / (-(4*edge w n)))
  rw [div_lt_iff₀ (by linarith : 0 < -(4*edge w n))] at hj
  linarith [(h j).2, hp (n+4*j)]


lemma Kzero (n j : ℕ) : K n (n + 2 + 2*j) = 0 := by
  induction j with
  | zero =>
    have hf := Krec n n
    simp only [sub_self, zero_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_left (by positivity)
  | succ j ih =>
    rw [show n + 2 + 2 * (j+1) = n + 2 + 2*j + 2 by omega]
    have hf := Krec n (n+2+2*j)
    rw [ih, mul_zero] at hf
    exact (mul_eq_zero.mp hf).resolve_left (by positivity)

lemma Kbefore (n j : ℕ) (hj : 2*j ≤ n) : 0 ≤ K n (2*j+1) := by
  induction j with
  | zero =>
    change 0 ≤ K n 1
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
    nlinarith [Kbase n, Kpos n, Nat.cast_nonneg (α := ℝ) n]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+(↑(2*j+1):ℝ)+2)
    rw [mul_zero, Krec]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 2*j+1 ≤ n by omega)))
      (ih (by omega))

lemma Kafter (n s : ℕ) (hs : n ≤ s) (hp : 0 ≤ K n s) :
    K n (s+2) ≤ 0 ∧ -K n s ≤ K n (s+2) := by
  have hs' : (n:ℝ) ≤ s := by exact_mod_cast hs
  have hz : (0:ℝ) < n + (s:ℝ) + 2 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hz
    rw [Krec, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs') hp
  · apply le_of_mul_le_mul_left _ hz
    rw [Krec]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp]

lemma Ktail (h j : ℕ) : 0 ≤ K (2*h) (2*h+4*j+1) := by
  induction j with
  | zero =>
    rw [mul_zero, add_zero]
    exact Kbefore (2*h) h le_rfl
  | succ j ih =>
    let s := 2*h+4*j+1
    have h₁ : K (2*h) (s+2) ≤ 0 := (Kafter _ _ (by omega) ih).1
    rw [show 2*h+4*(j+1)+1 = s+2+2 by unfold s; omega]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (↑(2*h):ℝ) + (↑(s+2):ℝ) + 2)
    rw [mul_zero, Krec]
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (by exact_mod_cast (show 2*h ≤ s+2 by unfold s; omega))) h₁

def alt (n l s : ℕ) := (-1:ℝ)^s * K n s ^ l

lemma alt_even (n l s : ℕ) : alt n l (2*s) = K n (2*s) ^ l := by
  simp [alt, pow_mul]

lemma alt_odd (n l s : ℕ) : alt n l (2*s+1) = -K n (2*s+1) ^ l := by
  simp [alt, pow_succ, pow_mul]

lemma alt_form (n l B : ℕ) : 0 ≤ form (alt n l) B := by
  refine (Kpsd n l B (fun i => (-1:ℝ)^i)).trans_eq ?_
  unfold form alt
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  rw [← pow_add, neg_one_pow_eq_pow_mod_two (i+j),
    neg_one_pow_eq_pow_mod_two (Nat.dist i j)]
  have ha : (i+j)%2 = Nat.dist i j % 2 := by
    rcases le_total i j with h|h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega
  rw [ha]

lemma alt_edge (h l : ℕ) (hl : 0 < l) : 0 ≤ edge (alt (2*h) l) (2*h) := by
  apply edge_nonneg _ _ (alt_form _ _)
  intro j
  let B := 2*h + 4*j
  have hev (k : ℕ) : alt (2*h) l (B + 2 + 2*k) = 0 := by
    unfold alt
    rw [show B + 2 + 2*k = 2*h + 2 + 2*(2*j+k) by unfold B; omega, Kzero,
      zero_pow hl.ne', mul_zero]
  have ho (k : ℕ) : alt (2*h) l (B+2*k+1) = -K (2*h) (B+2*k+1)^l := by
    rw [show B + 2*k = 2*(h+2*j+k) by unfold B; omega, alt_odd]
  have hp : 0 ≤ K (2*h) (B+1) := Ktail h j
  have hs := Kafter (2*h) (B+1) (by unfold B; omega) hp
  have hs' := pow_le_pow_left₀ (abs_nonneg (K (2*h) (B+3)))
    (show |K (2*h) (B+3)| ≤ K (2*h) (B+1) from abs_le.mpr ⟨hs.2, hs.1.trans hp⟩) l
  rw [← abs_pow] at hs'
  refine ⟨?_, hev 0, ?_, hev 1⟩
  · change alt (2*h) l (B+2*0+1) ≤ 0
    rw [ho 0]
    exact neg_nonpos.mpr (pow_nonneg hp l)
  · change alt (2*h) l (B+2*0+1) + alt (2*h) l (B+2*1+1) ≤ 0
    rw [ho 0, ho 1]
    change -K (2*h) (B+1)^l + -K (2*h) (B+3)^l ≤ 0
    linarith [(abs_le.mp hs').1]

lemma edge_pairs (n l h : ℕ) :
    edge (alt n l) (2*h) =
      K n 0 ^ l + 2 * (∑ j ∈ range h, K n (2*(j+1)) ^ l) -
        2 * (∑ j ∈ range h, K n (2*j+1) ^ l) := by
  induction h with
  | zero => simp [edge, alt]
  | succ h ih =>
    rw [show 2*(h+1) = 2*h+1+1 by omega, edge_succ, edge_succ, ih,
      show 2*h+1+1 = 2*(h+1) by omega, alt_even, alt_odd, sum_range_succ,
      sum_range_succ]
    ring

lemma Fourier (h l : ℕ) (hl : 0 < l) :
    2 * (∑ j ∈ range h, K (2*h) (2*j+1) ^ l) ≤
      K (2*h) 0 ^ l + 2 * (∑ j ∈ range h, K (2*h) (2*(j+1)) ^ l) := by
  have h' := alt_edge h l hl
  rw [edge_pairs] at h'
  exact sub_nonneg.mp h'

def C (n k : ℕ) : ℝ := n.choose k

lemma Cpos {n k : ℕ} (hk : k ≤ n) : 0 < C n k := by
  unfold C
  exact_mod_cast Nat.choose_pos hk

lemma Cnonneg (n k : ℕ) : 0 ≤ C n k := Nat.cast_nonneg _

lemma Crec {n k : ℕ} (hk : k ≤ n) :
    ((k:ℝ) + 1) * C n (k+1) = ((n:ℝ) - k) * C n k := by
  have h := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
  unfold C
  rw [mul_comm, h, mul_comm]

lemma Csymm {n k : ℕ} (hk : k ≤ n) : C n (n-k) = C n k := by
  unfold C
  rw [Nat.choose_symm hk]

lemma Ccenter {h : ℕ} (hh : 0 < h) :
    C (2*h) h = 2*C (2*h-1) h := by
  have ha := Nat.choose_succ_left (2*h-1) h hh
  rw [Nat.sub_add_cancel (by omega)] at ha
  have hb : (2*h-1).choose (h-1) = (2*h-1).choose h := by
    rw [show h-1 = 2*h-1-h by omega]
    exact Nat.choose_symm (by omega)
  unfold C
  rw [ha, hb, Nat.cast_add]
  ring

def scale (h : ℕ) : ℝ := C (2*h) h / K (2*h) 0
def L (h s : ℕ) : ℝ := scale h * K (2*h) s

lemma scale_pos (h : ℕ) : 0 < scale h := div_pos (Cpos (by omega)) (Kpos _)

lemma Lzero (h : ℕ) : L h 0 = C (2*h) h :=
  div_mul_cancel₀ _ (Kpos _).ne'

lemma Lrec (h s : ℕ) :
    (2*(h:ℝ) + s + 2) * L h (s+2) = (2*(h:ℝ) - s) * L h s := by
  have hr := Krec (2*h) s
  push_cast at hr
  unfold L
  rw [mul_left_comm, hr, mul_left_comm]

lemma Lbase (h : ℕ) : (2*(h:ℝ)+1)*(L h 0 - L h 1) ≤ (1/2:ℝ)*L h 0 := by
  have h₀ := Kbase (2*h)
  push_cast at h₀
  unfold L
  rw [← mul_sub, mul_left_comm, mul_left_comm (1/2:ℝ)]
  exact mul_le_mul_of_nonneg_left h₀ (scale_pos h).le

lemma LFourier (h l : ℕ) (hl : 0 < l) :
    2 * (∑ j ∈ range h, L h (2*j+1) ^ l) ≤
      L h 0 ^ l + 2 * (∑ j ∈ range h, L h (2*(j+1)) ^ l) := by
  have hp := pow_nonneg (scale_pos h).le l
  have hu := mul_le_mul_of_nonneg_left (Fourier h l hl) hp
  simp only [L, mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm, mul_left_comm (2:ℝ), ← mul_add]
  exact hu

def B (h j : ℕ) := C (2*h-1) (h+j)

lemma Brec {h j : ℕ} (hj : j < h) :
    ((h:ℝ)+j+1)*B h (j+1) = ((h:ℝ)-j-1)*B h j := by
  have hc := Crec (n:=2*h-1) (k:=h+j) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ 2*h)] at hc
  push_cast at hc
  unfold B
  rw [← Nat.add_assoc, hc]
  ring

lemma Leven (h j : ℕ) (hj : j ≤ h) :
    L h (2*j) = C (2*h) (h+j) := by
  induction j with
  | zero => simpa using Lzero h
  | succ j ih =>
    have hf := Lrec h (2*j)
    have hc := Crec (n:=2*h) (k:=h+j) (by omega)
    push_cast at hf hc
    rw [ih (by omega)] at hf
    rw [show 2*(j+1) = 2*j + 2 by omega, ← Nat.add_assoc]
    apply mul_left_cancel₀ (by positivity : (2*(h:ℝ)+2*j+2) ≠ 0)
    linarith

def F (n s : ℝ) := (2*n-1)/n * (1+s^2/(2*n*(n+1)))

lemma Fbase (n : ℝ) (hn : 0 < n) :
    (n+1)*F n 1 ≤ 2*n+1 := by
  unfold F
  field_simp
  nlinarith

/-- Sharp cancellation in the comparison of successive half-integer samples. -/
lemma Fstep (n s : ℝ) (hn : 1 ≤ n) (hs : 0 ≤ s) :
    (n+s+2) * (n-s-1) * F n (s+2) ≤ (n-s) * (n+s+1) * F n s := by
  have hpos : 0 < n := by linarith
  have hx : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hpos.le
  have hcmp : (n+s+2) * (n-s-1) * (1 + (s+2)^2/(2*n*(n+1))) ≤
      (n-s) * (n+s+1) * (1 + s^2/(2*n*(n+1))) := by
    field_simp
    nlinarith [show 0 ≤ (2*s+2)*(s^2+2*(s+1)*(s+2)) by positivity]
  unfold F
  rw [mul_left_comm, mul_left_comm ((n-s)*(n+s+1))]
  exact mul_le_mul_of_nonneg_left hcmp hx

lemma Fnext {n s u v u' v' : ℝ} (hn : 1 ≤ n) (hs : 0 ≤ s) (he : s ≤ n) (hv : 0 ≤ v)
    (hu : (n+s+2)*u' = (n-s)*u) (hw : (n+s+1)*v' = (n-s-1)*v)
    (h : F n s * v ≤ u) : F n (s+2) * v' ≤ u' := by
  have hp : 0 < n := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+s+2)*(n+s+1))
  calc
    _ = (n+s+2)*F n (s+2) * ((n+s+1)*v') := by ring
    _ = (n+s+2)*(n-s-1)*F n (s+2) * v := by rw [hw]; ring
    _ ≤ (n-s)*(n+s+1)*F n s * v := mul_le_mul_of_nonneg_right (Fstep n s hn hs) hv
    _ = (n-s)*(n+s+1)*(F n s * v) := by ring
    _ ≤ (n-s)*(n+s+1)*u := mul_le_mul_of_nonneg_left h
      (mul_nonneg (sub_nonneg.mpr he) (by positivity))
    _ = (n+s+2)*(n+s+1)*u' := by rw [mul_comm (n-s), mul_assoc, ← hu]; ring

lemma Lodd {h j : ℕ} (hj : j < h) :
    F (2*(h:ℝ)) (2*j+1) * B h j ≤ L h (2*j+1) := by
  have hh : 0 < h := by omega
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  induction j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add]
    have h₀ := Lbase h
    rw [Lzero, Ccenter hh] at h₀
    unfold B
    rw [Nat.add_zero]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(h:ℝ)+1)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (Fbase (2*(h:ℝ)) (by positivity)) (Cnonneg _ _)).trans ?_
    linarith
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    push_cast
    rw [show 2*((j:ℝ)+1)+1 = 2*j+1+2 by ring]
    have hs : (j:ℝ)+1 ≤ h := by exact_mod_cast (show j+1 ≤ h by omega)
    have hr := Lrec h (2*j+1)
    push_cast at hr
    exact Fnext (by linarith) (by positivity) (by linarith)
      (show 0 ≤ B h j from Cnonneg _ _) hr (by linarith [Brec (show j<h by omega)])
      (ih (by omega))


lemma pair_power {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hv : 0 ≤ v)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a * (x^l - y^l) ≤ (l:ℝ)*v*(x^l + y^l) := by
  have hxy : y ≤ x := sub_nonneg.mp (by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_zero, h]
    positivity)
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : (x+y)*(x^l+y^l) ≤ 2*(x^(l+1)+y^(l+1)) := by
      have h' := mul_nonneg (sub_nonneg.mpr hxy)
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy l))
      rw [pow_succ, pow_succ]
      linarith only [h']
    have hi := mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)
    have he := congrArg (fun t : ℝ => t*(x^l+y^l)) h
    have hj := mul_le_mul_of_nonneg_left hp (show 0 ≤ ((l:ℝ)+1)*v by positivity)
    push_cast
    rw [pow_succ, pow_succ] at hj ⊢
    linarith only [hi,he,hj]

lemma sum_shift_zero (w f : ℕ → ℝ) (h : ℕ) (wh : w h = 0) (f0 : f 0 = 0) :
    (∑ j ∈ range h, f (j+1)*w (j+1)) = ∑ j ∈ range h, f j*w j := by
  have ha := sum_range_succ (fun j => f j*w j) h
  rw [sum_range_succ', f0, wh, mul_zero, zero_mul, add_zero, add_zero] at ha
  exact ha

/-- Summation by parts on the positive half of the odd row. -/
lemma variance (h l : ℕ) (hh : 0 < h) (hl : 0 < l) :
    max (l:ℝ) (2*(h:ℝ)-l) * (∑ j ∈ range h, B h j ^ l) ≤
      ∑ j ∈ range h, ((l:ℝ)*(2*j+1)^2) * B h j ^ l := by
  let w (j : ℕ) := B h j ^ l
  have hw (j : ℕ) : 0 ≤ w j := pow_nonneg (Cnonneg _ _) _
  have wh : w h = 0 := by
    simp only [w, B, C, Nat.choose_eq_zero_of_lt (by omega : 2*h-1 < h+h), Nat.cast_zero,
      zero_pow hl.ne']
  have h₁ := sum_shift_zero w (fun j => (j:ℝ)) h wh (by simp)
  have h₂ := sum_shift_zero w (fun j => (j:ℝ)^2) h wh (by simp)
  push_cast at h₁ h₂
  have hlocal (j : ℕ) (hj : j ∈ range h) :
      2*(h:ℝ)*w j - (l:ℝ)*w j - (l:ℝ)*(2*j+1)^2*w j ≤
        2*(h:ℝ)*(((j:ℝ)+1)*w (j+1) - (j:ℝ)*w j) +
        2*(l:ℝ)*(((j:ℝ)+1)^2*w (j+1) - (j:ℝ)^2*w j) := by
    rw [mem_range] at hj
    have hi := pair_power (show 0 ≤ B h j from Cnonneg _ _)
      (show 0 ≤ B h (j+1) from Cnonneg _ _) (show 0 < (h:ℝ) by positivity)
      (show 0 ≤ (j:ℝ)+1 by positivity) (by linarith [Brec hj]) l
    have hj' := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*((j:ℝ)+1) by positivity)
    unfold w
    linarith only [hj']
  have hs := Finset.sum_le_sum hlocal
  simp only [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, h₁, h₂, sub_self, mul_zero,
    add_zero] at hs
  change max (l:ℝ) (2*(h:ℝ)-l) * (∑ j ∈ range h, w j) ≤
    ∑ j ∈ range h, ((l:ℝ)*(2*j+1)^2)*w j
  rcases le_total (2*(h:ℝ) - l) l with he | he
  · rw [max_eq_left he, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right ?_ (hw j))
    exact le_mul_of_one_le_right (by positivity) (by nlinarith [(Nat.cast_nonneg (α:=ℝ) j)])
  · rw [max_eq_right he]
    linarith only [hs]

def D (n l : ℕ) : ℝ := ∑ i ∈ range (n+1), C n i ^ l

lemma Dodd (h l : ℕ) (hh : 0 < h) :
    D (2*h-1) l = 2 * (∑ j ∈ range h, B h j ^ l) := by
  unfold D B
  rw [show 2*h-1+1 = h+h by omega, Finset.sum_range_add,
    ← Finset.sum_range_reflect (fun i => C (2*h-1) i ^ l) h, two_mul (∑ j ∈ range h, C (2*h-1) (h+j) ^ l)]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  rw [mem_range] at hj
  rw [show h-1-j = 2*h-1-(h+j) by omega, Csymm (by omega : h+j ≤ 2*h-1)]

lemma Deven (h l : ℕ) :
    D (2*h) l = L h 0 ^ l + 2 * (∑ j ∈ range h, L h (2*(j+1)) ^ l) := by
  unfold D
  rw [show 2*h+1 = h+(h+1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ' (fun j => C (2*h) (h+j) ^ l) h,
    ← Finset.sum_range_reflect (fun i => C (2*h) i ^ l) h]
  have hf : (∑ j ∈ range h, C (2*h) (h-1-j) ^ l) =
      ∑ j ∈ range h, C (2*h) (h+(j+1)) ^ l := by
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [show h-1-j = 2*h-(h+(j+1)) by omega, Csymm (by omega : h+(j+1) ≤ 2*h)]
  have he : (∑ j ∈ range h, C (2*h) (h+(j+1)) ^ l) =
      ∑ j ∈ range h, L h (2*(j+1)) ^ l := by
    refine sum_congr rfl (fun j hj => ?_)
    rw [mem_range] at hj
    rw [Leven _ _ (by omega)]
  rw [hf, he, Nat.add_zero, Lzero]
  ring

lemma lift_one {n s b u : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hu : F n s * b ≤ u) (l : ℕ) :
    ((2*n-1)/n)^l * (b^l + ((l:ℝ)*s^2*b^l) / (2*n*(n+1))) ≤ u^l := by
  have hn' : 0 < n := by linarith
  have hα : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hn'.le
  have hβ : 0 ≤ s^2/(2*n*(n+1)) := by positivity
  have hf : 0 ≤ F n s := mul_nonneg hα (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hf hb) hu l)
  unfold F
  rw [mul_pow, mul_pow, mul_assoc (((2*n-1)/n)^l)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hα l)
  have hx := one_add_mul_le_pow (show -2 ≤ s^2/(2*n*(n+1)) by linarith) l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (pow_nonneg hb l))
  exact le_of_eq (by ring)

lemma lift_all (h l : ℕ) (hh : 0 < h) (hl : 0 < l) :
    let n := 2*(h:ℝ)
    ((2*n-1)/n)^l * (1 + max (l:ℝ) (n-l) / (2*n*(n+1))) *
      D (2*h-1) l ≤ D (2*h) l := by
  let n := 2*(h:ℝ)
  have hp : 1 ≤ n := by
    have : 1 ≤ (h:ℝ) := by exact_mod_cast hh
    unfold n
    linarith
  have hn : 0 < n := by linarith
  have ha : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hn.le
  have hd : 0 < 2*n*(n+1) := by positivity
  dsimp only
  rw [Deven, Dodd _ _ hh]
  refine le_trans ?_ (LFourier h l hl)
  have hs := Finset.sum_le_sum (s:=range h) (fun j hj =>
    lift_one hp (show 0 ≤ B h j from Cnonneg _ _) (Lodd (Finset.mem_range.mp hj)) l)
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_div] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  have hvar := variance h l hh hl
  have hg := div_le_div_of_nonneg_right hvar hd.le
  have hi := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 2*((2*n-1)/n)^l by positivity)
  unfold n at hi ⊢
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

theorem lower (r l : ℕ) (ho : Odd r) (hl : 0 < l) :
    ((2*(r:ℝ)+1)/((r:ℝ)+1))^l * (1 + max (l:ℝ) ((r:ℝ)+1-l) / (2*((r:ℝ)+1)*((r:ℝ)+2))) *
      (∑ i ∈ range (r+1), (r.choose i : ℝ)^l) ≤
      ∑ i ∈ range (r+2), ((r+1).choose i : ℝ)^l := by
  obtain ⟨j, rfl⟩ := ho
  have hu := lift_all (j+1) l (by omega) hl
  change _ * D (2*j+1) l ≤ D (2*j+1+1) l
  dsimp only at hu
  rw [show 2*(j+1)-1 = 2*j+1 by omega, show 2*(j+1) = 2*j+1+1 by omega] at hu
  push_cast at hu ⊢
  convert hu using 1
  ring_nf

/-- Exact partial sums for the two finite families, by descending factorials. -/
def tsum (m l : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tsum m l k + (m.descFactorial k / k.factorial) ^ l

lemma tsum_cast (m l k : ℕ) :
    (tsum m l k : ℝ) = ∑ i ∈ range k, (m.choose i : ℝ)^l := by
  induction k with
  | zero => simp [tsum]
  | succ k ih =>
    rw [tsum, Nat.cast_add, Nat.cast_pow, ih, Finset.sum_range_succ,
      ← Nat.choose_eq_descFactorial_div_factorial]

def finiteTest (r l : ℕ) :=
  tsum (3*r+1) l (r+2) * tsum r l (r+1) < tsum (3*r+1) l (r+1) * tsum (r+1) l (r+2)

set_option maxHeartbeats 600000 in
lemma small4 (r : ℕ) (ho : Odd r) (hr : r < 39) : finiteTest r 4 := by
  obtain ⟨j, rfl⟩ := ho
  have hj : j ≤ 18 := by omega
  interval_cases j <;> unfold finiteTest <;> decide +kernel

set_option maxHeartbeats 300000 in
lemma small5 (r : ℕ) (ho : Odd r) (hr : r < 15) : finiteTest r 5 := by
  obtain ⟨j, rfl⟩ := ho
  have hj : j ≤ 6 := by omega
  interval_cases j <;> unfold finiteTest <;> decide +kernel

def ratio (r : ℕ) : ℝ := (2*(r:ℝ)+1)/((r:ℝ)+1)

lemma ratio_ge (r : ℕ) : 1 ≤ ratio r := by
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α:=ℝ) r)]

lemma ratio_pos (r : ℕ) : 0 < ratio r := lt_of_lt_of_le zero_lt_one (ratio_ge _)

lemma exp_growth {l : ℕ} (hl : 6 ≤ l) {t : ℝ} (ht : 15/8 ≤ t) :
    7*(l:ℝ) ≤ t ^ l := by
  induction l, hl using Nat.le_induction with
  | base =>
    have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/8) ht 6
    norm_num at hg ⊢
    exact le_trans (by norm_num) hg
  | succ l hl ih =>
    have hl' : (6:ℝ) ≤ l := by exact_mod_cast hl
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    exact le_trans (by linarith)
      (mul_le_mul ih ht (by norm_num : (0:ℝ) ≤ 15/8) (by positivity))

lemma coeff6 {r l : ℕ} (hr : 1 ≤ r) (hl : 6 ≤ l) :
    3*(l:ℝ)*((r:ℝ)+2) <
      ratio r ^ l * (1-(1/2:ℝ)^l) * max (l:ℝ) ((r:ℝ)+1-l) := by
  have ha : 0 < (l:ℝ) := by positivity
  have hp : 0 ≤ ratio r := (ratio_pos r).le
  have hq : 63/64 ≤ 1-(1/2:ℝ)^l := by
    have hc := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl
    linarith
  by_cases hb : 7 ≤ r
  · have hr' : (7:ℝ) ≤ r := by exact_mod_cast hb
    have ht : (15:ℝ)/8 ≤ ratio r := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hk : ((r:ℝ)+1)/2 ≤ max (l:ℝ) ((r:ℝ)+1-l) := by
      linarith [le_max_left (l:ℝ) ((r:ℝ)+1-l), le_max_right (l:ℝ) ((r:ℝ)+1-l)]
    have hw := mul_le_mul (exp_growth hl ht) hq (by norm_num : (0:ℝ) ≤ 63/64)
      (pow_nonneg hp l)
    refine lt_of_lt_of_le ?_ (mul_le_mul hw hk (by positivity)
      (mul_nonneg (pow_nonneg hp _) (by linarith)))
    nlinarith [mul_pos ha (show (0:ℝ) < r - 6 by linarith)]
  · have hb' : r ≤ 6 := by omega
    have ht : 3*((r:ℝ)+2) < ratio r ^ 6 * (63/64) := by
      interval_cases r <;> norm_num [ratio]
    have hw := mul_le_mul (pow_le_pow_right₀ (ratio_ge r) hl) hq
      (by norm_num : (0:ℝ) ≤ 63/64) (pow_nonneg hp l)
    refine lt_of_lt_of_le ?_ (mul_le_mul hw (le_max_left (l:ℝ) ((r:ℝ)+1-l))
      ha.le (mul_nonneg (pow_nonneg hp _) (by linarith)))
    linarith only [mul_lt_mul_of_pos_right ht ha]

lemma coeff {r l : ℕ} (hr : 1 ≤ r)
    (he : (l = 4 ∧ 39 ≤ r) ∨ (l = 5 ∧ 15 ≤ r) ∨ 6 ≤ l) :
    3*(l:ℝ)*((r:ℝ)+2) <
      ratio r ^ l * (1-(1/2:ℝ)^l) * max (l:ℝ) ((r:ℝ)+1-l) := by
  rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · have hh : (39:ℝ) ≤ r := by exact_mod_cast h
    have ht : (79:ℝ)/40 ≤ ratio r := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 4)
      (by norm_num : (0:ℝ) ≤ 1-(1/2:ℝ)^4)
    norm_num only [Nat.cast_ofNat] at hq ⊢
    refine lt_of_lt_of_le ?_ (mul_le_mul hq (le_max_right (4:ℝ) ((r:ℝ)+1-4))
      (by linarith) (by linarith only [hq]))
    linarith
  · have hh : (15:ℝ) ≤ r := by exact_mod_cast h
    have ht : (31:ℝ)/16 ≤ ratio r := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 5)
      (by norm_num : (0:ℝ) ≤ 1-(1/2:ℝ)^5)
    norm_num only [Nat.cast_ofNat] at hq ⊢
    refine lt_of_lt_of_le ?_ (mul_le_mul hq (le_max_right (5:ℝ) ((r:ℝ)+1-5))
      (by linarith) (by linarith only [hq]))
    linarith
  · exact coeff6 hr h

/-- Ratio of the preceding binomial entry to the current one, with zero at index zero. -/
def back (r i : ℕ) : ℝ := (i:ℝ)/(3*(r:ℝ)+2-i)
def weight (r l i : ℕ) : ℝ := C (3*r+1) i ^ l
def prev (r l i : ℕ) : ℝ := back r i ^ l * weight r l i
def gap (r i : ℕ) : ℝ := (r:ℝ)+1-i

lemma weight_nonneg (r l i : ℕ) : 0 ≤ weight r l i := pow_nonneg (Cnonneg _ _) _

lemma gap_nonneg {r i : ℕ} (hi : i ≤ r) : 0 ≤ gap r i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  unfold gap
  linarith

lemma back_bounds {r i : ℕ} (hi : i ≤ r) : 0 ≤ back r i ∧ back r i ≤ 1/2 := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  unfold back
  exact ⟨by positivity, (div_le_iff₀ hd).2 (by linarith)⟩

lemma prev_succ {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    prev r l (i+1) = weight r l i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-(i+1) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hc := Crec (n:=3*r+1) (k:=i) (by omega)
  push_cast at hc
  unfold prev weight back
  rw [← mul_pow]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
  linarith only [hc]

lemma next_weight (r l : ℕ) : weight r l (r+1) = ratio r ^ l * weight r l r := by
  have hc := Crec (n:=3*r+1) (k:=r) (by omega)
  push_cast at hc
  unfold weight ratio
  rw [← mul_pow]
  congr 1
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [hc]

lemma loss {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    2*((r:ℝ)+1)*(1 - (ratio r * back r i)^l) ≤ 3*(l:ℝ)*gap r i := by
  have hx : 0 ≤ ratio r * back r i := mul_nonneg (ratio_pos _).le (back_bounds hi).1
  have hp := one_add_mul_le_pow (show -2 ≤ ratio r * back r i - 1 by linarith) l
  rw [show 1 + (ratio r * back r i - 1) = ratio r * back r i by ring] at hp
  have hy : 2*((r:ℝ)+1)*(1-ratio r * back r i) ≤ 3*gap r i := by
    have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
    have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hd' : 0 < (r:ℝ)*3+2-i := by linarith
    unfold ratio back gap
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1-i by linarith)
      (show 0 ≤ 3*((r:ℝ)-i)+2 by linarith)]
  have hi₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*((r:ℝ)+1) by positivity)
  have hi₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [hi₁,hi₂]

def total (r l : ℕ) := ∑ i ∈ range (r+1), weight r l i
def spread (r l : ℕ) := ∑ i ∈ range (r+1), gap r i * weight r l i

lemma total_pos (r l : ℕ) : 0 < total r l := by
  refine Finset.sum_pos' (fun i _ => weight_nonneg _ _ _) ⟨0, mem_range.mpr (by omega), ?_⟩
  simp [weight, C]

lemma shift_prev (r l : ℕ) (hl : 0 < l) (f : ℕ → ℝ) :
    (∑ i ∈ range (r+1), f i * prev r l i) =
    ∑ i ∈ range r, f (i+1) * weight r l i := by
  rw [sum_range_succ']
  have hz : prev r l 0 = 0 := by simp [prev, back, zero_pow hl.ne']
  rw [hz, mul_zero, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  rw [prev_succ (Finset.mem_range.mp hi).le]

lemma total_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), prev r l i) = total r l - weight r l r := by
  have ha := shift_prev r l hl (fun _ => 1)
  simp only [one_mul] at ha
  unfold total
  rw [ha, sum_range_succ, add_sub_cancel_right]

lemma spread_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), gap r i * prev r l i) = spread r l - total r l := by
  unfold total spread
  rw [shift_prev r l hl, ← sum_sub_distrib, sum_range_succ]
  have hz : gap r r = 1 := by unfold gap; ring
  rw [hz, one_mul, sub_self, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  unfold gap
  push_cast
  ring

/-- The weighted first moment is bounded by the exact geometric majorant. -/
lemma spread_le (r l : ℕ) (hl : 0 < l) :
    (1-(1/2:ℝ)^l) * spread r l ≤ total r l := by
  have he (i : ℕ) (hi : i ∈ range (r+1)) :
      gap r i * prev r l i ≤ (1/2:ℝ)^l * (gap r i * weight r l i) := by
    have hi' : i ≤ r := by simpa using hi
    have hp := pow_le_pow_left₀ (back_bounds hi').1 (back_bounds hi').2 l
    unfold prev
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hp (mul_nonneg (gap_nonneg hi') (weight_nonneg _ _ _))
  have hs := Finset.sum_le_sum he
  rw [spread_prev r l hl, ← Finset.mul_sum] at hs
  change spread r l - total r l ≤ (1/2:ℝ)^l * spread r l at hs
  linarith

lemma loss_sum (r l : ℕ) (hl : 0 < l) :
    2*((r:ℝ)+1)*(total r l + weight r l (r+1) - ratio r ^ l * total r l) ≤
      3*(l:ℝ)*spread r l := by
  have hloc (i : ℕ) (hi : i ∈ range (r+1)) :
      2*((r:ℝ)+1)*(weight r l i - ratio r ^ l * prev r l i) ≤
        3*(l:ℝ)*(gap r i * weight r l i) := by
    have hx := mul_le_mul_of_nonneg_right (loss (show i ≤ r by simpa using hi) l)
      (weight_nonneg r l i)
    rw [mul_pow] at hx
    unfold prev
    linarith only [hx]
  have hs := Finset.sum_le_sum hloc
  rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, total_prev r l hl,
    ← Finset.mul_sum] at hs
  rw [next_weight]
  change 2*((r:ℝ)+1)*(total r l - ratio r ^ l * (total r l - weight r l r)) ≤
    3*(l:ℝ)*spread r l at hs
  linarith only [hs]

lemma gain {a b t q k m s d w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hk : 0 ≤ k) (hs : 0 < s)
    (hc : k*b < t*q*m) (hw : q*w ≤ s)
    (hd : 2*a*(d - t*s) ≤ k*w) :
    d < t*(1+m/(2*a*b))*s := by
  have hx : 2*a*b*q*(d-t*s) < t*q*m*s := by
    calc
      _ = b*q*(2*a*(d-t*s)) := by ring
      _ ≤ b*q*(k*w) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = k*b*(q*w) := by ring
      _ ≤ k*b*s := mul_le_mul_of_nonneg_left hw (by positivity)
      _ < _ := mul_lt_mul_of_pos_right hc hs
  have hy : 2*a*b*(d-t*s) < t*m*s := by
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [hx]
  have hz := (lt_div_iff₀ (by positivity : 0 < 2*a*b)).mpr
    (show (d-t*s)*(2*a*b) < t*m*s by linarith only [hy])
  calc
    d = (d-t*s) + t*s := by ring
    _ < (t*m*s)/(2*a*b) + t*s := by linarith only [hz]
    _ = t*(1+m/(2*a*b))*s := by ring

lemma upper_all (r l : ℕ) (hr : 1 ≤ r)
    (he : (l = 4 ∧ 39 ≤ r) ∨ (l = 5 ∧ 15 ≤ r) ∨ 6 ≤ l) :
    total r l + weight r l (r+1) <
      ratio r ^ l * (1 + max (l:ℝ) ((r:ℝ)+1-l) / (2*((r:ℝ)+1)*((r:ℝ)+2))) *
      total r l := by
  have hl : 0 < l := by omega
  have hq : 0 < 1-(1/2:ℝ)^l := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hl.ne')
  exact gain (by positivity) (by positivity) hq (by positivity) (total_pos _ _)
    (coeff hr he) (spread_le r l hl) (loss_sum r l hl)

lemma upper (r l : ℕ) (hr : 1 ≤ r)
    (he : (l = 4 ∧ 39 ≤ r) ∨ (l = 5 ∧ 15 ≤ r) ∨ 6 ≤ l) :
    (∑ i ∈ range (r+2), ((3*r+1).choose i : ℝ)^l) <
      ((2*(r:ℝ)+1)/((r:ℝ)+1))^l * (1 + max (l:ℝ) ((r:ℝ)+1-l) / (2*((r:ℝ)+1)*((r:ℝ)+2))) *
      (∑ i ∈ range (r+1), ((3*r+1).choose i : ℝ)^l) := by
  rw [sum_range_succ]
  exact upper_all r l hr he

lemma cmp {a b c d t : ℝ} (h₁ : b < t*a) (h₂ : t*c ≤ d) (ha : 0 ≤ a) (hc : 0 < c) :
    b*c < a*d := by
  calc
    _ < t*a*c := mul_lt_mul_of_pos_right h₁ hc
    _ = a*(t*c) := by ring
    _ ≤ a*d := mul_le_mul_of_nonneg_left h₂ ha

/-- The next sequence value is strictly smaller whenever the index is odd. -/
theorem odd_strict (l r : ℕ) (hl : 4 ≤ l) (hr : 1 ≤ r) (ho : Odd r) :
    (∑ i ∈ range (r+2), (3*r+1).choose i ^ l) * (∑ i ∈ range (r+1), r.choose i ^ l) <
      (∑ i ∈ range (r+1), (3*r+1).choose i ^ l) * (∑ i ∈ range (r+2), (r+1).choose i ^ l) := by
  suffices h : (∑ i ∈ range (r+2), ((3*r+1).choose i : ℝ)^l) *
      (∑ i ∈ range (r+1), (r.choose i : ℝ)^l) <
      (∑ i ∈ range (r+1), ((3*r+1).choose i : ℝ)^l) *
      (∑ i ∈ range (r+2), ((r+1).choose i : ℝ)^l) by exact_mod_cast h
  by_cases he : ((l = 4 ∧ 39 ≤ r) ∨ (l = 5 ∧ 15 ≤ r) ∨ 6 ≤ l)
  · refine cmp (upper r l hr he) (lower r l ho (by omega)) ?_ ?_
    · exact sum_nonneg (fun i _ => by positivity)
    · exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  · have htest : finiteTest r l := by
      rcases (show l = 4 ∨ l = 5 by omega) with rfl | rfl
      · exact small4 r ho (by omega)
      · exact small5 r ho (by omega)
    unfold finiteTest at htest
    have ht := (Nat.cast_lt (α := ℝ)).mpr htest
    simpa only [Nat.cast_mul, tsum_cast] using ht

end
end OddGP

theorem result : GPCase13.H2 := OddGP.odd_strict
end GPLocal1

-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from proofs/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H3.R1.H1.lean
namespace GPLocal2
/-!
# Ternary prefix constraints on all remaining odd exponents

The Pascal block calculation and the prefix-state construction generalize
our mod-nine proof of the fifth-power branch H1 in PR #363007.
Here both the seventh power and the cube are needed. The new feature
is lifting an exact signed zero to every odd exponent, even when the
initial congruence gives no information modulo nine.
-/

open Finset

namespace OddTernary

abbrev R := ZMod 9

def C (n i : ℕ) : R := n.choose i
lemma pas (n i : ℕ) : C (n+1) (i+1) = C n i + C n (i+1) := by
  simp only [C,Nat.choose_succ_succ',Nat.cast_add]
lemma cz (n : ℕ) : C n 0 = 1 := by simp [C]
lemma cedge (n i : ℕ) : C n i * ((n:R)-i) = C n (i+1) * (i+1:R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.add_one_mul_choose_eq n i)
  simp only [Nat.choose_succ_succ',Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  unfold C
  linear_combination h
lemma triple (n i : ℕ) :
    C (n+3) (i+3) = C n i + 3*C n (i+1) + 3*C n (i+2) + C n (i+3) := by
  change C (n+1+1+1) (i+1+1+1) = _
  simp only [pas]
  ring
lemma nine : (9:R) = 0 := by decide
lemma block0 (n i : ℕ) :
    C (3*n) (3*i) = C n i ∧
    C (3*n) (3*i+1) = 3*((n:R)-i)*C n i ∧
    C (3*n) (3*i+2) = 3*((n:R)-i)*C n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [C]
    | succ i =>
      have h : ∀ j : ℕ, 0 < j → C 0 j = 0 := fun j hj => by
        simp [C,Nat.choose_eq_zero_of_lt hj]
      rw [mul_zero,h _ (by omega),h (i+1) (by omega),h _ (by omega),h _ (by omega)]
      simp
  | succ n ih =>
    rw [Nat.mul_succ]
    cases i with
    | zero =>
      obtain ⟨_,h1,h2⟩ := ih 0
      rw [mul_zero, Nat.cast_zero, sub_zero, Nat.cast_succ, cz, cz]
      simp only [mul_zero,Nat.cast_zero,sub_zero,cz] at h1 h2
      have hl (m : ℕ) : C (m+3) 1 = 3 + C m 1 := by
        change C (m+1+1+1) (0+1) = _
        simp only [pas,cz]
        ring
      have hr (m : ℕ) : C (m+3) 2 = 3 + 3 * C m 1 + C m 2 := by
        change C (m+1+1+1) (0+1+1) = _
        simp only [pas,cz]
        ring
      rw [hl,hr,h1,h2]
      exact ⟨rfl, by ring, by linear_combination (n:R)*nine⟩
    | succ i =>
      obtain ⟨ha,hb,hc⟩ := ih i
      obtain ⟨hd,he,hf⟩ := ih (i+1)
      rw [Nat.mul_succ] at hd he hf ⊢
      have tt (j : ℕ) : C (3*n+3) (3*i+3+j) =
          C (3*n) (3*i+j) + 3*C (3*n) (3*i+j+1) +
          3*C (3*n) (3*i+j+2) + C (3*n) (3*i+3+j) := by
        rw [show 3*i+3+j = 3*i+j+3 from by omega, triple]
      rw [tt 0,tt 1,tt 2]
      simp only [Nat.add_zero, show 3*i+1+1 = 3*i+2 by omega,
        show 3*i+2+1 = 3*i+3 by omega,
        show 3*i+2+2 = 3*i+3+1 by omega]
      rw [ha,hb,hc,hd,he,hf,pas,Nat.cast_succ,Nat.cast_succ]
      refine ⟨?_,?_,?_⟩
      · linear_combination (2*((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-(i+1))*C n (i+1))*nine

lemma block1 (n i : ℕ) :
    C (3*n+1) (3*i) = (1+3*(i:R))*C n i ∧
    C (3*n+1) (3*i+1) = (1+3*((n:R)-i))*C n i ∧
    C (3*n+1) (3*i+2) = 6*((n:R)-i)*C n i := by
  obtain ⟨a,b,c⟩ := block0 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1) (3*j+2+1) = _
      rw [pas, (block0 n j).2.2, a, Nat.cast_succ]
      linear_combination 3 * cedge n j
  · rw [pas,a,b]; ring
  · change C (3*n+1) (3*i+1+1) = _
    rw [pas,b,c]; ring
lemma block2 (n i : ℕ) :
    C (3*n+2) (3*i) = C n i ∧
    C (3*n+2) (3*i+1) = (2+3*(n:R))*C n i ∧
    C (3*n+2) (3*i+2) = C n i := by
  obtain ⟨a,b,c⟩ := block1 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1+1) (3*j+2+1) = _
      rw [pas, (block1 n j).2.2, a, Nat.cast_succ]
      linear_combination 6 * cedge n j + ((j+1:R)*C n (j+1))*nine
  · change C (3*n+1+1) (3*i+1) = _
    rw [pas,a,b]; ring
  · change C (3*n+1+1) (3*i+1+1) = _
    rw [pas,b,c]
    linear_combination (((n:R)-i)*C n i)*nine

def expn (q : Bool) : ℕ := if q then 7 else 3
def alpha (q : Bool) : R := if q then 3 else 0
def beta (q : Bool) : R := if q then 2 else 8

variable (q : Bool)

def W (n i : ℕ) := C n i ^ expn q
def P (n i : ℕ) := ∑ j ∈ range i, W q n j
def F (n : ℕ) := P q n (n+1)
def a (m i t s : ℕ) : R :=
  if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 0 then 1+alpha q*(i:R) else if s = 1 then 1+alpha q*((m:R)-i) else 0)
  else if s = 1 then beta q+alpha q*(m:R) else 1
def H (m t : ℕ) : R := if t = 0 then 1 else if t = 1 then 2+alpha q*(m:R) else 2+beta q+alpha q*(m:R)
def L (m i t r : ℕ) : R :=
  if r = 0 then 0 else if r = 1 then a q m i t 0 else a q m i t 0 + a q m i t 1

lemma six_mod (n : ℕ) : alpha q*(n:R) = alpha q*((n%3:ℕ):R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.mod_add_div n 3)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  cases q
  · simp [alpha]
  · change 3*(n:R) = 3*((n%3:ℕ):R)
    linear_combination (-3)*h + ((n/3:ℕ):R)*nine

lemma a_mod (m i t s : ℕ) : a q m i t s = a q (m%3) (i%3) t s := by
  simp only [a,mul_sub,six_mod q m,six_mod q i]

lemma H_mod (m t : ℕ) : H q m t = H q (m%3) t := by
  simp only [H,six_mod q m]

lemma L_mod (m i t s : ℕ) : L q m i t s = L q (m%3) (i%3) t s := by
  simp only [L, a_mod q m i]

lemma weights (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    W q (3*n+t) (3*i+s) = a q n i t s * W q n i := by
  have aux : ∀ x : R, (3*x)^(expn q) = 0 ∧ (6*x)^(expn q) = 0 ∧
      (1+3*x)^(expn q) = 1+alpha q*x ∧ (2+3*x)^(expn q) = beta q+alpha q*x := by cases q <;> decide
  obtain ⟨ha,hb,hc⟩ := block0 n i
  obtain ⟨hd,he,hf⟩ := block1 n i
  obtain ⟨hg,hh,hi⟩ := block2 n i
  interval_cases t <;> interval_cases s <;>
    simp only [W, Nat.add_zero, ha, hb, hc, hd, he, hf, hg, hh, hi, mul_pow, a,
      (aux ((n:R)-i)).1,(aux ((n:R)-i)).2.1,(aux (i:R)).2.2.1,
      (aux ((n:R)-i)).2.2.1,(aux (n:R)).2.2.2] <;> simp

lemma rowsum (n m t : ℕ) (ht : t < 3) :
    P q (3*n+t) (3*m) = H q n t * P q n m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [Nat.mul_succ,show 3*m+3 = 3*m+1+1+1 from rfl]
    have h : a q n m t 0 + a q n m t 1 + a q n m t 2 = H q n t := by
      interval_cases t <;> simp [a,H] <;> ring
    unfold P at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show W q (3*n+t) (3*m) = _ from weights q n m t 0 ht (by decide),
        weights q n m t 1 ht (by decide),show W q (3*n+t) (3*m+1+1) = _ from
          weights q n m t 2 ht (by decide)]
    linear_combination W q n m * h

lemma partialSum (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    P q (3*n+t) (3*i+r) = H q n t * P q n i + L q n i t r * W q n i := by
  have e (m j : ℕ) : P q m (j+1) = P q m j + W q m j := sum_range_succ _ _
  have w : W q (3*n+t) (3*i) = a q n i t 0 * W q n i := weights q n i t 0 ht (by decide)
  interval_cases r
  · simp [rowsum q n i t ht,L]
  · rw [e,rowsum q n i t ht,w]; simp [L]
  · change P q _ (3*i+1+1) = _
    rw [e,e,rowsum q n i t ht,w,weights q n i t 1 ht (by decide)]
    simp [L]; ring

lemma fullSum (n t : ℕ) (ht : t < 3) : F q (3*n+t) = H q n t * F q n := by
  have h : P q (3*n+t) (3*n+t+1) = P q (3*n+t) (3*(n+1)) := by
    let m := 3*n+t
    have hh (j : ℕ) (hj : m < j) : P q m (j+1) = P q m j := by
      cases q <;> simp [P,sum_range_succ,W,C,Nat.choose_eq_zero_of_lt hj,expn]
    have tail (j : ℕ) (hj : m+1 ≤ j) : P q m (m+1) = P q m j := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact ih.trans (hh j hj).symm
    exact tail _ (by unfold m; omega)
  exact h.trans (rowsum q n (n+1) t ht)

structure St where
  i : ℕ
  r : ℕ
  p : R
  b : R
  z : R
  d : R
  e : R
  deriving DecidableEq

def st (k : ℕ) : St :=
  ⟨k/3%3,k%3,P q k (k/3),W q k (k/3),W q k (k/3+1),F q (k/3),F q (k/3+1)⟩

def go (s : St) (t : ℕ) : St :=
  ⟨s.r,t,H q s.r t*s.p + L q s.r s.i t s.r*s.b,
   a q s.r s.i t s.r*s.b,
   if s.r = 2 then a q s.r ((s.i+1)%3) t 0*s.z else a q s.r s.i t (s.r+1)*s.b,
   H q s.i s.r*s.d, if s.r = 2 then s.e else H q s.i (s.r+1)*s.d⟩

lemma st_go (k t : ℕ) (ht : t < 3) : st q (3*k+t) = go q (st q k) t := by
  let i := k/3
  let r := k%3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hk : 3*i+r = k := by unfold i r; omega
  have h1 : P q (3*k+t) k = H q r t * P q k i + L q r (i%3) t r * W q k i := by
    have h := partialSum q k i t r ht hr
    rw [hk, H_mod, L_mod] at h
    exact h
  have h2 : W q (3*k+t) k = a q r (i%3) t r * W q k i := by
    have h := weights q k i t r ht hr
    rw [hk,a_mod] at h
    exact h
  have h3 : W q (3*k+t) (k+1) =
      if r = 2 then a q r ((i%3+1)%3) t 0*W q k (i+1) else a q r (i%3) t (r+1)*W q k i := by
    split
    · have h := weights q k (i+1) t 0 ht (by decide)
      rw [show 3*(i+1)+0=k+1 by omega,a_mod,show (i+1)%3=(i%3+1)%3 by omega] at h
      exact h
    · have h := weights q k i t (r+1) ht (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,a_mod] at h
      exact h
  have h4 : F q k = H q (i%3) r * F q i := by
    have h := fullSum q i r hr
    rw [hk,H_mod] at h
    exact h
  have h5 : F q (k+1) = if r = 2 then F q (i+1) else H q (i%3) (r+1)*F q i := by
    split
    · have h := fullSum q (i+1) 0 (by decide)
      rw [show 3*(i+1)+0=k+1 by omega] at h
      simpa [H] using h
    · have h := fullSum q i (r+1) (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,H_mod] at h
      exact h
  unfold st go
  simp only [show (3*k+t)/3=k by omega,show (3*k+t)%3=t by omega]
  rw [h1,h2,h3,h5,h4]

def delta (s : St) : R :=
  (s.p+s.b)*(s.e-s.d) - s.z*s.d
def test (s : St) : R := delta (go q s 1)
lemma expand_test (k : ℕ) : test q (st q k) =
    P q (3*k+1) (k+1)*F q (k+1) - P q (3*k+1) (k+2)*F q k := by
  rw [test, ← st_go q k 1 (by decide)]
  unfold delta st
  simp only [show (3*k+1)/3 = k by omega]
  have h (n j : ℕ) : P q n (j+1) = P q n j + W q n j := sum_range_succ _ _
  rw [h _ (k+1),h _ k]
  ring

def Clear (s : St) : Prop :=
  s.p ≠ 0 ∧ s.b = 0 ∧ (s.r = 2 → s.z = 0)

instance (s : St) : Decidable (Clear s) := by unfold Clear; infer_instance

lemma times_nonzero (x y : R) (hx : x^6 = 1) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  apply hy
  calc y = 1*y := (one_mul y).symm
       _ = x^5*(x*y) := by rw [←hx,pow_succ,mul_assoc]
       _ = 0 := by rw [h,mul_zero]

lemma H_unit (n t : ℕ) : (H q n t)^6 = 1 := by
  have h : ∀ x : R, (2+alpha q*x)^6 = 1 ∧ (2+beta q+alpha q*x)^6 = 1 := by cases q <;> decide
  unfold H
  split
  · exact one_pow _
  · split
    · exact (h n).1
    · exact (h n).2

lemma clear_go (s : St) (hs : Clear s) (t : ℕ) :
    Clear (go q s t) ∧ (go q s t).z = 0 := by
  have hz : (go q s t).z = 0 := by
    by_cases h : s.r = 2
    · simp [go,h,hs.2.2 h]
    · simp [go,h,hs.2.1]
  refine ⟨⟨?_,?_,fun _ => hz⟩,hz⟩
  · simpa [go,hs.2.1] using times_nonzero _ _ (H_unit q s.r t) hs.1
  · simp [go,hs.2.1]

lemma full_three (k : ℕ) : (3:R)*F q k = 3*2^k := by
  have h : ∀ x : R, 3*x^(expn q) = 3*x := by cases q <;> decide
  change 3*(∑ i ∈ range (k+1), C k i ^ (expn q)) = _
  rw [mul_sum]
  simp only [h,←mul_sum,C,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

lemma diff_unit (k : ℕ) : (F q (k+1)-F q k)^6 = 1 := by
  have h : (3:R)*(F q (k+1)-F q k) = 3*2^k := by
    rw [mul_sub,full_three,full_three,pow_succ]; ring
  have hh : (3:R)*2^k ≠ 0 := by
    clear h
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,←mul_assoc,mul_comm]
      exact times_nonzero _ _ (by decide) ih
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ (h ▸ hh)

lemma clear_test (k : ℕ) (hs : Clear (st q k)) : test q (st q k) ≠ 0 := by
  obtain ⟨⟨hp,hb,_⟩,hz⟩ := clear_go q _ hs 1
  have h : (go q (st q k) 1).e - (go q (st q k) 1).d = F q (k+1) - F q k := by
    rw [←st_go q _ _ (by decide)]
    simp only [st,show (3*k+1)/3=k by omega]
  unfold test delta
  rw [hb,hz,add_zero,zero_mul,sub_zero,h,mul_comm]
  exact times_nonzero _ _ (diff_unit q k) hp

end OddTernary

open Finset
namespace OddTernary

def heads (q : Bool) : List (ℕ × St) :=
  if q then
    [⟨1,⟨0,1,0,1,1,1,2⟩⟩,
     ⟨2,⟨1,1,1,4,0,2,4⟩⟩,
     ⟨3,⟨1,1,3,4,0,1,5⟩⟩,
     ⟨4,⟨1,1,4,4,0,5,7⟩⟩,
     ⟨5,⟨1,1,0,4,0,7,8⟩⟩,
     ⟨0,⟨1,1,7,4,0,8,4⟩⟩,
     ⟨1,⟨1,1,6,4,0,4,2⟩⟩,
     ⟨2,⟨1,1,1,4,0,2,1⟩⟩]
  else
    [⟨1,⟨0,1,0,1,1,1,2⟩⟩,
     ⟨2,⟨1,1,1,1,0,2,1⟩⟩,
     ⟨3,⟨1,1,3,1,0,4,2⟩⟩,
     ⟨4,⟨1,1,7,1,0,8,4⟩⟩,
     ⟨5,⟨1,1,6,1,0,7,8⟩⟩,
     ⟨0,⟨1,1,4,1,0,5,7⟩⟩,
     ⟨1,⟨1,1,0,1,0,1,5⟩⟩]

def active (q : Bool) : List St :=
  if q then
    [⟨0,2,0,1,2,1,2⟩,
     ⟨1,2,1,5,1,2,4⟩,
     ⟨1,2,2,2,4,1,5⟩,
     ⟨1,2,5,2,4,7,8⟩,
     ⟨1,2,4,2,4,8,4⟩,
     ⟨1,2,8,2,4,4,2⟩,
     ⟨1,2,1,2,4,2,1⟩,
     ⟨2,2,0,1,2,4,2⟩,
     ⟨2,2,1,5,1,5,4⟩,
     ⟨2,2,2,2,4,7,5⟩,
     ⟨2,2,5,2,4,4,8⟩,
     ⟨2,2,4,2,4,2,4⟩,
     ⟨2,2,8,2,4,1,2⟩,
     ⟨2,2,1,2,4,5,1⟩]
  else
    [⟨0,2,0,1,8,1,2⟩,
     ⟨1,2,2,8,1,4,2⟩,
     ⟨1,2,4,8,1,8,4⟩,
     ⟨1,2,8,8,1,7,8⟩,
     ⟨1,2,7,8,1,5,7⟩,
     ⟨1,2,5,8,1,1,5⟩,
     ⟨2,2,0,1,8,1,2⟩,
     ⟨2,2,2,8,1,4,2⟩,
     ⟨2,2,4,8,1,8,4⟩,
     ⟨2,2,8,8,1,7,8⟩,
     ⟨2,2,7,8,1,5,7⟩,
     ⟨2,2,5,8,1,1,5⟩]

def target (q : Bool) : ℕ := if q then 3 else 1

lemma head_go (q : Bool) (x : ℕ × St) (hx : x ∈ heads q) :
    Clear (go q x.2 0) ∧ (((x.1+1)%6,go q x.2 1) ∈ heads q) ∧
    (go q x.2 2 ∈ active q ∨ x.1 = target q) ∧ test q x.2 ≠ 0 := by
  cases q <;> revert x <;> decide +kernel

lemma active_go (q : Bool) (s : St) (hs : s ∈ active q) (t : ℕ) (ht : t < 3) :
    Clear (go q s t) ∨ go q s t ∈ active q := by
  cases q <;> interval_cases t <;> revert s <;> decide +kernel

lemma active_test (q : Bool) (s : St) (hs : s ∈ active q) : test q s ≠ 0 := by
  cases q <;> revert s <;> decide +kernel

/-- The ternary expansion of k starts with s ones followed by a two. -/
def front (s k : ℕ) : Prop :=
  ∃ u d : ℕ, 2*u+1=3^s ∧ (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d

lemma front_step {s k t : ℕ} (h : front s k) (ht : t < 3) : front s (3*k+t) := by
  obtain ⟨u,d,hu,hl,hr⟩ := h
  refine ⟨u,d+1,hu,?_,?_⟩ <;> rw [pow_succ, ← mul_assoc] <;> omega

def reaches (q : Bool) (k : ℕ) : Prop :=
  Clear (st q k) ∨ st q k ∈ active q ∨
    (∃ s : ℕ, 2*k+1=3^s ∧ (s%6, st q k) ∈ heads q) ∨
    (∃ s : ℕ, s%6=target q ∧ front s k)

lemma reaches_step (q : Bool) {k t : ℕ} (hk : reaches q k) (ht : t < 3) :
    reaches q (3*k+t) := by
  unfold reaches
  rw [st_go q k t ht]
  rcases hk with hc|ha|⟨s,hs,hp⟩|⟨s,hs,hp⟩
  · exact Or.inl (clear_go q _ hc t).1
  · exact (active_go q _ ha _ ht).imp_right Or.inl
  · obtain ⟨h₀,h₁,h₂,_⟩ := head_go q (s%6, st q k) hp
    interval_cases t
    · exact Or.inl h₀
    · refine Or.inr (Or.inr (Or.inl ⟨s+1,?_,?_⟩))
      · rw [pow_succ, ← hs]
        omega
      · rw [show (s+1)%6 = (s%6+1)%6 by omega]
        exact h₁
    · rcases h₂ with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨s,h,k,0,hs,by simp,by simp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s,hs,front_step hp ht⟩))

lemma reach (q : Bool) (k : ℕ) (hk : 1 ≤ k) : reaches q k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 3
    · interval_cases k
      · exact Or.inr (Or.inr (Or.inl ⟨1,by decide,by cases q <;> decide⟩))
      · exact Or.inr (Or.inl (by cases q <;> decide))
    have h' := reaches_step q (ih (k/3) (by omega) (by omega))
      (show k%3 < 3 by omega)
    rwa [show 3*(k/3)+k%3=k by omega] at h'

lemma test_zero (q : Bool) (k : ℕ) (hk : 1 ≤ k) (h : test q (st q k) = 0) :
    ∃ s : ℕ, s%6=target q ∧ front s k := by
  rcases reach q k hk with hc|ha|⟨s,hs,hp⟩|h'
  · exact False.elim (clear_test q k hc h)
  · exact False.elim (active_test q _ ha h)
  · exact False.elim ((head_go q (s%6, st q k) hp).2.2.2 h)
  · exact h'

/-- Signed projection of a binomial coefficient, retaining its exact integer
sum, as well as a mod-nine representative for derivative information. -/
def chi (x : R) : ℤ := if x^3 = 1 then 1 else if x^3 = -1 then -1 else 0
lemma chi_mul (x y : R) : chi (x*y) = chi x * chi y := by
  revert x y
  decide
lemma chi_pow (x : R) : chi (x^7) = chi x := by revert x; decide

def V (n i : ℕ) : ℤ := chi (C n i)
def T (n i : ℕ) : ℤ := ∑ j ∈ range i, V n j
def digit (t s : ℕ) : ℤ := if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 2 then 0 else 1)
  else if s = 1 then -1 else 1
def fullDigit (t : ℕ) : ℤ := if t = 1 then 2 else 1
def before (t r : ℕ) : ℤ :=
  if r = 0 then 0 else if r = 1 then digit t 0 else digit t 0 + digit t 1
lemma weight_sign (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    V (3*n+t) (3*i+s) = digit t s * V n i := by
  have hw := weights true n i t s ht hs
  have hh := congrArg chi hw
  rw [chi_mul] at hh
  simp only [W, expn, if_true, chi_pow] at hh
  have ha : chi (a true n i t s) = digit t s := by
    rw [a_mod]
    generalize hn : n%3 = u
    generalize hi : i%3 = v
    have hu : u < 3 := by omega
    have hv : v < 3 := by omega
    interval_cases u <;> interval_cases v <;> interval_cases t <;> interval_cases s <;> decide
  rw [ha] at hh
  exact hh

lemma sign_group (n m t : ℕ) (ht : t < 3) :
    T (3*n+t) (3*m) = fullDigit t * T n m := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    rw [Nat.mul_succ, show 3*m+3 = 3*m+1+1+1 by omega]
    have h : digit t 0 + digit t 1 + digit t 2 = fullDigit t := by
      interval_cases t <;> decide
    unfold T at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show V (3*n+t) (3*m) = _ from weight_sign n m t 0 ht (by decide),
        weight_sign n m t 1 ht (by decide),show V (3*n+t) (3*m+1+1) = _ from
          weight_sign n m t 2 ht (by decide)]
    linear_combination V n m * h

lemma sign_partial (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    T (3*n+t) (3*i+r) = fullDigit t * T n i + before t r * V n i := by
  have e (m j : ℕ) : T m (j+1) = T m j + V m j := sum_range_succ _ _
  have w : V (3*n+t) (3*i) = digit t 0 * V n i := weight_sign n i t 0 ht (by decide)
  interval_cases r
  · simp [sign_group n i t ht,before]
  · rw [e,sign_group n i t ht,w]; simp [before]
  · change T _ (3*i+1+1) = _
    rw [e,e,sign_group n i t ht,w,weight_sign n i t 1 ht (by decide)]
    simp [before]; ring

lemma sign_go (k t : ℕ) (ht : t < 3) :
    T (3*k+t) ((3*k+t)/3) = fullDigit t * T k (k/3) + before t (k%3) * V k (k/3) ∧
    V (3*k+t) ((3*k+t)/3) = digit t (k%3) * V k (k/3) := by
  rw [show (3*k+t)/3=k by omega]
  have h := sign_partial k (k/3) t (k%3) ht (by omega)
  have h' := weight_sign k (k/3) t (k%3) ht (by omega)
  rw [show 3*(k/3)+k%3=k by omega] at h h'
  exact ⟨h,h'⟩

end OddTernary

open Finset
namespace OddTernary

/-- States beginning with a single ternary one followed only by twos. -/
def Strip (k : ℕ) : Prop := Odd k ∧ k%3=2 ∧ (st true k).p=1 ∧
  (st true k).b=5 ∧ T k (k/3)=1 ∧ V k (k/3) = -1

/-- After the first incompatible digit, the signed sum vanishes exactly
but the seventh power prefix is nonzero modulo nine. -/
def Vanish (k : ℕ) : Prop := Clear (st true k) ∧ T k (k/3)=0 ∧ V k (k/3)=0

lemma strip_mod (s : St) (hi : s.i < 3) (hr : s.r=2) (hp : s.p=1) (hb : s.b=5) :
    Clear (go true s 0) ∧ Clear (go true s 1) ∧
    (go true s 2).p=1 ∧ (go true s 2).b=5 := by
  simp only [Clear, go, hr, hp, hb]
  generalize s.i = i at hi ⊢
  generalize s.z = z
  interval_cases i <;> revert z <;> decide

lemma strip_step {k t : ℕ} (h : Strip k) (ht : t < 3) :
    Strip (3*k+t) ∨ Vanish (3*k+t) := by
  obtain ⟨ho,hr,hp,hb,hT,hV⟩ := h
  have hv := sign_go k t ht
  rw [hr,hT,hV] at hv
  obtain ⟨h₀,h₁,h₂,h₃⟩ := strip_mod (st true k) (Nat.mod_lt _ (by decide)) hr hp hb
  interval_cases t
  · right
    refine ⟨?_,?_,?_⟩
    · rw [st_go _ _ _ (by decide)]
      exact h₀
    · exact hv.1.trans (by decide)
    · exact hv.2.trans (by decide)
  · right
    refine ⟨?_,?_,?_⟩
    · rw [st_go _ _ _ (by decide)]
      exact h₁
    · exact hv.1.trans (by decide)
    · exact hv.2.trans (by decide)
  · left
    unfold Strip
    rw [st_go _ _ _ (by decide)]
    obtain ⟨j,hj⟩ := ho
    exact ⟨⟨3*j+2,by omega⟩,by omega,h₂,h₃,hv.1.trans (by decide),hv.2.trans (by decide)⟩

lemma vanish_step {k t : ℕ} (h : Vanish k) (ht : t < 3) : Vanish (3*k+t) := by
  obtain ⟨hc,hT,hV⟩ := h
  have hv := sign_go k t ht
  simp only [hT,hV,mul_zero,add_zero] at hv
  exact ⟨by rw [st_go _ _ _ ht]; exact (clear_go true _ hc t).1, hv⟩

lemma strip_range (d k : ℕ) (hl : 5*3^d ≤ k) (hr : k < 6*3^d) : Strip k ∨ Vanish k := by
  induction d generalizing k with
  | zero =>
    have : k=5 := by norm_num at hl hr; omega
    subst k
    left
    exact ⟨⟨2,by decide⟩,by decide,by decide,by decide,by decide,by decide⟩
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at hl hr
    have h := ih (k/3) (by omega) (by omega)
    rw [show k = 3*(k/3)+k%3 by omega]
    rcases h with h|h
    · exact strip_step h (by omega)
    · exact Or.inr (vanish_step h (by omega))

lemma vanish_of_prefix {k : ℕ} (he : Even k) (hf : front 1 k) : Vanish k := by
  obtain ⟨u,d,hu,hl,hr⟩ := hf
  have : u=1 := by norm_num at hu; omega
  subst u
  exact (strip_range d k hl hr).resolve_left (fun hs => (Nat.not_even_iff_odd.mpr hs.1) he)

lemma vanish_data {k : ℕ} (hv : Vanish k) :
    T (3*k+1) (k+1) = 0 ∧ P true (3*k+1) (k+1) ≠ 0 ∧
      W true (3*k+1) (k+1)=0 := by
  obtain ⟨hc,hT,hV⟩ := hv
  have ht := (vanish_step (k:=k) (t:=1) ⟨hc,hT,hV⟩ (by decide)).2
  rw [show (3*k+1)/3=k by omega] at ht
  have ha := clear_go true _ hc 1
  rw [← st_go _ _ _ (by decide)] at ha
  simp only [Clear,st,show (3*k+1)/3=k by omega] at ha
  rw [show T (3*k+1) (k+1) = T (3*k+1) k + V (3*k+1) k from sum_range_succ _ _,
    ht.1, ht.2, add_zero, show P true (3*k+1) (k+1) =
      P true (3*k+1) k + W true (3*k+1) k from sum_range_succ _ _, ha.1.2.1, add_zero]
  exact ⟨rfl,ha.1.1,ha.2⟩

lemma chi_fact (x : R) :
    (chi x = 0 ∧ 3*x = 0) ∨
    ((chi x)^2 = 1 ∧ x^7 = x ∧ 3*(x^7-(chi x:R)) = 0 ∧
       (x^7-(chi x:R))*(x^2-1) = 0 ∧
       (chi x:R)*(x^2-1) = 2*(x^7-(chi x:R))) := by
  revert x
  decide

lemma unit_base {x : R} (hs : (chi x)^2=1) {u : ℕ} (hu : Odd u) :
    x^u = (chi x:R) + u*(x^7-(chi x:R)) := by
  obtain ⟨j,rfl⟩ := hu
  rcases chi_fact x with hz|⟨_,hx,_,hm,ha⟩
  · simp [hz.1] at hs
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, ih, Nat.cast_add (2*j+1) 2, Nat.cast_ofNat]
    linear_combination ha + (↑(2*j+1):R)*hm

lemma unit_lift (x : ℤ) {u : ℕ} (hu : Odd u) (v : ℕ) (hs : (chi (x:R))^2 = 1) :
    ∃ b : ℤ, x^(3^v*u) = chi (x:R) + (3:ℤ)^v *
      ((u:ℤ)*(x^7-chi (x:R))+9*b) := by
  have hd : (3:ℤ) ∣ x^7-chi (x:R) := by
    have hz : (9:ℤ) ∣ 3*(x^7-chi (x:R)) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rcases chi_fact (x:R) with ht|ht
      · simp [ht.1] at hs
      exact ht.2.2.1
    omega
  induction v with
  | zero =>
    have hz : (9:ℤ) ∣ x^u - (chi (x:R) + (u:ℤ)*(x^7-chi (x:R))) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (unit_base hs hu)
    obtain ⟨b,hb⟩ := hz
    refine ⟨b,?_⟩
    simp only [pow_zero, one_mul]
    linarith only [hb]
  | succ v ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := hd
    let w := (u:ℤ)*d+3*b
    refine ⟨b + chi (x:R)*(3:ℤ)^v*w^2 + ((3:ℤ)^v)^2*w^3,?_⟩
    rw [show 3^(v+1)*u = 3^v*u*3 by rw [pow_succ]; ring, pow_mul, hb, hd, pow_succ (3:ℤ)]
    unfold w
    linear_combination (chi (x:R)+9*(3:ℤ)^v*((u:ℤ)*d+3*b))*hs

lemma lift_size {l : ℕ} (hl : 4 ≤ l) (v : ℕ) (hv : 3^v ∣ l) :
    v+2 ≤ l := by
  by_cases hz : v = 0
  · omega
  have hv' : 1 ≤ v := by omega
  have hp : ∀ n : ℕ, 1 ≤ n → n+2 ≤ 3^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  exact le_trans (hp v hv') (Nat.le_of_dvd (by omega) hv)

/-- With l=3^v u, only the signed coefficient and its mod-nine first-order
term survive modulo 3^(v+2). The witness records the exact discarded multiple. -/
lemma full_lift (x : ℤ) {u v : ℕ} (hu : Odd u) (hl : 4 ≤ 3^v*u) :
    ∃ b : ℤ, x^(3^v*u) = chi (x:R) + (3:ℤ)^v *
      ((u:ℤ)*(x^7-chi (x:R))+9*b) := by
  rcases chi_fact (x:R) with ⟨hz,hx⟩|hs
  · have hd : (3:ℤ) ∣ x := by
      have h9 : (9:ℤ) ∣ 3*x := by
        rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact hx
      omega
    have hv := lift_size hl v (dvd_mul_right _ _)
    obtain ⟨a,ha⟩ : (3:ℤ)^(v+2) ∣ x^(3^v*u) :=
      (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hd _)
    obtain ⟨b,hb⟩ : (3:ℤ)^2 ∣ x^7 :=
      (pow_dvd_pow _ (by decide : 2 ≤ (7:ℕ))).trans (pow_dvd_pow_of_dvd hd _)
    refine ⟨a-(u:ℤ)*b,?_⟩
    rw [hz,ha,hb,pow_add]
    ring
  · exact unit_lift x hu v hs.1

def J (n j l : ℕ) : ℤ := ∑ i ∈ range j, (n.choose i : ℤ)^l
def Tie (l k : ℕ) : Prop :=
  J (3*k+1) (k+1) l * J (k+1) (k+2) l = J (3*k+1) (k+2) l * J k (k+1) l

lemma liftJ (n j : ℕ) {u v : ℕ} (hu : Odd u) (hl : 4 ≤ 3^v*u) :
    ∃ b : ℤ, J n j (3^v*u) = T n j + (3:ℤ)^v *
      ((u:ℤ)*(J n j 7 - T n j)+9*b) := by
  induction j with
  | zero => exact ⟨0,by simp [J,T]⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := full_lift (n.choose j : ℤ) hu hl
    unfold J T at hb ⊢
    simp only [V,C,Int.cast_natCast] at hb hd ⊢
    refine ⟨b+d,?_⟩
    simp only [sum_range_succ,hb,hd]
    ring

lemma exp_mod (q : Bool) (l : ℕ) (hl : 4 ≤ l) (hm : l%6=(expn q)%6) (x : R) :
    x^l = x^(expn q) := by
  have he : ∃ d : ℕ, l = expn q + 6*d := by
    cases q
    · simp [expn] at hm ⊢; exact ⟨l/6,by omega⟩
    · simp [expn] at hm ⊢; exact ⟨l/6-1,by omega⟩
  obtain ⟨d,rfl⟩ := he
  clear hl hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show expn q + 6*(d+1) = expn q + 6*d+6 by omega,pow_add,ih,←pow_add]
    exact (show ∀ q : Bool, ∀ y : R, y^(expn q+6)=y^(expn q) by decide) q x

lemma J_mod (q : Bool) {l : ℕ} (hl : 4 ≤ l) (hm : l%6=(expn q)%6) (n j : ℕ) :
    (J n j l : R) = P q n j := by
  simp only [J,P,W,C,Int.cast_sum,Int.cast_pow,Int.cast_natCast,exp_mod q l hl hm]

lemma J7_mod (n j : ℕ) : (J n j 7 : R) = P true n j := J_mod true (by decide) (by decide) n j

lemma tie_front (q : Bool) {l k : ℕ} (hl : 4 ≤ l) (hk : 1 ≤ k)
    (hm : l%6=(expn q)%6) (h : Tie l k) :
    ∃ s : ℕ, s%6=target q ∧ front s k := by
  apply test_zero q k hk
  rw [expand_test, sub_eq_zero]
  unfold Tie at h
  have h' := congrArg (fun a : ℤ => (a:R)) h
  simp only [Int.cast_mul,J_mod q hl hm] at h'
  exact h'

lemma unit_mod {u : ℕ} (hu : ¬3 ∣ u) : (u:R)^6 = 1 := by
  have ht : (3:R)*(u:R) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=3) (R:=R), ← Nat.cast_mul,
      Ne, ZMod.natCast_eq_zero_iff]
    change ¬ (9:ℕ) ∣ 3*u
    rintro ⟨j,hj⟩
    exact hu ⟨j,by omega⟩
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ ht

lemma no_front_one {l k : ℕ} (hl : 4 ≤ l) (hm : l%6=3) (he : Even k)
    (hf : front 1 k) (h : Tie l k) : False := by
  obtain ⟨hT,hP,hW⟩ := vanish_data (vanish_of_prefix he hf)
  obtain ⟨v,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=l) (by omega) 3 (by decide)
  have ho : Odd u := by
    by_contra h'
    have he' := Nat.not_odd_iff_even.mp h'
    have he'' := he'.mul_left (3^v)
    obtain ⟨j,hj⟩ := he''
    omega
  obtain ⟨a,ha⟩ := liftJ (3*k+1) (k+1) ho hl
  have hT' : T (3*k+1) (k+2) = 0 := by
    have hw : V (3*k+1) (k+1) = 0 := by
      have hz := congrArg chi hW
      simp only [W,expn,if_true,chi_pow] at hz
      exact hz.trans (by decide)
    rw [show T (3*k+1) (k+2) = T (3*k+1) (k+1) + V (3*k+1) (k+1)
      from sum_range_succ _ _,hT,hw,add_zero]
  obtain ⟨b,hb⟩ := liftJ (3*k+1) (k+2) ho hl
  rw [hT,zero_add,sub_zero] at ha
  rw [hT',zero_add,sub_zero] at hb
  unfold Tie at h
  rw [ha,hb,mul_assoc,mul_assoc] at h
  have hc := mul_left_cancel₀ (by positivity : (3:ℤ)^v ≠ 0) h
  have hd := congrArg (fun x : ℤ => (x:R)) hc
  have hm' : (3^v*u)%6=(expn false)%6 := hm
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,nine,
    zero_mul,add_zero,J7_mod,J_mod false hl hm'] at hd
  have hp : P true (3*k+1) (k+2) = P true (3*k+1) (k+1) := by
    rw [show P true (3*k+1) (k+2)=P true (3*k+1) (k+1)+W true (3*k+1) (k+1)
      from sum_range_succ _ _,hW,add_zero]
  rw [hp] at hd
  have hi := times_nonzero _ _ (unit_mod hu) hP
  apply times_nonzero _ _ (diff_unit false k) hi
  unfold F
  rw [sub_mul, mul_comm _ ((u:R)*_), mul_comm (P false k (k+1)), sub_eq_zero]
  exact hd

/-- A tie in either residual odd-power class requires the indicated initial
ternary run of ones and a two. In binary notation no restriction is imposed. -/
theorem necessary (l k : ℕ) (hl : 4 ≤ l) (hk : 2 ≤ k) (he : Even k)
    (ho : Odd l) (h5 : l%6 ≠ 5)
    (ht : (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
      (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) *
        (∑ i ∈ range (k+1), (k.choose i)^l)) :
    ∃ s u d : ℕ, 3 ≤ s ∧ s%6 + l%6 = 4 ∧ 2*u+1 = 3^s ∧
      (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d := by
  have h : Tie l k := by
    unfold Tie J
    exact_mod_cast ht
  obtain ⟨j,hj⟩ := ho
  rcases (show l%6=1 ∨ l%6=3 by omega) with h1|h3
  · obtain ⟨s,hs,u,d,hu,hl',hr⟩ :=
      tie_front true hl (by omega : 1 ≤ k) (by simpa [expn] using h1) h
    change s%6=3 at hs
    exact ⟨s,u,d,by omega,by omega,hu,hl',hr⟩
  · obtain ⟨s,hs,hf⟩ :=
      tie_front false hl (by omega : 1 ≤ k) (by simpa [expn] using h3) h
    change s%6=1 at hs
    have hs' : s ≠ 1 := by
      rintro rfl
      exact no_front_one hl h3 he hf h
    obtain ⟨u,d,hu,hl',hr⟩ := hf
    exact ⟨s,u,d,by omega,by omega,hu,hl',hr⟩

end OddTernary

theorem result : GPCase12.H1 := OddTernary.necessary
end GPLocal2

-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from proofs/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H3.R1.H2.lean
namespace GPLocal3
/-!
# All even powers at even indices for the unit-weight boundary

For Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c), m=3k+1.
The proof treats every even k ≥ 2 and every even exponent l ≥ 4.

Part I. A binary prefix theorem. Motivated by the binary-row discussion in
Scott Schubr, edition 8, section 7 (https://doi.org/10.5281/zenodo.25612362).
The basic comparison here is a four-position determinant. Splitting a
dyadic block in two then controls both its exact order and the change
induced by a shift of a high bit. The argument applies to arbitrary
nonempty prefixes of length less than 2^l, even for consecutive ones.
For a complete row of length k+1 the order is its binary digit sum.
An additional mod-four comparison for the next prefix uses Pascal's
identity. This rules out equality when k+1 < 2^l.

Part II. On the complementary range the complete row ratio is strictly
larger than the prefix ratio. The prior result and its authorship are
described at the beginning of that part. Only standard axioms are used.
-/

open Finset
namespace BinaryPeak

lemma cancelOdd {x y c n : ℕ} (hc : Odd c)
    (h : c*x ≡ c*y [MOD 2^n]) : x ≡ y [MOD 2^n] :=
  Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr hc).pow_left n) h

lemma strip_dvd {x i v d : ℕ} (hi : 0 < i) (hlt : i < 2^(v+1))
    (h : 2^(v+d) ∣ i*x) : 2^d ∣ x := by
  induction v generalizing i with
  | zero =>
    have h1 : i=1 := by norm_num at hlt; omega
    simpa [h1] using h
  | succ v ih =>
    rcases Nat.even_or_odd i with he | ho
    · obtain ⟨j,rfl⟩ := he
      apply ih (i:=j) (by omega)
      · rw [pow_succ] at hlt; omega
      · rw [show v+1+d=v+d+1 by omega,pow_succ',←two_mul,mul_assoc] at h
        exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2:ℕ)) h)
    · have hd : 2^d ∣ i*x := (pow_dvd_pow _ (show d ≤ v+1+d by omega)).trans h
      exact ((Nat.coprime_two_left.mpr ho).pow_left d).dvd_of_dvd_mul_left hd

lemma half_dvd (u i : ℕ) (hi : 0 < i) : 2^u ∣ i * (2^u).choose i := by
  cases i with
  | zero => omega
  | succ i =>
    have hu : 2^u-1+1 = 2^u := Nat.sub_add_cancel (Nat.two_pow_pos u)
    have h := Nat.add_one_mul_choose_eq (2^u-1) i
    rw [hu] at h
    rw [mul_comm,← h]
    exact dvd_mul_right _ _

lemma edge_dvd {u v : ℕ} (hv : v≤u) : 2^(u-v) ∣ (2^u).choose (2^v) := by
  apply strip_dvd (i:=2^v) (v:=v) (by positivity)
  · rw [pow_succ]
    have := Nat.two_pow_pos v
    omega
  · rw [Nat.add_sub_of_le hv]
    exact half_dvd _ _ (by positivity)

lemma middle_dvd {u v i : ℕ} (hv : v < u) (hi : 0 < i) (ht : i < 2^v) :
    2^(u-v+1) ∣ (2^u).choose i := by
  cases v with
  | zero => norm_num at ht; omega
  | succ v =>
    apply strip_dvd (v:=v) hi ht
    rw [show v+(u-(v+1)+1)=u by omega]
    exact half_dvd _ _ hi

lemma vand {u v : ℕ} (hv : v < u) (a : ℕ) :
    (a+2^u).choose (2^v) ≡ a.choose (2^v)+(2^u).choose (2^v) [MOD 2^(u-v+1)] := by
  rw [add_comm a, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j : ℕ => Nat.choose (2^u) i * Nat.choose a j) (2^v)]
  have hh : 0 < (2:ℕ)^v := by positivity
  let f : ℕ → ℕ := fun i => (2^u).choose i * a.choose (2^v-i)
  change (∑ i ∈ range (2^v+1), f i) ≡ _ [MOD _]
  rw [sum_range_succ,show (∑ i ∈ range (2^v), f i) =
    (∑ i ∈ range (2^v-1),f (i+1))+f 0 by simpa [Nat.sub_add_cancel hh] using sum_range_succ' f (2^v-1)]
  have hd : 2^(u-v+1) ∣ ∑ i ∈ range (2^v-1), f (i+1) := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (middle_dvd hv (by omega) (by rw [mem_range] at hi; omega)) _
  have e : f 0 = a.choose (2^v) := by simp [f]
  have g : f (2^v) = (2^u).choose (2^v) := by simp [f]
  rw [e,g,add_assoc]
  exact Nat.add_modEq_right_iff.mpr hd


end BinaryPeak

open Finset
namespace BinaryPeak

lemma shift_lemma {u v p q : ℕ} (hv : v < u) (hp : Odd p) (hq : Odd q) :
    (p + (2^u).choose (2^v)) * (q + (2^u).choose (2^v)) ≡ p*q [MOD 2^(u-v+1)] := by
  let T := (2^u).choose (2^v)
  have ht : 2^(u-v) ∣ T := edge_dvd hv.le
  have ht' : 2 ∣ T := dvd_trans (dvd_pow_self _ (by omega : u-v ≠ 0)) ht
  have he : 2 ∣ p+q+T := dvd_add (even_iff_two_dvd.mp (hp.add_odd hq)) ht'
  change (p+T)*(q+T) ≡ p*q [MOD _]
  rw [show (p+T)*(q+T)=T*(p+q+T)+p*q by ring]
  exact Nat.add_modEq_right_iff.mpr (by rw [pow_succ]; exact mul_dvd_mul ht he)

lemma gain {x y n l : ℕ} (hx : Odd x) (hy : Odd y) (hl : Even l)
    (h : x ≡ y [MOD 2^n]) : x^l ≡ y^l [MOD 2^(n+1)] := by
  obtain ⟨i,rfl⟩ := hl
  rw [← two_mul,pow_mul,pow_mul]
  apply Nat.ModEq.pow
  have he : 2 ∣ x+y := even_iff_two_dvd.mp (hx.add_odd hy)
  rw [Nat.modEq_iff_dvd,pow_succ]
  push_cast
  rw [sq_sub_sq,add_comm (y:ℤ),mul_comm ((x:ℤ)+y)]
  exact mul_dvd_mul (by simpa using Nat.ModEq.dvd h) (by exact_mod_cast he)

lemma pair (m J V : ℕ) :
    m.choose (J+V) * (J+V).choose V = m.choose J * (m-J).choose V := by
  have h := Nat.choose_mul (n:=m) (k:=J+V) (s:=J) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  rwa [← Nat.choose_symm (show V ≤ J+V by omega),Nat.add_sub_cancel] 

lemma det {m J u v : ℕ} (hv : v<u)
    (hm : J+2^u ≤ m) (hp : Odd ((J+2^v).choose (2^v)))
    (hq : Odd ((m-(J+2^u)).choose (2^v))) :
    m.choose (J+2^u+2^v) * m.choose J ≡
      m.choose (J+2^v) * m.choose (J+2^u) [MOD 2^(u-v+1)] := by
  let p := (J+2^v).choose (2^v)
  let q := (m-(J+2^u)).choose (2^v)
  let P := (J+2^u+2^v).choose (2^v)
  let Q := (m-J).choose (2^v)
  have hPQ : P*Q ≡ p*q [MOD 2^(u-v+1)] := by
    have hh := (vand hv (J+2^v)).mul (vand hv (m-(J+2^u)))
    rw [show J+2^v+2^u = J+2^u+2^v by omega,show m-(J+2^u)+2^u=m-J by rw [← Nat.sub_sub]; exact Nat.sub_add_cancel (by omega)] at hh
    exact hh.trans (shift_lemma hv hp hq)
  apply cancelOdd (hp.mul hq)
  change p*q * _ ≡ p*q * _ [MOD _]
  refine ((hPQ.mul_right _).symm).trans ?_
  have eb : m.choose (J+2^u+2^v)*P=m.choose (J+2^u)*q := pair m (J+2^u) (2^v)
  have ea : m.choose (J+2^v)*p=m.choose J*Q := pair m J (2^v)
  apply congrArg (fun x => x % (2^(u-v+1)))
  calc
    _ = m.choose (J+2^u+2^v)*P*(m.choose J*Q) := by ring
    _ = _ := by rw [eb,←ea]; ring

end BinaryPeak

open Finset
namespace BinaryPeak

abbrev good (m i : ℕ) := m.choose i % 2 = 1

lemma okZero (m : ℕ) : good m 0 := by simp [good]
lemma goodOdd {m i : ℕ} : good m i ↔ Odd (m.choose i) := Nat.odd_iff.symm
lemma goodLe {m i : ℕ} (h : good m i) : i ≤ m := by
  by_contra! e
  simp [good,Nat.choose_eq_zero_of_lt e] at h

lemma lowBit (m i : ℕ) : good m i ↔ i%2 ≤ m%2 ∧ good (m/2) (i/2) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=m) (k:=i) (p:=2)
  unfold good
  rw [show m.choose i%2 = _ from h]
  rcases Nat.mod_two_eq_zero_or_one m with hm|hm <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi|hi <;> simp [hm,hi]

lemma lowAdd {m J j t : ℕ} (hj : j < 2^t) (ha : 2^t ∣ J) :
    good m (J+j) ↔ good m J ∧ good m j := by
  induction t generalizing m J j with
  | zero =>
    have : j=0 := by norm_num at hj; omega
    rw [this,add_zero,and_iff_left (okZero m)]
  | succ t ih =>
    rw [pow_succ'] at ha hj
    obtain ⟨a,rfl⟩ := ha
    rw [mul_assoc]
    have h1 := ih (m:=m/2) (J:=2^t*a) (j:=j/2) (by omega) (dvd_mul_right _ _)
    rw [lowBit,lowBit m (2*(2^t*a)),lowBit m j,
        show (2 * (2^t * a) + j) / 2 = 2^t*a+j/2 by omega,h1,
        show 2*(2^t*a)/2=2^t*a by omega,
        show (2 * (2^t * a) + j) % 2=j%2 by omega,
        show 2*(2^t*a)%2=0 by omega]
    simp [and_assoc,and_comm]

lemma goodBit (m v : ℕ) : good m (2^v) ↔ m/2^v%2 = 1 := by
  induction v generalizing m with
  | zero => simp [good]
  | succ v ih =>
    rw [lowBit,pow_succ',show 2*2^v/2=2^v by omega,ih, Nat.div_div_eq_div_mul]
    simp

lemma selfBit {J v : ℕ} (ha : 2^(v+1) ∣ J) : good (J+2^v) (2^v) := by
  rw [goodBit]
  obtain ⟨a,rfl⟩ := ha
  rw [pow_succ,mul_assoc, show 2^v*(2*a)+2^v=2^v*(2*a+1) by ring,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]
  omega

lemma powerSum {v : ℕ} : 2^v < 2^(v+1) := by
  rw [pow_succ]; have := Nat.two_pow_pos v;omega

lemma four {m J u v l : ℕ} (hv : v<u) (ha : 2^(v+1) ∣ J)
    (hj : good m J) (hs : good m (J+2^u)) (hb : good m (2^v)) (hl : Even l) :
    m.choose (J+2^u+2^v)^l * m.choose J^l ≡
      m.choose (J+2^v)^l * m.choose (J+2^u)^l [MOD 2^(u-v+2)] := by
  have hu : 2^(v+1) ∣ J+2^u := dvd_add ha (pow_dvd_pow _ hv)
  have hx := goodOdd.mp ((lowAdd powerSum hu).mpr ⟨hs,hb⟩)
  have hy := goodOdd.mp ((lowAdd powerSum ha).mpr ⟨hj,hb⟩)
  have hw := hx.mul (goodOdd.mp (selfBit hu))
  rw [pair,Nat.odd_mul] at hw
  rw [←mul_pow,←mul_pow]
  exact gain (hx.mul (goodOdd.mp hj)) (hy.mul (goodOdd.mp hs)) hl
    (det hv (goodLe hs) (goodOdd.mp (selfBit ha)) hw.2)

end BinaryPeak

open Finset
namespace BinaryPeak

def term (m l i : ℕ) : ℕ := if good m i then m.choose i^l else 0
def spanS (m l J n : ℕ) : ℕ := ∑ i ∈ range n, term m l (J+i)
def ones (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | v+1 => if good m (2^v) then ones m v+1 else ones m v

lemma termEq {m J : ℕ} (l : ℕ) (hj : good m J) : term m l J=m.choose J ^ l :=
  if_pos hj

lemma termOdd {m J : ℕ} (l : ℕ) (hj : good m J) : Odd (term m l J) := by
  rw [termEq l hj]
  exact (goodOdd.mp hj).pow

lemma oddMod {x : ℕ} (hx : Odd x) : x ≡ 1 [MOD 2] := Nat.odd_iff.mp hx

lemma termOne {m J l : ℕ} (hl : Even l) (hj : good m J) : term m l J ≡ 1 [MOD 2^2] := by
  rw [termEq l hj]
  have h := goodOdd.mp hj
  simpa using gain (n:=1) h odd_one hl (by simpa using oddMod h)

lemma spanAdd (m l J a b : ℕ) :
    spanS m l J (a+b) = spanS m l J a + spanS m l (J+a) b := by
  simp [spanS,sum_range_add,add_assoc]

lemma fullSplit (m l J v : ℕ) :
    spanS m l J (2^(v+1)) = spanS m l J (2^v) + spanS m l (J+2^v) (2^v) := by
  rw [pow_succ,mul_two,spanAdd]

lemma spanEmpty {m J v n : ℕ} (l : ℕ) (ha : 2^v ∣ J) (hn : n ≤ 2^v)
    (hj : ¬ good m J) : spanS m l J n = 0 := by
  apply sum_eq_zero
  intro i hi
  have h := (lowAdd (m:=m) ((mem_range.mp hi).trans_le hn) ha)
  exact if_neg (fun a => hj (h.mp a).1)

lemma shiftMul {x y c a b : ℕ} (hc : 2^a ∣ c)
    (h : x ≡ y [MOD 2^b]) : c*x ≡ c*y [MOD 2^(a+b)] := by
  rw [pow_add]
  exact Nat.ModEq.of_dvd (mul_dvd_mul hc (dvd_refl _)) (h.mul_left' c)

lemma dropMod {x y a b : ℕ} (hab : a≤b)
    (h : x ≡ y [MOD 2^b]) : x ≡ y [MOD 2^a] :=
  Nat.ModEq.of_dvd (pow_dvd_pow _ hab) h

lemma modPowDvd {x a : ℕ} (h : x ≡ 2^a [MOD 2^(a+1)]) : 2^a ∣ x :=
  Nat.modEq_zero_iff_dvd.mp ((dropMod (Nat.le_succ _) h).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))

lemma shiftBase {m J u v l a : ℕ}
    (hv : v<u) (ha : 2^(v+1) ∣ J) (hj : good m J)
    (hs : good m (J+2^u)) (hb : good m (2^v)) (hl : Even l)
    (hx : 2^a ∣ spanS m l (J+2^v) (2^v))
    (hy : spanS m l (J+2^v+2^u) (2^v) * term m l (J+2^v) ≡
      spanS m l (J+2^v) (2^v) * term m l (J+2^v+2^u) [MOD 2^(a+(u-v+2))]) :
    spanS m l (J+2^u+2^v) (2^v) * term m l J ≡
      spanS m l (J+2^v) (2^v) * term m l (J+2^u) [MOD 2^(a+(u-v+2))] := by
  have hu : 2^(v+1) ∣ J+2^u := dvd_add ha (pow_dvd_pow _ hv)
  have h1 := (lowAdd powerSum ha).mpr ⟨hj,hb⟩
  have h2 := (lowAdd powerSum hu).mpr ⟨hs,hb⟩
  have detf : term m l (J+2^u+2^v)*term m l J ≡
      term m l (J+2^v)*term m l (J+2^u) [MOD 2^(u-v+2)] := by
    rw [termEq l h2,termEq l hj,termEq l h1,termEq l hs]
    exact four hv ha hj hs hb hl
  rw [add_right_comm J (2^v) (2^u)] at hy
  have hr := hy.mul_right (term m l J)
  rw [mul_assoc,mul_assoc] at hr
  have hf := hr.trans (shiftMul hx detf)
  apply cancelOdd (termOdd l h1)
  simp only [mul_assoc, mul_comm] at hf ⊢
  exact hf

end BinaryPeak

open Finset

namespace BinaryPeak

lemma splitVal {x y f g a : ℕ} (hf : f ≡ 1 [MOD 2^2]) (hg : g ≡ 1 [MOD 2^2])
    (hx : x ≡ 2^a [MOD 2^(a+1)]) (hs : y*f ≡ x*g [MOD 2^(a+2)]) :
    x+y ≡ 2^(a+1) [MOD 2^(a+1+1)] := by
  have hf' : Odd f := Nat.odd_iff.mpr (dropMod (show 1≤2 by decide) hf)
  have hh : y ≡ x [MOD 2^(a+2)] := by
    apply cancelOdd hf'
    rw [mul_comm f,mul_comm f]
    exact hs.trans (shiftMul (modPowDvd hx) (hg.trans hf.symm))
  have h2 := hx.mul_left' 2
  rw [← pow_succ',← pow_succ',two_mul] at h2
  exact ((Nat.ModEq.refl x).add hh).trans h2

/-- Full blocks have exact order. At the same time the ratios for a shift by
a higher bit agree to a precision which increases with the separation. -/
theorem blocks (m l t : ℕ) (hl : Even l) :
    ∀ J : ℕ, 2^t ∣ J → good m J →
    (spanS m l J (2^t) ≡ 2^(ones m t) [MOD 2^(ones m t+1)]) ∧
    ∀ u : ℕ, t ≤ u → good m (J+2^u) →
      (spanS m l (J+2^u) (2^t) * term m l J ≡
       spanS m l J (2^t) * term m l (J+2^u) [MOD 2^(ones m t+(u-t+2))]) := by
  induction t with
  | zero =>
    intro J ha hj
    constructor
    · simpa [ones, spanS] using oddMod (termOdd l hj)
    · intro u hu hs
      simp only [pow_zero, spanS, sum_range_one,add_zero]
      rw [mul_comm]
  | succ v ih =>
    intro J ha hj
    have hv : 2^v ∣ J := (pow_dvd_pow 2 (Nat.le_succ v)).trans ha
    have hv' : 2^v ∣ J+2^v := dvd_add hv (dvd_refl _)
    obtain ⟨h0,h1⟩ := ih J hv hj
    by_cases hb : good m (2^v)
    · have ho := (lowAdd powerSum ha).mpr ⟨hj,hb⟩
      have on : ones m (v+1)=ones m v+1 := if_pos hb
      rw [on,fullSplit]
      constructor
      · have w := h1 v (le_refl _) ho
        rw [Nat.sub_self,zero_add] at w
        exact splitVal (termOne hl hj) (termOne hl ho) h0 w
      · intro u hu hs
        have ha' : 2^(v+1) ∣ J+2^u := dvd_add ha (pow_dvd_pow _ hu)
        have e := (lowAdd powerSum ha').mpr ⟨hs,hb⟩
        rw [add_right_comm J (2^u) (2^v)] at e
        obtain ⟨h2,h3⟩ := ih (J+2^v) hv' ho
        have h4 := shiftBase hu ha hj hs hb hl (modPowDvd h2) (h3 u (by omega) e)
        rw [fullSplit,add_mul,add_mul,
          show ones m v+1+(u-(v+1)+2)=ones m v+(u-v+2) by omega]
        exact (h1 u (by omega) hs).add h4
    · have on : ones m (v+1)=ones m v := if_neg hb
      have hzero : ∀ N : ℕ, 2^(v+1) ∣ N → spanS m l N (2^(v+1))=spanS m l N (2^v) := by
        intro N hN
        have hm : ¬ good m (N+2^v) := fun h => hb ((lowAdd powerSum hN).mp h).2
        have hvn := (pow_dvd_pow 2 (Nat.le_succ v)).trans hN
        rw [fullSplit,spanEmpty l (dvd_add hvn (dvd_refl _)) (le_refl _) hm,add_zero]
      rw [hzero J ha,on]
      refine ⟨h0,?_⟩
      intro u hu hs
      rw [hzero _ (dvd_add ha (pow_dvd_pow _ hu))]
      exact dropMod (by omega) (h1 u (by omega) hs)

end BinaryPeak

open Finset
namespace BinaryPeak

lemma onesLe (m t : ℕ) : ones m t ≤ t := by
  induction t with
  | zero => simp [ones]
  | succ t ih => rw [ones]; split <;> omega

lemma onesHalf (m t : ℕ) : ones m (t+1) = ones (m/2) t + m%2 := by
  induction t with
  | zero =>
    simp only [ones.eq_2 m 0,pow_zero,ones.eq_1,good,Nat.choose_one_right]
    split <;> omega
  | succ t ih =>
    rw [ones.eq_2 m (t+1),ones.eq_2 (m/2) t,ih]
    simp only [goodBit]
    simp only [Nat.div_div_eq_div_mul,pow_succ' 2 t]
    split <;> omega

lemma onesSize (m t : ℕ) : 2^(ones m t) ≤ m+1 := by
  induction t generalizing m with
  | zero => simp [ones]
  | succ t ih =>
    rw [onesHalf]
    have h := ih (m/2)
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [h0,add_zero];omega
    · rw [h1,pow_succ];omega

lemma zerosAbove {m J a b : ℕ} (l : ℕ) (hab : a ≤ b)
    (hn : ∀ i, a ≤ i → i < b → ¬good m (J+i)) :
    spanS m l J a = spanS m l J b := by
  conv => rhs; rw [← Nat.add_sub_of_le hab,spanAdd]
  have h : spanS m l (J+a) (b-a) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [add_assoc]
    exact if_neg (hn (a+j) (by omega) (by rw [mem_range] at hj;omega))
  rw [h,add_zero]

lemma fullRow {m t l : ℕ} (hl : Even l) (hm : m<2^t) :
    spanS m l 0 (m+1) ≡ 2^ones m t [MOD 2^(ones m t+1)] := by
  have hz : spanS m l 0 (m+1)=spanS m l 0 (2^t) := by
    apply zerosAbove l hm
    exact fun i hi _ h => by have := goodLe h;omega
  rw [hz]
  exact (blocks m l t hl 0 (dvd_zero _) (okZero m)).1

lemma prefixOrder (m l t : ℕ) (hl : Even l) :
    ∀ J n : ℕ, 2^t ∣ J → good m J → 0 < n → n ≤ 2^t →
    (spanS m l J n = spanS m l J (2^t) ∧ 2^ones m t ≤ n) ∨
    (∃ b, b < ones m t ∧ 2^b ≤ n ∧ (spanS m l J n ≡ 2^b [MOD 2^(b+1)])) := by
  induction t with
  | zero =>
    intro J n ha hj hn ht
    have : n=1 := by norm_num at ht;omega
    left
    simp [ones,this]
  | succ v ih =>
    intro J n ha hj hn ht
    have hv : 2^v ∣ J := (pow_dvd_pow 2 (Nat.le_succ v)).trans ha
    have hv' : 2^v ∣ J+2^v := dvd_add hv (dvd_refl _)
    have h0 := (blocks m l v hl J hv hj).1
    have hp := Nat.two_pow_pos v
    rw [fullSplit,ones.eq_2 m v]
    rw [pow_succ] at ht
    by_cases hb : good m (2^v)
    · rw [if_pos hb]
      by_cases h : n≤2^v
      · right
        rcases ih J n hv hj hn h with ⟨he,hz⟩ | ⟨b,hb,hz,he⟩
        · exact ⟨ones m v,by omega,hz,he.symm ▸ h0⟩
        · exact ⟨b,by omega,hz,he⟩
      · have hu := (lowAdd powerSum ha).mpr ⟨hj,hb⟩
        have HE : spanS m l J n =
            spanS m l J (2^v)+spanS m l (J+2^v) (n-2^v) := by
          simpa [Nat.add_sub_of_le (show 2^v ≤ n by omega)] using spanAdd m l J (2^v) (n-2^v)
        rw [HE]
        rcases ih _ (n-2^v) hv' hu (by omega) (by omega) with ⟨he,hz⟩ | ⟨b,hb,hz,he⟩
        · left
          rw [he,pow_succ]
          have hs := Nat.pow_le_pow_right (by decide : 0<2) (onesLe m v)
          exact ⟨rfl,by omega⟩
        · right
          have hzero : spanS m l J (2^v) ≡ 0 [MOD 2^(b+1)] :=
            Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ hb).trans (modPowDvd h0))
          exact ⟨b,by omega,by omega,by simpa using hzero.add he⟩
    · rw [if_neg hb]
      have hm : ¬ good m (J+2^v) := fun h => hb ((lowAdd powerSum ha).mp h).2
      rw [spanEmpty l hv' (le_refl _) hm,add_zero]
      by_cases h : n≤2^v
      · exact ih J n hv hj hn h
      · left
        have hs := Nat.pow_le_pow_right (by decide : 0<2) (onesLe m v)
        refine ⟨?_,by omega⟩
        have HE := spanAdd m l J (2^v) (n-2^v)
        rw [Nat.add_sub_of_le (by omega : 2^v ≤ n),spanEmpty l hv' (by omega) hm,add_zero] at HE
        exact HE

end BinaryPeak

open Finset
namespace BinaryPeak

def partialRow (m l n : ℕ) : ℕ := ∑ i ∈ range n, m.choose i ^ l
abbrev exactAt (b x : ℕ) := x ≡ 2^b [MOD 2^(b+1)]

lemma exactProd {x y a b : ℕ} (hx : exactAt a x) (hy : exactAt b y) :
    exactAt (a+b) (x*y) := by
  have h₁ := shiftMul (modPowDvd hx) hy
  have h₂ := shiftMul (dvd_refl (2^b)) hx
  rw [mul_comm (2^b) x, mul_comm (2^b) (2^a),show b+(a+1)=a+(b+1) by omega] at h₂
  unfold exactAt
  rw [pow_add (2:ℕ) a b,add_assoc]
  exact h₁.trans h₂

lemma exactNonzero {x a : ℕ} (h : exactAt a x) (hd : 2^(a+1) ∣ x) : False := by
  have H := Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact not_le_of_gt powerSum (Nat.le_of_dvd (Nat.two_pow_pos _) H)

lemma trim {m l : ℕ} (n : ℕ) :
    partialRow m l n ≡ spanS m l 0 n [MOD 2^l] := by
  unfold partialRow spanS
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,zero_add]
    apply ih.add
    by_cases h : good m n
    · rw [termEq l h]
    · have h2 : 2 ∣ m.choose n := by unfold good at h; omega
      rw [term,if_neg h]
      exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd h2 _)

lemma partialOrder {m n l : ℕ} (hl : Even l) (hn : 0<n) (ha : n<2^l) :
    ∃ b < l, exactAt b (partialRow m l n) := by
  have lift : ∀ b : ℕ, 2^b ≤ n → exactAt b (spanS m l 0 n) →
      ∃ b < l, exactAt b (partialRow m l n) := by
    intro b hb hh
    have hbl : b<l := by
      by_contra! h
      exact (not_le_of_gt ha) ((Nat.pow_le_pow_right (by decide : 0<2) h).trans hb)
    exact ⟨b,hbl,(dropMod hbl (trim n)).trans hh⟩
  rcases prefixOrder m l l hl 0 n (dvd_zero _) (okZero m) hn ha.le with h | ⟨b,_,hb,hh⟩
  · exact lift _ h.2 (h.1.symm ▸ (blocks m l l hl 0 (dvd_zero _) (okZero m)).1)
  · exact lift _ hb hh

lemma totalOrder {m t l : ℕ} (hl : Even l) (hm : m < 2^t) (hs : ones m t < l) :
    exactAt (ones m t) (partialRow m l (m+1)) :=
  (dropMod hs (trim (m+1))).trans (fullRow hl hm)

lemma totalLower {m t l : ℕ} (hl : Even l) (hm : m < 2^t) (hs : ones m t ≤ l) :
    2^(ones m t) ∣ partialRow m l (m+1) := by
  have h := Nat.modEq_zero_iff_dvd.mpr (modPowDvd (fullRow hl hm))
  exact Nat.modEq_zero_iff_dvd.mp ((dropMod hs (trim (m+1))).trans h)

lemma rawFour {m i l : ℕ} (hl : Even l) (hl2 : 2 ≤ l) :
    m.choose i ^ l ≡ (if good m i then 1 else 0) [MOD 2^2] := by
  by_cases h : good m i
  · rw [if_pos h,←termEq l h]
    exact termOne hl h
  · rw [if_neg h]
    have he : 2 ∣ m.choose i := by unfold good at h;omega
    exact Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ hl2).trans (pow_dvd_pow_of_dvd he _))

end BinaryPeak

open Finset
namespace BinaryPeak

lemma trimPair {l : ℕ} (hl : Even l) (hl2 : 2 ≤ l) (m i : ℕ) :
    (2*m+1).choose (2*i)^l+(2*m+1).choose (2*i+1)^l ≡
      2*m.choose i [MOD 2^2] := by
  have hb : good (2*m+1) (2*i) ↔ good m i := by
    rw [lowBit,show (2*m+1)%2=1 by omega,show 2*i/2=i by omega,
        show (2*m+1)/2=m by omega]
    exact and_iff_right (by omega)
  have hc : good (2*m+1) (2*i+1) ↔ good m i := by
    rw [lowBit,show (2*m+1)%2=1 by omega,show (2*i+1)/2=i by omega,
        show (2*m+1)/2=m by omega]
    exact and_iff_right (by omega)
  refine ((rawFour (m:=2*m+1) (i:=2*i) hl hl2).add
    (rawFour (m:=2*m+1) (i:=2*i+1) hl hl2)).trans ?_
  simp only [hb,hc,← two_mul]
  have hu : (if good m i then 1 else 0) ≡ m.choose i [MOD 2] := by
    unfold good Nat.ModEq
    split <;> omega
  exact hu.mul_left' 2

lemma pairSum {l : ℕ} (hl : Even l) (hl2 : 2 ≤ l) (m n : ℕ) :
    partialRow (2*m+1) l (2*n) ≡
      2*(∑ i ∈ range n, m.choose i) [MOD 2^2] := by
  unfold partialRow
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [mul_add,mul_one,sum_range_succ,sum_range_succ,sum_range_succ,mul_add,add_assoc]
    exact ih.add (trimPair hl hl2 m n)

lemma pascalPartial (m n : ℕ) :
    (∑ i ∈ range (n+1), (m+1).choose i) ≡ m.choose n [MOD 2] := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [sum_range_succ,Nat.choose_succ_succ']
    exact (ih.add (Nat.ModEq.refl _)).trans (by unfold Nat.ModEq;omega)

lemma edgeEven (h : ℕ) (hh : 0<h) : (3*h-1).choose h ≡ 0 [MOD 2] := by
  have he : 3*h-1+1=3*h := by omega
  have heq := Nat.choose_mul_succ_eq (3*h-1) h
  rw [he,show 3*h-h = 2*h by omega,← mul_assoc,← mul_assoc] at heq
  have hr := Nat.eq_of_mul_eq_mul_right hh heq
  unfold Nat.ModEq
  omega

lemma inclusiveFour {k l : ℕ} (hk : Even k) (hk2 : 2≤k) (hl : Even l) (hl2 : 2≤l) :
    2^2 ∣ partialRow (3*k+1) l (k+2) := by
  obtain ⟨h,he⟩ := hk
  rw [show 3*k+1=2*(3*h)+1 by omega,show k+2=2*(h+1) by omega]
  have hp := pascalPartial (3*h-1) h
  rw [show 3*h-1+1 = 3*h by omega] at hp
  have hu := (hp.trans (edgeEven h (by omega))).mul_left' 2
  rw [mul_zero] at hu
  exact Nat.modEq_zero_iff_dvd.mp ((pairSum hl hl2 (3*h) (h+1)).trans hu)

end BinaryPeak

open Finset
namespace BinaryPeak

lemma nextCount {t k : ℕ} (ht : 1≤t) (hk : Even k) :
    ones (k+1) t = ones k t+1 ∧ 2^(ones k t+1) ≤ k+2 := by
  obtain ⟨h,hh⟩ := hk
  cases t with
  | zero => omega
  | succ t =>
    rw [onesHalf,onesHalf k,show (k+1)%2=1 by omega,show k%2=0 by omega,
      show (k+1)/2=h by omega,show k/2=h by omega,add_zero,pow_succ]
    exact ⟨rfl,by have := onesSize h t;omega⟩

lemma avoidLast {k l : ℕ} (hl : 4 ≤ l) (ha : good (3*k+1) (k+1)) :
    k+2 ≠ 2^l := by
  intro h
  have ht : 8 ∣ k+2 := by rw [h]; exact pow_dvd_pow (2:ℕ) (show 3≤l by omega)
  have h0 := ((lowBit _ _).mp ha).2
  have h1 := ((lowBit _ _).mp h0).2
  have h2 := ((lowBit _ _).mp h1).1
  omega

lemma noInner {k l : ℕ} (hl : 4 ≤ l) (hk2 : 2≤k) (hk : Even k)
    (he : Even l) (hw : k+1 < 2^l) :
    partialRow (3*k+1) l (k+1) * partialRow (k+1) l (k+2) ≠
    partialRow (3*k+1) l (k+2) * partialRow k l (k+1) := by
  have hs : ones k l<l := by
    by_contra! h
    exact (not_le_of_gt hw) ((Nat.pow_le_pow_right (by decide : 0<2) h).trans (onesSize k l))
  have hn := nextCount (by omega : 1≤l) hk
  have hd := totalOrder he (by omega : k<2^l) hs
  have heq : partialRow (3*k+1) l (k+2) =
      partialRow (3*k+1) l (k+1) + (3*k+1).choose (k+1)^l := by
    simp only [partialRow,sum_range_succ]
  intro h
  by_cases ha : good (3*k+1) (k+1)
  · have hs' : ones (k+1) l < l := by
      by_contra! e
      have ht : 2^l ≤ 2^(ones (k+1) l) := Nat.pow_le_pow_right (by decide) e
      rw [hn.1] at ht
      exact avoidLast hl ha (by omega)
    have hd' := totalOrder he hw hs'
    have h4 := inclusiveFour hk hk2 he (by omega)
    have ho := (goodOdd.mp ha).pow (n:=l)
    have hp : exactAt 0 (partialRow (3*k+1) l (k+1)) := by
      apply oddMod
      rw [heq] at h4
      rw [Nat.odd_iff] at ho ⊢
      norm_num at h4
      omega
    have ht := exactProd hp hd'
    apply exactNonzero ht
    rw [h,zero_add,hn.1,show ones k l+1+1=2+ones k l by omega,pow_add]
    exact mul_dvd_mul h4 (modPowDvd hd)
  · have hj : 2 ∣ (3*k+1).choose (k+1) := by unfold good at ha;omega
    obtain ⟨b,hb,hp⟩ := partialOrder (m:=3*k+1) he (by omega) hw
    have hp' : exactAt b (partialRow (3*k+1) l (k+2)) := by
      rw [heq]
      have hzero : (3*k+1).choose (k+1)^l ≡ 0 [MOD 2^(b+1)] :=
        Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow _ hb).trans (pow_dvd_pow_of_dvd hj l))
      simpa only [add_zero] using hp.add hzero
    have hd' := totalLower he hw (show ones (k+1) l ≤ l by omega)
    apply exactNonzero (exactProd hp' hd)
    rw [←h,add_assoc,pow_add,←hn.1]
    exact mul_dvd_mul (modPowDvd hp) hd'

end BinaryPeak

/-!
# Strict descent above an explicit quadratic bound

For the a=1, m=3k+1 boundary of Byun and Poznanović (arXiv:2604.14639).
The split of each powered Pascal entry between its two neighbors and the
quadratic inverse-power comparison were inspired by josephabickel,
https://github.com/lefttosolve2/open-math-agents/pull/332275,
head 94a2f7b012fbbca14f140aff1688f93570939d94. That work also proves
the large-row sign. We give independent proofs here with a simpler
variance lower bound (k+1-l)/l, a two-variable recurrence, and the
weighted finite-prefix estimate from the odd-index branch of PR #363007.
The running Pascal coefficient check adapts the fast sum used in #332275.
No result from either proof file is assumed.
-/

open Finset

namespace GPOuter
noncomputable section
def C (n k : ℕ) : ℝ := n.choose k

lemma Cpos {n k : ℕ} (hk : k ≤ n) : 0 < C n k := by
  unfold C
  exact_mod_cast Nat.choose_pos hk

lemma Cnonneg (n k : ℕ) : 0 ≤ C n k := Nat.cast_nonneg _

lemma Crec {n k : ℕ} (hk : k ≤ n) :
    ((k:ℝ) + 1) * C n (k+1) = ((n:ℝ) - k) * C n k := by
  have h := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
  unfold C
  rw [mul_comm, h, mul_comm]

lemma pair_power {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hv : 0 ≤ v)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a * (x^l - y^l) ≤ (l:ℝ)*v*(x^l + y^l) := by
  have hxy : y ≤ x := sub_nonneg.mp (by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_zero, h]
    positivity)
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : (x+y)*(x^l+y^l) ≤ 2*(x^(l+1)+y^(l+1)) := by
      have h' := mul_nonneg (sub_nonneg.mpr hxy)
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy l))
      rw [pow_succ, pow_succ]
      linarith only [h']
    have hi := mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)
    have he := congrArg (fun t : ℝ => t*(x^l+y^l)) h
    have hj := mul_le_mul_of_nonneg_left hp (show 0 ≤ ((l:ℝ)+1)*v by positivity)
    push_cast
    rw [pow_succ, pow_succ] at hj ⊢
    linarith only [hi,he,hj]


lemma both {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a*v*(x^l - y^l) ≤ (l:ℝ)*v^2*(x^l + y^l) := by
  rcases le_total 0 v with hp|hp
  · linarith only [mul_le_mul_of_nonneg_left (pair_power hx hy ha hp h l) hp]
  · have hn := neg_nonneg.mpr hp
    have he : a*(y-x) = -v*(y+x) := by linarith only [h]
    linarith only [mul_le_mul_of_nonneg_left (pair_power hy hx ha hn he l) hn]

def D (k l : ℕ) : ℝ := ∑ i ∈ range (k+1), C k i ^ l
def V (k l : ℕ) : ℝ := ∑ i ∈ range (k+1), (2*(i:ℝ)-k)^2 * C k i ^ l

lemma Dpos (k l : ℕ) : 0 < D k l :=
  Finset.sum_pos' (fun i _ => pow_nonneg (Cnonneg k i) l)
    ⟨0,by simp,by simp [C]⟩

lemma variance (k l : ℕ) (hl : 0 < l) :
    ((k:ℝ)+1-l)*D k l ≤ (l:ℝ)*V k l := by
  let g (i : ℕ) := (((k:ℝ)+1)*(2*(i:ℝ)-k-1) +
    (l:ℝ)*(2*(i:ℝ)-k-1)^2) * C k i ^ l
  have e (i : ℕ) (hi : i ∈ range (k+1)) :
      2*((k:ℝ)+1-l)*C k i^l - 2*(l:ℝ)*((2*(i:ℝ)-k)^2*C k i^l) ≤ g (i+1)-g i := by
    have eh := Crec (n:=k) (k:=i) (by simpa using hi)
    have hb : ((k:ℝ)+1)*(C k i-C k (i+1)) = (2*(i:ℝ)-k+1)*(C k i+C k (i+1)) := by
      linarith only [eh]
    have hz := both (Cnonneg _ _) (Cnonneg _ _) (by positivity) hb l
    unfold g
    push_cast
    linarith only [hz]
  have hs := Finset.sum_le_sum e
  rw [sum_range_sub, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have h0 : 0 ≤ g 0 := by
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
    simp only [g, C, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, Nat.cast_zero]
    linarith only [mul_nonneg (sub_nonneg.mpr hl') (sq_nonneg ((k:ℝ)+1))]
  have he : g (k+1) = 0 := by simp [g, C, zero_pow hl.ne']
  rw [he] at hs
  unfold D V
  linarith only [hs,h0]

lemma reciprocal {z : ℝ} (hz : z^2 < 1) (p : ℕ) :
    2 + (p:ℝ)*(p+1)*z^2 ≤ (1/(1-z))^p + (1/(1+z))^p ∧
    2*(p:ℝ)*z^2 ≤ z*((1/(1-z))^p - (1/(1+z))^p) := by
  have h₁ : 0 < 1-z := by nlinarith
  have h₂ : 0 < 1+z := by nlinarith
  have hd : 0 < 1-z^2 := by linarith
  induction p with
  | zero => norm_num
  | succ p ih =>
    let a := (1/(1-z))^p
    let b := (1/(1+z))^p
    have hs : (1-z^2) * (a*(1/(1-z)) + b*(1/(1+z))) =
        (a+b)+z*(a-b) := by field_simp; ring
    have ht : (1-z^2) * (z*(a*(1/(1-z)) - b*(1/(1+z)))) =
        z*(a-b)+z^2*(a+b) := by field_simp; ring
    have hA : 2+(p:ℝ)*(p+1)*z^2 ≤ a+b := ih.1
    have hB : 2*(p:ℝ)*z^2 ≤ z*(a-b) := ih.2
    have hA' : 2 ≤ a+b := by linarith only [hA,show 0 ≤ (p:ℝ)*(p+1)*z^2 by positivity]
    simp only [pow_succ _ p, Nat.cast_add, Nat.cast_one]
    constructor
    · apply le_of_mul_le_mul_left _ hd
      rw [hs]
      linarith only [hA,hB, show 0 ≤ ((p:ℝ)+1)*(p+1+1)*z^4 by positivity]
    · apply le_of_mul_le_mul_left _ hd
      rw [ht]
      linarith only [hB,mul_le_mul_of_nonneg_left hA' (sq_nonneg z),
        show 0 ≤ 2*((p:ℝ)+1)*z^4 by positivity]
def ratio (r : ℕ) : ℝ := (2*(r:ℝ)+1)/((r:ℝ)+1)

lemma ratio_ge (r : ℕ) : 1 ≤ ratio r := by
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α:=ℝ) r)]

lemma ratio_pos (r : ℕ) : 0 < ratio r := lt_of_lt_of_le zero_lt_one (ratio_ge _)

def back (r i : ℕ) : ℝ := (i:ℝ)/(3*(r:ℝ)+2-i)
def weight (r l i : ℕ) : ℝ := C (3*r+1) i ^ l
def prev (r l i : ℕ) : ℝ := back r i ^ l * weight r l i
def gap (r i : ℕ) : ℝ := (r:ℝ)+1-i

lemma weight_nonneg (r l i : ℕ) : 0 ≤ weight r l i := pow_nonneg (Cnonneg _ _) _

lemma gap_nonneg {r i : ℕ} (hi : i ≤ r) : 0 ≤ gap r i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  unfold gap
  linarith

lemma back_bounds {r i : ℕ} (hi : i ≤ r) : 0 ≤ back r i ∧ back r i ≤ 1/2 := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  unfold back
  exact ⟨by positivity, (div_le_iff₀ hd).2 (by linarith)⟩

lemma prev_succ {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    prev r l (i+1) = weight r l i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-(i+1) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hc := Crec (n:=3*r+1) (k:=i) (by omega)
  push_cast at hc
  unfold prev weight back
  rw [← mul_pow]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
  linarith only [hc]

lemma next_weight (r l : ℕ) : weight r l (r+1) = ratio r ^ l * weight r l r := by
  have hc := Crec (n:=3*r+1) (k:=r) (by omega)
  push_cast at hc
  unfold weight ratio
  rw [← mul_pow]
  congr 1
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [hc]

lemma loss {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    2*((r:ℝ)+1)*(1 - (ratio r * back r i)^l) ≤ 3*(l:ℝ)*gap r i := by
  have hx : 0 ≤ ratio r * back r i := mul_nonneg (ratio_pos _).le (back_bounds hi).1
  have hp := one_add_mul_le_pow (show -2 ≤ ratio r * back r i - 1 by linarith) l
  rw [show 1 + (ratio r * back r i - 1) = ratio r * back r i by ring] at hp
  have hy : 2*((r:ℝ)+1)*(1-ratio r * back r i) ≤ 3*gap r i := by
    have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
    have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hd' : 0 < (r:ℝ)*3+2-i := by linarith
    unfold ratio back gap
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1-i by linarith)
      (show 0 ≤ 3*((r:ℝ)-i)+2 by linarith)]
  have hi₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*((r:ℝ)+1) by positivity)
  have hi₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [hi₁,hi₂]

def total (r l : ℕ) := ∑ i ∈ range (r+1), weight r l i
def spread (r l : ℕ) := ∑ i ∈ range (r+1), gap r i * weight r l i

lemma total_pos (r l : ℕ) : 0 < total r l := by
  refine Finset.sum_pos' (fun i _ => weight_nonneg _ _ _) ⟨0, mem_range.mpr (by omega), ?_⟩
  simp [weight, C]

lemma shift_prev (r l : ℕ) (hl : 0 < l) (f : ℕ → ℝ) :
    (∑ i ∈ range (r+1), f i * prev r l i) =
    ∑ i ∈ range r, f (i+1) * weight r l i := by
  rw [sum_range_succ']
  have hz : prev r l 0 = 0 := by simp [prev, back, zero_pow hl.ne']
  rw [hz, mul_zero, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  rw [prev_succ (Finset.mem_range.mp hi).le]

lemma total_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), prev r l i) = total r l - weight r l r := by
  have ha := shift_prev r l hl (fun _ => 1)
  simp only [one_mul] at ha
  unfold total
  rw [ha, sum_range_succ, add_sub_cancel_right]

lemma spread_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), gap r i * prev r l i) = spread r l - total r l := by
  unfold total spread
  rw [shift_prev r l hl, ← sum_sub_distrib, sum_range_succ]
  have hz : gap r r = 1 := by unfold gap; ring
  rw [hz, one_mul, sub_self, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  unfold gap
  push_cast
  ring

lemma spread_le (r l : ℕ) (hl : 0 < l) :
    (1-(1/2:ℝ)^l) * spread r l ≤ total r l := by
  have he (i : ℕ) (hi : i ∈ range (r+1)) :
      gap r i * prev r l i ≤ (1/2:ℝ)^l * (gap r i * weight r l i) := by
    have hi' : i ≤ r := by simpa using hi
    have hp := pow_le_pow_left₀ (back_bounds hi').1 (back_bounds hi').2 l
    unfold prev
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hp (mul_nonneg (gap_nonneg hi') (weight_nonneg _ _ _))
  have hs := Finset.sum_le_sum he
  rw [spread_prev r l hl, ← Finset.mul_sum] at hs
  change spread r l - total r l ≤ (1/2:ℝ)^l * spread r l at hs
  linarith

lemma loss_sum (r l : ℕ) (hl : 0 < l) :
    2*((r:ℝ)+1)*(total r l + weight r l (r+1) - ratio r ^ l * total r l) ≤
      3*(l:ℝ)*spread r l := by
  have hloc (i : ℕ) (hi : i ∈ range (r+1)) :
      2*((r:ℝ)+1)*(weight r l i - ratio r ^ l * prev r l i) ≤
        3*(l:ℝ)*(gap r i * weight r l i) := by
    have hx := mul_le_mul_of_nonneg_right (loss (show i ≤ r by simpa using hi) l)
      (weight_nonneg r l i)
    rw [mul_pow] at hx
    unfold prev
    linarith only [hx]
  have hs := Finset.sum_le_sum hloc
  rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, total_prev r l hl,
    ← Finset.mul_sum] at hs
  rw [next_weight]
  change 2*((r:ℝ)+1)*(total r l - ratio r ^ l * (total r l - weight r l r)) ≤
    3*(l:ℝ)*spread r l at hs
  linarith only [hs]


lemma split_power (k p : ℕ) :
    D (k+1) (p+1) = ∑ i ∈ range (k+1),
      C k i * (C (k+1) i ^ p + C (k+1) (i+1) ^ p) := by
  let g (i : ℕ) := C k i * C (k+1) i ^ p
  let h (i : ℕ) := C k i * C (k+1) (i+1) ^ p
  have hf (i : ℕ) : C (k+1) (i+1) ^ (p+1) = g (i+1)+h i := by
    have hp : C (k+1) (i+1) = C k i + C k (i+1) := by
      simp [C, Nat.choose_succ_succ']
    unfold g h
    rw [pow_succ, ← add_mul, add_comm (C k (i+1)), ← hp, mul_comm]
  have hg : (∑ i ∈ range (k+1), g (i+1)) + 1 = ∑ i ∈ range (k+1), g i := by
    have he := sum_range_succ' g (k+1)
    rw [sum_range_succ g (k+1)] at he
    rw [show g 0 = 1 by simp [g,C], show g (k+1)=0 by simp [g,C], add_zero] at he
    exact he.symm
  unfold D
  rw [sum_range_succ']
  simp only [hf, sum_add_distrib, show C (k+1) 0 = 1 by simp [C], one_pow, mul_add]
  change _ = (∑ i ∈ range (k+1), g i) + ∑ i ∈ range (k+1), h i
  linarith only [hg]

def base (n : ℝ) := 2*n/(n+1)

lemma scaled {k i : ℕ} (hi : i ≤ k) (p : ℕ) :
    let n := (k:ℝ)+1
    base n ^ p * (2*C k i^(p+1) + (p:ℝ)*(p+1)/(n+1)^2 *
      ((2*(i:ℝ)-k)^2*C k i^(p+1))) ≤
      C k i * (C (k+1) i ^ p + C (k+1) (i+1) ^ p) := by
  let n := (k:ℝ)+1
  let z := (2*(i:ℝ)-k)/(n+1)
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  have hn : 0 < n := by unfold n; positivity
  have ha : 0 < n-i := by unfold n; linarith
  have h₁ : 0 < 1-z := by
    unfold z
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    unfold n
    linarith
  have h₂ : 0 < 1+z := by
    have hh : -1 < z := by
      unfold z
      rw [lt_div_iff₀ (by positivity)]
      unfold n
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    linarith
  have hz : z^2 < 1 := by nlinarith [mul_pos h₁ h₂]
  have he : C (k+1) i = C k i * (base n * (1/(1-z))) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_mul_succ_eq k i)
    simp only [Nat.cast_mul,Nat.cast_sub (show i≤k+1 by omega),Nat.cast_add,Nat.cast_one] at h
    have hr : base n * (1/(1-z)) = n/(n-i) := by
      unfold base
      field_simp
      unfold z n
      field_simp
      ring
    rw [hr, ← mul_div_assoc,eq_div_iff ha.ne']
    exact h.symm
  have hf : C (k+1) (i+1) = C k i * (base n * (1/(1+z))) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.add_one_mul_choose_eq k i)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    have hr : base n * (1/(1+z)) = n/((i:ℝ)+1) := by
      unfold base
      field_simp
      unfold z n
      field_simp
      ring
    rw [hr, ← mul_div_assoc, eq_div_iff (by positivity),mul_comm (C k i)]
    exact h.symm
  have hb : 0 ≤ base n := by unfold base; positivity
  have hm := mul_le_mul_of_nonneg_left (reciprocal hz p).1
    (mul_nonneg (pow_nonneg hb p) (pow_nonneg (Cnonneg k i) (p+1)))
  rw [he,hf]
  simp only [mul_pow,pow_succ _ p] at hm ⊢
  rw [show z^2=(2*(i:ℝ)-k)^2/(n+1)^2 by unfold z; rw [div_pow]] at hm
  unfold n at hm ⊢
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

lemma Dlower (k p : ℕ) :
    let n := (k:ℝ)+1
    base n ^ p * (2 + (p:ℝ)*(n-(p+1))/(n+1)^2) * D k (p+1) ≤ D (k+1) (p+1) := by
  let n := (k:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  have hw : 0 ≤ base n ^ p := pow_nonneg (by unfold base; positivity) _
  have hs := sum_le_sum (s:=range (k+1)) (fun i hi =>
    scaled (k:=k) (i:=i) (by simpa using hi) p)
  dsimp only at hs ⊢
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [split_power]
  refine le_trans ?_ hs
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  have hv := variance k (p+1) (by omega)
  push_cast at hv
  have hu := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (p:ℝ)/(n+1)^2 by positivity)
  unfold n D V at hu
  unfold D
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

def errTerm (n l : ℝ) := 1-3*(l^2-1)/(2*n)

lemma alg (n p : ℝ) (hn : 0 < n) (hp : 0 ≤ p) :
    (2*n-1)/n + errTerm n (p+1)/n ≤
      (1-p/(2*n))*(2+p*(n-(p+1))/(n+1)^2) := by
  unfold errTerm
  field_simp
  linarith only [show 0 ≤ p*((p^2+7*p+10)*n+3*p+6) by positivity]

lemma base_lower (n : ℝ) (hn : 1 ≤ n) (p : ℕ) :
    ((2*n-1)/n) ^ p * (1-(p:ℝ)/(2*n)) ≤ base n ^ p := by
  have hp : 0 < n := by linarith
  have ht : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hp.le
  have h₀ : -1 ≤ -(1/(2*n)) := by field_simp; linarith
  have ha : ((2*n-1)/n)*(1+ -(1/(2*n))) ≤ base n := by
    unfold base
    field_simp
    linarith
  have hh := one_add_mul_le_pow (show -2 ≤ -(1/(2*n)) by linarith) p
  have hm := pow_le_pow_left₀ (mul_nonneg ht (show 0 ≤ 1+ -(1/(2*n)) by linarith)) ha p
  rw [mul_pow] at hm
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  exact le_trans (le_of_eq (by ring)) hh


lemma Dfac (k p : ℕ) (hk : p ≤ k) :
    let n := (k:ℝ)+1
    (ratio k ^ (p+1) + ratio k ^ p * errTerm n (p+1)/n) * D k (p+1) ≤
      D (k+1) (p+1) := by
  let n := (k:ℝ)+1
  have hn : 1 ≤ n := by unfold n; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hp : 0 < n := by linarith
  have hr : ratio k = (2*n-1)/n := by unfold ratio n; ring
  have he : (p:ℝ)+1 ≤ n := by
    unfold n
    exact add_le_add_left (by exact_mod_cast hk) _
  have hc : 0 ≤ 2+(p:ℝ)*(n-(p+1))/(n+1)^2 :=
    add_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr he)) (sq_nonneg _))
  refine le_trans ?_ (Dlower k p)
  apply mul_le_mul_of_nonneg_right _ (Dpos _ _).le
  rw [pow_succ, show ratio k ^ p * errTerm n (p+1)/n =
    ratio k ^ p * (errTerm n (p+1)/n) by ring, ← mul_add]
  have hbase : ratio k ^ p * (1-(p:ℝ)/(2*n)) ≤ base n ^ p := by
    rw [hr]; exact base_lower n hn p
  have hm := mul_le_mul_of_nonneg_right hbase hc
  rw [mul_assoc] at hm
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (ratio_pos _).le _)
  rw [hr]
  exact alg n p hp (by positivity)

lemma Nfac (k l : ℕ) (hl : 4 ≤ l) :
    total k l + weight k l (k+1) ≤
      (ratio k ^ l + 8*(l:ℝ)/(5*((k:ℝ)+1))) * total k l := by
  have hp : (1/2:ℝ)^l ≤ 1/16 := by
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl).trans
      (by norm_num)
  have hw : 0 ≤ spread k l := by
    exact sum_nonneg (fun i hi =>
      mul_nonneg (gap_nonneg (show i ≤ k by simpa using hi)) (weight_nonneg _ _ _))
  have hb : (15/16:ℝ)*spread k l ≤ total k l := le_trans
    (mul_le_mul_of_nonneg_right (by linarith : (15/16:ℝ) ≤ 1-(1/2:ℝ)^l) hw)
    (spread_le k l (by omega))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 5*((k:ℝ)+1))
  rw [show 5*((k:ℝ)+1)*((ratio k ^ l + 8*(l:ℝ)/(5*((k:ℝ)+1))) * total k l) =
      5*((k:ℝ)+1)*ratio k ^ l*total k l + 8*l*total k l by field_simp]
  linarith only [loss_sum k l (by omega),mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg (α:=ℝ) l)]

def Outer (k l : ℕ) : Prop :=
  (l=4 ∧ 127 ≤ k) ∨ (l=6 ∧ 79 ≤ k) ∨ (8 ≤ l ∧ 3*l^2 ≤ k+1)

lemma power_bound {t : ℝ} (ht : 15/8 ≤ t) {p : ℕ} (hp : 7 ≤ p) :
    4*((p:ℝ)+1) ≤ t^p := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hb := pow_le_pow_left₀ (by norm_num) ht 7
    norm_num at hb ⊢
    exact le_trans (by norm_num) hb
  | succ p hp ih =>
    have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
    rw [pow_succ, Nat.cast_succ]
    have ht' : 0 ≤ t := by linarith
    exact le_trans (by linarith)
      (mul_le_mul ih ht (by norm_num : (0:ℝ) ≤ 15/8) (pow_nonneg ht' _))

lemma outer_coeff {k p : ℕ} (h : Outer k (p+1)) :
    8*((p:ℝ)+1)/5 < ratio k ^ p * errTerm ((k:ℝ)+1) (p+1) := by
  have hr := ratio_pos k
  rcases h with ⟨he,h⟩ | ⟨he,h⟩ | ⟨hp,h⟩
  · have hp : p = 3 := by omega
    subst p
    have hh : (127:ℝ) ≤ k := by exact_mod_cast h
    have ha : (255:ℝ)/128 ≤ ratio k := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb : (211:ℝ)/256 ≤ errTerm ((k:ℝ)+1) ((↑(3:ℕ):ℝ)+1) := by
      unfold errTerm
      norm_num
      field_simp
      linarith
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 3)
      hb (by norm_num) (by positivity))
  · have hp : p = 5 := by omega
    subst p
    have hh : (79:ℝ) ≤ k := by exact_mod_cast h
    have ha : (159:ℝ)/80 ≤ ratio k := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb : (11:ℝ)/32 ≤ errTerm ((k:ℝ)+1) ((↑(5:ℕ):ℝ)+1) := by
      unfold errTerm
      norm_num
      field_simp
      linarith
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 5)
      hb (by norm_num) (by positivity))
  · have hp' : (7:ℝ) ≤ p := by exact_mod_cast (show 7 ≤ p by omega)
    have hh : (3:ℝ)*((p:ℝ)+1)^2 ≤ (k:ℝ)+1 := by exact_mod_cast h
    have ha : (15:ℝ)/8 ≤ ratio k := by
      unfold ratio
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hb : (1:ℝ)/2 ≤ errTerm ((k:ℝ)+1) ((p:ℝ)+1) := by
      unfold errTerm
      field_simp
      linarith
    have h₁ := power_bound ha (show 7≤p by omega)
    exact lt_of_lt_of_le (by linarith) (mul_le_mul h₁ hb (by norm_num) (by positivity))

def Descent (k l : ℕ) : Prop :=
    (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) <
    (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l)

/-- Running Pascal coefficient and prefix. The finite certificate follows
the fast-sum idea of josephabickel in PR #332275 for arbitrary powers. -/
def fast (m l : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | i+1 => let p := fast m l i
           let c := p.1 * (m-i) / (i+1)
           (c,p.2+c^l)

lemma fast_spec (m l k : ℕ) :
    (fast m l k).1 = m.choose k ∧
    (fast m l k).2 = ∑ i ∈ range (k+1), m.choose i ^ l := by
  induction k with
  | zero => simp [fast]
  | succ k ih =>
    simp only [fast,ih.1,ih.2,← Nat.choose_succ_right_eq,
      Nat.mul_div_cancel _ (Nat.succ_pos k)]
    exact ⟨True.intro, (sum_range_succ _ _).symm⟩

def checkRow (k l : ℕ) :=
  (fast (3*k+1) l (k+1)).2 * (fast k l k).2 <
  (fast (3*k+1) l k).2 * (fast (k+1) l (k+1)).2

lemma checked {k l : ℕ} (h : checkRow k l) : Descent k l := by
  unfold checkRow at h
  rw [(fast_spec _ _ _).2,(fast_spec _ _ _).2,
      (fast_spec _ _ _).2,(fast_spec _ _ _).2] at h
  exact h

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma check4 (i : Fin 56) : checkRow (16+2*i.val) 4 := by
  revert i
  unfold checkRow
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 600000 in
lemma check6 (i : Fin 8) : checkRow (64+2*i.val) 6 := by
  revert i
  unfold checkRow
  decide +kernel

lemma outer_descent {k l : ℕ} (h : Outer k l) : Descent k l := by
  have hl : 4 ≤ l := by unfold Outer at h; omega
  have hkl : l ≤ k+1 := by
    rcases h with h₁|h₂|h₃
    · omega
    · omega
    · nlinarith [h₃.2]
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, l=p+1 := ⟨l-1,by omega⟩
  have hu := Nfac k (p+1) hl
  have hv := Dfac k p (by omega)
  have hx : 8*(↑(p+1):ℝ)/(5*((k:ℝ)+1)) <
      ratio k ^ p * errTerm ((k:ℝ)+1) (p+1) / ((k:ℝ)+1) := by
    rw [div_mul_eq_div_div, Nat.cast_succ]
    exact div_lt_div_of_pos_right (outer_coeff h) (by positivity)
  have hn := mul_lt_mul_of_pos_right
    (show ratio k ^ (p+1)+_ < ratio k ^ (p+1)+_ from add_lt_add_right hx _)
    (total_pos k (p+1))
  have he := mul_lt_mul_of_pos_right (lt_of_le_of_lt hu hn) (Dpos k (p+1))
  have ht : (total k (p+1) + weight k (p+1) (k+1))*D k (p+1) <
      total k (p+1)*D (k+1) (p+1) := by
    linarith only [he, mul_le_mul_of_nonneg_left hv (total_pos k (p+1)).le]
  unfold total weight D C at ht
  unfold Descent
  rw [sum_range_succ (fun i => (3*k+1).choose i ^ (p+1)) (k+1)]
  exact_mod_cast ht

lemma grow (l : ℕ) (hl : 8 ≤ l) : 3*l^2 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2:ℕ) l]
    nlinarith

theorem even_outer (l k : ℕ) (hl : 4 ≤ l) (he : Even l) (hk : Even k)
    (hw : 2^l ≤ k+1) :
    (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) <
    (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l) := by
  change Descent k l
  obtain ⟨j,hj⟩ := he
  obtain ⟨i,hi⟩ := hk
  rcases (show l=4 ∨ l=6 ∨ 8≤l by omega) with rfl | rfl | h
  · by_cases hs : 127 ≤ k
    · exact outer_descent (Or.inl ⟨rfl,hs⟩)
    norm_num at hw
    let a : Fin 56 := ⟨i-8,by omega⟩
    rw [show k=16+2*a.val by unfold a; simp; omega]
    exact checked (check4 a)
  · by_cases hs : 79 ≤ k
    · exact outer_descent (Or.inr (Or.inl ⟨rfl,hs⟩))
    norm_num at hw
    let a : Fin 8 := ⟨i-32,by omega⟩
    rw [show k=64+2*a.val by unfold a; simp; omega]
    exact checked (check6 a)
  · exact outer_descent (Or.inr (Or.inr ⟨h,(grow _ h).trans hw⟩))

end
end GPOuter

theorem result : GPCase12.H2 := by
  intro l k hl hk2 hk he
  by_cases hw : k+1 < 2^l
  · exact BinaryPeak.noInner hl hk2 hk he hw
  · exact (GPOuter.even_outer l k hl he hk (by omega)).ne.symm
end GPLocal3

-- Credit: @JinhyeokYun
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363007
-- Adapted from proofs/arxiv-2604.14639.R1.H3.R2.H2.R1.H2.R1.H3.R1.H2.R2.H3.R1.H3.R1.H1.lean
namespace GPLocal4
/-!
# One candidate per row, with an unbounded ternary obstruction

This proof concerns the odd-power case of the unit-weight boundary in
Byun and Poznanović, arXiv:2604.14639, Conjecture 1.1(c).

The exterior estimates were inspired by josephabickel, PR #332275,
head 94a2f7b012fbbca14f140aff1688f93570939d94. In particular that work uses
a split of each powered Pascal entry between its neighbors and a quadratic
inverse-power comparison. The present proof uses the variance bound
(k+1-l)/l, a recurrence for paired powers, the weighted finite-prefix
estimate of our odd-index branch in PR #363007, and a fourth-power estimate
for the opposite end. The resulting necessary region k+1 < 2l² and
3l < 5(k+1) is smaller than the earlier intermediate region.

The new arithmetic argument works within this region. For the prefix
sum P_j in row 3k+1 up to k, equality at l forces 3^l to divide P_l.
On the specified ternary intervals, the difference P_3-P_7 is nonzero
modulo nine, as shown by an exact signed computation. For odd i≤j this
forces 3^e to divide j-i whenever 3^(e+1) divides both sums and e+1≤i.
Taking e=i-1 leaves at most one candidate. A second lifting argument
uses the order of four modulo powers of three to exclude whole families
of exponents divisible by three. The preceding reduction's proof is
not imported.
-/

open Finset

namespace GPOuter
noncomputable section
def C (n k : ℕ) : ℝ := n.choose k

lemma Cpos {n k : ℕ} (hk : k ≤ n) : 0 < C n k := by
  unfold C
  exact_mod_cast Nat.choose_pos hk

lemma Cnonneg (n k : ℕ) : 0 ≤ C n k := Nat.cast_nonneg _

lemma Crec {n k : ℕ} (hk : k ≤ n) :
    ((k:ℝ) + 1) * C n (k+1) = ((n:ℝ) - k) * C n k := by
  have h := congrArg (fun i : ℕ => (i:ℝ)) (Nat.choose_succ_right_eq n k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk] at h
  unfold C
  rw [mul_comm, h, mul_comm]

lemma pair_power {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a) (hv : 0 ≤ v)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a * (x^l - y^l) ≤ (l:ℝ)*v*(x^l + y^l) := by
  have hxy : y ≤ x := sub_nonneg.mp (by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_zero, h]
    positivity)
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : (x+y)*(x^l+y^l) ≤ 2*(x^(l+1)+y^(l+1)) := by
      have h' := mul_nonneg (sub_nonneg.mpr hxy)
        (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy l))
      rw [pow_succ, pow_succ]
      linarith only [h']
    have hi := mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)
    have he := congrArg (fun t : ℝ => t*(x^l+y^l)) h
    have hj := mul_le_mul_of_nonneg_left hp (show 0 ≤ ((l:ℝ)+1)*v by positivity)
    push_cast
    rw [pow_succ, pow_succ] at hj ⊢
    linarith only [hi,he,hj]

lemma both {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 < a)
    (h : a*(x-y) = v*(x+y)) (l : ℕ) :
    a*v*(x^l - y^l) ≤ (l:ℝ)*v^2*(x^l + y^l) := by
  rcases le_total 0 v with hp|hp
  · linarith only [mul_le_mul_of_nonneg_left (pair_power hx hy ha hp h l) hp]
  · have hn := neg_nonneg.mpr hp
    have he : a*(y-x) = -v*(y+x) := by linarith only [h]
    linarith only [mul_le_mul_of_nonneg_left (pair_power hy hx ha hn he l) hn]

def D (k l : ℕ) : ℝ := ∑ i ∈ range (k+1), C k i ^ l
def V (k l : ℕ) : ℝ := ∑ i ∈ range (k+1), (2*(i:ℝ)-k)^2 * C k i ^ l

lemma Dpos (k l : ℕ) : 0 < D k l :=
  Finset.sum_pos' (fun i _ => pow_nonneg (Cnonneg k i) l)
    ⟨0,by simp,by simp [C]⟩

lemma variance (k l : ℕ) (hl : 0 < l) :
    ((k:ℝ)+1-l)*D k l ≤ (l:ℝ)*V k l := by
  let g (i : ℕ) := (((k:ℝ)+1)*(2*(i:ℝ)-k-1) +
    (l:ℝ)*(2*(i:ℝ)-k-1)^2) * C k i ^ l
  have e (i : ℕ) (hi : i ∈ range (k+1)) :
      2*((k:ℝ)+1-l)*C k i^l - 2*(l:ℝ)*((2*(i:ℝ)-k)^2*C k i^l) ≤ g (i+1)-g i := by
    have eh := Crec (n:=k) (k:=i) (by simpa using hi)
    have hb : ((k:ℝ)+1)*(C k i-C k (i+1)) = (2*(i:ℝ)-k+1)*(C k i+C k (i+1)) := by
      linarith only [eh]
    have hz := both (Cnonneg _ _) (Cnonneg _ _) (by positivity) hb l
    unfold g
    push_cast
    linarith only [hz]
  have hs := Finset.sum_le_sum e
  rw [sum_range_sub, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have h0 : 0 ≤ g 0 := by
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
    simp only [g, C, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one, Nat.cast_zero]
    linarith only [mul_nonneg (sub_nonneg.mpr hl') (sq_nonneg ((k:ℝ)+1))]
  have he : g (k+1) = 0 := by simp [g, C, zero_pow hl.ne']
  rw [he] at hs
  unfold D V
  linarith only [hs,h0]

lemma reciprocal {z : ℝ} (hz : z^2 < 1) (p : ℕ) :
    2 + (p:ℝ)*(p+1)*z^2 ≤ (1/(1-z))^p + (1/(1+z))^p ∧
    2*(p:ℝ)*z^2 ≤ z*((1/(1-z))^p - (1/(1+z))^p) := by
  have h₁ : 0 < 1-z := by nlinarith
  have h₂ : 0 < 1+z := by nlinarith
  have hd : 0 < 1-z^2 := by linarith
  induction p with
  | zero => norm_num
  | succ p ih =>
    let a := (1/(1-z))^p
    let b := (1/(1+z))^p
    have hs : (1-z^2) * (a*(1/(1-z)) + b*(1/(1+z))) =
        (a+b)+z*(a-b) := by field_simp; ring
    have ht : (1-z^2) * (z*(a*(1/(1-z)) - b*(1/(1+z)))) =
        z*(a-b)+z^2*(a+b) := by field_simp; ring
    have hA : 2+(p:ℝ)*(p+1)*z^2 ≤ a+b := ih.1
    have hB : 2*(p:ℝ)*z^2 ≤ z*(a-b) := ih.2
    have hA' : 2 ≤ a+b := by linarith only [hA,show 0 ≤ (p:ℝ)*(p+1)*z^2 by positivity]
    simp only [pow_succ _ p, Nat.cast_add, Nat.cast_one]
    constructor
    · apply le_of_mul_le_mul_left _ hd
      rw [hs]
      linarith only [hA,hB, show 0 ≤ ((p:ℝ)+1)*(p+1+1)*z^4 by positivity]
    · apply le_of_mul_le_mul_left _ hd
      rw [ht]
      linarith only [hB,mul_le_mul_of_nonneg_left hA' (sq_nonneg z),
        show 0 ≤ 2*((p:ℝ)+1)*z^4 by positivity]
def ratio (r : ℕ) : ℝ := (2*(r:ℝ)+1)/((r:ℝ)+1)

lemma ratio_ge (r : ℕ) : 1 ≤ ratio r := by
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α:=ℝ) r)]

lemma ratio_pos (r : ℕ) : 0 < ratio r := lt_of_lt_of_le zero_lt_one (ratio_ge _)

def back (r i : ℕ) : ℝ := (i:ℝ)/(3*(r:ℝ)+2-i)
def weight (r l i : ℕ) : ℝ := C (3*r+1) i ^ l
def prev (r l i : ℕ) : ℝ := back r i ^ l * weight r l i
def gap (r i : ℕ) : ℝ := (r:ℝ)+1-i

lemma weight_nonneg (r l i : ℕ) : 0 ≤ weight r l i := pow_nonneg (Cnonneg _ _) _

lemma gap_nonneg {r i : ℕ} (hi : i ≤ r) : 0 ≤ gap r i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  unfold gap
  linarith

lemma back_bounds {r i : ℕ} (hi : i ≤ r) : 0 ≤ back r i ∧ back r i ≤ 1/2 := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  unfold back
  exact ⟨by positivity, (div_le_iff₀ hd).2 (by linarith)⟩

lemma prev_succ {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    prev r l (i+1) = weight r l i := by
  have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
  have hd : 0 < 3*(r:ℝ)+2-(i+1) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have hc := Crec (n:=3*r+1) (k:=i) (by omega)
  push_cast at hc
  unfold prev weight back
  rw [← mul_pow]
  congr 1
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff hd.ne']
  linarith only [hc]

lemma next_weight (r l : ℕ) : weight r l (r+1) = ratio r ^ l * weight r l r := by
  have hc := Crec (n:=3*r+1) (k:=r) (by omega)
  push_cast at hc
  unfold weight ratio
  rw [← mul_pow]
  congr 1
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith only [hc]

lemma loss {r i : ℕ} (hi : i ≤ r) (l : ℕ) :
    2*((r:ℝ)+1)*(1 - (ratio r * back r i)^l) ≤ 3*(l:ℝ)*gap r i := by
  have hx : 0 ≤ ratio r * back r i := mul_nonneg (ratio_pos _).le (back_bounds hi).1
  have hp := one_add_mul_le_pow (show -2 ≤ ratio r * back r i - 1 by linarith) l
  rw [show 1 + (ratio r * back r i - 1) = ratio r * back r i by ring] at hp
  have hy : 2*((r:ℝ)+1)*(1-ratio r * back r i) ≤ 3*gap r i := by
    have hi' : (i:ℝ) ≤ r := by exact_mod_cast hi
    have hd : 0 < 3*(r:ℝ)+2-i := by linarith [Nat.cast_nonneg (α:=ℝ) r]
    have hd' : 0 < (r:ℝ)*3+2-i := by linarith
    unfold ratio back gap
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1-i by linarith)
      (show 0 ≤ 3*((r:ℝ)-i)+2 by linarith)]
  have hi₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*((r:ℝ)+1) by positivity)
  have hi₂ := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [hi₁,hi₂]

def total (r l : ℕ) := ∑ i ∈ range (r+1), weight r l i
def spread (r l : ℕ) := ∑ i ∈ range (r+1), gap r i * weight r l i

lemma total_pos (r l : ℕ) : 0 < total r l := by
  refine Finset.sum_pos' (fun i _ => weight_nonneg _ _ _) ⟨0, mem_range.mpr (by omega), ?_⟩
  simp [weight, C]

lemma shift_prev (r l : ℕ) (hl : 0 < l) (f : ℕ → ℝ) :
    (∑ i ∈ range (r+1), f i * prev r l i) =
    ∑ i ∈ range r, f (i+1) * weight r l i := by
  rw [sum_range_succ']
  have hz : prev r l 0 = 0 := by simp [prev, back, zero_pow hl.ne']
  rw [hz, mul_zero, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  rw [prev_succ (Finset.mem_range.mp hi).le]

lemma total_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), prev r l i) = total r l - weight r l r := by
  have ha := shift_prev r l hl (fun _ => 1)
  simp only [one_mul] at ha
  unfold total
  rw [ha, sum_range_succ, add_sub_cancel_right]

lemma spread_prev (r l : ℕ) (hl : 0 < l) :
    (∑ i ∈ range (r+1), gap r i * prev r l i) = spread r l - total r l := by
  unfold total spread
  rw [shift_prev r l hl, ← sum_sub_distrib, sum_range_succ]
  have hz : gap r r = 1 := by unfold gap; ring
  rw [hz, one_mul, sub_self, add_zero]
  refine sum_congr rfl (fun i hi => ?_)
  unfold gap
  push_cast
  ring

lemma spread_le (r l : ℕ) (hl : 0 < l) :
    (1-(1/2:ℝ)^l) * spread r l ≤ total r l := by
  have he (i : ℕ) (hi : i ∈ range (r+1)) :
      gap r i * prev r l i ≤ (1/2:ℝ)^l * (gap r i * weight r l i) := by
    have hi' : i ≤ r := by simpa using hi
    have hp := pow_le_pow_left₀ (back_bounds hi').1 (back_bounds hi').2 l
    unfold prev
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hp (mul_nonneg (gap_nonneg hi') (weight_nonneg _ _ _))
  have hs := Finset.sum_le_sum he
  rw [spread_prev r l hl, ← Finset.mul_sum] at hs
  change spread r l - total r l ≤ (1/2:ℝ)^l * spread r l at hs
  linarith

lemma loss_sum (r l : ℕ) (hl : 0 < l) :
    2*((r:ℝ)+1)*(total r l + weight r l (r+1) - ratio r ^ l * total r l) ≤
      3*(l:ℝ)*spread r l := by
  have hloc (i : ℕ) (hi : i ∈ range (r+1)) :
      2*((r:ℝ)+1)*(weight r l i - ratio r ^ l * prev r l i) ≤
        3*(l:ℝ)*(gap r i * weight r l i) := by
    have hx := mul_le_mul_of_nonneg_right (loss (show i ≤ r by simpa using hi) l)
      (weight_nonneg r l i)
    rw [mul_pow] at hx
    unfold prev
    linarith only [hx]
  have hs := Finset.sum_le_sum hloc
  rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, total_prev r l hl,
    ← Finset.mul_sum] at hs
  rw [next_weight]
  change 2*((r:ℝ)+1)*(total r l - ratio r ^ l * (total r l - weight r l r)) ≤
    3*(l:ℝ)*spread r l at hs
  linarith only [hs]

lemma split_power (k p : ℕ) :
    D (k+1) (p+1) = ∑ i ∈ range (k+1),
      C k i * (C (k+1) i ^ p + C (k+1) (i+1) ^ p) := by
  let g (i : ℕ) := C k i * C (k+1) i ^ p
  let h (i : ℕ) := C k i * C (k+1) (i+1) ^ p
  have hf (i : ℕ) : C (k+1) (i+1) ^ (p+1) = g (i+1)+h i := by
    have hp : C (k+1) (i+1) = C k i + C k (i+1) := by
      simp [C, Nat.choose_succ_succ']
    unfold g h
    rw [pow_succ, ← add_mul, add_comm (C k (i+1)), ← hp, mul_comm]
  have hg : (∑ i ∈ range (k+1), g (i+1)) + 1 = ∑ i ∈ range (k+1), g i := by
    have he := sum_range_succ' g (k+1)
    rw [sum_range_succ g (k+1)] at he
    rw [show g 0 = 1 by simp [g,C], show g (k+1)=0 by simp [g,C], add_zero] at he
    exact he.symm
  unfold D
  rw [sum_range_succ']
  simp only [hf, sum_add_distrib, show C (k+1) 0 = 1 by simp [C], one_pow, mul_add]
  change _ = (∑ i ∈ range (k+1), g i) + ∑ i ∈ range (k+1), h i
  linarith only [hg]

def base (n : ℝ) := 2*n/(n+1)

lemma scaled {k i : ℕ} (hi : i ≤ k) (p : ℕ) :
    let n := (k:ℝ)+1
    base n ^ p * (2*C k i^(p+1) + (p:ℝ)*(p+1)/(n+1)^2 *
      ((2*(i:ℝ)-k)^2*C k i^(p+1))) ≤
      C k i * (C (k+1) i ^ p + C (k+1) (i+1) ^ p) := by
  let n := (k:ℝ)+1
  let z := (2*(i:ℝ)-k)/(n+1)
  have hi' : (i:ℝ) ≤ k := by exact_mod_cast hi
  have hn : 0 < n := by unfold n; positivity
  have ha : 0 < n-i := by unfold n; linarith
  have h₁ : 0 < 1-z := by
    unfold z
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    unfold n
    linarith
  have h₂ : 0 < 1+z := by
    have hh : -1 < z := by
      unfold z
      rw [lt_div_iff₀ (by positivity)]
      unfold n
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    linarith
  have hz : z^2 < 1 := by nlinarith [mul_pos h₁ h₂]
  have he : C (k+1) i = C k i * (base n * (1/(1-z))) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_mul_succ_eq k i)
    simp only [Nat.cast_mul,Nat.cast_sub (show i≤k+1 by omega),Nat.cast_add,Nat.cast_one] at h
    have hr : base n * (1/(1-z)) = n/(n-i) := by
      unfold base
      field_simp
      unfold z n
      field_simp
      ring
    rw [hr, ← mul_div_assoc,eq_div_iff ha.ne']
    exact h.symm
  have hf : C (k+1) (i+1) = C k i * (base n * (1/(1+z))) := by
    have h := congrArg (fun j : ℕ => (j:ℝ)) (Nat.add_one_mul_choose_eq k i)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    have hr : base n * (1/(1+z)) = n/((i:ℝ)+1) := by
      unfold base
      field_simp
      unfold z n
      field_simp
      ring
    rw [hr, ← mul_div_assoc, eq_div_iff (by positivity),mul_comm (C k i)]
    exact h.symm
  have hb : 0 ≤ base n := by unfold base; positivity
  have hm := mul_le_mul_of_nonneg_left (reciprocal hz p).1
    (mul_nonneg (pow_nonneg hb p) (pow_nonneg (Cnonneg k i) (p+1)))
  rw [he,hf]
  simp only [mul_pow,pow_succ _ p] at hm ⊢
  rw [show z^2=(2*(i:ℝ)-k)^2/(n+1)^2 by unfold z; rw [div_pow]] at hm
  unfold n at hm ⊢
  simp only [div_eq_mul_inv] at hm ⊢
  linarith only [hm]

lemma Dlower (k p : ℕ) :
    let n := (k:ℝ)+1
    base n ^ p * (2 + (p:ℝ)*(n-(p+1))/(n+1)^2) * D k (p+1) ≤ D (k+1) (p+1) := by
  let n := (k:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  have hw : 0 ≤ base n ^ p := pow_nonneg (by unfold base; positivity) _
  have hs := sum_le_sum (s:=range (k+1)) (fun i hi =>
    scaled (k:=k) (i:=i) (by simpa using hi) p)
  dsimp only at hs ⊢
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [split_power]
  refine le_trans ?_ hs
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  have hv := variance k (p+1) (by omega)
  push_cast at hv
  have hu := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (p:ℝ)/(n+1)^2 by positivity)
  unfold n D V at hu
  unfold D
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hu]

def errTerm (n l : ℝ) := 1-3*(l^2-1)/(2*n)

lemma alg (n p : ℝ) (hn : 0 < n) (hp : 0 ≤ p) :
    (2*n-1)/n + errTerm n (p+1)/n ≤
      (1-p/(2*n))*(2+p*(n-(p+1))/(n+1)^2) := by
  unfold errTerm
  field_simp
  linarith only [show 0 ≤ p*((p^2+7*p+10)*n+3*p+6) by positivity]

lemma base_lower (n : ℝ) (hn : 1 ≤ n) (p : ℕ) :
    ((2*n-1)/n) ^ p * (1-(p:ℝ)/(2*n)) ≤ base n ^ p := by
  have hp : 0 < n := by linarith
  have ht : 0 ≤ (2*n-1)/n := div_nonneg (by linarith) hp.le
  have h₀ : -1 ≤ -(1/(2*n)) := by field_simp; linarith
  have ha : ((2*n-1)/n)*(1+ -(1/(2*n))) ≤ base n := by
    unfold base
    field_simp
    linarith
  have hh := one_add_mul_le_pow (show -2 ≤ -(1/(2*n)) by linarith) p
  have hm := pow_le_pow_left₀ (mul_nonneg ht (show 0 ≤ 1+ -(1/(2*n)) by linarith)) ha p
  rw [mul_pow] at hm
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  exact le_trans (le_of_eq (by ring)) hh

lemma Dfac (k p : ℕ) (hk : p ≤ k) :
    let n := (k:ℝ)+1
    (ratio k ^ (p+1) + ratio k ^ p * errTerm n (p+1)/n) * D k (p+1) ≤
      D (k+1) (p+1) := by
  let n := (k:ℝ)+1
  have hn : 1 ≤ n := by unfold n; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hp : 0 < n := by linarith
  have hr : ratio k = (2*n-1)/n := by unfold ratio n; ring
  have he : (p:ℝ)+1 ≤ n := by
    unfold n
    exact add_le_add_left (by exact_mod_cast hk) _
  have hc : 0 ≤ 2+(p:ℝ)*(n-(p+1))/(n+1)^2 :=
    add_nonneg (by norm_num) (div_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr he)) (sq_nonneg _))
  refine le_trans ?_ (Dlower k p)
  apply mul_le_mul_of_nonneg_right _ (Dpos _ _).le
  rw [pow_succ, show ratio k ^ p * errTerm n (p+1)/n =
    ratio k ^ p * (errTerm n (p+1)/n) by ring, ← mul_add]
  have hbase : ratio k ^ p * (1-(p:ℝ)/(2*n)) ≤ base n ^ p := by
    rw [hr]; exact base_lower n hn p
  have hm := mul_le_mul_of_nonneg_right hbase hc
  rw [mul_assoc] at hm
  refine le_trans ?_ hm
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (ratio_pos _).le _)
  rw [hr]
  exact alg n p hp (by positivity)

lemma Nfac (k l : ℕ) (hl : 4 ≤ l) :
    total k l + weight k l (k+1) ≤
      (ratio k ^ l + 8*(l:ℝ)/(5*((k:ℝ)+1))) * total k l := by
  have hp : (1/2:ℝ)^l ≤ 1/16 := by
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl).trans
      (by norm_num)
  have hw : 0 ≤ spread k l := by
    exact sum_nonneg (fun i hi =>
      mul_nonneg (gap_nonneg (show i ≤ k by simpa using hi)) (weight_nonneg _ _ _))
  have hb : (15/16:ℝ)*spread k l ≤ total k l := le_trans
    (mul_le_mul_of_nonneg_right (by linarith : (15/16:ℝ) ≤ 1-(1/2:ℝ)^l) hw)
    (spread_le k l (by omega))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 5*((k:ℝ)+1))
  rw [show 5*((k:ℝ)+1)*((ratio k ^ l + 8*(l:ℝ)/(5*((k:ℝ)+1))) * total k l) =
      5*((k:ℝ)+1)*ratio k ^ l*total k l + 8*l*total k l by field_simp]
  linarith only [loss_sum k l (by omega),mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg (α:=ℝ) l)]

lemma power_bound {t : ℝ} (ht : 31/16 ≤ t) {p : ℕ} (hp : 6 ≤ p) :
    7*((p:ℝ)+1) ≤ t^p := by
  induction p, hp using Nat.le_induction with
  | base =>
    have hb := pow_le_pow_left₀ (by norm_num) ht 6
    norm_num at hb ⊢
    exact le_trans (by norm_num) hb
  | succ p hp ih =>
    have hp' : (6:ℝ) ≤ p := by exact_mod_cast hp
    rw [pow_succ, Nat.cast_succ]
    have ht' : 0 ≤ t := by linarith
    exact le_trans (by linarith)
      (mul_le_mul ih ht (by norm_num : (0:ℝ) ≤ 31/16) (pow_nonneg ht' _))

def Outer (k l : ℕ) : Prop := 7 ≤ l ∧ 2*l^2 ≤ k+1

lemma outer_coeff {k p : ℕ} (h : Outer k (p+1)) :
    8*((p:ℝ)+1)/5 < ratio k ^ p * errTerm ((k:ℝ)+1) (p+1) := by
  have hr := ratio_pos k
  obtain ⟨hp,h⟩ := h
  have hp' : (6:ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hh : (2:ℝ)*((p:ℝ)+1)^2 ≤ (k:ℝ)+1 := by exact_mod_cast h
  have ha : (31:ℝ)/16 ≤ ratio k := by
    unfold ratio
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hb : (1:ℝ)/4 ≤ errTerm ((k:ℝ)+1) ((p:ℝ)+1) := by
    unfold errTerm
    field_simp
    linarith
  have h₁ := power_bound ha (show 6≤p by omega)
  exact lt_of_lt_of_le (by linarith) (mul_le_mul h₁ hb (by norm_num) (by positivity))

def Descent (k l : ℕ) : Prop :=
    (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) <
    (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l)

lemma outer_descent {k l : ℕ} (h : Outer k l) : Descent k l := by
  have hl : 4 ≤ l := le_trans (by decide) h.1
  have hkl : l ≤ k+1 := by nlinarith [h.2]
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, l=p+1 := ⟨l-1,by omega⟩
  have hu := Nfac k (p+1) hl
  have hv := Dfac k p (by omega)
  have hx : 8*(↑(p+1):ℝ)/(5*((k:ℝ)+1)) <
      ratio k ^ p * errTerm ((k:ℝ)+1) (p+1) / ((k:ℝ)+1) := by
    rw [div_mul_eq_div_div, Nat.cast_succ]
    exact div_lt_div_of_pos_right (outer_coeff h) (by positivity)
  have hn := mul_lt_mul_of_pos_right
    (show ratio k ^ (p+1)+_ < ratio k ^ (p+1)+_ from add_lt_add_right hx _)
    (total_pos k (p+1))
  have he := mul_lt_mul_of_pos_right (lt_of_le_of_lt hu hn) (Dpos k (p+1))
  have ht : (total k (p+1) + weight k (p+1) (k+1))*D k (p+1) <
      total k (p+1)*D (k+1) (p+1) := by
    linarith only [he, mul_le_mul_of_nonneg_left hv (total_pos k (p+1)).le]
  unfold total weight D C at ht
  unfold Descent
  rw [sum_range_succ (fun i => (3*k+1).choose i ^ (p+1)) (k+1)]
  exact_mod_cast ht

lemma upper_cell (n x y t : ℝ) (hn : 0 < n) (hx : 0 ≤ x)
    (ht : n+1 ≤ 2*t) (h : n*y=x*t) : x ≤ base n*y := by
  unfold base
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,mul_le_mul_of_nonneg_left ht hx]

lemma upper_point {k i : ℕ} (he : Even k) (hi : i ≤ k) (l : ℕ) :
    C (k+1) (i+1)^l ≤ base ((k:ℝ)+1)^l*(C k i^l+C k (i+1)^l) := by
  have hp : 0 < base ((k:ℝ)+1) := by unfold base; positivity
  have hc := Cnonneg (k+1) (i+1)
  obtain ⟨b,hb⟩ := he
  by_cases h : k+2 ≤ 2*(i+1)
  · have h' : (k:ℝ)+1+1 ≤ 2*((i:ℝ)+1) := by exact_mod_cast h
    have hw := congrArg (fun j : ℕ => (j:ℝ)) (Nat.add_one_mul_choose_eq k i)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hw
    have hc' := upper_cell _ _ (C k i) _ (by positivity) hc h' hw
    have h₁ := pow_le_pow_left₀ hc hc' l
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (pow_nonneg (Cnonneg _ _) _)) (pow_nonneg hp.le _))
  · have h' : (k:ℝ)+1+1 ≤ 2*((k:ℝ)+1-((i:ℝ)+1)) := by
      have ht : 2*((i:ℝ)+1) ≤ k := by exact_mod_cast (show 2*(i+1)≤k by omega)
      linarith
    have hw := congrArg (fun j : ℕ => (j:ℝ)) (Nat.choose_mul_succ_eq k (i+1))
    simp only [Nat.cast_mul,Nat.cast_sub (show i+1 ≤ k+1 by omega),Nat.cast_add,
      Nat.cast_one] at hw
    rw [mul_comm] at hw
    have hc' := upper_cell _ _ (C k (i+1)) _ (by positivity) hc h' hw
    have h₁ := pow_le_pow_left₀ hc hc' l
    rw [mul_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (pow_nonneg (Cnonneg _ _) _)) (pow_nonneg hp.le _))

lemma Dupper {k l : ℕ} (he : Even k) (hl : 0 < l) :
    D (k+1) l ≤ 2*base ((k:ℝ)+1)^l * D k l := by
  have hs := sum_le_sum (s:=range (k+1)) (fun i hi =>
    upper_point he (i:=i) (by simpa using hi) l)
  rw [← Finset.mul_sum,sum_add_distrib] at hs
  have hu := sum_range_succ' (fun i => C k i^l) (k+1)
  rw [sum_range_succ] at hu
  rw [show C k 0=1 by simp [C],show C k (k+1)=0 by simp [C],one_pow,
    zero_pow hl.ne',add_zero] at hu
  have hb : 1 ≤ base ((k:ℝ)+1) := by
    unfold base
    rw [le_div_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  unfold D
  rw [sum_range_succ', show C (k+1) 0=1 by simp [C],one_pow]
  linarith only [hs,one_le_pow₀ hb (n:=l),congrArg (fun x : ℝ => base ((k:ℝ)+1)^l*x) hu]

lemma Nlower (k l : ℕ) (hl : 0 < l) :
    ratio k^l * total k l ≤ total k l + weight k l (k+1) := by
  have hr : ratio k ≤ 2 := by
    unfold ratio
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h (i : ℕ) (hi : i ∈ range (k+1)) :
      ratio k^l * prev k l i ≤ weight k l i := by
    obtain ⟨h₀,h₁⟩ := back_bounds (r:=k) (i:=i) (by simpa using hi)
    have ht := mul_le_mul hr h₁ h₀ (by norm_num)
    have hp := pow_le_one₀ (mul_nonneg (ratio_pos _).le h₀) (show ratio k*back k i ≤ 1 by linarith) (n:=l)
    unfold prev
    rw [← mul_assoc,← mul_pow]
    exact mul_le_of_le_one_left (weight_nonneg _ _ _) hp
  have hs := sum_le_sum h
  rw [← Finset.mul_sum,total_prev k l hl,mul_sub,← next_weight] at hs
  change _ ≤ total k l at hs
  linarith only [hs]

lemma high_power {k l : ℕ} (hk : 41 ≤ k) (hl : 5*(k+1) ≤ 3*l) :
    2*base ((k:ℝ)+1)^l < ratio k^l := by
  let n := (k:ℝ)+1
  let x := (n-1)/(2*n^2)
  have hn : 42 ≤ n := by
    unfold n
    linarith [show (41:ℝ) ≤ k by exact_mod_cast hk]
  have hn' : 0 < n := by linarith
  have hx : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have ht : ratio k = (1+x)*base n := by
    have h : ratio k=(2*n-1)/n := by unfold n ratio; ring
    rw [h]
    unfold x base
    field_simp
    ring
  let j := l/4
  have hj : 4*j ≤ l := by unfold j; omega
  have hj' : 5*n ≤ 12*(j:ℝ)+9 := by
    unfold n
    exact_mod_cast (show 5*(k+1) ≤ 12*j+9 by unfold j; omega)
  have h₁ : (119:ℝ)/100 ≤ (1+x)^j := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ x) j)
    unfold x
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hj' (show 0 ≤ n-1 by linarith)]
  have h₂ : (2:ℝ) < (1+x)^l := by
    have hh := pow_le_pow_left₀ (by norm_num) h₁ 4
    rw [← pow_mul] at hh
    exact lt_of_lt_of_le (by norm_num) (hh.trans
      (pow_le_pow_right₀ (by linarith) (show j*4 ≤ l by omega)))
  rw [ht,mul_pow]
  exact mul_lt_mul_of_pos_right h₂ (by unfold base; positivity)

lemma high_ascent {k l : ℕ} (hk : 41 ≤ k) (he : Even k) (hl : 5*(k+1) ≤ 3*l) :
    (∑ i ∈ range (k+1), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+2), (k+1).choose i ^ l) <
      (∑ i ∈ range (k+2), (3*k+1).choose i ^ l) * (∑ i ∈ range (k+1), k.choose i ^ l) := by
  have h := lt_of_le_of_lt (Dupper he (l:=l) (by omega))
    (mul_lt_mul_of_pos_right (high_power hk hl) (Dpos _ _))
  have ht : total k l * D (k+1) l < (total k l + weight k l (k+1))*D k l := by
    linarith only [mul_lt_mul_of_pos_left h (total_pos k l),
      mul_le_mul_of_nonneg_right (Nlower k l (by omega)) (Dpos k l).le]
  unfold total weight D C at ht
  rw [sum_range_succ (fun i => (3*k+1).choose i ^ l) (k+1)]
  exact_mod_cast ht

end
end GPOuter

/-!
The 3-adic argument uses only the ternary prefix guaranteed by the parent.
The Pascal blocks and signed Lucas weights below adapt our earlier H1 in
that reduction. A prefix sum and its two boundary values suffice here.
-/

namespace OddTernary

abbrev R := ZMod 9

def C (n i : ℕ) : R := n.choose i
lemma pas (n i : ℕ) : C (n+1) (i+1) = C n i + C n (i+1) := by
  simp only [C,Nat.choose_succ_succ',Nat.cast_add]
lemma cz (n : ℕ) : C n 0 = 1 := by simp [C]
lemma cedge (n i : ℕ) : C n i * ((n:R)-i) = C n (i+1) * (i+1:R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.add_one_mul_choose_eq n i)
  simp only [Nat.choose_succ_succ',Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  unfold C
  linear_combination h
lemma triple (n i : ℕ) :
    C (n+3) (i+3) = C n i + 3*C n (i+1) + 3*C n (i+2) + C n (i+3) := by
  change C (n+1+1+1) (i+1+1+1) = _
  simp only [pas]
  ring
lemma nine : (9:R) = 0 := by decide
lemma block0 (n i : ℕ) :
    C (3*n) (3*i) = C n i ∧
    C (3*n) (3*i+1) = 3*((n:R)-i)*C n i ∧
    C (3*n) (3*i+2) = 3*((n:R)-i)*C n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [C]
    | succ i =>
      have h : ∀ j : ℕ, 0 < j → C 0 j = 0 := fun j hj => by
        simp [C,Nat.choose_eq_zero_of_lt hj]
      rw [mul_zero,h _ (by omega),h (i+1) (by omega),h _ (by omega),h _ (by omega)]
      simp
  | succ n ih =>
    rw [Nat.mul_succ]
    cases i with
    | zero =>
      obtain ⟨_,h1,h2⟩ := ih 0
      rw [mul_zero, Nat.cast_zero, sub_zero, Nat.cast_succ, cz, cz]
      simp only [mul_zero,Nat.cast_zero,sub_zero,cz] at h1 h2
      have hl (m : ℕ) : C (m+3) 1 = 3 + C m 1 := by
        change C (m+1+1+1) (0+1) = _
        simp only [pas,cz]
        ring
      have hr (m : ℕ) : C (m+3) 2 = 3 + 3 * C m 1 + C m 2 := by
        change C (m+1+1+1) (0+1+1) = _
        simp only [pas,cz]
        ring
      rw [hl,hr,h1,h2]
      exact ⟨rfl, by ring, by linear_combination (n:R)*nine⟩
    | succ i =>
      obtain ⟨ha,hb,hc⟩ := ih i
      obtain ⟨hd,he,hf⟩ := ih (i+1)
      rw [Nat.mul_succ] at hd he hf ⊢
      have tt (j : ℕ) : C (3*n+3) (3*i+3+j) =
          C (3*n) (3*i+j) + 3*C (3*n) (3*i+j+1) +
          3*C (3*n) (3*i+j+2) + C (3*n) (3*i+3+j) := by
        rw [show 3*i+3+j = 3*i+j+3 from by omega, triple]
      rw [tt 0,tt 1,tt 2]
      simp only [Nat.add_zero, show 3*i+1+1 = 3*i+2 by omega,
        show 3*i+2+1 = 3*i+3 by omega,
        show 3*i+2+2 = 3*i+3+1 by omega]
      rw [ha,hb,hc,hd,he,hf,pas,Nat.cast_succ,Nat.cast_succ]
      refine ⟨?_,?_,?_⟩
      · linear_combination (2*((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-i)*C n i)*nine
      · linear_combination (((n:R)-(i+1))*C n (i+1))*nine

lemma block1 (n i : ℕ) :
    C (3*n+1) (3*i) = (1+3*(i:R))*C n i ∧
    C (3*n+1) (3*i+1) = (1+3*((n:R)-i))*C n i ∧
    C (3*n+1) (3*i+2) = 6*((n:R)-i)*C n i := by
  obtain ⟨a,b,c⟩ := block0 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1) (3*j+2+1) = _
      rw [pas, (block0 n j).2.2, a, Nat.cast_succ]
      linear_combination 3 * cedge n j
  · rw [pas,a,b]; ring
  · change C (3*n+1) (3*i+1+1) = _
    rw [pas,b,c]; ring
lemma block2 (n i : ℕ) :
    C (3*n+2) (3*i) = C n i ∧
    C (3*n+2) (3*i+1) = (2+3*(n:R))*C n i ∧
    C (3*n+2) (3*i+2) = C n i := by
  obtain ⟨a,b,c⟩ := block1 n i
  refine ⟨?_,?_,?_⟩
  · cases i with
    | zero => simp [cz]
    | succ j =>
      rw [Nat.mul_succ] at a ⊢
      change C (3*n+1+1) (3*j+2+1) = _
      rw [pas, (block1 n j).2.2, a, Nat.cast_succ]
      linear_combination 6 * cedge n j + ((j+1:R)*C n (j+1))*nine
  · change C (3*n+1+1) (3*i+1) = _
    rw [pas,a,b]; ring
  · change C (3*n+1+1) (3*i+1+1) = _
    rw [pas,b,c]
    linear_combination (((n:R)-i)*C n i)*nine

def expn (q : Bool) : ℕ := if q then 7 else 3
def alpha (q : Bool) : R := if q then 3 else 0
def beta (q : Bool) : R := if q then 2 else 8

variable (q : Bool)

def W (n i : ℕ) := C n i ^ expn q
def P (n i : ℕ) := ∑ j ∈ range i, W q n j
def a (m i t s : ℕ) : R :=
  if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 0 then 1+alpha q*(i:R) else if s = 1 then 1+alpha q*((m:R)-i) else 0)
  else if s = 1 then beta q+alpha q*(m:R) else 1
def H (m t : ℕ) : R := if t = 0 then 1 else if t = 1 then 2+alpha q*(m:R) else 2+beta q+alpha q*(m:R)
def L (m i t r : ℕ) : R :=
  if r = 0 then 0 else if r = 1 then a q m i t 0 else a q m i t 0 + a q m i t 1

lemma six_mod (n : ℕ) : alpha q*(n:R) = alpha q*((n%3:ℕ):R) := by
  have h := congrArg (fun x : ℕ => (x:R)) (Nat.mod_add_div n 3)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  cases q
  · simp [alpha]
  · change 3*(n:R) = 3*((n%3:ℕ):R)
    linear_combination (-3)*h + ((n/3:ℕ):R)*nine

lemma a_mod (m i t s : ℕ) : a q m i t s = a q (m%3) (i%3) t s := by
  simp only [a,mul_sub,six_mod q m,six_mod q i]

lemma H_mod (m t : ℕ) : H q m t = H q (m%3) t := by
  simp only [H,six_mod q m]

lemma L_mod (m i t s : ℕ) : L q m i t s = L q (m%3) (i%3) t s := by
  simp only [L, a_mod q m i]

lemma weights (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    W q (3*n+t) (3*i+s) = a q n i t s * W q n i := by
  have aux : ∀ x : R, (3*x)^(expn q) = 0 ∧ (6*x)^(expn q) = 0 ∧
      (1+3*x)^(expn q) = 1+alpha q*x ∧ (2+3*x)^(expn q) = beta q+alpha q*x := by cases q <;> decide
  obtain ⟨ha,hb,hc⟩ := block0 n i
  obtain ⟨hd,he,hf⟩ := block1 n i
  obtain ⟨hg,hh,hi⟩ := block2 n i
  interval_cases t <;> interval_cases s <;>
    simp only [W, Nat.add_zero, ha, hb, hc, hd, he, hf, hg, hh, hi, mul_pow, a,
      (aux ((n:R)-i)).1,(aux ((n:R)-i)).2.1,(aux (i:R)).2.2.1,
      (aux ((n:R)-i)).2.2.1,(aux (n:R)).2.2.2] <;> simp

lemma rowsum (n m t : ℕ) (ht : t < 3) :
    P q (3*n+t) (3*m) = H q n t * P q n m := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    rw [Nat.mul_succ,show 3*m+3 = 3*m+1+1+1 from rfl]
    have h : a q n m t 0 + a q n m t 1 + a q n m t 2 = H q n t := by
      interval_cases t <;> simp [a,H] <;> ring
    unfold P at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show W q (3*n+t) (3*m) = _ from weights q n m t 0 ht (by decide),
        weights q n m t 1 ht (by decide),show W q (3*n+t) (3*m+1+1) = _ from
          weights q n m t 2 ht (by decide)]
    linear_combination W q n m * h

lemma partialSum (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    P q (3*n+t) (3*i+r) = H q n t * P q n i + L q n i t r * W q n i := by
  have e (m j : ℕ) : P q m (j+1) = P q m j + W q m j := sum_range_succ _ _
  have w : W q (3*n+t) (3*i) = a q n i t 0 * W q n i := weights q n i t 0 ht (by decide)
  interval_cases r
  · simp [rowsum q n i t ht,L]
  · rw [e,rowsum q n i t ht,w]; simp [L]
  · change P q _ (3*i+1+1) = _
    rw [e,e,rowsum q n i t ht,w,weights q n i t 1 ht (by decide)]
    simp [L]; ring

structure St where
  i : ℕ
  r : ℕ
  p : R
  b : R
  z : R
  deriving DecidableEq

def st (k : ℕ) : St :=
  ⟨k/3%3,k%3,P q k (k/3),W q k (k/3),W q k (k/3+1)⟩

def go (s : St) (t : ℕ) : St :=
  ⟨s.r,t,H q s.r t*s.p + L q s.r s.i t s.r*s.b,
   a q s.r s.i t s.r*s.b,
   if s.r = 2 then a q s.r ((s.i+1)%3) t 0*s.z else a q s.r s.i t (s.r+1)*s.b⟩

lemma st_go (k t : ℕ) (ht : t < 3) : st q (3*k+t) = go q (st q k) t := by
  let i := k/3
  let r := k%3
  have hr : r < 3 := Nat.mod_lt _ (by decide)
  have hk : 3*i+r = k := by unfold i r; omega
  have h1 : P q (3*k+t) k = H q r t * P q k i + L q r (i%3) t r * W q k i := by
    have h := partialSum q k i t r ht hr
    rw [hk, H_mod, L_mod] at h
    exact h
  have h2 : W q (3*k+t) k = a q r (i%3) t r * W q k i := by
    have h := weights q k i t r ht hr
    rw [hk,a_mod] at h
    exact h
  have h3 : W q (3*k+t) (k+1) =
      if r = 2 then a q r ((i%3+1)%3) t 0*W q k (i+1) else a q r (i%3) t (r+1)*W q k i := by
    split
    · have h := weights q k (i+1) t 0 ht (by decide)
      rw [show 3*(i+1)+0=k+1 by omega,a_mod,show (i+1)%3=(i%3+1)%3 by omega] at h
      exact h
    · have h := weights q k i t (r+1) ht (by omega)
      rw [show 3*i+(r+1)=k+1 by omega,a_mod] at h
      exact h
  unfold st go
  simp only [show (3*k+t)/3=k by omega,show (3*k+t)%3=t by omega]
  rw [h1,h2,h3]

lemma times_nonzero (x y : R) (hx : x^6 = 1) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro h
  apply hy
  calc y = 1*y := (one_mul y).symm
       _ = x^5*(x*y) := by rw [←hx,pow_succ,mul_assoc]
       _ = 0 := by rw [h,mul_zero]

end OddTernary

namespace OddTernary

def heads : List (ℕ × St) :=
  [⟨1,⟨0,1,0,1,1⟩⟩,⟨2,⟨1,1,1,4,0⟩⟩,⟨3,⟨1,1,3,4,0⟩⟩,
   ⟨4,⟨1,1,4,4,0⟩⟩,⟨5,⟨1,1,0,4,0⟩⟩,⟨0,⟨1,1,7,4,0⟩⟩,⟨1,⟨1,1,6,4,0⟩⟩]

lemma head_go (x : ℕ × St) (hx : x ∈ heads) :
    ((x.1+1)%6,go true x.2 1) ∈ heads := by
  revert x
  decide +kernel

def front (s k : ℕ) : Prop :=
  ∃ u d : ℕ, 2*u+1=3^s ∧ (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d

def chi (x : R) : ℤ := if x^3 = 1 then 1 else if x^3 = -1 then -1 else 0
lemma chi_mul (x y : R) : chi (x*y) = chi x * chi y := by
  revert x y
  decide
lemma chi_pow (x : R) : chi (x^7) = chi x := by revert x; decide

def V (n i : ℕ) : ℤ := chi (C n i)
def T (n i : ℕ) : ℤ := ∑ j ∈ range i, V n j
def digit (t s : ℕ) : ℤ := if t = 0 then (if s = 0 then 1 else 0)
  else if t = 1 then (if s = 2 then 0 else 1)
  else if s = 1 then -1 else 1
def fullDigit (t : ℕ) : ℤ := if t = 1 then 2 else 1
def before (t r : ℕ) : ℤ :=
  if r = 0 then 0 else if r = 1 then digit t 0 else digit t 0 + digit t 1
lemma weight_sign (n i t s : ℕ) (ht : t < 3) (hs : s < 3) :
    V (3*n+t) (3*i+s) = digit t s * V n i := by
  have hw := weights true n i t s ht hs
  have hh := congrArg chi hw
  rw [chi_mul] at hh
  simp only [W, expn, if_true, chi_pow] at hh
  have ha : chi (a true n i t s) = digit t s := by
    rw [a_mod]
    generalize hn : n%3 = u
    generalize hi : i%3 = v
    have hu : u < 3 := by omega
    have hv : v < 3 := by omega
    interval_cases u <;> interval_cases v <;> interval_cases t <;> interval_cases s <;> decide
  rw [ha] at hh
  exact hh

lemma sign_group (n m t : ℕ) (ht : t < 3) :
    T (3*n+t) (3*m) = fullDigit t * T n m := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    rw [Nat.mul_succ, show 3*m+3 = 3*m+1+1+1 by omega]
    have h : digit t 0 + digit t 1 + digit t 2 = fullDigit t := by
      interval_cases t <;> decide
    unfold T at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ, ih,sum_range_succ]
    rw [show V (3*n+t) (3*m) = _ from weight_sign n m t 0 ht (by decide),
        weight_sign n m t 1 ht (by decide),show V (3*n+t) (3*m+1+1) = _ from
          weight_sign n m t 2 ht (by decide)]
    linear_combination V n m * h

lemma sign_partial (n i t r : ℕ) (ht : t < 3) (hr : r < 3) :
    T (3*n+t) (3*i+r) = fullDigit t * T n i + before t r * V n i := by
  have e (m j : ℕ) : T m (j+1) = T m j + V m j := sum_range_succ _ _
  have w : V (3*n+t) (3*i) = digit t 0 * V n i := weight_sign n i t 0 ht (by decide)
  interval_cases r
  · simp [sign_group n i t ht,before]
  · rw [e,sign_group n i t ht,w]; simp [before]
  · change T _ (3*i+1+1) = _
    rw [e,e,sign_group n i t ht,w,weight_sign n i t 1 ht (by decide)]
    simp [before]; ring

lemma sign_go (k t : ℕ) (ht : t < 3) :
    T (3*k+t) ((3*k+t)/3) = fullDigit t * T k (k/3) + before t (k%3) * V k (k/3) ∧
    V (3*k+t) ((3*k+t)/3) = digit t (k%3) * V k (k/3) := by
  rw [show (3*k+t)/3=k by omega]
  have h := sign_partial k (k/3) t (k%3) ht (by omega)
  have h' := weight_sign k (k/3) t (k%3) ht (by omega)
  rw [show 3*(k/3)+k%3=k by omega] at h h'
  exact ⟨h,h'⟩

lemma chi_fact (x : R) :
    (chi x = 0 ∧ 3*x = 0) ∨
    ((chi x)^2 = 1 ∧ x^7 = x ∧ 3*(x^7-(chi x:R)) = 0 ∧
       (x^7-(chi x:R))*(x^2-1) = 0 ∧
       (chi x:R)*(x^2-1) = 2*(x^7-(chi x:R))) := by
  revert x
  decide

lemma unit_base {x : R} (hs : (chi x)^2=1) {u : ℕ} (hu : Odd u) :
    x^u = (chi x:R) + u*(x^7-(chi x:R)) := by
  obtain ⟨j,rfl⟩ := hu
  rcases chi_fact x with hz|⟨_,hx,_,hm,ha⟩
  · simp [hz.1] at hs
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add, ih, Nat.cast_add (2*j+1) 2, Nat.cast_ofNat]
    linear_combination ha + (↑(2*j+1):R)*hm

lemma unit_lift (x : ℤ) {u : ℕ} (hu : Odd u) (v : ℕ) (hs : (chi (x:R))^2 = 1) :
    ∃ b : ℤ, x^(3^v*u) = chi (x:R) + (3:ℤ)^v *
      ((u:ℤ)*(x^7-chi (x:R))+9*b) := by
  have hd : (3:ℤ) ∣ x^7-chi (x:R) := by
    have hz : (9:ℤ) ∣ 3*(x^7-chi (x:R)) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rcases chi_fact (x:R) with ht|ht
      · simp [ht.1] at hs
      exact ht.2.2.1
    omega
  induction v with
  | zero =>
    have hz : (9:ℤ) ∣ x^u - (chi (x:R) + (u:ℤ)*(x^7-chi (x:R))) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (unit_base hs hu)
    obtain ⟨b,hb⟩ := hz
    refine ⟨b,?_⟩
    simp only [pow_zero, one_mul]
    linarith only [hb]
  | succ v ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := hd
    let w := (u:ℤ)*d+3*b
    refine ⟨b + chi (x:R)*(3:ℤ)^v*w^2 + ((3:ℤ)^v)^2*w^3,?_⟩
    rw [show 3^(v+1)*u = 3^v*u*3 by rw [pow_succ]; ring, pow_mul, hb, hd, pow_succ (3:ℤ)]
    unfold w
    linear_combination (chi (x:R)+9*(3:ℤ)^v*((u:ℤ)*d+3*b))*hs

lemma lift_size {l : ℕ} (hl : 4 ≤ l) (v : ℕ) (hv : 3^v ∣ l) :
    v+2 ≤ l := by
  by_cases hz : v = 0
  · omega
  have hv' : 1 ≤ v := by omega
  have hp : ∀ n : ℕ, 1 ≤ n → n+2 ≤ 3^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  exact le_trans (hp v hv') (Nat.le_of_dvd (by omega) hv)

lemma full_lift (x : ℤ) {u v : ℕ} (hu : Odd u) (hl : 4 ≤ 3^v*u) :
    ∃ b : ℤ, x^(3^v*u) = chi (x:R) + (3:ℤ)^v *
      ((u:ℤ)*(x^7-chi (x:R))+9*b) := by
  rcases chi_fact (x:R) with ⟨hz,hx⟩|hs
  · have hd : (3:ℤ) ∣ x := by
      have h9 : (9:ℤ) ∣ 3*x := by
        rw [← show ((9:ℕ):ℤ)=9 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact hx
      omega
    have hv := lift_size hl v (dvd_mul_right _ _)
    obtain ⟨a,ha⟩ : (3:ℤ)^(v+2) ∣ x^(3^v*u) :=
      (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hd _)
    obtain ⟨b,hb⟩ : (3:ℤ)^2 ∣ x^7 :=
      (pow_dvd_pow _ (by decide : 2 ≤ (7:ℕ))).trans (pow_dvd_pow_of_dvd hd _)
    refine ⟨a-(u:ℤ)*b,?_⟩
    rw [hz,ha,hb,pow_add]
    ring
  · exact unit_lift x hu v hs.1

def J (n j l : ℕ) : ℤ := ∑ i ∈ range j, (n.choose i : ℤ)^l
def Tie (l k : ℕ) : Prop :=
  J (3*k+1) (k+1) l * J (k+1) (k+2) l = J (3*k+1) (k+2) l * J k (k+1) l

lemma liftJ (n j : ℕ) {u v : ℕ} (hu : Odd u) (hl : 4 ≤ 3^v*u) :
    ∃ b : ℤ, J n j (3^v*u) = T n j + (3:ℤ)^v *
      ((u:ℤ)*(J n j 7 - T n j)+9*b) := by
  induction j with
  | zero => exact ⟨0,by simp [J,T]⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨d,hd⟩ := full_lift (n.choose j : ℤ) hu hl
    unfold J T at hb ⊢
    simp only [V,C,Int.cast_natCast] at hb hd ⊢
    refine ⟨b+d,?_⟩
    simp only [sum_range_succ,hb,hd]
    ring

lemma unit_mod {u : ℕ} (hu : ¬3 ∣ u) : (u:R)^6 = 1 := by
  have ht : (3:R)*(u:R) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=3) (R:=R), ← Nat.cast_mul,
      Ne, ZMod.natCast_eq_zero_iff]
    change ¬ (9:ℕ) ∣ 3*u
    rintro ⟨j,hj⟩
    exact hu ⟨j,by omega⟩
  exact (show ∀ x : R, 3*x ≠ 0 → x^6=1 from by decide) _ ht

lemma front_length {s k : ℕ} (h : front s k) :
    ∃ d : ℕ, 3^(s+1+d) ≤ 2*k ∧ 2*k < 3^(s+1+d+1) ∧
      3^d ≤ 2*k-3^(s+1+d) ∧ 2*k-3^(s+1+d) < 3^(d+1) := by
  obtain ⟨u,d,hu,h₁,h₂⟩ := h
  refine ⟨d,?_⟩
  rw [pow_succ 3 (s+1+d), pow_add, pow_succ 3 s, ← hu, pow_succ 3 d]
  have hp : 0 < 3^d := by positivity
  constructor
  · nlinarith
  constructor
  · nlinarith
  have h₀ : (2*u+1)*3*3^d ≤ 2*k := by nlinarith
  have h₃ : (2*u+1)*3*3^d+3^d ≤ 2*k := by nlinarith
  have h₄ : 2*k < (2*u+1)*3*3^d+3^d*3 := by nlinarith
  constructor <;> omega

def Gone (k : ℕ) : Prop := (st true k).b=0 ∧ ((st true k).r=2 → (st true k).z=0)

lemma gone_go {k : ℕ} (h : Gone k) (t : ℕ) (ht : t < 3) :
    Gone (3*k+t) ∧ (st true (3*k+t)).z=0 := by
  unfold Gone
  rw [st_go _ _ _ ht]
  obtain ⟨hb,hz⟩ := h
  by_cases hr : (st true k).r=2
  · simp [go,hr,hb,hz hr]
  · simp [go,hr,hb]

lemma gone_start {k : ℕ} (h : Odd k ∧ k%3=2 ∨ Gone k) (t : ℕ) (ht : t < 3) :
    Odd (3*k+t) ∧ (3*k+t)%3=2 ∨ Gone (3*k+t) := by
  rcases h with ⟨⟨j,hj⟩,hr⟩|hg
  · have hs : (st true k).r=2 := hr
    interval_cases t
    · right
      unfold Gone
      rw [st_go _ _ _ (by decide)]
      simp [go,hs,a]
    · right
      unfold Gone
      rw [st_go _ _ _ (by decide)]
      simp [go,hs,a]
    · exact Or.inl ⟨⟨3*j+2,by omega⟩,by omega⟩
  · exact Or.inr (gone_go hg t ht).1

lemma gone_run (u d k : ℕ) (hu : Odd u)
    (h₁ : (3*u+2)*3^d ≤ k) (h₂ : k < (3*u+3)*3^d) :
    Odd k ∧ k%3=2 ∨ Gone k := by
  induction d generalizing k with
  | zero =>
    rw [pow_zero,mul_one] at h₁ h₂
    obtain ⟨j,hj⟩ := hu
    exact Or.inl ⟨⟨3*j+2,by omega⟩,by omega⟩
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at h₁ h₂
    have hs := gone_start (ih (k/3) (by omega) (by omega)) (k%3) (by omega)
    rwa [show 3*(k/3)+k%3=k by omega] at hs

lemma gone_front {k s : ℕ} (he : Even k) (hs : Odd s) (hf : front s k) : Gone k := by
  obtain ⟨u,d,hu,h₁,h₂⟩ := hf
  obtain ⟨j,hj⟩ := hs
  have hpow : ∀ b : ℕ, ∃ i : ℕ, 3^(2*b+1) = 4*i+3 := by
    intro b
    induction b with
    | zero => exact ⟨0,by decide⟩
    | succ b ih =>
      obtain ⟨i,hi⟩ := ih
      refine ⟨9*i+6,?_⟩
      rw [show 2*(b+1)+1=2*b+1+2 by omega,pow_add,hi]
      ring
  obtain ⟨i,hi⟩ := hpow j
  rw [hj,hi] at hu
  exact (gone_run u d k ⟨i,by omega⟩ h₁ h₂).resolve_left
    (fun h => (Nat.not_even_iff_odd.mpr h.1) he)

lemma boundary_three {k : ℕ} (h : Gone k) : (3:ℤ) ∣ ((3*k+1).choose (k+1):ℤ) := by
  have hz := (gone_go h 1 (by decide)).2
  simp only [st,W,expn,if_true,show (3*k+1)/3=k by omega, C] at hz
  have hd : (9:ℤ) ∣ ((3*k+1).choose (k+1):ℤ)^7 := by
    rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact hz
  exact Int.prime_three.dvd_of_dvd_pow ((show (3:ℤ) ∣ 9 by decide).trans hd)
lemma odd_weight_mod {l : ℕ} (ho : Odd l) (x : R) : 3*x^l=3*x := by
  obtain ⟨j,rfl⟩ := ho
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add,←mul_assoc,ih]
    exact (show ∀ x : R, 3*x*x^2=3*x by decide) x

lemma odd_sum_mod {l : ℕ} (ho : Odd l) (n : ℕ) :
    (3:R)*(J n (n+1) l:R)=3*2^n := by
  simp only [J,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
  rw [mul_sum]
  simp only [odd_weight_mod ho,←mul_sum,←Nat.cast_sum,Nat.sum_range_choose,
    Nat.cast_pow,Nat.cast_ofNat]

lemma odd_diff_unit {l : ℕ} (ho : Odd l) (k : ℕ) :
    ¬ (3:ℤ) ∣ J (k+1) (k+2) l - J k (k+1) l := by
  rintro ⟨x,hx⟩
  have hz := congrArg (fun y : ℤ => (3:R)*(y:R)) hx
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,mul_sub,odd_sum_mod ho] at hz
  rw [pow_succ,←mul_assoc (3:R) 3,show (3:R)*3=0 by decide,zero_mul] at hz
  have h : (3:R)*2^k ≠ 0 := by
    clear hx hz
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,←mul_assoc,mul_comm]
      exact times_nonzero _ _ (by decide) ih
  apply h
  linear_combination hz

lemma tie_dvd {l k : ℕ} (ho : Odd l) (hb : (3:ℤ) ∣ ((3*k+1).choose (k+1):ℤ))
    (h : Tie l k) : (3:ℤ)^l ∣ J (3*k+1) (k+1) l := by
  apply Int.prime_three.pow_dvd_of_dvd_mul_right l (odd_diff_unit ho k)
  have hh : J (3*k+1) (k+2) l = J (3*k+1) (k+1) l +
      ((3*k+1).choose (k+1):ℤ)^l := sum_range_succ _ _
  rw [mul_sub,h,hh,add_mul,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb l) _

lemma one_lift (y : ℤ) (hy : (3:ℤ) ∣ y-1) (u v : ℕ) :
    ∃ b : ℤ, y^(3^v*u) = 1 + (3:ℤ)^v * ((u:ℤ)*(y-1)+9*b) := by
  obtain ⟨t,ht⟩ := hy
  have he : y = 1+3*t := by omega
  induction v with
  | zero =>
    simp only [pow_zero,one_mul]
    induction u with
    | zero => exact ⟨0,by simp⟩
    | succ u ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨b + (u:ℤ)*t^2 + 3*t*b,?_⟩
      rw [pow_succ,hb,Nat.cast_succ,he]
      ring
  | succ v ih =>
    obtain ⟨b,hb⟩ := ih
    let w := (u:ℤ)*t+3*b
    refine ⟨b + (3:ℤ)^v*w^2 + ((3:ℤ)^v)^2*w^3,?_⟩
    rw [show 3^(v+1)*u = 3^v*u*3 by rw [pow_succ]; ring, pow_mul, hb, ht, pow_succ (3:ℤ)]
    unfold w
    ring

lemma square_unit (x : ℤ) (hx : ¬ (3:ℤ) ∣ x) : (3:ℤ) ∣ x^2 - 1 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with h|h
  · refine ⟨(x/3)*(x+1),?_⟩
    have h1 : x-1=3*(x/3) := by omega
    linear_combination (x+1)*h1
  · refine ⟨(x/3+1)*(x-1),?_⟩
    have h1 : x+1=3*(x/3+1) := by omega
    linear_combination (x-1)*h1

lemma derivative_mod {j : ℕ} (hj : 3 ≤ j) (ho : Odd j) (x : R) :
    x^j*(x^2-1)=x^3-x^7 := by
  obtain ⟨i,hi⟩ := ho
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j=3+2*k := ⟨i-1,by omega⟩
  rw [hk]
  clear hj hi hk
  induction k with
  | zero => exact (show ∀ x : R, x^(3+2*0)*(x^2-1)=x^3-x^7 by decide) x
  | succ k ih =>
    rw [show 3+2*(k+1)=3+2*k+2 by omega,pow_add,mul_right_comm,ih]
    exact (show ∀ x : R, (x^3-x^7)*x^2=x^3-x^7 by decide) x

lemma power_lift (x : ℤ) (u v j : ℕ) (hj : 3 ≤ j) (ho : Odd j) (hv : v+2 ≤ j) :
    ∃ b : ℤ, x^(j+2*(3^v*u)) - x^j = (3:ℤ)^v * ((u:ℤ)*(x^3-x^7)+9*b) := by
  by_cases hd : (3:ℤ) ∣ x
  · obtain ⟨a,ha⟩ : (3:ℤ)^(v+2) ∣ x^j :=
      (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hd _)
    obtain ⟨b,hb⟩ : (3:ℤ)^2 ∣ x^3 - x^7 := by
      apply dvd_sub <;>
        exact (pow_dvd_pow _ (by decide)).trans (pow_dvd_pow_of_dvd hd _)
    refine ⟨a*(x^(2*(3^v*u))-1)-(u:ℤ)*b,?_⟩
    rw [pow_add x,ha,hb,pow_add (3:ℤ)]
    ring
  · obtain ⟨a,ha⟩ := one_lift (x^2) (square_unit x hd) u v
    have hz : (9:ℤ) ∣ x^j*(x^2-1) - (x^3-x^7) := by
      rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr (derivative_mod hj ho _)
    obtain ⟨b,hb⟩ := hz
    refine ⟨x^j*a+(u:ℤ)*b,?_⟩
    rw [pow_add,pow_mul,ha]
    linear_combination ((3:ℤ)^v*(u:ℤ))*hb

lemma sum_lift (n m u v j : ℕ) (hj : 3 ≤ j) (ho : Odd j) (hv : v+2 ≤ j) :
    ∃ b : ℤ, J n m (j+2*(3^v*u)) - J n m j =
      (3:ℤ)^v * ((u:ℤ)*(J n m 3 - J n m 7)+9*b) := by
  induction m with
  | zero => exact ⟨0,by simp [J]⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := power_lift (n.choose m:ℤ) u v j hj ho hv
    refine ⟨a+b,?_⟩
    unfold J at ha ⊢
    simp only [sum_range_succ]
    linear_combination ha + hb
lemma root_congr {n m i j e : ℕ} (hi : 3 ≤ i) (ho : Odd i) (hj : Odd j)
    (hij : i ≤ j) (he : e+1 ≤ i) (hd : (J n m 3:R)-(J n m 7:R) ≠ 0)
    (hp : (3:ℤ)^(e+1) ∣ J n m i) (hq : (3:ℤ)^(e+1) ∣ J n m j) :
    3^e ∣ j-i := by
  by_cases heq : i = j
  · rw [heq,Nat.sub_self]
    exact dvd_zero _
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hj
  obtain ⟨v,u,hu,hf⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=b-a) (by omega) 3 (by decide)
  have hj' : j=i+2*(3^v*u) := by omega
  by_cases hv : e ≤ v
  · rw [hj',Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ hv).trans (dvd_mul_right _ _)) _
  obtain ⟨c,hc⟩ := sum_lift n m u v i hi ⟨a,ha⟩ (by omega)
  have hz : (3:ℤ)^(v+2) ∣ J n m j-J n m i :=
    (pow_dvd_pow _ (show v+2 ≤ e+1 by omega)).trans (dvd_sub hq hp)
  obtain ⟨d,hd'⟩ := hz
  rw [hj',hc,pow_add (3:ℤ),mul_assoc] at hd'
  have ht := mul_left_cancel₀ (by positivity : (3:ℤ)^v ≠ 0) hd'
  have hh := congrArg (fun x : ℤ => (x:R)) ht
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,
    Int.cast_sub,show (3:R)^2=0 by decide,nine,zero_mul,add_zero] at hh
  exact False.elim (times_nonzero _ _ (unit_mod hu) hd hh)

def Ones (s u : ℕ) : Prop :=
  (s%6,st true u) ∈ heads ∧ u%3=1 ∧
  (1<s → (st true u).i=1) ∧ T u (u/3)+1=(2:ℤ)^(s-1) ∧ V u (u/3)=1

lemma ones (s u : ℕ) (hs : 1 ≤ s) (hu : 2*u+1=3^s) : Ones s u := by
  induction s, hs using Nat.le_induction generalizing u with
  | base =>
    obtain rfl : u=1 := by norm_num at hu; omega
    exact ⟨by decide,by decide,by omega,by decide,by decide⟩
  | succ s hs ih =>
    rw [pow_succ] at hu
    let v := u/3
    have hu' : 2*v+1=3^s := by unfold v; omega
    have hv : u=3*v+1 := by unfold v; omega
    obtain ⟨hh,hr,_,hT,hV⟩ := ih v hu'
    have hg := head_go _ hh
    change ((s%6+1)%6,go true (st true v) 1) ∈ heads at hg
    have hj := sign_go v 1 (by decide)
    rw [hr,hV] at hj
    rw [hv]
    unfold Ones
    rw [st_go _ _ _ (by decide)]
    refine ⟨?_,by omega,fun _ => hr,?_,?_⟩
    · rwa [show (s+1)%6=(s%6+1)%6 by omega]
    · rw [hj.1,show s+1-1=s-1+1 by omega,pow_succ,← hT]
      norm_num [fullDigit,before,digit]
      ring
    · exact hj.2.trans (by decide)

def seed (s : ℕ) : R := if s%6=1 then 1 else 7
def LongTwo (k s : ℕ) : Prop := k%3=2 ∧ (st true k).p=seed s ∧
  (st true k).b=2 ∧ T k (k/3)=(2:ℤ)^(s-1) ∧ V k (k/3) = -1

lemma long_start {s u : ℕ} (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) (hu : 2*u+1=3^s) :
    LongTwo (3*u+2) s := by
  obtain ⟨hh,hr,hi,hT,hV⟩ := ones s u (by omega) hu
  have hh' : (go true (st true u) 2).p=seed s ∧ (go true (st true u) 2).b=2 := by
    have hc : ∀ x ∈ heads, (x.1=1 ∨ x.1=3) → x.2.i=1 →
        (go true x.2 2).p=(if x.1=1 then 1 else 7) ∧ (go true x.2 2).b=2 := by decide +kernel
    exact hc (s%6,st true u) hh hs' (hi (by omega))
  have hj := sign_go u 2 (by decide)
  rw [hr,hV] at hj
  unfold LongTwo
  rw [st_go _ _ _ (by decide)]
  refine ⟨by omega,hh'.1,hh'.2,?_,hj.2.trans (by decide)⟩
  rw [hj.1,← hT]
  simp [fullDigit,before,digit]

def LongDead (k s : ℕ) : Prop :=
  ∃ w : ℤ, (w:R)^6=1 ∧ (st true k).p=(seed s+2)*(w:R) ∧ (st true k).b=0 ∧
    T k (k/3)=w*((2:ℤ)^(s-1)-1) ∧ V k (k/3)=0

lemma long_mod (s : ℕ) (u : St) (hr : u.r=2) (hi : u.i<3) (hp : u.p=seed s) (hb : u.b=2) :
    (go true u 2).p=seed s ∧ (go true u 2).b=2 ∧
    (go true u 0).p=seed s+2 ∧ (go true u 0).b=0 ∧
    (go true u 1).p=(seed s+2)*2 ∧ (go true u 1).b=0 := by
  simp only [go,hr,hp,hb]
  generalize u.i=i at hi ⊢
  unfold seed
  split <;> interval_cases i <;> decide

lemma long_step {k s t : ℕ} (h : LongTwo k s) (ht : t<3) :
    LongTwo (3*k+t) s ∨ LongDead (3*k+t) s := by
  obtain ⟨hr,hp,hb,hT,hV⟩ := h
  obtain ⟨h₂,h₂',h₀,h₀',h₁,h₁'⟩ :=
    long_mod s (st true k) hr (Nat.mod_lt _ (by decide)) hp hb
  have hj := sign_go k t ht
  rw [hr,hT,hV] at hj
  interval_cases t
  · right
    refine ⟨1,by decide,?_,?_,?_,hj.2.trans (by decide)⟩
    · rw [st_go _ _ _ (by decide),h₀]; simp
    · rw [st_go _ _ _ (by decide),h₀']
    · rw [hj.1]; norm_num [fullDigit,before,digit]; ring
  · right
    refine ⟨2,by decide,?_,?_,?_,hj.2.trans (by decide)⟩
    · rw [st_go _ _ _ (by decide),h₁]; simp
    · rw [st_go _ _ _ (by decide),h₁']
    · rw [hj.1]; norm_num [fullDigit,before,digit]; ring
  · left
    unfold LongTwo
    rw [st_go _ _ _ (by decide)]
    refine ⟨by omega,h₂,h₂',?_,hj.2.trans (by decide)⟩
    rw [hj.1]
    simp [fullDigit,before,digit]

lemma H_factor (s k t : ℕ) (ht : t<3) :
    H true (k%3) t * (seed s+2) = (seed s+2)*(fullDigit t : R) ∧ (fullDigit t : R)^6=1 := by
  generalize h : k%3=i
  have hi : i<3 := by omega
  unfold seed
  split <;> interval_cases i <;> interval_cases t <;> decide

lemma dead_step {k s t : ℕ} (h : LongDead k s) (ht : t<3) : LongDead (3*k+t) s := by
  obtain ⟨w,hw,hp,hb,hT,hV⟩ := h
  have hj := sign_go k t ht
  rw [hT,hV] at hj
  obtain ⟨hf,hf'⟩ := H_factor s k t ht
  refine ⟨fullDigit t*w,?_,?_,?_,?_,?_⟩
  · rw [Int.cast_mul,mul_pow,hf',hw,one_mul]
  · rw [st_go _ _ _ ht]
    simp only [go,hp,hb,mul_zero,add_zero,Int.cast_mul,← mul_assoc]
    exact congrArg (· * (w:R)) hf
  · rw [st_go _ _ _ ht]; simp [go,hb]
  · rw [hj.1,mul_zero,add_zero,mul_assoc]
  · rw [hj.2,mul_zero]

lemma long_run {k s : ℕ} (hf : front s k) (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) :
    LongTwo k s ∨ LongDead k s := by
  obtain ⟨u,d,hu,h₁,h₂⟩ := hf
  induction d generalizing k with
  | zero =>
    rw [pow_zero,mul_one] at h₁ h₂
    rw [show k=3*u+2 by omega]
    exact Or.inl (long_start hs hs' hu)
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at h₁ h₂
    have hz := ih (k:=k/3) (by omega) (by omega)
    rw [show k = 3*(k/3)+k%3 by omega]
    rcases hz with h|h
    · exact long_step h (by omega)
    · exact Or.inr (dead_step h (by omega))

lemma J7_mod (n j : ℕ) : (J n j 7 : R) = P true n j := by
  simp only [J,P,W,C,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
  rfl

lemma long_data {k s : ℕ} (hf : front s k) (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) :
    ∃ w : ℤ, (w:R)^6=1 ∧
      (J (3*k+1) (k+1) 7:R)=(seed s+2)*(w:R) ∧ T (3*k+1) (k+1)=w*((2:ℤ)^(s-1)-1) := by
  have h : LongDead (3*k+1) s := by
    rcases long_run hf hs hs' with h|h
    · exact (long_step (t:=1) h (by decide)).resolve_left (fun hw => by have := hw.1; omega)
    · exact dead_step h (by decide)
  obtain ⟨w,hw,hp,hb,hT,hV⟩ := h
  simp only [st,show (3*k+1)/3=k by omega] at hp hb hT hV
  refine ⟨w,hw,?_,?_⟩
  · rw [J7_mod,show P true (3*k+1) (k+1)=P true (3*k+1) k + W true (3*k+1) k
      from sum_range_succ _ _,hp,hb,add_zero]
  · rw [show T (3*k+1) (k+1)=T (3*k+1) k + V (3*k+1) k
      from sum_range_succ _ _,hT,hV,add_zero]

lemma cast_sign (n m : ℕ) : (J n m 3:R) = (T n m:R) := by
  have h : ∀ x : R, x^3=(chi x:R) := by decide
  simp only [J,T,V,C,Int.cast_sum,Int.cast_pow,Int.cast_natCast,h]

lemma deriv {k s : ℕ} (hf : front s k) (hs : 3 ≤ s) (hs' : s%6=1 ∨ s%6=3) :
    (J (3*k+1) (k+1) 3:R) - (J (3*k+1) (k+1) 7:R) ≠ 0 := by
  obtain ⟨w,hw,h7,hT⟩ := long_data hf hs hs'
  rw [cast_sign,hT,Int.cast_mul,Int.cast_sub,Int.cast_one,
    Int.cast_pow,Int.cast_ofNat,h7,mul_comm (seed s+2),← mul_sub]
  apply times_nonzero _ _ hw
  rcases hs' with h|h
  · rw [show s-1=6*(s/6) by omega,pow_mul,show (2:R)^6=1 by decide,one_pow]
    simp only [seed,h,if_true]
    decide
  · rw [show s-1=6*(s/6)+2 by omega,pow_add,pow_mul,show (2:R)^6=1 by decide,one_pow]
    simp only [seed,h]
    decide

lemma four_order (v a : ℕ) (h : (3:ℤ)^(v+2) ∣ (4:ℤ)^a-1) : 3^(v+1) ∣ a := by
  by_cases hz : a=0
  · rw [hz]; exact dvd_zero _
  obtain ⟨e,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz 3 (by decide)
  by_cases he : v+1 ≤ e
  · exact (pow_dvd_pow _ he).trans (dvd_mul_right _ _)
  obtain ⟨c,hc⟩ := one_lift 4 (by decide) b e
  obtain ⟨d,hd⟩ := (pow_dvd_pow _ (show e+2 ≤ v+2 by omega)).trans h
  rw [hc,add_sub_cancel_left,pow_add (3:ℤ),mul_assoc] at hd
  have ht := mul_left_cancel₀ (by positivity : (3:ℤ)^e ≠ 0) hd
  have hh := congrArg (fun x : ℤ => (x:R)) ht
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,
    Int.cast_sub,show (3:R)^2=0 by decide,nine,zero_mul,add_zero] at hh
  exact False.elim (times_nonzero _ _ (unit_mod hb) (by decide : (4:R)-1 ≠ 0) hh)

lemma signed_congruence {n m v u a : ℕ} {w : ℤ} (hu : Odd u) (ha : 3 ∣ a)
    (hw : (w:R)^6=1) (hT : T n m=w*((4:ℤ)^a-1))
    (h7 : (J n m 7:R)=3*(w:R)) (hl : 4 ≤ 3^v*u)
    (hp : (3:ℤ)^(3^v*u) ∣ J n m (3^v*u)) : 3^(v+1) ∣ a+3^v*u := by
  obtain ⟨b,hb⟩ : (9:ℤ) ∣ J n m 7-3*w := by
    rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h7
  obtain ⟨f,hf⟩ : (9:ℤ) ∣ (4:ℤ)^a-1 := by
    rw [← show ((9:ℕ):ℤ)=9 by norm_num,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    obtain ⟨j,rfl⟩ := ha
    rw [pow_mul,show (4:R)^3=1 by decide,one_pow,sub_self]
  obtain ⟨c,hc⟩ := liftJ n m hu hl
  obtain ⟨d,hd⟩ := one_lift 4 (by decide) u v
  have hw' : ¬ (3:ℤ) ∣ w := by
    rintro ⟨x,hx⟩
    rw [hx,Int.cast_mul,Int.cast_ofNat] at hw
    exact (show ∀ x : R, (3*x)^6 ≠ 1 by decide) _ hw
  apply four_order
  apply Int.prime_three.pow_dvd_of_dvd_mul_left _ hw'
  have he : J n m (3^v*u) = w*((4:ℤ)^(a+3^v*u)-1) +
      (3:ℤ)^(v+2) * (b*(u:ℤ)+c-4*w*u*f-d*w*4^a) := by
    rw [hc,hT,pow_add (4:ℤ),hd,pow_add (3:ℤ)]
    linear_combination ((3:ℤ)^v*(u:ℤ))*hb - ((3:ℤ)^v*4*w*(u:ℤ))*hf
  have hh := (pow_dvd_pow _ (lift_size hl v (dvd_mul_right _ _))).trans hp
  rw [he] at hh
  exact (dvd_add_left (dvd_mul_right _ _)).mp hh

lemma fast_gap (l : ℕ) (hl : 7 ≤ l) : 6*l^2+4 < 3^(l-1) := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [show l+1-1=l-1+1 by omega,pow_succ 3 (l-1)]
    nlinarith

lemma unique {n m k i j : ℕ} (hi : 7 ≤ i) (hj : 7 ≤ j)
    (hoi : Odd i) (hoj : Odd j)
    (hki : k+1 < 2*i^2) (hkj : k+1 < 2*j^2)
    (hik : 3*i < 5*(k+1)) (hjk : 3*j < 5*(k+1))
    (hdi : (3:ℤ)^i ∣ J n m i) (hdj : (3:ℤ)^j ∣ J n m j)
    (hd : (J n m 3:R)-(J n m 7:R) ≠ 0) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have h1 := Nat.le_of_dvd (show 0 < j - i by omega)
      (root_congr (e:=i-1) (by omega) hoi hoj h.le (by omega) hd
        ((pow_dvd_pow _ (by omega)).trans hdi) ((pow_dvd_pow _ (by omega)).trans hdj))
    have h2 := fast_gap i hi
    omega
  · exact h
  · have h1 := Nat.le_of_dvd (show 0 < i - j by omega)
      (root_congr (e:=j-1) (by omega) hoj hoi h.le (by omega) hd
        ((pow_dvd_pow _ (by omega)).trans hdj) ((pow_dvd_pow _ (by omega)).trans hdi))
    have h2 := fast_gap j hj
    omega

lemma triple_condition {k l s : ℕ} (hl : 7 ≤ l) (ho : Odd l)
    (hs : 3 ≤ s) (hr : s%6 + l%6 = 4) (hf : front s k)
    (hk : k+1 < 2*l^2) (hp : (3:ℤ)^l ∣ J (3*k+1) (k+1) l)
    (v : ℕ) (hv : 1 ≤ v) (hvl : 3^v ∣ l) :
    3^(v+1) ∣ (s-1)/2+l ∧ 3^(3^v) < l := by
  have h3 : 3 ∣ l := by simpa only [pow_one] using (pow_dvd_pow 3 hv).trans hvl
  have hs' : s%6=1 := by obtain ⟨j,hj⟩ := ho; omega
  obtain ⟨w,hw,h7,hT⟩ := long_data hf hs (Or.inl hs')
  rw [show seed s+2=3 by unfold seed; rw [hs']; decide] at h7
  let a := (s-1)/2
  have ha : 2*a+1=s := by unfold a; omega
  have hh : (2:ℤ)^(s-1)=4^a := by
    rw [show (4:ℤ)=2^2 by norm_num,←pow_mul,show 2*a=s-1 by omega]
  rw [hh] at hT
  have h : 3^(v+1) ∣ a+l := by
    obtain ⟨u,rfl⟩ := hvl
    have hu : Odd u := by
      by_contra h'
      exact (Nat.not_even_iff_odd.mpr ho) ((Nat.not_odd_iff_even.mp h').mul_left (3^v))
    exact signed_congruence hu (by omega) hw hT h7 (by omega) hp
  have h1 : 3^v ≤ a := by
    have hd : 3^v ∣ a+l := (pow_dvd_pow _ (Nat.le_succ v)).trans h
    apply Nat.le_of_dvd (by omega)
    exact (Nat.dvd_add_left hvl).mp hd
  refine ⟨h,lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 3) h1) ?_⟩
  obtain ⟨d,hd,_⟩ := front_length hf
  have h2 := (Nat.pow_le_pow_right (show 0<3 by decide) (show 2*a+2 ≤ s+1+d by omega)).trans hd
  rw [pow_add, Nat.mul_comm 2 a, pow_mul (3:ℕ) a 2,show (3:ℕ)^2=9 by decide] at h2
  by_contra hn
  have h3' := Nat.pow_le_pow_left (le_of_not_gt hn) 2
  omega

end OddTernary

theorem result : GPCase11.H1 := by
  intro l k s u d hl _hk he ho hs hr hu ha hb ht
  have hf : OddTernary.front s k := ⟨u,d,hu,ha,hb⟩
  have h41 : 41 ≤ k := by
    obtain ⟨b,h,_⟩ := OddTernary.front_length hf
    have hh : 81 ≤ 2*k := (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show 4 ≤ s+1+b by omega)).trans h
    omega
  have hm : s%6=1 ∨ s%6=3 := by obtain ⟨j,hj⟩ := ho; omega
  have h7 : 7 ≤ l := by obtain ⟨j,hj⟩ := ho; omega
  have hlo : k+1 < 2*l^2 := by
    by_contra hn
    exact (ne_of_gt (GPOuter.outer_descent (k:=k) (l:=l) ⟨h7,le_of_not_gt hn⟩)) ht
  have hhi : 3*l < 5*(k+1) := by
    by_contra hn
    exact (ne_of_lt (GPOuter.high_ascent h41 he (le_of_not_gt hn))) ht
  have hv : OddTernary.Tie l k := by
    unfold OddTernary.Tie OddTernary.J
    exact_mod_cast ht
  have hd := OddTernary.boundary_three
    (OddTernary.gone_front he ⟨s/2,by omega⟩ hf)
  have hp := OddTernary.tie_dvd ho hd hv
  refine ⟨h7,hlo,hhi,?_,?_,OddTernary.triple_condition h7 ho hs hr hf hlo hp⟩
  · unfold OddTernary.J at hp
    exact_mod_cast hp
  · intro j hj hoj hkj hjk hq
    apply OddTernary.unique hj h7 hoj ho hkj hlo hjk hhi _ hp
      (OddTernary.deriv hf hs hm)
    unfold OddTernary.J
    exact_mod_cast hq
end GPLocal4
open Finset
theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro l k hl hk ht
  have h4 : 4 ≤ l := by omega
  by_cases hc : l%6 = 5
  · by_cases h2 : k = 2
    · subst k
      exact (GPCase13.k_two l hc ht).elim
    have g := congrArg (fun n : ℕ => (n:ZMod 9)) ht
    simp only [Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,GPCase13.pow_reduce l hc] at g
    exact (GPLocal0.result k hk h2 g).elim
  rcases Nat.even_or_odd k with he | ho
  case inr => exact ((ne_of_gt (GPLocal1.result l k h4 hk ho)) ht).elim
  have hk2 : 2 ≤ k := by obtain ⟨v,hv⟩ := he; omega
  rcases Nat.even_or_odd l with hev | hod
  · exact (GPLocal3.result l k h4 hk2 he hev ht).elim
  obtain ⟨s,u,d,hs,hr,hu,ha,hb⟩ := GPLocal2.result l k h4 hk2 he hod hc ht
  obtain ⟨h7,hlo,hhi,hp,huniq,_⟩ :=
    GPLocal4.result l k s u d h4 hk2 he hod hs hr hu ha hb ht
  exact ⟨he,hod,hlo,hhi,hp,s,u,d,hs,hr,hu,ha,hb⟩
