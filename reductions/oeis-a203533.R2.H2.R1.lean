import OMAReductions.R_oeis_a203533_R2
import Mathlib.Tactic
import Mathlib.Data.Nat.Nth

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A203533
-- @perturbedmuffin proposed the quadratic scale for omitted prime counts.
-- Use the product and floor identities of @minimumnz in PR #161022.

/- Complete [4,c n] on the right to L blocks of length q. A hole in
this rectangle is either a prime in the interval or a padding position.
Let d = Lq - n, r = n % q. Multiplying the desired comparison by 2q,
the shortfall to cover is exactly
  d² + r(q-r) + qL - qn.
The correction is q times the number of ordered opposite pairs of holes,
plus q times the number of holes at residue zero. In particular there is
nothing to prove as soon as 8(c n - 3 - n)² ≤ qn for odd q ≥ 3 and n > 5q.
The two tests below concern only the other side of this square threshold. -/

namespace OMA.R_oeis_a203533_R2_H2_R1
open Finset OMA.S_oeis_a203533 OMA.R_oeis_a203533_R2

def H1 : Prop :=
  ∀ n p : ℕ, ∀ (_hp : p.Prime), p ≠ 2 → 5*p < n →
    p*n < 8*(c n-3-n)^2 →
    let q := p
    letI : NeZero q := ⟨_hp.ne_zero⟩
    let L := (c n-4)/q+1
    let r := n%q
    let D (z : ZMod q) := ((range L).filter fun i =>
      let y := 4 + (z-4).val + i*q
      c n < y ∨ y.Prime).card
    (L*q-n)^2 + r*(q-r) + q*L ≤ q*n + q*((∑ z : ZMod q, D z*D (-z)) + D 0)

def H2 : Prop :=
  ∀ n p k : ℕ, ∀ (_hp : p.Prime), p ≠ 2 → 2 ≤ k → 5*p^k < n →
    p^k*n < 8*(c n-3-n)^2 →
    let q := p^k
    letI : NeZero q := ⟨pow_ne_zero _ _hp.ne_zero⟩
    let L := (c n-4)/q+1
    let r := n%q
    let D (z : ZMod q) := ((range L).filter fun i =>
      let y := 4 + (z-4).val + i*q
      c n < y ∨ y.Prime).card
    (L*q-n)^2 + r*(q-r) + q*L ≤ q*n + q*((∑ z : ZMod q, D z*D (-z)) + D 0)

section

private lemma len (n : ℕ) (hn : 1 ≤ n) : n+3 ≤ c n := by
  induction n, hn using Nat.le_induction with
  | base => exact c_ge_four 1
  | succ n h ih =>
    have := (c_lt h (by omega : 1 ≤ n+1)).mpr (by omega : n < n+1)
    omega

private lemma holes (q n : ℕ) [NeZero q] (hn : 1 ≤ n) (z : ZMod q) :
    let L := (c n-4)/q+1
    let A := ((Icc 1 n).filter (fun j => (c j : ZMod q) = z)).card
    let D := ((range L).filter fun i =>
      let y := 4 + (z-4).val + i*q
      c n < y ∨ y.Prime).card
    A + D = L := by
  classical
  intro L A D
  have hq : 0 < q := NeZero.pos q
  let y (i : ℕ) := 4+(z-4).val+i*q
  have modz (i : ℕ) : (y i : ZMod q) = z := by
    dsimp [y]
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp
  let bad (i : ℕ) := c n < y i ∨ (y i).Prime
  let slot (j : ℕ) := (c j-4)/q
  have cpos {j : ℕ} (hj : j ∈ Icc 1 n) : 1 ≤ j ∧ c j ≤ c n := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    exact ⟨lo,le_of_not_gt (fun h => hi.not_gt ((c_lt hn lo).mp h))⟩
  have eq {j : ℕ} (hj : (c j : ZMod q) = z) : y (slot j) = c j := by
    have low := c_ge_four j
    have bz : (z-4).val = (c j-4)%q := by
      rw [← hj, ← ZMod.val_natCast, Nat.cast_sub low]
      simp
    unfold y slot
    rw [bz]
    have := Nat.mod_add_div (c j-4) q
    rw [Nat.mul_comm q] at this
    omega
  have card : A = ((range L).filter fun i => ¬bad i).card := by
    apply card_bij fun j _ => slot j
    · intro j hj
      obtain ⟨mem,hz⟩ := mem_filter.mp hj
      have bound := (cpos mem).2
      have top : slot j ≤ (c n-4)/q := Nat.div_le_div_right (Nat.sub_le_sub_right bound 4)
      refine mem_filter.mpr ⟨mem_range.mpr (by unfold L; omega),?_⟩
      change ¬ (c n < y (slot j) ∨ (y (slot j)).Prime)
      rw [eq hz]
      have h := Nat.nth_mem_of_infinite infinite_composites (j-1)
      exact not_or.mpr ⟨not_lt.mpr bound,h.2⟩
    · intro i hi j hj e
      obtain ⟨mi,zi⟩ := mem_filter.mp hi
      obtain ⟨mj,zj⟩ := mem_filter.mp hj
      have h := (eq zi).symm.trans ((congrArg y e).trans (eq zj))
      have l := (cpos mi).1
      have r := (cpos mj).1
      rcases lt_trichotomy i j with u|u|u
      · exact ((c_lt l r).mpr u).ne h |>.elim
      · exact u
      · exact ((c_lt r l).mpr u).ne h.symm |>.elim
    · intro i hi
      obtain ⟨_,hb⟩ := mem_filter.mp hi
      change ¬ (c n < y i ∨ (y i).Prime) at hb
      obtain ⟨h,nonprime⟩ := not_or.mp hb
      let k := Nat.count (fun m : ℕ => 1 < m ∧ ¬m.Prime) (y i)
      have comp : 1 < y i ∧ ¬(y i).Prime := ⟨by unfold y; omega,nonprime⟩
      have hk : c (k+1) = y i := by simpa [c,k] using Nat.nth_count comp
      have le : k+1 ≤ n := le_of_not_gt fun hu =>
        h (by rw [← hk]; exact (c_lt hn (by omega)).mpr hu)
      have hz : (c (k+1) : ZMod q) = z := hk.symm ▸ modz i
      refine ⟨k+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le⟩,hz⟩,?_⟩
      have e := (eq hz).trans hk
      unfold y at e
      exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel e)
  rw [card,add_comm]
  exact (card_filter_add_card_filter_not (s := range L) bad).trans (card_range L)

private lemma self (q : ℕ) [NeZero q] (ho : Odd q) (z : ZMod q) : z = -z ↔ z = 0 := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := ho
    have zero : (2 : ZMod q) * z = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact h.symm
    have v : ((2*u+1 : ℕ) : ZMod q) = 0 := by
      rw [← hu, ZMod.natCast_self]
    push_cast at v
    have w := congrArg (fun x : ZMod q => x*z) v
    rw [add_mul,mul_right_comm,zero,zero_mul,zero_mul,one_mul,zero_add] at w
    exact w
  · rintro rfl; simp

-- Multiplication by q clears all denominators. The identity keeps
-- the floor error r(q-r) rather than estimating it.
private lemma floors (q n : ℕ) (hq : 0 < q) :
    2*q*(∑ j ∈ range n, j/q) + q*n = n^2 + n%q*(q-n%q) := by
  let h := n/q
  have lo : h*q ≤ n := Nat.div_mul_le_self n q
  have hi : n ≤ (h+1)*q := by
    have := Nat.lt_div_mul_add (a := n) hq
    unfold h
    rw [Nat.add_mul]
    omega
  have floor := floor_layers hq h n lo hi
  have eq : h*q+n%q = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  have rem := Nat.sub_add_cancel (Nat.mod_lt n hq).le
  nlinarith only [congrArg (fun x => q*x) floor,
    congrArg (fun x => (n%q)*x) rem,congrArg (fun x => (h*q+n%q)*x) eq,
    congrArg (fun x => n*x) eq,congrArg (fun x => q*x) eq,congrArg (fun x => (h*q)*x) eq]

set_option maxHeartbeats 1300000 in
private lemma exact_test (q n : ℕ) [NeZero q] (hn : 1 ≤ n) (ho : Odd q) :
    let L := (c n-4)/q+1
    let r := n%q
    let D (z : ZMod q) := ((range L).filter fun i =>
      let y := 4 + (z-4).val + i*q
      c n < y ∨ y.Prime).card
    ((∑ j ∈ range n, j/q) ≤ ∑ j ∈ Icc 1 n, ((Ico 1 j).filter
        (fun i => q ∣ c i+c j)).card) ↔
      (L*q-n)^2 + r*(q-r) + q*L ≤ q*n + q*((∑ z : ZMod q, D z*D (-z)) + D 0) := by
  classical
  intro L r D
  let A (z : ZMod q) := ((Icc 1 n).filter (fun j => (c j : ZMod q) = z)).card
  have hq : 0 < q := NeZero.pos q
  have total : (∑ z : ZMod q, A z) = n := by
    have e := card_eq_sum_card_fiberwise (s:=Icc 1 n) (t:=(univ : Finset (ZMod q)))
      (f:=fun i : ℕ => (c i : ZMod q)) (fun i _ => mem_univ _)
    simpa [A] using e.symm
  have neg : (∑ z : ZMod q, A (-z)) = n :=
    (Fintype.sum_equiv (Equiv.neg _) _ A (fun _ => rfl)).trans total
  have hd (z) : A z + D z = L := holes _ _ hn z
  have expand (z : ZMod q) :
      L^2 + A z*A (-z) = D z*D (-z) + L*(A z+A (-z)) := by
    nlinarith only [congrArg (fun t => D z*t) (hd (-z)),
      congrArg (fun t => t*A (-z)) (hd z), congrArg (fun t => L*t) (hd z)]
  have he := sum_congr (s₁ := (univ : Finset (ZMod q))) rfl (fun z _ => expand z)
  simp only [sum_add_distrib,←mul_sum,total,neg,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at he
  have prod := product_count n q
  change (∑ z : ZMod q, A z*A (-z)) = 2*_ + (∑ z : ZMod q, if z=-z then A z else 0) at prod
  simp only [self q ho, sum_ite_eq', mem_univ, if_true] at prod
  rw [prod] at he
  have hh : n ≤ L*q := by
    have e := len n hn
    have top := Nat.lt_div_mul_add (a:=c n-4) hq
    unfold L
    rw [Nat.add_mul]
    omega
  have sq : (L*q-n)^2 + 2*n*(L*q) = (L*q)^2 + n^2 := by
    have h := Nat.sub_add_cancel hh
    nlinarith only [congrArg (fun x => x^2) h,congrArg (fun x => n*x) h]
  have base : 2*q*(∑ j ∈ range n, j/q) + q*n = n^2 + r*(q-r) := floors q n hq
  rw [← Nat.mul_le_mul_left_iff (show 0 < 2*q by omega)]
  constructor <;> intro hh1 <;> nlinarith only [base, sq, hh1,congrArg (fun t => q*t) he,
    congrArg (fun t => q*t) (hd 0)]

-- Square threshold for the number of primes in [4,c n]. The loss
-- from padding is at most q-1 and the floor loss at most q²/4.
private lemma square (n q : ℕ) (hq : 3 ≤ q) (large : 5*q < n)
    (small : 8*(c n-3-n)^2 ≤ q*n) :
    let L := (c n-4)/q+1
    (L*q-n)^2 + n%q*(q-n%q) + q*L ≤ q*n := by
  intro L
  let d := c n-3-n
  let v := L*q-n
  have hn := len n (by omega)
  have hlo : n ≤ L*q := by
    have := Nat.lt_div_mul_add (a:=c n-4) (by omega : 0 < q)
    unfold L
    rw [Nat.add_mul]
    omega
  have hv : v+1 ≤ d+q := by
    have := Nat.div_mul_le_self (c n-4) q
    unfold v L d
    rw [Nat.add_mul]
    omega
  have eq : q*L = n+v := by unfold v; rw [Nat.mul_comm]; omega
  have b : v^2+v ≤ 2*d^2+2*q^2 := by
    nlinarith only [Nat.pow_le_pow_left hv 2, two_mul_le_add_sq d q, Nat.zero_le v]
  have loss : 4*(n%q*(q-n%q)) ≤ q^2 := by
    have he := Nat.sub_add_cancel (Nat.mod_lt n (by omega : 0 < q)).le
    nlinarith only [congrArg (fun x => x^2) he, two_mul_le_add_sq (q-n%q) (n%q)]
  change 8*d^2 ≤ q*n at small
  change v^2 + _ + q*L ≤ _
  rw [eq]
  by_cases big : 4 ≤ q
  · nlinarith only [loss,b,small,Nat.mul_le_mul_right n big,
      Nat.mul_le_mul_left q large.le]
  have h3 : q = 3 := by omega
  subst q
  norm_num at loss b small ⊢
  by_cases more : 19 ≤ n
  · omega
  have dt : d ≤ 2 := by
    by_contra ht
    have := Nat.pow_le_pow_left (show 3 ≤ d by omega) 2
    omega
  have vt : v ≤ 4 := by omega
  nlinarith only [loss,large,vt,Nat.pow_le_pow_left vt 2]

end

theorem main : H1 → H2 → OMA.R_oeis_a203533_R2.H2 := by
  intro first rest n p k hp h2 hk large
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hq : 3 ≤ p^k := by
    have := hp.two_le
    exact le_trans (by omega : 3 ≤ p) (Nat.le_self_pow (by omega) p)
  by_cases small : 8*(c n-3-n)^2 ≤ p^k*n
  · apply (exact_test (p^k) n (by omega) (hp.odd_of_ne_two h2).pow).mpr
    exact (square n _ hq large small).trans (Nat.le_add_right _ _)
  have h := lt_of_not_ge small
  by_cases one : k = 1
  · subst k
    simp only [pow_one] at h large ⊢
    let : NeZero p := ⟨hp.ne_zero⟩
    exact (exact_test p n (by omega) (hp.odd_of_ne_two h2)).mpr (first n p hp h2 large h)
  · exact (exact_test (p^k) n (by omega) (hp.odd_of_ne_two h2).pow).mpr
      (rest n p k hp h2 (by omega) large h)

end OMA.R_oeis_a203533_R2_H2_R1
