import OMAReductions.R_mo_338963_R1_H1_R1
-- Reduction mo-338963.R1.H1.R1.H2.R1 of step mo-338963.R1.H1.R1.H2
-- Credit: @PythonProgrammer77

/- For the Paseman equation from MathOverflow 338963 with j = k+2,
put x = k+1. Reduction modulo n makes t = (x^2-1)/n integral.
After eliminating n, the integer x+2-2t-t^2 is a ratio strictly between 0 and 1.
For longer gaps the two consecutive moduli give simultaneous divisibility tests. -/

namespace OMA.R_mo_338963_R1_H1_R1_H2_R1
open Finset

lemma trap (x t : ℤ) (ht : 2 ≤ t) (hx : 6*t ≤ x)
    (h : (x+2-2*t-t^2)*(x^3-2*x^2-4*x+1+t) =
      (5*t-6)*x^2 + (7*t-7)*x - (t+1)*(2*t-1)) : False := by
  have hx' : 0 < x := by omega
  have ha : 0 < (5*t-6)*x^2 + (7*t-7)*x - (t+1)*(2*t-1) := by
    have h1 : (t+1)*(2*t-1) ≤ x*x :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    nlinarith only [h1, mul_nonneg (show 0 ≤ 5*t-10 by omega) (sq_nonneg x),
      mul_pos (show 0 < 7*t-7 by omega) hx', sq_nonneg x]
  have hb : (5*t-6)*x^2 + (7*t-7)*x - (t+1)*(2*t-1) < x^3-2*x^2-4*x+1+t := by
    nlinarith only [mul_nonneg (show 0 ≤ x-5*t by omega) (sq_nonneg x),
      mul_nonneg (show 0 ≤ 4*x-7*t by omega) hx'.le, hx', ht, sq_nonneg t]
  have hD : 0 < x^3-2*x^2-4*x+1+t := ha.trans hb
  rcases le_or_gt (x+2-2*t-t^2) 0 with hu | hu
  · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu hD.le)) (h.symm ▸ ha)
  · have hu' : 1 ≤ x+2-2*t-t^2 := by omega
    nlinarith only [h, hb, mul_le_mul_of_nonneg_right hu' hD.le]

lemma gapTwoInt (n x : ℤ) (hn : 300 < n) (hx : 4 ≤ x) (hnx : 2*x+3 ≤ n)
    (h : (x-2)*n*(x*(x+1)) = (n-1)*((n-x)^2-1)) : False := by
  have hn' : 0 < n := by omega
  have hr : (n-x)^2 - 1 > 0 := by nlinarith [show 2 ≤ n-x by omega]
  have hu : (n-x)^2-1 < 2*x^3 := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    nlinarith only [h, mul_pos (show 0 < n-2 by omega) hr,
      mul_pos hn' (show 0 < x^2+2*x by positivity)]
  have hl : (x-2)*x*(x+1) < (n-x)^2-1 := by
    apply lt_of_mul_lt_mul_left _ hn'.le
    nlinarith only [h, hr]
  have hx30 : 30 ≤ x := by
    by_contra! hsmall
    have hc : x^3 ≤ 29^3 := by gcongr; omega
    nlinarith only [hu, hc, show 272 ≤ n-x by omega, sq_nonneg (n-x-272)]
  have hn6 : 6*x < n := by
    by_contra! hs
    have hc : (n-x)^2 ≤ (5*x)^2 := by gcongr <;> omega
    nlinarith only [hl, hc, mul_nonneg (show 0 ≤ x-30 by omega) (sq_nonneg x),
      hx30, sq_nonneg (x-1)]
  let t := n^2-(2*x+1)*n+2*x^2+4*x-1-x^3
  have ht : x^2-1 = n*t := by
    dsimp [t]
    linear_combination h
  have ht2 : 2 ≤ t := by
    by_contra! hs
    have hn2 : x^2-1 ≤ n := by nlinarith only [ht, mul_le_mul_of_nonneg_left (show t ≤ 1 by omega) hn'.le]
    have hb : 5*x ≤ n-x := by omega
    have hmul := mul_le_mul (show x^2-1-x ≤ n-x by omega) hb
      (show 0 ≤ 5*x by omega) (show 0 ≤ n-x by omega)
    nlinarith only [hu, hmul, mul_nonneg (show 0 ≤ x-30 by omega) (sq_nonneg x),
      hx30, sq_nonneg (x-1)]
  have hxt : 6*t ≤ x := by
    by_contra! hbad
    nlinarith only [ht, mul_le_mul_of_nonneg_right hn6.le (show 0 ≤ t by omega),
      mul_pos (show 0 < x by omega) (show 0 < 6*t-x by omega)]
  apply trap x t ht2 hxt
  have ht' : n^2-(2*x+1)*n+2*x^2+4*x-1-x^3 = t := rfl
  linear_combination (x^2-1+n*t-(2*x+1)*t)*ht + t^2*ht'

lemma conditions (n k j : ℕ) (hk : 3 ≤ k) (hkj : k+2 ≤ j) (hj : 2*j ≤ n-1)
    (h : (k - 1) * n * (∏ t ∈ Icc (k + 1) j, t) =
      (n - 1) * (n - k) * (∏ t ∈ Icc (k + 2) j, (n - t))) :
    n ∣ k * (∏ t ∈ Icc (k+2) j, t) ∧
    n-1 ∣ (k-1) * (∏ t ∈ Icc (k+1) j, t) := by
  have hc : n.Coprime (n-1) := (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right n)
  constructor
  · have hd : n ∣ (n-k) * (∏ t ∈ Icc (k+2) j, (n-t)) := by
      apply hc.dvd_of_dvd_mul_left
      rw [← mul_assoc, ← h]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have he : (∏ t ∈ Icc (k+2) j, ((↑(n-t) : ZMod n))) =
        (-1 : ZMod n)^(Icc (k+2) j).card * ∏ t ∈ Icc (k+2) j, (t : ZMod n) := by
      rw [← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun t ht => ?_
      have := (mem_Icc.mp ht).2
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_one_mul]
    rw [Nat.cast_mul, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_prod, he,
      neg_mul, neg_eq_zero, mul_left_comm, neg_one_pow_mul_eq_zero_iff] at h0
    rw [Nat.cast_mul, Nat.cast_prod]
    exact h0
  · apply hc.symm.dvd_of_dvd_mul_left
    rw [← mul_assoc, mul_comm n, h]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → ¬ IsPrimePow n → 3 ≤ k → 2 * (k+3) ≤ n-1 →
    n ∣ k * ((k+2)*(k+3)) → n-1 ∣ (k-1) * ((k+1)*(k+2)*(k+3)) →
    (k-1)*n*((k+1)*(k+2)*(k+3)) ≠ (n-1)*(n-k)*((n-(k+2))*(n-(k+3)))

def H2 : Prop :=
  ∀ n k j : ℕ, 300 < n → ¬ IsPrimePow n → 3 ≤ k → k+4 ≤ j → 2*j ≤ n-1 →
    n ∣ k * (∏ t ∈ Icc (k+2) j, t) → n-1 ∣ (k-1) * (∏ t ∈ Icc (k+1) j, t) →
    (k-1)*n*(∏ t ∈ Icc (k+1) j, t) ≠ (n-1)*(n-k)*(∏ t ∈ Icc (k+2) j, (n-t))

theorem main : H1 → H2 → OMA.R_mo_338963_R1_H1_R1.H2 := by
  intro h1 h2 n k j hn _ hp hk hkj hj h
  have ⟨ha,hb⟩ := conditions n k j hk hkj hj h
  have two : (∏ t ∈ Icc (k+1) (k+2), t) = (k+1)*(k+2) := by
    rw [prod_Icc_succ_top (a := k+1) (b := k+1) (by omega), Icc_self, prod_singleton]
  rcases (show j = k+2 ∨ j = k+3 ∨ k+4 ≤ j by omega) with rfl | rfl | h4
  · rw [two, Icc_self, prod_singleton] at h
    have hz := congrArg (fun m : ℕ => (m : ℤ)) h
    simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show k ≤ n by omega),
      Nat.cast_sub (show k+2 ≤ n by omega), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hz
    apply gapTwoInt n (↑k+1) (by omega) (by omega) (by omega)
    linear_combination hz
  · rw [prod_Icc_succ_top (a := k+2) (b := k+2) (by omega), Icc_self, prod_singleton] at ha
    rw [prod_Icc_succ_top (a := k+1) (b := k+2) (by omega), two] at hb h
    rw [prod_Icc_succ_top (a := k+2) (b := k+2) (by omega), Icc_self, prod_singleton] at h
    exact h1 n k hn hp hk hj ha hb h
  · exact h2 n k j hn hp hk h4 hj ha hb h

end OMA.R_mo_338963_R1_H1_R1_H2_R1
