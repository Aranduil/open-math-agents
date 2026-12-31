import OMAReductions.R_oeis_a330995_R1_H2_R1_H2_R1

/-!
Use a quadratic saving in each factor of the strict-partition product.
This narrows the modulus range in the parent estimate at both ends.
The strict product bound and the two coefficient identities come from
the imported reduction oeis-a330995.R1.H2.R1 by @MonMothma1ABY.
-/

open Finset PowerSeries
open OMA.S_oeis_a330995 (Q)
open OMA.R_oeis_a330995_R1_H2_R1 (strict_product strict_pos rough_pair)

private lemma factor_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 + x ≤ Real.exp (x - x^2 / 6) := by
  let t := x / 2 - x^2 / 12
  have ht : 5 * x / 12 ≤ t := by dsimp [t]; nlinarith
  have ht0 : 0 ≤ 5 * x / 12 := by positivity
  calc
    1 + x ≤ (t + 1)^2 := by
      have hs := pow_le_pow_left₀ ht0 ht 2
      dsimp [t] at *
      nlinarith only [hs, sq_nonneg x]
    _ ≤ (Real.exp t)^2 := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp t) 2
    _ = Real.exp (x - x^2 / 6) := by
      rw [sq, ← Real.exp_add]
      congr 1
      dsimp [t]
      ring

private lemma geom_block (n : ℕ) {s M : ℝ} (h : s * (M + 1) = M) :
    (∑ i ∈ Icc 1 n, s^i) = M * (1 - s^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, pow_succ]
    linear_combination s^n * h

private lemma product_bound (n : ℕ) {m : ℝ} (hm : 2 ≤ m) :
    let s := m / (m + 1)
    (∏ i ∈ Icc 1 n, (1 + s^i)) ≤ Real.exp (14/15 * m) := by
  intro s
  have hm0 : 0 < m := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by
    dsimp [s]
    exact (div_le_one (by positivity)).mpr (by linarith)
  let M := m^2 / (2*m + 1)
  have h1 : s * (m + 1) = m := div_mul_cancel₀ _ (by positivity)
  have h2 : s^2 * (M + 1) = M := by dsimp [s, M]; field_simp; ring
  have hM : 2/5 * m ≤ M := by
    dsimp [M]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc
    _ ≤ ∏ i ∈ Icc 1 n, Real.exp (s^i - (s^i)^2 / 6) := by
      apply prod_le_prod (fun i _ => by positivity)
      exact fun i _ => factor_bound (pow_nonneg hs.le i) (pow_le_one₀ hs.le hs1)
    _ ≤ _ := by
      rw [← Real.exp_sum, sum_sub_distrib, ← sum_div, geom_block n h1]
      simp_rw [pow_right_comm s _ 2]
      rw [geom_block n h2, pow_right_comm s 2 n, Real.exp_le_exp]
      have hsn := pow_le_one₀ hs.le hs1 (n := n)
      have h0 : 0 ≤ s^n := by positivity
      have hm' : 0 ≤ M := by positivity
      have hn : (s^n)^2 ≤ s^n := by nlinarith
      nlinarith only [hM, mul_le_mul_of_nonneg_left hn hm',
        mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hsn), mul_nonneg hm0.le h0]

private lemma exp_bound : Real.exp (29 / 15) < 7 := by
  have h : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have hh : Real.exp 2 < 2.72^2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    exact mul_self_lt_mul_self (Real.exp_pos _).le h
  rw [show (29:ℝ)/15 = 2 - 1/15 by norm_num, Real.exp_sub, div_lt_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (1/15)]

private lemma strict_bound {n : ℕ} (hn : 1 ≤ n) : Q n < 7^(n.sqrt + 1) := by
  let m := n.sqrt + 1
  have hm : 2 ≤ (m : ℝ) := by
    have h := Nat.sqrt_le_sqrt hn
    exact_mod_cast (show 2 ≤ m by dsimp [m]; norm_num at h; omega)
  have hm0 : 0 < (m : ℝ) := by positivity
  let s := (m : ℝ) / (m + 1 : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hc : (Q n : ℝ) * s^n ≤ Real.exp (14/15 * m) :=
    (strict_product n hs).trans (product_bound n hm)
  have hi : s⁻¹ ≤ Real.exp (1 / (m : ℝ)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    dsimp [s]
    rw [inv_div]
    field_simp
    linarith
  have hu : (s⁻¹)^n ≤ Real.exp m := by
    apply (pow_le_pow_left₀ (inv_pos.mpr hs).le hi n).trans
    rw [← Real.exp_nat_mul, mul_one_div, Real.exp_le_exp, div_le_iff₀ hm0]
    exact_mod_cast (Nat.lt_succ_sqrt n).le
  have hq : (Q n : ℝ) < (7:ℝ)^m := by
    calc
      _ = ((Q n : ℝ) * s^n) * (s⁻¹)^n := by
        rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hs.ne')]
      _ ≤ Real.exp (14/15 * m) * Real.exp m :=
        mul_le_mul hc hu (by positivity) (Real.exp_pos _).le
      _ = Real.exp (29/15) ^ m := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
      _ < _ := pow_lt_pow_left₀ exp_bound (Real.exp_pos _).le (Nat.succ_ne_zero _)
  exact_mod_cast hq

/-- Even vanishing of the second coefficient alone forces this smaller window. -/
private lemma modulus_window {r n : ℕ} (hr : 1 < r) (hn : 1 ≤ n)
    (hf : ∀ p : ℕ, p.Prime → p ∣ r → n^2 < p) :
    let E := pentagonalSeries (ZMod r)
    coeff n (E^(r-1) * PowerSeries.expand 2 (by decide) E) = 0 →
      n^2 < r ∧ r < 7^(n.sqrt + 1) := by
  intro E hz
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hr.ne'
  have hq : (Q n : ZMod r) = 0 := (rough_pair hr hf).2.symm.trans hz
  exact ⟨(hf p hp hd).trans_le (Nat.le_of_dvd (by omega) hd),
    (Nat.le_of_dvd (strict_pos hn) ((ZMod.natCast_eq_zero_iff _ _).mp hq)).trans_lt
      (strict_bound hn)⟩

theorem OMA.solution : OMA.R_oeis_a330995_R1_H2_R1_H2_R1.H1 := by
  intro r hr hsmall n hn hf _ _
  right
  intro hz
  have h := (modulus_window hr (by omega : 1 ≤ n) hf hz).1
  nlinarith
