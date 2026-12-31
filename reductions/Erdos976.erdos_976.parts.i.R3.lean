import FormalConjectures.ErdosProblems.«976»

/-
# Erdős 976(i) via a second moment of medium prime counts

Credit: @TheBeems. Inspired by @Ethant35's linear support and local estimate
in reductions/Erdos976.erdos_976.parts.i.R2.lean (PR #264470).
H2 counts ordered pairs in the same logarithmic bin, including the diagonal.
It allows exceptional bins of size comparable to n / sqrt(log n). H1 is
the linear support input with the final occupied bin as cutoff. Both are
hypotheses here.
-/

namespace OMA.R_Erdos976_erdos_976_parts_i_R3

open Polynomial Finset Filter

open scoped Classical

private theorem sq_sum_range_le (w : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range k, w i) ^ 2 ≤
      (k : ℝ) * ∑ i ∈ range k, (w i) ^ 2 := by
  simpa [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ : ℕ => (1 : ℝ)) w)

/-- A positive linear amount of support above n, up to the last bin. -/
def H1 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
    let mass : ℕ → ℝ := fun i =>
      (((Icc 1 (Erdos976.F f n)).filter fun (p : ℕ) =>
        p.Prime ∧ (n : ℝ) * Real.exp (i : ℝ) < (p : ℝ) ∧
        (p : ℝ) ≤ (n : ℝ) * Real.exp ((i : ℝ) + 1) ∧
        ∃ m : ℕ, m ∈ Icc 1 n ∧ (p : ℤ) ∣ f.eval (m : ℤ)).card : ℝ)
    ∃ k : ℕ,
      a * n ≤ ∑ i ∈ range k, mass i ∧
      (n : ℝ) * Real.exp (k : ℝ) ≤ Real.exp 1 * Erdos976.F f n

/-- A second moment bound only for an initial window of logarithmic bins. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let mass : ℕ → ℝ := fun i =>
      (((Icc 1 (Erdos976.F f n)).filter fun (p : ℕ) =>
        p.Prime ∧ (n : ℝ) * Real.exp (i : ℝ) < (p : ℝ) ∧
        (p : ℝ) ≤ (n : ℝ) * Real.exp ((i : ℝ) + 1) ∧
        ∃ m : ℕ, m ∈ Icc 1 n ∧ (p : ℤ) ∣ f.eval (m : ℤ)).card : ℝ)
    ∀ k : ℕ,
      (k : ℝ) ≤ b * Real.log n →
      Real.log n * (∑ i ∈ range k, (mass i) ^ 2) ≤ C * (n : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @Erdos976.erdos_976.parts.i := by
  intro hsupport hpairs f hf hd
  obtain ⟨a, ha, hs⟩ := hsupport f hf hd
  obtain ⟨b, C, hb, hC, he⟩ := hpairs f hf hd
  let c := min b (a ^ 2 / C)
  have hc : 0 < c := lt_min hb (by positivity)
  refine ⟨c, hc, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp 1, ?_⟩
  filter_upwards [hs, he, eventually_ge_atTop 1] with n hn hpair hn1
  let mass : ℕ → ℝ := fun i =>
    (((Icc 1 (Erdos976.F f n)).filter fun (p : ℕ) =>
      p.Prime ∧ (n : ℝ) * Real.exp (i : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ (n : ℝ) * Real.exp ((i : ℝ) + 1) ∧
      ∃ m : ℕ, m ∈ Icc 1 n ∧ (p : ℤ) ∣ f.eval (m : ℤ)).card : ℝ)
  obtain ⟨k, hk, htop⟩ := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn'
  have hl := Real.log_nonneg hn'
  have hgain : c * Real.log n ≤ (k : ℝ) := by
    by_cases hw : (k : ℝ) ≤ b * Real.log n
    · have hsq := (pow_le_pow_left₀ (mul_nonneg ha.le hn0.le) hk 2).trans
          (sq_sum_range_le mass k)
      have aux : (a ^ 2 * Real.log n) * (n : ℝ) ^ 2 ≤
          ((k : ℝ) * C) * (n : ℝ) ^ 2 := by
        calc
          _ = Real.log n * (a * (n : ℝ)) ^ 2 := by ring
          _ ≤ Real.log n * ((k : ℝ) * ∑ i ∈ range k, (mass i) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hl
          _ = (k : ℝ) * (Real.log n * ∑ i ∈ range k, (mass i) ^ 2) := by ring
          _ ≤ (k : ℝ) * (C * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hpair k hw) (Nat.cast_nonneg k)
          _ = _ := by ring
      refine (mul_le_mul_of_nonneg_right (min_le_right b (a ^ 2 / C)) hl).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hC]
      exact le_of_mul_le_mul_right aux (by positivity)
    · exact (mul_le_mul_of_nonneg_right (min_le_left b (a ^ 2 / C)) hl).trans
        (le_of_not_ge hw)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ (1 + c) = (n : ℝ) * Real.exp (c * Real.log n) := by
      rw [Real.rpow_def_of_pos hn0, mul_add, mul_one, Real.exp_add, Real.exp_log hn0,
        mul_comm (Real.log n) c]
    _ ≤ (n : ℝ) * Real.exp (k : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgain) hn0.le
    _ ≤ _ := htop

end OMA.R_Erdos976_erdos_976_parts_i_R3