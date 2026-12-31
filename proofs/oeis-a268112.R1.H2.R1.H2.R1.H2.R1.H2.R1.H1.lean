import OMAReductions.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a268112.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a268112.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → 11 ≤ p → p ≠ 16843 → p ≠ 2124679 →     ¬ (p:ℤ)^3 ∣ (∑ i ∈ Icc 1 (p-1), ((i:ℚ)^2)⁻¹).num

-- Source: proofs/oeis-a268112.R1.H2.R1.H2.R1.H1.lean
-- Credit: @vavo (numerator/denominator pairs for sums of reciprocals).
-- Here the summands are inverse squares and the pairs are exact.

open Finset

namespace SquaredReciprocals

private def pair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let z := pair n
    (z.1 * (n + 1)^2 + z.2, z.2 * (n + 1)^2)

private theorem pair_spec (n : ℕ) :
    (pair n).2 ≠ 0 ∧
    ∑ i ∈ Icc 1 n, ((i : ℚ)^2)⁻¹ = ((pair n).1 : ℚ) / (pair n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    obtain ⟨hd, hs⟩ := ih
    constructor
    · rw [pair]
      exact mul_ne_zero hd (pow_ne_zero _ (Nat.succ_ne_zero n))
    · rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), hs, pair]
      have hd' : ((pair n).2 : ℚ) ≠ 0 := by exact_mod_cast hd
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]
      field_simp <;> ring

set_option maxRecDepth 4096 in
private theorem checked : ∀ i : Fin 601, let p := i.val
    300 < p → p.Prime → ¬ p^3 ∣ (pair (p-1)).1 := by
  decide +kernel

end SquaredReciprocals

open SquaredReciprocals in
theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp _ _ _ h
  obtain ⟨hd, hs⟩ := pair_spec (p-1)
  have hnum := Rat.num_dvd ((pair (p-1)).1 : ℤ) (Int.natCast_ne_zero.mpr hd)
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, ← hs] at hnum
  have hdiv := h.trans hnum
  apply checked ⟨p, Nat.lt_succ_of_le hhi⟩ hlo hp
  exact_mod_cast hdiv
