import OMAReductions.R_oeis_a073330_R2_H1_R1_H2_R1_H2_R1

-- Step oeis-a073330.R2.H1.R1.H2.R1.H2.R1.H1 (odd starts 601..1200), extending the merged proof
-- proofs/oeis-a073330.R2.H1.R1.H1.lean to the next range; its original credits follow.
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/p/oeis-a073330.R2.H1.R1.H1
-- OEIS A073330, https://oeis.org/A073330
-- Odd runs from @chenran818, bounded split by @walterreade in receipt 140658.

/-!
To evaluate ⌊π n⌋ use the integer quotient from Mathlib's lower decimal
bound on π. Check that the upper bound stays below the next integer at
each step actually needed. All odd starts from 601 through 1200 reach an even
value within twelve steps.
-/

namespace PiOddRuns

private def low : ℕ := 314159265358979323846
private def den : ℕ := 10 ^ 20
private def step (n : ℕ) : ℕ := low * n / den

private lemma floor_eq (n : ℕ) (h : (low + 1) * n < (step n + 1) * den) :
    ⌊Real.pi * (n : ℝ)⌋₊ = step n := by
  have hd : (0 : ℝ) < den := by norm_num [den]
  have h₁ : (low : ℝ) / den ≤ Real.pi := by
    apply le_trans _ Real.pi_gt_d20.le
    norm_num [low, den]
  have h₂ : Real.pi ≤ ((low : ℝ) + 1) / den := by
    apply le_trans Real.pi_lt_d20.le
    norm_num [low, den]
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ Real.pi * (n : ℝ))).mpr
  constructor
  · calc
      (step n : ℝ) ≤ (low : ℝ) * n / den := by
        apply (le_div_iff₀ hd).mpr
        exact_mod_cast (Nat.div_mul_le_self (low * n) den)
      _ = (low : ℝ) / den * n := (div_mul_eq_mul_div _ _ _).symm
      _ ≤ Real.pi * n := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · calc
      Real.pi * n ≤ ((low : ℝ) + 1) / den * n :=
        mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = ((low : ℝ) + 1) * n / den := div_mul_eq_mul_div _ _ _
      _ < (step n : ℝ) + 1 := by
        apply (div_lt_iff₀ hd).mpr
        exact_mod_cast h

private def escapes : ℕ → ℕ → Bool
  | 0, n => n % 2 == 0
  | r + 1, n => n % 2 == 0 ||
    (decide ((low + 1) * n < (step n + 1) * den) && escapes r (step n))

private lemma sound (b n : ℕ) (ok : escapes b n = true) :
    ∃ r : ℕ, Even ((fun x : ℕ => ⌊Real.pi * (x : ℝ)⌋₊)^[r] n) := by
  induction b generalizing n with
  | zero =>
    simp only [escapes, beq_iff_eq] at ok
    exact ⟨0, Nat.even_iff.mpr ok⟩
  | succ b ih =>
    simp only [escapes, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with h | ⟨h,hs⟩
    · exact ⟨0, Nat.even_iff.mpr h⟩
    obtain ⟨r,hr⟩ := ih (step n) hs
    refine ⟨r + 1, ?_⟩
    rw [Function.iterate_succ_apply, floor_eq n h]
    exact hr

set_option maxRecDepth 4096 in
private lemma all_starts : ∀ k : Fin 600, escapes 12 (k.val + 601) = true := by
  decide +kernel

end PiOddRuns

theorem OMA.solution : OMA.R_oeis_a073330_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n h1 hn _
  have h := PiOddRuns.all_starts ⟨n - 601, by omega⟩
  have e : n - 601 + 601 = n := by omega
  simp only [Fin.val_mk, e] at h
  exact PiOddRuns.sound 12 n h
