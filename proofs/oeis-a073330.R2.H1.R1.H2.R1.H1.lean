import OMAReductions.R_oeis_a073330_R2_H1_R1_H2_R1

-- Step oeis-a073330.R2.H1.R1.H2.R1.H1 (odd starts 301..600), extending the merged proof
-- proofs/oeis-a073330.R2.H1.R1.H1.lean to the next range; its original credits follow.
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/p/oeis-a073330.R2.H1.R1.H1
-- OEIS A073330, https://oeis.org/A073330
-- Odd runs from @chenran818, bounded split by @walterreade in receipt 140658.

/-!
To evaluate ⌊π n⌋ use the integer quotient from Mathlib's lower decimal
bound on π. Check that the upper bound stays below the next integer at
each step actually needed. Odd starts in (300,600] reach an even value
in at most eleven steps. The start 317 needs all eleven.
-/

-- Credit: @benfavre
-- Source: https://lefttosolve.com/r/176737

private def low : ℕ := 314159265358979323846
private def den : ℕ := 10 ^ 20
private def step (n : ℕ) : ℕ := low * n / den

private lemma floor_eq (n : ℕ) (h : (low + 1) * n < (step n + 1) * den) :
    ⌊Real.pi * (n : ℝ)⌋₊ = step n := by
  have a : (step n : ℝ) * den ≤ (low : ℝ) * n := by
    exact_mod_cast Nat.div_mul_le_self (low * n) den
  have b : ((low : ℝ) + 1) * n < ((step n : ℝ) + 1) * den := by exact_mod_cast h
  have hn : (0 : ℝ) ≤ n := by positivity
  have l := mul_le_mul_of_nonneg_right Real.pi_gt_d20.le hn
  have u := mul_le_mul_of_nonneg_right Real.pi_lt_d20.le hn
  norm_num [low, den] at a b l u
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ Real.pi * (n : ℝ))).mpr
  constructor <;> linarith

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
theorem OMA.solution : OMA.R_oeis_a073330_R2_H1_R1_H2_R1.H1 := by
  intro n lo hi _
  have ok : ∀ n ∈ List.range 601, 300 < n → escapes 11 n = true := by decide +kernel
  exact sound 11 n (ok n (List.mem_range.mpr (by omega)) lo)
