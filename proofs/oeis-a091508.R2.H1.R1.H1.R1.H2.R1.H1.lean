import OMAReductions.R_oeis_a091508_R2_H1_R1_H1_R1_H2_R1

-- Step oeis-a091508.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a091508.R2.H1.R1.H1.R1.H2.R1
-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371781
-- Source: https://oeis.org/A091508
-- Credit: Adapted from proofs/oeis-a091508.R2.H1.R1.H1.R1.H1.lean by @StarrySky123123 (PR #371781);
--   parent positivity and even_returns lemmas by @William7743.

namespace OMA.A091508Range301To600

open OMA.S_oeis_a091508 OMA.R_oeis_a091508_R2_H1_R1

private def update (i x : ℕ) : ℕ :=
  let d := (i + 2).gcd x
  if d = 1 then x + (i + 2) else x / d

/-- Move an initial value to the common checkpoint. -/
private def advance (i x : ℕ) : ℕ → ℕ
  | 0 => x
  | t + 1 => advance (i + 1) (update i x) t

private lemma advance_eq (n i t : ℕ) : advance i (b n i) t = b n (i + t) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change advance (i + 1) (b n (i + 1)) t = _
    rw [ih, show i + 1 + t = i + (t + 1) by omega]

/-- Test the closed interval of times from i to i+t. -/
private def visit (i x : ℕ) : ℕ → Bool
  | 0 => x == 1
  | t + 1 => if x = 1 then true else visit (i + 1) (update i x) t

private lemma visit_iff (n i t : ℕ) :
    visit i (b n i) t = true ↔ ∃ j, i ≤ j ∧ j ≤ i + t ∧ b n j = 1 := by
  induction t generalizing i with
  | zero =>
    simp only [visit, beq_iff_eq, Nat.add_zero]
    constructor
    · exact fun h => ⟨i, le_rfl, le_rfl, h⟩
    · rintro ⟨j, lo, hi, hj⟩
      rwa [le_antisymm lo hi]
  | succ t ih =>
    by_cases h : b n i = 1
    · exact iff_of_true (by rw [visit, if_pos h]) ⟨i, le_rfl, by omega, h⟩
    rw [visit, if_neg h]
    change visit (i + 1) (b n (i + 1)) t = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨j, lo, hi, hj⟩
      exact ⟨j, by omega, by omega, hj⟩
    · rintro ⟨j, lo, hi, hj⟩
      have ne : i ≠ j := fun e => h (e.symm ▸ hj)
      exact ⟨j, by omega, by omega, hj⟩

/-- At time 9, all initial values in 301..600 lie in 1..88. -/
private lemma checkpoint :
    ∀ q, q < 15 → ∀ r, r < 20 → advance 0 (20 * q + r + 301) 9 ≤ 88 := by
  decide +kernel

private lemma after_checkpoint :
    ∀ x, x < 88 → visit 9 (x + 1) 126 = true := by
  decide +kernel

theorem hits_one (n : ℕ) (hlo : 300 < n) (hhi : n ≤ 600) : ∃ j : ℕ, b n j = 1 := by
  have bound : b n 9 ≤ 88 := by
    have check := checkpoint ((n - 301) / 20) (by omega) ((n - 301) % 20) (by omega)
    rw [show 20 * ((n - 301) / 20) + (n - 301) % 20 + 301 = b n 0 by rw [b]; omega,
      advance_eq] at check
    exact check
  have pos := positive (by omega : 0 < n) 9
  have check := after_checkpoint (b n 9 - 1) (by omega)
  rw [Nat.sub_add_cancel pos] at check
  obtain ⟨j, _, _, one⟩ := (visit_iff n 9 126).mp check
  exact ⟨j, one⟩

end OMA.A091508Range301To600

theorem OMA.solution : OMA.R_oeis_a091508_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _
  obtain ⟨j, one⟩ := OMA.A091508Range301To600.hits_one n hlo hhi
  exact ⟨1, by decide, fun N =>
    ⟨j + 2 * N, by omega, OMA.R_oeis_a091508_R2_H1_R1.even_returns one N⟩⟩
