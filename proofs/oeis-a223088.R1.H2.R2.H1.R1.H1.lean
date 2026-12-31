import OMAReductions.R_oeis_a223088_R1_H2_R2_H1_R1

-- Step oeis-a223088.R1.H2.R2.H1.R1.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A223088
-- Strengthens the octave argument in the parent reduction.
-- Credit: @Zihanbubu
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402963

namespace Octaves223088
open OMA.S_oeis_a223088

/-- A lower visit at the image can be read directly at the input, including
    the rounding boundary 3*x + 1 = 4*2^k. Two lower visits in a row
    put the new point strictly below this cutoff, except at the fixed point. -/
lemma cutoff (x : ℕ) (hx : 0 < x) :
    (if 2*f x < 3*2^(Nat.log 2 (f x)) then 1 else 0) + Nat.log 2 x =
        x%2 + Nat.log 2 (f x) ∧
    (2*f x < 3*2^(Nat.log 2 (f x)) ↔ 4*2^(Nat.log 2 x) ≤ 3*x+1) ∧
    (1 < x → 2*x < 3*2^(Nat.log 2 x) → 2*f x < 3*2^(Nat.log 2 (f x)) →
        3*f x+1 < 4*2^(Nat.log 2 (f x))) := by
  have lo := Nat.pow_log_le_self 2 hx.ne'
  have hi := Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) x
  rw [pow_succ] at hi
  by_cases ev : x % 2 = 0
  · have e : 2*f x = 3*x := by simp only [f, if_pos ev]; omega
    by_cases h : 2^(Nat.log 2 x + 1) ≤ f x
    · have l := Nat.log_eq_of_pow_le_of_lt_pow h
        (show f x < 2^(Nat.log 2 x + 1 + 1) by rw [pow_succ, pow_succ]; omega)
      rw [l, pow_succ]
      rw [pow_succ] at h
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · split <;> omega
      all_goals omega
    · have l := Nat.log_eq_of_pow_le_of_lt_pow
        (show 2^Nat.log 2 x ≤ f x by omega) (lt_of_not_ge h)
      rw [l]
      rw [pow_succ] at h
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · split <;> omega
      all_goals omega
  · have err : 3*x ≤ 4*f x + 1 ∧ 4*f x ≤ 3*x + 1 := by
      unfold f
      split_ifs <;> omega
    by_cases h : 2^Nat.log 2 x ≤ f x
    · have l := Nat.log_eq_of_pow_le_of_lt_pow h
        (show f x < 2^(Nat.log 2 x + 1) by rw [pow_succ]; omega)
      rw [l]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · split <;> omega
      all_goals omega
    · obtain ⟨k,hk⟩ : ∃ k, Nat.log 2 x = k+1 := by
        cases he : Nat.log 2 x with
        | zero => rw [he, pow_zero] at h; omega
        | succ k => exact ⟨k,rfl⟩
      rw [hk,pow_succ] at lo h
      have l := Nat.log_eq_of_pow_le_of_lt_pow
        (show 2^k ≤ f x by omega) (show f x < 2^(k+1) by rw [pow_succ]; omega)
      rw [l,hk,pow_succ]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · split <;> omega
      all_goals omega

/-- In the binary itinerary (L = lower, U = upper) neither UU nor LLL
    occurs on an orbit starting above 1. Both restrictions are sharp. -/
lemma forbidden (x : ℕ) (hx : 1 < x) :
    let lower := fun n : ℕ => 2*n < 3*2^(Nat.log 2 n)
    (lower x ∨ lower (f x)) ∧ ¬ (lower x ∧ lower (f x) ∧ lower (f (f x))) := by
  dsimp only
  have a := (cutoff x (by omega)).2
  constructor
  · by_cases h : 2*x < 3*2^(Nat.log 2 x)
    · exact Or.inl h
    · exact Or.inr (a.1.mpr (by omega))
  · rintro ⟨u,v,w⟩
    have pos : 0 < f x := by unfold f; split_ifs <;> omega
    exact (a.2 hx u v).not_ge ((cutoff (f x) pos).2.1.mp w)

end Octaves223088

theorem OMA.solution : OMA.R_oeis_a223088_R1_H2_R2_H1_R1.H1 := by
  intro x hx
  exact (Octaves223088.cutoff x hx).1
