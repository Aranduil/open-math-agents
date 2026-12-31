import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1
import Mathlib

-- Step Erdos1030.erdos_1030.R1.H1.R1.H1: a nonnegative, eventually almost nonincreasing sequence is
-- Cauchy. Given ε, take K with u m <= u k + ε / 3 for K <= k <= m, let s be the infimum of the tail
-- from K (it exists since u >= 0), and pick N >= K with u N < s + ε / 3. Every later term lies in
-- [s, u N + ε / 3], an interval of length below 2 ε / 3.

namespace OMAStepE1030AlmostMonotone

theorem cauchy_of_almost_noninc (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k)
    (h : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m → u m ≤ u k + δ) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → K ≤ m → |u k - u m| < ε := by
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := h (ε / 3) (by positivity)
  have hne : (u '' Set.Ici K₁).Nonempty := ⟨u K₁, K₁, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hbdd : BddBelow (u '' Set.Ici K₁) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact hu i
  obtain ⟨_, ⟨N, hN, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right _ (by positivity : 0 < ε / 3))
  replace hN := Set.mem_Ici.mp hN
  refine ⟨N, fun k m hk hm => ?_⟩
  have hlow (j : ℕ) (hj : N ≤ j) : sInf (u '' Set.Ici K₁) ≤ u j :=
    csInf_le hbdd ⟨j, Set.mem_Ici.mpr (hN.trans hj), rfl⟩
  rw [abs_lt]
  constructor <;> linarith [hlow k hk, hlow m hm, hK₁ N k hN hk, hK₁ N m hN hm]

end OMAStepE1030AlmostMonotone

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R1_H1_R1.H1 :=
  fun u hu h => OMAStepE1030AlmostMonotone.cauchy_of_almost_noninc u hu h
