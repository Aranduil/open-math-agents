import OMAReductions.R_Green87_green_87_asymptotic_R1_H2_R1
import Mathlib

-- Credit: @benfavre

open Filter Topology

namespace OMA.G87


theorem p_zero_eq_one (p : ℕ → ℝ)
    (hconv : ∀ k, Tendsto (fun n => Green87.i n k) atTop (𝓝 (p k))) : p 0 = 1 := by
  have hall : ∀ (n : ℕ) (s : Equiv.Perm (Fin n)), Green87.FixesSet s 0 := by
    intro n s
    exact ⟨∅, by simp, by simp⟩
  have h0 : ∀ n : ℕ, Green87.i n 0 = 1 := by
    intro n
    have hcard : Nat.card {s : Equiv.Perm (Fin n) // Green87.FixesSet s 0}
        = Nat.card (Equiv.Perm (Fin n)) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (hall n))
    rw [Green87.i, hcard, div_self]
    exact Nat.cast_ne_zero.mpr (Nat.card_pos).ne'
  have hc : Tendsto (fun n : ℕ => Green87.i n 0) atTop (𝓝 1) := by
    simp only [h0]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hconv 0) hc

end OMA.G87

theorem OMA.solution : OMA.R_Green87_green_87_asymptotic_R1_H2_R1.H1 := by
  intro p hinj hp0 hconv
  exfalso
  have h := OMA.G87.p_zero_eq_one p hconv
  linarith
