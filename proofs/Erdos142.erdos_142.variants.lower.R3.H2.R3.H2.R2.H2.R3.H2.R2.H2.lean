-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H2.R2.H2.R3.H2.R2.H2
-- Credit: @filandra (clone of merged proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R2.H2.R2.H2)

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R2
import Mathlib

namespace OMABase12

/-- A colouring of the residues mod 12 with three colours in which a + c = 2 b forces b = a. -/
def gl (n : ℕ) : ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD n 0

end OMABase12

open OMABase12 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R2_H2_R3_H2_R2.H2 := by
  intro k
  induction k with
  | zero => exact ⟨fun _ => ⟨0, by norm_num⟩, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hg : ∀ r < 12, gl r < 3 ∧ ∀ s < 12, gl r = gl ((r + s) % 12) →
      gl ((r + s) % 12) = gl ((r + 2 * s) % 12) → s = 0 := by decide
    have m (a : ℕ) := Nat.mod_lt a (by norm_num : 0 < 12)
    refine ⟨fun a => ⟨gl (a % 12) + 3 * c (a / 12), by
      have := (hg _ (m a)).1
      have := (c (a / 12)).isLt
      rw [pow_succ]
      omega⟩, fun a t h1 h2 => ?_⟩
    simp only [Fin.ext_iff] at h1 h2
    have g0 := (hg _ (m a)).1
    have g1 := (hg _ (m (a + t))).1
    have g2 := (hg _ (m (a + 2 * t))).1
    obtain ⟨t', rfl⟩ := Nat.dvd_of_mod_eq_zero ((hg _ (m a)).2 _ (m t) (by rw [← Nat.add_mod]; omega)
      (by rw [← Nat.add_mod, show (a % 12 + 2 * (t % 12)) % 12 = (a + 2 * t) % 12 by omega]; omega))
    rw [show (a + 12 * t') / 12 = a / 12 + t' by omega] at h1 h2
    rw [show (a + 2 * (12 * t')) / 12 = a / 12 + 2 * t' by omega] at h2
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 12 (hc (a / 12) t' (Fin.ext (by omega)) (Fin.ext (by omega)))
