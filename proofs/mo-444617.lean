import OMAStatements.S_mo_444617
import Mathlib

open Polynomial OMA.S_mo_444617

theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  have cf : ∀ n, (X + X ^ 2 : ℂ[X]).coeff n = if n = 1 ∨ n = 2 then 1 else 0 := by
    intro n
    simp only [coeff_add, coeff_X, coeff_X_pow]
    split_ifs <;> simp_all
  have cc : ∀ n, ((X + X ^ 2 : ℂ[X]).comp (X + X ^ 2)).coeff n =
      if n = 1 ∨ n = 4 then 1 else if n = 2 ∨ n = 3 then 2 else 0 := by
    have : (X + X ^ 2 : ℂ[X]).comp (X + X ^ 2) = X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
      simp only [add_comp, X_comp, pow_comp]; ring
    intro n
    rw [this]
    simp only [coeff_add, coeff_X, coeff_ofNat_mul, coeff_X_pow]
    split_ifs <;> simp_all
  have L : ∀ w : ℂ → ℝ, 0 ≤ w 1 → w 1 ≤ w 2 → 3 * w 1 ≠ w 2 →
      Failure w (X + X ^ 2) (X + X ^ 2) := by
    intro w h1 h2 hne
    refine ⟨w 1, 3 * w 1, w 2, ⟨⟨1, ?_, ?_⟩, ?_⟩, ⟨⟨2, ?_, ?_⟩, ?_⟩, ⟨⟨2, ?_, ?_⟩, ?_⟩, hne⟩
    · simp [cf]
    · simp [cf]
    · rintro a ⟨n, hn, rfl⟩
      rw [cf] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all
    · simp [cf]
    · simp [cf]; ring
    · rintro a ⟨n, hn, rfl⟩
      rw [cf] at hn ⊢
      split_ifs at hn ⊢ with hh
      · rcases hh with rfl | rfl <;> push_cast <;> linarith
      · simp at hn
    · rw [cc]; simp
    · rw [cc]; simp
    · rintro a ⟨n, hn, rfl⟩
      rw [cc] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all
  refine ⟨X + X ^ 2, X + X ^ 2, by simp [cf], by simp [cf], ?_, L _ (by simp) (by simp) (by simp), L _ (by simp) (by simp; positivity) (by simp; positivity)⟩
  intro p hp n hn
  obtain rfl : p = X + X ^ 2 := by simpa using hp
  rw [cf] at hn ⊢
  split_ifs at hn ⊢ <;> simp_all
