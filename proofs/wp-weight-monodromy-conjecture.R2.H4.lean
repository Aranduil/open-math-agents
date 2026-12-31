import OMAReductions.R_wp_weight_monodromy_conjecture_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture
open scoped Padic

noncomputable section

namespace MonodromyDescent

open Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Transfer the test to the minimal polynomial of the original number. -/
theorem weilOfPower {q e : ℕ} {w : ℤ} {α : AlgebraicClosure ℚ_[ℓ]}
    (he : 0 < e) (h : IsWeilNumber ℓ (q ^ e) w (α ^ e)) : IsWeilNumber ℓ q w α := by
  obtain ⟨P, hm, _, hroot, hnorm⟩ := h
  have hm' : (P.comp (X ^ e)).Monic :=
    hm.comp (monic_X_pow _) (by simpa using he.ne')
  have hz : aeval α (P.comp (X ^ e)) = 0 := by
    rw [aeval_def, eval₂_comp]
    simpa using hroot
  have hi : IsIntegral ℚ α := ⟨_, hm', hz⟩
  refine ⟨minpoly ℚ α, minpoly.monic hi, minpoly.irreducible hi, ?_, ?_⟩
  · rw [← aeval_def]
    exact minpoly.aeval _ _
  · intro z hzm
    have hz' := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (minpoly.dvd ℚ α hz) hzm
    rw [eval₂_comp] at hz'
    have hn := hnorm (z ^ e) (by simpa using hz')
    apply (pow_left_inj₀ (norm_nonneg z) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
      he.ne').mp
    rw [← Complex.norm_pow, hn, Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg q),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg q), mul_comm]

theorem rootPower {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (A : Module.End ℚ_[ℓ] V) (e : ℕ) (α : AlgebraicClosure ℚ_[ℓ])
    (h : A.charpoly.eval₂ (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) α = 0) :
    (A ^ e).charpoly.eval₂ (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (α ^ e) = 0 := by
  rw [eval₂_eq_eval_map, ← LinearMap.charpoly_baseChange] at h ⊢
  rw [LinearMap.baseChange_pow]
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
    (((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr h).pow e)

end MonodromyDescent

open MonodromyDescent

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2.H4 := by
  intro ℓ d _ M A q e w j hA he hw
  obtain ⟨F, hF, hroots⟩ := hw
  let W := (M (j - 1)).comap (M j).subtype
  let L : Module.End ℚ_[ℓ] (M j) := A.toLinearMap.restrict (p := M j) (hA j)
  have hL : W ≤ W.comap L := fun x hx => hA (j-1) x.val hx
  let G : Module.End ℚ_[ℓ] (Grade M j) := W.mapQ W L hL
  have lift : ∀ x : M j, G (W.mkQ x) = W.mkQ (L x) := fun _ => rfl
  have liftPow (k : ℕ) (x : M j) :
      ∃ y : M j, y.val = (A ^ k) x.val ∧ (G ^ k) (W.mkQ x) = W.mkQ y := by
    induction k with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, hgy⟩ := ih
      refine ⟨L y, ?_, ?_⟩
      · rw [pow_succ', LinearEquiv.mul_apply, ← hy]
        rfl
      · rw [pow_succ', Module.End.mul_apply, hgy, lift]
  have hh : F = G ^ e := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := W.mkQ_surjective v
    obtain ⟨y, hy, hfy⟩ := hF x
    obtain ⟨z, hz, hgz⟩ := liftPow e x
    have hzy : z = y := Subtype.ext (hz.trans hy.symm)
    rw [hgz, hzy]
    exact hfy
  refine ⟨G, fun x => ⟨L x, rfl, lift x⟩, ?_⟩
  intro α hα
  apply weilOfPower he
  apply hroots
  rw [hh]
  exact rootPower G e α hα

end
