import OMAStatements.S_mo_428094
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Problem: a simple module of the quantum plane at a root of unity (MathOverflow 428094)
-- Upstream: formal-conjectures statements/mo-428094.lean (declaration OMA.S_mo_428094.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- The relation is q^i = q · q^(i-1) in ℤ/n. Simplicity: the eigenvalues ζ q^i of X are
-- distinct, so applying ∏_{j ≠ i} (X - ζ q^j) to a vector w ∈ W with w_i ≠ 0 gives a nonzero
-- multiple of v_i; then Y moves v_i to every v_j, so W contains a basis.

namespace OMA.P428094

open OMA.S_mo_428094

variable {k : Type} [Field k] {n : ℕ} [NeZero n]

theorem qshift (q : k) (hq : q ^ n = 1) (m : ZMod n) : q ^ m.val = q * q ^ (m - 1).val := by
  have e : m = (m - 1) + 1 := by ring
  conv_lhs => rw [e]
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hq, pow_add, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ hq, pow_one, mul_comm]

theorem X_apply (q ζ : k) (v : ZMod n → k) (i : ZMod n) :
    X q ζ v i = ζ * q ^ i.val * v i := rfl

theorem Y_apply (ξ : k) (v : ZMod n → k) (i : ZMod n) : Y ξ v i = ξ * v (i - 1) := rfl

theorem Y_single (ξ : k) (i : ZMod n) :
    Y ξ (Pi.single i 1) = ξ • (Pi.single (i + 1) 1 : ZMod n → k) := by
  funext m
  rw [Y_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.single_apply, sub_eq_iff_eq_add]

end OMA.P428094

open OMA.S_mo_428094 OMA.P428094 in
theorem OMA.solution : type_of% @OMA.S_mo_428094.main := by
  intro k _ _ n _ q ζ ξ hq hζ hξ
  constructor
  · apply LinearMap.ext
    intro v
    funext m
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      X_apply, Y_apply]
    rw [qshift q hq.pow_eq_one m]
    ring
  · intro W hX hY
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hw0 (funext h)
    set lam : ZMod n → k := fun m => ζ * q ^ m.val with hlam
    have step : ∀ S : Finset (ZMod n), ∃ u ∈ W, ∀ m, u m = (∏ j ∈ S, (lam m - lam j)) * w m := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨w, hwW, fun m => by simp⟩
      | insert j S hj ih =>
        obtain ⟨u, huW, hu⟩ := ih
        refine ⟨X q ζ u - lam j • u, W.sub_mem (hX u huW) (W.smul_mem _ huW), fun m => ?_⟩
        rw [Finset.prod_insert hj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, X_apply, hu m]
        simp only [hlam]
        ring
    obtain ⟨u, huW, hu⟩ := step (Finset.univ.erase i)
    have hdist : ∀ j, j ≠ i → lam i - lam j ≠ 0 := by
      intro j hji h
      apply hji
      have h1 : ζ * q ^ i.val = ζ * q ^ j.val := sub_eq_zero.1 h
      have h2 := mul_left_cancel₀ hζ h1
      exact ZMod.val_injective n (hq.pow_inj (ZMod.val_lt j) (ZMod.val_lt i) h2.symm)
    set c := ∏ j ∈ Finset.univ.erase i, (lam i - lam j) with hc
    have hc0 : c ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact hdist j (Finset.ne_of_mem_erase hj)
    have hu' : u = (c * w i) • (Pi.single i 1 : ZMod n → k) := by
      funext m
      rw [hu m, Pi.smul_apply, smul_eq_mul]
      by_cases hm : m = i
      · subst hm; simp [hc]
      · rw [Finset.prod_eq_zero (f := fun j => lam m - lam j) (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩) (sub_self _)]
        simp [Pi.single_apply, hm]
    have hsi : (Pi.single i 1 : ZMod n → k) ∈ W := by
      have := W.smul_mem (c * w i)⁻¹ huW
      rw [hu', smul_smul, inv_mul_cancel₀ (mul_ne_zero hc0 hi), one_smul] at this
      exact this
    have hall : ∀ t : ℕ, (Pi.single (i + t) 1 : ZMod n → k) ∈ W := by
      intro t
      induction t with
      | zero => simpa using hsi
      | succ t ih =>
        have h1 := W.smul_mem ξ⁻¹ (hY _ ih)
        rw [Y_single, smul_smul, inv_mul_cancel₀ hξ, one_smul] at h1
        push_cast
        rwa [← add_assoc]
    have hj : ∀ j : ZMod n, (Pi.single j 1 : ZMod n → k) ∈ W := by
      intro j
      have := hall (j - i).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
    rw [Submodule.eq_top_iff']
    intro v
    rw [← Finset.univ_sum_single v]
    refine W.sum_mem fun j _ => ?_
    have e : (Pi.single j (v j) : ZMod n → k) = v j • Pi.single j 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [e]
    exact W.smul_mem _ (hj j)
