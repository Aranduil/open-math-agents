import OMAReductions.R_mo_336164_R1

-- Proof mo-336164.R1.H2:
-- Extend any isometry φ : S → Ambient (Ambient = EuclideanSpace ℝ (Fin 3)) to
-- a global isometry equivalence e : Ambient ≃ᵢ Ambient:
--   1. If S is empty, return the identity.
--   2. Otherwise pick x₀ ∈ S and translate to ψ₀ : S' → Ambient with 0 ∈ S', ψ₀ 0 = 0.
--   3. By polarization, inner ℝ (ψ₀ a) (ψ₀ b) = inner ℝ a b for all a, b ∈ S'.
--      Pick a basis of W = span S' inside S' to build a linear isometry
--      Li : W →ₗᵢ[ℝ] Ambient agreeing with ψ₀ on S'.
--   4. Apply Mathlib's LinearIsometry.extend (and surjectivity in finite
--      dimension) to get U : Ambient ≃ₗᵢ[ℝ] Ambient, and conjugate by translations.
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_mo_336164

theorem OMA.solution : OMA.R_mo_336164_R1.H2 := by
  intro S φ hφ
  by_cases hne : S.Nonempty
  swap
  · refine ⟨IsometryEquiv.refl Ambient, fun ⟨x, hx⟩ => (hne ⟨x, hx⟩).elim⟩
  obtain ⟨x0, hx0⟩ := hne
  let S' : Set Ambient := {v | v + x0 ∈ S}
  have h0S' : (0 : Ambient) ∈ S' := by simpa [S'] using hx0
  let ψ0 : S' → Ambient := fun v => φ ⟨v.val + x0, v.property⟩ - φ ⟨x0, hx0⟩
  have hψ0_zero : ψ0 ⟨0, h0S'⟩ = 0 := by simp [ψ0]
  have hψ0_iso : Isometry ψ0 := by
    intro a b
    change edist (φ ⟨a.val + x0, a.property⟩ - φ ⟨x0, hx0⟩)
                 (φ ⟨b.val + x0, b.property⟩ - φ ⟨x0, hx0⟩) = edist a.val b.val
    rw [edist_sub_right]
    have h1 := hφ ⟨a.val + x0, a.property⟩ ⟨b.val + x0, b.property⟩
    rw [h1]
    change edist (a.val + x0) (b.val + x0) = edist a.val b.val
    exact edist_add_right a.val b.val x0
  have hψ0_inner : ∀ a b : S', inner ℝ (ψ0 a) (ψ0 b) = inner ℝ a.val b.val := by
    intro a b
    have hnorm : ∀ c : S', ‖ψ0 c‖ = ‖c.val‖ := fun c => by
      have := hψ0_iso.dist_eq c ⟨0, h0S'⟩
      rw [Subtype.dist_eq] at this
      simpa [dist_eq_norm, hψ0_zero] using this
    have hdiff : ‖ψ0 a - ψ0 b‖ = ‖a.val - b.val‖ := by
      have := hψ0_iso.dist_eq a b
      rw [Subtype.dist_eq] at this
      simpa [dist_eq_norm] using this
    have hp1 := norm_sub_sq_real (ψ0 a) (ψ0 b)
    have hp2 := norm_sub_sq_real a.val b.val
    rw [hnorm a, hnorm b, hdiff] at hp1
    linarith
  let W : Submodule ℝ Ambient := Submodule.span ℝ S'
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent ℝ S'
  let b_vec : B → Ambient := fun x => x.val
  have hB_li' : LinearIndependent ℝ b_vec := hB_li
  have : Finite B := LinearIndependent.finite hB_li'
  let _ : Fintype B := Fintype.ofFinite B
  have hB_S' : ∀ x : B, x.val ∈ S' := fun x => hB_sub x.property
  let bW : Module.Basis B ℝ W :=
    Module.Basis.mk (v := fun x : B => ⟨x.val, Submodule.subset_span (hB_S' x)⟩)
      (by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        exact Fintype.linearIndependent_iff.mp hB_li' f (by
          have h := congrArg Subtype.val hf
          simpa [b_vec, Submodule.coe_sum, Submodule.coe_smul_of_tower] using h))
      (by
        intro ⟨w, hw⟩ _
        have hmem : w ∈ Submodule.span ℝ B := by
          have : Submodule.span ℝ S' ≤ Submodule.span ℝ B := hB_span.ge
          exact this hw
        refine Submodule.span_induction (p := fun z hz =>
          (⟨z, Submodule.span_mono hB_sub hz⟩ : W) ∈ _) ?_ ?_ ?_ ?_ hmem
        · intro z hz
          exact Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩
        · exact Submodule.zero_mem _
        · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; exact Submodule.smul_mem _ c hx)
  let L : W →ₗ[ℝ] Ambient := bW.constr ℝ fun x => ψ0 ⟨x.val, hB_S' x⟩
  have hL_inner : ∀ u v : W, inner ℝ (L u) (L v) = inner ℝ u.val v.val := by
    intro u v
    have hbu : ∀ x : B, L (bW x) = ψ0 ⟨x.val, hB_S' x⟩ := fun x => by simp [L]
    have hbv : ∀ x : B, (bW x).val = x.val := fun x => by simp [bW]
    rw [(bW.sum_repr u).symm, (bW.sum_repr v).symm]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, hbu, hbv]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hψ0_inner ⟨y.val, hB_S' y⟩ ⟨x.val, hB_S' x⟩]
  let Li : W →ₗᵢ[ℝ] Ambient := {
    toLinearMap := L
    norm_map' := fun u => by
      have h := hL_inner u u
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      change ‖L u‖ = ‖u.val‖
      nlinarith [norm_nonneg (L u), norm_nonneg u.val]
  }
  have hL_on_S' : ∀ x : S', Li ⟨x.val, Submodule.subset_span x.property⟩ = ψ0 x := by
    intro x
    change L ⟨x.val, Submodule.subset_span x.property⟩ = ψ0 x
    have hcross : ∀ u : W, inner ℝ (L u) (ψ0 x) = inner ℝ u.val x.val := by
      intro u
      have hbu : ∀ y : B, L (bW y) = ψ0 ⟨y.val, hB_S' y⟩ := fun y => by simp [L]
      have hbv : ∀ y : B, (bW y).val = y.val := fun y => by simp [bW]
      rw [(bW.sum_repr u).symm]
      simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, hbu, hbv]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hψ0_inner ⟨y.val, hB_S' y⟩ x]
    have hd : ‖L ⟨x.val, Submodule.subset_span x.property⟩ - ψ0 x‖ ^ 2 = 0 := by
      have h1 := norm_sub_sq_real (L ⟨x.val, Submodule.subset_span x.property⟩) (ψ0 x)
      have hnl : ‖L ⟨x.val, Submodule.subset_span x.property⟩‖ = ‖x.val‖ := Li.norm_map _
      have hnp : ‖ψ0 x‖ = ‖x.val‖ := by
        have := hψ0_iso.dist_eq x ⟨0, h0S'⟩
        rw [Subtype.dist_eq] at this
        simpa [dist_eq_norm, hψ0_zero] using this
      have hcr : inner ℝ (L ⟨x.val, Submodule.subset_span x.property⟩) (ψ0 x) = ‖x.val‖ ^ 2 := by
        rw [hcross, real_inner_self_eq_norm_sq]
      rw [hnl, hnp, hcr] at h1
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))
  let Lext : Ambient →ₗᵢ[ℝ] Ambient := Li.extend
  let U : Ambient ≃ₗᵢ[ℝ] Ambient :=
    LinearIsometryEquiv.ofSurjective Lext (LinearMap.injective_iff_surjective.mp Lext.injective)
  let e : Ambient ≃ᵢ Ambient :=
    (IsometryEquiv.addRight (-x0)).trans (U.toIsometryEquiv.trans (IsometryEquiv.addRight (φ ⟨x0, hx0⟩)))
  refine ⟨e, fun ⟨x, hx⟩ => ?_⟩
  have hx' : x + -x0 ∈ S' := by simpa [S', add_assoc] using hx
  simp only [e, IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply,
    LinearIsometryEquiv.coe_toIsometryEquiv]
  change Lext (x + -x0) + φ ⟨x0, hx0⟩ = φ ⟨x, hx⟩
  rw [show Lext (x + -x0) = Li ⟨x + -x0, Submodule.subset_span hx'⟩ from
      Li.extend_apply ⟨x + -x0, Submodule.subset_span hx'⟩,
      hL_on_S' ⟨x + -x0, hx'⟩]
  simp [ψ0, add_assoc]
