import OMAStatements.S_mo_218808_c2
import Mathlib
namespace OMA.P_mo_218808_c2
open Finset Bundle Matrix Function OMA.S_mo_218808_c2

abbrev Ve (n : ℕ) := Fin (n + 1) → ℝ

/-- the projection onto the constants -/
noncomputable def Q (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := of fun _ _ => (n + 1 : ℝ)⁻¹

variable {n : ℕ} {W : Matrix (Fin n) (Fin (n + 1)) ℝ}

/-- the vertices, rescaled, as the columns of a matrix -/
theorem data (hn : 1 ≤ n) {v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (h : IsRegularSimplex v) :
    ∃ W : Matrix (Fin n) (Fin (n + 1)) ℝ, Wᵀ * W = 1 - Q n ∧ W * Wᵀ = 1 ∧ W * Q n = 0 ∧
      ∀ (σ : Equiv.Perm (Fin (n + 1))) (M : Matrix (Fin n) (Fin n) ℝ),
        (∀ i, toEuclideanLin M (v i) = v (σ i)) ↔ M * W = W.submatrix id σ := by
  obtain ⟨h1, ⟨l, hl⟩, h3, h4⟩ := h
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hI : ∀ i j, inner ℝ (v i) (v j) = (1 - l ^ 2 / 2 : ℝ) +
      l ^ 2 / 2 * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rw [real_inner_self_eq_norm_sq, h3, one_apply_eq]; ring
    · have := norm_sub_sq_real (v i) (v j)
      rw [← dist_eq_norm, hl i j hij, h3, h3] at this
      rw [one_apply_ne hij]; linarith
  have hl2 : l ^ 2 / 2 = (n + 1) / n := by
    have h : ∑ j, inner ℝ (v 0) (v j) = (0 : ℝ) := by rw [← inner_sum, h4, inner_zero_right]
    simp [hI, sum_add_distrib, one_apply] at h
    field_simp at h ⊢
    linarith
  let V : Matrix (Fin n) (Fin (n + 1)) ℝ := of fun a i => v i a
  have hVQ : V * Q n = 0 := by
    ext a j
    simpa [mul_apply, V, Q, ← sum_mul] using congrArg (fun x => x a * (n + 1 : ℝ)⁻¹) h4
  have hG : Vᵀ * V = ((n + 1) / n : ℝ) • (1 - Q n) := by
    ext i j
    rw [show (Vᵀ * V) i j = inner ℝ (v i) (v j) by simp [mul_apply, V, PiLp.inner_apply, mul_comm],
      hI, hl2]
    simp [Q]
    field_simp
    ring
  obtain ⟨B, hB⟩ := (mulVec_surjective_iff_exists_right_inverse (A := V)).1 fun x => by
    have hx : WithLp.toLp 2 x ∈ Submodule.span ℝ (Set.range v) := affineSpan_subset_span
      (by rw [h1.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)]; trivial :
        WithLp.toLp 2 x ∈ affineSpan ℝ (Set.range v))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
    exact ⟨c, funext fun a => by simpa [mulVec, dotProduct, V, mul_comm] using congrArg (· a) hc⟩
  have hVV : V * Vᵀ = ((n + 1) / n : ℝ) • 1 := by
    simpa [Matrix.mul_assoc, Matrix.mul_sub, hB, hVQ] using congrArg (fun M => V * M * B) hG
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, s ≠ 0 ∧ s * s = n / (n + 1) :=
    ⟨Real.sqrt (n / (n + 1)), by positivity, Real.mul_self_sqrt (by positivity)⟩
  have hc : (n / (n + 1) * ((n + 1) / n) : ℝ) = 1 := by field_simp
  refine ⟨s • V, ?_, ?_, ?_, fun σ M => ?_⟩
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, hG, smul_smul, hc, one_smul]
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, hVV, smul_smul, hc, one_smul]
  · rw [Matrix.smul_mul, hVQ, smul_zero]
  · rw [Matrix.mul_smul]
    change _ ↔ _ = s • V.submatrix id σ
    rw [smul_right_inj hs0, ← Matrix.ext_iff, forall_comm]
    exact forall_congr' fun i => PiLp.ext_iff

/-- the action of `O(n)` on `ℝ^{n+1}` that extends the permutation of coordinates -/
noncomputable def Th (hW : W * Wᵀ = 1) : O n →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ where
  toFun g := 1 + Wᵀ * ((g : Matrix (Fin n) (Fin n) ℝ) - 1) * W
  map_one' := by simp
  map_mul' g h := by
    have e (X : Matrix (Fin n) (Fin (n + 1)) ℝ) : W * (Wᵀ * X) = X := by
      rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, e]
    abel

theorem can (hW : W * Wᵀ = 1) {X Y : Matrix (Fin n) (Fin n) ℝ} (h : X * W = Y * W) : X = Y := by
  simpa [Matrix.mul_assoc, hW] using congrArg (· * Wᵀ) h

theorem exists_rep (hG : Wᵀ * W = 1 - Q n) (hW : W * Wᵀ = 1) (hQ : W * Q n = 0) :
    ∃ ρ : Equiv.Perm (Fin (n + 1)) →* O n, ∀ σ,
      (ρ σ : Matrix (Fin n) (Fin n) ℝ) * W = W.submatrix id σ := by
  have hR (σ : Equiv.Perm (Fin (n + 1))) : W.submatrix id σ * Wᵀ * W = W.submatrix id σ := by
    have h : W.submatrix id σ * Q n = 0 :=
      (submatrix_mul_equiv W (Q n) id σ id).trans (by rw [hQ]; rfl)
    rw [Matrix.mul_assoc, hG, Matrix.mul_sub, Matrix.mul_one, h, sub_zero]
  refine ⟨⟨⟨fun σ => ⟨W.submatrix id σ * Wᵀ, ?_⟩, Subtype.ext hW⟩,
    fun σ τ => Subtype.ext (can hW ?_)⟩, hR⟩
  · rw [mem_orthogonalGroup_iff, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hR]
    exact (submatrix_mul_equiv W Wᵀ id σ id).trans (by rw [hW]; rfl)
  · change _ = W.submatrix id σ * Wᵀ * (W.submatrix id τ * Wᵀ) * W
    rw [hR, Matrix.mul_assoc, hR]
    exact (congrArg (·.submatrix id τ) (hR σ)).symm

theorem exists_homeo (hG : Wᵀ * W = 1 - Q n) (hW : W * Wᵀ = 1)
    {ρ : Equiv.Perm (Fin (n + 1)) →* O n}
    (E : ∀ σ, (ρ σ : Matrix (Fin n) (Fin n) ℝ) * W = W.submatrix id σ) :
    ∃ H : Total ρ ≃ₜ (O n ⧸ ρ.range) × Ve n, ∀ g x,
      H (Quot.mk _ (g, x)) = ((g : O n ⧸ ρ.range), Th hW g *ᵥ x) := by
  have hP (σ) (x : Ve n) : Th hW (ρ σ) *ᵥ (fun i => x (σ i)) = x := by
    have h : Th hW (ρ σ) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix id σ := by
      change 1 + Wᵀ * ((ρ σ : Matrix (Fin n) (Fin n) ℝ) - 1) * W = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, E,
        show Wᵀ * W.submatrix id σ = (Wᵀ * W).submatrix id σ from rfl, hG]
      ext i j
      simp [Q]
      rfl
    rw [h, submatrix_mulVec_equiv]
    simp [comp_def]
  have hinv (g : O n) (x : Ve n) : Th hW g⁻¹ *ᵥ (Th hW g *ᵥ x) = x := by
    rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
  have hc : Continuous fun p : O n × Ve n => Th hW p.1 *ᵥ p.2 := by
    change Continuous fun p : O n × Ve n =>
      (1 + Wᵀ * ((p.1 : Matrix (Fin n) (Fin n) ℝ) - 1) * W) *ᵥ p.2
    fun_prop
  let e : O n × Ve n ≃ₜ O n × Ve n :=
    { toFun := fun p => (p.1, Th hW p.1 *ᵥ p.2)
      invFun := fun p => (p.1, Th hW p.1⁻¹ *ᵥ p.2)
      left_inv := fun p => Prod.ext rfl (hinv _ _)
      right_inv := fun p => Prod.ext rfl (by simpa using hinv p.1⁻¹ p.2)
      continuous_toFun := continuous_fst.prodMk hc
      continuous_invFun := continuous_fst.prodMk (hc.comp (continuous_fst.inv.prodMk continuous_snd) :) }
  let f := Prod.map (QuotientGroup.mk : O n → O n ⧸ ρ.range) (id : Ve n → Ve n) ∘ e
  have hmk (g : O n) (σ) (x : Ve n) : f (g * ρ σ, fun i => x (σ i)) = f (g, x) := by
    refine Prod.ext (QuotientGroup.mk_mul_of_mem _ ⟨σ, rfl⟩) ?_
    change Th hW (g * ρ σ) *ᵥ (fun i => x (σ i)) = Th hW g *ᵥ x
    rw [map_mul, ← mulVec_mulVec, hP]
  have hf : ∀ p q : O n × Ve n, (∃ σ, q = (p.1 * ρ σ, fun i => p.2 (σ i))) → f p = f q := by
    rintro ⟨g, x⟩ q ⟨σ, rfl⟩
    exact (hmk g σ x).symm
  have hinj : Injective (Quot.lift f hf) := by
    rintro ⟨g, x⟩ ⟨h, y⟩ he
    change f (g, x) = f (h, y) at he
    obtain ⟨σ, hσ⟩ := QuotientGroup.eq.1 (congrArg Prod.fst he)
    obtain rfl : h = g * ρ σ := by simp [hσ]
    rw [← hmk g σ x] at he
    exact Quot.sound ⟨σ, e.injective (Prod.ext rfl (congrArg Prod.snd he.symm :))⟩
  refine ⟨(Equiv.ofBijective _ ⟨hinj, (Quot.surjective_lift hf).2
      ((QuotientGroup.mk_surjective.prodMap surjective_id).comp e.surjective)⟩).toHomeomorphOfContinuousOpen
    (continuous_quot_lift hf ((QuotientGroup.continuous_mk.prodMap continuous_id).comp e.continuous))
    (IsOpenMap.of_comp continuous_quot_mk Quot.mk_surjective
      ((QuotientGroup.isOpenMap_coe.prodMap IsOpenMap.id).comp e.isOpenMap)), fun _ _ => rfl⟩

theorem coh_unit (k : ℕ) (hk : 1 ≤ k) (x : Cohomology k Unit) : x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨fun _ => a ⟨fun _ => (), continuous_const⟩, funext fun s => ?_⟩
  have h := congrFun (LinearMap.mem_ker.1 ha) ⟨fun _ => (), continuous_const⟩
  have hs : ∀ t : C(stdSimplex ℝ (Fin (m + 1 + 1)), Unit), a t = a s :=
    fun _ => congrArg a (Subsingleton.elim _ _)
  change ∑ i : Fin (m + 1 + 2), a _ = 0 at h
  change ∑ i : Fin (m + 2), a _ = a s
  rw [Fin.sum_univ_castSucc] at h
  simp only [hs] at h ⊢
  exact CharTwo.add_eq_zero.1 h

end OMA.P_mo_218808_c2

open OMA.S_mo_218808_c2 OMA.P_mo_218808_c2 Bundle Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_218808_c2.main := by
  intro n hn v h
  obtain ⟨W, hG, hW, hQ, hM⟩ := data hn h
  obtain ⟨ρ₀, hρ₀⟩ := exists_rep hG hW hQ
  refine ⟨⟨ρ₀, fun σ => (hM σ _).2 (hρ₀ σ), fun ρ hρ => MonoidHom.ext fun σ =>
    Subtype.ext (can hW (((hM σ _).1 (hρ σ)).trans (hρ₀ σ).symm))⟩, fun ρ E => ?_⟩
  obtain ⟨H, hH⟩ := exists_homeo hG hW fun σ => (hM σ _).1 (E σ)
  refine ⟨fun σ τ hστ => Equiv.ext fun i => h.1.injective (by rw [← E σ i, ← E τ i, hστ]),
    ⟨⟨Ve n, Trivial _ (Ve n)⟩, H.trans (Trivial.homeomorphProd _ _).symm,
      fun g => ⟨(Th hW g).mulVecLin, fun x => congrArg (Trivial.homeomorphProd _ _).symm (hH g x)⟩⟩, fun η ⟨Φ, hΦ⟩ => ?_⟩
  let Ψ := Φ.symm.trans H
  have key (p : TotalSpace η.F η.E) : (Ψ p).1 = p.1 := by
    obtain ⟨z, rfl⟩ := Φ.surjective p
    obtain ⟨⟨g, x⟩, rfl⟩ := Quot.exists_rep z
    obtain ⟨L, hL⟩ := hΦ g
    change (H (Φ.symm (Φ _))).1 = (Φ _).1
    rw [Φ.symm_apply_apply, hH, hL]
  have hb : ∀ b, ∃ ψ : Ve n ≃ₗ[ℝ] η.E b, ∀ y, Ψ ⟨b, ψ y⟩ = (b, y) := fun b => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨L, hL⟩ := hΦ g
    let A := L ∘ₗ (Th hW g⁻¹).mulVecLin
    have hA (y) : Ψ ⟨g, A y⟩ = (↑g, y) := by
      change H (Φ.symm ⟨g, L (Th hW g⁻¹ *ᵥ y)⟩) = _
      rw [← hL, Φ.symm_apply_apply, hH, mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
    refine ⟨LinearEquiv.ofBijective A ⟨fun y z h => ?_, fun e => ⟨(Ψ ⟨g, e⟩).2, ?_⟩⟩, hA⟩
    · exact congrArg Prod.snd ((hA y).symm.trans ((congrArg (fun e => Ψ ⟨g, e⟩) h).trans (hA z)))
    · exact TotalSpace.mk_injective _ (Ψ.injective ((hA _).trans (Prod.ext (key ⟨g, e⟩).symm rfl)))
  choose ψ hψ using hb
  have h2 (p : TotalSpace η.F η.E) : Ψ p = (p.1, (ψ p.1).symm p.2) := by
    simpa using hψ p.1 ((ψ p.1).symm p.2)
  refine ⟨?_, fun S => ⟨S.w_zero η, fun k hk => ?_⟩⟩
  · let A : Ve n ≃L[ℝ] η.F := ((ψ (1 : O n)).trans ((trivializationAt η.F η.E _).continuousLinearEquivAt
      ℝ _ (mem_baseSet_trivializationAt η.F η.E _)).toLinearEquiv).toContinuousLinearEquiv
    refine ⟨
      { toOpenPartialHomeomorph :=
          (Ψ.trans ((Homeomorph.refl _).prodCongr A.toHomeomorph)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := rfl
        target_eq := Set.univ_prod_univ.symm
        proj_toFun := fun p _ => key p }, ⟨fun b _ => ?_⟩, rfl⟩
    change IsLinearMap ℝ fun e => A (Ψ ⟨b, e⟩).2
    simp only [h2]
    exact (A.toLinearEquiv.toLinearMap ∘ₗ (ψ b).symm.toLinearMap).isLinear
  · have hc := (Trivial.homeomorphProd Unit (Ve n)).symm.continuous.comp
      ((Continuous.prodMk_right ()).comp (continuous_snd.comp Ψ.continuous))
    simp only [Function.comp_def, h2] at hc
    rw [S.natural η ⟨Ve n, Trivial Unit (Ve n)⟩ ⟨fun _ => (), continuous_const⟩
      (fun b => (ψ b).symm) hc k, coh_unit k hk (S.w _ k), map_zero]
