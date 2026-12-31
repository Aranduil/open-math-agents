import OMAStatements.S_mo_395855

/-!
# Biconjugate of a quasiconvex lower semi-continuous function

Proof of `OMA.S_mo_395855.main`:
For any finite-dimensional real inner product space `E` and any quasiconvex lower
semicontinuous `f : E → ENNReal` with bounded effective domain `C = {x | f x ≠ ⊤}` and
`f 0 = ⊤`, we prove by strong induction on `Module.finrank ℝ E` that for every `M : ℝ`,
there exists `w : E →L[ℝ] ℝ` such that `((w x + M : ℝ) : EReal) ≤ (f x : EReal)` for all
`x : E`. Taking the pointwise supremum over all such continuous affine minorants (`f**`)
yields a convex lower semicontinuous `g : E → EReal` with `g ≤ f` and `g 0 = ⊤`.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/672e9cc929fd6c97514a47d656da5d65783c64cb/proofs/mo-395855.lean
-- Source: Namch96, https://mathoverflow.net/questions/395855
namespace OMA.P_mo_395855

private lemma effDom_convex {E : Type} [AddCommGroup E] [Module ℝ E]
    {f : E → ENNReal} (hf : OMA.S_mo_395855.Quasiconvex f) :
    Convex ℝ {x : E | f x ≠ ⊤} := by
  intro x hx y hy a b ha hb hab
  have hlt_x : f x < ⊤ := lt_top_iff_ne_top.2 hx
  have hlt_y : f y < ⊤ := lt_top_iff_ne_top.2 hy
  let r : ENNReal := max (f x) (f y)
  have hr_top : r < ⊤ := max_lt hlt_x hlt_y
  have hmem : a • x + b • y ∈ {z : E | f z ≤ r} :=
    hf r (le_max_left (f x) (f y)) (le_max_right (f x) (f y)) ha hb hab
  exact ne_of_lt (lt_of_le_of_lt hmem hr_top)

private lemma isCompact_sublevel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ENNReal} (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x : E | f x ≠ ⊤}) (T : ℝ) :
    IsCompact {x : E | f x ≤ ENNReal.ofReal T} := by
  have hclosed : IsClosed {x : E | f x ≤ ENNReal.ofReal T} :=
    hlsc.isClosed_preimage (ENNReal.ofReal T)
  have hsub : {x : E | f x ≤ ENNReal.ofReal T} ⊆ {x : E | f x ≠ ⊤} :=
    fun _ hx => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  exact Metric.isCompact_of_isClosed_isBounded hclosed (hbdd.subset hsub)

private lemma isOpen_affine_lt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ENNReal} (hlsc : LowerSemicontinuous f) (w : E →L[ℝ] ℝ) (M : ℝ) :
    IsOpen {x : E | ((w x + M : ℝ) : EReal) < (f x : EReal)} := by
  have hf : LowerSemicontinuous (fun x => (f x : EReal)) :=
    continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlsc fun _ _ h =>
      EReal.coe_ennreal_le_coe_ennreal_iff.2 h
  have hw : Continuous (fun x => ((w x + M : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (w.continuous.add continuous_const)
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ((w x + M : ℝ) : EReal) < (f x : EReal) at hx
  obtain ⟨q, hq, hqf⟩ := EReal.exists_between_coe_real hx
  have hU : IsOpen {y : E | ((w y + M : ℝ) : EReal) < (q : EReal)} :=
    isOpen_lt hw continuous_const
  have hV := hf.isOpen_preimage (q : EReal)
  refine Filter.mem_of_superset ((hU.inter hV).mem_nhds ⟨hq, hqf⟩) fun y hy => ?_
  change ((w y + M : ℝ) : EReal) < (f y : EReal)
  have h₁ : ((w y + M : ℝ) : EReal) < (q : EReal) := hy.1
  have h₂ : (q : EReal) < (f y : EReal) := hy.2
  exact lt_trans h₁ h₂

private lemma nonempty_interior_of_span_top_zero_mem_closure
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C)
    (hspan : Submodule.span ℝ C = ⊤) (h0cl : (0 : E) ∈ closure C) :
    (interior C).Nonempty := by
  rw [hC.interior_nonempty_iff_affineSpan_eq_top]
  -- The closed affine span contains zero, so every x in C is a direction x − 0.
  have hclosed : IsClosed (affineSpan ℝ C : Set E) :=
    AffineSubspace.closed_of_finiteDimensional _
  have hz : (0 : E) ∈ affineSpan ℝ C :=
    closure_minimal (subset_affineSpan ℝ C) hclosed h0cl
  have hne : (affineSpan ℝ C : Set E).Nonempty := ⟨0, hz⟩
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty hne).1
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  intro x hx
  change x ∈ (affineSpan ℝ C).direction
  simpa only [vsub_eq_sub, sub_zero] using
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hx) hz

private lemma exists_dual_functional_step
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ih : ∀ (E' : Type) [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'],
      Module.finrank ℝ E' < Module.finrank ℝ E →
      ∀ (f' : E' → ENNReal),
        OMA.S_mo_395855.Quasiconvex f' → LowerSemicontinuous f' →
        Bornology.IsBounded {x : E' | f' x ≠ ⊤} → f' 0 = ⊤ →
        ∀ M : ℝ, ∃ w : E' →L[ℝ] ℝ, ∀ x : E', ((w x + M : ℝ) : EReal) ≤ (f' x : EReal))
    {f : E → ENNReal} (hq : OMA.S_mo_395855.Quasiconvex f)
    (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x : E | f x ≠ ⊤})
    (hf0 : f 0 = ⊤) (M : ℝ) :
    ∃ w : E →L[ℝ] ℝ, ∀ x : E, ((w x + M : ℝ) : EReal) ≤ (f x : EReal) := by
  let C : Set E := {x : E | f x ≠ ⊤}
  have hCconv : Convex ℝ C := effDom_convex hq
  have h0C : (0 : E) ∉ C := by simp [C, hf0]
  -- Both the supporting hyperplane and the span of a lower-dimensional domain
  -- use the same restriction followed by extension by orthogonal projection.
  have extendFrom (S : Submodule ℝ E) (hS : S ≠ ⊤) (T : ℝ) :
      ∃ w : E →L[ℝ] ℝ, ∀ x ∈ S, ((w x + T : ℝ) : EReal) ≤ (f x : EReal) := by
    let fS : S → ENNReal := fun y => f y.1
    have hqS : OMA.S_mo_395855.Quasiconvex fS :=
      fun r => (hq r).linear_preimage S.subtype
    have hbddS : Bornology.IsBounded {y : S | fS y ≠ ⊤} := by
      obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hbdd
      exact Metric.isBounded_iff.2 ⟨R, fun x hx y hy => hR hx hy⟩
    obtain ⟨w, hw⟩ := ih S (Submodule.finrank_lt hS) fS hqS
      (hlsc.comp continuous_subtype_val) hbddS hf0 T
    have hcompS : CompleteSpace S := (Submodule.closed_of_finiteDimensional S).completeSpace_coe
    refine ⟨w.comp S.orthogonalProjectionOnto, fun x hx => ?_⟩
    have heq : (w.comp S.orthogonalProjectionOnto) x = w ⟨x, hx⟩ := by
      change w (S.orthogonalProjectionOnto ((⟨x, hx⟩ : S) : E)) = w ⟨x, hx⟩
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]
    rw [heq]
    exact hw ⟨x, hx⟩
  by_cases hCne : C.Nonempty
  · by_cases hspan : Submodule.span ℝ C = ⊤
    · by_cases h0cl : (0 : E) ∈ closure C
      · have hCint : (interior C).Nonempty :=
          nonempty_interior_of_span_top_zero_mem_closure hCconv hspan h0cl
        have h0int : (0 : E) ∉ interior C := fun h => h0C (interior_subset h)
        obtain ⟨v₀, hv₀_ne, hv₀_le⟩ :=
          geometric_hahn_banach_of_nonempty_interior_point hCconv h0int hCint
        let v : E →L[ℝ] ℝ := -v₀
        have hv_ne : v ≠ 0 := neg_ne_zero.2 hv₀_ne
        have hv_nonneg : ∀ x ∈ C, 0 ≤ v x := fun x hx => by
          have h := hv₀_le x hx
          simp only [map_zero] at h
          change 0 ≤ -v₀ x
          linarith
        let K : Submodule ℝ E := LinearMap.ker (v : E →ₗ[ℝ] ℝ)
        have hK_ne_top : K ≠ ⊤ := by
          intro htop
          apply hv_ne
          ext x
          have hx : x ∈ K := htop.symm ▸ Submodule.mem_top
          exact LinearMap.mem_ker.1 hx
        obtain ⟨w₀, hw₀⟩ := extendFrom K hK_ne_top (M + 1)
        have hcomp_cl : IsCompact (closure C) :=
          Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
        obtain ⟨x_max, _, hx_max⟩ := hcomp_cl.exists_isMaxOn hCne.closure w₀.continuous.continuousOn
        let B : ℝ := max (w₀ x_max) 0
        have hw₀_le_B : ∀ x ∈ C, w₀ x ≤ B := fun x hx =>
          le_trans (hx_max (subset_closure hx)) (le_max_left _ _)
        let T : ℝ := max (B + M) 1
        have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hBM_le_T : B + M ≤ T := le_max_left _ _
        let S_T : Set E := {x : E | f x ≤ ENNReal.ofReal T}
        have hcomp_ST : IsCompact S_T := isCompact_sublevel hlsc hbdd T
        let U : Set E := {x : E | ((w₀ x + M : ℝ) : EReal) < (f x : EReal)}
        have hopen_U : IsOpen U := isOpen_affine_lt hlsc w₀ M
        let K_bad : Set E := S_T \ U
        have hcomp_bad : IsCompact K_bad := hcomp_ST.diff hopen_U
        have hbad_pos : ∀ x ∈ K_bad, 0 < v x := by
          intro x hx
          have hx_ST : f x ≤ ENNReal.ofReal T := hx.1
          have hx_C : x ∈ C := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx_ST
          have hv_ge : 0 ≤ v x := hv_nonneg x hx_C
          rcases lt_or_eq_of_le hv_ge with hpos | heq0
          · exact hpos
          · exfalso
            have hxK : x ∈ K := LinearMap.mem_ker.2 heq0.symm
            apply hx.2
            exact lt_of_lt_of_le
              (EReal.coe_lt_coe_iff.2 (by linarith : w₀ x + M < w₀ x + (M + 1)))
              (hw₀ x hxK)
        obtain ⟨L, hL_nonneg, hL_bound⟩ : ∃ L : ℝ, 0 ≤ L ∧
            ∀ x ∈ K_bad, w₀ x - L * v x + M ≤ 0 := by
          by_cases hbad_ne : K_bad.Nonempty
          · obtain ⟨x₁, hx₁_mem, hx₁_min⟩ :=
              hcomp_bad.exists_isMinOn hbad_ne v.continuous.continuousOn
            have hm_pos : 0 < v x₁ := hbad_pos x₁ hx₁_mem
            refine ⟨max 0 (T / v x₁), le_max_left _ _, fun x hx => ?_⟩
            have hv_ge : v x₁ ≤ v x := hx₁_min hx
            have hx_C : x ∈ C := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx.1
            have hwB : w₀ x ≤ B := hw₀_le_B x hx_C
            have hL_ge : T / v x₁ ≤ max 0 (T / v x₁) := le_max_right _ _
            have hmul : T ≤ max 0 (T / v x₁) * v x := by
              have h1 : T = (T / v x₁) * v x₁ := by field_simp [hm_pos.ne']
              calc
                T = (T / v x₁) * v x₁ := h1
                _ ≤ max 0 (T / v x₁) * v x₁ :=
                  mul_le_mul_of_nonneg_right hL_ge hm_pos.le
                _ ≤ max 0 (T / v x₁) * v x :=
                  mul_le_mul_of_nonneg_left hv_ge (le_max_left _ _)
            linarith
          · exact ⟨0, le_rfl, fun x hx => False.elim (hbad_ne ⟨x, hx⟩)⟩
        refine ⟨w₀ - L • v, fun x => ?_⟩
        by_cases hxC : x ∈ C
        · change ((w₀ x - L * v x + M : ℝ) : EReal) ≤ (f x : EReal)
          have hv_ge : 0 ≤ v x := hv_nonneg x hxC
          have hLv_ge : 0 ≤ L * v x := mul_nonneg hL_nonneg hv_ge
          by_cases hxST : x ∈ S_T
          · by_cases hxU : x ∈ U
            · have h1 : w₀ x - L * v x + M ≤ w₀ x + M := by linarith
              exact le_trans (EReal.coe_le_coe_iff.2 h1) hxU.le
            · have hxbad : x ∈ K_bad := ⟨hxST, hxU⟩
              have hle0 : w₀ x - L * v x + M ≤ 0 := hL_bound x hxbad
              have h0f : (0 : EReal) ≤ (f x : EReal) := by
                rw [← EReal.coe_ennreal_zero]
                exact EReal.coe_ennreal_le_coe_ennreal_iff.2 zero_le
              exact le_trans (EReal.coe_le_coe_iff.2 hle0) h0f
          · have hT_lt : ENNReal.ofReal T < f x := lt_of_not_ge hxST
            have h1 : w₀ x - L * v x + M ≤ T := by
              have hwB : w₀ x ≤ B := hw₀_le_B x hxC
              linarith
            have hTf : (T : EReal) ≤ (f x : EReal) := by
              rw [← max_eq_left hT_pos.le, ← EReal.coe_ennreal_ofReal]
              exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hT_lt.le
            exact le_trans (EReal.coe_le_coe_iff.2 h1) hTf
        · have hfx_top : f x = ⊤ := not_not.1 hxC
          rw [hfx_top, EReal.coe_ennreal_top]
          exact le_top
      · obtain ⟨v, u, hv0, hvu⟩ :=
          geometric_hahn_banach_point_closed hCconv.closure isClosed_closure h0cl
        simp only [map_zero] at hv0
        have hu_pos : 0 < u := hv0
        let c : ℝ := max M 0 / u
        refine ⟨(-c) • v, fun x => ?_⟩
        by_cases hxC : x ∈ C
        · have hvx : u < v x := hvu x (subset_closure hxC)
          have hc_nonneg : 0 ≤ c := div_nonneg (le_max_right _ _) hu_pos.le
          have hcv : M ≤ c * v x := by
            have hM_le : M ≤ c * u := by
              have hcu : c * u = max M 0 := by
                simp only [c]
                field_simp [hu_pos.ne']
              rw [hcu]
              exact le_max_left _ _
            have hcu_le : c * u ≤ c * v x := mul_le_mul_of_nonneg_left hvx.le hc_nonneg
            linarith
          have hle0 : (-c) * v x + M ≤ 0 := by linarith
          have h0f : (0 : EReal) ≤ (f x : EReal) := by
            rw [← EReal.coe_ennreal_zero]
            exact EReal.coe_ennreal_le_coe_ennreal_iff.2 zero_le
          change ((-c * v x + M : ℝ) : EReal) ≤ (f x : EReal)
          exact le_trans (EReal.coe_le_coe_iff.2 hle0) h0f
        · have hfx_top : f x = ⊤ := not_not.1 hxC
          rw [hfx_top, EReal.coe_ennreal_top]
          exact le_top
    · let S : Submodule ℝ E := Submodule.span ℝ C
      obtain ⟨w, hw⟩ := extendFrom S hspan M
      refine ⟨w, fun x => ?_⟩
      by_cases hxC : x ∈ C
      · exact hw x (Submodule.subset_span hxC)
      · have hfx_top : f x = ⊤ := not_not.1 hxC
        rw [hfx_top, EReal.coe_ennreal_top]
        exact le_top
  · refine ⟨0, fun x => ?_⟩
    have hx_not_C : x ∉ C := fun hx => hCne ⟨x, hx⟩
    have hfx_top : f x = ⊤ := not_not.1 hx_not_C
    rw [hfx_top, EReal.coe_ennreal_top]
    exact le_top

private lemma exists_dual_functional :
    ∀ (d : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E ≤ d →
      ∀ (f : E → ENNReal),
        OMA.S_mo_395855.Quasiconvex f → LowerSemicontinuous f →
        Bornology.IsBounded {x : E | f x ≠ ⊤} → f 0 = ⊤ →
        ∀ M : ℝ, ∃ w : E →L[ℝ] ℝ, ∀ x : E, ((w x + M : ℝ) : EReal) ≤ (f x : EReal) := by
  intro d
  induction d with
  | zero =>
    intro E _ _ _ hd f hq hlsc hbdd hf0 M
    have hdim0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_le_zero hd
    have : Subsingleton E := Module.finrank_zero_iff.1 hdim0
    refine ⟨0, fun x => ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, hf0, EReal.coe_ennreal_top]
    exact le_top
  | succ d ih =>
    intro E _ _ _ hd f hq hlsc hbdd hf0 M
    refine exists_dual_functional_step (fun E' _ _ _ hdim => ih E' (by omega))
      hq hlsc hbdd hf0 M

end OMA.P_mo_395855

theorem OMA.solution : type_of% @OMA.S_mo_395855.main := by
  intro d f hq hlsc _ hbdd hf0
  let E := EuclideanSpace ℝ (Fin d)
  let Minorant := {p : (E →L[ℝ] ℝ) × ℝ // ∀ z : E, ((p.1 z + p.2 : ℝ) : EReal) ≤ (f z : EReal)}
  let g : E → EReal := fun x => ⨆ p : Minorant, ((p.1.1 x + p.1.2 : ℝ) : EReal)
  let hp0 : Minorant := ⟨(0, 0), fun z => by
    simp only [zero_apply, add_zero, EReal.coe_zero]
    rw [← EReal.coe_ennreal_zero]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 zero_le⟩
  have hg_nonneg : ∀ x : E, 0 ≤ g x := fun x => by
    refine le_trans ?_ (le_iSup (fun p : Minorant => ((p.1.1 x + p.1.2 : ℝ) : EReal)) hp0)
    simp [hp0]
  have hg_ne_bot : ∀ x : E, g x ≠ ⊥ := fun x hbot => by
    have h0 := hg_nonneg x
    rw [hbot] at h0
    exact not_lt_of_ge h0 EReal.bot_lt_zero
  have hg_conv : OMA.S_mo_395855.ERealConvex g := by
    refine ⟨hg_ne_bot, fun x y a b ha hb hab => ?_⟩
    refine iSup_le fun p => ?_
    have haff : ((p.1.1 (a • x + b • y) + p.1.2 : ℝ) : EReal) =
        (a : EReal) * ((p.1.1 x + p.1.2 : ℝ) : EReal) +
          (b : EReal) * ((p.1.1 y + p.1.2 : ℝ) : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hlin : p.1.1 (a • x + b • y) = a * p.1.1 x + b * p.1.1 y := by
        simp [map_add, map_smul, smul_eq_mul]
      rw [hlin]
      linear_combination -p.1.2 * hab
    rw [haff]
    have hx_le : ((p.1.1 x + p.1.2 : ℝ) : EReal) ≤ g x := le_iSup (fun q : Minorant =>
      ((q.1.1 x + q.1.2 : ℝ) : EReal)) p
    have hy_le : ((p.1.1 y + p.1.2 : ℝ) : EReal) ≤ g y := le_iSup (fun q : Minorant =>
      ((q.1.1 y + q.1.2 : ℝ) : EReal)) p
    have ha_ge : (0 : EReal) ≤ (a : EReal) := EReal.coe_nonneg.2 ha
    have hb_ge : (0 : EReal) ≤ (b : EReal) := EReal.coe_nonneg.2 hb
    exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha_ge)
      (mul_le_mul_of_nonneg_left hy_le hb_ge)
  have hg_lsc : LowerSemicontinuous g := by
    refine lowerSemicontinuous_iSup fun p => ?_
    exact (continuous_coe_real_ereal.comp (p.1.1.continuous.add continuous_const)).lowerSemicontinuous
  have hg_le : ∀ x : E, g x ≤ (f x : EReal) := fun x => iSup_le fun p => p.2 x
  have hg_zero : g 0 = ⊤ := by
    rw [eq_top_iff]
    by_contra hlt
    have hnot : g 0 < ⊤ := lt_of_not_ge hlt
    obtain ⟨M, hM, _⟩ := EReal.exists_between_coe_real hnot
    obtain ⟨w, hw⟩ := OMA.P_mo_395855.exists_dual_functional (Module.finrank ℝ E) E le_rfl
      f hq hlsc hbdd hf0 M
    let p : Minorant := ⟨(w, M), hw⟩
    have hle : (M : EReal) ≤ g 0 := by
      have hp_eq : (M : EReal) = ((p.1.1 0 + p.1.2 : ℝ) : EReal) := by simp [p]
      rw [hp_eq]
      exact le_iSup (fun q : Minorant => ((q.1.1 0 + q.1.2 : ℝ) : EReal)) p
    exact not_lt_of_ge hle hM
  exact ⟨g, hg_conv, hg_lsc, hg_le, hg_zero⟩
