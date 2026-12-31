import OMAStatements.S_arxiv_2501_03025_c2
import Mathlib

namespace OMA.CN
open OMA.S_arxiv_2501_03025_c2
open scoped RealInnerProductSpace


section base
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : ProperCone ℝ E}

lemma smul_C {x : E} (hx : x ∈ C) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ C := by
  exact C.smul_mem hx ht

lemma smul_dual {x : E} (hx : x ∈ dual C) {t : ℝ} (ht : 0 ≤ t) : t • x ∈ dual C := fun y hy => by
  rw [inner_smul_right]
  exact mul_nonneg ht (hx y hy)

lemma dual_closed : IsClosed (dual C) := by
  have : dual C = ⋂ x ∈ C, {y | 0 ≤ ⟪x, y⟫} := by ext; simp [dual]
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le continuous_const (by fun_prop)

lemma pair_int {x : E} (hx : x ∈ interior (C : Set E)) : ∃ δ > 0, ∀ y ∈ dual C, δ * ‖y‖ ≤ ⟪x, y⟫ := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine ⟨ε / 2, by positivity, fun y hy => ?_⟩
  by_cases h0 : y = 0
  · simp [h0]
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr h0
  have h1 : x - (ε / 2 * ‖y‖⁻¹) • y ∈ C := interior_subset (hb (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
    linarith))
  have h2 := hy _ h1
  rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at h2
  simp only [conj_trivial] at h2
  have h3 : ε / 2 * ‖y‖⁻¹ * ‖y‖ ^ 2 = ε / 2 * ‖y‖ := by field_simp
  linarith

variable [FiniteDimensional ℝ E]

lemma mem_iff (x : E) : x ∈ C ↔ ∀ y ∈ dual C, 0 ≤ ⟪x, y⟫ := by
  constructor
  · intro h y hy; exact hy x h
  · intro h
    haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
    rw [← ProperCone.innerDual_innerDual C, ProperCone.mem_innerDual]
    intro y hy
    rw [real_inner_comm]
    exact h y fun z hz => hy hz

lemma int_of_pair {x : E} {δ : ℝ} (hδ : 0 < δ) (h : ∀ y ∈ dual C, δ * ‖y‖ ≤ ⟪x, y⟫) : x ∈ interior (C : Set E) := by
  rw [mem_interior]
  refine ⟨Metric.ball x δ, fun z hz => ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
  refine (mem_iff z).mpr fun y hy => ?_
  have h1 := h y hy
  have h2 : ⟪x - z, y⟫ ≤ ‖x - z‖ * ‖y‖ := real_inner_le_norm _ _
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
  rw [inner_sub_left] at h2
  nlinarith [norm_nonneg y]

/-- For a pointed cone there is a vector of the dual cone that is large on the whole cone. -/
lemma dual_int (hC : ∀ x ∈ C, -x ∈ C → x = 0) : ∃ e ∈ dual C, ∃ δ > 0, ∀ x ∈ C, δ * ‖x‖ ≤ ⟪x, e⟫ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact ((C : Set E) ∩ Metric.sphere 0 1) := (isCompact_sphere 0 1).inter_left C.isClosed
  have h1 : ∀ x ∈ (C : Set E) ∩ Metric.sphere 0 1, ∃ y ∈ dual C, 0 < ⟪x, y⟫ := by
    rintro x ⟨hx, hs⟩
    by_contra! h
    have : -x ∈ C := (mem_iff _).mpr fun y hy => by
      rw [inner_neg_left]; linarith [h y hy]
    have := hC x hx this
    simp [this] at hs
  choose! y hy hy' using h1
  obtain ⟨t, ht, hc⟩ := hK.elim_nhds_subcover (fun x => {z | 0 < ⟪z, y x⟫}) fun x hx =>
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds (hy' x hx)
  have he : ∑ x ∈ t, y x ∈ dual C := fun z hz => by
    rw [inner_sum]
    exact Finset.sum_nonneg fun x hx => hy x (ht x hx) z hz
  have hpos : ∀ z ∈ (C : Set E) ∩ Metric.sphere 0 1, 0 < ⟪z, ∑ x ∈ t, y x⟫ := by
    intro z hz
    rw [inner_sum]
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hc hz)
    exact Finset.sum_pos' (fun x hx => hy x (ht x hx) z hz.1) ⟨x, hx, hzx⟩
  refine ⟨_, he, ?_⟩
  by_cases hne : ((C : Set E) ∩ Metric.sphere 0 1).Nonempty
  · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne (f := fun z => ⟪z, ∑ x ∈ t, y x⟫) (by fun_prop)
    refine ⟨_, hpos z hz, fun x hx => ?_⟩
    by_cases h0 : x = 0
    · simp [h0]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
    have := hmin (a := ‖x‖⁻¹ • x) ⟨smul_C hx (by positivity), by simp [norm_smul, hn.ne']⟩
    simp only [Set.mem_ofPred_eq, inner_smul_left, conj_trivial] at this
    calc _ ≤ ‖x‖⁻¹ * ⟪x, ∑ x ∈ t, y x⟫ * ‖x‖ := by gcongr
      _ = _ := by field_simp
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases h0 : x = 0
    · simp [h0]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
    exact (hne ⟨‖x‖⁻¹ • x, smul_C hx (by positivity), by simp [norm_smul, hn.ne']⟩).elim

/-- The part of a cone near the origin spans. -/
lemma span_small {T : Set E} (hT : ∀ x ∈ T, ∀ t : ℝ, 0 ≤ t → t • x ∈ T) {e : E} {ε : ℝ} (hε : 0 < ε)
    (he : ∀ u, ‖u‖ ≤ ε → e + u ∈ T) {r : ℝ} (hr : 0 < r) {S : Set E} (hS : ∀ x ∈ T, ‖x‖ ≤ r → x ∈ S) :
    Submodule.span ℝ S = ⊤ := by
  have h1 : ∀ x ∈ T, x ∈ Submodule.span ℝ S := by
    intro x hx
    have h2 : (r / (‖x‖ + 1)) • x ∈ Submodule.span ℝ S := Submodule.subset_span (hS _ (hT x hx _ (by positivity)) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg x]))
    have h3 := Submodule.smul_mem _ ((r / (‖x‖ + 1))⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h3
  rw [Submodule.eq_top_iff']
  intro u
  have h2 : (ε / (‖u‖ + 1)) • u ∈ Submodule.span ℝ S := by
    have h3 := h1 _ (he ((ε / (‖u‖ + 1)) • u) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg u]))
    have h4 := h1 _ (he 0 (by simp [hε.le]))
    have := Submodule.sub_mem _ h3 h4
    simpa using this
  have h3 := Submodule.smul_mem _ ((ε / (‖u‖ + 1))⁻¹) h2
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h3

/-- Maps on spanning sets that preserve the products come from a linear map and its inverse adjoint. -/
lemma linear_of_products {A B : Set E} (hA : Submodule.span ℝ A = ⊤) (hB : Submodule.span ℝ B = ⊤) (g q : E → E)
    (h : ∀ a ∈ A, ∀ b ∈ B, ⟪g a, q b⟫ = ⟪a, b⟫) :
    ∃ (L : E ≃ₗ[ℝ] E) (N : E →ₗ[ℝ] E), (∀ x y, ⟪L x, N y⟫ = ⟪x, y⟫) ∧ (∀ a ∈ A, L a = g a) ∧ ∀ b ∈ B, N b = q b := by
  let bA := Module.Basis.ofSpan hA.ge
  let bB := Module.Basis.ofSpan hB.ge
  have mA : ∀ i, bA i ∈ A := fun i => Module.Basis.ofSpan_subset hA.ge ⟨i, rfl⟩
  have mB : ∀ i, bB i ∈ B := fun i => Module.Basis.ofSpan_subset hB.ge ⟨i, rfl⟩
  let M : E →ₗ[ℝ] E := bA.constr ℝ fun i => g (bA i)
  let N : E →ₗ[ℝ] E := bB.constr ℝ fun i => q (bB i)
  have hM : ∀ i, M (bA i) = g (bA i) := fun i => bA.constr_basis ℝ _ i
  have hN : ∀ i, N (bB i) = q (bB i) := fun i => bB.constr_basis ℝ _ i
  have ext1 : ∀ (f f' : E →ₗ[ℝ] ℝ), (∀ i, f (bA i) = f' (bA i)) → f = f' := fun f f' h => bA.ext h
  have ext2 : ∀ (f f' : E →ₗ[ℝ] ℝ), (∀ i, f (bB i) = f' (bB i)) → f = f' := fun f f' h => bB.ext h
  have k1 : ∀ x : E, ∀ a ∈ A, ⟪g a, N x⟫ = ⟪a, x⟫ := fun x a ha => by
    have := ext2 ((innerₛₗ ℝ (g a)).comp N) (innerₛₗ ℝ a) fun i => by
      simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, hN]
      exact h a ha _ (mB i)
    exact LinearMap.congr_fun this x
  have k2 : ∀ x y : E, ⟪M x, N y⟫ = ⟪x, y⟫ := fun x y => by
    have := ext1 ((innerₛₗ ℝ (N y)).comp M) (innerₛₗ ℝ y) fun i => by
      simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, hM]
      rw [real_inner_comm, k1 _ _ (mA i), real_inner_comm]
    have := LinearMap.congr_fun this x
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply] at this
    rw [real_inner_comm, this, real_inner_comm]
  have inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have := k2 x x
    rw [hx, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  have injN : Function.Injective N := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have := k2 x x
    rw [hx, inner_zero_right] at this
    exact inner_self_eq_zero.mp this.symm
  have sM := LinearMap.injective_iff_surjective.mp inj
  have sN := LinearMap.injective_iff_surjective.mp injN
  refine ⟨LinearEquiv.ofInjectiveEndo M inj, N, k2, fun a ha => ?_, fun b hb => ?_⟩
  · refine ext_inner_right ℝ fun z => ?_
    obtain ⟨y, rfl⟩ := sN z
    exact (k2 a y).trans (k1 y a ha).symm
  · refine ext_inner_left ℝ fun z => ?_
    obtain ⟨x, rfl⟩ := sM z
    rw [k2]
    have := ext1 ((innerₛₗ ℝ (q b)).comp M) (innerₛₗ ℝ b) fun i => by
      simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, hM]
      rw [real_inner_comm, h _ (mA i) _ hb, real_inner_comm]
    have := LinearMap.congr_fun this x
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply] at this
    rw [real_inner_comm, ← this, real_inner_comm]

end base


section aut
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}

lemma adjoint_symm (L : E ≃ₗ[ℝ] E) (N : E →ₗ[ℝ] E) (h : ∀ x y, ⟪L x, N y⟫ = ⟪x, y⟫) (y : E) :
    LinearMap.adjoint (L.symm : E →ₗ[ℝ] E) y = N y := by
  refine ext_inner_left ℝ fun x => ?_
  rw [LinearMap.adjoint_inner_right]
  have := h (L.symm x) y
  rw [L.apply_symm_apply] at this
  exact this.symm

lemma aut_of_pair (L : E ≃ₗ[ℝ] E) (N : E →ₗ[ℝ] E) (h : ∀ x y, ⟪L x, N y⟫ = ⟪x, y⟫) (h1 : ∀ x ∈ C, L x ∈ C)
    (h2 : ∀ y ∈ dual C, N y ∈ dual C) : IsAut C L := by
  refine Set.Subset.antisymm ?_ fun y hy => ⟨L.symm y, ?_, L.apply_symm_apply y⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx
  · refine (mem_iff _).mpr fun z hz => ?_
    have := h (L.symm y) z
    rw [L.apply_symm_apply] at this
    rw [← this]
    exact h2 z hz y hy

theorem normalize_aut (hC : IsRegular C) {c : ℝ} (hc : Normalizable C c) (Δ : ℝ) (A B : Set E) (hΔ : 0 < Δ) (hA : IsCompact A)
    (hB : IsCompact B) (hAC : A ⊆ C) (hBC : B ⊆ dual C) (hAB : ∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫ ≤ Δ) :
    ∃ L, IsAut C L ∧ (∀ a ∈ A, ‖L a‖ ≤ c * √Δ) ∧
      ∀ b ∈ B, LinearMap.adjoint (L.symm : E →ₗ[ℝ] E) b ∈ dual C ∧ ‖LinearMap.adjoint (L.symm : E →ₗ[ℝ] E) b‖ ≤ c * √Δ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨M₁, hM₁⟩ := hA.isBounded.exists_norm_le
  obtain ⟨M₂, hM₂⟩ := hB.isBounded.exists_norm_le
  let M := max (max M₁ M₂) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMA : ∀ a ∈ A, ‖a‖ ≤ M := fun a ha => (hM₁ a ha).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMB : ∀ a ∈ B, ‖a‖ ≤ M := fun a ha => (hM₂ a ha).trans ((le_max_right _ _).trans (le_max_left _ _))
  let r := Δ / (M + Δ + 1)
  have hr : 0 < r := by positivity
  have hrM : r * M ≤ Δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hr1 : r ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hrΔ : r ≤ Δ := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hrr : r * r ≤ Δ := by nlinarith
  let A' : Set E := A ∪ ((C : Set E) ∩ Metric.closedBall 0 r)
  let B' : Set E := B ∪ (dual C ∩ Metric.closedBall 0 r)
  have hA' : IsCompact A' := hA.union ((isCompact_closedBall 0 r).inter_left C.isClosed)
  have hB' : IsCompact B' := hB.union ((isCompact_closedBall 0 r).inter_left dual_closed)
  have hA'C : A' ⊆ C := Set.union_subset hAC Set.inter_subset_left
  have hB'C : B' ⊆ dual C := Set.union_subset hBC Set.inter_subset_left
  have hle : ∀ (x y : E) (s t : ℝ), ‖x‖ ≤ s → ‖y‖ ≤ t → 0 ≤ s → s * t ≤ Δ → ⟪x, y⟫ ≤ Δ := fun x y s t hx hy hs hst =>
    (real_inner_le_norm x y).trans ((mul_le_mul hx hy (norm_nonneg _) hs).trans hst)
  have hA'B' : ∀ a ∈ A', ∀ b ∈ B', ⟪a, b⟫ ≤ Δ := by
    rintro a (ha | ⟨-, ha⟩) b (hb | ⟨-, hb⟩)
    · exact hAB a ha b hb
    · exact hle _ _ _ _ (hMA a ha) (mem_closedBall_zero_iff.mp hb) hM0 (by linarith)
    · exact hle _ _ _ _ (mem_closedBall_zero_iff.mp ha) (hMB b hb) hr.le hrM
    · exact hle _ _ _ _ (mem_closedBall_zero_iff.mp ha) (mem_closedBall_zero_iff.mp hb) hr.le hrr
  obtain ⟨g, q, -, -, h3, h4, h5⟩ := hc Δ A' B' hΔ hA' hB' hA'C hB'C hA'B'
  have sA : Submodule.span ℝ A' = ⊤ := by
    obtain ⟨e, he⟩ := hC.2
    obtain ⟨δ, hδ, hp⟩ := pair_int he
    refine span_small (T := C) (fun x hx t ht => smul_C hx ht) (e := e) hδ (fun u hu => ?_) hr
      fun x hx hxr => Or.inr ⟨hx, mem_closedBall_zero_iff.mpr hxr⟩
    refine (mem_iff _).mpr fun y hy => ?_
    have h1 := hp y hy
    have h2 := abs_le.mp ((abs_real_inner_le_norm u y).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    rw [inner_add_left]; linarith
  have sB : Submodule.span ℝ B' = ⊤ := by
    obtain ⟨e, he, δ, hδ, hp⟩ := dual_int hC.1
    refine span_small (T := dual C) (fun x hx t ht => smul_dual hx ht) (e := e) hδ (fun u hu y hy => ?_) hr
      fun x hx hxr => Or.inr ⟨hx, mem_closedBall_zero_iff.mpr hxr⟩
    have h1 := hp y hy
    have h2 := abs_le.mp ((abs_real_inner_le_norm y u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
    rw [inner_add_right]; linarith
  obtain ⟨L, N, k1, k2, k3⟩ := linear_of_products sA sB g q h3
  have scale : ∀ x : E, ∃ t : ℝ, 0 < t ∧ ‖t • x‖ ≤ r := fun x => ⟨r / (‖x‖ + 1), by positivity, by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg x]⟩
  refine ⟨L, aut_of_pair L N k1 (fun x hx => ?_) (fun x hx => ?_), fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨t, ht, htx⟩ := scale x
    have h1 : t • x ∈ A' := Or.inr ⟨smul_C hx ht.le, mem_closedBall_zero_iff.mpr htx⟩
    have h2 := (h4 _ h1).1
    rw [← k2 _ h1, map_smul] at h2
    have := smul_C h2 (inv_nonneg.mpr ht.le)
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  · obtain ⟨t, ht, htx⟩ := scale x
    have h1 : t • x ∈ B' := Or.inr ⟨smul_dual hx ht.le, mem_closedBall_zero_iff.mpr htx⟩
    have h2 := (h5 _ h1).1
    rw [← k3 _ h1, map_smul] at h2
    have := smul_dual h2 (inv_nonneg.mpr ht.le)
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
  · rw [k2 a (Or.inl ha)]
    exact (h4 a (Or.inl ha)).2
  · rw [adjoint_symm L N k1, k3 b (Or.inl hb)]
    exact h5 b (Or.inl hb)

theorem cocompact_of_normalizable (hC : IsRegular C) {c : ℝ} (hc : Normalizable C c) : Cocompact C := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let c' := max c 1
  have hc' : 0 < c' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let K : Set E := Metric.closedBall 0 c' ∩ ⋂ b ∈ dual C, {y | ‖b‖ ≤ c' * ⟪y, b⟫}
  have hKC : ∀ y ∈ K, ∀ b ∈ dual C, c'⁻¹ * ‖b‖ ≤ ⟪y, b⟫ := fun y hy b hb => by
    have := (Set.mem_iInter₂.mp hy.2 b hb : ‖b‖ ≤ c' * ⟪y, b⟫)
    rwa [inv_mul_le_iff₀ hc']
  refine ⟨K, (isCompact_closedBall 0 c').inter_right (isClosed_biInter fun b _ =>
      isClosed_le (f := fun _ : E => ‖b‖) (g := fun y : E => c' * ⟪y, b⟫) continuous_const (by fun_prop)),
    fun y hy => int_of_pair (inv_pos.mpr hc') (hKC y hy), fun x hx => ?_⟩
  obtain ⟨δ, hδ, hp⟩ := pair_int hx
  have hB : IsCompact {b | b ∈ dual C ∧ ⟪x, b⟫ ≤ 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (dual_closed.inter
      (isClosed_le (f := fun b : E => ⟪x, b⟫) (g := fun _ => (1 : ℝ)) (by fun_prop) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := δ⁻¹)).subset fun b hb => ?_
    rw [mem_closedBall_zero_iff, ← mul_one δ⁻¹, ← div_eq_inv_mul, le_div_iff₀' hδ]
    exact (hp b hb.1).trans hb.2
  obtain ⟨L, h1, h2, h3⟩ := normalize_aut hC hc 1 {x} _ one_pos isCompact_singleton hB
    (Set.singleton_subset_iff.mpr (interior_subset hx)) (fun b hb => hb.1) (by rintro a rfl b hb; exact hb.2)
  rw [Real.sqrt_one, mul_one] at h2 h3
  refine ⟨L, h1, mem_closedBall_zero_iff.mpr ((h2 x rfl).trans (le_max_left _ _)), Set.mem_iInter₂.mpr fun b hb => ?_⟩
  -- the pull-back of `b`
  let b₀ : E := LinearMap.adjoint (L : E →ₗ[ℝ] E) b
  have hb₀ : b₀ ∈ dual C := fun y hy => by
    rw [LinearMap.adjoint_inner_right]
    exact hb _ ((show L '' (C : Set E) = C from h1).subset ⟨y, hy, rfl⟩)
  have hbb : LinearMap.adjoint (L.symm : E →ₗ[ℝ] E) b₀ = b := by
    refine ext_inner_left ℝ fun y => ?_
    rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    simp
  have hxb : ⟪x, b₀⟫ = ⟪L x, b⟫ := LinearMap.adjoint_inner_right _ _ _
  have key : ∀ t : ℝ, 0 ≤ t → t * ⟪L x, b⟫ ≤ 1 → t * ‖b‖ ≤ c' := fun t ht h => by
    have := (h3 (t • b₀) ⟨smul_dual hb₀ ht, by rwa [inner_smul_right, hxb]⟩).2
    rw [map_smul, hbb, norm_smul, Real.norm_of_nonneg ht] at this
    exact this.trans (le_max_left _ _)
  have hp0 : 0 ≤ ⟪L x, b⟫ := hxb ▸ hb₀ x (interior_subset hx)
  change ‖b‖ ≤ c' * ⟪L x, b⟫
  rcases hp0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    by_contra! hn
    have := key (2 * c' / ‖b‖) (by positivity) (by rw [← h0]; simp)
    rw [div_mul_cancel₀ _ hn.ne'] at this
    linarith
  · have := key (⟪L x, b⟫)⁻¹ (by positivity) (by rw [inv_mul_cancel₀ h0.ne'])
    rwa [inv_mul_le_iff₀ h0, mul_comm] at this

end aut


section det

/-- A compact spanning set contains a basis for which all points of the set have coordinates in `[-1, 1]`. -/
lemma good_basis {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Set F} (hP : IsCompact P)
    (hs : Submodule.span ℝ P = ⊤) : ∃ y : Fin (Module.finrank ℝ F) → F, (∀ i, y i ∈ P) ∧
      ∀ z ∈ P, ∃ t : Fin (Module.finrank ℝ F) → ℝ, (∀ i, |t i| ≤ 1) ∧ z = ∑ i, t i • y i := by
  let e := Module.finBasis ℝ F
  let b₁ := Module.Basis.ofSpan hs.ge
  let b₀ := b₁.reindex (b₁.indexEquiv e)
  have hb₀ : ∀ i, b₀ i ∈ P := fun i => by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hs.ge ⟨_, rfl⟩
  have hcont : Continuous fun y : Fin (Module.finrank ℝ F) → F => |e.det y| := by
    refine Continuous.abs ?_
    change Continuous fun y : Fin (Module.finrank ℝ F) → F => Matrix.det (e.toMatrix y)
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    change Continuous fun y : Fin (Module.finrank ℝ F) → F => e.repr (y j) i
    have : Continuous fun z : F => e.repr z i := (e.coord i).continuous_of_finiteDimensional
    exact this.comp (continuous_apply j)
  obtain ⟨y, hy, hmax⟩ := (isCompact_univ_pi fun _ : Fin (Module.finrank ℝ F) => hP).exists_isMaxOn
    ⟨b₀, fun i _ => hb₀ i⟩ hcont.continuousOn
  have h0 : e.det y ≠ 0 := by
    have h1 : |e.det b₀| ≤ |e.det y| := hmax fun i _ => hb₀ i
    have h2 : 0 < |e.det b₀| := abs_pos.mpr (e.isUnit_det b₀).ne_zero
    exact abs_pos.mp (h2.trans_le h1)
  obtain ⟨li, sp⟩ := (Module.Basis.is_basis_iff_det e).mpr (isUnit_iff_ne_zero.mpr h0)
  let b := Module.Basis.mk li sp.ge
  have hb : ∀ i, b i = y i := fun i => by simp [b]
  refine ⟨y, fun i => hy i trivial, fun z hz => ⟨fun i => b.repr z i, fun i => ?_, ?_⟩⟩
  · have hz' : z = ∑ j, b.repr z j • y j := by
      conv_lhs => rw [← b.sum_repr z]
      simp only [hb]
    have h1 : e.det (Function.update y i z) = b.repr z i * e.det y := by
      conv_lhs => rw [hz']
      have := e.det.toMultilinearMap.map_update_sum Finset.univ i (fun j => b.repr z j • y j) y
      refine Eq.trans this ?_
      rw [Finset.sum_eq_single i]
      · have h2 := e.det.map_update_smul y i (b.repr z i) (y i)
        refine Eq.trans h2 ?_
        rw [Function.update_eq_self, smul_eq_mul]
      · intro j _ hj
        have h2 := e.det.map_update_smul y i (b.repr z j) (y j)
        refine Eq.trans h2 ?_
        rw [e.det.map_update_self y hj.symm, smul_zero]
      · simp
    have h2 : |e.det (Function.update y i z)| ≤ |e.det y| := hmax fun j _ => by
      by_cases hj : j = i
      · subst hj; simpa using hz
      · simpa [Function.update_of_ne hj] using hy j trivial
    rw [h1, abs_mul] at h2
    exact le_of_mul_le_mul_right (by simpa using h2) (abs_pos.mpr h0)
  · conv_lhs => rw [← b.sum_repr z]
    simp only [hb]
end det

section back
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}

theorem normalizable_of_cocompact (hC : IsRegular C) (h : Cocompact C) : ∃ c, Normalizable C c := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨K, hK, hKC, hKL⟩ := h
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ k ∈ K, ‖k‖ ≤ R := fun k hk => (hR₀ k hk).trans (le_max_left _ _)
  obtain ⟨δ, hδ, hth⟩ := hK.exists_cthickening_subset_open isOpen_interior hKC
  have hKδ : ∀ k ∈ K, ∀ b ∈ dual C, δ * ‖b‖ ≤ ⟪k, b⟫ := by
    intro k hk b hb
    by_cases h0 : b = 0
    · simp [h0]
    have hn : 0 < ‖b‖ := norm_pos_iff.mpr h0
    have h1 : k - (δ * ‖b‖⁻¹) • b ∈ C := interior_subset (hth (Metric.mem_cthickening_of_dist_le _ k δ K hk (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
      exact le_rfl)))
    have h2 := hb _ h1
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq] at h2
    simp only [conj_trivial] at h2
    have h3 : δ * ‖b‖⁻¹ * ‖b‖ ^ 2 = δ * ‖b‖ := by field_simp
    linarith
  obtain ⟨e, he, δe, hδe, hep⟩ := dual_int hC.1
  obtain ⟨e₀, he₀⟩ := hC.2
  obtain ⟨δ₀, hδ₀, he₀p⟩ := pair_int he₀
  let n := Module.finrank ℝ E
  refine ⟨R * ‖e‖ / δe + n / δ, fun Δ A B hΔ hA hB hAC hBC hAB => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hA.isBounded.exists_norm_le
  obtain ⟨M₂, hM₂⟩ := hB.isBounded.exists_norm_le
  let s := max M₁ 0 * ‖e‖ + 1
  have hs : 0 < s := by positivity
  have hAs : ∀ a ∈ A, ⟪a, e⟫ ≤ s := fun a ha => by
    have := (real_inner_le_norm a e).trans (mul_le_mul_of_nonneg_right ((hM₁ a ha).trans (le_max_left _ 0)) (norm_nonneg e))
    linarith
  let P : Set E := {y | y ∈ C ∧ (∀ b ∈ B, ⟪y, b⟫ ≤ Δ) ∧ ⟪y, e⟫ ≤ s}
  have hP : IsCompact P := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine C.isClosed.inter (IsClosed.inter ?_ (isClosed_le (f := fun y : E => ⟪y, e⟫) (g := fun _ => s) (by fun_prop)
        continuous_const))
      have : {y : E | ∀ b ∈ B, ⟪y, b⟫ ≤ Δ} = ⋂ b ∈ B, {y | ⟪y, b⟫ ≤ Δ} := by ext; simp
      change IsClosed {y : E | ∀ b ∈ B, ⟪y, b⟫ ≤ Δ}
      rw [this]
      exact isClosed_biInter fun b _ => isClosed_le (f := fun y : E => ⟪y, b⟫) (g := fun _ => Δ) (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := s / δe)).subset fun y hy => ?_
      rw [mem_closedBall_zero_iff, le_div_iff₀' hδe]
      exact (hep y hy.1).trans hy.2.2
  let r := min (Δ / (max M₂ 0 + 1)) (s / (‖e‖ + 1))
  have hr : 0 < r := by positivity
  have small : ∀ y ∈ C, ‖y‖ ≤ r → y ∈ P := by
    intro y hy hyr
    refine ⟨hy, fun b hb => ?_, ?_⟩
    · have h1 : ‖b‖ ≤ max M₂ 0 + 1 := by linarith [(hM₂ b hb).trans (le_max_left _ 0)]
      have h2 : ‖y‖ ≤ Δ / (max M₂ 0 + 1) := hyr.trans (min_le_left _ _)
      calc ⟪y, b⟫ ≤ ‖y‖ * ‖b‖ := real_inner_le_norm _ _
        _ ≤ Δ / (max M₂ 0 + 1) * (max M₂ 0 + 1) := by gcongr
        _ = Δ := by field_simp
    · have h2 : ‖y‖ ≤ s / (‖e‖ + 1) := hyr.trans (min_le_right _ _)
      calc ⟪y, e⟫ ≤ ‖y‖ * ‖e‖ := real_inner_le_norm _ _
        _ ≤ s / (‖e‖ + 1) * (‖e‖ + 1) := by gcongr; linarith
        _ = s := by field_simp
  have hsp : Submodule.span ℝ P = ⊤ := by
    refine span_small (T := C) (fun x hx t ht => smul_C hx ht) (e := e₀) hδ₀ (fun u hu => ?_) hr small
    refine (mem_iff _).mpr fun y hy => ?_
    have h1 := he₀p y hy
    have h2 := abs_le.mp ((abs_real_inner_le_norm u y).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    rw [inner_add_left]; linarith
  obtain ⟨y, hyP, hyt⟩ := good_basis hP hsp
  let x := ∑ i, y i
  have hle : ∀ z ∈ P, x - z ∈ C := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := hyt z hz
    have : x - ∑ i, t i • y i = ∑ i, (1 - t i) • y i := by
      simp only [x, sub_smul, one_smul, Finset.sum_sub_distrib]
    rw [this]
    refine (mem_iff _).mpr fun w hw => ?_
    rw [sum_inner]
    exact Finset.sum_nonneg fun i _ => hw _ (smul_C (hyP i).1 (by linarith [(abs_le.mp (ht i)).2]))
  have hx : x ∈ interior (C : Set E) := by
    let t := r / (‖e₀‖ + 1)
    have ht : 0 < t := by positivity
    have h1 : t • e₀ ∈ P := small _ (smul_C (interior_subset he₀) ht.le) (by
      rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg e₀])
    refine int_of_pair (mul_pos ht hδ₀) fun b hb => ?_
    have h2 := hb _ (hle _ h1)
    rw [inner_sub_left, inner_smul_left] at h2
    simp only [conj_trivial] at h2
    have h3 := mul_le_mul_of_nonneg_left (he₀p b hb) ht.le
    linarith
  obtain ⟨L, hL, hLx⟩ := hKL x hx
  have hLC : ∀ z ∈ C, L z ∈ C := fun z hz => (show L '' (C : Set E) = C from hL).subset ⟨z, hz, rfl⟩
  have hLC' : ∀ z ∈ C, L.symm z ∈ C := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := (show L '' (C : Set E) = C from hL).superset hz
    rwa [L.symm_apply_apply]
  let q₀ : E → E := fun b => LinearMap.adjoint (L.symm : E →ₗ[ℝ] E) b
  have hq₀ : ∀ z b, ⟪z, q₀ b⟫ = ⟪L.symm z, b⟫ := fun z b => LinearMap.adjoint_inner_right _ _ _
  have hq₀' : ∀ z b, ⟪L z, q₀ b⟫ = ⟪z, b⟫ := fun z b => by rw [hq₀, L.symm_apply_apply]
  have hqi : Function.Injective q₀ := fun b b' hbb => by
    refine ext_inner_left ℝ fun z => ?_
    rw [← hq₀' z b, ← hq₀' z b', hbb]
  have hD : 0 < √Δ := Real.sqrt_pos.mpr hΔ
  have hDD : √Δ * √Δ = Δ := Real.mul_self_sqrt hΔ.le
  have hn0 : (0 : ℝ) ≤ n / δ := by positivity
  have hR1 : 0 ≤ R * ‖e‖ / δe := by positivity
  refine ⟨fun a => √Δ • L a, fun b => (√Δ)⁻¹ • q₀ b, ?_, ?_, ?_, ?_, ?_⟩
  · intro a _ a' _ haa
    exact L.injective (smul_right_injective E hD.ne' haa)
  · intro a _ a' _ haa
    exact hqi (smul_right_injective E (inv_pos.mpr hD).ne' haa)
  · intro a _ b _
    rw [inner_smul_left, inner_smul_right, hq₀']
    simp only [conj_trivial]
    field_simp
  · intro a ha
    refine ⟨smul_C (hLC a (hAC ha)) hD.le, ?_⟩
    have h1 : a ∈ P := ⟨hAC ha, fun b hb => hAB a ha b hb, hAs a ha⟩
    have h2 := he _ (hLC _ (hle a h1))
    rw [map_sub, inner_sub_left] at h2
    have h3 := hep _ (hLC a (hAC ha))
    have h4 := (real_inner_le_norm (L x) e).trans (mul_le_mul_of_nonneg_right (hR _ hLx) (norm_nonneg e))
    have h5 : ‖L a‖ ≤ R * ‖e‖ / δe := by rw [le_div_iff₀' hδe]; linarith
    rw [norm_smul, Real.norm_of_nonneg hD.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hD.le
  · intro b hb
    have h0 : q₀ b ∈ dual C := fun z hz => by
      rw [hq₀]; exact hBC hb _ (hLC' z hz)
    refine ⟨smul_dual h0 (inv_nonneg.mpr hD.le), ?_⟩
    have h1 := hKδ _ hLx _ h0
    rw [hq₀', sum_inner] at h1
    have h2 : ∑ i, ⟪y i, b⟫ ≤ n * Δ := by
      refine (Finset.sum_le_sum fun i _ => (hyP i).2.1 b hb).trans ?_
      simp [n]
    have h3 : ‖q₀ b‖ ≤ n / δ * Δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hδ]; linarith
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le), inv_mul_le_iff₀ hD]
    calc _ ≤ _ := h3
      _ = √Δ * (n / δ * √Δ) := by rw [mul_left_comm, hDD]
      _ ≤ _ := by gcongr; linarith

lemma cocompact_of_homogeneous (hC : IsRegular C) (h : Homogeneous C) : Cocompact C := by
  obtain ⟨e, he⟩ := hC.2
  refine ⟨{e}, isCompact_singleton, Set.singleton_subset_iff.mpr he, fun x hx => ?_⟩
  exact h x hx e he
end back


section square

/-- Euclidean space of dimension three. -/
abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- A point of space. -/
def pt (a b c : ℝ) : V3 := !₂[a, b, c]

lemma ext3 {x y : V3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

/-- The cone over a square. -/
noncomputable def sq : ProperCone ℝ V3 := ProperCone.innerDual {pt 1 0 1, pt (-1) 0 1, pt 0 1 1, pt 0 (-1) 1}

lemma mem_sq (x : V3) : x ∈ sq ↔ |x 0| ≤ x 2 ∧ |x 1| ≤ x 2 := by
  unfold sq
  rw [ProperCone.mem_innerDual, abs_le, abs_le]
  constructor
  · intro h
    have h1 := h (x := pt 1 0 1) (by simp)
    have h2 := h (x := pt (-1) 0 1) (by simp)
    have h3 := h (x := pt 0 1 1) (by simp)
    have h4 := h (x := pt 0 (-1) 1) (by simp)
    simp [pt, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ y (rfl | rfl | rfl | rfl) <;>
      simp [pt, PiLp.inner_apply, Fin.sum_univ_three] <;> linarith

lemma sq_int {x : V3} (h0 : |x 0| < x 2) (h1 : |x 1| < x 2) : x ∈ interior (sq : Set V3) := by
  have ho : IsOpen {x : V3 | |x 0| < x 2 ∧ |x 1| < x 2} :=
    (isOpen_lt (f := fun x : V3 => |x 0|) (g := fun x : V3 => x 2) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun x : V3 => |x 1|) (g := fun x : V3 => x 2) (by fun_prop) (by fun_prop))
  exact interior_maximal (fun x hx => (mem_sq x).mpr ⟨hx.1.le, hx.2.le⟩) ho ⟨h0, h1⟩

lemma sq_regular : IsRegular sq := by
  refine ⟨fun x h1 h2 => ?_, pt 0 0 1, sq_int (by simp [pt]) (by simp [pt])⟩
  rw [mem_sq] at h1 h2
  simp only [PiLp.neg_apply, abs_neg] at h2
  have h0 : x 2 = 0 := by linarith [abs_nonneg (x 0), h1.1, h2.1]
  rw [h0] at h1
  exact ext3 (abs_nonpos_iff.mp h1.1) (abs_nonpos_iff.mp h1.2) h0

/-- The four edges of the cone go to edges. -/
lemma edge (L : V3 ≃ₗ[ℝ] V3) (hL : IsAut sq L) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    0 < L (pt a b 1) 2 ∧ (L (pt a b 1) 0 = L (pt a b 1) 2 ∨ L (pt a b 1) 0 = -L (pt a b 1) 2) ∧
      (L (pt a b 1) 1 = L (pt a b 1) 2 ∨ L (pt a b 1) 1 = -L (pt a b 1) 2) := by
  have hv : pt a b 1 ∈ sq := by
    rw [mem_sq]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [pt]
  have hw : L (pt a b 1) ∈ sq := (show L '' (sq : Set V3) = sq from hL).subset ⟨_, hv, rfl⟩
  have hinv : ∀ z ∈ sq, L.symm z ∈ sq := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := (show L '' (sq : Set V3) = sq from hL).superset hz
    rwa [L.symm_apply_apply]
  set w := L (pt a b 1) with hwd
  have hw' := (mem_sq w).mp hw
  have hpos : 0 < w 2 := by
    refine lt_of_le_of_ne ((abs_nonneg _).trans hw'.1) fun h => ?_
    rw [← h] at hw'
    have h0 : w = 0 := ext3 (abs_nonpos_iff.mp hw'.1) (abs_nonpos_iff.mp hw'.2) h.symm
    have := L.injective (h0.trans (map_zero L).symm)
    have := congrArg (fun x : V3 => x 2) this
    simp [pt] at this
  -- a small move along a segment of the cone through the edge is a multiple of the edge
  have key : ∀ u : V3, w + u ∈ sq → w - u ∈ sq → u 2 = 0 → u = 0 := by
    intro u h1 h2 h3
    have k1 := (mem_sq _).mp (hinv _ h1)
    have k2 := (mem_sq _).mp (hinv _ h2)
    rw [map_add, hwd, L.symm_apply_apply] at k1
    rw [map_sub, hwd, L.symm_apply_apply] at k2
    set h := L.symm u with hh
    simp only [PiLp.add_apply, PiLp.sub_apply, abs_le] at k1 k2
    have p0 : pt a b 1 0 = a := rfl
    have p1 : pt a b 1 1 = b := rfl
    have p2 : pt a b 1 2 = 1 := rfl
    rw [p0, p1, p2] at k1 k2
    have e0 : h 0 = h 2 * a := by rcases ha with rfl | rfl <;> linarith [k1.1.1, k1.1.2, k2.1.1, k2.1.2]
    have e1 : h 1 = h 2 * b := by rcases hb with rfl | rfl <;> linarith [k1.2.1, k1.2.2, k2.2.1, k2.2.2]
    have e : h = h 2 • pt a b 1 := ext3 (by simpa [pt] using e0) (by simpa [pt] using e1) (by simp [pt])
    have hu : u = h 2 • w := by
      have : L h = u := L.apply_symm_apply u
      rw [← this, hwd]
      conv_lhs => rw [e]
      rw [map_smul]
    have h4 : h 2 * w 2 = 0 := by
      rw [← h3]; conv_rhs => rw [hu]
      simp
    have h5 : h 2 = 0 := (mul_eq_zero.mp h4).resolve_right hpos.ne'
    rw [hu, h5, zero_smul]
  have hw2 := hw'
  rw [abs_le, abs_le] at hw2
  refine ⟨hpos, ?_, ?_⟩
  · by_contra! hne
    have hlt : |w 0| < w 2 := lt_of_le_of_ne hw'.1 fun h => by
      rcases abs_choice (w 0) with h' | h'
      · exact hne.1 (h' ▸ h)
      · exact hne.2 (by linarith)
    have hl := abs_lt.mp hlt
    let ε := w 2 - |w 0|
    have hε : 0 < ε := sub_pos.mpr hlt
    have := key (pt ε 0 0) ((mem_sq _).mpr ?_) ((mem_sq _).mpr ?_) rfl
    · have := congrArg (fun x : V3 => x 0) this
      exact hε.ne' this
    · refine ⟨?_, by simpa [pt] using hw'.2⟩
      have : |w 0 + ε| ≤ |w 0| + |ε| := abs_add_le _ _
      rw [abs_of_pos hε] at this
      simp only [pt, PiLp.add_apply]
      simp only [Matrix.cons_val, add_zero] at this ⊢
      linarith [show ε = w 2 - |w 0| from rfl]
    · refine ⟨?_, by simpa [pt] using hw'.2⟩
      have : |w 0 - ε| ≤ |w 0| + |ε| := abs_sub _ _
      rw [abs_of_pos hε] at this
      simp only [pt, PiLp.sub_apply]
      simp only [Matrix.cons_val, sub_zero] at this ⊢
      linarith [show ε = w 2 - |w 0| from rfl]
  · by_contra! hne
    have hlt : |w 1| < w 2 := lt_of_le_of_ne hw'.2 fun h => by
      rcases abs_choice (w 1) with h' | h'
      · exact hne.1 (h' ▸ h)
      · exact hne.2 (by linarith)
    let ε := w 2 - |w 1|
    have hε : 0 < ε := sub_pos.mpr hlt
    have := key (pt 0 ε 0) ((mem_sq _).mpr ?_) ((mem_sq _).mpr ?_) rfl
    · have := congrArg (fun x : V3 => x 1) this
      exact hε.ne' this
    · refine ⟨by simpa [pt] using hw'.1, ?_⟩
      have : |w 1 + ε| ≤ |w 1| + |ε| := abs_add_le _ _
      rw [abs_of_pos hε] at this
      simp only [pt, PiLp.add_apply]
      simp only [Matrix.cons_val, add_zero] at this ⊢
      linarith [show ε = w 2 - |w 1| from rfl]
    · refine ⟨by simpa [pt] using hw'.1, ?_⟩
      have : |w 1 - ε| ≤ |w 1| + |ε| := abs_sub _ _
      rw [abs_of_pos hε] at this
      simp only [pt, PiLp.sub_apply]
      simp only [Matrix.cons_val, sub_zero] at this ⊢
      linarith [show ε = w 2 - |w 1| from rfl]

lemma signs {x₁ x₂ x₃ x₄ z₁ z₂ z₃ z₄ : ℝ} (h₁ : 0 < z₁) (h₂ : 0 < z₂) (h₃ : 0 < z₃) (h₄ : 0 < z₄)
    (hz : z₁ + z₃ = z₂ + z₄) (hx : x₁ + x₃ = x₂ + x₄) (e₁ : x₁ = z₁ ∨ x₁ = -z₁) (e₂ : x₂ = z₂ ∨ x₂ = -z₂)
    (e₃ : x₃ = z₃ ∨ x₃ = -z₃) (e₄ : x₄ = z₄ ∨ x₄ = -z₄) :
    (∃ s : ℝ, x₁ = s * z₁ ∧ x₂ = s * z₂ ∧ x₃ = s * z₃ ∧ x₄ = s * z₄) ∨
    (∃ s : ℝ, x₁ = s * z₁ ∧ x₂ = s * z₂ ∧ x₃ = -(s * z₃) ∧ x₄ = -(s * z₄) ∧ z₁ - z₃ = z₂ - z₄) ∨
    (∃ s : ℝ, x₁ = s * z₁ ∧ x₂ = -(s * z₂) ∧ x₃ = -(s * z₃) ∧ x₄ = s * z₄ ∧ z₁ - z₃ = z₄ - z₂) := by
  rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;> rcases e₃ with e₃ | e₃ <;> rcases e₄ with e₄ | e₄ <;>
    first
    | exact absurd hx (by intro h; linarith)
    | exact Or.inl ⟨1, by linarith, by linarith, by linarith, by linarith⟩
    | exact Or.inl ⟨-1, by linarith, by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨1, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inl ⟨-1, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨1, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨-1, by linarith, by linarith, by linarith, by linarith, by linarith⟩)

/-- All automorphisms fix the axis of the cone and multiply all heights by the same factor. -/
lemma aut_sq (L : V3 ≃ₗ[ℝ] V3) (hL : IsAut sq L) : ∃ l : ℝ, 0 < l ∧ (∀ x, L x 2 = l * x 2) ∧ L (pt 0 0 1) = l • pt 0 0 1 := by
  obtain ⟨p1, x1, y1⟩ := edge L hL (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl)
  obtain ⟨p2, x2, y2⟩ := edge L hL (a := 1) (b := -1) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨p3, x3, y3⟩ := edge L hL (a := -1) (b := -1) (Or.inr rfl) (Or.inr rfl)
  obtain ⟨p4, x4, y4⟩ := edge L hL (a := -1) (b := 1) (Or.inr rfl) (Or.inl rfl)
  have hsum : L (pt 1 1 1) + L (pt (-1) (-1) 1) = L (pt 1 (-1) 1) + L (pt (-1) 1 1) := by
    rw [← map_add, ← map_add]
    congr 1
    exact ext3 (by simp [pt]) (by simp [pt]) (by simp [pt])
  have hc : ∀ i, L (pt 1 1 1) i + L (pt (-1) (-1) 1) i = L (pt 1 (-1) 1) i + L (pt (-1) 1 1) i := fun i =>
    congrArg (fun x : V3 => x i) hsum
  have hcomb : ∀ x : V3, L x = ((x 1 + x 2) / 2) • L (pt 1 1 1) + ((x 0 - x 1) / 2) • L (pt 1 (-1) 1) +
      ((x 2 - x 0) / 2) • L (pt (-1) (-1) 1) := fun x => by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    refine ext3 ?_ ?_ ?_ <;> simp [pt] <;> ring
  have hcomb' : ∀ (x : V3) i, L x i = ((x 1 + x 2) / 2) * L (pt 1 1 1) i + ((x 0 - x 1) / 2) * L (pt 1 (-1) 1) i +
      ((x 2 - x 0) / 2) * L (pt (-1) (-1) 1) i := fun x i => by
    rw [hcomb x]; simp
  -- an automorphism does not map the space into a plane
  have flat : ∀ j : Fin 3, j ≠ 2 → ∀ s : ℝ, L (pt 1 1 1) j = s * L (pt 1 1 1) 2 → L (pt 1 (-1) 1) j = s * L (pt 1 (-1) 1) 2 →
      L (pt (-1) (-1) 1) j = s * L (pt (-1) (-1) 1) 2 → False := by
    intro j hj s h1 h2 h3
    have h := hcomb' (L.symm (EuclideanSpace.single j 1))
    have h4 := h j
    have h5 := h 2
    rw [L.apply_symm_apply] at h4 h5
    simp only [EuclideanSpace.single_apply, if_true, if_neg hj.symm] at h4 h5
    rw [h1, h2, h3] at h4
    have : (1 : ℝ) = s * 0 := by rw [h4, h5]; ring
    simp at this
  -- two edges do not go to the same edge
  have para : ∀ a b a' b' s t : ℝ, 0 < L (pt a b 1) 2 → 0 < L (pt a' b' 1) 2 → L (pt a b 1) 0 = s * L (pt a b 1) 2 →
      L (pt a b 1) 1 = t * L (pt a b 1) 2 → L (pt a' b' 1) 0 = s * L (pt a' b' 1) 2 →
      L (pt a' b' 1) 1 = t * L (pt a' b' 1) 2 → a = a' ∧ b = b' := by
    intro a b a' b' s t h1 h2 h3 h4 h5 h6
    have h7 : L ((L (pt a' b' 1) 2) • pt a b 1) = L ((L (pt a b 1) 2) • pt a' b' 1) := by
      rw [map_smul, map_smul]
      refine ext3 ?_ ?_ ?_ <;> simp only [PiLp.smul_apply, smul_eq_mul]
      · rw [h3, h5]; ring
      · rw [h4, h6]; ring
      · ring
    have h8 := L.injective h7
    have k0 := congrArg (fun x : V3 => x 0) h8
    have k1 := congrArg (fun x : V3 => x 1) h8
    have k2 := congrArg (fun x : V3 => x 2) h8
    simp [pt] at k0 k1 k2
    rw [k2] at k0 k1
    exact ⟨mul_left_cancel₀ h1.ne' k0, mul_left_cancel₀ h1.ne' k1⟩
  have fin : L (pt 1 1 1) 2 = L (pt 1 (-1) 1) 2 → L (pt 1 1 1) 2 = L (pt (-1) (-1) 1) 2 →
      L (pt 1 1 1) 0 + L (pt (-1) (-1) 1) 0 = 0 → L (pt 1 1 1) 1 + L (pt (-1) (-1) 1) 1 = 0 →
      ∃ l : ℝ, 0 < l ∧ (∀ x, L x 2 = l * x 2) ∧ L (pt 0 0 1) = l • pt 0 0 1 := by
    intro h1 h2 h3 h4
    have h5 : ∀ x, L x 2 = L (pt 1 1 1) 2 * x 2 := fun x => by rw [hcomb' x 2, ← h1, ← h2]; ring
    refine ⟨_, p1, h5, ext3 ?_ ?_ ?_⟩
    · rw [hcomb' _ 0]; simp [pt] at h3 ⊢; linarith
    · rw [hcomb' _ 1]; simp [pt] at h4 ⊢; linarith
    · rw [h5]; rfl
  rcases signs p1 p2 p3 p4 (hc 2) (hc 0) x1 x2 x3 x4 with ⟨s, a1, a2, a3, -⟩ | ⟨s, a1, a2, a3, a4, a5⟩ | ⟨s, a1, a2, a3, a4, a5⟩
  · exact (flat 0 (by decide) s a1 a2 a3).elim
  · rcases signs p1 p2 p3 p4 (hc 2) (hc 1) y1 y2 y3 y4 with ⟨t, b1, b2, b3, -⟩ | ⟨t, b1, b2, b3, b4, b5⟩ | ⟨t, b1, b2, b3, b4, b5⟩
    · exact (flat 1 (by decide) t b1 b2 b3).elim
    · have := (para _ _ _ _ s t p1 p2 a1 b1 a2 b2).2
      norm_num at this
    · have := hc 2
      have e : L (pt 1 1 1) 2 = L (pt (-1) (-1) 1) 2 := by linarith
      exact fin (by linarith) e (by rw [a1, a3, e]; ring) (by rw [b1, b3, e]; ring)
  · rcases signs p1 p2 p3 p4 (hc 2) (hc 1) y1 y2 y3 y4 with ⟨t, b1, b2, b3, -⟩ | ⟨t, b1, b2, b3, b4, b5⟩ | ⟨t, b1, b2, b3, b4, b5⟩
    · exact (flat 1 (by decide) t b1 b2 b3).elim
    · have := hc 2
      have e : L (pt 1 1 1) 2 = L (pt (-1) (-1) 1) 2 := by linarith
      exact fin (by linarith) e (by rw [a1, a3, e]; ring) (by rw [b1, b3, e]; ring)
    · have := (para _ _ _ _ s t p1 p4 a1 b1 a4 b4).1
      norm_num at this

lemma sq_not_cocompact : ¬ Cocompact sq := by
  rintro ⟨K, hK, hKC, hKL⟩
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hth⟩ := hK.exists_cthickening_subset_open isOpen_interior hKC
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let η := min (1 / 2) (δ / (2 * R))
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ δ / (2 * R) := min_le_right _ _
  have hx : pt (1 - η) 0 1 ∈ interior (sq : Set V3) := sq_int (by
    simp only [pt, Matrix.cons_val]
    change |1 - η| < 1
    rw [abs_lt]; constructor <;> linarith) (by simp [pt])
  obtain ⟨L, hL, hLx⟩ := hKL _ hx
  obtain ⟨l, hl, h1, h2⟩ := aut_sq L hL
  have hlR : l ≤ R := by
    have h3 := h1 (pt (1 - η) 0 1)
    have h4 : pt (1 - η) 0 1 2 = 1 := rfl
    rw [h4, mul_one] at h3
    have h5 := PiLp.norm_apply_le (L (pt (1 - η) 0 1)) 2
    rw [h3, Real.norm_of_nonneg hl.le] at h5
    exact h5.trans ((hR₀ _ hLx).trans (le_max_left _ _))
  have h3 : L (pt (1 - η) 0 1) - δ • pt 0 0 1 ∈ sq := interior_subset (hth (Metric.mem_cthickening_of_dist_le _ _ δ K hLx (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le]
    have : ‖pt 0 0 1‖ = 1 := by simp [pt, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [this, mul_one])))
  obtain ⟨w, hw, hw'⟩ := (show L '' (sq : Set V3) = sq from hL).superset h3
  have h4 : w = pt (1 - η) 0 1 - (δ / l) • pt 0 0 1 := by
    refine L.injective (hw'.trans ?_)
    rw [map_sub, map_smul, h2, smul_smul, div_mul_cancel₀ _ hl.ne']
  have h5 := ((mem_sq w).mp hw).1
  rw [h4] at h5
  simp [pt] at h5
  have h6 := (le_abs_self _).trans h5
  have h7 : δ / R ≤ δ / l := by gcongr
  have h8 : δ / (2 * R) = δ / R / 2 := by field_simp
  have h9 : 0 < δ / R := by positivity
  linarith
end square


section count

/-- Among finitely many vectors there are `D` ones that give all the others with coefficients in `[-1, 1]`. -/
lemma select {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite V] (w : V → F) (S : Set V)
    {D : ℕ} (hD : Module.finrank ℝ F ≤ D) : ∃ p : Fin D → Option V, (∀ j v, p j = some v → v ∈ S) ∧
      ∀ v ∈ S, ∃ t : Fin D → ℝ, (∀ j, |t j| ≤ 1) ∧ w v = ∑ j, t j • (p j).elim 0 w := by
  classical
  let G := Submodule.span ℝ (w '' S)
  let P : Set G := ((↑) : G → F) ⁻¹' (w '' S)
  have hPf : P.Finite := (Set.toFinite (w '' S)).preimage Subtype.val_injective.injOn
  obtain ⟨y, hy, hyt⟩ := good_basis hPf.isCompact Submodule.span_span_coe_preimage
  have hm : Module.finrank ℝ G ≤ D := (Submodule.finrank_le G).trans hD
  choose vi hvi hvw using fun i => hy i
  refine ⟨fun j => if h : j.1 < Module.finrank ℝ G then some (vi ⟨j, h⟩) else none, fun j v h => ?_, fun v hv => ?_⟩
  · by_cases hj : j.1 < Module.finrank ℝ G
    · simp only [dif_pos hj, Option.some.injEq] at h
      exact h ▸ hvi _
    · simp [dif_neg hj] at h
  · obtain ⟨t, ht, hz⟩ := hyt ⟨w v, Submodule.subset_span ⟨v, hv, rfl⟩⟩ ⟨v, hv, rfl⟩
    refine ⟨fun j => if h : j.1 < Module.finrank ℝ G then t ⟨j, h⟩ else 0, fun j => ?_, ?_⟩
    · by_cases hj : j.1 < Module.finrank ℝ G
      · simpa only [dif_pos hj] using ht _
      · simp [dif_neg hj]
    · have h1 := congrArg (fun z : G => (z : F)) hz
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      rw [h1]
      refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _ (fun j hj => ?_) fun i => ?_
      · have : ¬ j.1 < Module.finrank ℝ G := fun h => hj ⟨⟨j, h⟩, rfl⟩
        simp [dif_neg this]
      · have : (Fin.castLE hm i).1 < Module.finrank ℝ G := i.2
        simp only [dif_pos this, Option.elim]
        rw [hvw]
        rfl

/-- The coefficients of the inequality saying that x differs from v in at least one place. -/
noncomputable def uu {d : ℕ} (v : Fin d → Bool) (i : Fin d) : ℝ := if v i then -1 else 1

/-- The constant term. -/
noncomputable def tt {d : ℕ} (v : Fin d → Bool) : ℝ := ∑ i, (if v i then 1 else 0) - 1

/-- The slack. -/
noncomputable def sl {d : ℕ} (v x : Fin d → Bool) : ℝ := ∑ i, uu v i * vertex x i + tt v

lemma sl_eq {d : ℕ} (v x : Fin d → Bool) : sl v x = ∑ i, (if v i = x i then (0 : ℝ) else 1) - 1 := by
  unfold sl tt uu vertex
  rw [← add_sub_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> cases x i <;> simp

lemma sl_self {d : ℕ} (v : Fin d → Bool) : sl v v = -1 := by simp [sl_eq]

lemma sl_nonneg {d : ℕ} {v x : Fin d → Bool} (h : v ≠ x) : 0 ≤ sl v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [sl_eq, sub_nonneg]
  calc (1 : ℝ) = if v i = x i then (0 : ℝ) else 1 := by simp [hi]
    _ ≤ _ := Finset.single_le_sum (f := fun i => if v i = x i then (0 : ℝ) else 1)
      (fun i _ => by positivity) (Finset.mem_univ i)

lemma sl_le {d : ℕ} (v x : Fin d → Bool) : sl v x ≤ d := by
  have : ∑ i, (if v i = x i then (0 : ℝ) else 1) ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
  rw [sl_eq]
  simp at this ⊢
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : ProperCone ℝ E}

lemma short_factors {c : ℝ} (hc : Normalizable C c) {d : ℕ} (hd : 0 < d) {X : Set (Fin d → Bool)} (hX : HasExtension C X) :
    ∃ a b : (Fin d → Bool) → E, (∀ x ∈ X, ‖a x‖ ≤ |c| * √d) ∧ (∀ x ∈ X, a x ∈ C) ∧
      (∀ v ∉ X, ‖b v‖ ≤ |c| * √d) ∧ (∀ v ∉ X, b v ∈ dual C) ∧ ∀ x ∈ X, ∀ v ∉ X, ⟪a x, b v⟫ = sl v x := by
  obtain ⟨a, b, ha, hb⟩ := hX
  have hne : ∀ x ∈ X, ∀ v ∉ X, v ≠ x := fun x hx v hv h => hv (h ▸ hx)
  have hb' : ∀ v ∉ X, b (uu v, tt v) ∈ dual C ∧ ∀ x ∈ X, ⟪a x, b (uu v, tt v)⟫ = sl v x := fun v hv =>
    hb (uu v) (tt v) fun x hx => sl_nonneg (hne x hx v hv)
  obtain ⟨g, q, -, -, h1, h2, h3⟩ := hc d (a '' X) ((fun v => b (uu v, tt v)) '' Xᶜ) (by exact_mod_cast hd)
    (Set.toFinite _).isCompact (Set.toFinite _).isCompact (by rintro _ ⟨x, hx, rfl⟩; exact ha x hx)
    (by rintro _ ⟨v, hv, rfl⟩; exact (hb' v hv).1)
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨v, hv, rfl⟩; rw [(hb' v hv).2 x hx]; exact sl_le v x)
  have hc' : c * √d ≤ |c| * √d := mul_le_mul_of_nonneg_right (le_abs_self c) (Real.sqrt_nonneg _)
  exact ⟨fun x => g (a x), fun v => q (b (uu v, tt v)), fun x hx => (h2 _ ⟨x, hx, rfl⟩).2.trans hc', fun x hx => (h2 _ ⟨x, hx, rfl⟩).1,
    fun v hv => (h3 _ ⟨v, hv, rfl⟩).2.trans hc', fun v hv => (h3 _ ⟨v, hv, rfl⟩).1,
    fun x hx v hv => (h1 _ ⟨x, hx, rfl⟩ _ ⟨v, hv, rfl⟩).trans ((hb' v hv).2 x hx)⟩

variable [FiniteDimensional ℝ E]

/-- The cell of a grid in which a vector lies. -/
noncomputable def code (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : ℕ) (r : ℝ) (z : E) :
    Fin (Module.finrank ℝ E) → Fin (2 * N + 1) :=
  fun i => Fin.ofNat (2 * N + 1) (⌊(stdOrthonormalBasis ℝ E).repr z i * N / r⌋ + N).toNat

lemma coord_le (z : E) (i : Fin (Module.finrank ℝ E)) : |(stdOrthonormalBasis ℝ E).repr z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le ((stdOrthonormalBasis ℝ E).repr z) i
  rwa [LinearIsometryEquiv.norm_map] at this

lemma norm_le_coord (z : E) : ‖z‖ ≤ ∑ i, |(stdOrthonormalBasis ℝ E).repr z i| := by
  conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, (stdOrthonormalBasis ℝ E).norm_eq_one, mul_one]
  rfl

lemma code_close {N : ℕ} {r : ℝ} (hr : 0 < r) (hN : 0 < N) {z z' : E} (hz : ‖z‖ ≤ r) (hz' : ‖z'‖ ≤ r)
    (h : code E N r z = code E N r z') : ‖z - z'‖ ≤ Module.finrank ℝ E * (r / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have range : ∀ z : E, ‖z‖ ≤ r → ∀ i, 0 ≤ ⌊(stdOrthonormalBasis ℝ E).repr z i * N / r⌋ + N ∧
      ⌊(stdOrthonormalBasis ℝ E).repr z i * N / r⌋ + N ≤ 2 * N := by
    intro z hz i
    have h1 := abs_le.mp ((coord_le z i).trans hz)
    have h2 : (stdOrthonormalBasis ℝ E).repr z i * N / r ≤ N := by
      rw [div_le_iff₀ hr]; nlinarith
    have h3 : (-(N : ℤ) : ℝ) ≤ (stdOrthonormalBasis ℝ E).repr z i * N / r := by
      rw [le_div_iff₀ hr]; push_cast; nlinarith
    have h4 : -(N : ℤ) ≤ ⌊(stdOrthonormalBasis ℝ E).repr z i * N / r⌋ := Int.le_floor.mpr (by exact_mod_cast h3)
    have h5 : ⌊(stdOrthonormalBasis ℝ E).repr z i * N / r⌋ ≤ (N : ℤ) := by
      have := (Int.floor_le ((stdOrthonormalBasis ℝ E).repr z i * N / r)).trans h2
      exact (Int.cast_le (R := ℝ)).mp (by push_cast; exact this)
    constructor <;> omega
  refine (norm_le_coord _).trans ?_
  have : ∀ i, |(stdOrthonormalBasis ℝ E).repr (z - z') i| ≤ r / N := by
    intro i
    have h1 := congrArg Fin.val (congrFun h i)
    simp only [code, Fin.val_ofNat] at h1
    have r1 := range z hz i
    have r2 := range z' hz' i
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    have h2 : ⌊(stdOrthonormalBasis ℝ E).repr z i * N / r⌋ = ⌊(stdOrthonormalBasis ℝ E).repr z' i * N / r⌋ := by omega
    have h3 := (Int.abs_sub_lt_one_of_floor_eq_floor h2).le
    rw [← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hr, abs_of_pos hN', div_le_one hr] at h3
    rw [map_sub, le_div_iff₀ hN']
    exact h3
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  simp

theorem count_bound {c : ℝ} (hc : Normalizable C c) (d : ℕ) (hX : ∀ X : Set (Fin d → Bool), HasExtension C X) :
    2 ^ 2 ^ d ≤ (2 ^ d * (2 * ⌈4 * Module.finrank ℝ E * d * c ^ 2 * (Module.finrank ℝ E + d + 1)⌉₊ + 1) ^
          Module.finrank ℝ E + 1) ^ (Module.finrank ℝ E + d + 1) := by
  classical
  set n := Module.finrank ℝ E with hn
  set N := ⌈4 * (n : ℝ) * d * c ^ 2 * (n + d + 1)⌉₊ with hN
  have hbase : 2 ≤ 2 ^ d * (2 * N + 1) ^ n + 1 := by
    have : 0 < 2 ^ d * (2 * N + 1) ^ n := by positivity
    omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · calc 2 ^ 2 ^ 0 = 2 ^ 1 := rfl
      _ ≤ (2 ^ 0 * (2 * N + 1) ^ n + 1) ^ 1 := Nat.pow_le_pow_left hbase 1
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let r := |c| * √d
  have hr : 0 ≤ r := by positivity
  have hrr : r * r = c ^ 2 * d := by
    have h1 := Real.mul_self_sqrt hd'.le
    have h2 := abs_mul_abs_self c
    calc r * r = (|c| * |c|) * (√d * √d) := by ring
      _ = _ := by rw [h1, h2]; ring
  choose a b ha haC hb hbC hab using fun X => short_factors hc hd (hX X)
  let row : Set (Fin d → Bool) → (Fin d → Bool) → E × (Fin d → ℝ) × ℝ := fun X v => (b X v, uu v, tt v)
  have hfin : Module.finrank ℝ (E × (Fin d → ℝ) × ℝ) ≤ n + d + 1 := by
    simp [Module.finrank_prod, hn, add_assoc]
  choose p hp hpt using fun X : Set (Fin d → Bool) => select (row X) Xᶜ hfin
  let data : Set (Fin d → Bool) → Fin (n + d + 1) → Option ((Fin d → Bool) × (Fin n → Fin (2 * N + 1))) := fun X j =>
    (p X j).map fun v => (v, code E N r (b X v))
  have close : ∀ z z' : E, ‖z‖ ≤ r → ‖z'‖ ≤ r → code E N r z = code E N r z' → (n + d + 1) * (r * ‖z' - z‖) ≤ 1 / 2 := by
    intro z z' hz hz' h
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    rcases Nat.eq_zero_or_pos n with h1 | h1
    · haveI := Module.finrank_zero_iff.mp (hn ▸ h1)
      rw [Subsingleton.elim z' z]; simp
    have h1' : (0 : ℝ) < n := by exact_mod_cast h1
    have h2 : 4 * n * (r * r) * (n + d + 1) ≤ N := by
      refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
      rw [hrr]; ring
    have h3 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h2
    have h4 := code_close h0 (by exact_mod_cast h3) hz' hz h.symm
    rw [← hn] at h4
    calc (n + d + 1) * (r * ‖z' - z‖) ≤ (n + d + 1) * (r * (n * (r / N))) := by gcongr
      _ = (4 * n * (r * r) * (n + d + 1)) / N / 4 := by field_simp
      _ ≤ 1 / 4 := by gcongr; rw [div_le_one h3]; exact h2
      _ ≤ 1 / 2 := by norm_num
  have sub : ∀ X X', data X = data X' → X ⊆ X' := by
    intro X X' h x hx
    by_contra hx'
    obtain ⟨t, ht, hrow⟩ := hpt X' x hx'
    let Λ : E × (Fin d → ℝ) × ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun z => ⟪a X x, z.1⟫ - (∑ i, z.2.1 i * vertex x i + z.2.2)
        map_add' := fun z z' => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right, add_mul, Finset.sum_add_distrib]; ring
        map_smul' := fun s z => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, inner_smul_right, smul_eq_mul, RingHom.id_apply, mul_assoc,
            ← Finset.mul_sum]
          ring }
    have hΛ : ∀ v, Λ (row X' v) = ⟪a X x, b X' v⟫ - sl v x := fun v => rfl
    have h1 : 1 ≤ Λ (row X' x) := by
      rw [hΛ, sl_self]
      have := hbC X' x hx' _ (haC X x hx)
      linarith
    have h2 : ∀ j, |Λ ((p X' j).elim 0 (row X'))| ≤ 1 / (2 * (n + d + 1)) := by
      intro j
      rcases hpj : p X' j with _ | v
      · simp only [Option.elim, map_zero, abs_zero]; positivity
      · have h3 : data X j = data X' j := congrFun h j
        simp only [data, hpj, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at h3
        obtain ⟨v', h4, rfl, h5⟩ := h3
        have m1 := hp X j v' h4
        have m2 := hp X' j v' hpj
        simp only [Option.elim]
        rw [hΛ, ← hab X x hx v' m1, ← inner_sub_right, le_div_iff₀ (by positivity)]
        have h6 := close _ _ (hb X v' m1) (hb X' v' m2) h5
        have h7 := (abs_real_inner_le_norm (a X x) (b X' v' - b X v')).trans
          (mul_le_mul_of_nonneg_right (ha X x hx) (norm_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ n + d + 1 by positivity)]
    have h3 : Λ (row X' x) ≤ 1 / 2 := by
      rw [hrow, map_sum]
      refine (Finset.sum_le_sum (g := fun _ => 1 / (2 * ((n : ℝ) + d + 1))) fun j _ => ?_).trans ?_
      · rw [map_smul, smul_eq_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ht j)).trans (h2 j)
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        exact le_rfl
    linarith
  have inj : Function.Injective data := fun X X' h => Set.Subset.antisymm (sub X X' h) (sub X' X h.symm)
  have := Fintype.card_le_of_injective data inj
  simpa [Fintype.card_option, Fintype.card_prod, Fintype.card_set] using this
end count


section last

lemma poly_lt (k : ℕ) : ∀ᶠ d : ℕ in Filter.atTop, (12 * k + 27) * d ^ (2 * k + 2) < 2 ^ d := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (2 * k + 2) (r := (2 : ℝ)) (by norm_num)
  have hp : (0 : ℝ) < 1 / (12 * k + 27) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hp)] with d hd
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hd
  have : ((12 * k + 27) * d ^ (2 * k + 2) : ℝ) < 2 ^ d := by linarith
  exact_mod_cast this

lemma grid_bound {k d n : ℕ} {c : ℝ} (hd : 1 ≤ d) (hn : n ≤ d ^ k) (hc : |c| ≤ (d : ℝ) ^ k) :
    ⌈4 * (n : ℝ) * d * c ^ 2 * (n + d + 1)⌉₊ ≤ 12 * d ^ (4 * k + 2) := by
  refine Nat.ceil_le.mpr ?_
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (n : ℝ) ≤ (d : ℝ) ^ k := by exact_mod_cast hn
  have h1 : c ^ 2 ≤ ((d : ℝ) ^ k) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h2 : (n : ℝ) + d + 1 ≤ 3 * (d : ℝ) ^ (k + 1) := by
    have a1 : (d : ℝ) ^ k ≤ (d : ℝ) ^ (k + 1) := pow_le_pow_right₀ hd' (by omega)
    have a2 : (d : ℝ) ^ 1 ≤ (d : ℝ) ^ (k + 1) := pow_le_pow_right₀ hd' (by omega)
    have a3 : (1 : ℝ) ≤ (d : ℝ) ^ (k + 1) := one_le_pow₀ hd'
    linarith
  push_cast
  calc 4 * (n : ℝ) * d * c ^ 2 * (n + d + 1) ≤ 4 * (d : ℝ) ^ k * d * ((d : ℝ) ^ k) ^ 2 * (3 * (d : ℝ) ^ (k + 1)) := by gcongr
    _ = 12 * (d : ℝ) ^ (4 * k + 2) := by ring

lemma nat_bound {k d n N : ℕ} (hd : 1 ≤ d) (hn : n ≤ d ^ k) (hN : N ≤ 12 * d ^ (4 * k + 2))
    (h : 2 ^ 2 ^ d ≤ (2 ^ d * (2 * N + 1) ^ n + 1) ^ (n + d + 1)) : 2 ^ d ≤ (12 * k + 27) * d ^ (2 * k + 2) := by
  have h1 : 2 * N + 1 ≤ 2 ^ (5 + d * (4 * k + 2)) := by
    have a1 : d ^ (4 * k + 2) ≤ (2 ^ d) ^ (4 * k + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have a2 : 1 ≤ d ^ (4 * k + 2) := Nat.one_le_pow _ _ hd
    calc 2 * N + 1 ≤ 32 * d ^ (4 * k + 2) := by omega
      _ ≤ 2 ^ 5 * (2 ^ d) ^ (4 * k + 2) := by gcongr; norm_num
      _ = _ := by rw [← pow_mul 2 d, ← pow_add]
  let m := d + (5 + d * (4 * k + 2)) * n + 1
  have h2 : 2 ^ d * (2 * N + 1) ^ n + 1 ≤ 2 ^ m := by
    have a1 : (2 * N + 1) ^ n ≤ 2 ^ ((5 + d * (4 * k + 2)) * n) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left h1 n
    have a2 : 1 ≤ 2 ^ (d + (5 + d * (4 * k + 2)) * n) := Nat.one_le_two_pow
    calc 2 ^ d * (2 * N + 1) ^ n + 1 ≤ 2 ^ d * 2 ^ ((5 + d * (4 * k + 2)) * n) + 1 := by gcongr
      _ = 2 ^ (d + (5 + d * (4 * k + 2)) * n) + 1 := by rw [pow_add]
      _ ≤ 2 ^ m := by simp only [m]; rw [pow_succ _ (d + (5 + d * (4 * k + 2)) * n)]; omega
  have h3 : 2 ^ 2 ^ d ≤ 2 ^ (m * (n + d + 1)) := by
    rw [pow_mul]; exact h.trans (Nat.pow_le_pow_left h2 _)
  have h4 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3
  have b1 : d ^ k ≤ d ^ (k + 1) := Nat.pow_le_pow_right hd (by omega)
  have b2 : d ≤ d ^ (k + 1) := by
    calc d = d ^ 1 := (pow_one d).symm
      _ ≤ _ := Nat.pow_le_pow_right hd (by omega)
  have b3 : 1 ≤ d ^ (k + 1) := Nat.one_le_pow _ _ hd
  have h5 : m ≤ (4 * k + 9) * d ^ (k + 1) := by
    have : (5 + d * (4 * k + 2)) * n ≤ (d * (4 * k + 7)) * d ^ k := by
      refine Nat.mul_le_mul ?_ hn
      nlinarith
    have e : (d * (4 * k + 7)) * d ^ k = (4 * k + 7) * d ^ (k + 1) := by ring
    simp only [m]
    nlinarith
  have h6 : n + d + 1 ≤ 3 * d ^ (k + 1) := by omega
  calc 2 ^ d ≤ _ := h4
    _ ≤ (4 * k + 9) * d ^ (k + 1) * (3 * d ^ (k + 1)) := Nat.mul_le_mul h5 h6
    _ = _ := by ring

theorem poly_part (k : ℕ) : ∀ᶠ d : ℕ in Filter.atTop, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (C : ProperCone ℝ E), IsRegular C → Module.finrank ℝ E ≤ d ^ k → ∀ c : ℝ, |c| ≤ (d : ℝ) ^ k →
        Normalizable C c → ∃ X : Set (Fin d → Bool), ¬ HasExtension C X := by
  filter_upwards [poly_lt k, Filter.eventually_ge_atTop 1] with d h1 h2 E _ _ _ C _ hn c hc hN
  by_contra! h
  exact absurd (nat_bound h2 hn (grid_bound h2 hn hc) (count_bound hN d h)) (not_le.mpr h1)
end last

end OMA.CN


theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025_c2.main :=
  ⟨fun _ _ _ _ _ hC => ⟨fun _ hc Δ A B hΔ hA hB hAC hBC hAB => OMA.CN.normalize_aut hC hc Δ A B hΔ hA hB hAC hBC hAB,
      ⟨fun ⟨_, hc⟩ => OMA.CN.cocompact_of_normalizable hC hc, OMA.CN.normalizable_of_cocompact hC⟩,
      fun h => OMA.CN.normalizable_of_cocompact hC (OMA.CN.cocompact_of_homogeneous hC h), fun _ hc d hX => OMA.CN.count_bound hc d hX⟩,
    ⟨OMA.CN.sq, OMA.CN.mem_sq, OMA.CN.sq_regular, fun _ hc => OMA.CN.sq_not_cocompact (OMA.CN.cocompact_of_normalizable OMA.CN.sq_regular hc)⟩,
    OMA.CN.poly_part⟩
