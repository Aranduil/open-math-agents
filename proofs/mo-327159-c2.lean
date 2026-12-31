import OMAStatements.S_mo_327159_c2
import Mathlib

namespace Quad327159

open Topology OMA.S_mo_327159_c2

/-! Lifting maps from `S³` through covering maps -/

lemma fr : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
  rw [finrank_real_of_complex]; simp

lemma unit_ne (N : S3) : (N : EuclideanSpace ℂ (Fin 2)) ≠ 0 := ne_zero_of_mem_unit_sphere N

lemma fr3 (N : S3) : Module.finrank ℝ (ℝ ∙ (N : EuclideanSpace ℂ (Fin 2)))ᗮ = 3 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1) := ⟨fr⟩
  exact Submodule.finrank_orthogonal_span_singleton (unit_ne N)

noncomputable def stereo (N : S3) :
    ({N}ᶜ : Set S3) ≃ₜ (ℝ ∙ (N : EuclideanSpace ℂ (Fin 2)))ᗮ :=
  ((Homeomorph.setCongr (by simp)).trans
    (stereographic (norm_eq_of_mem_sphere N)).toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr (stereographic_target _)).trans (Homeomorph.Set.univ _))

lemma simply (N : S3) : SimplyConnectedSpace ({N}ᶜ : Set S3) :=
  have : ContractibleSpace ({N}ᶜ : Set S3) := (stereo N).contractibleSpace
  inferInstance

lemma precon (N : S3) : IsPreconnected ({N, -N}ᶜ : Set S3) := by
  have h1 : 1 < Module.rank ℝ (ℝ ∙ (N : EuclideanSpace ℂ (Fin 2)))ᗮ := by
    rw [← Module.finrank_eq_rank, fr3]; norm_num
  have h2 := (isPathConnected_compl_singleton_of_one_lt_rank h1 0).isConnected.isPreconnected
  have hN := norm_eq_of_mem_sphere N
  have h3 := h2.image (stereographic hN).symm
    (isOpenEmbedding_stereographic_symm hN).continuous.continuousOn
  convert h3 using 1
  have h0 : (stereographic hN).symm 0 = -N := by
    rw [← stereographic_apply_neg N]
    refine (stereographic hN).left_inv ?_
    rw [stereographic_source]
    exact fun h => ne_neg_of_mem_unit_sphere ℝ N (by simpa using h.symm)
  rw [Set.image_compl_eq_range_sdiff_image (isOpenEmbedding_stereographic_symm hN).injective,
    range_stereographic_symm hN, Set.image_singleton, h0]
  ext x
  simp

lemma lpc {U : Set S3} (hU : IsOpen U) : LocallyPathConnectedSpace U := by
  have : LocallyPathConnectedSpace S3 := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1) := ⟨fr⟩
    exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) S3
  exact hU.locallyPathConnectedSpace

lemma precS3 : PreconnectedSpace S3 := by
  have : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, fr]; norm_num
  exact Subtype.preconnectedSpace (isPreconnected_sphere this 0 1)

lemma avoid (x : S3) : ∃ N : S3, x ≠ N ∧ x ≠ -N := by
  have hx : (x : EuclideanSpace ℂ (Fin 2)) ≠ 0 := unit_ne x
  refine ⟨⟨Complex.I • (x : EuclideanSpace ℂ (Fin 2)), by simp [norm_smul]⟩, ?_, ?_⟩
  · intro h
    have h := congrArg Subtype.val h
    have h' : ((1 : ℂ) - Complex.I) • (x : EuclideanSpace ℂ (Fin 2)) = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.2 h
    rcases smul_eq_zero.1 h' with h' | h'
    · have := congrArg Complex.re h'; simp at this
    · exact hx h'
  · intro h
    have h := congrArg Subtype.val h
    have h' : ((1 : ℂ) + Complex.I) • (x : EuclideanSpace ℂ (Fin 2)) = 0 := by
      rw [add_smul, one_smul]; exact add_eq_zero_iff_eq_neg.2 h
    rcases smul_eq_zero.1 h' with h' | h'
    · have := congrArg Complex.re h'; simp at this
    · exact hx h'

/-- Every continuous map from `S³` lifts through every covering map. -/
lemma lift_sphere {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
    (hp : IsCoveringMap p) (f : S3 → B) (hf : Continuous f) (x : S3) (e : E) (he : p e = f x) :
    ∃ F : S3 → E, Continuous F ∧ F x = e ∧ ∀ s, p (F s) = f s := by
  classical
  obtain ⟨N, h1, h2⟩ := avoid x
  have key : ∀ M : S3, x ≠ M → ∃ F : S3 → E, ContinuousOn F {M}ᶜ ∧ F x = e ∧
      ∀ s, s ≠ M → p (F s) = f s := by
    intro M hM
    have := simply M
    have : LocallyPathConnectedSpace ({M}ᶜ : Set S3) := lpc isOpen_compl_singleton
    obtain ⟨F, ⟨hF1, hF2⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      (⟨fun s => f s.1, by fun_prop⟩ : C(({M}ᶜ : Set S3), B)) ⟨x, hM⟩ e he
    refine ⟨fun s => if h : s ≠ M then F ⟨s, h⟩ else e, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert F.continuous using 1
      ext ⟨s, hs⟩
      exact dif_pos hs
    · simp only [dif_pos hM]; exact hF1
    · intro s hs
      simp only [dif_pos hs]
      exact congrFun hF2 ⟨s, hs⟩
  obtain ⟨F, hF, hFx, hFp⟩ := key N h1
  obtain ⟨G, hG, hGx, hGp⟩ := key (-N) h2
  have agree : ∀ s, s ≠ N → s ≠ -N → F s = G s := by
    intro s hs hs'
    have : PreconnectedSpace ({N, -N}ᶜ : Set S3) := Subtype.preconnectedSpace (precon N)
    have := hp.eq_of_comp_eq (A := ({N, -N}ᶜ : Set S3)) (g₁ := fun s => F s.1)
      (g₂ := fun s => G s.1)
      (continuousOn_iff_continuous_domRestrict.1 (hF.mono (by intro y hy; simp at hy ⊢; exact hy.1)))
      (continuousOn_iff_continuous_domRestrict.1 (hG.mono (by intro y hy; simp at hy ⊢; exact hy.2)))
      (by
        ext ⟨y, hy⟩
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
        exact (hFp y hy.1).trans (hGp y hy.2).symm)
      ⟨x, by simp [h1, h2]⟩ (hFx.trans hGx.symm)
    exact congrFun this ⟨s, by simp [hs, hs']⟩
  have hNN : N ≠ -N := ne_neg_of_mem_unit_sphere ℝ N
  refine ⟨fun s => if s = N then G s else F s, ?_, by simp [h1, hFx], ?_⟩
  · rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = N
    · have : s ≠ -N := hs ▸ hNN
      refine (hG.continuousAt (isOpen_compl_singleton.mem_nhds this)).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds this] with y hy
      split_ifs with h
      · rfl
      · exact (agree y h hy).symm
    · refine (hF.continuousAt (isOpen_compl_singleton.mem_nhds hs)).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with y hy
      exact (if_neg hy).symm
  · intro s
    dsimp only
    split_ifs with h
    · exact hGp s (h ▸ hNN)
    · exact hFp s h

/-! Quotients of `S³` by roots of unity are covered by `S³` -/

/-- the group of `n`-th roots of unity inside the unit circle -/
noncomputable def mu (n : ℕ) : Subgroup (Metric.sphere (0 : ℂ) 1) := (powMonoidHom n).ker

lemma mem_mu {n : ℕ} {c : Metric.sphere (0 : ℂ) 1} : c ∈ mu n ↔ (c : ℂ) ^ n = 1 := by
  rw [mu, MonoidHom.mem_ker, powMonoidHom_apply, Subtype.ext_iff]
  simp

lemma cover (n : ℕ) (hn : n ≠ 0) {B : Type} [TopologicalSpace B] (f : S3 → B)
    (hf : IsQuotientMap f)
    (h : ∀ x y : S3, f x = f y ↔ ∃ c : ℂ, c ^ n = 1 ∧
      (x : EuclideanSpace ℂ (Fin 2)) = c • (y : EuclideanSpace ℂ (Fin 2))) :
    IsCoveringMap f := by
  have : Finite (mu n) := by
    have : NeZero n := ⟨hn⟩
    have hfin : Set.Finite {c : ℂ | c ^ n = 1} := by
      refine (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet.subset ?_
      intro c hc
      simpa [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)] using hc
    have := hfin.to_subtype
    refine Finite.of_injective (fun c : mu n => (⟨(c.1 : ℂ), mem_mu.1 c.2⟩ : {c : ℂ | c ^ n = 1})) ?_
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {c : ℂ | c ^ n = 1} => z.1) hab))
  have : IsCancelSMul (mu n) S3 := by
    refine isCancelSMul_iff_eq_one_of_smul_eq.2 ?_
    intro c x hc
    have h1 : (c.1 : ℂ) • (x : EuclideanSpace ℂ (Fin 2)) = x := congrArg Subtype.val hc
    have h2 : ((c.1 : ℂ) - 1) • (x : EuclideanSpace ℂ (Fin 2)) = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    have h3 := (smul_eq_zero.1 h2).resolve_right (unit_ne x)
    exact Subtype.ext (Subtype.ext (sub_eq_zero.1 h3))
  have : ContinuousConstSMul (mu n) S3 := ⟨fun c => continuous_const_smul (c.1)⟩
  refine (hf.isQuotientCoveringMap_of_properlyDiscontinuousSMul (G := mu n) ?_).isCoveringMap
  intro x y
  rw [h, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, hc, hxy⟩
    have hc1 : ‖c‖ = 1 := by
      have := congrArg norm hxy
      rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one] at this
      exact this.symm
    exact ⟨⟨⟨c, by simpa using hc1⟩, mem_mu.2 hc⟩, Subtype.ext hxy.symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.1, mem_mu.1 c.2, (congrArg Subtype.val hc).symm⟩

/-- The two quotients of `S³` by `μ₄` and by `±1` are not homeomorphic. -/
lemma not_homeo {L P : Type} [TopologicalSpace L] [TopologicalSpace P] (p : S3 → L) (q : S3 → P)
    (hp : IsQuotientMap p) (hq : IsQuotientMap q)
    (h4 : ∀ x y : S3, p x = p y ↔ ∃ c : ℂ, c ^ 4 = 1 ∧
      (x : EuclideanSpace ℂ (Fin 2)) = c • (y : EuclideanSpace ℂ (Fin 2)))
    (h2 : ∀ x y : S3, q x = q y ↔ ∃ c : ℂ, c ^ 2 = 1 ∧
      (x : EuclideanSpace ℂ (Fin 2)) = c • (y : EuclideanSpace ℂ (Fin 2)))
    (h : L ≃ₜ P) : False := by
  have cp := cover 4 (by norm_num) p hp h4
  have cq := cover 2 (by norm_num) q hq h2
  let s : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨t, ht⟩ := hq.surjective (h (p s))
  obtain ⟨G, hG, hGs, hGp⟩ := lift_sphere cq (fun x => h (p x)) (h.continuous.comp hp.continuous) s t ht
  obtain ⟨F, hF, hFt, hFp⟩ := lift_sphere cp (fun x => h.symm (q x))
    (h.symm.continuous.comp hq.continuous) t s (by simp [ht])
  have := precS3
  have hid : F ∘ G = id := cp.eq_of_comp_eq (hF.comp hG) continuous_id
    (by ext x; simp [hFp, hGp]) s (by simp [hGs, hFt])
  have hinj : Function.Injective G := Function.LeftInverse.injective (g := F) (congrFun hid)
  have hs := unit_ne s
  let s1 : S3 := ⟨Complex.I • (s : EuclideanSpace ℂ (Fin 2)), by simp [norm_smul]⟩
  have e1 : p s1 = p s := (h4 _ _).2 ⟨Complex.I, Complex.I_pow_four, rfl⟩
  have e2 : p (-s) = p s := (h4 _ _).2 ⟨-1, by norm_num, by simp⟩
  have d1 : q (G s1) = q (G s) := by rw [hGp, hGp, e1]
  have d2 : q (G (-s)) = q (G s) := by rw [hGp, hGp, e2]
  obtain ⟨c, hc, hc'⟩ := (h2 _ _).1 d1
  obtain ⟨d, hd, hd'⟩ := (h2 _ _).1 d2
  have n1 : s1 ≠ s := by
    intro hh
    have h' : (Complex.I - 1) • (s : EuclideanSpace ℂ (Fin 2)) = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.2 (congrArg Subtype.val hh)
    rcases smul_eq_zero.1 h' with h' | h'
    · have := congrArg Complex.re h'; simp at this
    · exact hs h'
  have n2 : -s ≠ s := (ne_neg_of_mem_unit_sphere ℝ s).symm
  have n3 : s1 ≠ -s := by
    intro hh
    have h' : (Complex.I + 1) • (s : EuclideanSpace ℂ (Fin 2)) = 0 := by
      rw [add_smul, one_smul]; exact add_eq_zero_iff_eq_neg.2 (congrArg Subtype.val hh)
    rcases smul_eq_zero.1 h' with h' | h'
    · have := congrArg Complex.re h'; simp at this
    · exact hs h'
  rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans (one_pow 2).symm)) with rfl | rfl
  · exact n1 (hinj (Subtype.ext (by simpa using hc')))
  rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (hd.trans (one_pow 2).symm)) with rfl | rfl
  · exact n2 (hinj (Subtype.ext (by simpa using hd')))
  · exact n3 (hinj (Subtype.ext (hc'.trans hd'.symm)))

/-! Topology of real projective space -/

lemma mk_continuous (n : ℕ) :
    Continuous (fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} => (Projectivization.mk ℝ v.1 v.2 : RP n)) :=
  continuous_quotient_mk'

lemma sum_sq_pos {n : ℕ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) : 0 < ∑ k, v k ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
    have : v i ≠ 0 := hi
    positivity⟩

/-- the projector onto a line -/
noncomputable def projMat (n : ℕ) : RP n → (Fin (n + 1) → Fin (n + 1) → ℝ) :=
  Quotient.lift (fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} =>
    fun i j => v.1 i * v.1 j / ∑ k, v.1 k ^ 2) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
      have hc : (c : ℝ) • b = a := hc
      have hc0 : (c : ℝ) ≠ 0 := c.ne_zero
      have hs := (sum_sq_pos hb).ne'
      funext i j
      subst hc
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      field_simp)

lemma projMat_continuous (n : ℕ) : Continuous (projMat n) := by
  refine Continuous.quotient_lift ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hc : ∀ i, Continuous fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} => v.1 i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  exact Continuous.div ((hc i).mul (hc j)) (continuous_finsetSum _ fun k _ => (hc k).pow 2)
    fun v => (sum_sq_pos v.2).ne'

lemma projMat_injective (n : ℕ) : Function.Injective (projMat n) := by
  intro p q
  induction p using Projectivization.ind with | _ a ha
  induction q using Projectivization.ind with | _ b hb
  intro h
  have h' : ∀ i j, a i * a j / ∑ k, a k ^ 2 = b i * b j / ∑ k, b k ^ 2 :=
    fun i j => congrFun (congrFun h i) j
  have hA := (sum_sq_pos ha).ne'
  have hB := (sum_sq_pos hb).ne'
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
  have hj : a j ≠ 0 := hj
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨(b j / ∑ k, b k ^ 2) * (∑ k, a k ^ 2) / a j, ?_⟩
  funext i
  have := h' i j
  rw [div_eq_div_iff hA hB] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith

lemma t2RP (n : ℕ) : T2Space (RP n) :=
  T2Space.of_injective_continuous (projMat_injective n) (projMat_continuous n)

/-! `ℝP³` as a quotient of `S³` -/

lemma normsq (s : S3) : (s.1 0).re ^ 2 + (s.1 0).im ^ 2 + (s.1 1).re ^ 2 + (s.1 1).im ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere s
  have h2 : ‖(s : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply] at h2
  linarith

def r4 (s : S3) : Fin 4 → ℝ := ![(s.1 0).re, (s.1 0).im, (s.1 1).re, (s.1 1).im]

lemma r4_ne (s : S3) : r4 s ≠ 0 := by
  intro h
  have h0 : (s.1 0).re = 0 := congrFun h 0
  have h1 : (s.1 0).im = 0 := congrFun h 1
  have h2 : (s.1 1).re = 0 := congrFun h 2
  have h3 : (s.1 1).im = 0 := congrFun h 3
  have := normsq s
  rw [h0, h1, h2, h3] at this
  norm_num at this

noncomputable def qP (s : S3) : RP 3 := Projectivization.mk ℝ (r4 s) (r4_ne s)

lemma coord_cont (i : Fin 2) : Continuous (fun s : S3 => s.1 i) := by fun_prop

lemma qP_cont : Continuous qP := by
  refine (mk_continuous 3).comp (f := fun s => (⟨r4 s, r4_ne s⟩ : {v : Fin 4 → ℝ // v ≠ 0}))
    (Continuous.subtype_mk ?_ _)
  refine continuous_pi fun i => ?_
  have := coord_cont 0
  have := coord_cont 1
  fin_cases i <;> simp [r4] <;> fun_prop

lemma mk_sphere (a b : ℂ) (h : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1) :
    ∃ s : S3, s.1 0 = a ∧ s.1 1 = b := by
  refine ⟨⟨WithLp.toLp 2 ![a, b], ?_⟩, rfl, rfl⟩
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  linarith

lemma ext_sphere {x y : S3} {c : ℂ} (h0 : x.1 0 = c * y.1 0) (h1 : x.1 1 = c * y.1 1) :
    (x : EuclideanSpace ℂ (Fin 2)) = c • (y : EuclideanSpace ℂ (Fin 2)) := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma qP_surj : Function.Surjective qP := by
  intro p
  induction p using Projectivization.ind with | _ v hv
  have hp := sum_sq_pos (n := 3) hv
  rw [Fin.sum_univ_four] at hp
  set S := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 with hS
  have hr := Real.sqrt_pos.2 hp
  have hr2 := Real.sq_sqrt hp.le
  set r := Real.sqrt S
  obtain ⟨s, h0, h1⟩ := mk_sphere ⟨v 0 / r, v 1 / r⟩ ⟨v 2 / r, v 3 / r⟩ (by
    simp only [div_pow, hr2, ← add_div]
    exact div_self hp.ne')
  refine ⟨s, ?_⟩
  rw [qP, Projectivization.mk_eq_mk_iff']
  refine ⟨r⁻¹, ?_⟩
  funext i
  fin_cases i <;> simp [r4, h0, h1, div_eq_inv_mul]

lemma qP_fib (x y : S3) : qP x = qP y ↔ ∃ c : ℂ, c ^ 2 = 1 ∧
    (x : EuclideanSpace ℂ (Fin 2)) = c • (y : EuclideanSpace ℂ (Fin 2)) := by
  rw [qP, qP, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨t, ht⟩
    have h0 : t * (y.1 0).re = (x.1 0).re := congrFun ht 0
    have h1 : t * (y.1 0).im = (x.1 0).im := congrFun ht 1
    have h2 : t * (y.1 1).re = (x.1 1).re := congrFun ht 2
    have h3 : t * (y.1 1).im = (x.1 1).im := congrFun ht 3
    have hx := normsq x
    have hy := normsq y
    rw [← h0, ← h1, ← h2, ← h3] at hx
    have ht2 : t ^ 2 = 1 := by linear_combination hx - t ^ 2 * hy
    refine ⟨(t : ℂ), by exact_mod_cast ht2, ext_sphere ?_ ?_⟩
    · apply Complex.ext <;> simp [h0, h1]
    · apply Complex.ext <;> simp [h2, h3]
  · rintro ⟨c, hc, h⟩
    have e0 : x.1 0 = c * y.1 0 := by rw [h]; rfl
    have e1 : x.1 1 = c * y.1 1 := by rw [h]; rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans (one_pow 2).symm) with rfl | rfl
    · exact ⟨1, by funext i; fin_cases i <;> simp [r4, e0, e1]⟩
    · exact ⟨-1, by funext i; fin_cases i <;> simp [r4, e0, e1]⟩

lemma qP_quot : IsQuotientMap qP :=
  have := t2RP 3
  qP_cont.isClosedMap.isQuotientMap qP_cont qP_surj

/-! The lens space maps onto the quadric intersections -/

def toR (z : Fin 3 → ℂ) : Fin 6 → ℝ :=
  ![(z 0).re, (z 0).im, (z 1).re, (z 1).im, (z 2).re, (z 2).im]

lemma toC_toR (z : Fin 3 → ℂ) : toC (toR z) = z := by
  funext i; fin_cases i <;> rfl

lemma toR_toC (x : Fin 6 → ℝ) : toR (toC x) = x := by
  funext i; fin_cases i <;> rfl

lemma toC_smul (t : ℝ) (x : Fin 6 → ℝ) : toC (t • x) = (t : ℂ) • toC x := by
  funext i; fin_cases i <;> apply Complex.ext <;> simp [toC]

lemma toC_ne {x : Fin 6 → ℝ} (hx : x ≠ 0) : toC x ≠ 0 := by
  intro h
  apply hx
  rw [← toR_toC x, h]
  funext i; fin_cases i <;> rfl

lemma toR_ne {z : Fin 3 → ℂ} (hz : z ≠ 0) : toR z ≠ 0 := by
  intro h
  apply hz
  rw [← toC_toR z, h]
  funext i; fin_cases i <;> rfl

lemma toR_cont : Continuous toR := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [toR] <;> fun_prop

/-- the Veronese vector `(a², b², ab)` -/
def ver (s : S3) : Fin 3 → ℂ := ![s.1 0 ^ 2, s.1 1 ^ 2, s.1 0 * s.1 1]

lemma ver_ne (s : S3) : ver s ≠ 0 := by
  intro h
  have h0 : s.1 0 ^ 2 = 0 := congrFun h 0
  have h1 : s.1 1 ^ 2 = 0 := congrFun h 1
  have := normsq s
  rw [pow_eq_zero_iff two_ne_zero] at h0 h1
  rw [h0, h1] at this
  norm_num at this

lemma ver_cont : Continuous ver := by
  refine continuous_pi fun i => ?_
  have := coord_cont 0
  have := coord_cont 1
  fin_cases i <;> simp [ver] <;> fun_prop

lemma normsq' (s : S3) : ‖s.1 0‖ ^ 2 + ‖s.1 1‖ ^ 2 = 1 := by
  have := normsq s
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  linarith

lemma ver_fib (x y : S3) : (∃ t : ℝ, (t : ℂ) • ver y = ver x) ↔ ∃ c : ℂ, c ^ 4 = 1 ∧
    (x : EuclideanSpace ℂ (Fin 2)) = c • (y : EuclideanSpace ℂ (Fin 2)) := by
  constructor
  · rintro ⟨t, ht⟩
    have h0 : (t : ℂ) * y.1 0 ^ 2 = x.1 0 ^ 2 := congrFun ht 0
    have h1 : (t : ℂ) * y.1 1 ^ 2 = x.1 1 ^ 2 := congrFun ht 1
    have h2 : (t : ℂ) * (y.1 0 * y.1 1) = x.1 0 * x.1 1 := congrFun ht 2
    have hx := normsq' x
    have hy := normsq' y
    have n0 := congrArg norm h0
    have n1 := congrArg norm h1
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real] at n0 n1
    have htn : ‖t‖ = 1 := by linear_combination hx + n0 + n1 - ‖t‖ * hy
    have ht2 : (t : ℂ) ^ 2 = 1 := by
      have : t ^ 2 = 1 := by rw [← sq_abs, ← Real.norm_eq_abs, htn, one_pow]
      exact_mod_cast this
    have ht0 : (t : ℂ) ≠ 0 := by rintro h; rw [h] at ht2; norm_num at ht2
    by_cases hy0 : y.1 0 = 0
    · have hy1 : y.1 1 ≠ 0 := by
        intro h; rw [hy0, h] at hy; norm_num at hy
      have hx0 : x.1 0 = 0 := by simpa [hy0] using h0.symm
      have hc : (x.1 1 / y.1 1) ^ 2 = t := by rw [div_pow, ← h1]; field_simp
      refine ⟨x.1 1 / y.1 1, ?_, ext_sphere ?_ ?_⟩
      · rw [show 4 = 2 * 2 from rfl, pow_mul, hc, ht2]
      · rw [hx0, hy0, mul_zero]
      · field_simp
    · have hc : (x.1 0 / y.1 0) ^ 2 = t := by rw [div_pow, ← h0]; field_simp
      have hx0 : x.1 0 ≠ 0 := by
        intro h; rw [h] at h0; simp [ht0, hy0] at h0
      refine ⟨x.1 0 / y.1 0, ?_, ext_sphere ?_ ?_⟩
      · rw [show 4 = 2 * 2 from rfl, pow_mul, hc, ht2]
      · field_simp
      · apply mul_left_cancel₀ hx0
        rw [← h2, ← hc]
        field_simp
  · rintro ⟨c, hc, h⟩
    have e0 : x.1 0 = c * y.1 0 := by rw [h]; rfl
    have e1 : x.1 1 = c * y.1 1 := by rw [h]; rfl
    have hc' : (c ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hc
    have : ∃ t : ℝ, (t : ℂ) = c ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc'.trans (one_pow 2).symm) with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
    obtain ⟨t, ht⟩ := this
    refine ⟨t, ?_⟩
    funext i
    fin_cases i <;> simp [ver, e0, e1, ht] <;> ring

lemma ver_surj (z : Fin 3 → ℂ) (hz : z ≠ 0) (h : z 0 * z 1 - z 2 ^ 2 = 0) :
    ∃ (s : S3) (t : ℝ), (t : ℂ) • z = ver s := by
  have : ∃ a b : ℂ, a ^ 2 = z 0 ∧ b ^ 2 = z 1 ∧ a * b = z 2 := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (z 0) two_pos
    replace ha := ha.symm
    by_cases ha0 : a = 0
    · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (z 1) two_pos
      have h0 : z 0 = 0 := by rw [ha, ha0]; norm_num
      have h2 : z 2 = 0 := by simpa [h0] using h
      exact ⟨a, b, ha.symm, hb, by rw [ha0, h2, zero_mul]⟩
    · refine ⟨a, z 2 / a, ha.symm, ?_, by field_simp⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 2 ha0), ← ha]
      linear_combination -h
  obtain ⟨a, b, ha, hb, hab⟩ := this
  have hpos : 0 < a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 := by
    by_contra hn
    have h1 : a = 0 := by apply Complex.ext <;> simp <;> nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]
    have h2 : b = 0 := by apply Complex.ext <;> simp <;> nlinarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]
    apply hz
    funext i
    fin_cases i
    · simp [← ha, h1]
    · simp [← hb, h2]
    · simp [← hab, h1]
  have hr := Real.sqrt_pos.2 hpos
  have hr2 := Real.sq_sqrt hpos.le
  set r := Real.sqrt (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2)
  obtain ⟨s, h0, h1⟩ := mk_sphere ((r⁻¹ : ℝ) * a) ((r⁻¹ : ℝ) * b) (by
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_pow, ← mul_add, inv_pow, hr2]
    exact inv_mul_cancel₀ hpos.ne')
  refine ⟨s, (r⁻¹) ^ 2, ?_⟩
  funext i
  fin_cases i <;> simp [ver, h0, h1, ← ha, ← hb, ← hab] <;> ring

lemma homog {e : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)} {Y : Set (RP 5)}
    (hY : ∀ x hx, (Projectivization.mk ℝ x hx : RP 5) ∈ Y ↔
      e (toC x) 0 * e (toC x) 1 - e (toC x) 2 ^ 2 = 0) :
    ∃ h : Lens41 ≃ₜ Y, ∀ s : S3, (h (Quotient.mk lensSetoid s) : RP 5) =
      Projectivization.mk ℝ (toR (e.symm (ver s)))
        (toR_ne (e.symm.map_ne_zero_iff.2 (ver_ne s))) := by
  let φ : S3 → Y := fun s => ⟨Projectivization.mk ℝ (toR (e.symm (ver s)))
        (toR_ne (e.symm.map_ne_zero_iff.2 (ver_ne s))), by
      rw [hY, toC_toR, e.apply_symm_apply]
      simp [ver]; ring⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    refine (mk_continuous 5).comp (f := fun s : S3 => (⟨toR (e.symm (ver s)),
      toR_ne (e.symm.map_ne_zero_iff.2 (ver_ne s))⟩ : {v : Fin 6 → ℝ // v ≠ 0}))
      (Continuous.subtype_mk ?_ _)
    have he : Continuous e.symm := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap
    exact toR_cont.comp (he.comp ver_cont)
  have hfib : ∀ x y : S3, φ x = φ y ↔ ∃ c : ℂ, c ^ 4 = 1 ∧
      (x : EuclideanSpace ℂ (Fin 2)) = c • (y : EuclideanSpace ℂ (Fin 2)) := by
    intro x y
    rw [← ver_fib, Subtype.ext_iff, Projectivization.mk_eq_mk_iff']
    refine exists_congr fun t => ?_
    constructor
    · intro h
      have := congrArg toC h
      rw [toC_smul, toC_toR, toC_toR, ← map_smul] at this
      exact e.symm.injective this
    · intro h
      rw [← toR_toC (t • _), toC_smul, toC_toR, ← map_smul, h]
  have hsurj : Function.Surjective φ := by
    rintro ⟨p, hp⟩
    induction p using Projectivization.ind with | _ x hx
    obtain ⟨s, t, hst⟩ := ver_surj _ (e.map_ne_zero_iff.2 (toC_ne hx)) ((hY x hx).1 hp)
    refine ⟨s, Subtype.ext ?_⟩
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨t, ?_⟩
    rw [← hst, map_smul, e.symm_apply_apply, ← toC_smul, toR_toC]
  let ψ : Lens41 → Y := Quotient.lift φ (by
    intro a b hab
    obtain ⟨c, hc, h⟩ := hab
    exact ((hfib b a).2 ⟨c, hc, h⟩).symm)
  have hψ : Continuous ψ := hφ.quotient_lift _
  have hbij : Function.Bijective ψ := by
    constructor
    · intro a b
      induction a using Quotient.ind with | _ a
      induction b using Quotient.ind with | _ b
      intro h
      obtain ⟨c, hc, h⟩ := (hfib b a).1 h.symm
      exact Quotient.sound ⟨c, hc, h⟩
    · intro y
      obtain ⟨s, hs⟩ := hsurj y
      exact ⟨Quotient.mk _ s, hs⟩
  have := t2RP 5
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hbij) hψ, fun s => rfl⟩

lemma lens_ne {Y : Type} [TopologicalSpace Y] (h : Lens41 ≃ₜ Y) : IsEmpty (Y ≃ₜ RP 3) :=
  ⟨fun g => not_homeo (Quotient.mk lensSetoid) qP isQuotientMap_quotient_mk' qP_quot
    (fun x y => by
      rw [eq_comm]
      exact Quotient.eq (r := lensSetoid)) qP_fib (h.trans g)⟩

lemma form_std (z : Fin 3 → ℂ) :
    ∑ j, ∑ k, z j * (!![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ) j k * z k
      = z 0 * z 1 - z 2 ^ 2 := by
  simp [Fin.sum_univ_three]
  ring

lemma mem_pair (A : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 6 → ℝ) (hx : x ≠ 0) :
    (Projectivization.mk ℝ x hx : RP 5) ∈ quadricPair A ↔
      ∑ j, ∑ k, toC x j * A j k * toC x k = 0 := by
  obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep ℝ x hx
  have ht : (t : ℝ) • x = (Projectivization.mk ℝ x hx).rep := ht
  have ht0 : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  rw [quadricPair, Set.mem_ofPred_eq, ← ht, toC_smul]
  have : ∑ j, ∑ k, (((t : ℝ) : ℂ) • toC x) j * A j k * (((t : ℝ) : ℂ) • toC x) k
      = ((t : ℝ) : ℂ) ^ 2 * ∑ j, ∑ k, toC x j * A j k * toC x k := by
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [this]
  constructor
  · rintro ⟨h1, h2⟩
    have : ((t : ℝ) : ℂ) ^ 2 * ∑ j, ∑ k, toC x j * A j k * toC x k = 0 := Complex.ext h1 h2
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 ht0)
  · intro h
    rw [h, mul_zero]
    exact ⟨rfl, rfl⟩

lemma X_eq : X = quadricPair !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, -1] := by
  ext p
  rw [X, quadricPair, Set.mem_ofPred_eq, Set.mem_ofPred_eq, form_std]
  simp only [toC, sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

lemma normal_form (A : Matrix (Fin 3) (Fin 3) ℂ) (hs : A.IsSymm) (hd : A.det ≠ 0) :
    ∃ e : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ), ∀ z,
      ∑ j, ∑ k, z j * A j k * z k = e z 0 * e z 1 - e z 2 ^ 2 := by
  have hform : ∀ (B : Matrix (Fin 3) (Fin 3) ℂ) (z : Fin 3 → ℂ),
      (LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' ℂ B)) z = ∑ j, ∑ k, z j * B j k * z k := by
    intro B z
    simp [Matrix.toLinearMap₂'_apply, mul_comm, mul_left_comm]
  have hsep : ∀ B : Matrix (Fin 3) (Fin 3) ℂ, B.IsSymm → B.det ≠ 0 →
      (QuadraticMap.associated (R := ℂ) 
        (LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' ℂ B))).SeparatingLeft := by
    intro B hB hB'
    rw [QuadraticMap.associated_left_inverse]
    · exact LinearMap.separatingLeft_toLinearMap₂'_iff_det_ne_zero.2 hB'
    · intro x y
      rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hB.eq, dotProduct_comm]
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_isAlgClosed _ _ (hsep A hs hd)
    (hsep !![0, 1 / 2, 0; 1 / 2, 0, 0; 0, 0, -1] (by
      ext i j; fin_cases i <;> fin_cases j <;> rfl) (by simp [Matrix.det_fin_three]))
  refine ⟨e.toLinearEquiv, fun z => ?_⟩
  rw [← hform, ← form_std, ← hform]
  exact (e.map_app z).symm

lemma final : type_of% @OMA.S_mo_327159_c2.main := by
  obtain ⟨h, hh⟩ := homog (e := LinearEquiv.refl ℂ _) (Y := X) (fun x hx => by
    rw [X_eq, mem_pair, form_std]; rfl)
  refine ⟨⟨h, fun s => ⟨toR_ne (ver_ne s), hh s⟩⟩, lens_ne h, ?_, X_eq, ?_⟩
  · intro A hs hd
    obtain ⟨e, he⟩ := normal_form A hs hd
    obtain ⟨g, -⟩ := homog (e := e) (Y := quadricPair A) (fun x hx => by rw [mem_pair, he])
    exact ⟨⟨g⟩, lens_ne g⟩
  · simp [Matrix.det_fin_three]
    norm_num

end Quad327159

theorem OMA.solution : type_of% @OMA.S_mo_327159_c2.main := Quad327159.final
