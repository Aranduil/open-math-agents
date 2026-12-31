import OMAReductions.R_mo_318788_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_318788_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.S_mo_318788 Set Filter Topology
open scoped ContDiff

def graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : OpenPartialHomeomorph X Y) : Set (X × Y) :=
  {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}

theorem preconnected_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : Set E} (hWo : IsOpen W) (hWc : Convex ℝ W) {F : E → ℂ}
    (hF : AnalyticOnNhd ℂ F W) : IsPreconnected {z ∈ W | F z ≠ 0} := by
  apply isPreconnected_of_forall_pair
  rintro p ⟨hp, hFp⟩ q ⟨hq, hFq⟩
  let c : ℂ → E := fun z => p + z • (q - p)
  have hc : Continuous c := by fun_prop
  have hca : AnalyticOnNhd ℂ c univ := fun _ _ =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let V : Set ℂ := c ⁻¹' W
  have hVo : IsOpen V := hWo.preimage hc
  have hVc : Convex ℝ V := by
    intro x hx y hy a b ha hb hab
    have h := hWc hx hy ha hb hab
    have e : c (a • x + b • y) = a • c x + b • c y := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [c, Complex.real_smul]
      rw [← Complex.coe_smul, ← Complex.coe_smul]
      push_cast
      module
    show c _ ∈ W
    rw [e]; exact h
  have h0 : c 0 = p := by simp [c]
  have h1 : c 1 = q := by simp [c]
  have V0 : (0 : ℂ) ∈ V := by show c 0 ∈ W; rwa [h0]
  have V1 : (1 : ℂ) ∈ V := by show c 1 ∈ W; rwa [h1]
  have hφ : AnalyticOnNhd ℂ (F ∘ c) V := fun z hz => (hF _ hz).comp (hca z trivial)
  have hcod : (F ∘ c) ⁻¹' {0}ᶜ ∈ codiscreteWithin V :=
    hφ.preimage_zero_mem_codiscreteWithin (x := 0) (by simpa [h0] using hFp) V0
      ⟨⟨0, V0⟩, hVc.isPreconnected⟩
  have hZ : ({z | F (c z) = 0} ∩ V).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_of_codiscreteWithin
    exact mem_of_superset hcod fun z hz h2 => hz h2
  let g : ℝ → ℝ → ℂ := fun s t => (t : ℂ) + (s * (t * (1 - t)) : ℝ) * Complex.I
  have hg : Continuous (fun x : ℝ × ℝ => g x.1 x.2) := by fun_prop
  have hre : ∀ s t, (g s t).re = t := by intro s t; simp [g]
  have him : ∀ s t, (g s t).im = s * (t * (1 - t)) := by intro s t; simp [g]
  have hV : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, g s t ∈ V := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    apply (hVo.preimage hg).mem_nhds
    show g 0 t ∈ V
    have := hVc V0 V1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    simpa [g] using this
  obtain ⟨ε, hε, hεV⟩ := Metric.eventually_nhds_iff.1 hV
  let bad' : Set ℝ := (fun z : ℂ => z.im / (z.re * (1 - z.re))) '' ({z | F (c z) = 0} ∩ V)
  have hbad : bad'.Countable := hZ.image _
  obtain ⟨s, hs, hsb⟩ : ∃ s ∈ Ioo 0 ε, s ∉ bad' := by
    by_contra hcon
    push Not at hcon
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hε)) (hbad.mono hcon)
  have hsV := hεV (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
  refine ⟨(fun t => c (g s t)) '' Icc 0 1, ?_, ⟨0, by simp, by simp [g, h0]⟩,
    ⟨1, by simp, by simp [g, h1]⟩, isPreconnected_Icc.image _ (by fun_prop)⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨hsV t ht, fun hz => ?_⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; apply hFp; simpa [g, h0] using hz
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · subst h'; apply hFq; simpa [g, h1] using hz
  apply hsb
  refine ⟨g s t, ⟨hz, hsV t ht⟩, ?_⟩
  have : t * (1 - t) ≠ 0 := (mul_pos h (by linarith)).ne'
  simp only [hre, him]
  field_simp

theorem dense_ne_zero_of_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B) {φ : E → ℂ}
    (hφ : AnalyticOnNhd ℂ φ B) {w₁ : E} (hw₁ : w₁ ∈ B) (hφ₁ : φ w₁ ≠ 0) :
    B ⊆ closure {w ∈ B | φ w ≠ 0} := by
  intro u hu
  rw [Metric.mem_closure_iff]
  intro ε hε
  let c : ℂ → E := fun z => u + z • (w₁ - u)
  have hc : Continuous c := by fun_prop
  have hca : AnalyticOnNhd ℂ c univ := fun _ _ =>
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let V : Set ℂ := c ⁻¹' B
  have hVo : IsOpen V := hBo.preimage hc
  have hVc : Convex ℝ V := by
    intro x hx y hy a b ha hb hab
    have h := hBc hx hy ha hb hab
    have e : c (a • x + b • y) = a • c x + b • c y := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [c, Complex.real_smul]
      rw [← Complex.coe_smul, ← Complex.coe_smul]
      push_cast
      module
    show c _ ∈ B
    rw [e]; exact h
  have h0 : c 0 = u := by simp [c]
  have h1 : c 1 = w₁ := by simp [c]
  have V0 : (0 : ℂ) ∈ V := by show c 0 ∈ B; rwa [h0]
  have V1 : (1 : ℂ) ∈ V := by show c 1 ∈ B; rwa [h1]
  have hφc : AnalyticOnNhd ℂ (φ ∘ c) V := fun z hz => (hφ _ hz).comp (hca z trivial)
  have hnot : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), (φ ∘ c) z = 0 := by
    intro hev
    have hzero := hφc.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc.isPreconnected V0 hev V1
    exact hφ₁ (by simpa [h1] using hzero)
  have hne := (hφc 0 V0).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ V ∧ dist u (c z) < ε := by
    have hcont : ContinuousAt (fun z => dist u (c z)) 0 :=
      (continuous_const.dist hc).continuousAt
    have hd0 : dist u (c 0) < ε := by simpa [h0] using hε
    exact Filter.eventually_and.2 ⟨hVo.mem_nhds V0, hcont.eventually (gt_mem_nhds hd0)⟩
  obtain ⟨z, hzne, hzV, hzd⟩ := (hne.and (eventually_nhdsWithin_of_eventually_nhds hball)).exists
  exact ⟨c z, ⟨hzV, hzne⟩, hzd⟩

theorem isPreconnected_of_subset_closure {α : Type*} [TopologicalSpace α]
    {s t : Set α} (hs : IsPreconnected s) (hst : s ⊆ t) (hts : t ⊆ closure s) :
    IsPreconnected t := by
  intro u v hu hv htu htu_ne htv_ne
  have hsu_ne : (s ∩ u).Nonempty := by
    obtain ⟨x, hxt, hxu⟩ := htu_ne
    obtain ⟨y, hyu, hys⟩ := mem_closure_iff.1 (hts hxt) u hu hxu
    exact ⟨y, hys, hyu⟩
  have hsv_ne : (s ∩ v).Nonempty := by
    obtain ⟨x, hxt, hxv⟩ := htv_ne
    obtain ⟨y, hyv, hys⟩ := mem_closure_iff.1 (hts hxt) v hv hxv
    exact ⟨y, hys, hyv⟩
  exact (hs u v hu hv (hst.trans htu) hsu_ne hsv_ne).mono (inter_subset_inter_left _ hst)

theorem fibre_preconnected {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (K : ℕ → Set Y) (hK : Antitone K) (hc : ∀ n, IsPreconnected (K n)) :
    IsPreconnected (⋂ n, closure (K n)) := by
  have hcl : IsClosed (⋂ n, closure (K n)) := isClosed_iInter fun _ => isClosed_closure
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hcl]
  intro u v hu hv hsub hd
  obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ := normal_separation hu hv hd
  obtain ⟨n, hn⟩ : ∃ n, closure (K n) ⊆ U ∪ V := by
    apply exists_subset_nhds_of_isCompact' (V := fun n => closure (K n))
    · exact directed_of_isDirected_le fun i j h => closure_mono (hK h)
    · exact fun _ => isClosed_closure.isCompact
    · exact fun _ => isClosed_closure
    · intro x hx
      exact (hU.union hV).mem_nhds ((hsub hx).imp (@huU x) (@hvV x))
  rcases (hc n).closure.subset_or_subset hU hV hUV hn with h | h
  · left; intro x hx
    exact (hsub hx).resolve_right fun hxv =>
      hUV.le_bot ⟨h (mem_iInter.1 hx n), hvV hxv⟩
  · right; intro x hx
    exact (hsub hx).resolve_left fun hxu =>
      hUV.le_bot ⟨huU hxu, h (mem_iInter.1 hx n)⟩

theorem graph_fiber_preconnected {n m l : ℕ} {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (e : Charts X n m) (g : Charts Y n l) (f : OpenPartialHomeomorph X Y)
    (he : ComplexAtlas e) (hf : HolomorphicOffAnalyticSet e g f) (x : X) :
    IsPreconnected {y : Y | (x, y) ∈ closure (graph f)} := by
  obtain ⟨i, hxi⟩ := he.1 x
  let z₀ := e i x
  have hz₀t : z₀ ∈ (e i).target := (e i).map_source hxi
  obtain ⟨W, r, F, hWo, hz₀W, hWt, hF, hzero⟩ := (hf.2 i).1 z₀ hz₀t
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hWo z₀ hz₀W
  let rad : ℕ → ℝ := fun k => R / (k + 1 : ℝ)
  have hrad_pos : ∀ k, 0 < rad k := fun k => div_pos hR (by positivity)
  have hrad_le : ∀ k, rad k ≤ R := fun k =>
    div_le_self hR.le (by exact_mod_cast Nat.succ_pos k)
  let B : ℕ → Set (Cn n) := fun k => Metric.ball z₀ (rad k)
  have hBW : ∀ k, B k ⊆ W := fun k w hw =>
    hRW (Metric.ball_subset_ball (hrad_le k) hw)
  have hBt : ∀ k, B k ⊆ (e i).target := fun k => (hBW k).trans hWt
  let U : ℕ → Set X := fun k => ((e i).symm '' B k) ∩ f.source
  let K : ℕ → Set Y := fun k => f '' U k
  have hK_anti : Antitone K := by
    intro a b hab
    apply image_mono
    apply inter_subset_inter_left
    apply image_mono
    apply Metric.ball_subset_ball
    apply div_le_div_of_nonneg_left hR.le (by positivity)
    exact_mod_cast Nat.add_le_add_right hab 1
  have hC_pre : ∀ k, IsPreconnected {w ∈ B k | F w ≠ 0} := by
    intro k
    have hO : IsOpen ((e i).symm '' B k) :=
      (e i).symm.isOpen_image_of_subset_source Metric.isOpen_ball (hBt k)
    have hxO : x ∈ (e i).symm '' B k :=
      ⟨z₀, Metric.mem_ball_self (hrad_pos k), (e i).left_inv hxi⟩
    obtain ⟨a, ⟨w₁, hw₁B, rfl⟩, haf⟩ := hf.1.inter_open_nonempty _ hO ⟨x, hxO⟩
    have hFw₁ : F w₁ ≠ 0 := by
      intro h0
      exact ((hzero w₁ (hBW k hw₁B)).2 h0) haf
    obtain ⟨j, hj⟩ : ∃ j : Fin r, F w₁ j ≠ 0 := Function.ne_iff.1 hFw₁
    let φ : Cn n → ℂ := fun w => F w j
    have hφ_an : AnalyticOnNhd ℂ φ (B k) := by
      intro w hw
      have hFa : AnalyticAt ℂ F w :=
        ((hF w (hBW k hw)).contDiffAt (hWo.mem_nhds (hBW k hw))).analyticAt
      exact ((ContinuousLinearMap.proj (R := ℂ) j).analyticAt (F w)).comp hFa
    have hA_pre : IsPreconnected {w ∈ B k | φ w ≠ 0} :=
      preconnected_ne_zero Metric.isOpen_ball (convex_ball z₀ (rad k)) hφ_an
    have hsub1 : {w ∈ B k | φ w ≠ 0} ⊆ {w ∈ B k | F w ≠ 0} := by
      rintro w ⟨hwB, hφw⟩
      exact ⟨hwB, fun h0 => hφw (by simp [φ, h0])⟩
    have hsub2 : {w ∈ B k | F w ≠ 0} ⊆ closure {w ∈ B k | φ w ≠ 0} :=
      (sep_subset _ _).trans
        (dense_ne_zero_of_analytic Metric.isOpen_ball (convex_ball z₀ (rad k)) hφ_an hw₁B hj)
    exact isPreconnected_of_subset_closure hA_pre hsub1 hsub2
  have hU_eq : ∀ k, U k = (e i).symm '' {w ∈ B k | F w ≠ 0} := by
    intro k
    ext a
    constructor
    · rintro ⟨⟨w, hwB, rfl⟩, haf⟩
      refine ⟨w, ⟨hwB, ?_⟩, rfl⟩
      intro h0
      exact ((hzero w (hBW k hwB)).2 h0) haf
    · rintro ⟨w, ⟨hwB, hFw⟩, rfl⟩
      refine ⟨⟨w, hwB, rfl⟩, ?_⟩
      by_contra hnf
      exact hFw ((hzero w (hBW k hwB)).1 hnf)
  have hK_pre : ∀ k, IsPreconnected (K k) := by
    intro k
    have hUp : IsPreconnected (U k) := by
      rw [hU_eq k]
      exact (hC_pre k).image _ ((e i).symm.continuousOn.mono ((sep_subset _ _).trans (hBt k)))
    exact hUp.image _ (f.continuousOn.mono inter_subset_right)
  have hfib_eq : {y : Y | (x, y) ∈ closure (graph f)} = ⋂ k, closure (K k) := by
    ext y
    simp only [Set.mem_iInter]
    change (x, y) ∈ closure (graph f) ↔ _
    constructor
    · intro hxy k
      rw [mem_closure_iff]
      intro V hVo hyV
      have hOk : IsOpen ((e i).symm '' B k) :=
        (e i).symm.isOpen_image_of_subset_source Metric.isOpen_ball (hBt k)
      have hxk : x ∈ (e i).symm '' B k :=
        ⟨z₀, Metric.mem_ball_self (hrad_pos k), (e i).left_inv hxi⟩
      obtain ⟨⟨a, b⟩, habP, habG⟩ :=
        mem_closure_iff.1 hxy (((e i).symm '' B k) ×ˢ V) (hOk.prod hVo) ⟨hxk, hyV⟩
      exact ⟨b, habP.2, a, ⟨habP.1, habG.1⟩, habG.2⟩
    · intro hy
      rw [mem_closure_iff]
      intro N hNo hxyN
      obtain ⟨U_X, V_Y, hUX, hVY, hxUX, hyVY, hprod⟩ :=
        isOpen_prod_iff.1 hNo x y hxyN
      have hT_open : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U_X) :=
        (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hUX
      have hz₀T : z₀ ∈ (e i).target ∩ (e i).symm ⁻¹' U_X :=
        ⟨hz₀t, by simpa [z₀, (e i).left_inv hxi] using hxUX⟩
      obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 hT_open z₀ hz₀T
      obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
      have hrad_lt : rad k < δ := by
        dsimp [rad]
        rw [div_lt_iff₀ (by positivity)]
        have hk' := (div_lt_iff₀ hδ).1 hk
        linarith
      obtain ⟨b, hbV, a, ⟨⟨w, hwB, rfl⟩, haf⟩, rfl⟩ :=
        mem_closure_iff.1 (hy k) V_Y hVY hyVY
      have haUX : (e i).symm w ∈ U_X :=
        (hδT (Metric.ball_subset_ball hrad_lt.le hwB)).2
      exact ⟨((e i).symm w, f ((e i).symm w)), hprod ⟨haUX, hbV⟩, haf, rfl⟩
  rw [hfib_eq]
  exact fibre_preconnected K hK_anti hK_pre

end OMA.P_mo_318788_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_318788_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n m l X Y _ _ _ _ e g f he hf x
  exact OMA.P_mo_318788_R1_H2_R1_H1_R1_H1_R1_H1.graph_fiber_preconnected e g f he hf x
