import OMAReductions.R_mo_318788_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_318788_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.S_mo_318788 Set Filter Topology AlgebraicTopology CategoryTheory
open scoped ContDiff

def graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : OpenPartialHomeomorph X Y) : Set (X × Y) :=
  {q : X × Y | q.1 ∈ f.source ∧ f q.1 = q.2}

def multiLocus {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : OpenPartialHomeomorph X Y) : Set X :=
  {x : X | ∃ y₁ y₂ : Y, y₁ ≠ y₂ ∧ (x, y₁) ∈ closure (graph f) ∧ (x, y₂) ∈ closure (graph f)}

def BoundedRemovableType : Prop :=
  ∀ {n r : ℕ} {W : Set (Cn n)}, IsOpen W → ∀ {z₀ : Cn n}, z₀ ∈ W →
    ∀ {Ψ : Cn n → Cn r}, ContDiffOn ℂ ω Ψ W → (¬ ∀ᶠ w in 𝓝 z₀, Ψ w = 0) →
    ∀ {F : Cn n → ℂ}, (∀ w ∈ W, Ψ w ≠ 0 → AnalyticAt ℂ F w) →
    ∀ {M : ℝ}, (∀ w ∈ W, Ψ w ≠ 0 → ‖F w‖ ≤ M) →
    ∃ Φ : Cn n → ℂ, AnalyticAt ℂ Φ z₀ ∧ ∀ᶠ w in 𝓝 z₀, Ψ w ≠ 0 → Φ w = F w

def HartogsCountableType : Prop :=
  ∀ {U S : Set (Cn 2)}, IsOpen U → IsOpen (U \ S) → S.Countable →
    ∀ {h : Cn 2 → ℂ}, AnalyticOnNhd ℂ h (U \ S) →
    ∃ H : Cn 2 → ℂ, AnalyticOnNhd ℂ H U ∧ EqOn H h (U \ S)

theorem graph_swap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : OpenPartialHomeomorph X Y) (x : X) (y : Y) :
    (y, x) ∈ closure (graph f.symm) ↔ (x, y) ∈ closure (graph f) := by
  have h : (Homeomorph.prodComm X Y) '' graph f = graph f.symm := by
    ext ⟨b, a⟩
    constructor
    · rintro ⟨⟨a', b'⟩, ⟨ha', hab⟩, h⟩
      change (b', a') = (b, a) at h
      cases h
      change f a = b at hab
      change b ∈ f.target ∧ f.symm b = a
      rw [← hab]
      exact ⟨f.map_source ha', f.left_inv ha'⟩
    · rintro ⟨hb, hba⟩
      change f.symm b = a at hba
      subst a
      exact ⟨(f.symm b, b), ⟨f.map_target hb, f.right_inv hb⟩, rfl⟩
  rw [← h, ← (Homeomorph.prodComm X Y).image_closure]
  constructor
  · rintro ⟨⟨a, b⟩, hm, he⟩
    change (b, a) = (y, x) at he
    cases he
    exact hm
  · intro hm
    exact ⟨(x, y), hm, rfl⟩

theorem graph_on_source {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : OpenPartialHomeomorph X Y) {x : X} {y : Y}
    (hx : x ∈ f.source) (h : (x, y) ∈ closure (graph f)) : f x = y := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hne
  have hf := f.continuousOn.continuousAt (f.open_source.mem_nhds hx)
  obtain ⟨W, hWsub, hW, hxW⟩ := mem_nhds_iff.mp
    (inter_mem (f.open_source.mem_nhds hx) (hf.preimage_mem_nhds (hU.mem_nhds hxU)))
  obtain ⟨⟨a, b⟩, hab, ⟨ha, he⟩⟩ := mem_closure_iff.mp h (W ×ˢ V) (hW.prod hV) ⟨hxW, hyV⟩
  exact (disjoint_left.mp hd) (hWsub hab.1).2 (he.symm ▸ hab.2)

theorem fiber_nonempty {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (f : OpenPartialHomeomorph X Y)
    (hd : Dense f.source) (x : X) : ∃ y : Y, (x, y) ∈ closure (graph f) := by
  have ht : f.source ⊆ Prod.fst '' closure (graph f) := fun a ha =>
    ⟨(a, f a), subset_closure ⟨ha, rfl⟩, rfl⟩
  have hh := closure_minimal ht (isClosedMap_fst_of_compactSpace _ isClosed_closure)
  obtain ⟨⟨x', y⟩, hp, rfl⟩ := hh (hd x)
  exact ⟨y, hp⟩

noncomputable def extFun {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (f : OpenPartialHomeomorph X Y)
    (hd : Dense f.source) (x : X) : Y :=
  Classical.choose (fiber_nonempty f hd x)

theorem extFun_mem_graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (f : OpenPartialHomeomorph X Y)
    (hd : Dense f.source) (x : X) : (x, extFun f hd x) ∈ closure (graph f) :=
  Classical.choose_spec (fiber_nonempty f hd x)

theorem fiber_unique_of_not_multi {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] {f : OpenPartialHomeomorph X Y}
    (hd : Dense f.source) {x : X} {y : Y} (hx : x ∉ multiLocus f)
    (hxy : (x, y) ∈ closure (graph f)) : y = extFun f hd x := by
  by_contra hne
  exact hx ⟨y, extFun f hd x, hne, hxy, extFun_mem_graph f hd x⟩

theorem not_multi_of_mem_source {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : OpenPartialHomeomorph X Y} {x : X} (hx : x ∈ f.source) :
    x ∉ multiLocus f := by
  rintro ⟨y₁, y₂, hne, h₁, h₂⟩
  exact hne ((graph_on_source f hx h₁).symm.trans (graph_on_source f hx h₂))

theorem extFun_eq_on_source {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [CompactSpace X] [CompactSpace Y] {f : OpenPartialHomeomorph X Y}
    (hd : Dense f.source) {x : X} (hx : x ∈ f.source) : extFun f hd x = f x :=
  (graph_on_source f hx (extFun_mem_graph f hd x)).symm

theorem det2_analytic {V : Set (Cn 2)} (hVo : IsOpen V) {Φ : Cn 2 → Cn 2}
    (hΦ : AnalyticOnNhd ℂ Φ V) :
    AnalyticOnNhd ℂ (fun z => LinearMap.det (fderiv ℂ Φ z).toLinearMap) V := by
  have hfd : AnalyticOnNhd ℂ (fderiv ℂ Φ) V := hΦ.fderiv_of_isOpen hVo
  let ev (j i : Fin 2) : (Cn 2 →L[ℂ] Cn 2) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.apply ℂ (Cn 2) (Pi.single j 1))
  have hdet_eq : ∀ L : Cn 2 →L[ℂ] Cn 2,
      LinearMap.det L.toLinearMap =
        ev 0 0 L * ev 1 1 L - ev 0 1 L * ev 1 0 L := by
    intro L
    let b := Pi.basisFun ℂ (Fin 2)
    rw [← LinearMap.det_toMatrix b L.toLinearMap, Matrix.det_fin_two]
    simp only [b, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, ev,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_coe]
    ring
  intro z hz
  have heq : (fun w => LinearMap.det (fderiv ℂ Φ w).toLinearMap) =
      fun w => ev 0 0 (fderiv ℂ Φ w) * ev 1 1 (fderiv ℂ Φ w) -
        ev 0 1 (fderiv ℂ Φ w) * ev 1 0 (fderiv ℂ Φ w) := by
    funext w; exact hdet_eq (fderiv ℂ Φ w)
  rw [heq]
  exact (((ev 0 0).analyticAt _ |>.comp (hfd z hz)).mul
    ((ev 1 1).analyticAt _ |>.comp (hfd z hz))).sub
    (((ev 0 1).analyticAt _ |>.comp (hfd z hz)).mul
      ((ev 1 0).analyticAt _ |>.comp (hfd z hz)))

theorem local_analytic_extension (hRem : BoundedRemovableType)
    {m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    {e : Charts X 2 m} {g : Charts Y 2 l} {f : OpenPartialHomeomorph X Y}
    (hf : HolomorphicOffAnalyticSet e g f)
    {x₀ : X} (hx₀S : x₀ ∉ multiLocus f)
    {i : Fin m} (hx₀ : x₀ ∈ (e i).source)
    {j : Fin l} (hy₀ : extFun f hf.1 x₀ ∈ (g j).source) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ (e i).source ∧ U ⊆ (multiLocus f)ᶜ ∧
      (∀ x ∈ U, extFun f hf.1 x ∈ (g j).source) ∧
      AnalyticOnNhd ℂ (g j ∘ extFun f hf.1 ∘ (e i).symm)
        ((e i).target ∩ (e i).symm ⁻¹' U) := by
  let z₀ := e i x₀
  have hz₀t : z₀ ∈ (e i).target := (e i).map_source hx₀
  let w₀ := g j (extFun f hf.1 x₀)
  have hw₀t : w₀ ∈ (g j).target := (g j).map_source hy₀
  obtain ⟨r₀, hr₀, hr₀t⟩ := Metric.isOpen_iff.1 (g j).open_target w₀ hw₀t
  let rw : ℝ := r₀ / 2
  have hrw : 0 < rw := half_pos hr₀
  have hcb_t : Metric.closedBall w₀ rw ⊆ (g j).target :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hr₀t
  have hb_t : Metric.ball w₀ rw ⊆ (g j).target := Metric.ball_subset_closedBall.trans hcb_t
  let W_Y : Set Y := (g j).symm '' Metric.ball w₀ rw
  have hWYo : IsOpen W_Y := (g j).symm.isOpen_image_of_subset_source Metric.isOpen_ball hb_t
  have hy₀W : extFun f hf.1 x₀ ∈ W_Y := ⟨w₀, Metric.mem_ball_self hrw, (g j).left_inv hy₀⟩
  have hWY_src : W_Y ⊆ (g j).source := by
    rintro _ ⟨w, hw, rfl⟩; exact (g j).map_target (hb_t hw)
  have hWY_ball : ∀ y ∈ W_Y, g j y ∈ Metric.ball w₀ rw := by
    rintro _ ⟨w, hw, rfl⟩; rwa [(g j).right_inv (hb_t hw)]
  let U₁ : Set X := (Prod.fst '' (closure (graph f) ∩ Prod.snd ⁻¹' W_Yᶜ))ᶜ
  have hU₁o : IsOpen U₁ :=
    (isClosedMap_fst_of_compactSpace _
      (isClosed_closure.inter (hWYo.isClosed_compl.preimage continuous_snd))).isOpen_compl
  have hx₀U₁ : x₀ ∈ U₁ := by
    rintro ⟨⟨a, b⟩, ⟨hab, hbW⟩, rfl⟩
    exact hbW (fiber_unique_of_not_multi hf.1 hx₀S hab ▸ hy₀W)
  have hU₁_fib : ∀ x ∈ U₁, ∀ y, (x, y) ∈ closure (graph f) → y ∈ W_Y := by
    intro x hx y hxy
    by_contra hyW
    exact hx ⟨(x, y), ⟨hxy, hyW⟩, rfl⟩
  obtain ⟨W_Z, r, Ψ, hWZo, hz₀WZ, hWZt, hΨ, hzero⟩ := (hf.2 i).1 z₀ hz₀t
  let W : Set (Cn 2) := W_Z ∩ ((e i).target ∩ (e i).symm ⁻¹' U₁)
  have hWo : IsOpen W :=
    hWZo.inter ((e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU₁o)
  have hz₀W : z₀ ∈ W := ⟨hz₀WZ, hz₀t, by simpa [z₀, (e i).left_inv hx₀] using hx₀U₁⟩
  have hne : ¬ ∀ᶠ w in 𝓝 z₀, Ψ w = 0 := by
    intro hev
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1
      (Filter.eventually_and.2 ⟨hWo.mem_nhds hz₀W, hev⟩)
    let B₀ := Metric.ball z₀ δ
    have hB₀t : B₀ ⊆ (e i).target := fun w hw => (hδ_sub hw).1.2.1
    have hO : IsOpen ((e i).symm '' B₀) :=
      (e i).symm.isOpen_image_of_subset_source Metric.isOpen_ball hB₀t
    obtain ⟨a, ⟨w, hwB₀, rfl⟩, haf⟩ :=
      hf.1.inter_open_nonempty _ hO ⟨x₀, z₀, Metric.mem_ball_self hδ, (e i).left_inv hx₀⟩
    exact ((hzero w (hδ_sub hwB₀).1.1).2 (hδ_sub hwB₀).2) haf
  let dom_fg : Set (Cn 2) :=
    (e i).target ∩ (e i).symm ⁻¹' (f.source ∩ f ⁻¹' (g j).source)
  have hdom_open : IsOpen dom_fg := by
    have hf_g : IsOpen (f.source ∩ f ⁻¹' (g j).source) :=
      f.continuousOn.isOpen_inter_preimage f.open_source (g j).open_source
    exact (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hf_g
  have hW_off_dom : ∀ w ∈ W, Ψ w ≠ 0 → w ∈ dom_fg ∧ f ((e i).symm w) ∈ W_Y := by
    intro w hw hΨw
    have haf : (e i).symm w ∈ f.source := by
      by_contra hnf
      exact hΨw ((hzero w hw.1).1 hnf)
    have hWY : f ((e i).symm w) ∈ W_Y :=
      hU₁_fib _ hw.2.2 _ (subset_closure ⟨haf, rfl⟩)
    exact ⟨⟨hw.2.1, haf, hWY_src hWY⟩, hWY⟩
  have hex_coord : ∀ c : Fin 2, ∃ Φc : Cn 2 → ℂ,
      AnalyticAt ℂ Φc z₀ ∧ ∀ᶠ w in 𝓝 z₀, Ψ w ≠ 0 → Φc w = (g j (f ((e i).symm w))) c := by
    intro c
    refine hRem hWo hz₀W (hΨ.mono inter_subset_left) hne (M := ‖w₀‖ + rw) ?_ ?_
    · intro w hw hΨw
      have hdm := (hW_off_dom w hw hΨw).1
      have han : AnalyticAt ℂ (g j ∘ f ∘ (e i).symm) w :=
        (((hf.2 i).2 j w hdm).contDiffAt (hdom_open.mem_nhds hdm)).analyticAt
      exact ((ContinuousLinearMap.proj (R := ℂ) c).analyticAt _).comp han
    · intro w hw hΨw
      have hball : g j (f ((e i).symm w)) ∈ Metric.ball w₀ rw :=
        hWY_ball _ (hW_off_dom w hw hΨw).2
      have hnorm : ‖g j (f ((e i).symm w))‖ ≤ ‖w₀‖ + rw := by
        have h1 : ‖g j (f ((e i).symm w)) - w₀‖ < rw := by
          simpa [Metric.mem_ball, dist_eq_norm] using hball
        linarith [norm_sub_rev (g j (f ((e i).symm w))) w₀,
          norm_le_norm_sub_add (g j (f ((e i).symm w))) w₀]
      exact (norm_le_pi_norm _ c).trans hnorm
  choose Φc hΦc_an hΦc_eq using hex_coord
  let Φ : Cn 2 → Cn 2 := fun w c => Φc c w
  have hΦ_an₀ : AnalyticAt ℂ Φ z₀ := analyticAt_pi_iff.2 hΦc_an
  have hΦ_eq_ev : ∀ᶠ w in 𝓝 z₀, Ψ w ≠ 0 → Φ w = g j (f ((e i).symm w)) := by
    filter_upwards [hΦc_eq 0, hΦc_eq 1] with w h0 h1 hΨw
    ext c; fin_cases c
    · exact h0 hΨw
    · exact h1 hΨw
  have hΦz₀_cb : Φ z₀ ∈ Metric.closedBall w₀ rw := by
    rw [← closure_ball w₀ hrw.ne', Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1
      (Filter.eventually_and.2 ⟨hWo.mem_nhds hz₀W,
        Filter.eventually_and.2 ⟨hΦ_eq_ev,
          hΦ_an₀.continuousAt.eventually (Metric.ball_mem_nhds (Φ z₀) hε)⟩⟩)
    have hnot_all0 : ∃ w ∈ Metric.ball z₀ δ, Ψ w ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hne (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hcon)
    obtain ⟨w, hw, hΨw⟩ := hnot_all0
    obtain ⟨hwW, heqw, hdistΦ⟩ := hδ_sub hw
    refine ⟨Φ w, ?_, by simpa [dist_comm] using Metric.mem_ball.1 hdistΦ⟩
    rw [heqw hΨw]
    exact hWY_ball _ (hW_off_dom w hwW hΨw).2
  have hΦz₀_t : Φ z₀ ∈ (g j).target := hcb_t hΦz₀_cb
  have hB_ev : ∀ᶠ w in 𝓝 z₀,
      w ∈ W ∧ AnalyticAt ℂ Φ w ∧ (Ψ w ≠ 0 → Φ w = g j (f ((e i).symm w))) ∧
        Φ w ∈ (g j).target :=
    Filter.eventually_and.2 ⟨hWo.mem_nhds hz₀W,
      Filter.eventually_and.2 ⟨(isOpen_analyticAt ℂ Φ).mem_nhds hΦ_an₀,
        Filter.eventually_and.2 ⟨hΦ_eq_ev,
          hΦ_an₀.continuousAt.eventually ((g j).open_target.mem_nhds hΦz₀_t)⟩⟩⟩
  obtain ⟨δB, hδB, hδB_sub⟩ := Metric.eventually_nhds_iff.1 hB_ev
  let B : Set (Cn 2) := Metric.ball z₀ δB
  have hBt : B ⊆ (e i).target := fun w hw => (hδB_sub hw).1.2.1
  let U : Set X := (e i).symm '' B
  have hUo : IsOpen U := (e i).symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt
  have hx₀U : x₀ ∈ U := ⟨z₀, Metric.mem_ball_self hδB, (e i).left_inv hx₀⟩
  have hU_src : U ⊆ (e i).source := by
    rintro _ ⟨w, hw, rfl⟩; exact (e i).map_target (hBt hw)
  have hB_pre : (e i).target ∩ (e i).symm ⁻¹' U = B := by
    ext w
    constructor
    · rintro ⟨hwt, w', hw'B, hw'_eq⟩
      have heq : w' = w := (e i).symm.injOn (hBt hw'B) hwt hw'_eq
      rwa [← heq]
    · intro hwB
      exact ⟨hBt hwB, w, hwB, rfl⟩
  have hΦ_contOn : ContinuousOn Φ B := fun w hw => (hδB_sub hw).2.1.continuousAt.continuousWithinAt
  have hU_fib_eq : ∀ x ∈ U, ∀ y, (x, y) ∈ closure (graph f) →
      y = (g j).symm (Φ (e i x)) := by
    intro x hxU y hxy
    obtain ⟨w, hwB, rfl⟩ := hxU
    have heiw : e i ((e i).symm w) = w := (e i).right_inv (hBt hwB)
    rw [heiw]
    have hyWY : y ∈ W_Y := hU₁_fib _ (hδB_sub hwB).1.2.2 _ hxy
    have hy_src : y ∈ (g j).source := hWY_src hyWY
    suffices hgj : g j y = Φ w by
      rw [← hgj, (g j).left_inv hy_src]
    by_contra hne_gj
    obtain ⟨O₁, O₂, hO₁, hO₂, hyO₁, hΦO₂, hdisj⟩ := t2_separation hne_gj
    have hcont_Φe : ContinuousOn (Φ ∘ e i) U := by
      refine hΦ_contOn.comp ((e i).continuousOn.mono hU_src) ?_
      rintro _ ⟨w', hw'B, rfl⟩
      rwa [(e i).right_inv (hBt hw'B)]
    let N_X : Set X := U ∩ (Φ ∘ e i) ⁻¹' O₂
    have hNXo : IsOpen N_X := hcont_Φe.isOpen_inter_preimage hUo hO₂
    have hxNX : (e i).symm w ∈ N_X := ⟨⟨w, hwB, rfl⟩, by simpa [heiw] using hΦO₂⟩
    let N_Y : Set Y := (g j).source ∩ g j ⁻¹' O₁
    have hNYo : IsOpen N_Y := (g j).continuousOn.isOpen_inter_preimage (g j).open_source hO₁
    have hyNY : y ∈ N_Y := ⟨hy_src, hyO₁⟩
    obtain ⟨⟨a, b⟩, ⟨haNX, hbNY⟩, ⟨haf, hab_eq⟩⟩ :=
      mem_closure_iff.1 hxy (N_X ×ˢ N_Y) (hNXo.prod hNYo) ⟨hxNX, hyNY⟩
    dsimp only at haf hab_eq
    rw [← hab_eq] at hbNY
    obtain ⟨w', hw'B, rfl⟩ := haNX.1
    have heiw' : e i ((e i).symm w') = w' := (e i).right_inv (hBt hw'B)
    have hΨw' : Ψ w' ≠ 0 := by
      intro h0
      exact ((hzero w' (hδB_sub hw'B).1.1).2 h0) haf
    have hΦw'_eq : Φ w' = g j (f ((e i).symm w')) := (hδB_sub hw'B).2.2.1 hΨw'
    have h_in_O₂ : Φ w' ∈ O₂ := by simpa [heiw'] using haNX.2
    have h_in_O₁ : Φ w' ∈ O₁ := by rw [hΦw'_eq]; exact hbNY.2
    exact disjoint_left.1 hdisj h_in_O₁ h_in_O₂
  have hU_no_multi : U ⊆ (multiLocus f)ᶜ := by
    rintro x hxU ⟨y₁, y₂, hne12, h₁, h₂⟩
    exact hne12 ((hU_fib_eq x hxU y₁ h₁).trans (hU_fib_eq x hxU y₂ h₂).symm)
  have hU_ext_eq : ∀ x ∈ U, extFun f hf.1 x = (g j).symm (Φ (e i x)) :=
    fun x hxU => hU_fib_eq x hxU _ (extFun_mem_graph f hf.1 x)
  have hU_gj_src : ∀ x ∈ U, extFun f hf.1 x ∈ (g j).source := by
    intro x hxU
    obtain ⟨w, hwB, rfl⟩ := hxU
    rw [hU_ext_eq _ ⟨w, hwB, rfl⟩, (e i).right_inv (hBt hwB)]
    exact (g j).map_target (hδB_sub hwB).2.2.2
  refine ⟨U, hUo, hx₀U, hU_src, hU_no_multi, hU_gj_src, ?_⟩
  rw [hB_pre]
  intro w hwB
  have heq_on_B : EqOn (g j ∘ extFun f hf.1 ∘ (e i).symm) Φ B := by
    intro w' hw'B
    simp only [Function.comp_apply]
    rw [hU_ext_eq _ ⟨w', hw'B, rfl⟩, (e i).right_inv (hBt hw'B),
      (g j).right_inv (hδB_sub hw'B).2.2.2]
  exact ((hδB_sub hwB).2.1).congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hwB)
    fun w' hw' => (heq_on_B hw').symm)

theorem isOpen_compl_multiLocus (hRem : BoundedRemovableType)
    {m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    {e : Charts X 2 m} {g : Charts Y 2 l} {f : OpenPartialHomeomorph X Y}
    (he : ComplexAtlas e) (hg : ComplexAtlas g)
    (hf : HolomorphicOffAnalyticSet e g f) :
    IsOpen (multiLocus f)ᶜ := by
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀S
  obtain ⟨i, hx₀⟩ := he.1 x₀
  obtain ⟨j, hy₀⟩ := hg.1 (extFun f hf.1 x₀)
  obtain ⟨U, hUo, hx₀U, _, hUS, _, _⟩ := local_analytic_extension hRem hf hx₀S hx₀ hy₀
  exact ⟨U, hUS, hUo, hx₀U⟩

theorem dense_off_countable_open {m : ℕ} {X : Type} [TopologicalSpace X]
    {e : Charts X 2 m} (he : ComplexAtlas e) {S : Set X} (hSc : S.Countable)
    {O : Set X} (hOo : IsOpen O) : O ⊆ closure (O \ S) := by
  intro x hxO
  rw [mem_closure_iff]
  intro V hVo hxV
  obtain ⟨i, hxi⟩ := he.1 x
  have hT : IsOpen ((e i).target ∩ (e i).symm ⁻¹' (O ∩ V)) :=
    (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target (hOo.inter hVo)
  have hzT : e i x ∈ (e i).target ∩ (e i).symm ⁻¹' (O ∩ V) :=
    ⟨(e i).map_source hxi, by simpa [(e i).left_inv hxi] using ⟨hxO, hxV⟩⟩
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT (e i x) hzT
  let ι : ℝ → Cn 2 := fun t k => if k = 0 then e i x 0 + (t : ℂ) else e i x k
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have h0 := congrFun hab 0
    simpa [ι] using congrArg Complex.re h0
  have hι_in : ∀ t ∈ Ioo 0 (r / 2), ι t ∈ Metric.ball (e i x) r := by
    intro t ht
    rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hr]
    intro j
    fin_cases j
    · change dist (e i x 0) (e i x 0 + (t : ℂ)) < r
      rw [dist_self_add_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2.trans (half_lt_self hr)
    · change dist (e i x 1) (e i x 1) < r
      rw [dist_self]
      exact hr
  have hnot : ¬ (((e i).symm ∘ ι) '' Ioo 0 (r / 2) ⊆ S) := by
    intro hsub
    have hinj : InjOn ((e i).symm ∘ ι) (Ioo 0 (r / 2)) := by
      intro a ha b hb hab
      apply hι_inj
      exact (e i).symm.injOn (hrT (hι_in a ha)).1 (hrT (hι_in b hb)).1 hab
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 (half_pos hr)))
      ((mapsTo_image ((e i).symm ∘ ι) (Ioo 0 (r / 2))).countable_of_injOn hinj (hSc.mono hsub))
  obtain ⟨y, ⟨t, ht, rfl⟩, hyS⟩ := Set.not_subset.1 hnot
  have hOV := (hrT (hι_in t ht)).2
  exact ⟨(e i).symm (ι t), hOV.2, hOV.1, hyS⟩

theorem local_injective_of_torsion (hRem : BoundedRemovableType) (hHart : HartogsCountableType)
    {m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    {e : Charts X 2 m} {g : Charts Y 2 l} {f : OpenPartialHomeomorph X Y}
    (he : ComplexAtlas e) (hg : ComplexAtlas g)
    (ce : TorsionCanonical e) (cg : TorsionCanonical g)
    (hf : HolomorphicOffAnalyticSet e g f) (hfs : HolomorphicOffAnalyticSet g e f.symm)
    (hSc : (multiLocus f).Countable)
    {x₀ : X} (hx₀S : x₀ ∉ multiLocus f) :
    ∃ V_X : Set X, IsOpen V_X ∧ x₀ ∈ V_X ∧ V_X ⊆ (multiLocus f)ᶜ ∧
      InjOn (extFun f hf.1) V_X := by
  obtain ⟨dX, aX, hdX, haX⟩ := ce
  obtain ⟨dY, aY, hdY, haY⟩ := cg
  have hOpenCompl : IsOpen (multiLocus f)ᶜ := isOpen_compl_multiLocus hRem he hg hf
  let hChart (i : Fin m) (j : Fin l) (x : X) : ℂ :=
    (aY j (g j (extFun f hf.1 x))) ^ dX *
      (LinearMap.det (fderiv ℂ (g j ∘ extFun f hf.1 ∘ (e i).symm) (e i x)).toLinearMap) ^
        (dX * dY) /
      (aX i (e i x)) ^ dY
  have hChart_j : ∀ {x : X} (hxS : x ∉ multiLocus f) {i : Fin m} (hxi : x ∈ (e i).source)
      {j j' : Fin l} (hyj : extFun f hf.1 x ∈ (g j).source)
      (hyj' : extFun f hf.1 x ∈ (g j').source), hChart i j x = hChart i j' x := by
    intro x hxS i hxi j j' hyj hyj'
    obtain ⟨U, hUo, hxU, _, _, hUg, hΦa⟩ := local_analytic_extension hRem hf hxS hxi hyj
    obtain ⟨U', hU'o, hxU', _, _, _, _⟩ := local_analytic_extension hRem hf hxS hxi hyj'
    let z := e i x
    have hzt : z ∈ (e i).target := (e i).map_source hxi
    let Φ := g j ∘ extFun f hf.1 ∘ (e i).symm
    let Φ' := g j' ∘ extFun f hf.1 ∘ (e i).symm
    let tY := g j' ∘ (g j).symm
    have hz_dom : z ∈ (e i).target ∩ (e i).symm ⁻¹' U :=
      ⟨hzt, by simpa [z, (e i).left_inv hxi] using hxU⟩
    have hev : Φ' =ᶠ[𝓝 z] tY ∘ Φ := by
      have hnh : (e i).target ∩ (e i).symm ⁻¹' U ∈ 𝓝 z :=
        ((e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hUo).mem_nhds hz_dom
      filter_upwards [hnh] with w hw
      simp only [Φ, Φ', tY, Function.comp_apply]
      rw [(g j).left_inv (hUg _ hw.2)]
    have hΦz : Φ z = g j (extFun f hf.1 x) := by
      simp [Φ, z, (e i).left_inv hxi]
    have hdiff_Φ : DifferentiableAt ℂ Φ z := (hΦa z hz_dom).differentiableAt
    have hdom_tY : IsOpen ((g j).target ∩ (g j).symm ⁻¹' (g j').source) :=
      (g j).symm.continuousOn.isOpen_inter_preimage (g j).open_target (g j').open_source
    have hΦz_tY : Φ z ∈ (g j).target ∩ (g j).symm ⁻¹' (g j').source := by
      rw [hΦz]
      exact ⟨(g j).map_source hyj, by simpa [(g j).left_inv hyj] using hyj'⟩
    have hdiff_tY : DifferentiableAt ℂ tY (Φ z) :=
      ((hg.2 j j' (Φ z) hΦz_tY).contDiffAt (hdom_tY.mem_nhds hΦz_tY)).analyticAt.differentiableAt
    have hfd : fderiv ℂ Φ' z = (fderiv ℂ tY (Φ z)).comp (fderiv ℂ Φ z) :=
      hev.fderiv_eq.trans (fderiv_comp z hdiff_tY hdiff_Φ)
    have hdet : LinearMap.det (fderiv ℂ Φ' z).toLinearMap =
        LinearMap.det (fderiv ℂ tY (Φ z)).toLinearMap *
          LinearMap.det (fderiv ℂ Φ z).toLinearMap := by
      rw [hfd]; exact LinearMap.det_comp _ _
    have haY_rel : aY j (Φ z) =
        aY j' (g j' (extFun f hf.1 x)) *
          (LinearMap.det (fderiv ℂ tY (Φ z)).toLinearMap) ^ dY := by
      have hr := ((haY j).2 (Φ z) hΦz_tY.1).2 j' hΦz_tY.2
      simpa [tY, hΦz, (g j).left_inv hyj] using hr
    dsimp [hChart]
    change (aY j (g j (extFun f hf.1 x))) ^ dX *
        (LinearMap.det (fderiv ℂ Φ z).toLinearMap) ^ (dX * dY) / (aX i z) ^ dY =
      (aY j' (g j' (extFun f hf.1 x))) ^ dX *
        (LinearMap.det (fderiv ℂ Φ' z).toLinearMap) ^ (dX * dY) / (aX i z) ^ dY
    rw [← hΦz, haY_rel, hdet, mul_pow, mul_pow, ← pow_mul, mul_comm dY dX]
    ring
  have hChart_i : ∀ {x : X} (hxS : x ∉ multiLocus f) {i i' : Fin m}
      (hxi : x ∈ (e i).source) (hxi' : x ∈ (e i').source)
      {j : Fin l} (hyj : extFun f hf.1 x ∈ (g j).source),
      hChart i j x = hChart i' j x := by
    intro x hxS i i' hxi hxi' j hyj
    obtain ⟨U', hU'o, hxU', _, _, _, hΦ'a⟩ := local_analytic_extension hRem hf hxS hxi' hyj
    let z := e i x
    let z' := e i' x
    let Φ := g j ∘ extFun f hf.1 ∘ (e i).symm
    let Φ' := g j ∘ extFun f hf.1 ∘ (e i').symm
    let tX := e i' ∘ (e i).symm
    have htXz : tX z = z' := by simp [tX, z, z', (e i).left_inv hxi]
    have hdom_tX : IsOpen ((e i).target ∩ (e i).symm ⁻¹' (e i').source) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target (e i').open_source
    have hz_tX : z ∈ (e i).target ∩ (e i).symm ⁻¹' (e i').source :=
      ⟨(e i).map_source hxi, by simpa [z, (e i).left_inv hxi] using hxi'⟩
    have hev : Φ =ᶠ[𝓝 z] Φ' ∘ tX := by
      filter_upwards [hdom_tX.mem_nhds hz_tX] with w hw
      simp only [Φ, Φ', tX, Function.comp_apply]
      rw [(e i').left_inv hw.2]
    have hdiff_tX : DifferentiableAt ℂ tX z :=
      ((he.2 i i' z hz_tX).contDiffAt (hdom_tX.mem_nhds hz_tX)).analyticAt.differentiableAt
    have hz'_dom : z' ∈ (e i').target ∩ (e i').symm ⁻¹' U' :=
      ⟨(e i').map_source hxi', by simpa [z', (e i').left_inv hxi'] using hxU'⟩
    have hdiff_Φ' : DifferentiableAt ℂ Φ' (tX z) := by
      rw [htXz]; exact (hΦ'a z' hz'_dom).differentiableAt
    have hfd : fderiv ℂ Φ z = (fderiv ℂ Φ' z').comp (fderiv ℂ tX z) := by
      rw [← htXz]; exact hev.fderiv_eq.trans (fderiv_comp z hdiff_Φ' hdiff_tX)
    have hdet : LinearMap.det (fderiv ℂ Φ z).toLinearMap =
        LinearMap.det (fderiv ℂ Φ' z').toLinearMap *
          LinearMap.det (fderiv ℂ tX z).toLinearMap := by
      rw [hfd]; exact LinearMap.det_comp _ _
    have haX_rel : aX i z = aX i' z' * (LinearMap.det (fderiv ℂ tX z).toLinearMap) ^ dX := by
      have hr := ((haX i).2 z hz_tX.1).2 i' hz_tX.2
      dsimp only at hr
      change aX i z = aX i' (tX z) * (LinearMap.det (fderiv ℂ tX z).toLinearMap) ^ dX at hr
      rwa [htXz] at hr
    have haX_nz : aX i z ≠ 0 := ((haX i).2 z hz_tX.1).1
    have hdet_pow_nz : (LinearMap.det (fderiv ℂ tX z).toLinearMap) ^ (dX * dY) ≠ 0 := by
      have hd1 : (LinearMap.det (fderiv ℂ tX z).toLinearMap) ^ dX ≠ 0 := by
        intro h0; apply haX_nz; rw [haX_rel, h0, mul_zero]
      rw [pow_mul]
      exact pow_ne_zero dY hd1
    dsimp [hChart]
    change (aY j (g j (extFun f hf.1 x))) ^ dX *
        (LinearMap.det (fderiv ℂ Φ z).toLinearMap) ^ (dX * dY) / (aX i z) ^ dY =
      (aY j (g j (extFun f hf.1 x))) ^ dX *
        (LinearMap.det (fderiv ℂ Φ' z').toLinearMap) ^ (dX * dY) / (aX i' z') ^ dY
    rw [hdet, haX_rel, mul_pow, mul_pow, ← pow_mul, ← mul_assoc]
    exact mul_div_mul_right _ _ hdet_pow_nz
  let hRaw (x : X) : ℂ :=
    hChart (Classical.choose (he.1 x)) (Classical.choose (hg.1 (extFun f hf.1 x))) x
  have hRaw_eq : ∀ {x : X} (hxS : x ∉ multiLocus f) {i : Fin m} (hxi : x ∈ (e i).source)
      {j : Fin l} (hyj : extFun f hf.1 x ∈ (g j).source), hRaw x = hChart i j x := by
    intro x hxS i hxi j hyj
    dsimp [hRaw]
    exact (hChart_j hxS (Classical.choose_spec (he.1 x))
      (Classical.choose_spec (hg.1 (extFun f hf.1 x))) hyj).trans
      (hChart_i hxS (Classical.choose_spec (he.1 x)) hxi hyj)
  have hex_Hi : ∀ i : Fin m, ∃ H_i : Cn 2 → ℂ,
      AnalyticOnNhd ℂ H_i (e i).target ∧
        EqOn H_i (hRaw ∘ (e i).symm) ((e i).target \ ((e i).target ∩ (e i).symm ⁻¹' multiLocus f)) := by
    intro i
    let U_i := (e i).target
    let S_i := (e i).target ∩ (e i).symm ⁻¹' multiLocus f
    have hUS_eq : U_i \ S_i = (e i).target ∩ (e i).symm ⁻¹' (multiLocus f)ᶜ := by
      ext w; simp [U_i, S_i]
    have hUS_o : IsOpen (U_i \ S_i) := by
      rw [hUS_eq]
      exact (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hOpenCompl
    have hSi_c : S_i.Countable := by
      have hsub : (e i).symm '' S_i ⊆ multiLocus f := by
        rintro _ ⟨w, hw, rfl⟩; exact hw.2
      exact (mapsTo_image (e i).symm S_i).countable_of_injOn
        ((e i).symm.injOn.mono inter_subset_left) (hSc.mono hsub)
    refine hHart (e i).open_target hUS_o hSi_c ?_
    intro z hz
    rw [hUS_eq] at hz
    let x := (e i).symm z
    have hxi : x ∈ (e i).source := (e i).map_target hz.1
    let j := Classical.choose (hg.1 (extFun f hf.1 x))
    have hyj : extFun f hf.1 x ∈ (g j).source := Classical.choose_spec (hg.1 (extFun f hf.1 x))
    obtain ⟨U, hUo, hxU, hU_src, hUS, hUg, hΦa⟩ := local_analytic_extension hRem hf hz.2 hxi hyj
    let V_z : Set (Cn 2) := (e i).target ∩ (e i).symm ⁻¹' U
    have hVzo : IsOpen V_z := (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hUo
    have hzVz : z ∈ V_z := ⟨hz.1, hxU⟩
    let Φ := g j ∘ extFun f hf.1 ∘ (e i).symm
    let locF : Cn 2 → ℂ := fun w =>
      (aY j (Φ w)) ^ dX * (LinearMap.det (fderiv ℂ Φ w).toLinearMap) ^ (dX * dY) / (aX i w) ^ dY
    have hloc_an : AnalyticAt ℂ locF z := by
      have hΦz : Φ z ∈ (g j).target := by
        dsimp [Φ]; rw [show (e i).symm z = x from rfl]; exact (g j).map_source hyj
      have haYa : AnalyticAt ℂ (aY j) (Φ z) :=
        (((haY j).1 (Φ z) hΦz).contDiffAt ((g j).open_target.mem_nhds hΦz)).analyticAt
      have h1 : AnalyticAt ℂ (fun w => (aY j (Φ w)) ^ dX) z := (haYa.comp (hΦa z hzVz)).pow dX
      have h2 : AnalyticAt ℂ (fun w => (LinearMap.det (fderiv ℂ Φ w).toLinearMap) ^ (dX * dY)) z :=
        (det2_analytic hVzo hΦa z hzVz).pow (dX * dY)
      have haXa : AnalyticAt ℂ (fun w => (aX i w) ^ dY) z :=
        ((((haX i).1 z hz.1).contDiffAt ((e i).open_target.mem_nhds hz.1)).analyticAt).pow dY
      have haX_nz : (aX i z) ^ dY ≠ 0 := pow_ne_zero dY (((haX i).2 z hz.1).1)
      exact ((h1.mul h2).mul (haXa.inv haX_nz)).congr
        (Filter.Eventually.of_forall fun w => by simp [locF, div_eq_mul_inv])
    refine hloc_an.congr ?_
    filter_upwards [hVzo.mem_nhds hzVz] with w hw
    simp only [Function.comp_apply]
    rw [hRaw_eq (hUS hw.2) (hU_src hw.2) (hUg _ hw.2)]
    simp [hChart, locF, Φ, (e i).right_inv hw.1]
  choose H_i hHi_an hHi_eq using hex_Hi
  have hHi_compat : ∀ (i i' : Fin m) {x : X},
      x ∈ (e i).source → x ∈ (e i').source → H_i i (e i x) = H_i i' (e i' x) := by
    intro i i' x hxi hxi'
    let O : Set X := (e i).source ∩ (e i').source
    have hOo : IsOpen O := (e i).open_source.inter (e i').open_source
    have hcHi : ContinuousOn (H_i i) (e i).target :=
      fun w hw => (hHi_an i w hw).continuousAt.continuousWithinAt
    have hcHi' : ContinuousOn (H_i i') (e i').target :=
      fun w hw => (hHi_an i' w hw).continuousAt.continuousWithinAt
    have hc1 : ContinuousOn (H_i i ∘ e i) O :=
      hcHi.comp ((e i).continuousOn.mono inter_subset_left)
        (fun a (ha : a ∈ O) => (e i).map_source ha.1)
    have hc2 : ContinuousOn (H_i i' ∘ e i') O :=
      hcHi'.comp ((e i').continuousOn.mono inter_subset_right)
        (fun a (ha : a ∈ O) => (e i').map_source ha.2)
    have heq_off : EqOn (H_i i ∘ e i) (H_i i' ∘ e i') (O \ multiLocus f) := by
      rintro a ⟨⟨hai, hai'⟩, haS⟩
      have h1 : e i a ∈ (e i).target \ ((e i).target ∩ (e i).symm ⁻¹' multiLocus f) :=
        ⟨(e i).map_source hai, fun h => haS (by simpa [(e i).left_inv hai] using h.2)⟩
      have h2 : e i' a ∈ (e i').target \ ((e i').target ∩ (e i').symm ⁻¹' multiLocus f) :=
        ⟨(e i').map_source hai', fun h => haS (by simpa [(e i').left_inv hai'] using h.2)⟩
      simp only [Function.comp_apply, hHi_eq i h1, hHi_eq i' h2,
        (e i).left_inv hai, (e i').left_inv hai']
    exact heq_off.of_subset_closure hc1 hc2 sdiff_subset
      (dense_off_countable_open he hSc hOo) ⟨hxi, hxi'⟩
  let hGlob (x : X) : ℂ := H_i (Classical.choose (he.1 x)) (e (Classical.choose (he.1 x)) x)
  have hGlob_chart : ∀ (i : Fin m) {x : X}, x ∈ (e i).source → hGlob x = H_i i (e i x) :=
    fun i x hxi => hHi_compat _ i (Classical.choose_spec (he.1 x)) hxi
  have hGlob_symm : ∀ (i : Fin m) {z : Cn 2}, z ∈ (e i).target →
      hGlob ((e i).symm z) = H_i i z := by
    intro i z hz
    rw [hGlob_chart i ((e i).map_target hz), (e i).right_inv hz]
  have hGlob_cont : Continuous hGlob := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨i, hxi⟩ := he.1 x
    have hcHi : ContinuousOn (H_i i) (e i).target :=
      fun w hw => (hHi_an i w hw).continuousAt.continuousWithinAt
    have hc_on : ContinuousOn (H_i i ∘ e i) (e i).source :=
      hcHi.comp (e i).continuousOn (fun a (ha : a ∈ (e i).source) => (e i).map_source ha)
    have hca : ContinuousAt (H_i i ∘ e i) x := hc_on.continuousAt ((e i).open_source.mem_nhds hxi)
    exact hca.congr (Filter.eventually_of_mem ((e i).open_source.mem_nhds hxi)
      fun a ha => (hGlob_chart i ha).symm)
  have hGlob_raw : ∀ {x : X}, x ∉ multiLocus f → hGlob x = hRaw x := by
    intro x hxS
    obtain ⟨i, hxi⟩ := he.1 x
    rw [hGlob_chart i hxi]
    have h1 : e i x ∈ (e i).target \ ((e i).target ∩ (e i).symm ⁻¹' multiLocus f) :=
      ⟨(e i).map_source hxi, fun h => hxS (by simpa [(e i).left_inv hxi] using h.2)⟩
    simpa [(e i).left_inv hxi] using hHi_eq i h1
  let C₀ : Set X := connectedComponent x₀
  have hC₀_cl : IsClosed C₀ := isClosed_connectedComponent
  have hC₀_comp : IsCompact C₀ := hC₀_cl.isCompact
  have hC₀_open : IsOpen C₀ := by
    rw [isOpen_iff_forall_mem_open]
    intro x hxC₀
    obtain ⟨i, hxi⟩ := he.1 x
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 (e i).open_target (e i x) ((e i).map_source hxi)
    let B := Metric.ball (e i x) r
    have hBo : IsOpen ((e i).symm '' B) :=
      (e i).symm.isOpen_image_of_subset_source Metric.isOpen_ball hrt
    have hxB : x ∈ (e i).symm '' B := ⟨e i x, Metric.mem_ball_self hr, (e i).left_inv hxi⟩
    have hBp : IsPreconnected ((e i).symm '' B) :=
      (convex_ball (e i x) r).isPreconnected.image _ ((e i).symm.continuousOn.mono hrt)
    have hsub : (e i).symm '' B ⊆ C₀ := by
      have heqC : connectedComponent x = C₀ := (connectedComponent_eq hxC₀).symm
      rw [← heqC]
      exact hBp.subset_connectedComponent hxB
    exact ⟨(e i).symm '' B, hsub, hBo, hxB⟩
  obtain ⟨x_max, hxmaxC₀, hmax⟩ :=
    hC₀_comp.exists_isMaxOn ⟨x₀, mem_connectedComponent⟩ (continuous_norm.comp hGlob_cont).continuousOn
  let E_max : Set X := {x ∈ C₀ | hGlob x = hGlob x_max}
  have hE_open : IsOpen E_max := by
    rw [isOpen_iff_forall_mem_open]
    rintro x₁ ⟨hx₁C₀, hx₁_eq⟩
    obtain ⟨i, hx₁i⟩ := he.1 x₁
    obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 (e i).open_target (e i x₁) ((e i).map_source hx₁i)
    let B := Metric.ball (e i x₁) r
    have hBo : IsOpen ((e i).symm '' B) :=
      (e i).symm.isOpen_image_of_subset_source Metric.isOpen_ball hrt
    have hx₁B : x₁ ∈ (e i).symm '' B := ⟨e i x₁, Metric.mem_ball_self hr, (e i).left_inv hx₁i⟩
    have hBp : IsPreconnected ((e i).symm '' B) :=
      (convex_ball (e i x₁) r).isPreconnected.image _ ((e i).symm.continuousOn.mono hrt)
    have hBC₀ : (e i).symm '' B ⊆ C₀ := by
      have heqC : connectedComponent x₁ = C₀ := (connectedComponent_eq hx₁C₀).symm
      rw [← heqC]
      exact hBp.subset_connectedComponent hx₁B
    have hHi_diff : DifferentiableOn ℂ (H_i i) B :=
      fun w hw => (hHi_an i w (hrt hw)).differentiableAt.differentiableWithinAt
    have hmax_B : IsMaxOn (norm ∘ H_i i) B (e i x₁) := by
      intro w hw
      change ‖H_i i w‖ ≤ ‖H_i i (e i x₁)‖
      rw [← hGlob_symm i (hrt hw), ← hGlob_chart i hx₁i, hx₁_eq]
      exact hmax (hBC₀ ⟨w, hw, rfl⟩)
    have heq_B := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (e i x₁) r).isPreconnected Metric.isOpen_ball hHi_diff
      (Metric.mem_ball_self hr) hmax_B
    refine ⟨(e i).symm '' B, ?_, hBo, hx₁B⟩
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hBC₀ ⟨w, hw, rfl⟩, ?_⟩
    rw [hGlob_symm i (hrt hw), heq_B hw]
    simp [← hGlob_chart i hx₁i, hx₁_eq]
  have hEc_open : IsOpen (C₀ \ E_max) := by
    have heq : C₀ \ E_max = C₀ ∩ hGlob ⁻¹' {hGlob x_max}ᶜ := by
      ext x; simp [E_max]
    rw [heq]
    exact hC₀_open.inter (isClosed_singleton.isOpen_compl.preimage hGlob_cont)
  have hC₀_sub_E : C₀ ⊆ E_max := by
    intro x hx
    by_contra hxE
    have hne1 : (C₀ ∩ E_max).Nonempty := ⟨x_max, hxmaxC₀, hxmaxC₀, rfl⟩
    have hne2 : (C₀ ∩ (C₀ \ E_max)).Nonempty := ⟨x, hx, hx, hxE⟩
    have hsub_u : C₀ ⊆ E_max ∪ (C₀ \ E_max) := fun a ha => by
      by_cases h : a ∈ E_max
      · exact Or.inl h
      · exact Or.inr ⟨ha, h⟩
    obtain ⟨y, _, hy1, hy2⟩ :=
      isPreconnected_connectedComponent E_max (C₀ \ E_max) hE_open hEc_open hsub_u hne1 hne2
    exact hy2.2 hy1
  obtain ⟨x_src, hx_srcC₀, hx_src_f⟩ :=
    hf.1.inter_open_nonempty C₀ hC₀_open ⟨x₀, mem_connectedComponent⟩
  have hGlob_src_nz : hGlob x_src ≠ 0 := by
    have hx_srcS : x_src ∉ multiLocus f := not_multi_of_mem_source hx_src_f
    obtain ⟨is, hxis⟩ := he.1 x_src
    have hy_src_eq : extFun f hf.1 x_src = f x_src := extFun_eq_on_source hf.1 hx_src_f
    obtain ⟨js, hyjs⟩ := hg.1 (extFun f hf.1 x_src)
    rw [hGlob_raw hx_srcS, hRaw_eq hx_srcS hxis hyjs]
    dsimp [hChart]
    obtain ⟨Us, hUso, hxsUs, _, _, _, hΦsa⟩ :=
      local_analytic_extension hRem hf hx_srcS hxis hyjs
    let zs := e is x_src
    let ws := g js (f x_src)
    let Φs := g js ∘ extFun f hf.1 ∘ (e is).symm
    let Ψs := e is ∘ f.symm ∘ (g js).symm
    have hzs_dom : zs ∈ (e is).target ∩ (e is).symm ⁻¹' Us :=
      ⟨(e is).map_source hxis, by simpa [zs, (e is).left_inv hxis] using hxsUs⟩
    have hΦszs : Φs zs = ws := by
      simp [Φs, ws, zs, (e is).left_inv hxis, hy_src_eq]
    have hdom_fg : IsOpen ((e is).target ∩ (e is).symm ⁻¹' (f.source ∩ f ⁻¹' (g js).source)) :=
      (e is).symm.continuousOn.isOpen_inter_preimage (e is).open_target
        (f.continuousOn.isOpen_inter_preimage f.open_source (g js).open_source)
    have hzs_fg : zs ∈ (e is).target ∩ (e is).symm ⁻¹' (f.source ∩ f ⁻¹' (g js).source) :=
      ⟨(e is).map_source hxis, by
        simpa [zs, (e is).left_inv hxis, ← hy_src_eq] using ⟨hx_src_f, hyjs⟩⟩
    have hev_id : Ψs ∘ Φs =ᶠ[𝓝 zs] id := by
      filter_upwards [hdom_fg.mem_nhds hzs_fg] with w hw
      simp only [Ψs, Φs, Function.comp_apply, id_eq]
      rw [extFun_eq_on_source hf.1 hw.2.1, (g js).left_inv hw.2.2,
        f.left_inv hw.2.1, (e is).right_inv hw.1]
    have hdom_gf : IsOpen ((g js).target ∩ (g js).symm ⁻¹' (f.symm.source ∩ f.symm ⁻¹' (e is).source)) :=
      (g js).symm.continuousOn.isOpen_inter_preimage (g js).open_target
        (f.symm.continuousOn.isOpen_inter_preimage f.symm.open_source (e is).open_source)
    have hws_gf : ws ∈ (g js).target ∩ (g js).symm ⁻¹' (f.symm.source ∩ f.symm ⁻¹' (e is).source) := by
      have hyjs' : f x_src ∈ (g js).source := hy_src_eq ▸ hyjs
      have hsymm_ws : (g js).symm ws = f x_src := (g js).left_inv hyjs'
      refine ⟨(g js).map_source hyjs', ?_⟩
      change (g js).symm ws ∈ f.symm.source ∧ f.symm ((g js).symm ws) ∈ (e is).source
      rw [hsymm_ws, OpenPartialHomeomorph.symm_source, f.left_inv hx_src_f]
      exact ⟨f.map_source hx_src_f, hxis⟩
    have hdiff_Ψs : DifferentiableAt ℂ Ψs (Φs zs) := by
      rw [hΦszs]
      exact (((hfs.2 js).2 is ws hws_gf).contDiffAt (hdom_gf.mem_nhds hws_gf)).analyticAt.differentiableAt
    have hdiff_Φs : DifferentiableAt ℂ Φs zs := (hΦsa zs hzs_dom).differentiableAt
    have hfd_id : (fderiv ℂ Ψs (Φs zs)).comp (fderiv ℂ Φs zs) = ContinuousLinearMap.id ℂ (Cn 2) := by
      have h1 := hev_id.fderiv_eq.symm.trans (fderiv_comp zs hdiff_Ψs hdiff_Φs)
      simpa [fderiv_fun_id] using h1.symm
    have hdet_mul : LinearMap.det (fderiv ℂ Ψs (Φs zs)).toLinearMap *
        LinearMap.det (fderiv ℂ Φs zs).toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have hlin : (fderiv ℂ Ψs (Φs zs)).toLinearMap.comp (fderiv ℂ Φs zs).toLinearMap =
          LinearMap.id := congrArg ContinuousLinearMap.toLinearMap hfd_id
      rw [hlin, LinearMap.det_id]
    have hdet_Φs_nz : LinearMap.det (fderiv ℂ Φs zs).toLinearMap ≠ 0 :=
      right_ne_zero_of_mul_eq_one hdet_mul
    have haY_nz : (aY js (g js (extFun f hf.1 x_src))) ^ dX ≠ 0 :=
      pow_ne_zero dX (((haY js).2 _ ((g js).map_source hyjs)).1)
    have haX_nz : (aX is zs) ^ dY ≠ 0 :=
      pow_ne_zero dY (((haX is).2 _ ((e is).map_source hxis)).1)
    exact div_ne_zero (mul_ne_zero haY_nz (pow_ne_zero _ hdet_Φs_nz)) haX_nz
  have hGlob_x₀_nz : hGlob x₀ ≠ 0 := by
    have h1 : hGlob x₀ = hGlob x_max := (hC₀_sub_E mem_connectedComponent).2
    have h2 : hGlob x_src = hGlob x_max := (hC₀_sub_E hx_srcC₀).2
    rw [h1, ← h2]; exact hGlob_src_nz
  obtain ⟨i₀, hx₀i⟩ := he.1 x₀
  obtain ⟨j₀, hy₀j⟩ := hg.1 (extFun f hf.1 x₀)
  obtain ⟨U₀, hU₀o, hx₀U₀, hU₀_src, hU₀S, hU₀g, hΦ₀a⟩ :=
    local_analytic_extension hRem hf hx₀S hx₀i hy₀j
  let z₀ := e i₀ x₀
  let Φ₀ := g j₀ ∘ extFun f hf.1 ∘ (e i₀).symm
  have hz₀_dom : z₀ ∈ (e i₀).target ∩ (e i₀).symm ⁻¹' U₀ :=
    ⟨(e i₀).map_source hx₀i, by simpa [z₀, (e i₀).left_inv hx₀i] using hx₀U₀⟩
  have hChart_x₀_nz : hChart i₀ j₀ x₀ ≠ 0 := by
    rw [← hRaw_eq hx₀S hx₀i hy₀j, ← hGlob_raw hx₀S]; exact hGlob_x₀_nz
  have hdet_Φ₀_nz : LinearMap.det (fderiv ℂ Φ₀ z₀).toLinearMap ≠ 0 := by
    intro h0
    apply hChart_x₀_nz
    dsimp [hChart]
    change (aY j₀ (g j₀ (extFun f hf.1 x₀))) ^ dX *
        (LinearMap.det (fderiv ℂ Φ₀ z₀).toLinearMap) ^ (dX * dY) / (aX i₀ z₀) ^ dY = 0
    rw [h0, zero_pow (Nat.mul_pos hdX hdY).ne', mul_zero, zero_div]
  let L := fderiv ℂ Φ₀ z₀
  have hL_det : L.det ≠ 0 := hdet_Φ₀_nz
  let L_eq : Cn 2 ≃L[ℂ] Cn 2 := L.toContinuousLinearEquivOfDetNeZero hL_det
  have hcd : ContDiffAt ℂ ω Φ₀ z₀ := (hΦ₀a z₀ hz₀_dom).contDiffAt
  have hfd₀ : HasFDerivAt Φ₀ (L_eq : Cn 2 →L[ℂ] Cn 2) z₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hΦ₀a z₀ hz₀_dom).differentiableAt.hasFDerivAt
  have hω_ne : (ω : WithTop ℕ∞) ≠ 0 := by decide
  let φ_loc := hcd.toOpenPartialHomeomorph Φ₀ hfd₀ hω_ne
  have hz₀_φ : z₀ ∈ φ_loc.source := hcd.mem_toOpenPartialHomeomorph_source hfd₀ hω_ne
  have hφ_coe : (φ_loc : Cn 2 → Cn 2) = Φ₀ := hcd.toOpenPartialHomeomorph_coe hfd₀ hω_ne
  let V_X : Set X := U₀ ∩ ((e i₀).source ∩ e i₀ ⁻¹' φ_loc.source)
  have hVXo : IsOpen V_X :=
    hU₀o.inter ((e i₀).continuousOn.isOpen_inter_preimage (e i₀).open_source φ_loc.open_source)
  have hx₀VX : x₀ ∈ V_X := ⟨hx₀U₀, hx₀i, hz₀_φ⟩
  refine ⟨V_X, hVXo, hx₀VX, inter_subset_left.trans hU₀S, ?_⟩
  intro a ha b hb hab
  have hΦ_ab : φ_loc (e i₀ a) = φ_loc (e i₀ b) := by
    rw [hφ_coe]
    simp only [Φ₀, Function.comp_apply,
      (e i₀).left_inv ha.2.1, (e i₀).left_inv hb.2.1, hab]
  have hei_ab : e i₀ a = e i₀ b := φ_loc.injOn ha.2.2 hb.2.2 hΦ_ab
  exact (e i₀).injOn ha.2.1 hb.2.1 hei_ab

theorem betti_eq_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (k : ℕ) : betti X k = betti Y k := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
  exact (H.mapIso (TopCat.isoOfHomeo h)).toLinearEquiv.finrank_eq

theorem betti_eq_of_no_multi {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (f : OpenPartialHomeomorph X Y) (hs : Dense f.source) (ht : Dense f.target)
    (hS : multiLocus f = ∅) (hS' : multiLocus f.symm = ∅) (k : ℕ) :
    betti X k = betti Y k := by
  let R : Set (X × Y) := closure (graph f)
  have hc : IsClosed R := isClosed_closure
  have hcompR : CompactSpace R := isCompact_iff_compactSpace.mp hc.isCompact
  have cf : Continuous (fun r : R => r.val.1) := continuous_subtype_val.fst
  have cg : Continuous (fun r : R => r.val.2) := continuous_subtype_val.snd
  have hf_dense : DenseRange (fun r : R => r.val.1) := hs.mono fun x hx =>
    ⟨⟨(x, f x), subset_closure ⟨hx, rfl⟩⟩, rfl⟩
  have hg_dense : DenseRange (fun r : R => r.val.2) := ht.mono fun y hy =>
    ⟨⟨(f.symm y, y), subset_closure ⟨f.map_target hy, f.right_inv hy⟩⟩, rfl⟩
  have hfs : Function.Surjective (fun r : R => r.val.1) := by
    rw [← range_eq_univ, ← hf_dense.closure_range, (isCompact_range cf).isClosed.closure_eq]
  have hgs : Function.Surjective (fun r : R => r.val.2) := by
    rw [← range_eq_univ, ← hg_dense.closure_range, (isCompact_range cg).isClosed.closure_eq]
  have hfi : Function.Injective (fun r : R => r.val.1) := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ (hx : x₁ = x₂)
    subst x₂
    have hy : y₁ = y₂ := by
      by_contra hne
      have hm : x₁ ∈ multiLocus f := ⟨y₁, y₂, hne, h₁, h₂⟩
      rw [hS] at hm; exact hm
    subst y₂; rfl
  have hgi : Function.Injective (fun r : R => r.val.2) := by
    rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ (hy : y₁ = y₂)
    subst y₂
    have hx : x₁ = x₂ := by
      by_contra hne
      have hm : y₁ ∈ multiLocus f.symm :=
        ⟨x₁, x₂, hne, (graph_swap f x₁ y₁).2 h₁, (graph_swap f x₂ y₁).2 h₂⟩
      rw [hS'] at hm; exact hm
    subst x₂; rfl
  let h1 := (Equiv.ofBijective _ ⟨hfi, hfs⟩).toHomeomorphOfContinuousClosed cf cf.isClosedMap
  let h2 := (Equiv.ofBijective _ ⟨hgi, hgs⟩).toHomeomorphOfContinuousClosed cg cg.isClosedMap
  exact betti_eq_of_homeomorph (h1.symm.trans h2) k

theorem empty_multiLocus_of_countable (hRem : BoundedRemovableType) (hHart : HartogsCountableType)
    {m l : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    {e : Charts X 2 m} {g : Charts Y 2 l} {f : OpenPartialHomeomorph X Y}
    (he : ComplexAtlas e) (hg : ComplexAtlas g)
    (ce : TorsionCanonical e) (cg : TorsionCanonical g)
    (hf : HolomorphicOffAnalyticSet e g f) (hfs : HolomorphicOffAnalyticSet g e f.symm)
    (hfib_conn : ∀ x : X, IsPreconnected {y : Y | (x, y) ∈ closure (graph f)})
    (hS'_cnt : (multiLocus f.symm).Countable) :
    multiLocus f = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨y₁, y₂, hne12, hy₁, hy₂⟩
  let Gx : Set Y := {y : Y | (x, y) ∈ closure (graph f)}
  have hGx_pre : IsPreconnected Gx := hfib_conn x
  obtain ⟨φ, hφ0, hφ1, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := y₁)) (isClosed_singleton (x := y₂))
    (disjoint_singleton.2 hne12)
  have h0_im : (0 : ℝ) ∈ φ '' Gx := ⟨y₁, hy₁, hφ0 (mem_singleton y₁)⟩
  have h1_im : (1 : ℝ) ∈ φ '' Gx := ⟨y₂, hy₂, hφ1 (mem_singleton y₂)⟩
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ φ '' Gx :=
    (hGx_pre.image φ φ.continuous.continuousOn).Icc_subset h0_im h1_im
  have hnot_sub_S' : ¬ (Gx ⊆ multiLocus f.symm) := by
    intro hsub
    have hcnt : (Ioo (0 : ℝ) 1).Countable :=
      ((hS'_cnt.mono hsub).image φ).mono (Ioo_subset_Icc_self.trans hIcc_sub)
    exact (Cardinal.Real.Ioo_countable_iff.not.2 (by norm_num)) hcnt
  obtain ⟨y, hyGx, hyS'⟩ := Set.not_subset.1 hnot_sub_S'
  obtain ⟨V, hVo, hyV, hVS', hV_inj⟩ :=
    local_injective_of_torsion hRem hHart hg he cg ce hfs hf hS'_cnt hyS'
  obtain ⟨z, hzGx, hzy⟩ : ∃ z ∈ Gx, z ≠ y := by
    by_cases h : y₁ ≠ y
    · exact ⟨y₁, hy₁, h⟩
    · push Not at h; exact ⟨y₂, hy₂, fun h2 => hne12 (h.trans h2.symm)⟩
  let V' : Set Y := V \ {z}
  have hV'o : IsOpen V' := hVo.sdiff isClosed_singleton
  have hyV' : y ∈ V' := ⟨hyV, hzy.symm⟩
  have hzV'c : z ∈ V'ᶜ := fun hz' => hz'.2 (mem_singleton z)
  obtain ⟨ψ, hψ0, hψ1, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := y)) hV'o.isClosed_compl
    (disjoint_singleton_left.2 fun h => h hyV')
  have hψ_0 : (0 : ℝ) ∈ ψ '' Gx := ⟨y, hyGx, hψ0 (mem_singleton y)⟩
  have hψ_1 : (1 : ℝ) ∈ ψ '' Gx := ⟨z, hzGx, hψ1 hzV'c⟩
  have hψ_Icc : Icc (0 : ℝ) 1 ⊆ ψ '' Gx :=
    (hGx_pre.image ψ ψ.continuous.continuousOn).Icc_subset hψ_0 hψ_1
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨y', hy'Gx, hψy'⟩ := hψ_Icc hhalf
  have hy'_ne_y : y' ≠ y := by
    rintro rfl
    have h0 : ψ y' = 0 := hψ0 (mem_singleton y')
    linarith
  have hy'_V' : y' ∈ V' := by
    by_contra hnV'
    have h1 : ψ y' = 1 := hψ1 hnV'
    linarith
  have hy_ext : extFun f.symm hfs.1 y = x :=
    (fiber_unique_of_not_multi hfs.1 hyS' ((graph_swap f x y).2 hyGx)).symm
  have hy'_ext : extFun f.symm hfs.1 y' = x :=
    (fiber_unique_of_not_multi hfs.1 (hVS' hy'_V'.1) ((graph_swap f x y').2 hy'Gx)).symm
  exact hy'_ne_y (hV_inj hy'_V'.1 hyV (hy'_ext.trans hy_ext.symm))

end OMA.P_mo_318788_R1_H2_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_318788_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro ⟨hRem, hHart⟩ m l X Y _ _ _ _ _ _ e g f he hg ce cg hf hfs hconnX hconnY hSc hS'c k
  have hS_emp :=
    OMA.P_mo_318788_R1_H2_R1_H1_R1_H1_R1_H3.empty_multiLocus_of_countable
      hRem hHart he hg ce cg hf hfs hconnX hS'c
  have hS'_emp :=
    OMA.P_mo_318788_R1_H2_R1_H1_R1_H1_R1_H3.empty_multiLocus_of_countable
      hRem hHart hg he cg ce hfs hf hconnY hSc
  exact OMA.P_mo_318788_R1_H2_R1_H1_R1_H1_R1_H3.betti_eq_of_no_multi
    f hf.1 hfs.1 hS_emp hS'_emp k
