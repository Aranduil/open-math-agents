import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @bigdegenenergy
namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology unitInterval Graph
universe u v w
noncomputable def componentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  (connectedComponentIn F) '' F
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology
universe u
def IsJordanSplit {S : Type u} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F
end PaperLib.GraphMinor.Surface
end
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex
universe u
def HasLogOn {T : Type u} [TopologicalSpace T] (X : Set T) (f : T → ℂ) : Prop :=
  ∃ g : T → ℂ, ContinuousOn g X ∧ ∀ x ∈ X, f x = exp (g x)
section Basic
variable {T : Type u} [TopologicalSpace T] {X Y : Set T} {f f₁ f₂ : T → ℂ}
theorem HasLogOn.mono (h : HasLogOn Y f) (hX : X ⊆ Y) : HasLogOn X f := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨g, hg.mono hX, fun x hx => hf x (hX hx)⟩
theorem HasLogOn.congr (h : HasLogOn X f₁) (hf : ∀ x ∈ X, f₂ x = f₁ x) : HasLogOn X f₂ := by
  obtain ⟨g, hg, hf'⟩ := h
  exact ⟨g, hg, fun x hx => (hf x hx).trans (hf' x hx)⟩
theorem HasLogOn.mul (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x * f₂ x := by
  obtain ⟨g₁, hg₁, hf₁⟩ := h₁
  obtain ⟨g₂, hg₂, hf₂⟩ := h₂
  exact ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, fun x hx => by
    simp only [hf₁ x hx, hf₂ x hx, exp_add]⟩
theorem HasLogOn.inv (h : HasLogOn X f) : HasLogOn X fun x => (f x)⁻¹ := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨fun x => - g x, hg.neg, fun x hx => by
    simp only [hf x hx, exp_neg]⟩
theorem HasLogOn.div (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x / f₂ x := by
  simpa [div_eq_mul_inv] using h₁.mul h₂.inv
theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) : HasLogOn X fun _ => c :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => (exp_log hc).symm⟩
theorem hasLogOn_of_slitPlane (hf : ContinuousOn f X) (h : ∀ x ∈ X, f x ∈ slitPlane) :
    HasLogOn X f :=
  ⟨fun x => log (f x), hf.clog h, fun x hx => (exp_log (slitPlane_ne_zero (h x hx))).symm⟩
theorem eq_of_exp_eq_one {g : T → ℂ} (hX : IsPreconnected X) (hg : ContinuousOn g X)
    (h : ∀ x ∈ X, exp (g x) = 1) {x y : T} (hx : x ∈ X) (hy : y ∈ X) : g x = g y := by
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint : ∀ x ∈ X, ∃ n : ℤ, g x = n * (2 * Real.pi * I) := fun x hx =>
    Complex.exp_eq_one_iff.mp (h x hx)
  have hre : ContinuousOn (fun x => (g x / (2 * Real.pi * I)).re) X :=
    Complex.continuous_re.comp_continuousOn (hg.div_const _)
  have himg : (fun x => (g x / (2 * Real.pi * I)).re) '' X ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, ?_⟩
    change _ = (g x / (2 * Real.pi * I)).re
    rw [hn, mul_div_assoc, div_self hpi, mul_one]
    simp
  have htd : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hsub := htd _ himg (hX.image _ hre)
  have heq := hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  obtain ⟨n, hn⟩ := hint x hx
  obtain ⟨k, hk⟩ := hint y hy
  have hdiv : ∀ n : ℤ, ((n : ℂ) * (2 * Real.pi * I) / (2 * Real.pi * I)).re = n := fun n => by
    rw [mul_div_assoc, div_self hpi, mul_one]
    simp
  have heq' : (g x / (2 * Real.pi * I)).re = (g y / (2 * Real.pi * I)).re := heq
  rw [hn, hk, hdiv, hdiv, Int.cast_inj] at heq'
  have heq := heq'
  rw [hn, hk, heq]
theorem hasLogOn_iff_subtype {K : Set T} {f : T → ℂ} :
    HasLogOn K f ↔ ∃ g : C(K, ℂ), ∀ x : K, f x = exp (g x) := by
  classical
  constructor
  · rintro ⟨g, hg, hf⟩
    exact ⟨⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩, fun x => hf x x.2⟩
  · rintro ⟨g, hf⟩
    refine ⟨fun x => if h : x ∈ K then g ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext x
      simp [Set.domRestrict, x.2]
    · simp only [hx, dite_true]
      exact hf ⟨x, hx⟩
end Basic
section Homotopy
theorem exists_log_of_homotopy {A : Type u} [TopologicalSpace A] (H : C(unitInterval × A, ℂ))
    (h0 : ∀ a, H (0, a) = 1) (hne : ∀ p, H p ≠ 0) :
    ∃ g : C(unitInterval × A, ℂ), (∀ p, exp (g p) = H p) ∧ ∀ a, g (0, a) = 0 := by
  let H' : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, hne p⟩, by fun_prop⟩
  have hH0 : ∀ a, H' (0, a) = (fun z : ℂ => (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}))
      ((ContinuousMap.const A (0 : ℂ)) a) := by
    intro a
    apply Subtype.ext
    simp [H', h0]
  let G := isCoveringMap_exp.liftHomotopy H' (ContinuousMap.const A (0 : ℂ)) hH0
  refine ⟨G, fun p => ?_, fun a => ?_⟩
  · have := congr_fun (isCoveringMap_exp.liftHomotopy_lifts H' (ContinuousMap.const A (0 : ℂ)) hH0)
        p
    exact congr_arg Subtype.val this
  · exact isCoveringMap_exp.liftHomotopy_zero H' (ContinuousMap.const A (0 : ℂ)) hH0 a
variable {T : Type u} [TopologicalSpace T]
theorem hasLogOn_of_homotopy {K : Set T} (H : unitInterval → T → ℂ)
    (hc : ContinuousOn (fun p : unitInterval × T => H p.1 p.2) (univ ×ˢ K))
    (h0 : ∀ x ∈ K, H 0 x = 1) (hne : ∀ t, ∀ x ∈ K, H t x ≠ 0) :
    HasLogOn K (H 1) := by
  rw [hasLogOn_iff_subtype]
  let H' : C(unitInterval × K, ℂ) := ⟨fun p => H p.1 p.2.1, by
    have : Continuous (fun p : unitInterval × K => ((p.1, p.2.1) : unitInterval × T)) := by fun_prop
    exact hc.comp_continuous this fun p => ⟨mem_univ _, p.2.2⟩⟩
  obtain ⟨g, hg, -⟩ := exists_log_of_homotopy H' (fun a => h0 a a.2)
    (fun p => hne p.1 p.2 p.2.2)
  exact ⟨⟨fun x => g (1, x), by fun_prop⟩, fun x => (hg (1, x)).symm⟩
theorem hasLogOn_univ_of_ne_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : HasLogOn univ f := by
  have h := hasLogOn_of_homotopy (K := (univ : Set E))
    (fun t x => f ((t : ℝ) • x) / f 0)
    (by apply Continuous.continuousOn; fun_prop)
    (fun x _ => by simp [hne 0]) (fun t x _ => div_ne_zero (hne _) (hne 0))
  have h2 := h.mul (hasLogOn_const (hne 0))
  refine h2.congr fun x _ => ?_
  simp [hne 0]
theorem hasLogOn_image {T' : Type*} [TopologicalSpace T'] [T2Space T'] {K : Set T}
    (hK : IsCompact K)
    {g : T → T'} (hg : ContinuousOn g K) (hinj : InjOn g K) {f : T' → ℂ}
    (h : HasLogOn K fun x => f (g x)) : HasLogOn (g '' K) f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e₀ : K ≃ g '' K := Equiv.Set.imageOfInjOn g K hinj
  have he₀ : Continuous e₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  let e : K ≃ₜ g '' K := he₀.homeoOfEquivCompactToT2
  obtain ⟨l, hl⟩ := hasLogOn_iff_subtype.mp h
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (e.symm y), by fun_prop⟩, fun y => ?_⟩
  have h1 := hl (e.symm y)
  have h2 : g (e.symm y).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
  rw [← h2]
  exact h1
end Homotopy
section Circle
theorem eq_zero_of_hasLogOn_sphere {a : ℂ} {R : ℝ} (hR : 0 < R) {m : ℤ}
    (h : HasLogOn (Metric.sphere a R) fun z => (z - a) ^ m) : m = 0 := by
  obtain ⟨g, hg, hf⟩ := h
  let c : ℝ → ℂ := fun t => a + R * exp (t * I)
  have hc : Continuous c := by fun_prop
  have hmem : ∀ t, c t ∈ Metric.sphere a R := fun t => by
    simp only [Metric.mem_sphere, dist_eq_norm, c, add_sub_cancel_left, norm_mul, norm_real,
      norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  let k : ℝ → ℂ := fun t => g (c t) - m * (t * I) - m * log R
  have hk : Continuous k := by
    have : Continuous fun t => g (c t) := hg.comp_continuous hc hmem
    exact (this.sub (continuous_const.mul (continuous_ofReal.mul continuous_const))).sub
      continuous_const
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hexp : ∀ t ∈ (univ : Set ℝ), exp (k t) = 1 := by
    intro t _
    have h1 : (c t - a) ^ m = _ := hf (c t) (hmem t)
    have h2 : c t - a = R * exp (t * I) := by simp [c]
    rw [h2, mul_zpow] at h1
    have h3 : exp (m * (t * I)) = exp (t * I) ^ m := exp_int_mul _ _
    have h4 : exp (m * log R) = (R : ℂ) ^ m := by rw [exp_int_mul, exp_log hR']
    simp only [k]
    rw [exp_sub, exp_sub, ← h1, h3, h4]
    have h5 : exp (t * I) ≠ 0 := exp_ne_zero _
    have h6 : (R : ℂ) ^ m ≠ 0 := zpow_ne_zero _ hR'
    have h7 : exp (t * I) ^ m ≠ 0 := zpow_ne_zero _ h5
    field_simp
  have heq := eq_of_exp_eq_one isPreconnected_univ hk.continuousOn hexp
    (mem_univ (2 * Real.pi)) (mem_univ 0)
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp only [c]
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  simp only [k, hc2] at heq
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (m : ℂ) * (2 * Real.pi * I) = 0 := by
    push_cast at heq
    linear_combination -heq
  have hm : (m : ℂ) = 0 := (mul_eq_zero.mp this).resolve_right hpi
  exact_mod_cast hm
end Circle
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
theorem isOpen_component {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    IsOpen (connectedComponentIn Kᶜ a) :=
  hK.isOpen_compl.connectedComponentIn
theorem frontier_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro x hx
  by_contra hxK
  have hU := isOpen_component hK a
  rw [hU.frontier_eq] at hx
  have hV := isOpen_component hK x
  have hxV : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 _ hV hxV
  have h1 := connectedComponentIn_eq hyU
  have h2 := connectedComponentIn_eq hyV
  exact hx.2 (by rw [h1, ← h2]; exact hxV)
theorem closure_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro x hx
  by_cases h : x ∈ connectedComponentIn Kᶜ a
  · exact Or.inl h
  · refine Or.inr (frontier_component_subset hK a ⟨hx, fun hi => h ?_⟩)
    exact interior_subset hi
theorem hasLogOn_div_of_same_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∈ connectedComponentIn Kᶜ a) :
    HasLogOn K fun z => (z - b) / (z - a) := by
  have hU := isOpen_component hK a
  have hconn : IsPathConnected (connectedComponentIn Kᶜ a) :=
    (hU.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn a (mem_connectedComponentIn ha) b hb
  have hγK : ∀ t, γ t ∉ K := fun t h => connectedComponentIn_subset _ _ (hγ t) h
  have hne : ∀ z ∈ K, z - a ≠ 0 := fun z hz h => ha (by rwa [sub_eq_zero.mp h] at hz)
  have h := hasLogOn_of_homotopy (K := K) (fun t z => (z - γ t) / (z - a))
    (by
      apply ContinuousOn.div
      · exact (continuous_snd.continuousOn).sub
          (γ.continuous.comp continuous_fst).continuousOn
      · exact (continuous_snd.continuousOn).sub continuousOn_const
      · rintro ⟨t, z⟩ ⟨-, hz⟩
        exact hne z hz)
    (fun z hz => by
      simp only [γ.source]
      exact div_self (hne z hz))
    (fun t z hz => div_ne_zero (fun h => hγK t (by rwa [sub_eq_zero.mp h] at hz)) (hne z hz))
  simpa using h
theorem eq_zero_of_hasLogOn_frontier {U : Set ℂ} {a : ℂ} {m : ℤ} {h : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hh : ContinuousOn h (closure U)) (hne : ∀ z ∈ closure U, h z ≠ 0)
    (hlog : HasLogOn (frontier U) fun z => (z - a) ^ m / h z) : m = 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ := hasLogOn_iff_subtype.mp hlog
  obtain ⟨G, hG⟩ := g₀.exists_restrict_eq isClosed_frontier
  have hGeq : ∀ z (hz : z ∈ frontier U), G z = g₀ ⟨z, hz⟩ := fun z hz => by
    rw [← hG]; rfl
  let F : ℂ → ℂ := fun z => if z ∈ U then h z * exp (G z) else (z - a) ^ m
  have haU : ∀ z ∈ closure Uᶜ, z - a ≠ 0 := by
    intro z hz hza
    rw [closure_compl] at hz
    apply hz
    rw [hU.interior_eq, sub_eq_zero.mp hza]
    exact ha
  have hF : Continuous F := by
    refine continuous_if ?_ ?_ ?_
    · intro z hz
      have hz' : z ∈ frontier U := hz
      have h1 := hg₀ ⟨z, hz'⟩
      have h2 : z ∈ closure U := hz'.1
      rw [hGeq z hz']
      change _ = (z - a) ^ m
      have h3 : (z - a) ^ m / h z = exp (g₀ ⟨z, hz'⟩) := h1
      rw [← h3]
      field_simp [hne z h2]
    · exact hh.mul (G.continuous.comp continuous_id |>.cexp).continuousOn
    · refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m ?_
      intro z hz
      exact Or.inl (haU z hz)
  have hFne : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ U
    · simp only [F, hz, ite_true]
      exact mul_ne_zero (hne z (subset_closure hz)) (exp_ne_zero _)
    · simp only [F, hz, ite_false]
      exact zpow_ne_zero _ (haU z (subset_closure hz))
  obtain ⟨R, hR⟩ := hb.subset_ball a
  have hRpos : 0 < R := by
    have := hR ha
    exact pos_of_mem_ball this
  refine eq_zero_of_hasLogOn_sphere (a := a) hRpos ?_
  refine ((hasLogOn_univ_of_ne_zero hF hFne).mono (subset_univ _)).congr fun z hz => ?_
  have hzU : z ∉ U := fun h' => by
    have h1 := hR h'
    rw [mem_ball] at h1
    rw [mem_sphere] at hz
    linarith
  simp [F, hzU]
theorem isPreconnected_compl_closedBall (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected (closedBall (0 : ℂ) R)ᶜ := by
  have h : (closedBall (0 : ℂ) R)ᶜ =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioi R ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      mem_Ioi, mem_univ, and_true, Prod.exists]
    constructor
    · intro hz
      exact ⟨‖z‖, arg z, hz, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, hr, rfl⟩
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hR.trans_lt hr)]
      exact hr
  rw [h]
  refine ((isPreconnected_Ioi).prod isPreconnected_univ).image _ ?_
  apply Continuous.continuousOn
  fun_prop
theorem component_bounded_or {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    Bornology.IsBounded (connectedComponentIn Kᶜ a) ∨
      Bornology.IsBounded (connectedComponentIn Kᶜ b) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R', hR'pos, hR'⟩ : ∃ R' : ℝ, 0 ≤ R' ∧ K ⊆ closedBall (0 : ℂ) R' :=
    ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hE := isPreconnected_compl_closedBall R' hR'pos
  have hEK : (closedBall (0 : ℂ) R')ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hR'
  by_contra hcon
  push Not at hcon
  have key : ∀ c, c ∉ K → ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      (closedBall (0 : ℂ) R')ᶜ ⊆ connectedComponentIn Kᶜ c := by
    intro c hc hunb
    have : ∃ x ∈ connectedComponentIn Kᶜ c, x ∈ (closedBall (0 : ℂ) R')ᶜ := by
      by_contra hno
      push Not at hno
      exact hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := R')).subset fun x hx => by
        simpa using hno x hx)
    obtain ⟨x, hxc, hxE⟩ := this
    have h1 := hE.subset_connectedComponentIn hxE hEK
    rw [← connectedComponentIn_eq hxc] at h1
    exact h1
  have h1 := key a ha hcon.1
  have h2 := key b hb hcon.2
  obtain ⟨y, hy⟩ : ((closedBall (0 : ℂ) R')ᶜ).Nonempty := by
    refine ⟨((R' + 1 : ℝ) : ℂ), ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
      not_le]
    rw [abs_of_pos (by linarith)]
    linarith
  exact hab ((connectedComponentIn_eq (h1 hy)).trans (connectedComponentIn_eq (h2 hy)).symm)
theorem notMem_closure_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    b ∉ closure (connectedComponentIn Kᶜ a) := by
  intro h
  rcases closure_component_subset hK a h with h | h
  · exact hab (connectedComponentIn_eq h)
  · exact hb h
theorem component_eq_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∉ K) (hlog : HasLogOn K fun z => (z - a) / (z - b)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  by_contra hab
  have main : ∀ {a b : ℂ}, a ∉ K → b ∉ K →
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b →
      Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      HasLogOn K (fun z => (z - a) / (z - b)) → False := by
    intro a b ha hb hab hbd hlog
    have hne : ∀ z ∈ closure (connectedComponentIn Kᶜ a), z - b ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h
      exact notMem_closure_component hK.isClosed hb hab (h ▸ hz)
    have := eq_zero_of_hasLogOn_frontier (m := 1) (isOpen_component hK.isClosed a) hbd
      (mem_connectedComponentIn ha)
      (h := fun z => z - b) (continuousOn_id.sub continuousOn_const) hne
      ((hlog.mono (frontier_component_subset hK.isClosed a)).congr fun z _ => by simp)
    exact one_ne_zero this
  rcases component_bounded_or hK ha hb hab with h | h
  · exact main ha hb hab h hlog
  · refine main hb ha (Ne.symm hab) h (hlog.inv.congr fun z _ => ?_)
    rw [inv_div]
theorem inter_frontier_nonempty_of_isPreconnected {T : Type*} [TopologicalSpace T] {C U : Set T}
    (hC : IsPreconnected C) (hin : (C ∩ U).Nonempty) (hout : (C ∩ Uᶜ).Nonempty) :
    (C ∩ frontier U).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  obtain ⟨x, hxC, hxU⟩ := hin
  obtain ⟨y, hyC, hyU⟩ := hout
  have hin' : x ∈ interior U := by
    by_contra h
    have : x ∈ C ∩ frontier U := ⟨hxC, subset_closure hxU, h⟩
    rw [hcon] at this
    exact this
  have hout' : y ∉ closure U := fun h => by
    have : y ∈ C ∩ frontier U := ⟨hyC, h, fun h' => hyU (interior_subset h')⟩
    rw [hcon] at this
    exact this
  have hdisj : Disjoint (interior U) (closure U)ᶜ :=
    Set.disjoint_left.mpr fun z hz hz' => hz' (subset_closure (interior_subset hz))
  have hsub : C ⊆ interior U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ interior U
    · exact Or.inl h
    · refine Or.inr fun h' => ?_
      have : z ∈ C ∩ frontier U := ⟨hz, h', h⟩
      rw [hcon] at this
      exact this
  have := hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hsub
    ⟨x, hxC, hin'⟩ hyC
  exact hout' (subset_closure (interior_subset this))
end PaperLib.GraphMinor.Surface
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem isCompact_of_oArc (φ : Circle ≃ₜ F) : IsCompact F := by
  have : CompactSpace F := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr this
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem componentsIn_eq_pair {T : Type u} [TopologicalSpace T] {X U V : Set T} (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V) (hUn : U.Nonempty)
    (hVn : V.Nonempty) (hdisj : Disjoint U V) (hX : X = U ∪ V) :
    componentsIn X = {U, V} := by
  have key : ∀ {U V : Set T}, IsOpen U → IsOpen V → IsPreconnected U → Disjoint U V →
      ∀ x ∈ U, connectedComponentIn (U ∪ V) x = U := by
    intro U V hU hV hUc hdisj x hx
    refine Subset.antisymm ?_ (hUc.subset_connectedComponentIn hx subset_union_left)
    have hC := isPreconnected_connectedComponentIn (F := U ∪ V) (x := x)
    have hsub := connectedComponentIn_subset (U ∪ V) x
    have := hC.subset_left_of_subset_union hU hV hdisj hsub
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    exact this
  subst hX
  ext C
  simp only [componentsIn, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (key hU hV hUc hdisj x hx)
    · right
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hUn
      exact ⟨x, Or.inl hx, key hU hV hUc hdisj x hx⟩
    · obtain ⟨x, hx⟩ := hVn
      refine ⟨x, Or.inr hx, ?_⟩
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
noncomputable def upperArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (Real.pi * t))).1, by fun_prop⟩
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem upperArc_zero_ne_one (φ : Circle ≃ₜ F) : upperArc φ 0 ≠ upperArc φ 1 := by
  intro h
  have h1 : Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    φ.injective (Subtype.ext h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  simp only [Icc.coe_zero, mul_zero, Icc.coe_one, mul_one] at hm
  have hpi := Real.pi_pos
  have h2 : (2 * m + 1 : ℝ) = 0 := by
    have : Real.pi * (2 * m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hpi.ne'
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
private theorem div_sub_continuousOn {K : Set ℂ} {a b : ℂ} (hb : b ∉ K) :
    ContinuousOn (fun z => (z - a) / (z - b)) K := by
  refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  exact hb (by rwa [sub_eq_zero.mp h] at hz)
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
noncomputable def lowerArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (-(Real.pi * t)))).1, by fun_prop⟩
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem lowerArc_zero (φ : Circle ≃ₜ F) : lowerArc φ 0 = upperArc φ 0 := by
  change (φ (Circle.exp (-(Real.pi * ((0 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)))).1
  simp
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
private theorem semicircle_inter {s t : unitInterval} (h : Circle.exp (Real.pi * s) =
    Circle.exp (-(Real.pi * t))) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_pos
  have hs := s.2
  have ht := t.2
  have hst : (s : ℝ) + t = 2 * m := by
    have : Real.pi * ((s : ℝ) + t) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hm0 : (0 : ℝ) ≤ m := by linarith [hs.1, ht.1]
  have hm1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.2]
  have hm0' : 0 ≤ m := by exact_mod_cast hm0
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · left
    simp only [Int.cast_zero, mul_zero] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [ht.1, hs.1]),
      Subtype.ext (show (t : ℝ) = 0 by linarith [ht.1, hs.1])⟩
  · right
    simp only [Int.cast_one, mul_one] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [ht.2, hs.2]),
      Subtype.ext (show (t : ℝ) = 1 by linarith [ht.2, hs.2])⟩
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem lowerArc_one (φ : Circle ≃ₜ F) : lowerArc φ 1 = upperArc φ 1 := by
  have h3 : Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  change (φ (Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))))).1 =
      (φ (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)))).1
  rw [h3]
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem range_upper_inter_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∩ range (lowerArc φ) = {upperArc φ 0, upperArc φ 1} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have h : Circle.exp (Real.pi * s) = Circle.exp (-(Real.pi * t)) :=
      φ.injective (Subtype.ext ht.symm)
    rcases semicircle_inter h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h1 := lowerArc_zero φ
    have h2 := lowerArc_one φ
    rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, h1⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, h2⟩⟩
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
private theorem exponent_eq_zero (hF : IsClosed F) {a b c : ℂ} (hb : b ∉ F) (hc : c ∉ F)
    (ha : a ∉ F) (hbdd : Bornology.IsBounded (connectedComponentIn Fᶜ a))
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c) {m₁ m₂ : ℤ}
    (hlog : HasLogOn F fun z => ((z - a) / (z - c)) ^ m₁ * ((z - b) / (z - c)) ^ m₂) : m₁ = 0 := by
  have hbU := notMem_closure_component hF hb hab
  have hcU := notMem_closure_component hF hc hac
  have hbne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - b ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hbU (h ▸ hz)
  have hcne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - c ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hcU (h ▸ hz)
  refine eq_zero_of_hasLogOn_frontier (isOpen_component hF a) hbdd (mem_connectedComponentIn ha)
    (h := fun z => (z - c) ^ m₁ * (z - b) ^ (-m₂) * (z - c) ^ m₂) ?_ ?_
    ((hlog.mono (frontier_component_subset hF a)).congr fun z hz => ?_)
  · refine ((ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₁
      fun z hz => Or.inl (hcne z hz)).mul (ContinuousOn.zpow₀
      (continuousOn_id.sub continuousOn_const) (-m₂) fun z hz => Or.inl (hbne z hz))).mul
      (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₂
      fun z hz => Or.inl (hcne z hz))
  · intro z hz
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hcne z hz)) (zpow_ne_zero _ (hbne z hz)))
      (zpow_ne_zero _ (hcne z hz))
  · have hzcl : z ∈ closure (connectedComponentIn Fᶜ a) := by
      exact (frontier_subset_closure hz)
    have h1 := hcne z hzcl
    have h2 := hbne z hzcl
    rw [div_zpow, div_zpow, zpow_neg]
    have h3 := zpow_ne_zero m₁ h1
    have h4 := zpow_ne_zero m₂ h1
    have h5 := zpow_ne_zero m₂ h2
    field_simp
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
theorem hasLogOn_union {T : Type u} [TopologicalSpace T] {A B : Set T} (hA : IsClosed A)
    (hB : IsClosed B) {f gA gB : T → ℂ} (hgA : ContinuousOn gA A) (hgB : ContinuousOn gB B)
    (hfA : ∀ x ∈ A, f x = exp (gA x)) (hfB : ∀ x ∈ B, f x = exp (gB x))
    (hag : ∀ x ∈ A ∩ B, gA x = gB x) : HasLogOn (A ∪ B) f := by
  classical
  let g : T → ℂ := fun x => if x ∈ A then gA x else gB x
  have h1 : ContinuousOn g A := hgA.congr fun x hx => by simp [g, hx]
  have h2 : ContinuousOn g B := hgB.congr fun x hx => by
    by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hag x ⟨h, hx⟩
    · simp [g, h]
  refine ⟨g, h1.union_of_isClosed h2 hA hB, ?_⟩
  rintro x (hx | hx)
  · simp only [g, hx, ite_true]
    exact hfA x hx
  · by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hfA x h
    · simp only [g, h, ite_false]
      exact hfB x hx
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
theorem exists_zpow_mul_zpow_hasLogOn {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) {p q : T} (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hinter : A ∩ B = {p, q}) {f₁ f₂ : T → ℂ}
    (h1A : HasLogOn A f₁) (h1B : HasLogOn B f₁) (h2A : HasLogOn A f₂) (h2B : HasLogOn B f₂) :
    ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ HasLogOn (A ∪ B) fun x => f₁ x ^ m₁ * f₂ x ^ m₂ := by
  obtain ⟨g1A, c1A, e1A⟩ := h1A
  obtain ⟨g1B, c1B, e1B⟩ := h1B
  obtain ⟨g2A, c2A, e2A⟩ := h2A
  obtain ⟨g2B, c2B, e2B⟩ := h2B
  have hint : ∀ {f gA gB : T → ℂ}, (∀ x ∈ A, f x = exp (gA x)) → (∀ x ∈ B, f x = exp (gB x)) →
      ∀ x ∈ A ∩ B, ∃ n : ℤ, gA x - gB x = n * (2 * Real.pi * I) := by
    intro f gA gB hA hB x hx
    refine Complex.exp_eq_one_iff.mp ?_
    rw [exp_sub, ← hA x hx.1, ← hB x hx.2]
    have : exp (gB x) ≠ 0 := exp_ne_zero _
    rw [← hB x hx.2] at this
    exact div_self this
  obtain ⟨n1p, h1p⟩ := hint e1A e1B p hp
  obtain ⟨n1q, h1q⟩ := hint e1A e1B q hq
  obtain ⟨n2p, h2p⟩ := hint e2A e2B p hp
  obtain ⟨n2q, h2q⟩ := hint e2A e2B q hq
  set n₁ := n1q - n1p
  set n₂ := n2q - n2p
  obtain ⟨m₁, m₂, hm, hzero⟩ : ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ m₁ * n₁ + m₂ * n₂ = 0 := by
    by_cases h : n₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨n₂, -n₁, Or.inr (neg_ne_zero.mpr h), by ring⟩
  let c : ℂ := ((m₁ * n1p + m₂ * n2p : ℤ) : ℂ) * (2 * Real.pi * I)
  have hexpc : exp c = 1 := Complex.exp_eq_one_iff.mpr ⟨_, rfl⟩
  have hzero' : (m₁ : ℂ) * ((n1q : ℂ) - n1p) + (m₂ : ℂ) * ((n2q : ℂ) - n2p) = 0 := by
    have : ((m₁ * n₁ + m₂ * n₂ : ℤ) : ℂ) = 0 := by rw [hzero]; simp
    simpa [n₁, n₂] using this
  refine ⟨m₁, m₂, hm, ?_⟩
  refine hasLogOn_union (gA := fun x => (m₁ : ℂ) * g1A x + (m₂ : ℂ) * g2A x)
    (gB := fun x => (m₁ : ℂ) * g1B x + (m₂ : ℂ) * g2B x + c) hA hB
    ((continuousOn_const.mul c1A).add (continuousOn_const.mul c2A))
    (((continuousOn_const.mul c1B).add (continuousOn_const.mul c2B)).add continuousOn_const)
    (fun x hx => by
      simp only [e1A x hx, e2A x hx, exp_add, exp_int_mul])
    (fun x hx => by
      simp only [e1B x hx, e2B x hx, exp_add, exp_int_mul, hexpc, mul_one]) ?_
  rw [hinter]
  rintro x (rfl | rfl)
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1p + (m₂ : ℂ) * h2p
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1q + (m₂ : ℂ) * h2q +
      (2 * Real.pi * I) * hzero'
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
theorem circle_mem_slitPlane {z : Circle} (hz : (z : ℂ) ≠ -1) : (z : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : normSq (z : ℂ) = 1 := Circle.normSq_coe z
  rw [normSq_apply, h2] at h3
  have h4 : (z : ℂ).re = -1 := by nlinarith
  exact hz (Complex.ext (by simp [h4]) (by simp [h2]))
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
theorem hasLogOn_diff_point {T : Type u} [TopologicalSpace T] {F : Set T} (φ : Circle ≃ₜ F)
    {f : T → ℂ} (hf : ContinuousOn f F) (hne : ∀ x ∈ F, f x ≠ 0) {x : T} (hx : x ∈ F) :
    HasLogOn (F \ {x}) f := by
  set w : Circle := φ.symm ⟨x, hx⟩ * Circle.exp Real.pi with hw
  let u : ℝ → ℂ := fun t => f (φ (w * Circle.exp t) : T)
  have hu : Continuous u := hf.comp_continuous (by fun_prop) fun t => (φ _).2
  obtain ⟨l, hl, hul⟩ := hasLogOn_univ_of_ne_zero hu fun t => hne _ (φ _).2
  have hlc : Continuous l := continuousOn_univ.mp hl
  let c : (F \ {x} : Set T) → Circle := fun y => φ.symm ⟨y.1, y.2.1⟩ * w⁻¹
  have hc : Continuous c := by fun_prop
  have hsl : ∀ y, ((c y : Circle) : ℂ) ∈ slitPlane := by
    intro y
    refine circle_mem_slitPlane fun h => y.2.2 ?_
    have h1 : c y = Circle.exp Real.pi := by
      apply Circle.ext
      rw [h, Circle.coe_exp, exp_pi_mul_I]
    have h2 : φ.symm ⟨y.1, y.2.1⟩ = φ.symm ⟨x, hx⟩ := by
      have h3 : φ.symm ⟨y.1, y.2.1⟩ = c y * w := by simp [c]
      rw [h3, h1, hw, mul_comm, mul_assoc]
      have h4 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
        rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      rw [h4, mul_one]
    have h5 := φ.symm.injective h2
    exact congr_arg Subtype.val h5
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (arg (c y)), ?_⟩, fun y => ?_⟩
  · refine hlc.comp (continuous_iff_continuousAt.mpr fun y => ?_)
    have hcc : Continuous fun y => ((c y : Circle) : ℂ) := by fun_prop
    exact ContinuousAt.comp (f := fun y => ((c y : Circle) : ℂ)) (g := arg)
      (continuousAt_arg (hsl y)) hcc.continuousAt
  · have h1 := hul (arg (c y)) (mem_univ _)
    have h2 : w * Circle.exp (arg (c y)) = φ.symm ⟨y.1, y.2.1⟩ := by
      rw [Circle.exp_arg]
      simp [c]
    simp only [u, h2, Homeomorph.apply_symm_apply] at h1
    exact h1
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
private theorem hasLogOn_semicircles (φ : Circle ≃ₜ F) {f : ℂ → ℂ} (hf : ContinuousOn f F)
    (hne : ∀ x ∈ F, f x ≠ 0) :
    HasLogOn (range (upperArc φ)) f ∧ HasLogOn (range (lowerArc φ)) f := by
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : m ≠ 0 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  have hm1 : m ≠ 1 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  constructor
  · refine (hasLogOn_diff_point φ hf hne (x := lowerArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * t) = Circle.exp (-(Real.pi * m)) :=
      φ.injective (Subtype.ext h)
    rcases semicircle_inter h' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hm0 h2
    · exact hm1 h2
  · refine (hasLogOn_diff_point φ hf hne (x := upperArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * m) = Circle.exp (-(Real.pi * t)) :=
      (φ.injective (Subtype.ext h)).symm
    rcases semicircle_inter h' with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact hm0 h2
    · exact hm1 h2
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
private theorem exists_semicircle (w : Circle) :
    ∃ t : unitInterval, w = Circle.exp (Real.pi * t) ∨ w = Circle.exp (-(Real.pi * t)) := by
  have hpi := Real.pi_pos
  have hdiv : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi → θ / Real.pi ∈ unitInterval := fun h0 h1 =>
    ⟨div_nonneg h0 hpi.le, (div_le_one hpi).mpr h1⟩
  rcases le_total 0 (arg (w : ℂ)) with h | h
  · refine ⟨⟨_, hdiv h (arg_le_pi _)⟩, Or.inl ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]
  · refine ⟨⟨_, hdiv (neg_nonneg.mpr h) (by linarith [neg_pi_lt_arg (w : ℂ)])⟩, Or.inr ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', neg_neg, Circle.exp_arg]
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem range_upper_union_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∪ range (lowerArc φ) = F := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact (φ _).2
  · intro hx
    obtain ⟨t, ht | ht⟩ := exists_semicircle (φ.symm ⟨x, hx⟩)
    · refine Or.inl ⟨t, ?_⟩
      change (φ (Circle.exp (Real.pi * t))).1 = x
      rw [← ht]; simp
    · refine Or.inr ⟨t, ?_⟩
      change (φ (Circle.exp (-(Real.pi * t)))).1 = x
      rw [← ht]; simp
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
private theorem div_sub_ne_zero {K : Set ℂ} {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K) :
    ∀ z ∈ K, (z - a) / (z - b) ≠ 0 := by
  intro z hz
  refine div_ne_zero (fun h => ha ?_) (fun h => hb ?_)
  · rwa [sub_eq_zero.mp h] at hz
  · rwa [sub_eq_zero.mp h] at hz
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem component_eq_or_eq (φ : Circle ≃ₜ F) {a b c : ℂ} (ha : a ∉ F) (hb : b ∉ F) (hc : c ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c)
    (hbc : connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c) : False := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have main : ∀ {a b c : ℂ}, a ∉ F → b ∉ F → c ∉ F →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c →
      connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c →
      Bornology.IsBounded (connectedComponentIn Fᶜ a) →
      Bornology.IsBounded (connectedComponentIn Fᶜ b) → False := by
    intro a b c ha hb hc hab hac hbc hba hbb
    obtain ⟨h1A, h1B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := a) hc)
      (div_sub_ne_zero ha hc)
    obtain ⟨h2A, h2B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := b) hc)
      (div_sub_ne_zero hb hc)
    have hA : IsClosed (range (upperArc φ)) := (isCompact_range (upperArc φ).continuous).isClosed
    have hB : IsClosed (range (lowerArc φ)) := (isCompact_range (lowerArc φ).continuous).isClosed
    have hinter := range_upper_inter_lower φ
    have hp : upperArc φ 0 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    have hq : upperArc φ 1 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    obtain ⟨m₁, m₂, hm, hlog⟩ := exists_zpow_mul_zpow_hasLogOn hA hB hp hq hinter h1A h1B h2A h2B
    rw [range_upper_union_lower] at hlog
    rcases hm with hm | hm
    · exact hm (exponent_eq_zero hF hb hc ha hba hab hac hlog)
    · refine hm (exponent_eq_zero (m₂ := m₁) hF ha hc hb hbb hab.symm hbc ?_)
      exact hlog.congr fun z _ => mul_comm _ _
  rcases component_bounded_or hcomp ha hb hab with h1 | h1
  · rcases component_bounded_or hcomp hb hc hbc with h2 | h2
    · exact main ha hb hc hab hac hbc h1 h2
    · exact main ha hc hb hac hab hbc.symm h1 h2
  · rcases component_bounded_or hcomp ha hc hac with h2 | h2
    · exact main ha hb hc hab hac hbc h2 h1
    · exact main hb hc ha hbc hab.symm hac.symm h1 h2
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
theorem hasLogOn_sub_sphere {p q : ℂ} {ρ : ℝ} (hpq : ρ < ‖p - q‖) (hρ : 0 < ρ) :
    HasLogOn (sphere p ρ) fun z => z - q := by
  have hne : p - q ≠ 0 := norm_pos_iff.mp (hρ.trans hpq)
  have h : HasLogOn (sphere p ρ) fun z => (z - q) / (p - q) := by
    refine hasLogOn_of_slitPlane (by fun_prop) fun z hz => ?_
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 : (z - q) / (p - q) = 1 + (z - p) / (p - q) := by field_simp; ring
    rw [h1]
    have h2 : ‖(z - p) / (p - q)‖ < 1 := by
      rw [norm_div, hz, div_lt_one (hρ.trans hpq)]
      exact hpq
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h3 := abs_lt.mp ((abs_re_le_norm _).trans_lt h2)
    simp only [add_re, one_re]
    linarith [h3.1]
  refine (h.mul (hasLogOn_const hne)).congr fun z _ => ?_
  field_simp
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
theorem hasLogOn_compl_range (α : C(unitInterval, ℂ)) :
    HasLogOn (range α)ᶜ fun z => (z - α 1) / (z - α 0) := by
  have hne : ∀ t, ∀ z ∈ (range α)ᶜ, z - α t ≠ 0 := fun t z hz h =>
    hz ⟨t, (sub_eq_zero.mp h).symm⟩
  refine hasLogOn_of_homotopy (K := (range α)ᶜ) (fun t z => (z - α t) / (z - α 0)) ?_
    (fun z hz => div_self (hne 0 z hz)) (fun t z hz => div_ne_zero (hne t z hz) (hne 0 z hz))
  apply ContinuousOn.div
  · exact continuous_snd.continuousOn.sub (α.continuous.comp continuous_fst).continuousOn
  · exact continuous_snd.continuousOn.sub continuousOn_const
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hne 0 z hz
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
theorem not_isPreconnected_compl_union {α β : C(unitInterval, ℂ)} {p q : ℂ} (hα0 : α 0 = p) (hα1 : α 1 = q)
    (hβ0 : β 0 = p) (hβ1 : β 1 = q) (hpq : p ≠ q) (hinter : range α ∩ range β = {p, q}) :
    ¬ IsPreconnected (range α ∪ range β)ᶜ := by
  classical
  intro hconn
  have hAc : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hBc : IsClosed (range β) := (isCompact_range β.continuous).isClosed
  obtain ⟨gA, hgA, hfA⟩ := hasLogOn_compl_range α
  obtain ⟨gB, hgB, hfB⟩ := hasLogOn_compl_range β
  simp only [hα0, hα1] at hfA
  simp only [hβ0, hβ1] at hfB
  have hbdd : Bornology.IsBounded (range α ∪ range β) :=
    (isCompact_range α.continuous).isBounded.union (isCompact_range β.continuous).isBounded
  obtain ⟨z₀, hz₀⟩ : ((range α ∪ range β)ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hbdd
    exact NormedSpace.unbounded_univ ℝ ℂ hbdd
  have hsplit : ∀ {z}, z ∈ (range α ∪ range β)ᶜ → z ∈ (range α)ᶜ ∧ z ∈ (range β)ᶜ := fun hz =>
    ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩
  have hratio : ∀ z ∈ (range α ∪ range β)ᶜ, exp (gA z) = exp (gB z) := fun z hz => by
    rw [← hfA z (hsplit hz).1, ← hfB z (hsplit hz).2]
  set c := gA z₀ - gB z₀ with hc
  have hexpc : exp c = 1 := by
    rw [hc, exp_sub, hratio z₀ hz₀, div_self (exp_ne_zero _)]
  have hUo : IsOpen (range α ∪ range β)ᶜ := (hAc.union hBc).isOpen_compl
  have hdiff : ∀ z ∈ (range α ∪ range β)ᶜ, gA z = gB z + c := by
    intro z hz
    have hcontA : ContinuousOn gA (range α ∪ range β)ᶜ := hgA.mono fun w hw => (hsplit hw).1
    have hcontB : ContinuousOn gB (range α ∪ range β)ᶜ := hgB.mono fun w hw => (hsplit hw).2
    have h := eq_of_exp_eq_one (g := fun w => gA w - gB w) hconn (hcontA.sub hcontB)
      (fun w hw => by simp only [exp_sub, hratio w hw]; exact div_self (exp_ne_zero _)) hz hz₀
    rw [hc]
    linear_combination h
  let L : ℂ → ℂ := fun z => if z ∈ range α then gB z + c else gA z
  set ρ := ‖p - q‖ / 2 with hρdef
  have hpqpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hρ : 0 < ρ := by positivity
  have hρlt : ρ < ‖p - q‖ := by rw [hρdef]; linarith
  have hnotp : ∀ z ∈ sphere p ρ, z ≠ p := fun z hz h => by
    rw [mem_sphere, h, dist_self] at hz
    exact hρ.ne hz
  have hnotq : ∀ z ∈ sphere p ρ, z ≠ q := fun z hz h => by
    rw [mem_sphere, h, dist_eq_norm, norm_sub_rev] at hz
    exact hρlt.ne hz.symm
  have hLA : ∀ z ∈ (range α)ᶜ, L =ᶠ[𝓝 z] gA := fun z hz => by
    filter_upwards [hAc.isOpen_compl.mem_nhds hz] with w hw
    have hw' : w ∉ range α := hw
    simp only [L, hw', ite_false]
  have hLB : ∀ z ∈ (range β)ᶜ, L =ᶠ[𝓝 z] fun w => gB w + c := fun z hz => by
    filter_upwards [hBc.isOpen_compl.mem_nhds hz] with w hw
    by_cases h : w ∈ range α
    · simp only [L, h, ite_true]
    · simp only [L, h, ite_false]
      exact hdiff w fun h' => h'.elim h hw
  have hnotB : ∀ z ∈ sphere p ρ, z ∈ range α → z ∈ (range β)ᶜ := fun z hz hza hzb => by
    have : z ∈ ({p, q} : Set ℂ) := hinter ▸ ⟨hza, hzb⟩
    rcases this with h | h
    · exact hnotp z hz h
    · exact hnotq z hz h
  have hLcont : ContinuousOn L (sphere p ρ) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hza : z ∈ range α
    · have hzb := hnotB z hz hza
      exact (((hgB.continuousAt (hBc.isOpen_compl.mem_nhds hzb)).add continuousAt_const)).congr
        (hLB z hzb).symm
    · exact (hgA.continuousAt (hAc.isOpen_compl.mem_nhds hza)).congr (hLA z hza).symm
  have hlogr : HasLogOn (sphere p ρ) fun z => (z - q) / (z - p) := by
    refine ⟨L, hLcont, fun z hz => ?_⟩
    by_cases hza : z ∈ range α
    · simp only [L, hza, ite_true]
      rw [exp_add, hexpc, mul_one]
      exact hfB z (hnotB z hz hza)
    · simp only [L, hza, ite_false]
      exact hfA z hza
  have hfinal : HasLogOn (sphere p ρ) fun z => (z - p) ^ (1 : ℤ) := by
    refine ((hasLogOn_sub_sphere hρlt hρ).div hlogr).congr fun z hz => ?_
    have h1 : z - p ≠ 0 := sub_ne_zero.mpr (hnotp z hz)
    have h2 : z - q ≠ 0 := sub_ne_zero.mpr (hnotq z hz)
    field_simp
  exact one_ne_zero (eq_zero_of_hasLogOn_sphere hρ hfinal)
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem subset_frontier_component (φ : Circle ≃ₜ F) {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b) :
    F ⊆ frontier (connectedComponentIn Fᶜ a) := by
  intro x hx
  by_contra hxU
  have hF := (isCompact_of_oArc φ).isClosed
  set U := connectedComponentIn Fᶜ a with hUdef
  have hUo : IsOpen U := isOpen_component hF a
  have hsub : frontier U ⊆ F := frontier_component_subset hF a
  have hK : IsCompact (frontier U) := (isCompact_of_oArc φ).of_isClosed_subset isClosed_frontier
      hsub
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hbU : b ∉ U := fun h => hab (connectedComponentIn_eq h)
  have hlog : HasLogOn (frontier U) fun z => (z - a) / (z - b) :=
    (hasLogOn_diff_point φ (div_sub_continuousOn hb) (div_sub_ne_zero ha hb) hx).mono
      fun y hy => ⟨hsub hy, fun h => hxU (h ▸ hy)⟩
  have haK : a ∉ frontier U := fun h => ha (hsub h)
  have hbK : b ∉ frontier U := fun h => hb (hsub h)
  have heq := component_eq_of_hasLogOn hK haK hbK hlog
  have hbC : b ∈ connectedComponentIn (frontier U)ᶜ a := by
    rw [heq]; exact mem_connectedComponentIn hbK
  have hC := isPreconnected_connectedComponentIn (F := (frontier U)ᶜ) (x := a)
  obtain ⟨y, hy1, hy2⟩ := inter_frontier_nonempty_of_isPreconnected hC
    ⟨a, mem_connectedComponentIn haK, haU⟩ ⟨b, hbC, hbU⟩
  exact connectedComponentIn_subset _ _ hy1 hy2
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Complex Metric
universe u
variable {F : Set ℂ}
theorem jordan_complex (φ : Circle ≃ₜ F) :
    ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have hnotconn : ¬ IsPreconnected Fᶜ := by
    have h := not_isPreconnected_compl_union (α := upperArc φ) (β := lowerArc φ) rfl rfl
      (lowerArc_zero φ) (lowerArc_one φ) (upperArc_zero_ne_one φ) (range_upper_inter_lower φ)
    rwa [range_upper_union_lower] at h
  have hne : ∃ a b, a ∉ F ∧ b ∉ F ∧ connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b := by
    by_contra hcon
    push Not at hcon
    apply hnotconn
    by_cases hemp : (Fᶜ).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      have : Fᶜ = connectedComponentIn Fᶜ x := by
        refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset _ _)
        rw [hcon x y hx hy]
        exact mem_connectedComponentIn hy
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hne
  obtain ⟨a, b, ha, hb, hab, hbdd⟩ : ∃ a b, a ∉ F ∧ b ∉ F ∧
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b ∧
      Bornology.IsBounded (connectedComponentIn Fᶜ a) := by
    rcases component_bounded_or hcomp ha₀ hb₀ hab₀ with h | h
    · exact ⟨a₀, b₀, ha₀, hb₀, hab₀, h⟩
    · exact ⟨b₀, a₀, hb₀, ha₀, hab₀.symm, h⟩
  have hcover : ∀ c, c ∉ F → c ∈ connectedComponentIn Fᶜ a ∨ c ∈ connectedComponentIn Fᶜ b := by
    intro c hc
    by_contra hcon
    push Not at hcon
    refine component_eq_or_eq φ ha hb hc hab (fun h => hcon.1 ?_) (fun h => hcon.2 ?_)
    · rw [h]; exact mem_connectedComponentIn hc
    · rw [h]; exact mem_connectedComponentIn hc
  have hunion : Fᶜ = connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b := by
    refine Subset.antisymm (fun c hc => hcover c hc) (union_subset ?_ ?_) <;>
      exact connectedComponentIn_subset _ _
  have hdisj : Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) := by
    refine Set.disjoint_left.mpr fun x hxa hxb => hab ?_
    rw [connectedComponentIn_eq hxa, connectedComponentIn_eq hxb]
  refine ⟨_, _, ⟨hab, ?_, ?_, ?_⟩, hbdd, ?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact componentsIn_eq_pair (isOpen_component hF a) (isOpen_component hF b)
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
      ⟨a, mem_connectedComponentIn ha⟩ ⟨b, mem_connectedComponentIn hb⟩ hdisj hunion
  · exact Subset.antisymm (frontier_component_subset hF a) (subset_frontier_component φ ha hb hab)
  · exact Subset.antisymm (frontier_component_subset hF b)
      (subset_frontier_component φ hb ha hab.symm)
  · intro hbddb
    have huniv : (univ : Set ℂ) = F ∪ (connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b) := by
      rw [← hunion, union_compl_self]
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [huniv]
      exact hcomp.isBounded.union (hbdd.union hbddb)
    exact NormedSpace.unbounded_univ ℝ ℂ this
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
universe u v
theorem hasLogOn_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hne : ∀ z ∈ closedBall c r, f z ≠ 0) :
    HasLogOn (closedBall c r) f := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hmem : ∀ (t : unitInterval), ∀ z ∈ closedBall c r, c + (t : ℝ) • (z - c) ∈ closedBall c r := by
    intro t z hz
    have := (convex_closedBall c r).add_smul_sub_mem hc hz t.2
    exact this
  have h := hasLogOn_of_homotopy (K := closedBall c r)
    (fun t z => f (c + (t : ℝ) • (z - c)) / f c) ?_ (fun z _ => by simp [hne c hc])
    (fun t z hz => div_ne_zero (hne _ (hmem t z hz)) (hne c hc))
  · refine (h.mul (hasLogOn_const (hne c hc))).congr fun z _ => ?_
    simp [hne c hc]
  · refine ContinuousOn.div_const (hf.comp (by fun_prop) ?_) _
    rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hmem t z hz
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
universe u v
theorem component_eq_of_image_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall c r)) (hinj : InjOn g (closedBall c r)) {a b : ℂ}
    (ha : a ∉ g '' closedBall c r) (hb : b ∉ g '' closedBall c r) :
    connectedComponentIn (g '' closedBall c r)ᶜ a = connectedComponentIn (g '' closedBall c r)ᶜ b :=
        by
  have hcomp : IsCompact (g '' closedBall c r) := (isCompact_closedBall c r).image_of_continuousOn
      hg
  refine component_eq_of_hasLogOn hcomp ha hb ?_
  have hsne : ∀ z ∈ closedBall c r, g z - a ≠ 0 ∧ g z - b ≠ 0 := fun z hz =>
    ⟨fun h => ha ⟨z, hz, sub_eq_zero.mp h⟩, fun h => hb ⟨z, hz, sub_eq_zero.mp h⟩⟩
  refine hasLogOn_image (isCompact_closedBall c r) hg hinj (hasLogOn_closedBall hr ?_ ?_)
  · exact (hg.sub continuousOn_const).div (hg.sub continuousOn_const) fun z hz => (hsne z hz).2
  · exact fun z hz => div_ne_zero (hsne z hz).1 (hsne z hz).2
end PaperLib.GraphMinor.Surface
end
noncomputable section
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
universe u v
theorem isOpen_image_of_injOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : ContinuousOn g U)
    (hinj : InjOn g U) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  have hgB : ContinuousOn g (closedBall p r) := hg.mono hball
  have hiB : InjOn g (closedBall p r) := hinj.mono hball
  have hK : IsCompact (g '' closedBall p r) := (isCompact_closedBall p r).image_of_continuousOn hgB
  let c : Circle → ℂ := fun w => p + r * (w : ℂ)
  have hcm : ∀ w, c w ∈ sphere p r := fun w => by
    simp [c, abs_of_pos hr, Circle.norm_coe]
  have hcB : ∀ w, c w ∈ closedBall p r := fun w => sphere_subset_closedBall (hcm w)
  have hcsurj : ∀ z ∈ sphere p r, ∃ w, c w = z := by
    intro z hz
    have hz' : ‖z - p‖ = r := by simpa [dist_eq_norm] using hz
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : ‖(z - p) / r‖ = 1 := by
      rw [norm_div, hz', norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
    refine ⟨⟨(z - p) / r, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
    change p + r * ((z - p) / r) = z
    field_simp
    ring
  have hccont : Continuous c := by fun_prop
  have hcinj : Function.Injective c := by
    intro x y hxy
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have : (x : ℂ) = y := mul_left_cancel₀ hne (add_left_cancel hxy)
    exact Circle.ext this
  let γ : Circle → ℂ := fun w => g (c w)
  have hγc : Continuous γ := hgB.comp_continuous hccont hcB
  have hγi : Function.Injective γ := fun x y hxy => hcinj (hiB (hcB x) (hcB y) hxy)
  have hemb := hγc.isClosedEmbedding hγi
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ :=
    jordan_complex (F := range γ) hemb.isEmbedding.toHomeomorph
  have hJc : IsClosed (range γ) := hemb.isClosed_range
  have hset : (univ : Set ℂ) \ range γ = (range γ)ᶜ := (compl_eq_univ_sdiff _).symm
  rw [hset] at hcomp
  have hAmem : A ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  obtain ⟨xa, hxa, rfl⟩ := hAmem
  obtain ⟨xb, hxb, rfl⟩ := hBmem
  set A := connectedComponentIn (range γ)ᶜ xa with hAdef
  set B := connectedComponentIn (range γ)ᶜ xb with hBdef
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun y h1 h2 => hne (by
    rw [hAdef, hBdef, connectedComponentIn_eq h1, connectedComponentIn_eq h2])
  have hcover : ∀ y, y ∉ range γ → y ∈ A ∨ y ∈ B := by
    intro y hy
    have h1 : connectedComponentIn (range γ)ᶜ y ∈ ({A, B} : Set (Set ℂ)) :=
      hcomp ▸ mem_image_of_mem _ hy
    rcases h1 with h1 | h1
    · exact Or.inl (h1 ▸ mem_connectedComponentIn hy)
    · exact Or.inr (h1 ▸ mem_connectedComponentIn hy)
  have hJsub : range γ ⊆ g '' closedBall p r := by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, hcB w, rfl⟩
  set W := (g '' closedBall p r)ᶜ with hW
  have hWsub : W ⊆ (range γ)ᶜ := compl_subset_compl.mpr hJsub
  have hWpre : IsPreconnected W := by
    by_cases hemp : W.Nonempty
    · obtain ⟨y, hy⟩ := hemp
      have : W = connectedComponentIn W y := by
        refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset _ _)
        rw [hW, component_eq_of_image_closedBall hr.le hgB hiB hy hz]
        exact mem_connectedComponentIn hz
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  have hWbdd : ¬ Bornology.IsBounded W := fun h => by
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self (g '' closedBall p r)]
      exact hK.isBounded.union h
    exact NormedSpace.unbounded_univ ℝ ℂ this
  have hAo : IsOpen A := isOpen_component hJc xa
  have hBo : IsOpen B := isOpen_component hJc xb
  have hWB : W ⊆ B := by
    have hsub : W ⊆ A ∪ B := fun y hy => hcover y (hWsub hy)
    by_cases hcase : (W ∩ A).Nonempty
    · have := hWpre.subset_left_of_subset_union hAo hBo hdisj hsub hcase
      exact absurd (hAb.subset this) hWbdd
    · have hWne : W.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hWbdd (hemp ▸ Bornology.isBounded_empty)
      obtain ⟨y, hy⟩ := hWne
      refine hWpre.subset_right_of_subset_union hAo hBo hdisj hsub ⟨y, hy, ?_⟩
      exact (hcover y (hWsub hy)).resolve_left fun h => hcase ⟨y, hy, h⟩
  have hball2 : ∀ z ∈ ball p r, g z ∉ range γ := by
    rintro z hz ⟨w, hw⟩
    have h1 := hiB (hcB w) (ball_subset_closedBall hz) hw
    have h2 := hcm w
    rw [h1, mem_sphere] at h2
    rw [mem_ball] at hz
    exact hz.ne h2
  have hgball : IsPreconnected (g '' ball p r) :=
    (convex_ball p r).isPreconnected.image _ (hgB.mono ball_subset_closedBall)
  have hgsub : g '' ball p r ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcover _ (hball2 z hz)
  have hcl : ∀ z ∈ closedBall p r, z ∈ ball p r ∨ z ∈ sphere p r := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hAsub : A ⊆ g '' ball p r := by
    intro y hy
    have hyJ : y ∉ range γ := connectedComponentIn_subset _ _ hy
    have hyW : y ∉ W := fun h => Set.disjoint_left.mp hdisj hy (hWB h)
    obtain ⟨z, hz, rfl⟩ : y ∈ g '' closedBall p r := by simpa [hW] using hyW
    rcases hcl z hz with h | h
    · exact ⟨z, h, rfl⟩
    · obtain ⟨w, rfl⟩ := hcsurj z h
      exact absurd ⟨w, rfl⟩ hyJ
  have hgA : g '' ball p r ⊆ A := by
    have hnA : A.Nonempty := ⟨xa, mem_connectedComponentIn hxa⟩
    obtain ⟨y, hy⟩ := hnA
    obtain ⟨z, hz, rfl⟩ := hAsub hy
    exact hgball.subset_left_of_subset_union hAo hBo hdisj hgsub ⟨_, ⟨z, hz, rfl⟩, hy⟩
  have hAeq : A = g '' ball p r := Subset.antisymm hAsub hgA
  refine Filter.mem_of_superset (hAo.mem_nhds (hgA ⟨p, mem_ball_self hr, rfl⟩)) ?_
  rw [hAeq]
  exact image_mono (ball_subset_closedBall.trans hball)
end PaperLib.GraphMinor.Surface
end
namespace PaperLib.GraphMinor.Surface
open Set Topology
variable {X : Type*} [TopologicalSpace X]
def IsAdmissible (γ : unitInterval → X) (T : Set unitInterval) : Prop :=
  IsClosed T ∧ (0 : unitInterval) ∈ T ∧ (1 : unitInterval) ∈ T ∧
    ∀ a ∈ T, ∀ b ∈ T, a < b → Ioo a b ∩ T = ∅ → γ a = γ b
private theorem isAdmissible_sInter [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) {c : Set (Set unitInterval)}
    (hc : ∀ T ∈ c, IsAdmissible γ T) (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsAdmissible γ (⋂₀ c) := by
  refine ⟨isClosed_sInter fun T hT => (hc T hT).1, fun T hT => (hc T hT).2.1,
    fun T hT => (hc T hT).2.2.1, fun a ha b hb hab hgap => ?_⟩
  by_contra hne'
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne'
  have hUn : γ ⁻¹' U ∈ 𝓝[>] a := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hU.mem_nhds haU))
  have hVn : γ ⁻¹' V ∈ 𝓝[<] b := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hV.mem_nhds hbV))
  obtain ⟨a', ha', hUsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hab).mp hUn
  obtain ⟨b', hb', hVsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).mp hVn
  have ha'' : a < a' := ha'
  have hb'' : b' < b := hb'
  obtain ⟨p, hp⟩ := exists_between (lt_min ha'' hab)
  have hpa' : p < a' := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpb : p < b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  obtain ⟨q, hq⟩ := exists_between (max_lt hb'' hpb)
  have hqb' : b' < q := lt_of_le_of_lt (le_max_left _ _) hq.1
  have hpq : p < q := lt_of_le_of_lt (le_max_right _ _) hq.1
  have hmiss : ∃ T ∈ c, Icc p q ∩ T = ∅ := by
    by_contra hall
    push Not at hall
    have hcomp : IsCompact (Icc p q) := isCompact_Icc
    have hnon := hcomp.inter_iInter_nonempty (fun T : c => T.1) (fun T => (hc T.1 T.2).1) ?_
    · obtain ⟨z, hz1, hz2⟩ := hnon
      have hz : z ∈ ⋂₀ c := mem_sInter.mpr fun T hT => mem_iInter.mp hz2 ⟨T, hT⟩
      have hzgap : z ∈ Ioo a b := ⟨lt_of_lt_of_le hp.1 hz1.1, lt_of_le_of_lt hz1.2 hq.2⟩
      have : z ∈ Ioo a b ∩ ⋂₀ c := ⟨hzgap, hz⟩
      rw [hgap] at this
      exact this
    · intro s
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨T, hT⟩ := hne
        obtain ⟨z, hz⟩ := hall T hT
        exact ⟨z, hz.1, by simp⟩
      | insert T s hTs ih =>
        obtain ⟨z, hz1, hz2⟩ := ih
        by_cases hs : s = ∅
        · subst hs
          obtain ⟨z', hz'⟩ := hall T.1 T.2
          exact ⟨z', hz'.1, by simpa using hz'.2⟩
        ·
          have hmin : ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
            have : ∀ s : Finset c, ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨T.1, T.2, Subset.rfl, by simp⟩
              | insert W s _ ih =>
                obtain ⟨T', hT', h1, h2⟩ := ih
                rcases hchain.total hT' W.2 with h | h
                · refine ⟨T', hT', h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact h
                  · exact h2 W' hW'
                · refine ⟨W.1, W.2, h.trans h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact Subset.rfl
                  · exact h.trans (h2 W' hW')
            exact this s
          obtain ⟨T', hT', h1, h2⟩ := hmin
          obtain ⟨z', hz'⟩ := hall T' hT'
          refine ⟨z', hz'.1, ?_⟩
          simp only [Finset.set_biInter_insert]
          refine ⟨h1 hz'.2, ?_⟩
          simp only [mem_iInter]
          exact fun W hW => h2 W hW hz'.2
  obtain ⟨T, hT, hmissT⟩ := hmiss
  have haT : a ∈ T := mem_sInter.mp ha T hT
  have hbT : b ∈ T := mem_sInter.mp hb T hT
  have hTc : IsClosed T := (hc T hT).1
  have hL : IsCompact (T ∩ Iic p) := hTc.isCompact.inter_right isClosed_Iic
  have hR : IsCompact (T ∩ Ici q) := hTc.isCompact.inter_right isClosed_Ici
  obtain ⟨l, hl, hlmax⟩ := hL.exists_isGreatest ⟨a, haT, hp.1.le⟩
  obtain ⟨r, hr, hrmin⟩ := hR.exists_isLeast ⟨b, hbT, hq.2.le⟩
  have hal : a ≤ l := hlmax ⟨haT, hp.1.le⟩
  have hrb : r ≤ b := hrmin ⟨hbT, hq.2.le⟩
  have hlr : l < r := lt_of_le_of_lt hl.2 (lt_of_lt_of_le hpq hr.2)
  have hgapT : Ioo l r ∩ T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hzT⟩
    rcases le_total z p with h | h
    · exact absurd (hlmax ⟨hzT, h⟩) (not_le.mpr hz1.1)
    · rcases le_total z q with h' | h'
      · have : z ∈ Icc p q ∩ T := ⟨⟨h, h'⟩, hzT⟩
        rw [hmissT] at this
        exact this
      · exact absurd (hrmin ⟨hzT, h'⟩) (not_le.mpr hz1.2)
  have heq := (hc T hT).2.2.2 l hl.1 r hr.1 hlr hgapT
  have hlU : γ l ∈ U := by
    rcases eq_or_lt_of_le hal with h | h
    · rw [← h]; exact haU
    · exact hUsub ⟨h, lt_of_le_of_lt hl.2 hpa'⟩
  have hrV : γ r ∈ V := by
    rcases eq_or_lt_of_le hrb with h | h
    · rw [h]; exact hbV
    · exact hVsub ⟨lt_of_lt_of_le hqb' hr.2, h⟩
  exact Set.disjoint_left.mp hUV hlU (heq ▸ hrV)
theorem exists_minimal_admissible [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) :
    ∃ T, Minimal (IsAdmissible γ) T := by
  have hS : IsAdmissible γ (univ : Set unitInterval) :=
    ⟨isClosed_univ, mem_univ _, mem_univ _, fun a _ b _ hab h => by
      obtain ⟨z, hz⟩ := exists_between hab
      have : z ∈ Ioo a b ∩ univ := ⟨hz, mem_univ _⟩
      rw [h] at this
      exact absurd this (notMem_empty z)⟩
  obtain ⟨T, -, hT⟩ := zorn_superset_nonempty {T | IsAdmissible γ T}
    (fun c hc hchain hne => ⟨⋂₀ c, isAdmissible_sInter hγ hc hchain hne,
      fun T hT => sInter_subset_of_mem hT⟩) univ hS
  exact ⟨T, hT⟩
private theorem exists_collapse (Z : Set unitInterval) (hne : Z.Nonempty)
    (hdense : ∀ y ∈ Z, ∀ y' ∈ Z, y < y' → ∃ z ∈ Z, y < z ∧ z < y')
    (hmax : ∀ y ∈ Z, ∃ z ∈ Z, y < z) (hmin : ∀ y ∈ Z, ∃ z ∈ Z, z < y) :
    ∃ c : unitInterval → unitInterval, Monotone c ∧ Continuous c ∧ Dense (c '' Z) ∧ c 0 = 0 ∧ c 1 = 1 ∧
      (∀ y ∈ Z, ∀ y' ∈ Z, y < y' → c y < c y') ∧
      (∀ s t : unitInterval, s < t → Ioc s t ∩ Z = ∅ → c s = c t) := by
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense Z
  have hbetween : ∀ y y' : Z, y < y' → ∃ d ∈ S, y < d ∧ d < y' := by
    intro y y' hyy
    obtain ⟨z, hz, h1, h2⟩ := hdense y.1 y.2 y'.1 y'.2 hyy
    have hopen : IsOpen {w : Z | y < w ∧ w < y'} :=
      isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨d, hd1, hd2⟩ := hSdense.inter_open_nonempty _ hopen ⟨⟨z, hz⟩, h1, h2⟩
    exact ⟨d, hd2, hd1.1, hd1.2⟩
  let D := S
  have : Countable D := hScount.to_subtype
  have hDne : Nonempty D := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hz, hyz⟩ := hmax y hy
    obtain ⟨d, hd, -⟩ := hbetween ⟨y, hy⟩ ⟨z, hz⟩ hyz
    exact ⟨⟨d, hd⟩⟩
  have : DenselyOrdered D := ⟨fun a b hab => by
    obtain ⟨d, hd, h1, h2⟩ := hbetween a.1 b.1 hab
    exact ⟨⟨d, hd⟩, h1, h2⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmax a.1.1 a.1.2
    obtain ⟨d, hd, h1, -⟩ := hbetween a.1 ⟨z, hz⟩ h
    exact ⟨⟨d, hd⟩, h1⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmin a.1.1 a.1.2
    obtain ⟨d, hd, -, h2⟩ := hbetween ⟨z, hz⟩ a.1 h
    exact ⟨⟨d, hd⟩, h2⟩⟩
  let E := Ioo (0 : ℚ) 1
  have : Countable E := Subtype.countable
  have hEne : Nonempty E := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered E := ⟨fun a b hab => by
    obtain ⟨q, h1, h2⟩ := exists_between (show (a : ℚ) < b from hab)
    exact ⟨⟨q, a.2.1.trans h1, h2.trans b.2.2⟩, h1, h2⟩⟩
  have : NoMaxOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.2
    exact ⟨⟨q, a.2.1.trans h1, h2⟩, h1⟩⟩
  have : NoMinOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.1
    exact ⟨⟨q, h1, h2.trans a.2.2⟩, h2⟩⟩
  obtain ⟨e⟩ : Nonempty (D ≃o E) := Order.iso_of_countable_dense D E
  let v : D → ℝ := fun d => ((e d : ℚ) : ℝ)
  have hv0 : ∀ d, 0 ≤ v d := fun d => by
    have := (e d).2.1
    simp only [v]
    exact_mod_cast this.le
  have hv1 : ∀ d, v d ≤ 1 := fun d => by
    have := (e d).2.2
    simp only [v]
    exact_mod_cast this.le
  have hvmono : ∀ {a b : D}, a ≤ b → v a ≤ v b := fun {a b} h => by
    have : (e a : ℚ) ≤ e b := e.monotone h
    simp only [v]
    exact_mod_cast this
  have hvstrict : ∀ {a b : D}, a < b → v a < v b := fun {a b} h => by
    have : (e a : ℚ) < e b := e.strictMono h
    simp only [v]
    exact_mod_cast this
  let W : unitInterval → Set ℝ := fun t => insert 0 (v '' {d : D | ((d : Z) : unitInterval) ≤ t})
  have hWbdd : ∀ t, BddAbove (W t) := fun t => ⟨1, by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d⟩
  have hWne : ∀ t, (W t).Nonempty := fun t => ⟨0, mem_insert _ _⟩
  let r : unitInterval → ℝ := fun t => sSup (W t)
  have hr0 : ∀ t, 0 ≤ r t := fun t => le_csSup (hWbdd t) (mem_insert _ _)
  have hr1 : ∀ t, r t ≤ 1 := fun t => csSup_le (hWne t) (by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d)
  let c : unitInterval → unitInterval := fun t => ⟨r t, hr0 t, hr1 t⟩
  have hcmono : Monotone c := by
    intro s t hst
    refine csSup_le_csSup (hWbdd t) (hWne s) ?_
    rintro x (rfl | ⟨d, hd, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨d, le_trans hd hst, rfl⟩
  have hcD : ∀ d : D, r ((d : Z) : unitInterval) = v d := by
    intro d
    refine le_antisymm (csSup_le (hWne _) ?_) (le_csSup (hWbdd _)
        (mem_insert_of_mem _ ⟨d, le_refl ((d : Z) : unitInterval), rfl⟩))
    rintro x (rfl | ⟨d', hd', rfl⟩)
    · exact hv0 d
    · exact hvmono hd'
  have hdenseimg : Dense (c '' Z) := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt a.2.1 h1
    have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le h2 b.2.2
    have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hq1' : q < (1 : ℚ) := by exact_mod_cast hq1
    let d : D := e.symm ⟨q, hq0', hq1'⟩
    have hdv : v d = q := by simp [v, d]
    refine ⟨c ((d : Z) : unitInterval), ⟨_, (d : Z).2, rfl⟩, ?_, ?_⟩
    · change (a : ℝ) < r _
      rw [hcD, hdv]
      exact h1
    · change r _ < (b : ℝ)
      rw [hcD, hdv]
      exact h2
  have hcc : Continuous c := hcmono.continuous_of_denseRange
    (hdenseimg.mono (image_subset_range c Z))
  have hsurj : Function.Surjective c := by
    have hcl : IsClosed (range c) := (isCompact_range hcc).isClosed
    have : range c = univ :=
      (hdenseimg.mono (image_subset_range c Z)).closure_eq ▸ hcl.closure_eq.symm
    exact range_eq_univ.mp this
  refine ⟨c, hcmono, hcc, hdenseimg, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hsurj 0
    have h := hcmono (unitInterval.nonneg' (t := t))
    rw [ht] at h
    exact le_antisymm h unitInterval.nonneg'
  · obtain ⟨t, ht⟩ := hsurj 1
    have h := hcmono (unitInterval.le_one' (t := t))
    rw [ht] at h
    exact le_antisymm unitInterval.le_one' h
  · intro y hy y' hy' hyy
    obtain ⟨d₁, hd₁, h1, h2⟩ := hbetween ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    obtain ⟨d₂, hd₂, h3, h4⟩ := hbetween d₁ ⟨y', hy'⟩ h2
    have h5 : c y ≤ c (d₁ : unitInterval) := hcmono (le_of_lt h1)
    have h6 : c (d₂ : unitInterval) ≤ c y' := hcmono (le_of_lt h4)
    have h7 : c (d₁ : unitInterval) < c (d₂ : unitInterval) := by
      change r _ < r _
      rw [hcD ⟨d₁, hd₁⟩, hcD ⟨d₂, hd₂⟩]
      exact hvstrict h3
    exact lt_of_le_of_lt h5 (lt_of_lt_of_le h7 h6)
  · intro s t hst hgap
    refine Subtype.ext ?_
    change sSup (W s) = sSup (W t)
    have : W s = W t := by
      refine congrArg (insert 0) (congrArg _ ?_)
      ext d
      constructor
      · exact fun h => le_trans h hst.le
      · intro h
        by_contra hd
        have hm : ((d : Z) : unitInterval) ∈ Ioc s t ∩ Z := ⟨⟨not_le.mp hd, h⟩, (d : Z).2⟩
        rw [hgap] at hm
        exact hm
    rw [this]
section Minimal
variable [T2Space X] {γ : unitInterval → X} {T : Set unitInterval}
omit [TopologicalSpace X] [T2Space X] in
private theorem Ioo_inter_eq_empty (hT : Minimal (IsAdmissible γ) T) {s t : unitInterval} (hs : s ∈ T)
    (ht : t ∈ T) (_hst : s < t) (heq : γ s = γ t) : Ioo s t ∩ T = ∅ := by
  have hadm : IsAdmissible γ (T \ Ioo s t) := by
    refine ⟨hT.1.1.sdiff isOpen_Ioo, ⟨hT.1.2.1, fun h =>
        absurd h.1 (unitInterval.nonneg' (t := s)).not_gt⟩,
      ⟨hT.1.2.2.1, fun h => absurd h.2 (unitInterval.le_one' (t := t)).not_gt⟩, ?_⟩
    rintro a ⟨haT, ha⟩ b ⟨hbT, hb⟩ hab hgap
    by_cases hempty : Ioo a b ∩ T = ∅
    · exact hT.1.2.2.2 a haT b hbT hab hempty
    obtain ⟨z, hz, hzT⟩ := nonempty_iff_ne_empty.mpr hempty
    have hzin : z ∈ Ioo s t := by
      by_contra hn
      have : z ∈ Ioo a b ∩ (T \ Ioo s t) := ⟨hz, hzT, hn⟩
      rw [hgap] at this
      exact this
    have has : a ≤ s := by
      by_contra hc
      exact ha ⟨not_le.mp hc, hz.1.trans hzin.2⟩
    have htb : t ≤ b := by
      by_contra hc
      exact hb ⟨hzin.1.trans hz.2, not_le.mp hc⟩
    have hab' : a = s := by
      by_contra hne
      have : s ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨lt_of_le_of_ne has hne, hzin.1.trans hz.2⟩, hs, fun h => lt_irrefl _ h.1⟩
      rw [hgap] at this
      exact this
    have hbb : b = t := by
      by_contra hne
      have : t ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨hz.1.trans hzin.2, lt_of_le_of_ne htb (Ne.symm hne)⟩, ht, fun h => lt_irrefl _ h.2⟩
      rw [hgap] at this
      exact this
    rw [hab', hbb]
    exact heq
  have hsub : T ⊆ T \ Ioo s t := hT.2 hadm sdiff_subset
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hzT⟩
  exact (hsub hzT).2 hz
private def IsRightEnd (T : Set unitInterval) (t : unitInterval) : Prop := ∃ a ∈ T, a < t ∧ Ioo a t ∩ T = ∅
private theorem exists_between_of_ne (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ T, s < z ∧ z < t ∧ ¬ IsRightEnd T z ∧ γ z ≠ γ s ∧ γ z ≠ γ t := by
  have hTc := hT.1.1
  have hA : IsCompact (T ∩ Icc s t ∩ γ ⁻¹' {γ s}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨s, ⟨hs, le_rfl, hst.le⟩, rfl⟩
  have hB : IsCompact (T ∩ Icc a t ∩ γ ⁻¹' {γ t}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨t, ⟨ht, ha.1.2.2, le_rfl⟩, rfl⟩
  have hγa : γ a = γ s := ha.2
  have hγb : γ b = γ t := hb.2
  have hab : a < b := lt_of_le_of_ne hb.1.2.1 fun h => hne (by rw [← hγa, h, hγb])
  have hgapne : Ioo a b ∩ T ≠ ∅ := fun h => hne
      (by rw [← hγa, ← hγb]; exact hT.1.2.2.2 a ha.1.1 b hb.1.1 hab h)
  obtain ⟨p, hp, hpT⟩ := nonempty_iff_ne_empty.mpr hgapne
  have hsa : s ≤ a := ha.1.2.1
  have hbt : b ≤ t := hb.1.2.2
  have hps : γ p ≠ γ s := fun h =>
    absurd (hamax ⟨⟨hpT, hsa.trans hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.1)
  have hpt : γ p ≠ γ t := fun h =>
    absurd (hbmin ⟨⟨hpT, hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.2)
  by_cases hre : IsRightEnd T p
  · obtain ⟨q, hqT, hqp, hgap⟩ := hre
    have hγq : γ q = γ p := hT.1.2.2.2 q hqT p hpT hqp hgap
    have haq : a ≤ q := by
      by_contra hc
      have : a ∈ Ioo q p ∩ T := ⟨⟨not_le.mp hc, hp.1⟩, ha.1.1⟩
      rw [hgap] at this
      exact this
    have haq' : a < q := lt_of_le_of_ne haq fun h => hps (by rw [← hγq, ← h, hγa])
    refine ⟨q, hqT, lt_of_le_of_lt hsa haq', hqp.trans (hp.2.trans_le hbt), ?_, hγq ▸ hps, hγq ▸
        hpt⟩
    rintro ⟨q', hq'T, hq'q, hgap'⟩
    have hγq' : γ q' = γ q := hT.1.2.2.2 q' hq'T q hqT hq'q hgap'
    have := Ioo_inter_eq_empty hT hq'T hpT (hq'q.trans hqp) (hγq'.trans hγq)
    have hm : q ∈ Ioo q' p ∩ T := ⟨⟨hq'q, hqp⟩, hqT⟩
    rw [this] at hm
    exact hm
  · exact ⟨p, hpT, lt_of_le_of_lt hsa hp.1, hp.2.trans_le hbt, hre, hps, hpt⟩
private def coreSet (T : Set unitInterval) (γ : unitInterval → X) : Set unitInterval :=
  {t | t ∈ T ∧ ¬ IsRightEnd T t ∧ γ t ≠ γ 0 ∧ γ t ≠ γ 1}
private theorem exists_core_between (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    (h01 : γ 0 ≠ γ 1) {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ coreSet T γ, s < z ∧ z < t ∧ γ z ≠ γ s := by
  have hTc := hT.1.1
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have hA : IsCompact (T ∩ γ ⁻¹' {γ 0}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  have hB : IsCompact (T ∩ γ ⁻¹' {γ 1}) := hTc.isCompact.inter_right
      (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨0, h0T, rfl⟩
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨1, h1T, rfl⟩
  have hγa : γ a = γ 0 := ha.2
  have hγb : γ b = γ 1 := hb.2
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hend0 : ∀ z ∈ T, z < a → z = 0 := by
    intro z hz hza
    by_contra h0
    have hzpos : 0 < z := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0)
    have := Ioo_inter_eq_empty hT h0T ha.1 (hzpos.trans hza) hγa.symm
    have hm : z ∈ Ioo 0 a ∩ T := ⟨⟨hzpos, hza⟩, hz⟩
    rw [this] at hm
    exact hm
  have hend1 : ∀ z ∈ T, b < z → z = 1 := by
    intro z hz hbz
    by_contra h1
    have hzlt : z < 1 := lt_of_le_of_ne unitInterval.le_one' h1
    have := Ioo_inter_eq_empty hT hb.1 h1T (hbz.trans hzlt) hγb
    have hm : z ∈ Ioo b 1 ∩ T := ⟨⟨hbz, hzlt⟩, hz⟩
    rw [this] at hm
    exact hm
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact absurd (by rw [← hγa, h, hγb]) h01
    · exact absurd (by rw [← hγb, hend0 b hb.1 h]) h01.symm
  have hsb : s < b := by
    by_contra hc
    rw [not_lt] at hc
    have ht1 : t = 1 := hend1 t ht (lt_of_le_of_lt hc hst)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [← h, hγb, ht1])
    · have hs1 := hend1 s hs h
      rw [hs1, ht1] at hst
      exact lt_irrefl _ hst
  have hat : a < t := by
    by_contra hc
    rw [not_lt] at hc
    have hs0 : s = 0 := hend0 s hs (lt_of_lt_of_le hst hc)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [h, hγa, hs0])
    · have ht0 := hend0 t ht h
      rw [ht0, hs0] at hst
      exact lt_irrefl _ hst
  set s₁ := max s a with hs₁
  set t₁ := min t b with ht₁
  have hs₁T : s₁ ∈ T := by
    rcases max_choice s a with h | h <;> rw [hs₁, h]
    · exact hs
    · exact ha.1
  have ht₁T : t₁ ∈ T := by
    rcases min_choice t b with h | h <;> rw [ht₁, h]
    · exact ht
    · exact hb.1
  have hst₁ : s₁ < t₁ := max_lt (lt_min hst hsb) (lt_min hat hab)
  have hne₁ : γ s₁ ≠ γ t₁ := by
    intro h
    rcases max_choice s a with h1 | h1 <;> rcases min_choice t b with h2 | h2 <;>
      rw [hs₁, ht₁, h1, h2] at h
    · exact hne h
    · exact absurd (hbmin ⟨hs, h.trans hγb⟩) (not_le.mpr hsb)
    · exact absurd (hamax ⟨ht, (h.symm.trans hγa)⟩) (not_le.mpr hat)
    · exact h01 (by rw [← hγa, h, hγb])
  obtain ⟨z, hzT, h1, h2, hre, h3, h4⟩ := exists_between_of_ne hγ hT hs₁T ht₁T hst₁ hne₁
  have hza : a < z := lt_of_le_of_lt (le_max_right _ _) h1
  have hzb : z < b := lt_of_lt_of_le h2 (min_le_right _ _)
  have hz0 : γ z ≠ γ 0 := fun h => absurd (hamax ⟨hzT, h⟩) (not_le.mpr hza)
  have hz1 : γ z ≠ γ 1 := fun h => absurd (hbmin ⟨hzT, h⟩) (not_le.mpr hzb)
  refine ⟨z, ⟨hzT, hre, hz0, hz1⟩, lt_of_le_of_lt (le_max_left _ _) h1,
    lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩
  intro h
  rcases max_choice s a with h' | h'
  · rw [hs₁, h'] at h3
    exact h3 h
  ·
    rw [hs₁, h'] at h3
    have hsa : s ≤ a := max_eq_right_iff.mp h'
    rcases eq_or_lt_of_le hsa with he | hl
    · exact h3 (by rw [h, he])
    · have := Ioo_inter_eq_empty hT hs hzT (hl.trans hza) h.symm
      have hm : a ∈ Ioo s z ∩ T := ⟨⟨hl, hza⟩, ha.1⟩
      rw [this] at hm
      exact hm
end Minimal
theorem exists_arc_of_path [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1) :
    ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
      range e ⊆ range γ := by
  classical
  obtain ⟨T, hT⟩ := exists_minimal_admissible hγ
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hZsub : coreSet T γ ⊆ T := fun _ h => h.1
  have hcore := fun {s t : unitInterval} => @exists_core_between X _ _ γ T hγ hT h01 s t
  have hdist : ∀ y ∈ coreSet T γ, ∀ y' ∈ coreSet T γ, y < y' → γ y ≠ γ y' := by
    intro y hy y' hy' hyy heq
    exact hy'.2.1 ⟨y, hy.1, hyy, Ioo_inter_eq_empty hT hy.1 hy'.1 hyy heq⟩
  obtain ⟨c, hcm, hcc, hcd, hc0, hc1, hcs, hcgap⟩ := exists_collapse (coreSet T γ)
    (by
      obtain ⟨z, hz, -⟩ := hcore h0T h1T h01lt h01
      exact ⟨z, hz⟩)
    (fun y hy y' hy' hyy => by
      obtain ⟨z, hz, h1, h2, -⟩ := hcore hy.1 hy'.1 hyy (hdist y hy y' hy' hyy)
      exact ⟨z, hz, h1, h2⟩)
    (fun y hy => by
      have hy1 : y < 1 := lt_of_le_of_ne unitInterval.le_one' fun h => hy.2.2.2 (by rw [h])
      obtain ⟨z, hz, h1, -⟩ := hcore hy.1 h1T hy1 hy.2.2.2
      exact ⟨z, hz, h1⟩)
    (fun y hy => by
      have hy0 : 0 < y := lt_of_le_of_ne unitInterval.nonneg' fun h => hy.2.2.1 (by rw [← h])
      obtain ⟨z, hz, -, h2, -⟩ := hcore h0T hy.1 hy0 (Ne.symm hy.2.2.1)
      exact ⟨z, hz, h2⟩)
  have hTcl : IsClosed T := hT.1.1
  have hcT : c '' T = univ := by
    have h1 : IsClosed (c '' T) := (hTcl.isCompact.image hcc).isClosed
    have h2 : closure (c '' coreSet T γ) ⊆ c '' T :=
      h1.closure_subset_iff.mpr (image_mono hZsub)
    rw [hcd.closure_eq] at h2
    exact univ_subset_iff.mp h2
  have hlt : ∀ s ∈ T, ∀ t ∈ T, s < t → γ s ≠ γ t → c s < c t := by
    intro s hs t ht hst hne
    obtain ⟨z, hz, h1, h2, h3⟩ := hcore hs ht hst hne
    obtain ⟨z', hz', h4, h5, -⟩ := hcore hs hz.1 h1 (Ne.symm h3)
    exact lt_of_le_of_lt (hcm h4.le) (lt_of_lt_of_le (hcs z' hz' z hz h5) (hcm h2.le))
  have hfib : ∀ s ∈ T, ∀ t ∈ T, c s = c t → γ s = γ t := by
    intro s hs t ht h
    rcases lt_trichotomy s t with hst | rfl | hst
    · by_contra hne
      exact absurd h (hlt s hs t ht hst hne).ne
    · rfl
    · by_contra hne
      exact absurd h (hlt t ht s hs hst (Ne.symm hne)).ne'
  let cT : T → unitInterval := fun t => c t
  have hcTc : Continuous cT := hcc.comp continuous_subtype_val
  have hcTs : Function.Surjective cT := fun r => by
    have : r ∈ c '' T := hcT ▸ mem_univ r
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨⟨t, ht⟩, rfl⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  have hq : IsQuotientMap cT := hcTc.isClosedMap.isQuotientMap hcTc hcTs
  let e : unitInterval → X := fun r => γ (Classical.choose (hcTs r)).1
  have hee : ∀ t : T, e (cT t) = γ t := fun t =>
    hfib _ (Classical.choose (hcTs (cT t))).2 _ t.2 (Classical.choose_spec (hcTs (cT t)))
  have hecont : Continuous e := by
    rw [hq.continuous_iff]
    have : e ∘ cT = fun t : T => γ t := funext hee
    rw [this]
    exact hγ.comp continuous_subtype_val
  refine ⟨e, hecont, ?_, ?_, ?_, ?_⟩
  · intro r r' h
    obtain ⟨s, rfl⟩ := hcTs r
    obtain ⟨t, rfl⟩ := hcTs r'
    rw [hee, hee] at h
    have key : ∀ s t : unitInterval, s ∈ T → t ∈ T → s < t → γ s = γ t → c s = c t := by
      intro s t hs ht hst heq
      refine hcgap s t hst ?_
      have hgap := Ioo_inter_eq_empty hT hs ht hst heq
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz1, hz2⟩
      rcases eq_or_lt_of_le hz1.2 with he | hl
      · exact (he ▸ hz2).2.1 ⟨s, hs, hst, hgap⟩
      · have : z ∈ Ioo s t ∩ T := ⟨⟨hz1.1, hl⟩, hz2.1⟩
        rw [hgap] at this
        exact this
    rcases lt_trichotomy s.1 t.1 with hst | hst | hst
    · exact key _ _ s.2 t.2 hst h
    · exact congrArg cT (Subtype.ext hst)
    · exact (key _ _ t.2 s.2 hst h.symm).symm
  · have := hee ⟨0, h0T⟩
    simpa [cT, hc0] using this
  · have := hee ⟨1, h1T⟩
    simpa [cT, hc1] using this
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
universe u
theorem HasLogOn.union_of_isPreconnected {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {f : T → ℂ}
    (h₁ : HasLogOn A f) (h₂ : HasLogOn B f) : HasLogOn (A ∪ B) f := by
  obtain ⟨gA, cA, eA⟩ := h₁
  obtain ⟨gB, cB, eB⟩ := h₂
  by_cases hne : (A ∩ B).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let c := gA x₀ - gB x₀
    have hexp : ∀ x ∈ A ∩ B, exp (gA x - gB x) = 1 := fun x hx => by
      rw [exp_sub, ← eA x hx.1, ← eB x hx.2]
      have : exp (gB x) ≠ 0 := exp_ne_zero _
      rw [← eB x hx.2] at this
      exact div_self this
    have hc : exp c = 1 := hexp x₀ hx₀
    refine hasLogOn_union (gA := gA) (gB := fun x => gB x + c) hA hB cA
      (cB.add continuousOn_const) eA (fun x hx => ?_) fun x hx => ?_
    · simp only [exp_add, hc, mul_one]
      exact eB x hx
    · have := eq_of_exp_eq_one (g := fun x => gA x - gB x) hAB
        ((cA.mono inter_subset_left).sub (cB.mono inter_subset_right)) hexp hx hx₀
      simp only [c]
      linear_combination this
  · exact hasLogOn_union hA hB cA cB eA eB fun x hx => absurd ⟨x, hx⟩ hne
theorem janiszewski {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hK : IsPreconnected (K₁ ∩ K₂)) {a b : ℂ} (ha : a ∉ K₁ ∪ K₂) (hb : b ∉ K₁ ∪ K₂)
    (hab₁ : b ∈ connectedComponentIn K₁ᶜ a) (hab₂ : b ∈ connectedComponentIn K₂ᶜ a) :
    b ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a := by
  have l₁ := hasLogOn_div_of_same_component h₁.isClosed (fun h => ha (Or.inl h)) hab₁
  have l₂ := hasLogOn_div_of_same_component h₂.isClosed (fun h => ha (Or.inr h)) hab₂
  have l := (l₁.union_of_isPreconnected h₁.isClosed h₂.isClosed hK (h₂ := l₂)).inv
  have heq := component_eq_of_hasLogOn (h₁.union h₂) ha hb (l.congr fun z _ => by rw [inv_div])
  rw [heq]
  exact mem_connectedComponentIn hb
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
noncomputable def arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) (t : Circle) (θ : ℝ) : ℂ :=
  (φ (t * Circle.exp θ)).1
theorem continuous_arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) :
    Continuous fun p : Circle × ℝ => arcPoint φ p.1 p.2 := by
  unfold arcPoint
  have : Continuous fun p : Circle × ℝ => p.1 * Circle.exp p.2 := by
    exact continuous_fst.mul (Circle.exp.continuous.comp continuous_snd)
  exact continuous_subtype_val.comp (φ.continuous.comp this)
theorem exists_angle_near (t s : Circle) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ Real.pi) :
    ∃ θ : ℝ, -η ≤ θ ∧ θ ≤ 2 * Real.pi - η ∧ s = t * Circle.exp θ := by
  set a := (t⁻¹ * s) with ha
  have hrep : t⁻¹ * s = Circle.exp (Complex.arg (a : ℂ)) := (Circle.exp_arg a).symm
  have hs : s = t * Circle.exp (Complex.arg (a : ℂ)) := by
    rw [← hrep]
    group
  by_cases h : -η ≤ Complex.arg (a : ℂ)
  · refine ⟨Complex.arg (a : ℂ), h, ?_, hs⟩
    linarith [Complex.arg_le_pi (a : ℂ)]
  · rw [not_le] at h
    refine ⟨Complex.arg (a : ℂ) + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg (a : ℂ)],
      by linarith, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hs
theorem exists_arc_constants {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ρ : ℝ, 0 < η ∧ η < Real.pi ∧ 0 < ρ ∧
      (∀ t θ, |θ| ≤ η → dist (arcPoint φ t θ) (arcPoint φ t 0) < ε) ∧
      (∀ t θ, θ ∈ Icc η (2 * Real.pi - η) → ρ ≤ dist (arcPoint φ t θ) (arcPoint φ t 0)) := by
  have hunif : UniformContinuous fun s : Circle => (φ s).1 :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp φ.continuous)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  set η := min (η₀ / 2) 1 with hηdef
  have hηpos : 0 < η := lt_min (by positivity) one_pos
  have hηpi : η < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
  have hηle : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcomp : IsCompact ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)) :=
    isCompact_univ.prod isCompact_Icc
  have hne : ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)).Nonempty :=
    ⟨(1, η), mem_univ _, by constructor <;> linarith [Real.two_le_pi]⟩
  let G : Circle × ℝ → ℝ := fun p => dist (arcPoint φ p.1 p.2) (arcPoint φ p.1 0)
  have hG : Continuous G := by
    have h1 := continuous_arcPoint φ
    have h2 : Continuous fun p : Circle × ℝ => arcPoint φ p.1 0 :=
      h1.comp (continuous_fst.prodMk continuous_const)
    exact h1.dist h2
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hG.continuousOn
  have hpos : 0 < G p := by
    rw [dist_pos]
    intro heq
    have hinj := φ.injective (Subtype.ext heq)
    have h1 : Circle.exp p.2 = 1 := by
      have : p.1 * Circle.exp p.2 = p.1 * Circle.exp 0 := hinj
      simpa using this
    have hθ := hp.2
    have h2 : Circle.exp p.2 = Circle.exp 0 := by simpa using h1
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hle : ((m : ℝ)) * (2 * Real.pi) = p.2 := by linarith
    have hm0 : (0 : ℝ) < m := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.1, Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.2, Real.pi_pos]
    have h3 : 0 < m := by exact_mod_cast hm0
    have h4 : m < 1 := by exact_mod_cast hm1
    omega
  refine ⟨η, G p, hηpos, hηpi, hpos, fun t θ hθ => ?_, fun t θ hθ => ?_⟩
  · refine hη ?_
    have : dist (t * Circle.exp θ) (t * Circle.exp 0) ≤ |θ| := by
      rw [Circle.exp_zero, mul_one]
      change dist ((t * Circle.exp θ : Circle) : ℂ) (t : ℂ) ≤ |θ|
      have h1 : ((t * Circle.exp θ : Circle) : ℂ) - (t : ℂ) = t * (exp (I * θ) - 1) := by
        rw [Circle.coe_mul, Circle.coe_exp]
        ring_nf
      rw [dist_eq_norm, h1, norm_mul, Circle.norm_coe, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    exact lt_of_le_of_lt this (lt_of_le_of_lt hθ hηle)
  · exact isMinOn_iff.mp hmin (t, θ) ⟨mem_univ t, hθ⟩
theorem exists_small_connector {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, x ∉ F → y ∉ F → y ∈ connectedComponentIn Fᶜ x → dist x y < δ →
      ∃ C : Set ℂ, IsPathConnected C ∧ C ⊆ Fᶜ ∧ x ∈ C ∧ y ∈ C ∧ C ⊆ ball x ε := by
  obtain ⟨η, ρ, hη, hηπ, hρ, hnear, hfar⟩ := exists_arc_constants φ (half_pos hε)
  refine ⟨min ρ (ε / 2), lt_min hρ (half_pos hε), fun x y hx hy hxy hdist => ?_⟩
  have hδρ : dist x y < ρ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hδε : dist x y < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  by_cases hseg : Disjoint (segment ℝ x y) F
  · refine ⟨segment ℝ x y, (convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩, ?_,
      left_mem_segment ℝ x y, right_mem_segment ℝ x y, ?_⟩
    · exact fun z hz hzF => Set.disjoint_left.mp hseg hz hzF
    · refine (convex_ball x ε).segment_subset (mem_ball_self hε) ?_
      rw [mem_ball']
      linarith
  obtain ⟨u, huseg, huF⟩ := not_disjoint_iff.mp hseg
  have hFc : IsCompact F := isCompact_of_oArc φ
  let t : Circle := φ.symm ⟨u, huF⟩
  have hut : arcPoint φ t 0 = u := by
    simp [arcPoint, t]
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  set A := (fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η with hA
  set A' := (fun θ : ℝ => arcPoint φ t θ) '' Icc η (2 * Real.pi - η) with hA'
  have hAc : IsCompact A := isCompact_Icc.image hthetac
  have hA'c : IsCompact A' := isCompact_Icc.image hthetac
  have hcover : F = A ∪ A' := by
    ext z
    constructor
    · intro hz
      obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) η hη.le hηπ.le
      have hzθ : arcPoint φ t θ = z := by
        simp [arcPoint, ← h3]
      by_cases hθ : θ ≤ η
      · exact Or.inl ⟨θ, ⟨h1, hθ⟩, hzθ⟩
      · exact Or.inr ⟨θ, ⟨(not_le.mp hθ).le, h2⟩, hzθ⟩
    · rintro (⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩) <;> exact (φ _).2
  have hAball : A ⊆ ball u (ε / 2) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t θ (abs_le.mpr hθ)
  have hA'far : ∀ z ∈ A', ρ ≤ dist z u := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← hut]
    exact hfar t θ hθ
  have hxu : dist x u ≤ dist x y := by
    have h := (convex_closedBall x (dist x y)).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall'.mpr le_rfl) huseg
    exact mem_closedBall'.mp h
  have hyu : dist y u ≤ dist x y := by
    have h := (convex_closedBall y (dist x y)).segment_subset
      (mem_closedBall.mpr le_rfl) (mem_closedBall_self dist_nonneg) huseg
    exact mem_closedBall'.mp h
  have hsegball : segment ℝ x y ⊆ ball u (dist x y + (min ρ (ε / 2) - dist x y) / 2) := by
    have hgap : 0 < min ρ (ε / 2) - dist x y := by linarith
    refine (convex_ball _ _).segment_subset ?_ ?_ <;> rw [mem_ball] <;> linarith
  have hsegmin : ∀ w ∈ segment ℝ x y, dist w u < min ρ (ε / 2) := by
    intro w hw
    have := mem_ball.mp (hsegball hw)
    linarith
  set E := sphere u (ε / 2) with hE
  have hEc : IsCompact E := isCompact_sphere u _
  set K := A' ∪ E with hK
  have hKc : IsCompact K := hA'c.union hEc
  have hsegK : segment ℝ x y ⊆ Kᶜ := by
    rintro w hw (h | h)
    · linarith [hA'far w h, hsegmin w hw, min_le_left ρ (ε / 2)]
    · have h' : dist w u = ε / 2 := h
      linarith [hsegmin w hw, min_le_right ρ (ε / 2)]
  have hxseg := left_mem_segment ℝ x y
  have hyseg := right_mem_segment ℝ x y
  have hyK : y ∈ connectedComponentIn Kᶜ x :=
    (convex_segment x y).isPreconnected.subset_connectedComponentIn hxseg hsegK hyseg
  obtain ⟨l₂, hl₂c, hl₂⟩ := hasLogOn_div_of_same_component hKc.isClosed (hsegK hxseg) hyK
  obtain ⟨l₁, hl₁c, hl₁⟩ := hasLogOn_div_of_same_component hFc.isClosed hx hxy
  have hA'F : A' ⊆ F := by rw [hcover]; exact subset_union_right
  have hAF : A ⊆ F := by rw [hcover]; exact subset_union_left
  have hA'pre : IsPreconnected A' := isPreconnected_Icc.image _ hthetac.continuousOn
  have hexp : ∀ z ∈ A', exp (l₂ z - l₁ z) = 1 := by
    intro z hz
    have h1 := hl₁ z (hA'F hz)
    have h2 := hl₂ z (Or.inl hz)
    rw [exp_sub, ← h1, ← h2]
    refine div_self ?_
    rw [h1]
    exact exp_ne_zero _
  have hdiff : ContinuousOn (fun z => l₂ z - l₁ z) A' :=
    (hl₂c.mono subset_union_left).sub (hl₁c.mono hA'F)
  have hp : arcPoint φ t η ∈ A' := ⟨η, ⟨le_rfl, by linarith⟩, rfl⟩
  set k := l₂ (arcPoint φ t η) - l₁ (arcPoint φ t η) with hk
  have hkexp : exp k = 1 := hexp _ hp
  have hlogU : HasLogOn (A ∪ K) fun z => (z - y) / (z - x) := by
    refine hasLogOn_union (gA := fun z => l₁ z + k) (gB := l₂) hAc.isClosed hKc.isClosed
      ((hl₁c.mono hAF).add continuousOn_const) hl₂c (fun z hz => ?_) hl₂ ?_
    · rw [exp_add, hkexp, mul_one]
      exact hl₁ z (hAF hz)
    · rintro z ⟨hzA, hzK⟩
      have hzA' : z ∈ A' := by
        rcases hzK with h | h
        · exact h
        · have h' : dist z u = ε / 2 := h
          exact absurd (mem_ball.mp (hAball hzA)) (by linarith)
      have := eq_of_exp_eq_one hA'pre hdiff hexp hzA' hp
      linear_combination -this
  have hUc : IsCompact (A ∪ K) := hAc.union hKc
  have hset : A ∪ K = F ∪ E := by rw [hK, ← union_assoc, ← hcover]
  rw [hset] at hlogU hUc
  have hxU : x ∉ F ∪ E := fun h => h.elim hx fun h' => hsegK hxseg (Or.inr h')
  have hyU : y ∉ F ∪ E := fun h => h.elim hy fun h' => hsegK hyseg (Or.inr h')
  have hcomp := component_eq_of_hasLogOn hUc hxU hyU
    (hlogU.inv.congr fun z _ => by rw [inv_div])
  have hyin : y ∈ connectedComponentIn (F ∪ E)ᶜ x := hcomp ▸ mem_connectedComponentIn hyU
  have hxin : x ∈ connectedComponentIn (F ∪ E)ᶜ x := mem_connectedComponentIn hxU
  refine ⟨connectedComponentIn (F ∪ E)ᶜ x,
    (isOpen_component hUc.isClosed x).isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hxU), ?_, hxin, hyin, ?_⟩
  · exact fun z hz hzF => connectedComponentIn_subset _ _ hz (Or.inl hzF)
  · intro z hz
    have hball : z ∈ ball u (ε / 2) := by
      by_contra hout
      obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball u (ε / 2))
        (isPreconnected_connectedComponentIn (F := (F ∪ E)ᶜ) (x := x))
        ⟨x, hxin, by rw [mem_ball]; linarith⟩ ⟨z, hz, hout⟩
      exact connectedComponentIn_subset _ _ hw1 (Or.inr (frontier_ball_subset_sphere hw2))
    rw [mem_ball] at hball ⊢
    have := dist_triangle z u x
    rw [dist_comm u x] at this
    linarith
theorem exists_path_of_tendsto {p : ℕ → unitInterval → ℂ} (hp : ∀ n, Continuous (p n))
    (hlink : ∀ n, p n 1 = p (n + 1) 0) {L : ℂ} {r : ℕ → ℝ}
        (hr : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hclose : ∀ n t, dist (p n t) L ≤ r n) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = p 0 0 ∧ γ 1 = L ∧ ∀ t, t ≠ 1 → ∃ n s, γ t = p n s := by
  classical
  let p' : ℕ → ℝ → ℂ := fun n s => p n (projIcc 0 1 zero_le_one s)
  have hp'c : ∀ n, Continuous (p' n) := fun n => (hp n).comp continuous_projIcc
  have hp'0 : ∀ n, p' n 0 = p n 0 := fun n => by
    simp only [p', projIcc_left]
    rfl
  have hp'1 : ∀ n, p' n 1 = p n 1 := fun n => by
    simp only [p', projIcc_right]
    rfl
  let Γ : ℝ → ℂ := fun s => p' ⌊s⌋₊ (s - ⌊s⌋₊)
  have hstep : ∀ n : ℕ, ContinuousOn Γ (Icc (n : ℝ) (n + 1)) := by
    intro n
    have hc : ContinuousOn (fun s : ℝ => p' n (s - n)) (Icc (n : ℝ) (n + 1)) :=
      ((hp'c n).comp (continuous_id.sub continuous_const)).continuousOn
    refine hc.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with h | h
    · have hfl : ⌊s⌋₊ = n + 1 := by
        rw [h]
        exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
      simp only [Γ, hfl]
      rw [h]
      push_cast
      rw [show (n : ℝ) + 1 - (n + 1) = 0 by ring, show (n : ℝ) + 1 - n = 1 by ring, hp'0, hp'1,
        hlink]
    · have hfl : ⌊s⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hs.1)).mpr ⟨hs.1, h⟩
      simp only [Γ, hfl]
  have hIic : ∀ N : ℕ, ContinuousOn Γ (Iic (N : ℝ)) := by
    intro N
    induction N with
    | zero =>
      have hc : ContinuousOn Γ (Iic (0 : ℝ)) :=
        (continuousOn_const (c := p 0 0)).congr fun s hs => by
          have hs' : s ≤ 0 := hs
          simp only [Γ, Nat.floor_of_nonpos hs', Nat.cast_zero, sub_zero, p']
          rw [projIcc_of_le_left _ hs']
          rfl
      simpa using hc
    | succ N ih =>
      have heq : Iic ((N + 1 : ℕ) : ℝ) = Iic (N : ℝ) ∪ Icc (N : ℝ) (N + 1) := by
        push_cast
        exact (Iic_union_Icc_eq_Iic (by linarith)).symm
      rw [heq]
      exact ih.union_of_isClosed (hstep N) isClosed_Iic isClosed_Icc
  have hΓ : Continuous Γ := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s
    exact (hIic N).continuousAt (Iic_mem_nhds hN)
  have hΓclose : ∀ s, dist (Γ s) L ≤ r ⌊s⌋₊ := fun s => hclose _ _
  let γ : unitInterval → ℂ := fun t => if (t : ℝ) < 1 then Γ ((t : ℝ) / (1 - t)) else L
  have hγlt : ∀ t : unitInterval, (t : ℝ) < 1 → γ t = Γ ((t : ℝ) / (1 - t)) := fun t ht => by
    simp only [γ, ht, ite_true]
  have hγ1 : γ 1 = L := by
    simp [γ]
  refine ⟨γ, ?_, ?_, hγ1, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · have hev : ∀ᶠ u : unitInterval in 𝓝 t, γ u = Γ ((u : ℝ) / (1 - u)) := by
        have : IsOpen {u : unitInterval | (u : ℝ) < 1} := isOpen_lt continuous_subtype_val continuous_const
        filter_upwards [this.mem_nhds ht] with u hu using hγlt u hu
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      have h1 : ContinuousAt (fun u : unitInterval => (u : ℝ) / (1 - u)) t :=
        continuous_subtype_val.continuousAt.div (continuous_const.sub
            continuous_subtype_val).continuousAt
          (by linarith)
      exact hΓ.continuousAt.comp h1
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      subst ht1
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr).2 ε hε)
      have hNpos : (0 : ℝ) < N + 1 := by positivity
      refine ⟨1 / (N + 1), by positivity, fun u hu => ?_⟩
      rw [hγ1]
      by_cases hu1 : (u : ℝ) < 1
      · rw [hγlt u hu1]
        have hd : 1 - (u : ℝ) < 1 / (N + 1) := by
          have h2 : dist (u : ℝ) 1 < 1 / (N + 1) := hu
          rw [Real.dist_eq, abs_lt] at h2
          linarith [h2.1]
        have hpos : 0 < 1 - (u : ℝ) := by linarith
        have hs : (N : ℝ) ≤ (u : ℝ) / (1 - u) := by
          rw [le_div_iff₀ hpos]
          rw [lt_div_iff₀ hNpos] at hd
          nlinarith
        have hfl : N ≤ ⌊(u : ℝ) / (1 - u)⌋₊ := Nat.le_floor hs
        exact lt_of_le_of_lt (hΓclose _) (hN _ hfl)
      · have hu' : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.mp hu1))
        rw [hu', hγ1, dist_self]
        exact hε
  · rw [hγlt 0 (by simp)]
    simp only [Γ, Icc.coe_zero, zero_div, Nat.floor_zero, Nat.cast_zero, sub_zero, hp'0]
  · intro t ht
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    exact ⟨_, _, hγlt t ht1⟩
theorem subset_closure_component {F : Set ℂ} (φ : Circle ≃ₜ F) {x : ℂ} (hx : x ∉ F) :
    F ⊆ closure (connectedComponentIn Fᶜ x) := by
  obtain ⟨A, B, ⟨-, hcomp, hAf, hBf⟩, -, -⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hx' : connectedComponentIn Fᶜ x ∈ componentsIn Fᶜ := mem_image_of_mem _ hx
  rw [hcomp] at hx'
  rcases hx' with h | h
  · rw [h]
    exact hAf.symm.subset.trans frontier_subset_closure
  · rw [mem_singleton_iff.mp h]
    exact hBf.symm.subset.trans frontier_subset_closure
theorem exists_path_to_boundary {F : Set ℂ} (φ : Circle ≃ₜ F) {x p : ℂ} (hx : x ∉ F) (hp : p ∈ F) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = x ∧ γ 1 = p ∧
      ∀ t, t ≠ 1 → γ t ∈ connectedComponentIn Fᶜ x := by
  classical
  set U := connectedComponentIn Fᶜ x with hU
  have hFc := (isCompact_of_oArc φ).isClosed
  have hε : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose δ hδ hconn using fun n => exists_small_connector φ (hε n)
  let η : ℕ → ℝ := fun n => min (δ n / 2) ((1 / 2) ^ n)
  have hη : ∀ n, 0 < η n := fun n => lt_min (half_pos (hδ n)) (hε n)
  let e : ℕ → ℝ := fun n => Nat.casesOn n (η 0) fun k => min (η k) (η (k + 1))
  have he : ∀ n, 0 < e n := by
    intro n
    cases n with
    | zero => exact hη 0
    | succ k => exact lt_min (hη k) (hη (k + 1))
  have heη : ∀ n, e n ≤ η n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have heη' : ∀ n, e (n + 1) ≤ η n := fun n => min_le_left _ _
  have hclosure := subset_closure_component φ hx hp
  choose y hyU hyd using fun n => Metric.mem_closure_iff.mp hclosure (e n) (he n)
  have hUeq : ∀ n, connectedComponentIn Fᶜ (y n) = U := fun n =>
      (connectedComponentIn_eq (hyU n)).symm
  have hyF : ∀ n, y n ∉ F := fun n => connectedComponentIn_subset _ _ (hyU n)
  have hdist : ∀ n, dist (y n) (y (n + 1)) < δ n := by
    intro n
    have h1 := hyd n
    have h2 := hyd (n + 1)
    have h3 := dist_triangle_right (y n) (y (n + 1)) p
    have h4 : η n ≤ δ n / 2 := min_le_left _ _
    rw [dist_comm p] at h1 h2
    linarith [heη n, heη' n]
  have hstep : ∀ n, ∃ q : Path (y n) (y (n + 1)), (∀ t, q t ∈ U) ∧ ∀ t, dist (q t) p ≤
      2 * (1 / 2) ^ n := by
    intro n
    obtain ⟨C, hC, hCF, h1, h2, h3⟩ := hconn n (y n) (y (n + 1)) (hyF n) (hyF (n + 1))
      (by rw [hUeq]; exact hyU (n + 1)) (hdist n)
    obtain ⟨q, hq⟩ := hC.joinedIn _ h1 _ h2
    refine ⟨q, fun t => ?_, fun t => ?_⟩
    · rw [← hUeq n]
      exact hC.isConnected.isPreconnected.subset_connectedComponentIn h1 hCF (hq t)
    · have h4 : dist (q t) (y n) < (1 / 2) ^ n := h3 (hq t)
      have h5 := hyd n
      have h6 : η n ≤ (1 / 2) ^ n := min_le_right _ _
      have h7 := dist_triangle (q t) (y n) p
      rw [dist_comm p] at h5
      linarith [heη n]
  choose q hqU hqd using hstep
  have hxy : y 0 ∈ U := hyU 0
  have hUopen : IsOpen U := isOpen_component hFc x
  have hUpath : IsPathConnected U :=
    hUopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
  obtain ⟨q₀, hq₀⟩ := hUpath.joinedIn x (mem_connectedComponentIn hx) _ hxy
  obtain ⟨B, hB⟩ := (isCompact_range q₀.continuous).isBounded.subset_closedBall p
  let P : ℕ → unitInterval → ℂ := fun n => Nat.casesOn n q₀ fun k => q k
  let r : ℕ → ℝ := fun n => Nat.casesOn n B fun k => 2 * (1 / 2) ^ k
  have hr : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact h
  have hPc : ∀ n, Continuous (P n) := by
    intro n
    cases n with
    | zero => exact q₀.continuous
    | succ k => exact (q k).continuous
  have hlink : ∀ n, P n 1 = P (n + 1) 0 := by
    intro n
    cases n with
    | zero => exact q₀.target.trans (q 0).source.symm
    | succ k => exact (q k).target.trans (q (k + 1)).source.symm
  have hclose : ∀ n t, dist (P n t) p ≤ r n := by
    intro n t
    cases n with
    | zero => exact mem_closedBall.mp (hB ⟨t, rfl⟩)
    | succ k => exact hqd k t
  obtain ⟨γ, hγc, hγ0, hγ1, hγU⟩ := exists_path_of_tendsto hPc hlink hr hclose
  refine ⟨γ, hγc, hγ0.trans q₀.source, hγ1, fun t ht => ?_⟩
  obtain ⟨n, s, hs⟩ := hγU t ht
  rw [hs]
  cases n with
  | zero => exact hq₀ s
  | succ k => exact hqU k s
theorem exists_crossCut {F : Set ℂ} (φ : Circle ≃ₜ F) {x p q : ℂ} (hx : x ∉ F) (hp : p ∈ F)
    (hq : q ∈ F) (hpq : p ≠ q) :
    ∃ e : unitInterval → ℂ, Continuous e ∧ Function.Injective e ∧ e 0 = p ∧ e 1 = q ∧
      ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ connectedComponentIn Fᶜ x := by
  obtain ⟨γ₁, hc₁, h1₀, h1₁, h1U⟩ := exists_path_to_boundary φ hx hp
  obtain ⟨γ₂, hc₂, h2₀, h2₁, h2U⟩ := exists_path_to_boundary φ hx hq
  let P₁ : Path x p := ⟨⟨γ₁, hc₁⟩, h1₀, h1₁⟩
  let P₂ : Path x q := ⟨⟨γ₂, hc₂⟩, h2₀, h2₁⟩
  let P : Path p q := P₁.symm.trans P₂
  obtain ⟨e, hec, hei, he0, he1, her⟩ := exists_arc_of_path P.continuous
    (by rw [P.source, P.target]; exact hpq)
  rw [P.source] at he0
  rw [P.target] at he1
  refine ⟨e, hec, hei, he0, he1, fun t ht0 ht1 => ?_⟩
  have htmem : e t ∈ range P := her ⟨t, rfl⟩
  have hrange : range P = range P₁.symm ∪ range P₂ := Path.trans_range _ _
  have hne0 : e t ≠ p := fun h => ht0 (hei (h.trans he0.symm))
  have hne1 : e t ≠ q := fun h => ht1 (hei (h.trans he1.symm))
  rw [hrange] at htmem
  rcases htmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs' : γ₁ (unitInterval.symm s) = e t := hs
    by_cases h : unitInterval.symm s = 1
    · rw [h, h1₁] at hs'
      exact absurd hs'.symm hne0
    · rw [← hs']
      exact h1U _ h
  · have hs' : γ₂ s = e t := hs
    by_cases h : s = 1
    · rw [h, h2₁] at hs'
      exact absurd hs'.symm hne1
    · rw [← hs']
      exact h2U _ h
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric
def inner (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ Bornology.IsBounded (connectedComponentIn Fᶜ z)}
def outer (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ ¬ Bornology.IsBounded (connectedComponentIn Fᶜ z)}
structure IsJordanParts (F : Set ℂ) : Prop where
  isOpen_inner : IsOpen (inner F)
  isOpen_outer : IsOpen (outer F)
  isConnected_inner : IsConnected (inner F)
  isConnected_outer : IsConnected (outer F)
  isBounded_inner : Bornology.IsBounded (inner F)
  not_isBounded_outer : ¬ Bornology.IsBounded (outer F)
  disjoint : Disjoint (inner F) (outer F)
  union_eq : inner F ∪ outer F = Fᶜ
  frontier_inner : frontier (inner F) = F
  frontier_outer : frontier (outer F) = F
  isCompact : IsCompact F
theorem isJordanParts {F : Set ℂ} (φ : Circle ≃ₜ F) : IsJordanParts F := by
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hFc := isCompact_of_oArc φ
  have hAmem : A ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  obtain ⟨a, ha, rfl⟩ := hAmem
  obtain ⟨b, hb, rfl⟩ := hBmem
  have hsplit : ∀ z, z ∉ F → connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ a ∨
      connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ b := by
    intro z hz
    have : connectedComponentIn Fᶜ z ∈ componentsIn Fᶜ := mem_image_of_mem _ hz
    rw [hcomp] at this
    exact this
  have hinner : inner F = connectedComponentIn Fᶜ a := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact h ▸ mem_connectedComponentIn hz
      · exact absurd (h ▸ hzb) hBb
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hAb⟩
  have houter : outer F = connectedComponentIn Fᶜ b := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact absurd (h ▸ hAb) hzb
      · exact h ▸ mem_connectedComponentIn hz
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hBb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFc⟩
  · rw [hinner]; exact isOpen_component hFc.isClosed a
  · rw [houter]; exact isOpen_component hFc.isClosed b
  · rw [hinner]; exact isConnected_connectedComponentIn_iff.mpr ha
  · rw [houter]; exact isConnected_connectedComponentIn_iff.mpr hb
  · rw [hinner]; exact hAb
  · rw [houter]; exact hBb
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
  · ext z
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      by_cases hb' : Bornology.IsBounded (connectedComponentIn Fᶜ z)
      · exact Or.inl ⟨hz, hb'⟩
      · exact Or.inr ⟨hz, hb'⟩
  · rw [hinner]; exact hAf
  · rw [houter]; exact hBf
namespace IsJordanParts
variable {F : Set ℂ}
theorem inner_subset_compl (_h : IsJordanParts F) : inner F ⊆ Fᶜ := fun _ hz => hz.1
theorem outer_subset_compl (_h : IsJordanParts F) : outer F ⊆ Fᶜ := fun _ hz => hz.1
theorem closure_inner (h : IsJordanParts F) : closure (inner F) = inner F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_inner]
theorem closure_outer (h : IsJordanParts F) : closure (outer F) = outer F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_outer]
theorem isCompact_closure_inner (h : IsJordanParts F) : IsCompact (inner F ∪ F) :=
  h.closure_inner ▸ h.isBounded_inner.isCompact_closure
theorem subset_outer (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ outer F).Nonempty) : C ⊆ outer F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  have := hC.subset_right_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
  exact this
theorem subset_inner (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ inner F).Nonempty) : C ⊆ inner F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  exact hC.subset_left_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
theorem mem_outer_of_mem_closure (h : IsJordanParts F) {z : ℂ} (hz : z ∈ closure (outer F))
    (hzF : z ∉ F) : z ∈ outer F := by
  rw [h.closure_outer] at hz
  exact hz.resolve_right hzF
end IsJordanParts
structure IsTheta (F F₁ F₂ A₁ A₂ c : Set ℂ) (p q : ℂ) : Prop where
  parts : IsJordanParts F
  parts₁ : IsJordanParts F₁
  parts₂ : IsJordanParts F₂
  eq : F = A₁ ∪ A₂
  eq₁ : F₁ = A₁ ∪ c
  eq₂ : F₂ = A₂ ∪ c
  meet : A₁ ∩ A₂ ⊆ {p, q}
  ends : p ∈ c ∧ q ∈ c
  inside : c \ {p, q} ⊆ inner F
  ends₁ : p ∈ F ∧ q ∈ F
  conn : IsPreconnected c
  ne₁ : (A₁ \ {p, q}).Nonempty
  ne₂ : (A₂ \ {p, q}).Nonempty
namespace IsTheta
variable {F F₁ F₂ A₁ A₂ c : Set ℂ} {p q : ℂ}
theorem symm (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : IsTheta F F₂ F₁ A₂ A₁ c p q where
  parts := h.parts
  parts₁ := h.parts₂
  parts₂ := h.parts₁
  eq := by rw [h.eq, union_comm]
  eq₁ := h.eq₂
  eq₂ := h.eq₁
  meet := by rw [inter_comm]; exact h.meet
  ends := h.ends
  inside := h.inside
  ends₁ := h.ends₁
  conn := h.conn
  ne₁ := h.ne₂
  ne₂ := h.ne₁
theorem c_disjoint_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint c (outer F) := by
  refine Set.disjoint_left.mpr fun z hz hzo => ?_
  by_cases hpq : z ∈ ({p, q} : Set ℂ)
  · rcases hpq with rfl | hpq
    · exact hzo.1 h.ends₁.1
    · rw [mem_singleton_iff.mp hpq] at hzo
      exact hzo.1 h.ends₁.2
  · exact Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨hz, hpq⟩) hzo
theorem outer_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : outer F ⊆ outer F₁ := by
  have hdisj : Disjoint (outer F) F₁ := by
    rw [h.eq₁, Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr fun z hz hzA => hz.1 ?_, h.c_disjoint_outer.symm⟩
    rw [h.eq]
    exact Or.inl hzA
  have hsub : outer F ⊆ inner F₁ ∪ outer F₁ := by
    rw [h.parts₁.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hdisj hz hzF
  by_contra hcon
  have hin : outer F ⊆ inner F₁ := by
    refine h.parts.isConnected_outer.isPreconnected.subset_left_of_subset_union
      h.parts₁.isOpen_inner h.parts₁.isOpen_outer h.parts₁.disjoint hsub ?_
    obtain ⟨z, hz, hzn⟩ := not_subset.mp hcon
    exact ⟨z, hz, (hsub hz).resolve_right hzn⟩
  exact h.parts.not_isBounded_outer (h.parts₁.isBounded_inner.subset hin)
theorem open_arc_subset_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : A₂ \ {p, q} ⊆ outer F₁ := by
  rintro z ⟨hzA, hz⟩
  have hzF : z ∈ F := by rw [h.eq]; exact Or.inr hzA
  have hcl : z ∈ closure (outer F) := h.parts.frontier_outer.symm ▸ hzF |> frontier_subset_closure
  refine h.parts₁.mem_outer_of_mem_closure (closure_mono h.outer_subset₁ hcl) ?_
  rw [h.eq₁]
  rintro (h1 | h1)
  · exact hz (h.meet ⟨h1, hzA⟩)
  · exact (Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨h1, hz⟩)) (by
      exact absurd hzF ((h.inside ⟨h1, hz⟩).1))
theorem inner_disjoint_F (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) F := by
  refine Set.disjoint_left.mpr fun z hz hzF => ?_
  rw [h.eq] at hzF
  have hzF₁ : z ∉ F₁ := hz.1
  rcases hzF with hzA | hzA
  · exact hzF₁ (h.eq₁ ▸ Or.inl hzA)
  · by_cases hpq : z ∈ ({p, q} : Set ℂ)
    · rcases hpq with rfl | hpq
      · exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.1)
      · rw [mem_singleton_iff.mp hpq] at hzF₁
        exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.2)
    · exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.open_arc_subset_outer ⟨hzA, hpq⟩)
theorem inner_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F₁ ⊆ inner F := by
  intro z hz
  have hzF : z ∉ F := fun hzF => Set.disjoint_left.mp h.inner_disjoint_F hz hzF
  have hzU : z ∈ inner F ∪ outer F := by rw [h.parts.union_eq]; exact hzF
  refine hzU.resolve_right fun hzo => ?_
  exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.outer_subset₁ hzo)
theorem disjoint_inner (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) (inner F₂) := by
  have hsub : inner F₁ ⊆ outer F₂ := by
    obtain ⟨a, ha⟩ := h.ne₁
    have haA : a ∈ A₁ := ha.1
    have hao : a ∈ outer F₂ := h.symm.open_arc_subset_outer ha
    have hfr : a ∈ frontier (inner F₁) := by
      rw [h.parts₁.frontier_inner, h.eq₁]
      exact Or.inl haA
    have hcl : a ∈ closure (inner F₁) := frontier_subset_closure hfr
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl _ h.parts₂.isOpen_outer hao
    refine h.parts₂.subset_outer h.parts₁.isConnected_inner.isPreconnected ?_ ⟨z, hz2, hz1⟩
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    rw [h.eq₂] at hwF
    rcases hwF with hwA | hwc
    · exact Set.disjoint_left.mp h.inner_disjoint_F hw (h.eq ▸ Or.inr hwA)
    · exact hw.1 (h.eq₁ ▸ Or.inr hwc)
  exact Set.disjoint_left.mpr fun z h1 h2 =>
    Set.disjoint_left.mp h.parts₂.disjoint h2 (hsub h1)
theorem inter_eq (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : F₁ ∩ F₂ = c := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.eq₁] at h1
    rw [h.eq₂] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h.meet ⟨h1, h2⟩ with rfl | h3
        · exact h.ends.1
        · rw [mem_singleton_iff.mp h3]
          exact h.ends.2
      · exact h2
    · exact h1
  · intro hz
    exact ⟨h.eq₁ ▸ Or.inr hz, h.eq₂ ▸ Or.inr hz⟩
theorem inner_sdiff (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F \ c = inner F₁ ∪ inner F₂ := by
  ext z
  constructor
  · rintro ⟨hz, hzc⟩
    have hzF : z ∉ F := hz.1
    have hz1 : z ∉ F₁ := by
      rw [h.eq₁]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inl h1)
      · exact hzc h1
    have hz2 : z ∉ F₂ := by
      rw [h.eq₂]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inr h1)
      · exact hzc h1
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hzo1 : z ∈ outer F₁ :=
      (show z ∈ inner F₁ ∪ outer F₁ by rw [h.parts₁.union_eq]; exact hz1).resolve_left hcon.1
    have hzo2 : z ∈ outer F₂ :=
      (show z ∈ inner F₂ ∪ outer F₂ by rw [h.parts₂.union_eq]; exact hz2).resolve_left hcon.2
    obtain ⟨w, hw⟩ := h.parts.isConnected_outer.nonempty
    have hw1 := h.outer_subset₁ hw
    have hw2 := h.symm.outer_subset₁ hw
    have hcomp : ∀ {G : Set ℂ}, IsJordanParts G → z ∈ outer G → w ∈ outer G →
        w ∈ connectedComponentIn Gᶜ z := fun hG hz' hw' =>
      hG.isConnected_outer.isPreconnected.subset_connectedComponentIn hz' hG.outer_subset_compl hw'
    have hK : IsPreconnected (F₁ ∩ F₂) := by rw [h.inter_eq]; exact h.conn
    have hunion : F ⊆ F₁ ∪ F₂ := by
      rw [h.eq, h.eq₁, h.eq₂]
      exact union_subset_union subset_union_left subset_union_left
    have hmain := janiszewski h.parts₁.isCompact h.parts₂.isCompact hK
      (fun hh => hh.elim hz1 hz2) (fun hh => hh.elim hw1.1 hw2.1)
      (hcomp h.parts₁ hzo1 hw1) (hcomp h.parts₂ hzo2 hw2)
    have hC : IsPreconnected (connectedComponentIn (F₁ ∪ F₂)ᶜ z) :=
      isPreconnected_connectedComponentIn
    have hdisj : Disjoint (connectedComponentIn (F₁ ∪ F₂)ᶜ z) F :=
      Set.disjoint_left.mpr fun y hy hyF => connectedComponentIn_subset _ _ hy (hunion hyF)
    have hout := h.parts.subset_outer hC hdisj ⟨w, hmain, hw⟩
    exact Set.disjoint_left.mp h.parts.disjoint hz
      (hout (mem_connectedComponentIn fun hh => hh.elim hz1 hz2))
  · rintro (hz | hz)
    · exact ⟨h.inner_subset₁ hz, fun hc => hz.1 (h.eq₁ ▸ Or.inr hc)⟩
    · exact ⟨h.symm.inner_subset₁ hz, fun hc => hz.1 (h.eq₂ ▸ Or.inr hc)⟩
end IsTheta
def IsArcMap {X : Type*} [TopologicalSpace X] (e : unitInterval → X) : Prop :=
  Continuous e ∧ Function.Injective e
theorem oArc_of_two_arcs {X : Type*} [TopologicalSpace X] [T2Space X] {a b : unitInterval → X}
    (ha : IsArcMap a) (hb : IsArcMap b) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h01 : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    Nonempty (Circle ≃ₜ (range a ∪ range b : Set X)) := by
  classical
  have hbd : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w => by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  let τ : Circle → unitInterval := fun w => ⟨(1 - (w : ℂ).re) / 2, by
    have := abs_le.mp (hbd w)
    constructor <;> linarith [this.1, this.2]⟩
  have hτ : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun w : Circle => (w : ℂ) := continuous_subtype_val
    exact ((continuous_const.sub (Complex.continuous_re.comp this)).div_const 2)
  let g : Circle → X := fun w => if 0 ≤ (w : ℂ).im then a (τ w) else b (τ w)
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hsq : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
    have h := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hτ0 : ∀ w : Circle, (w : ℂ).im = 0 → τ w = 0 ∨ τ w = 1 := by
    intro w hw
    have h := hsq w
    rw [hw] at h
    have hfac : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 0
      rw [sub_eq_zero.mp h1]
      norm_num
    · right
      refine Subtype.ext ?_
      change (1 - (w : ℂ).re) / 2 = 1
      rw [eq_neg_of_add_eq_zero_left h1]
      norm_num
  have hg : Continuous g := by
    refine Continuous.if_le (ha.1.comp hτ) (hb.1.comp hτ) continuous_const him ?_
    intro w hw
    rcases hτ0 w hw.symm with h | h
    · simp only [h, h0]
    · simp only [h, h1]
  have hre : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).re = (w' : ℂ).re := fun {w w'} h => by
    have : (1 - (w : ℂ).re) / 2 = (1 - (w' : ℂ).re) / 2 := congrArg Subtype.val h
    linarith
  have hsame : ∀ {w w' : Circle}, τ w = τ w' → 0 ≤ (w : ℂ).im → 0 ≤ (w' : ℂ).im → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have hsameneg : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).im < 0 → (w' : ℂ).im < 0 → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have him0 : ∀ {w : Circle}, τ w = 0 ∨ τ w = 1 → (w : ℂ).im = 0 := by
    intro w h
    have h4 := hsq w
    have hre1 : (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
      rcases h with h | h
      · left
        have : (1 - (w : ℂ).re) / 2 = 0 := congrArg Subtype.val h
        linarith
      · right
        have : (1 - (w : ℂ).re) / 2 = 1 := congrArg Subtype.val h
        linarith
    rcases hre1 with h1 | h1 <;> rw [h1] at h4 <;> nlinarith [mul_self_nonneg (w : ℂ).im]
  have hmixed : ∀ {w w' : Circle}, 0 ≤ (w : ℂ).im → (w' : ℂ).im < 0 → a (τ w) = b (τ w') → False :=
      by
    intro w w' h1 h2 h
    rcases h01 _ _ h with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact absurd (him0 (Or.inl h3)) h2.ne
    · exact absurd (him0 (Or.inr h3)) h2.ne
  have hgi : Function.Injective g := by
    intro w w' h
    simp only [g] at h
    by_cases h1 : 0 ≤ (w : ℂ).im <;> by_cases h2 : 0 ≤ (w' : ℂ).im
    · simp only [h1, h2, ite_true] at h
      exact hsame (ha.2 h) h1 h2
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h1 (not_le.mp h2) h).elim
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h2 (not_le.mp h1) h.symm).elim
    · simp only [h1, h2, ite_false] at h
      exact hsameneg (hb.2 h) (not_le.mp h1) (not_le.mp h2)
  have hrange : range g = range a ∪ range b := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      by_cases h1 : 0 ≤ (w : ℂ).im
      · left
        simp only [g, h1, ite_true]
        exact ⟨_, rfl⟩
      · right
        simp only [g, h1, ite_false]
        exact ⟨_, rfl⟩
    · have hpt : ∀ t : unitInterval, ∃ w : Circle, τ w = t ∧ 0 ≤ (w : ℂ).im ∧
          ∃ w' : Circle, τ w' = t ∧ (w' : ℂ).im ≤ 0 := by
        intro t
        have ht0 := t.2.1
        have ht1 := t.2.2
        set x : ℝ := 1 - 2 * t with hx
        have hx2 : 0 ≤ 1 - x * x := by rw [hx]; nlinarith
        set y := Real.sqrt (1 - x * x) with hy
        have hy2 : y * y = 1 - x * x := Real.mul_self_sqrt hx2
        have hnorm : ∀ s : ℝ, s * s = y * y → ‖(⟨x, s⟩ : ℂ)‖ = 1 := by
          intro s hs
          have h := Complex.sq_norm (⟨x, s⟩ : ℂ)
          rw [Complex.normSq_mk, hs, hy2] at h
          have h3 : ‖(⟨x, s⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [h]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h3
        have hτt : ∀ (s : ℝ) (hs : ‖(⟨x, s⟩ : ℂ)‖ = 1),
            τ ⟨⟨x, s⟩, mem_sphere_zero_iff_norm.mpr hs⟩ = t := by
          intro s hs
          refine Subtype.ext ?_
          change (1 - x) / 2 = t
          rw [hx]
          ring
        refine ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.mpr (hnorm y rfl)⟩, hτt y (hnorm y rfl),
          Real.sqrt_nonneg _, ⟨⟨x, -y⟩, mem_sphere_zero_iff_norm.mpr (hnorm (-y) (by ring))⟩,
          hτt (-y) (hnorm (-y) (by ring)), ?_⟩
        change -y ≤ 0
        linarith [Real.sqrt_nonneg (1 - x * x)]
      rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · obtain ⟨w, hw, h1, -⟩ := hpt t
        exact ⟨w, by simp only [g, h1, ite_true, hw]⟩
      · obtain ⟨-, -, -, w, hw, hle⟩ := hpt t
        rcases eq_or_lt_of_le hle with h2 | h2
        · refine ⟨w, ?_⟩
          simp only [g, h2, le_refl, ite_true, hw]
          rcases hτ0 w h2 with h3 | h3
          · rw [← hw, h3, h0]
          · rw [← hw, h3, h1]
        · exact ⟨w, by simp only [g, not_le.mpr h2, ite_false, hw]⟩
  have hemb := (hg.isClosedEmbedding hgi).isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩
theorem exists_two_arcs {F : Set ℂ} (φ : Circle ≃ₜ F) {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F)
    (hpq : p ≠ q) : ∃ a b : unitInterval → ℂ, IsArcMap a ∧ IsArcMap b ∧ a 0 = p ∧ a 1 = q ∧ b 0 = p ∧ b 1 = q ∧
      range a ∪ range b = F ∧ (∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) := by
  have hpi := Real.pi_pos
  let t : Circle := φ.symm ⟨p, hp⟩
  let P : ℝ → ℂ := fun r => arcPoint φ t r
  have hPc : Continuous P := (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  have hP0 : P 0 = p := by simp [P, arcPoint, t]
  have hP2 : P (2 * Real.pi) = p := by simp [P, arcPoint, t, Circle.exp_two_pi]
  have hexp : ∀ z (hz : z ∈ F), ∃ r, 0 ≤ r ∧ r ≤ 2 * Real.pi ∧ P r = z := by
    intro z hz
    obtain ⟨r, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) 0 le_rfl hpi.le
    refine ⟨r, by simpa using h1, by simpa using h2, ?_⟩
    simp [P, arcPoint, ← h3]
  have hPinj : ∀ r r', 0 ≤ r → r ≤ 2 * Real.pi → 0 ≤ r' → r' ≤ 2 * Real.pi → P r = P r' →
      r = r' ∨ (r = 0 ∧ r' = 2 * Real.pi) ∨ (r = 2 * Real.pi ∧ r' = 0) := by
    intro r r' h1 h2 h3 h4 h
    have h5 : t * Circle.exp r = t * Circle.exp r' := φ.injective (Subtype.ext h)
    have h6 := mul_left_cancel h5
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h6
    have hle : (m : ℝ) * (2 * Real.pi) = r - r' := by linarith
    have hm1 : (m : ℝ) ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm2 : (-1 : ℝ) ≤ m := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm3 : m ≤ 1 := by exact_mod_cast hm1
    have hm4 : -1 ≤ m := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at hle
      constructor <;> nlinarith
    · left
      push_cast at hle
      linarith
    · right; right
      push_cast at hle
      constructor <;> nlinarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hexp q hq
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h => hpq (by rw [← hP0, h, hθ])
  have hθlt : θ < 2 * Real.pi := lt_of_le_of_ne hθ1 fun h => hpq (by rw [← hP2, ← h, hθ])
  have hgap : 0 < 2 * Real.pi - θ := by linarith
  let a : unitInterval → ℂ := fun s => P (θ * s)
  let b : unitInterval → ℂ := fun s => P (2 * Real.pi - (2 * Real.pi - θ) * s)
  have hs0 : ∀ s : unitInterval, 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => ⟨s.2.1, s.2.2⟩
  have hab : ∀ s : unitInterval, 0 ≤ θ * s ∧ θ * s ≤ θ := fun s =>
    ⟨mul_nonneg hθ0 (hs0 s).1, by nlinarith [(hs0 s).2]⟩
  have hbb : ∀ s : unitInterval, θ ≤ 2 * Real.pi - (2 * Real.pi - θ) * s ∧
      2 * Real.pi - (2 * Real.pi - θ) * s ≤ 2 * Real.pi := fun s => by
    constructor <;> nlinarith [(hs0 s).1, (hs0 s).2]
  have hac : IsArcMap a := by
    refine ⟨hPc.comp (continuous_const.mul continuous_subtype_val), fun s s' h => ?_⟩
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2])
        (hab s').1 (by linarith [(hab s').2]) h with
      h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Subtype.ext (mul_left_cancel₀ hθpos.ne' h1)
    · linarith [(hab s').2]
    · linarith [(hab s).2]
  have hbc : IsArcMap b := by
    refine ⟨hPc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)),
      fun s s' h => ?_⟩
    rcases hPinj _ _ (by linarith [(hbb s).1]) (hbb s).2 (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · refine Subtype.ext (mul_left_cancel₀ hgap.ne' ?_)
      linarith
    · linarith [(hbb s).1]
    · linarith [(hbb s').1]
  refine ⟨a, b, hac, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, Icc.coe_zero, mul_zero, hP0]
  · simp only [a, Icc.coe_one, mul_one, hθ]
  · simp only [b, Icc.coe_zero, mul_zero, sub_zero, hP2]
  · simp only [b, Icc.coe_one, mul_one, sub_sub_cancel, hθ]
  · ext z
    constructor
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact (φ _).2
    · intro hz
      obtain ⟨r, h1, h2, rfl⟩ := hexp z hz
      by_cases hr : r ≤ θ
      · left
        refine ⟨⟨r / θ, div_nonneg h1 hθ0, (div_le_one hθpos).mpr hr⟩, ?_⟩
        simp only [a]
        rw [mul_div_cancel₀ _ hθpos.ne']
      · right
        rw [not_le] at hr
        refine ⟨⟨(2 * Real.pi - r) / (2 * Real.pi - θ), div_nonneg (by linarith) hgap.le,
          (div_le_one hgap).mpr (by linarith)⟩, ?_⟩
        simp only [b]
        rw [mul_div_cancel₀ _ hgap.ne']
        congr 1
        ring
  · intro s s' h
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2]) (by linarith [(hbb s').1])
        (hbb s').2 h with
      h1 | ⟨h1, h2⟩ | ⟨h1, -⟩
    · right
      have h2 := (hab s).2
      have h3 := (hbb s').1
      have h4 : θ * s = θ := by linarith
      have h5 : (2 * Real.pi - θ) * s' = 2 * Real.pi - θ := by linarith
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h4.trans (mul_one θ).symm)
      · exact mul_left_cancel₀ hgap.ne' (h5.trans (mul_one _).symm)
    · left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h1.trans (mul_zero θ).symm)
      · refine mul_left_cancel₀ hgap.ne' ?_
        change (2 * Real.pi - θ) * (s' : ℝ) = (2 * Real.pi - θ) * 0
        linarith
    · linarith [(hab s).2]
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric
def closedInner (F : Set ℂ) : Set ℂ := inner F ∪ F
structure IsCut (F : Set ℂ) (a b e : unitInterval → ℂ) : Prop where
  arc_a : IsArcMap a
  arc_b : IsArcMap b
  arc_e : IsArcMap e
  a_zero : a 0 = e 0
  a_one : a 1 = e 1
  b_zero : b 0 = e 0
  b_one : b 1 = e 1
  ne : e 0 ≠ e 1
  union : range a ∪ range b = F
  meet : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
  inside : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F
def side (a e : unitInterval → ℂ) : Set ℂ := range a ∪ range e
namespace IsCut
variable {F : Set ℂ} {a b e : unitInterval → ℂ}
theorem symm (h : IsCut F a b e) : IsCut F b a e where
  arc_a := h.arc_b
  arc_b := h.arc_a
  arc_e := h.arc_e
  a_zero := h.b_zero
  a_one := h.b_one
  b_zero := h.a_zero
  b_one := h.a_one
  ne := h.ne
  union := by rw [union_comm]; exact h.union
  meet := fun s t hst => (h.meet t s hst.symm).imp And.symm And.symm
  inside := h.inside
theorem e_notMem (h : IsCut F a b e) {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : e t ∉ F :=
  (h.inside t h0 h1).1
theorem a_mem (h : IsCut F a b e) (s : unitInterval) : a s ∈ F := h.union ▸ Or.inl ⟨s, rfl⟩
theorem b_mem (h : IsCut F a b e) (s : unitInterval) : b s ∈ F := h.union ▸ Or.inr ⟨s, rfl⟩
theorem a_eq_e (h : IsCut F a b e) (s t : unitInterval) (hst : a s = e t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  by_cases h0 : t = 0
  · left
    refine ⟨h.arc_a.2 ?_, h0⟩
    rw [hst, h0, h.a_zero]
  · by_cases h1 : t = 1
    · right
      refine ⟨h.arc_a.2 ?_, h1⟩
      rw [hst, h1, h.a_one]
    · exact absurd (hst ▸ h.a_mem s) (h.e_notMem h0 h1)
theorem oArc_side (h : IsCut F a b e) : Nonempty (Circle ≃ₜ side a e) :=
  oArc_of_two_arcs h.arc_a h.arc_e h.a_zero h.a_one h.a_eq_e
theorem isTheta (h : IsCut F a b e) (hF : IsJordanParts F) :
    IsTheta F (side a e) (side b e) (range a) (range b) (range e) (e 0) (e 1) := by
  obtain ⟨φ₁⟩ := h.oArc_side
  obtain ⟨φ₂⟩ := h.symm.oArc_side
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 := by
    constructor <;> intro hh <;> have := congrArg Subtype.val hh <;> norm_num at this
  have hcase : ∀ {c : unitInterval → ℂ}, IsArcMap c → c 0 = e 0 → c 1 = e 1 →
      (range c \ {e 0, e 1}).Nonempty := by
    intro c hc h0 h1
    refine ⟨c ⟨1 / 2, by norm_num, by norm_num⟩, ⟨_, rfl⟩, ?_⟩
    rintro (hh | hh)
    · exact hmid.1 (hc.2 (hh.trans h0.symm))
    · exact hmid.2 (hc.2 (mem_singleton_iff.mp hh |>.trans h1.symm))
  refine ⟨hF, isJordanParts φ₁, isJordanParts φ₂, h.union.symm, rfl, rfl, ?_, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩,
      ?_,
    ⟨h.a_zero ▸ h.a_mem 0, h.a_one ▸ h.a_mem 1⟩, ?_, hcase h.arc_a h.a_zero h.a_one,
    hcase h.arc_b h.b_zero h.b_one⟩
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases h.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl h.a_zero
    · exact Or.inr h.a_one
  · rintro _ ⟨⟨t, rfl⟩, hn⟩
    refine h.inside t (fun h0 => hn (Or.inl (by rw [h0]))) fun h1 => hn (Or.inr (by rw [h1]; rfl))
  · exact isPreconnected_range h.arc_e.1
end IsCut
theorem exists_isCut {F : Set ℂ} (φ : Circle ≃ₜ F) {e : unitInterval → ℂ} (he : IsArcMap e) (hne : e 0 ≠ e 1)
    (h0 : e 0 ∈ F) (h1 : e 1 ∈ F) (hin : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F) :
    ∃ a b, IsCut F a b e := by
  obtain ⟨a, b, ha, hb, ha0, ha1, hb0, hb1, hu, hm⟩ := exists_two_arcs φ h0 h1 hne
  exact ⟨a, b, ha, hb, he, ha0, ha1, hb0, hb1, hne, hu, hm, hin⟩
inductive CutTree (P : Set ℂ → Prop) : Set ℂ → Prop
  | leaf {F : Set ℂ} : P (inner F) → CutTree P F
  | node {F : Set ℂ} {a b e : unitInterval → ℂ} : IsCut F a b e → CutTree P (side a e) →
      CutTree P (side b e) → CutTree P F
theorem IsCut.inner_side_subset {F : Set ℂ} {a b e : unitInterval → ℂ} (h : IsCut F a b e)
    (hF : IsJordanParts F) : inner (side a e) ⊆ inner F ∧ inner (side b e) ⊆ inner F :=
  ⟨(h.isTheta hF).inner_subset₁, (h.isTheta hF).symm.inner_subset₁⟩
theorem CutTree.strengthen {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree P F) (hF : Nonempty (Circle ≃ₜ F)) (hq : Q (inner F)) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact .leaf ⟨hq, h⟩
  | @node F a b e hc _ _ ih₁ ih₂ =>
    obtain ⟨φ⟩ := hF
    have hsub := hc.inner_side_subset (isJordanParts φ)
    exact .node hc (ih₁ hc.oArc_side (hQ hsub.1 hq)) (ih₂ hc.symm.oArc_side (hQ hsub.2 hq))
theorem CutTree.bind {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree Q F) (hF : Nonempty (Circle ≃ₜ F))
    (hnext : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree P G) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact (hnext _ hF).strengthen hQ hF h
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)
theorem CutTree.map {P Q : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F)
    (hF : Nonempty (Circle ≃ₜ F))
    (h : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → P (inner G) → Q (inner G)) : CutTree Q F := by
  induction ht with
  | leaf hp => exact .leaf (h _ hF hp)
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
theorem exists_small_arc {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ := by
  obtain ⟨η, δ, hη, hηπ, hδ, hnear, hfar⟩ := exists_arc_constants φ hρ
  refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
  let t : Circle := φ.symm ⟨u, hu⟩
  have hut : arcPoint φ t 0 = u := by simp [arcPoint, t]
  obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨v, hv⟩) η hη.le hηπ.le
  have hvθ : arcPoint φ t θ = v := by simp [arcPoint, ← h3]
  have hθ : θ ≤ η := by
    by_contra hc
    have := hfar t θ ⟨(not_le.mp hc).le, h2⟩
    rw [hvθ, hut, dist_comm] at this
    linarith
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  refine ⟨(fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η, ?_,
      isPreconnected_Icc.image _ hthetac.continuousOn,
    ⟨0, ⟨by linarith, hη.le⟩, hut⟩, ⟨θ, ⟨h1, hθ⟩, hvθ⟩, ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact (φ _).2
  · rintro _ ⟨r, hr, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t r (abs_le.mpr hr)
theorem exists_interval_of_mem {V : Set ℝ} (hV : IsOpen V) (hb : Bornology.IsBounded V) {r : ℝ}
    (hr : r ∈ V) : ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hout : ∀ x, R < |x| → x ∉ V := fun x hx hxV => by
    have := hR hxV
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hA : IsClosed (Vᶜ ∩ Iic r) := hV.isClosed_compl.inter isClosed_Iic
  have hB : IsClosed (Vᶜ ∩ Ici r) := hV.isClosed_compl.inter isClosed_Ici
  have hRabs : |r| ≤ R := by
    have := hR hr
    rwa [mem_closedBall, Real.dist_eq, sub_zero] at this
  have hRnn : 0 ≤ R := (abs_nonneg r).trans hRabs
  have hneA : (Vᶜ ∩ Iic r).Nonempty := by
    refine ⟨-R - 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).1
      change -R - 1 ≤ r
      linarith
  have hneB : (Vᶜ ∩ Ici r).Nonempty := by
    refine ⟨R + 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).2
      change r ≤ R + 1
      linarith
  have hbddA : BddAbove (Vᶜ ∩ Iic r) := ⟨r, fun _ h => h.2⟩
  have hbddB : BddBelow (Vᶜ ∩ Ici r) := ⟨r, fun _ h => h.2⟩
  have ha := hA.csSup_mem hneA hbddA
  have hb' := hB.csInf_mem hneB hbddB
  set a := sSup (Vᶜ ∩ Iic r)
  set b := sInf (Vᶜ ∩ Ici r)
  have har : a < r := lt_of_le_of_ne ha.2 fun h => ha.1 (h ▸ hr)
  have hrb : r < b := lt_of_le_of_ne hb'.2 fun h => hb'.1 (h.symm ▸ hr)
  refine ⟨a, b, ⟨har, hrb⟩, fun x hx => ?_, ha.1, hb'.1⟩
  by_contra hn
  rcases le_total x r with h | h
  · exact absurd (le_csSup hbddA ⟨hn, h⟩) (not_le.mpr hx.1)
  · exact absurd (csInf_le hbddB ⟨hn, h⟩) (not_le.mpr hx.2)
theorem interval_unique {V : Set ℝ} {a b c d : ℝ} (h1 : Ioo a b ⊆ V) (h2 : Ioo c d ⊆ V) (ha : a ∉ V)
    (hb : b ∉ V) (hc : c ∉ V) (hd : d ∉ V) {r : ℝ} (hr : r ∈ Ioo a b) (hr' : r ∈ Ioo c d) :
    a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact absurd (h1 ⟨h, hr'.1.trans hr.2⟩) hc
    · exact h
    · exact absurd (h2 ⟨h, hr.1.trans hr'.2⟩) ha
  have hbd : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · exact absurd (h2 ⟨hr'.1.trans hr.2, h⟩) hb
    · exact h
    · exact absurd (h1 ⟨hr.1.trans hr'.2, h⟩) hd
  exact ⟨hac, hbd⟩
private theorem exp_sub_eq_one {w u v : ℂ} (h1 : w = exp u) (h2 : w = exp v) : exp (u - v) = 1 := by
  rw [exp_sub, ← h1, ← h2]
  exact div_self (h1 ▸ exp_ne_zero u)
private theorem two_pi_le_norm {u : ℂ} (h : exp u = 1) (hne : u ≠ 0) : 2 * Real.pi ≤ ‖u‖ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hk)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  nlinarith [Real.pi_pos]
theorem no_cross {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ δ : ℝ} (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (hsmall : ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ)
    {ι : ℝ → ℂ} (hι : Isometry ι) {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ}
    (hline : ∀ z, ℓ z = t → z ∈ range ι) (hℓι : ∀ r, ℓ (ι r) = t)
    (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) {G : Set ℂ} (hG : IsPreconnected G)
    (hGW : G ⊆ inner F)
    (hlong : ∀ a b, Ioo a b ⊆ ι ⁻¹' inner F → ι a ∉ inner F → ι b ∉ inner F → δ ≤ b - a →
      ∀ r ∈ Ioo a b, ι r ∉ G)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) (h1 : ℓ y₁ < t - ρ) (h2 : t + ρ < ℓ y₂) : False := by
  classical
  have J := isJordanParts φ
  set W := inner F with hW
  have hWo : IsOpen W := J.isOpen_inner
  have hιc := hι.continuous
  have hιi := hι.injective
  obtain ⟨R, hR⟩ := J.isCompact_closure_inner.isBounded.subset_ball 0
  have hRW : ∀ z ∈ W, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inl hz))
  have hRF : ∀ z ∈ F, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inr hz))
  have hdistι : ∀ r s, dist (ι r) (ι s) = |r - s| := fun r s => by
    rw [hι.dist_eq, Real.dist_eq]
  have hnorm_le : ∀ r, ‖ι r‖ ≤ ‖ι 0‖ + |r| := fun r => by
    have h := norm_sub_norm_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    linarith
  have hnorm_ge : ∀ r, |r| ≤ ‖ι r‖ + ‖ι 0‖ := fun r => by
    have h := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    exact h
  have hR0 : 0 ≤ R := by
    obtain ⟨z, hz⟩ := J.isConnected_inner.nonempty
    exact (norm_nonneg z).trans (hRW z hz).le
  set N := R + ‖ι 0‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set R' := ‖ι 0‖ + N + R with hR'
  set V := ι ⁻¹' W with hV
  have hVo : IsOpen V := hWo.preimage hιc
  have hVb : Bornology.IsBounded V := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := N)).subset fun r hr => ?_
    have h3 := hRW _ hr
    have h4 := hnorm_ge r
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  let Z : Set ℝ := {r | r ∈ V ∧ ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V ∧ δ ≤ b - a}
  let E : Set ℝ := Vᶜ ∪ Z
  have hEc : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro r hr
    have hrV : r ∈ V := by
      by_contra hn
      exact hr (Or.inl hn)
    have hrZ : r ∉ Z := fun h => hr (Or.inr h)
    obtain ⟨a, b, hab, hsub, ha, hb⟩ := exists_interval_of_mem hVo hVb hrV
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hab) fun r' hr' hE => ?_
    rcases hE with hE | ⟨hr'V, c, d, hcd, hsub', hc, hd, hl⟩
    · exact hE (hsub hr')
    · obtain ⟨rfl, rfl⟩ := interval_unique hsub hsub' ha hb hc hd hr' hcd
      exact hrZ ⟨hrV, _, _, hab, hsub, ha, hb, hl⟩
  set Q := Icc (-N) N with hQ
  set P := E ∩ Q with hP
  have hPc : IsCompact P := isCompact_Icc.inter_left hEc
  set B := closedBall (0 : ℂ) R' with hB
  set K := (Wᶜ ∩ B) ∪ ι '' P with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R').inter_left hWo.isClosed_compl).union (hPc.image hιc)
  have hGK : G ⊆ Kᶜ := by
    rintro z hz (h | ⟨r, hr, rfl⟩)
    · exact h.1 (hGW hz)
    · rcases hr.1 with h | ⟨hrV, a, b, hab, hsub, ha, hb, hl⟩
      · exact h (hGW hz)
      · exact hlong a b hsub ha hb hl r hab hz
  have hcomp : y₂ ∈ connectedComponentIn Kᶜ y₁ := hG.subset_connectedComponentIn hy₁ hGK hy₂
  obtain ⟨l, hlc, hl⟩ := hasLogOn_div_of_same_component hKc.isClosed (hGK hy₁) hcomp
  let f : ℂ → ℂ := fun z => (z - y₂) / (z - y₁)
  have hy₁L : ∀ r, ι r ≠ y₁ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hy₂L : ∀ r, ι r ≠ y₂ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hfι : HasLogOn (univ : Set ℝ) fun r => f (ι r) := by
    refine hasLogOn_univ_of_ne_zero ?_ fun r => ?_
    · exact (hιc.sub continuous_const).div (hιc.sub continuous_const)
        fun r => sub_ne_zero.mpr (hy₁L r)
    · exact div_ne_zero (sub_ne_zero.mpr (hy₂L r)) (sub_ne_zero.mpr (hy₁L r))
  set I := ι '' Q with hI
  have hIc : IsCompact I := isCompact_Icc.image hιc
  obtain ⟨g, hgc, hg⟩ : HasLogOn I f :=
    hasLogOn_image isCompact_Icc hιc.continuousOn hιi.injOn (hfι.mono (subset_univ _))
  have hPK : ∀ r ∈ P, ι r ∈ K := fun r hr => Or.inr ⟨r, hr, rfl⟩
  have hPI : ∀ r ∈ P, ι r ∈ I := fun r hr => ⟨r, hr.2, rfl⟩
  let n : ℝ → ℂ := fun r => l (ι r) - g (ι r)
  have hnc : ContinuousOn n P := by
    refine ContinuousOn.sub ?_ ?_
    · exact hlc.comp hιc.continuousOn hPK
    · exact hgc.comp hιc.continuousOn hPI
  have hnexp : ∀ r ∈ P, exp (n r) = 1 := fun r hr => exp_sub_eq_one (hl _ (hPK r hr))
      (hg _ (hPI r hr))
  have hstart : -N ∈ P := by
    refine ⟨Or.inl fun h => ?_, ⟨le_rfl, by linarith⟩⟩
    have h3 := hRW _ h
    have h4 := hnorm_ge (-N)
    rw [abs_neg, abs_of_pos hNpos] at h4
    linarith
  set n₀ := n (-N) with hn₀
  have hconst : ∀ r ∈ P, n r = n₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₂, hr₂, hne⟩ := hcon
    let d : ℝ → ℝ := fun r => ‖n r - n₀‖
    have hdc : ContinuousOn d P := (hnc.sub continuousOn_const).norm
    have hP₁ : IsClosed (P ∩ d ⁻¹' Iic 0) := hdc.preimage_isClosed_of_isClosed hPc.isClosed
        isClosed_Iic
    have hP₂ : IsClosed (P ∩ d ⁻¹' Ici (2 * Real.pi)) :=
      hdc.preimage_isClosed_of_isClosed hPc.isClosed isClosed_Ici
    have hcase : ∀ r ∈ P, r ∈ d ⁻¹' Iic 0 ∨ r ∈ d ⁻¹' Ici (2 * Real.pi) := by
      intro r hr
      by_cases h : n r = n₀
      · left
        change ‖n r - n₀‖ ≤ 0
        rw [h, sub_self, norm_zero]
      · right
        refine two_pi_le_norm ?_ (sub_ne_zero.mpr h)
        rw [exp_sub, hnexp r hr, hnexp _ hstart, div_one]
    have hd₀ : (-N) ∈ d ⁻¹' Iic 0 := by
      change ‖n (-N) - n₀‖ ≤ 0
      rw [← hn₀, sub_self, norm_zero]
    have hd₂ : r₂ ∈ d ⁻¹' Ici (2 * Real.pi) := by
      refine (hcase r₂ hr₂).resolve_left fun h => hne ?_
      have : ‖n r₂ - n₀‖ ≤ 0 := h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have hdisj : ∀ r, r ∈ d ⁻¹' Iic 0 → r ∈ d ⁻¹' Ici (2 * Real.pi) → False := by
      intro r h1' h2'
      have h3 : d r ≤ 0 := h1'
      have h4 : 2 * Real.pi ≤ d r := h2'
      linarith [Real.pi_pos]
    obtain ⟨u, hu, humax⟩ := ((hPc.of_isClosed_subset hP₁ inter_subset_left).inter_right
      (isClosed_Iic (a := r₂))).exists_isGreatest ⟨-N, ⟨hstart, hd₀⟩, hr₂.2.1⟩
    obtain ⟨v, hv, hvmin⟩ := ((hPc.of_isClosed_subset hP₂ inter_subset_left).inter_right
      (isClosed_Ici (a := u))).exists_isLeast ⟨r₂, ⟨hr₂, hd₂⟩, hu.2⟩
    have huv : u < v := lt_of_le_of_ne hv.2 fun h => hdisj u hu.1.2 (h ▸ hv.1.2)
    have hgapP : ∀ r ∈ Ioo u v, r ∉ P := by
      intro r hr hrP
      rcases hcase r hrP with h | h
      · exact absurd (humax ⟨⟨hrP, h⟩, (hr.2.le.trans (hvmin ⟨⟨hr₂, hd₂⟩, hu.2⟩))⟩)
            (not_le.mpr hr.1)
      · exact absurd (hvmin ⟨⟨hrP, h⟩, hr.1.le⟩) (not_le.mpr hr.2)
    have huQ : u ∈ Q := hu.1.1.2
    have hvQ : v ∈ Q := hv.1.1.2
    have hgapV : ∀ r ∈ Ioo u v, r ∈ V ∧ r ∉ Z := by
      intro r hr
      have hrQ : r ∈ Q := ⟨huQ.1.trans hr.1.le, hr.2.le.trans hvQ.2⟩
      have hrE : r ∉ E := fun h => hgapP r hr ⟨h, hrQ⟩
      constructor
      · by_contra hn
        exact hrE (Or.inl hn)
      · exact fun h => hrE (Or.inr h)
    have hsub : Ioo u v ⊆ V := fun r hr => (hgapV r hr).1
    have huV : u ∉ V := by
      intro huV
      rcases hu.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h huV
      · obtain ⟨r, hr⟩ := exists_between (lt_min huv hce.2)
        have hrIoo : r ∈ Ioo u v := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        have hrce : r ∈ Ioo c e := ⟨hce.1.trans hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hvV : v ∉ V := by
      intro hvV
      rcases hv.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h hvV
      · obtain ⟨r, hr⟩ := exists_between (max_lt huv hce.1)
        have hrIoo : r ∈ Ioo u v := ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩
        have hrce : r ∈ Ioo c e := ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2.trans hce.2⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hshort : v - u < δ := by
      by_contra hc
      rw [not_lt] at hc
      obtain ⟨r, hr⟩ := exists_between huv
      exact (hgapV r hr).2 ⟨hsub hr, u, v, hr, hsub, huV, hvV, hc⟩
    have hend : ∀ x ∈ Icc u v, x ∉ V → ι x ∈ F := by
      intro x hx hxV
      have h3 : ι x ∈ closure (ι '' Ioo u v) := by
        have h4 : x ∈ closure (Ioo u v) := by rw [closure_Ioo huv.ne]; exact hx
        exact image_closure_subset_closure_image hιc ⟨x, h4, rfl⟩
      have h5 : ι '' Ioo u v ⊆ W := by
        rintro _ ⟨r, hr, rfl⟩
        exact hsub hr
      have h6 := closure_mono h5 h3
      rw [hW, J.closure_inner] at h6
      exact h6.resolve_left hxV
    have huF := hend u ⟨le_rfl, huv.le⟩ huV
    have hvF := hend v ⟨huv.le, le_rfl⟩ hvV
    have hduv : dist (ι u) (ι v) < δ := by
      rw [hdistι, abs_sub_comm, abs_of_pos (by linarith)]
      exact hshort
    obtain ⟨A, hAF, hApre, huA, hvA, hAball⟩ := hsmall _ huF _ hvF hduv
    set D := closedBall (ι u) ρ with hD
    have hyD : ∀ y, ρ < |ℓ y - t| → y ∉ D := by
      intro y hy hyD
      have h3 := hlip y u
      have h4 : dist y (ι u) ≤ ρ := hyD
      linarith
    have hy₁D : y₁ ∉ D := hyD _ (by rw [abs_of_neg (by linarith)]; linarith)
    have hy₂D : y₂ ∉ D := hyD _ (by rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨lD, hlDc, hlD⟩ := hasLogOn_closedBall (f := f) hρ.le
      (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
        (continuousOn_id.sub continuousOn_const) fun z hz => sub_ne_zero.mpr fun e => hy₁D (e ▸ hz))
      (fun z hz => div_ne_zero (sub_ne_zero.mpr fun e => hy₂D (e ▸ hz))
        (sub_ne_zero.mpr fun e => hy₁D (e ▸ hz)))
    have hAD : A ⊆ D := fun z hz => ball_subset_closedBall (hAball hz)
    have hFK : ∀ z ∈ F, z ∈ K := fun z hz => Or.inl ⟨hz |> fun hz' hzW => hzW.1 hz', by
      refine mem_closedBall_zero_iff.mpr ?_
      have := hRF z hz
      have h0 := norm_nonneg (ι 0)
      linarith⟩
    have hAK : A ⊆ K := fun z hz => hFK z (hAF hz)
    have hval1 : l (ι v) - lD (ι v) = l (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hApre ((hlc.mono hAK).sub (hlDc.mono hAD))
        (fun z hz => exp_sub_eq_one (hl z (hAK hz)) (hlD z (hAD hz))) hvA huA
    let S := ι '' Icc u v
    have hSpre : IsPreconnected S := isPreconnected_Icc.image _ hιc.continuousOn
    have hSI : S ⊆ I := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, ⟨huQ.1.trans hr.1, hr.2.trans hvQ.2⟩, rfl⟩
    have hSD : S ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      rw [hD, mem_closedBall, hdistι, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    have hval2 : g (ι v) - lD (ι v) = g (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hSpre ((hgc.mono hSI).sub (hlDc.mono hSD))
        (fun z hz => exp_sub_eq_one (hg z (hSI hz)) (hlD z (hSD hz)))
        ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩ ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
    have hnuv : n v = n u := by
      simp only [n]
      linear_combination hval1 - hval2
    have hdv : d v = d u := by simp only [d, hnuv]
    exact hdisj u hu.1.2 (by
      have : d u ∈ Ici (2 * Real.pi) := hdv ▸ hv.1.2
      exact this)
  have hlog : HasLogOn (K ∪ I) f := by
    refine hasLogOn_union (gA := l) (gB := fun z => g z + n₀) hKc.isClosed hIc.isClosed hlc
      (hgc.add continuousOn_const) hl (fun z hz => ?_) ?_
    · rw [exp_add, show exp n₀ = 1 from hnexp _ hstart, mul_one]
      exact hg z hz
    · rintro _ ⟨hzK, r, hrQ, rfl⟩
      have hrP : r ∈ P := by
        refine ⟨?_, hrQ⟩
        rcases hzK with h | ⟨r', hr', he⟩
        · exact Or.inl h.1
        · rw [← hιi he]
          exact hr'.1
      have := hconst r hrP
      simp only [n] at this
      linear_combination this
  have hUc : IsCompact (K ∪ I) := hKc.union hIc
  have hy₁U : y₁ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₁ h
    · exact hy₁L r h
  have hy₂U : y₂ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₂ h
    · exact hy₂L r h
  have heq := component_eq_of_hasLogOn hUc hy₁U hy₂U (hlog.inv.congr fun z _ =>
      by simp only [f, inv_div])
  have hin₂ : y₂ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := heq ▸ mem_connectedComponentIn hy₂U
  have hin₁ : y₁ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := mem_connectedComponentIn hy₁U
  have hCpre : IsPreconnected (connectedComponentIn (K ∪ I)ᶜ y₁) :=
      isPreconnected_connectedComponentIn
  have hsph : ∀ z, ‖z‖ = R → z ∈ K := fun z hz => Or.inl ⟨fun hzW => (hRW z hzW).ne hz, by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [hz]
    linarith [norm_nonneg (ι 0)]⟩
  have hCball : ∀ z ∈ connectedComponentIn (K ∪ I)ᶜ y₁, ‖z‖ < R := by
    intro z hz
    by_contra hc
    obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball (0 : ℂ) R) hCpre
      ⟨y₁, hin₁, mem_ball_zero_iff.mpr (hRW _ (hGW hy₁))⟩
      ⟨z, hz, fun h => hc (mem_ball_zero_iff.mp h)⟩
    have hwn : ‖w‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw2)
    exact connectedComponentIn_subset _ _ hw1 (Or.inl (hsph w hwn))
  obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := {z | ℓ z < t}) hCpre
    ⟨y₁, hin₁, show ℓ y₁ < t by linarith⟩ ⟨y₂, hin₂, fun h => by
      have : ℓ y₂ < t := h
      linarith⟩
  have hwt : ℓ w = t := frontier_lt_subset_eq hℓ continuous_const hw2
  obtain ⟨r, rfl⟩ := hline w hwt
  have hrN : |r| ≤ N := by
    have h3 := hCball _ hw1
    have h4 := hnorm_ge r
    linarith
  exact connectedComponentIn_subset _ _ hw1 (Or.inr ⟨r, abs_le.mp hrN, rfl⟩)
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
theorem tree_segments {ι : ℝ → ℂ} (hι : Isometry ι) (L : List (ℝ × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → (∀ x ∈ L, x.1 < x.2) →
      L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) →
      (∀ x ∈ L, ι x.1 ∉ inner G ∧ ι x.2 ∉ inner G) →
      (∀ x ∈ L, ι '' Ioo x.1 x.2 ⊆ inner G ∨ Disjoint (ι '' Ioo x.1 x.2) (inner G)) →
      CutTree (fun U => ∀ x ∈ L, Disjoint (ι '' Ioo x.1 x.2) U) G := by
  induction L with
  | nil =>
    intro G _ _ _ _ _
    exact .leaf (by simp)
  | cons x L ih =>
    intro G hG hlt hpair hend hside
    obtain ⟨φ⟩ := id hG
    have J := isJordanParts φ
    have hanti : ∀ {U V : Set ℂ}, U ⊆ V → Disjoint (ι '' Ioo x.1 x.2) V →
        Disjoint (ι '' Ioo x.1 x.2) U := fun h hd => hd.mono_right h
    have hmap : ∀ {H : Set ℂ}, Nonempty (Circle ≃ₜ H) →
        CutTree (fun U => Disjoint (ι '' Ioo x.1 x.2) U ∧ ∀ y ∈ L, Disjoint (ι '' Ioo y.1 y.2) U) H
            →
        CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) H := fun hH t =>
      t.map hH fun H' _ hp y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hp.1
        · exact hp.2 y hy
    have hxlt := hlt x (List.mem_cons_self)
    have hrest : ∀ y ∈ L, y ∈ x :: L := fun y hy => List.mem_cons_of_mem _ hy
    obtain ⟨hpx, hpL⟩ := List.pairwise_cons.mp hpair
    rcases hside x List.mem_cons_self with hin | hout
    ·
      let e : unitInterval → ℂ := fun s => ι (x.1 + (x.2 - x.1) * s)
      have hgap : 0 < x.2 - x.1 := by linarith [hxlt]
      have hec : Continuous e := hι.continuous.comp (by fun_prop)
      have hei : Function.Injective e := fun s s' h => by
        have h1 := hι.injective h
        exact Subtype.ext (mul_left_cancel₀ hgap.ne' (add_left_cancel h1))
      have he0 : e 0 = ι x.1 := by simp [e]
      have he1 : e 1 = ι x.2 := by simp [e]
      have hmemIcc : ∀ s : unitInterval, x.1 + (x.2 - x.1) * s ∈ Icc x.1 x.2 := fun s => by
        have h0 : 0 ≤ (s : ℝ) := s.2.1
        have h1 : (s : ℝ) ≤ 1 := s.2.2
        constructor <;> nlinarith
      have hrange : range e = ι '' Icc x.1 x.2 := by
        ext z
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨_, hmemIcc s, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨(r - x.1) / (x.2 - x.1), div_nonneg (by linarith [hr.1]) hgap.le,
            (div_le_one hgap).mpr (by linarith [hr.2])⟩, ?_⟩
          simp only [e]
          rw [mul_div_cancel₀ _ hgap.ne']
          congr 1
          ring
      have hend' : ∀ r ∈ Icc x.1 x.2, ι r ∉ inner G → ι r ∈ G := by
        intro r hr hrn
        have h3 : ι r ∈ closure (ι '' Ioo x.1 x.2) := by
          have h4 : r ∈ closure (Ioo x.1 x.2) := by rw [closure_Ioo hxlt.ne]; exact hr
          exact image_closure_subset_closure_image hι.continuous ⟨r, h4, rfl⟩
        have h6 := closure_mono hin h3
        rw [J.closure_inner] at h6
        exact h6.resolve_left hrn
      have hx12 := hend x List.mem_cons_self
      have h0G : e 0 ∈ G := he0 ▸ hend' _ ⟨le_rfl, hxlt.le⟩ hx12.1
      have h1G : e 1 ∈ G := he1 ▸ hend' _ ⟨hxlt.le, le_rfl⟩ hx12.2
      have hne : e 0 ≠ e 1 := fun h => by
        have := hei h
        exact absurd (congrArg Subtype.val this) (by simp)
      have hinside : ∀ s, s ≠ 0 → s ≠ 1 → e s ∈ inner G := by
        intro s h0 h1
        have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
        have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)
        refine hin ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> nlinarith
      obtain ⟨a, b, hc⟩ := exists_isCut φ ⟨hec, hei⟩ hne h0G h1G hinside
      have hT := hc.isTheta J
      have hsplit : ∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G →
          ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∨ ι '' Ioo y.1 y.2 ⊆ inner (side b e) := by
        intro y hy hyin
        have hdisj : Disjoint (ι '' Ioo y.1 y.2) (range e) := by
          rw [hrange]
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', he⟩
          have hrr : r' = r := hι.injective he
          subst hrr
          rcases eq_or_lt_of_le hr'.1 with h | h
          · exact hx12.1 (h ▸ hyin ⟨_, hr, rfl⟩)
          · rcases eq_or_lt_of_le hr'.2 with h' | h'
            · exact hx12.2 (h' ▸ hyin ⟨_, hr, rfl⟩)
            · exact Set.disjoint_left.mp (hpx y hy) ⟨h, h'⟩ hr
        have hsub : ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∪ inner (side b e) := by
          rw [← hT.inner_sdiff]
          exact fun z hz => ⟨hyin hz, Set.disjoint_left.mp hdisj hz⟩
        have hpre : IsPreconnected (ι '' Ioo y.1 y.2) :=
          isPreconnected_Ioo.image _ hι.continuous.continuousOn
        have hJa := hT.parts₁
        have hJb := hT.parts₂
        by_cases hemp : (ι '' Ioo y.1 y.2 ∩ inner (side a e)).Nonempty
        · exact Or.inl (hpre.subset_left_of_subset_union hJa.isOpen_inner hJb.isOpen_inner
            hT.disjoint_inner hsub hemp)
        · right
          intro z hz
          exact (hsub hz).resolve_left fun hz' => hemp ⟨z, hz, hz'⟩
      have hchild : ∀ {c : unitInterval → ℂ} {d : unitInterval → ℂ}, IsCut G c d e →
          (∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G → ι '' Ioo y.1 y.2 ⊆ inner (side c e) ∨
            ι '' Ioo y.1 y.2 ⊆ inner (side d e)) →
          (Disjoint (inner (side c e)) (inner (side d e))) →
          CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) (side c e) := by
        intro c d hcd hsp hdj
        have hsub' := (hcd.inner_side_subset J).1
        have hoa := hcd.oArc_side
        have ht := ih (side c e) hoa (fun y hy => hlt y (hrest y hy)) hpL
          (fun y hy => ⟨fun h => (hend y (hrest y hy)).1 (hsub' h),
            fun h => (hend y (hrest y hy)).2 (hsub' h)⟩)
          (fun y hy => by
            rcases hside y (hrest y hy) with h | h
            · rcases hsp y hy h with h' | h'
              · exact Or.inl h'
              · right
                exact (Set.disjoint_of_subset_left h' hdj.symm)
            · exact Or.inr (h.mono_right hsub'))
        refine hmap hoa (ht.strengthen hanti hoa ?_)
        refine Set.disjoint_left.mpr fun z hz hzin => ?_
        have hzr : z ∈ range e := by
          rw [hrange]
          obtain ⟨r, hr, rfl⟩ := hz
          exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
        exact hzin.1 (Or.inr hzr)
      refine .node hc (hchild hc hsplit hT.disjoint_inner)
        (hchild hc.symm (fun y hy h => (hsplit y hy h).symm) hT.disjoint_inner.symm)
    · have ht := ih G hG (fun y hy => hlt y (hrest y hy)) hpL (fun y hy => hend y (hrest y hy))
        (fun y hy => hside y (hrest y hy))
      exact hmap hG (ht.strengthen hanti hG hout)
theorem line_tree {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) {ι : ℝ → ℂ} (hι : Isometry ι)
    {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ} (hline : ∀ z, ℓ z = t → z ∈ range ι)
    (hℓι : ∀ r, ℓ (ι r) = t) (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) :
    CutTree (fun U => ∀ y₁ ∈ U, ∀ y₂ ∈ U, ℓ y₁ < t - ρ → ℓ y₂ ≤ t + ρ) F := by
  classical
  have J := isJordanParts φ
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_small_arc φ hρ
  set δ := min δ₀ ρ with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hρ
  set V := ι ⁻¹' inner F with hV
  have hVb : Bornology.IsBounded V := by
    obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖ι 0‖)).subset fun r hr => ?_
    have h3 : ‖ι r‖ < R := mem_ball_zero_iff.mp (hR hr)
    have h4 := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hι.dist_eq, Real.dist_eq, sub_zero] at h4
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  obtain ⟨N, hN⟩ := hVb.subset_closedBall 0
  let C : Set (ℝ × ℝ) := {x | Ioo x.1 x.2 ⊆ V ∧ x.1 ∉ V ∧ x.2 ∉ V ∧ δ ≤ x.2 - x.1}
  let κ : ℝ × ℝ → ℤ := fun x => ⌊2 * x.1 / δ⌋ + 1
  have hpoint : ∀ x ∈ C, (κ x : ℝ) * δ / 2 ∈ Ioo x.1 x.2 := by
    intro x hx
    have h1 := Int.floor_le (2 * x.1 / δ)
    have h2 := Int.lt_floor_add_one (2 * x.1 / δ)
    have h3 : (⌊2 * x.1 / δ⌋ : ℝ) * δ ≤ 2 * x.1 := by
      rwa [le_div_iff₀ hδpos] at h1
    have h4 : 2 * x.1 < ((⌊2 * x.1 / δ⌋ : ℝ) + 1) * δ := by
      rwa [div_lt_iff₀ hδpos] at h2
    have h5 := hx.2.2.2
    simp only [κ]
    push_cast
    constructor <;> nlinarith
  have hfin : C.Finite := by
    set K : ℤ := ⌈2 * N / δ⌉ + 1 with hK
    refine Set.Finite.of_injOn (f := κ) (t := Icc (-K) K) ?_ ?_ (Set.finite_Icc _ _)
    · intro x hx
      have h1 : (κ x : ℝ) * δ / 2 ∈ V := hx.1 (hpoint x hx)
      have h2 := hN h1
      rw [mem_closedBall, Real.dist_eq, sub_zero] at h2
      have h3 := abs_le.mp h2
      have h4 := Int.le_ceil (2 * N / δ)
      have h5 : 2 * N ≤ (⌈2 * N / δ⌉ : ℝ) * δ := by rwa [div_le_iff₀ hδpos] at h4
      have h6 : (κ x : ℝ) ≤ K := by
        have : (κ x : ℝ) * δ ≤ (K : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.2]
        exact le_of_mul_le_mul_right this hδpos
      have h7 : (-K : ℝ) ≤ κ x := by
        have : (-(K : ℝ)) * δ ≤ (κ x : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.1]
        exact le_of_mul_le_mul_right this hδpos
      exact ⟨by exact_mod_cast h7, by exact_mod_cast h6⟩
    · intro x hx y hy hxy
      have hp := hpoint x hx
      have hp' := hpoint y hy
      rw [show (κ x : ℝ) = κ y by rw [hxy]] at hp
      obtain ⟨h1, h2⟩ := interval_unique hx.1 hy.1 hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 hp hp'
      exact Prod.ext h1 h2
  let L : List (ℝ × ℝ) := hfin.toFinset.toList
  have hL : ∀ x, x ∈ L ↔ x ∈ C := fun x => by simp [L]
  have hlt : ∀ x ∈ L, x.1 < x.2 := fun x hx => by
    have := ((hL x).mp hx).2.2.2
    linarith
  have hpair : L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) := by
    refine (hfin.toFinset.nodup_toList).imp_of_mem ?_
    intro x y hx hy hne
    have hx' := (hL x).mp hx
    have hy' := (hL y).mp hy
    refine Set.disjoint_left.mpr fun r h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := interval_unique hx'.1 hy'.1 hx'.2.1 hx'.2.2.1 hy'.2.1 hy'.2.2.1 h1 h2
    exact Prod.ext h3 h4
  have ht := tree_segments hι L F ⟨φ⟩ hlt hpair
    (fun x hx => ⟨((hL x).mp hx).2.1, ((hL x).mp hx).2.2.1⟩)
    (fun x hx => Or.inl (image_subset_iff.mpr ((hL x).mp hx).1))
  have hanti : ∀ {U W : Set ℂ}, U ⊆ W → W ⊆ inner F → U ⊆ inner F := fun h h' => h.trans h'
  refine (ht.strengthen hanti ⟨φ⟩ Subset.rfl).map ⟨φ⟩ fun G hG hp y₁ hy₁ y₂ hy₂ h1 => ?_
  obtain ⟨ψ⟩ := hG
  by_contra hc
  rw [not_le] at hc
  refine no_cross φ hρ (min_le_right _ _) (fun u hu v hv huv => hsmall u hu v hv
    (lt_of_lt_of_le huv (min_le_left _ _))) hι hℓ hline hℓι hlip
    (isJordanParts ψ).isConnected_inner.isPreconnected hp.1 ?_ hy₁ hy₂ h1 hc
  intro a b hsub ha hb hl r hr hrG
  have hx : (a, b) ∈ L := (hL _).mpr ⟨hsub, ha, hb, hl⟩
  exact Set.disjoint_left.mp (hp.2 _ hx) ⟨r, hr, rfl⟩ hrG
private def lineMap (b : Bool) (t r : ℝ) : ℂ := if b then ⟨t, r⟩ else ⟨r, t⟩
private def lineCoord (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im
private theorem isometry_lineMap (b : Bool) (t : ℝ) : Isometry (lineMap b t) := by
  refine Isometry.of_dist_eq fun r s => ?_
  cases b
  · simp only [lineMap, Bool.false_eq_true, ite_false]
    exact Complex.dist_of_im_eq (z := ⟨r, t⟩) (w := ⟨s, t⟩) rfl
  · simp only [lineMap, ite_true]
    exact Complex.dist_of_re_eq (z := ⟨t, r⟩) (w := ⟨t, s⟩) rfl
private theorem lineCoord_lip (b : Bool) (t : ℝ) (z : ℂ) (r : ℝ) :
    |lineCoord b z - t| ≤ dist z (lineMap b t r) := by
  rw [dist_eq_norm]
  cases b
  · simpa [lineCoord, lineMap] using Complex.abs_im_le_norm (z - ⟨r, t⟩)
  · simpa [lineCoord, lineMap] using Complex.abs_re_le_norm (z - ⟨t, r⟩)
private theorem tree_lines (ρ : ℝ) (hρ : 0 < ρ) (Ls : List (Bool × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree (fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ) G := by
  induction Ls with
  | nil =>
    intro G _
    exact .leaf (by simp)
  | cons p Ls ih =>
    intro G hG
    obtain ⟨φ⟩ := id hG
    have hc : Continuous (lineCoord p.1) := by
      cases hb : p.1
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    have ht := line_tree (t := p.2) φ hρ (isometry_lineMap p.1 p.2) hc
      (fun z hz => by
        cases hb : p.1
        · simp only [hb, lineCoord, Bool.false_eq_true, ite_false] at hz
          refine ⟨z.re, ?_⟩
          simp only [lineMap, Bool.false_eq_true, ite_false]
          exact Complex.ext rfl hz.symm
        · simp only [hb, lineCoord, ite_true] at hz
          refine ⟨z.im, ?_⟩
          simp only [lineMap, ite_true]
          exact Complex.ext hz.symm rfl)
      (fun r => by
        cases hb : p.1 <;> simp [lineCoord, lineMap])
      (lineCoord_lip p.1 p.2)
    have hbound := ht.bind (P := fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ)
      (fun h hq y₁ h1 y₂ h2 => hq y₁ (h h1) y₂ (h h2)) hG ih
    refine hbound.map hG fun H _ hp q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.1
    · exact hp.2 q hq
theorem cutTree_small {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {ε : ℝ} (hε : 0 < ε) :
    CutTree (fun U => ∀ x ∈ U, ∀ y ∈ U, dist x y < ε) F := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
  set η := ε / 8 with hη
  have hηpos : 0 < η := by positivity
  set K : ℤ := ⌈R / η⌉ + 3 with hK
  let Ls : List (Bool × ℝ) := (Finset.Icc (-K) K).toList.flatMap fun k =>
    [(true, (k : ℝ) * η), (false, (k : ℝ) * η)]
  have hLs : ∀ (b : Bool) (k : ℤ), k ∈ Icc (-K) K → (b, (k : ℝ) * η) ∈ Ls := by
    intro b k hk
    refine List.mem_flatMap.mpr ⟨k, by simpa using hk, ?_⟩
    cases b <;> simp
  have ht := tree_lines η hηpos Ls F hF
  refine ((ht.strengthen (Q := fun U => U ⊆ inner F) (fun h h' => h.trans h') hF
    Subset.rfl)).map hF fun G _ hp x hx y hy => ?_
  have hclose : ∀ (b : Bool) (x y : ℂ), x ∈ inner G → y ∈ inner G →
      lineCoord b y - lineCoord b x ≤ 3 * η := by
    intro b x y hx hy
    by_contra hc
    rw [not_le] at hc
    set A := lineCoord b x with hA
    have hxn : ‖x‖ < R := mem_ball_zero_iff.mp (hR (hp.1 hx))
    have hAabs : |A| < R := by
      refine lt_of_le_of_lt ?_ hxn
      cases b
      · exact Complex.abs_im_le_norm x
      · exact Complex.abs_re_le_norm x
    set k : ℤ := ⌊(A + η) / η⌋ + 1 with hkdef
    have h1 := Int.floor_le ((A + η) / η)
    have h2 := Int.lt_floor_add_one ((A + η) / η)
    have h3 : (⌊(A + η) / η⌋ : ℝ) * η ≤ A + η := by rwa [le_div_iff₀ hηpos] at h1
    have h4 : A + η < ((⌊(A + η) / η⌋ : ℝ) + 1) * η := by rwa [div_lt_iff₀ hηpos] at h2
    have hkc : (k : ℝ) = (⌊(A + η) / η⌋ : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    have h5 : A + η < (k : ℝ) * η := by rw [hkc]; exact h4
    have h6 : (k : ℝ) * η ≤ A + 2 * η := by rw [hkc]; nlinarith
    have hRK := Int.le_ceil (R / η)
    have hRK' : R ≤ (⌈R / η⌉ : ℝ) * η := by rwa [div_le_iff₀ hηpos] at hRK
    have hKη : (K : ℝ) * η = (⌈R / η⌉ : ℝ) * η + 3 * η := by rw [hK]; push_cast; ring
    have hAb := abs_lt.mp hAabs
    have hkU : k ≤ K := by
      have : (k : ℝ) * η ≤ (K : ℝ) * η := by rw [hKη]; linarith [hAb.2]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkL : -K ≤ k := by
      have : (-(K : ℝ)) * η ≤ (k : ℝ) * η := by
        have : (-(K : ℝ)) * η = -((K : ℝ) * η) := by ring
        rw [this, hKη]
        linarith [hAb.1]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkey := hp.2 (b, (k : ℝ) * η) (hLs b k ⟨hkL, hkU⟩) x hx y hy (by simp only; linarith)
    simp only at hkey
    linarith
  have hre : |x.re - y.re| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose true x y hx hy
    simp only [lineCoord, ite_true] at this
    linarith, by
    have := hclose true y x hy hx
    simp only [lineCoord, ite_true] at this
    linarith⟩
  have him : |x.im - y.im| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose false x y hx hy
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith, by
    have := hclose false y x hy hx
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith⟩
  rw [dist_eq_norm]
  have hn := Complex.norm_le_abs_re_add_abs_im (x - y)
  simp only [Complex.sub_re, Complex.sub_im] at hn
  rw [hη] at hre him
  linarith
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric
def BdMatch (F F' : Set ℂ) (h k : ℂ → ℂ) : Prop :=
  MapsTo h F F' ∧ MapsTo k F' F ∧ LeftInvOn k h F ∧ RightInvOn k h F' ∧
    ContinuousOn h F ∧ ContinuousOn k F'
theorem BdMatch.symm {F F' : Set ℂ} {h k : ℂ → ℂ} (m : BdMatch F F' h k) : BdMatch F' F k h :=
  ⟨m.2.1, m.1, m.2.2.2.1, m.2.2.1, m.2.2.2.2.2, m.2.2.2.2.1⟩
theorem BdMatch.congr {F F' : Set ℂ} {h k h' k' : ℂ → ℂ} (m : BdMatch F F' h k) (e : EqOn h' h F)
    (e' : EqOn k' k F') : BdMatch F F' h' k' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
  refine ⟨fun x hx => e hx ▸ m1 hx, fun x hx => e' hx ▸ m2 hx, ?_, ?_, m5.congr e, m6.congr e'⟩
  · intro x hx
    show k' (h' x) = x
    rw [e hx, e' (m1 hx)]
    exact m3 hx
  · intro x hx
    show h' (k' x) = x
    rw [e' hx, e (m2 hx)]
    exact m4 hx
theorem IsArcMap.exists_inv {e : unitInterval → ℂ} (he : IsArcMap e) :
    ∃ ι : ℂ → unitInterval, (∀ t, ι (e t) = t) ∧ ContinuousOn ι (range e) := by
  classical
  have hemb := (he.1.isClosedEmbedding he.2).isEmbedding
  let E := hemb.toHomeomorph
  refine ⟨fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0, fun t => ?_, ?_⟩
  · have hm : e t ∈ range e := ⟨t, rfl⟩
    simp only [hm, dite_true]
    exact E.symm_apply_apply t
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range e).domRestrict (fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0) =
        fun z : range e => E.symm z := by
      ext z
      simp [Set.domRestrict, z.2]
    rw [this]
    exact E.symm.continuous
theorem bdMatch_of_arcs {c e c' e' : unitInterval → ℂ} (hc : IsArcMap c) (he : IsArcMap e) (hc' : IsArcMap c')
    (he' : IsArcMap e') {h k : ℂ → ℂ} (h1 : ∀ s, h (c s) = c' s) (h2 : ∀ s, h (e s) = e' s)
    (k1 : ∀ s, k (c' s) = c s) (k2 : ∀ s, k (e' s) = e s) :
    BdMatch (range c ∪ range e) (range c' ∪ range e') h k := by
  have hclosed : ∀ {d : unitInterval → ℂ}, IsArcMap d → IsClosed (range d) := fun hd =>
    (isCompact_range hd.1).isClosed
  have hcont : ∀ {d d' : unitInterval → ℂ} {f : ℂ → ℂ}, IsArcMap d → IsArcMap d' → (∀ s, f (d s) = d' s) →
      ContinuousOn f (range d) := by
    intro d d' f hd hd' hf
    obtain ⟨ι, hι, hιc⟩ := hd.exists_inv
    refine (hd'.1.comp_continuousOn hιc).congr ?_
    rintro _ ⟨s, rfl⟩
    change f (d s) = d' (ι (d s))
    rw [hι, hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (h1 s).symm⟩
    · exact Or.inr ⟨s, (h2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (k1 s).symm⟩
    · exact Or.inr ⟨s, (k2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show k (h (c s)) = c s
      rw [h1, k1]
    · show k (h (e s)) = e s
      rw [h2, k2]
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show h (k (c' s)) = c' s
      rw [k1, h1]
    · show h (k (e' s)) = e' s
      rw [k2, h2]
  · exact (hcont hc hc' h1).union_of_isClosed (hcont he he' h2) (hclosed hc) (hclosed he)
  · exact (hcont hc' hc k1).union_of_isClosed (hcont he' he k2) (hclosed hc') (hclosed he')
structure IsPairing (F₀ F₀' : Set ℂ) (h₀ k₀ : ℂ → ℂ) (S : Set (Set ℂ × Set ℂ)) (h k : ℂ → ℂ) :
    Prop where
  fin : S.Finite
  oarc : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.1)
  oarc' : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.2)
  bd : ∀ q ∈ S, BdMatch q.1 q.2 h k
  cov : ⋃ q ∈ S, closedInner q.1 = closedInner F₀
  cov' : ⋃ q ∈ S, closedInner q.2 = closedInner F₀'
  meet : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.1 ∩ closedInner q'.1 ⊆ q.1 ∩ q'.1
  meet' : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.2 ∩ closedInner q'.2 ⊆ q.2 ∩ q'.2
  top : ∀ q ∈ S, closedInner q.1 ∩ F₀ ⊆ q.1
  top' : ∀ q ∈ S, closedInner q.2 ∩ F₀' ⊆ q.2
  ext : EqOn h h₀ F₀
  ext' : EqOn k k₀ F₀'
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
theorem IsPairing.swap (P : IsPairing F₀ F₀' h₀ k₀ S h k) :
    IsPairing F₀' F₀ k₀ h₀ (Prod.swap '' S) k h := by
  refine ⟨P.fin.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.ext', P.ext⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact (P.bd q hq).symm
  · rw [biUnion_image]
    exact P.cov'
  · rw [biUnion_image]
    exact P.cov
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet' q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top q hq
theorem IsCut.closedInner_facts {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e)
    (J : IsJordanParts F) :
    closedInner (side a e) ∪ closedInner (side b e) = closedInner F ∧
    closedInner (side a e) ⊆ closedInner F ∧ closedInner (side b e) ⊆ closedInner F ∧
    closedInner (side a e) ∩ closedInner (side b e) ⊆ range e ∧
    closedInner (side a e) ∩ F ⊆ range a ∧ closedInner (side b e) ∩ F ⊆ range b := by
  have T := c.isTheta J
  have hrange : range e ⊆ closedInner F := by
    rintro _ ⟨t, rfl⟩
    by_cases h0 : t = 0
    · exact Or.inr (by rw [h0, ← c.a_zero]; exact c.a_mem 0)
    · by_cases h1 : t = 1
      · exact Or.inr (by rw [h1, ← c.a_one]; exact c.a_mem 1)
      · exact Or.inl (c.inside t h0 h1)
  have hsub : ∀ {d : unitInterval → ℂ}, (range d ⊆ F) → inner (side d e) ⊆ inner F →
      closedInner (side d e) ⊆ closedInner F := by
    intro d hd hin z hz
    rcases hz with hz | hz | hz
    · exact Or.inl (hin hz)
    · exact Or.inr (hd hz)
    · exact hrange hz
  have ha : range a ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.a_mem s
  have hb : range b ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.b_mem s
  have h1 := hsub ha T.inner_subset₁
  have h2 := hsub hb T.symm.inner_subset₁
  have hnotF : ∀ {d : unitInterval → ℂ} {z : ℂ}, z ∈ closedInner (side d e) → z ∈ F → z ∉ inner (side d e) →
      z ∈ range d ∨ z ∈ range e := fun hz _ hn => hz.resolve_left hn
  refine ⟨?_, h1, h2, ?_, ?_, ?_⟩
  · refine Subset.antisymm (union_subset h1 h2) ?_
    intro z hz
    by_cases hze : z ∈ range e
    · exact Or.inl (Or.inr (Or.inr hze))
    rcases hz with hz | hz
    · have hmem : z ∈ inner F \ range e := ⟨hz, hze⟩
      rw [T.inner_sdiff] at hmem
      rcases hmem with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · rw [← c.union] at hz
      rcases hz with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl h'))
  · rintro z ⟨hz1, hz2⟩
    rcases hz1 with hz1 | hz1 | hz1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd hz2 (Set.disjoint_left.mp T.disjoint_inner hz1)
      · exact absurd (hb hz2) (Set.disjoint_left.mp T.inner_disjoint_F hz1)
      · exact absurd (Or.inr hz2) hz1.1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd (ha hz1) (Set.disjoint_left.mp T.symm.inner_disjoint_F hz2)
      · rcases c.meet _ _ (show a (Classical.choose hz1) = b (Classical.choose hz2) by
          rw [Classical.choose_spec hz1, Classical.choose_spec hz2]) with ⟨h3, -⟩ | ⟨h3, -⟩
        · refine ⟨0, ?_⟩
          rw [← c.a_zero, ← h3, Classical.choose_spec hz1]
        · refine ⟨1, ?_⟩
          rw [← c.a_one, ← h3, Classical.choose_spec hz1]
      · exact hz2
    · exact hz1
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.a_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.a_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.symm.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.b_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.b_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
theorem IsCut.meet_side {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F)
    {G : Set ℂ} (hG : closedInner F ∩ closedInner G ⊆ F ∩ G) :
    closedInner (side a e) ∩ closedInner G ⊆ side a e ∩ G := by
  obtain ⟨-, h1, -, -, h5, -⟩ := c.closedInner_facts J
  rintro z ⟨hz1, hz2⟩
  have hz := hG ⟨h1 hz1, hz2⟩
  exact ⟨Or.inl (h5 ⟨hz1, hz.1⟩), hz.2⟩
theorem IsCut.meet_sides {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F) :
    closedInner (side a e) ∩ closedInner (side b e) ⊆ side a e ∩ side b e := by
  obtain ⟨-, -, -, h4, -, -⟩ := c.closedInner_facts J
  exact fun z hz => ⟨Or.inr (h4 hz), Or.inr (h4 hz)⟩
theorem IsCut.mem_range_of_mem {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) {z : ℂ} (hz : z ∈ F)
    (he : z ∈ range e) : z = e 0 ∨ z = e 1 := by
  obtain ⟨t, rfl⟩ := he
  by_cases h0 : t = 0
  · left
    rw [h0]
  · by_cases h1 : t = 1
    · right
      rw [h1]
    · exact absurd hz (c.e_notMem h0 h1)
theorem IsPairing.cut (P : IsPairing F₀ F₀' h₀ k₀ S h k) {F F' : Set ℂ} (hq : (F, F') ∈ S)
    {a b e : unitInterval → ℂ} (c : IsCut F a b e) :
    ∃ (e' : unitInterval → ℂ) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀
      (insert (side a e, side (h ∘ a) e') (insert (side b e, side (h ∘ b) e') (S \ {(F, F')})))
      h' k' ∧
      closedInner (side (h ∘ a) e') ⊆ closedInner F' ∧ closedInner (side (h ∘ b) e') ⊆
          closedInner F' ∧
      (side a e, side (h ∘ a) e') ≠ (side b e, side (h ∘ b) e') ∧
      (side a e, side (h ∘ a) e') ∉ S \ {(F, F')} ∧ (side b e, side (h ∘ b) e') ∉ S \ {(F, F')} :=
          by
  classical
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := P.bd _ hq
  obtain ⟨φ⟩ := P.oarc _ hq
  obtain ⟨φ'⟩ := P.oarc' _ hq
  simp only at m1 m2 m3 m4 m5 m6 φ φ'
  have J := isJordanParts φ
  have J' := isJordanParts φ'
  have harc : ∀ {d : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → IsArcMap (h ∘ d) := by
    intro d hd hmem
    refine ⟨m5.comp_continuous hd.1 hmem, fun s s' he => hd.2 ?_⟩
    have := congrArg k he
    simp only [Function.comp] at this
    rwa [m3 (hmem s), m3 (hmem s')] at this
  have hae : ∀ s, a s ∈ F := c.a_mem
  have hbe : ∀ s, b s ∈ F := c.b_mem
  have he0 : e 0 ∈ F := c.a_zero ▸ hae 0
  have he1 : e 1 ∈ F := c.a_one ▸ hae 1
  have hne' : h (e 0) ≠ h (e 1) := fun he => c.ne (by
    have := congrArg k he
    rwa [m3 he0, m3 he1] at this)
  obtain ⟨x', hx'⟩ := J'.isConnected_inner.nonempty
  have hx'F : x' ∉ F' := hx'.1
  obtain ⟨e', he'c, he'i, he'0, he'1, he'in⟩ := exists_crossCut φ' hx'F (m1 he0) (m1 he1) hne'
  have he'inner : ∀ t, t ≠ 0 → t ≠ 1 → e' t ∈ inner F' := fun t h0 h1 =>
    J'.subset_inner isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun z hz hzF => connectedComponentIn_subset F'ᶜ x' hz hzF)
      ⟨x', mem_connectedComponentIn hx'F, hx'⟩ (he'in t h0 h1)
  have he'arc : IsArcMap e' := ⟨he'c, he'i⟩
  have c' : IsCut F' (h ∘ a) (h ∘ b) e' := by
    refine ⟨harc c.arc_a hae, harc c.arc_b hbe, he'arc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he'inner⟩
    · simp only [Function.comp, c.a_zero, he'0]
    · simp only [Function.comp, c.a_one, he'1]
    · simp only [Function.comp, c.b_zero, he'0]
    · simp only [Function.comp, c.b_one, he'1]
    · rw [he'0, he'1]
      exact hne'
    · ext w
      constructor
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact m1 (hae s)
        · exact m1 (hbe s)
      · intro hw
        have hkw : k w ∈ F := m2 hw
        rw [← c.union] at hkw
        rcases hkw with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact Or.inl ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
        · exact Or.inr ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
    · intro s t hst
      refine c.meet s t ?_
      have := congrArg k hst
      simp only [Function.comp] at this
      rwa [m3 (hae s), m3 (hbe t)] at this
  obtain ⟨ι, hι, -⟩ := c.arc_e.exists_inv
  obtain ⟨ι', hι', -⟩ := he'arc.exists_inv
  let H : ℂ → ℂ := fun z => if z ∈ range e then e' (ι z) else h z
  let K : ℂ → ℂ := fun w => if w ∈ range e' then e (ι' w) else k w
  have Hrange : ∀ t, H (e t) = e' t := fun t => by
    have : e t ∈ range e := ⟨t, rfl⟩
    simp only [H, this, ite_true, hι]
  have Krange : ∀ t, K (e' t) = e t := fun t => by
    have : e' t ∈ range e' := ⟨t, rfl⟩
    simp only [K, this, ite_true, hι']
  have HF : EqOn H h F := by
    intro z hz
    by_cases hze : z ∈ range e
    · rcases c.mem_range_of_mem hz hze with rfl | rfl
      · rw [Hrange, he'0]
      · rw [Hrange, he'1]
    · simp only [H, hze, ite_false]
  have KF : EqOn K k F' := by
    intro w hw
    by_cases hwe : w ∈ range e'
    · rcases c'.mem_range_of_mem hw hwe with rfl | rfl
      · rw [Krange, he'0, m3 he0]
      · rw [Krange, he'1, m3 he1]
    · simp only [K, hwe, ite_false]
  have hbdside : ∀ {d d' : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → d' = h ∘ d →
      BdMatch (side d e) (side d' e') H K := by
    rintro d _ hd hmem rfl
    refine bdMatch_of_arcs hd c.arc_e (harc hd hmem) he'arc (fun s => HF (hmem s)) Hrange
      (fun s => ?_) Krange
    change K (h (d s)) = d s
    rw [KF (m1 (hmem s))]
    exact m3 (hmem s)
  have hrangesub : range e ⊆ closedInner F := by
    obtain ⟨-, h1, -, -, -, -⟩ := c.closedInner_facts J
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hrangesub' : range e' ⊆ closedInner F' := by
    obtain ⟨-, h1, -, -, -, -⟩ := c'.closedInner_facts J'
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hother : ∀ {G : Set ℂ}, closedInner F ∩ G ⊆ F → EqOn H h G := by
    intro G hG z hz
    by_cases hze : z ∈ range e
    · exact HF (hG ⟨hrangesub hze, hz⟩)
    · simp only [H, hze, ite_false]
  have hother' : ∀ {G : Set ℂ}, closedInner F' ∩ G ⊆ F' → EqOn K k G := by
    intro G hG z hz
    by_cases hze : z ∈ range e'
    · exact KF (hG ⟨hrangesub' hze, hz⟩)
    · simp only [K, hze, ite_false]
  have hp1 : (F, F').1 = F := rfl
  have hsubq : ∀ q ∈ S \ {(F, F')}, closedInner F ∩ closedInner q.1 ⊆ F ∩ q.1 ∧
      closedInner F' ∩ closedInner q.2 ⊆ F' ∩ q.2 := by
    rintro q ⟨hqS, hne⟩
    have hne' : (F, F') ≠ q := fun he => hne he.symm
    exact ⟨P.meet _ hq q hqS hne', P.meet' _ hq q hqS hne'⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c.closedInner_facts J
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := c'.closedInner_facts J'
  have T := c.isTheta J
  obtain ⟨z₁, hz₁⟩ := T.parts₁.isConnected_inner.nonempty
  obtain ⟨z₂, hz₂⟩ := T.parts₂.isConnected_inner.nonempty
  refine ⟨e', H, K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g2, g3, ?_, ?_, ?_⟩
  · exact ((P.fin.subset sdiff_subset).insert _).insert _
  · rintro q (rfl | rfl | hq')
    · exact c.oArc_side
    · exact c.symm.oArc_side
    · exact P.oarc q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact c'.oArc_side
    · exact c'.symm.oArc_side
    · exact P.oarc' q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact hbdside c.arc_a hae rfl
    · exact hbdside c.arc_b hbe rfl
    · have hs := hsubq q hq'
      have hz1 : ∀ {G : Set ℂ} {Z : Set ℂ}, closedInner F ∩ closedInner Z ⊆ F ∩ Z → G ⊆ Z →
          closedInner F ∩ G ⊆ F := by
        intro G Z h1 h2 z hz
        exact (h1 ⟨hz.1, Or.inr (h2 hz.2)⟩).1
      have h3 : closedInner F ∩ q.1 ⊆ F := fun z hz => (hs.1 ⟨hz.1, Or.inr hz.2⟩).1
      have h4 : closedInner F' ∩ q.2 ⊆ F' := fun z hz => (hs.2 ⟨hz.1, Or.inr hz.2⟩).1
      exact (P.bd q hq'.1).congr (hother h3) (hother' h4)
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact f2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact f3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov.subset
    · rw [← P.cov]
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side a e) ∪ closedInner (side b e) := f1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact g2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact g3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov'.subset
    · rw [← P.cov']
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side (h ∘ a) e') ∪ closedInner (side (h ∘ b) e') := g1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c.meet_sides J
    · exact c.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm (side b e)]
      exact c.meet_sides J
    · exact absurd rfl hne
    · exact c.symm.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm q.1]
      exact c.meet_side J (hsubq _ hq1).1
    · rw [inter_comm, inter_comm q.1]
      exact c.symm.meet_side J (hsubq _ hq1).1
    · exact P.meet q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c'.meet_sides J'
    · exact c'.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm (side (h ∘ b) e')]
      exact c'.meet_sides J'
    · exact absurd rfl hne
    · exact c'.symm.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.meet_side J' (hsubq _ hq1).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.symm.meet_side J' (hsubq _ hq1).2
    · exact P.meet' q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (f5 ⟨hz1, P.top _ hq ⟨f2 hz1, hz2⟩⟩)
    · exact Or.inl (f6 ⟨hz1, P.top _ hq ⟨f3 hz1, hz2⟩⟩)
    · exact P.top q hq'.1 ⟨hz1, hz2⟩
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (g5 ⟨hz1, P.top' _ hq ⟨g2 hz1, hz2⟩⟩)
    · exact Or.inl (g6 ⟨hz1, P.top' _ hq ⟨g3 hz1, hz2⟩⟩)
    · exact P.top' q hq'.1 ⟨hz1, hz2⟩
  · refine (hother fun z hz => ?_).trans P.ext
    exact P.top _ hq ⟨hz.1, hz.2⟩
  · refine (hother' fun z hz => ?_).trans P.ext'
    exact P.top' _ hq ⟨hz.1, hz.2⟩
  · intro he
    have h1 : side a e = side b e := congrArg Prod.fst he
    have hin : z₁ ∈ inner (side b e) := h1 ▸ hz₁
    exact Set.disjoint_left.mp T.disjoint_inner hz₁ hin
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f2 (Or.inl hz₁), Or.inl hz₁⟩
    exact Set.disjoint_left.mp T.inner_disjoint_F hz₁ hz.1
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f3 (Or.inl hz₂), Or.inl hz₂⟩
    exact Set.disjoint_left.mp T.symm.inner_disjoint_F hz₂ hz.1
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ}
def Refines (S' S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S', ∃ r ∈ S, closedInner q.1 ⊆ closedInner r.1 ∧ closedInner q.2 ⊆ closedInner r.2
theorem Refines.trans {S₁ S₂ S₃ : Set (Set ℂ × Set ℂ)} (h : Refines S₁ S₂) (h' : Refines S₂ S₃) :
    Refines S₁ S₃ := by
  intro q hq
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  obtain ⟨s, hs, h3, h4⟩ := h' r hr
  exact ⟨s, hs, h1.trans h3, h2.trans h4⟩
theorem Refines.refl (S : Set (Set ℂ × Set ℂ)) : Refines S S :=
  fun q hq => ⟨q, hq, Subset.rfl, Subset.rfl⟩
theorem Refines.swap {S' S : Set (Set ℂ × Set ℂ)} (h : Refines S' S) :
    Refines (Prod.swap '' S') (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  exact ⟨_, ⟨r, hr, rfl⟩, h2, h1⟩
theorem IsPairing.refine {P : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F) :
    ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k → ∀ {F' : Set ℂ},
      (F, F') ∈ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        (∀ q ∈ S, q ≠ (F, F') → q ∈ S') ∧
        ∀ q ∈ S', (q ∈ S ∧ q ≠ (F, F')) ∨
          (P (inner q.1) ∧ closedInner q.1 ⊆ closedInner F ∧ closedInner q.2 ⊆ closedInner F') := by
  induction ht with
  | @leaf F hp =>
    intro S h k P' F' hq
    refine ⟨S, h, k, P', fun q hq' _ => hq', fun q hq' => ?_⟩
    by_cases he : q = (F, F')
    · subst he
      exact Or.inr ⟨hp, Subset.rfl, Subset.rfl⟩
    · exact Or.inl ⟨hq', he⟩
  | @node F a b e c _ _ ih₁ ih₂ =>
    intro S h k P' F' hq
    obtain ⟨φ⟩ := P'.oarc _ hq
    have J := isJordanParts φ
    obtain ⟨e', h₁, k₁, P₁, g2, g3, hne, hn1, hn2⟩ := P'.cut hq c
    obtain ⟨-, f2, f3, -, -, -⟩ := c.closedInner_facts J
    obtain ⟨S₂, h₂, k₂, P₂, h21, h22⟩ := ih₁ P₁ (Or.inl rfl)
    have hb₂ : (side b e, side (h ∘ b) e') ∈ S₂ := h21 _ (Or.inr (Or.inl rfl)) (Ne.symm hne)
    obtain ⟨S₃, h₃, k₃, P₃, h31, h32⟩ := ih₂ P₂ hb₂
    refine ⟨S₃, h₃, k₃, P₃, ?_, ?_⟩
    · intro q hqS hqne
      have hq1 : q ∈ S \ {(F, F')} := ⟨hqS, hqne⟩
      refine h31 q (h21 q (Or.inr (Or.inr hq1)) fun he => hn1 (he ▸ hq1)) fun he => hn2 (he ▸ hq1)
    · intro q hqS
      rcases h32 q hqS with ⟨hq2, hne2⟩ | ⟨hp, h1, h2⟩
      · rcases h22 q hq2 with ⟨hq1, hne1⟩ | ⟨hp, h1, h2⟩
        · rcases hq1 with he | he | he
          · exact absurd he hne1
          · exact absurd he hne2
          · exact Or.inl he
        · exact Or.inr ⟨hp, h1.trans f2, h2.trans g2⟩
      · exact Or.inr ⟨hp, h1.trans f3, h2.trans g3⟩
private theorem IsPairing.make_small_aux {ε : ℝ} (hε : 0 < ε) {T : Set (Set ℂ × Set ℂ)}
    (hT : T.Finite) : ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k →
      T ⊆ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        Refines S' S ∧ ∀ q ∈ S', q ∈ S \ T ∨ ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro S h k P _
    exact ⟨S, h, k, P, Refines.refl S, fun q hq => Or.inl ⟨hq, fun h => h⟩⟩
  | @insert p T hpT _ ih =>
    intro S h k P hsub
    have hpS : p ∈ S := hsub (mem_insert _ _)
    have hpS' : (p.1, p.2) ∈ S := hpS
    obtain ⟨S₁, h₁, k₁, P₁, h1, h2⟩ := P.refine (cutTree_small (P.oarc p hpS) hε) hpS'
    have hTS₁ : T ⊆ S₁ := fun q hq => h1 q (hsub (mem_insert_of_mem _ hq))
      (fun he => hpT (by
        have he' : q = p := he
        exact he' ▸ hq))
    obtain ⟨S₂, h₂, k₂, P₂, h3, h4⟩ := ih P₁ hTS₁
    refine ⟨S₂, h₂, k₂, P₂, h3.trans ?_, fun q hq => ?_⟩
    · intro q hq
      rcases h2 q hq with ⟨hqS, -⟩ | ⟨-, h5, h6⟩
      · exact ⟨q, hqS, Subset.rfl, Subset.rfl⟩
      · exact ⟨p, hpS, h5, h6⟩
    · rcases h4 q hq with ⟨hq1, hq2⟩ | hsm
      · rcases h2 q hq1 with ⟨hqS, hne⟩ | ⟨hp, -, -⟩
        · left
          refine ⟨hqS, ?_⟩
          rintro (he | he)
          · exact hne he
          · exact hq2 he
        · exact Or.inr hp
      · exact Or.inr hsm
private theorem dist_le_of_closure {U : Set ℂ} {ε : ℝ} (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y < ε)
    {x y : ℂ} (hx : x ∈ closure U) (hy : y ∈ closure U) : dist x y ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨x', hx', h1⟩ := Metric.mem_closure_iff.mp hx (η / 2) (half_pos hη)
  obtain ⟨y', hy', h2⟩ := Metric.mem_closure_iff.mp hy (η / 2) (half_pos hη)
  have h3 := hU x' hx' y' hy'
  have h4 := dist_triangle x x' y
  have h5 := dist_triangle x' y' y
  rw [dist_comm y' y] at h5
  linarith
def Mesh (ε : ℝ) (S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S, (∀ x ∈ closedInner q.1, ∀ y ∈ closedInner q.1, dist x y ≤ ε) ∧
    ∀ x ∈ closedInner q.2, ∀ y ∈ closedInner q.2, dist x y ≤ ε
theorem IsPairing.exists_mesh {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
      Refines S' S ∧ Mesh ε S' := by
  have hsmall : ∀ {G : Set ℂ}, Nonempty (Circle ≃ₜ G) →
      (∀ x ∈ inner G, ∀ y ∈ inner G, dist x y < ε) →
      ∀ x ∈ closedInner G, ∀ y ∈ closedInner G, dist x y ≤ ε := by
    rintro G ⟨φ⟩ hs x hx y hy
    have h1 : closedInner G = closure (inner G) := (isJordanParts φ).closure_inner.symm
    rw [h1] at hx hy
    exact dist_le_of_closure hs hx hy
  obtain ⟨S₁, h₁, k₁, P₁, r1, s1⟩ := P.make_small_aux hε P.fin Subset.rfl
  have hs1 : ∀ q ∈ S₁, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s1 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  obtain ⟨S₂, h₂, k₂, P₂, r2, s2⟩ := P₁.swap.make_small_aux hε P₁.swap.fin Subset.rfl
  have hs2 : ∀ q ∈ S₂, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s2 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  have P₃ := P₂.swap
  refine ⟨Prod.swap '' S₂, k₂, h₂, P₃, ?_, ?_⟩
  · refine Refines.trans ?_ r1
    have hsw := r2.swap
    rwa [image_image, show (fun x : Set ℂ × Set ℂ => Prod.swap (Prod.swap x)) = id from
      funext Prod.swap_swap, image_id] at hsw
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, hsmall (P₂.oarc q hq) (hs2 q hq)⟩
    obtain ⟨r, ⟨r', hr', rfl⟩, h3, h4⟩ := r2 q hq
    exact fun x hx y hy => hsmall (P₁.oarc r' hr') (hs1 r' hr') x (h4 hx) y (h4 hy)
def stateRel (S : Set (Set ℂ × Set ℂ)) : Set (ℂ × ℂ) :=
  ⋃ q ∈ S, closedInner q.1 ×ˢ closedInner q.2
theorem IsPairing.dist_le {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hm : Mesh ε S) {x y y' : ℂ}
    (hy : (x, y) ∈ stateRel S) (hy' : (x, y') ∈ stateRel S) : dist y y' ≤ 2 * ε := by
  obtain ⟨q, hq, hxy⟩ := mem_iUnion₂.mp hy
  obtain ⟨q', hq', hxy'⟩ := mem_iUnion₂.mp hy'
  have hε : 0 ≤ ε := by
    have := (hm q hq).2 y hxy.2 y hxy.2
    rwa [dist_self] at this
  by_cases he : q = q'
  · subst he
    have := (hm q hq).2 y hxy.2 y' hxy'.2
    linarith
  · have hz := P.meet q hq q' hq' he ⟨hxy.1, hxy'.1⟩
    have h1 : h x ∈ q.2 := (P.bd q hq).1 hz.1
    have h2 : h x ∈ q'.2 := (P.bd q' hq').1 hz.2
    have h3 := (hm q hq).2 y hxy.2 (h x) (Or.inr h1)
    have h4 := (hm q' hq').2 (h x) (Or.inr h2) y' hxy'.2
    have h5 := dist_triangle y (h x) y'
    linarith
theorem stateRel_swap {S : Set (Set ℂ × Set ℂ)} {x y : ℂ} :
    (x, y) ∈ stateRel S ↔ (y, x) ∈ stateRel (Prod.swap '' S) := by
  constructor
  · intro hxy
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨_, ⟨q, hq, rfl⟩, h1.2, h1.1⟩
  · intro hxy
    obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨q, hq, h1.2, h1.1⟩
theorem Mesh.swap {ε : ℝ} {S : Set (Set ℂ × Set ℂ)} (h : Mesh ε S) : Mesh ε (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(h q hq).2, (h q hq).1⟩
private theorem IsPairing.exists_partner {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {x : ℂ} (hx : x ∈ closedInner F₀) :
    ∃ y, (x, y) ∈ stateRel S := by
  rw [← P.cov] at hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
  obtain ⟨φ⟩ := P.oarc' q hq
  obtain ⟨y, hy⟩ := (isJordanParts φ).isConnected_inner.nonempty
  exact ⟨y, mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inl hy⟩⟩
private theorem isCompact_closedInner {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) :
    IsCompact (closedInner G) := by
  obtain ⟨φ⟩ := hG
  exact (isJordanParts φ).isCompact_closure_inner
private theorem IsPairing.isCompact_stateRel {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) : IsCompact (stateRel S) :=
  P.fin.isCompact_biUnion fun q hq =>
    (isCompact_closedInner (P.oarc q hq)).prod (isCompact_closedInner (P.oarc' q hq))
private theorem nested_inter {R : ℕ → Set (ℂ × ℂ)} (hanti : Antitone R)
    (hc : ∀ n, IsCompact (R n)) {A : Set (ℂ × ℂ)} (hA : IsClosed A)
    (hne : ∀ n, (R n ∩ A).Nonempty) : ((⋂ n, R n) ∩ A).Nonempty := by
  have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => R n ∩ A) (fun n => inter_subset_inter_left _ (hanti (Nat.le_succ n))) hne
    ((hc 0).inter_right hA) (fun n => (hc n).isClosed.inter hA)
  obtain ⟨z, hz⟩ := h
  exact ⟨z, mem_iInter.mpr fun n => (mem_iInter.mp hz n).1, (mem_iInter.mp hz 0).2⟩
private theorem exists_state_seq {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ (S : ℕ → Set (Set ℂ × Set ℂ)) (h k : ℕ → ℂ → ℂ),
      (∀ n, IsPairing F F' h₀ k₀ (S n) (h n) (k n)) ∧ (∀ n, Refines (S (n + 1)) (S n)) ∧
      ∀ n : ℕ, Mesh (1 / ((n : ℝ) + 1)) (S (n + 1)) := by
  classical
  have P₀ : IsPairing F F' h₀ k₀ {(F, F')} h₀ k₀ := by
    refine ⟨finite_singleton _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro _ rfl
      exact hF
    · rintro _ rfl
      exact hF'
    · rintro _ rfl
      exact m
    · simp
    · simp
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl z hz
      exact hz.2
    · rintro _ rfl z hz
      exact hz.2
  let St := {x : Set (Set ℂ × Set ℂ) × (ℂ → ℂ) × (ℂ → ℂ) // IsPairing F F' h₀ k₀ x.1 x.2.1 x.2.2}
  have hstep : ∀ (n : ℕ) (x : St), ∃ y : St, Refines y.1.1 x.1.1 ∧ Mesh (1 / ((n : ℝ) + 1)) y.1.1 :=
      by
    intro n x
    obtain ⟨S', h', k', P', r, hm⟩ := x.2.exists_mesh (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨(S', h', k'), P'⟩, r, hm⟩
  choose next hnext1 hnext2 using hstep
  let X : ℕ → St := fun n => Nat.rec ⟨({(F, F')}, h₀, k₀), P₀⟩ next n
  have hXs : ∀ n, X (n + 1) = next n (X n) := fun n => rfl
  refine ⟨fun n => (X n).1.1, fun n => (X n).1.2.1, fun n => (X n).1.2.2, fun n => (X n).2,
    fun n => ?_, fun n => ?_⟩
  · change Refines (X (n + 1)).1.1 (X n).1.1
    rw [hXs]
    exact hnext1 n (X n)
  · change Mesh _ (X (n + 1)).1.1
    rw [hXs]
    exact hnext2 n (X n)
theorem exists_homeomorph_closedInner {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ Ψ : closedInner F ≃ₜ closedInner F', ∀ x : closedInner F, x.1 ∈ F → (Ψ x).1 = h₀ x.1 := by
  classical
  obtain ⟨S, hs, ks, hP, hRef, hMesh⟩ := exists_state_seq hF hF' m
  let R : ℕ → Set (ℂ × ℂ) := fun n => stateRel (S n)
  have hRanti : Antitone R := antitone_nat_of_succ_le fun n z hz => by
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    obtain ⟨r, hr, h2, h3⟩ := hRef n q hq
    exact mem_iUnion₂.mpr ⟨r, hr, h2 h1.1, h3 h1.2⟩
  have hRc : ∀ n, IsCompact (R n) := fun n => (hP n).isCompact_stateRel
  have hsub : ∀ n, ∀ z ∈ R n, z.1 ∈ closedInner F ∧ z.2 ∈ closedInner F' := by
    intro n z hz
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    exact ⟨(hP n).cov ▸ mem_iUnion₂.mpr ⟨q, hq, h1.1⟩, (hP n).cov' ▸ mem_iUnion₂.mpr ⟨q, hq, h1.2⟩⟩
  set Rinf := ⋂ n, R n with hRinf
  have hRinfc : IsCompact Rinf :=
    (hRc 0).of_isClosed_subset (isClosed_iInter fun n => (hRc n).isClosed) (iInter_subset _ 0)
  have hmemR : ∀ {z}, z ∈ Rinf → ∀ n, z ∈ R n := fun hz n => mem_iInter.mp hz n
  have hsmall : ∀ {a b : ℂ}, (∀ n : ℕ, dist a b ≤ 2 * (1 / ((n : ℝ) + 1))) → a = b := by
    intro a b hab
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    refine (hab n).trans ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 2 / ε < (n : ℝ) + 1 := by linarith
    rw [mul_one_div, div_le_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have huniq : ∀ {x y y' : ℂ}, (x, y) ∈ Rinf → (x, y') ∈ Rinf → y = y' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).dist_le (hMesh n) (hmemR hy _) (hmemR hy' _)
  have huniq' : ∀ {x x' y : ℂ}, (x, y) ∈ Rinf → (x', y) ∈ Rinf → x = x' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).swap.dist_le (hMesh n).swap (stateRel_swap.mp (hmemR hy _))
      (stateRel_swap.mp (hmemR hy' _))
  have hex : ∀ x ∈ closedInner F, ∃ y, (x, y) ∈ Rinf := by
    intro x hx
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := {x} ×ˢ univ)
      (isClosed_singleton.prod isClosed_univ) (fun n => by
        obtain ⟨y, hy⟩ := (hP n).exists_partner hx
        exact ⟨(x, y), hy, rfl, mem_univ _⟩)
    obtain ⟨z1, z2⟩ := z
    have : z1 = x := hzA.1
    subst this
    exact ⟨z2, hz⟩
  have hex' : ∀ y ∈ closedInner F', ∃ x, (x, y) ∈ Rinf := by
    intro y hy
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := univ ×ˢ {y})
      (isClosed_univ.prod isClosed_singleton) (fun n => by
        obtain ⟨x, hx⟩ := (hP n).swap.exists_partner hy
        exact ⟨(x, y), stateRel_swap.mpr hx, mem_univ _, rfl⟩)
    obtain ⟨z1, z2⟩ := z
    have : z2 = y := hzA.2
    subst this
    exact ⟨z1, hz⟩
  have : CompactSpace Rinf := isCompact_iff_compactSpace.mp hRinfc
  have hmem₀ : ∀ z : Rinf, z.1.1 ∈ closedInner F ∧ z.1.2 ∈ closedInner F' := fun z =>
    hsub 0 z.1 (hmemR z.2 0)
  let π₁ : Rinf → closedInner F := fun z => ⟨z.1.1, (hmem₀ z).1⟩
  let π₂ : Rinf → closedInner F' := fun z => ⟨z.1.2, (hmem₀ z).2⟩
  have hπ₁c : Continuous π₁ :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have hπ₂c : Continuous π₂ :=
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  have hπ₁b : Function.Bijective π₁ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : x = x' := congrArg Subtype.val he
      subst h1
      have h2 := huniq hz hz'
      subst h2
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hex x hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hπ₂b : Function.Bijective π₂ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : y = y' := congrArg Subtype.val he
      subst h1
      have h2 := huniq' hz hz'
      subst h2
      rfl
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hex' y hy
      exact ⟨⟨(x, y), hx⟩, rfl⟩
  have : CompactSpace (closedInner F) := isCompact_iff_compactSpace.mp (isCompact_closedInner hF)
  have : CompactSpace (closedInner F') := isCompact_iff_compactSpace.mp (isCompact_closedInner hF')
  let E₁ : Rinf ≃ₜ closedInner F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₁ hπ₁b) hπ₁c
  let E₂ : Rinf ≃ₜ closedInner F' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₂ hπ₂b) hπ₂c
  refine ⟨E₁.symm.trans E₂, fun x hxF => ?_⟩
  have hin : (x.1, h₀ x.1) ∈ Rinf := by
    refine mem_iInter.mpr fun n => ?_
    have hx : x.1 ∈ ⋃ q ∈ S n, closedInner q.1 := by
      rw [(hP n).cov]
      exact x.2
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    have hxq1 : x.1 ∈ q.1 := (hP n).top q hq ⟨hxq, hxF⟩
    have h1 := (hP n).bd q hq |>.1 hxq1
    rw [(hP n).ext hxF] at h1
    exact mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inr h1⟩
  obtain ⟨z, hz⟩ := hπ₁b.2 x
  have hzs : E₁.symm x = z := by
    apply E₁.injective
    rw [E₁.apply_symm_apply]
    exact hz.symm
  change (E₂ (E₁.symm x)).1 = h₀ x.1
  rw [hzs]
  have h1 : z.1.1 = x.1 := congrArg Subtype.val hz
  have h2 : (z.1.1, z.1.2) ∈ Rinf := z.2
  rw [h1] at h2
  exact huniq h2 hin
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Complex
theorem IsJordanParts.eq_of_cover {G : Set ℂ} (J : IsJordanParts G) {O I : Set ℂ} (hO : IsOpen O)
    (hI : IsOpen I) (hdis : Disjoint O I) (hcov : O ∪ I = Gᶜ) (hne : O.Nonempty)
    (hb : Bornology.IsBounded O) : inner G = O ∧ outer G = I := by
  have hsplit : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ Gᶜ → C ⊆ O ∨ C ⊆ I := by
    intro C hC hsub
    have hsub' : C ⊆ O ∪ I := hcov ▸ hsub
    by_cases hemp : (C ∩ O).Nonempty
    · exact Or.inl (hC.subset_left_of_subset_union hO hI hdis hsub' hemp)
    · right
      exact fun z hz => (hsub' hz).resolve_left fun h => hemp ⟨z, hz, h⟩
  have houter : outer G ⊆ I := by
    rcases hsplit J.isConnected_outer.isPreconnected J.outer_subset_compl with h | h
    · exact absurd (hb.subset h) J.not_isBounded_outer
    · exact h
  have hinner : inner G ⊆ O := by
    rcases hsplit J.isConnected_inner.isPreconnected J.inner_subset_compl with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := hne
      have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
      rw [← J.union_eq] at hz'
      rcases hz' with h' | h'
      · exact Set.disjoint_left.mp hdis hz (h h')
      · exact Set.disjoint_left.mp hdis hz (houter h')
  constructor
  · refine Subset.antisymm hinner fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_right fun h => Set.disjoint_left.mp hdis hz (houter h)
  · refine Subset.antisymm houter fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inr hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_left fun h => Set.disjoint_left.mp hdis (hinner h) hz
theorem oArc_sphere : Nonempty (Circle ≃ₜ sphere (0 : ℂ) 1) := by
  have hemb : IsEmbedding fun w : Circle => (w : ℂ) := IsEmbedding.subtypeVal
  have hr : range (fun w : Circle => (w : ℂ)) = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hr)⟩
theorem inner_sphere : inner (sphere (0 : ℂ) 1) = ball 0 1 := by
  obtain ⟨φ⟩ := oArc_sphere
  refine ((isJordanParts φ).eq_of_cover (I := (closedBall 0 1)ᶜ) isOpen_ball
    isClosed_closedBall.isOpen_compl ?_ ?_ ⟨0, by simp⟩ isBounded_ball).1
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2 (ball_subset_closedBall h1)
  · ext z
    simp only [mem_union, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro (h | h) <;> intro h' <;> linarith
    · intro h
      rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 h
      · exact Or.inr (not_le.mpr h1)
theorem closedInner_sphere : closedInner (sphere (0 : ℂ) 1) = closedBall 0 1 := by
  rw [closedInner, inner_sphere, ball_union_sphere]
theorem exists_disc_push {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ θ : ℂ → ℂ, Continuous θ ∧ BijOn θ (closedBall 0 1) (closedBall 0 1) ∧ θ 0 = c ∧
      ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := by
  let θ : ℂ → ℂ := fun z => z + ((1 - ‖z‖ : ℝ) : ℂ) * c
  have hθc : Continuous θ := by fun_prop
  have hnorm : ∀ z, ‖z‖ ≤ 1 → ‖θ z‖ ≤ ‖z‖ + (1 - ‖z‖) * ‖c‖ := fun z hz => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hinj : InjOn θ univ := by
    intro z _ z' _ h
    by_contra hne
    have h1 : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * c := by
      have : z + ((1 - ‖z‖ : ℝ) : ℂ) * c = z' + ((1 - ‖z'‖ : ℝ) : ℂ) * c := h
      push_cast at this ⊢
      linear_combination this
    have h2 : ‖z - z'‖ = |‖z‖ - ‖z'‖| * ‖c‖ := by
      rw [h1, norm_mul, norm_real, Real.norm_eq_abs]
    have h3 : |‖z‖ - ‖z'‖| ≤ ‖z - z'‖ := abs_norm_sub_norm_le z z'
    have h4 : 0 < ‖z - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h5 : |‖z‖ - ‖z'‖| * ‖c‖ ≤ ‖z - z'‖ * ‖c‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg c)
    nlinarith
  have hfix : ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := fun z hz => by
    have : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    simp [θ, this]
  have hmaps : MapsTo θ (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    refine mem_closedBall_zero_iff.mpr ((hnorm z hz').trans ?_)
    nlinarith [norm_nonneg c]
  have hopen : MapsTo θ (ball 0 1) (ball 0 1) := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    refine mem_ball_zero_iff.mpr (lt_of_le_of_lt (hnorm z hz'.le) ?_)
    nlinarith [norm_nonneg c]
  have hzero : θ 0 = c := by simp [θ]
  refine ⟨θ, hθc, ⟨hmaps, hinj.mono (subset_univ _), ?_⟩, hzero, hfix⟩
  have hU : IsOpen (θ '' ball 0 1) :=
    isOpen_image_of_injOn isOpen_ball hθc.continuousOn (hinj.mono (subset_univ _))
  have hclosed : IsClosed (θ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hθc).isClosed
  have hball : ball (0 : ℂ) 1 ⊆ θ '' ball 0 1 := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hU
      ⟨c, mem_ball_zero_iff.mpr hc, 0, by simp, hzero⟩ ?_
    rintro y ⟨hy1, hy2⟩
    have hy3 : y ∈ θ '' closedBall 0 1 :=
      hclosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall) hy1
    obtain ⟨z, hz, rfl⟩ := hy3
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with h | h
    · exact ⟨z, mem_ball_zero_iff.mpr h, rfl⟩
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
      rw [hfix z hzs] at hy2
      exact absurd h (mem_ball_zero_iff.mp hy2).ne
  intro y hy
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with h | h
  · obtain ⟨z, hz, rfl⟩ := hball (mem_ball_zero_iff.mpr h)
    exact ⟨z, ball_subset_closedBall hz, rfl⟩
  · exact ⟨y, hy, hfix y (mem_sphere_zero_iff_norm.mpr h)⟩
theorem exists_bdMatch {A B : Set ℂ} (e : A ≃ₜ B) :
    ∃ h k : ℂ → ℂ, BdMatch A B h k ∧ ∀ x : A, h x.1 = (e x).1 := by
  classical
  let h : ℂ → ℂ := fun z => if hz : z ∈ A then (e ⟨z, hz⟩).1 else 0
  let k : ℂ → ℂ := fun z => if hz : z ∈ B then (e.symm ⟨z, hz⟩).1 else 0
  have hv : ∀ x : A, h x.1 = (e x).1 := fun x => by simp [h]
  have kv : ∀ x : B, k x.1 = (e.symm x).1 := fun x => by simp [k]
  refine ⟨h, k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hv⟩
  · intro z hz
    rw [hv ⟨z, hz⟩]
    exact (e _).2
  · intro z hz
    rw [kv ⟨z, hz⟩]
    exact (e.symm _).2
  · intro z hz
    show k (h z) = z
    rw [hv ⟨z, hz⟩, kv]
    simp
  · intro z hz
    show h (k z) = z
    rw [kv ⟨z, hz⟩, hv]
    simp
  · rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict h = fun x => (e x).1 := funext hv
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  · rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict k = fun x => (e.symm x).1 := funext kv
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous
theorem exists_extension {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedInner F) ∧ BijOn ψ (closedInner F) (closedInner F') ∧
      EqOn ψ h₀ F := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_closedInner hF hF' m
  obtain ⟨ψ, χ, ⟨h1, h2, h3, h4, h5, -⟩, hv⟩ := exists_bdMatch Ψ
  have hsub : F ⊆ closedInner F := subset_union_right
  refine ⟨ψ, h5, ⟨h1, h3.injOn, h4.surjOn h2⟩, fun z hz => ?_⟩
  rw [hv ⟨z, hsub hz⟩]
  exact hΨ ⟨z, hsub hz⟩ hz
private noncomputable def invAt (a z : ℂ) : ℂ := a + z⁻¹
private theorem invAt_eq_iff {a z w : ℂ} : invAt a w = z ↔ w = (z - a)⁻¹ := by
  simp only [invAt]
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp
private theorem invAt_invAt {a z : ℂ} : invAt a (z - a)⁻¹ = z := invAt_eq_iff.mpr rfl
private theorem invAt_injective (a : ℂ) : Function.Injective (invAt a) := by
  intro w w' h
  have := invAt_eq_iff.mp h
  simpa [invAt] using this
private theorem invAt_zero (a : ℂ) : invAt a 0 = a := by simp [invAt]
private theorem continuousOn_invAt (a : ℂ) {A : Set ℂ} (hA : (0 : ℂ) ∉ A) :
    ContinuousOn (invAt a) A :=
  continuousOn_const.add (continuousOn_id.inv₀ fun _ hz h => hA (h ▸ hz))
private theorem oArc_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∉ F) :
    Nonempty (Circle ≃ₜ invAt a ⁻¹' F) := by
  let f : Circle → ℂ := fun w => ((φ w).1 - a)⁻¹
  have hne : ∀ w, (φ w).1 - a ≠ 0 := fun w h => ha (sub_eq_zero.mp h ▸ (φ w).2)
  have hc : Continuous f :=
    ((continuous_subtype_val.comp φ.continuous).sub continuous_const).inv₀ hne
  have hi : Function.Injective f := by
    intro w w' h
    have h1 : (φ w).1 - a = (φ w').1 - a := inv_injective h
    exact φ.injective (Subtype.ext (sub_left_inj.mp h1))
  have hr : range f = invAt a ⁻¹' F := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      change invAt a _ ∈ F
      rw [invAt_invAt]
      exact (φ v).2
    · intro hw
      obtain ⟨v, hv⟩ := φ.surjective ⟨_, hw⟩
      refine ⟨v, ?_⟩
      change ((φ v).1 - a)⁻¹ = w
      rw [hv]
      exact (invAt_eq_iff.mp rfl).symm
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩
private theorem inner_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∈ inner F) :
    inner (invAt a ⁻¹' F) = invAt a ⁻¹' outer F ∪ {0} := by
  have J := isJordanParts φ
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨φ'⟩ := oArc_preimage_invAt φ haF
  have J' := isJordanParts φ'
  have hdisj : ∀ {z}, z ∈ inner F → z ∉ outer F := fun h h' => Set.disjoint_left.mp J.disjoint h h'
  have hsplit : ∀ {z}, z ∉ F → z ∈ inner F ∨ z ∈ outer F := fun {z} hz => by
    have : z ∈ Fᶜ := hz
    rwa [← J.union_eq] at this
  have hopen : ∀ {U : Set ℂ}, IsOpen U → IsOpen ((invAt a ⁻¹' U) \ {0}) := by
    intro U hU
    have h1 := (continuousOn_invAt a (A := {0}ᶜ) (by simp)).isOpen_inter_preimage
      isOpen_compl_singleton hU
    have h2 : {0}ᶜ ∩ invAt a ⁻¹' U = (invAt a ⁻¹' U) \ {0} := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    rwa [h2] at h1
  have hd : ∀ w : ℂ, dist (invAt a w) a = ‖w‖⁻¹ := fun w => by
    rw [dist_eq_norm, invAt, add_sub_cancel_left, norm_inv]
  obtain ⟨R₀, hR₀⟩ := J.isCompact_closure_inner.isBounded.subset_closedBall a
  have hR : 0 < max R₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set R := max R₀ 1 with hRdef
  have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / R → invAt a w ∈ outer F := by
    intro w hw hwR
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have h2 : ‖w‖ * R < 1 := (lt_div_iff₀ hR).mp hwR
    have h3 : R < ‖w‖⁻¹ := by
      by_contra hn
      have := mul_le_mul_of_nonneg_left (not_lt.mp hn) hpos.le
      linarith
    have h4 : invAt a w ∉ inner F ∪ F := fun hin => by
      have h5 := hR₀ hin
      rw [mem_closedBall, hd] at h5
      exact absurd (h5.trans (le_max_left _ _)) (not_le.mpr h3)
    exact (hsplit fun h => h4 (Or.inr h)).resolve_left fun h => h4 (Or.inl h)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp J.isOpen_inner a ha
  have hOopen : IsOpen (invAt a ⁻¹' outer F ∪ {0}) := by
    have heq : invAt a ⁻¹' outer F ∪ {0} = (invAt a ⁻¹' outer F \ {0}) ∪ ball 0 (1 / R) := by
      ext w
      by_cases hw : w = 0
      · subst hw
        simp [hR]
      · have h1 := hfar w hw
        simp only [mem_union, mem_preimage, mem_singleton_iff, hw, or_false, mem_sdiff,
          not_false_eq_true, and_true, mem_ball_zero_iff]
        tauto
    rw [heq]
    exact (hopen J.isOpen_outer).union isOpen_ball
  refine (J'.eq_of_cover (I := invAt a ⁻¹' inner F \ {0}) hOopen (hopen J.isOpen_inner) ?_ ?_
    ⟨0, Or.inr rfl⟩ ?_).1
  · refine Set.disjoint_left.mpr ?_
    rintro w (h1 | h1) ⟨h2, h3⟩
    · exact hdisj h2 h1
    · exact h3 h1
  · ext w
    constructor
    · rintro ((h1 | h1) | ⟨h1, -⟩)
      · exact fun h => J.outer_subset_compl h1 h
      · rw [mem_singleton_iff.mp h1]
        change invAt a 0 ∉ F
        rwa [invAt_zero]
      · exact fun h => J.inner_subset_compl h1 h
    · intro hw
      by_cases h0 : w = 0
      · exact Or.inl (Or.inr h0)
      · rcases hsplit hw with h | h
        · exact Or.inr ⟨h, h0⟩
        · exact Or.inl (Or.inl h)
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 / δ)).subset ?_
    rintro w (h1 | h1)
    · by_cases h0 : w = 0
      · subst h0
        simp [hδ.le]
      · rw [mem_closedBall_zero_iff, le_div_iff₀ hδ]
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
        have h2 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        have h3 : δ ≤ ‖w‖⁻¹ := by
          by_contra hn
          have h4 : invAt a w ∈ ball a δ := by
            rw [mem_ball, hd]
            exact not_le.mp hn
          exact hdisj (hball h4) h1
        have := mul_le_mul_of_nonneg_left h3 hpos.le
        linarith
    · rw [mem_singleton_iff.mp h1]
      simp [hδ.le]
theorem exists_homeomorph_of_bdMatch {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {h₀ k₀ : ℂ → ℂ}
    (m : BdMatch (sphere 0 1) F h₀ k₀) : ∃ G : ℂ ≃ₜ ℂ, EqOn G h₀ (sphere 0 1) := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨a, ha⟩ := J.isConnected_inner.nonempty
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := id m
  obtain ⟨ψ, ψc, ψb, ψe⟩ := exists_extension oArc_sphere hF m
  rw [closedInner_sphere] at ψc ψb
  set Fs := invAt a ⁻¹' F with hFs
  have h0F : (0 : ℂ) ∉ Fs := by
    change invAt a 0 ∉ F
    rwa [invAt_zero]
  have hs : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z⁻¹ ∈ sphere (0 : ℂ) 1 := fun {z} hz => by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_inv, hz, inv_one]
  have hs0 : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ≠ 0 := fun {z} hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  let hs' : ℂ → ℂ := fun z => (h₀ z⁻¹ - a)⁻¹
  let ks' : ℂ → ℂ := fun w => (k₀ (invAt a w))⁻¹
  have hmem : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → invAt a (hs' z) = h₀ z⁻¹ := fun _ => invAt_invAt
  have hc1 : ContinuousOn (fun z : ℂ => h₀ z⁻¹) (sphere 0 1) :=
    m5.comp (continuousOn_id.inv₀ fun z hz => hs0 hz) fun z hz => hs hz
  have ms : BdMatch (sphere 0 1) Fs hs' ks' := by
    refine ⟨fun z hz => ?_, fun w hw => hs (m2 hw), fun z hz => ?_, fun w hw => ?_, ?_, ?_⟩
    · change invAt a (hs' z) ∈ F
      rw [hmem hz]
      exact m1 (hs hz)
    · show ks' (hs' z) = z
      simp only [ks']
      rw [hmem hz, m3 (hs hz), inv_inv]
    · show hs' (ks' w) = w
      simp only [hs', ks']
      rw [inv_inv, m4 hw]
      exact (invAt_eq_iff.mp rfl).symm
    · exact (hc1.sub continuousOn_const).inv₀ fun z hz h =>
        haF (by
          have h' : h₀ z⁻¹ = a := sub_eq_zero.mp h
          rw [← h']
          exact m1 (hs hz))
    · exact (m6.comp (continuousOn_invAt a h0F) fun w hw => hw).inv₀ fun w hw => hs0 (m2 hw)
  have hFs' := oArc_preimage_invAt φ haF
  obtain ⟨ψ', ψ'c, ψ'b, ψ'e⟩ := exists_extension oArc_sphere hFs' ms
  rw [closedInner_sphere] at ψ'c ψ'b
  obtain ⟨φ'⟩ := id hFs'
  have hin : inner Fs = invAt a ⁻¹' outer F ∪ {0} := inner_preimage_invAt φ ha
  have h0in : (0 : ℂ) ∈ closedInner Fs := Or.inl (hin ▸ Or.inr rfl)
  obtain ⟨c, hc, hc0⟩ := ψ'b.2.2 h0in
  have hclt : ‖c‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hc) fun h => h0F ?_
    have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
    rw [← hc0, ψ'e hcs]
    exact ms.1 hcs
  obtain ⟨θ, θc, θb, θ0, θe⟩ := exists_disc_push hclt
  let χ : ℂ → ℂ := ψ' ∘ θ
  have χc : ContinuousOn χ (closedBall 0 1) := ψ'c.comp θc.continuousOn θb.1
  have χb : BijOn χ (closedBall 0 1) (closedInner Fs) := ψ'b.comp θb
  have χ0 : χ 0 = 0 := by
    change ψ' (θ 0) = 0
    rw [θ0, hc0]
  have χe : EqOn χ hs' (sphere 0 1) := fun z hz => by
    change ψ' (θ z) = hs' z
    rw [θe z hz, ψ'e hz]
  have hinv : ∀ {z : ℂ}, 1 ≤ ‖z‖ → z⁻¹ ∈ closedBall (0 : ℂ) 1 ∧ z⁻¹ ≠ 0 := fun {z} hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
    refine ⟨?_, inv_ne_zero hz0⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hχne : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → v ≠ 0 → χ v ≠ 0 := fun hv hv0 h =>
    hv0 (χb.2.1 hv h00 (h.trans χ0.symm))
  have hχF : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → χ v ∈ Fs → v ∈ sphere (0 : ℂ) 1 := by
    intro v hv hvF
    have hk : ks' (χ v) ∈ sphere (0 : ℂ) 1 := ms.2.1 hvF
    have h1 : χ (ks' (χ v)) = χ v := by
      rw [χe hk]
      exact ms.2.2.2.1 hvF
    have h2 := χb.2.1 (sphere_subset_closedBall hk) hv h1
    rwa [h2] at hk
  have hout : ∀ {z : ℂ}, 1 < ‖z‖ → invAt a (χ z⁻¹) ∈ outer F := by
    intro z hz
    obtain ⟨hv, hv0⟩ := hinv hz.le
    have hvs : z⁻¹ ∉ sphere (0 : ℂ) 1 := fun h => by
      rw [mem_sphere_zero_iff_norm, norm_inv] at h
      have := inv_lt_one_of_one_lt₀ hz
      linarith
    rcases χb.1 hv with h | h
    · rw [hin] at h
      exact h.resolve_right (hχne hv hv0)
    · exact absurd (hχF hv h) hvs
  let G : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then ψ z else invAt a (χ z⁻¹)
  have Gin : ∀ {z : ℂ}, ‖z‖ ≤ 1 → G z = ψ z := fun {z} hz => by simp only [G, hz, ite_true]
  have Gout : ∀ {z : ℂ}, 1 < ‖z‖ → G z = invAt a (χ z⁻¹) := fun {z} hz => by
    simp only [G, not_le.mpr hz, ite_false]
  have hGe : EqOn G h₀ (sphere 0 1) := fun z hz => by
    rw [Gin (mem_sphere_zero_iff_norm.mp hz).le]
    exact ψe hz
  have hagree : ∀ {z : ℂ}, 1 ≤ ‖z‖ → G z = invAt a (χ z⁻¹) := by
    intro z hz
    rcases lt_or_eq_of_le hz with h | h
    · exact Gout h
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h.symm
      rw [hGe hzs, χe (hs hzs), hmem (hs hzs), inv_inv]
  have Gc : Continuous G := by
    have hc1 : ContinuousOn G (closedBall 0 1) :=
      ψc.congr fun z hz => Gin (mem_closedBall_zero_iff.mp hz)
    have hc2 : ContinuousOn G {z : ℂ | 1 ≤ ‖z‖} := by
      refine ContinuousOn.congr ?_ fun z hz => hagree hz
      have hi : ContinuousOn (fun z : ℂ => z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        continuousOn_id.inv₀ fun z hz => norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
      have hχi : ContinuousOn (fun z : ℂ => χ z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        χc.comp hi fun z hz => (hinv hz).1
      exact (continuousOn_invAt a (A := {0}ᶜ) (by simp)).comp hχi fun z hz =>
        hχne (hinv hz).1 (hinv hz).2
    have hcl : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hun := hc1.union_of_isClosed hc2 isClosed_closedBall hcl
    have hu : closedBall (0 : ℂ) 1 ∪ {z : ℂ | 1 ≤ ‖z‖} = univ := by
      ext z
      simp only [mem_union, mem_closedBall_zero_iff, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total _ _
    rwa [hu, continuousOn_univ] at hun
  have hdisj : ∀ {z}, z ∈ closedInner F → z ∉ outer F := by
    rintro z (h | h) h'
    · exact Set.disjoint_left.mp J.disjoint h h'
    · exact J.outer_subset_compl h' h
  have Gi : Function.Injective G := by
    intro z z' he
    rcases le_or_gt ‖z‖ 1 with h1 | h1 <;> rcases le_or_gt ‖z'‖ 1 with h2 | h2
    · rw [Gin h1, Gin h2] at he
      exact ψb.2.1 (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) he
    · rw [Gin h1, Gout h2] at he
      exact absurd (hout h2) (he ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h1)))
    · rw [Gout h1, Gin h2] at he
      exact absurd (hout h1) (he.symm ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h2)))
    · rw [Gout h1, Gout h2] at he
      have h3 := χb.2.1 (hinv h1.le).1 (hinv h2.le).1 (invAt_injective a he)
      exact inv_injective h3
  have Gs : Function.Surjective G := by
    intro y
    by_cases hy : y ∈ closedInner F
    · obtain ⟨z, hz, rfl⟩ := ψb.2.2 hy
      exact ⟨z, Gin (mem_closedBall_zero_iff.mp hz)⟩
    have hyF : y ∉ F := fun h => hy (Or.inr h)
    have hyo : y ∈ outer F := by
      have : y ∈ Fᶜ := hyF
      rw [← J.union_eq] at this
      exact this.resolve_left fun h => hy (Or.inl h)
    let w := (y - a)⁻¹
    have hwy : invAt a w = y := invAt_invAt
    have hw : w ∈ closedInner Fs := Or.inl (by
      rw [hin]
      exact Or.inl (show invAt a w ∈ outer F by rwa [hwy]))
    obtain ⟨v, hv, hvw⟩ := χb.2.2 hw
    have hw0 : w ≠ 0 := fun h => by
      rw [h, invAt_zero] at hwy
      exact hdisj (Or.inl ha) (hwy ▸ hyo)
    have hv0 : v ≠ 0 := fun h => hw0 (by rw [← hvw, h, χ0])
    have hvs : v ∉ sphere (0 : ℂ) 1 := fun h => by
      have h1 : χ v ∈ Fs := by
        rw [χe h]
        exact ms.1 h
      rw [hvw] at h1
      exact hyF (hwy ▸ h1)
    have hvn : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv)
      fun h => hvs (mem_sphere_zero_iff_norm.mpr h)
    have hz : 1 < ‖v⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hv0)).mpr hvn
    refine ⟨v⁻¹, ?_⟩
    rw [Gout hz, inv_inv, hvw, hwy]
  have Go : IsOpenMap G := fun U hU =>
    isOpen_image_of_injOn hU Gc.continuousOn Gi.injOn
  exact ⟨(Equiv.ofBijective G ⟨Gi, Gs⟩).toHomeomorphOfContinuousOpen Gc Go, hGe⟩
end PaperLib.GraphMinor.Surface
namespace PaperLib.GraphMinor.Surface
open Set Topology Metric Filter Complex
noncomputable def jou (w : ℂ) : ℂ := (w + w⁻¹) / 2
theorem exists_sqrt_of_ends {d : unitInterval → ℂ} (hd : Continuous d) (h0 : d 0 = 0) (h1 : d 1 = 0)
    (hne : ∀ t, t ≠ 0 → t ≠ 1 → d t ≠ 0) : ∃ r : unitInterval → ℂ, Continuous r ∧ ∀ t, r t ^ 2 = d t := by
  classical
  have hmem : ∀ x : ℝ, (x / (1 + |x|) + 1) / 2 ∈ Ioo (0 : ℝ) 1 := fun x => by
    have hp : 0 < 1 + |x| := by positivity
    have h1 : -(1 + |x|) < x := by linarith [neg_abs_le x]
    have h2 : x < 1 + |x| := by linarith [le_abs_self x]
    have h3 : -1 < x / (1 + |x|) := by rw [lt_div_iff₀ hp]; linarith
    have h4 : x / (1 + |x|) < 1 := by rw [div_lt_iff₀ hp]; linarith
    constructor <;> linarith
  let τ : ℝ → unitInterval := fun x => ⟨(x / (1 + |x|) + 1) / 2, (hmem x).1.le, (hmem x).2.le⟩
  have hτc : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div_const (Continuous.add (Continuous.div continuous_id (by fun_prop) fun x =>
        ?_) continuous_const) _
    positivity
  let ν : unitInterval → ℝ := fun t => (2 * t.1 - 1) / (1 - |2 * t.1 - 1|)
  have hτν : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → τ (ν t) = t ∧ ContinuousAt ν t := by
    intro t h0' h1'
    have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => h0' (Subtype.ext h.symm)
    have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => h1' (Subtype.ext h)
    have hab : |2 * t.1 - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hp : 0 < 1 - |2 * t.1 - 1| := by linarith
    constructor
    · apply Subtype.ext
      change (ν t / (1 + |ν t|) + 1) / 2 = t.1
      have h2 : |ν t| = |2 * t.1 - 1| / (1 - |2 * t.1 - 1|) := by
        simp only [ν]
        rw [abs_div, abs_of_pos hp]
      rw [h2]
      have h3 : 1 + |2 * t.1 - 1| / (1 - |2 * t.1 - 1|) = 1 / (1 - |2 * t.1 - 1|) := by
        field_simp
        ring
      rw [h3]
      simp only [ν]
      field_simp
      ring
    · refine ContinuousAt.div (by fun_prop) (by fun_prop) hp.ne'
  obtain ⟨g, hg, hfg⟩ := hasLogOn_univ_of_ne_zero (E := ℝ) (f := fun x => d (τ x)) (hd.comp hτc)
      (fun x => by
    apply hne
    · intro h
      have := congrArg Subtype.val h
      exact (hmem x).1.ne' this
    · intro h
      have := congrArg Subtype.val h
      exact (hmem x).2.ne this)
  have hgc : Continuous g := continuousOn_univ.mp hg
  let r : unitInterval → ℂ := fun t => if t = 0 ∨ t = 1 then 0 else exp (g (ν t) / 2)
  have hr2 : ∀ t, r t ^ 2 = d t := by
    intro t
    by_cases h : t = 0 ∨ t = 1
    · rcases h with rfl | rfl
      · simp [r, h0]
      · simp [r, h1]
    · push Not at h
      simp only [r, if_neg (not_or.mpr h)]
      rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero)]
      have h5 : d (τ (ν t)) = exp (g (ν t)) := hfg (ν t) (mem_univ _)
      rw [← h5, (hτν t h.1 h.2).1]
  refine ⟨r, ?_, hr2⟩
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : t = 0 ∨ t = 1
  · have hz : r t = 0 := by simp [r, h]
    have hdz : d t = 0 := by
      rcases h with rfl | rfl
      · exact h0
      · exact h1
    rw [ContinuousAt, hz]
    have h3 : Tendsto (fun s => Real.sqrt ‖d s‖) (𝓝 t) (𝓝 0) := by
      have := (hd.norm.sqrt).tendsto t
      simpa [hdz] using this
    refine squeeze_zero_norm (fun s => ?_) h3
    apply le_of_eq
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _), ← norm_pow,
        hr2]
  · push Not at h
    have hopen : IsOpen {s : unitInterval | s ≠ 0 ∧ s ≠ 1} := isOpen_ne.inter isOpen_ne
    have hev : r =ᶠ[𝓝 t] fun s => exp (g (ν s) / 2) := by
      filter_upwards [hopen.mem_nhds h] with s hs
      simp only [r, if_neg (not_or.mpr hs)]
    refine ContinuousAt.congr ?_ hev.symm
    have := (hτν t h.1 h.2).2
    exact (Complex.continuous_exp.continuousAt).comp (((hgc.continuousAt (x := ν t)).comp
        this).div_const _)
theorem exists_plane_circle {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) :
    ∃ g : ℂ ≃ₜ ℂ, g '' F = sphere 0 1 := by
  obtain ⟨φ⟩ := id hF
  obtain ⟨φ₀⟩ := oArc_sphere
  let t : sphere (0 : ℂ) 1 ≃ₜ F := φ₀.symm.trans φ
  obtain ⟨h₀, k₀, m, hv⟩ := exists_bdMatch t
  obtain ⟨G, hG⟩ := exists_homeomorph_of_bdMatch hF m
  refine ⟨G.symm, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : G (t.symm ⟨x, hx⟩).1 = x := by
      rw [hG (t.symm ⟨x, hx⟩).2, hv]
      simp
    have h2 : G.symm x = (t.symm ⟨x, hx⟩).1 := by
      apply G.injective
      rw [G.apply_symm_apply, h1]
    rw [h2]
    exact (t.symm ⟨x, hx⟩).2
  · intro hz
    refine ⟨G z, ?_, G.symm_apply_apply z⟩
    rw [hG hz, hv ⟨z, hz⟩]
    exact (t ⟨z, hz⟩).2
theorem exists_side_path {p q z₀ : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (hz : ‖z₀‖ ≠ 1) :
    ∃ ξ : unitInterval → ℂ, Continuous ξ ∧ ξ 0 = p ∧ ξ 1 = q ∧ (∀ t, t ≠ 0 → t ≠ 1 → ‖ξ t‖ ≠ 1) ∧ ∀ t, ξ t ≠
        z₀ := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  rcases lt_or_gt_of_ne hz with hz | hz
  · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, q = p * exp (θ * I) := by
      refine ⟨arg (q / p), ?_⟩
      have h1 : ‖q / p‖ = 1 := by rw [norm_div, hp, hq]; norm_num
      have h2 := Complex.norm_mul_exp_arg_mul_I (q / p)
      rw [h1] at h2
      simp only [ofReal_one, one_mul] at h2
      rw [h2]
      field_simp
    refine ⟨fun t => ((1 + t.1 * (1 - t.1) : ℝ) : ℂ) * (p * exp ((t.1 * θ : ℝ) * I)), by
      have : Continuous fun t : unitInterval => t.1 := continuous_subtype_val
      fun_prop, by simp, by simp [hθ], ?_, ?_⟩
    · intro t h0 h1
      have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
      have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
      have hpos : 0 < t.1 * (1 - t.1) := mul_pos ht0 (by linarith)
      rw [norm_mul, norm_mul, hp, norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      simp only [mul_one]
      linarith
    · intro t he
      have hpos : 0 ≤ t.1 * (1 - t.1) := mul_nonneg t.2.1 (by linarith [t.2.2])
      have : ‖z₀‖ = 1 + t.1 * (1 - t.1) := by
        rw [← he, norm_mul, norm_mul, hp, norm_exp_ofReal_mul_I, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        simp
      linarith
  · have key : ∀ t : unitInterval, ‖(1 - t.1 : ℂ) * p + t.1 * q‖ ≤ 1 := fun t => by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(1 - (t.1 : ℂ))‖ = 1 - t.1 := by
        rw [← ofReal_one, ← ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [t.2.2])]
      rw [norm_mul, norm_mul, h1, hp, hq, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      linarith
    refine ⟨fun t => (1 - t.1 : ℂ) * p + t.1 * q, by
      have : Continuous fun t : unitInterval => (t.1 : ℂ) := continuous_ofReal.comp continuous_subtype_val
      fun_prop, by simp, by simp, ?_, ?_⟩
    · intro t h0 h1 he
      have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
      have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
      have hs : ‖(1 - t.1) • p + t.1 • q‖ < 1 := by
        have h4 := (strictConvex_closedBall ℝ (0 : ℂ) 1) (x := p) (y := q) (by simpa using hp.le)
            (by simpa using hq.le) hpq (a := 1 - t.1) (b := t.1) (by linarith) ht0 (by ring)
        rw [interior_closedBall _ one_ne_zero] at h4
        simpa using h4
      have h3 : (1 - t.1) • p + t.1 • q = (1 - (t.1 : ℂ)) * p + t.1 * q := by
        simp [Complex.real_smul]
      rw [h3] at hs
      exact hs.ne he
    · intro t he
      have := key t
      rw [show (1 - (t.1 : ℂ)) * p + t.1 * q = z₀ from he] at this
      linarith
theorem jou_eq {w n r : ℂ} (h1 : w = n + r) (h2 : (n + r) * (n - r) = 1) : jou w = n := by
  subst h1
  have h3 : (n + r)⁻¹ = n - r := (eq_inv_of_mul_eq_one_right h2).symm
  rw [jou, h3]
  ring
theorem exists_closing_arc {a : unitInterval → ℂ} (ha : IsArcMap a) :
    ∃ b : unitInterval → ℂ, IsArcMap b ∧ b 0 = a 0 ∧ b 1 = a 1 ∧
      ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  have hne : a 0 ≠ a 1 := fun h => zero_ne_one (ha.2 h)
  set c : ℂ := (a 0 + a 1) / 2 with hc
  set e : ℂ := (a 1 - a 0) / 2 with he
  have he0 : e ≠ 0 := by
    rw [he]
    exact div_ne_zero (sub_ne_zero.mpr hne.symm) two_ne_zero
  let n : unitInterval → ℂ := fun t => (a t - c) / e
  have hnc : Continuous n := (ha.1.sub continuous_const).div_const _
  have hninj : Function.Injective n := fun s t h => by
    have h1 : a s - c = a t - c := by
      have := he0.isUnit.div_left_inj |>.mp h
      exact this
    exact ha.2 (sub_left_inj.mp h1)
  have hn0 : n 0 = -1 := by
    simp only [n, hc, he]
    field_simp [sub_ne_zero.mpr hne.symm]
    ring
  have hn1 : n 1 = 1 := by
    simp only [n, hc, he]
    field_simp [sub_ne_zero.mpr hne.symm]
    ring
  have h01 : ∀ t, t ≠ 0 → t ≠ 1 → n t ^ 2 - 1 ≠ 0 := by
    intro t h0 h1 h
    have h2 : (n t - 1) * (n t + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h1 (hninj (by rw [hn1]; linear_combination h3))
    · exact h0 (hninj (by rw [hn0]; linear_combination h3))
  obtain ⟨r, hrc, hr⟩ := exists_sqrt_of_ends (d := fun t => n t ^ 2 - 1) (by fun_prop)
    (by simp [hn0]) (by simp [hn1]) h01
  have hprod : ∀ t, (n t + r t) * (n t - r t) = 1 := fun t => by
    linear_combination -(hr t)
  have hr0 : r 0 = 0 := by
    have := hr 0
    simp only [hn0] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [this]; norm_num)
  have hr1 : r 1 = 0 := by
    have := hr 1
    simp only [hn1] at this
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [this]; norm_num)
  let w₁ : unitInterval → ℂ := fun t => n t + r t
  let w₂ : unitInterval → ℂ := fun t => n t - r t
  have hj₁ : ∀ t, jou (w₁ t) = n t := fun t => jou_eq rfl (hprod t)
  have hj₂ : ∀ t, jou (w₂ t) = n t := fun t => by
    have := jou_eq (n := n t) (r := -r t) (w := w₂ t) (by simp [w₂, sub_eq_add_neg]) (by
      linear_combination hprod t)
    exact this
  have hw₁ : IsArcMap w₁ := ⟨hnc.add hrc, fun s t h => hninj (by rw [← hj₁, ← hj₁, h])⟩
  have hw₂ : IsArcMap w₂ := ⟨hnc.sub hrc, fun s t h => hninj (by rw [← hj₂, ← hj₂, h])⟩
  have hmeet : ∀ s t, w₁ s = w₂ t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t h
    have hst : s = t := hninj (by rw [← hj₁, ← hj₂, h])
    subst hst
    have h3 : r s = 0 := by
      have : (2 : ℂ) * r s = 0 := by
        have h4 : n s + r s = n s - r s := h
        linear_combination h4
      simpa using this
    by_cases h0 : s = 0
    · exact .inl ⟨h0, h0⟩
    · by_cases h1 : s = 1
      · exact .inr ⟨h1, h1⟩
      · exact absurd (by rw [← hr s, h3]; simp) (h01 s h0 h1)
  have hO := oArc_of_two_arcs hw₁ hw₂ (by simp [w₁, w₂, hr0]) (by simp [w₁, w₂, hr1]) hmeet
  obtain ⟨g, hg⟩ := exists_plane_circle hO
  have hmemC : ∀ w : ℂ, w ≠ 0 → ∀ t, jou w = n t → w ∈ range w₁ ∪ range w₂ := by
    intro w hw t h
    have h1 : (w - w₁ t) * (w - w₂ t) = 0 := by
      have h2 : w + w⁻¹ = 2 * n t := by
        rw [jou] at h
        linear_combination 2 * h
      have h3 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
      have h4 := hprod t
      simp only [w₁, w₂]
      linear_combination w * h2 - h3 + h4
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact .inl ⟨t, (sub_eq_zero.mp h2).symm⟩
    · exact .inr ⟨t, (sub_eq_zero.mp h2).symm⟩
  have hsph : ∀ w, w ∈ range w₁ ∪ range w₂ → ‖g w‖ = 1 := fun w hw => by
    have : g w ∈ sphere (0 : ℂ) 1 := hg ▸ mem_image_of_mem g hw
    simpa using this
  have hsph' : ∀ w, ‖g w‖ = 1 → w ∈ range w₁ ∪ range w₂ := fun w hw => by
    have : g w ∈ g '' (range w₁ ∪ range w₂) := by
      rw [hg]
      simpa using hw
    obtain ⟨y, hy, he'⟩ := this
    rwa [← g.injective he']
  have h1C : w₁ 0 = -1 ∧ w₁ 1 = 1 := by simp [w₁, hn0, hn1, hr0, hr1]
  have hzero : (0 : ℂ) ∉ range w₁ ∪ range w₂ := by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · have := hprod t
      simp only [w₁] at ht
      rw [ht] at this
      simp at this
    · have := hprod t
      simp only [w₂] at ht
      rw [ht] at this
      simp at this
  have hp : ‖g 1‖ = 1 := hsph _ (.inl ⟨1, h1C.2⟩)
  have hq : ‖g (-1)‖ = 1 := hsph _ (.inl ⟨0, h1C.1⟩)
  have hpq : g 1 ≠ g (-1) := fun h => by
    have := g.injective h
    norm_num at this
  have hz : ‖g 0‖ ≠ 1 := fun h => hzero (hsph' _ h)
  obtain ⟨ξ, hξc, hξ0, hξ1, hξn, hξz⟩ := exists_side_path hp hq hpq hz
  let y : unitInterval → ℂ := fun t => g.symm (ξ t)
  have hyc : Continuous y := g.symm.continuous.comp hξc
  have hy0 : ∀ t, y t ≠ 0 := fun t h => hξz t (by
    rw [← g.apply_symm_apply (ξ t)]
    exact congrArg g h)
  let β : unitInterval → ℂ := fun t => c + e * jou (y t)
  have hβc : Continuous β := by
    have h1 : Continuous fun t => (y t)⁻¹ := hyc.inv₀ hy0
    simp only [β, jou]
    fun_prop
  have hy00 : y 0 = 1 := by simp [y, hξ0]
  have hy1 : y 1 = -1 := by simp [y, hξ1]
  have hβ0 : β 0 = a 1 := by
    simp only [β, hy00, jou, hc, he]
    norm_num
    field_simp
    ring
  have hβ1 : β 1 = a 0 := by
    simp only [β, hy1, jou, hc, he]
    norm_num
    field_simp
    ring
  have hβa : ∀ t s, β t = a s → t = 0 ∨ t = 1 := by
    intro t s h
    by_contra hc'
    push Not at hc'
    have h1 : jou (y t) = n s := by
      simp only [n, ← h, β]
      field_simp
      ring
    have h2 := hsph _ (hmemC _ (hy0 t) s h1)
    simp only [y, g.apply_symm_apply] at h2
    exact hξn t hc'.1 hc'.2 h2
  obtain ⟨e', he'c, he'i, he'0, he'1, he'r⟩ := exists_arc_of_path hβc
      (by rw [hβ0, hβ1]; exact hne.symm)
  let σ : unitInterval → unitInterval := unitInterval.symm
  refine ⟨e' ∘ σ, ⟨he'c.comp unitInterval.continuous_symm,
      he'i.comp unitInterval.symm_bijective.injective⟩, ?_, ?_, ?_⟩
  · simp [σ, he'1, hβ1]
  · simp [σ, he'0, hβ0]
  · intro s t h
    obtain ⟨u, hu⟩ := he'r (mem_range_self (σ t))
    have h3 : β u = a s := by rw [hu]; exact h.symm
    rcases hβa u s h3 with rfl | rfl
    · have h4 : a s = a 1 := by rw [← h3, hβ0]
      have hs : s = 1 := ha.2 h4
      have h5 : e' (σ t) = e' 0 := by rw [← hu, he'0]
      have h6 := he'i h5
      right
      refine ⟨hs, ?_⟩
      have : σ (σ t) = σ 0 := congrArg σ h6
      simpa [σ] using this
    · have h4 : a s = a 0 := by rw [← h3, hβ1]
      have hs : s = 0 := ha.2 h4
      have h5 : e' (σ t) = e' 1 := by rw [← hu, he'1]
      have h6 := he'i h5
      left
      refine ⟨hs, ?_⟩
      have : σ (σ t) = σ 1 := congrArg σ h6
      simpa [σ] using this
theorem exists_straight {a : unitInterval → ℂ} (ha : IsArcMap a) :
    ∃ (g : ℂ ≃ₜ ℂ) (θ : unitInterval → ℝ), Continuous θ ∧ StrictMono θ ∧ (∀ t, θ t ∈ Ioo (-Real.pi) Real.pi) ∧
      ∀ t, g (a t) = exp (θ t * I) := by
  obtain ⟨b, hb, h0, h1, hm⟩ := exists_closing_arc ha
  have hO := oArc_of_two_arcs ha hb h0.symm h1.symm hm
  obtain ⟨g₀, hg₀⟩ := exists_plane_circle hO
  have hnorm : ∀ x ∈ range a ∪ range b, ‖g₀ x‖ = 1 := fun x hx => by
    have : g₀ x ∈ sphere (0 : ℂ) 1 := hg₀ ▸ mem_image_of_mem g₀ hx
    simpa using this
  set m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hmd
  have hm0 : m ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    norm_num [hmd] at this
  have hm1 : m ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num [hmd] at this
  set z := g₀ (b m) with hz
  have hzn : ‖z‖ = 1 := hnorm _ (.inr ⟨m, rfl⟩)
  have hz0 : z ≠ 0 := fun h => by simp [h] at hzn
  have hzu : (-z⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz0)
  let ρ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (-z⁻¹) hzu
  let g₁ : ℂ ≃ₜ ℂ := g₀.trans ρ
  have hg₁ : ∀ t, ‖g₁ (a t)‖ = 1 := fun t => by
    change ‖-z⁻¹ * g₀ (a t)‖ = 1
    rw [norm_mul, norm_neg, norm_inv, hzn, hnorm _ (.inl ⟨t, rfl⟩)]
    simp
  have hne : ∀ t, g₁ (a t) ≠ -1 := fun t h => by
    have h2 : g₀ (a t) = z := by
      have h3 : -z⁻¹ * g₀ (a t) = -1 := h
      have h4 : z⁻¹ * g₀ (a t) = 1 := by linear_combination -h3
      rw [inv_mul_eq_iff_eq_mul₀ hz0, mul_one] at h4
      exact h4
    have h3 : a t = b m := g₀.injective h2
    rcases hm t m h3 with h4 | h4
    · exact hm0 h4.2
    · exact hm1 h4.2
  have hslit : ∀ t, g₁ (a t) ∈ slitPlane := fun t => by
    rw [mem_slitPlane_iff]
    by_contra h
    push Not at h
    have h3 : (g₁ (a t)).re ^ 2 = 1 := by
      have h4 := hg₁ t
      have h5 : normSq (g₁ (a t)) = 1 := by rw [normSq_eq_norm_sq, h4]; norm_num
      rw [normSq_apply, h.2] at h5
      nlinarith
    apply hne t
    apply Complex.ext
    · have : (g₁ (a t)).re = -1 := by nlinarith [h.1]
      simpa using this
    · simpa using h.2
  let θ₀ : unitInterval → ℝ := fun t => arg (g₁ (a t))
  have hc : Continuous θ₀ := continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (g := arg) (f := fun t => g₁ (a t)) (continuousAt_arg (hslit t))
      (g₁.continuous.comp ha.1).continuousAt
  have hexp : ∀ t, g₁ (a t) = exp (θ₀ t * I) := fun t => by
    have := Complex.norm_mul_exp_arg_mul_I (g₁ (a t))
    rw [hg₁] at this
    simpa using this.symm
  have hinj : Function.Injective θ₀ := fun s t h => ha.2 (g₁.injective (by rw [hexp, hexp, h]))
  have hrange : ∀ t, θ₀ t ∈ Ioo (-Real.pi) Real.pi := fun t =>
    ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) (fun h => hne t (by
      have := hexp t
      rw [h] at this
      rw [this]
      simp [exp_pi_mul_I]))⟩
  rcases hc.strictMono_of_inj hinj with hmono | hanti
  · exact ⟨g₁, θ₀, hc, hmono, hrange, hexp⟩
  · let κ : ℂ ≃ₜ ℂ := conjCLE.toHomeomorph
    refine ⟨g₁.trans κ, fun t => -θ₀ t, hc.neg, fun s t h => neg_lt_neg (hanti h), fun t =>
        ⟨by linarith [(hrange t).2], by linarith [(hrange t).1]⟩, fun t => ?_⟩
    change (starRingEnd ℂ) (g₁ (a t)) = _
    rw [hexp, ← exp_conj]
    simp
end PaperLib.GraphMinor.Surface
namespace Crosscut
open Set Topology Metric PaperLib.GraphMinor.Surface
open scoped unitInterval
private theorem paste_bijOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {left right : Set X} {left' right' : Set Y} {first second : X → Y}
    (hleft : IsClosed left) (hright : IsClosed right)
    (hfirst : ContinuousOn first left) (hsecond : ContinuousOn second right)
    (hf : BijOn first left left') (hg : BijOn second right right')
    (hagree : EqOn first second (left ∩ right))
    (hoverlap : left' ∩ right' ⊆ first '' (left ∩ right)) :
    ∃ combined : X → Y, ContinuousOn combined (left ∪ right) ∧
      BijOn combined (left ∪ right) (left' ∪ right') ∧
      EqOn combined first left ∧ EqOn combined second right := by
  classical
  let combined := left.piecewise first second
  have hl : EqOn combined first left := piecewise_eqOn _ _ _
  have hr : EqOn combined second right := by
    intro point hp
    by_cases h : point ∈ left
    · exact (hl h).trans (hagree ⟨h, hp⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨combined, (hfirst.congr hl).union_of_isClosed (hsecond.congr hr) hleft hright,
    ⟨?_, ?_, ?_⟩, hl, hr⟩
  · intro point hp
    rcases hp with hp | hp
    · exact Or.inl (hl hp ▸ hf.mapsTo hp)
    · exact Or.inr (hr hp ▸ hg.mapsTo hp)
  · have mixed : ∀ {point other}, point ∈ left → other ∈ right →
        combined point = combined other → point = other := by
      intro point other hp ho heq
      rw [hl hp, hr ho] at heq
      obtain ⟨common, hcommon, hvalue⟩ := hoverlap ⟨hf.mapsTo hp, heq ▸ hg.mapsTo ho⟩
      have hpo := hf.injOn hp hcommon.1 hvalue.symm
      have hco := hg.injOn hcommon.2 ho ((hagree hcommon).symm.trans (hvalue.trans heq))
      exact hpo.trans hco
    intro point hp other ho heq
    rcases hp with hp | hp <;> rcases ho with ho | ho
    · exact hf.injOn hp ho ((hl hp).symm.trans (heq.trans (hl ho)))
    · exact mixed hp ho heq
    · exact (mixed ho hp heq.symm).symm
    · exact hg.injOn hp ho ((hr hp).symm.trans (heq.trans (hr ho)))
  · intro value hv
    rcases hv with hv | hv
    · obtain ⟨point, hp, hval⟩ := hf.surjOn hv
      exact ⟨point, Or.inl hp, (hl hp).trans hval⟩
    · obtain ⟨point, hp, hval⟩ := hg.surjOn hv
      exact ⟨point, Or.inr hp, (hr hp).trans hval⟩
theorem replace_crosscut {boundary : Set ℂ} (circle : Circle ≃ₜ boundary)
    {old new : I → ℂ} (hold : IsArcMap old) (hnew : IsArcMap new)
    (hzero : new 0 = old 0) (hone : new 1 = old 1)
    (hbound0 : old 0 ∈ boundary) (hbound1 : old 1 ∈ boundary)
    (holdinside : ∀ t, t ≠ 0 → t ≠ 1 → old t ∈ inner boundary)
    (hnewinside : ∀ t, t ≠ 0 → t ≠ 1 → new t ∈ inner boundary) :
    ∃ move : closedInner boundary ≃ₜ closedInner boundary,
      (∀ point : closedInner boundary, (point : ℂ) ∈ boundary → move point = point) ∧
      (∀ (t : I) (point : closedInner boundary), (point : ℂ) = old t →
        (move point : ℂ) = new t) := by
  classical
  have hends : old 0 ≠ old 1 := fun h => zero_ne_one (hold.2 h)
  obtain ⟨left, right, cut⟩ := exists_isCut circle hold hends hbound0 hbound1 holdinside
  have cut' : IsCut boundary left right new := {
    arc_a := cut.arc_a
    arc_b := cut.arc_b
    arc_e := hnew
    a_zero := cut.a_zero.trans hzero.symm
    a_one := cut.a_one.trans hone.symm
    b_zero := cut.b_zero.trans hzero.symm
    b_one := cut.b_one.trans hone.symm
    ne := by rwa [hzero, hone]
    union := cut.union
    meet := cut.meet
    inside := hnewinside }
  obtain ⟨oldInv, holdInv, _⟩ := hold.exists_inv
  obtain ⟨newInv, hnewInv, _⟩ := hnew.exists_inv
  let forward (point : ℂ) := if point ∈ range old then new (oldInv point) else point
  let backward (point : ℂ) := if point ∈ range new then old (newInv point) else point
  have hf (t : I) : forward (old t) = new t := by
    simp only [forward, if_pos (mem_range_self t), holdInv]
  have hg (t : I) : backward (new t) = old t := by
    simp only [backward, if_pos (mem_range_self t), hnewInv]
  have hfix : EqOn forward id boundary := by
    intro point hp
    by_cases h : point ∈ range old
    · rcases cut.mem_range_of_mem hp h with rfl | rfl
      · exact (hf 0).trans hzero
      · exact (hf 1).trans hone
    · simp only [forward, if_neg h, id_eq]
  have hfix' : EqOn backward id boundary := by
    intro point hp
    by_cases h : point ∈ range new
    · rcases cut'.mem_range_of_mem hp h with rfl | rfl
      · exact (hg 0).trans hzero.symm
      · exact (hg 1).trans hone.symm
    · simp only [backward, if_neg h, id_eq]
  have extend {edge : I → ℂ} (he : IsArcMap edge) (hem : ∀ t, edge t ∈ boundary)
      (ho : Nonempty (Circle ≃ₜ side edge old)) (hn : Nonempty (Circle ≃ₜ side edge new)) :=
    exists_extension ho hn (bdMatch_of_arcs he hold he hnew (fun t => hfix (hem t)) hf
      (fun t => hfix' (hem t)) hg)
  obtain ⟨first, hfc, hfb, hfa⟩ := extend cut.arc_a cut.a_mem cut.oArc_side cut'.oArc_side
  obtain ⟨second, hsc, hsb, hsa⟩ := extend cut.arc_b cut.b_mem cut.symm.oArc_side cut'.symm.oArc_side
  obtain ⟨cover, _, _, inter, _, _⟩ := cut.closedInner_facts (isJordanParts circle)
  obtain ⟨cover', _, _, inter', _, _⟩ := cut'.closedInner_facts (isJordanParts circle)
  have hclosed {curve : Set ℂ} (h : Nonempty (Circle ≃ₜ curve)) : IsClosed (closedInner curve) := by
    obtain ⟨param⟩ := h
    exact (isJordanParts param).isCompact_closure_inner.isClosed
  have hboundOld : ∀ t, old t ∈ closedInner (side left old) ∩ closedInner (side right old) :=
    fun t => ⟨Or.inr (Or.inr (mem_range_self t)), Or.inr (Or.inr (mem_range_self t))⟩
  have hfirstOld (t : I) : first (old t) = new t :=
    (hfa (Or.inr (mem_range_self t))).trans (hf t)
  have hsecondOld (t : I) : second (old t) = new t :=
    (hsa (Or.inr (mem_range_self t))).trans (hf t)
  obtain ⟨combined, hcc, hcb, hcl, hcr⟩ := paste_bijOn (hclosed cut.oArc_side)
    (hclosed cut.symm.oArc_side) hfc hsc hfb hsb (by
      intro point hp
      obtain ⟨t, rfl⟩ := inter hp
      exact (hfirstOld t).trans (hsecondOld t).symm) (by
      intro point hp
      obtain ⟨t, rfl⟩ := inter' hp
      exact ⟨old t, hboundOld t, hfirstOld t⟩)
  rw [cover] at hcc
  rw [cover, cover'] at hcb
  let f : closedInner boundary → closedInner boundary :=
    fun p => ⟨combined p, hcb.mapsTo p.property⟩
  have hcont : Continuous f := hcc.domRestrict.subtype_mk _
  have hbij : Function.Bijective f := ⟨fun p q hpq =>
    Subtype.ext (hcb.injOn p.property q.property (congrArg Subtype.val hpq)), fun q => by
    obtain ⟨p, hp, he⟩ := hcb.surjOn q.property
    exact ⟨⟨p, hp⟩, Subtype.ext he⟩⟩
  let _ : CompactSpace (closedInner boundary) := isCompact_iff_compactSpace.mp
    (isJordanParts circle).isCompact_closure_inner
  let move := (Equiv.ofBijective f hbij).toHomeomorphOfContinuousClosed hcont
    hcont.isClosedMap
  refine ⟨move, ?_, ?_⟩
  · intro point hp
    apply Subtype.ext
    change combined point = (point : ℂ)
    have hmem : (point : ℂ) ∈ range left ∪ range right := cut.union ▸ hp
    rcases hmem with hl | hr
    · exact (hcl (Or.inr (Or.inl hl))).trans ((hfa (Or.inl hl)).trans (hfix hp))
    · exact (hcr (Or.inr (Or.inl hr))).trans ((hsa (Or.inl hr)).trans (hfix hp))
  · intro t point hp
    change combined point = new t
    rw [hp, hcl (hboundOld t).1, hfirstOld]
theorem replace_unit_crosscut {old new : I → ℂ} (hold : IsArcMap old) (hnew : IsArcMap new)
    (hzero : new 0 = old 0) (hone : new 1 = old 1) (hbound0 : ‖old 0‖ = 1)
    (hbound1 : ‖old 1‖ = 1)
    (holdinside : ∀ t, t ≠ 0 → t ≠ 1 → ‖old t‖ < 1)
    (hnewinside : ∀ t, t ≠ 0 → t ≠ 1 → ‖new t‖ < 1) :
    ∃ move : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ point : closedBall (0 : ℂ) 1, ‖(point : ℂ)‖ = 1 → move point = point) ∧
      (∀ (t : I) (point : closedBall (0 : ℂ) 1), (point : ℂ) = old t →
        (move point : ℂ) = new t) := by
  obtain ⟨param⟩ := oArc_sphere
  have hb₀ : old 0 ∈ sphere (0 : ℂ) 1 := by simpa using hbound0
  have hb₁ : old 1 ∈ sphere (0 : ℂ) 1 := by simpa using hbound1
  have hi {arc : I → ℂ} (h : ∀ t, t ≠ 0 → t ≠ 1 → ‖arc t‖ < 1) :
      ∀ t, t ≠ 0 → t ≠ 1 → arc t ∈ inner (sphere (0 : ℂ) 1) := by
    intro t h0 h1
    rw [inner_sphere]
    exact mem_ball_zero_iff.mpr (h t h0 h1)
  rw [← closedInner_sphere]
  simpa only [mem_sphere_zero_iff_norm] using
    replace_crosscut param hold hnew hzero hone hb₀ hb₁ (hi holdinside) (hi hnewinside)
end Crosscut
section GeomProof
open Set Topology Metric
open scoped BigOperators unitInterval
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def e2ToCLin : E2 ≃ₗ[ℝ] ℂ where
  toFun v := ⟨v 0, v 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' x y := by apply Complex.ext <;> rfl
  map_smul' c x := by apply Complex.ext <;> simp [smul_eq_mul]
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv z := by
    apply Complex.ext <;> rfl
private lemma norm_e2ToCLin (v : E2) : ‖e2ToCLin v‖ = ‖v‖ := by
  have h1 : ‖e2ToCLin v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change v 0 * v 0 + v 1 * v 1 = v 0 ^ 2 + v 1 ^ 2
    ring
  have h2 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (e2ToCLin v), norm_nonneg v]
private lemma continuous_mkC {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x, g x⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
private lemma arg_exp_ofReal_mul_I {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.exp_mul_I]
  exact_mod_cast Complex.arg_cos_add_sin_mul_I hθ
private noncomputable def e2ToC : E2 ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := e2ToCLin
  norm_map' := norm_e2ToCLin
private noncomputable def extendClosedSet {D : Set ℂ} (hD : IsClosed D)
    (f : D ≃ₜ D) (hfix : ∀ z : D, (z : ℂ) ∈ frontier D → f z = z) : ℂ ≃ₜ ℂ := by
  classical
  have hfix_inv : ∀ z : D, (z : ℂ) ∈ frontier D → f.symm z = z := by
    intro z hz
    apply f.injective
    rw [f.apply_symm_apply, hfix z hz]
  let F : ℂ → ℂ := fun z => if h : z ∈ D then (f ⟨z, h⟩).1 else z
  let G : ℂ → ℂ := fun z => if h : z ∈ D then (f.symm ⟨z, h⟩).1 else z
  have hFG : Function.LeftInverse G F := by
    intro z
    dsimp only [F, G]
    by_cases h : z ∈ D
    · rw [dif_pos h, dif_pos (f ⟨z, h⟩).2]
      exact congrArg Subtype.val (f.symm_apply_apply ⟨z, h⟩)
    · rw [dif_neg h, dif_neg h]
  have hGF : Function.RightInverse G F := by
    intro z
    dsimp only [F, G]
    by_cases h : z ∈ D
    · rw [dif_pos h, dif_pos (f.symm ⟨z, h⟩).2]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨z, h⟩)
    · rw [dif_neg h, dif_neg h]
  have hcont : ∀ (φ : D ≃ₜ D), (∀ z : D, (z : ℂ) ∈ frontier D → φ z = z) →
      Continuous (fun z : ℂ => if h : z ∈ D then (φ ⟨z, h⟩).1 else z) := by
    intro φ hφ
    rw [← continuousOn_univ]
    have hcov : (univ : Set ℂ) = D ∪ closure Dᶜ := by
      ext z
      simp only [mem_univ, mem_union, true_iff]
      by_cases h : z ∈ D
      · exact Or.inl h
      · exact Or.inr (subset_closure h)
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hD isClosed_closure
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : D.domRestrict (fun z : ℂ => if h : z ∈ D then (φ ⟨z, h⟩).1 else z) =
          fun z : D => (φ z).1 := by
        funext z
        change (if h : z.1 ∈ D then (φ ⟨z.1, h⟩).1 else z.1) = (φ z).1
        rw [dif_pos z.2]
      rw [heq]
      exact continuous_subtype_val.comp φ.continuous
    · refine continuousOn_id.congr fun z hz => ?_
      dsimp only [id_eq]
      by_cases h : z ∈ D
      · rw [dif_pos h]
        have hnotint : z ∉ interior D := by rwa [closure_compl] at hz
        have hfr : z ∈ frontier D := ⟨hD.closure_eq.symm ▸ h, hnotint⟩
        exact congrArg Subtype.val (hφ ⟨z, h⟩ hfr)
      · rw [dif_neg h]
  exact
    { toFun := F
      invFun := G
      left_inv := hFG
      right_inv := hGF
      continuous_toFun := hcont f hfix
      continuous_invFun := hcont f.symm hfix_inv }
private lemma extendClosedSet_of_mem {D : Set ℂ} (hD : IsClosed D)
    (f : D ≃ₜ D) (hfix : ∀ z : D, (z : ℂ) ∈ frontier D → f z = z)
    {z : ℂ} (hz : z ∈ D) :
    extendClosedSet hD f hfix z = (f ⟨z, hz⟩).1 := by
  classical
  change (if h : z ∈ D then (f ⟨z, h⟩).1 else z) = (f ⟨z, hz⟩).1
  rw [dif_pos hz]
private lemma extendClosedSet_of_notMem {D : Set ℂ} (hD : IsClosed D)
    (f : D ≃ₜ D) (hfix : ∀ z : D, (z : ℂ) ∈ frontier D → f z = z)
    {z : ℂ} (hz : z ∉ D) :
    extendClosedSet hD f hfix z = z := by
  classical
  change (if h : z ∈ D then (f ⟨z, h⟩).1 else z) = z
  rw [dif_neg hz]
private abbrev HalfDisk : Set ℂ := {w : ℂ | ‖w‖ ≤ 1 ∧ 0 ≤ w.re}
private lemma halfDisk_im_sq_le (w : ℂ) (hw : w ∈ HalfDisk) : w.im ^ 2 ≤ 1 := by
  have h1 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have := hw.1
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    nlinarith
  nlinarith [sq_nonneg w.re]
private lemma closedBall_im_sq_le (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) 1) : u.im ^ 2 ≤ 1 := by
  have h1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hu
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  nlinarith [sq_nonneg u.re]
private noncomputable def halfDiskToUnitDisk : HalfDisk ≃ₜ closedBall (0 : ℂ) 1 where
  toFun w := ⟨⟨2 * w.1.re - Real.sqrt (1 - w.1.im ^ 2), w.1.im⟩, by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hns : w.1.re ^ 2 + w.1.im ^ 2 ≤ 1 := by
      have hsq : ‖w.1‖ ^ 2 ≤ 1 := by nlinarith [w.2.1, norm_nonneg w.1]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      nlinarith
    have hsub : 0 ≤ 1 - w.1.im ^ 2 := by nlinarith [sq_nonneg w.1.re]
    set s := Real.sqrt (1 - w.1.im ^ 2)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 - w.1.im ^ 2 := Real.sq_sqrt hsub
    have hre : w.1.re ≤ s := by nlinarith [w.2.2]
    have hnorm2 : ‖(⟨2 * w.1.re - s, w.1.im⟩ : ℂ)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only
      nlinarith [w.2.2]
    nlinarith [norm_nonneg (⟨2 * w.1.re - s, w.1.im⟩ : ℂ)]⟩
  invFun u := ⟨⟨(u.1.re + Real.sqrt (1 - u.1.im ^ 2)) / 2, u.1.im⟩, by
    have hu : ‖u.1‖ ≤ 1 := by
      have h := Metric.mem_closedBall.mp u.2
      simpa [dist_zero_right] using h
    have hns : u.1.re ^ 2 + u.1.im ^ 2 ≤ 1 := by
      have hsq : ‖u.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u.1]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      nlinarith
    have hsub : 0 ≤ 1 - u.1.im ^ 2 := by nlinarith [sq_nonneg u.1.re]
    set s := Real.sqrt (1 - u.1.im ^ 2)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 - u.1.im ^ 2 := Real.sq_sqrt hsub
    have hre_lo : -s ≤ u.1.re := by nlinarith
    have hre_hi : u.1.re ≤ s := by nlinarith
    refine ⟨?_, by linarith⟩
    have hnorm2 : ‖(⟨(u.1.re + s) / 2, u.1.im⟩ : ℂ)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only
      nlinarith
    nlinarith [norm_nonneg (⟨(u.1.re + s) / 2, u.1.im⟩ : ℂ)]⟩
  left_inv w := by
    apply Subtype.ext
    apply Complex.ext
    · change (2 * w.1.re - Real.sqrt (1 - w.1.im ^ 2) + Real.sqrt (1 - w.1.im ^ 2)) / 2 = w.1.re
      ring
    · rfl
  right_inv u := by
    apply Subtype.ext
    apply Complex.ext
    · change 2 * ((u.1.re + Real.sqrt (1 - u.1.im ^ 2)) / 2) - Real.sqrt (1 - u.1.im ^ 2) = u.1.re
      ring
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous (fun w : HalfDisk => w.1.re) := Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous (fun w : HalfDisk => w.1.im) := Complex.continuous_im.comp continuous_subtype_val
    have hsqrt : Continuous (fun w : HalfDisk => Real.sqrt (1 - w.1.im ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (him.pow 2))
    exact continuous_mkC ((continuous_const.mul hre).sub hsqrt) him
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous (fun u : closedBall (0 : ℂ) 1 => u.1.re) :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous (fun u : closedBall (0 : ℂ) 1 => u.1.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    have hsqrt : Continuous (fun u : closedBall (0 : ℂ) 1 => Real.sqrt (1 - u.1.im ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (him.pow 2))
    exact continuous_mkC ((hre.add hsqrt).div_const 2) him
private lemma halfDiskToUnitDisk_norm_eq_one_iff (w : HalfDisk) :
    ‖(halfDiskToUnitDisk w : ℂ)‖ = 1 ↔ w.1.re = 0 ∨ ‖w.1‖ = 1 := by
  have hns : w.1.re ^ 2 + w.1.im ^ 2 ≤ 1 := by
    have hsq : ‖w.1‖ ^ 2 ≤ 1 := by nlinarith [w.2.1, norm_nonneg w.1]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    nlinarith
  have hsub : 0 ≤ 1 - w.1.im ^ 2 := by nlinarith [sq_nonneg w.1.re]
  set s := Real.sqrt (1 - w.1.im ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - w.1.im ^ 2 := Real.sq_sqrt hsub
  have hnorm_sq : ‖(halfDiskToUnitDisk w : ℂ)‖ ^ 2 = (2 * w.1.re - s) ^ 2 + w.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (2 * w.1.re - s) * (2 * w.1.re - s) + w.1.im * w.1.im = _
    ring
  have hw_sq : ‖w.1‖ ^ 2 = w.1.re ^ 2 + w.1.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  constructor
  · intro h
    have h1 : (2 * w.1.re - s) ^ 2 + w.1.im ^ 2 = 1 := by rw [← hnorm_sq, h]; norm_num
    have hfac : w.1.re * (w.1.re - s) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with hr | hrs
    · exact Or.inl hr
    · right
      have hre : w.1.re = s := sub_eq_zero.mp hrs
      have : ‖w.1‖ ^ 2 = 1 := by rw [hw_sq, hre, hs2]; ring
      nlinarith [norm_nonneg w.1]
  · intro h
    have h1 : ‖(halfDiskToUnitDisk w : ℂ)‖ ^ 2 = 1 := by
      rw [hnorm_sq]
      rcases h with hr | hn
      · rw [hr]; nlinarith
      · have : w.1.re ^ 2 = s ^ 2 := by
          have : w.1.re ^ 2 + w.1.im ^ 2 = 1 := by rw [← hw_sq, hn]; norm_num
          linarith
        have hre : w.1.re = s := by nlinarith [w.2.2]
        rw [hre]; nlinarith
    nlinarith [norm_nonneg (halfDiskToUnitDisk w : ℂ)]
private abbrev ClosedSector (η : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ 1 ∧ (z ≠ 0 → |Complex.arg z| ≤ η)}
private lemma mem_slitPlane_of_abs_arg_lt_pi {z : ℂ} (hz : z ≠ 0) (h : |Complex.arg z| < Real.pi) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  have harg : Complex.arg z = Real.pi := by
    rw [Complex.arg_eq_pi_iff]
    refine ⟨lt_of_le_of_ne hnot.1 ?_, hnot.2⟩
    intro hre
    exact hz (Complex.ext hre hnot.2)
  rw [harg, abs_of_pos Real.pi_pos] at h
  exact lt_irrefl _ h
private lemma isClosed_closedSector {η : ℝ} (hη0 : 0 < η) (hηπ : η < Real.pi) :
    IsClosed (ClosedSector η) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  simp only [ClosedSector, mem_compl_iff, mem_setOf_eq, not_and, not_forall, not_le] at hz
  by_cases hn : 1 < ‖z‖
  · refine ⟨‖z‖ - 1, by linarith, fun w hw => ?_⟩
    simp only [ClosedSector, mem_compl_iff, mem_setOf_eq, not_and]
    intro hwn
    have hdist : ‖z‖ - ‖w‖ ≤ dist w z := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le z w
    rw [Metric.mem_ball] at hw
    linarith
  · push Not at hn
    obtain ⟨hz0, harg⟩ := hz hn
    by_cases hneg : z ∈ Complex.slitPlane
    · have hcont : ContinuousAt (fun w : ℂ => |Complex.arg w|) z :=
        continuous_abs.continuousAt.comp (Complex.continuousAt_arg hneg)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const continuous_id)
        |Complex.arg z| harg
      obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont r hr
      refine ⟨min δ ‖z‖, lt_min hδ (norm_pos_iff.mpr hz0), fun w hw => ?_⟩
      simp only [ClosedSector, mem_compl_iff, mem_setOf_eq, not_and, not_forall, not_le]
      intro _
      have hw0 : w ≠ 0 := by
        intro h0; subst h0
        rw [Metric.mem_ball, dist_zero_left] at hw
        exact lt_irrefl ‖z‖ (lt_of_lt_of_le hw (min_le_right _ _))
      refine ⟨hw0, hball (hδball (lt_of_lt_of_le hw (min_le_left _ _)))⟩
    ·
      have hre : z.re < 0 := by
        rw [Complex.mem_slitPlane_iff] at hneg
        push Not at hneg
        exact lt_of_le_of_ne hneg.1 (fun h => hz0 (Complex.ext h hneg.2))
      have him : z.im = 0 := by
        rw [Complex.mem_slitPlane_iff] at hneg
        push Not at hneg
        exact hneg.2
      have hnz : -z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left; simp [hre]
      have hcont : ContinuousAt (fun w : ℂ => |Complex.arg (-w)|) z :=
        continuous_abs.continuousAt.comp ((Complex.continuousAt_arg hnz).comp continuous_neg.continuousAt)
      have harg_nz : Complex.arg (-z) = 0 := by
        rw [Complex.arg_eq_zero_iff]
        exact ⟨by simp; linarith, by simp [him]⟩
      obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcont (Real.pi - η) (by linarith)
      refine ⟨min δ ‖z‖, lt_min hδ (norm_pos_iff.mpr hz0), fun w hw => ?_⟩
      simp only [ClosedSector, mem_compl_iff, mem_setOf_eq, not_and, not_forall, not_le]
      intro _
      have hw0 : w ≠ 0 := by
        intro h0; subst h0
        rw [Metric.mem_ball, dist_zero_left] at hw
        exact lt_irrefl ‖z‖ (lt_of_lt_of_le hw (min_le_right _ _))
      refine ⟨hw0, ?_⟩
      have hsmall : |Complex.arg (-w)| < Real.pi - η := by
        have h1 := hδball (lt_of_lt_of_le hw (min_le_left _ _))
        rw [harg_nz, abs_zero, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at h1
        exact h1
      rcases lt_trichotomy w.im 0 with hneg_im | hzero_im | hpos_im
      · have hrel : Complex.arg (-w) = Complex.arg w + Real.pi :=
          Complex.arg_neg_eq_arg_add_pi_of_im_neg hneg_im
        have harg_neg : Complex.arg w < 0 := Complex.arg_neg_iff.mpr hneg_im
        rw [hrel] at hsmall
        have := (abs_lt.mp hsmall).2
        rw [abs_of_neg harg_neg]
        linarith
      · rcases lt_trichotomy w.re 0 with hneg_re | hzero_re | hpos_re
        · have harg_pi : Complex.arg w = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hneg_re, hzero_im⟩
          rw [harg_pi, abs_of_pos Real.pi_pos]
          exact hηπ
        · exact absurd (Complex.ext hzero_re hzero_im) hw0
        · exfalso
          have harg_nw : Complex.arg (-w) = Real.pi :=
            Complex.arg_eq_pi_iff.mpr ⟨by simp [hpos_re], by simp [hzero_im]⟩
          rw [harg_nw, abs_of_pos Real.pi_pos] at hsmall
          linarith
      · have hrel : Complex.arg (-w) = Complex.arg w - Real.pi :=
          Complex.arg_neg_eq_arg_sub_pi_of_im_pos hpos_im
        have harg_pos : 0 < Complex.arg w := by
          have hsin : 0 < Real.sin (Complex.arg w) := by
            rw [Complex.sin_arg]; exact div_pos hpos_im (norm_pos_iff.mpr hw0)
          by_contra hle
          push Not at hle
          have hmem := Complex.arg_mem_Ioc w
          have hsin_le : Real.sin (Complex.arg w) ≤ 0 :=
            Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hmem.1.le
          linarith
        rw [hrel] at hsmall
        have := (abs_lt.mp hsmall).1
        rw [abs_of_pos harg_pos]
        linarith
private noncomputable def sectorToHalfDisk (η : ℝ) (hη0 : 0 < η) (hηπ : η < Real.pi) :
    ClosedSector η ≃ₜ HalfDisk where
  toFun z := ⟨if z.1 = 0 then 0 else (‖z.1‖ : ℂ) * Complex.exp (((Real.pi / (2 * η) * Complex.arg z.1 : ℝ) : ℂ) * Complex.I), by
    by_cases hz : z.1 = 0
    · simp [hz, HalfDisk]
    · rw [if_neg hz]
      have harg : |Complex.arg z.1| ≤ η := z.2.2 hz
      have hscale : |Real.pi / (2 * η) * Complex.arg z.1| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : Real.pi / (2 * η) * |Complex.arg z.1| ≤ Real.pi / (2 * η) * η :=
          mul_le_mul_of_nonneg_left harg (by positivity)
        have h2 : Real.pi / (2 * η) * η = Real.pi / 2 := by field_simp [hη0.ne']
        linarith
      refine ⟨?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact z.2.1
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        exact mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_mem_Icc (abs_le.mp hscale))⟩
  invFun w := ⟨if w.1 = 0 then 0 else (‖w.1‖ : ℂ) * Complex.exp (((2 * η / Real.pi * Complex.arg w.1 : ℝ) : ℂ) * Complex.I), by
    by_cases hw : w.1 = 0
    · simp [hw, ClosedSector]
    · rw [if_neg hw]
      have harg : |Complex.arg w.1| ≤ Real.pi / 2 := by
        rw [abs_le]
        exact ⟨Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl w.2.2),
               Complex.arg_le_pi_div_two_iff.mpr (Or.inl w.2.2)⟩
      have hscale : |2 * η / Real.pi * Complex.arg w.1| ≤ η := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : 2 * η / Real.pi * |Complex.arg w.1| ≤ 2 * η / Real.pi * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left harg (by positivity)
        have h2 : 2 * η / Real.pi * (Real.pi / 2) = η := by field_simp [Real.pi_pos.ne']
        linarith
      refine ⟨?_, fun _ => ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact w.2.1
      · rw [Complex.arg_real_mul _ (norm_pos_iff.mpr hw), arg_exp_ofReal_mul_I]
        · exact hscale
        · have := abs_le.mp hscale
          exact ⟨by linarith, by linarith⟩⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    by_cases hz : z.1 = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      set θ : ℝ := Real.pi / (2 * η) * Complex.arg z.1
      have hne : (‖z.1‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) (Complex.exp_ne_zero _)
      rw [if_neg hne]
      have hnorm : ‖(‖z.1‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ‖z.1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have harg_le : |θ| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : Real.pi / (2 * η) * |Complex.arg z.1| ≤ Real.pi / (2 * η) * η :=
          mul_le_mul_of_nonneg_left (z.2.2 hz) (by positivity)
        have h2 : Real.pi / (2 * η) * η = Real.pi / 2 := by field_simp [hη0.ne']
        linarith
      have harg_eq : Complex.arg ((‖z.1‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
        rw [Complex.arg_real_mul _ (norm_pos_iff.mpr hz), arg_exp_ofReal_mul_I]
        have := abs_le.mp harg_le
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [hnorm, harg_eq]
      have hcancel : 2 * η / Real.pi * θ = Complex.arg z.1 := by
        dsimp only [θ]; field_simp [hη0.ne', Real.pi_pos.ne']
      rw [hcancel]
      exact Complex.norm_mul_exp_arg_mul_I z.1
  right_inv w := by
    apply Subtype.ext
    dsimp only
    by_cases hw : w.1 = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      set φ : ℝ := 2 * η / Real.pi * Complex.arg w.1
      have hne : (‖w.1‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)) (Complex.exp_ne_zero _)
      rw [if_neg hne]
      have hnorm : ‖(‖w.1‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = ‖w.1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have harg_w : |Complex.arg w.1| ≤ Real.pi / 2 := by
        rw [abs_le]
        exact ⟨Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl w.2.2),
               Complex.arg_le_pi_div_two_iff.mpr (Or.inl w.2.2)⟩
      have harg_le : |φ| ≤ η := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : 2 * η / Real.pi * |Complex.arg w.1| ≤ 2 * η / Real.pi * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left harg_w (by positivity)
        have h2 : 2 * η / Real.pi * (Real.pi / 2) = η := by field_simp [Real.pi_pos.ne']
        linarith
      have harg_eq : Complex.arg ((‖w.1‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = φ := by
        rw [Complex.arg_real_mul _ (norm_pos_iff.mpr hw), arg_exp_ofReal_mul_I]
        have := abs_le.mp harg_le
        exact ⟨by linarith, by linarith⟩
      rw [hnorm, harg_eq]
      have hcancel : Real.pi / (2 * η) * φ = Complex.arg w.1 := by
        dsimp only [φ]; field_simp [hη0.ne', Real.pi_pos.ne']
      rw [hcancel]
      exact Complex.norm_mul_exp_arg_mul_I w.1
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z.1 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun w hw => ?_⟩
      rw [if_pos hz, dist_zero_right]
      by_cases hw0 : w.1 = 0
      · rw [if_pos hw0, norm_zero]; exact hε
      · rw [if_neg hw0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        simpa [Subtype.dist_eq, hz, dist_zero_right] using hw
    · have hopen : IsOpen {w : ClosedSector η | w.1 ≠ 0} :=
        isOpen_ne.preimage continuous_subtype_val
      have hagree : ∀ᶠ w in 𝓝 z,
          (if w.1 = 0 then (0 : ℂ) else (‖w.1‖ : ℂ) * Complex.exp (((Real.pi / (2 * η) * Complex.arg w.1 : ℝ) : ℂ) * Complex.I)) =
          (‖w.1‖ : ℂ) * Complex.exp (((Real.pi / (2 * η) * Complex.arg w.1 : ℝ) : ℂ) * Complex.I) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact if_neg hw
      rw [continuousAt_congr hagree]
      have hslit : z.1 ∈ Complex.slitPlane :=
        mem_slitPlane_of_abs_arg_lt_pi hz (lt_of_le_of_lt (z.2.2 hz) hηπ)
      have hnorm : ContinuousAt (fun w : ClosedSector η => (‖w.1‖ : ℂ)) z :=
        (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousAt
      have harg : ContinuousAt (fun w : ClosedSector η => Complex.arg w.1) z :=
        (Complex.continuousAt_arg hslit).comp continuous_subtype_val.continuousAt
      exact hnorm.mul (Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul harg)).mul continuousAt_const))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w.1 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun u hu => ?_⟩
      rw [if_pos hw, dist_zero_right]
      by_cases hu0 : u.1 = 0
      · rw [if_pos hu0, norm_zero]; exact hε
      · rw [if_neg hu0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        simpa [Subtype.dist_eq, hw, dist_zero_right] using hu
    · have hopen : IsOpen {u : HalfDisk | u.1 ≠ 0} :=
        isOpen_ne.preimage continuous_subtype_val
      have hagree : ∀ᶠ u in 𝓝 w,
          (if u.1 = 0 then (0 : ℂ) else (‖u.1‖ : ℂ) * Complex.exp (((2 * η / Real.pi * Complex.arg u.1 : ℝ) : ℂ) * Complex.I)) =
          (‖u.1‖ : ℂ) * Complex.exp (((2 * η / Real.pi * Complex.arg u.1 : ℝ) : ℂ) * Complex.I) := by
        filter_upwards [hopen.mem_nhds hw] with u hu
        exact if_neg hu
      rw [continuousAt_congr hagree]
      have hslit : w.1 ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases hre : 0 < w.1.re
        · exact Or.inl hre
        · right
          have hre0 : w.1.re = 0 := le_antisymm (not_lt.mp hre) w.2.2
          intro him0
          exact hw (Complex.ext hre0 him0)
      have hnorm : ContinuousAt (fun u : HalfDisk => (‖u.1‖ : ℂ)) w :=
        (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousAt
      have harg : ContinuousAt (fun u : HalfDisk => Complex.arg u.1) w :=
        (Complex.continuousAt_arg hslit).comp continuous_subtype_val.continuousAt
      exact hnorm.mul (Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul harg)).mul continuousAt_const))
private noncomputable def slitProj (w : HalfDisk) : closedBall (0 : ℂ) 1 :=
  ⟨if w.1 = 0 then 0 else (w.1 * w.1) / (‖w.1‖ : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hw : w.1 = 0
    · simp [hw]
    · rw [if_neg hw, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw)]
      exact w.2.1⟩
private lemma continuous_slitProj : Continuous slitProj := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w.1 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun u hu => ?_⟩
    rw [if_pos hw, dist_zero_right]
    by_cases hu0 : u.1 = 0
    · rw [if_pos hu0, norm_zero]; exact hε
    · rw [if_neg hu0, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu0)]
      simpa [Subtype.dist_eq, hw, dist_zero_right] using hu
  · have hopen : IsOpen {u : HalfDisk | u.1 ≠ 0} :=
      isOpen_ne.preimage continuous_subtype_val
    have hagree : ∀ᶠ u in 𝓝 w,
        (if u.1 = 0 then (0 : ℂ) else (u.1 * u.1) / (‖u.1‖ : ℂ)) =
        (u.1 * u.1) / (‖u.1‖ : ℂ) := by
      filter_upwards [hopen.mem_nhds hw] with u hu
      exact if_neg hu
    rw [continuousAt_congr hagree]
    have hval : ContinuousAt (fun u : HalfDisk => u.1) w := continuous_subtype_val.continuousAt
    have hden : ContinuousAt (fun u : HalfDisk => (‖u.1‖ : ℂ)) w :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).continuousAt
    exact (hval.mul hval).div hden (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
private lemma slitPlane_add_norm_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z + (‖z‖ : ℂ) ≠ 0 := by
  intro h
  have hre : z.re + ‖z‖ = 0 := by
    have := congrArg Complex.re h
    simpa using this
  have him : z.im = 0 := by
    have := congrArg Complex.im h
    simpa using this
  rw [Complex.mem_slitPlane_iff] at hz
  rcases hz with hpos | himne
  · linarith [norm_nonneg z]
  · exact himne him
private lemma slitPlane_re_add_norm_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < z.re + ‖z‖ := by
  have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hge : 0 ≤ z.re + ‖z‖ := by linarith [(abs_le.mp h1).1]
  refine lt_of_le_of_ne hge (Ne.symm ?_)
  intro h0
  have hre_le : z.re ≤ 0 := by linarith [norm_nonneg z]
  have him0 : z.im = 0 := by
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  rw [Complex.mem_slitPlane_iff] at hz
  rcases hz with hpos | himne
  · linarith
  · exact himne him0
private lemma slitLift_sq_identity {z : ℂ} (_hz : z ∈ Complex.slitPlane) :
    (z + (‖z‖ : ℂ)) * (z + (‖z‖ : ℂ)) = ((2 * (‖z‖ + z.re) : ℝ) : ℂ) * z := by
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero, zero_mul, sub_zero]
    nlinarith
  · simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero, zero_mul]
    ring
private lemma slitLift_norm_sq {z : ℂ} (_hz : z ∈ Complex.slitPlane) :
    ‖z + (‖z‖ : ℂ)‖ ^ 2 = 2 * ‖z‖ * (‖z‖ + z.re) := by
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  nlinarith
open Classical in
private noncomputable def slitLift (z : closedBall (0 : ℂ) 1) : HalfDisk :=
  ⟨if z.1 ∈ Complex.slitPlane then
    ((‖z.1‖ / ‖z.1 + (‖z.1‖ : ℂ)‖ : ℝ) : ℂ) * (z.1 + (‖z.1‖ : ℂ))
   else (‖z.1‖ : ℂ) * Complex.I, by
    by_cases hz : z.1 ∈ Complex.slitPlane
    · rw [if_pos hz]
      have hne := slitPlane_add_norm_ne_zero hz
      have hpos := slitPlane_re_add_norm_pos hz
      have hnorm : ‖((‖z.1‖ / ‖z.1 + (‖z.1‖ : ℂ)‖ : ℝ) : ℂ) * (z.1 + (‖z.1‖ : ℂ))‖ = ‖z.1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
      refine ⟨?_, ?_⟩
      · rw [hnorm]; have h := Metric.mem_closedBall.mp z.2; simpa [dist_zero_right] using h
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.ofReal_re]
        exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) hpos.le
    · rw [if_neg hz]
      refine ⟨?_, by simp⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        Complex.norm_I, mul_one]
      have h := Metric.mem_closedBall.mp z.2; simpa [dist_zero_right] using h⟩
private lemma slitLift_val_of_slit {z : closedBall (0 : ℂ) 1} (hz : z.1 ∈ Complex.slitPlane) :
    (slitLift z).1 = ((‖z.1‖ / ‖z.1 + (‖z.1‖ : ℂ)‖ : ℝ) : ℂ) * (z.1 + (‖z.1‖ : ℂ)) := by
  classical
  change (if z.1 ∈ Complex.slitPlane then _ else _) = _
  rw [if_pos hz]
private lemma slitLift_val_of_not_slit {z : closedBall (0 : ℂ) 1} (hz : z.1 ∉ Complex.slitPlane) :
    (slitLift z).1 = (‖z.1‖ : ℂ) * Complex.I := by
  classical
  change (if z.1 ∈ Complex.slitPlane then _ else _) = _
  rw [if_neg hz]
private lemma slitProj_slitLift (z : closedBall (0 : ℂ) 1) :
    slitProj (slitLift z) = z := by
  apply Subtype.ext
  by_cases hz : z.1 ∈ Complex.slitPlane
  · have hz0 : z.1 ≠ 0 := fun h => by rw [h] at hz; simp [Complex.mem_slitPlane_iff] at hz
    have hne := slitPlane_add_norm_ne_zero hz
    have hpos := slitPlane_re_add_norm_pos hz
    set w : ℂ := ((‖z.1‖ / ‖z.1 + (‖z.1‖ : ℂ)‖ : ℝ) : ℂ) * (z.1 + (‖z.1‖ : ℂ))
    have hw_eq : (slitLift z).1 = w := slitLift_val_of_slit hz
    have hw_norm : ‖w‖ = ‖z.1‖ := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
    have hw0 : w ≠ 0 := by
      intro h; apply hz0; rw [← norm_eq_zero, ← hw_norm, h, norm_zero]
    change (if (slitLift z).1 = 0 then 0 else ((slitLift z).1 * (slitLift z).1) / (‖(slitLift z).1‖ : ℂ)) = z.1
    rw [hw_eq, if_neg hw0, hw_norm]
    have hsq := slitLift_sq_identity hz
    have hnsq := slitLift_norm_sq hz
    have hden_ne : (‖z.1 + (‖z.1‖ : ℂ)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
    have hzn_ne : (‖z.1‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
    have hmul : w * w = (‖z.1‖ : ℂ) * z.1 := by
      dsimp only [w]
      have h1 : (((‖z.1‖ / ‖z.1 + (‖z.1‖ : ℂ)‖ : ℝ) : ℂ) * (z.1 + (‖z.1‖ : ℂ))) *
          (((‖z.1‖ / ‖z.1 + (‖z.1‖ : ℂ)‖ : ℝ) : ℂ) * (z.1 + (‖z.1‖ : ℂ))) =
          (((‖z.1‖ / ‖z.1 + (‖z.1‖ : ℂ)‖ : ℝ) ^ 2 : ℝ) : ℂ) *
            ((z.1 + (‖z.1‖ : ℂ)) * (z.1 + (‖z.1‖ : ℂ))) := by
        push_cast; ring
      rw [h1, hsq, ← mul_assoc]
      have hcoef : (((‖z.1‖ / ‖z.1 + (‖z.1‖ : ℂ)‖ : ℝ) ^ 2 : ℝ) : ℂ) *
          ((2 * (‖z.1‖ + z.1.re) : ℝ) : ℂ) = (‖z.1‖ : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [div_pow, hnsq]
        have hnz : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
        have hpz : ‖z.1‖ + z.1.re ≠ 0 := by linarith
        field_simp [hnz, hpz]
      rw [hcoef]
    rw [hmul, mul_div_cancel_left₀ _ hzn_ne]
  ·
    have hw_eq : (slitLift z).1 = (‖z.1‖ : ℂ) * Complex.I := slitLift_val_of_not_slit hz
    rw [Complex.mem_slitPlane_iff] at hz
    push Not at hz
    change (if (slitLift z).1 = 0 then 0 else ((slitLift z).1 * (slitLift z).1) / (‖(slitLift z).1‖ : ℂ)) = z.1
    rw [hw_eq]
    by_cases hz0 : z.1 = 0
    · simp [hz0]
    · have hne : (‖z.1‖ : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)) Complex.I_ne_zero
      rw [if_neg hne]
      have hnorm : ‖(‖z.1‖ : ℂ) * Complex.I‖ = ‖z.1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Complex.norm_I, mul_one]
      rw [hnorm]
      have hI2 : ((‖z.1‖ : ℂ) * Complex.I) * ((‖z.1‖ : ℂ) * Complex.I) =
          -(‖z.1‖ : ℂ) * (‖z.1‖ : ℂ) := by
        calc ((‖z.1‖ : ℂ) * Complex.I) * ((‖z.1‖ : ℂ) * Complex.I)
            = (‖z.1‖ : ℂ) * (‖z.1‖ : ℂ) * (Complex.I * Complex.I) := by ring
          _ = (‖z.1‖ : ℂ) * (‖z.1‖ : ℂ) * (-1) := by rw [Complex.I_mul_I]
          _ = -(‖z.1‖ : ℂ) * (‖z.1‖ : ℂ) := by ring
      rw [hI2, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
      apply Complex.ext
      · simp only [Complex.neg_re, Complex.ofReal_re]
        have hsq : ‖z.1‖ ^ 2 = z.1.re ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hz.2]; ring
        nlinarith [norm_nonneg z.1, hz.1]
      · simp [hz.2]
private lemma slitLift_slitProj_of_re_pos (w : HalfDisk) (hw : 0 < w.1.re) :
    slitLift (slitProj w) = w := by
  have hw0 : w.1 ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hproj_val : (slitProj w).1 = (w.1 * w.1) / (‖w.1‖ : ℂ) := if_neg hw0
  have hproj_norm : ‖(slitProj w).1‖ = ‖w.1‖ := by
    rw [hproj_val, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw0)]
  have hproj_slit : (slitProj w).1 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, hproj_val]
    by_cases him : w.1.im = 0
    · left
      have hwn : ‖w.1‖ = w.1.re := by
        have hsq : ‖w.1‖ ^ 2 = w.1.re ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
        nlinarith [norm_nonneg w.1]
      have hre : ((w.1 * w.1) / (‖w.1‖ : ℂ)).re = w.1.re ^ 2 / ‖w.1‖ := by
        rw [Complex.div_ofReal_re, Complex.mul_re, him]; ring
      rw [hre, hwn]
      positivity
    · right
      rw [Complex.div_ofReal_im, Complex.mul_im]
      have hnum : w.1.re * w.1.im + w.1.im * w.1.re ≠ 0 := by
        have : w.1.re * w.1.im + w.1.im * w.1.re = 2 * w.1.re * w.1.im := by ring
        rw [this]
        exact mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him
      exact div_ne_zero hnum (norm_ne_zero_iff.mpr hw0)
  set u := slitLift (slitProj w)
  have hu_proj : slitProj u = slitProj w := slitProj_slitLift (slitProj w)
  have hu_re_pos : 0 < u.1.re := by
    rw [show u.1 = ((‖(slitProj w).1‖ / ‖(slitProj w).1 + (‖(slitProj w).1‖ : ℂ)‖ : ℝ) : ℂ) *
        ((slitProj w).1 + (‖(slitProj w).1‖ : ℂ)) from slitLift_val_of_slit hproj_slit]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.ofReal_re]
    exact mul_pos (div_pos (hproj_norm ▸ norm_pos_iff.mpr hw0)
      (norm_pos_iff.mpr (slitPlane_add_norm_ne_zero hproj_slit)))
      (slitPlane_re_add_norm_pos hproj_slit)
  have hu0 : u.1 ≠ 0 := fun h => by rw [h] at hu_re_pos; simp at hu_re_pos
  have hu_norm : ‖u.1‖ = ‖w.1‖ := by
    have h1 : ‖(slitProj u).1‖ = ‖u.1‖ := by
      change ‖if u.1 = 0 then 0 else (u.1 * u.1) / (‖u.1‖ : ℂ)‖ = ‖u.1‖
      rw [if_neg hu0, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu0)]
    rw [← h1, hu_proj, hproj_norm]
  have hsq_eq : u.1 * u.1 = w.1 * w.1 := by
    have h1 : (u.1 * u.1) / (‖u.1‖ : ℂ) = (w.1 * w.1) / (‖w.1‖ : ℂ) := by
      have := congrArg Subtype.val hu_proj
      change (if u.1 = 0 then 0 else (u.1 * u.1) / (‖u.1‖ : ℂ)) =
        (if w.1 = 0 then 0 else (w.1 * w.1) / (‖w.1‖ : ℂ)) at this
      rwa [if_neg hu0, if_neg hw0] at this
    rw [hu_norm] at h1
    exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))).mp h1
  have hfac : (u.1 - w.1) * (u.1 + w.1) = 0 := by linear_combination hsq_eq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact Subtype.ext (sub_eq_zero.mp hsub)
  · exfalso
    have := congrArg Complex.re hadd
    simp only [Complex.add_re, Complex.zero_re] at this
    linarith
private lemma slitProj_not_slitPlane_of_re_zero (w : HalfDisk) (hw : w.1.re = 0) :
    (slitProj w).1 ∉ Complex.slitPlane := by
  by_cases hw0 : w.1 = 0
  · change (if w.1 = 0 then (0 : ℂ) else _) ∉ Complex.slitPlane
    rw [if_pos hw0]
    simp [Complex.mem_slitPlane_iff]
  · change (if w.1 = 0 then (0 : ℂ) else (w.1 * w.1) / (‖w.1‖ : ℂ)) ∉ Complex.slitPlane
    rw [if_neg hw0, Complex.mem_slitPlane_iff]
    push Not
    refine ⟨?_, ?_⟩
    · rw [Complex.div_ofReal_re, Complex.mul_re, hw]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (norm_nonneg _)
    · rw [Complex.div_ofReal_im, Complex.mul_im, hw]
      simp
private noncomputable def slitDiskDescend (move : HalfDisk ≃ₜ HalfDisk)
    (hfix : ∀ w : HalfDisk, w.1.re = 0 ∨ ‖w.1‖ = 1 → move w = w) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := by
  classical
  have hfix_inv : ∀ w : HalfDisk, w.1.re = 0 ∨ ‖w.1‖ = 1 → move.symm w = w := by
    intro w hw
    apply move.injective
    rw [move.apply_symm_apply, hfix w hw]
  let F : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
    fun z => if z.1 ∈ Complex.slitPlane then slitProj (move (slitLift z)) else z
  let G : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 :=
    fun z => if z.1 ∈ Complex.slitPlane then slitProj (move.symm (slitLift z)) else z
  have hF_comp : ∀ w : HalfDisk, F (slitProj w) = slitProj (move w) := by
    intro w
    dsimp only [F]
    by_cases hre : 0 < w.1.re
    · have hslit : (slitProj w).1 ∈ Complex.slitPlane := by
        have hw0 : w.1 ≠ 0 := fun h => by rw [h] at hre; simp at hre
        change (if w.1 = 0 then (0 : ℂ) else (w.1 * w.1) / (‖w.1‖ : ℂ)) ∈ Complex.slitPlane
        rw [if_neg hw0, Complex.mem_slitPlane_iff]
        by_cases him : w.1.im = 0
        · left
          rw [Complex.div_ofReal_re, Complex.mul_re, him]
          have : 0 < w.1.re * w.1.re - 0 * 0 := by nlinarith
          exact div_pos this (norm_pos_iff.mpr hw0)
        · right
          rw [Complex.div_ofReal_im, Complex.mul_im]
          have hnum : w.1.re * w.1.im + w.1.im * w.1.re ≠ 0 := by
            have : w.1.re * w.1.im + w.1.im * w.1.re = 2 * w.1.re * w.1.im := by ring
            rw [this]
            exact mul_ne_zero (mul_ne_zero two_ne_zero hre.ne') him
          exact div_ne_zero hnum (norm_ne_zero_iff.mpr hw0)
      rw [if_pos hslit, slitLift_slitProj_of_re_pos w hre]
    · have hre0 : w.1.re = 0 := le_antisymm (not_lt.mp hre) w.2.2
      rw [if_neg (slitProj_not_slitPlane_of_re_zero w hre0), hfix w (Or.inl hre0)]
  have hG_comp : ∀ w : HalfDisk, G (slitProj w) = slitProj (move.symm w) := by
    intro w
    dsimp only [G]
    by_cases hre : 0 < w.1.re
    · have hslit : (slitProj w).1 ∈ Complex.slitPlane := by
        have hw0 : w.1 ≠ 0 := fun h => by rw [h] at hre; simp at hre
        change (if w.1 = 0 then (0 : ℂ) else (w.1 * w.1) / (‖w.1‖ : ℂ)) ∈ Complex.slitPlane
        rw [if_neg hw0, Complex.mem_slitPlane_iff]
        by_cases him : w.1.im = 0
        · left
          rw [Complex.div_ofReal_re, Complex.mul_re, him]
          have : 0 < w.1.re * w.1.re - 0 * 0 := by nlinarith
          exact div_pos this (norm_pos_iff.mpr hw0)
        · right
          rw [Complex.div_ofReal_im, Complex.mul_im]
          have hnum : w.1.re * w.1.im + w.1.im * w.1.re ≠ 0 := by
            have : w.1.re * w.1.im + w.1.im * w.1.re = 2 * w.1.re * w.1.im := by ring
            rw [this]
            exact mul_ne_zero (mul_ne_zero two_ne_zero hre.ne') him
          exact div_ne_zero hnum (norm_ne_zero_iff.mpr hw0)
      rw [if_pos hslit, slitLift_slitProj_of_re_pos w hre]
    · have hre0 : w.1.re = 0 := le_antisymm (not_lt.mp hre) w.2.2
      rw [if_neg (slitProj_not_slitPlane_of_re_zero w hre0), hfix_inv w (Or.inl hre0)]
  have hsurj : Function.Surjective slitProj := fun z => ⟨slitLift z, slitProj_slitLift z⟩
  have hcompact_HD : CompactSpace HalfDisk := by
    have hclosed : IsClosed HalfDisk :=
      (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
    have hsub : HalfDisk ⊆ closedBall (0 : ℂ) 1 := fun w hw => by
      simpa [Metric.mem_closedBall] using hw.1
    exact isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hclosed hsub)
  have hquot : Topology.IsQuotientMap slitProj :=
    continuous_slitProj.isClosedMap.isQuotientMap continuous_slitProj hsurj
  refine
    { toFun := F
      invFun := G
      left_inv := fun z => by
        obtain ⟨w, rfl⟩ := hsurj z
        rw [hF_comp, hG_comp, move.symm_apply_apply]
      right_inv := fun z => by
        obtain ⟨w, rfl⟩ := hsurj z
        rw [hG_comp, hF_comp, move.apply_symm_apply]
      continuous_toFun := hquot.continuous_iff.mpr (by
        have heq : F ∘ slitProj = slitProj ∘ move := funext hF_comp
        rw [heq]
        exact continuous_slitProj.comp move.continuous)
      continuous_invFun := hquot.continuous_iff.mpr (by
        have heq : G ∘ slitProj = slitProj ∘ move.symm := funext hG_comp
        rw [heq]
        exact continuous_slitProj.comp move.symm.continuous) }
private abbrev UnitSquare : Set ℂ := {w : ℂ | |w.re| ≤ 1 ∧ |w.im| ≤ 1}
private lemma max_abs_le_norm (z : ℂ) : max |z.re| |z.im| ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
private lemma norm_le_two_mul_max_abs (z : ℂ) : ‖z‖ ≤ 2 * max |z.re| |z.im| := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set m := max |z.re| |z.im|
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have hre : z.re ^ 2 ≤ m ^ 2 := by
    have h1 : |z.re| ≤ m := le_max_left _ _
    have h2 : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have him : z.im ^ 2 ≤ m ^ 2 := by
    have h1 : |z.im| ≤ m := le_max_right _ _
    have h2 : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
    nlinarith [abs_nonneg z.im]
  nlinarith [norm_nonneg z]
private lemma max_abs_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < max |z.re| |z.im| := by
  have h1 := norm_le_two_mul_max_abs z
  have h2 := norm_pos_iff.mpr hz
  linarith
private noncomputable def squareToUnitDisk : UnitSquare ≃ₜ closedBall (0 : ℂ) 1 where
  toFun w := ⟨if w.1 = 0 then 0 else ((max |w.1.re| |w.1.im| / ‖w.1‖ : ℝ) : ℂ) * w.1, by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hw : w.1 = 0
    · simp [hw]
    · rw [if_neg hw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
      exact max_le w.2.1 w.2.2⟩
  invFun u := ⟨if u.1 = 0 then 0 else ((‖u.1‖ / max |u.1.re| |u.1.im| : ℝ) : ℂ) * u.1, by
    by_cases hu : u.1 = 0
    · simp [hu, UnitSquare]
    · rw [if_neg hu]
      have hm := max_abs_pos_of_ne_zero hu
      have hu1 : ‖u.1‖ ≤ 1 := by
        have h := Metric.mem_closedBall.mp u.2
        simpa [dist_zero_right] using h
      have hcoef : 0 ≤ ‖u.1‖ / max |u.1.re| |u.1.im| := div_nonneg (norm_nonneg _) hm.le
      refine ⟨?_, ?_⟩
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          abs_mul, abs_of_nonneg hcoef, div_mul_eq_mul_div, div_le_one hm]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _) |>.trans
          (by nlinarith [hm])
      · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_nonneg hcoef, div_mul_eq_mul_div, div_le_one hm]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _) |>.trans
          (by nlinarith [hm])⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    by_cases hw : w.1 = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      set m := max |w.1.re| |w.1.im|
      have hm : 0 < m := max_abs_pos_of_ne_zero hw
      have hn : 0 < ‖w.1‖ := norm_pos_iff.mpr hw
      have hc : 0 < m / ‖w.1‖ := div_pos hm hn
      have hne : ((m / ‖w.1‖ : ℝ) : ℂ) * w.1 ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hw
      rw [if_neg hne]
      have hnorm : ‖((m / ‖w.1‖ : ℝ) : ℂ) * w.1‖ = m := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_mul_cancel₀ _ hn.ne']
      have hmax : max |(((m / ‖w.1‖ : ℝ) : ℂ) * w.1).re| |(((m / ‖w.1‖ : ℝ) : ℂ) * w.1).im| =
          (m / ‖w.1‖) * m := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_mul, abs_of_pos hc, ← mul_max_of_nonneg _ _ hc.le]
      rw [hnorm, hmax, ← mul_assoc, ← Complex.ofReal_mul]
      have h1 : m / (m / ‖w.1‖ * m) * (m / ‖w.1‖) = 1 := by field_simp [hm.ne', hn.ne']
      rw [h1, Complex.ofReal_one, one_mul]
  right_inv u := by
    apply Subtype.ext
    dsimp only
    by_cases hu : u.1 = 0
    · simp [hu]
    · simp only [hu, ↓reduceIte]
      set m := max |u.1.re| |u.1.im|
      have hm : 0 < m := max_abs_pos_of_ne_zero hu
      have hn : 0 < ‖u.1‖ := norm_pos_iff.mpr hu
      have hc : 0 < ‖u.1‖ / m := div_pos hn hm
      have hne : ((‖u.1‖ / m : ℝ) : ℂ) * u.1 ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hu
      rw [if_neg hne]
      have hnorm : ‖((‖u.1‖ / m : ℝ) : ℂ) * u.1‖ = ‖u.1‖ / m * ‖u.1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      have hmax : max |(((‖u.1‖ / m : ℝ) : ℂ) * u.1).re| |(((‖u.1‖ / m : ℝ) : ℂ) * u.1).im| =
          ‖u.1‖ := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_mul, abs_of_pos hc, ← mul_max_of_nonneg _ _ hc.le, div_mul_cancel₀ _ hm.ne']
      rw [hnorm, hmax, ← mul_assoc, ← Complex.ofReal_mul]
      have h1 : ‖u.1‖ / (‖u.1‖ / m * ‖u.1‖) * (‖u.1‖ / m) = 1 := by field_simp [hm.ne', hn.ne']
      rw [h1, Complex.ofReal_one, one_mul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w.1 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun v hv => ?_⟩
      rw [if_pos hw, dist_zero_right]
      by_cases hv0 : v.1 = 0
      · rw [if_pos hv0, norm_zero]; exact hε
      · rw [if_neg hv0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)]
        have hv' : ‖v.1‖ < ε := by simpa [Subtype.dist_eq, hw, dist_zero_right] using hv
        exact lt_of_le_of_lt (max_abs_le_norm v.1) hv'
    · have hopen : IsOpen {v : UnitSquare | v.1 ≠ 0} := isOpen_ne.preimage continuous_subtype_val
      have hagree : ∀ᶠ v in 𝓝 w,
          (if v.1 = 0 then (0 : ℂ) else ((max |v.1.re| |v.1.im| / ‖v.1‖ : ℝ) : ℂ) * v.1) =
          ((max |v.1.re| |v.1.im| / ‖v.1‖ : ℝ) : ℂ) * v.1 := by
        filter_upwards [hopen.mem_nhds hw] with v hv
        exact if_neg hv
      rw [continuousAt_congr hagree]
      have hmax : Continuous (fun v : UnitSquare => max |v.1.re| |v.1.im|) :=
        (continuous_abs.comp (Complex.continuous_re.comp continuous_subtype_val)).max
          (continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val))
      have hdiv : ContinuousAt (fun v : UnitSquare => max |v.1.re| |v.1.im| / ‖v.1‖) w :=
        hmax.continuousAt.div (continuous_norm.comp continuous_subtype_val).continuousAt
          (norm_ne_zero_iff.mpr hw)
      exact (Complex.continuous_ofReal.continuousAt.comp hdiv).mul continuous_subtype_val.continuousAt
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u.1 = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / 2, by linarith, fun v hv => ?_⟩
      rw [if_pos hu, dist_zero_right]
      by_cases hv0 : v.1 = 0
      · rw [if_pos hv0, norm_zero]; exact hε
      · have hm := max_abs_pos_of_ne_zero hv0
        rw [if_neg hv0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) hm.le)]
        have hv' : ‖v.1‖ < ε / 2 := by simpa [Subtype.dist_eq, hu, dist_zero_right] using hv
        have hle : ‖v.1‖ / max |v.1.re| |v.1.im| ≤ 2 :=
          (div_le_iff₀ hm).mpr (norm_le_two_mul_max_abs v.1)
        nlinarith [norm_nonneg v.1]
    · have hopen : IsOpen {v : closedBall (0 : ℂ) 1 | v.1 ≠ 0} :=
        isOpen_ne.preimage continuous_subtype_val
      have hagree : ∀ᶠ v in 𝓝 u,
          (if v.1 = 0 then (0 : ℂ) else ((‖v.1‖ / max |v.1.re| |v.1.im| : ℝ) : ℂ) * v.1) =
          ((‖v.1‖ / max |v.1.re| |v.1.im| : ℝ) : ℂ) * v.1 := by
        filter_upwards [hopen.mem_nhds hu] with v hv
        exact if_neg hv
      rw [continuousAt_congr hagree]
      have hmax : Continuous (fun v : closedBall (0 : ℂ) 1 => max |v.1.re| |v.1.im|) :=
        (continuous_abs.comp (Complex.continuous_re.comp continuous_subtype_val)).max
          (continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val))
      have hdiv : ContinuousAt (fun v : closedBall (0 : ℂ) 1 => ‖v.1‖ / max |v.1.re| |v.1.im|) u :=
        (continuous_norm.comp continuous_subtype_val).continuousAt.div hmax.continuousAt
          (max_abs_pos_of_ne_zero hu).ne'
      exact (Complex.continuous_ofReal.continuousAt.comp hdiv).mul continuous_subtype_val.continuousAt
private lemma squareToUnitDisk_norm_eq_one_iff (w : UnitSquare) :
    ‖(squareToUnitDisk w : ℂ)‖ = 1 ↔ |w.1.re| = 1 ∨ |w.1.im| = 1 := by
  by_cases hw : w.1 = 0
  · change ‖if w.1 = 0 then (0 : ℂ) else _‖ = 1 ↔ _
    rw [if_pos hw, norm_zero]
    simp [hw]
  · change ‖if w.1 = 0 then (0 : ℂ) else ((max |w.1.re| |w.1.im| / ‖w.1‖ : ℝ) : ℂ) * w.1‖ = 1 ↔ _
    rw [if_neg hw, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
    constructor
    · intro h
      rcases max_choice |w.1.re| |w.1.im| with hm | hm
      · left; linarith
      · right; linarith
    · intro h
      rcases h with h1 | h2
      · exact le_antisymm (max_le w.2.1 w.2.2) (h1 ▸ le_max_left _ _)
      · exact le_antisymm (max_le w.2.1 w.2.2) (h2 ▸ le_max_right _ _)
private abbrev AnnSec (φ₁ φ₂ δ : ℝ) : Set ℂ :=
  {z : ℂ | 1 - δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + δ ∧ z ∈ Complex.slitPlane ∧ φ₁ ≤ Complex.arg z ∧ Complex.arg z ≤ φ₂}
private noncomputable def annSecToSquare {φ₁ φ₂ δ : ℝ}
    (hφ₁ : -Real.pi < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    AnnSec φ₁ φ₂ δ ≃ₜ UnitSquare where
  toFun z := ⟨⟨(2 * Complex.arg z.1 - (φ₁ + φ₂)) / (φ₂ - φ₁), (‖z.1‖ - 1) / δ⟩, by
    refine ⟨?_, ?_⟩
    · rw [abs_le]
      constructor
      · rw [le_div_iff₀ (by linarith)]; linarith [z.2.2.2.2.1]
      · rw [div_le_iff₀ (by linarith)]; linarith [z.2.2.2.2.2]
    · rw [abs_le]
      constructor
      · rw [le_div_iff₀ hδ0]; linarith [z.2.1]
      · rw [div_le_iff₀ hδ0]; linarith [z.2.2.1]⟩
  invFun w := ⟨((1 + δ * w.1.im : ℝ) : ℂ) *
      Complex.exp ((((φ₁ + φ₂) / 2 + (φ₂ - φ₁) / 2 * w.1.re : ℝ) : ℂ) * Complex.I), by
    have hr_lo : 1 - δ ≤ 1 + δ * w.1.im := by nlinarith [(abs_le.mp w.2.2).1]
    have hr_hi : 1 + δ * w.1.im ≤ 1 + δ := by nlinarith [(abs_le.mp w.2.2).2]
    have hr_pos : 0 < 1 + δ * w.1.im := by linarith
    set θ : ℝ := (φ₁ + φ₂) / 2 + (φ₂ - φ₁) / 2 * w.1.re
    have hθ_lo : φ₁ ≤ θ := by dsimp only [θ]; nlinarith [(abs_le.mp w.2.1).1]
    have hθ_hi : θ ≤ φ₂ := by dsimp only [θ]; nlinarith [(abs_le.mp w.2.1).2]
    have hnorm : ‖((1 + δ * w.1.im : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 + δ * w.1.im := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : Complex.arg (((1 + δ * w.1.im : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
      rw [Complex.arg_real_mul _ hr_pos, arg_exp_ofReal_mul_I]
      exact ⟨by linarith, by linarith⟩
    have hne : ((1 + δ * w.1.im : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _)
    have hslit : ((1 + δ * w.1.im : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
      apply mem_slitPlane_of_abs_arg_lt_pi hne
      rw [harg, abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, hslit, ?_, ?_⟩
    · rw [hnorm]; exact hr_lo
    · rw [hnorm]; exact hr_hi
    · rw [harg]; exact hθ_lo
    · rw [harg]; exact hθ_hi⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    have hr : 1 + δ * ((‖z.1‖ - 1) / δ) = ‖z.1‖ := by field_simp [hδ0.ne']; ring
    have hθ : (φ₁ + φ₂) / 2 + (φ₂ - φ₁) / 2 * ((2 * Complex.arg z.1 - (φ₁ + φ₂)) / (φ₂ - φ₁)) =
        Complex.arg z.1 := by
      have hne : φ₂ - φ₁ ≠ 0 := by linarith
      field_simp [hne]; ring
    rw [hr, hθ]
    exact Complex.norm_mul_exp_arg_mul_I z.1
  right_inv w := by
    apply Subtype.ext
    have hr_pos : 0 < 1 + δ * w.1.im := by nlinarith [(abs_le.mp w.2.2).1]
    set θ : ℝ := (φ₁ + φ₂) / 2 + (φ₂ - φ₁) / 2 * w.1.re
    have hθ_lo : φ₁ ≤ θ := by dsimp only [θ]; nlinarith [(abs_le.mp w.2.1).1]
    have hθ_hi : θ ≤ φ₂ := by dsimp only [θ]; nlinarith [(abs_le.mp w.2.1).2]
    have hnorm : ‖((1 + δ * w.1.im : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 + δ * w.1.im := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg : Complex.arg (((1 + δ * w.1.im : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
      rw [Complex.arg_real_mul _ hr_pos, arg_exp_ofReal_mul_I]
      exact ⟨by linarith, by linarith⟩
    apply Complex.ext
    · change (2 * Complex.arg (((1 + δ * w.1.im : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          (φ₁ + φ₂)) / (φ₂ - φ₁) = w.1.re
      rw [harg]
      dsimp only [θ]
      have hne : φ₂ - φ₁ ≠ 0 := by linarith
      field_simp [hne]; ring
    · change (‖((1 + δ * w.1.im : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ - 1) / δ = w.1.im
      rw [hnorm]
      field_simp [hδ0.ne']; ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have harg : Continuous (fun z : AnnSec φ₁ φ₂ δ => Complex.arg z.1) := by
      rw [continuous_iff_continuousAt]
      intro z
      exact (Complex.continuousAt_arg z.2.2.2.1).comp continuous_subtype_val.continuousAt
    have hnorm : Continuous (fun z : AnnSec φ₁ φ₂ δ => ‖z.1‖) :=
      continuous_norm.comp continuous_subtype_val
    have hre : Continuous (fun z : AnnSec φ₁ φ₂ δ => (2 * Complex.arg z.1 - (φ₁ + φ₂)) / (φ₂ - φ₁)) :=
      ((continuous_const.mul harg).sub continuous_const).div_const _
    have him : Continuous (fun z : AnnSec φ₁ φ₂ δ => (‖z.1‖ - 1) / δ) :=
      (hnorm.sub continuous_const).div_const _
    exact continuous_mkC hre him
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous (fun w : UnitSquare => w.1.re) :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous (fun w : UnitSquare => w.1.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    have hr : Continuous (fun w : UnitSquare => ((1 + δ * w.1.im : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul him))
    have hθ : Continuous (fun w : UnitSquare => (((φ₁ + φ₂) / 2 + (φ₂ - φ₁) / 2 * w.1.re : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul hre))
    exact hr.mul (Complex.continuous_exp.comp (hθ.mul continuous_const))
private noncomputable def polylineC {k : ℕ} (q : Fin (k + 2) → ℂ)
    (t : unitInterval) : ℂ :=
  let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  let j : ℕ := min k ⌊s⌋₊
  let r : ℝ := s - (j : ℝ)
  (1 - r) • q ⟨j, by omega⟩ + r • q ⟨j + 1, by omega⟩
private lemma polylineC_zero {k : ℕ} (q : Fin (k + 2) → ℂ) :
    polylineC q 0 = q 0 := by
  unfold polylineC
  simp
private lemma polylineC_one {k : ℕ} (q : Fin (k + 2) → ℂ) :
    polylineC q 1 = q (Fin.last (k + 1)) := by
  unfold polylineC
  have hfl : ⌊((k + 1 : ℕ) : ℝ)⌋₊ = k + 1 := Nat.floor_natCast (k + 1)
  have hmin : min k (k + 1) = k := Nat.min_eq_left (Nat.le_succ k)
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  simp only [h1, one_mul, hfl, hmin]
  have hr : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  rw [hr]
  simp [Fin.last]
private lemma polylineC_eq_on_piece {k : ℕ} (q : Fin (k + 2) → ℂ)
    (j : ℕ) (hj : j ≤ k) {t : unitInterval}
    (hlo : (j : ℝ) ≤ t.1 * ((k + 1 : ℕ) : ℝ))
    (hhi : t.1 * ((k + 1 : ℕ) : ℝ) ≤ (j + 1 : ℝ)) :
    polylineC q t =
      (1 - (t.1 * ((k + 1 : ℕ) : ℝ) - (j : ℝ))) • q ⟨j, by omega⟩ +
        (t.1 * ((k + 1 : ℕ) : ℝ) - (j : ℝ)) • q ⟨j + 1, by omega⟩ := by
  set s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ) with hs_def
  have hs0 : 0 ≤ s := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  by_cases hlt : s < (j + 1 : ℝ)
  · have hfl : ⌊s⌋₊ = j := by
      rw [Nat.floor_eq_iff hs0]
      exact ⟨hlo, hlt⟩
    have hmin : min k ⌊s⌋₊ = j := by rw [hfl]; exact Nat.min_eq_right hj
    unfold polylineC
    simp only [← hs_def, hmin]
  · have heq : s = ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hfl : ⌊s⌋₊ = j + 1 := by rw [heq]; exact Nat.floor_natCast (j + 1)
    unfold polylineC
    by_cases hjk : j = k
    · subst hjk
      have hmin : min j ⌊s⌋₊ = j := by rw [hfl]; exact Nat.min_eq_left (Nat.le_succ j)
      simp only [← hs_def, hmin]
    · have hlt_k : j + 1 ≤ k := by omega
      have hmin : min k ⌊s⌋₊ = j + 1 := by rw [hfl]; exact Nat.min_eq_right hlt_k
      simp only [← hs_def, hmin]
      have hr1 : s - ((j + 1 : ℕ) : ℝ) = 0 := by rw [heq]; ring
      have hr2 : s - (j : ℝ) = 1 := by rw [heq]; push_cast; ring
      rw [hr1, hr2]
      simp
private lemma continuous_polylineC {k : ℕ} (q : Fin (k + 2) → ℂ) :
    Continuous (polylineC q) := by
  let S : Fin (k + 1) → Set unitInterval := fun j =>
    {t : unitInterval | (j.1 : ℝ) ≤ t.1 * ((k + 1 : ℕ) : ℝ) ∧
      t.1 * ((k + 1 : ℕ) : ℝ) ≤ (j.1 + 1 : ℝ)}
  let piece : Fin (k + 1) → unitInterval → ℂ := fun j t =>
    (1 - (t.1 * ((k + 1 : ℕ) : ℝ) - (j.1 : ℝ))) • q ⟨j.1, by omega⟩ +
      (t.1 * ((k + 1 : ℕ) : ℝ) - (j.1 : ℝ)) • q ⟨j.1 + 1, by omega⟩
  have hS_closed : ∀ j : Fin (k + 1), IsClosed (S j) := fun j =>
    (isClosed_le continuous_const (continuous_subtype_val.mul continuous_const)).inter
      (isClosed_le (continuous_subtype_val.mul continuous_const) continuous_const)
  have hpiece_cont : ∀ j : Fin (k + 1), Continuous (piece j) := fun j =>
    ((continuous_const.sub ((continuous_subtype_val.mul continuous_const).sub continuous_const)).smul
      continuous_const).add
    (((continuous_subtype_val.mul continuous_const).sub continuous_const).smul continuous_const)
  have hcov : ∀ t : unitInterval, ∃ j : Fin (k + 1), t ∈ S j := by
    intro t
    set s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
    have hs0 : 0 ≤ s := mul_nonneg t.2.1 (Nat.cast_nonneg _)
    have hs1 : s ≤ ((k + 1 : ℕ) : ℝ) := by
      calc s ≤ 1 * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg _)
        _ = ((k + 1 : ℕ) : ℝ) := one_mul _
    refine ⟨⟨min k ⌊s⌋₊, by omega⟩, ?_, ?_⟩
    · exact le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le hs0)
    · show s ≤ ((min k ⌊s⌋₊ : ℕ) : ℝ) + 1
      by_cases hfk : ⌊s⌋₊ ≤ k
      · rw [Nat.min_eq_right hfk]; exact (Nat.lt_floor_add_one s).le
      · push Not at hfk; rw [Nat.min_eq_left (by omega : k ≤ ⌊s⌋₊)]; simpa using hs1
  rw [continuous_iff_isClosed]
  intro F hF
  have hpre : polylineC q ⁻¹' F = ⋃ j : Fin (k + 1), S j ∩ piece j ⁻¹' F := by
    ext t
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro ht
      obtain ⟨j, hj⟩ := hcov t
      refine ⟨j, hj, ?_⟩
      dsimp only [piece]
      rwa [← polylineC_eq_on_piece q j.1 (by omega) hj.1 hj.2]
    · rintro ⟨j, hj, hpt⟩
      dsimp only [piece] at hpt
      rwa [polylineC_eq_on_piece q j.1 (by omega) hj.1 hj.2]
  rw [hpre]
  exact isClosed_iUnion_of_finite fun j => (hS_closed j).inter (hF.preimage (hpiece_cont j))
private lemma range_polylineC {k : ℕ} (q : Fin (k + 2) → ℂ) :
    Set.range (polylineC q) = ⋃ j : Fin (k + 1), segment ℝ (q j.castSucc) (q j.succ) := by
  ext z
  simp only [mem_range, mem_iUnion]
  constructor
  · rintro ⟨t, rfl⟩
    set s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
    have hs0 : 0 ≤ s := mul_nonneg t.2.1 (Nat.cast_nonneg _)
    have hs1 : s ≤ ((k + 1 : ℕ) : ℝ) := by
      calc s ≤ 1 * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg _)
        _ = ((k + 1 : ℕ) : ℝ) := one_mul _
    let j : Fin (k + 1) := ⟨min k ⌊s⌋₊, by omega⟩
    have hlo : (j.1 : ℝ) ≤ s :=
      le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le hs0)
    have hhi : s ≤ (j.1 + 1 : ℝ) := by
      dsimp only [j]
      by_cases hfk : ⌊s⌋₊ ≤ k
      · rw [Nat.min_eq_right hfk]; exact (Nat.lt_floor_add_one s).le
      · push Not at hfk; rw [Nat.min_eq_left (by omega : k ≤ ⌊s⌋₊)]; simpa using hs1
    refine ⟨j, ?_⟩
    rw [polylineC_eq_on_piece q j.1 (by omega) hlo hhi]
    exact ⟨1 - (s - j.1), s - j.1, by linarith, by linarith, by ring, rfl⟩
  · rintro ⟨j, a, b, ha, hb, hab, rfl⟩
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    let t : unitInterval := ⟨((j.1 : ℝ) + b) / ((k + 1 : ℕ) : ℝ),
      div_nonneg (by positivity) hpos.le,
      (div_le_one hpos).mpr (by
        have hj1 : (j.1 : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt j.2)
        linarith)⟩
    refine ⟨t, ?_⟩
    have hst : t.1 * ((k + 1 : ℕ) : ℝ) = (j.1 : ℝ) + b := div_mul_cancel₀ _ hpos.ne'
    rw [polylineC_eq_on_piece q j.1 (by omega) (by linarith) (by linarith), hst]
    have h1 : 1 - ((j.1 : ℝ) + b - (j.1 : ℝ)) = a := by linarith
    have h2 : (j.1 : ℝ) + b - (j.1 : ℝ) = b := by ring
    rw [h1, h2]
    rfl
private noncomputable def revPolyline {k : ℕ} (q : Fin (k + 2) → ℂ) : Fin (k + 2) → ℂ :=
  fun i => q i.rev
private lemma polylineC_rev {k : ℕ} (q : Fin (k + 2) → ℂ) (t : unitInterval) :
    polylineC (revPolyline q) t = polylineC q (unitInterval.symm t) := by
  set s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
  have hs0 : 0 ≤ s := mul_nonneg t.2.1 (Nat.cast_nonneg _)
  have hs1 : s ≤ ((k + 1 : ℕ) : ℝ) := by
    calc s ≤ 1 * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) := one_mul _
  let j : ℕ := min k ⌊s⌋₊
  have hj : j ≤ k := Nat.min_le_left _ _
  have hlo : (j : ℝ) ≤ s :=
    le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le hs0)
  have hhi : s ≤ (j + 1 : ℝ) := by
    by_cases hfk : ⌊s⌋₊ ≤ k
    · dsimp only [j]; rw [Nat.min_eq_right hfk]; exact (Nat.lt_floor_add_one s).le
    · push Not at hfk; dsimp only [j]; rw [Nat.min_eq_left (by omega : k ≤ ⌊s⌋₊)]; simpa using hs1
  have h1 := polylineC_eq_on_piece (revPolyline q) j hj hlo hhi
  set s' : ℝ := (unitInterval.symm t).1 * ((k + 1 : ℕ) : ℝ)
  have hs'_eq : s' = ((k + 1 : ℕ) : ℝ) - s := by
    change (1 - t.1) * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - t.1 * ((k + 1 : ℕ) : ℝ)
    ring
  have hj' : k - j ≤ k := Nat.sub_le k j
  have hlo' : ((k - j : ℕ) : ℝ) ≤ s' := by
    rw [hs'_eq, Nat.cast_sub hj]
    push_cast; linarith
  have hhi' : s' ≤ ((k - j : ℕ) + 1 : ℝ) := by
    rw [hs'_eq, Nat.cast_sub hj]
    push_cast; linarith
  have h2 := polylineC_eq_on_piece q (k - j) hj' hlo' hhi'
  rw [h1, h2]
  have hidx1 : (⟨j, by omega⟩ : Fin (k + 2)).rev = ⟨k - j + 1, by omega⟩ := by
    ext; simp [Fin.rev]; omega
  have hidx2 : (⟨j + 1, by omega⟩ : Fin (k + 2)).rev = ⟨k - j, by omega⟩ := by
    ext; simp [Fin.rev]
  dsimp only [revPolyline]
  rw [hidx1, hidx2]
  have hr1 : 1 - (s' - ((k - j : ℕ) : ℝ)) = s - (j : ℝ) := by
    rw [hs'_eq, Nat.cast_sub hj]; push_cast; ring
  have hr2 : s' - ((k - j : ℕ) : ℝ) = 1 - (s - (j : ℝ)) := by
    rw [hs'_eq, Nat.cast_sub hj]; push_cast; ring
  rw [hr1, hr2, add_comm]
private lemma injective_polylineC_rev {k : ℕ} {q : Fin (k + 2) → ℂ}
    (hq : Function.Injective (polylineC q)) :
    Function.Injective (polylineC (revPolyline q)) := by
  intro s t h
  rw [polylineC_rev, polylineC_rev] at h
  have h1 := hq h
  simpa using congrArg unitInterval.symm h1
private lemma truncate_polylineC_left {k : ℕ} (q : Fin (k + 2) → ℂ)
    (hq : Function.Injective (polylineC q)) (t₀ : unitInterval) (ht₀ : 0 < t₀.1) :
    ∃ (k' : ℕ) (q' : Fin (k' + 2) → ℂ),
      q' 0 = q 0 ∧
      q' (Fin.last (k' + 1)) = polylineC q t₀ ∧
      Function.Injective (polylineC q') ∧
      Set.range (polylineC q') = polylineC q '' {t : unitInterval | t.1 ≤ t₀.1} := by
  set s₀ : ℝ := t₀.1 * ((k + 1 : ℕ) : ℝ)
  have hs₀_pos : 0 < s₀ := mul_pos ht₀ (by positivity)
  have hs₀_le : s₀ ≤ ((k + 1 : ℕ) : ℝ) := by
    calc s₀ ≤ 1 * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right t₀.2.2 (Nat.cast_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) := one_mul _
  have hceil_pos : 1 ≤ ⌈s₀⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs₀_pos).ne'
  have hceil_le : ⌈s₀⌉₊ ≤ k + 1 := Nat.ceil_le.mpr hs₀_le
  set m : ℕ := ⌈s₀⌉₊ - 1
  have hm_le : m ≤ k := by omega
  have hm_lt : (m : ℝ) < s₀ := by
    by_contra h
    push Not at h
    have := Nat.ceil_le.mpr h
    omega
  have hs₀_le_m1 : s₀ ≤ (m + 1 : ℝ) := by
    have h1 : ⌈s₀⌉₊ = m + 1 := by omega
    calc s₀ ≤ (⌈s₀⌉₊ : ℝ) := Nat.le_ceil s₀
      _ = ((m + 1 : ℕ) : ℝ) := by rw [h1]
      _ = (m + 1 : ℝ) := by push_cast; ring
  let q' : Fin (m + 2) → ℂ := fun i =>
    if h : i.1 ≤ m then q ⟨i.1, by omega⟩ else polylineC q t₀
  have hq'0 : q' 0 = q 0 := by simp [q']
  have hq'last : q' (Fin.last (m + 1)) = polylineC q t₀ := by
    dsimp only [q']; rw [dif_neg (by simp [Fin.last])]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let τ_val : ℝ → ℝ := fun u =>
    let x := u * ((m + 1 : ℕ) : ℝ)
    if x ≤ (m : ℝ) then x / ((k + 1 : ℕ) : ℝ)
    else ((m : ℝ) + (x - (m : ℝ)) * (s₀ - (m : ℝ))) / ((k + 1 : ℕ) : ℝ)
  have hτ_mem : ∀ u : unitInterval, τ_val u.1 ∈ Set.Icc (0 : ℝ) t₀.1 := by
    intro u
    dsimp only [τ_val]
    set x := u.1 * ((m + 1 : ℕ) : ℝ)
    have hx0 : 0 ≤ x := mul_nonneg u.2.1 hm1_pos.le
    have hx1 : x ≤ (m + 1 : ℝ) := by
      calc x ≤ 1 * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right u.2.2 hm1_pos.le
        _ = (m + 1 : ℝ) := by push_cast; ring
    split_ifs with hxm
    · refine ⟨div_nonneg hx0 hk1_pos.le, ?_⟩
      rw [div_le_iff₀ hk1_pos]
      exact le_trans hxm hm_lt.le
    · push Not at hxm
      refine ⟨div_nonneg (by nlinarith) hk1_pos.le, ?_⟩
      rw [div_le_iff₀ hk1_pos]
      change (m : ℝ) + (x - (m : ℝ)) * (s₀ - (m : ℝ)) ≤ s₀
      nlinarith
  let τ : unitInterval → unitInterval := fun u =>
    ⟨τ_val u.1, (hτ_mem u).1, le_trans (hτ_mem u).2 t₀.2.2⟩
  have hτ_inj : Function.Injective τ := by
    intro u v huv
    have hval : τ_val u.1 = τ_val v.1 := congrArg Subtype.val huv
    dsimp only [τ_val] at hval
    set xu := u.1 * ((m + 1 : ℕ) : ℝ)
    set xv := v.1 * ((m + 1 : ℕ) : ℝ)
    have hsm : 0 < s₀ - (m : ℝ) := by linarith
    have hxeq : xu = xv := by
      split_ifs at hval with h1 h2 h2
      · exact (div_left_inj' hk1_pos.ne').mp hval
      · exfalso
        have h3 := (div_left_inj' hk1_pos.ne').mp hval
        push Not at h2
        nlinarith
      · exfalso
        have h3 := (div_left_inj' hk1_pos.ne').mp hval
        push Not at h1
        nlinarith
      · have h3 := (div_left_inj' hk1_pos.ne').mp hval
        push Not at h1 h2
        nlinarith
    exact Subtype.ext (mul_right_cancel₀ hm1_pos.ne' hxeq)
  have hτ_surj : ∀ t : unitInterval, t.1 ≤ t₀.1 → ∃ u : unitInterval, τ u = t := by
    intro t ht
    set s := t.1 * ((k + 1 : ℕ) : ℝ)
    have hs0 : 0 ≤ s := mul_nonneg t.2.1 hk1_pos.le
    have hst : s ≤ s₀ := mul_le_mul_of_nonneg_right ht hk1_pos.le
    by_cases hsm : s ≤ (m : ℝ)
    · let u : unitInterval := ⟨s / ((m + 1 : ℕ) : ℝ),
        div_nonneg hs0 hm1_pos.le,
        (div_le_one hm1_pos).mpr (by push_cast; linarith)⟩
      refine ⟨u, Subtype.ext ?_⟩
      change τ_val (s / ((m + 1 : ℕ) : ℝ)) = t.1
      dsimp only [τ_val]
      rw [div_mul_cancel₀ _ hm1_pos.ne', if_pos hsm]
      exact mul_div_cancel_right₀ _ hk1_pos.ne'
    · push Not at hsm
      have hdiff : 0 < s₀ - (m : ℝ) := by linarith
      set x := (m : ℝ) + (s - (m : ℝ)) / (s₀ - (m : ℝ))
      have hx_gt : (m : ℝ) < x := by
        dsimp only [x]; linarith [div_pos (by linarith : 0 < s - m) hdiff]
      have hx_le : x ≤ ((m + 1 : ℕ) : ℝ) := by
        dsimp only [x]
        have h1 : (s - (m : ℝ)) / (s₀ - (m : ℝ)) ≤ 1 := (div_le_one hdiff).mpr (by linarith)
        push_cast; linarith
      let u : unitInterval := ⟨x / ((m + 1 : ℕ) : ℝ),
        div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) hm1_pos.le,
        (div_le_one hm1_pos).mpr hx_le⟩
      refine ⟨u, Subtype.ext ?_⟩
      change τ_val (x / ((m + 1 : ℕ) : ℝ)) = t.1
      dsimp only [τ_val]
      rw [div_mul_cancel₀ _ hm1_pos.ne', if_neg (not_le.mpr hx_gt)]
      dsimp only [x]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hdiff.ne', add_sub_cancel]
      exact mul_div_cancel_right₀ _ hk1_pos.ne'
  have hcomp : ∀ u : unitInterval, polylineC q' u = polylineC q (τ u) := by
    intro u
    set x := u.1 * ((m + 1 : ℕ) : ℝ)
    have hx0 : 0 ≤ x := mul_nonneg u.2.1 hm1_pos.le
    have hx1 : x ≤ (m + 1 : ℝ) := by
      calc x ≤ 1 * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right u.2.2 hm1_pos.le
        _ = (m + 1 : ℝ) := by push_cast; ring
    by_cases hxm : x ≤ (m : ℝ)
    ·
      by_cases hm0 : m = 0
      · have hx_zero : x = 0 := by rw [hm0] at hxm; simp at hxm; linarith
        have hu0 : u = 0 := Subtype.ext (by
          have : u.1 * ((m + 1 : ℕ) : ℝ) = 0 := hx_zero
          exact (mul_eq_zero.mp this).resolve_right hm1_pos.ne')
        have hτ0 : τ u = 0 := Subtype.ext (by
          rw [hu0]; simp [τ, τ_val, hm0])
        rw [hτ0, hu0, polylineC_zero, polylineC_zero, hq'0]
      ·
        let j : ℕ := min (m - 1) ⌊x⌋₊
        have hj_lt : j < m := lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
        have hj_lo : (j : ℝ) ≤ x :=
          le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le hx0)
        have hj_hi : x ≤ (j + 1 : ℝ) := by
          by_cases hfx : ⌊x⌋₊ ≤ m - 1
          · dsimp only [j]; rw [Nat.min_eq_right hfx]; exact (Nat.lt_floor_add_one x).le
          · push Not at hfx
            dsimp only [j]; rw [Nat.min_eq_left (by omega : m - 1 ≤ ⌊x⌋₊)]
            have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
            linarith
        have hτx : (τ u).1 * ((k + 1 : ℕ) : ℝ) = x := by
          change τ_val u.1 * ((k + 1 : ℕ) : ℝ) = x
          dsimp only [τ_val]
          rw [if_pos hxm, div_mul_cancel₀ _ hk1_pos.ne']
        rw [polylineC_eq_on_piece q' j (by omega) hj_lo hj_hi,
            polylineC_eq_on_piece q j (by omega) (hτx ▸ hj_lo) (hτx ▸ hj_hi), hτx]
        dsimp only [q']
        rw [dif_pos (by omega), dif_pos (by omega)]
    · push Not at hxm
      have hτx : (τ u).1 * ((k + 1 : ℕ) : ℝ) = (m : ℝ) + (x - (m : ℝ)) * (s₀ - (m : ℝ)) := by
        change τ_val u.1 * ((k + 1 : ℕ) : ℝ) = _
        dsimp only [τ_val]
        rw [if_neg (not_le.mpr hxm), div_mul_cancel₀ _ hk1_pos.ne']
      rw [polylineC_eq_on_piece q' m le_rfl hxm.le hx1]
      rw [polylineC_eq_on_piece q m hm_le (by rw [hτx]; nlinarith) (by rw [hτx]; nlinarith)]
      dsimp only [q']
      rw [dif_pos le_rfl, dif_neg (by omega)]
      rw [polylineC_eq_on_piece q m hm_le hm_lt.le hs₀_le_m1, hτx]
      set r : ℝ := x - (m : ℝ)
      set a : ℝ := s₀ - (m : ℝ)
      have h1 : (m : ℝ) + r * a - (m : ℝ) = r * a := by ring
      rw [h1]
      rw [smul_add, smul_smul, smul_smul]
      rw [← add_assoc, ← add_smul]
      congr 2
      ring
  refine ⟨m, q', hq'0, hq'last, ?_, ?_⟩
  · intro u v h
    rw [hcomp, hcomp] at h
    exact hτ_inj (hq h)
  · ext z
    simp only [mem_range, mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨τ u, (hτ_mem u).2, (hcomp u).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, rfl⟩ := hτ_surj t ht
      exact ⟨u, hcomp u⟩
private lemma truncate_polylineC_right {k : ℕ} (q : Fin (k + 2) → ℂ)
    (hq : Function.Injective (polylineC q)) (t₀ : unitInterval) (ht₀ : t₀.1 < 1) :
    ∃ (k' : ℕ) (q' : Fin (k' + 2) → ℂ),
      q' 0 = polylineC q t₀ ∧
      q' (Fin.last (k' + 1)) = q (Fin.last (k + 1)) ∧
      Function.Injective (polylineC q') ∧
      Set.range (polylineC q') = polylineC q '' {t : unitInterval | t₀.1 ≤ t.1} := by
  have hs_pos : 0 < (unitInterval.symm t₀).1 := by
    change 0 < 1 - t₀.1; linarith
  obtain ⟨k', q', hq'0, hq'1, hq'_inj, hq'_range⟩ :=
    truncate_polylineC_left (revPolyline q) (injective_polylineC_rev hq) (unitInterval.symm t₀) hs_pos
  refine ⟨k', revPolyline q', ?_, ?_, injective_polylineC_rev hq'_inj, ?_⟩
  · dsimp only [revPolyline]
    have hrev : (0 : Fin (k' + 2)).rev = Fin.last (k' + 1) := by ext; simp [Fin.rev, Fin.last]
    rw [hrev, hq'1, polylineC_rev]
    simp
  · dsimp only [revPolyline]
    have hrev : (Fin.last (k' + 1) : Fin (k' + 2)).rev = 0 := by ext; simp [Fin.rev, Fin.last]
    have hrev0 : (0 : Fin (k + 2)).rev = Fin.last (k + 1) := by ext; simp [Fin.rev, Fin.last]
    rw [hrev, hq'0]
    dsimp only [revPolyline]
    rw [hrev0]
  · ext z
    simp only [mem_range, mem_image, mem_setOf_eq]
    constructor
    · rintro ⟨u, rfl⟩
      rw [polylineC_rev]
      have hmem : polylineC q' (unitInterval.symm u) ∈ Set.range (polylineC q') := mem_range_self _
      rw [hq'_range] at hmem
      obtain ⟨s, hs, hseq⟩ := hmem
      refine ⟨unitInterval.symm s, ?_, ?_⟩
      · change t₀.1 ≤ 1 - s.1
        have : s.1 ≤ 1 - t₀.1 := hs
        linarith
      · rw [← hseq, polylineC_rev]
    · rintro ⟨t, ht, rfl⟩
      have hmem : polylineC (revPolyline q) (unitInterval.symm t) ∈
          polylineC (revPolyline q) '' {s : unitInterval | s.1 ≤ (unitInterval.symm t₀).1} := by
        refine ⟨unitInterval.symm t, ?_, rfl⟩
        change 1 - t.1 ≤ 1 - t₀.1; linarith
      rw [← hq'_range] at hmem
      obtain ⟨u, hu⟩ := hmem
      refine ⟨unitInterval.symm u, ?_⟩
      rw [polylineC_rev, unitInterval.symm_symm, hu, polylineC_rev, unitInterval.symm_symm]
private lemma snocC_castSucc {n : ℕ} (q : Fin n → ℂ) (z : ℂ) (i : Fin n) :
    Fin.snoc (α := fun _ => ℂ) q z i.castSucc = q i :=
  Fin.snoc_castSucc (α := fun _ => ℂ) z q i
private lemma snocC_last {n : ℕ} (q : Fin n → ℂ) (z : ℂ) :
    Fin.snoc (α := fun _ => ℂ) q z (Fin.last n) = z :=
  Fin.snoc_last (α := fun _ => ℂ) z q
private lemma isClosed_segment_C (a b : ℂ) : IsClosed (segment ℝ a b) := by
  have heq : segment ℝ a b = (fun t : unitInterval => (1 - t.1) • a + t.1 • b) '' univ := by
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      refine ⟨⟨v, hv, by linarith⟩, ?_⟩
      change (1 - v) • a + v • b = u • a + v • b
      rw [show 1 - v = u by linarith]
    · rintro ⟨t, rfl⟩
      exact ⟨1 - t.1, t.1, by linarith [t.2.2], t.2.1, by ring, rfl⟩
  rw [heq]
  exact (isCompact_univ.image (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const))).isClosed
private lemma append_seg_polylineC {k : ℕ} (q : Fin (k + 2) → ℂ)
    (hq : Function.Injective (polylineC q)) (z : ℂ)
    (hne : z ≠ q (Fin.last (k + 1)))
    (hdisj : ∀ x ∈ Set.range (polylineC q), x ∈ segment ℝ (q (Fin.last (k + 1))) z →
      x = q (Fin.last (k + 1))) :
    let q' : Fin (k + 3) → ℂ := Fin.snoc q z
    q' 0 = q 0 ∧
    q' (Fin.last (k + 2)) = z ∧
    Function.Injective (polylineC q') ∧
    Set.range (polylineC q') = Set.range (polylineC q) ∪ segment ℝ (q (Fin.last (k + 1))) z := by
  intro q'
  have hq'0 : q' 0 = q 0 := snocC_castSucc q z 0
  have hq'last : q' (Fin.last (k + 2)) = z := snocC_last q z
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hq'_le : ∀ (t : unitInterval) (ht : t.1 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
      polylineC q' t = polylineC q ⟨t.1 * ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ),
        div_nonneg (mul_nonneg t.2.1 hk2.le) hk1.le, (div_le_one hk1).mpr ht⟩ := by
    intro t ht
    set s := t.1 * ((k + 2 : ℕ) : ℝ)
    have hs0 : 0 ≤ s := mul_nonneg t.2.1 hk2.le
    let j : ℕ := min k ⌊s⌋₊
    have hj : j ≤ k := Nat.min_le_left _ _
    have hlo : (j : ℝ) ≤ s := le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) (Nat.floor_le hs0)
    have hhi : s ≤ (j + 1 : ℝ) := by
      by_cases hfk : ⌊s⌋₊ ≤ k
      · dsimp only [j]; rw [Nat.min_eq_right hfk]; exact (Nat.lt_floor_add_one s).le
      · push Not at hfk; dsimp only [j]; rw [Nat.min_eq_left (by omega : k ≤ ⌊s⌋₊)]; simpa using ht
    have hs_eq : (s / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) = s := div_mul_cancel₀ s hk1.ne'
    rw [polylineC_eq_on_piece q' j (by omega) hlo hhi,
        polylineC_eq_on_piece q j hj (by change _ ≤ s / _ * _; rw [hs_eq]; exact hlo)
          (by change s / _ * _ ≤ _; rw [hs_eq]; exact hhi)]
    have hsub1 : q' ⟨j, by omega⟩ = q ⟨j, by omega⟩ := snocC_castSucc q z ⟨j, by omega⟩
    have hsub2 : q' ⟨j + 1, by omega⟩ = q ⟨j + 1, by omega⟩ := snocC_castSucc q z ⟨j + 1, by omega⟩
    rw [hsub1, hsub2]
    change (1 - (s - (j : ℝ))) • _ + (s - (j : ℝ)) • _ =
      (1 - (s / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) - (j : ℝ))) • _ + _
    rw [hs_eq]
  have hq'_ge : ∀ t : unitInterval, ((k + 1 : ℕ) : ℝ) ≤ t.1 * ((k + 2 : ℕ) : ℝ) →
      polylineC q' t = (1 - (t.1 * ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ))) • q (Fin.last (k + 1)) +
        (t.1 * ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) • z := by
    intro t ht
    have hhi : t.1 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) + 1 : ℝ) := by
      calc t.1 * ((k + 2 : ℕ) : ℝ) ≤ 1 * ((k + 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right t.2.2 hk2.le
        _ = ((k + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
    rw [polylineC_eq_on_piece q' (k + 1) le_rfl ht hhi]
    have h1 : q' ⟨k + 1, by omega⟩ = q (Fin.last (k + 1)) := snocC_castSucc q z (Fin.last (k + 1))
    have h2 : q' ⟨k + 1 + 1, by omega⟩ = z := snocC_last q z
    rw [h1, h2]
  have hinj : Function.Injective (polylineC q') := by
    intro s t hst
    by_cases hs : s.1 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
    · by_cases ht : t.1 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
      · rw [hq'_le s hs, hq'_le t ht] at hst
        have heq := congrArg Subtype.val (hq hst)
        dsimp only at heq
        have h1 := (div_left_inj' hk1.ne').mp heq
        exact Subtype.ext (mul_right_cancel₀ hk2.ne' h1)
      · push Not at ht
        rw [hq'_le s hs, hq'_ge t ht.le] at hst
        set r := t.1 * ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)
        have hr0 : 0 < r := by dsimp only [r]; linarith
        have hr1 : r ≤ 1 := by
          dsimp only [r]
          have : t.1 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            simpa using mul_le_mul_of_nonneg_right t.2.2 hk2.le
          push_cast at this ⊢; linarith
        have hmem_seg : (1 - r) • q (Fin.last (k + 1)) + r • z ∈
            segment ℝ (q (Fin.last (k + 1))) z := ⟨1 - r, r, by linarith, hr0.le, by ring, rfl⟩
        have hmem_q : (1 - r) • q (Fin.last (k + 1)) + r • z ∈ Set.range (polylineC q) :=
          ⟨_, hst⟩
        have heq_end := hdisj _ hmem_q hmem_seg
        have hdiff : r • (z - q (Fin.last (k + 1))) = 0 := by
          rw [smul_sub]
          have hsub : (1 - r) • q (Fin.last (k + 1)) + r • z - q (Fin.last (k + 1)) = 0 :=
            sub_eq_zero.mpr heq_end
          rw [sub_smul, one_smul] at hsub
          abel_nf at hsub ⊢
          exact hsub
        rcases smul_eq_zero.mp hdiff with hrzero | hzeq
        · linarith
        · exact absurd (sub_eq_zero.mp hzeq) hne
    · push Not at hs
      by_cases ht : t.1 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
      · rw [hq'_ge s hs.le, hq'_le t ht] at hst
        set r := s.1 * ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)
        have hr0 : 0 < r := by dsimp only [r]; linarith
        have hr1 : r ≤ 1 := by
          dsimp only [r]
          have : s.1 * ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            simpa using mul_le_mul_of_nonneg_right s.2.2 hk2.le
          push_cast at this ⊢; linarith
        have hmem_seg : (1 - r) • q (Fin.last (k + 1)) + r • z ∈
            segment ℝ (q (Fin.last (k + 1))) z := ⟨1 - r, r, by linarith, hr0.le, by ring, rfl⟩
        have hmem_q : (1 - r) • q (Fin.last (k + 1)) + r • z ∈ Set.range (polylineC q) :=
          ⟨_, hst.symm⟩
        have heq_end := hdisj _ hmem_q hmem_seg
        have hdiff : r • (z - q (Fin.last (k + 1))) = 0 := by
          rw [smul_sub]
          have hsub : (1 - r) • q (Fin.last (k + 1)) + r • z - q (Fin.last (k + 1)) = 0 :=
            sub_eq_zero.mpr heq_end
          rw [sub_smul, one_smul] at hsub
          abel_nf at hsub ⊢
          exact hsub
        rcases smul_eq_zero.mp hdiff with hrzero | hzeq
        · linarith
        · exact absurd (sub_eq_zero.mp hzeq) hne
      · push Not at ht
        rw [hq'_ge s hs.le, hq'_ge t ht.le] at hst
        set rs := s.1 * ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)
        set rt := t.1 * ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)
        have hdiff : (rs - rt) • (z - q (Fin.last (k + 1))) = 0 := by
          have hsub : ((1 - rs) • q (Fin.last (k + 1)) + rs • z) -
              ((1 - rt) • q (Fin.last (k + 1)) + rt • z) = 0 := sub_eq_zero.mpr hst
          rw [← hsub]; module
        rcases smul_eq_zero.mp hdiff with hreq | hzeq
        · have hrs_eq : rs = rt := sub_eq_zero.mp hreq
          dsimp only [rs, rt] at hrs_eq
          exact Subtype.ext (mul_right_cancel₀ hk2.ne' (by linarith))
        · exact absurd (sub_eq_zero.mp hzeq) hne
  refine ⟨hq'0, hq'last, hinj, ?_⟩
  rw [range_polylineC, range_polylineC]
  ext w
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.lastCases with
    | last =>
      right
      have h1 : q' (Fin.last (k + 1)).castSucc = q (Fin.last (k + 1)) := snocC_castSucc q z _
      have h2 : q' (Fin.last (k + 1)).succ = z := snocC_last q z
      rwa [h1, h2] at hj
    | cast j =>
      left
      refine ⟨j, ?_⟩
      have h1 : q' j.castSucc.castSucc = q j.castSucc := snocC_castSucc q z _
      have h2 : q' j.castSucc.succ = q j.succ := by
        rw [← Fin.castSucc_succ]; exact snocC_castSucc q z _
      rwa [h1, h2] at hj
  · rintro (⟨j, hj⟩ | hseg)
    · refine ⟨j.castSucc, ?_⟩
      have h1 : q' j.castSucc.castSucc = q j.castSucc := snocC_castSucc q z _
      have h2 : q' j.castSucc.succ = q j.succ := by
        rw [← Fin.castSucc_succ]; exact snocC_castSucc q z _
      rwa [h1, h2]
    · refine ⟨Fin.last (k + 1), ?_⟩
      have h1 : q' (Fin.last (k + 1)).castSucc = q (Fin.last (k + 1)) := snocC_castSucc q z _
      have h2 : q' (Fin.last (k + 1)).succ = z := snocC_last q z
      rwa [h1, h2]
private lemma prepend_seg_polylineC {k : ℕ} (q : Fin (k + 2) → ℂ)
    (hq : Function.Injective (polylineC q)) (z : ℂ)
    (hne : z ≠ q 0)
    (hdisj : ∀ x ∈ Set.range (polylineC q), x ∈ segment ℝ z (q 0) → x = q 0) :
    ∃ (q' : Fin (k + 3) → ℂ),
      q' 0 = z ∧
      q' (Fin.last (k + 2)) = q (Fin.last (k + 1)) ∧
      Function.Injective (polylineC q') ∧
      Set.range (polylineC q') = segment ℝ z (q 0) ∪ Set.range (polylineC q) := by
  have hrev_last : revPolyline q (Fin.last (k + 1)) = q 0 := by
    dsimp only [revPolyline]
    have : (Fin.last (k + 1) : Fin (k + 2)).rev = 0 := by ext; simp [Fin.rev, Fin.last]
    rw [this]
  have hrev_range : Set.range (polylineC (revPolyline q)) = Set.range (polylineC q) := by
    ext x
    simp only [mem_range]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, (polylineC_rev q t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, by rw [polylineC_rev, unitInterval.symm_symm]⟩
  have h := append_seg_polylineC (revPolyline q) (injective_polylineC_rev hq) z
    (hrev_last.symm ▸ hne) (fun x hx hseg => by
      rw [hrev_range] at hx
      rw [hrev_last, segment_symm] at hseg
      rw [hrev_last]
      exact hdisj x hx hseg)
  refine ⟨revPolyline (Fin.snoc (revPolyline q) z), ?_, ?_, injective_polylineC_rev h.2.2.1, ?_⟩
  · dsimp only [revPolyline]
    have : (0 : Fin (k + 3)).rev = Fin.last (k + 2) := by ext; simp [Fin.rev, Fin.last]
    rw [this]; exact h.2.1
  · dsimp only [revPolyline]
    have h1 : (Fin.last (k + 2) : Fin (k + 3)).rev = 0 := by ext; simp [Fin.rev, Fin.last]
    have h2 : (0 : Fin (k + 2)).rev = Fin.last (k + 1) := by ext; simp [Fin.rev, Fin.last]
    rw [h1, h.1]
    dsimp only [revPolyline]
    rw [h2]
  · have hrev_range' : Set.range (polylineC (revPolyline (Fin.snoc (revPolyline q) z))) =
        Set.range (polylineC (Fin.snoc (revPolyline q) z)) := by
      ext x
      simp only [mem_range]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, (polylineC_rev _ t).symm⟩
      · rintro ⟨t, rfl⟩; exact ⟨unitInterval.symm t, by rw [polylineC_rev, unitInterval.symm_symm]⟩
    rw [hrev_range', h.2.2.2, hrev_range, hrev_last, segment_symm, union_comm]
private lemma shortcut_polylineC :
    ∀ (k : ℕ) (U : Set ℂ) (q : Fin (k + 2) → ℂ),
      q 0 ≠ q (Fin.last (k + 1)) →
      Set.range (polylineC q) ⊆ U →
      ∃ (k' : ℕ) (q' : Fin (k' + 2) → ℂ),
        q' 0 = q 0 ∧
        q' (Fin.last (k' + 1)) = q (Fin.last (k + 1)) ∧
        Function.Injective (polylineC q') ∧
        Set.range (polylineC q') ⊆ U := by
  intro k
  induction k with
  | zero =>
    intro U q hne hsub
    refine ⟨0, q, rfl, rfl, ?_, hsub⟩
    intro s t hst
    have hs : polylineC q s = (1 - s.1) • q 0 + s.1 • q 1 := by
      have := polylineC_eq_on_piece q 0 le_rfl (by simpa using s.2.1) (by simpa using s.2.2)
      simpa using this
    have ht : polylineC q t = (1 - t.1) • q 0 + t.1 • q 1 := by
      have := polylineC_eq_on_piece q 0 le_rfl (by simpa using t.2.1) (by simpa using t.2.2)
      simpa using this
    rw [hs, ht] at hst
    have hdiff : (s.1 - t.1) • (q 1 - q 0) = 0 := by
      rw [sub_smul, smul_sub, smul_sub]
      rw [sub_smul, one_smul, sub_smul, one_smul] at hst
      have hsub' : (q 0 - s.1 • q 0 + s.1 • q 1) - (q 0 - t.1 • q 0 + t.1 • q 1) = 0 :=
        sub_eq_zero.mpr hst
      abel_nf at hsub' ⊢
      exact hsub'
    rcases smul_eq_zero.mp hdiff with hst0 | hq0
    · exact Subtype.ext (sub_eq_zero.mp hst0)
    · exact absurd (sub_eq_zero.mp hq0).symm hne
  | succ k ih =>
    intro U q hne hsub
    let q_init : Fin (k + 2) → ℂ := Fin.init q
    have hinit_sub : Set.range (polylineC q_init) ⊆ U := by
      rw [range_polylineC]
      refine iUnion_subset fun j => ?_
      refine Subset.trans ?_ hsub
      rw [range_polylineC]
      refine subset_iUnion_of_subset j.castSucc ?_
      rfl
    have hlast_seg : segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2))) ⊆ U := by
      refine Subset.trans ?_ hsub
      rw [range_polylineC]
      exact subset_iUnion_of_subset (Fin.last (k + 1)) Subset.rfl
    have hq_init_0 : q_init 0 = q 0 := rfl
    have hq_init_last : q_init (Fin.last (k + 1)) = q (Fin.last (k + 1)).castSucc := rfl
    by_cases h0eq : q 0 = q (Fin.last (k + 1)).castSucc
    ·
      let q1 : Fin 2 → ℂ := ![q 0, q (Fin.last (k + 2))]
      refine ⟨0, q1, rfl, rfl, ?_, ?_⟩
      · intro s t hst
        have hs : polylineC q1 s = (1 - s.1) • q 0 + s.1 • q (Fin.last (k + 2)) := by
          have := polylineC_eq_on_piece q1 0 le_rfl (by simpa using s.2.1) (by simpa using s.2.2)
          simpa [q1] using this
        have ht : polylineC q1 t = (1 - t.1) • q 0 + t.1 • q (Fin.last (k + 2)) := by
          have := polylineC_eq_on_piece q1 0 le_rfl (by simpa using t.2.1) (by simpa using t.2.2)
          simpa [q1] using this
        rw [hs, ht] at hst
        have hdiff : (s.1 - t.1) • (q (Fin.last (k + 2)) - q 0) = 0 := by
          rw [sub_smul, smul_sub, smul_sub]
          rw [sub_smul, one_smul, sub_smul, one_smul] at hst
          have hsub' := sub_eq_zero.mpr hst
          abel_nf at hsub' ⊢
          exact hsub'
        rcases smul_eq_zero.mp hdiff with hst0 | hq0
        · exact Subtype.ext (sub_eq_zero.mp hst0)
        · exact absurd (sub_eq_zero.mp hq0).symm hne
      · rw [range_polylineC]
        refine iUnion_subset fun j => ?_
        fin_cases j
        simpa [q1, h0eq] using hlast_seg
    · obtain ⟨k₁, q₁, hq₁0, hq₁1, hq₁_inj, hq₁_sub⟩ := ih U q_init h0eq hinit_sub
      let S : Set ℝ := Subtype.val '' {t : unitInterval |
        polylineC q₁ t ∈ segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2)))}
      have hS_ne : S.Nonempty := ⟨1, ⟨1, by
        change polylineC q₁ 1 ∈ segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2)))
        rw [polylineC_one, hq₁1, hq_init_last]; exact left_mem_segment _ _ _, rfl⟩⟩
      have hS_closed : IsClosed S := by
        have h1 : IsCompact {t : unitInterval |
            polylineC q₁ t ∈ segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2)))} :=
          isCompact_univ.of_isClosed_subset
            ((isClosed_segment_C _ _).preimage (continuous_polylineC q₁)) (subset_univ _)
        exact (h1.image continuous_subtype_val).isClosed
      have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.2.1⟩
      set t₀_val := sInf S
      have ht₀_mem : t₀_val ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      obtain ⟨t₀, ht₀_seg, ht₀_eq⟩ := ht₀_mem
      have ht₀_min : ∀ t : unitInterval, t.1 < t₀.1 →
          polylineC q₁ t ∉ segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2))) := by
        intro t ht hmem
        have hle : t₀_val ≤ t.1 := csInf_le hS_bdd ⟨t, hmem, rfl⟩
        linarith
      by_cases ht₀_zero : t₀.1 = 0
      ·
        have hq0_seg : q 0 ∈ segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2))) := by
          have ht0 : t₀ = 0 := Subtype.ext ht₀_zero
          have hseg' : polylineC q₁ t₀ ∈ segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2))) :=
            ht₀_seg
          rw [ht0, polylineC_zero, hq₁0] at hseg'
          exact hseg'
        let q_single : Fin 2 → ℂ := ![q 0, q (Fin.last (k + 2))]
        refine ⟨0, q_single, rfl, rfl, ?_, ?_⟩
        · intro s t hst
          have hs : polylineC q_single s = (1 - s.1) • q 0 + s.1 • q (Fin.last (k + 2)) := by
            have := polylineC_eq_on_piece q_single 0 le_rfl (by simpa using s.2.1) (by simpa using s.2.2)
            simpa [q_single] using this
          have ht : polylineC q_single t = (1 - t.1) • q 0 + t.1 • q (Fin.last (k + 2)) := by
            have := polylineC_eq_on_piece q_single 0 le_rfl (by simpa using t.2.1) (by simpa using t.2.2)
            simpa [q_single] using this
          rw [hs, ht] at hst
          have hdiff : (s.1 - t.1) • (q (Fin.last (k + 2)) - q 0) = 0 := by
            rw [sub_smul, smul_sub, smul_sub]
            rw [sub_smul, one_smul, sub_smul, one_smul] at hst
            have hsub' := sub_eq_zero.mpr hst
            abel_nf at hsub' ⊢
            exact hsub'
          rcases smul_eq_zero.mp hdiff with hst0 | hq0
          · exact Subtype.ext (sub_eq_zero.mp hst0)
          · exact absurd (sub_eq_zero.mp hq0).symm hne
        · rw [range_polylineC]
          refine iUnion_subset fun j => ?_
          fin_cases j
          have hsub_seg : segment ℝ (q 0) (q (Fin.last (k + 2))) ⊆
              segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2))) :=
            (convex_segment _ _).segment_subset hq0_seg (right_mem_segment _ _ _)
          exact hsub_seg.trans hlast_seg
      · have ht₀_pos : 0 < t₀.1 := lt_of_le_of_ne t₀.2.1 (Ne.symm ht₀_zero)
        obtain ⟨k₂, q₂, hq₂0, hq₂1, hq₂_inj, hq₂_range⟩ :=
          truncate_polylineC_left q₁ hq₁_inj t₀ ht₀_pos
        have hq₂_sub : Set.range (polylineC q₂) ⊆ U := by
          rw [hq₂_range]
          exact (image_subset_range _ _).trans hq₁_sub
        by_cases hreach : polylineC q₁ t₀ = q (Fin.last (k + 2))
        · exact ⟨k₂, q₂, hq₂0.trans hq₁0, hq₂1.trans hreach, hq₂_inj, hq₂_sub⟩
        · have hseg_sub : segment ℝ (polylineC q₁ t₀) (q (Fin.last (k + 2))) ⊆
              segment ℝ (q (Fin.last (k + 1)).castSucc) (q (Fin.last (k + 2))) :=
            (convex_segment _ _).segment_subset ht₀_seg (right_mem_segment _ _ _)
          have happ := append_seg_polylineC q₂ hq₂_inj (q (Fin.last (k + 2)))
            (hq₂1.symm ▸ Ne.symm hreach) (fun x hx hseg => by
              rw [hq₂_range] at hx
              obtain ⟨t, ht, rfl⟩ := hx
              rw [hq₂1] at hseg ⊢
              by_cases hteq : t = t₀
              · rw [hteq]
              · exfalso
                have htlt : t.1 < t₀.1 := lt_of_le_of_ne ht (fun h => hteq (Subtype.ext h))
                exact ht₀_min t htlt (hseg_sub hseg))
          refine ⟨k₂ + 1, Fin.snoc q₂ (q (Fin.last (k + 2))),
            happ.1.trans (hq₂0.trans hq₁0), happ.2.1, happ.2.2.1, ?_⟩
          rw [happ.2.2.2, hq₂1]
          exact union_subset hq₂_sub (hseg_sub.trans hlast_seg)
private lemma exists_simple_polyline_in_open_connected {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) {a b : ℂ}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ∃ (k : ℕ) (q : Fin (k + 2) → ℂ),
      q 0 = a ∧ q (Fin.last (k + 1)) = b ∧
      Function.Injective (polylineC q) ∧
      Set.range (polylineC q) ⊆ U := by
  let Reach : Set ℂ := {y ∈ U | ∃ (k : ℕ) (q : Fin (k + 2) → ℂ),
    q 0 = a ∧ q (Fin.last (k + 1)) = y ∧ Set.range (polylineC q) ⊆ U}
  have ha_reach : a ∈ Reach := by
    refine ⟨ha, 0, ![a, a], rfl, rfl, ?_⟩
    rw [range_polylineC]
    refine iUnion_subset fun j => ?_
    fin_cases j
    simpa [segment_same] using ha
  have hReach_open : IsOpen Reach := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, k, q, hq0, hq1, hqsub⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open y hyU
    refine ⟨r, hr, fun z hz => ⟨hball hz, k + 1, Fin.snoc q z, ?_, snocC_last q z, ?_⟩⟩
    · exact (snocC_castSucc q z 0).trans hq0
    · rw [range_polylineC]
      refine iUnion_subset fun j => ?_
      cases j using Fin.lastCases with
      | last =>
        have h1 : Fin.snoc (α := fun _ => ℂ) q z (Fin.last (k + 1)).castSucc = y :=
          (snocC_castSucc q z (Fin.last (k + 1))).trans hq1
        have h2 : Fin.snoc (α := fun _ => ℂ) q z (Fin.last (k + 1)).succ = z := snocC_last q z
        rw [h1, h2]
        exact ((convex_ball y r).segment_subset (Metric.mem_ball_self hr) hz).trans hball
      | cast j =>
        have h1 : Fin.snoc (α := fun _ => ℂ) q z j.castSucc.castSucc = q j.castSucc := snocC_castSucc q z _
        have h2 : Fin.snoc (α := fun _ => ℂ) q z j.castSucc.succ = q j.succ := by
          rw [← Fin.castSucc_succ]; exact snocC_castSucc q z _
        rw [h1, h2]
        refine Subset.trans ?_ hqsub
        rw [range_polylineC]
        exact subset_iUnion_of_subset j Subset.rfl
  have hCompl_open : IsOpen (U \ Reach) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hyNot⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open y hyU
    refine ⟨r, hr, fun z hz => ⟨hball hz, fun hzReach => hyNot ?_⟩⟩
    obtain ⟨_, k, q, hq0, hq1, hqsub⟩ := hzReach
    refine ⟨hyU, k + 1, Fin.snoc q y, (snocC_castSucc q y 0).trans hq0, snocC_last q y, ?_⟩
    rw [range_polylineC]
    refine iUnion_subset fun j => ?_
    cases j using Fin.lastCases with
    | last =>
      have h1 : Fin.snoc (α := fun _ => ℂ) q y (Fin.last (k + 1)).castSucc = z :=
        (snocC_castSucc q y (Fin.last (k + 1))).trans hq1
      have h2 : Fin.snoc (α := fun _ => ℂ) q y (Fin.last (k + 1)).succ = y := snocC_last q y
      rw [h1, h2]
      exact ((convex_ball y r).segment_subset hz (Metric.mem_ball_self hr)).trans hball
    | cast j =>
      have h1 : Fin.snoc (α := fun _ => ℂ) q y j.castSucc.castSucc = q j.castSucc := snocC_castSucc q y _
      have h2 : Fin.snoc (α := fun _ => ℂ) q y j.castSucc.succ = q j.succ := by
        rw [← Fin.castSucc_succ]; exact snocC_castSucc q y _
      rw [h1, h2]
      refine Subset.trans ?_ hqsub
      rw [range_polylineC]
      exact subset_iUnion_of_subset j Subset.rfl
  have hb_reach : b ∈ Reach := by
    by_contra hbNot
    have hcov : U ⊆ Reach ∪ (U \ Reach) := fun x hx => by
      by_cases h : x ∈ Reach; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have h1 : (U ∩ Reach).Nonempty := ⟨a, ha, ha_reach⟩
    have h2 : (U ∩ (U \ Reach)).Nonempty := ⟨b, hb, hb, hbNot⟩
    obtain ⟨x, _, hx1, _, hx2⟩ := hU_conn.isPreconnected Reach (U \ Reach) hReach_open hCompl_open hcov h1 h2
    exact hx2 hx1
  obtain ⟨_, k, q, hq0, hq1, hqsub⟩ := hb_reach
  obtain ⟨k', q', hq'0, hq'1, hq'_inj, hq'_sub⟩ :=
    shortcut_polylineC k U q (by rw [hq0, hq1]; exact hab) hqsub
  exact ⟨k', q', hq'0.trans hq0, hq'1.trans hq1, hq'_inj, hq'_sub⟩
private abbrev StraightHyp : Prop :=
  ∀ {a : unitInterval → ℂ}, Continuous a ∧ Function.Injective a →
    ∃ (g : ℂ ≃ₜ ℂ) (θ : unitInterval → ℝ),
      Continuous θ ∧ StrictMono θ ∧ (∀ t, θ t ∈ Ioo (-Real.pi) Real.pi) ∧
      ∀ t, g (a t) = Complex.exp ((θ t : ℂ) * Complex.I)
private abbrev CrosscutHyp : Prop :=
  ∀ {old new : unitInterval → ℂ},
    (Continuous old ∧ Function.Injective old) →
    (Continuous new ∧ Function.Injective new) →
    new 0 = old 0 → new 1 = old 1 →
    ‖old 0‖ = 1 → ‖old 1‖ = 1 →
    (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖old t‖ < 1) →
    (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖new t‖ < 1) →
    ∃ move : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ point : closedBall (0 : ℂ) 1, ‖(point : ℂ)‖ = 1 → move point = point) ∧
      (∀ (t : unitInterval) (point : closedBall (0 : ℂ) 1), (point : ℂ) = old t →
        (move point : ℂ) = new t)
private lemma mem_sphere_of_mem_frontier_closedBall {z : ℂ}
    (hz : z ∈ frontier (closedBall (0 : ℂ) 1)) : ‖z‖ = 1 := by
  have h : z ∈ sphere (0 : ℂ) 1 := Metric.frontier_closedBall_subset_sphere hz
  simpa [Metric.mem_sphere, dist_zero_right] using h
private lemma isOpen_openSector {η : ℝ} (hη0 : 0 < η) (hηπ : η < Real.pi) :
    IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 ∧ |Complex.arg z| < η} := by
  have heq : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 ∧ |Complex.arg z| < η} =
      Complex.slitPlane ∩ {z : ℂ | ‖z‖ < 1} ∩ {z : ℂ | |Complex.arg z| < η} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hz0, hn, ha⟩
      exact ⟨⟨mem_slitPlane_of_abs_arg_lt_pi hz0 (lt_trans ha hηπ), hn⟩, ha⟩
    · rintro ⟨⟨hslit, hn⟩, ha⟩
      have hz0 : z ≠ 0 := fun h => by rw [h] at hslit; simp [Complex.mem_slitPlane_iff] at hslit
      exact ⟨hz0, hn, ha⟩
  rw [heq, Metric.isOpen_iff]
  rintro z ⟨⟨hslit, hn⟩, ha⟩
  have ha' : |Complex.arg z| < η := ha
  have h1 : IsOpen (Complex.slitPlane ∩ {w : ℂ | ‖w‖ < 1}) :=
    Complex.isOpen_slitPlane.inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp h1 z ⟨hslit, hn⟩
  have hcont : ContinuousAt (fun w : ℂ => |Complex.arg w|) z :=
    continuous_abs.continuousAt.comp (Complex.continuousAt_arg hslit)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont (η - |Complex.arg z|) (by linarith)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw => ?_⟩
  rw [Metric.mem_ball] at hw
  refine ⟨hball₁ (Metric.mem_ball.mpr (lt_of_lt_of_le hw (min_le_left _ _))), ?_⟩
  have hd := hball₂ (lt_of_lt_of_le hw (min_le_right _ _))
  rw [Real.dist_eq] at hd
  have := (abs_lt.mp hd).2
  change |Complex.arg w| < η
  linarith
private lemma mem_bdry_of_mem_frontier_closedSector {η : ℝ} (hη0 : 0 < η) (hηπ : η < Real.pi)
    {z : ℂ} (hz : z ∈ ClosedSector η) (hfr : z ∈ frontier (ClosedSector η)) :
    z = 0 ∨ ‖z‖ = 1 ∨ |Complex.arg z| = η := by
  by_contra hnot
  push Not at hnot
  have hz_open : z ∈ {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1 ∧ |Complex.arg w| < η} :=
    ⟨hnot.1, lt_of_le_of_ne hz.1 hnot.2.1, lt_of_le_of_ne (hz.2 hnot.1) hnot.2.2⟩
  have hsub : {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1 ∧ |Complex.arg w| < η} ⊆ ClosedSector η := fun w hw =>
    ⟨hw.2.1.le, fun _ => hw.2.2.le⟩
  have hint : z ∈ interior (ClosedSector η) :=
    interior_maximal hsub (isOpen_openSector hη0 hηπ) hz_open
  exact hfr.2 hint
private lemma sectorToHalfDisk_bdry {η : ℝ} (hη0 : 0 < η) (hηπ : η < Real.pi)
    (z : ClosedSector η) :
    ((sectorToHalfDisk η hη0 hηπ z).1.re = 0 ∨ ‖(sectorToHalfDisk η hη0 hηπ z).1‖ = 1) ↔
      z.1 = 0 ∨ ‖z.1‖ = 1 ∨ |Complex.arg z.1| = η := by
  by_cases hz : z.1 = 0
  · constructor
    · intro _; exact Or.inl hz
    · intro _; left; change (if z.1 = 0 then (0 : ℂ) else _).re = 0; rw [if_pos hz]; rfl
  · have hval : (sectorToHalfDisk η hη0 hηπ z).1 =
        (‖z.1‖ : ℂ) * Complex.exp (((Real.pi / (2 * η) * Complex.arg z.1 : ℝ) : ℂ) * Complex.I) := by
      change (if z.1 = 0 then (0 : ℂ) else _) = _; rw [if_neg hz]
    have hnorm : ‖(sectorToHalfDisk η hη0 hηπ z).1‖ = ‖z.1‖ := by
      rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre : (sectorToHalfDisk η hη0 hηπ z).1.re =
        ‖z.1‖ * Real.cos (Real.pi / (2 * η) * Complex.arg z.1) := by
      rw [hval, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    set θ : ℝ := Real.pi / (2 * η) * Complex.arg z.1
    have hθ_le : |θ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : Real.pi / (2 * η) * |Complex.arg z.1| ≤ Real.pi / (2 * η) * η :=
        mul_le_mul_of_nonneg_left (z.2.2 hz) (by positivity)
      have h2 : Real.pi / (2 * η) * η = Real.pi / 2 := by field_simp [hη0.ne']
      linarith
    have hcos0 : Real.cos θ = 0 ↔ |θ| = Real.pi / 2 := by
      constructor
      · intro hc
        by_contra hne
        have hlt : |θ| < Real.pi / 2 := lt_of_le_of_ne hθ_le hne
        have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)
        linarith
      · intro ha
        rcases eq_or_eq_neg_of_abs_eq ha with h | h
        · rw [h]; exact Real.cos_pi_div_two
        · rw [h, Real.cos_neg]; exact Real.cos_pi_div_two
    have habs_eq : |θ| = Real.pi / 2 ↔ |Complex.arg z.1| = η := by
      rw [abs_mul, abs_of_pos (by positivity)]
      constructor
      · intro h
        have h1 : |Complex.arg z.1| = (Real.pi / 2) / (Real.pi / (2 * η)) :=
          eq_div_of_mul_eq (by positivity) (mul_comm (Real.pi / (2 * η)) |Complex.arg z.1| ▸ h)
        rw [h1]; field_simp [Real.pi_pos.ne', hη0.ne']
      · intro h
        rw [h]; field_simp [hη0.ne']
    rw [hre, hnorm, mul_eq_zero]
    constructor
    · rintro ((hn0 | hc) | hn1)
      · exact Or.inl (norm_eq_zero.mp hn0)
      · exact Or.inr (Or.inr (habs_eq.mp (hcos0.mp hc)))
      · exact Or.inr (Or.inl hn1)
    · rintro (h0 | hn1 | ha)
      · exact absurd h0 hz
      · exact Or.inr hn1
      · exact Or.inl (Or.inr (hcos0.mpr (habs_eq.mpr ha)))
private lemma norm_mul_eq_one_iff_of_unit {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) : ‖c * z‖ = ‖z‖ := by
  rw [norm_mul, hc, one_mul]
private lemma tame_unit_disk_arc_empty (hStraight : StraightHyp) (hCross : CrosscutHyp)
    (β : unitInterval → ℂ) (hβ_cont : Continuous β) (hβ_inj : Function.Injective β)
    (hβ0 : β 0 = 0) (hβ1 : ‖β 1‖ = 1) (hβ_int : ∀ t : unitInterval, t ≠ 1 → ‖β t‖ < 1) :
    ∃ H : ℂ ≃ₜ ℂ,
      (∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) ∧
      H 0 = 0 ∧
      ∀ t : unitInterval, H (β t) = (t.1 : ℂ) * β 1 := by
  obtain ⟨g, θ, hθ_cont, hθ_mono, hθ_ioo, hgβ⟩ := hStraight ⟨hβ_cont, hβ_inj⟩
  have hcomp : IsCompact (g '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image g.continuous
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
  set M : ℝ := max 2 (R₀ + 1)
  have hM_pos : 0 < M := by positivity
  have hM_not : (-(M : ℂ)) ∉ g '' closedBall (0 : ℂ) 1 := by
    intro hmem
    have hle := Metric.mem_closedBall.mp (hR₀ hmem)
    rw [dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos] at hle
    have : R₀ + 1 ≤ M := le_max_right _ _
    linarith
  set e₀ : ℂ := Complex.exp ((θ 0 : ℂ) * Complex.I)
  have he₀_norm : ‖e₀‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ 0)
  have he₀_ne_neg : ∀ s : ℝ, 0 < s → e₀ ≠ -((s : ℝ) : ℂ) := by
    intro s hs h
    have harg : Complex.arg e₀ = θ 0 := arg_exp_ofReal_mul_I ⟨(hθ_ioo 0).1, (hθ_ioo 0).2.le⟩
    have harg' : Complex.arg (-((s : ℝ) : ℂ)) = Real.pi :=
      Complex.arg_eq_pi_iff.mpr ⟨by simp [hs], by simp⟩
    rw [h, harg'] at harg
    linarith [(hθ_ioo 0).2]
  have he₀_slit : e₀ ∈ Complex.slitPlane := by
    apply mem_slitPlane_of_abs_arg_lt_pi (Complex.exp_ne_zero _)
    rw [arg_exp_ofReal_mul_I ⟨(hθ_ioo 0).1, (hθ_ioo 0).2.le⟩, abs_lt]
    exact hθ_ioo 0
  let L : unitInterval → ℂ := fun t =>
    if t.1 ≤ 1 / 2 then ((1 - 2 * t.1 : ℝ) : ℂ) * e₀
    else -(((2 * t.1 - 1) * M : ℝ) : ℂ)
  have hL0 : L 0 = g 0 := by
    change (if (0 : ℝ) ≤ 1 / 2 then _ else _) = g 0
    rw [if_pos (by norm_num)]
    have h1 := hgβ 0
    rw [hβ0] at h1
    simpa [e₀] using h1.symm
  have hL1 : L 1 = -(M : ℂ) := by
    change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = -(M : ℂ)
    rw [if_neg (by norm_num)]
    norm_num
  have hL_cont : Continuous L := by
    let S₁ : Set unitInterval := {t | t.1 ≤ 1 / 2}
    let S₂ : Set unitInterval := {t | 1 / 2 ≤ t.1}
    have hS₁ : IsClosed S₁ := isClosed_le continuous_subtype_val continuous_const
    have hS₂ : IsClosed S₂ := isClosed_le continuous_const continuous_subtype_val
    have hf₁ : Continuous (fun t : unitInterval => ((1 - 2 * t.1 : ℝ) : ℂ) * e₀) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))).mul
        continuous_const
    have hf₂ : Continuous (fun t : unitInterval => -(((2 * t.1 - 1) * M : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul continuous_const)).neg
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : L ⁻¹' F = (S₁ ∩ (fun t : unitInterval => ((1 - 2 * t.1 : ℝ) : ℂ) * e₀) ⁻¹' F) ∪
        (S₂ ∩ (fun t : unitInterval => -(((2 * t.1 - 1) * M : ℝ) : ℂ)) ⁻¹' F) := by
      ext t
      simp only [mem_preimage, mem_union, mem_inter_iff, S₁, S₂, mem_ofPred_eq]
      constructor
      · intro ht
        by_cases h : t.1 ≤ 1 / 2
        · left; refine ⟨h, ?_⟩; dsimp only [L] at ht; rwa [if_pos h] at ht
        · right; refine ⟨le_of_not_ge h, ?_⟩; dsimp only [L] at ht; rwa [if_neg h] at ht
      · rintro (⟨h, ht⟩ | ⟨h, ht⟩)
        · dsimp only [L]; rwa [if_pos h]
        · by_cases h' : t.1 ≤ 1 / 2
          · have heq : t.1 = 1 / 2 := le_antisymm h' h
            dsimp only [L]; rw [if_pos h']
            have h0 : ((1 - 2 * t.1 : ℝ) : ℂ) * e₀ = -(((2 * t.1 - 1) * M : ℝ) : ℂ) := by
              rw [heq]; norm_num
            rwa [h0]
          · dsimp only [L]; rwa [if_neg h']
    rw [hpre]
    exact (hS₁.inter (hF.preimage hf₁)).union (hS₂.inter (hF.preimage hf₂))
  have hL_inj : Function.Injective L := by
    intro s t hst
    dsimp only [L] at hst
    split_ifs at hst with hs ht ht
    · have h1 := mul_right_cancel₀ (Complex.exp_ne_zero _) hst
      have h2 := Complex.ofReal_injective h1
      exact Subtype.ext (by linarith)
    · exfalso
      push Not at ht
      have hpos : 0 < (2 * t.1 - 1) * M := mul_pos (by linarith) hM_pos
      by_cases hs1 : s.1 = 1 / 2
      · rw [hs1] at hst
        have h0 : -(((2 * t.1 - 1) * M : ℝ) : ℂ) = 0 := by simpa using hst.symm
        have h1 : ((2 * t.1 - 1) * M : ℝ) = 0 := Complex.ofReal_injective (neg_eq_zero.mp h0)
        linarith
      · have hspos : 0 < 1 - 2 * s.1 := by have := lt_of_le_of_ne hs hs1; linarith
        have heq : e₀ = -((((2 * t.1 - 1) * M / (1 - 2 * s.1) : ℝ) : ℂ)) := by
          have hne : ((1 - 2 * s.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
          apply mul_left_cancel₀ hne
          rw [hst, mul_neg, ← Complex.ofReal_mul, mul_div_cancel₀ _ hspos.ne']
        exact he₀_ne_neg _ (div_pos hpos hspos) heq
    · exfalso
      push Not at hs
      have hpos : 0 < (2 * s.1 - 1) * M := mul_pos (by linarith) hM_pos
      by_cases ht1 : t.1 = 1 / 2
      · rw [ht1] at hst
        have h0 : -(((2 * s.1 - 1) * M : ℝ) : ℂ) = 0 := by simpa using hst
        have h1 : ((2 * s.1 - 1) * M : ℝ) = 0 := Complex.ofReal_injective (neg_eq_zero.mp h0)
        linarith
      · have htpos : 0 < 1 - 2 * t.1 := by have := lt_of_le_of_ne ht ht1; linarith
        have heq : e₀ = -((((2 * s.1 - 1) * M / (1 - 2 * t.1) : ℝ) : ℂ)) := by
          have hne : ((1 - 2 * t.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
          apply mul_left_cancel₀ hne
          rw [hst.symm, mul_neg, ← Complex.ofReal_mul, mul_div_cancel₀ _ htpos.ne']
        exact he₀_ne_neg _ (div_pos hpos htpos) heq
    · have h1 := Complex.ofReal_injective (neg_inj.mp hst)
      exact Subtype.ext (by nlinarith)
  have hL_avoid : ∀ t : unitInterval, t ≠ 0 → L t ∉ g '' Set.range β := by
    rintro t ht ⟨_, ⟨s, rfl⟩, hzs⟩
    rw [hgβ s] at hzs
    have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => ht (Subtype.ext h.symm))
    dsimp only [L] at hzs
    split_ifs at hzs with hle
    · have hnorm := congrArg norm hzs
      rw [Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), he₀_norm, mul_one] at hnorm
      linarith
    · push Not at hle
      have hpos : 0 < (2 * t.1 - 1) * M := mul_pos (by linarith) hM_pos
      have harg1 : Complex.arg (Complex.exp ((θ s : ℂ) * Complex.I)) = θ s :=
        arg_exp_ofReal_mul_I ⟨(hθ_ioo s).1, (hθ_ioo s).2.le⟩
      have harg2 : Complex.arg (-(((2 * t.1 - 1) * M : ℝ) : ℂ)) = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨by simp [hpos], by simp⟩
      rw [hzs, harg2] at harg1
      linarith [(hθ_ioo s).2]
  let E : Set ℝ := Subtype.val '' {t : unitInterval | 1 ≤ ‖g.symm (L t)‖}
  have hE_ne : E.Nonempty := by
    refine ⟨1, 1, ?_, rfl⟩
    change 1 ≤ ‖g.symm (L 1)‖
    by_contra hlt
    push Not at hlt
    apply hM_not
    rw [← hL1]
    exact ⟨g.symm (L 1), by rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le, g.apply_symm_apply _⟩
  have hE_closed : IsClosed E := by
    have h1 : IsCompact {t : unitInterval | 1 ≤ ‖g.symm (L t)‖} :=
      isCompact_univ.of_isClosed_subset
        (isClosed_le continuous_const (continuous_norm.comp (g.symm.continuous.comp hL_cont)))
        (subset_univ _)
    exact (h1.image continuous_subtype_val).isClosed
  have hE_bdd : BddBelow E := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.2.1⟩
  set s_val := sInf E
  obtain ⟨s_star, hs_ge, hs_eq⟩ := hE_closed.csInf_mem hE_ne hE_bdd
  have hs_pos : 0 < s_star.1 := by
    by_contra h0
    have hse : s_star = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) s_star.2.1)
    have hge : 1 ≤ ‖g.symm (L s_star)‖ := hs_ge
    rw [hse, hL0, g.symm_apply_apply, norm_zero] at hge
    linarith
  have hs_lt : ∀ t : unitInterval, t.1 < s_star.1 → ‖g.symm (L t)‖ < 1 := by
    intro t ht
    by_contra hge
    push Not at hge
    have hle : s_val ≤ t.1 := csInf_le hE_bdd ⟨t, hge, rfl⟩
    linarith
  have hs_norm1 : ‖g.symm (L s_star)‖ = 1 := by
    refine le_antisymm ?_ hs_ge
    by_contra hgt
    push Not at hgt
    have hcont_n : Continuous (fun t : unitInterval => ‖g.symm (L t)‖) :=
      continuous_norm.comp (g.symm.continuous.comp hL_cont)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_n.continuousAt (‖g.symm (L s_star)‖ - 1) (by linarith)
    let t' : unitInterval := ⟨max 0 (s_star.1 - min (δ / 2) (s_star.1 / 2)),
      le_max_left _ _, max_le zero_le_one (by
        have hmin0 : 0 ≤ min (δ / 2) (s_star.1 / 2) := le_min (half_pos hδ).le (half_pos hs_pos).le
        linarith [s_star.2.2])⟩
    have ht'_lt : t'.1 < s_star.1 := max_lt hs_pos (by linarith [lt_min (half_pos hδ) (half_pos hs_pos)])
    have ht'_dist : dist t' s_star < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]
      have h1 : s_star.1 - min (δ / 2) (s_star.1 / 2) ≤ t'.1 := le_max_right _ _
      linarith [hδ, min_le_left (δ / 2) (s_star.1 / 2)]
    have hnear := hball ht'_dist
    rw [Real.dist_eq] at hnear
    have hlt1 := hs_lt t' ht'_lt
    linarith [(abs_lt.mp hnear).1]
  let γ : unitInterval → ℂ := fun t =>
    g.symm (L ⟨t.1 * s_star.1, mul_nonneg t.2.1 s_star.2.1,
      mul_le_one₀ t.2.2 s_star.2.1 s_star.2.2⟩)
  have hγ_cont : Continuous γ :=
    g.symm.continuous.comp (hL_cont.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _))
  have hγ_inj : Function.Injective γ := by
    intro s t hst
    have h1 := congrArg Subtype.val (hL_inj (g.symm.injective hst))
    exact Subtype.ext (mul_right_cancel₀ hs_pos.ne' h1)
  have hγ0 : γ 0 = 0 := by
    have : (⟨(0 : unitInterval).1 * s_star.1, mul_nonneg (0 : unitInterval).2.1 s_star.2.1,
        mul_le_one₀ (0 : unitInterval).2.2 s_star.2.1 s_star.2.2⟩ : unitInterval) = 0 := by
      ext; simp
    change g.symm (L _) = 0
    rw [this, hL0, g.symm_apply_apply]
  have hγ1_norm : ‖γ 1‖ = 1 := by
    have : (⟨(1 : unitInterval).1 * s_star.1, mul_nonneg (1 : unitInterval).2.1 s_star.2.1,
        mul_le_one₀ (1 : unitInterval).2.2 s_star.2.1 s_star.2.2⟩ : unitInterval) = s_star := by
      ext; simp
    change ‖g.symm (L _)‖ = 1
    rw [this]; exact hs_norm1
  have hγ_int : ∀ t : unitInterval, t ≠ 1 → ‖γ t‖ < 1 := by
    intro t ht
    apply hs_lt
    have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
    change t.1 * s_star.1 < s_star.1
    nlinarith
  have hγ_disj : ∀ t : unitInterval, t ≠ 0 → γ t ∉ Set.range β := by
    intro t ht hmem
    apply hL_avoid ⟨t.1 * s_star.1, mul_nonneg t.2.1 s_star.2.1,
      mul_le_one₀ t.2.2 s_star.2.1 s_star.2.2⟩
    · intro h0
      have h1 : t.1 * s_star.1 = 0 := congrArg Subtype.val h0
      exact ht (Subtype.ext ((mul_eq_zero.mp h1).resolve_right hs_pos.ne'))
    · obtain ⟨s, hs⟩ := hmem
      refine ⟨β s, ⟨s, rfl⟩, ?_⟩
      have : g (β s) = g (γ t) := congrArg g hs
      rw [this]
      exact g.apply_symm_apply _
  have hγ1_ne_β1 : γ 1 ≠ β 1 := fun h => hγ_disj 1 one_ne_zero (h ▸ mem_range_self 1)
  let old : unitInterval → ℂ := fun t =>
    if h : t.1 ≤ 1 / 2 then γ ⟨1 - 2 * t.1, by linarith, by linarith [t.2.1]⟩
    else β ⟨2 * t.1 - 1, by linarith, by linarith [t.2.2]⟩
  let new : unitInterval → ℂ := fun t =>
    if t.1 ≤ 1 / 2 then ((1 - 2 * t.1 : ℝ) : ℂ) * γ 1
    else ((2 * t.1 - 1 : ℝ) : ℂ) * β 1
  have hold_cont : Continuous old := by
    let S₁ : Set unitInterval := {t | t.1 ≤ 1 / 2}
    let S₂ : Set unitInterval := {t | 1 / 2 ≤ t.1}
    let f₁ : unitInterval → ℂ := fun t => γ (Set.projIcc 0 1 zero_le_one (1 - 2 * t.1))
    let f₂ : unitInterval → ℂ := fun t => β (Set.projIcc 0 1 zero_le_one (2 * t.1 - 1))
    have hf₁ : Continuous f₁ := hγ_cont.comp (continuous_projIcc.comp
      (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
    have hf₂ : Continuous f₂ := hβ_cont.comp (continuous_projIcc.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : old ⁻¹' F = (S₁ ∩ f₁ ⁻¹' F) ∪ (S₂ ∩ f₂ ⁻¹' F) := by
      ext t
      simp only [mem_preimage, mem_union, mem_inter_iff, S₁, S₂, mem_ofPred_eq]
      have h1 : t.1 ≤ 1 / 2 → old t = f₁ t := fun h => by
        dsimp only [old, f₁]; rw [dif_pos h]
        congr 1; exact (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.1]⟩).symm
      have h2 : 1 / 2 ≤ t.1 → old t = f₂ t := fun h => by
        by_cases hle : t.1 ≤ 1 / 2
        · have heq : t.1 = 1 / 2 := le_antisymm hle h
          rw [h1 hle]; dsimp only [f₁, f₂]
          rw [heq]; norm_num [hγ0, hβ0]
        · dsimp only [old, f₂]; rw [dif_neg hle]
          congr 1; exact (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩).symm
      constructor
      · intro ht
        by_cases h : t.1 ≤ 1 / 2
        · exact Or.inl ⟨h, h1 h ▸ ht⟩
        · exact Or.inr ⟨le_of_not_ge h, h2 (le_of_not_ge h) ▸ ht⟩
      · rintro (⟨h, ht⟩ | ⟨h, ht⟩)
        · rwa [h1 h]
        · rwa [h2 h]
    rw [hpre]
    exact ((isClosed_le continuous_subtype_val continuous_const).inter (hF.preimage hf₁)).union
      ((isClosed_le continuous_const continuous_subtype_val).inter (hF.preimage hf₂))
  have hold_inj : Function.Injective old := by
    intro s t hst
    dsimp only [old] at hst
    split_ifs at hst with hs ht ht
    · have h1 := congrArg Subtype.val (hγ_inj hst)
      exact Subtype.ext (by linarith)
    · exfalso
      push Not at ht
      by_cases hs1 : s.1 = 1 / 2
      · have h0 : (⟨1 - 2 * s.1, by linarith [hs], by linarith [s.2.1]⟩ : unitInterval) = 0 := by
          apply Subtype.ext; change 1 - 2 * s.1 = 0; linarith
        rw [h0, hγ0, ← hβ0] at hst
        have h1 : 2 * t.1 - 1 = 0 := congrArg Subtype.val (hβ_inj hst.symm)
        linarith
      · apply hγ_disj ⟨1 - 2 * s.1, by linarith [hs], by linarith [s.2.1]⟩
        · intro h0; have h1 : 1 - 2 * s.1 = 0 := congrArg Subtype.val h0; apply hs1; linarith
        · exact ⟨_, hst.symm⟩
    · exfalso
      push Not at hs
      by_cases ht1 : t.1 = 1 / 2
      · have h0 : (⟨1 - 2 * t.1, by linarith [ht], by linarith [t.2.1]⟩ : unitInterval) = 0 := by
          apply Subtype.ext; change 1 - 2 * t.1 = 0; linarith
        rw [h0, hγ0, ← hβ0] at hst
        have h1 : 2 * s.1 - 1 = 0 := congrArg Subtype.val (hβ_inj hst)
        linarith
      · apply hγ_disj ⟨1 - 2 * t.1, by linarith [ht], by linarith [t.2.1]⟩
        · intro h0; have h1 : 1 - 2 * t.1 = 0 := congrArg Subtype.val h0; apply ht1; linarith
        · exact ⟨_, hst⟩
    · have h1 := congrArg Subtype.val (hβ_inj hst)
      exact Subtype.ext (by linarith)
  have hnew_cont : Continuous new := by
    let S₁ : Set unitInterval := {t | t.1 ≤ 1 / 2}
    let S₂ : Set unitInterval := {t | 1 / 2 ≤ t.1}
    let f₁ : unitInterval → ℂ := fun t => ((1 - 2 * t.1 : ℝ) : ℂ) * γ 1
    let f₂ : unitInterval → ℂ := fun t => ((2 * t.1 - 1 : ℝ) : ℂ) * β 1
    have hf₁ : Continuous f₁ :=
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))).mul
        continuous_const
    have hf₂ : Continuous f₂ :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)).mul
        continuous_const
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : new ⁻¹' F = (S₁ ∩ f₁ ⁻¹' F) ∪ (S₂ ∩ f₂ ⁻¹' F) := by
      ext t
      simp only [mem_preimage, mem_union, mem_inter_iff, S₁, S₂, mem_ofPred_eq]
      constructor
      · intro ht
        by_cases h : t.1 ≤ 1 / 2
        · left; refine ⟨h, ?_⟩; dsimp only [new] at ht; rwa [if_pos h] at ht
        · right; refine ⟨le_of_not_ge h, ?_⟩; dsimp only [new] at ht; rwa [if_neg h] at ht
      · rintro (⟨h, ht⟩ | ⟨h, ht⟩)
        · dsimp only [new]; rwa [if_pos h]
        · by_cases hle : t.1 ≤ 1 / 2
          · have heq : t.1 = 1 / 2 := le_antisymm hle h
            dsimp only [new]; rw [if_pos hle]
            have h0 : ((1 - 2 * t.1 : ℝ) : ℂ) * γ 1 = ((2 * t.1 - 1 : ℝ) : ℂ) * β 1 := by
              rw [heq]; norm_num
            rwa [h0]
          · dsimp only [new]; rwa [if_neg hle]
    rw [hpre]
    exact ((isClosed_le continuous_subtype_val continuous_const).inter (hF.preimage hf₁)).union
      ((isClosed_le continuous_const continuous_subtype_val).inter (hF.preimage hf₂))
  have hnew_inj : Function.Injective new := by
    have hγ1_ne0 : γ 1 ≠ 0 := by intro h; rw [h, norm_zero] at hγ1_norm; norm_num at hγ1_norm
    have hβ1_ne0 : β 1 ≠ 0 := by intro h; rw [h, norm_zero] at hβ1; norm_num at hβ1
    intro s t hst
    dsimp only [new] at hst
    split_ifs at hst with hs ht ht
    · have h1 := Complex.ofReal_injective (mul_right_cancel₀ hγ1_ne0 hst)
      exact Subtype.ext (by linarith)
    · exfalso
      push Not at ht
      have hnorm := congrArg norm hst
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_pos (by linarith), hγ1_norm, hβ1, mul_one, mul_one] at hnorm
      have hne : ((2 * t.1 - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [hnorm] at hst
      exact hγ1_ne_β1 (mul_left_cancel₀ hne hst)
    · exfalso
      push Not at hs
      have hnorm := congrArg norm hst
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith), abs_of_nonneg (by linarith), hγ1_norm, hβ1, mul_one, mul_one] at hnorm
      have hne : ((2 * s.1 - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [← hnorm] at hst
      exact hγ1_ne_β1 (mul_left_cancel₀ hne hst.symm)
    · have h1 := Complex.ofReal_injective (mul_right_cancel₀ hβ1_ne0 hst)
      exact Subtype.ext (by linarith)
  have hold0 : old 0 = γ 1 := by
    dsimp only [old]; rw [dif_pos (by norm_num)]
    congr 1; ext; norm_num
  have hold1 : old 1 = β 1 := by
    dsimp only [old]; rw [dif_neg (by norm_num)]
    congr 1; ext; norm_num
  have hnew0 : new 0 = old 0 := by
    rw [hold0]; dsimp only [new]; rw [if_pos (by norm_num)]; norm_num
  have hnew1 : new 1 = old 1 := by
    rw [hold1]; dsimp only [new]; rw [if_neg (by norm_num)]; norm_num
  have hold_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖old t‖ < 1 := by
    intro t ht0 ht1
    dsimp only [old]
    split_ifs with hle
    · apply hγ_int
      intro h1; apply ht0; apply Subtype.ext
      have h2 : 1 - 2 * t.1 = 1 := congrArg Subtype.val h1
      change t.1 = 0; linarith
    · apply hβ_int
      intro h1; apply ht1; apply Subtype.ext
      have h2 : 2 * t.1 - 1 = 1 := congrArg Subtype.val h1
      change t.1 = 1; linarith
  have hnew_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖new t‖ < 1 := by
    intro t ht0 ht1
    have ht0' : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have ht1' : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
    dsimp only [new]
    split_ifs with hle
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hγ1_norm, mul_one]
      linarith
    · push Not at hle
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hβ1, mul_one]
      linarith
  obtain ⟨move, hmove_fix, hmove_map⟩ :=
    hCross ⟨hold_cont, hold_inj⟩ ⟨hnew_cont, hnew_inj⟩ hnew0 hnew1
      (hold0.symm ▸ hγ1_norm) (hold1.symm ▸ hβ1) hold_int hnew_int
  let H : ℂ ≃ₜ ℂ := extendClosedSet isClosed_closedBall move (fun z hz =>
    hmove_fix z (mem_sphere_of_mem_frontier_closedBall hz))
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hle : ‖z‖ ≤ 1
    · have hmem : z ∈ closedBall (0 : ℂ) 1 := by rw [Metric.mem_closedBall, dist_zero_right]; exact hle
      rw [extendClosedSet_of_mem isClosed_closedBall move _ hmem]
      exact congrArg Subtype.val (hmove_fix ⟨z, hmem⟩ (le_antisymm hle hz))
    · exact extendClosedSet_of_notMem isClosed_closedBall move _ (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hle)
  · have hmem0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    rw [extendClosedSet_of_mem isClosed_closedBall move _ hmem0]
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hold_half : (0 : ℂ) = old half := by
      dsimp only [old, half]; rw [dif_pos le_rfl]
      have : (⟨1 - 2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 0 := by ext; norm_num
      rw [this, hγ0]
    rw [hmove_map half ⟨0, hmem0⟩ hold_half]
    dsimp only [new, half]; rw [if_pos le_rfl]; norm_num
  · intro t
    have hmem : β t ∈ closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases ht1 : t = 1
      · rw [ht1, hβ1]
      · exact (hβ_int t ht1).le
    rw [extendClosedSet_of_mem isClosed_closedBall move _ hmem]
    by_cases ht0 : t = 0
    · subst ht0
      have hold_half : β 0 = old ⟨1 / 2, by norm_num, by norm_num⟩ := by
        dsimp only [old]; rw [dif_pos le_rfl]
        have : (⟨1 - 2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 0 := by ext; norm_num
        rw [this, hγ0, hβ0]
      rw [hmove_map ⟨1 / 2, by norm_num, by norm_num⟩ ⟨β 0, hmem⟩ hold_half]
      dsimp only [new]; rw [if_pos le_rfl]; simp
    · have ht0' : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
      let s : unitInterval := ⟨(1 + t.1) / 2, by linarith, by linarith [t.2.2]⟩
      have hs_gt : ¬ s.1 ≤ 1 / 2 := by dsimp only [s]; linarith
      have hold_s : β t = old s := by
        dsimp only [old, s]; rw [dif_neg hs_gt]
        congr 1; ext; dsimp only; ring
      rw [hmove_map s ⟨β t, hmem⟩ hold_s]
      dsimp only [new, s]; rw [if_neg hs_gt]
      have h1 : 2 * ((1 + t.1) / 2) - 1 = t.1 := by ring
      rw [h1]
private lemma tame_unit_disk_arc_singleton (hCross : CrosscutHyp)
    (c : ℂ) (hc : ‖c‖ = 1)
    (β : unitInterval → ℂ) (hβ_cont : Continuous β) (hβ_inj : Function.Injective β)
    (hβ0 : β 0 = 0) (hβ1 : ‖β 1‖ = 1) (hβ_int : ∀ t : unitInterval, t ≠ 1 → ‖β t‖ < 1)
    (hβ_avoid : ∀ t : unitInterval, t ≠ 0 → β t ∉ segment ℝ (0 : ℂ) c) :
    ∃ H : ℂ ≃ₜ ℂ,
      (∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) ∧
      (∀ z ∈ segment ℝ (0 : ℂ) c, H z = z) ∧
      ∀ t : unitInterval, H (β t) = (t.1 : ℂ) * β 1 := by
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hrot_ne : -c⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hc0)
  have hrot_norm : ‖-c⁻¹‖ = 1 := by rw [norm_neg, norm_inv, hc, inv_one]
  let rot : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (-c⁻¹) hrot_ne
  let β' : unitInterval → ℂ := rot ∘ β
  have hβ'_norm : ∀ t, ‖β' t‖ = ‖β t‖ := fun t => by
    change ‖(-c⁻¹) * β t‖ = ‖β t‖; rw [norm_mul, hrot_norm, one_mul]
  have hβ'_0 : β' 0 = 0 := by change (-c⁻¹) * β 0 = 0; rw [hβ0, mul_zero]
  have hβ'_1 : ‖β' 1‖ = 1 := (hβ'_norm 1).trans hβ1
  have hβ'_mem : ∀ t, β' t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [Metric.mem_closedBall, dist_zero_right, hβ'_norm]
    by_cases ht1 : t = 1
    · rw [ht1, hβ1]
    · exact (hβ_int t ht1).le
  have hβ'_slit : ∀ t : unitInterval, t ≠ 0 → β' t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    by_contra hnot
    push Not at hnot
    apply hβ_avoid t ht
    have hnorm_le : ‖β' t‖ ≤ 1 := by
      have := Metric.mem_closedBall.mp (hβ'_mem t); simpa [dist_zero_right] using this
    have hneg_eq : β' t = -((‖β' t‖ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.neg_re, Complex.ofReal_re]
        have hsq : ‖β' t‖ ^ 2 = (β' t).re ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hnot.2]; ring
        nlinarith [norm_nonneg (β' t), hnot.1]
      · simp [hnot.2]
    have hβ_eq : β t = (‖β' t‖ : ℝ) • c := by
      have h1 : (-c⁻¹) * β t = -((‖β' t‖ : ℝ) : ℂ) := hneg_eq
      calc β t = (-c) * ((-c⁻¹) * β t) := by
            rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hc0, one_mul]
        _ = (-c) * (-((‖β' t‖ : ℝ) : ℂ)) := by rw [h1]
        _ = (‖β' t‖ : ℝ) • c := by rw [neg_mul_neg, mul_comm]; rfl
    rw [hβ_eq]
    exact ⟨1 - ‖β' t‖, ‖β' t‖, by linarith, norm_nonneg _, by ring, by simp⟩
  let β_HD : unitInterval → HalfDisk := fun t =>
    if t = 0 then ⟨0, by simp [HalfDisk]⟩ else slitLift ⟨β' t, hβ'_mem t⟩
  have hβ_HD_proj : ∀ t, slitProj (β_HD t) = ⟨β' t, hβ'_mem t⟩ := by
    intro t
    by_cases ht : t = 0
    · subst ht; dsimp only [β_HD]; rw [if_pos rfl]
      apply Subtype.ext; change (if (0 : ℂ) = 0 then 0 else _) = β' 0; simp [hβ'_0]
    · dsimp only [β_HD]; rw [if_neg ht]; exact slitProj_slitLift _
  have hβ_HD_cont : Continuous β_HD := by
    have hval_cont : Continuous (fun t : unitInterval => (β_HD t).1) := by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht : t = 0
      · rw [Metric.continuousAt_iff]
        intro ε hε
        have hcont' : ContinuousAt β' 0 := (rot.continuous.comp hβ_cont).continuousAt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont' ε hε
        refine ⟨δ, hδ, fun s hs => ?_⟩
        have hval0 : (β_HD t).1 = 0 := by rw [ht]; dsimp only [β_HD]; rw [if_pos rfl]
        rw [hval0, dist_zero_right]
        by_cases hs0 : s = 0
        · have : (β_HD s).1 = 0 := by rw [hs0]; dsimp only [β_HD]; rw [if_pos rfl]
          rw [this, norm_zero]; exact hε
        · have hnorm_s : ‖(β_HD s).1‖ = ‖β' s‖ := by
            dsimp only [β_HD]; rw [if_neg hs0, slitLift_val_of_slit (hβ'_slit s hs0)]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (slitPlane_add_norm_ne_zero (hβ'_slit s hs0)))]
          rw [hnorm_s]
          have hs' : dist s 0 < δ := ht ▸ hs
          simpa [hβ'_0, dist_zero_right] using hball hs'
      · have hopen : IsOpen {s : unitInterval | s ≠ 0} := isOpen_ne
        have hagree : ∀ᶠ s in 𝓝 t, (β_HD s).1 =
            ((‖β' s‖ / ‖β' s + (‖β' s‖ : ℂ)‖ : ℝ) : ℂ) * (β' s + (‖β' s‖ : ℂ)) := by
          filter_upwards [hopen.mem_nhds ht] with s hs
          dsimp only [β_HD]; rw [if_neg hs, slitLift_val_of_slit (hβ'_slit s hs)]
        rw [continuousAt_congr hagree]
        have hβ'_c : Continuous β' := rot.continuous.comp hβ_cont
        have hadd : Continuous (fun s => β' s + (‖β' s‖ : ℂ)) :=
          hβ'_c.add (Complex.continuous_ofReal.comp (continuous_norm.comp hβ'_c))
        have hdiv : ContinuousAt (fun s => ‖β' s‖ / ‖β' s + (‖β' s‖ : ℂ)‖) t :=
          (continuous_norm.comp hβ'_c).continuousAt.div
            (continuous_norm.comp hadd).continuousAt
            (norm_ne_zero_iff.mpr (slitPlane_add_norm_ne_zero (hβ'_slit t ht)))
        exact (Complex.continuous_ofReal.continuousAt.comp hdiv).mul hadd.continuousAt
    exact Continuous.subtype_mk hval_cont _
  have hβ_HD_inj : Function.Injective β_HD := by
    intro s t hst
    have h1 := congrArg (fun x => (slitProj x).1) hst
    rw [hβ_HD_proj, hβ_HD_proj] at h1
    exact hβ_inj (rot.injective h1)
  set w₁ : HalfDisk := β_HD 1
  have hw₁_norm : ‖w₁.1‖ = 1 := by
    have hproj1 : (slitProj w₁).1 = β' 1 := congrArg Subtype.val (hβ_HD_proj 1)
    have hw₁_ne : w₁.1 ≠ 0 := by
      intro h0
      have : (slitProj w₁).1 = 0 := by
        change (if w₁.1 = 0 then (0 : ℂ) else _) = 0; rw [if_pos h0]
      rw [this] at hproj1
      rw [← hproj1, norm_zero] at hβ'_1
      norm_num at hβ'_1
    have hpn : ‖(slitProj w₁).1‖ = ‖w₁.1‖ := by
      change ‖if w₁.1 = 0 then (0 : ℂ) else (w₁.1 * w₁.1) / (‖w₁.1‖ : ℂ)‖ = ‖w₁.1‖
      rw [if_neg hw₁_ne, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw₁_ne)]
    rw [← hpn, hproj1, hβ'_1]
  have hw₁_re_pos : 0 < w₁.1.re := by
    dsimp only [w₁, β_HD]
    rw [if_neg one_ne_zero, slitLift_val_of_slit (hβ'_slit 1 one_ne_zero),
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.ofReal_re]
    exact mul_pos (div_pos (by rw [hβ'_1]; norm_num)
      (norm_pos_iff.mpr (slitPlane_add_norm_ne_zero (hβ'_slit 1 one_ne_zero))))
      (slitPlane_re_add_norm_pos (hβ'_slit 1 one_ne_zero))
  let new_HD : unitInterval → HalfDisk := fun t =>
    ⟨((t.1 : ℝ) : ℂ) * w₁.1, by
      refine ⟨?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1, hw₁_norm, mul_one]
        exact t.2.2
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg t.2.1 hw₁_re_pos.le⟩
  have hnew_HD_cont : Continuous new_HD :=
    Continuous.subtype_mk ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) _
  have hnew_HD_inj : Function.Injective new_HD := by
    have hw₁_ne0 : w₁.1 ≠ 0 := by intro h; rw [h, norm_zero] at hw₁_norm; norm_num at hw₁_norm
    intro s t hst
    exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hw₁_ne0 (congrArg Subtype.val hst)))
  let old_U : unitInterval → ℂ := fun t => (halfDiskToUnitDisk (β_HD t)).1
  let new_U : unitInterval → ℂ := fun t => (halfDiskToUnitDisk (new_HD t)).1
  have hold_U_cont : Continuous old_U :=
    continuous_subtype_val.comp (halfDiskToUnitDisk.continuous.comp hβ_HD_cont)
  have hold_U_inj : Function.Injective old_U := fun s t h =>
    hβ_HD_inj (halfDiskToUnitDisk.injective (Subtype.ext h))
  have hnew_U_cont : Continuous new_U :=
    continuous_subtype_val.comp (halfDiskToUnitDisk.continuous.comp hnew_HD_cont)
  have hnew_U_inj : Function.Injective new_U := fun s t h =>
    hnew_HD_inj (halfDiskToUnitDisk.injective (Subtype.ext h))
  have hnew0 : new_U 0 = old_U 0 := by
    apply congrArg (fun x => (halfDiskToUnitDisk x).1)
    apply Subtype.ext
    have h0 : (β_HD 0).1 = 0 := by dsimp only [β_HD]; rw [if_pos rfl]
    change ((0 : ℝ) : ℂ) * w₁.1 = (β_HD 0).1
    rw [h0]; simp
  have hnew1 : new_U 1 = old_U 1 := by
    apply congrArg (fun x => (halfDiskToUnitDisk x).1)
    apply Subtype.ext
    change ((1 : ℝ) : ℂ) * w₁.1 = w₁.1; simp
  have hold0_norm : ‖old_U 0‖ = 1 := by
    rw [halfDiskToUnitDisk_norm_eq_one_iff]
    left
    have h0 : (β_HD 0).1 = 0 := by dsimp only [β_HD]; rw [if_pos rfl]
    rw [h0]; rfl
  have hold1_norm : ‖old_U 1‖ = 1 := by
    rw [halfDiskToUnitDisk_norm_eq_one_iff]
    right; exact hw₁_norm
  have hold_U_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖old_U t‖ < 1 := by
    intro t ht0 ht1
    have hle : ‖old_U t‖ ≤ 1 := by
      have h := Metric.mem_closedBall.mp (halfDiskToUnitDisk (β_HD t)).2
      simpa [dist_zero_right] using h
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [halfDiskToUnitDisk_norm_eq_one_iff] at heq
    rcases heq with hre0 | hn1
    · have hre_pos : 0 < (β_HD t).1.re := by
        dsimp only [β_HD]; rw [if_neg ht0, slitLift_val_of_slit (hβ'_slit t ht0),
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.ofReal_re]
        have hbt_ne : β' t ≠ 0 := by
          intro h0; exact ht0 (hβ_inj (rot.injective (h0.trans hβ'_0.symm)))
        exact mul_pos (div_pos (norm_pos_iff.mpr hbt_ne)
          (norm_pos_iff.mpr (slitPlane_add_norm_ne_zero (hβ'_slit t ht0))))
          (slitPlane_re_add_norm_pos (hβ'_slit t ht0))
      linarith
    · have hnorm_eq : ‖(β_HD t).1‖ = ‖β' t‖ := by
        dsimp only [β_HD]; rw [if_neg ht0, slitLift_val_of_slit (hβ'_slit t ht0),
          norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (slitPlane_add_norm_ne_zero (hβ'_slit t ht0)))]
      rw [hnorm_eq, hβ'_norm] at hn1
      linarith [hβ_int t ht1]
  have hnew_U_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖new_U t‖ < 1 := by
    intro t ht0 ht1
    have ht0' : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have ht1' : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
    have hle : ‖new_U t‖ ≤ 1 := by
      have h := Metric.mem_closedBall.mp (halfDiskToUnitDisk (new_HD t)).2
      simpa [dist_zero_right] using h
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [halfDiskToUnitDisk_norm_eq_one_iff] at heq
    rcases heq with hre0 | hn1
    · change (((t.1 : ℝ) : ℂ) * w₁.1).re = 0 at hre0
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre0
      linarith [mul_pos ht0' hw₁_re_pos]
    · change ‖((t.1 : ℝ) : ℂ) * w₁.1‖ = 1 at hn1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0', hw₁_norm, mul_one] at hn1
      linarith
  obtain ⟨move_U, hmove_U_fix, hmove_U_map⟩ :=
    hCross ⟨hold_U_cont, hold_U_inj⟩ ⟨hnew_U_cont, hnew_U_inj⟩
      hnew0 hnew1 hold0_norm hold1_norm hold_U_int hnew_U_int
  let move_HD : HalfDisk ≃ₜ HalfDisk :=
    (halfDiskToUnitDisk.trans move_U).trans halfDiskToUnitDisk.symm
  have hmove_HD_fix : ∀ w : HalfDisk, w.1.re = 0 ∨ ‖w.1‖ = 1 → move_HD w = w := by
    intro w hw
    change halfDiskToUnitDisk.symm (move_U (halfDiskToUnitDisk w)) = w
    rw [hmove_U_fix _ ((halfDiskToUnitDisk_norm_eq_one_iff w).mpr hw), halfDiskToUnitDisk.symm_apply_apply]
  have hmove_HD_map : ∀ t : unitInterval, move_HD (β_HD t) = new_HD t := by
    intro t
    change halfDiskToUnitDisk.symm (move_U (halfDiskToUnitDisk (β_HD t))) = new_HD t
    apply halfDiskToUnitDisk.injective
    rw [halfDiskToUnitDisk.apply_symm_apply]
    exact Subtype.ext (hmove_U_map t (halfDiskToUnitDisk (β_HD t)) rfl)
  let move_D : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    slitDiskDescend move_HD hmove_HD_fix
  have hmove_D_sphere : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → move_D z = z := by
    intro z hz
    classical
    change (if z.1 ∈ Complex.slitPlane then slitProj (move_HD (slitLift z)) else z) = z
    split_ifs with hslit
    · have hnorm_lift : ‖(slitLift z).1‖ = 1 := by
        rw [slitLift_val_of_slit hslit, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (slitPlane_add_norm_ne_zero hslit)), hz]
      rw [hmove_HD_fix _ (Or.inr hnorm_lift), slitProj_slitLift]
    · rfl
  have hmove_D_slit : ∀ z : closedBall (0 : ℂ) 1, z.1 ∉ Complex.slitPlane → move_D z = z := by
    intro z hz
    classical
    change (if z.1 ∈ Complex.slitPlane then slitProj (move_HD (slitLift z)) else z) = z
    rw [if_neg hz]
  let H' : ℂ ≃ₜ ℂ := extendClosedSet isClosed_closedBall move_D (fun z hz =>
    hmove_D_sphere z (mem_sphere_of_mem_frontier_closedBall hz))
  let H : ℂ ≃ₜ ℂ := (rot.trans H').trans rot.symm
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z hz
    change rot.symm (H' (rot z)) = z
    have hrz : 1 ≤ ‖rot z‖ := by
      change 1 ≤ ‖(-c⁻¹) * z‖; rw [norm_mul, hrot_norm, one_mul]; exact hz
    have hH' : H' (rot z) = rot z := by
      by_cases hle : ‖rot z‖ ≤ 1
      · have hmem : rot z ∈ closedBall (0 : ℂ) 1 := by rw [Metric.mem_closedBall, dist_zero_right]; exact hle
        rw [extendClosedSet_of_mem isClosed_closedBall move_D _ hmem]
        exact congrArg Subtype.val (hmove_D_sphere ⟨rot z, hmem⟩ (le_antisymm hle hrz))
      · exact extendClosedSet_of_notMem isClosed_closedBall move_D _ (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hle)
    rw [hH', rot.symm_apply_apply]
  · intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hrz : rot (a • (0 : ℂ) + b • c) = -((b : ℝ) : ℂ) := by
      change (-c⁻¹) * (a • (0 : ℂ) + b • c) = -((b : ℝ) : ℂ)
      rw [smul_zero, zero_add, Complex.real_smul]
      field_simp [hc0]
    have hmem : rot (a • (0 : ℂ) + b • c) ∈ closedBall (0 : ℂ) 1 := by
      rw [hrz, Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hb]; linarith
    have hnot : rot (a • (0 : ℂ) + b • c) ∉ Complex.slitPlane := by
      rw [hrz, Complex.mem_slitPlane_iff]; push Not; exact ⟨by simp [hb], by simp⟩
    change rot.symm (H' (rot (a • (0 : ℂ) + b • c))) = a • (0 : ℂ) + b • c
    rw [extendClosedSet_of_mem isClosed_closedBall move_D _ hmem]
    have hfix' := congrArg Subtype.val (hmove_D_slit ⟨_, hmem⟩ hnot)
    rw [hfix', rot.symm_apply_apply]
  · intro t
    change rot.symm (H' (β' t)) = (t.1 : ℂ) * β 1
    rw [extendClosedSet_of_mem isClosed_closedBall move_D _ (hβ'_mem t)]
    have hstep : (move_D ⟨β' t, hβ'_mem t⟩).1 = ((t.1 : ℝ) : ℂ) * β' 1 := by
      by_cases ht0 : t = 0
      · subst ht0
        have hnot0 : β' 0 ∉ Complex.slitPlane := by rw [hβ'_0]; simp [Complex.mem_slitPlane_iff]
        have := congrArg Subtype.val (hmove_D_slit ⟨β' 0, hβ'_mem 0⟩ hnot0)
        simpa [hβ'_0] using this
      · classical
        have hslit := hβ'_slit t ht0
        have h1 : move_D ⟨β' t, hβ'_mem t⟩ = slitProj (move_HD (β_HD t)) := by
          change (if β' t ∈ Complex.slitPlane then slitProj (move_HD (slitLift ⟨β' t, hβ'_mem t⟩)) else _) = _
          rw [if_pos hslit]
          congr 2
          dsimp only [β_HD]; rw [if_neg ht0]
        rw [h1, hmove_HD_map t]
        have ht0' : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
        have hw₁_ne : w₁.1 ≠ 0 := by intro h; rw [h, norm_zero] at hw₁_norm; norm_num at hw₁_norm
        have hne : ((t.1 : ℝ) : ℂ) * w₁.1 ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0'.ne') hw₁_ne
        change (if ((t.1 : ℝ) : ℂ) * w₁.1 = 0 then (0 : ℂ) else
            (((t.1 : ℝ) : ℂ) * w₁.1 * (((t.1 : ℝ) : ℂ) * w₁.1)) / (‖((t.1 : ℝ) : ℂ) * w₁.1‖ : ℂ)) =
          ((t.1 : ℝ) : ℂ) * β' 1
        rw [if_neg hne, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0', hw₁_norm, mul_one]
        have hproj1 : w₁.1 * w₁.1 = β' 1 := by
          have := congrArg Subtype.val (hβ_HD_proj 1)
          change (if w₁.1 = 0 then (0 : ℂ) else (w₁.1 * w₁.1) / (‖w₁.1‖ : ℂ)) = β' 1 at this
          rw [if_neg hw₁_ne, hw₁_norm] at this
          simpa using this
        have ht_ne : ((t.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0'.ne'
        calc ((t.1 : ℝ) : ℂ) * w₁.1 * (((t.1 : ℝ) : ℂ) * w₁.1) / ((t.1 : ℝ) : ℂ)
            = ((t.1 : ℝ) : ℂ) * (w₁.1 * w₁.1) * ((t.1 : ℝ) : ℂ) / ((t.1 : ℝ) : ℂ) := by ring
          _ = ((t.1 : ℝ) : ℂ) * (w₁.1 * w₁.1) := mul_div_cancel_right₀ _ ht_ne
          _ = ((t.1 : ℝ) : ℂ) * β' 1 := by rw [hproj1]
    rw [hstep]
    change (-c⁻¹)⁻¹ * (((t.1 : ℝ) : ℂ) * ((-c⁻¹) * β 1)) = ((t.1 : ℝ) : ℂ) * β 1
    field_simp [hc0]
private lemma tame_unit_disk_arc_multi (hCross : CrosscutHyp)
    (R : Finset ℂ) (hR_card : 2 ≤ R.card) (hR_unit : ∀ c ∈ R, ‖c‖ = 1)
    (β : unitInterval → ℂ) (hβ_cont : Continuous β) (hβ_inj : Function.Injective β)
    (hβ0 : β 0 = 0) (hβ1 : ‖β 1‖ = 1) (hβ_int : ∀ t : unitInterval, t ≠ 1 → ‖β t‖ < 1)
    (hβ_avoid : ∀ t : unitInterval, t ≠ 0 → ∀ c ∈ R, β t ∉ segment ℝ (0 : ℂ) c) :
    ∃ H : ℂ ≃ₜ ℂ,
      (∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) ∧
      (∀ c ∈ R, ∀ z ∈ segment ℝ (0 : ℂ) c, H z = z) ∧
      ∀ t : unitInterval, H (β t) = (t.1 : ℂ) * β 1 := by
  have hβ1_ne : β 1 ≠ 0 := by intro h; rw [h, norm_zero] at hβ1; norm_num at hβ1
  let rot₁ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (β 1)⁻¹ (inv_ne_zero hβ1_ne)
  have hrot₁_norm : ∀ z, ‖rot₁ z‖ = ‖z‖ := fun z => by
    change ‖(β 1)⁻¹ * z‖ = ‖z‖; rw [norm_mul, norm_inv, hβ1, inv_one, one_mul]
  let angPos : ℂ → ℝ := fun z => if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  have hangPos_range : ∀ c ∈ R, angPos (rot₁ c) ∈ Ioo 0 (2 * Real.pi) := by
    intro c hc
    have hne1 : rot₁ c ≠ 1 := by
      intro h1
      have hc_eq : c = β 1 := by
        calc c = β 1 * ((β 1)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ hβ1_ne, one_mul]
          _ = β 1 * 1 := congrArg (β 1 * ·) h1
          _ = β 1 := mul_one _
      exact hβ_avoid 1 one_ne_zero c hc (hc_eq ▸ right_mem_segment ℝ (0 : ℂ) c)
    have hrc_norm : ‖rot₁ c‖ = 1 := (hrot₁_norm c).trans (hR_unit c hc)
    have harg_ne0 : Complex.arg (rot₁ c) ≠ 0 := by
      intro h0
      have h1 := Complex.norm_mul_exp_arg_mul_I (rot₁ c)
      rw [hrc_norm, h0] at h1
      simp at h1
      exact hne1 h1.symm
    have hmem := Complex.arg_mem_Ioc (rot₁ c)
    dsimp only [angPos]
    split_ifs with hpos
    · exact ⟨hpos, by linarith [Real.pi_pos, hmem.2]⟩
    · have hlt : Complex.arg (rot₁ c) < 0 := lt_of_le_of_ne (not_lt.mp hpos) harg_ne0
      exact ⟨by linarith [hmem.1], by linarith⟩
  have hangPos_exp : ∀ c ∈ R, Complex.exp ((angPos (rot₁ c) : ℂ) * Complex.I) = rot₁ c := by
    intro c hc
    have hrc_norm : ‖rot₁ c‖ = 1 := (hrot₁_norm c).trans (hR_unit c hc)
    have h1 := Complex.norm_mul_exp_arg_mul_I (rot₁ c)
    rw [hrc_norm, Complex.ofReal_one, one_mul] at h1
    dsimp only [angPos]
    split_ifs
    · exact h1
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact h1
  have hangPos_inj : Set.InjOn (fun c => angPos (rot₁ c)) R := by
    intro c₁ hc₁ c₂ hc₂ heq
    dsimp only at heq
    have h1 := hangPos_exp c₁ hc₁
    have h2 := hangPos_exp c₂ hc₂
    rw [heq] at h1
    exact rot₁.injective (h1.symm.trans h2)
  have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c_min, hc_min, hmin_le⟩ := R.exists_min_image (fun c => angPos (rot₁ c)) hR_ne
  obtain ⟨c_max, hc_max, hmax_ge⟩ := R.exists_max_image (fun c => angPos (rot₁ c)) hR_ne
  set θ_min : ℝ := angPos (rot₁ c_min)
  set θ_max : ℝ := angPos (rot₁ c_max)
  have hθ_lt : θ_min < θ_max := by
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
    have hne_ang : angPos (rot₁ c₁) ≠ angPos (rot₁ c₂) := fun h => hne (hangPos_inj hc₁ hc₂ h)
    have h1 := hmin_le c₁ hc₁
    have h2 := hmax_ge c₁ hc₁
    have h3 := hmin_le c₂ hc₂
    have h4 := hmax_ge c₂ hc₂
    rcases lt_or_gt_of_ne hne_ang with h | h <;> linarith
  have hθ_min_pos : 0 < θ_min := (hangPos_range c_min hc_min).1
  have hθ_max_lt : θ_max < 2 * Real.pi := (hangPos_range c_max hc_max).2
  set μ : ℝ := (θ_min + θ_max) / 2 - Real.pi
  set η : ℝ := Real.pi - (θ_max - θ_min) / 2
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hηπ : η < Real.pi := by dsimp only [η]; linarith
  let rot₂ : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (Complex.exp ((-μ : ℂ) * Complex.I)) (Complex.exp_ne_zero _)
  let rot : ℂ ≃ₜ ℂ := rot₁.trans rot₂
  have hrot_norm : ∀ z, ‖rot z‖ = ‖z‖ := fun z => by
    change ‖Complex.exp ((-μ : ℂ) * Complex.I) * rot₁ z‖ = ‖z‖
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, hrot₁_norm]
  have hR_arg_ge : ∀ c ∈ R, η ≤ |Complex.arg (rot c)| := by
    intro c hc
    set αc : ℝ := angPos (rot₁ c)
    have hlo : θ_min ≤ αc := hmin_le c hc
    have hhi : αc ≤ θ_max := hmax_ge c hc
    have hexp : rot c = Complex.exp (((αc - μ : ℝ) : ℂ) * Complex.I) := by
      change Complex.exp ((-μ : ℂ) * Complex.I) * rot₁ c = _
      rw [← hangPos_exp c hc, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hrange : αc - μ ∈ Icc η (2 * Real.pi - η) := by
      dsimp only [μ, η]; constructor <;> linarith
    by_cases hle : αc - μ ≤ Real.pi
    · have harg : Complex.arg (rot c) = αc - μ := by
        rw [hexp]; exact arg_exp_ofReal_mul_I ⟨by linarith [hrange.1], hle⟩
      rw [harg, abs_of_nonneg (by linarith [hrange.1])]
      exact hrange.1
    · push Not at hle
      have hexp' : rot c = Complex.exp (((αc - μ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [hexp, show (((αc - μ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            ((αc - μ : ℝ) : ℂ) * Complex.I + (-(2 * Real.pi * Complex.I)) by push_cast; ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
      have harg : Complex.arg (rot c) = αc - μ - 2 * Real.pi := by
        rw [hexp']; exact arg_exp_ofReal_mul_I ⟨by linarith, by linarith [hrange.2]⟩
      rw [harg, abs_of_neg (by linarith [hrange.2])]
      linarith [hrange.2]
  have hc_min_arg : Complex.arg (rot c_min) = η := by
    have hexp : rot c_min = Complex.exp ((η : ℂ) * Complex.I) := by
      change Complex.exp ((-μ : ℂ) * Complex.I) * rot₁ c_min = _
      rw [← hangPos_exp c_min hc_min, ← Complex.exp_add]
      congr 1; dsimp only [μ, η, θ_min]; push_cast; ring
    rw [hexp]; exact arg_exp_ofReal_mul_I ⟨by linarith, hηπ.le⟩
  have hc_max_arg : Complex.arg (rot c_max) = -η := by
    have hexp : rot c_max = Complex.exp (((-η : ℝ) : ℂ) * Complex.I) := by
      change Complex.exp ((-μ : ℂ) * Complex.I) * rot₁ c_max = _
      rw [← hangPos_exp c_max hc_max, ← Complex.exp_add]
      have h1 : (-μ : ℂ) * Complex.I + ((θ_max : ℂ) * Complex.I) =
          ((-η : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        dsimp only [μ, η, θ_max]; push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]; exact arg_exp_ofReal_mul_I ⟨by linarith, by linarith⟩
  let β' : unitInterval → ℂ := rot ∘ β
  have hβ'0 : β' 0 = 0 := by
    change Complex.exp ((-μ : ℂ) * Complex.I) * ((β 1)⁻¹ * β 0) = 0; rw [hβ0, mul_zero, mul_zero]
  have hβ'1 : β' 1 = Complex.exp (((-μ : ℝ) : ℂ) * Complex.I) := by
    change Complex.exp ((-μ : ℂ) * Complex.I) * ((β 1)⁻¹ * β 1) = _
    rw [inv_mul_cancel₀ hβ1_ne, mul_one]; push_cast; rfl
  have hβ'1_arg : |Complex.arg (β' 1)| < η := by
    have hμ_lt : |-μ| < η := by
      rw [abs_lt]; dsimp only [μ, η]; constructor <;> linarith
    rw [hβ'1, arg_exp_ofReal_mul_I ⟨by linarith [(abs_lt.mp hμ_lt).1], by linarith [(abs_lt.mp hμ_lt).2]⟩]
    exact hμ_lt
  have hβ'_in_open : ∀ t : unitInterval, t ≠ 0 → |Complex.arg (β' t)| < η := by
    let Ipos : Set unitInterval := {t : unitInterval | 0 < t.1}
    have hIpos_conn : IsPreconnected Ipos := by
      have heq : Ipos = Subtype.val ⁻¹' Ioc (0 : ℝ) 1 := by
        ext t; simp [Ipos, t.2.2]
      have himg : Subtype.val '' Ipos = Ioc (0 : ℝ) 1 := by
        ext x; simp only [mem_image, Ipos, mem_ofPred_eq, mem_Ioc]
        exact ⟨fun ⟨t, ht, h⟩ => h ▸ ⟨ht, t.2.2⟩, fun ⟨h0, h1⟩ => ⟨⟨x, h0.le, h1⟩, h0, rfl⟩⟩
      have hconn_real : IsPreconnected (Ioc (0 : ℝ) 1) := isPreconnected_Ioc
      rw [← himg] at hconn_real
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp hconn_real
    let A : Set ℂ := {z : ℂ | z ≠ 0 ∧ ‖z‖ < 2 ∧ |Complex.arg z| < η}
    let B : Set ℂ := {z : ℂ | z ≠ 0 ∧ η < |Complex.arg z|}
    have hA_open : IsOpen A := by
      have heq : A = Complex.slitPlane ∩ {z : ℂ | ‖z‖ < 2} ∩ {z : ℂ | |Complex.arg z| < η} := by
        ext z; simp only [A, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨hz0, hn, ha⟩; exact ⟨⟨mem_slitPlane_of_abs_arg_lt_pi hz0 (lt_trans ha hηπ), hn⟩, ha⟩
        · rintro ⟨⟨hslit, hn⟩, ha⟩
          exact ⟨fun h => by rw [h] at hslit; simp [Complex.mem_slitPlane_iff] at hslit, hn, ha⟩
      rw [heq, Metric.isOpen_iff]
      rintro z ⟨⟨hslit, hn⟩, ha⟩
      have ha' : |Complex.arg z| < η := ha
      obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp
        (Complex.isOpen_slitPlane.inter (isOpen_lt continuous_norm continuous_const)) z ⟨hslit, hn⟩
      obtain ⟨r₂, hr₂, hb₂⟩ := Metric.continuousAt_iff.mp
        (continuous_abs.continuousAt.comp (Complex.continuousAt_arg hslit)) (η - |Complex.arg z|) (by linarith)
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw => ?_⟩
      rw [Metric.mem_ball] at hw
      refine ⟨hb₁ (Metric.mem_ball.mpr (lt_of_lt_of_le hw (min_le_left _ _))), ?_⟩
      have hd := hb₂ (lt_of_lt_of_le hw (min_le_right _ _))
      rw [Real.dist_eq] at hd
      change |(|Complex.arg w| - |Complex.arg z|)| < η - |Complex.arg z| at hd
      change |Complex.arg w| < η; linarith [(abs_lt.mp hd).2]
    have hB_open : IsOpen B := by
      rw [Metric.isOpen_iff]
      rintro z ⟨hz0, harg⟩
      have hscale : z / (‖z‖ : ℂ) ∉ ClosedSector η := by
        intro hmem
        have hne : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz0 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
        have ha : Complex.arg (z / (‖z‖ : ℂ)) = Complex.arg z := by
          rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr hz0))]
        linarith [ha ▸ hmem.2 hne]
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isClosed_closedSector hη0 hηπ).isOpen_compl _ hscale
      have hcont_div : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
        continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))
      obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp hcont_div r hr
      refine ⟨min δ ‖z‖, lt_min hδ (norm_pos_iff.mpr hz0), fun w hw => ?_⟩
      have hw0 : w ≠ 0 := by
        intro h0; subst h0; rw [Metric.mem_ball, dist_zero_left] at hw
        exact lt_irrefl ‖z‖ (lt_of_lt_of_le hw (min_le_right _ _))
      refine ⟨hw0, ?_⟩
      have hnot := hball (hδb (lt_of_lt_of_le hw (min_le_left _ _)))
      have hwn : ‖w / (‖w‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hw0),
          div_self (norm_ne_zero_iff.mpr hw0)]
      have hwne : w / (‖w‖ : ℂ) ≠ 0 := div_ne_zero hw0 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
      have ha : Complex.arg (w / (‖w‖ : ℂ)) = Complex.arg w := by
        rw [div_eq_inv_mul, ← Complex.ofReal_inv, Complex.arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr hw0))]
      by_contra hle; push Not at hle
      exact hnot ⟨hwn.le, fun _ => ha ▸ hle⟩
    have hcov : β' '' Ipos ⊆ A ∪ B := by
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : t ≠ 0 := fun h => by rw [h] at ht; exact lt_irrefl (0 : ℝ) ht
      have hne0 : β' t ≠ 0 := fun h => ht0 (hβ_inj (rot.injective (h.trans hβ'0.symm)))
      have hnorm_le1 : ‖β' t‖ ≤ 1 := by
        change ‖rot (β t)‖ ≤ 1
        rw [hrot_norm]; by_cases ht1 : t = 1
        · rw [ht1, hβ1]
        · exact (hβ_int t ht1).le
      by_cases hlt : |Complex.arg (β' t)| < η
      · exact Or.inl ⟨hne0, by linarith, hlt⟩
      · by_cases hgt : η < |Complex.arg (β' t)|
        · exact Or.inr ⟨hne0, hgt⟩
        · exfalso
          have heq : |Complex.arg (β' t)| = η := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          rcases eq_or_eq_neg_of_abs_eq heq with hpos_a | hneg_a
          · apply hβ_avoid t ht0 c_min hc_min
            have h1 : β' t = (‖β' t‖ : ℝ) • rot c_min := by
              have hb := Complex.norm_mul_exp_arg_mul_I (β' t)
              have hc := Complex.norm_mul_exp_arg_mul_I (rot c_min)
              rw [hrot_norm, hR_unit c_min hc_min, Complex.ofReal_one, one_mul, hc_min_arg] at hc
              rw [hpos_a, hc] at hb
              exact hb.symm
            have h2 : β t = (‖β' t‖ : ℝ) • c_min := rot.injective (by
              have hlin : rot ((‖β' t‖ : ℝ) • c_min) = (‖β' t‖ : ℝ) • rot c_min := by
                change Complex.exp ((-μ : ℂ) * Complex.I) * ((β 1)⁻¹ * ((‖β' t‖ : ℝ) • c_min)) =
                  (‖β' t‖ : ℝ) • (Complex.exp ((-μ : ℂ) * Complex.I) * ((β 1)⁻¹ * c_min))
                simp [Complex.real_smul]; ring
              rw [hlin]; exact h1)
            rw [h2]; exact ⟨1 - ‖β' t‖, ‖β' t‖, by linarith, norm_nonneg _, by ring, by simp⟩
          · apply hβ_avoid t ht0 c_max hc_max
            have h1 : β' t = (‖β' t‖ : ℝ) • rot c_max := by
              have hb := Complex.norm_mul_exp_arg_mul_I (β' t)
              have hc := Complex.norm_mul_exp_arg_mul_I (rot c_max)
              rw [hrot_norm, hR_unit c_max hc_max, Complex.ofReal_one, one_mul, hc_max_arg] at hc
              rw [hneg_a, hc] at hb
              exact hb.symm
            have h2 : β t = (‖β' t‖ : ℝ) • c_max := rot.injective (by
              have hlin : rot ((‖β' t‖ : ℝ) • c_max) = (‖β' t‖ : ℝ) • rot c_max := by
                change Complex.exp ((-μ : ℂ) * Complex.I) * ((β 1)⁻¹ * ((‖β' t‖ : ℝ) • c_max)) =
                  (‖β' t‖ : ℝ) • (Complex.exp ((-μ : ℂ) * Complex.I) * ((β 1)⁻¹ * c_max))
                simp [Complex.real_smul]; ring
              rw [hlin]; exact h1)
            rw [h2]; exact ⟨1 - ‖β' t‖, ‖β' t‖, by linarith, norm_nonneg _, by ring, by simp⟩
    intro t ht0
    have ht_pos : t ∈ Ipos := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have hmem_AB := hcov ⟨t, ht_pos, rfl⟩
    rcases hmem_AB with hA | hB
    · exact hA.2.2
    · exfalso
      have hconn_img : IsPreconnected (β' '' Ipos) :=
        hIpos_conn.image β' (rot.continuous.comp hβ_cont).continuousOn
      have hneA : ((β' '' Ipos) ∩ A).Nonempty := by
        refine ⟨β' 1, ⟨1, show (0 : ℝ) < (1 : unitInterval).1 from zero_lt_one, rfl⟩, ?_, ?_, hβ'1_arg⟩
        · rw [hβ'1]; exact Complex.exp_ne_zero _
        · change ‖rot (β 1)‖ < 2; rw [hrot_norm, hβ1]; norm_num
      have hneB : ((β' '' Ipos) ∩ B).Nonempty := ⟨β' t, ⟨t, ht_pos, rfl⟩, hB⟩
      obtain ⟨z, _, hzA, hzB⟩ := hconn_img A B hA_open hB_open hcov hneA hneB
      linarith [hzA.2.2, hzB.2]
  let Φ : ClosedSector η ≃ₜ closedBall (0 : ℂ) 1 :=
    (sectorToHalfDisk η hη0 hηπ).trans halfDiskToUnitDisk
  have hΦ_bdry : ∀ z : ClosedSector η,
      ‖(Φ z : ℂ)‖ = 1 ↔ z.1 = 0 ∨ ‖z.1‖ = 1 ∨ |Complex.arg z.1| = η := fun z =>
    (halfDiskToUnitDisk_norm_eq_one_iff _).trans (sectorToHalfDisk_bdry hη0 hηπ z)
  have hβ'_norm : ∀ t, ‖β' t‖ = ‖β t‖ := fun t => hrot_norm (β t)
  have hβ'_mem_S : ∀ t : unitInterval, β' t ∈ ClosedSector η := fun t => by
    refine ⟨?_, fun hne => ?_⟩
    · rw [hβ'_norm]; by_cases ht1 : t = 1
      · rw [ht1, hβ1]
      · exact (hβ_int t ht1).le
    · have ht0 : t ≠ 0 := fun h => hne (h ▸ hβ'0)
      exact (hβ'_in_open t ht0).le
  have hnew'_mem_S : ∀ t : unitInterval, ((t.1 : ℝ) : ℂ) * β' 1 ∈ ClosedSector η := fun t => by
    refine ⟨?_, fun hne => ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1, hβ'_norm, hβ1, mul_one]
      exact t.2.2
    · have ht0 : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => hne (by rw [← h]; simp))
      rw [Complex.arg_real_mul _ ht0]; exact hβ'1_arg.le
  let old_U : unitInterval → ℂ := fun t => (Φ ⟨β' t, hβ'_mem_S t⟩).1
  let new_U : unitInterval → ℂ := fun t => (Φ ⟨((t.1 : ℝ) : ℂ) * β' 1, hnew'_mem_S t⟩).1
  have hold_U_cont : Continuous old_U :=
    continuous_subtype_val.comp (Φ.continuous.comp (Continuous.subtype_mk (rot.continuous.comp hβ_cont) _))
  have hold_U_inj : Function.Injective old_U := fun s t h =>
    hβ_inj (rot.injective (congrArg Subtype.val (Φ.injective (Subtype.ext h))))
  have hnew_U_cont : Continuous new_U :=
    continuous_subtype_val.comp (Φ.continuous.comp (Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const) _))
  have hnew_U_inj : Function.Injective new_U := by
    have hβ'1_ne : β' 1 ≠ 0 := by rw [hβ'1]; exact Complex.exp_ne_zero _
    intro s t h
    have h1 := congrArg Subtype.val (Φ.injective (Subtype.ext h))
    exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hβ'1_ne h1))
  have hnew0 : new_U 0 = old_U 0 := by
    apply congrArg (fun x => (Φ x).1); apply Subtype.ext; change ((0 : ℝ) : ℂ) * β' 1 = β' 0; simp [hβ'0]
  have hnew1 : new_U 1 = old_U 1 := by
    apply congrArg (fun x => (Φ x).1); apply Subtype.ext; change ((1 : ℝ) : ℂ) * β' 1 = β' 1; simp
  have hold0_norm : ‖old_U 0‖ = 1 := (hΦ_bdry _).mpr (Or.inl hβ'0)
  have hold1_norm : ‖old_U 1‖ = 1 := (hΦ_bdry _).mpr (Or.inr (Or.inl ((hβ'_norm 1).trans hβ1)))
  have hold_U_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖old_U t‖ < 1 := by
    intro t ht0 ht1
    have hle : ‖old_U t‖ ≤ 1 := by
      have h := Metric.mem_closedBall.mp (Φ ⟨β' t, hβ'_mem_S t⟩).2
      simpa [dist_zero_right] using h
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [hΦ_bdry] at heq
    rcases heq with h0 | hn1 | ha
    · exact ht0 (hβ_inj (rot.injective (h0.trans hβ'0.symm)))
    · change ‖β' t‖ = 1 at hn1; rw [hβ'_norm] at hn1; linarith [hβ_int t ht1]
    · linarith [hβ'_in_open t ht0]
  have hnew_U_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖new_U t‖ < 1 := by
    intro t ht0 ht1
    have ht0' : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have ht1' : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
    have hle : ‖new_U t‖ ≤ 1 := by
      have h := Metric.mem_closedBall.mp (Φ ⟨((t.1 : ℝ) : ℂ) * β' 1, hnew'_mem_S t⟩).2
      simpa [dist_zero_right] using h
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [hΦ_bdry] at heq
    rcases heq with h0 | hn1 | ha
    · have hβ'1_ne : β' 1 ≠ 0 := by rw [hβ'1]; exact Complex.exp_ne_zero _
      rcases mul_eq_zero.mp h0 with ht | h1
      · linarith [Complex.ofReal_eq_zero.mp ht]
      · exact hβ'1_ne h1
    · change ‖((t.1 : ℝ) : ℂ) * β' 1‖ = 1 at hn1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0', hβ'_norm, hβ1, mul_one] at hn1
      linarith
    · change |Complex.arg (((t.1 : ℝ) : ℂ) * β' 1)| = η at ha
      rw [Complex.arg_real_mul _ ht0'] at ha
      linarith
  obtain ⟨move_U, hmove_U_fix, hmove_U_map⟩ :=
    hCross ⟨hold_U_cont, hold_U_inj⟩ ⟨hnew_U_cont, hnew_U_inj⟩
      hnew0 hnew1 hold0_norm hold1_norm hold_U_int hnew_U_int
  let move_S : ClosedSector η ≃ₜ ClosedSector η := (Φ.trans move_U).trans Φ.symm
  have hmove_S_fix_bdry : ∀ z : ClosedSector η,
      (z.1 = 0 ∨ ‖z.1‖ = 1 ∨ |Complex.arg z.1| = η) → move_S z = z := by
    intro z hz
    change Φ.symm (move_U (Φ z)) = z
    rw [hmove_U_fix _ ((hΦ_bdry z).mpr hz), Φ.symm_apply_apply]
  let H' : ℂ ≃ₜ ℂ := extendClosedSet (isClosed_closedSector hη0 hηπ) move_S (fun z hz =>
    hmove_S_fix_bdry z (mem_bdry_of_mem_frontier_closedSector hη0 hηπ z.2 hz))
  let H : ℂ ≃ₜ ℂ := (rot.trans H').trans rot.symm
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z hz
    change rot.symm (H' (rot z)) = z
    have hrz : 1 ≤ ‖rot z‖ := by rw [hrot_norm]; exact hz
    have hH' : H' (rot z) = rot z := by
      by_cases hmem : rot z ∈ ClosedSector η
      · rw [extendClosedSet_of_mem (isClosed_closedSector hη0 hηπ) move_S _ hmem]
        exact congrArg Subtype.val (hmove_S_fix_bdry ⟨rot z, hmem⟩ (Or.inr (Or.inl (le_antisymm hmem.1 hrz))))
      · exact extendClosedSet_of_notMem (isClosed_closedSector hη0 hηπ) move_S _ hmem
    rw [hH', rot.symm_apply_apply]
  · intro c hc z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    change rot.symm (H' (rot (a • (0 : ℂ) + b • c))) = a • (0 : ℂ) + b • c
    have hrz : rot (a • (0 : ℂ) + b • c) = ((b : ℝ) : ℂ) * rot c := by
      change Complex.exp ((-μ : ℂ) * Complex.I) * ((β 1)⁻¹ * (a • (0 : ℂ) + b • c)) =
        ((b : ℝ) : ℂ) * (Complex.exp ((-μ : ℂ) * Complex.I) * ((β 1)⁻¹ * c))
      simp [Complex.real_smul]; ring
    have hH' : H' (rot (a • (0 : ℂ) + b • c)) = rot (a • (0 : ℂ) + b • c) := by
      by_cases hmem : rot (a • (0 : ℂ) + b • c) ∈ ClosedSector η
      · rw [extendClosedSet_of_mem (isClosed_closedSector hη0 hηπ) move_S _ hmem]
        by_cases hb0 : b = 0
        · have hz0 : rot (a • (0 : ℂ) + b • c) = 0 := by rw [hrz, hb0]; simp
          exact congrArg Subtype.val (hmove_S_fix_bdry ⟨_, hmem⟩ (Or.inl hz0))
        · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have harg_eq : Complex.arg (rot (a • (0 : ℂ) + b • c)) = Complex.arg (rot c) := by
            rw [hrz, Complex.arg_real_mul _ hb_pos]
          have hne0 : rot (a • (0 : ℂ) + b • c) ≠ 0 := by
            rw [hrz]
            refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hb_pos.ne') ?_
            intro h0; have := hrot_norm c; rw [h0, norm_zero] at this
            linarith [hR_unit c hc]
          have hle : |Complex.arg (rot (a • (0 : ℂ) + b • c))| ≤ η := hmem.2 hne0
          have hge : η ≤ |Complex.arg (rot (a • (0 : ℂ) + b • c))| := harg_eq ▸ hR_arg_ge c hc
          exact congrArg Subtype.val (hmove_S_fix_bdry ⟨_, hmem⟩ (Or.inr (Or.inr (le_antisymm hle hge))))
      · exact extendClosedSet_of_notMem (isClosed_closedSector hη0 hηπ) move_S _ hmem
    rw [hH', rot.symm_apply_apply]
  · intro t
    change rot.symm (H' (β' t)) = (t.1 : ℂ) * β 1
    rw [extendClosedSet_of_mem (isClosed_closedSector hη0 hηπ) move_S _ (hβ'_mem_S t)]
    have hmap : (move_S ⟨β' t, hβ'_mem_S t⟩).1 = ((t.1 : ℝ) : ℂ) * β' 1 := by
      have h1 : move_S ⟨β' t, hβ'_mem_S t⟩ = ⟨((t.1 : ℝ) : ℂ) * β' 1, hnew'_mem_S t⟩ := by
        apply Φ.injective
        change Φ (Φ.symm (move_U (Φ ⟨β' t, hβ'_mem_S t⟩))) = _
        rw [Φ.apply_symm_apply]
        exact Subtype.ext (hmove_U_map t (Φ ⟨β' t, hβ'_mem_S t⟩) rfl)
      exact congrArg Subtype.val h1
    rw [hmap]
    have hlin : rot.symm (((t.1 : ℝ) : ℂ) * β' 1) = ((t.1 : ℝ) : ℂ) * rot.symm (β' 1) := by
      change (β 1)⁻¹⁻¹ * ((Complex.exp ((-μ : ℂ) * Complex.I))⁻¹ * (((t.1 : ℝ) : ℂ) * β' 1)) =
        ((t.1 : ℝ) : ℂ) * ((β 1)⁻¹⁻¹ * ((Complex.exp ((-μ : ℂ) * Complex.I))⁻¹ * β' 1))
      ring
    rw [hlin]
    change ((t.1 : ℝ) : ℂ) * rot.symm (rot (β 1)) = ((t.1 : ℝ) : ℂ) * β 1
    rw [rot.symm_apply_apply]
private lemma tame_unit_disk_arc (hStraight : StraightHyp) (hCross : CrosscutHyp)
    (R : Finset ℂ) (hR_unit : ∀ c ∈ R, ‖c‖ = 1)
    (β : unitInterval → ℂ) (hβ_cont : Continuous β) (hβ_inj : Function.Injective β)
    (hβ0 : β 0 = 0) (hβ1 : ‖β 1‖ = 1) (hβ_int : ∀ t : unitInterval, t ≠ 1 → ‖β t‖ < 1)
    (hβ_avoid : ∀ t : unitInterval, t ≠ 0 → ∀ c ∈ R, β t ∉ segment ℝ (0 : ℂ) c) :
    ∃ H : ℂ ≃ₜ ℂ,
      (∀ z : ℂ, 1 ≤ ‖z‖ → H z = z) ∧
      H 0 = 0 ∧
      (∀ c ∈ R, ∀ z ∈ segment ℝ (0 : ℂ) c, H z = z) ∧
      ∀ t : unitInterval, H (β t) = (t.1 : ℂ) * β 1 := by
  by_cases h0 : R.card = 0
  · obtain ⟨H, h1, h2, h3⟩ := tame_unit_disk_arc_empty hStraight hCross β hβ_cont hβ_inj hβ0 hβ1 hβ_int
    have hRe : R = ∅ := Finset.card_eq_zero.mp h0
    exact ⟨H, h1, h2, fun c hc => absurd (hRe ▸ hc) (Finset.notMem_empty c), h3⟩
  · by_cases h1 : R.card = 1
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨H, hA, hB, hC⟩ := tame_unit_disk_arc_singleton hCross c
        (hR_unit c (Finset.mem_singleton_self c)) β hβ_cont hβ_inj hβ0 hβ1 hβ_int
        (fun t ht => hβ_avoid t ht c (Finset.mem_singleton_self c))
      refine ⟨H, hA, hB 0 (left_mem_segment _ _ _), fun c' hc' z hz => ?_, hC⟩
      rw [Finset.mem_singleton.mp hc'] at hz
      exact hB z hz
    · obtain ⟨H, hA, hB, hC⟩ := tame_unit_disk_arc_multi hCross R (by omega) hR_unit
        β hβ_cont hβ_inj hβ0 hβ1 hβ_int hβ_avoid
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      exact ⟨H, hA, hB c hc 0 (left_mem_segment _ _ _), hB, hC⟩
private abbrev GraphReal (m : ℕ) (G : SimpleGraph (Fin m)) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ u v : Fin m, (u = v ∨ G.Adj u v) ∧ ∀ w, x w ≠ 0 → w = u ∨ w = v}
private noncomputable abbrev affineGraphMapC {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → ℂ) (x : GraphReal m G) : ℂ :=
  ∑ v : Fin m, x.1 v • p v
private noncomputable def vertexPtG {m : ℕ} {G : SimpleGraph (Fin m)} (v : Fin m) : GraphReal m G :=
  ⟨fun w => if w = v then 1 else 0,
    fun w => by dsimp only; split_ifs <;> norm_num,
    by simp,
    ⟨v, v, Or.inl rfl, fun w hw => by
      dsimp only at hw; by_contra hne; push Not at hne; exact hw (if_neg hne.1)⟩⟩
private lemma affineGraphMapC_vertexPtG {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → ℂ) (v : Fin m) :
    affineGraphMapC (G := G) p (vertexPtG v) = p v := by
  change (∑ w : Fin m, (if w = v then (1 : ℝ) else 0) • p w) = p v
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw; simp [hw]
  · intro h; exact absurd (Finset.mem_univ v) h
private noncomputable def edgePtG {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (huv : G.Adj u v) (t : unitInterval) : GraphReal m G :=
  ⟨fun w => if w = u then 1 - t.1 else if w = v then t.1 else 0,
    fun w => by dsimp only; split_ifs <;> linarith [t.2.1, t.2.2],
    by
      have hne : u ≠ v := huv.ne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), if_pos rfl,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
          if_neg hne.symm, if_pos rfl]
      have hz : ∑ w ∈ (Finset.univ.erase u).erase v,
          (if w = u then 1 - t.1 else if w = v then t.1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        rw [if_neg (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
            if_neg (Finset.mem_erase.mp hw).1]
      rw [hz]; ring,
    ⟨u, v, Or.inr huv, fun w hw => by
      dsimp only at hw; by_contra hne; push Not at hne
      rw [if_neg hne.1, if_neg hne.2] at hw; exact hw rfl⟩⟩
private lemma affineGraphMapC_edgePtG {m : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (p : Fin m → ℂ) (huv : G.Adj u v) (t : unitInterval) :
    affineGraphMapC (G := G) p (edgePtG huv t) = (1 - t.1) • p u + t.1 • p v := by
  have hne : u ≠ v := huv.ne
  change (∑ w : Fin m, (if w = u then 1 - t.1 else if w = v then t.1 else 0) • p w) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), if_pos rfl,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩),
      if_neg hne.symm, if_pos rfl]
  have hz : ∑ w ∈ (Finset.univ.erase u).erase v,
      (if w = u then 1 - t.1 else if w = v then t.1 else 0) • p w = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [if_neg (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
        if_neg (Finset.mem_erase.mp hw).1, zero_smul]
  rw [hz, add_zero]
private lemma mem_range_affineGraphMapC_iff {m : ℕ} {G : SimpleGraph (Fin m)}
    (p : Fin m → ℂ) (z : ℂ) :
    z ∈ Set.range (affineGraphMapC (G := G) p) ↔
      (∃ w : Fin m, z = p w) ∨ (∃ a b : Fin m, G.Adj a b ∧ z ∈ segment ℝ (p a) (p b)) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, b, hab, hsupp⟩ := x.2.2.2
    rcases hab with rfl | hadj
    · left; refine ⟨a, ?_⟩
      change (∑ w : Fin m, x.1 w • p w) = p a
      have hx1 : x.1 a = 1 := by
        have hsum := x.2.2.1
        rw [Finset.sum_eq_single a] at hsum
        · exact hsum
        · intro w _ hwa; by_contra hne; rcases hsupp w hne with rfl | rfl <;> exact hwa rfl
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [Finset.sum_eq_single a, hx1, one_smul]
      · intro w _ hwa; by_contra hne
        have hxw : x.1 w ≠ 0 := fun h => hne (by rw [h, zero_smul])
        rcases hsupp w hxw with rfl | rfl <;> exact hwa rfl
      · intro h; exact absurd (Finset.mem_univ a) h
    · right; refine ⟨a, b, hadj, x.1 a, x.1 b, x.2.1 a, x.2.1 b, ?_, ?_⟩
      · have hsum := x.2.2.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ b⟩)] at hsum
        have hz : ∑ w ∈ (Finset.univ.erase a).erase b, x.1 w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          by_contra hne
          rcases hsupp w hne with rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 rfl
          · exact (Finset.mem_erase.mp hw).1 rfl
        linarith
      · change x.1 a • p a + x.1 b • p b = ∑ w : Fin m, x.1 w • p w
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ b⟩)]
        have hz : ∑ w ∈ (Finset.univ.erase a).erase b, x.1 w • p w = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have h0 : x.1 w = 0 := by
            by_contra hne
            rcases hsupp w hne with rfl | rfl
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 rfl
            · exact (Finset.mem_erase.mp hw).1 rfl
          rw [h0, zero_smul]
        rw [hz, add_zero]
  · rintro (⟨w, rfl⟩ | ⟨a, b, hadj, s, t, hs, ht, hst, rfl⟩)
    · exact ⟨vertexPtG w, affineGraphMapC_vertexPtG p w⟩
    · refine ⟨edgePtG hadj ⟨t, ht, by linarith⟩, ?_⟩
      rw [affineGraphMapC_edgePtG]
      change (1 - t) • p a + t • p b = s • p a + t • p b
      rw [show 1 - t = s by linarith]
private lemma isCompact_segment_C (a b : ℂ) : IsCompact (segment ℝ a b) := by
  have heq : segment ℝ a b = (fun t : unitInterval => (1 - t.1) • a + t.1 • b) '' univ := by
    ext z; simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨u, v, hu, hv, huv, rfl⟩
      refine ⟨⟨v, hv, by linarith⟩, ?_⟩
      change (1 - v) • a + v • b = u • a + v • b
      rw [show 1 - v = u by linarith]
    · rintro ⟨t, rfl⟩
      exact ⟨1 - t.1, t.1, by linarith [t.2.2], t.2.1, by ring, rfl⟩
  rw [heq]
  exact isCompact_univ.image (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const))
private lemma isCompact_range_affineGraphMapC {m : ℕ} {G : SimpleGraph (Fin m)} (p : Fin m → ℂ) :
    IsCompact (Set.range (affineGraphMapC (G := G) p)) := by
  classical
  have heq : Set.range (affineGraphMapC (G := G) p) =
      (⋃ w : Fin m, {p w}) ∪
      ⋃ ab ∈ (Finset.univ.filter (fun ab : Fin m × Fin m => G.Adj ab.1 ab.2)),
        segment ℝ (p ab.1) (p ab.2) := by
    ext z
    rw [mem_range_affineGraphMapC_iff]
    simp only [mem_union, mem_iUnion, mem_singleton_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.exists, exists_prop]
  rw [heq]
  exact (isCompact_iUnion fun _ => isCompact_singleton).union
    (Finset.finite_toSet _ |>.isCompact_biUnion fun ab _ => isCompact_segment_C (p ab.1) (p ab.2))
private lemma p_inj_of_affineGraphMapC_inj {m : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → ℂ}
    (hp : Function.Injective (affineGraphMapC (G := G) p)) : Function.Injective p := by
  intro a b hab
  have h1 : affineGraphMapC (G := G) p (vertexPtG a) = affineGraphMapC (G := G) p (vertexPtG b) := by
    rw [affineGraphMapC_vertexPtG, affineGraphMapC_vertexPtG, hab]
  have h2 := congrArg (fun x : GraphReal m G => x.1 a) (hp h1)
  change (if a = a then (1 : ℝ) else 0) = (if a = b then 1 else 0) at h2
  rw [if_pos rfl] at h2
  by_contra hne
  rw [if_neg hne] at h2
  norm_num at h2
private lemma vertex_not_mem_nonincident_segment {m : ℕ} {G : SimpleGraph (Fin m)} {p : Fin m → ℂ}
    (hp : Function.Injective (affineGraphMapC (G := G) p))
    {u a b : Fin m} (hab : G.Adj a b) (hua : u ≠ a) (hub : u ≠ b) :
    p u ∉ segment ℝ (p a) (p b) := by
  rintro ⟨s, t, hs, ht, hst, heq⟩
  have h1 : affineGraphMapC (G := G) p (vertexPtG u) =
      affineGraphMapC (G := G) p (edgePtG hab ⟨t, ht, by linarith⟩) := by
    rw [affineGraphMapC_vertexPtG, affineGraphMapC_edgePtG]
    change p u = (1 - t) • p a + t • p b
    rw [show 1 - t = s by linarith, heq]
  have h2 := congrArg (fun x : GraphReal m G => x.1 u) (hp h1)
  change (if u = u then (1 : ℝ) else 0) = (if u = a then 1 - t else if u = b then t else 0) at h2
  rw [if_pos rfl, if_neg hua, if_neg hub] at h2
  norm_num at h2
private lemma tame_endpoint (hStraight : StraightHyp) (hCross : CrosscutHyp)
    {m : ℕ} {G : SimpleGraph (Fin m)} (p : Fin m → ℂ)
    (hp_inj : Function.Injective (affineGraphMapC (G := G) p))
    {u v : Fin m} (huv_ne : u ≠ v) (_huv_not : ¬ G.Adj u v)
    (α : unitInterval → ℂ) (hα_cont : Continuous α) (hα_inj : Function.Injective α)
    (hα0 : α 0 = p u) (hα1 : α 1 = p v)
    (hα_disj : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → α t ∉ Set.range (affineGraphMapC (G := G) p))
    (r_bound : ℝ) (hr_bound : 0 < r_bound) :
    ∃ (r : ℝ) (_ : 0 < r) (_ : r < r_bound) (H : ℂ ≃ₜ ℂ) (t_u : unitInterval),
      0 < t_u.1 ∧ t_u.1 < 1 ∧
      dist (α t_u) (p u) = r ∧
      (∀ z : ℂ, r ≤ dist z (p u) → H z = z) ∧
      (∀ y ∈ Set.range (affineGraphMapC (G := G) p), H y = y) ∧
      (∀ t : unitInterval, t.1 ≤ t_u.1 →
        H (α t) = (1 - t.1 / t_u.1) • p u + (t.1 / t_u.1) • α t_u) := by
  classical
  have hp_v_inj := p_inj_of_affineGraphMapC_inj hp_inj
  have hrad_vert : ∀ w : Fin m, w ≠ u → 0 < dist (p u) (p w) := fun w hw =>
    dist_pos.mpr (fun h => hw (hp_v_inj h.symm))
  have hrad_edge : ∀ ab : Fin m × Fin m, (G.Adj ab.1 ab.2 ∧ u ≠ ab.1 ∧ u ≠ ab.2) →
      ∃ ρ : ℝ, 0 < ρ ∧ Disjoint (closedBall (p u) ρ) (segment ℝ (p ab.1) (p ab.2)) := by
    rintro ⟨a, b⟩ ⟨hab, hua, hub⟩
    have hnot := vertex_not_mem_nonincident_segment hp_inj hab hua hub
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isClosed_segment_C (p a) (p b)).isOpen_compl (p u) hnot
    refine ⟨ρ / 2, half_pos hρ, Set.disjoint_left.mpr fun z hz hseg => ?_⟩
    exact hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hρ))) hseg
  let E_noninc : Finset (Fin m × Fin m) :=
    Finset.univ.filter (fun ab : Fin m × Fin m => G.Adj ab.1 ab.2 ∧ u ≠ ab.1 ∧ u ≠ ab.2)
  choose ρ_e hρ_e_pos hρ_e_disj using hrad_edge
  let rads_v : Finset ℝ := (Finset.univ.filter (· ≠ u)).image (fun w => dist (p u) (p w) / 2)
  let rads_e : Finset ℝ := E_noninc.attach.image (fun x =>
    ρ_e x.1 (Finset.mem_filter.mp (show x.1 ∈ Finset.univ.filter _ from x.2)).2)
  let Rset : Finset ℝ := insert (r_bound / 2) (rads_v ∪ rads_e)
  have hRset_ne : Rset.Nonempty := Finset.insert_nonempty _ _
  set r : ℝ := Rset.inf' hRset_ne id
  have hr_pos : 0 < r := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact half_pos hr_bound
    · rcases Finset.mem_union.mp hx' with hv | he
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        exact half_pos (hrad_vert w (Finset.mem_filter.mp hw).2)
      · obtain ⟨ab, _, rfl⟩ := Finset.mem_image.mp he
        exact hρ_e_pos ab.1 (Finset.mem_filter.mp ab.2).2
  have hr_lt_bound : r < r_bound := by
    have hle : r ≤ r_bound / 2 := Finset.inf'_le id (Finset.mem_insert_self _ _)
    linarith
  have hr_lt_vert : ∀ w : Fin m, w ≠ u → r < dist (p u) (p w) := by
    intro w hw
    have hmem : dist (p u) (p w) / 2 ∈ Rset :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩))
    have hle : r ≤ dist (p u) (p w) / 2 := Finset.inf'_le id hmem
    linarith [hrad_vert w hw]
  have hr_disj_edge : ∀ a b : Fin m, G.Adj a b → u ≠ a → u ≠ b →
      Disjoint (closedBall (p u) r) (segment ℝ (p a) (p b)) := by
    intro a b hab hua hub
    have hab_mem : (a, b) ∈ E_noninc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hua, hub⟩
    have hmem : ρ_e (a, b) ⟨hab, hua, hub⟩ ∈ Rset :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨(a, b), hab_mem⟩, Finset.mem_attach _ _, rfl⟩))
    have hle : r ≤ ρ_e (a, b) ⟨hab, hua, hub⟩ := Finset.inf'_le id hmem
    exact (hρ_e_disj (a, b) ⟨hab, hua, hub⟩).mono_left (Metric.closedBall_subset_closedBall hle)
  let S : Set ℝ := Subtype.val '' {t : unitInterval | r ≤ dist (α t) (p u)}
  have hS_ne : S.Nonempty := ⟨1, 1, by
    change r ≤ dist (α 1) (p u); rw [hα1, dist_comm]; exact (hr_lt_vert v huv_ne.symm).le, rfl⟩
  have hS_closed : IsClosed S := by
    have h1 : IsCompact {t : unitInterval | r ≤ dist (α t) (p u)} :=
      isCompact_univ.of_isClosed_subset
        (isClosed_le continuous_const (hα_cont.dist continuous_const)) (subset_univ _)
    exact (h1.image continuous_subtype_val).isClosed
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.2.1⟩
  set t_u_val := sInf S
  obtain ⟨t_u, ht_u_ge, ht_u_eq⟩ := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_u_pos : 0 < t_u.1 := by
    by_contra h0
    have hte : t_u = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t_u.2.1)
    have hge : r ≤ dist (α t_u) (p u) := ht_u_ge
    rw [hte, hα0, dist_self] at hge
    linarith
  have ht_u_lt : ∀ t : unitInterval, t.1 < t_u.1 → dist (α t) (p u) < r := by
    intro t ht
    by_contra hge; push Not at hge
    have hle : t_u_val ≤ t.1 := csInf_le hS_bdd ⟨t, hge, rfl⟩
    linarith
  have ht_u_dist : dist (α t_u) (p u) = r := by
    refine le_antisymm ?_ ht_u_ge
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hα_cont.dist continuous_const).continuousAt
      (dist (α t_u) (p u) - r) (by linarith)
    let t' : unitInterval := ⟨max 0 (t_u.1 - min (δ / 2) (t_u.1 / 2)),
      le_max_left _ _, max_le zero_le_one (by
        have hmin0 : 0 ≤ min (δ / 2) (t_u.1 / 2) := le_min (half_pos hδ).le (half_pos ht_u_pos).le
        linarith [t_u.2.2])⟩
    have ht'_lt : t'.1 < t_u.1 := max_lt ht_u_pos (by linarith [lt_min (half_pos hδ) (half_pos ht_u_pos)])
    have ht'_dist : dist t' t_u < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]
      have h1 : t_u.1 - min (δ / 2) (t_u.1 / 2) ≤ t'.1 := le_max_right _ _
      linarith [hδ, min_le_left (δ / 2) (t_u.1 / 2)]
    have hnear := hball ht'_dist
    rw [Real.dist_eq] at hnear
    linarith [ht_u_lt t' ht'_lt, (abs_lt.mp hnear).1]
  have ht_u_lt1 : t_u.1 < 1 := by
    refine lt_of_le_of_ne t_u.2.2 fun h1 => ?_
    have hte : t_u = 1 := Subtype.ext h1
    rw [hte, hα1, dist_comm] at ht_u_dist
    linarith [hr_lt_vert v huv_ne.symm]
  have hr_neC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let T : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-p u)).trans (Homeomorph.mulLeft₀ ((r : ℂ)⁻¹) (inv_ne_zero hr_neC))
  have hT_apply : ∀ z : ℂ, T z = (r : ℂ)⁻¹ * (z - p u) := fun z => by
    change (r : ℂ)⁻¹ * (z + -p u) = _; rw [sub_eq_add_neg]
  have hT_symm_apply : ∀ w : ℂ, T.symm w = p u + (r : ℂ) * w := fun w => by
    apply T.injective; rw [T.apply_symm_apply, hT_apply]; field_simp [hr_neC]; ring
  have hT_norm : ∀ z : ℂ, ‖T z‖ = dist z (p u) / r := fun z => by
    rw [hT_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      ← dist_eq_norm, inv_mul_eq_div]
  let β : unitInterval → ℂ := fun t =>
    T (α ⟨t.1 * t_u.1, mul_nonneg t.2.1 t_u.2.1, mul_le_one₀ t.2.2 t_u.2.1 t_u.2.2⟩)
  have hβ_cont : Continuous β :=
    T.continuous.comp (hα_cont.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _))
  have hβ_inj : Function.Injective β := fun s t h =>
    Subtype.ext (mul_right_cancel₀ ht_u_pos.ne' (congrArg Subtype.val (hα_inj (T.injective h))))
  have hβ0 : β 0 = 0 := by
    have h0 : (⟨(0 : unitInterval).1 * t_u.1, mul_nonneg (0 : unitInterval).2.1 t_u.2.1,
        mul_le_one₀ (0 : unitInterval).2.2 t_u.2.1 t_u.2.2⟩ : unitInterval) = 0 := by ext; simp
    change T (α _) = 0; rw [h0, hα0, hT_apply, sub_self, mul_zero]
  have hβ1 : ‖β 1‖ = 1 := by
    have h1 : (⟨(1 : unitInterval).1 * t_u.1, mul_nonneg (1 : unitInterval).2.1 t_u.2.1,
        mul_le_one₀ (1 : unitInterval).2.2 t_u.2.1 t_u.2.2⟩ : unitInterval) = t_u := by ext; simp
    change ‖T (α _)‖ = 1; rw [h1, hT_norm, ht_u_dist, div_self hr_pos.ne']
  have hβ_int : ∀ t : unitInterval, t ≠ 1 → ‖β t‖ < 1 := by
    intro t ht
    have ht1 : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
    rw [hT_norm, div_lt_one hr_pos]
    exact ht_u_lt _ (by change t.1 * t_u.1 < t_u.1; nlinarith)
  let R : Finset ℂ := (Finset.univ.filter (G.Adj u)).image (fun w => (p w - p u) / (‖p w - p u‖ : ℂ))
  have hR_unit : ∀ c ∈ R, ‖c‖ = 1 := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    have hne : p w - p u ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_filter.mp hw).2.ne (hp_v_inj h.symm))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hne),
      div_self (norm_ne_zero_iff.mpr hne)]
  have hβ_avoid : ∀ t : unitInterval, t ≠ 0 → ∀ c ∈ R, β t ∉ segment ℝ (0 : ℂ) c := by
    intro t ht c hc ⟨a, b, ha, hb, hab, heq⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    have hadj : G.Adj u w := (Finset.mem_filter.mp hw).2
    have hdist_pos : 0 < ‖p w - p u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hadj.ne (hp_v_inj h.symm)))
    have hr_lt_w : r < ‖p w - p u‖ := by
      have := hr_lt_vert w hadj.ne.symm; rwa [dist_comm, dist_eq_norm] at this
    let s : unitInterval := ⟨t.1 * t_u.1, mul_nonneg t.2.1 t_u.2.1, mul_le_one₀ t.2.2 t_u.2.1 t_u.2.2⟩
    have hs0 : s ≠ 0 := by
      intro h0; exact ht (Subtype.ext ((mul_eq_zero.mp (congrArg Subtype.val h0)).resolve_right ht_u_pos.ne'))
    have hs1 : s ≠ 1 := by
      intro h1; have : t.1 * t_u.1 = 1 := congrArg Subtype.val h1; nlinarith [t.2.2]
    apply hα_disj s hs0 hs1
    rw [mem_range_affineGraphMapC_iff]
    right; refine ⟨u, w, hadj, ?_⟩
    have hαs : α s = p u + (r : ℂ) * (b • ((p w - p u) / (‖p w - p u‖ : ℂ))) := by
      have h1 : T (α s) = b • ((p w - p u) / (‖p w - p u‖ : ℂ)) := by
        change β t = _; rw [← heq, smul_zero, zero_add]
      rw [← T.symm_apply_apply (α s), h1, hT_symm_apply]
    set lam_c : ℝ := b * r / ‖p w - p u‖
    have hlam0 : 0 ≤ lam_c := div_nonneg (mul_nonneg hb hr_pos.le) hdist_pos.le
    have hlam1 : lam_c ≤ 1 := by
      rw [div_le_one hdist_pos]; nlinarith
    refine ⟨1 - lam_c, lam_c, by linarith, hlam0, by ring, ?_⟩
    rw [hαs]
    have hdn : (‖p w - p u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdist_pos.ne'
    simp only [Complex.real_smul, lam_c]
    push_cast
    field_simp [hdn]
    ring
  obtain ⟨H_unit, hH_out, hH_zero, hH_rays, hH_β⟩ :=
    tame_unit_disk_arc hStraight hCross R hR_unit β hβ_cont hβ_inj hβ0 hβ1 hβ_int hβ_avoid
  let H : ℂ ≃ₜ ℂ := (T.trans H_unit).trans T.symm
  refine ⟨r, hr_pos, hr_lt_bound, H, t_u, ht_u_pos, ht_u_lt1, ht_u_dist, ?_, ?_, ?_⟩
  ·
    intro z hz
    change T.symm (H_unit (T z)) = z
    rw [hH_out (T z) (by rw [hT_norm, one_le_div hr_pos]; exact hz), T.symm_apply_apply]
  ·
    intro y hy
    by_cases hdist : r ≤ dist y (p u)
    · change T.symm (H_unit (T y)) = y
      rw [hH_out (T y) (by rw [hT_norm, one_le_div hr_pos]; exact hdist), T.symm_apply_apply]
    · push Not at hdist
      have hy_cb : y ∈ closedBall (p u) r := Metric.mem_closedBall.mpr hdist.le
      rw [mem_range_affineGraphMapC_iff] at hy
      rcases hy with ⟨w, rfl⟩ | ⟨a, b, hadj, hseg⟩
      · have hwu : w = u := by
          by_contra hne; linarith [hr_lt_vert w hne, dist_comm (p w) (p u)]
        subst w
        change T.symm (H_unit (T (p u))) = p u
        have hTu : T (p u) = 0 := by rw [hT_apply, sub_self, mul_zero]
        rw [hTu, hH_zero, ← hTu, T.symm_apply_apply]
      ·
        have hinc : u = a ∨ u = b := by
          by_contra hnot; push Not at hnot
          exact Set.disjoint_left.mp (hr_disj_edge a b hadj hnot.1 hnot.2) hy_cb hseg
        have hinc_case : ∀ w : Fin m, G.Adj u w → y ∈ segment ℝ (p u) (p w) → H y = y := by
          intro w huw hyseg
          obtain ⟨s, t, hs, ht, hst, rfl⟩ := hyseg
          have hdist_pos : 0 < ‖p w - p u‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => huw.ne (hp_v_inj h.symm)))
          have hc_mem : (p w - p u) / (‖p w - p u‖ : ℂ) ∈ R :=
            Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
          have hT_eq : T (s • p u + t • p w) =
              ((t * ‖p w - p u‖ / r : ℝ) : ℂ) * ((p w - p u) / (‖p w - p u‖ : ℂ)) := by
            rw [hT_apply]
            have hs_eq : s = 1 - t := by linarith
            rw [hs_eq]
            have hdn : (‖p w - p u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdist_pos.ne'
            simp only [Complex.real_smul]; push_cast
            field_simp [hr_neC, hdn]; ring
          have hcoef_le : t * ‖p w - p u‖ / r ≤ 1 := by
            have hnorm_T : ‖T (s • p u + t • p w)‖ ≤ 1 := by
              rw [hT_norm, div_le_one hr_pos]; exact hdist.le
            rw [hT_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (mul_nonneg ht hdist_pos.le) hr_pos.le),
              hR_unit _ hc_mem, mul_one] at hnorm_T
            exact hnorm_T
          have hT_seg : T (s • p u + t • p w) ∈ segment ℝ (0 : ℂ) ((p w - p u) / (‖p w - p u‖ : ℂ)) := by
            refine ⟨1 - t * ‖p w - p u‖ / r, t * ‖p w - p u‖ / r, by linarith,
              div_nonneg (mul_nonneg ht hdist_pos.le) hr_pos.le, by ring, ?_⟩
            rw [smul_zero, zero_add, hT_eq]; rfl
          change T.symm (H_unit (T (s • p u + t • p w))) = _
          rw [hH_rays _ hc_mem _ hT_seg, T.symm_apply_apply]
        rcases hinc with rfl | rfl
        · exact hinc_case b hadj hseg
        · exact hinc_case a hadj.symm (segment_symm ℝ (p a) (p u) ▸ hseg)
  ·
    intro t ht
    let s : unitInterval := ⟨t.1 / t_u.1, div_nonneg t.2.1 ht_u_pos.le, (div_le_one ht_u_pos).mpr ht⟩
    have hαt : α t = T.symm (β s) := by
      rw [T.symm_apply_apply]
      congr 1; apply Subtype.ext
      change t.1 = (t.1 / t_u.1) * t_u.1
      exact (div_mul_cancel₀ t.1 ht_u_pos.ne').symm
    change T.symm (H_unit (T (α t))) = _
    rw [hαt, T.apply_symm_apply, hH_β s, hT_symm_apply]
    have hβ1_eq : β 1 = (r : ℂ)⁻¹ * (α t_u - p u) := by
      have h1 : (⟨(1 : unitInterval).1 * t_u.1, mul_nonneg (1 : unitInterval).2.1 t_u.2.1,
          mul_le_one₀ (1 : unitInterval).2.2 t_u.2.1 t_u.2.2⟩ : unitInterval) = t_u := by ext; simp
      change T (α _) = _; rw [h1, hT_apply]
    rw [hβ1_eq]
    change p u + (r : ℂ) * (((t.1 / t_u.1 : ℝ) : ℂ) * ((r : ℂ)⁻¹ * (α t_u - p u))) =
      (1 - t.1 / t_u.1) • p u + (t.1 / t_u.1) • α t_u
    simp only [Complex.real_smul]; push_cast
    field_simp [hr_neC]; ring
private lemma exists_simple_polyline_between_bdry {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {a' a'' b'' b' : ℂ} (ha'_not : a' ∉ U) (hb'_not : b' ∉ U)
    (ha'' : a'' ∈ U) (hb'' : b'' ∈ U) (ha'b' : a' ≠ b') (ha''b'' : a'' ≠ b'')
    (hseg_a : ∀ z ∈ segment ℝ a' a'', z ≠ a' → z ∈ U)
    (hseg_b : ∀ z ∈ segment ℝ b'' b', z ≠ b' → z ∈ U) :
    ∃ (k : ℕ) (P : Fin (k + 2) → ℂ),
      P 0 = a' ∧ P (Fin.last (k + 1)) = b' ∧
      Function.Injective (polylineC P) ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → polylineC P t ∈ U := by
  obtain ⟨k₀, q₀, hq₀0, hq₀1, hq₀_inj, hq₀_sub⟩ :=
    exists_simple_polyline_in_open_connected hU_open hU_conn ha'' hb'' ha''b''
  let S₁ : Set ℝ := Subtype.val '' {t : unitInterval | polylineC q₀ t ∈ segment ℝ a' a''}
  have hS₁_ne : S₁.Nonempty := ⟨0, 0, by
    change polylineC q₀ 0 ∈ segment ℝ a' a''; rw [polylineC_zero, hq₀0]; exact right_mem_segment _ _ _, rfl⟩
  have hS₁_closed : IsClosed S₁ :=
    ((isCompact_univ.of_isClosed_subset
      ((isClosed_segment_C a' a'').preimage (continuous_polylineC q₀)) (subset_univ _)).image
      continuous_subtype_val).isClosed
  have hS₁_bdd : BddAbove S₁ := ⟨1, by rintro _ ⟨t, _, rfl⟩; exact t.2.2⟩
  set t₁_val := sSup S₁
  obtain ⟨t₁, ht₁_seg, ht₁_eq⟩ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have ht₁_max : ∀ t : unitInterval, t₁.1 < t.1 → polylineC q₀ t ∉ segment ℝ a' a'' := by
    intro t ht hmem
    have hle : t.1 ≤ t₁_val := le_csSup hS₁_bdd ⟨t, hmem, rfl⟩
    linarith
  have hq₁_ex : ∃ (k₁ : ℕ) (q₁ : Fin (k₁ + 2) → ℂ),
      q₁ 0 = a' ∧ q₁ (Fin.last (k₁ + 1)) = b'' ∧
      Function.Injective (polylineC q₁) ∧
      ∀ t : unitInterval, t ≠ 0 → polylineC q₁ t ∈ U := by
    by_cases ht₁_one : t₁.1 = 1
    · have hb''_seg : b'' ∈ segment ℝ a' a'' := by
        have hte : t₁ = 1 := Subtype.ext ht₁_one
        have h1 : polylineC q₀ t₁ ∈ segment ℝ a' a'' := ht₁_seg
        rwa [hte, polylineC_one, hq₀1] at h1
      have hne : a' ≠ b'' := fun h => ha'_not (h ▸ hb'')
      let q₁ : Fin 2 → ℂ := ![a', b'']
      refine ⟨0, q₁, rfl, rfl, ?_, ?_⟩
      · intro s t hst
        have hs := polylineC_eq_on_piece q₁ 0 le_rfl (by simpa using s.2.1) (by simpa using s.2.2)
        have ht := polylineC_eq_on_piece q₁ 0 le_rfl (by simpa using t.2.1) (by simpa using t.2.2)
        simp only [zero_add, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one, q₁, Fin.zero_eta,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one] at hs ht
        rw [hs, ht] at hst
        have hdiff : (s.1 - t.1) • (b'' - a') = 0 := by
          have hsub := sub_eq_zero.mpr hst; rw [← hsub]; module
        rcases smul_eq_zero.mp hdiff with hst0 | hba
        · exact Subtype.ext (sub_eq_zero.mp hst0)
        · exact absurd (sub_eq_zero.mp hba).symm hne
      · intro t ht0
        have ht := polylineC_eq_on_piece q₁ 0 le_rfl (by simpa using t.2.1) (by simpa using t.2.2)
        simp only [zero_add, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one, q₁, Fin.zero_eta,
          Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one] at ht
        rw [ht]
        have hmem_seg : (1 - t.1) • a' + t.1 • b'' ∈ segment ℝ a' a'' :=
          (convex_segment a' a'').segment_subset (left_mem_segment _ _ _) hb''_seg
            ⟨1 - t.1, t.1, by linarith [t.2.2], t.2.1, by ring, rfl⟩
        apply hseg_a _ hmem_seg
        intro hEq
        have hdiff : t.1 • (b'' - a') = 0 := by
          have hsub := sub_eq_zero.mpr hEq; rw [← hsub]; module
        rcases smul_eq_zero.mp hdiff with ht0' | hba
        · exact ht0 (Subtype.ext ht0')
        · exact hne (sub_eq_zero.mp hba).symm
    · have ht₁_lt : t₁.1 < 1 := lt_of_le_of_ne t₁.2.2 ht₁_one
      obtain ⟨kr, qr, hqr0, hqr1, hqr_inj, hqr_range⟩ :=
        truncate_polylineC_right q₀ hq₀_inj t₁ ht₁_lt
      have hp₁_U : polylineC q₀ t₁ ∈ U := hq₀_sub (mem_range_self t₁)
      have ha'_ne : a' ≠ qr 0 := fun h => ha'_not (by rw [h, hqr0]; exact hp₁_U)
      have hsub_seg : segment ℝ a' (qr 0) ⊆ segment ℝ a' a'' := by
        rw [hqr0]; exact (convex_segment a' a'').segment_subset (left_mem_segment _ _ _) ht₁_seg
      obtain ⟨q₁, hq₁0, hq₁1, hq₁_inj, hq₁_range⟩ :=
        prepend_seg_polylineC qr hqr_inj a' ha'_ne (fun x hx hseg => by
          rw [hqr_range] at hx; obtain ⟨t, ht, rfl⟩ := hx
          by_cases hteq : t = t₁
          · rw [hteq, hqr0]
          · exfalso
            exact ht₁_max t (lt_of_le_of_ne ht (fun h => hteq (Subtype.ext h.symm))) (hsub_seg hseg))
      refine ⟨kr + 1, q₁, hq₁0, hq₁1.trans (hqr1.trans hq₀1), hq₁_inj, fun t ht0 => ?_⟩
      have hmem : polylineC q₁ t ∈ segment ℝ a' (qr 0) ∪ Set.range (polylineC qr) :=
        hq₁_range ▸ mem_range_self t
      rcases hmem with hseg | hqr_mem
      · refine hseg_a _ (hsub_seg hseg) fun hEq => ht0 (hq₁_inj ?_)
        rw [hEq, polylineC_zero, hq₁0]
      · rw [hqr_range] at hqr_mem
        obtain ⟨s, _, hs⟩ := hqr_mem
        rw [← hs]
        exact hq₀_sub (mem_range_self s)
  obtain ⟨k₁, q₁, hq₁0, hq₁1, hq₁_inj, hq₁_U⟩ := hq₁_ex
  let S₂ : Set ℝ := Subtype.val '' {t : unitInterval | polylineC q₁ t ∈ segment ℝ b'' b'}
  have hS₂_ne : S₂.Nonempty := ⟨1, 1, by
    change polylineC q₁ 1 ∈ segment ℝ b'' b'; rw [polylineC_one, hq₁1]; exact left_mem_segment _ _ _, rfl⟩
  have hS₂_closed : IsClosed S₂ :=
    ((isCompact_univ.of_isClosed_subset
      ((isClosed_segment_C b'' b').preimage (continuous_polylineC q₁)) (subset_univ _)).image
      continuous_subtype_val).isClosed
  have hS₂_bdd : BddBelow S₂ := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact t.2.1⟩
  set t₂_val := sInf S₂
  obtain ⟨t₂, ht₂_seg, ht₂_eq⟩ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have ht₂_min : ∀ t : unitInterval, t.1 < t₂.1 → polylineC q₁ t ∉ segment ℝ b'' b' := by
    intro t ht hmem
    have hle : t₂_val ≤ t.1 := csInf_le hS₂_bdd ⟨t, hmem, rfl⟩
    linarith
  have ht₂_pos : 0 < t₂.1 := by
    by_contra h0
    have hte : t₂ = 0 := Subtype.ext (le_antisymm (not_lt.mp h0) t₂.2.1)
    have h1 : polylineC q₁ t₂ ∈ segment ℝ b'' b' := ht₂_seg
    rw [hte, polylineC_zero, hq₁0] at h1
    exact ha'_not (hseg_b a' h1 ha'b')
  obtain ⟨kl, ql, hql0, hql1, hql_inj, hql_range⟩ :=
    truncate_polylineC_left q₁ hq₁_inj t₂ ht₂_pos
  have hp₂_U : polylineC q₁ t₂ ∈ U := hq₁_U t₂ (fun h => by rw [h] at ht₂_pos; exact lt_irrefl (0 : ℝ) ht₂_pos)
  have hb'_ne : b' ≠ ql (Fin.last (kl + 1)) := fun h => hb'_not (by rw [h, hql1]; exact hp₂_U)
  have hsub_seg : segment ℝ (ql (Fin.last (kl + 1))) b' ⊆ segment ℝ b'' b' := by
    rw [hql1]; exact (convex_segment b'' b').segment_subset ht₂_seg (right_mem_segment _ _ _)
  have happ := append_seg_polylineC ql hql_inj b' hb'_ne (fun x hx hseg => by
    rw [hql_range] at hx; obtain ⟨t, ht, rfl⟩ := hx
    by_cases hteq : t = t₂
    · rw [hteq, hql1]
    · exfalso
      exact ht₂_min t (lt_of_le_of_ne ht (fun h => hteq (Subtype.ext h))) (hsub_seg hseg))
  refine ⟨kl + 1, Fin.snoc ql b', happ.1.trans (hql0.trans hq₁0), happ.2.1, happ.2.2.1, fun t ht0 ht1 => ?_⟩
  have hmem : polylineC (Fin.snoc ql b') t ∈ Set.range (polylineC ql) ∪ segment ℝ (ql (Fin.last (kl + 1))) b' :=
    happ.2.2.2 ▸ mem_range_self t
  rcases hmem with hql_mem | hseg
  · rw [hql_range] at hql_mem
    obtain ⟨s, _, hs⟩ := hql_mem
    rw [← hs]
    refine hq₁_U s fun hs0 => ht0 (happ.2.2.1 ?_)
    rw [← hs, hs0, polylineC_zero, hq₁0, polylineC_zero, happ.1, hql0, hq₁0]
  · refine hseg_b _ (hsub_seg hseg) fun hEq => ht1 (happ.2.2.1 ?_)
    rw [hEq, polylineC_one, happ.2.1]
private abbrev OpenAnnSec (φ₁ φ₂ δ : ℝ) : Set ℂ :=
  {z : ℂ | 1 - δ < ‖z‖ ∧ ‖z‖ < 1 + δ ∧ z ∈ Complex.slitPlane ∧ φ₁ < Complex.arg z ∧ Complex.arg z < φ₂}
private lemma isOpen_openAnnSec {φ₁ φ₂ δ : ℝ} : IsOpen (OpenAnnSec φ₁ φ₂ δ) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨hn1, hn2, hslit, ha1, ha2⟩
  have h1 : IsOpen ({w : ℂ | 1 - δ < ‖w‖} ∩ {w : ℂ | ‖w‖ < 1 + δ} ∩ Complex.slitPlane) :=
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).inter
      Complex.isOpen_slitPlane
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp h1 z ⟨⟨hn1, hn2⟩, hslit⟩
  have hcont := Complex.continuousAt_arg hslit
  set ε := min (Complex.arg z - φ₁) (φ₂ - Complex.arg z)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw => ?_⟩
  rw [Metric.mem_ball] at hw
  obtain ⟨⟨hwn1, hwn2⟩, hwslit⟩ := hb₁ (Metric.mem_ball.mpr (lt_of_lt_of_le hw (min_le_left _ _)))
  have hda := hb₂ (lt_of_lt_of_le hw (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at hda
  have hmin1 : ε ≤ Complex.arg z - φ₁ := min_le_left _ _
  have hmin2 : ε ≤ φ₂ - Complex.arg z := min_le_right _ _
  exact ⟨hwn1, hwn2, hwslit, by linarith, by linarith⟩
private lemma isClosed_annSec {φ₁ φ₂ δ : ℝ}
    (hφ₁ : -Real.pi < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : IsClosed (AnnSec φ₁ φ₂ δ) := by
  have hcomp_sq : CompactSpace UnitSquare := by
    have hcl : IsClosed UnitSquare :=
      (isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hsub : UnitSquare ⊆ closedBall (0 : ℂ) 2 := fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_le_two_mul_max_abs w, max_le hw.1 hw.2]
    exact isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hcl hsub)
  have heq : AnnSec φ₁ φ₂ δ = (fun w : UnitSquare => ((annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm w).1) '' univ := by
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hz
      exact ⟨annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1 ⟨z, hz⟩,
        congrArg Subtype.val ((annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm_apply_apply ⟨z, hz⟩)⟩
    · rintro ⟨w, rfl⟩
      exact ((annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm w).2
  rw [heq]
  exact (isCompact_univ.image (continuous_subtype_val.comp
    (annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm.continuous)).isClosed
private lemma isConnected_openAnnSec {φ₁ φ₂ δ : ℝ}
    (hφ₁ : -Real.pi < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : IsConnected (OpenAnnSec φ₁ φ₂ δ) := by
  let OpenSq : Set UnitSquare := {w : UnitSquare | |w.1.re| < 1 ∧ |w.1.im| < 1}
  have hOpenSq_conn : IsConnected OpenSq := by
    let OS : Set ℂ := {w : ℂ | |w.re| < 1 ∧ |w.im| < 1}
    have hOS_conv : Convex ℝ OS := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_⟩
      · rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, zero_mul, sub_zero, sub_zero]
        calc |a * x.re + b * y.re| ≤ |a * x.re| + |b * y.re| := abs_add_le _ _
          _ = a * |x.re| + b * |y.re| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ < a * 1 + b * 1 := by
              by_cases ha0 : a = 0
              · subst ha0; have hb1 : b = 1 := by linarith
                simp only [zero_mul, zero_add, hb1, one_mul]; exact hy.1
              · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                nlinarith [hx.1, hy.1]
          _ = 1 := by linarith
      · rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, zero_mul, add_zero, add_zero]
        calc |a * x.im + b * y.im| ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
          _ = a * |x.im| + b * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ < a * 1 + b * 1 := by
              by_cases ha0 : a = 0
              · subst ha0; have hb1 : b = 1 := by linarith
                simp only [zero_mul, zero_add, hb1, one_mul]; exact hy.2
              · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                nlinarith [hx.2, hy.2]
          _ = 1 := by linarith
    have hOS_ne : OS.Nonempty := ⟨0, by simp [OS]⟩
    have himg : Subtype.val '' OpenSq = OS := by
      ext w; simp only [mem_image, OpenSq, OS, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro ⟨h1, h2⟩; exact ⟨⟨w, h1.le, h2.le⟩, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨⟨0, by simp [UnitSquare]⟩, by simp [OpenSq]⟩, ?_⟩
    have hpre := hOS_conv.isPreconnected
    rw [← himg] at hpre
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp hpre
  have himg_ann : (fun w : UnitSquare => ((annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm w).1) '' OpenSq =
      OpenAnnSec φ₁ φ₂ δ := by
    ext z
    simp only [mem_image, OpenSq, mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨hre, him⟩, rfl⟩
      set z' := ((annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm w).1
      have hz'_mem := ((annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm w).2
      have hback : annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1 ((annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm w) = w :=
        (annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).apply_symm_apply w
      have hre_eq : (2 * Complex.arg z' - (φ₁ + φ₂)) / (φ₂ - φ₁) = w.1.re :=
        congrArg (fun u : UnitSquare => u.1.re) hback
      have him_eq : (‖z'‖ - 1) / δ = w.1.im :=
        congrArg (fun u : UnitSquare => u.1.im) hback
      rw [← hre_eq, abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)] at hre
      rw [← him_eq, abs_lt, lt_div_iff₀ hδ0, div_lt_iff₀ hδ0] at him
      exact ⟨by linarith, by linarith, hz'_mem.2.2.1, by linarith, by linarith⟩
    · intro hz
      have hz_mem : z ∈ AnnSec φ₁ φ₂ δ := ⟨hz.1.le, hz.2.1.le, hz.2.2.1, hz.2.2.2.1.le, hz.2.2.2.2.le⟩
      refine ⟨annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1 ⟨z, hz_mem⟩, ⟨?_, ?_⟩,
        congrArg Subtype.val ((annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm_apply_apply ⟨z, hz_mem⟩)⟩
      · change |(2 * Complex.arg z - (φ₁ + φ₂)) / (φ₂ - φ₁)| < 1
        rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
        exact ⟨by linarith [hz.2.2.2.1], by linarith [hz.2.2.2.2]⟩
      · change |(‖z‖ - 1) / δ| < 1
        rw [abs_lt, lt_div_iff₀ hδ0, div_lt_iff₀ hδ0]
        exact ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  rw [← himg_ann]
  exact hOpenSq_conn.image _ (continuous_subtype_val.comp
    (annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1).symm.continuous).continuousOn
private lemma annSec_to_disk_norm_eq_one_iff {φ₁ φ₂ δ : ℝ}
    (hφ₁ : -Real.pi < φ₁) (hφ : φ₁ < φ₂) (hφ₂ : φ₂ < Real.pi)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (w : AnnSec φ₁ φ₂ δ) :
    ‖(squareToUnitDisk (annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1 w) : ℂ)‖ = 1 ↔
      |(2 * Complex.arg w.1 - (φ₁ + φ₂)) / (φ₂ - φ₁)| = 1 ∨ |(‖w.1‖ - 1) / δ| = 1 :=
  squareToUnitDisk_norm_eq_one_iff (annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1 w)
private lemma seg_left_half_eq {pu a_end : ℂ} {t_u s₁ : unitInterval}
    (ht_u0 : 0 < t_u.1) (hs₁_eq : s₁.1 = t_u.1 / 2)
    (α₂ : unitInterval → ℂ)
    (hα₂_seg_u : ∀ t : unitInterval, t.1 ≤ t_u.1 →
      α₂ t = (1 - t.1 / t_u.1) • pu + (t.1 / t_u.1) • a_end) :
    segment ℝ pu (α₂ s₁) = α₂ '' {t : unitInterval | t.1 ≤ s₁.1} := by
  have hs₁_le : s₁.1 ≤ t_u.1 := by linarith
  have hα₂_s1 : α₂ s₁ = (1 - (1 / 2 : ℝ)) • pu + (1 / 2 : ℝ) • a_end := by
    rw [hα₂_seg_u s₁ hs₁_le, hs₁_eq]
    have hdiv : (t_u.1 / 2) / t_u.1 = 1 / 2 := by field_simp [ht_u0.ne']
    rw [hdiv]
  ext z; simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let t : unitInterval := ⟨b * s₁.1, mul_nonneg hb s₁.2.1, mul_le_one₀ (by linarith) s₁.2.1 s₁.2.2⟩
    refine ⟨t, by change b * s₁.1 ≤ s₁.1; nlinarith [s₁.2.1], ?_⟩
    rw [hα₂_seg_u t (by change b * s₁.1 ≤ t_u.1; nlinarith), hα₂_s1]
    have hdiv : t.1 / t_u.1 = b / 2 := by
      change (b * s₁.1) / t_u.1 = b / 2; rw [hs₁_eq]; field_simp [ht_u0.ne']
    rw [hdiv, show a = 1 - b by linarith]; module
  · rintro ⟨t, ht, rfl⟩
    have hs1_pos : 0 < s₁.1 := by linarith
    set b : ℝ := t.1 / s₁.1
    refine ⟨1 - b, b, by rw [sub_nonneg, div_le_one hs1_pos]; exact ht, div_nonneg t.2.1 hs1_pos.le, by ring, ?_⟩
    rw [hα₂_seg_u t (le_trans ht hs₁_le), hα₂_s1]
    have hdiv : t.1 / t_u.1 = b / 2 := by
      dsimp only [b]; rw [hs₁_eq]; field_simp [ht_u0.ne']
    rw [hdiv]; module
private lemma seg_right_half_eq {pv b_end : ℂ} {t_v s₂ : unitInterval}
    (ht_v1 : t_v.1 < 1) (hs₂_eq : s₂.1 = (t_v.1 + 1) / 2)
    (α₂ : unitInterval → ℂ)
    (hα₂_seg_v : ∀ t : unitInterval, t_v.1 ≤ t.1 →
      α₂ t = (1 - (1 - t.1) / (1 - t_v.1)) • pv + ((1 - t.1) / (1 - t_v.1)) • b_end) :
    segment ℝ (α₂ s₂) pv = α₂ '' {t : unitInterval | s₂.1 ≤ t.1} := by
  have hden : 1 - t_v.1 ≠ 0 := by linarith
  have htv_le : t_v.1 ≤ s₂.1 := by linarith
  have hα₂_s2 : α₂ s₂ = (1 - (1 / 2 : ℝ)) • pv + (1 / 2 : ℝ) • b_end := by
    rw [hα₂_seg_v s₂ htv_le, hs₂_eq]
    have hdiv : (1 - (t_v.1 + 1) / 2) / (1 - t_v.1) = 1 / 2 := by field_simp [hden]; ring
    rw [hdiv]
  ext z; simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let t : unitInterval := ⟨a * s₂.1 + b, by nlinarith [s₂.2.1], by nlinarith [s₂.2.2]⟩
    refine ⟨t, by change s₂.1 ≤ a * s₂.1 + b; nlinarith [s₂.2.2], ?_⟩
    rw [hα₂_seg_v t (by change t_v.1 ≤ a * s₂.1 + b; nlinarith [s₂.2.2]), hα₂_s2]
    have hb_eq : b = 1 - a := by linarith
    have hdiv : (1 - t.1) / (1 - t_v.1) = a / 2 := by
      change (1 - (a * s₂.1 + b)) / (1 - t_v.1) = a / 2
      rw [hs₂_eq, hb_eq]; field_simp [hden]; ring
    rw [hdiv, hb_eq]; module
  · rintro ⟨t, ht, rfl⟩
    have h1s2 : 0 < 1 - s₂.1 := by linarith
    set a : ℝ := (1 - t.1) / (1 - s₂.1)
    refine ⟨a, 1 - a, div_nonneg (by linarith [t.2.2]) h1s2.le,
      by rw [sub_nonneg, div_le_one h1s2]; linarith, by ring, ?_⟩
    rw [hα₂_seg_v t (le_trans htv_le ht), hα₂_s2]
    have hdiv : (1 - t.1) / (1 - t_v.1) = a / 2 := by
      dsimp only [a]; rw [hs₂_eq]
      have h2 : 1 - (t_v.1 + 1) / 2 = (1 - t_v.1) / 2 := by ring
      rw [h2]; field_simp [hden]
    rw [hdiv]; module
private lemma polygonalize_tame_ends (hStraight : StraightHyp) (hCross : CrosscutHyp)
    {K : Set ℂ} (hK_comp : IsCompact K)
    {pu pv a_end b_end : ℂ} {t_u t_v : unitInterval}
    (ht_u0 : 0 < t_u.1) (htu_lt_tv : t_u.1 < t_v.1) (ht_v1 : t_v.1 < 1)
    (α₂ : unitInterval → ℂ) (hα₂_cont : Continuous α₂) (hα₂_inj : Function.Injective α₂)
    (hα₂_0 : α₂ 0 = pu) (hα₂_1 : α₂ 1 = pv)
    (hα₂_disj : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → α₂ t ∉ K)
    (hα₂_seg_u : ∀ t : unitInterval, t.1 ≤ t_u.1 →
      α₂ t = (1 - t.1 / t_u.1) • pu + (t.1 / t_u.1) • a_end)
    (hα₂_seg_v : ∀ t : unitInterval, t_v.1 ≤ t.1 →
      α₂ t = (1 - (1 - t.1) / (1 - t_v.1)) • pv + ((1 - t.1) / (1 - t_v.1)) • b_end) :
    ∃ (H_mid : ℂ ≃ₜ ℂ) (k : ℕ) (q : Fin (k + 2) → ℂ),
      q 0 = pu ∧ q (Fin.last (k + 1)) = pv ∧
      Function.Injective (polylineC q) ∧
      (∀ y ∈ K, H_mid y = y) ∧
      H_mid '' Set.range α₂ = Set.range (polylineC q) := by
  obtain ⟨g, θ, hθ_cont, hθ_mono, hθ_ioo, hgα₂⟩ := hStraight ⟨hα₂_cont, hα₂_inj⟩
  let s₁ : unitInterval := ⟨t_u.1 / 2, by linarith, by linarith [t_u.2.2]⟩
  let s₂ : unitInterval := ⟨(t_v.1 + 1) / 2, by linarith [t_v.2.1], by linarith [t_v.2.2]⟩
  let s₁' : unitInterval := ⟨3 * t_u.1 / 4, by linarith, by linarith [t_u.2.2]⟩
  let s₂' : unitInterval := ⟨(3 * t_v.1 + 1) / 4, by linarith [t_v.2.1], by linarith [t_v.2.2]⟩
  have hs_ord1 : (0 : unitInterval) < s₁ := by change (0 : ℝ) < t_u.1 / 2; linarith
  have hs_ord2 : s₁ < s₁' := by change t_u.1 / 2 < 3 * t_u.1 / 4; linarith
  have hs_ord3 : s₁' < s₂' := by change 3 * t_u.1 / 4 < (3 * t_v.1 + 1) / 4; linarith
  have hs_ord4 : s₂' < s₂ := by change (3 * t_v.1 + 1) / 4 < (t_v.1 + 1) / 2; linarith
  have hs_ord5 : s₂ < 1 := by change (t_v.1 + 1) / 2 < 1; linarith
  have hs12 : s₁ < s₂ := lt_trans (lt_trans hs_ord2 hs_ord3) hs_ord4
  set φ₁ : ℝ := θ s₁
  set φ₂ : ℝ := θ s₂
  have hφ₁ : -Real.pi < φ₁ := (hθ_ioo s₁).1
  have hφ : φ₁ < φ₂ := hθ_mono hs12
  have hφ₂ : φ₂ < Real.pi := (hθ_ioo s₂).2
  let Arc : Set ℂ := g '' (α₂ '' {t : unitInterval | s₁.1 ≤ t.1 ∧ t.1 ≤ s₂.1})
  let KG : Set ℂ := g '' K
  have hArc_comp : IsCompact Arc :=
    ((isCompact_univ.of_isClosed_subset
      ((isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)) (subset_univ _)).image hα₂_cont).image g.continuous
  have hKG_comp : IsCompact KG := hK_comp.image g.continuous
  have hArc_disj_KG : Disjoint Arc KG := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ⟨y, hy, hgy⟩
    have hEq : α₂ t = y := g.injective hgy.symm
    have ht0 : t ≠ 0 := fun h => by
      have h1 : s₁.1 ≤ t.1 := ht.1; rw [h] at h1; change t_u.1 / 2 ≤ (0 : ℝ) at h1; linarith
    have ht1 : t ≠ 1 := fun h => by
      have h2 : t.1 ≤ s₂.1 := ht.2; rw [h] at h2; change (1 : ℝ) ≤ (t_v.1 + 1) / 2 at h2; linarith
    exact hα₂_disj t ht0 ht1 (hEq ▸ hy)
  have hsep : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Arc, ∀ y ∈ KG, ρ ≤ dist x y := by
    by_cases hKG_ne : KG.Nonempty
    · have hArc_ne : Arc.Nonempty := ⟨g (α₂ s₁), ⟨α₂ s₁, ⟨s₁, ⟨le_rfl, hs12.le⟩, rfl⟩, rfl⟩⟩
      obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
        (hArc_comp.prod hKG_comp).exists_isMinOn (hArc_ne.prod hKG_ne)
          (continuous_dist.continuousOn)
      have hne : x₀ ≠ y₀ := fun h => Set.disjoint_left.mp hArc_disj_KG hx₀ (h ▸ hy₀)
      exact ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy =>
        show dist x₀ y₀ ≤ dist x y from hmin (show (x, y) ∈ Arc ×ˢ KG from ⟨hx, hy⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKG_ne
      exact ⟨1, zero_lt_one, fun _ _ y hy => by rw [hKG_ne] at hy; exact False.elim hy⟩
  obtain ⟨ρ, hρ_pos, hρ_dist⟩ := hsep
  set δ : ℝ := min (1 / 4) (ρ / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hρ_pos)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hAnn_disj_KG : Disjoint (AnnSec φ₁ φ₂ δ) KG := by
    rw [Set.disjoint_left]
    intro z hz hKG
    have hz_arg_mem : Complex.arg z ∈ Set.Icc (θ s₁) (θ s₂) := ⟨hz.2.2.2.1, hz.2.2.2.2⟩
    have hθ_iv := intermediate_value_Icc hs12.le hθ_cont.continuousOn
    obtain ⟨t, ht, hθt⟩ := hθ_iv hz_arg_mem
    have hz0_Arc : Complex.exp ((Complex.arg z : ℂ) * Complex.I) ∈ Arc := by
      refine ⟨α₂ t, ⟨t, ht, rfl⟩, ?_⟩
      rw [hgα₂ t, hθt]
    have hdist_le : dist z (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) ≤ δ := by
      rw [dist_eq_norm]
      have hz_polar := (Complex.norm_mul_exp_arg_mul_I z).symm
      calc ‖z - Complex.exp ((Complex.arg z : ℂ) * Complex.I)‖
          = ‖((‖z‖ - 1 : ℝ) : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)‖ := by
              congr 1; push_cast; rw [sub_mul, one_mul, ← hz_polar]
        _ = |‖z‖ - 1| := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ δ := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
    have hdist_ge := hρ_dist _ hz0_Arc z hKG
    rw [dist_comm] at hdist_ge
    linarith [min_le_right (1 / 4) (ρ / 2)]
  let D : Set ℂ := g.symm '' AnnSec φ₁ φ₂ δ
  let intD : Set ℂ := g.symm '' OpenAnnSec φ₁ φ₂ δ
  have hD_closed : IsClosed D := g.symm.isClosed_image.mpr (isClosed_annSec hφ₁ hφ hφ₂ hδ0 hδ1)
  have hintD_open : IsOpen intD := g.symm.isOpenMap _ isOpen_openAnnSec
  have hintD_conn : IsConnected intD := (isConnected_openAnnSec hφ₁ hφ hφ₂ hδ0 hδ1).image _ g.symm.continuous.continuousOn
  have hα₂_intD : ∀ t : unitInterval, s₁.1 < t.1 → t.1 < s₂.1 → α₂ t ∈ intD := by
    intro t ht1 ht2
    refine ⟨g (α₂ t), ?_, g.symm_apply_apply _⟩
    rw [hgα₂ t]
    have hnorm : ‖Complex.exp ((θ t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ t)
    have harg : Complex.arg (Complex.exp ((θ t : ℂ) * Complex.I)) = θ t :=
      arg_exp_ofReal_mul_I ⟨(hθ_ioo t).1, (hθ_ioo t).2.le⟩
    have hslit : Complex.exp ((θ t : ℂ) * Complex.I) ∈ Complex.slitPlane :=
      mem_slitPlane_of_abs_arg_lt_pi (Complex.exp_ne_zero _) (by rw [harg, abs_lt]; exact hθ_ioo t)
    exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith, hslit,
      by rw [harg]; exact hθ_mono ht1, by rw [harg]; exact hθ_mono ht2⟩
  have hα₂_not_intD : ∀ t : unitInterval, t.1 ≤ s₁.1 ∨ s₂.1 ≤ t.1 → α₂ t ∉ intD := by
    intro t ht ⟨z, hz, hgz⟩
    have hEq : g (α₂ t) = z := by rw [← hgz, g.apply_symm_apply]
    rw [← hEq, hgα₂ t] at hz
    have harg : Complex.arg (Complex.exp ((θ t : ℂ) * Complex.I)) = θ t :=
      arg_exp_ofReal_mul_I ⟨(hθ_ioo t).1, (hθ_ioo t).2.le⟩
    have hlo : φ₁ < Complex.arg (Complex.exp ((θ t : ℂ) * Complex.I)) := hz.2.2.2.1
    have hhi : Complex.arg (Complex.exp ((θ t : ℂ) * Complex.I)) < φ₂ := hz.2.2.2.2
    rw [harg] at hlo hhi
    rcases ht with h1 | h2
    · have : θ t ≤ φ₁ := hθ_mono.monotone h1; linarith
    · have : φ₂ ≤ θ t := hθ_mono.monotone h2; linarith
  have hseg_a : ∀ z ∈ segment ℝ (α₂ s₁) (α₂ s₁'), z ≠ α₂ s₁ → z ∈ intD := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ hne
    have hb_pos : 0 < b := lt_of_le_of_ne hb (fun h => hne (by rw [← h, show a = 1 by linarith]; simp))
    have hb_le1 : b ≤ 1 := by linarith
    let t : unitInterval := ⟨s₁.1 + b * (s₁'.1 - s₁.1),
      by have : 0 < s₁'.1 - s₁.1 := by change 0 < 3 * t_u.1 / 4 - t_u.1 / 2; linarith
         nlinarith [s₁.2.1],
      by have : s₁'.1 ≤ 1 := s₁'.2.2; have : s₁.1 ≤ s₁'.1 := hs_ord2.le; nlinarith⟩
    have ht_le_tu : t.1 ≤ t_u.1 := by
      change t_u.1 / 2 + b * (3 * t_u.1 / 4 - t_u.1 / 2) ≤ t_u.1; nlinarith
    have hz_eq : a • α₂ s₁ + b • α₂ s₁' = α₂ t := by
      rw [hα₂_seg_u s₁ (by change t_u.1 / 2 ≤ t_u.1; linarith),
          hα₂_seg_u s₁' (by change 3 * t_u.1 / 4 ≤ t_u.1; linarith),
          hα₂_seg_u t ht_le_tu]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
      change (1 - b) • ((1 - (t_u.1 / 2) / t_u.1) • pu + ((t_u.1 / 2) / t_u.1) • a_end) +
        b • ((1 - (3 * t_u.1 / 4) / t_u.1) • pu + ((3 * t_u.1 / 4) / t_u.1) • a_end) =
        (1 - (t_u.1 / 2 + b * (3 * t_u.1 / 4 - t_u.1 / 2)) / t_u.1) • pu +
        ((t_u.1 / 2 + b * (3 * t_u.1 / 4 - t_u.1 / 2)) / t_u.1) • a_end
      simp only [Complex.real_smul]; push_cast
      field_simp [ht_u0.ne']; ring
    rw [hz_eq]
    apply hα₂_intD t
    · change t_u.1 / 2 < t_u.1 / 2 + b * (3 * t_u.1 / 4 - t_u.1 / 2); nlinarith
    · change t_u.1 / 2 + b * (3 * t_u.1 / 4 - t_u.1 / 2) < (t_v.1 + 1) / 2; nlinarith
  have hseg_b : ∀ z ∈ segment ℝ (α₂ s₂') (α₂ s₂), z ≠ α₂ s₂ → z ∈ intD := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ hne
    have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h => hne (by rw [← h, show b = 1 by linarith]; simp))
    let t : unitInterval := ⟨a * s₂'.1 + b * s₂.1,
      by nlinarith [s₂'.2.1, s₂.2.1],
      by nlinarith [s₂'.2.2, s₂.2.2]⟩
    have ht_ge_tv : t_v.1 ≤ t.1 := by
      change t_v.1 ≤ a * ((3 * t_v.1 + 1) / 4) + b * ((t_v.1 + 1) / 2); nlinarith
    have hz_eq : a • α₂ s₂' + b • α₂ s₂ = α₂ t := by
      rw [hα₂_seg_v s₂' (by change t_v.1 ≤ (3 * t_v.1 + 1) / 4; linarith),
          hα₂_seg_v s₂ (by change t_v.1 ≤ (t_v.1 + 1) / 2; linarith),
          hα₂_seg_v t ht_ge_tv]
      have hb_eq : b = 1 - a := by linarith
      have hden : 1 - t_v.1 ≠ 0 := by linarith
      have ht_val : t.1 = a * ((3 * t_v.1 + 1) / 4) + (1 - a) * ((t_v.1 + 1) / 2) := by
        change a * ((3 * t_v.1 + 1) / 4) + b * ((t_v.1 + 1) / 2) = _; rw [hb_eq]
      have hs₂'_val : s₂'.1 = (3 * t_v.1 + 1) / 4 := rfl
      have hs₂_val : s₂.1 = (t_v.1 + 1) / 2 := rfl
      rw [ht_val, hs₂'_val, hs₂_val, hb_eq]
      simp only [Complex.real_smul]; push_cast
      field_simp [hden]; ring
    rw [hz_eq]
    apply hα₂_intD t
    · change t_u.1 / 2 < a * ((3 * t_v.1 + 1) / 4) + b * ((t_v.1 + 1) / 2); nlinarith
    · change a * ((3 * t_v.1 + 1) / 4) + b * ((t_v.1 + 1) / 2) < (t_v.1 + 1) / 2; nlinarith
  obtain ⟨kP, P, hP0, hP1, hP_inj, hP_intD⟩ :=
    exists_simple_polyline_between_bdry hintD_open hintD_conn
      (hα₂_not_intD s₁ (Or.inl le_rfl)) (hα₂_not_intD s₂ (Or.inr le_rfl))
      (hα₂_intD s₁' hs_ord2 (lt_trans hs_ord3 hs_ord4))
      (hα₂_intD s₂' (lt_trans hs_ord2 hs_ord3) hs_ord4)
      (fun h => hs12.ne (hα₂_inj h))
      (fun h => hs_ord3.ne (hα₂_inj h))
      hseg_a hseg_b
  let g_D : D ≃ₜ AnnSec φ₁ φ₂ δ :=
    { toFun := fun z => ⟨g z.1, by obtain ⟨w, hw, hzw⟩ := z.2; rw [← hzw, g.apply_symm_apply]; exact hw⟩
      invFun := fun w => ⟨g.symm w.1, ⟨w.1, w.2, rfl⟩⟩
      left_inv := fun z => Subtype.ext (g.symm_apply_apply z.1)
      right_inv := fun w => Subtype.ext (g.apply_symm_apply w.1)
      continuous_toFun := Continuous.subtype_mk (g.continuous.comp continuous_subtype_val)
        (fun z => by
          obtain ⟨w, hw, hzw⟩ := z.2
          change g z.1 ∈ AnnSec φ₁ φ₂ δ
          rw [← hzw, g.apply_symm_apply]; exact hw)
      continuous_invFun := Continuous.subtype_mk (g.symm.continuous.comp continuous_subtype_val)
        (fun w => ⟨w.1, w.2, rfl⟩) }
  let Ψ : D ≃ₜ closedBall (0 : ℂ) 1 :=
    (g_D.trans (annSecToSquare hφ₁ hφ hφ₂ hδ0 hδ1)).trans squareToUnitDisk
  have hΨ_norm_iff : ∀ z : D,
      ‖(Ψ z : ℂ)‖ = 1 ↔
        |(2 * Complex.arg (g_D z).1 - (φ₁ + φ₂)) / (φ₂ - φ₁)| = 1 ∨ |(‖(g_D z).1‖ - 1) / δ| = 1 :=
    fun z => annSec_to_disk_norm_eq_one_iff hφ₁ hφ hφ₂ hδ0 hδ1 (g_D z)
  have hΨ_norm_lt : ∀ z : D, z.1 ∈ intD → ‖(Ψ z : ℂ)‖ < 1 := by
    intro z hz
    have hle : ‖(Ψ z : ℂ)‖ ≤ 1 := by
      have h := Metric.mem_closedBall.mp (Ψ z).2; simpa [dist_zero_right] using h
    refine lt_of_le_of_ne hle fun heq => ?_
    rw [hΨ_norm_iff] at heq
    obtain ⟨w, hw, hzw⟩ := hz
    have hgw : (g_D z).1 = w := by change g z.1 = w; rw [← hzw, g.apply_symm_apply]
    rw [hgw] at heq
    rcases heq with hre | him
    · rw [abs_eq zero_le_one] at hre
      rcases hre with h1 | h1
      · have := (div_eq_iff (by linarith : φ₂ - φ₁ ≠ 0)).mp h1; linarith [hw.2.2.2.2]
      · have := (div_eq_iff (by linarith : φ₂ - φ₁ ≠ 0)).mp h1; linarith [hw.2.2.2.1]
    · rw [abs_eq zero_le_one] at him
      rcases him with h1 | h1
      · have := (div_eq_iff hδ0.ne').mp h1; linarith [hw.2.1]
      · have := (div_eq_iff hδ0.ne').mp h1; linarith [hw.1]
  have hΨ_norm_eq_of_frontier : ∀ z : D, z.1 ∈ frontier D → ‖(Ψ z : ℂ)‖ = 1 := by
    intro z hfr
    have hnot : z.1 ∉ intD := fun hint => hfr.2 (interior_maximal
      (fun x hx => by obtain ⟨w, hw, rfl⟩ := hx; exact ⟨w, ⟨hw.1.le, hw.2.1.le, hw.2.2.1, hw.2.2.2.1.le, hw.2.2.2.2.le⟩, rfl⟩)
      hintD_open hint)
    rw [hΨ_norm_iff]
    set w := (g_D z).1
    have hw := (g_D z).2
    have hw_not : w ∉ OpenAnnSec φ₁ φ₂ δ := fun h => hnot ⟨w, h, g.symm_apply_apply z.1⟩
    simp only [OpenAnnSec, mem_ofPred_eq, not_and, not_lt] at hw_not
    by_cases h1 : 1 - δ = ‖w‖
    · right; rw [← h1, show (1 - δ) - 1 = -δ by ring, neg_div, div_self hδ0.ne', abs_neg, abs_one]
    · by_cases h2 : ‖w‖ = 1 + δ
      · right; rw [h2, show (1 + δ) - 1 = δ by ring, div_self hδ0.ne', abs_one]
      · by_cases h3 : φ₁ = Complex.arg w
        · left
          rw [← h3, show 2 * φ₁ - (φ₁ + φ₂) = -(φ₂ - φ₁) by ring, neg_div, div_self (by linarith), abs_neg, abs_one]
        · have h4 : Complex.arg w = φ₂ := le_antisymm hw.2.2.2.2
            (hw_not (lt_of_le_of_ne hw.1 h1) (lt_of_le_of_ne hw.2.1 h2) hw.2.2.1
              (lt_of_le_of_ne hw.2.2.2.1 h3))
          left
          rw [h4, show 2 * φ₂ - (φ₁ + φ₂) = φ₂ - φ₁ by ring, div_self (by linarith), abs_one]
  have hs12_val : s₁.1 < s₂.1 := hs12
  let interp : unitInterval → unitInterval := fun t =>
    ⟨(1 - t.1) * s₁.1 + t.1 * s₂.1,
      by nlinarith [s₁.2.1, s₂.2.1, t.2.1, t.2.2], by nlinarith [s₁.2.2, s₂.2.2, t.2.1, t.2.2]⟩
  have hinterp0 : interp 0 = s₁ := by apply Subtype.ext; change (1 - (0 : ℝ)) * s₁.1 + (0 : ℝ) * s₂.1 = s₁.1; ring
  have hinterp1 : interp 1 = s₂ := by apply Subtype.ext; change (1 - (1 : ℝ)) * s₁.1 + (1 : ℝ) * s₂.1 = s₂.1; ring
  have hmid_mem_D : ∀ t : unitInterval, α₂ (interp t) ∈ D := by
    intro t
    refine ⟨g (α₂ (interp t)), ?_, g.symm_apply_apply _⟩
    rw [hgα₂ (interp t)]
    have hnorm : ‖Complex.exp ((θ (interp t) : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ (interp t))
    have harg : Complex.arg (Complex.exp ((θ (interp t) : ℂ) * Complex.I)) = θ (interp t) :=
      arg_exp_ofReal_mul_I ⟨(hθ_ioo (interp t)).1, (hθ_ioo (interp t)).2.le⟩
    have hslit := mem_slitPlane_of_abs_arg_lt_pi (Complex.exp_ne_zero _) (by rw [harg, abs_lt]; exact hθ_ioo (interp t))
    have hs1_le : s₁.1 ≤ (interp t).1 := by change s₁.1 ≤ (1 - t.1) * s₁.1 + t.1 * s₂.1; nlinarith [t.2.1]
    have hs2_ge : (interp t).1 ≤ s₂.1 := by change (1 - t.1) * s₁.1 + t.1 * s₂.1 ≤ s₂.1; nlinarith [t.2.2]
    exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith, hslit,
      by rw [harg]; exact hθ_mono.monotone hs1_le, by rw [harg]; exact hθ_mono.monotone hs2_ge⟩
  have hP_mem_D : ∀ t : unitInterval, polylineC P t ∈ D := by
    intro t
    by_cases ht0 : t = 0
    · rw [ht0, polylineC_zero, hP0, ← hinterp0]; exact hmid_mem_D 0
    · by_cases ht1 : t = 1
      · rw [ht1, polylineC_one, hP1, ← hinterp1]; exact hmid_mem_D 1
      · obtain ⟨w, hw, hzw⟩ := hP_intD t ht0 ht1
        exact ⟨w, ⟨hw.1.le, hw.2.1.le, hw.2.2.1, hw.2.2.2.1.le, hw.2.2.2.2.le⟩, hzw⟩
  let old_U : unitInterval → ℂ := fun t => (Ψ ⟨α₂ (interp t), hmid_mem_D t⟩).1
  let new_U : unitInterval → ℂ := fun t => (Ψ ⟨polylineC P t, hP_mem_D t⟩).1
  have hold_U_cont : Continuous old_U :=
    continuous_subtype_val.comp (Ψ.continuous.comp (Continuous.subtype_mk
      (hα₂_cont.comp (Continuous.subtype_mk
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)) _)) _))
  have hold_U_inj : Function.Injective old_U := by
    intro s t hst
    have h1 := congrArg Subtype.val (hα₂_inj (congrArg Subtype.val (Ψ.injective (Subtype.ext hst))))
    change (1 - s.1) * s₁.1 + s.1 * s₂.1 = (1 - t.1) * s₁.1 + t.1 * s₂.1 at h1
    exact Subtype.ext (by nlinarith)
  have hnew_U_cont : Continuous new_U :=
    continuous_subtype_val.comp (Ψ.continuous.comp (Continuous.subtype_mk (continuous_polylineC P) _))
  have hnew_U_inj : Function.Injective new_U := fun s t h =>
    hP_inj (congrArg Subtype.val (Ψ.injective (Subtype.ext h)))
  have hnew0 : new_U 0 = old_U 0 := by
    apply congrArg (fun x => (Ψ x).1); apply Subtype.ext
    change polylineC P 0 = α₂ (interp 0)
    rw [polylineC_zero, hP0, hinterp0]
  have hnew1 : new_U 1 = old_U 1 := by
    apply congrArg (fun x => (Ψ x).1); apply Subtype.ext
    change polylineC P 1 = α₂ (interp 1)
    rw [polylineC_one, hP1, hinterp1]
  have hold0_norm : ‖old_U 0‖ = 1 := by
    rw [hΨ_norm_iff]; left
    change |(2 * Complex.arg (g (α₂ (interp 0))) - (φ₁ + φ₂)) / (φ₂ - φ₁)| = 1
    rw [hinterp0, hgα₂ s₁, arg_exp_ofReal_mul_I ⟨(hθ_ioo s₁).1, (hθ_ioo s₁).2.le⟩]
    rw [show 2 * θ s₁ - (φ₁ + φ₂) = -(φ₂ - φ₁) by dsimp only [φ₁]; ring, neg_div,
      div_self (by linarith), abs_neg, abs_one]
  have hold1_norm : ‖old_U 1‖ = 1 := by
    rw [hΨ_norm_iff]; left
    change |(2 * Complex.arg (g (α₂ (interp 1))) - (φ₁ + φ₂)) / (φ₂ - φ₁)| = 1
    rw [hinterp1, hgα₂ s₂, arg_exp_ofReal_mul_I ⟨(hθ_ioo s₂).1, (hθ_ioo s₂).2.le⟩]
    rw [show 2 * θ s₂ - (φ₁ + φ₂) = φ₂ - φ₁ by dsimp only [φ₂]; ring,
      div_self (by linarith), abs_one]
  have hold_U_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖old_U t‖ < 1 := by
    intro t ht0 ht1
    have ht0' : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have ht1' : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
    exact hΨ_norm_lt _ (hα₂_intD (interp t) (by change s₁.1 < (1 - t.1) * s₁.1 + t.1 * s₂.1; nlinarith)
      (by change (1 - t.1) * s₁.1 + t.1 * s₂.1 < s₂.1; nlinarith))
  have hnew_U_int : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ‖new_U t‖ < 1 := fun t ht0 ht1 =>
    hΨ_norm_lt _ (hP_intD t ht0 ht1)
  obtain ⟨move_U, hmove_U_fix, hmove_U_map⟩ :=
    hCross ⟨hold_U_cont, hold_U_inj⟩ ⟨hnew_U_cont, hnew_U_inj⟩
      hnew0 hnew1 hold0_norm hold1_norm hold_U_int hnew_U_int
  let move_D : D ≃ₜ D := (Ψ.trans move_U).trans Ψ.symm
  have hmove_D_fix : ∀ z : D, z.1 ∈ frontier D → move_D z = z := by
    intro z hz
    change Ψ.symm (move_U (Ψ z)) = z
    rw [hmove_U_fix _ (hΨ_norm_eq_of_frontier z hz), Ψ.symm_apply_apply]
  let H_mid : ℂ ≃ₜ ℂ := extendClosedSet hD_closed move_D hmove_D_fix
  have hH_mid_fix_K : ∀ y ∈ K, H_mid y = y := by
    intro y hy
    apply extendClosedSet_of_notMem hD_closed move_D hmove_D_fix
    rintro ⟨w, hw, hwy⟩
    have hgw : g y = w := by rw [← hwy, g.apply_symm_apply]
    exact Set.disjoint_left.mp hAnn_disj_KG hw ⟨y, hy, hgw⟩
  have hH_mid_fix_ends : ∀ t : unitInterval, t.1 ≤ s₁.1 ∨ s₂.1 ≤ t.1 → H_mid (α₂ t) = α₂ t := by
    intro t ht
    by_cases hmem : α₂ t ∈ D
    · rw [extendClosedSet_of_mem hD_closed move_D hmove_D_fix hmem]
      have hnorm1 : ‖(Ψ ⟨α₂ t, hmem⟩ : ℂ)‖ = 1 := by
        rw [hΨ_norm_iff]
        have hgw : (g_D ⟨α₂ t, hmem⟩).1 = Complex.exp ((θ t : ℂ) * Complex.I) := hgα₂ t
        have harg : Complex.arg (g_D ⟨α₂ t, hmem⟩).1 = θ t := by
          rw [hgw]; exact arg_exp_ofReal_mul_I ⟨(hθ_ioo t).1, (hθ_ioo t).2.le⟩
        have hlo : φ₁ ≤ Complex.arg (g_D ⟨α₂ t, hmem⟩).1 := (g_D ⟨α₂ t, hmem⟩).2.2.2.2.1
        have hhi : Complex.arg (g_D ⟨α₂ t, hmem⟩).1 ≤ φ₂ := (g_D ⟨α₂ t, hmem⟩).2.2.2.2.2
        rw [harg] at hlo hhi
        rcases ht with h1 | h2
        · have heq : θ t = φ₁ := le_antisymm (hθ_mono.monotone h1) hlo
          left
          rw [harg, heq, show 2 * φ₁ - (φ₁ + φ₂) = -(φ₂ - φ₁) by ring, neg_div,
            div_self (by linarith), abs_neg, abs_one]
        · have heq : θ t = φ₂ := le_antisymm hhi (hθ_mono.monotone h2)
          left
          rw [harg, heq, show 2 * φ₂ - (φ₁ + φ₂) = φ₂ - φ₁ by ring,
            div_self (by linarith), abs_one]
      change (Ψ.symm (move_U (Ψ ⟨α₂ t, hmem⟩))).1 = α₂ t
      rw [hmove_U_fix _ hnorm1, Ψ.symm_apply_apply]
    · exact extendClosedSet_of_notMem hD_closed move_D hmove_D_fix hmem
  have hseg_pu_eq : segment ℝ pu (α₂ s₁) = α₂ '' {t : unitInterval | t.1 ≤ s₁.1} :=
    seg_left_half_eq ht_u0 rfl α₂ hα₂_seg_u
  have hseg_pv_eq : segment ℝ (α₂ s₂) pv = α₂ '' {t : unitInterval | s₂.1 ≤ t.1} :=
    seg_right_half_eq ht_v1 rfl α₂ hα₂_seg_v
  have hpu_ne : pu ≠ P 0 := by
    rw [hP0, ← hα₂_0]; exact fun h => hs_ord1.ne (hα₂_inj h)
  obtain ⟨P₁, hP₁0, hP₁1, hP₁_inj, hP₁_range⟩ :=
    prepend_seg_polylineC P hP_inj pu hpu_ne (fun x hx hseg => by
      rw [hP0, hseg_pu_eq] at hseg
      obtain ⟨s, hs, rfl⟩ := hseg
      obtain ⟨t, ht⟩ := hx
      by_cases ht0 : t = 0
      · rw [← ht, ht0, polylineC_zero]
      · by_cases ht1 : t = 1
        · exfalso
          rw [ht1, polylineC_one, hP1] at ht
          have hseq := hα₂_inj ht
          rw [← hseq] at hs; change s₂.1 ≤ s₁.1 at hs; linarith [hs12_val]
        · exfalso
          exact hα₂_not_intD s (Or.inl hs) (ht ▸ hP_intD t ht0 ht1))
  have hpv_ne : pv ≠ P₁ (Fin.last (kP + 2)) := by
    rw [hP₁1, hP1, ← hα₂_1]; exact fun h => hs_ord5.ne (hα₂_inj h.symm)
  have happ_final := append_seg_polylineC P₁ hP₁_inj pv hpv_ne (fun x hx hseg => by
    rw [hP₁1, hP1, hseg_pv_eq] at hseg
    obtain ⟨s, hs, rfl⟩ := hseg
    rw [hP₁_range, hP0, hseg_pu_eq] at hx
    rcases hx with ⟨r, hr, hre⟩ | ⟨t, ht⟩
    · exfalso
      have hsr := hα₂_inj hre
      rw [hsr] at hr; change s.1 ≤ s₁.1 at hr; change s₂.1 ≤ s.1 at hs; linarith [hs12_val]
    · by_cases ht1 : t = 1
      · rw [← ht, ht1, polylineC_one]; exact hP₁1.symm
      · by_cases ht0 : t = 0
        · exfalso
          rw [ht0, polylineC_zero, hP0] at ht
          have hseq := hα₂_inj ht
          rw [← hseq] at hs; change s₂.1 ≤ s₁.1 at hs; linarith [hs12_val]
        · exfalso
          exact hα₂_not_intD s (Or.inr hs) (ht ▸ hP_intD t ht0 ht1))
  refine ⟨H_mid, kP + 2, Fin.snoc P₁ pv, happ_final.1.trans hP₁0, happ_final.2.1,
    happ_final.2.2.1, hH_mid_fix_K, ?_⟩
  rw [happ_final.2.2.2, hP₁_range, hP0, hP₁1, hP1, hseg_pu_eq, hseg_pv_eq]
  have hmid_img : H_mid '' (α₂ '' {t : unitInterval | s₁.1 ≤ t.1 ∧ t.1 ≤ s₂.1}) =
      Set.range (polylineC P) := by
    ext z; simp only [mem_image, mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨_, ⟨τ, ⟨h1, h2⟩, rfl⟩, rfl⟩
      let t : unitInterval := ⟨(τ.1 - s₁.1) / (s₂.1 - s₁.1),
        div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      have hτ_eq : interp t = τ := by
        ext; change (1 - (τ.1 - s₁.1) / (s₂.1 - s₁.1)) * s₁.1 + (τ.1 - s₁.1) / (s₂.1 - s₁.1) * s₂.1 = τ.1
        have hne : s₂.1 - s₁.1 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hmem : α₂ τ ∈ D := hτ_eq ▸ hmid_mem_D t
      refine ⟨t, ?_⟩
      rw [extendClosedSet_of_mem hD_closed move_D hmove_D_fix hmem]
      have hmap : move_D ⟨α₂ τ, hmem⟩ = ⟨polylineC P t, hP_mem_D t⟩ := by
        apply Ψ.injective
        change Ψ (Ψ.symm (move_U (Ψ ⟨α₂ τ, hmem⟩))) = _
        rw [Ψ.apply_symm_apply]
        exact Subtype.ext (hmove_U_map t (Ψ ⟨α₂ τ, hmem⟩) (by
          apply congrArg (fun x => (Ψ x).1); apply Subtype.ext
          change α₂ τ = α₂ (interp t); rw [hτ_eq]))
      exact (congrArg Subtype.val hmap).symm
    · rintro ⟨t, rfl⟩
      refine ⟨α₂ (interp t), ⟨interp t, ⟨by change s₁.1 ≤ (1 - t.1) * s₁.1 + t.1 * s₂.1; nlinarith [t.2.1],
        by change (1 - t.1) * s₁.1 + t.1 * s₂.1 ≤ s₂.1; nlinarith [t.2.2]⟩, rfl⟩, ?_⟩
      rw [extendClosedSet_of_mem hD_closed move_D hmove_D_fix (hmid_mem_D t)]
      have hmap : move_D ⟨α₂ (interp t), hmid_mem_D t⟩ = ⟨polylineC P t, hP_mem_D t⟩ := by
        apply Ψ.injective
        change Ψ (Ψ.symm (move_U (Ψ ⟨α₂ (interp t), hmid_mem_D t⟩))) = _
        rw [Ψ.apply_symm_apply]
        exact Subtype.ext (hmove_U_map t (Ψ ⟨α₂ (interp t), hmid_mem_D t⟩) rfl)
      exact congrArg Subtype.val hmap
  ext z
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    by_cases h1 : t.1 ≤ s₁.1
    · left; left; rw [hH_mid_fix_ends t (Or.inl h1)]; exact ⟨t, h1, rfl⟩
    · by_cases h2 : s₂.1 ≤ t.1
      · right; rw [hH_mid_fix_ends t (Or.inr h2)]; exact ⟨t, h2, rfl⟩
      · push Not at h1 h2
        left; right; rw [← hmid_img]; exact ⟨α₂ t, ⟨t, ⟨h1.le, h2.le⟩, rfl⟩, rfl⟩
  · rintro ((⟨t, ht, rfl⟩ | hP) | ⟨t, ht, rfl⟩)
    · exact ⟨α₂ t, ⟨t, rfl⟩, hH_mid_fix_ends t (Or.inl ht)⟩
    · rw [← hmid_img] at hP
      obtain ⟨_, ⟨t, _, rfl⟩, rfl⟩ := hP
      exact ⟨α₂ t, ⟨t, rfl⟩, rfl⟩
    · exact ⟨α₂ t, ⟨t, rfl⟩, hH_mid_fix_ends t (Or.inr ht)⟩
private theorem tame_arc_rel_graph_C (hStraight : StraightHyp) (hCross : CrosscutHyp)
    (m : ℕ) (G : SimpleGraph (Fin m)) (p : Fin m → ℂ) (u v : Fin m)
    (α : unitInterval → ℂ)
    (hp_inj : Function.Injective (affineGraphMapC (G := G) p))
    (huv_ne : u ≠ v) (huv_not : ¬ G.Adj u v)
    (hα_emb : Topology.IsEmbedding α)
    (hα0 : α 0 = p u) (hα1 : α 1 = p v)
    (hα_disj : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → α t ∉ Set.range (affineGraphMapC (G := G) p)) :
    ∃ (H : ℂ ≃ₜ ℂ) (k : ℕ) (q : Fin (k + 2) → ℂ),
      q 0 = p u ∧
      q (Fin.last (k + 1)) = p v ∧
      Function.Injective (polylineC q) ∧
      (∀ y ∈ Set.range (affineGraphMapC (G := G) p), H y = y) ∧
      H '' Set.range α = Set.range (polylineC q) := by
  have hp_v_inj := p_inj_of_affineGraphMapC_inj hp_inj
  have hpuv_pos : 0 < dist (p u) (p v) := dist_pos.mpr (fun h => huv_ne (hp_v_inj h))
  obtain ⟨r_u, hr_u_pos, hr_u_lt, H_u, t_u, ht_u0, ht_u1, _ht_u_dist, hHu_out, hHu_G, hHu_seg⟩ :=
    tame_endpoint hStraight hCross p hp_inj huv_ne huv_not α hα_emb.continuous hα_emb.injective
      hα0 hα1 hα_disj (dist (p u) (p v) / 3) (by linarith)
  let α₁ : unitInterval → ℂ := H_u ∘ α
  have hα₁_cont : Continuous α₁ := H_u.continuous.comp hα_emb.continuous
  have hα₁_inj : Function.Injective α₁ := H_u.injective.comp hα_emb.injective
  have hα₁_0 : α₁ 0 = p u := by
    change H_u (α 0) = p u; rw [hα0]
    exact hHu_G (p u) ⟨vertexPtG u, affineGraphMapC_vertexPtG p u⟩
  have hα₁_1 : α₁ 1 = p v := by
    change H_u (α 1) = p v; rw [hα1]
    exact hHu_G (p v) ⟨vertexPtG v, affineGraphMapC_vertexPtG p v⟩
  have hα₁_disj : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      α₁ t ∉ Set.range (affineGraphMapC (G := G) p) := by
    intro t ht0 ht1 hmem
    have hfix := hHu_G (α₁ t) hmem
    have hEq : α t = α₁ t := H_u.injective hfix.symm
    exact hα_disj t ht0 ht1 (hEq ▸ hmem)
  let K_init : Set ℂ := α₁ '' {t : unitInterval | t.1 ≤ t_u.1}
  have hK_init_closed : IsClosed K_init :=
    ((isCompact_univ.of_isClosed_subset
      (isClosed_le continuous_subtype_val continuous_const) (subset_univ _)).image hα₁_cont).isClosed
  have hpv_not_K : p v ∉ K_init := by
    rintro ⟨t, ht, hEq⟩
    have h1 : t = 1 := hα₁_inj (hEq.trans hα₁_1.symm)
    rw [h1] at ht; change (1 : ℝ) ≤ t_u.1 at ht; linarith
  obtain ⟨r_init, hr_init_pos, hr_init_ball⟩ :=
    Metric.isOpen_iff.mp hK_init_closed.isOpen_compl (p v) hpv_not_K
  let α₁_rev : unitInterval → ℂ := α₁ ∘ unitInterval.symm
  have hα₁_rev_inj : Function.Injective α₁_rev :=
    hα₁_inj.comp (fun s t h => by simpa using congrArg unitInterval.symm h)
  obtain ⟨r_v, hr_v_pos, hr_v_lt, H_v, s_v, hs_v0, hs_v1, hs_v_dist, hHv_out, hHv_G, hHv_seg⟩ :=
    tame_endpoint hStraight hCross p hp_inj huv_ne.symm (fun h => huv_not h.symm)
      α₁_rev (hα₁_cont.comp (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _))
      hα₁_rev_inj
      (by change α₁ (unitInterval.symm 0) = p v; rw [unitInterval.symm_zero]; exact hα₁_1)
      (by change α₁ (unitInterval.symm 1) = p u; rw [unitInterval.symm_one]; exact hα₁_0)
      (fun t ht0 ht1 => hα₁_disj (unitInterval.symm t)
        (fun h => ht1 (by simpa using congrArg unitInterval.symm h))
        (fun h => ht0 (by simpa using congrArg unitInterval.symm h)))
      (min (dist (p u) (p v) / 3) (r_init / 2)) (lt_min (by linarith) (half_pos hr_init_pos))
  let t_v : unitInterval := unitInterval.symm s_v
  have ht_v1 : t_v.1 < 1 := by change 1 - s_v.1 < 1; linarith
  have hHv_fix_init : ∀ t : unitInterval, t.1 ≤ t_u.1 → H_v (α₁ t) = α₁ t := by
    intro t ht
    apply hHv_out
    by_contra hlt; push Not at hlt
    have hmem_ball : α₁ t ∈ Metric.ball (p v) r_init :=
      Metric.mem_ball.mpr (lt_trans hlt (lt_of_lt_of_le hr_v_lt
        (le_trans (min_le_right _ _) (half_lt_self hr_init_pos).le)))
    exact hr_init_ball hmem_ball ⟨t, ht, rfl⟩
  let α₂ : unitInterval → ℂ := H_v ∘ α₁
  have hα₂_cont : Continuous α₂ := H_v.continuous.comp hα₁_cont
  have hα₂_inj : Function.Injective α₂ := H_v.injective.comp hα₁_inj
  have hα₂_0 : α₂ 0 = p u := by change H_v (α₁ 0) = p u; rw [hα₁_0]; exact hHv_G _ ⟨vertexPtG u, affineGraphMapC_vertexPtG p u⟩
  have hα₂_1 : α₂ 1 = p v := by change H_v (α₁ 1) = p v; rw [hα₁_1]; exact hHv_G _ ⟨vertexPtG v, affineGraphMapC_vertexPtG p v⟩
  have hα₂_disj : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      α₂ t ∉ Set.range (affineGraphMapC (G := G) p) := by
    intro t ht0 ht1 hmem
    have hfix := hHv_G (α₂ t) hmem
    have hEq : α₁ t = α₂ t := H_v.injective hfix.symm
    exact hα₁_disj t ht0 ht1 (hEq ▸ hmem)
  have hα₂_seg_u : ∀ t : unitInterval, t.1 ≤ t_u.1 →
      α₂ t = (1 - t.1 / t_u.1) • p u + (t.1 / t_u.1) • α t_u := by
    intro t ht
    change H_v (α₁ t) = _; rw [hHv_fix_init t ht]; exact hHu_seg t ht
  have hα₂_seg_v : ∀ t : unitInterval, t_v.1 ≤ t.1 →
      α₂ t = (1 - (1 - t.1) / (1 - t_v.1)) • p v + ((1 - t.1) / (1 - t_v.1)) • α₁ t_v := by
    intro t ht
    have hs_le : (unitInterval.symm t).1 ≤ s_v.1 := by
      change 1 - t.1 ≤ s_v.1; have : t_v.1 = 1 - s_v.1 := rfl; linarith
    have h1 := hHv_seg (unitInterval.symm t) hs_le
    change H_v (α₁ (unitInterval.symm (unitInterval.symm t))) =
      (1 - (1 - t.1) / s_v.1) • p v + ((1 - t.1) / s_v.1) • α₁ t_v at h1
    rw [unitInterval.symm_symm] at h1
    have hdenom : 1 - t_v.1 = s_v.1 := by change 1 - (1 - s_v.1) = s_v.1; ring
    rw [hdenom]
    exact h1
  have htu_lt_tv : t_u.1 < t_v.1 := by
    by_contra hle; push Not at hle
    have hmem_ball : α₁ t_v ∈ Metric.ball (p v) r_init := by
      rw [Metric.mem_ball]
      have hd : dist (α₁ t_v) (p v) = r_v := hs_v_dist
      linarith [min_le_right (dist (p u) (p v) / 3) (r_init / 2), half_lt_self hr_init_pos]
    exact hr_init_ball hmem_ball ⟨t_v, hle, rfl⟩
  obtain ⟨H_mid, k, q, hq0, hq1, hq_inj, hH_mid_G, hH_mid_img⟩ :=
    polygonalize_tame_ends hStraight hCross (isCompact_range_affineGraphMapC p)
      ht_u0 htu_lt_tv ht_v1 α₂ hα₂_cont hα₂_inj hα₂_0 hα₂_1 hα₂_disj hα₂_seg_u hα₂_seg_v
  let H_all : ℂ ≃ₜ ℂ := (H_u.trans H_v).trans H_mid
  refine ⟨H_all, k, q, hq0, hq1, hq_inj, ?_, ?_⟩
  · intro y hy
    change H_mid (H_v (H_u y)) = y
    rw [hHu_G y hy, hHv_G y hy, hH_mid_G y hy]
  · rw [← hH_mid_img]
    ext z; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨α₂ t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨α t, ⟨t, rfl⟩, rfl⟩
private theorem solve_H1 :
    OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro m G p u v α hp_inj huv_ne huv_not hα_emb hα0 hα1 hα_disj
  let pC : Fin m → ℂ := fun i => e2ToC (p i)
  let αC : unitInterval → ℂ := fun t => e2ToC (α t)
  have hmap_graph : ∀ x : GraphReal m G,
      e2ToC (∑ i : Fin m, x.1 i • p i) = affineGraphMapC (G := G) pC x := by
    intro x
    change e2ToC (∑ i : Fin m, x.1 i • p i) = ∑ i : Fin m, x.1 i • e2ToC (p i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact map_smul e2ToC (x.1 i) (p i)
  have hpC_inj : Function.Injective (affineGraphMapC (G := G) pC) := by
    intro x y hxy
    apply hp_inj
    apply e2ToC.injective
    exact (hmap_graph x).trans (hxy.trans (hmap_graph y).symm)
  have hαC_emb : Topology.IsEmbedding αC :=
    e2ToC.toContinuousLinearEquiv.toHomeomorph.isEmbedding.comp hα_emb
  have hαC0 : αC 0 = pC u := congrArg e2ToC hα0
  have hαC1 : αC 1 = pC v := congrArg e2ToC hα1
  have hαC_disj : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
      αC t ∉ Set.range (affineGraphMapC (G := G) pC) := by
    intro t ht0 ht1 ⟨x, hx⟩
    have ht0' : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
    have ht1' : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h => ht1 (Subtype.ext h))
    have hx' : e2ToC (∑ i : Fin m, x.1 i • p i) = e2ToC (α t) := (hmap_graph x).trans hx
    exact hα_disj t ht0' ht1' ⟨x, e2ToC.injective hx'⟩
  have hStraight : StraightHyp := fun ha => PaperLib.GraphMinor.Surface.exists_straight ha
  have hCross : CrosscutHyp := fun hold hnew h0 h1 hb0 hb1 hi1 hi2 =>
    Crosscut.replace_unit_crosscut hold hnew h0 h1 hb0 hb1 hi1 hi2
  obtain ⟨HC, k, qC, hqC0, hqC1, hqC_inj, hHC_fix, hHC_img⟩ :=
    tame_arc_rel_graph_C hStraight hCross m G pC u v αC
      hpC_inj huv_ne huv_not hαC_emb hαC0 hαC1 hαC_disj
  let H : E2 ≃ₜ E2 :=
    (e2ToC.toContinuousLinearEquiv.toHomeomorph.trans HC).trans
      e2ToC.toContinuousLinearEquiv.toHomeomorph.symm
  let q : Fin (k + 2) → E2 := fun i => e2ToC.symm (qC i)
  have hpoly_map : ∀ t : unitInterval,
      e2ToC (let s : ℝ := t.1 * ((k + 1 : ℕ) : ℝ)
             let j : ℕ := min k ⌊s⌋₊
             let r : ℝ := s - (j : ℝ)
             (1 - r) • q ⟨j, by omega⟩ + r • q ⟨j + 1, by omega⟩) =
        polylineC qC t := by
    intro t
    dsimp only [polylineC]
    rw [map_add, map_smul, map_smul]
    simp only [q, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨H, k, q, ?_, ?_, ?_, ?_, ?_⟩
  · change e2ToC.symm (qC 0) = p u
    rw [hqC0]; exact e2ToC.symm_apply_apply (p u)
  · change e2ToC.symm (qC (Fin.last (k + 1))) = p v
    rw [hqC1]; exact e2ToC.symm_apply_apply (p v)
  · intro s t hst
    apply hqC_inj
    exact (hpoly_map s).symm.trans ((congrArg e2ToC hst).trans (hpoly_map t))
  · rintro _ ⟨x, rfl⟩
    change e2ToC.symm (HC (e2ToC (∑ i : Fin m, x.1 i • p i))) = _
    rw [hmap_graph x, hHC_fix _ ⟨x, rfl⟩, ← hmap_graph x, e2ToC.symm_apply_apply]
  · ext y
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      have hmem : HC (αC t) ∈ Set.range (polylineC qC) := by
        rw [← hHC_img]; exact ⟨αC t, ⟨t, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := hmem
      refine ⟨s, ?_⟩
      apply e2ToC.injective
      have h1 : e2ToC (H (α t)) = HC (αC t) := e2ToC.apply_symm_apply (HC (αC t))
      exact (hpoly_map s).trans (hs.trans h1.symm)
    · rintro ⟨s, rfl⟩
      have hmem : polylineC qC s ∈ HC '' Set.range αC := by
        rw [hHC_img]; exact ⟨s, rfl⟩
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hmem
      refine ⟨α t, ⟨t, rfl⟩, ?_⟩
      apply e2ToC.injective
      have h1 : e2ToC (H (α t)) = HC (αC t) := e2ToC.apply_symm_apply (HC (αC t))
      exact h1.trans (ht.trans (hpoly_map s).symm)
end GeomProof
end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1
theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.solve_H1
