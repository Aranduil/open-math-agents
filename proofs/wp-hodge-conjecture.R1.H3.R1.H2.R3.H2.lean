import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8c4dff906ceb70100c85f4515864b419ceca88/reductions/wp-hodge-conjecture.R1.H3.R1.H2.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/68116499be04dd5569910ca5bdd781d0716784a8/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.lean
-- Credit: @William7743 for the parent, projective product, dimension and trace arguments.
/-!
# Taking a product with the projective line
Use the line as the first factor so the support estimate applies to
the second projection. Interchange the index factors in the conclusion.
The library below specializes the Segre argument from #400606.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/reductions/wp-hodge-conjecture.R2.lean
-- Credit: @matthewalbert-tech. Only the chain, projective and dimension lemmas are used.
-- Credit: the k = d lemmas (patch_domain_null, patch_image_null, row_in_patch, smoothProj_smallSupport)
-- are a port of @Baseball6438's lefttosolve desk notes 458328-458391, auxiliary defs inlined.
namespace SegreTools.Projective

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators

theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem chainIn_mono' {k : ℕ} {X Y : Set E} (h : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn Y c := fun s hs t => h (hc s hs t)

theorem isCycle_zero' {k : ℕ} : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact (map_zero (boundary j) : boundary j (0 : Chain (j + 1) E) = 0)

end Basic

section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_empty' (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨z, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push_neg at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

end Projective
end SegreTools.Projective

noncomputable section
-- AdaptedCoordinates
namespace SupportDimension
open Module LinearMap
variable {𝕜 E F W : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

def splitProjection (V : Submodule 𝕜 E) : E →L[𝕜] V :=
  V.subtype.leftInverse.toContinuousLinearMap

theorem splitProjection_fix (V : Submodule 𝕜 E) (x : V) : splitProjection V x.val = x :=
  LinearMap.leftInverse_apply_of_inj V.ker_subtype x

theorem splitProjection_zero (V : Submodule 𝕜 E) (x : E) (hx : x ∈ V)
    (hz : splitProjection V x = 0) : x = 0 := by
  let y : V := ⟨x,hx⟩
  have h : y = 0 := (splitProjection_fix V y).symm.trans hz
  exact congrArg Subtype.val h

theorem adapted_equiv (A : E →L[𝕜] F) :
    ∃ e : E ≃L[𝕜] (ker A.toLinearMap × LinearMap.range A.toLinearMap),
      (e : E →L[𝕜] _) = (splitProjection (ker A.toLinearMap)).prod
        ((splitProjection (LinearMap.range A.toLinearMap)).comp A) := by
  let K := ker A.toLinearMap
  let R := LinearMap.range A.toLinearMap
  let T := (splitProjection K).prod ((splitProjection R).comp A)
  have inj : Function.Injective T.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (splitProjection K x,splitProjection R (A x)) = (0,0) at hx
    apply splitProjection_zero K x _ (congrArg Prod.fst hx)
    exact splitProjection_zero R (A x) ⟨x,rfl⟩ (congrArg Prod.snd hx)
  have eq : finrank 𝕜 E = finrank 𝕜 (K × R) := by
    rw [finrank_prod,add_comm]
    exact A.toLinearMap.finrank_range_add_finrank_ker.symm
  exact ⟨(LinearMap.linearEquivOfInjective T.toLinearMap inj eq).toContinuousLinearEquiv,rfl⟩
omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] in
theorem kernel_of_maximal_rank (A : E →L[𝕜] F) (Q : F →L[𝕜] W)
    (rank : finrank 𝕜 (LinearMap.range A.toLinearMap) ≤ finrank 𝕜 W)
    (onto : ∀ w : W, ∃ v, Q (A v) = w) (v : E) (hv : Q (A v) = 0) : A v = 0 := by
  let R := LinearMap.range A.toLinearMap
  let T := Q.toLinearMap.comp R.subtype
  have sur : Function.Surjective T := by
    intro w
    obtain ⟨x,hx⟩ := onto w
    exact ⟨⟨A x,x,rfl⟩,hx⟩
  have eq : finrank 𝕜 R = finrank 𝕜 W :=
    le_antisymm rank (LinearMap.finrank_le_finrank_of_surjective sur)
  have inj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur
  have hz : (⟨A v,v,rfl⟩ : R) = 0 := inj (hv.trans (map_zero T).symm)
  exact congrArg Subtype.val hz
end SupportDimension

-- InversePatch
namespace SupportDimension
open Set Filter
open scoped Topology
variable {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem inverse_patch {f : E → F} {x : E} {e : E ≃L[𝕜] F}
    (smooth : ContDiffAt 𝕜 1 f x) (diff : HasFDerivAt f (e : E →L[𝕜] F) x) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt 𝕜 1 g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have st := smooth.hasStrictFDerivAt' diff one_ne_zero
  let h := st.toOpenPartialHomeomorph f
  have pt : h.symm (f x) = x := st.localInverse_apply_image
  refine ⟨h.symm,pt,?_,st.eventually_right_inverse,st.eventually_left_inverse⟩
  apply h.contDiffAt_symm (f₀' := e) st.image_mem_toOpenPartialHomeomorph_target
  · rw [pt]
    exact diff
  · rw [pt]
    exact smooth
end SupportDimension

-- ImmersionInverse
namespace SupportDimension
open Set Filter
open scoped Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem immersion_inverse {f : E → F} {u : E} (smooth : ContDiffAt ℂ 1 f u)
    (inj : Function.Injective (fderiv ℂ f u)) :
    ∃ g : F → E, DifferentiableAt ℂ g (f u) ∧ (∀ᶠ v in 𝓝 u, g (f v) = v) := by
  let A := fderiv ℂ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℂ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℂ E) : E →L[ℂ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.differentiableAt one_ne_zero).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,_,reg,_,ret⟩ := inverse_patch (P.contDiff.contDiffAt.comp u smooth) der
  exact ⟨g ∘ P,(reg.differentiableAt one_ne_zero).comp (f u) P.differentiableAt,ret⟩
end SupportDimension

-- SmoothInverse
namespace SupportDimension
open Set Filter
open scoped Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem smooth_local_inverse {f : E → E} {u : E}
    (smooth : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ f x)
    (der : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u) :
    ∃ g : E → E, (∀ᶠ y in 𝓝 (f u), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have atU := smooth.self_of_nhds
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have st := atU.hasStrictFDerivAt' der nz
  let h := st.toOpenPartialHomeomorph f
  have hit : f u ∈ h.target := st.image_mem_toOpenPartialHomeomorph_target
  have pt : h.symm (f u) = u := st.localInverse_apply_image
  have lim : Tendsto h.symm (𝓝 (f u)) (𝓝 u) := by
    simpa only [ContinuousAt,pt] using h.continuousAt_symm hit
  let G := range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have op : IsOpen G := ContinuousLinearEquiv.isOpen
  have inv : ∀ᶠ x in 𝓝 u, fderiv ℝ f x ∈ G :=
    (atU.continuousAt_fderiv nz).eventually (op.eventually_mem
      (show fderiv ℝ f u ∈ G from ⟨_,der.fderiv.symm⟩))
  refine ⟨h.symm,?_,st.eventually_left_inverse⟩
  filter_upwards [h.open_target.mem_nhds hit,lim.eventually smooth,lim.eventually inv]
    with y hy reg equiv
  obtain ⟨e,he⟩ := equiv
  apply h.contDiffAt_symm (f₀' := e) hy _ reg
  change HasFDerivAt f (e : E →L[ℝ] E) _
  rw [he]
  exact (reg.differentiableAt nz).hasFDerivAt

theorem smooth_left_inverse {f : E → F} {u : E}
    (smooth : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ f x)
    (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ g : F → E, (∀ᶠ y in 𝓝 (f u), ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ x in 𝓝 u, g (f x) = x) := by
  let A := fderiv ℝ f u
  let P := A.toLinearMap.leftInverse.toContinuousLinearMap
  have iden : P.comp A = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext (fun x => LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.toLinearMap from inj)) x)
  have der : HasFDerivAt (P ∘ f) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) u := by
    have h := P.hasFDerivAt.comp u (smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt (P ∘ f) (P.comp A) u at h
    rw [iden] at h
    exact h
  obtain ⟨g,reg,ret⟩ := smooth_local_inverse
    (smooth.mono (fun x hx => P.contDiff.contDiffAt.comp x hx)) der
  refine ⟨g ∘ P,?_,ret⟩
  exact (P.continuous.continuousAt.eventually reg).mono
    (fun y hy => hy.comp y P.contDiff.contDiffAt)
end SupportDimension

-- HolomorphicC1
namespace SupportDimension
open OMA.S_wp_hodge_conjecture
open scoped Topology NNReal

lemma complex_derivative_lipschitz {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ g) (Metric.closedBall u₀ r) := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r₀ : ℝ := R / 2
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀sub : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < R)).trans hRsub
  have hcomp : IsCompact (Metric.closedBall u₀ r₀) := isCompact_closedBall u₀ r₀
  have hcont : ContinuousOn g (Metric.closedBall u₀ r₀) :=
    (hg.continuousOn).mono hr₀sub
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ w ∈ Metric.closedBall u₀ r₀, ‖g w‖ ≤ M := fun w hw =>
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hfd_bound : ∀ u ∈ Metric.closedBall u₀ (r₀ / 2), ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let γ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v₁)
      have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := by ring
      have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
        hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
          (fun z hz => hr₀sub (hmaps z hz))
      have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
        refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact hγ_on.continuousOn
      have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
        have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
          have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
            (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
              (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
          have h0eq : u + (0 : ℂ) • v₁ = u := by simp
          rwa [h0eq]
        have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
        exact hgu.comp_hasDerivAt 0 hline
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
        (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
      rw [hderiv_γ.deriv] at hca
      have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]
        simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
      rw [hle] at hca
      nlinarith
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  have hfd_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 4), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 4),
      ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ ≤ (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let δ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u₁ + z • v₁) - g (u₂ + z • v₁)
      have hmaps : ∀ u ∈ Metric.closedBall u₀ (r₀ / 4), ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
          u + z • v₁ ∈ Metric.closedBall u₀ (r₀ / 2) := by
        intro u hu z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 4 + r₀ / 4 := by linarith
          _ = r₀ / 2 := by ring
      have hδ_diff : DiffContOnCl ℂ δ (Metric.ball 0 (r₀ / 4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => g (u₁ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₁).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₁ hu₁ z hz)))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => g (u₂ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₂).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₂ hu₂ z hz)))
        refine ⟨(h1.sub h2).mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact (h1.sub h2).continuousOn
      have hderiv_δ : HasDerivAt δ ((fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ => g (u₁ + z • v₁)) ((fderiv ℂ g u₁) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₁) (u₁ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))).hasFDerivAt
            have h0eq : u₁ + (0 : ℂ) • v₁ = u₁ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₁ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₁
          exact hgu.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ => g (u₂ + z • v₁)) ((fderiv ℂ g u₂) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₂) (u₂ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))).hasFDerivAt
            have h0eq : u₂ + (0 : ℂ) • v₁ = u₂ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₂ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₂
          exact hgu.comp_hasDerivAt 0 hline
        exact h1.sub h2
      have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (r₀ / 4), ‖δ z‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
        intro z hz
        have h1 := hg_lip (u₁ + z • v₁) (hmaps u₁ hu₁ z (Metric.sphere_subset_closedBall hz))
          (u₂ + z • v₁) (hmaps u₂ hu₂ z (Metric.sphere_subset_closedBall hz))
        have hsub : (u₁ + z • v₁) - (u₂ + z • v₁) = u₁ - u₂ := by abel
        simpa [δ, hsub] using h1
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 4)
        (C := (2 * M / r₀) * ‖u₁ - u₂‖) (by positivity) hδ_diff hbd_sph
      rw [hderiv_δ.deriv] at hca
      have hscale : (fderiv ℂ g u₁ - fderiv ℂ g u₂) v = (‖v‖ : ℂ) • (fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]; simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hEq : (2 * M / r₀) * ‖u₁ - u₂‖ / (r₀ / 4) = (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by field_simp; ring
      rw [hEq] at hca
      nlinarith
  refine ⟨r₀ / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀)).trans hr₀sub,
    ⟨8 * M / r₀ ^ 2,by positivity⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact hfd_lip u hu v hv

theorem complex_c1 {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u : HChartSpace d} (hu : u ∈ U) : ContDiffAt ℂ 1 g u := by
  obtain ⟨r,hr,sub,K,lip⟩ := complex_derivative_lipschitz hU hg hu
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ g,_,Metric.closedBall_mem_nhds u hr,
    lip.continuousOn,?_⟩
  exact fun v hv => (hg.differentiableAt (hU.mem_nhds (sub hv))).hasFDerivAt
end SupportDimension

-- MaximumSlice
namespace SupportDimension
open Set Filter Module Metric
open scoped Topology
variable {E F K W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

def derivativeRank (f : E → F) (x : E) : ℕ :=
  finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)

theorem maximum_rank {U : Set E} (ne : U.Nonempty) (f : E → F) :
    ∃ x ∈ U, ∀ y ∈ U, derivativeRank f y ≤ derivativeRank f x := by
  have fin : (derivativeRank f '' U).Finite := by
    apply (finite_le_nat (finrank ℝ E)).subset
    rintro _ ⟨x,_,rfl⟩
    exact (fderiv ℝ f x).toLinearMap.finrank_range_le
  obtain ⟨_,⟨x,hx,rfl⟩,max⟩ := Set.exists_max_image _ id fin (ne.image _)
  exact ⟨x,hx,fun y hy => max _ (mem_image_of_mem _ hy)⟩

theorem derivative_slice {f : E → F} {g : K × W → E} {z : K × W}
    (Q : F →L[ℝ] W) (df : DifferentiableAt ℝ f (g z)) (dg : DifferentiableAt ℝ g z)
    (proj : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2)
    (rank : derivativeRank f (g z) ≤ finrank ℝ W) :
    HasFDerivAt (fun u => f (g (u,z.2))) (0 : K →L[ℝ] F) z.1 := by
  let A := fderiv ℝ f (g z)
  let B := fderiv ℝ g z
  have chain : HasFDerivAt (fun v => f (g v)) (A.comp B) z :=
    df.hasFDerivAt.comp z dg.hasFDerivAt
  have snd : HasFDerivAt (fun t => Q (f (g t))) (ContinuousLinearMap.snd ℝ K W) z :=
    hasFDerivAt_snd.congr_of_eventuallyEq proj
  have eq := (Q.hasFDerivAt.comp z chain).unique snd
  have eval (v : K × W) : Q (A (B v)) = v.2 := DFunLike.congr_fun eq v
  have onto (w : W) : ∃ x, Q (A x) = w := ⟨B (0,w),eval (0,w)⟩
  have zero : (A.comp B).comp (ContinuousLinearMap.inl ℝ K W) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact kernel_of_maximal_rank A Q rank onto (B (v,0)) (eval (v,0))
  rw [← zero]
  exact chain.comp (f := fun u : K => (u,z.2)) z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)

theorem maximum_slice {f : E → F} {g : K × W → E} {z : K × W}
    (Q : F →L[ℝ] W) (dg : ContDiffAt ℝ 1 g z)
    (proj : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2)
    (good : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f (g t) ∧
      derivativeRank f (g t) ≤ finrank ℝ W) :
    ∀ᶠ u in 𝓝 z.1, f (g (u,z.2)) = f (g z) := by
  let G (u : K) := f (g (u,z.2))
  have tend : Tendsto (fun u => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuousAt_id.prodMk_nhds continuousAt_const)
  have zero : ∀ᶠ u in 𝓝 z.1, HasFDerivAt G (0 : K →L[ℝ] F) u := by
    filter_upwards [tend.eventually (dg.eventually (by simp)),tend.eventually good,
      tend.eventually proj.eventually_nhds] with u d h p
    exact derivative_slice Q h.1 (d.differentiableAt one_ne_zero) p h.2
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp zero
  filter_upwards [ball_mem_nhds z.1 hr] with u hu
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z.1 r).isPreconnected
    (show DifferentiableOn ℝ G (ball z.1 r) from fun x hx =>
      (b hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (b hx).fderiv) hu (mem_ball_self hr)
end SupportDimension

-- SlicingDimension
namespace SupportDimension
open Set Filter Module
open scoped Topology ENNReal
variable {E F K W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma dim_projection_lower {S : Set E} {x : K} (p : E →L[ℝ] K)
    (near : ∀ᶠ y in 𝓝 x, y ∈ p '' S) :
    (finrank ℝ K : ℝ≥0∞) ≤ dimH S := by
  have eq := Real.dimH_of_mem_nhds (show p '' S ∈ 𝓝 x from near)
  exact eq.symm.le.trans (p.lipschitz.dimH_image_le S)

theorem local_slicing {U : Set E} {f : E → F} {g : K × W → E} {z : K × W}
    (P : E →L[ℝ] K) (Q : F →L[ℝ] W) (dg : ContDiffAt ℝ 1 g z)
    (ret : ∀ᶠ t in 𝓝 z, (P (g t),Q (f (g t))) = t)
    (good : ∀ᶠ t in 𝓝 z, g t ∈ U ∧ DifferentiableAt ℝ f (g t) ∧
      derivativeRank f (g t) ≤ finrank ℝ W) :
    (finrank ℝ W : ℝ≥0∞) ≤ dimH (f '' U) ∧
    (finrank ℝ K : ℝ≥0∞) ≤ dimH {x ∈ U | f x = f (g z)} := by
  have h₂ : ∀ᶠ t in 𝓝 z, Q (f (g t)) = t.2 :=
    ret.mono (fun _ ht => congrArg Prod.snd ht)
  have slice := maximum_slice Q dg h₂ (good.mono (fun _ ht => ht.2))
  have left : Tendsto (fun u => (u,z.2)) (𝓝 z.1) (𝓝 z) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have right : Tendsto (fun w => (z.1,w)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  constructor
  · apply dim_projection_lower (x := z.2) Q
    filter_upwards [right.eventually good,right.eventually h₂] with w hw eq
    exact ⟨f (g (z.1,w)),⟨g (z.1,w),hw.1,rfl⟩,eq⟩
  · apply dim_projection_lower (x := z.1) P
    filter_upwards [left.eventually good,left.eventually ret,slice] with u hu eq same
    exact ⟨g (u,z.2),⟨hu.1,same⟩,congrArg Prod.fst eq⟩

theorem slicing_dimension {U : Set E} {f : E → F} (op : IsOpen U) (ne : U.Nonempty)
    (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ x ∈ U, (finrank ℝ E : ℝ≥0∞) ≤ dimH (f '' U) + dimH {u ∈ U | f u = f x} := by
  obtain ⟨x,hx,max⟩ := maximum_rank ne f
  let A := fderiv ℝ f x
  let K := LinearMap.ker A.toLinearMap
  let W := LinearMap.range A.toLinearMap
  let P := splitProjection K
  let Q := splitProjection W
  let T (u : E) := (P u,Q (f u))
  have sm := smooth x hx
  have st : ContDiffAt ℝ 1 T x :=
    P.contDiff.contDiffAt.prodMk (Q.contDiff.contDiffAt.comp x sm)
  obtain ⟨e,eq⟩ := adapted_equiv A
  have der : HasFDerivAt T (e : E →L[ℝ] _) x := by
    rw [eq]
    exact P.hasFDerivAt.prodMk (Q.hasFDerivAt.comp x
      (sm.differentiableAt one_ne_zero).hasFDerivAt)
  obtain ⟨g,pt,dg,ret,_⟩ := inverse_patch st der
  have near : ∀ᶠ t in 𝓝 (T x), g t ∈ U :=
    dg.continuousAt.preimage_mem_nhds (op.mem_nhds (by rw [pt]; exact hx))
  have bounds := local_slicing (f := f) (U := U) P Q dg ret
    (near.mono fun _ hu => ⟨hu,(smooth _ hu).differentiableAt one_ne_zero,max _ hu⟩)
  rw [pt] at bounds
  refine ⟨x,hx,?_⟩
  have rank : finrank ℝ W + finrank ℝ K = finrank ℝ E :=
    A.toLinearMap.finrank_range_add_finrank_ker
  rw [← rank,Nat.cast_add]
  exact add_le_add bounds.1 bounds.2

theorem fibre_bound {U : Set E} {S : Set F} {f : E → F} (op : IsOpen U)
    (ne : U.Nonempty) (smooth : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    (into : MapsTo f U S) {b : ℝ≥0∞}
    (fibres : ∀ y ∈ S, dimH {x ∈ U | f x = y} ≤ b) :
    (finrank ℝ E : ℝ≥0∞) ≤ dimH S + b := by
  obtain ⟨x,hx,le⟩ := slicing_dimension op ne smooth
  exact le.trans (add_le_add (dimH_mono into.image_subset) (fibres _ (into hx)))
end SupportDimension

-- MetricLower
namespace SupportDimension
open Set Filter
open scoped Topology NNReal ENNReal

lemma pointwise_dim {E F : Type} [MetricSpace E] [MetricSpace F] [SecondCountableTopology E]
    {s : Set E} (h : E → F) (bound : ∀ x ∈ s, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[s] x, dist (h y) (h x) ≤ C * dist y x) :
    dimH (h '' s) ≤ dimH s := by
  let A (i : ℕ × ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < 1 / ((i.2 : ℝ)+1) →
    dist (h y) (h x) ≤ i.1 * dist y x}
  have cover : s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨C,b⟩ := bound _ hx
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp b
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
    apply mem_iUnion.mpr
    refine ⟨(k,j),hx,fun y hy dist_lt => ?_⟩
    exact (near ⟨Metric.mem_ball.mpr (dist_lt.trans hj),hy⟩).trans
      (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  refine (dimH_mono (image_mono cover)).trans ?_
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun i => le_trans ?_ (dimH_mono (show A i ⊆ s from fun _ h => h.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  let r := 1 / ((i.2 : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  let V := Metric.ball x (r/2) ∩ A i
  have near : V ∈ 𝓝[A i] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin
  refine ⟨(i.1 : ℝ≥0),V,near,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨hu,au⟩ v ⟨hv,av⟩
  have lut : dist u x < r/2 := Metric.mem_ball.mp hu
  have lvt : dist x v < r/2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv
  have lt : dist u v < r := (dist_triangle _ x _).trans_lt (by linarith)
  simpa only [NNReal.coe_natCast] using av.2 u au.1 lt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]

theorem chart_dim_le {U : Set E} {s : Set F} (f : E → F) (h : F → E)
    (image : f '' U = s) (continuous : ContinuousOn h s)
    (ret : ∀ x ∈ U, h (f x) = x)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (inj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    dimH U ≤ dimH s := by
  have inv (z) (hz : z ∈ s) : f (h z) = z := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [ret x hx]
  have inc : U ⊆ h '' s := fun x hx => ⟨f x, by rw [← image]; exact mem_image_of_mem _ hx,ret x hx⟩
  refine (dimH_mono inc).trans (pointwise_dim h ?_)
  intro z hz
  have hu : h z ∈ U := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rwa [ret x hx]
  obtain ⟨K,_,hk⟩ :=
    (fderiv ℝ f (h z)).toLinearMap.injective_iff_antilipschitz.mp (inj _ hu)
  have ind : Topology.IsInducing (fderiv ℝ f (h z)) :=
    hk.isInducing (fderiv ℝ f (h z)).continuous
  obtain ⟨C,b⟩ := ((diff _ hu).hasFDerivAt.isTheta_sub ind).isBigO_symm.bound
  refine ⟨C,?_⟩
  filter_upwards [(continuous z hz).eventually b,self_mem_nhdsWithin] with y hy ys
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [inv _ ys,inv _ hz] using hy
end SupportDimension

-- NoAlgInputs
namespace SupportDimension
open MvPolynomial Cardinal Set
variable {I J F K : Type} [Field F] [Field K] [Algebra F K]

lemma span_tuple (t : J → K) :
    let S := Algebra.adjoin F (range t)
    let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin F (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval F t).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin F (range v))

lemma algebraic_tuple [Finite J] (t : J → K) (ht : ¬ AlgebraicIndependent F t)
    (y : I → K) (hy : ∀ i, IsAlgebraic (Algebra.adjoin F (range t)) (y i))
    (u : J → MvPolynomial I F) :
    ¬ AlgebraicIndependent F ((aeval y) ∘ u) := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S K
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → K) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := span_tuple t
  have inside (p : MvPolynomial I F) : aeval y p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact (B.restrictScalars F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hy i)
  intro hi
  let w : J → B := fun j => ⟨aeval y (u j), inside (u j)⟩
  have hw : AlgebraicIndependent F w :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) hi
  have bound := hw.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero] at bound
  have indep := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v bound).1
  exact ht (indep.map (f := S.val) Subtype.val_injective.injOn)

lemma algebraic_from_scale (t : J → K) (p : MvPolynomial J F)
    (hp : aeval (0 : J → K) p = 1) (z : K) (h : aeval (fun i => t i / z) p = 0) :
    IsAlgebraic (Algebra.adjoin F (range t)) z := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let w : J → Polynomial S := fun j => Polynomial.C (v j) * Polynomial.X
  let r : Polynomial S := aeval w p
  have eq (u : K) : Polynomial.aeval u r = aeval (fun j => t j * u) p := by
    let φ := (Polynomial.aeval u : Polynomial S →ₐ[S] K).restrictScalars F
    change φ (aeval w p) = _
    rw [comp_aeval_apply]
    have e : (fun j => φ (w j)) = fun j => t j * u := by
      funext j
      change Polynomial.aeval u (Polynomial.C (v j) * Polynomial.X) = _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [e]
  have hr : r ≠ 0 := by
    intro hz
    have e := eq 0
    rw [hz, map_zero, show (fun j => t j * (0 : K)) = 0 from funext fun _ => mul_zero _, hp] at e
    exact zero_ne_one e
  apply IsAlgebraic.inv_iff.mp
  exact ⟨r,hr, by rw [eq]; simpa only [div_eq_mul_inv] using h⟩

lemma countable_equations [Finite I] (P : I → MvPolynomial J K) :
    ∃ F : Subfield K, Countable F ∧
      ∃ Q : I → MvPolynomial J F, ∀ i, ∀ y : J → K, aeval y (Q i) = aeval y (P i) := by
  classical
  let S : Set K := ⋃ i, ((P i).coeffs : Set K)
  have finite : S.Finite := finite_iUnion fun i => Finset.finite_toSet _
  let F := Subfield.closure S
  have ct : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr finite.countable) le_rfl))
  have lift (i : I) : P i ∈ range (MvPolynomial.map (algebraMap F K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, Subfield.subset_closure (mem_iUnion.mpr ⟨i,hc⟩)⟩,rfl⟩
  choose Q hQ using show ∀ i, ∃ q : MvPolynomial J F,
      MvPolynomial.map (algebraMap F K) q = P i from lift
  refine ⟨F,ct,Q,?_⟩
  intro i y
  rw [← hQ i, aeval_map_algebraMap]
end SupportDimension

-- RowCertificate
namespace SupportDimension
open OMA.S_wp_hodge_conjecture SegreTools.Projective
section Avoidance
open MvPolynomial
open scoped Pointwise
variable {σ τ : Type}

theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem row_certificate {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ)
      (L : Fin (k+1) × Fin (n+1) → ℂ), eval L p = 1 ∧
      ∀ T : Fin (k+1) × Fin (n+1) → ℂ, eval T p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, T (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (k+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,L,hp,?_⟩
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩
end Avoidance
end SupportDimension

-- ColumnCertificate
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {n k : ℕ}

lemma column_equations {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (L : Fin (k+1) × Fin (n+1) → ℂ) (P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ),
      (∀ b, aeval (0 : Fin (k+1) → ℂ) (P b) = 1) ∧
      ∀ y, y ≠ 0 → projPt y ∈ Y →
      ∀ b, y b ≠ 0 → aeval (fun r => (∑ i, L (r,i) * y i) / y b) (P b) = 0 := by
  obtain ⟨p,L,one,good⟩ := row_certificate hY
  let V (b : Fin (n+1)) (ij : Fin (k+1) × Fin (n+1)) : MvPolynomial (Fin (k+1)) ℂ :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let T (b : Fin (n+1)) (u : Fin (k+1) → ℂ) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P (b) := aeval (V b) p
  have e (b) (u : Fin (k+1) → ℂ) : aeval u (P b) = eval (T b u) p := by
    unfold P
    rw [comp_aeval_apply, aeval_eq_eval]
    have eq : (fun ij => aeval u (V b ij)) = T b u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,T,h,aeval_eq_eval]
    rw [eq]
  refine ⟨L,P,?_,?_⟩
  · intro b
    rw [e, show T b 0 = L by funext ij; simp [T]]
    exact one
  intro y hy hmem b hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz y hy hmem
  apply hr
  simp only [T, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]
end SupportDimension

-- ProjectiveCoordinates
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {n k : ℕ}

theorem coordinates_of_small {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ F : Subfield ℂ, Countable F ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y →
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v) := by
  obtain ⟨L,P,one,eq⟩ := column_equations hY
  obtain ⟨F,ct,Q,hQ⟩ := countable_equations P
  have unit (i) : aeval (0 : Fin (k+1) → ℂ) (Q i) = 1 := by rw [hQ,one]
  refine ⟨F,ct,?_⟩
  intro z hz hy b hb
  let y := fun i => z i / z b
  let t := fun r => ∑ i, L (r,i) * y i
  have yb : y b = 1 := div_self hb
  have ny : y ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at yb
    exact zero_ne_one yb
  have my : projPt y ∈ Y := by
    have e : y = (z b)⁻¹ • z := by funext i; simp [y,div_eq_mul_inv,mul_comm]
    rwa [e,projPt_smul _ (inv_ne_zero hb)]
  have rel (i) (hi : y i ≠ 0) : aeval (fun j => t j / y i) (Q i) = 0 := by
    rw [hQ]
    exact eq y ny my i hi
  have dep : ¬ AlgebraicIndependent F t := by
    intro ht
    have h := rel b (yb.symm ▸ one_ne_zero)
    rw [yb, show (fun j => t j / 1) = t by funext; simp] at h
    have zero := ht.eq_zero_of_aeval_eq_zero _ h
    have impossible := unit b
    rw [zero, map_zero] at impossible
    exact zero_ne_one impossible
  have alg (i) : IsAlgebraic (Algebra.adjoin F (range t)) (y i) := by
    by_cases zero : y i = 0
    · rw [zero]; exact isAlgebraic_zero
    exact algebraic_from_scale t (Q i) (unit i) _ (rel i zero)
  exact algebraic_tuple t dep y alg
end SupportDimension

-- PolynomialDerivative
namespace SupportDimension
open MvPolynomial
variable {F : Type} [Field F] {K : Type} [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma eval_derivative (x : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun y => aeval y p) L x ∧
      L (Pi.single i 1) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp only [aeval_C]
      exact hasStrictFDerivAt_const _ _
    · simp
  | add p q hp hq =>
    obtain ⟨P, dP, eP⟩ := hp
    obtain ⟨Q, dQ, eQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simp only [map_add]
      exact dP.add dQ
    · simp only [_root_.add_apply, eP, eQ, map_add]
  | mul_X p j hp =>
    obtain ⟨P, dP, eP⟩ := hp
    let J : (Fin n → K) →L[K] K := ContinuousLinearMap.proj j
    have dJ : HasStrictFDerivAt (fun y : Fin n → K => y j) J x := J.hasStrictFDerivAt
    refine ⟨aeval x p • J + x j • P, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact dP.mul dJ
    · rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, eP, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : j = i
      · subst j
        simp [J, mul_comm, add_comm]
      · simp [J, h, Pi.single_eq_of_ne, mul_comm]
end SupportDimension

-- ReplaceDerivative
namespace SupportDimension
open MvPolynomial
variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma replace_bijective (i : Fin (n+1)) (x : Fin (n+1) → K)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → K) →L[K] ((Fin n → K) × K),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p)) L x ∧ Function.Bijective L := by
  obtain ⟨P, dP, eP⟩ := eval_derivative x i p
  let D : (Fin (n+1) → K) →L[K] (Fin n → K) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))
  let T := (D.prod P).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro u hu
    have h₁ : D u = 0 := congrArg Prod.fst hu
    have h₂ : P u = 0 := congrArg Prod.snd hu
    have he : u = u i • (Pi.single i 1 : Fin (n+1) → K) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h₁ a
    have hui : u i = 0 := by
      have hzero : P (u i • (Pi.single i 1 : Fin (n+1) → K)) = 0 :=
        (congrArg P he.symm).trans h₂
      rw [map_smul, eP, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hi
    exact he.trans (by rw [hui, zero_smul])
  have eqdim : Module.finrank K (Fin (n+1) → K) =
      Module.finrank K ((Fin n → K) × K) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim (f := T)).mp inj
  exact ⟨D.prod P,D.hasStrictFDerivAt.prodMk dP,inj,sur⟩
end SupportDimension

-- RegularRelation
section
open MvPolynomial

namespace SupportDimension
variable {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
omit [CharZero F] in
lemma partial_lower {p : MvPolynomial (Fin n) F} {i : Fin n}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hp) (fun u => u.sum fun _ a => a)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  change (pderiv i p).support.sup (fun u => u.sum fun _ a => a) < _
  rw [he]
  exact h

lemma nonzero_partial (x : Fin n → K) (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have h : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra h
    have hmono : p = C (coeff 0 p) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun m hm => Classical.byContradiction fun hn => h ⟨m, hm, hn⟩)
    rw [hmono, aeval_C] at hz
    have hz' := (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hz
    exact hp (hmono.trans (by rw [hz', map_zero]))
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
  have hnat : (u i : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hnz : coeff u (pderiv i p) ≠ 0 := by
    rw [coeff_pderiv, hu]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hnat
  exact ⟨i, fun he => hnz (by rw [he, coeff_zero])⟩

lemma regular_relation (x : Fin n → K) (hx : ¬ AlgebraicIndependent F x) :
    ∃ p : MvPolynomial (Fin n) F, ∃ i : Fin n,
      aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ p : MvPolynomial (Fin n) F,
      p.totalDegree = d ∧ p ≠ 0 ∧ aeval x p = 0 := by
    by_contra h
    apply hx
    rw [algebraicIndependent_iff]
    intro p hp
    exact Classical.byContradiction fun hne => h ⟨_, p, rfl, hne, hp⟩
  obtain ⟨p, hd, hp, hz⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := nonzero_partial x p hp hz
  refine ⟨p, i, hz, fun he => ?_⟩
  have lower := partial_lower hi
  rw [hd] at lower
  exact Nat.find_min hex lower ⟨_, rfl, hi, he⟩
end SupportDimension
end

-- LocalChart
section
open Set MvPolynomial Filter
open scoped Topology NNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma local_lipschitz_cover {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    ∀ x ∈ s, ∃ (K : ℝ≥0) (g : V → U) (v : Set V), v ⊆ t ∧
      LipschitzOnWith K g v ∧ g '' v ∈ 𝓝[s] x := by
  intro x hx
  obtain ⟨L, hL⟩ := regular x hx
  let g := hL.localInverse f L x
  obtain ⟨K, v, hv, hvL⟩ := hL.to_localInverse.exists_lipschitzOnWith
  have hvf : ∀ᶠ y in 𝓝 x, f y ∈ v := hL.continuousAt.preimage_mem_nhds hv
  have hm : g '' (v ∩ t) ∈ 𝓝[s] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{y | f y ∈ v ∧ g (f y) = y}, hvf.and hL.eventually_left_inverse, ?_⟩
    rintro y ⟨⟨hy, e⟩, hys⟩
    exact ⟨f y, ⟨hy, maps hys⟩, e⟩
  exact ⟨K,g,v ∩ t,inter_subset_right,hvL.mono inter_subset_left,hm⟩

lemma replace_regular (i : Fin (n+1)) (x : Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p))
        (L : (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) x := by
  obtain ⟨L,hL,bij⟩ := replace_bijective i x p hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquivOfContinuous L.continuous,hL⟩
end SupportDimension
end

-- AffineEstimate
section
open Set MvPolynomial Filter
open scoped Topology ENNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma dim_le_of_regular {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    [SecondCountableTopology U] (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    dimH s ≤ dimH t := by
  by_contra! h
  obtain ⟨x, hx, hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨_, _, _, sub, lip, mem⟩ := local_lipschitz_cover s t f maps regular x hx
  exact (hd _ mem).not_ge (lip.dimH_image_le.trans (dimH_mono sub))

lemma dim_regular_piece (s : Set (Fin (n+1) → ℂ)) (i : Fin (n+1))
    (p : MvPolynomial (Fin (n+1)) F) :
    dimH {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0} ≤
      dimH ((fun x : Fin (n+1) → ℂ => x ∘ i.succAbove) '' s) := by
  refine le_trans ?_ ((LipschitzWith.prodMk_right (0 : ℂ)).dimH_image_le _)
  apply dim_le_of_regular _ _ (fun y => (y ∘ i.succAbove, aeval y p))
  · rintro y ⟨hy, he, _⟩
    exact ⟨y ∘ i.succAbove, ⟨y, hy, rfl⟩, by simp [he]⟩
  · rintro y ⟨_, _, hn⟩
    exact replace_regular i y p hn

lemma affine_bound (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Countable F] (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (s : Set (Fin n → ℂ))
    (h : ∀ x ∈ s, ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (x ∘ e)) :
    dimH s ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    rw [dimH_subsingleton (show s.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _)]
    exact bot_le
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · apply le_trans (dimH_mono (subset_univ s))
      rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, Module.finrank_pi,
        Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hnk)
    have hk : k + 1 ≤ n + 1 := lt_of_not_ge hnk
    let := polys (n+1)
    let U (p : MvPolynomial (Fin (n+1)) F) (i : Fin (n+1)) :=
      {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0}
    have cover : s ⊆ ⋃ p, ⋃ i, U p i := by
      intro x hx
      have dep : ¬ AlgebraicIndependent F x :=
        fun hxi => h x hx (Fin.castLE hk) (hxi.comp _ (Fin.castLE_injective hk))
      obtain ⟨p, i, hp⟩ := regular_relation x dep
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨i, hx, hp⟩⟩
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    refine (dim_regular_piece s i p).trans (ih _ ?_)
    rintro _ ⟨x, hx, rfl⟩ e
    exact h x hx (i.succAbove ∘ e)
end SupportDimension
end

-- ProjectiveEstimate
section
open Set MvPolynomial
open scoped Topology ENNReal
open OMA.S_wp_hodge_conjecture SegreTools.Projective

namespace SupportDimension

lemma proj_smooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))

lemma projective_bound (F : Subfield ℂ) [Countable F]
    (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (S : Set (HSpace n))
    (h : ∀ x ∈ S, ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = x ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)) :
    dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  let s := {y : Fin (n+1) → ℂ | y ≠ 0 ∧
    ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)}
  have hsub : S ⊆ projPt '' s := by
    intro x hx
    obtain ⟨y, hy, he, hdep⟩ := h x hx
    exact ⟨y, ⟨hy, hdep⟩, he⟩
  refine (dimH_mono hsub).trans (le_trans ?_ (affine_bound F polys k (n+1)
    s (fun _ hy => hy.2)))
  apply dimH_image_le_of_locally_lipschitzOn
  intro y hy
  obtain ⟨K, V, hV, lip⟩ := (proj_smooth hy.1).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, lip⟩

lemma normalized_lift {n k : ℕ} {F : Subfield ℂ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0)
    (h : ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)) :
    ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = projPt z ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · rw [hy, projPt_smul z (inv_ne_zero hb)]
  · intro e he
    apply h b hb (fun j => X (e j))
    simpa only [Function.comp_def, aeval_X, y] using he
end SupportDimension
end

-- AnalyticPatch
namespace SupportDimension
open Set Filter MvPolynomial
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma line_identity {U : Set E} {f : E → ℂ} {x : E}
    (op : IsOpen U) (cv : Convex ℝ U) (hd : DifferentiableOn ℂ f U)
    (hx : x ∈ U) (hz : f =ᶠ[𝓝 x] 0) :
    EqOn f 0 U := by
  intro y hy
  let path (t : ℂ) := (1-t) • x + t • y
  have der : Differentiable ℂ path :=
    ((differentiable_const _).sub differentiable_id).smul_const x |>.add
      (differentiable_id.smul_const y)
  have op' : IsOpen (path ⁻¹' U) := op.preimage der.continuous
  have ds : DifferentiableOn ℂ (f ∘ path) (path ⁻¹' U) :=
    hd.comp der.differentiableOn (fun _ h => h)
  have sub : segment ℝ (0 : ℂ) 1 ⊆ path ⁻¹' U := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have e : (1 : ℂ) - b • (1 : ℂ) = a • (1 : ℂ) := by
      rw [sub_eq_iff_eq_add,← add_smul,hab,one_smul]
    simp only [Set.mem_preimage,path,smul_zero,zero_add,e,smul_assoc,one_smul]
    exact cv hx hy ha hb hab
  have ha := (ds.analyticOnNhd op').mono sub
  have start : Tendsto path (𝓝 0) (𝓝 x) := by
    simpa [path] using (der.continuous.tendsto (0 : ℂ))
  have hz' : (f ∘ path) =ᶠ[𝓝 (0 : ℂ)] 0 := hz.comp_tendsto start
  have eq := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_segment (0 : ℂ) 1).isPreconnected (left_mem_segment ℝ _ _) hz'
  simpa [path] using eq (right_mem_segment ℝ (0 : ℂ) 1)

lemma differentiable_eval {I : Type} [Fintype I] {U : Set E} {g : E → I → ℂ}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial I ℂ) :
    DifferentiableOn ℂ (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiableOn_const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)
end SupportDimension

-- LocalPropagation
namespace SupportDimension
open Set
variable {E : Type} [TopologicalSpace E]

theorem propagate (S : Set E) (conn : IsPreconnected S) (P : E → Prop)
    (seed : ∃ U, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∀ x ∈ S ∩ U, P x)
    (step : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ U, IsOpen U → (S ∩ (V ∩ U)).Nonempty →
        (∀ z ∈ S ∩ U, P z) → ∀ z ∈ S ∩ V, P z) :
    ∀ x ∈ S, P x := by
  let A := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, P z}
  let B := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, z ∉ A}
  have oa : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have ob : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have cover : S ⊆ A ∪ B := by
    intro x hx
    by_cases a : x ∈ A
    · exact .inl a
    obtain ⟨V,ov,vx,reach⟩ := step x hx
    refine .inr ⟨V,ov,vx,?_⟩
    rintro z ⟨sz,vz⟩ ⟨U,ou,uz,p⟩
    exact a ⟨V,ov,vx,reach U ou ⟨z,sz,vz,uz⟩ p⟩
  obtain ⟨U,ou,⟨y,sy,uy⟩,hy⟩ := seed
  have sa : (S ∩ A).Nonempty := ⟨y,sy,U,ou,uy,hy⟩
  intro x hx
  rcases cover hx with ⟨V,_,vx,p⟩|b
  · exact p x ⟨hx,vx⟩
  obtain ⟨z,sz,az,V,_,vz,p⟩ := conn A B oa ob cover sa ⟨x,hx,b⟩
  exact (p z ⟨sz,vz⟩ az).elim
end SupportDimension

-- RelativeImage
namespace SupportDimension
open Set
variable {E H : Type} [TopologicalSpace E] [TopologicalSpace H]

lemma relative_open_image {S V : Set H} {U B : Set E}
    {f : E → H} {h : H → E} (op : IsOpen V) (ran : f '' U = S ∩ V)
    (cont : ContinuousOn h (S ∩ V)) (ret : ∀ u ∈ U, h (f u) = u)
    (ob : IsOpen B) (sub : B ⊆ U) :
    ∃ W, IsOpen W ∧ f '' B = S ∩ W := by
  obtain ⟨T,ot,eq⟩ := continuousOn_iff'.mp cont B ob
  refine ⟨V ∩ T,op.inter ot,?_⟩
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have mem : f u ∈ S ∩ V := ran ▸ Set.mem_image_of_mem f (sub hu)
    have pre : f u ∈ h ⁻¹' B := by rw [Set.mem_preimage,ret u (sub hu)]; exact hu
    have hT : f u ∈ T ∩ (S ∩ V) := eq ▸ (show f u ∈ h ⁻¹' B ∩ (S ∩ V) from ⟨pre,mem⟩)
    exact ⟨mem.1,mem.2,hT.1⟩
  · rintro ⟨sx,vx,tx⟩
    have mem : x ∈ S ∩ V := ⟨sx,vx⟩
    have pre : x ∈ h ⁻¹' B ∩ (S ∩ V) := by rw [eq]; exact ⟨tx,mem⟩
    obtain ⟨u,hu,rfl⟩ := (show x ∈ f '' U from ran.symm ▸ mem)
    refine ⟨u,?_,rfl⟩
    rw [← ret u hu]
    exact pre.1
end SupportDimension

-- ReciprocalColumn
namespace SupportDimension
open MvPolynomial
variable {K J : Type} [Field K]

def radial : MvPolynomial J K →+* Polynomial (MvPolynomial J K) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) * Polynomial.X)

lemma radial_zero (p : MvPolynomial J K) :
    (radial p).coeff 0 = C (eval (0 : J → K) p) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,eval_X]
    simp [radial]

lemma radial_eval (p : MvPolynomial J K) (t : J → K) (x : K) :
    Polynomial.eval₂ (eval t) x (radial p) = eval (fun j => t j * x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    simp [radial,Polynomial.eval₂_mul]

def reciprocal (p : MvPolynomial J K) : Polynomial (MvPolynomial J K) :=
  Polynomial.X * (radial p).reverse

theorem reciprocal_monic (p : MvPolynomial J K) (h : eval (0 : J → K) p = 1) :
    (reciprocal p).Monic := by
  have hc : (radial p).coeff 0 = 1 := by rw [radial_zero,h,map_one]
  apply Polynomial.monic_X.mul
  rw [Polynomial.Monic,Polynomial.reverse_leadingCoeff,
    Polynomial.trailingCoeff_eq_coeff_zero (by rw [hc]; exact one_ne_zero),hc]

theorem reciprocal_root (p : MvPolynomial J K) (t : J → K) (y : K)
    (root : y ≠ 0 → eval (fun j => t j / y) p = 0) :
    Polynomial.eval₂ (eval t) y (reciprocal p) = 0 := by
  rw [reciprocal,Polynomial.eval₂_mul,Polynomial.eval₂_X]
  by_cases hy : y = 0
  · rw [hy,zero_mul]
  have : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have he := (Polynomial.eval₂_reverse_eq_zero_iff (eval t) y⁻¹ (radial p)).mpr
    (by rw [radial_eval]; simpa only [div_eq_mul_inv] using root hy)
  rw [invOf_eq_inv,inv_inv] at he
  rw [he,mul_zero]
end SupportDimension

-- RegularFunctional
namespace SupportDimension
variable {R K U : Type} [CommRing R] [CommRing K]

def RegularOn (e : U → R →+* K) (A : Set U) (p : R) : Prop :=
  ∀ q, (∀ z ∈ A, e z p ≠ 0 → e z q = 0) → ∀ z ∈ A, e z q = 0
end SupportDimension

-- EliminateDivisor
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

def rowValues (g : J → MvPolynomial I K) (x : I → K) (j : J) := eval x (g j)

lemma eval_row_poly (g : J → MvPolynomial I K) (x : I → K)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) :
    eval x (Polynomial.eval₂ (bind₁ g).toRingHom p q) =
      Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q := by
  rw [Polynomial.hom_eval₂]
  have eq : (eval x).comp (bind₁ g).toRingHom = eval (rowValues g x) := by
    apply RingHom.ext
    intro u
    exact eval₂Hom_bind₁ (RingHom.id K) x g u
  rw [eq]

theorem eliminate_divisor (S : Set (I → K)) (g : J → MvPolynomial I K)
    (p : MvPolynomial I K) (reg : RegularOn eval S p)
    (q : Polynomial (MvPolynomial J K)) (hq : q ≠ 0)
    (ann : ∀ x ∈ S, Polynomial.eval₂ (eval (rowValues g x)) (eval x p) q = 0) :
    ∃ b : MvPolynomial J K, b ≠ 0 ∧ ∀ x ∈ S, eval x p = 0 → eval (rowValues g x) b = 0 := by
  obtain ⟨r,hr,nd⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  simp only [map_zero,sub_zero] at hr nd
  have hnz : r.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr nd
  let a := Polynomial.eval₂ (bind₁ g).toRingHom p r
  have h : ∀ x ∈ S, eval x a = 0 := by
    apply reg
    intro x hx hp
    have hh := ann x hx
    rw [hr,Polynomial.eval₂_mul,Polynomial.eval₂_X_pow] at hh
    unfold a
    rw [eval_row_poly]
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hp)
  refine ⟨r.coeff 0,hnz,?_⟩
  intro x hx hp
  have hh := h x hx
  unfold a at hh
  rwa [eval_row_poly,hp,Polynomial.eval₂_at_zero] at hh
end SupportDimension

-- TupleIntegral
namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

theorem integral_coordinates (S : Set (I → K)) (g : J → MvPolynomial I K)
    (coord : ∀ i, ∃ f : Polynomial (MvPolynomial J K), f.Monic ∧
      ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (z i) f = 0)
    (p : MvPolynomial I K) :
    ∃ q : Polynomial (MvPolynomial J K), q.Monic ∧
      ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0 := by
  let φ : MvPolynomial J K →+* (S → K) :=
    RingHom.pi (fun z : S => eval (rowValues g z.val))
  let : Algebra (MvPolynomial J K) (S → K) := φ.toAlgebra
  let asFun : MvPolynomial I K →+* (S → K) := RingHom.pi (fun z : S => eval z.val)
  have ev (r : S → K) (f : Polynomial (MvPolynomial J K)) (z : S) :
      Polynomial.eval₂ φ r f z = Polynomial.eval₂ (eval (rowValues g z.val)) (r z) f := by
    let π := Pi.evalRingHom (fun _ : S => K) z
    change π (Polynomial.eval₂ φ r f) = _
    rw [Polynomial.hom_eval₂]
    have eq : π.comp φ = eval (rowValues g z.val) := RingHom.ext fun _ => rfl
    rw [eq]
    rfl
  have hi : ∀ a : MvPolynomial I K, IsIntegral (MvPolynomial J K) (asFun a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      have eq : asFun (C c) = algebraMap (MvPolynomial J K) (S → K) (C c) := by
        funext z
        change eval z.val (C c) = eval (rowValues g z.val) (C c)
        rw [eval_C,eval_C]
      rw [eq]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      apply hp.mul
      obtain ⟨f,hf,root⟩ := coord i
      refine ⟨f,hf,?_⟩
      change Polynomial.eval₂ φ (asFun (X i)) f = 0
      funext z
      rw [ev]
      change Polynomial.eval₂ _ (eval z.val (X i)) _ = 0
      rw [eval_X]
      exact root z.val z.property
  obtain ⟨f,hf,root⟩ := hi p
  refine ⟨f,hf,?_⟩
  intro z hz
  have h : Polynomial.eval₂ φ (asFun p) f ⟨z,hz⟩ = 0 := congrFun root ⟨z,hz⟩
  rw [ev] at h
  exact h
end SupportDimension

-- ProjectiveFacts
namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      SegreTools.Projective.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
variable {I J F : Type} [Field F] [Algebra F ℂ]

lemma homogeneous_chart (p : MvPolynomial I F) (b : J) (e : I → J) :
    ∃ N : ℕ, ∃ q : MvPolynomial J F, q.IsHomogeneous N ∧
      ∀ z : J → ℂ, z b ≠ 0 → aeval z q = z b ^ N * aeval ((fun i => z i / z b) ∘ e) p := by
  have hx (n : ℕ) : (X b ^ n : MvPolynomial J F).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X F b).pow n
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hm,ep⟩ := hp
    obtain ⟨n,Q,hn,eq⟩ := hq
    refine ⟨m+n,_,(hm.mul (hx n)).add ((hx m).mul hn),?_⟩
    intro z hz
    simp only [map_add,map_mul,map_pow,aeval_X,ep z hz,eq z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hm,ep⟩ := hp
    refine ⟨m+1,_,hm.mul (isHomogeneous_X F (e i)),?_⟩
    intro z hz
    simp only [map_mul,aeval_X,ep z hz,pow_succ,Function.comp_apply]
    field_simp
end SupportDimension.Facts

-- BilinearFibre
namespace SupportDimension
open MvPolynomial
variable {K I L M : Type} [Field K]

def fibreMatrix [DecidableEq M] {R : Type} [CommRing R] (e : L → I → M) (y : I → R)
    (a : (L × I × I) × M) : R :=
  (if a.2 = e a.1.1 a.1.2.1 then y a.1.2.2 else 0) -
  (if a.2 = e a.1.1 a.1.2.2 then y a.1.2.1 else 0)

def fibre (G : Set (M → K)) (e : L → I → M) (y : I → K) : Prop :=
  ∃ z ∈ G, ∀ l i j, y j * z (e l i) - y i * z (e l j) = 0

lemma fibre_smul {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (h : fibre G e y) (c : K) : fibre G e (c • y) := by
  obtain ⟨z,hz,eq⟩ := h
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_assoc,mul_assoc,← mul_sub,eq,mul_zero]

lemma fibre_of_product {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (z : M → K) (hz : z ∈ G) (x : L → K) (eq : ∀ l i, z (e l i) = x l * y i) :
    fibre G e y := by
  refine ⟨z,hz,?_⟩
  intro l i j
  rw [eq,eq]
  ring

lemma factor_fibre {G : Set (M → K)} {e : L → I → M} {y : I → K}
    (cover : ∀ z ∈ G, ∃ l i, z (e l i) ≠ 0)
    (hy : y ≠ 0) (h : fibre G e y) :
    ∃ z ∈ G, ∃ x : L → K, x ≠ 0 ∧ ∀ l i, z (e l i) = x l * y i := by
  obtain ⟨z,hz,eq⟩ := h
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  let x := fun l => z (e l b) / y b
  have rep (l i) : z (e l i) = x l * y i := by
    unfold x
    rw [div_mul_eq_mul_div,eq_div_iff nz, mul_comm _ (y b),mul_comm _ (y i)]
    exact sub_eq_zero.mp (eq l i b)
  refine ⟨z,hz,x,?_,rep⟩
  intro hx
  obtain ⟨l,i,hi⟩ := cover z hz
  exact hi (by rw [rep,hx,Pi.zero_apply,zero_mul])

lemma fibre_dot [Fintype M] [DecidableEq M] (e : L → I → M) (y : I → K) (z : M → K) (l : L) (i j : I) :
    (∑ a : M, fibreMatrix e y ((l,i,j),a) * z a) =
      y j * z (e l i) - y i * z (e l j) := by
  simp only [fibreMatrix,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma fibre_pull_eval [DecidableEq M] (e : L → I → M) (p : MvPolynomial ((L × I × I) × M) K)
    (y : I → K) :
    eval y (aeval (fibreMatrix e (X : I → MvPolynomial I K)) p) =
      eval (fibreMatrix e y) p := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  have eq : (fun a => aeval y (fibreMatrix e (X : I → MvPolynomial I K) a)) =
      fibreMatrix e y := by
    funext a
    simp only [fibreMatrix,map_sub]
    split_ifs <;> simp
  rw [eq,aeval_eq_eval]

def RowOpens [Fintype M] (J : Type) (G : Set (M → K)) : Prop :=
  ∀ R : J × M → K, (∀ z ∈ G, ∃ j, (∑ i, R (j,i) * z i) ≠ 0) →
    ∃ p : MvPolynomial (J × M) K, eval R p = 1 ∧
      ∀ T : J × M → K, eval T p ≠ 0 → ∀ z ∈ G, ∃ j, (∑ i, T (j,i) * z i) ≠ 0

theorem separate_fibre [Fintype M] [DecidableEq M] (G : Set (M → K)) (e : L → I → M)
    (cert : RowOpens (L × I × I) G) (y : I → K) (hy : ¬ fibre G e y) :
    ∃ p : MvPolynomial I K, eval y p = 1 ∧ ∀ w, fibre G e w → eval w p = 0 := by
  have good : ∀ z ∈ G, ∃ j, (∑ i, fibreMatrix e y (j,i) * z i) ≠ 0 := by
    intro z hz
    by_contra h
    apply hy
    refine ⟨z,hz,?_⟩
    intro l i j
    rw [← fibre_dot e y z]
    exact not_ne_iff.mp (fun h' => h ⟨(l,i,j),h'⟩)
  obtain ⟨p,hp,ok⟩ := cert _ good
  refine ⟨aeval (fibreMatrix e (X : I → MvPolynomial I K)) p,?_,?_⟩
  · rw [fibre_pull_eval,hp]
  rintro w ⟨z,hz,h⟩
  rw [fibre_pull_eval]
  by_contra ne
  obtain ⟨⟨l,i,j⟩,hn⟩ := ok _ ne z hz
  exact hn ((fibre_dot e w z l i j).trans (h l i j))
end SupportDimension

-- ProjectiveCuts
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
open SupportDimension.Facts
variable {L : Type} {m n k : ℕ}

def coneOf (G : Set (HSpace m)) : Set (Fin (m+1) → ℂ) :=
  {z | z ≠ 0 ∧ projPt z ∈ G}

def projectRows (G : Set (HSpace m)) (e : L → Fin (n+1) → Fin (m+1)) :
    Set (HSpace n) :=
  {x | ∃ y, y ≠ 0 ∧ projPt y = x ∧ fibre (coneOf G) e y}

lemma cone_row_opens {G : Set (HSpace m)} (alg : ProjAlg m G) (J : Type) :
    RowOpens J (coneOf G) := by
  obtain ⟨A,hom,eq⟩ := alg
  intro R hr
  obtain ⟨p,hp,hgood⟩ := cone_certificate A hom R
    (fun z hz hs => hr z ⟨hz,(eq _).mpr ⟨z,hz,rfl,hs⟩⟩)
  refine ⟨p,hp,?_⟩
  intro T hT z hz
  obtain ⟨w,hw,hwe,hA⟩ := (eq _).mp hz.2
  obtain ⟨i,hi⟩ := hgood T hT w hw hA
  exact ⟨i,fun h => hi (dot_eq_zero_of_projPt_eq hw hwe.symm (fun j => T (i,j)) h)⟩

lemma homogeneous_fibre_cut {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) (y : Fin (n+1) → ℂ)
    (hy : y ≠ 0) (miss : ¬ fibre (coneOf G) e y) :
    ∃ p : MvPolynomial (Fin (n+1)) ℂ, (∃ d, p.IsHomogeneous d) ∧
      eval y p ≠ 0 ∧ ∀ w, fibre (coneOf G) e w → eval w p = 0 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  have nz : y b ≠ 0 := hb
  have hn : ¬ fibre (coneOf G) e ((y b)⁻¹ • y) := by
    intro h
    exact miss (by simpa only [smul_inv_smul₀ nz] using fibre_smul h (y b))
  obtain ⟨p,one,van⟩ := separate_fibre (coneOf G) e (cone_row_opens alg _) _ hn
  obtain ⟨d,q,hq,eq⟩ := homogeneous_chart p b id
  have formula (w : Fin (n+1) → ℂ) (h : w b ≠ 0) :
      eval w q = w b ^ d * eval ((w b)⁻¹ • w) p := by
    have ee : ((fun i => w i / w b) ∘ id) = (w b)⁻¹ • w := by
      funext i
      simp [div_eq_mul_inv,mul_comm]
    simpa only [aeval_eq_eval,ee] using eq w h
  refine ⟨X b * q, ⟨1+d,(isHomogeneous_X ℂ b).mul hq⟩,?_,?_⟩
  · rw [map_mul,eval_X,formula y nz,one,mul_one]
    exact mul_ne_zero nz (pow_ne_zero _ nz)
  intro w hw
  rw [map_mul,eval_X]
  by_cases h : w b = 0
  · rw [h,zero_mul]
  rw [formula w h,van _ (fibre_smul hw _),mul_zero,mul_zero]

theorem algebraic_projectRows {G : Set (HSpace m)} (alg : ProjAlg m G)
    (e : L → Fin (n+1) → Fin (m+1)) : ProjAlg n (projectRows G e) := by
  let A := {p : MvPolynomial (Fin (n+1)) ℂ | (∃ d, p.IsHomogeneous d) ∧
    ∀ w, fibre (coneOf G) e w → eval w p = 0}
  refine ⟨A,fun _ h => h.1,?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,ept,hi⟩
    exact ⟨y,hy,ept,fun p hp => hp.2 y hi⟩
  rintro ⟨y,hy,ept,van⟩
  refine ⟨y,hy,ept,?_⟩
  by_contra miss
  obtain ⟨p,hp,ne,eq⟩ := homogeneous_fibre_cut alg e y hy miss
  exact ne (van p ⟨hp,eq⟩)

lemma intersection_alg {Y Z : Set (HSpace n)} (hY : ProjAlg n Y) (hZ : ProjAlg n Z) :
    ProjAlg n (Y ∩ Z) := by
  obtain ⟨A,hA,eA⟩ := hY
  obtain ⟨B,hB,eB⟩ := hZ
  refine ⟨A ∪ B,fun p h => h.elim (hA p) (hB p),?_⟩
  intro x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨z,hz,ez,hzA⟩ := (eA x).mp a
    obtain ⟨w,hw,ew,hwB⟩ := (eB x).mp b
    obtain ⟨c,_,eq⟩ := exists_smul_of_projPt_eq hz hw (ez.trans ew.symm)
    refine ⟨z,hz,ez,?_⟩
    intro p hp
    rcases hp with hp|hp
    · exact hzA p hp
    obtain ⟨d,hd⟩ := hB p hp
    rw [eq,eval_smul hd,hwB p hp,mul_zero]
  rintro ⟨z,hz,ez,van⟩
  exact ⟨(eA x).mpr ⟨z,hz,ez,fun p hp => van p (.inl hp)⟩,
    (eB x).mpr ⟨z,hz,ez,fun p hp => van p (.inr hp)⟩⟩
end SupportDimension

-- AvoidDirection
namespace SupportDimension
variable {K I : Type} [Field K] [Fintype I]

def rows {J : Type} (L : J → I → K) (x : I → K) (j : J) := ∑ i, L j i * x i

theorem avoid_direction {r : ℕ} (S : Set (I → K))
    (stable : ∀ x ∈ S, ∀ t : K, t ≠ 0 → t • x ∈ S)
    (L : Fin (r+1) → I → K) (avoid : ∀ x ∈ S, ∃ j, rows L x j ≠ 0)
    (a : Fin (r+1) → K) (ha : a 0 ≠ 0) (miss : ∀ x ∈ S, rows L x ≠ a) :
    ∃ M : Fin r → I → K, ∀ x ∈ S, ∃ j, rows M x j ≠ 0 := by
  let M : Fin r → I → K := fun j i => L j.succ i - (a j.succ / a 0) * L 0 i
  refine ⟨M,?_⟩
  intro x hx
  by_contra bad
  let c := rows L x 0 / a 0
  have eq (j : Fin (r+1)) : rows L x j = c * a j := by
    cases j using Fin.cases with
    | zero => exact (div_mul_cancel₀ _ ha).symm
    | succ i =>
      have h : rows M x i = 0 := not_ne_iff.mp (fun ne => bad ⟨i,ne⟩)
      have em : rows L x i.succ - (a i.succ / a 0) * rows L x 0 = 0 := by
        simpa only [rows,M,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using h
      rw [sub_eq_zero.mp em]
      unfold c
      ring
  have hc : c ≠ 0 := by
    intro zero
    obtain ⟨j,hj⟩ := avoid x hx
    exact hj (by rw [eq,zero,zero_mul])
  apply miss (c⁻¹ • x) (stable x hx _ (inv_ne_zero hc))
  funext j
  have e : rows L (c⁻¹ • x) j = c⁻¹ * rows L x j := by
    unfold rows
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [e,eq,inv_mul_cancel_left₀ hc]
end SupportDimension

-- CutSupport
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
open SupportDimension.Facts
variable {m r : ℕ} {S D : Set (HSpace m)}

lemma direction_ne (R : MvPolynomial (Fin (r+1)) ℂ) (h : R ≠ 0) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ eval a R ≠ 0 := by
  by_contra bad
  have ne : X 0 * R ≠ 0 := mul_ne_zero (X_ne_zero _) h
  apply ne
  apply MvPolynomial.funext
  intro a
  rw [map_mul,eval_X,map_zero]
  by_cases az : a 0 = 0
  · rw [az,zero_mul]
  have v : eval a R = 0 := not_ne_iff.mp (fun hv => bad ⟨a,az,hv⟩)
  rw [v,mul_zero]

def linearRow {I : Type} [Fintype I] (r : I → ℂ) : MvPolynomial I ℂ :=
  ∑ i, C (r i) * X i

lemma eval_linearRow {I : Type} [Fintype I] (r z : I → ℂ) :
    eval z (linearRow r) = ∑ i, r i * z i := by
  simp only [linearRow,map_sum,map_mul,eval_X,eval_C]

def cutSet (S : Set (HSpace m)) (p : MvPolynomial (Fin (m+1)) ℂ) : Set (HSpace m) :=
  {x ∈ S | ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma cutSet_alg (alg : ProjAlg m S) {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) : ProjAlg m (cutSet S p) := by
  apply intersection_alg alg
  refine ⟨{p},?_,?_⟩
  · intro q hq
    obtain rfl := Set.mem_singleton_iff.mp hq
    exact ⟨_,hp⟩
  intro x
  simp
  exact Iff.rfl

lemma cutSet_zero {p : MvPolynomial (Fin (m+1)) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∀ z ∈ coneOf (cutSet S p), eval z p = 0 := by
  rintro z ⟨hz,_,w,hw,hpt,zero⟩
  obtain ⟨c,_,rep⟩ := exists_smul_of_projPt_eq hz hw hpt.symm
  rw [rep,eval_smul hp,zero,mul_zero]
end SupportDimension

-- SmoothDrop
namespace SupportDimension
open Set Filter MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
open SupportDimension.Facts
open scoped Topology
variable {m d k : ℕ} {S D : Set (HSpace m)}

def everyLift (q : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z q = 0

lemma lift_continuous {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)} (h : HolLiftInto S U g) :
    ContinuousOn (fun u => projPt (g u)) U := by
  have c := h.2.1.continuousOn
  rw [continuousOn_pi]
  intro ij
  have ci (i : Fin (m+1)) : ContinuousOn (fun u => g u i) U :=
    (continuous_apply i).comp_continuousOn c
  refine ((ci ij.1).mul (ci ij.2).star).div ?_ (fun u hu => normSum_ne_zero' (h.2.2 u hu).1)
  exact continuousOn_finsetSum _ (fun i _ => (ci i).mul (ci i).star)

lemma lift_propagate (sm : SmoothProj m d S) (q : MvPolynomial (Fin (m+1)) ℂ)
    (seed : ∃ W, IsOpen W ∧ (S ∩ W).Nonempty ∧ ∀ x ∈ S ∩ W, everyLift q x) :
    ∀ z ∈ coneOf S, eval z q = 0 := by
  have step (x) (sx : x ∈ S) :
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ W, IsOpen W → (S ∩ (V ∩ W)).Nonempty →
        (∀ z ∈ S ∩ W, everyLift q z) → ∀ z ∈ S ∩ V, everyLift q z := by
    obtain ⟨U,V,g,h,hg,ov,vx,ran,hc,ret,_⟩ := sm.2.2 x sx
    obtain ⟨u,hu,eu⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [ran]; exact ⟨sx,vx⟩)
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hg.1 u hu
    let B := Metric.ball u r
    have op : IsOpen B := Metric.isOpen_ball
    obtain ⟨V',op',img⟩ := relative_open_image ov ran hc ret op sub
    have hx : x ∈ S ∩ V' := by rw [← img]; exact ⟨u,Metric.mem_ball_self hr,eu⟩
    refine ⟨V',op',hx.2,?_⟩
    rintro W ow ⟨y,sy,vy,wy⟩ van t ht z hz ez
    obtain ⟨v,hv,ev⟩ := (show y ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ⟨sy,vy⟩)
    obtain ⟨w,hw,ew⟩ := (show t ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ht)
    obtain ⟨a,ha,rep⟩ := exists_smul_of_projPt_eq hz (hg.2.2 w (sub hw)).1 (ez.trans ew.symm)
    let f (t : HChartSpace d) := eval (a • g t) q
    have df : DifferentiableOn ℂ f B :=
      differentiable_eval ((differentiableOn_const a).smul (hg.2.1.mono sub)) q
    have nh : B ∩ (fun t => projPt (g t)) ⁻¹' W ∈ 𝓝 v :=
      ((lift_continuous hg |>.mono sub).isOpen_inter_preimage op ow).mem_nhds
        ⟨hv,(congrArg (fun t => t ∈ W) ev).mpr wy⟩
    have locally : f =ᶠ[𝓝 v] 0 := by
      filter_upwards [nh] with t ht
      obtain ⟨nt,st⟩ := hg.2.2 t (sub ht.1)
      exact van _ ⟨st,ht.2⟩ (a • g t) (smul_ne_zero ha nt) (projPt_smul _ ha)
    rw [rep]
    exact line_identity op (convex_ball _ _) df hv locally hw
  intro z hz
  exact propagate S sm.2.1.isPreconnected (everyLift q) seed step _ hz.2 z hz.1 rfl
end SupportDimension

-- DivisorPieces
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {m d k : ℕ} {S D C : Set (HSpace m)}

lemma small_mono_index (h : SmallSupport m d C) (le : d ≤ k) : SmallSupport m k C := by
  obtain ⟨alg,A,avoid⟩ := h
  have pos (j : Fin (k+1)) : j.val % (d+1) < d+1 := Nat.mod_lt _ (Nat.succ_pos _)
  let B (j : Fin (k+1)) := A ⟨j.val % (d+1),pos j⟩
  refine ⟨alg,B,?_⟩
  intro z hz mem
  obtain ⟨i,hi⟩ := avoid z hz mem
  let j := Fin.castLE (Nat.succ_le_succ le) i
  have eq : B j = A i := by
    apply congrArg A
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact ⟨j,by rw [eq]; exact hi⟩

lemma small_union (hc : SmallSupport m k C) (hd : SmallSupport m k D) :
    SmallSupport m k (C ∪ D) := by
  obtain ⟨p,L,hL,cp⟩ := row_certificate hc
  obtain ⟨q,M,hM,dq⟩ := row_certificate hd
  have hp : p ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hL; exact hL)
  have hq : q ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hM; exact hM)
  have ex : ∃ R, eval R (p*q) ≠ 0 := by
    by_contra hn
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro R
    rw [map_zero]
    exact not_ne_iff.mp (fun h => hn ⟨R,h⟩)
  obtain ⟨R,hr⟩ := ex
  rw [map_mul] at hr
  refine ⟨projAlg_union hc.1 hd.1,fun j i => R (j,i),?_⟩
  rintro z hz (c | d)
  · exact cp R (left_ne_zero_of_mul hr) z hz c
  · exact dq R (right_ne_zero_of_mul hr) z hz d
end SupportDimension

-- MetricDimension
namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped ENNReal
variable {m d k : ℕ} {C : Set (HSpace m)}

lemma poly_count (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

theorem dim_of_small (small : SmallSupport m k C) : dimH C ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨F,ct,dep⟩ := coordinates_of_small small
  have : Countable F := ct
  refine projective_bound F (fun r => poly_count (Fin r) F) k m C ?_
  intro x hx
  obtain ⟨_,_,test⟩ := small.1
  obtain ⟨z,hz,rfl,_⟩ := (test x).mp hx
  exact normalized_lift hz (dep z hz hx)

theorem smooth_dim_lower (sm : SmoothProj m d C) : ((2*d : ℕ) : ℝ≥0∞) ≤ dimH C := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,h,hg,_,vx,img,hc,ret,inj⟩ := sm.2.2 _ hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [img]; exact ⟨hx,vx⟩)
  have diff (v) (hv : v ∈ U) : DifferentiableAt ℝ (fun t => projPt (g t)) v :=
    ((proj_smooth (hg.2.2 v hv).1).differentiableAt one_ne_zero).comp v
      ((hg.2.1.differentiableAt (hg.1.mem_nhds hv)).restrictScalars ℝ)
  have lower := (chart_dim_le _ h img hc ret diff inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (hg.1.mem_nhds hu),finrank_real_of_complex,
    Module.finrank_pi,Fintype.card_fin] at lower
  exact lower

theorem smooth_small_iff (sm : SmoothProj m d C) : SmallSupport m k C ↔ d ≤ k := by
  refine ⟨?_,fun h => small_mono_index (smoothProj_smallSupport sm) h⟩
  intro small
  have le : 2*d ≤ 2*k := Nat.cast_le.mp ((smooth_dim_lower sm).trans (dim_of_small small))
  omega
end SupportDimension

-- RootAdjoin
namespace SupportDimension
open MvPolynomial
variable {I J K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem specialize_monic (S : Set (I → K)) (g : J → MvPolynomial I K)
    (π : MvPolynomial I K →ₐ[K] A)
    (van : ∀ p, (∀ z ∈ S, eval z p = 0) → π p = 0)
    (p : MvPolynomial I K) (q : Polynomial (MvPolynomial J K)) (hq : q.Monic)
    (root : ∀ z ∈ S, Polynomial.eval₂ (eval (rowValues g z)) (eval z p) q = 0) :
    let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
    ∃ b : Polynomial B, b.Monic ∧ Polynomial.eval₂ (algebraMap B A) (π p) b = 0 := by
  let B := Algebra.adjoin K (Set.range (fun j => π (g j)))
  let t : J → B := fun j => ⟨π (g j),Algebra.subset_adjoin ⟨j,rfl⟩⟩
  let ρ := aeval (R := K) t
  have eq : B.val.comp ρ = π.comp (bind₁ g) := by
    ext j
    simp [ρ,t]
  have e : (algebraMap B A).comp ρ.toRingHom = π.toRingHom.comp (bind₁ g).toRingHom :=
    congrArg AlgHom.toRingHom eq
  refine ⟨q.map ρ.toRingHom, hq.map _, ?_⟩
  change Polynomial.eval₂ (algebraMap B A) (π p) (q.map ρ.toRingHom) = 0
  rw [Polynomial.eval₂_map,e]
  have h := van (Polynomial.eval₂ (bind₁ g).toRingHom p q)
    (fun z hz => (eval_row_poly g z p q).trans (root z hz))
  change π.toRingHom (Polynomial.eval₂ (bind₁ g).toRingHom p q) = 0 at h
  rw [Polynomial.hom_eval₂] at h
  exact h
end SupportDimension

-- MetricAvoidance
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped Topology ENNReal

lemma diff_dim_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (h : DifferentiableOn ℝ f s) :
    dimH (f '' s) ≤ dimH s := by
  apply pointwise_dim
  intro x hx
  obtain ⟨C,b⟩ := (h x hx).isBigO_sub.bound
  refine ⟨C,?_⟩
  filter_upwards [b] with y hy
  simpa only [dist_eq_norm] using hy
variable {n r k : ℕ} {Y : Set (HSpace n)}

def onColumn (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (x : HSpace n) (j : Fin (r+1)) : ℂ := rows L (fun l => x (l,i)) j

lemma column_formula (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (z : Fin (n+1) → ℂ) (j : Fin (r+1)) :
    onColumn L i (projPt z) j =
      rows L z j * (star (z i) / (∑ l, z l * star (z l))) := by
  simp only [onColumn,projPt,rows,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

lemma miss_ratio (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞))
    (L : Fin (r+1) → Fin (n+1) → ℂ) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ ∀ z ∈ coneOf Y, rows L z ≠ a := by
  let U (i : Fin (n+1)) := {x ∈ Y | onColumn L i x 0 ≠ 0}
  let f (i : Fin (n+1)) (x : HSpace n) (j : Fin r) :=
    onColumn L i x j.succ / onColumn L i x 0
  have ub (i : Fin (n+1)) : dimH (f i '' U i) ≤ dimH Y := by
    refine le_trans (diff_dim_le ?_) (dimH_mono (show U i ⊆ Y from fun _ h => h.1))
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro j
    have diff (b : Fin (r+1)) :
        DifferentiableAt ℝ (fun u => onColumn L i u b) x := by
      unfold onColumn rows
      apply DifferentiableAt.fun_sum
      intro l _
      fun_prop
    change DifferentiableAt ℝ (fun u => onColumn L i u j.succ / onColumn L i u 0) x
    simp only [div_eq_mul_inv]
    exact (diff j.succ).fun_mul ((diff 0).inv hx.2)
  obtain ⟨b,hb⟩ : ∃ b, b ∉ ⋃ i, f i '' U i := by
    by_contra! bad
    have le := dimH_mono (show (univ : Set (Fin r → ℂ)) ⊆ ⋃ i, f i '' U i from
      fun x _ => bad x)
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,
      Fintype.card_fin,dimH_iUnion] at le
    exact hY.not_ge (le.trans (iSup_le ub))
  refine ⟨Fin.cons 1 b,by simp,?_⟩
  intro z hz eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
  have den : onColumn L i (projPt z) 0 ≠ 0 := by
    rw [column_formula,eq,Fin.cons_zero,one_mul]
    exact div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' hz.1)
  apply hb
  refine mem_iUnion.mpr ⟨i,projPt z,⟨hz.2,den⟩,?_⟩
  funext j
  apply (div_eq_iff den).mpr
  rw [column_formula,column_formula,eq,Fin.cons_zero,Fin.cons_succ,one_mul]

theorem avoid_of_dim (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞)) :
    ∃ L : Fin r → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0 := by
  have stable (z) (hz : z ∈ coneOf Y) (a : ℂ) (ha : a ≠ 0) : a • z ∈ coneOf Y :=
    ⟨smul_ne_zero ha hz.1,by rw [projPt_smul z ha]; exact hz.2⟩
  let Good (m : ℕ) := ∃ L : Fin m → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0
  have start : Good (r+(n+1)) := by
    let A : Fin (r+(n+1)) → Fin (n+1) → ℂ := fun j i => if i.val = j.val then 1 else 0
    refine ⟨A,?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
    let b : Fin (r+(n+1)) := Fin.castLE (Nat.le_add_left _ _) j
    have e : rows A z b = z j := by
      unfold rows
      rw [Finset.sum_eq_single j]
      · simp [A,b]
      · intro i _ ne
        have h : i.val ≠ j.val := fun hi => ne (Fin.ext hi)
        simp [A,b,h]
      · simp
    exact ⟨b,by rw [e]; exact hj⟩
  have shrink (s : ℕ) : Good (r+s) → Good r := by
    induction s with
    | zero => exact fun h => h
    | succ s ih =>
      rintro ⟨L,avoid⟩
      have lt : dimH Y < ((2*(r+s) : ℕ) : ℝ≥0∞) :=
        hY.trans_le (Nat.cast_le.mpr (by omega))
      obtain ⟨a,ha,miss⟩ := miss_ratio lt L
      exact ih (avoid_direction _ stable L avoid a ha miss)
  exact shrink _ start

theorem small_of_dim_lt (alg : ProjAlg n Y) (hY : dimH Y < ((2*(k+1) : ℕ) : ℝ≥0∞)) :
    SmallSupport n k Y := by
  obtain ⟨L,avoid⟩ := avoid_of_dim hY
  exact ⟨alg,L,fun z hz hy => avoid z ⟨hz,hy⟩⟩

theorem small_iff_dim (alg : ProjAlg n Y) :
    SmallSupport n k Y ↔ dimH Y ≤ ((2*k : ℕ) : ℝ≥0∞) :=
  ⟨dim_of_small,fun h => small_of_dim_lt alg (h.trans_lt (Nat.cast_lt.mpr (by omega)))⟩
end SupportDimension

-- LiftAtlas
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure LiftChart (C : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  h : HSpace n → HChartSpace d
  lift : HolLiftInto C U g
  op : IsOpen V
  image : (fun u => projPt (g u)) '' U = C ∩ V
  cont : ContinuousOn h (C ∩ V)
  ret : ∀ u ∈ U, h (projPt (g u)) = u
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

def HasCharts (C : Set (HSpace n)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V

theorem smooth_charts (sm : SmoothProj n d C) : HasCharts C d := by
  intro x hx
  obtain ⟨U,V,g,h,lift,op,vx,img,cont,ret,inj⟩ := sm.2.2 x hx
  exact ⟨⟨U,V,g,h,lift,op,img,cont,ret,inj⟩,vx⟩

end SupportDimension
-- FibrePatch
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped Topology ENNReal
variable {m n k d l : ℕ} {Y : Set (HSpace n)} {C D : Set (HSpace m)}

theorem lift_c1 {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)}
    (lift : HolLiftInto C U g) {u} (hu : u ∈ U) :
    ContDiffAt ℝ 1 (fun v => projPt (g v)) u :=
  (proj_smooth (lift.2.2 u hu).1).comp u
    ((complex_c1 lift.1 lift.2.1 hu).restrict_scalars ℝ)

end SupportDimension
-- LiftAtlas
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}
theorem LiftChart.coordinate (A : LiftChart C d) {x} (hx : x ∈ C ∩ A.V) :
    A.h x ∈ A.U ∧ projPt (A.g (A.h x)) = x := by
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun u => projPt (A.g u)) '' A.U by rw [A.image]; exact hx)
  rw [A.ret _ hu]
  exact ⟨hu,rfl⟩

end SupportDimension
-- AffinePart
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped Topology
variable {n d : ℕ} {C : Set (HSpace n)} {u : HChartSpace d}
    {z w : Fin (n+1) → ℂ} {i : Fin (n+1)}

def affinePart (i : Fin (n+1)) (z : Fin (n+1) → ℂ) := (z i)⁻¹ • z

end SupportDimension
-- ProjectorAction
namespace SmallHodge
open OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {n : ℕ}

abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ
end SmallHodge
namespace SmallHodge
open MvPolynomial OMA.S_wp_hodge_conjecture SupportDimension
abbrev ConePoly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

namespace Padding
variable {n : ℕ} {Y : Set (HSpace n)}
lemma rep_of_mem (alg : ProjAlg n Y) {P} (h : P ∈ Y) :
    ∃ z : HomVec n, z ≠ 0 ∧ projPt z = P := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨z,hz,he,_⟩ := (eq _).mp h
  exact ⟨z,hz,he⟩
end Padding
end SmallHodge
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

abbrev SegreIndex (r n m : ℕ) := Fin (r+1) × Fin (n+1) ≃ Fin (m+1)
variable (e : SegreIndex r n m)

def pairIndex : SegreIndex n r m := (Equiv.prodComm _ _).trans e

def tensor (x : HomVec r) (y : HomVec n) : HomVec m :=
  fun i => x (e.symm i).1 * y (e.symm i).2

lemma tensor_apply (x : HomVec r) (y : HomVec n) (l i) :
    tensor e x y (e (l,i)) = x l * y i := by simp [tensor]

lemma tensor_ne {x : HomVec r} {y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    tensor e x y ≠ 0 := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  intro h
  apply mul_ne_zero (show x l ≠ 0 from hl) (show y i ≠ 0 from hi)
  rw [← tensor_apply e,h,Pi.zero_apply]

def traceFn (P : HSpace m) : HSpace n :=
  fun ij => ∑ k, P (e (k,ij.1),e (k,ij.2))

lemma traceFn_smooth : ContDiff ℝ ∞ (traceFn e) := by
  apply contDiff_pi.mpr
  intro ij
  exact ContDiff.sum fun k _ =>
    (ContinuousLinearMap.proj (e (k,ij.1),e (k,ij.2)) : HSpace m →L[ℝ] ℂ).contDiff

def traceMatrix : C(HSpace m,HSpace n) := ⟨traceFn e,(traceFn_smooth e).continuous⟩

lemma trace_regular : ContDiff ℝ ∞ (traceMatrix e) := traceFn_smooth e

lemma tensor_norm_sum (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (h : ∀ i j, a (e (i,j)) = x i * y j) :
    (∑ k, a k * star (a k)) = (∑ i, x i * star (x i)) * (∑ j, y j * star (y j)) := by
  rw [← Equiv.sum_comp e (fun k => a k * star (a k)),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,star_mul']
  ring
lemma trace_inj (A : LiftChart X a) (f : HSpace m → HSpace r)
    (reg : ContDiff ℝ ∞ f) (T : HChartSpace q →L[ℂ] HChartSpace a)
    {g : HChartSpace q → HSpace m} {w} (hw : T w ∈ A.U) (dg : DifferentiableAt ℝ g w)
    (hg : (f ∘ g) =ᶠ[𝓝 w] ((fun t => projPt (A.g t)) ∘ T))
    {v u} (h : fderiv ℝ g w v = fderiv ℝ g w u) : T v = T u := by
  have dT := (T.hasFDerivAt (x := w)).restrictScalars ℝ
  have eq := hg.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp w (reg.differentiable (by simp) _) dg,
      fderiv_comp w ((lift_c1 A.lift hw).differentiableAt (by simp)) dT.differentiableAt,
      dT.fderiv] at eq
  apply A.inj _ hw
  exact (DFunLike.congr_fun eq v).symm.trans
    ((congrArg (fderiv ℝ f (g w)) h).trans (DFunLike.congr_fun eq u))
end SmallHodge.Padding
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def kron : C(HSpace r × HSpace n,HSpace m) where
  toFun t ij := t.1 ((e.symm ij.1).1,(e.symm ij.2).1) * t.2 ((e.symm ij.1).2,(e.symm ij.2).2)
  continuous_toFun := by
    apply continuous_pi
    intro ij
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)

lemma tensor_proj (x : HomVec r) (y : HomVec n) :
    projPt (tensor e x y) = kron e (projPt x,projPt y) := by
  funext ij
  change tensor e x y ij.1 * star (tensor e x y ij.2) /
    (∑ i, tensor e x y i * star (tensor e x y i)) = _
  rw [tensor_norm_sum e x y _ (tensor_apply e x y)]
  simp only [kron,ContinuousMap.coe_mk,projPt,tensor,star_mul',div_mul_div_comm]
  ring
end SmallHodge.Padding
-- ProjectionDimension
namespace SupportDimension
open Set OMA.S_wp_hodge_conjecture SegreTools.Projective
open scoped ENNReal
variable {n m : ℕ} {L : Type} {G : Set (HSpace m)}

abbrev SelectPair (n m : ℕ) := (Fin (n+1) → Fin (m+1)) × Fin (m+1)

def selectVector (p : SelectPair n m) (x : HSpace m) (i : Fin (n+1)) := x (p.1 i,p.2)

def selectSet (p : SelectPair n m) (G : Set (HSpace m)) :=
  {x ∈ G | selectVector p x ≠ 0}

theorem select_bound (p : SelectPair n m) (G : Set (HSpace m)) :
    dimH ((projPt ∘ selectVector p) '' selectSet p G) ≤ dimH G := by
  refine le_trans (diff_dim_le ?_) (dimH_mono (show selectSet p G ⊆ G from fun _ h => h.1))
  intro x hx
  have d : DifferentiableAt ℝ (selectVector p) x := by
    apply differentiableAt_pi.mpr
    intro i
    exact (ContinuousLinearMap.proj (p.1 i,p.2) : HSpace m →L[ℝ] ℂ).differentiableAt
  exact (((proj_smooth hx.2).differentiableAt one_ne_zero).comp x d).differentiableWithinAt

theorem rows_in_select (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    projectRows G e ⊆ ⋃ p : SelectPair n m, (projPt ∘ selectVector p) '' selectSet p G := by
  rintro _ ⟨y,hy,rfl,hf⟩
  obtain ⟨z,hz,x,hx,he⟩ := factor_fibre cover hy hf
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hz.1
  let p : SelectPair n m := (e l,b)
  let c := x l * star (z b) / (∑ j,z j * star (z j))
  have nz : c ≠ 0 := div_ne_zero (mul_ne_zero hl (star_ne_zero.mpr hb)) (normSum_ne_zero' hz.1)
  have eq : selectVector p (projPt z) = c • y := by
    funext i
    change z (e l i) * star (z b) / (∑ j,z j * star (z j)) = c * y i
    rw [he]
    unfold c
    ring
  have sel : projPt z ∈ selectSet p G := ⟨hz.2,eq.symm ▸ smul_ne_zero nz hy⟩
  refine mem_iUnion.mpr ⟨p,projPt z,sel,?_⟩
  rw [Function.comp_apply,eq,projPt_smul _ nz]

theorem rows_dim_le (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    dimH (projectRows G e) ≤ dimH G := by
  refine (dimH_mono (rows_in_select e cover)).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun p => select_bound p G
end SupportDimension

-- ProjectiveImage
namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective
variable {L : Type} {m n k : ℕ}

theorem small_projectRows {G : Set (HSpace m)} (small : SmallSupport m k G)
    (e : L → Fin (n+1) → Fin (m+1))
    (cover : ∀ z ∈ coneOf G, ∃ l i, z (e l i) ≠ 0) :
    SmallSupport n k (projectRows G e) := by
  exact (small_iff_dim (algebraic_projectRows small.1 e)).mpr
    ((rows_dim_le e cover).trans (dim_of_small small))
end SupportDimension

-- PartialTrace
namespace SupportDimension
variable {K I L M : Type} [Field K] [StarRing K] [Fintype L] [Fintype I] [Fintype M]

theorem tensor_norm_sum (e : (L × I) ≃ M)
    (x : L → K) (y : I → K) (z : M → K) (h : ∀ l i, z (e (l,i)) = x l * y i) :
    (∑ j : M, z j * star (z j)) = (∑ l, x l * star (x l)) * (∑ i, y i * star (y i)) := by
  rw [← Equiv.sum_comp e (fun j => z j * star (z j)), Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,star_mul']
  ring

theorem partial_trace (e : (L × I) ≃ M)
    (x : L → K) (y : I → K) (z : M → K) (h : ∀ l i, z (e (l,i)) = x l * y i)
    (hx : (∑ l, x l * star (x l)) ≠ 0) (i j : I) :
    (∑ l, z (e (l,i)) * star (z (e (l,j))) / (∑ t, z t * star (z t))) =
      y i * star (y j) / (∑ t, y t * star (y t)) := by
  have numerator : (∑ l, z (e (l,i)) * star (z (e (l,j)))) =
      (∑ l, x l * star (x l)) * (y i * star (y j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h,h,star_mul']
    ring
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [numerator, tensor_norm_sum e x y z h, ← div_eq_mul_inv, mul_div_mul_left _ _ hx,
    div_eq_mul_inv]
end SupportDimension

namespace SmallHodge
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension SmallHodge.Padding
variable {r n m k : ℕ} {S D : Set (HSpace m)}
lemma trace_point (e : SegreIndex r n m) (x : Fin (r+1) → ℂ)
    (y : Fin (n+1) → ℂ) (z : Fin (m+1) → ℂ) (hx : x ≠ 0)
    (rep : ∀ l i, z (e (l,i)) = x l * y i) :
    traceMatrix e (projPt z) = projPt y := by
  funext ij
  exact partial_trace e x y z rep (normSum_ne_zero' hx) ij.1 ij.2

def SegreRows (e : SegreIndex r n m) (S : Set (HSpace m)) : Prop :=
  ∀ z ∈ coneOf S, ∃ (x : Fin (r+1) → ℂ) (y : Fin (n+1) → ℂ),
    x ≠ 0 ∧ y ≠ 0 ∧ ∀ l i, z (e (l,i)) = x l * y i

lemma covers_all_slots (e : SegreIndex r n m) (D : Set (HSpace m)) :
    ∀ z ∈ coneOf D, ∃ l i, z (e (l,i)) ≠ 0 := by
  intro z hz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz.1
  obtain ⟨⟨l,i⟩,he⟩ := e.surjective a
  exact ⟨l,i,by rw [he]; exact ha⟩

lemma trace_image (e : SegreIndex r n m) (seg : SegreRows e S)
    (ds : D ⊆ S) (alg : ProjAlg m D) :
    traceMatrix e '' D = projectRows D (fun l i => e (l,i)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P,hP,rfl⟩
    obtain ⟨_,_,eq⟩ := alg
    obtain ⟨z,hz,hpt,_⟩ := (eq _).mp hP
    have mem : z ∈ coneOf D := ⟨hz,hpt.symm ▸ hP⟩
    obtain ⟨x,y,hx,hy,rep⟩ := seg z ⟨hz,ds mem.2⟩
    refine ⟨y,hy,?_,fibre_of_product z mem x rep⟩
    rw [← hpt, trace_point e x y z hx rep]
  · rintro P ⟨y,hy,pt,hf⟩
    obtain ⟨z,hz,x,hx,rep⟩ := factor_fibre (covers_all_slots e D) hy hf
    exact ⟨projPt z,hz.2,(trace_point e x y z hx rep).trans pt⟩

theorem trace_support (e : SegreIndex r n m) (seg : SegreRows e S)
    (ds : D ⊆ S) (small : SmallSupport m k D) :
    SmallSupport n k (traceMatrix e '' D) := by
  rw [trace_image e seg ds small.1]
  exact small_projectRows small _ (covers_all_slots e D)
end SmallHodge

-- SegrePoint
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def product (X : Set (HSpace r)) (Y : Set (HSpace n)) := kron e '' (X ×ˢ Y)

lemma pair_traces (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P Q} (p : P ∈ X) (q : Q ∈ Y) :
    traceMatrix (pairIndex e) (kron e (P,Q)) = P ∧ traceMatrix e (kron e (P,Q)) = Q := by
  obtain ⟨x,hx,rfl⟩ := rep_of_mem xalg p
  obtain ⟨y,hy,rfl⟩ := rep_of_mem yalg q
  rw [← tensor_proj]
  refine ⟨trace_point (pairIndex e) y x _ hy ?_,trace_point e x y _ hx (tensor_apply e x y)⟩
  intro i j
  exact (tensor_apply e x y j i).trans (mul_comm _ _)

lemma product_mem (xalg : ProjAlg r X) (yalg : ProjAlg n Y)
    {P} (h : P ∈ product e X Y) :
    traceMatrix (pairIndex e) P ∈ X ∧ traceMatrix e P ∈ Y ∧
    kron e (traceMatrix (pairIndex e) P,traceMatrix e P) = P := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := h
  obtain ⟨a,b⟩ := pair_traces e xalg yalg hu hv
  rw [a,b]
  exact ⟨hu,hv,rfl⟩

lemma product_connected (x : IsConnected X) (y : IsConnected Y) : IsConnected (product e X Y) :=
  (x.prod y).image (kron e) (kron e).continuous.continuousOn
end SmallHodge.Padding

-- SegreEquations
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

abbrev Eqns (m : ℕ) := Set (MvPolynomial (Fin (m+1)) ℂ)

def minorEq (l t : Fin (r+1)) (i j : Fin (n+1)) : MvPolynomial (Fin (m+1)) ℂ :=
  MvPolynomial.X (e (l,i)) * MvPolynomial.X (e (t,j)) -
    MvPolynomial.X (e (l,j)) * MvPolynomial.X (e (t,i))

def conditions (A : Eqns r) (B : Eqns n) : Eqns m :=
  {p | (∃ l t i j, p = minorEq e l t i j) ∨
    (∃ i, ∃ f ∈ A, p = rename (fun l => e (l,i)) f) ∨
    (∃ l, ∃ f ∈ B, p = rename (fun i => e (l,i)) f)}

def pureEqns (A : Eqns m) : Prop := ∀ f ∈ A, ∃ t, f.IsHomogeneous t
variable {A : Eqns r} {B : Eqns n} (ha : pureEqns A) (hb : pureEqns B)
include ha hb in
lemma homogeneous : pureEqns (conditions e A B) := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · exact ⟨1+1,((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
      ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))⟩
  · obtain ⟨d,h⟩ := ha f hf
    exact ⟨d,h.rename_isHomogeneous⟩
  · obtain ⟨d,h⟩ := hb f hf
    exact ⟨d,h.rename_isHomogeneous⟩
include ha hb in
lemma vanish_tensor {x : HomVec r} {y : HomVec n}
    (p : ∀ f ∈ A, eval x f = 0) (q : ∀ f ∈ B, eval y f = 0) :
    ∀ f ∈ conditions e A B, eval (tensor e x y) f = 0 := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · simp only [minorEq,map_sub,map_mul,eval_X,tensor_apply]
    ring
  · have eq : tensor e x y ∘ (fun l => e (l,i)) = y i • x :=
      funext fun l => (tensor_apply e x y l i).trans (mul_comm _ _)
    obtain ⟨d,h⟩ := ha f hf
    rw [eval_rename,eq,Facts.eval_smul h,p f hf,mul_zero]
  · have eq : tensor e x y ∘ (fun i => e (l,i)) = x l • y := funext (tensor_apply e x y l)
    obtain ⟨d,h⟩ := hb f hf
    rw [eval_rename,eq,Facts.eval_smul h,q f hf,mul_zero]
end SmallHodge.Padding

-- SegreProduct
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

lemma recover_tensor {A : Eqns r} {B : Eqns n}
    {z : HomVec m} (hz : z ≠ 0) (h : ∀ f ∈ conditions e A B, eval z f = 0) :
    ∃ (x : HomVec r) (y : HomVec n), x ≠ 0 ∧ y ≠ 0 ∧
      (∀ f ∈ A, eval x f = 0) ∧ (∀ g ∈ B, eval y g = 0) ∧ projPt (tensor e x y) = projPt z := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective a
  have nz : z (e (l,i)) ≠ 0 := ha
  let x := z ∘ (fun t => e (t,i))
  let y := z ∘ (fun j => e (l,j))
  refine ⟨x,y,fun eq => nz (congrFun eq l),fun eq => nz (congrFun eq i),?_,?_,?_⟩
  · intro f hf
    exact (eval_rename (fun t => e (t,i)) z f).symm.trans (h _ (.inr (.inl ⟨i,f,hf,rfl⟩)))
  · intro g hg
    exact (eval_rename (fun j => e (l,j)) z g).symm.trans (h _ (.inr (.inr ⟨l,g,hg,rfl⟩)))
  · have eq : tensor e x y = z (e (l,i)) • z := by
      funext a
      obtain ⟨⟨t,j⟩,rfl⟩ := e.surjective a
      have p := h _ (.inl ⟨l,t,i,j,rfl⟩)
      simp only [minorEq,map_sub,map_mul,eval_X] at p
      rw [tensor_apply,mul_comm]
      exact (sub_eq_zero.mp p).symm
    rw [eq,projPt_smul z nz]

theorem product_alg (ax : ProjAlg r X) (ay : ProjAlg n Y) : ProjAlg m (product e X Y) := by
  obtain ⟨A,hA,vA⟩ := ax
  obtain ⟨B,hB,vB⟩ := ay
  refine ⟨conditions e A B,homogeneous e hA hB,?_⟩
  intro P
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨x,nx,rfl,ex⟩ := (vA _).mp hu
    obtain ⟨y,ny,rfl,ey⟩ := (vB _).mp hv
    exact ⟨tensor e x y,tensor_ne e nx ny,tensor_proj e x y,vanish_tensor e hA hB ex ey⟩
  · rintro ⟨z,hz,rfl,eq⟩
    obtain ⟨x,y,nx,ny,ex,ey,he⟩ := recover_tensor e hz eq
    exact ⟨(projPt x,projPt y),⟨(vA _).mpr ⟨x,nx,rfl,ex⟩,(vB _).mpr ⟨y,ny,rfl,ey⟩⟩,
      (tensor_proj e x y).symm.trans he⟩

theorem rows (ax : ProjAlg r X) (ay : ProjAlg n Y) : SegreRows e (product e X Y) := by
  rintro z ⟨hz,⟨u,v⟩,⟨hu,hv⟩,eq⟩
  obtain ⟨x,nx,rfl⟩ := rep_of_mem ax hu
  obtain ⟨y,ny,rfl⟩ := rep_of_mem ay hv
  obtain ⟨c,nc,he⟩ := Facts.exists_smul_of_projPt_eq hz (tensor_ne e nx ny)
    (eq.symm.trans (tensor_proj e x y).symm)
  refine ⟨c • x,y,smul_ne_zero nc nx,ny,?_⟩
  intro l i
  rw [he,Pi.smul_apply,tensor_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
end SmallHodge.Padding

-- SegreLift
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m) (A : LiftChart X a) (B : LiftChart Y b)
    (L : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b)

def chartSpace (a b : ℕ) : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp only [HChartSpace,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin])

def source := L ⁻¹' (A.U ×ˢ B.U)

def target := (traceMatrix (pairIndex e)) ⁻¹' A.V ∩ (traceMatrix e) ⁻¹' B.V

def lift (w : HChartSpace (a+b)) := tensor e (A.g (L w).1) (B.g (L w).2)

def coord (P : HSpace m) :=
  L.symm (A.h (traceMatrix (pairIndex e) P),B.h (traceMatrix e P))

lemma lift_hol : HolLiftInto (product e X Y) (source A B L) (lift e A B L) := by
  refine ⟨(A.lift.1.prod B.lift.1).preimage L.continuous,?_,?_⟩
  · intro w hw
    apply DifferentiableAt.differentiableWithinAt
    have ha : (L w).1 ∈ A.U := hw.1
    have hb : (L w).2 ∈ B.U := hw.2
    have da := (A.lift.2.1.differentiableAt (A.lift.1.mem_nhds ha)).comp w
      (L.differentiableAt.fst)
    have db := (B.lift.2.1.differentiableAt (B.lift.1.mem_nhds hb)).comp w
      (L.differentiableAt.snd)
    apply differentiableAt_pi.mpr
    intro i
    exact (differentiableAt_pi.mp da (e.symm i).1).mul
      (differentiableAt_pi.mp db (e.symm i).2)
  · intro w hw
    obtain ⟨hx,hX⟩ := A.lift.2.2 (L w).1 hw.1
    obtain ⟨hy,hY⟩ := B.lift.2.2 (L w).2 hw.2
    exact ⟨tensor_ne e hx hy,⟨_,⟨hX,hY⟩,(tensor_proj e _ _).symm⟩⟩

lemma lift_trace (ax : ProjAlg r X) (ay : ProjAlg n Y)
    {w} (hw : w ∈ source A B L) :
    traceMatrix (pairIndex e) (projPt (lift e A B L w)) = projPt (A.g (L w).1) ∧
    traceMatrix e (projPt (lift e A B L w)) = projPt (B.g (L w).2) := by
  rw [lift,tensor_proj]
  exact pair_traces e ax ay (A.lift.2.2 _ hw.1).2 (B.lift.2.2 _ hw.2).2

lemma in_target {w} (hw : w ∈ A.U) : projPt (A.g w) ∈ A.V := by
  have p : projPt (A.g w) ∈ X ∩ A.V := by
    rw [← A.image]
    exact ⟨w,hw,rfl⟩
  exact p.2

lemma lift_image (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    (fun w => projPt (lift e A B L w)) '' source A B L =
      product e X Y ∩ target e A B := by
  ext P
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨px,py⟩ := lift_trace e A B L ax ay hw
    refine ⟨((lift_hol e A B L).2.2 w hw).2,?_,?_⟩
    · exact (show traceMatrix (pairIndex e) (projPt (lift e A B L w)) ∈ A.V by
        rw [px]
        exact in_target A hw.1)
    · exact (show traceMatrix e (projPt (lift e A B L w)) ∈ B.V by
        rw [py]
        exact in_target B hw.2)
  · rintro ⟨hp,hx,hy⟩
    obtain ⟨p,q,eq⟩ := product_mem e ax ay hp
    obtain ⟨ha,ea⟩ := A.coordinate ⟨p,hx⟩
    obtain ⟨hb,eb⟩ := B.coordinate ⟨q,hy⟩
    refine ⟨coord e A B L P,?_,?_⟩
    · simp only [coord,source,Set.mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨ha,hb⟩
    · simp only [lift,coord,ContinuousLinearEquiv.apply_symm_apply,tensor_proj,ea,eb,eq]

lemma coord_cont (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    ContinuousOn (coord e A B L) (product e X Y ∩ target e A B) := by
  have ma : MapsTo (traceMatrix (pairIndex e)) (product e X Y ∩ target e A B) (X ∩ A.V) :=
    fun _ h => ⟨(product_mem e ax ay h.1).1,h.2.1⟩
  have mb : MapsTo (traceMatrix e) (product e X Y ∩ target e A B) (Y ∩ B.V) :=
    fun _ h => ⟨(product_mem e ax ay h.1).2.1,h.2.2⟩
  exact L.symm.continuous.comp_continuousOn
    ((A.cont.comp (traceMatrix _).continuous.continuousOn ma).prodMk
      (B.cont.comp (traceMatrix _).continuous.continuousOn mb))

lemma coord_ret (ax : ProjAlg r X) (ay : ProjAlg n Y)
    (w) (hw : w ∈ source A B L) : coord e A B L (projPt (lift e A B L w)) = w := by
  obtain ⟨px,py⟩ := lift_trace e A B L ax ay hw
  rw [coord,px,py,A.ret _ hw.1,B.ret _ hw.2,Prod.mk.eta,L.symm_apply_apply]
end SmallHodge.Padding

-- SegreSmooth
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m) (A : LiftChart X a) (B : LiftChart Y b)
    (L : HChartSpace (a+b) ≃L[ℂ] HChartSpace a × HChartSpace b)

lemma lift_inj (ax : ProjAlg r X) (ay : ProjAlg n Y)
    (w) (hw : w ∈ source A B L) :
    Function.Injective (fderiv ℝ (fun t => projPt (lift e A B L t)) w) := by
  intro v u h
  have dg := (lift_c1 (lift_hol e A B L) hw).differentiableAt one_ne_zero
  have ev := (lift_hol e A B L).1.eventually_mem hw
  apply L.injective
  apply Prod.ext
  · exact trace_inj A _ (trace_regular (pairIndex e))
      ((ContinuousLinearMap.fst ℂ _ _).comp L.toContinuousLinearMap) hw.1 dg
      (ev.mono fun _ ht => (lift_trace e A B L ax ay ht).1) h
  · exact trace_inj B _ (trace_regular e)
      ((ContinuousLinearMap.snd ℂ _ _).comp L.toContinuousLinearMap) hw.2 dg
      (ev.mono fun _ ht => (lift_trace e A B L ax ay ht).2) h

def productChart (ax : ProjAlg r X) (ay : ProjAlg n Y) :
    LiftChart (product e X Y) (a+b) where
  U := source A B L
  V := target e A B
  g := lift e A B L
  h := coord e A B L
  lift := lift_hol e A B L
  op := (A.op.preimage (traceMatrix _).continuous).inter (B.op.preimage (traceMatrix _).continuous)
  image := lift_image e A B L ax ay
  cont := coord_cont e A B L ax ay
  ret := coord_ret e A B L ax ay
  inj := lift_inj e A B L ax ay

lemma ofCharts (ax : ProjAlg r X) (cx : IsConnected X) (hx : HasCharts X a) :
    SmoothProj r a X := by
  refine ⟨ax,cx,?_⟩
  intro p hp
  obtain ⟨A,h⟩ := hx p hp
  exact ⟨A.U,A.V,A.g,A.h,A.lift,A.op,h,A.image,A.cont,A.ret,A.inj⟩

theorem product_smooth (sx : SmoothProj r a X) (sy : SmoothProj n b Y) :
    SmoothProj m (a+b) (product e X Y) := by
  apply ofCharts (product_alg e sx.1 sy.1) (product_connected e sx.2.1 sy.2.1)
  intro p hp
  obtain ⟨hx,hy,_⟩ := product_mem e sx.1 sy.1 hp
  obtain ⟨A,hA⟩ := smooth_charts sx _ hx
  obtain ⟨B,hB⟩ := smooth_charts sy _ hy
  exact ⟨productChart e A B (chartSpace a b) sx.1 sy.1,hA,hB⟩
end SmallHodge.Padding

-- StandardPoint
namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture SegreTools.Projective SmallHodge
open scoped Topology
variable {n d : ℕ} {C : Set (HSpace n)} {z : Fin (n+1) → ℂ}
    {i j k : Fin (n+1)} {x : HSpace n}

def standardPoint (i : Fin (n+1)) (x : HSpace n) := fun j => x (j,i) / x (i,i)

theorem standard_diag (nz : z ≠ 0) : projPt z (i,i) ≠ 0 ↔ z i ≠ 0 := by
  constructor
  · exact fun h b => h (by simp [projPt,b])
  intro ne
  exact div_ne_zero (mul_ne_zero ne (star_ne_zero.mpr ne)) (normSum_ne_zero' nz)

theorem standard_formula (nz : z ≠ 0) (ne : z i ≠ 0) :
    standardPoint i (projPt z) = affinePart i z := by
  have ns := star_ne_zero.mpr ne
  have B := normSum_ne_zero' nz
  funext j
  simp only [standardPoint,projPt,affinePart,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem standard_own (hi : x (i,i) ≠ 0) : standardPoint i x i = 1 := div_self hi

theorem standard_rep (alg : ProjAlg n C) (hx : x ∈ C) (hi : x (i,i) ≠ 0) :
    standardPoint i x ≠ 0 ∧ projPt (standardPoint i x) = x := by
  obtain ⟨_,_,e⟩ := alg
  obtain ⟨z,nz,rfl,_⟩ := (e x).mp hx
  have ne := (standard_diag nz).mp hi
  rw [standard_formula nz ne]
  exact ⟨smul_ne_zero (inv_ne_zero ne) nz,projPt_smul _ (inv_ne_zero ne)⟩
end SupportDimension

-- PaddingLine
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

def line := {P : HSpace 1 | ∃ z : HomVec 1, z ≠ 0 ∧ projPt z = P}

lemma line_alg : ProjAlg 1 line := by
  refine ⟨∅,fun f hf => by simp at hf,?_⟩
  intro P
  simp [line]

abbrev Idx := Fin (1+1)

def affine (i : Idx) (u : HChartSpace 1) : HomVec 1 := fun l => if l=i then 1 else u 0

lemma affine_ne (i : Idx) (u) : affine i u ≠ 0 := by
  intro h
  simpa [affine] using congrFun h i

lemma affine_hol (i : Idx) : HolLiftInto line univ (affine i) := by
  refine ⟨isOpen_univ,?_,fun u _ => ⟨affine_ne i u,_,affine_ne i u,rfl⟩⟩
  apply differentiableOn_pi.mpr
  intro l
  by_cases h : l = i
  · simp only [affine,if_pos h]
    exact differentiableOn_const _
  · simp only [affine,if_neg h]
    exact (ContinuousLinearMap.proj 0 : HChartSpace 1 →L[ℂ] ℂ).differentiable.differentiableOn

def patch (i : Idx) := {P : HSpace 1 | P (i,i) ≠ 0}

def inverse (i j : Idx) (P : HSpace 1) : HChartSpace 1 :=
  fun _ => standardPoint i P j

lemma affine_patch (i : Idx) (u) : projPt (affine i u) ∈ patch i :=
  (standard_diag (affine_ne i u)).mpr (by simp [affine])
variable {i j : Idx}

lemma inverse_ret (hij : i ≠ j) (u) : inverse i j (projPt (affine i u)) = u := by
  funext l
  have hl : l = 0 := Subsingleton.elim _ _
  rw [hl,inverse,standard_formula (affine_ne i u) (show affine i u i ≠ 0 by simp [affine])]
  simp [affinePart,affine,hij.symm]

lemma affine_image (hij : i ≠ j) :
    (fun u => projPt (affine i u)) '' univ = line ∩ patch i := by
  ext P
  constructor
  · rintro ⟨u,_,rfl⟩
    exact ⟨((affine_hol i).2.2 u trivial).2,affine_patch i u⟩
  rintro ⟨hp,hv⟩
  have hi : P (i,i) ≠ 0 := hv
  have eq : affine i (inverse i j P) = standardPoint i P := by
    funext l
    rcases (show l=i ∨ l=j from by unfold Idx at *; omega) with h|h
    · rw [h,affine,if_pos rfl,standard_own hi]
    · rw [h,affine,if_neg hij.symm]
      rfl
  exact ⟨inverse i j P,trivial,(congrArg projPt eq).trans (standard_rep line_alg hp hi).2⟩

lemma inverse_deriv {P : HSpace 1} (hP : P ∈ patch i) :
    DifferentiableAt ℝ (inverse i j) P := by
  apply differentiableAt_pi.mpr
  intro l
  change DifferentiableAt ℝ (fun x : HSpace 1 => x (j,i) / x (i,i)) P
  simp only [div_eq_mul_inv]
  exact (ContinuousLinearMap.proj (j,i) : HSpace 1 →L[ℝ] ℂ).differentiableAt.mul
    ((ContinuousLinearMap.proj (i,i) : HSpace 1 →L[ℝ] ℂ).differentiableAt.inv hP)

lemma affine_inj (hij : i ≠ j) (u) :
    Function.Injective (fderiv ℝ (fun t => projPt (affine i t)) u) := by
  have eq : inverse i j ∘ (fun t => projPt (affine i t)) = id := funext (inverse_ret hij)
  have dg := (lift_c1 (affine_hol i) (mem_univ u)).differentiableAt one_ne_zero
  have e := fderiv_comp u (inverse_deriv (j := j) (affine_patch i u)) dg
  rw [eq,fderiv_id] at e
  intro v w h
  exact (DFunLike.congr_fun e v).trans
    ((congrArg (fderiv ℝ (inverse i j) (projPt (affine i u))) h).trans
      (DFunLike.congr_fun e w).symm)

def affineChart (hij : i ≠ j) : LiftChart line 1 where
  U := univ
  V := patch i
  g := affine i
  h := inverse i j
  lift := affine_hol i
  op := isOpen_ne_fun (continuous_apply (i,i)) continuous_const
  image := affine_image hij
  cont := fun _ h => (inverse_deriv h.2).continuousAt.continuousWithinAt
  ret := fun _ _ => inverse_ret hij _
  inj := fun _ _ => affine_inj hij _
end SmallHodge.Padding

-- PaddingFactor
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

lemma line_cover (P) (hP : P ∈ line) : P ∈ patch 0 ∨ P ∈ patch 1 := by
  obtain ⟨z,hz,rfl⟩ := hP
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have mem : projPt z ∈ patch i := (standard_diag hz).mpr hi
  fin_cases i
  · exact .inl mem
  · exact .inr mem

lemma patch_connected {i j : Idx} (hij : i ≠ j) : IsConnected (line ∩ patch i) := by
  rw [← affine_image hij]
  apply isConnected_univ.image
  intro u hu
  exact (lift_c1 (affine_hol i) hu).continuousAt.continuousWithinAt

lemma line_connected : IsConnected line := by
  have eq : line ∩ patch 0 ∪ line ∩ patch 1 = line := by
    rw [← inter_union_distrib_left]
    exact inter_eq_self_of_subset_left fun _ hp => line_cover _ hp
  have both : ((line ∩ patch 0) ∩ (line ∩ patch 1)).Nonempty := by
    let z : HomVec 1 := fun _ => 1
    have nz : z ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have h : projPt z ∈ line := ⟨z,nz,rfl⟩
    exact ⟨_,⟨h,(standard_diag nz).mpr one_ne_zero⟩,h,(standard_diag nz).mpr one_ne_zero⟩
  exact eq ▸ (patch_connected (show (0 : Idx) ≠ 1 by decide)).union both
    (patch_connected (show (1 : Idx) ≠ 0 by decide))

theorem line_smooth : SmoothProj 1 1 line := by
  apply ofCharts line_alg line_connected
  intro P hP
  rcases line_cover _ hP with h|h
  · exact ⟨affineChart (show (0 : Idx) ≠ 1 by decide),h⟩
  · exact ⟨affineChart (show (1 : Idx) ≠ 0 by decide),h⟩

end SmallHodge.Padding
end

open OMA.S_wp_hodge_conjecture SmallHodge SmallHodge.Padding

private lemma kron_read {r n m : ℕ} (e : SegreIndex r n m) (P : HSpace r) (x : HSpace n) (i j a b) :
    kron e (P,x) (e (j,i),e (b,a)) = x (i,a)*P (j,b) := by
  simp only [kron, ContinuousMap.coe_mk, Equiv.symm_apply_apply]
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3.H2 := by
  intro n d X sx
  let m := n+n+1
  obtain ⟨e⟩ : Nonempty (SegreIndex 1 n m) := ⟨Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod,Fintype.card_fin]; dsimp [m]; omega)⟩
  refine ⟨m,pairIndex e,product e line X,?_,?_,?_⟩
  · rw [Nat.add_comm d]
    exact product_smooth e line_smooth sx
  · intro y
    constructor
    · rintro ⟨⟨P,x⟩,⟨⟨v,hv,eq⟩,hx⟩,rfl⟩
      change projPt v = P at eq
      subst P
      refine ⟨x,hx,v,hv,?_⟩
      intro i j a b
      change (kron e (projPt v,x)) (e (j,i),e (b,a)) = _
      exact kron_read e (projPt v) x i j a b
    · rintro ⟨x,hx,v,hv,h⟩
      refine ⟨(projPt v,x),⟨⟨v,hv,rfl⟩,hx⟩,?_⟩
      funext ij
      rcases ij with ⟨u,w⟩
      obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective u
      obtain ⟨⟨b,a⟩,rfl⟩ := e.surjective w
      exact (kron_read e (projPt v) x i j a b).trans (h i j a b).symm
  · intro k Z sub small
    exact trace_support e (rows e line_alg sx.1) sub small
