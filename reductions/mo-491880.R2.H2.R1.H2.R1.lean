import OMAReductions.R_mo_491880_R2_H2_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Decomposition of convex-section relations passing Markov kernel tests into three proved
structural steps (H1, H2, H3) and a single simplified open step (H4):

1. H1 (proved): For any convex-section relation with Borel rational horizontal slices, the
   fiberwise interior relation {(x, y) | y ∈ interior A_x} is jointly Borel, and the base set
   {x | (interior A_x).Nonempty} of positive-length fibers is Borel.
2. H2 (proved): For any convex-section relation passing all Borel function graph tests, the
   endpoint boundary points on positive-length fibers {(x, y) ∈ A | (interior A_x).Nonempty ∧
   y ∉ interior A_x} form a jointly Borel set, recovered via measurable fiberwise rational
   infimum and supremum curves. Together, H1 and H2 completely close all open, half-open,
   closed, and unbounded ray intervals of positive length.
3. H3 (proved): Any remaining empty-interior convex relation has subsingleton vertical fibers
   and embeds injectively via a Polish Borel isomorphism into a partial one-to-one matching
   inside (0, 1) × (0, 1) (at most one point in every vertical and every horizontal section)
   whose joint Borel measurability reduces to 1D Borel measurability of its rational strip
   projections.
4. H4 (open): 1D Borel measurability of the first projection {x | ∃ y, (x, y) ∈ A} for a
   bounded partial one-to-one matching A ⊆ (0, 1) × (0, 1) whose coincidence set
   {x | (x, g x) ∈ A} with every Borel function g : ℝ → ℝ is Borel. This is strictly simpler
   than the parent target: positive-length intervals and endpoints are eliminated, Markov
   kernels and probability measures are eliminated, unboundedness and 0 ∉ A are eliminated,
   horizontal fibers are also reduced to subsingletons, and 2D planar measurability is reduced
   to 1D measurability on ℝ.
-/

namespace OMA.R_mo_491880_R2_H2_R1_H2_R1

open Set MeasureTheory ProbabilityTheory

/-- Fiberwise interiors of convex vertical sections with Borel rational slices are jointly Borel,
and the base locus of nonempty fiber interiors is Borel. -/
def H1 : Prop :=
  ∀ A : Set (ℝ × ℝ),
    (∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ A}) →
    (∀ q : ℚ, MeasurableSet {x : ℝ | (x, (q : ℝ)) ∈ A}) →
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ interior {y : ℝ | (p.1, y) ∈ A}} ∧
    MeasurableSet {x : ℝ | (interior {y : ℝ | (x, y) ∈ A}).Nonempty}

/-- Endpoint boundary points on positive-length convex vertical sections passing Borel graph
tests form a jointly Borel subset of ℝ × ℝ. -/
def H2 : Prop :=
  ∀ A : Set (ℝ × ℝ),
    (∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ A}) →
    (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A}) →
    MeasurableSet {p : ℝ × ℝ | p ∈ A ∧
      (interior {y : ℝ | (p.1, y) ∈ A}).Nonempty ∧
      p.2 ∉ interior {y : ℝ | (p.1, y) ∈ A}}

/-- Any vertical-subsingleton relation passing Borel graph tests reduces via a Borel injection to
1D rational strip hit measurability of a partial one-to-one matching in (0, 1) × (0, 1). -/
def H3 : Prop :=
  ∀ A : Set (ℝ × ℝ),
    (∀ x : ℝ, {y : ℝ | (x, y) ∈ A}.Subsingleton) →
    (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A}) →
    ∃ B : Set (ℝ × ℝ),
      B ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      (∀ x : ℝ, {y : ℝ | (x, y) ∈ B}.Subsingleton) ∧
      (∀ y : ℝ, {x : ℝ | (x, y) ∈ B}.Subsingleton) ∧
      (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ B}) ∧
      ((∀ a b : ℚ, MeasurableSet {x : ℝ | ∃ y : ℝ, (x, y) ∈ B ∧ y ∈ Ioo (a : ℝ) (b : ℝ)}) →
        MeasurableSet A)

/-- First projection measurability for bounded partial one-to-one matchings in (0, 1) × (0, 1)
tested against Borel functions ℝ → ℝ. -/
def H4 : Prop :=
  ∀ A : Set (ℝ × ℝ),
    A ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 →
    (∀ x : ℝ, {y : ℝ | (x, y) ∈ A}.Subsingleton) →
    (∀ y : ℝ, {x : ℝ | (x, y) ∈ A}.Subsingleton) →
    (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A}) →
    MeasurableSet {x : ℝ | ∃ y : ℝ, (x, y) ∈ A}

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_491880_R2_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 A _h0 hSec hKern hConv _hNotOpen
  have hGraph : ∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A} := by
    intro g hg
    let κ := Kernel.deterministic g hg
    have heq : {x : ℝ | (x, g x) ∈ A} =
        (fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) ⁻¹' {1} := by
      ext x
      change (x, g x) ∈ A ↔ κ x {y : ℝ | (x, y) ∈ A} = 1
      rw [Kernel.deterministic_apply' hg x (hSec x)]
      by_cases hmem : (x, g x) ∈ A <;> simp [Set.indicator, hmem]
    rw [heq]
    exact (hKern κ inferInstance) (measurableSet_singleton _)
  have hRat : ∀ q : ℚ, MeasurableSet {x : ℝ | (x, (q : ℝ)) ∈ A} :=
    fun q => hGraph (fun _ => (q : ℝ)) measurable_const
  let AintOpen : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ interior {y : ℝ | (p.1, y) ∈ A}}
  let AintBdry : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ A ∧
    (interior {y : ℝ | (p.1, y) ∈ A}).Nonempty ∧
    p.2 ∉ interior {y : ℝ | (p.1, y) ∈ A}}
  let Aint : Set (ℝ × ℝ) := AintOpen ∪ AintBdry
  have hAint_meas : MeasurableSet Aint := (h1 A hConv hRat).1.union (h2 A hConv hGraph)
  have hAint_eq : Aint = {p : ℝ × ℝ | p ∈ A ∧ (interior {y : ℝ | (p.1, y) ∈ A}).Nonempty} := by
    ext ⟨x, y⟩
    change (y ∈ interior {z : ℝ | (x, z) ∈ A} ∨
      ((x, y) ∈ A ∧ (interior {z : ℝ | (x, z) ∈ A}).Nonempty ∧ y ∉ interior {z : ℝ | (x, z) ∈ A})) ↔
      ((x, y) ∈ A ∧ (interior {z : ℝ | (x, z) ∈ A}).Nonempty)
    constructor
    · rintro (hy | ⟨hyA, hxS, _⟩)
      · exact ⟨(interior_subset hy : y ∈ {z : ℝ | (x, z) ∈ A}), ⟨y, hy⟩⟩
      · exact ⟨hyA, hxS⟩
    · rintro ⟨hyA, hxS⟩
      by_cases hy : y ∈ interior {z : ℝ | (x, z) ∈ A}
      · exact Or.inl hy
      · exact Or.inr ⟨hyA, hxS, hy⟩
  let Asing : Set (ℝ × ℝ) := A \ Aint
  have hAsing_sub (x : ℝ) : {y : ℝ | (x, y) ∈ Asing}.Subsingleton := by
    intro y₁ hy₁ y₂ hy₂
    have h₁ : (x, y₁) ∈ A ∧ (x, y₁) ∉ Aint := hy₁
    have h₂ : (x, y₂) ∈ A ∧ (x, y₂) ∉ Aint := hy₂
    rw [hAint_eq] at h₁ h₂
    have hno : ¬ (interior {z : ℝ | (x, z) ∈ A}).Nonempty := fun h => h₁.2 ⟨h₁.1, h⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hno
      refine ⟨(y₁ + y₂) / 2, ?_⟩
      have hsub : Ioo y₁ y₂ ⊆ {z : ℝ | (x, z) ∈ A} := fun z hz =>
        (hConv x).ordConnected.out h₁.1 h₂.1 ⟨hz.1.le, hz.2.le⟩
      exact interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
    · apply hno
      refine ⟨(y₁ + y₂) / 2, ?_⟩
      have hsub : Ioo y₂ y₁ ⊆ {z : ℝ | (x, z) ∈ A} := fun z hz =>
        (hConv x).ordConnected.out h₂.1 h₁.1 ⟨hz.1.le, hz.2.le⟩
      exact interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
  have hAsing_graph (g : ℝ → ℝ) (hg : Measurable g) :
      MeasurableSet {x : ℝ | (x, g x) ∈ Asing} := by
    have heq : {x : ℝ | (x, g x) ∈ Asing} =
        {x : ℝ | (x, g x) ∈ A} \ ((fun x : ℝ => (x, g x)) ⁻¹' Aint) := by
      ext x; rfl
    rw [heq]
    exact (hGraph g hg).diff (hAint_meas.preimage (measurable_id.prodMk hg))
  obtain ⟨B, hB_box, hB_v, hB_h, hB_graph, hB_back⟩ := h3 Asing hAsing_sub hAsing_graph
  have hAsing_meas : MeasurableSet Asing := by
    apply hB_back
    intro a b
    let Bab : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ B ∧ p.2 ∈ Ioo (a : ℝ) (b : ℝ)}
    have hBab_box : Bab ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun p hp => hB_box hp.1
    have hBab_v (x : ℝ) : {y : ℝ | (x, y) ∈ Bab}.Subsingleton :=
      fun y₁ h₁ y₂ h₂ => hB_v x h₁.1 h₂.1
    have hBab_h (y : ℝ) : {x : ℝ | (x, y) ∈ Bab}.Subsingleton :=
      fun x₁ h₁ x₂ h₂ => hB_h y h₁.1 h₂.1
    have hBab_graph (g : ℝ → ℝ) (hg : Measurable g) :
        MeasurableSet {x : ℝ | (x, g x) ∈ Bab} :=
      (hB_graph g hg).inter (measurableSet_Ioo.preimage hg)
    exact h4 Bab hBab_box hBab_v hBab_h hBab_graph
  have hAint_sub : Aint ⊆ A := by
    intro p hp
    rw [hAint_eq] at hp
    exact hp.1
  have hA_union : A = Aint ∪ Asing := (Set.union_sdiff_cancel hAint_sub).symm
  rw [hA_union]
  exact hAint_meas.union hAsing_meas

end OMA.R_mo_491880_R2_H2_R1_H2_R1
