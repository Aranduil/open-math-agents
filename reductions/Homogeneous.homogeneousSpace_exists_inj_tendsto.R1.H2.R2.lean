import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1

/-!
Reduction of the open branch of Arhangel'skii's Problem 13 (homogeneous compacta with no point of
countable character).

The branch where `X` is ω-monolithic is proved here outright: pick a countably infinite subset;
its closure is compact (closed in a compactum) and metrizable (ω-monolithicity), hence sequentially
compact, so the chosen injective sequence has a convergent subsequence, which is still injective.
(Contrast with the sibling split R1.H2.R1, whose first hypothesis asks for first countability of
ω-monolithic homogeneous compacta, i.e. Arhangel'skii's Problem 15.)

What remains is therefore the non-ω-monolithic case, split by separability:
* H1: `X` separable (then `X` is the closure of a countable set and is not metrizable);
* H2: `X` not separable, and some countable subset has a non-metrizable closure.
-/

namespace OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R2

open Filter Topology TopologicalSpace

/-- Separable homogeneous compacta with no point of countable character. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Finite X → T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → (∀ x : X, ¬ (nhds x).IsCountablyGenerated) →
      SeparableSpace X →
      ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

/-- Non-separable, non-ω-monolithic homogeneous compacta with no point of countable character. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Finite X → T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → (∀ x : X, ¬ (nhds x).IsCountablyGenerated) →
      ¬ SeparableSpace X → ¬ Homogeneous.CountablyMonolithicSpace X →
      ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

/-- An infinite ω-monolithic compact Hausdorff space has a nontrivial convergent sequence. -/
theorem exists_inj_tendsto_of_countablyMonolithic (X : Type) [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [Homogeneous.CountablyMonolithicSpace X] (hX : ¬ Finite X) :
    ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a) := by
  have : Infinite X := not_finite_iff_infinite.1 hX
  let e : ℕ ↪ X := Infinite.natEmbedding X
  let K : Set X := closure (Set.range e)
  have : MetrizableSpace K :=
    Homogeneous.CountablyMonolithicSpace.metrizable_of_closure_of_countable (Set.countable_range e)
  let _ : MetricSpace K := metrizableSpaceMetric K
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let t : ℕ → K := fun n => ⟨e n, subset_closure (Set.mem_range_self n)⟩
  obtain ⟨b, φ, hφ, hb⟩ := SeqCompactSpace.tendsto_subseq t
  refine ⟨e ∘ φ, e.injective.comp hφ.injective, b.1, ?_⟩
  exact (continuous_subtype_val.tendsto b).comp hb

theorem main : H1 → H2 → OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1.H2 := by
  intro h1 h2 X tX hfin hT2 hcpt hhom hchar
  by_cases hsep : SeparableSpace X
  · exact h1 X tX hfin hT2 hcpt hhom hchar hsep
  · by_cases hmono : Homogeneous.CountablyMonolithicSpace X
    · exact exists_inj_tendsto_of_countablyMonolithic X hfin
    · exact h2 X tX hfin hT2 hcpt hhom hchar hsep hmono

end OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R2
