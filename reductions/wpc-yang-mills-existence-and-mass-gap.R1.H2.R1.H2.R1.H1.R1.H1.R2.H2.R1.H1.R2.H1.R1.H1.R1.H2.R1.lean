import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H2
-- Credit: @vince-gonzalez

/-!
# A decaying stress tensor from the translation identity and the gap

The step asks for a tensor which satisfies the Euclidean translation identity in the correlations
that belong to the Wightman functions, and whose correlations decay.

H1 (open): some tensor satisfies the identity along the first axis in these correlations, and its
first column has vacuum mean zero. The hierarchy supplies a stress tensor for its stored
correlations, and a multiple of the unit field removes the mean. The stored correlations are tied
to the Wightman functions only through smeared boundary values, so the transfer is a real step.

H2, H3 and H4 use no gauge theory and no stress tensor. They concern one field in a Wightman theory
with tempered continuations.

H2: a gap above the vacuum in the states made by a field gives one for the adjoint field.

H3: with both gaps and mean zero, Euclidean correlations fall like the fifth inverse power of the
distance of the field from fixed separated points.

H4: under the same conditions the continued correlations fall like the fifth inverse power of the
spatial position of the field, with tempered constants.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff Metric
open scoped Topology InnerProductSpace

noncomputable section

/-- A stress tensor for the correlations of the Wightman functions. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (o : ℕ → ℕ) (T : Hierarchy C),
   1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono o →
   T.Properties o → HasCurvatureFieldContent T → HasTranslationStressTensor T →
   (∃ k : ℕ, ∀ (v : T.Field 4) f,
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
     (T.theory.fields.field (T.toLabel 4 v) f T.theory.fields.vacuum).1 = 0) →
   ∀ (S : ∀ n, (Fin n → T.Tag) → Points n → ℂ)
   (G : ∀ n, (Fin n → T.Tag) → (Fin n → ℂ) → (Fin n → Space) → ℂ),
   let U : Hierarchy C := { T with correlation := fun {n} _ => S n, continuation := fun {n} => G n }
   U.Reconstructed →
   (∀ n (v : Fin n → U.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
    (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
     ‖U.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
   ∃ s : Axis → Axis → U.Field 4, (∀ a, ∀ f, inner ℂ U.theory.fields.vacuum.1 (U.theory.fields.field (U.toLabel 4 (s a 0)) f U.theory.fields.vacuum).1 = 0) ∧
   ∀ n (f : Fin (n + 1) → U.Tag), ∀ x ∈ WilsonFamily.separated _, ∀ χ, TranslationWindow x χ →
     -∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
      stressCorrelation U (some U.selected) s f x a 0 y =
     fderiv ℝ (U.correlation (some U.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single 0 1))

/-- The gap passes to the adjoint field. -/
def H2 : Prop :=
  ∀ (H : HilbertSpace) (L : FieldLabels) (T : WightmanTheory H L), T.Axioms → T.fields.Faithful →
    (∃ V : ℕ → Submodule ℂ L.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d) →
    ∀ l, (∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field (l) f T.fields.vacuum).1 = 0) →
    ∃ k : ℕ, ∀ f, T.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.fields.field (T.adjointLabel l) f T.fields.vacuum).1 = 0

/-- Decay of the Euclidean correlations. -/
def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ a : T.Tag, (∀ f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (T.toLabel a.1 a.2) f T.theory.fields.vacuum).1 = 0) → (∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel a.1 a.2) f T.theory.fields.vacuum).1 = 0) →
    (∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.theory.adjointLabel (T.toLabel a.1 a.2)) f T.theory.fields.vacuum).1 = 0) →
    ∀ n (f : Fin n → T.Tag), ∀ x ∈ WilsonFamily.separated n, ∃ M ρ : ℝ, ∀ y : Spacetime, ρ ≤ ‖y‖ →
      ‖T.correlation (some T.selected) (Fin.cons a f) (WithLp.toLp 2 (Fin.cons y x.ofLp))‖ ≤
        M * (1 + ‖y‖) ^ (-5 : ℝ)

/-- Decay of the continued correlations in the spatial position of one field. -/
def H4 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ a : T.Tag, (∀ f, inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field (T.toLabel a.1 a.2) f T.theory.fields.vacuum).1 = 0) → (∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.toLabel a.1 a.2) f T.theory.fields.vacuum).1 = 0) →
    (∃ k : ℕ, ∀ f, T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (T.theory.fields.field (T.theory.adjointLabel (T.toLabel a.1 a.2)) f T.theory.fields.vacuum).1 = 0) →
    ∀ n (v : Fin n → T.Tag) (p : Fin (n + 1)), ∃ (A : ℝ) (K : ℕ),
      ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation (p.insertNth (α := fun _ => T.Tag) a v) z X‖ ≤
          A * ((1 + ‖z‖ + ‖X ∘ p.succAbove‖) / δ) ^ K * (1 + ‖X p‖) ^ (-5 : ℝ)

/-- The labels of the fields of a hierarchy have a countable finite-dimensional cover. -/
lemma cover {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (h : T.Reconstructed) :
    ∃ V : ℕ → Submodule ℂ T.labels.carrier, (∀ d, FiniteDimensional ℂ (V d)) ∧ ∀ l, ∃ d, l ∈ V d := by
  refine ⟨fun d => LinearMap.range (T.toLabel d), fun d => inferInstance, fun l => ?_⟩
  obtain ⟨a, ha⟩ := h.covers l
  exact ⟨a.1, a.2, ha⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 g C o T hn hs hr ho hp hc hw hgap S G U hU hG
  obtain ⟨s, hm, hward⟩ := h1 g C o T hn hs hr ho hp hc hw hgap S G hU hG
  have gap : ∀ v : U.Field 4, (∃ k : ℕ, ∀ f, U.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (U.theory.fields.field (U.toLabel 4 v) f U.theory.fields.vacuum).1 = 0) := fun v => by
    obtain ⟨k, hk⟩ := hgap
    exact ⟨k, hk v⟩
  have adj : ∀ v : U.Field 4, (∃ k : ℕ, ∀ f, U.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
      (U.theory.fields.field (U.theory.adjointLabel (U.toLabel 4 v)) f U.theory.fields.vacuum).1 = 0) := fun v =>
    h2 _ _ U.theory hU.wightman hU.faithful (cover U hU) _ (gap v)
  refine ⟨s, hward, fun n f x hx => ?_, fun n v p => ?_, adj (-s 3 0)⟩
  · choose M ρ hM using fun a => h3 g C U hU hG ⟨4, s a 0⟩ (hm a) (gap _) (adj _) (n + 1) f x hx
    refine ⟨∑ a, |M a|, ∑ a, |ρ a|, fun a y hy => ?_⟩
    have h5 : ρ a ≤ ‖y‖ := (le_abs_self _).trans
      ((Finset.single_le_sum (f := fun a => |ρ a|) (fun b _ => abs_nonneg _) (Finset.mem_univ a)).trans hy)
    refine (hM a y h5).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |M a|) (fun b _ => abs_nonneg _) (Finset.mem_univ a))
  · exact h4 g C U hU hG ⟨4, s 3 0⟩ (hm 3) (gap _) (adj _) n v p

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1
