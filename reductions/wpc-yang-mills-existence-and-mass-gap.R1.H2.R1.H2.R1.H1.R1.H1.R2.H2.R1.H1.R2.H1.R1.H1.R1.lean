import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1
-- Credit: @vince-gonzalez

/-!
# The conserved current from the continuation of the Wightman functions

The step asks for a conserved current of dimension 4 which satisfies the Ward identity in a
limit of windows. Only vacuum expectation values occur in it, so the argument uses the
continuation that the Wightman theory itself has, with its own Euclidean correlations `S`.
The correlations stored in the hierarchy are replaced by these: `U` is `T` with `S` and `G`.

H1 (open, a classical theorem on Wightman theories): the vacuum expectation values are boundary
values of functions `G` in the ordered tube which are tempered there: at most a power of
`(1 + ‖z‖ + ‖X‖) / δ` when all gaps of the imaginary times are at least `δ ≤ 1`. At imaginary
times they are symmetric functions `S`, smooth at separated points.

H2 (open): for these functions some tensor satisfies the Euclidean translation identity along the
first axis. Its Euclidean correlations fall like the fifth inverse power of the distance from
fixed separated points, its continued correlations fall like the fifth inverse power of the
spatial position of the insertion, and the adjoint of the time component has a gap. The growth
bound is a hypothesis here, since it determines `G` and `S`. Subtracting a multiple of the unit
field removes the vacuum mean and keeps the identity, so the decay is what a mass gap gives.

H3: growth and the Euclidean identity give conservation of the current with components `i s i 0`
and `-s 3 0` inside all vacuum expectation values.

H4: growth, decay and the Euclidean identity give the Ward identity in a limit of windows.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter SchwartzMap ContDiff Metric
open scoped Topology InnerProductSpace

noncomputable section

/-- A Wightman theory has tempered continuations with symmetric smooth Euclidean values. -/
def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
    ∃ (S : ∀ n, (Fin n → T.Tag) → Points n → ℂ)
      (G : ∀ n, (Fin n → T.Tag) → (Fin n → ℂ) → (Fin n → Space) → ℂ),
    let U : Hierarchy C := { T with correlation := fun {n} _ => S n, continuation := fun {n} => G n }
    U.Reconstructed ∧
    (∀ n (v : Fin n → U.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖U.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K)

/-- A Euclidean stress tensor with decaying correlations. -/
def H2 : Prop :=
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
   ∃ s : Axis → Axis → U.Field 4,
   (∀ n (f : Fin (n + 1) → U.Tag), ∀ x ∈ WilsonFamily.separated _, ∀ χ, TranslationWindow x χ →
     -∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
      stressCorrelation U (some U.selected) s f x a 0 y =
     fderiv ℝ (U.correlation (some U.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single 0 1))) ∧
   (∀ n (f : Fin (n + 1) → U.Tag), ∀ x ∈ WilsonFamily.separated _,
    ∃ M ρ : ℝ, ∀ a y, ρ ≤ ‖y‖ →
     ‖stressCorrelation U (some U.selected) s f x a 0 y‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ)) ∧
   (∀ n (v : Fin n → U.Tag) (p : Fin (n + 1)), ∃ (A : ℝ) (K : ℕ),
    ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ (z j).im - (z i).im) →
     ∀ X,
      ‖U.continuation (p.insertNth (α := fun _ => U.Tag) ⟨4, s 3 0⟩ v) z X‖ ≤
       A * ((1 + ‖z‖ + ‖X ∘ p.succAbove‖) / δ) ^ K * (1 + ‖X p‖) ^ (-5 : ℝ)) ∧
   ∃ k : ℕ, ∀ f, U.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / (k + 1 : ℝ)}
    (U.theory.fields.field (U.theory.adjointLabel (U.toLabel 4 (-s 3 0))) f
     U.theory.fields.vacuum).1 = 0

/-- Growth and the Euclidean translation identity imply conservation at real times. -/
def H3 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C),
    T.Reconstructed →
    (∃ e : T.Field 4, ∀ f, T.theory.fields.field (T.toLabel 4 e) f = (∫ x, f x) • LinearMap.id) →
    (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z, ∀ δ ∈ Ioc (0 : ℝ) 1,
      (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
        ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
    ∀ s : Axis → Axis → T.Field 4,
    (∀ (n : ℕ) (f : Fin (n + 1) → T.Tag) (x : Points (n + 1)),
        x ∈ WilsonFamily.separated (n + 1) → ∀ χ : Spacetime → ℝ, TranslationWindow x χ →
          -∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
            stressCorrelation T (some T.selected) s f x a 0 y =
          fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single 0 1))) →
    let F := T.theory.fields
    let W := fun (v : List (T.labels.carrier × YangMills.TestFunction))
      (ψ : F.domain) => v.foldr (fun a φ => F.field a.1 a.2 φ) ψ
    let I := fun ψ : F.domain => inner ℂ F.vacuum.1 ψ.1
    let K := fun v : List (T.labels.carrier × YangMills.TestFunction) =>
      ∀ a ∈ v, HasCompactSupport (a.2 : Spacetime → ℂ)
    let l := fun a : Axis => T.toLabel 4 (if a = 3 then -s 3 0 else Complex.I • s a 0)
    (∀ u w, K (u ++ w) → ∀ p : YangMills.TestFunction, HasCompactSupport (p : Spacetime → ℂ) →
      ∑ a : Axis, I (W u (F.field (l a) (LineDeriv.lineDerivOp
        (EuclideanSpace.single a 1 : Spacetime) p) (W w F.vacuum))) = 0)

/-- Growth, decay and the Euclidean identity imply the Ward identity in a limit of windows. -/
def H4 : Prop :=
  ∀ g (C : WilsonFamily g) (T : Hierarchy C), T.Reconstructed →
   (∀ n (v : Fin n → T.Tag), ∃ (A : ℝ) (K : ℕ), ∀ z : _ → ℂ, ∀ δ ∈ Ioc (0 : ℝ) 1,
    (∀ i j, i < j → δ ≤ (z j).im - (z i).im) → ∀ X,
     ‖T.continuation v z X‖ ≤ A * ((1 + ‖z‖ + ‖X‖) / δ) ^ K) →
   ∀ s : Axis → Axis → T.Field 4,
   (∀ n (f : Fin (n + 1) → T.Tag), ∀ x ∈ WilsonFamily.separated _,
    (∀ χ, TranslationWindow x χ →
     -∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) *
      stressCorrelation T (some T.selected) s f x a 0 y =
     fderiv ℝ (T.correlation (some T.selected) f) x (PiLp.single 2 0 (EuclideanSpace.single 0 1))) ∧
    ∃ M ρ : ℝ, ∀ a y, ρ ≤ ‖y‖ →
     ‖stressCorrelation T (some T.selected) s f x a 0 y‖ ≤ M * (1 + ‖y‖) ^ (-5 : ℝ)) →
   (∀ n (v : Fin n → T.Tag) (p : Fin (n + 1)), ∃ (A : ℝ) (K : ℕ),
    ∀ z : _ → ℂ, ∀ δ ∈ Ioc (0 : ℝ) 1, (∀ i j, i < j → δ ≤ (z j).im - (z i).im) →
     ∀ X,
      ‖T.continuation (p.insertNth (α := fun _ => T.Tag) ⟨4, s 3 0⟩ v) z X‖ ≤
       A * ((1 + ‖z‖ + ‖X ∘ p.succAbove‖) / δ) ^ K * (1 + ‖X p‖) ^ (-5 : ℝ)) →
   let F := T.theory.fields
   let P := T.labels.carrier × YangMills.TestFunction
   let W := fun (v : List P) (ψ : F.domain) => v.foldr (fun a φ => F.field a.1 a.2 φ) ψ
   let I := fun ψ : F.domain => inner ℂ F.vacuum.1 ψ.1
   let l := T.toLabel 4 (-s 3 0)
   ∀ u w : List P, (∀ a ∈ u ++ w, HasCompactSupport ⇑a.2) →
   ∃ (h : ℕ → YangMills.TestFunction) (g : ℝ → ℝ) (χ : ℕ → Space → ℝ) (d : ℂ),
    (∀ n, (∀ x, h n x = ((g (time x) * χ n (spatial x) : ℝ) : ℂ)) ∧
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
    ∫ s, g s = 1 ∧
    (∀ s ∈ tsupport g, ∀ a ∈ w, ∀ z ∈ tsupport ⇑a.2, ∀ y,
     ‖y - spatial z‖ < |s - time z| + 1 → χ n y = 1)) ∧
    Tendsto (fun n => I (W u (F.field l (h n) (W w F.vacuum))) - I (W u (W w (F.field l (h n) F.vacuum)))) atTop (𝓝 d) ∧
    HasDerivAt (fun r : ℝ => I (W u (W (w.map fun a => (a.1,
      compSubConstCLM ℂ (EuclideanSpace.single (0 : Axis) r) a.2)) F.vacuum))) d 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 h4 g C o T hn hg hreg hord hp hcurv hstress hgap
  obtain ⟨S, G, hU, hG⟩ := h1 g C T hp.reconstruction
  obtain ⟨s, hs, he, hd, hJ⟩ := h2 g C o T hn hg hreg hord hp hcurv hstress hgap S G hU hG
  obtain ⟨_, e, _, _, he1, _⟩ := hstress
  exact ⟨fun a => if a = 3 then -s 3 0 else Complex.I • s a 0, hJ,
    h3 g C { T with correlation := fun {n} _ => S n, continuation := fun {n} => G n } hU ⟨e, he1⟩ hG s
      (fun n f x hx => hs n f x hx),
    h4 g C { T with correlation := fun {n} _ => S n, continuation := fun {n} => G n } hU hG s
      (fun n f x hx => ⟨hs n f x hx, he n f x hx⟩) hd⟩

end

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1
