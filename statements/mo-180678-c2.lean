-- corrects: mo-180678
import Mathlib

/-!
# Natural Borel measures on the Vietoris/Hausdorff hyperspace K(X) of compact subsets of a Polish space

Source: https://mathoverflow.net/questions/180678 (Francis Adams, 2014-09-12).

The parent statement `mo-180678` (`statements/mo-180678.lean` PR #83527 `@max-otc`, created and
merged 2026-11-29; proof PR #83553 `@max-otc`, created and merged 2026-11-29, holding solver
credit and still matching live `main` blob `30f7e7226123`; open batch PR #333705
`@adamwoodland-personal`, 2026-12-22, modifying `proofs/mo-180678.lean`; flagged in
`content/community_review.json` and review issue #189035) weakened the question to
`exists nu, forall U open, nu {K | K <= U} = mu U ^ n` with an artificial `n = 1 \/ SigmaFinite mu`
hypothesis. That statement admitted the degenerate pushforward of `mu^{otimes n}` supported
entirely on compact sets of cardinality at most `n`, used `[PolishSpace X]` only via second
countability for product Borel measurability in the `SigmaFinite` branch (unused at `n = 1`,
without using the Polish/Hausdorff hyperspace structure), constrained only containment cylinders
`{K <= U}` rather than the full Vietoris basis, and assigned zero measure to all infinite compact
sets.

This corrected edition answers MathOverflow 180678 with explicit constructions in the sense of the
site's text (a Borel measure on `K(X)` built from `mu`, with properties that justify calling it
natural): the general functorial Matheron-Poisson hyperspace measure on `K(X)` for arbitrary Polish
spaces `(X, mu)`, and non-degenerate uncountable compact-set probability measures on both concrete
spaces asked in the source (`2^omega` with uniform product measure and `[0, 1]` with Lebesgue
measure). It also states the Hausdorff-measure obstruction on `K([0, 1])` from Gerald Edgar's
answer. It does not claim that no other natural measure exists:
1. **Hausdorff-Dimension Obstruction on `K([0, 1])` (Edgar's 2014 MO 180678 Answer)**:
   On `NonemptyCompacts (Set.Icc (0 : R) 1)` with its Hausdorff metric, for every `N >= 1` there
   exists an isometric embedding of the `N`-cube `(Fin N -> Set.Icc 0 (1 / (4 * N)))` (with the
   sup metric) into `NonemptyCompacts (Set.Icc (0 : R) 1)`. Consequently, for every finite
   dimension `d >= 0`, the `d`-dimensional Hausdorff measure of `NonemptyCompacts (Set.Icc 0 1)`
   is infinite (`= top`), proving that no finite-dimensional Hausdorff measure is positive and
   finite on `K([0, 1])`.
2. **Functorial Matheron-Poisson Random Compact Set on `Compacts X` (Vietoris Topology, General
   Polish `(X, mu)`)**:
   For every Polish Borel space `X`, finite Borel measure `mu`, and intensity `lam > 0`, the
   explicit Matheron-Poisson measure `poissonCompacts mu lam` on `Compacts X` (with the Borel
   sigma-algebra of the Vietoris topology) is a Borel probability measure satisfying:
   - exact avoidance law `nu {K | K <= A} = exp(-lam * mu(A^c))` on EVERY measurable set `A`,
   - exact inclusion-exclusion formula on EVERY Vietoris basic open set
     `{K | K <= U_0 /\ forall i, (K inter U_i).Nonempty}` purely in terms of `mu`,
   - functoriality under EVERY continuous map `f : X -> Y`
     (`(poissonCompacts mu lam).map (Compacts.map f hf) = poissonCompacts (mu.map f) lam`, in
     particular strict invariance under every `mu`-preserving homeomorphism),
   - full Vietoris support (`0 < nu V` for every nonempty Vietoris open `V`) whenever `mu` is
     strictly positive on nonempty open sets, and
   - strictly positive mass on `k`-point compact sets for EVERY `k : N` whenever `mu` is atomless
     and nonzero (eliminating the parent's `<= n` cardinality degeneracy).
3. **Non-Degenerate Uncountable-Compact Measures on `K(2^omega)` and `K([0, 1])` (Mandelbrot-Lyons
   Fractal Percolation)**:
   For `2^omega = (N -> Bool)` with uniform product measure `cantorMeasure` and `[0, 1]` with
   Lebesgue measure (pushed forward by the binary expansion `cantorToIcc : (N -> Bool) -> Icc 0 1`),
   there exists a Borel probability measure `nu_C` on `Compacts (N -> Bool)` (and its continuous
   pushforward `nu_I` on `Compacts (Set.Icc (0 : R) 1)`) in the Vietoris Borel sigma-algebra such
   that:
   - `cantorMeasure.map (fun x => (cantorToIcc x : R)) = volume.restrict (Set.Icc (0 : R) 1)`,
   - exact cylinder hit law purely as a function of `cantorMeasure`: for every nonempty binary
     prefix `w : List Bool`, `nu_C {K | (K inter cyl w).Nonempty} = (8 / 9) * (3 / 4)^|w|` (where
     `cantorMeasure (cyl w) = (1 / 2)^|w|`),
   - strict invariance under every XOR translation `x |-> fun n => xor (x n) (a n)` on `2^omega`,
   - full Vietoris support on BOTH `Compacts (N -> Bool)` and `Compacts (Set.Icc (0 : R) 1)`, and
   - **strictly positive probability (`8 / 9`) on UNCOUNTABLE (hence infinite) compact sets and
     ZERO probability on all nonempty countable (hence all nonempty finite) compact sets** on BOTH
     `K(2^omega)` and `K([0, 1])`.

Earlier work:
- MathOverflow 180678 (Francis Adams, 2014-09-12):
  * `Gerald Edgar` (2014-11-15 answer) pointed out that `K(X)` under the Hausdorff metric typically
    has infinite Hausdorff dimension (citing Mark McClure, Real Anal. Exchange 1995/96 & 1996/97
    on entropy/Hausdorff dimension and gauge functions of hyperspaces).
  * `user39115` (2014-09-16 answer) noted that atomless Polish probability spaces are Borel
    isomorphic; `Dominic van der Zypen` (2014-09-16 answer) noted the singleton embedding
    `X -> K(X)` (`Tom` commented 2016-11-08 that the question asks for a measure on `K(X)` from `X`).
- Classical random-set literature: G. Matheron, Random Sets and Integral Geometry (1975) for
  Poisson random compact sets and Choquet avoidance functionals on the hit-or-miss / Vietoris
  topology; B. Mandelbrot (1974) / R. Lyons (1990) for fractal percolation on trees and `2^omega`.
  The value `8 / 9` is the survival probability of a Galton-Watson process with `Bin(2, 3 / 4)`
  offspring, `(2p - 1) / p^2` at `p = 3 / 4` (R. Lyons and Y. Peres, Probability on Trees and
  Networks, 2016, Prop. 5.4).
- Earlier Lean (not imported here): Tau Ceti (TauCetiProject/TauCeti, commit 571c0ae096,
  Apache-2.0) has the same Poisson construction on finite configurations,
  `TauCeti.poissonConfigLaw` (`TauCeti/Probability/PointProcess/Finite/Poisson/ConfigLaw.lean`,
  `Measure.sum` over `n` of `e^(-mu W) / n!` times the image of `Measure.pi` of `mu`), and
  `poissonCompacts` below has the same form on `Compacts X` in place of `Finset S`; it also has the
  Choquet-Matheron theorem
  (`TauCeti/Probability/RandomClosedSet/ChoquetMatheron.lean`), the capacity functional of the
  Boolean model (`TauCeti.IsBooleanModel.capacity_eq`), and the Galton-Watson value above
  (`TauCeti.Probability.extinctionProb_binomial_two`,
  `TauCeti/Probability/GaltonWatson/Survival/Binomial.lean`). google-deepmind/formal-papers
  (commit 829bf655c5) has Matheron's capacity formula `T(K) = 1 - exp(-Lambda(hitting locus))` for
  germ-grain sets of Poisson random measures
  (`TauCeti.Probability.IsPoissonRandomMeasure.capacityFunctional_germGrainSet`,
  `PaperLib/Probability/StochasticGeometry/BooleanModel.lean`). No proof here follows their code:
  the proof computes the avoidance law, the hit law and `8 / 9` directly on `Compacts X`.
- Upstream parent `mo-180678` (`statements/mo-180678.lean` PR #83527 `@max-otc`, merged
  2026-11-29; `proofs/mo-180678.lean` PR #83553 `@max-otc`, merged 2026-11-29, still matching live
  `main` blob `30f7e7226123`; open batch PR #333705 `@adamwoodland-personal`, 2026-12-22,
  modifying `proofs/mo-180678.lean` as a shorter-proof edit) formalized only the finite-subset
  pushforward `nu {K <= U} = mu U ^ n`.
- Review issue #189035 (`@CydeWeys`, 2026-12-04, confirmed by `@jswiergo` 2026-12-04 and
  `@jwiedeman` 2026-12-04, closed and recorded in `content/community_review.json` 2026-12-24; prose
  review discussion only, no Lean proof of a corrected statement was posted).
-/

namespace OMA.S_mo_180678_c2

open MeasureTheory TopologicalSpace

/-- The Matheron-Poisson random compact set Borel measure on `Compacts X` (with the Vietoris
topology and its Borel sigma-algebra) associated to a finite Borel measure `mu` on `X` and
intensity `lam > 0`. -/
noncomputable def poissonCompacts {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (lam : ℝ) :
    @Measure (Compacts X) (borel (Compacts X)) :=
  letI : MeasurableSpace (Compacts X) := borel (Compacts X)
  Measure.sum fun n : ℕ =>
    ENNReal.ofReal (Real.exp (-lam * μ.real Set.univ) * lam ^ n / (n.factorial : ℝ)) •
      (Measure.pi (fun _ : Fin n => μ)).map
        (fun x : Fin n → X => Finset.univ.sup fun i => ({x i} : Compacts X))

/-- Uniform coin-flip probability measure on `Bool` (`1/2` on `false`, `1/2` on `true`). -/
noncomputable def fairBool : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true

/-- Uniform product probability measure on the Cantor space `2^omega = (N -> Bool)`. -/
noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairBool)

/-- Cylinder set in `2^omega` determined by a finite binary word `w : List Bool`. -/
def cyl (w : List Bool) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∀ i : Fin w.length, x i.1 = w.get i}

/-- Canonical binary expansion map `2^omega -> [0, 1]`. -/
noncomputable def cantorToIcc (x : ℕ → Bool) : Set.Icc (0 : ℝ) 1 :=
  ⟨∑' n : ℕ, (if x n then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ (n + 1)),
    ⟨tsum_nonneg fun n => by split_ifs <;> positivity,
     by
       have hle : ∀ n : ℕ, (if x n then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ (n + 1)) ≤
           (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := fun n => by
         split_ifs
         · simp [pow_succ, mul_comm]
         · simp only [zero_mul]
           positivity
       have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
         (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
       have hsumx : Summable (fun n : ℕ => (if x n then (1 : ℝ) else 0) * ((1 / 2 : ℝ) ^ (n + 1))) :=
         Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hle hsum
       have hval : ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = 1 := by
         rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
         norm_num
       exact (hsumx.tsum_le_tsum hle hsum).trans_eq hval⟩⟩

/-- Answer to MathOverflow 180678: Hausdorff-dimension obstruction on `K([0, 1])`,
functorial Matheron-Poisson hyperspace measure on `K(X)` for general Polish spaces `(X, mu)`, and
Mandelbrot-Lyons uncountable-compact probability measures on `K(2^omega)` and `K([0, 1])`. -/
theorem main :
    ((∀ N : ℕ, 1 ≤ N →
        ∃ ι : (Fin N → Set.Icc (0 : ℝ) (1 / (4 * (N : ℝ)))) →
            NonemptyCompacts (Set.Icc (0 : ℝ) 1),
          Isometry ι) ∧
      (letI : MeasurableSpace (NonemptyCompacts (Set.Icc (0 : ℝ) 1)) :=
         borel (NonemptyCompacts (Set.Icc (0 : ℝ) 1))
       letI : BorelSpace (NonemptyCompacts (Set.Icc (0 : ℝ) 1)) := ⟨rfl⟩
       ∀ d : ℝ, 0 ≤ d →
        Measure.hausdorffMeasure d
          (Set.univ : Set (NonemptyCompacts (Set.Icc (0 : ℝ) 1))) = ⊤)) ∧
    ((∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        (μ : Measure X) [IsFiniteMeasure μ] (lam : ℝ), 0 < lam →
        letI : MeasurableSpace (Compacts X) := borel (Compacts X)
        let ν := poissonCompacts μ lam
        IsProbabilityMeasure ν ∧
        (∀ A : Set X, MeasurableSet A →
          ν {K : Compacts X | (K : Set X) ⊆ A} = ENNReal.ofReal (Real.exp (-lam * μ.real Aᶜ))) ∧
        (∀ (U₀ : Set X) (m : ℕ) (U : Fin m → Set X),
          IsOpen U₀ → (∀ i, IsOpen (U i)) →
          (ν {K : Compacts X | (K : Set X) ⊆ U₀ ∧
              ∀ i : Fin m, ((K : Set X) ∩ U i).Nonempty}).toReal =
            ∑ s : Finset (Fin m), (-1 : ℝ) ^ s.card *
              Real.exp (-lam * μ.real (U₀ \ ⋃ i ∈ s, U i)ᶜ)) ∧
        ((∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) →
          ∀ V : Set (Compacts X), IsOpen V → V.Nonempty → 0 < ν V) ∧
        (NullSingletonClass μ → 0 < μ Set.univ → ∀ k : ℕ,
          0 < ν {K : Compacts X | (K : Set X).Finite ∧ (K : Set X).ncard = k})) ∧
      (∀ (X Y : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (μ : Measure X) [IsFiniteMeasure μ] (lam : ℝ) (f : X → Y) (hf : Continuous f),
        0 < lam →
        letI : MeasurableSpace (Compacts X) := borel (Compacts X)
        letI : MeasurableSpace (Compacts Y) := borel (Compacts Y)
        (poissonCompacts μ lam).map (Compacts.map f hf) = poissonCompacts (μ.map f) lam)) ∧
    (cantorMeasure.map (fun x : ℕ → Bool => (cantorToIcc x : ℝ)) =
        volume.restrict (Set.Icc (0 : ℝ) 1) ∧
      ∃ hbin : Continuous cantorToIcc,
      letI : MeasurableSpace (Compacts (ℕ → Bool)) := borel (Compacts (ℕ → Bool))
      letI : MeasurableSpace (Compacts (Set.Icc (0 : ℝ) 1)) :=
        borel (Compacts (Set.Icc (0 : ℝ) 1))
      ∃ νC : Measure (Compacts (ℕ → Bool)),
        IsProbabilityMeasure νC ∧
        (∀ w : List Bool, 0 < w.length →
          cantorMeasure (cyl w) = ENNReal.ofReal ((1 / 2 : ℝ) ^ w.length) ∧
          νC {K : Compacts (ℕ → Bool) | ((K : Set (ℕ → Bool)) ∩ cyl w).Nonempty} =
            ENNReal.ofReal ((8 / 9 : ℝ) * (3 / 4 : ℝ) ^ w.length)) ∧
        (∀ (a : ℕ → Bool) (ha : Continuous fun x : ℕ → Bool => fun n => xor (x n) (a n)),
          νC.map (Compacts.map (fun x : ℕ → Bool => fun n => xor (x n) (a n)) ha) = νC) ∧
        (∀ V : Set (Compacts (ℕ → Bool)), IsOpen V → V.Nonempty → 0 < νC V) ∧
        νC {K : Compacts (ℕ → Bool) |
            (K : Set (ℕ → Bool)).Nonempty ∧ (K : Set (ℕ → Bool)).Countable} = 0 ∧
        νC {K : Compacts (ℕ → Bool) | ¬ (K : Set (ℕ → Bool)).Countable} =
          ENNReal.ofReal (8 / 9) ∧
        let νI := νC.map (Compacts.map cantorToIcc hbin)
        IsProbabilityMeasure νI ∧
        (∀ V : Set (Compacts (Set.Icc (0 : ℝ) 1)), IsOpen V → V.Nonempty → 0 < νI V) ∧
        νI {K : Compacts (Set.Icc (0 : ℝ) 1) |
            (K : Set (Set.Icc (0 : ℝ) 1)).Nonempty ∧ (K : Set (Set.Icc (0 : ℝ) 1)).Countable} = 0 ∧
        νI {K : Compacts (Set.Icc (0 : ℝ) 1) |
            ¬ (K : Set (Set.Icc (0 : ℝ) 1)).Countable} = ENNReal.ofReal (8 / 9)) := by
  sorry

end OMA.S_mo_180678_c2
