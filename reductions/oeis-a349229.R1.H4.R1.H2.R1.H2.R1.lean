import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
set_option maxHeartbeats 1200000 in
lemma matrix_bound_exists : ∃ F : ℕ→ℕ→Finset ℕ→ℝ→ℝ→(ℕ→ℕ→Prop)→ℕ→ℝ→Prop,
  ∀ (h l:ℕ) (E:Finset ℕ) (W L:ℝ) (eligible:ℕ→ℕ→Prop) (A:ℕ) (B:ℝ),
  ∀ (liouville : (∀ (n : ℕ), ℂ)), @liouville = (fun (n : ℕ) => (ArithmeticFunction.liouville n : ℂ)) →
  ∀ (retainedPrimeDivisors : (∀ (S : Finset ℕ), Finset ℕ)), @retainedPrimeDivisors = (fun (S : Finset ℕ) => S.powerset.image (fun U => ∏ p ∈ U, p)) →
  ∀ (positivePrefix : (∀ (u : ℕ → ℂ) (Y : ℕ), ℂ)), @positivePrefix = (fun (u : ℕ → ℂ) (Y : ℕ) => ∑ v ∈ Finset.range Y, u (v + 1)) →
  ∀ (ModFivePrime : (∀ (one : Bool) (p : ℕ), Prop)), @ModFivePrime = (fun (one : Bool) (p : ℕ) => p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1) →
  ∀ (modFivePrimesUpTo : (∀ (one : Bool) (x : ℝ), Finset ℕ)), @modFivePrimesUpTo = (fun (one : Bool) (x : ℝ) => (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)) →
  ∀ (deletedModFivePrimes : (∀ (E : Finset ℕ) (one : Bool) (x : ℝ), Finset ℕ)), @deletedModFivePrimes = (fun (E : Finset ℕ) (one : Bool) (x : ℝ) => modFivePrimesUpTo one x \ E) →
  ∀ (uniformAverage : (∀ {α : Type} [Fintype α] (f : α → ℝ), ℝ)), @uniformAverage = (fun {α : Type} [Fintype α] (f : α → ℝ) => (∑ x, f x) / Fintype.card α) →
  ∀ (modFivePrimeBand : (∀ (E : Finset ℕ) (one : Bool) (a b : ℝ), Finset ℕ)), @modFivePrimeBand = (fun (E : Finset ℕ) (one : Bool) (a b : ℝ) => (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)) →
  ∀ (primeSupplyEndpoint : (∀ (A W : ℝ) (i : ℕ), ℝ)), @primeSupplyEndpoint = (fun (A W : ℝ) (i : ℕ) => A * Real.exp (6 * W * i)) →
  ∀ (centeredPrimeSupply : (∀ (E : Finset ℕ) (A W : ℝ) (i : ℕ), Finset ℕ)), @centeredPrimeSupply = (fun (E : Finset ℕ) (A W : ℝ) (i : ℕ) => modFivePrimeBand E true (Real.exp (primeSupplyEndpoint A W i))
      (Real.exp (primeSupplyEndpoint A W (i + 1)))) →
  ∀ (paddingPrimeSupply : (∀ (E : Finset ℕ) (L : ℝ), Finset ℕ)), @paddingPrimeSupply = (fun (E : Finset ℕ) (L : ℝ) => deletedModFivePrimes E false (Real.exp L)) →
  ∀ (paddingTiltNormalizer : (∀ (Q : Finset ℕ), ℝ)), @paddingTiltNormalizer = (fun (Q : Finset ℕ) => ∏ p : Q, (1 + 4 / (p : ℝ))) →
  ∀ (flip : (∀ (a : (Bool × ℕ × ℕ)), (Bool × ℕ × ℕ))), @flip = (fun (a : (Bool × ℕ × ℕ)) => ⟨!a.1, a.2.1, a.2.2⟩) →
  ∀ (displacement : (∀ (h : ℕ) (a : (Bool × ℕ × ℕ)), ℤ)), @displacement = (fun (h : ℕ) (a : (Bool × ℕ × ℕ)) => (if a.1 then 1 else -1) * (h : ℤ) * a.2.2 * a.2.1) →
  ∀ (divisor : (∀ (a : (Bool × ℕ × ℕ)), ℤ)), @divisor = (fun (a : (Bool × ℕ × ℕ)) => (a.2.2 : ℤ) * a.2.1) →
  ∀ (wordDisplacement : (∀ (h : ℕ) (w : List (Bool × ℕ × ℕ)), ℤ)), @wordDisplacement = (fun (h : ℕ) (w : List (Bool × ℕ × ℕ)) => (w.map (displacement h)).sum) →
  ∀ (reverseWord : (∀ (w : List (Bool × ℕ × ℕ)), List (Bool × ℕ × ℕ))), @reverseWord = (fun (w : List (Bool × ℕ × ℕ)) => w.reverse.map flip) →
  ∀ (PositiveWord : (∀ (h : ℕ) (x : ℤ) (w : List (Bool × ℕ × ℕ)), Prop)), @PositiveWord = (fun (h : ℕ) (x : ℤ) (w : List (Bool × ℕ × ℕ)) => w.foldr (fun a (next : ℤ → Prop) z => divisor a ∣ z ∧ next (z + displacement h a)) (fun _ => True) x) →
  ∀ (WordVertex : (∀ (h : ℕ) (x : ℤ) (w : List (Bool × ℕ × ℕ)) (y : ℤ), Prop)), @WordVertex = (fun (h : ℕ) (x : ℤ) (w : List (Bool × ℕ × ℕ)) (y : ℤ) => ∃ u v, w = u ++ v ∧ y = x + wordDisplacement h u) →
  ∀ (OrientedInfix : (∀ (u w : List (Bool × ℕ × ℕ)), Prop)), @OrientedInfix = (fun (u w : List (Bool × ℕ × ℕ)) => u <:+: w ∨ u <:+: reverseWord w) →
  ∀ (MinimalWord : (∀ (P : List (Bool × ℕ × ℕ) → Prop) (w : List (Bool × ℕ × ℕ)), Prop)), @MinimalWord = (fun (P : List (Bool × ℕ × ℕ) → Prop) (w : List (Bool × ℕ × ℕ)) => P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u) →
  ∀ (TuplePrimeAt : (∀ (w : List (Bool × ℕ × ℕ)) (p i : ℕ), Prop)), @TuplePrimeAt = (fun (w : List (Bool × ℕ × ℕ)) (p i : ℕ) => p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.2.1) →
  ∀ (TuplePrimeIntervals : (∀ (w : List (Bool × ℕ × ℕ)), Prop)), @TuplePrimeIntervals = (fun (w : List (Bool × ℕ × ℕ)) => ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
      TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j) →
  ∀ (ForwardProhibited : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List (Bool × ℕ × ℕ)), Prop)), @ForwardProhibited = (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List (Bool × ℕ × ℕ)) => 3 ≤ w.length ∧ w.length ≤ s ∧
    (∀ a ∈ w, supply a.2.1 a.2.2) ∧
    w.IsChain (fun a b => a.2.1 ≠ b.2.1) ∧ TuplePrimeIntervals w ∧
    ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
      ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a)) →
  ∀ (ProhibitedWitness : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
      (w : List (Bool × ℕ × ℕ)), Prop)), @ProhibitedWitness = (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
      (w : List (Bool × ℕ × ℕ)) => PositiveWord h x w ∧ MinimalWord (ForwardProhibited h s supply) w) →
  ∀ (ProhibitedSite : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ), Prop)), @ProhibitedSite = (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ) => ∃ w, ProhibitedWitness h s supply x w) →
  ∀ (primeHarmonicMass : (∀ (P : Finset ℕ), ℝ)), @primeHarmonicMass = (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹) →
  ∀ (paddingBinIndices : (∀ (L η : ℝ), Finset ℤ)), @paddingBinIndices = (fun (L η : ℝ) => Icc 0 ⌊100 * L / η⌋) →
  ∀ (totalPaddingBinMass : (∀ (D Q : Finset ℕ) (L η : ℝ), ℝ)), @totalPaddingBinMass = (fun (D Q : Finset ℕ) (L η : ℝ) => ∑ j ∈ paddingBinIndices L η, ∑ d ∈ D, ∑ q ∈ retainedPrimeDivisors Q,
      if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
          (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
          Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
      then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0) →
  ∀ (primeSupplyCount : (∀ (W L : ℝ), ℕ)), @primeSupplyCount = (fun (W L : ℝ) => ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊) →
  ∀ (centeredTuple : (∀ (P : Finset ℕ) (n : ℤ), ℝ)), @centeredTuple = (fun (P : Finset ℕ) (n : ℤ) => ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹)) →
  ∀ (paddingDensity : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ), ℝ)), @paddingDensity = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) => by
    classical
    exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2) →
  ∀ (integerEdgeKeep : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ), Prop)), @integerEdgeKeep = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) => paddingDensity Q u eligible g n ≤ K / L ∧ extra n) →
  ∀ (directedIntegerEdge : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
      (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ), ℝ)), @directedIntegerEdge = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
      (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) => by
    classical
    exact if q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
        integerEdgeKeep Q u eligible g L K extra n ∧
        integerEdgeKeep Q u eligible g L K extra m
      then L * u q * center n / (g n * g m) else 0) →
  ∀ (primeTupleDivisors : (∀ {J : ℕ} (P : Fin J → Finset ℕ), Finset ℕ)), @primeTupleDivisors = (fun {J : ℕ} (P : Fin J → Finset ℕ) => univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)) →
  ∀ (boundedPaddingDivisors : (∀ (Q : Finset ℕ) (M : ℕ), Finset ℕ)), @boundedPaddingDivisors = (fun (Q : Finset ℕ) (M : ℕ) => (retainedPrimeDivisors Q).filter (fun q => q.primeFactors.card ≤ M)) →
  ∀ (primeFamilyPairs : (∀ {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (M : ℕ) (eligible : ℕ → ℕ → Prop), Finset (ℕ × ℕ))), @primeFamilyPairs = (fun {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (M : ℕ) (eligible : ℕ → ℕ → Prop) => ((primeTupleDivisors P).product (boundedPaddingDivisors Q M)).filter
      (fun dq => eligible dq.1 dq.2)) →
  ∀ (centeredPrimeBands : (∀ (E : Finset ℕ) (A W : ℝ) (J : ℕ)
      (j : Fin J), Finset ℕ)), @centeredPrimeBands = (fun (E : Finset ℕ) (A W : ℝ) (J : ℕ)
      (j : Fin J) => centeredPrimeSupply E A W j.val) →
  ∀ (matrixFrobeniusSq : (∀ {V:Type} [Fintype V] (A : Matrix V V ℝ), ℝ)), @matrixFrobeniusSq = (fun {V:Type} [Fintype V] (A : Matrix V V ℝ) => ∑ x, ∑ y, (A x y) ^ 2) →
  ∀ (shiftMatrix : (∀ {V E S:Type} [Fintype E] (embed : V → S) (next : E → S → S)
      (weight : E → S → ℝ), Matrix V V ℝ)), @shiftMatrix = (fun {V E S:Type} [Fintype E] (embed : V → S) (next : E → S → S)
      (weight : E → S → ℝ) => by
    classical
    exact fun i j => ∑ e, if next e (embed i) = embed j then weight e (embed i) else 0) →
  ∀ (signedIntegerWeight : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
      (extra : ℤ → Prop) (h : ℕ) (a : (Bool × ℕ × ℕ)) (n : ℤ), ℝ)), @signedIntegerWeight = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
      (extra : ℤ → Prop) (h : ℕ) (a : (Bool × ℕ × ℕ)) (n : ℤ) => if a.1 then
      directedIntegerEdge Q u eligible g center L K extra h a.2.1 a.2.2 n
        (n + displacement h a)
    else
      directedIntegerEdge Q u eligible g center L K extra h a.2.1 a.2.2
        (n + displacement h a) n) →
  ∀ (integerShiftNext : (∀ {D:Type} (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
      (e : D × (Q × Bool)) (x : D × ℤ), D × ℤ)), @integerShiftNext = (fun {D:Type} (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
      (e : D × (Q × Bool)) (x : D × ℤ) => (e.1, x.2 + displacement h ⟨e.2.2, tuple e.1, e.2.1⟩)) →
  ∀ (actualPaddingDegree : (∀ (Q : Finset ℕ) (n : ℤ), ℕ)), @actualPaddingDegree = (fun (Q : Finset ℕ) (n : ℤ) => (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card) →
  ∀ (actualPaddingWeight : (∀ (Q : Finset ℕ) (n : ℤ), ℝ)), @actualPaddingWeight = (fun (Q : Finset ℕ) (n : ℤ) => (5 : ℝ) ^ actualPaddingDegree Q n) →
  ∀ (actualPaddingVertex : (∀ (Q : Finset ℕ) (n : ℤ), ℝ)), @actualPaddingVertex = (fun (Q : Finset ℕ) (n : ℤ) => Real.sqrt (actualPaddingWeight Q n)) →
  ∀ (actualPaddingCoefficient : (∀ (q : ℕ), ℝ)), @actualPaddingCoefficient = (fun (q : ℕ) => (4 : ℝ) ^ q.primeFactors.card) →
  ∀ (actualPaddingDegreeCut : (∀ (Q : Finset ℕ) (L : ℝ) (n : ℤ), Prop)), @actualPaddingDegreeCut = (fun (Q : Finset ℕ) (L : ℝ) (n : ℤ) => (actualPaddingDegree Q n : ℝ) ≤ 400 * Real.log L) →
  ∀ (actualPaddingBin : (∀ (η c : ℝ) (j : ℤ) (q : ℕ), Prop)), @actualPaddingBin = (fun (η c : ℝ) (j : ℤ) (q : ℕ) => (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η) →
  ∀ (numericalBinEligible : (∀ (L η : ℝ) (j : ℤ) (d q : ℕ), Prop)), @numericalBinEligible = (fun (L η : ℝ) (j : ℤ) (d q : ℕ) => 0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
      actualPaddingBin η (Real.log d) j q) →
  ∀ (integerLiouville : (∀ (n : ℤ), ℂ)), @integerLiouville = (fun (n : ℤ) => liouville n.toNat) →
  ∀ (retainedLiouvilleEdge : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
      (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ), ℂ)), @retainedLiouvilleEdge = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
      (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ) => if keep n ∧ keep m ∧ q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧
      eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n ∧
      integerEdgeKeep Q u eligible g L K extra m then
        (u q * center n : ℝ) * integerLiouville n * integerLiouville m else 0) →
  ∀ (vertexIndicator : (∀ (keep : ℤ → Prop) (n : ℤ), ℝ)), @vertexIndicator = (fun (keep : ℤ → Prop) (n : ℤ) => if keep n then 1 else 0) →
  ∀ (physicalShiftWeight : (∀ {D:Type} (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
      (gate : D → ℤ → ℤ → Prop) (weight : (Bool × ℕ × ℕ) → ℤ → ℝ)
      (e : D × (Q × Bool)) (x : D × ℤ), ℝ)), @physicalShiftWeight = (fun {D:Type} (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
      (gate : D → ℤ → ℤ → Prop) (weight : (Bool × ℕ × ℕ) → ℤ → ℝ)
      (e : D × (Q × Bool)) (x : D × ℤ) => if x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 then
      weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0) →
  ∀ (maskedSignedIntegerWeight : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
      (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
      (t : (Bool × ℕ × ℕ)) (n : ℤ), ℝ)), @maskedSignedIntegerWeight = (fun (Q : Finset ℕ) (u : ℕ → ℝ)
      (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
      (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
      (t : (Bool × ℕ × ℕ)) (n : ℤ) => vertexIndicator keep n *
      signedIntegerWeight Q u (eligible t.2.1) g (center t.2.1) L K
        (extra t.2.1) h t n * vertexIndicator keep (n + displacement h t)) →
  ∀ (primeBlockEmbedding : (∀ {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ), (((j : Fin J) → P j) × Fin N) → (((j : Fin J) → P j) × ℤ))), @primeBlockEmbedding = (fun {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ) => fun x => (x.1, (x.2.val : ℤ))) →
  ∀ (progressionEdgeGate : (∀ (h l b d : ℕ) (n m : ℤ), Prop)), @progressionEdgeGate = (fun (h l b d : ℕ) (n m : ℤ) => ∃ q : ℕ,
      (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
      (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ))) →
  ∀ (retainedPrimeEdge : (∀ {J : ℕ} (P : Fin J → Finset ℕ)
      (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
      (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
      (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
      (e : ((j : Fin J) → P j) × Q) (n m : ℤ), ℂ)), @retainedPrimeEdge = (fun {J : ℕ} (P : Fin J → Finset ℕ)
      (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
      (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
      (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
      (e : ((j : Fin J) → P j) × Q) (n m : ℤ) => if gate (∏ j, (e.1 j).val) n m ∧ keep n ∧ keep m then
      retainedLiouvilleEdge Q u (eligible (∏ j, (e.1 j).val)) (actualPaddingVertex Qp)
        (centeredTuple (∏ j, (e.1 j).val).primeFactors) L K (extra (∏ j, (e.1 j).val))
        (fun z => (actualPaddingDegree (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
          actualPaddingDegreeCut Qp L z) h (∏ j, (e.1 j).val) e.2.val n m
    else 0) →
  ∀ (retainedPrimePrefix : (∀ {J : ℕ} (P : Fin J → Finset ℕ)
      (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
      (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
      (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ), ℂ)), @retainedPrimePrefix = (fun {J : ℕ} (P : Fin J → Finset ℕ)
      (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
      (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
      (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ) => positivePrefix (fun n => ∑ e : ((j : Fin J) → P j) × Q,
      retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
        ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) N / (N : ℂ)) →
  ∀ (uncutNumericalEdge : (∀ (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
      (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ), ℂ)), @uncutNumericalEdge = (fun (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
      (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ) => if gate d n m ∧ q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
        m = n + (h * q * d : ℕ) then
      (actualPaddingCoefficient q * centeredTuple d.primeFactors n : ℝ) *
        integerLiouville n * integerLiouville m
    else 0) →
  ∀ (uncutPrimePrefix : (∀ {J : ℕ} (P : Fin J → Finset ℕ)
      (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
      (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ), ℂ)), @uncutPrimePrefix = (fun {J : ℕ} (P : Fin J → Finset ℕ)
      (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
      (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ) => positivePrefix (fun n => ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
      uncutNumericalEdge R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ)) →
  ∀ (canonicalUncutPrefix : (∀ (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
      (eligible : ℕ → ℕ → Prop) (N : ℕ), ℂ)), @canonicalUncutPrefix = (fun (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
      (eligible : ℕ → ℕ → Prop) (N : ℕ) => let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let R := boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊
    uncutPrimePrefix P R eligible h (progressionEdgeGate h l b) N) →
  ∀ (canonicalRawBin : (∀ (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ), ℂ)), @canonicalRawBin = (fun (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) => let T := X * Real.exp ((j : ℝ) * η)
    ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
      canonicalUncutPrefix h l b E W L (numericalBinEligible L η j) ⌊T⌋₊) →
  F h l E W L eligible A B = (fun (h l:ℕ) (E:Finset ℕ) (W L:ℝ) (eligible:ℕ→ℕ→Prop) (A:ℕ) (B:ℝ) =>
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let Qp := paddingPrimeSupply E L
    let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
    let pairs := primeFamilyPairs P Qp ⌊100 * Real.log L⌋₊ eligible
    let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ pairs) (actualPaddingVertex Qp)
      (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
      (fun _ => actualPaddingDegreeCut Qp L) h
      (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ pairs) z)
    ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
    ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
    uniformAverage (fun x : Fin N => matrixFrobeniusSq
      (shiftMatrix (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
          (fun t n => weight t (n + (a + l * x.val : ℕ)))) ^ ⌊L⌋₊)) ≤ B) h l E W L eligible A B := by
  refine ⟨?_,?_⟩
  · exact (by
      have liouville : (∀ (n : ℕ), ℂ) := (fun (n : ℕ) => (ArithmeticFunction.liouville n : ℂ))
      have retainedPrimeDivisors : (∀ (S : Finset ℕ), Finset ℕ) := (fun (S : Finset ℕ) => S.powerset.image (fun U => ∏ p ∈ U, p))
      have positivePrefix : (∀ (u : ℕ → ℂ) (Y : ℕ), ℂ) := (fun (u : ℕ → ℂ) (Y : ℕ) => ∑ v ∈ Finset.range Y, u (v + 1))
      have ModFivePrime : (∀ (one : Bool) (p : ℕ), Prop) := (fun (one : Bool) (p : ℕ) => p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1)
      have modFivePrimesUpTo : (∀ (one : Bool) (x : ℝ), Finset ℕ) := (fun (one : Bool) (x : ℝ) => (Icc 0 ⌊x⌋₊).filter (ModFivePrime one))
      have deletedModFivePrimes : (∀ (E : Finset ℕ) (one : Bool) (x : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (one : Bool) (x : ℝ) => modFivePrimesUpTo one x \ E)
      have uniformAverage : (∀ {α : Type} [Fintype α] (f : α → ℝ), ℝ) := (fun {α : Type} [Fintype α] (f : α → ℝ) => (∑ x, f x) / Fintype.card α)
      have modFivePrimeBand : (∀ (E : Finset ℕ) (one : Bool) (a b : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (one : Bool) (a b : ℝ) => (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E))
      have primeSupplyEndpoint : (∀ (A W : ℝ) (i : ℕ), ℝ) := (fun (A W : ℝ) (i : ℕ) => A * Real.exp (6 * W * i))
      have centeredPrimeSupply : (∀ (E : Finset ℕ) (A W : ℝ) (i : ℕ), Finset ℕ) := (fun (E : Finset ℕ) (A W : ℝ) (i : ℕ) => modFivePrimeBand E true (Real.exp (primeSupplyEndpoint A W i))
          (Real.exp (primeSupplyEndpoint A W (i + 1))))
      have paddingPrimeSupply : (∀ (E : Finset ℕ) (L : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (L : ℝ) => deletedModFivePrimes E false (Real.exp L))
      have paddingTiltNormalizer : (∀ (Q : Finset ℕ), ℝ) := (fun (Q : Finset ℕ) => ∏ p : Q, (1 + 4 / (p : ℝ)))
      have flip : (∀ (a : (Bool × ℕ × ℕ)), (Bool × ℕ × ℕ)) := (fun (a : (Bool × ℕ × ℕ)) => ⟨!a.1, a.2.1, a.2.2⟩)
      have displacement : (∀ (h : ℕ) (a : (Bool × ℕ × ℕ)), ℤ) := (fun (h : ℕ) (a : (Bool × ℕ × ℕ)) => (if a.1 then 1 else -1) * (h : ℤ) * a.2.2 * a.2.1)
      have divisor : (∀ (a : (Bool × ℕ × ℕ)), ℤ) := (fun (a : (Bool × ℕ × ℕ)) => (a.2.2 : ℤ) * a.2.1)
      have wordDisplacement : (∀ (h : ℕ) (w : List (Bool × ℕ × ℕ)), ℤ) := (fun (h : ℕ) (w : List (Bool × ℕ × ℕ)) => (w.map (displacement h)).sum)
      have reverseWord : (∀ (w : List (Bool × ℕ × ℕ)), List (Bool × ℕ × ℕ)) := (fun (w : List (Bool × ℕ × ℕ)) => w.reverse.map flip)
      have PositiveWord : (∀ (h : ℕ) (x : ℤ) (w : List (Bool × ℕ × ℕ)), Prop) := (fun (h : ℕ) (x : ℤ) (w : List (Bool × ℕ × ℕ)) => w.foldr (fun a (next : ℤ → Prop) z => divisor a ∣ z ∧ next (z + displacement h a)) (fun _ => True) x)
      have WordVertex : (∀ (h : ℕ) (x : ℤ) (w : List (Bool × ℕ × ℕ)) (y : ℤ), Prop) := (fun (h : ℕ) (x : ℤ) (w : List (Bool × ℕ × ℕ)) (y : ℤ) => ∃ u v, w = u ++ v ∧ y = x + wordDisplacement h u)
      have OrientedInfix : (∀ (u w : List (Bool × ℕ × ℕ)), Prop) := (fun (u w : List (Bool × ℕ × ℕ)) => u <:+: w ∨ u <:+: reverseWord w)
      have MinimalWord : (∀ (P : List (Bool × ℕ × ℕ) → Prop) (w : List (Bool × ℕ × ℕ)), Prop) := (fun (P : List (Bool × ℕ × ℕ) → Prop) (w : List (Bool × ℕ × ℕ)) => P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u)
      have TuplePrimeAt : (∀ (w : List (Bool × ℕ × ℕ)) (p i : ℕ), Prop) := (fun (w : List (Bool × ℕ × ℕ)) (p i : ℕ) => p.Prime ∧ ∃ a, w[i]? = some a ∧ p ∣ a.2.1)
      have TuplePrimeIntervals : (∀ (w : List (Bool × ℕ × ℕ)), Prop) := (fun (w : List (Bool × ℕ × ℕ)) => ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
          TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j)
      have ForwardProhibited : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List (Bool × ℕ × ℕ)), Prop) := (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (w : List (Bool × ℕ × ℕ)) => 3 ≤ w.length ∧ w.length ≤ s ∧
        (∀ a ∈ w, supply a.2.1 a.2.2) ∧
        w.IsChain (fun a b => a.2.1 ≠ b.2.1) ∧ TuplePrimeIntervals w ∧
        ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
          ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : ℤ) ∣ wordDisplacement h (w.drop a))
      have ProhibitedWitness : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
          (w : List (Bool × ℕ × ℕ)), Prop) := (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ)
          (w : List (Bool × ℕ × ℕ)) => PositiveWord h x w ∧ MinimalWord (ForwardProhibited h s supply) w)
      have ProhibitedSite : (∀ (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ), Prop) := (fun (h s : ℕ) (supply : ℕ → ℕ → Prop) (x : ℤ) => ∃ w, ProhibitedWitness h s supply x w)
      have primeHarmonicMass : (∀ (P : Finset ℕ), ℝ) := (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹)
      have paddingBinIndices : (∀ (L η : ℝ), Finset ℤ) := (fun (L η : ℝ) => Icc 0 ⌊100 * L / η⌋)
      have totalPaddingBinMass : (∀ (D Q : Finset ℕ) (L η : ℝ), ℝ) := (fun (D Q : Finset ℕ) (L η : ℝ) => ∑ j ∈ paddingBinIndices L η, ∑ d ∈ D, ∑ q ∈ retainedPrimeDivisors Q,
          if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
              (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
              Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
          then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0)
      have primeSupplyCount : (∀ (W L : ℝ), ℕ) := (fun (W L : ℝ) => ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊)
      have centeredTuple : (∀ (P : Finset ℕ) (n : ℤ), ℝ) := (fun (P : Finset ℕ) (n : ℤ) => ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹))
      have paddingDensity : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ), ℝ) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (n : ℤ) => by
        classical
        exact (∑ q ∈ Q, if eligible q ∧ (q : ℤ) ∣ n then u q else 0) / (g n) ^ 2)
      have integerEdgeKeep : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ), Prop) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g : ℤ → ℝ) (L K : ℝ) (extra : ℤ → Prop) (n : ℤ) => paddingDensity Q u eligible g n ≤ K / L ∧ extra n)
      have directedIntegerEdge : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
          (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ), ℝ) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
          (extra : ℤ → Prop) (h d q : ℕ) (n m : ℤ) => by
        classical
        exact if q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧ eligible q ∧ (q : ℤ) ∣ n ∧
            integerEdgeKeep Q u eligible g L K extra n ∧
            integerEdgeKeep Q u eligible g L K extra m
          then L * u q * center n / (g n * g m) else 0)
      have primeTupleDivisors : (∀ {J : ℕ} (P : Fin J → Finset ℕ), Finset ℕ) := (fun {J : ℕ} (P : Fin J → Finset ℕ) => univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val))
      have boundedPaddingDivisors : (∀ (Q : Finset ℕ) (M : ℕ), Finset ℕ) := (fun (Q : Finset ℕ) (M : ℕ) => (retainedPrimeDivisors Q).filter (fun q => q.primeFactors.card ≤ M))
      have primeFamilyPairs : (∀ {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
          (M : ℕ) (eligible : ℕ → ℕ → Prop), Finset (ℕ × ℕ)) := (fun {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
          (M : ℕ) (eligible : ℕ → ℕ → Prop) => ((primeTupleDivisors P).product (boundedPaddingDivisors Q M)).filter
          (fun dq => eligible dq.1 dq.2))
      have centeredPrimeBands : (∀ (E : Finset ℕ) (A W : ℝ) (J : ℕ)
          (j : Fin J), Finset ℕ) := (fun (E : Finset ℕ) (A W : ℝ) (J : ℕ)
          (j : Fin J) => centeredPrimeSupply E A W j.val)
      have matrixFrobeniusSq : (∀ {V:Type} [Fintype V] (A : Matrix V V ℝ), ℝ) := (fun {V:Type} [Fintype V] (A : Matrix V V ℝ) => ∑ x, ∑ y, (A x y) ^ 2)
      have shiftMatrix : (∀ {V E S:Type} [Fintype E] (embed : V → S) (next : E → S → S)
          (weight : E → S → ℝ), Matrix V V ℝ) := (fun {V E S:Type} [Fintype E] (embed : V → S) (next : E → S → S)
          (weight : E → S → ℝ) => by
        classical
        exact fun i j => ∑ e, if next e (embed i) = embed j then weight e (embed i) else 0)
      have signedIntegerWeight : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
          (extra : ℤ → Prop) (h : ℕ) (a : (Bool × ℕ × ℕ)) (n : ℤ), ℝ) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
          (extra : ℤ → Prop) (h : ℕ) (a : (Bool × ℕ × ℕ)) (n : ℤ) => if a.1 then
          directedIntegerEdge Q u eligible g center L K extra h a.2.1 a.2.2 n
            (n + displacement h a)
        else
          directedIntegerEdge Q u eligible g center L K extra h a.2.1 a.2.2
            (n + displacement h a) n)
      have integerShiftNext : (∀ {D:Type} (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
          (e : D × (Q × Bool)) (x : D × ℤ), D × ℤ) := (fun {D:Type} (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
          (e : D × (Q × Bool)) (x : D × ℤ) => (e.1, x.2 + displacement h ⟨e.2.2, tuple e.1, e.2.1⟩))
      have actualPaddingDegree : (∀ (Q : Finset ℕ) (n : ℤ), ℕ) := (fun (Q : Finset ℕ) (n : ℤ) => (Q.filter (fun p : ℕ => (p : ℤ) ∣ n)).card)
      have actualPaddingWeight : (∀ (Q : Finset ℕ) (n : ℤ), ℝ) := (fun (Q : Finset ℕ) (n : ℤ) => (5 : ℝ) ^ actualPaddingDegree Q n)
      have actualPaddingVertex : (∀ (Q : Finset ℕ) (n : ℤ), ℝ) := (fun (Q : Finset ℕ) (n : ℤ) => Real.sqrt (actualPaddingWeight Q n))
      have actualPaddingCoefficient : (∀ (q : ℕ), ℝ) := (fun (q : ℕ) => (4 : ℝ) ^ q.primeFactors.card)
      have actualPaddingDegreeCut : (∀ (Q : Finset ℕ) (L : ℝ) (n : ℤ), Prop) := (fun (Q : Finset ℕ) (L : ℝ) (n : ℤ) => (actualPaddingDegree Q n : ℝ) ≤ 400 * Real.log L)
      have actualPaddingBin : (∀ (η c : ℝ) (j : ℤ) (q : ℕ), Prop) := (fun (η c : ℝ) (j : ℤ) (q : ℕ) => (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η)
      have numericalBinEligible : (∀ (L η : ℝ) (j : ℤ) (d q : ℕ), Prop) := (fun (L η : ℝ) (j : ℤ) (d q : ℕ) => 0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
          actualPaddingBin η (Real.log d) j q)
      have integerLiouville : (∀ (n : ℤ), ℂ) := (fun (n : ℤ) => liouville n.toNat)
      have retainedLiouvilleEdge : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
          (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ), ℂ) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → Prop) (g center : ℤ → ℝ) (L K : ℝ)
          (extra keep : ℤ → Prop) (h d q : ℕ) (n m : ℤ) => if keep n ∧ keep m ∧ q ∈ Q ∧ m = n + (h * q * d : ℕ) ∧
          eligible q ∧ (q : ℤ) ∣ n ∧ integerEdgeKeep Q u eligible g L K extra n ∧
          integerEdgeKeep Q u eligible g L K extra m then
            (u q * center n : ℝ) * integerLiouville n * integerLiouville m else 0)
      have vertexIndicator : (∀ (keep : ℤ → Prop) (n : ℤ), ℝ) := (fun (keep : ℤ → Prop) (n : ℤ) => if keep n then 1 else 0)
      have physicalShiftWeight : (∀ {D:Type} (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
          (gate : D → ℤ → ℤ → Prop) (weight : (Bool × ℕ × ℕ) → ℤ → ℝ)
          (e : D × (Q × Bool)) (x : D × ℤ), ℝ) := (fun {D:Type} (Q : Finset ℕ) (tuple : D → ℕ) (h : ℕ)
          (gate : D → ℤ → ℤ → Prop) (weight : (Bool × ℕ × ℕ) → ℤ → ℝ)
          (e : D × (Q × Bool)) (x : D × ℤ) => if x.1 ≠ e.1 ∧ gate e.1 x.2 (integerShiftNext Q tuple h e x).2 then
          weight ⟨e.2.2, tuple e.1, e.2.1⟩ x.2 else 0)
      have maskedSignedIntegerWeight : (∀ (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
          (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
          (t : (Bool × ℕ × ℕ)) (n : ℤ), ℝ) := (fun (Q : Finset ℕ) (u : ℕ → ℝ)
          (eligible : ℕ → ℕ → Prop) (g : ℤ → ℝ) (center : ℕ → ℤ → ℝ)
          (L K : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ) (keep : ℤ → Prop)
          (t : (Bool × ℕ × ℕ)) (n : ℤ) => vertexIndicator keep n *
          signedIntegerWeight Q u (eligible t.2.1) g (center t.2.1) L K
            (extra t.2.1) h t n * vertexIndicator keep (n + displacement h t))
      have primeBlockEmbedding : (∀ {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ), (((j : Fin J) → P j) × Fin N) → (((j : Fin J) → P j) × ℤ)) := (fun {J : ℕ} {P : Fin J → Finset ℕ} (N : ℕ) => fun x => (x.1, (x.2.val : ℤ)))
      have progressionEdgeGate : (∀ (h l b d : ℕ) (n m : ℤ), Prop) := (fun (h l b d : ℕ) (n m : ℤ) => ∃ q : ℕ,
          (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
          (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ)))
      have retainedPrimeEdge : (∀ {J : ℕ} (P : Fin J → Finset ℕ)
          (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
          (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
          (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
          (e : ((j : Fin J) → P j) × Q) (n m : ℤ), ℂ) := (fun {J : ℕ} (P : Fin J → Finset ℕ)
          (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
          (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
          (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop)
          (e : ((j : Fin J) → P j) × Q) (n m : ℤ) => if gate (∏ j, (e.1 j).val) n m ∧ keep n ∧ keep m then
          retainedLiouvilleEdge Q u (eligible (∏ j, (e.1 j).val)) (actualPaddingVertex Qp)
            (centeredTuple (∏ j, (e.1 j).val).primeFactors) L K (extra (∏ j, (e.1 j).val))
            (fun z => (actualPaddingDegree (univ.biUnion P) z : ℝ) ≤ 6 * W * J ∧
              actualPaddingDegreeCut Qp L z) h (∏ j, (e.1 j).val) e.2.val n m
        else 0)
      have retainedPrimePrefix : (∀ {J : ℕ} (P : Fin J → Finset ℕ)
          (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
          (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
          (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ), ℂ) := (fun {J : ℕ} (P : Fin J → Finset ℕ)
          (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
          (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
          (gate : ℕ → ℤ → ℤ → Prop) (keep : ℤ → Prop) (N : ℕ) => positivePrefix (fun n => ∑ e : ((j : Fin J) → P j) × Q,
          retainedPrimeEdge P Q Qp u eligible L K W extra h gate keep e n
            ((n : ℤ) + (h * e.2.val * ∏ j, (e.1 j).val : ℕ))) N / (N : ℂ))
      have uncutNumericalEdge : (∀ (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
          (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ), ℂ) := (fun (R : Finset ℕ) (eligible : ℕ → ℕ → Prop)
          (h : ℕ) (gate : ℕ → ℤ → ℤ → Prop) (d q : ℕ) (n m : ℤ) => if gate d n m ∧ q ∈ R ∧ eligible d q ∧ (q : ℤ) ∣ n ∧
            m = n + (h * q * d : ℕ) then
          (actualPaddingCoefficient q * centeredTuple d.primeFactors n : ℝ) *
            integerLiouville n * integerLiouville m
        else 0)
      have uncutPrimePrefix : (∀ {J : ℕ} (P : Fin J → Finset ℕ)
          (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
          (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ), ℂ) := (fun {J : ℕ} (P : Fin J → Finset ℕ)
          (R : Finset ℕ) (eligible : ℕ → ℕ → Prop) (h : ℕ)
          (gate : ℕ → ℤ → ℤ → Prop) (N : ℕ) => positivePrefix (fun n => ∑ d ∈ primeTupleDivisors P, ∑ q ∈ R,
          uncutNumericalEdge R eligible h gate d q n ((n : ℤ) + (h * q * d : ℕ))) N / (N : ℂ))
      have canonicalUncutPrefix : (∀ (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
          (eligible : ℕ → ℕ → Prop) (N : ℕ), ℂ) := (fun (h l b : ℕ) (E : Finset ℕ) (W L : ℝ)
          (eligible : ℕ → ℕ → Prop) (N : ℕ) => let J := primeSupplyCount W L
        let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
        let R := boundedPaddingDivisors (paddingPrimeSupply E L) ⌊100 * Real.log L⌋₊
        uncutPrimePrefix P R eligible h (progressionEdgeGate h l b) N)
      have canonicalRawBin : (∀ (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ), ℂ) := (fun (h l b : ℕ) (E : Finset ℕ) (W L η X : ℝ) (j : ℤ) => let T := X * Real.exp ((j : ℝ) * η)
        ((⌊T⌋₊ : ℂ) / (T : ℂ)) *
          canonicalUncutPrefix h l b E W L (numericalBinEligible L η j) ⌊T⌋₊)
      exact fun (h l:ℕ) (E:Finset ℕ) (W L:ℝ) (eligible:ℕ→ℕ→Prop) (A:ℕ) (B:ℝ) =>
        let J := primeSupplyCount W L
        let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
        let Qp := paddingPrimeSupply E L
        let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
        let pairs := primeFamilyPairs P Qp ⌊100 * Real.log L⌋₊ eligible
        let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ pairs) (actualPaddingVertex Qp)
          (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
          (fun _ => actualPaddingDegreeCut Qp L) h
          (fun z => ¬ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ pairs) z)
        ∀ gate : ((j : Fin J) → P j) → ℤ → ℤ → Prop,
        ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
        uniformAverage (fun x : Fin N => matrixFrobeniusSq
          (shiftMatrix (primeBlockEmbedding (P := P) ⌈Real.exp (103 * L)⌉₊)
            (integerShiftNext Q (fun d => ∏ j, (d j).val) h)
            (physicalShiftWeight Q (fun d => ∏ j, (d j).val) h gate
              (fun t n => weight t (n + (a + l * x.val : ℕ)))) ^ ⌊L⌋₊)) ≤ B
    )
  · intro h l E W L eligible A B
    intro liouville h_liouville
    subst liouville
    intro retainedPrimeDivisors h_retainedPrimeDivisors
    subst retainedPrimeDivisors
    intro positivePrefix h_positivePrefix
    subst positivePrefix
    intro ModFivePrime h_ModFivePrime
    subst ModFivePrime
    intro modFivePrimesUpTo h_modFivePrimesUpTo
    subst modFivePrimesUpTo
    intro deletedModFivePrimes h_deletedModFivePrimes
    subst deletedModFivePrimes
    intro uniformAverage h_uniformAverage
    subst uniformAverage
    intro modFivePrimeBand h_modFivePrimeBand
    subst modFivePrimeBand
    intro primeSupplyEndpoint h_primeSupplyEndpoint
    subst primeSupplyEndpoint
    intro centeredPrimeSupply h_centeredPrimeSupply
    subst centeredPrimeSupply
    intro paddingPrimeSupply h_paddingPrimeSupply
    subst paddingPrimeSupply
    intro paddingTiltNormalizer h_paddingTiltNormalizer
    subst paddingTiltNormalizer
    intro flip h_flip
    subst flip
    intro displacement h_displacement
    subst displacement
    intro divisor h_divisor
    subst divisor
    intro wordDisplacement h_wordDisplacement
    subst wordDisplacement
    intro reverseWord h_reverseWord
    subst reverseWord
    intro PositiveWord h_PositiveWord
    subst PositiveWord
    intro WordVertex h_WordVertex
    subst WordVertex
    intro OrientedInfix h_OrientedInfix
    subst OrientedInfix
    intro MinimalWord h_MinimalWord
    subst MinimalWord
    intro TuplePrimeAt h_TuplePrimeAt
    subst TuplePrimeAt
    intro TuplePrimeIntervals h_TuplePrimeIntervals
    subst TuplePrimeIntervals
    intro ForwardProhibited h_ForwardProhibited
    subst ForwardProhibited
    intro ProhibitedWitness h_ProhibitedWitness
    subst ProhibitedWitness
    intro ProhibitedSite h_ProhibitedSite
    subst ProhibitedSite
    intro primeHarmonicMass h_primeHarmonicMass
    subst primeHarmonicMass
    intro paddingBinIndices h_paddingBinIndices
    subst paddingBinIndices
    intro totalPaddingBinMass h_totalPaddingBinMass
    subst totalPaddingBinMass
    intro primeSupplyCount h_primeSupplyCount
    subst primeSupplyCount
    intro centeredTuple h_centeredTuple
    subst centeredTuple
    intro paddingDensity h_paddingDensity
    subst paddingDensity
    intro integerEdgeKeep h_integerEdgeKeep
    subst integerEdgeKeep
    intro directedIntegerEdge h_directedIntegerEdge
    subst directedIntegerEdge
    intro primeTupleDivisors h_primeTupleDivisors
    subst primeTupleDivisors
    intro boundedPaddingDivisors h_boundedPaddingDivisors
    subst boundedPaddingDivisors
    intro primeFamilyPairs h_primeFamilyPairs
    subst primeFamilyPairs
    intro centeredPrimeBands h_centeredPrimeBands
    subst centeredPrimeBands
    intro matrixFrobeniusSq h_matrixFrobeniusSq
    subst matrixFrobeniusSq
    intro shiftMatrix h_shiftMatrix
    subst shiftMatrix
    intro signedIntegerWeight h_signedIntegerWeight
    subst signedIntegerWeight
    intro integerShiftNext h_integerShiftNext
    subst integerShiftNext
    intro actualPaddingDegree h_actualPaddingDegree
    subst actualPaddingDegree
    intro actualPaddingWeight h_actualPaddingWeight
    subst actualPaddingWeight
    intro actualPaddingVertex h_actualPaddingVertex
    subst actualPaddingVertex
    intro actualPaddingCoefficient h_actualPaddingCoefficient
    subst actualPaddingCoefficient
    intro actualPaddingDegreeCut h_actualPaddingDegreeCut
    subst actualPaddingDegreeCut
    intro actualPaddingBin h_actualPaddingBin
    subst actualPaddingBin
    intro numericalBinEligible h_numericalBinEligible
    subst numericalBinEligible
    intro integerLiouville h_integerLiouville
    subst integerLiouville
    intro retainedLiouvilleEdge h_retainedLiouvilleEdge
    subst retainedLiouvilleEdge
    intro vertexIndicator h_vertexIndicator
    subst vertexIndicator
    intro physicalShiftWeight h_physicalShiftWeight
    subst physicalShiftWeight
    intro maskedSignedIntegerWeight h_maskedSignedIntegerWeight
    subst maskedSignedIntegerWeight
    intro primeBlockEmbedding h_primeBlockEmbedding
    subst primeBlockEmbedding
    intro progressionEdgeGate h_progressionEdgeGate
    subst progressionEdgeGate
    intro retainedPrimeEdge h_retainedPrimeEdge
    subst retainedPrimeEdge
    intro retainedPrimePrefix h_retainedPrimePrefix
    subst retainedPrimePrefix
    intro uncutNumericalEdge h_uncutNumericalEdge
    subst uncutNumericalEdge
    intro uncutPrimePrefix h_uncutPrimePrefix
    subst uncutPrimePrefix
    intro canonicalUncutPrefix h_canonicalUncutPrefix
    subst canonicalUncutPrefix
    intro canonicalRawBin h_canonicalRawBin
    subst canonicalRawBin
    rfl

def H1 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let J (W y:ℝ):=⌊(1/200*Real.log y)/(6*W)⌋₊
  (∃ K C:ℕ,0< K ∧ 0< C ∧ ∀ n:ℕ,
  let X:=Fin n→Bool
  let M (f:X→ℝ):=(∑ x,f x)/Fintype.card X
  ∀ (f:X→Bool) (d s:ℕ),
  (∀ P:(X→Bool)→ℕ→ℕ→Prop,
   (∀ (i:Fin n) (b:Bool),P (fun x=> if b then x i else !(x i)) 0 1)→
   (∀ (k:ℕ) (u:Fin k→X→Bool) (a c:Fin k→ℕ),(∀ i,P (u i) (a i) (c i))→
   P (fun x=> decide (∀ i,u i x=true)) (1+univ.sup a) (1+∑ i,c i) ∧
   P (fun x=> decide (∃ i,u i x=true)) (1+univ.sup a) (1+∑ i,c i))→P f d s)→
  d≤22→∀ ε:ℝ,0<ε→ε≤1/2→∀ t:ℕ,(K:ℝ)*Real.log ((s:ℝ)/ε)^C≤ t→
  ∀ g:X→ℝ,(∀ x,0≤ g x)→M g=1→
  (∀ S:Finset (Fin n),S.card≤ t→∀ z:X,M (fun x=> g x*(if ∀ i∈S,x i=z i then 1 else 0))=1/(2:ℝ)^S.card)→
  let I:X→ℝ:=fun x=> if f x then 1 else 0
  |M (fun x=> g x*I x)-M I|≤ε)→(∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ (o:Bool) (x:ℝ),2≤ x→
  |(∑ p∈Icc 0 ⌊x⌋₊,@ite ℝ (p.Prime ∧ (if o then p%5=1 else p%5≠1)) (Classical.propDecidable _) (L p) 0)-(if o then 1/4 else 3/4)*x|≤ C*x*E (-c*Real.sqrt (L x)))→
  let Z:=Classical.choose matrix_bound_exists
  ∃ A:ℕ,1000≤ A ∧ ∀ h l:ℕ,0< h→∀ S:Finset ℕ,(∀ p,p.Prime→p∣h→p∈S)→(∀ p,p.Prime→p∣l→p∈S)→
  ∀ W:ℝ,1≤ W→∀ᶠ y:ℝ in atTop,1≤ y→∀ t:ℝ,0< t→t≤1→∀ u:ℕ→ℕ→Prop,
  (∀ d q,u d q→(q.primeFactors.card:ℝ)≤100*L y ∧ ⌊(L (d*q:ℕ)+0)/t⌋∈Icc 0 ⌊100*y/t⌋)→
  let j:=J W y
  Z h l S W y u A ((E (4*j)*(2*E 150*Real.sqrt W)^j)^(2*⌊y⌋₊)+1)

def H2 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let J (W y:ℝ):=⌊(1/200*Real.log y)/(6*W)⌋₊
  let T:=Classical.choose OMA.R_oeis_a349229_R1_H4_R1.binData_exists
  let R:=Classical.choose OMA.R_oeis_a349229_R1_H4_R1_H2_R1.retained_exists
  (∃ K C:ℕ,0< K ∧ 0< C ∧ ∀ n:ℕ,
  let X:=Fin n→Bool
  let M (f:X→ℝ):=(∑ x,f x)/Fintype.card X
  ∀ (f:X→Bool) (d s:ℕ),
  (∀ P:(X→Bool)→ℕ→ℕ→Prop,
   (∀ (i:Fin n) (b:Bool),P (fun x=> if b then x i else !(x i)) 0 1)→
   (∀ (k:ℕ) (u:Fin k→X→Bool) (a c:Fin k→ℕ),(∀ i,P (u i) (a i) (c i))→
   P (fun x=> decide (∀ i,u i x=true)) (1+univ.sup a) (1+∑ i,c i) ∧
   P (fun x=> decide (∃ i,u i x=true)) (1+univ.sup a) (1+∑ i,c i))→P f d s)→
  d≤22→∀ ε:ℝ,0<ε→ε≤1/2→∀ t:ℕ,(K:ℝ)*Real.log ((s:ℝ)/ε)^C≤ t→
  ∀ g:X→ℝ,(∀ x,0≤ g x)→M g=1→
  (∀ S:Finset (Fin n),S.card≤ t→∀ z:X,M (fun x=> g x*(if ∀ i∈S,x i=z i then 1 else 0))=1/(2:ℝ)^S.card)→
  let I:X→ℝ:=fun x=> if f x then 1 else 0
  |M (fun x=> g x*I x)-M I|≤ε)→(∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ (o:Bool) (x:ℝ),2≤ x→
  |(∑ p∈Icc 0 ⌊x⌋₊,@ite ℝ (p.Prime ∧ (if o then p%5=1 else p%5≠1)) (Classical.propDecidable _) (L p) 0)-(if o then 1/4 else 3/4)*x|≤ C*x*E (-c*Real.sqrt (L x)))→
  (let Z:=Classical.choose matrix_bound_exists
  ∃ A:ℕ,1000≤ A ∧ ∀ h l:ℕ,0< h→∀ S:Finset ℕ,(∀ p,p.Prime→p∣h→p∈S)→(∀ p,p.Prime→p∣l→p∈S)→
  ∀ W:ℝ,1≤ W→∀ᶠ y:ℝ in atTop,1≤ y→∀ t:ℝ,0< t→t≤1→∀ u:ℕ→ℕ→Prop,
  (∀ d q,u d q→(q.primeFactors.card:ℝ)≤100*L y ∧ ⌊(L (d*q:ℕ)+0)/t⌋∈Icc 0 ⌊100*y/t⌋)→
  let j:=J W y
  Z h l S W y u A ((E (4*j)*(2*E 150*Real.sqrt W)^j)^(2*⌊y⌋₊)+1))→
  ∃ (A:ℕ) (W:ℝ),1000≤ A ∧ 10≤ W ∧ ∀ (h l:ℕ) [NeZero l],0< h→
  ∃ C:ℝ,0< C ∧ ∀ᶠ y:ℝ in atTop,∀ X:ℝ,Real.exp (y^A)≤ X→∀ b:ℕ,
  let η:=Real.exp (-(J W y:ℝ))
  let r:=T h l b (h*l).primeFactors W y η X
  let u:=R h l b (h*l).primeFactors W y η X
  ‖u‖/r.2.1≤ C*η

theorem main : H1 → H2 → OMA.R_oeis_a349229_R1_H4_R1_H2_R1.H2 := fun h k b p => k b p (h b p)
end OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H2_R1
