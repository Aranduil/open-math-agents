import OMAReductions.R_oeis_a349229_R1
import Mathlib

namespace OMA.R_oeis_a349229_R1_H4_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
set_option maxHeartbeats 1200000 in
lemma binData_exists : ∃ F : ℕ → ℕ → ℕ → Finset ℕ → ℝ → ℝ → ℝ → ℝ → ℂ × ℝ × ℝ,
  ∀ (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ),
  ∀ (liouville : (∀ (n : ℕ), ℂ)), @liouville = (fun (n : ℕ) => (ArithmeticFunction.liouville n : ℂ)) →
  ∀ (retainedPrimeDivisors : (∀ (S : Finset ℕ), Finset ℕ)), @retainedPrimeDivisors = (fun (S : Finset ℕ) => S.powerset.image (fun U => ∏ p ∈ U, p)) →
  ∀ (positivePrefix : (∀ (u : ℕ → ℂ) (Y : ℕ), ℂ)), @positivePrefix = (fun (u : ℕ → ℂ) (Y : ℕ) => ∑ v ∈ Finset.range Y, u (v + 1)) →
  ∀ (ModFivePrime : (∀ (one : Bool) (p : ℕ), Prop)), @ModFivePrime = (fun (one : Bool) (p : ℕ) => p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1) →
  ∀ (modFivePrimesUpTo : (∀ (one : Bool) (x : ℝ), Finset ℕ)), @modFivePrimesUpTo = (fun (one : Bool) (x : ℝ) => (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)) →
  ∀ (deletedModFivePrimes : (∀ (E : Finset ℕ) (one : Bool) (x : ℝ), Finset ℕ)), @deletedModFivePrimes = (fun (E : Finset ℕ) (one : Bool) (x : ℝ) => modFivePrimesUpTo one x \ E) →
  ∀ (modFivePrimeBand : (∀ (E : Finset ℕ) (one : Bool) (a b : ℝ), Finset ℕ)), @modFivePrimeBand = (fun (E : Finset ℕ) (one : Bool) (a b : ℝ) => (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)) →
  ∀ (primeSupplyEndpoint : (∀ (A W : ℝ) (i : ℕ), ℝ)), @primeSupplyEndpoint = (fun (A W : ℝ) (i : ℕ) => A * Real.exp (6 * W * i)) →
  ∀ (centeredPrimeSupply : (∀ (E : Finset ℕ) (A W : ℝ) (i : ℕ), Finset ℕ)), @centeredPrimeSupply = (fun (E : Finset ℕ) (A W : ℝ) (i : ℕ) => modFivePrimeBand E true (Real.exp (primeSupplyEndpoint A W i))
      (Real.exp (primeSupplyEndpoint A W (i + 1)))) →
  ∀ (paddingPrimeSupply : (∀ (E : Finset ℕ) (L : ℝ), Finset ℕ)), @paddingPrimeSupply = (fun (E : Finset ℕ) (L : ℝ) => deletedModFivePrimes E false (Real.exp L)) →
  ∀ (paddingTiltNormalizer : (∀ (Q : Finset ℕ), ℝ)), @paddingTiltNormalizer = (fun (Q : Finset ℕ) => ∏ p : Q, (1 + 4 / (p : ℝ))) →
  ∀ (primeHarmonicMass : (∀ (P : Finset ℕ), ℝ)), @primeHarmonicMass = (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹) →
  ∀ (paddingBinIndices : (∀ (L η : ℝ), Finset ℤ)), @paddingBinIndices = (fun (L η : ℝ) => Icc 0 ⌊100 * L / η⌋) →
  ∀ (totalPaddingBinMass : (∀ (D Q : Finset ℕ) (L η : ℝ), ℝ)), @totalPaddingBinMass = (fun (D Q : Finset ℕ) (L η : ℝ) => ∑ j ∈ paddingBinIndices L η, ∑ d ∈ D, ∑ q ∈ retainedPrimeDivisors Q,
      if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
          (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
          Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
      then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0) →
  ∀ (primeSupplyCount : (∀ (W L : ℝ), ℕ)), @primeSupplyCount = (fun (W L : ℝ) => ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊) →
  ∀ (centeredTuple : (∀ (P : Finset ℕ) (n : ℤ), ℝ)), @centeredTuple = (fun (P : Finset ℕ) (n : ℤ) => ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹)) →
  ∀ (primeTupleDivisors : (∀ {J : ℕ} (P : Fin J → Finset ℕ), Finset ℕ)), @primeTupleDivisors = (fun {J : ℕ} (P : Fin J → Finset ℕ) => univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)) →
  ∀ (boundedPaddingDivisors : (∀ (Q : Finset ℕ) (M : ℕ), Finset ℕ)), @boundedPaddingDivisors = (fun (Q : Finset ℕ) (M : ℕ) => (retainedPrimeDivisors Q).filter (fun q => q.primeFactors.card ≤ M)) →
  ∀ (centeredPrimeBands : (∀ (E : Finset ℕ) (A W : ℝ) (J : ℕ)
      (j : Fin J), Finset ℕ)), @centeredPrimeBands = (fun (E : Finset ℕ) (A W : ℝ) (J : ℕ)
      (j : Fin J) => centeredPrimeSupply E A W j.val) →
  ∀ (actualPaddingCoefficient : (∀ (q : ℕ), ℝ)), @actualPaddingCoefficient = (fun (q : ℕ) => (4 : ℝ) ^ q.primeFactors.card) →
  ∀ (actualPaddingBin : (∀ (η c : ℝ) (j : ℤ) (q : ℕ), Prop)), @actualPaddingBin = (fun (η c : ℝ) (j : ℤ) (q : ℕ) => (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η) →
  ∀ (numericalBinEligible : (∀ (L η : ℝ) (j : ℤ) (d q : ℕ), Prop)), @numericalBinEligible = (fun (L η : ℝ) (j : ℤ) (d q : ℕ) => 0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
      actualPaddingBin η (Real.log d) j q) →
  ∀ (integerLiouville : (∀ (n : ℤ), ℂ)), @integerLiouville = (fun (n : ℤ) => liouville n.toNat) →
  ∀ (progressionEdgeGate : (∀ (h l b d : ℕ) (n m : ℤ), Prop)), @progressionEdgeGate = (fun (h l b d : ℕ) (n m : ℤ) => ∃ q : ℕ,
      (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
      (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ))) →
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
  F h l b E W L η X = (fun (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ) =>
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let Q := paddingPrimeSupply E L
    (∑ j ∈ paddingBinIndices L η, canonicalRawBin h l b E W L η X j,
     totalPaddingBinMass (primeTupleDivisors P) Q L η,
     paddingTiltNormalizer Q * ∏ i, primeHarmonicMass (P i))) h l b E W L η X := by
  refine ⟨?_,?_⟩
  · exact (by
      have liouville : (∀ (n : ℕ), ℂ) := (fun (n : ℕ) => (ArithmeticFunction.liouville n : ℂ))
      have retainedPrimeDivisors : (∀ (S : Finset ℕ), Finset ℕ) := (fun (S : Finset ℕ) => S.powerset.image (fun U => ∏ p ∈ U, p))
      have positivePrefix : (∀ (u : ℕ → ℂ) (Y : ℕ), ℂ) := (fun (u : ℕ → ℂ) (Y : ℕ) => ∑ v ∈ Finset.range Y, u (v + 1))
      have ModFivePrime : (∀ (one : Bool) (p : ℕ), Prop) := (fun (one : Bool) (p : ℕ) => p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1)
      have modFivePrimesUpTo : (∀ (one : Bool) (x : ℝ), Finset ℕ) := (fun (one : Bool) (x : ℝ) => (Icc 0 ⌊x⌋₊).filter (ModFivePrime one))
      have deletedModFivePrimes : (∀ (E : Finset ℕ) (one : Bool) (x : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (one : Bool) (x : ℝ) => modFivePrimesUpTo one x \ E)
      have modFivePrimeBand : (∀ (E : Finset ℕ) (one : Bool) (a b : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (one : Bool) (a b : ℝ) => (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E))
      have primeSupplyEndpoint : (∀ (A W : ℝ) (i : ℕ), ℝ) := (fun (A W : ℝ) (i : ℕ) => A * Real.exp (6 * W * i))
      have centeredPrimeSupply : (∀ (E : Finset ℕ) (A W : ℝ) (i : ℕ), Finset ℕ) := (fun (E : Finset ℕ) (A W : ℝ) (i : ℕ) => modFivePrimeBand E true (Real.exp (primeSupplyEndpoint A W i))
          (Real.exp (primeSupplyEndpoint A W (i + 1))))
      have paddingPrimeSupply : (∀ (E : Finset ℕ) (L : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (L : ℝ) => deletedModFivePrimes E false (Real.exp L))
      have paddingTiltNormalizer : (∀ (Q : Finset ℕ), ℝ) := (fun (Q : Finset ℕ) => ∏ p : Q, (1 + 4 / (p : ℝ)))
      have primeHarmonicMass : (∀ (P : Finset ℕ), ℝ) := (fun (P : Finset ℕ) => ∑ p : P, (p.val : ℝ)⁻¹)
      have paddingBinIndices : (∀ (L η : ℝ), Finset ℤ) := (fun (L η : ℝ) => Icc 0 ⌊100 * L / η⌋)
      have totalPaddingBinMass : (∀ (D Q : Finset ℕ) (L η : ℝ), ℝ) := (fun (D Q : Finset ℕ) (L η : ℝ) => ∑ j ∈ paddingBinIndices L η, ∑ d ∈ D, ∑ q ∈ retainedPrimeDivisors Q,
          if (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
              (j : ℝ) * η ≤ Real.log (d * q : ℕ) ∧
              Real.log (d * q : ℕ) < ((j : ℝ) + 1) * η
          then (4 : ℝ) ^ q.primeFactors.card / (d * q : ℕ) else 0)
      have primeSupplyCount : (∀ (W L : ℝ), ℕ) := (fun (W L : ℝ) => ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊)
      have centeredTuple : (∀ (P : Finset ℕ) (n : ℤ), ℝ) := (fun (P : Finset ℕ) (n : ℤ) => ∏ p ∈ P, ((if (p : ℤ) ∣ n then 1 else 0) - (p : ℝ)⁻¹))
      have primeTupleDivisors : (∀ {J : ℕ} (P : Fin J → Finset ℕ), Finset ℕ) := (fun {J : ℕ} (P : Fin J → Finset ℕ) => univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val))
      have boundedPaddingDivisors : (∀ (Q : Finset ℕ) (M : ℕ), Finset ℕ) := (fun (Q : Finset ℕ) (M : ℕ) => (retainedPrimeDivisors Q).filter (fun q => q.primeFactors.card ≤ M))
      have centeredPrimeBands : (∀ (E : Finset ℕ) (A W : ℝ) (J : ℕ)
          (j : Fin J), Finset ℕ) := (fun (E : Finset ℕ) (A W : ℝ) (J : ℕ)
          (j : Fin J) => centeredPrimeSupply E A W j.val)
      have actualPaddingCoefficient : (∀ (q : ℕ), ℝ) := (fun (q : ℕ) => (4 : ℝ) ^ q.primeFactors.card)
      have actualPaddingBin : (∀ (η c : ℝ) (j : ℤ) (q : ℕ), Prop) := (fun (η c : ℝ) (j : ℤ) (q : ℕ) => (j : ℝ) * η ≤ Real.log q + c ∧ Real.log q + c < ((j : ℝ) + 1) * η)
      have numericalBinEligible : (∀ (L η : ℝ) (j : ℤ) (d q : ℕ), Prop) := (fun (L η : ℝ) (j : ℤ) (d q : ℕ) => 0 < d ∧ 0 < q ∧ (q.primeFactors.card : ℝ) ≤ 100 * Real.log L ∧
          actualPaddingBin η (Real.log d) j q)
      have integerLiouville : (∀ (n : ℤ), ℂ) := (fun (n : ℤ) => liouville n.toNat)
      have progressionEdgeGate : (∀ (h l b d : ℕ) (n m : ℤ), Prop) := (fun (h l b d : ℕ) (n m : ℤ) => ∃ q : ℕ,
          (m = n + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) n (b * q * d : ℕ)) ∨
          (n = m + (h * q * d : ℕ) ∧ Int.ModEq (l : ℤ) m (b * q * d : ℕ)))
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
      exact fun (h l b:ℕ) (E:Finset ℕ) (W L η X:ℝ) =>
        let J := primeSupplyCount W L
        let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
        let Q := paddingPrimeSupply E L
        (∑ j ∈ paddingBinIndices L η, canonicalRawBin h l b E W L η X j,
         totalPaddingBinMass (primeTupleDivisors P) Q L η,
         paddingTiltNormalizer Q * ∏ i, primeHarmonicMass (P i))
    )
  · intro h l b E W L η X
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
    intro primeTupleDivisors h_primeTupleDivisors
    subst primeTupleDivisors
    intro boundedPaddingDivisors h_boundedPaddingDivisors
    subst boundedPaddingDivisors
    intro centeredPrimeBands h_centeredPrimeBands
    subst centeredPrimeBands
    intro actualPaddingCoefficient h_actualPaddingCoefficient
    subst actualPaddingCoefficient
    intro actualPaddingBin h_actualPaddingBin
    subst actualPaddingBin
    intro numericalBinEligible h_numericalBinEligible
    subst numericalBinEligible
    intro integerLiouville h_integerLiouville
    subst integerLiouville
    intro progressionEdgeGate h_progressionEdgeGate
    subst progressionEdgeGate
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
  let d (f:ℕ→ℂ) (X q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ):=
    ∑ p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Complex.exp ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  let B (f:ℕ→ℂ):=(∀ m n:ℕ,0< m→0< n→m.Coprime n→f (m*n)=f m*f n)
  let A (f:ℕ→ℂ):=∀ n:ℕ,0< n→‖f n‖≤1
  let D (f:ℕ→ℂ) (X H:ℕ) (M:ℝ):=∀ q:ℕ,0< q→(q:ℝ)≤ min ((L X)^(1/125:ℝ)) ((L H)^5)→
    ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→M≤ d f X q χ t
  let I (f:ℕ→ℂ) (X H:ℕ) (a:ℝ):=∫ y in (0:ℝ)..X,‖∑ n∈Icc (⌊y⌋₊+1) ⌊y+H⌋₊,f n*Complex.exp ((2*Real.pi*a*n:ℝ)*Complex.I)‖
  let R (X H:ℕ):=L (L H)/L H+(L X)^(-1/700:ℝ)
  let J (W y:ℝ):=⌊(1/200*Real.log y)/(6*W)⌋₊
  let T:=Classical.choose binData_exists
  (∃ K:ℝ,0≤ K ∧ ∀ᶠ X:ℕ in atTop,∀ q:ℕ,0< q→(q:ℝ)≤(L X)^(1/125:ℝ)→
  ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→ (1/10:ℝ)*L (L X)-K≤ d (fun n=> ArithmeticFunction.liouville n) X q χ t)→(∃ C:ℝ,0< C ∧ ∀ X H:ℕ,10≤ H→H≤ X→∀ f:ℕ→ℂ,B f→A f→∀ M:ℝ,D f X H M→∀ a:ℝ,
  I f X H a≤ C*H*X*(E (-M/20)+R X H))→(∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ (o:Bool) (x:ℝ),2≤ x→
  |(∑ p∈Icc 0 ⌊x⌋₊,@ite ℝ (p.Prime ∧ (if o then p%5=1 else p%5≠1)) (Classical.propDecidable _) (L p) 0)-(if o then 1/4 else 3/4)*x|≤ C*x*E (-c*Real.sqrt (L x)))→
  ∀ h:ℕ,0< h→∀ (l:ℕ) [NeZero l] (S:Finset ℕ),(∀ p,p.Prime→p∣l→p∈S)→∀ W:ℝ,1≤ W→
  ∃ C:ℝ,0< C ∧ ∀ᶠ y:ℝ in atTop,1≤ y→∀ X:ℝ,Real.exp (y^(1000:ℝ))≤ X→
  ∀ η:ℝ,0<η→η< Real.log 2→∀ b:ℕ,
  let r:=T h l b S W y η X
  let f:=(∑ v ∈ range ⌊X⌋₊, (if ((v+1:ℕ):ZMod l)=(b:ZMod l) then (ArithmeticFunction.liouville (v+1):ℂ) else 0)*ArithmeticFunction.liouville (v+1+h))/(X:ℂ)
  ‖r.1-(r.2.1:ℂ)*f‖≤ C*η⁻¹*2^(J W y)*y^(-1/20:ℝ)*r.2.2+r.2.1*(2*η+1/X)

def H2 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let J (W y:ℝ):=⌊(1/200*Real.log y)/(6*W)⌋₊
  let T:=Classical.choose binData_exists
  (∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ (o:Bool) (x:ℝ),2≤ x→
  |(∑ p∈Icc 0 ⌊x⌋₊,@ite ℝ (p.Prime ∧ (if o then p%5=1 else p%5≠1)) (Classical.propDecidable _) (L p) 0)-(if o then 1/4 else 3/4)*x|≤ C*x*E (-c*Real.sqrt (L x)))→
  ∃ (A:ℕ) (W:ℝ),1000≤ A ∧ 10≤ W ∧ ∀ (h l:ℕ) [NeZero l],0< h→
  ∃ C:ℝ,0< C ∧ ∀ᶠ y:ℝ in atTop,∀ X:ℝ,Real.exp (y^A)≤ X→∀ b:ℕ,
  let η:=Real.exp (-(J W y:ℝ))
  let r:=T h l b (h*l).primeFactors W y η X
  0< r.2.1 ∧ 0≤ r.2.2 ∧ r.2.2/2≤ r.2.1 ∧ ‖r.1‖/r.2.1≤ C*η

def H3 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let J (W y:ℝ):=⌊(1/200*Real.log y)/(6*W)⌋₊
  let T:=Classical.choose binData_exists
  (∀ h:ℕ,0< h→∀ (l:ℕ) [NeZero l] (S:Finset ℕ),(∀ p,p.Prime→p∣l→p∈S)→∀ W:ℝ,1≤ W→
  ∃ C:ℝ,0< C ∧ ∀ᶠ y:ℝ in atTop,1≤ y→∀ X:ℝ,Real.exp (y^(1000:ℝ))≤ X→
  ∀ η:ℝ,0<η→η< Real.log 2→∀ b:ℕ,
  let r:=T h l b S W y η X
  let f:=(∑ v ∈ range ⌊X⌋₊, (if ((v+1:ℕ):ZMod l)=(b:ZMod l) then (ArithmeticFunction.liouville (v+1):ℂ) else 0)*ArithmeticFunction.liouville (v+1+h))/(X:ℂ)
  ‖r.1-(r.2.1:ℂ)*f‖≤ C*η⁻¹*2^(J W y)*y^(-1/20:ℝ)*r.2.2+r.2.1*(2*η+1/X))→(∃ (A:ℕ) (W:ℝ),1000≤ A ∧ 10≤ W ∧ ∀ (h l:ℕ) [NeZero l],0< h→
  ∃ C:ℝ,0< C ∧ ∀ᶠ y:ℝ in atTop,∀ X:ℝ,Real.exp (y^A)≤ X→∀ b:ℕ,
  let η:=Real.exp (-(J W y:ℝ))
  let r:=T h l b (h*l).primeFactors W y η X
  0< r.2.1 ∧ 0≤ r.2.2 ∧ r.2.2/2≤ r.2.1 ∧ ‖r.1‖/r.2.1≤ C*η)→
  ∃ c:ℝ,0< c ∧ ∀ a₁ a₂ b₁ b₂:ℕ,0< a₁→0< a₂→a₁*b₂≠a₂*b₁→∃ C:ℝ,0< C ∧ ∀ X:ℝ,3≤ X→
  ‖∑ k ∈ Icc 1 ⌊X⌋₊,(ArithmeticFunction.liouville (a₁*k+b₁):ℂ)*ArithmeticFunction.liouville (a₂*k+b₂)‖≤ C*X/(L X)^c

theorem main : H1 → H2 → H3 → OMA.R_oeis_a349229_R1.H4 := fun h k assemble dist mrt theta => assemble (h dist mrt theta) (k theta)
end OMA.R_oeis_a349229_R1_H4_R1
