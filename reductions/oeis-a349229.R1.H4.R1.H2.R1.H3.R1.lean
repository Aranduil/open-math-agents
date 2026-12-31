import OMAReductions.R_oeis_a349229_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
set_option maxHeartbeats 1200000 in
lemma shifted_exists : ∃ F : ℕ→Finset ℕ→ℝ→ℝ→(ℕ→ℕ→Prop)→(ℕ→ℕ→ℤ)→ℤ→ℝ,
  ∀ (h:ℕ) (E:Finset ℕ) (W L:ℝ) (u:ℕ→ℕ→Prop) (site:ℕ→ℕ→ℤ) (n:ℤ),
  ∀ (retainedPrimeDivisors : (∀ (S : Finset ℕ), Finset ℕ)), @retainedPrimeDivisors = (fun (S : Finset ℕ) => S.powerset.image (fun U => ∏ p ∈ U, p)) →
  ∀ (ModFivePrime : (∀ (one : Bool) (p : ℕ), Prop)), @ModFivePrime = (fun (one : Bool) (p : ℕ) => p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1) →
  ∀ (modFivePrimesUpTo : (∀ (one : Bool) (x : ℝ), Finset ℕ)), @modFivePrimesUpTo = (fun (one : Bool) (x : ℝ) => (Icc 0 ⌊x⌋₊).filter (ModFivePrime one)) →
  ∀ (deletedModFivePrimes : (∀ (E : Finset ℕ) (one : Bool) (x : ℝ), Finset ℕ)), @deletedModFivePrimes = (fun (E : Finset ℕ) (one : Bool) (x : ℝ) => modFivePrimesUpTo one x \ E) →
  ∀ (modFivePrimeBand : (∀ (E : Finset ℕ) (one : Bool) (a b : ℝ), Finset ℕ)), @modFivePrimeBand = (fun (E : Finset ℕ) (one : Bool) (a b : ℝ) => (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E)) →
  ∀ (primeSupplyEndpoint : (∀ (A W : ℝ) (i : ℕ), ℝ)), @primeSupplyEndpoint = (fun (A W : ℝ) (i : ℕ) => A * Real.exp (6 * W * i)) →
  ∀ (centeredPrimeSupply : (∀ (E : Finset ℕ) (A W : ℝ) (i : ℕ), Finset ℕ)), @centeredPrimeSupply = (fun (E : Finset ℕ) (A W : ℝ) (i : ℕ) => modFivePrimeBand E true (Real.exp (primeSupplyEndpoint A W i))
      (Real.exp (primeSupplyEndpoint A W (i + 1)))) →
  ∀ (paddingPrimeSupply : (∀ (E : Finset ℕ) (L : ℝ), Finset ℕ)), @paddingPrimeSupply = (fun (E : Finset ℕ) (L : ℝ) => deletedModFivePrimes E false (Real.exp L)) →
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
  ∀ (primeSupplyCount : (∀ (W L : ℝ), ℕ)), @primeSupplyCount = (fun (W L : ℝ) => ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊) →
  ∀ (primeTupleDivisors : (∀ {J : ℕ} (P : Fin J → Finset ℕ), Finset ℕ)), @primeTupleDivisors = (fun {J : ℕ} (P : Fin J → Finset ℕ) => univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val)) →
  ∀ (boundedPaddingDivisors : (∀ (Q : Finset ℕ) (M : ℕ), Finset ℕ)), @boundedPaddingDivisors = (fun (Q : Finset ℕ) (M : ℕ) => (retainedPrimeDivisors Q).filter (fun q => q.primeFactors.card ≤ M)) →
  ∀ (primeFamilyPairs : (∀ {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (M : ℕ) (eligible : ℕ → ℕ → Prop), Finset (ℕ × ℕ))), @primeFamilyPairs = (fun {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
      (M : ℕ) (eligible : ℕ → ℕ → Prop) => ((primeTupleDivisors P).product (boundedPaddingDivisors Q M)).filter
      (fun dq => eligible dq.1 dq.2)) →
  ∀ (centeredPrimeBands : (∀ (E : Finset ℕ) (A W : ℝ) (J : ℕ)
      (j : Fin J), Finset ℕ)), @centeredPrimeBands = (fun (E : Finset ℕ) (A W : ℝ) (J : ℕ)
      (j : Fin J) => centeredPrimeSupply E A W j.val) →
  ∀ (actualPaddingCoefficient : (∀ (q : ℕ), ℝ)), @actualPaddingCoefficient = (fun (q : ℕ) => (4 : ℝ) ^ q.primeFactors.card) →
  ∀ (positivePrimeWeight : (∀ (S : Finset ℕ) (n : ℤ), ℝ)), @positivePrimeWeight = (fun (S : Finset ℕ) (n : ℤ) => ∏ p ∈ S, ((if (p : ℤ) ∣ n then 1 else 0) + 1 / (p : ℝ))) →
  ∀ (canonicalPairPadding : (∀ (Q : Finset ℕ) (M : ℕ)
      (eligible : ℕ → ℕ → Prop) (d : ℕ), Finset ℕ)), @canonicalPairPadding = (fun (Q : Finset ℕ) (M : ℕ)
      (eligible : ℕ → ℕ → Prop) (d : ℕ) => (boundedPaddingDivisors Q M).filter (eligible d)) →
  F h E W L u site n = (fun (h:ℕ) (E:Finset ℕ) (W L:ℝ) (u:ℕ→ℕ→Prop) (site:ℕ→ℕ→ℤ) (n:ℤ) =>
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let Q := paddingPrimeSupply E L
    let M := ⌊100 * Real.log L⌋₊
    let S := primeFamilyPairs P Q M u
    ∑ d ∈ primeTupleDivisors P, ∑ q ∈ canonicalPairPadding Q M u d, actualPaddingCoefficient q *
      positivePrimeWeight d.primeFactors (n + site d q) *
        if (q : ℤ) ∣ n + site d q ∧
          ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ S) (n + site d q) then 1 else 0) h E W L u site n := by
  refine ⟨?_,?_⟩
  · exact (by
      have retainedPrimeDivisors : (∀ (S : Finset ℕ), Finset ℕ) := (fun (S : Finset ℕ) => S.powerset.image (fun U => ∏ p ∈ U, p))
      have ModFivePrime : (∀ (one : Bool) (p : ℕ), Prop) := (fun (one : Bool) (p : ℕ) => p.Prime ∧ if one then p % 5 = 1 else p % 5 ≠ 1)
      have modFivePrimesUpTo : (∀ (one : Bool) (x : ℝ), Finset ℕ) := (fun (one : Bool) (x : ℝ) => (Icc 0 ⌊x⌋₊).filter (ModFivePrime one))
      have deletedModFivePrimes : (∀ (E : Finset ℕ) (one : Bool) (x : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (one : Bool) (x : ℝ) => modFivePrimesUpTo one x \ E)
      have modFivePrimeBand : (∀ (E : Finset ℕ) (one : Bool) (a b : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (one : Bool) (a b : ℝ) => (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun p => ModFivePrime one p ∧ p ∉ E))
      have primeSupplyEndpoint : (∀ (A W : ℝ) (i : ℕ), ℝ) := (fun (A W : ℝ) (i : ℕ) => A * Real.exp (6 * W * i))
      have centeredPrimeSupply : (∀ (E : Finset ℕ) (A W : ℝ) (i : ℕ), Finset ℕ) := (fun (E : Finset ℕ) (A W : ℝ) (i : ℕ) => modFivePrimeBand E true (Real.exp (primeSupplyEndpoint A W i))
          (Real.exp (primeSupplyEndpoint A W (i + 1))))
      have paddingPrimeSupply : (∀ (E : Finset ℕ) (L : ℝ), Finset ℕ) := (fun (E : Finset ℕ) (L : ℝ) => deletedModFivePrimes E false (Real.exp L))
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
      have primeSupplyCount : (∀ (W L : ℝ), ℕ) := (fun (W L : ℝ) => ⌊((1 / 200 : ℝ) * Real.log L) / (6 * W)⌋₊)
      have primeTupleDivisors : (∀ {J : ℕ} (P : Fin J → Finset ℕ), Finset ℕ) := (fun {J : ℕ} (P : Fin J → Finset ℕ) => univ.image (fun x : (j : Fin J) → P j => ∏ j, (x j).val))
      have boundedPaddingDivisors : (∀ (Q : Finset ℕ) (M : ℕ), Finset ℕ) := (fun (Q : Finset ℕ) (M : ℕ) => (retainedPrimeDivisors Q).filter (fun q => q.primeFactors.card ≤ M))
      have primeFamilyPairs : (∀ {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
          (M : ℕ) (eligible : ℕ → ℕ → Prop), Finset (ℕ × ℕ)) := (fun {J : ℕ} (P : Fin J → Finset ℕ) (Q : Finset ℕ)
          (M : ℕ) (eligible : ℕ → ℕ → Prop) => ((primeTupleDivisors P).product (boundedPaddingDivisors Q M)).filter
          (fun dq => eligible dq.1 dq.2))
      have centeredPrimeBands : (∀ (E : Finset ℕ) (A W : ℝ) (J : ℕ)
          (j : Fin J), Finset ℕ) := (fun (E : Finset ℕ) (A W : ℝ) (J : ℕ)
          (j : Fin J) => centeredPrimeSupply E A W j.val)
      have actualPaddingCoefficient : (∀ (q : ℕ), ℝ) := (fun (q : ℕ) => (4 : ℝ) ^ q.primeFactors.card)
      have positivePrimeWeight : (∀ (S : Finset ℕ) (n : ℤ), ℝ) := (fun (S : Finset ℕ) (n : ℤ) => ∏ p ∈ S, ((if (p : ℤ) ∣ n then 1 else 0) + 1 / (p : ℝ)))
      have canonicalPairPadding : (∀ (Q : Finset ℕ) (M : ℕ)
          (eligible : ℕ → ℕ → Prop) (d : ℕ), Finset ℕ) := (fun (Q : Finset ℕ) (M : ℕ)
          (eligible : ℕ → ℕ → Prop) (d : ℕ) => (boundedPaddingDivisors Q M).filter (eligible d))
      exact fun (h:ℕ) (E:Finset ℕ) (W L:ℝ) (u:ℕ→ℕ→Prop) (site:ℕ→ℕ→ℤ) (n:ℤ) =>
        let J := primeSupplyCount W L
        let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
        let Q := paddingPrimeSupply E L
        let M := ⌊100 * Real.log L⌋₊
        let S := primeFamilyPairs P Q M u
        ∑ d ∈ primeTupleDivisors P, ∑ q ∈ canonicalPairPadding Q M u d, actualPaddingCoefficient q *
          positivePrimeWeight d.primeFactors (n + site d q) *
            if (q : ℤ) ∣ n + site d q ∧
              ProhibitedSite h ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ S) (n + site d q) then 1 else 0
    )
  · intro h E W L u site n
    intro retainedPrimeDivisors h_retainedPrimeDivisors
    subst retainedPrimeDivisors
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
    intro primeSupplyCount h_primeSupplyCount
    subst primeSupplyCount
    intro primeTupleDivisors h_primeTupleDivisors
    subst primeTupleDivisors
    intro boundedPaddingDivisors h_boundedPaddingDivisors
    subst boundedPaddingDivisors
    intro primeFamilyPairs h_primeFamilyPairs
    subst primeFamilyPairs
    intro centeredPrimeBands h_centeredPrimeBands
    subst centeredPrimeBands
    intro actualPaddingCoefficient h_actualPaddingCoefficient
    subst actualPaddingCoefficient
    intro positivePrimeWeight h_positivePrimeWeight
    subst positivePrimeWeight
    intro canonicalPairPadding h_canonicalPairPadding
    subst canonicalPairPadding
    rfl

def H1 : Prop :=
  let L:=Real.log
  let E:=Real.exp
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
  let Z:=Classical.choose shifted_exists
  ∃ A:ℕ,1000≤ A ∧ ∀ (h:ℕ) (S:Finset ℕ),(∀ p,p.Prime→p∣h→p∈S)→
  ∀ W C:ℝ,10≤ W→0≤ C→∀ᶠ y:ℝ in atTop,1≤ y→∀ t:ℝ,0< t→t≤1→
  ∀ (B:Finset ℤ) (u:ℤ→ℕ→ℕ→Prop),(∀ j∈B,∀ d q,u j d q→
  (q.primeFactors.card:ℝ)≤100*L y ∧ ⌊(L (d*q:ℕ)+0)/t⌋∈Icc 0 ⌊100*y/t⌋)→
  (B.card:ℝ)≤ E (C*L y)→∀ (s:ℤ→ℕ→ℕ→ℤ) (a N:ℤ→ℕ),(∀ j∈B,E (y^A/2)≤ N j)→
  (∑ j∈B,(∑ x:Fin (N j),Z h S W y (u j) (s j) ((a j:ℤ)+x.val))/Fintype.card (Fin (N j)))≤
  E (-y^(9/10:ℝ))+B.card*E (101*y)*E (-y^9)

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
  (let Z:=Classical.choose shifted_exists
  ∃ A:ℕ,1000≤ A ∧ ∀ (h:ℕ) (S:Finset ℕ),(∀ p,p.Prime→p∣h→p∈S)→
  ∀ W C:ℝ,10≤ W→0≤ C→∀ᶠ y:ℝ in atTop,1≤ y→∀ t:ℝ,0< t→t≤1→
  ∀ (B:Finset ℤ) (u:ℤ→ℕ→ℕ→Prop),(∀ j∈B,∀ d q,u j d q→
  (q.primeFactors.card:ℝ)≤100*L y ∧ ⌊(L (d*q:ℕ)+0)/t⌋∈Icc 0 ⌊100*y/t⌋)→
  (B.card:ℝ)≤ E (C*L y)→∀ (s:ℤ→ℕ→ℕ→ℤ) (a N:ℤ→ℕ),(∀ j∈B,E (y^A/2)≤ N j)→
  (∑ j∈B,(∑ x:Fin (N j),Z h S W y (u j) (s j) ((a j:ℤ)+x.val))/Fintype.card (Fin (N j)))≤
  E (-y^(9/10:ℝ))+B.card*E (101*y)*E (-y^9))→
  ∃ A:ℕ,1000≤ A ∧ ∀ W:ℝ,10≤ W→∀ (h l:ℕ) [NeZero l],0< h→
  ∃ C:ℝ,0< C ∧ ∀ᶠ y:ℝ in atTop,∀ X:ℝ,Real.exp (y^A)≤ X→∀ b:ℕ,
  let η:=Real.exp (-(J W y:ℝ))
  let r:=T h l b (h*l).primeFactors W y η X
  let u:=R h l b (h*l).primeFactors W y η X
  0< r.2.1 ∧ 0≤ r.2.2 ∧ r.2.2/2≤ r.2.1 ∧ ‖r.1-u‖/r.2.1≤ C*η

theorem main : H1 → H2 → OMA.R_oeis_a349229_R1_H4_R1_H2_R1.H3 := fun h k b p => k b p (h b p)
end OMA.R_oeis_a349229_R1_H4_R1_H2_R1_H3_R1
