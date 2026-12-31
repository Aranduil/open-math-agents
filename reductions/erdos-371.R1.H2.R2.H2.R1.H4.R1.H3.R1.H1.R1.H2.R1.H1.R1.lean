import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
open Filter Topology Finset
open ArithmeticFunction (cardFactors)
open scoped Classical ComplexConjugate BigOperators SchwartzMap ArithmeticFunction.Moebius
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
改编自 OpenAI/math 的 JointDickman。分离周期模型的主弧估计和有界区间的粗粒化比较。
-/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem arcBox : ∃ f : ℝ → ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → 𝓢(ℝ,ℝ) → ℕ → (B j : ℕ) → [NeZero j] →
      ℕ → ℝ → Finset ℤ → (ℤ → ℝ) → ((((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p) → Bool) → ℝ) → ((((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p) → Bool) → ℝ) → ℝ,
    f = (
      let largePrimeSet (N y : ℝ) : Finset ℕ :=
        (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p : ℝ))
      let bernoulliSubsetMass {α : Type} [DecidableEq α]
          (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
        (∏ p ∈ S, q p) * ∏ p ∈ P \ S, (1 - q p)
      let finiteProductMass {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
          (a : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, a i (x i)
      let bernoulliBitMass (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q
      let auxiliaryCutoff (B : ℕ) : ℕ := B ^ 1000
      let auxiliaryUpper (B : ℕ) : ℝ := Real.exp (4 * (B : ℝ))
      let auxiliaryPrimes (B : ℕ) : Finset ℕ :=
        largePrimeSet (auxiliaryUpper B) (auxiliaryCutoff B)
      let finiteChannel {Ω A : Type} [Fintype Ω] (w : Ω → ℝ) (ν : A → ℝ) (p : Ω → A → ℝ)
          (f : Ω → ℝ) (a : A) : ℝ := (∑ s, w s * p s a * f s) / ν a
      let fairRetentionBitMass (hit retained : Bool) : ℝ :=
        if hit then bernoulliBitMass (1 / 2) retained else if retained then 0 else 1
      let bernoulliSiteMass {ι : Type} [Fintype ι] [DecidableEq ι]
          (q : ι → ℝ) (x : ι → Bool) : ℝ := finiteProductMass (fun i => bernoulliBitMass (q i)) x
      let fairRetentionMass {ι : Type} [Fintype ι] [DecidableEq ι]
          (x y : ι → Bool) : ℝ := finiteProductMass (fun i => fairRetentionBitMass (x i)) y
      let retainedPrimeProduct (Q : Finset ℕ) (y : Q → Bool) : ℕ :=
        ∏ p, if y p then p.val else 1
      let optionCellMass {E A : Type} [Fintype E] [DecidableEq A] (v : E → ℝ) (cell : E → Option A) (a : A) : ℝ :=
        ∑ e, if cell e = some a then v e else 0
      let finiteResidueAverage {R : Type} [Fintype R] (f : R → ℝ) : ℝ :=
        (∑ r, f r) / Fintype.card R
      let fullPrimeMass (Q : Finset ℕ) : (Q → Bool) → ℝ :=
        bernoulliSiteMass (fun p : Q => 1 / (p.val : ℝ))
      let logResidueCell {D : Type} (B q : ℕ) (lower upper : D → ℝ)
          (n : ℕ) : Option (D × (ZMod q)ˣ) :=
        if hn : n.Coprime q then
          if hi : ∃ d, Real.log n / B ∈ Set.Ioc (lower d) (upper d) then
            some (hi.choose, ZMod.unitOfCoprime n hn)
          else none
        else none
      let subsetRetentionMass {α : Type} [DecidableEq α]
          (S T : Finset α) : ℝ := if T ⊆ S then (1 / 2 : ℝ)^S.card else 0
      let additivePhase (x : ℝ) : ℂ :=
        Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
      let finiteAdditiveSum (s : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℂ :=
        ∑ n ∈ s, c n*additivePhase ((n : ℝ)*θ)
      let positiveDenominators (N : ℕ) : Finset ℕ+ :=
        (range (N+1)).subtype (fun n => 0 < n)
      let splitProductMass (P S : Finset ℕ) (n : ℕ) : ℝ :=
        ∑ A ∈ P.powerset, subsetRetentionMass S A*(if (∏ p ∈ A, p) = n then 1 else 0)
      let signedSplitProductMass (P : Finset ℕ) (g : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
        ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S * g S *
          splitProductMass P S n
      let endpointFourierSum (B : ℕ) (a b X : ℝ)
          (g : Finset ℕ → ℝ) (w : ℝ → ℝ) (θ : ℝ) : ℂ :=
        finiteAdditiveSum (Ioc ⌊a*X⌋₊ ⌊b*X⌋₊)
          (fun n => (signedSplitProductMass (auxiliaryPrimes B) g n*w (n/X) : ℝ)) θ
      let testFourierTransform (w : ℝ → ℝ) (ξ : ℝ) : ℂ :=
        ∫ s : ℝ, (w s : ℂ)*additivePhase (-ξ*s)
      let fullSmallMajorArcModel (B j : ℕ) [NeZero j] (X : ℝ) (Q : ℕ)
          (F W : ℝ → ℂ) (a : ℕ+ → ℂ) : ℂ :=
        (1/(j : ℂ))*∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
          ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then a q*
            ∫ ξ : ℝ, F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ
          else 0 else 0
      let partialFairPrimeTransition {A : Type} [DecidableEq A]
          (Q : Finset ℕ) (cell : ℕ → Option A) (x : Q → Bool) (a : A) : ℝ :=
        optionCellMass (fairRetentionMass x) (fun y => cell (retainedPrimeProduct Q y)) a
      let channelFineCount (m₁ B : ℕ) : ℕ :=
        m₁ * ⌈((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m₁⌉₊
      let channelMesh (n : ℕ) : ℝ := (5 / 2 : ℝ) / n
      let channelLower (n : ℕ) (i : Fin n) : ℝ :=
        1 / 2 + (i.val : ℝ) * channelMesh n
      let channelUpper (n : ℕ) (i : Fin n) : ℝ :=
        1 / 2 + ((i.val : ℝ) + 1) * channelMesh n
      let subsetSiteTest (P : Finset ℕ) (g : (P → Bool) → ℝ)
          (S : Finset ℕ) : ℝ := g (fun p => decide (p.val ∈ S))
      let channelBlockCount (m B : ℕ) : ℕ :=
        ⌈((5 / 2 : ℝ) * (B : ℝ) ^ (11 / 10 : ℝ)) / m⌉₊
      let groupedLower (m k : ℕ) (a : Fin m × Fin k) : ℝ :=
        channelLower (m * k) (finProdFinEquiv a)
      let groupedUpper (m k : ℕ) (a : Fin m × Fin k) : ℝ :=
        channelUpper (m * k) (finProdFinEquiv a)
      let histogramWindowCells (n : ℕ) (l u : ℝ) : Finset (Fin n) :=
        univ.filter (fun i => channelLower n i ≤ u ∧ l ≤ channelUpper n i)
      let trivialResidueEquiv (A : Type) : A × (ZMod 1)ˣ ≃ A := {
        toFun := Prod.fst
        invFun a := (a, 1)
        left_inv a := by cases a with | mk a r => exact Prod.ext rfl (Subsingleton.elim _ _)
        right_inv _ := rfl }
      let logarithmicCell {A : Type} [DecidableEq A]
          (B : ℕ) (lower upper : A → ℝ) (n : ℕ) : Option A :=
        (logResidueCell B 1 lower upper n).map (trivialResidueEquiv A)
      let groupedManuscriptChannel (m B : ℕ)
          (f : (auxiliaryPrimes B → Bool) → ℝ) :
          Fin m × Fin (channelBlockCount m B) → ℝ :=
        finiteChannel (fullPrimeMass (auxiliaryPrimes B)) (fun _ => channelMesh (channelFineCount m B))
          (partialFairPrimeTransition (auxiliaryPrimes B)
            (logarithmicCell B (groupedLower m (channelBlockCount m B))
              (groupedUpper m (channelBlockCount m B)))) f
      let coarseGroupAverage {D R : Type} [Fintype R]
          (u : D × R → ℝ) (a : D × R) : ℝ := finiteResidueAverage (fun r => u (a.1,r))
      let geometricHistogramWindow (m B : ℕ) (t L U : ℝ) (k : ℤ) :
          Finset (Fin (channelFineCount m B)) :=
        histogramWindowCells (channelFineCount m B) (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)
      let singularSeriesCoefficient (j q : ℕ) : ℝ :=
        if q.Coprime j then (μ q : ℝ)/(q.totient : ℝ)^2 else 0
      let singularSeries (j : ℕ) : ℝ :=
        (j : ℝ)/j.totient * ∑' q, singularSeriesCoefficient j q
      let channelIndexEquiv (m B : ℕ) :
          Fin m × Fin (channelBlockCount m B) ≃ Fin (channelFineCount m B) := finProdFinEquiv
      let cellMassBilinear (m B : ℕ)
          (u v : Fin (channelFineCount m B) → ℝ)
          (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) : ℝ :=
        ∑ i, ∑ k, u i*v k*K i k
      let coarseLogMass (m B : ℕ)
          (g : (auxiliaryPrimes B → Bool) → ℝ) (i : Fin (channelFineCount m B)) : ℝ :=
        channelMesh (channelFineCount m B)*
          coarseGroupAverage (groupedManuscriptChannel m B g) ((channelIndexEquiv m B).symm i)
      let geometricWindowKernel (m B : ℕ) (t L U : ℝ) (S : Finset ℤ)
          (V : ℤ → Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
          (i j : Fin (channelFineCount m B)) : ℝ :=
        (B : ℝ)*∑ k ∈ S, if i ∈ geometricHistogramWindow m B t L U k ∧
          j ∈ geometricHistogramWindow m B t L U k then V k i j else 0
      let endpointSpatialWeight (m B : ℕ) (t β : ℝ) (d : ℤ → ℝ)
          (w₁ w₂ w : ℝ → ℝ) (k : ℤ) (i j : Fin (channelFineCount m B)) : ℝ :=
        let zi := Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/Real.exp ((k : ℝ)*t)
        let zj := Real.exp ((B : ℝ)*channelLower (channelFineCount m B) j)/Real.exp ((k : ℝ)*t)
        d k*w₁ zi*w₂ zj*w (β*zi-β*zj)
      let geometricFullArcSum (B j Q : ℕ) [NeZero j]
          (a b T t : ℝ) (S : Finset ℤ) (d : ℤ → ℝ)
          (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
        (B : ℂ)*∑ k ∈ S,
          fullSmallMajorArcModel B j (Real.exp ((k : ℝ)*t)/T) Q
            (fun θ => endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
              endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ))
            (fun ξ => (d k : ℂ)*testFourierTransform w ξ) (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))
      fun (a b t : ℝ) (x y : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (m B j : ℕ) [NeZero j] (Q : ℕ)
          (T : ℝ) (S : Finset ℤ) (r : ℤ → ℝ) (g p : (auxiliaryPrimes B → Bool) → ℝ) =>
        let K := geometricWindowKernel m B t (Real.log a) (Real.log b) S
          (endpointSpatialWeight m B t (T/j) r x y w)
        T*‖geometricFullArcSum B j Q a b T t S r g p x y w-
          ((singularSeries j : ℂ)/j)*(cellMassBilinear m B (coarseLogMass m B g)
            (coarseLogMass m B p) K : ℂ)‖) := ⟨_,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem period : ∃ f : ℝ → ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → 𝓢(ℝ,ℝ) → (ℕ → ℝ) → ℕ → (B j : ℕ) → [NeZero j] →
      ℕ → ℝ → Finset ℤ → (ℤ → ℝ) → ((((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p) → Bool) → ℝ) → ((((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p) → Bool) → ℝ) → ℝ,
    f = (
      let squarefreeWeight (z : ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if Squarefree n then z ^ cardFactors n else 0, by simp⟩
      let smoothCorrection (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n = 0 then 0 else
          if n.primeFactors ⊆ E then (-z) ^ cardFactors n else 0, by simp⟩
      let roughSquarefreeWeight (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if Disjoint n.primeFactors E then squarefreeWeight z n else 0, by simp⟩
      let largePrimeSet (N y : ℝ) : Finset ℕ :=
        (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p : ℝ))
      let bernoulliSubsetMass {α : Type} [DecidableEq α]
          (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
        (∏ p ∈ S, q p) * ∏ p ∈ P \ S, (1 - q p)
      let auxiliaryCutoff (B : ℕ) : ℕ := B ^ 1000
      let auxiliaryUpper (B : ℕ) : ℝ := Real.exp (4 * (B : ℝ))
      let auxiliaryRatio (B : ℕ) : ℝ :=
        (B : ℝ) / (1000 * Real.log B)
      let auxiliaryPrimes (B : ℕ) : Finset ℕ :=
        largePrimeSet (auxiliaryUpper B) (auxiliaryCutoff B)
      let correctionLogTerm (E : Finset ℕ) (z : ℝ) (k n : ℕ) : ℝ :=
        smoothCorrection E z n / (n : ℝ) * (Real.log n) ^ k
      let correctionLogMoment (E : Finset ℕ) (z : ℝ) (k : ℕ) : ℝ :=
        ∑' n, correctionLogTerm E z k n
      let rpowShiftCoeff (a : ℝ) (k : ℕ) : ℝ :=
        (k.factorial : ℝ)⁻¹ *
          iteratedDerivWithin k (fun t : ℝ => (1 - t) ^ a) (Set.Icc 0 (1 / 2)) 0
      let roughCoefficient (c : ℕ → ℝ) (E : Finset ℕ) (z : ℝ) (ν : ℕ) : ℝ :=
        ∑ j ∈ range (ν + 1), c j * rpowShiftCoeff (z - 1 - j) (ν - j) *
          correctionLogMoment E z (ν - j)
      let roughDensityPolynomial (c : ℕ → ℝ) (E : Finset ℕ)
          (z : ℝ) (H : ℕ) (L : ℝ) : ℝ :=
        ∑ j ∈ range (H + 1), roughCoefficient c E z j *
          (L ^ (z - 1 - j) + (z - 1 - j) * L ^ (z - 2 - j))
      let coefficientScale (B : ℕ) : ℝ :=
        Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 2 : ℝ)
      let coefficientWeight (B n : ℕ) : ℝ :=
        coefficientScale B * roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n
      let coefficientDensity (c : ℕ → ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
        coefficientScale B * roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) H (B * s)
      let subsetRetentionMass {α : Type} [DecidableEq α]
          (S T : Finset α) : ℝ := if T ⊆ S then (1 / 2 : ℝ)^S.card else 0
      let additivePhase (x : ℝ) : ℂ :=
        Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
      let smoothCoefficientAdditiveSum (B : ℕ) (X θ : ℝ) (w : ℝ → ℝ) : ℂ :=
        ∑' n : ℕ, (coefficientWeight B n : ℂ)*(w (n/X) : ℂ)*additivePhase ((n : ℝ)*θ)
      let finiteAdditiveSum (s : Finset ℕ) (c : ℕ → ℂ) (θ : ℝ) : ℂ :=
        ∑ n ∈ s, c n*additivePhase ((n : ℝ)*θ)
      let positiveDenominators (N : ℕ) : Finset ℕ+ :=
        (range (N+1)).subtype (fun n => 0 < n)
      let splitProductMass (P S : Finset ℕ) (n : ℕ) : ℝ :=
        ∑ A ∈ P.powerset, subsetRetentionMass S A*(if (∏ p ∈ A, p) = n then 1 else 0)
      let signedSplitProductMass (P : Finset ℕ) (g : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
        ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S * g S *
          splitProductMass P S n
      let endpointFourierSum (B : ℕ) (a b X : ℝ)
          (g : Finset ℕ → ℝ) (w : ℝ → ℝ) (θ : ℝ) : ℂ :=
        finiteAdditiveSum (Ioc ⌊a*X⌋₊ ⌊b*X⌋₊)
          (fun n => (signedSplitProductMass (auxiliaryPrimes B) g n*w (n/X) : ℝ)) θ
      let testFourierTransform (w : ℝ → ℝ) (ξ : ℝ) : ℂ :=
        ∫ s : ℝ, (w s : ℂ)*additivePhase (-ξ*s)
      let fullSmallMajorArcModel (B j : ℕ) [NeZero j] (X : ℝ) (Q : ℕ)
          (F W : ℝ → ℂ) (a : ℕ+ → ℂ) : ℂ :=
        (1/(j : ℂ))*∑ q ∈ positiveDenominators (B^12), if (q : ℕ) ≤ Q then
          ∑ h : ZMod (j*(q : ℕ)), if h.val.Coprime (q : ℕ) then a q*
            ∫ ξ : ℝ, F ((h.val : ℝ)/(j*(q : ℕ) : ℕ)+ξ/((j : ℝ)*X))*W ξ
          else 0 else 0
      let subsetSiteTest (P : Finset ℕ) (g : (P → Bool) → ℝ)
          (S : Finset ℕ) : ℝ := g (fun p => decide (p.val ∈ S))
      let geometricBoxIntegrand (B j : ℕ) (a b T t : ℝ)
          (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ w₃ : ℝ → ℝ)
          (k : ℤ) (θ : ℝ) : ℂ :=
        endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
          endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ)*
          smoothCoefficientAdditiveSum B (Real.exp ((k : ℝ)*t)/T) (-(j : ℝ)*θ) w₃
      let geometricFullArcSum (B j Q : ℕ) [NeZero j]
          (a b T t : ℝ) (S : Finset ℤ) (d : ℤ → ℝ)
          (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
        (B : ℂ)*∑ k ∈ S,
          fullSmallMajorArcModel B j (Real.exp ((k : ℝ)*t)/T) Q
            (fun θ => endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) g) w₁ θ*
              endpointFourierSum B a b (Real.exp ((k : ℝ)*t)) (subsetSiteTest (auxiliaryPrimes B) h) w₂ (-θ))
            (fun ξ => (d k : ℂ)*testFourierTransform w ξ) (fun q => (μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))
      let weightedGeometricPeriodSum (B j : ℕ) (a b T t : ℝ)
          (S : Finset ℤ) (r : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ)
          (w₁ w₂ w : ℝ → ℝ) : ℂ :=
        (B : ℂ)*∑ k ∈ S, (r k : ℂ)*(∫ θ in (0 : ℝ)..1,
          geometricBoxIntegrand B j a b T t g h w₁ w₂ w k θ)
      fun (a b t : ℝ) (x y : ℝ → ℝ) (w : 𝓢(ℝ,ℝ)) (c : ℕ → ℝ) (d B j : ℕ) [NeZero j] (Q : ℕ)
          (T : ℝ) (S : Finset ℤ) (r : ℤ → ℝ) (g p : (auxiliaryPrimes B → Bool) → ℝ) =>
        let v := fun k : ℤ => coefficientDensity c d B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
        T*‖weightedGeometricPeriodSum B j a b T t S r g p x y w-
          geometricFullArcSum B j Q a b T t S (fun k => r k*v k) g p x y w‖) := ⟨_,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem st : ∃ f : ℕ → ℝ,
    f = (
      let singularSeriesTail (Q : ℕ) : ℝ :=
        ∑' k : ℕ, 1/((k+Q).totient : ℝ)^2
      singularSeriesTail) := ⟨_,rfl⟩

open Real

def H1 : Prop :=
  (∀ z:ℝ,z=1/4 ∨ z=1/2 →
   ∃ c:ℕ→ℝ,c 0=(∏' p:{p:ℕ // p.Prime},(1+z/(p.val:ℝ))*(1-1/(p.val:ℝ))^z)/Real.Gamma z ∧ 0<c 0 ∧
   ∀ H:ℕ,∃ C:ℝ,0≤C ∧ ∀ Y:ℝ,3≤Y →
    |(∑ n∈Ioc 0 ⌊Y⌋₊,if Squarefree n then z^cardFactors n else 0)-
       Y*∑ j∈range (H+1),c j*(log Y)^(z-1-j)|≤C*Y*(log Y)^(z-2-H)) →
  (∀ z:ℝ,z=1/4 ∨ z=1/2 → ∀ C D:ℝ,0<C → 0≤D → ∃ K:ℝ,0≤K ∧
   ∀ Y:ℝ,3≤Y → ∀ q:ℕ,∀ [NeZero q],(q:ℝ)≤(log Y)^C →
   ∀ χ:DirichletCharacter ℂ q,χ≠1 →
    ‖∑ n∈Ioc 0 ⌊Y⌋₊,((if Squarefree n then z^cardFactors n else 0:ℝ):ℂ)*χ (n:ZMod q)‖≤K*Y*(log Y)^(-D)) →
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∀ D a b t v:ℝ,0≤D→0<a→a≤b→0<t→0<v→∀ x y z q:ℝ→ℝ,∀ w:𝓢(ℝ,ℝ),∀ M N L K G:ℝ,0≤M→0≤N→0≤L→0≤K→0≤G→(∀ i,HasDerivAt x (z i) i)→(∀ i,HasDerivAt y (q i) i)→(∀ i,|x i|≤M)→(∀ i,|y i|≤N)→(∀ i,|z i|≤L)→(∀ i,|q i|≤K)→(∀ i,|w i|≤G)→(∀ i,i≤a∨b< i→x i=0)→(∀ i,i≤a∨b< i→y i=0)→∃ C:ℝ,0≤C∧∃ e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ h:ℝ,0<h→∃ m:ℕ,0< m∧∀ᶠ B:ℕ in atTop,∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0<Q→j*Q≤B→∀ T:ℝ,0<T→v*T≤j→∀ S:Finset ℤ,(∀ k∈S,k∈grid.choose B t)→∀ r:ℤ→ℝ,(∀ k∈S,|r k|≤D)→∀ g p:_→ℝ,(∀ i,|g i|≤1)→(∀ i,|p i|≤1)→arcBox.choose a b t x y w m B j Q T S r g p≤e B+C*(T/j)*((j:ℝ)/j.totient)*st.choose (Q+1)+h*(T/j)*series.choose j)

def H2 : Prop :=
  (∀ z:ℝ,z=1/4 ∨ z=1/2 →
   ∃ c:ℕ→ℝ,c 0=(∏' p:{p:ℕ // p.Prime},(1+z/(p.val:ℝ))*(1-1/(p.val:ℝ))^z)/Real.Gamma z ∧ 0<c 0 ∧
   ∀ H:ℕ,∃ C:ℝ,0≤C ∧ ∀ Y:ℝ,3≤Y →
    |(∑ n∈Ioc 0 ⌊Y⌋₊,if Squarefree n then z^cardFactors n else 0)-
       Y*∑ j∈range (H+1),c j*(log Y)^(z-1-j)|≤C*Y*(log Y)^(z-2-H)) →
  (∀ z:ℝ,z=1/4 ∨ z=1/2 → ∀ C D:ℝ,0<C → 0≤D → ∃ K:ℝ,0≤K ∧
   ∀ Y:ℝ,3≤Y → ∀ q:ℕ,∀ [NeZero q],(q:ℝ)≤(log Y)^C →
   ∀ χ:DirichletCharacter ℂ q,χ≠1 →
    ‖∑ n∈Ioc 0 ⌊Y⌋₊,((if Squarefree n then z^cardFactors n else 0:ℝ):ℂ)*χ (n:ZMod q)‖≤K*Y*(log Y)^(-D)) →
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∀ a b l u t v:ℝ,0<a→a≤b→0<l→l≤u→0<t→0<v→∀ x y:ℝ→ℝ,∀ w:𝓢(ℝ,ℝ),∀ z:ℝ→ℝ,∀ M N L R:ℝ,0≤R→0≤M→0≤N→0≤L→(∀ i,|x i|≤M)→(∀ i,|y i|≤M)→(∀ i,HasDerivAt w (z i) i)→ Continuous z→(∀ i,|w i|≤N)→(∀ i,|z i|≤L)→(∀ i,i≤l∨u< i→w i=0)→∃ c:ℕ→ℝ,c 0=leading.choose∧0<c 0∧∃ d:ℕ,∃ e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,∀ T:ℝ,0<T→v*T≤B→∀ S:Finset ℤ,(∀ k∈S,k∈grid.choose B t)→(∀ k∈S,log (exp ((k:ℝ)*t)/T)∈Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→∀ r:ℤ→ℝ,(∀ k∈S,|r k|≤R)→∀ j:ℕ,[NeZero j]→∀ Q:ℕ,(B:ℝ)^(2/5:ℝ)≤Q→∀ g p:_→ℝ,(∀ i,|g i|≤1)→(∀ i,|p i|≤1)→period.choose a b t x y w c d B j Q T S r g p≤e B)

def H3 : Prop :=
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∀ D a b t v:ℝ,0≤D→0<a→a≤b→0<t→0<v→∀ x y z q:ℝ→ℝ,∀ w:𝓢(ℝ,ℝ),∀ M N L K G:ℝ,0≤M→0≤N→0≤L→0≤K→0≤G→(∀ i,HasDerivAt x (z i) i)→(∀ i,HasDerivAt y (q i) i)→(∀ i,|x i|≤M)→(∀ i,|y i|≤N)→(∀ i,|z i|≤L)→(∀ i,|q i|≤K)→(∀ i,|w i|≤G)→(∀ i,i≤a∨b< i→x i=0)→(∀ i,i≤a∨b< i→y i=0)→∃ C:ℝ,0≤C∧∃ e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ h:ℝ,0<h→∃ m:ℕ,0< m∧∀ᶠ B:ℕ in atTop,∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0<Q→j*Q≤B→∀ T:ℝ,0<T→v*T≤j→∀ S:Finset ℤ,(∀ k∈S,k∈grid.choose B t)→∀ r:ℤ→ℝ,(∀ k∈S,|r k|≤D)→∀ g p:_→ℝ,(∀ i,|g i|≤1)→(∀ i,|p i|≤1)→arcBox.choose a b t x y w m B j Q T S r g p≤e B+C*(T/j)*((j:ℝ)/j.totient)*st.choose (Q+1)+h*(T/j)*series.choose j) →
  (∀ a b l u t v:ℝ,0<a→a≤b→0<l→l≤u→0<t→0<v→∀ x y:ℝ→ℝ,∀ w:𝓢(ℝ,ℝ),∀ z:ℝ→ℝ,∀ M N L R:ℝ,0≤R→0≤M→0≤N→0≤L→(∀ i,|x i|≤M)→(∀ i,|y i|≤M)→(∀ i,HasDerivAt w (z i) i)→ Continuous z→(∀ i,|w i|≤N)→(∀ i,|z i|≤L)→(∀ i,i≤l∨u< i→w i=0)→∃ c:ℕ→ℝ,c 0=leading.choose∧0<c 0∧∃ d:ℕ,∃ e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,∀ T:ℝ,0<T→v*T≤B→∀ S:Finset ℤ,(∀ k∈S,k∈grid.choose B t)→(∀ k∈S,log (exp ((k:ℝ)*t)/T)∈Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→∀ r:ℤ→ℝ,(∀ k∈S,|r k|≤R)→∀ j:ℕ,[NeZero j]→∀ Q:ℕ,(B:ℝ)^(2/5:ℝ)≤Q→∀ g p:_→ℝ,(∀ i,|g i|≤1)→(∀ i,|p i|≤1)→period.choose a b t x y w c d B j Q T S r g p≤e B) →
  (∀ a b l u t v R:ℝ,0<a→a≤b→0<l→l≤u→0<t→0<v→0≤R→∀ x y w:𝓢(ℝ,ℝ),(∀ i,i≤a∨b< i→x i=0)→(∀ i,i≤a∨b< i→y i=0)→(∀ i,i≤l∨u< i→w i=0)→∃ c:ℕ→ℝ,c 0=leading.choose∧0<c 0∧∃ d:ℕ,∃ e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ h:ℝ,0<h→∃ m:ℕ,0< m∧∀ᶠ B:ℕ in atTop,∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0<Q→j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→∀ T:ℝ,0<T→v*T≤j→∀ S:Finset ℤ,(∀ k∈S,k∈grid.choose B t)→(∀ k∈S,log (exp ((k:ℝ)*t)/T)∈Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→∀ r:ℤ→ℝ,(∀ k∈S,|r k|≤R)→∀ g p:_→ℝ,(∀ i,|g i|≤1)→(∀ i,|p i|≤1)→feature.choose a b l u t x y w c d m B j T S r g p≤e B+h*(T/j)*series.choose j)

theorem main : H1 → H2 → H3 → OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro hb hu h hd hw hp hr
  exact h hr hp (hb hd hw hp hr) (hu hd hw hp hr)

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
