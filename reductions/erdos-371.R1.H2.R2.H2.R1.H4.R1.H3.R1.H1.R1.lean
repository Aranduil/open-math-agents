import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
open Filter Topology Finset
open ArithmeticFunction (cardFactors)
open scoped Classical ComplexConjugate BigOperators SchwartzMap ArithmeticFunction.Moebius
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1

/-!
改编自 OpenAI/math 的 JointDickman.Counting。分别控制行平方质量和多项式区间测试，
再用有限采样转到算术核。
-/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem row : ∃ f : ℕ → ℕ → ℕ → ℕ → (M : ℕ) → ℝ → ℝ → (((Fin M × Fin M) × (Finset ℕ × Finset ℕ)) → ℝ) → Fin M → ℝ,
    f = (
      let squarefreeWeight (z : ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if Squarefree n then z ^ cardFactors n else 0, by simp⟩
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
      let coefficientScale (B : ℕ) : ℝ :=
        Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 2 : ℝ)
      let coefficientWeight (B n : ℕ) : ℝ :=
        coefficientScale B * roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n
      let auxiliaryLogLength (B : ℕ) : ℝ := Real.log (auxiliaryRatio B)
      let primePrefix (B : ℕ) (g : ℝ) (S : Finset ℕ) : Finset ℕ :=
        if g < 1 then S.filter (fun p : ℕ => Real.log p ≤ (B : ℝ) ^ g) else S
      let primeTailEndpoint (B i : ℕ) : ℝ :=
        (2 : ℝ) ^ i * Real.log (auxiliaryCutoff B)
      let RegularPrimeSet (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : Prop :=
        (∀ i ∈ Icc 1 L, (((i : ℝ) / L) / 2 - τ) * auxiliaryLogLength B ≤
            (primePrefix B ((i : ℝ) / L) S).card ∧
          ((primePrefix B ((i : ℝ) / L) S).card : ℝ) ≤
            (((i : ℝ) / L) / 2 + τ) * auxiliaryLogLength B) ∧
        (∀ i : ℕ, (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C ≤
          ((S.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ))
      let coefficientPrimeSet (B n : ℕ) : Finset ℕ :=
        (auxiliaryPrimes B).filter (fun p => p ∣ n)
      let residueBaseWeight (B : ℕ) (S : Finset ℕ) : ℝ :=
        auxiliaryRatio B ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ S.card
      let regularResidueWeight (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : ℝ :=
        @ite ℝ (RegularPrimeSet B L τ C S) (Classical.propDecidable _) (residueBaseWeight B S) 0
      let regularCoefficientWeight (B L : ℕ) (τ C : ℝ) (n : ℕ) : ℝ :=
        @ite ℝ (RegularPrimeSet B L τ C (coefficientPrimeSet B n)) (Classical.propDecidable _) (coefficientWeight B n) 0
      letI : ∀ (B L : ℕ) (τ C : ℝ) (S : Finset ℕ), Decidable (RegularPrimeSet B L τ C S) := fun _ _ _ _ _ => Classical.propDecidable _
        let endpointSplits (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : Finset (Finset ℕ) :=
        S.powerset.filter (fun A => RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A))
      let BlockCandidateIndex (M : ℕ) := (Fin M × Fin M) × (Finset ℕ × Finset ℕ)
      let candidateLow {M : ℕ} (e : BlockCandidateIndex M) : ℕ := ∏ p ∈ e.2.1, p
      let candidateHigh {M : ℕ} (e : BlockCandidateIndex M) : ℕ := ∏ p ∈ e.2.2, p
      let candidateLag {M : ℕ} (e : BlockCandidateIndex M) : ℕ := e.1.2.val-e.1.1.val
      let candidateQuotient {M : ℕ} (e : BlockCandidateIndex M) : ℕ :=
        (candidateHigh e-candidateLow e)/candidateLag e
      let blockCandidatePool (B L M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ) :
          Finset (BlockCandidateIndex M) :=
        (univ : Finset (Fin M × Fin M)).biUnion (fun ik =>
          ((endpointSplits B L τ C (S ik.1)).product (endpointSplits B L τ C (S ik.2))).image
            (fun ab => (ik,ab)))
      let BlockCandidateAdmissible {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
          (e : BlockCandidateIndex M) : Prop :=
        e.1.1 < e.1.2 ∧ H < candidateLag e ∧ candidateLag e < T ∧
        0 < candidateQuotient e ∧
        candidateHigh e = candidateLow e+candidateLag e*candidateQuotient e ∧
        (candidateLow e).Coprime (candidateHigh e) ∧
        (candidateLow e).Coprime (candidateQuotient e) ∧
        (candidateHigh e).Coprime (candidateQuotient e) ∧
        candidateQuotient e = ∏ p ∈ coefficientPrimeSet B (candidateQuotient e), p ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B (candidateQuotient e)) ∧
        (B : ℝ) ≤ Real.log (candidateQuotient e) ∧
        Real.log (candidateQuotient e) ≤ 2*B ∧
        T*candidateQuotient e ≤ candidateLow e ∧ candidateLow e ≤ 2*T*candidateQuotient e ∧
        T*candidateQuotient e ≤ candidateHigh e ∧ candidateHigh e ≤ 2*T*candidateQuotient e
      let blockCandidates (B L T H M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ) :
          Finset (BlockCandidateIndex M) :=
        @Finset.filter _ (BlockCandidateAdmissible B L T H τ C) (Classical.decPred _) (blockCandidatePool B L M τ C S)
      let finiteExpectation {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
        ∑ x, w x * f x
      let siteRowSquareMass {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (p : ι → A → ℝ) (K : ι → ι → A → A → ℝ)
          (k : ι) : ℝ :=
        finiteExpectation (p k) (fun a =>
          ∑ j : {j : ι // j ≠ k}, finiteExpectation (p j) (fun b => K k j a b ^ 2))
      let candidateMatrix {ι κ : Type} [Fintype ι] [DecidableEq κ]
          (row col : ι → κ) (v : ι → ℝ) (i k : κ) : ℝ :=
        ∑ e, ((if i = row e then if k = col e then v e else 0 else 0)+
          (if i = col e then if k = row e then v e else 0 else 0))
      let candidateRootWeight {M : ℕ} (B L : ℕ) (τ C : ℝ)
          (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
          (e : BlockCandidateIndex M) (R : Finset ℕ) : ℝ :=
        (regularCoefficientWeight B L τ C (candidateLow e) *
          regularResidueWeight B L τ C (S e.1.1 \ e.2.1) *
          (regularCoefficientWeight B L τ C (candidateHigh e) *
            regularResidueWeight B L τ C (S e.1.2 \ e.2.2)) *
          (regularCoefficientWeight B L τ C (candidateQuotient e) *
            regularResidueWeight B L τ C R))/(B : ℝ) * χ e
      let independentPrimeSetMass (B : ℕ) (R : (auxiliaryPrimes B).powerset) : ℝ :=
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R.val
      let candidateMeanWeight {M : ℕ} (B L : ℕ) (τ C : ℝ)
          (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
          (e : BlockCandidateIndex M) : ℝ :=
        finiteExpectation (independentPrimeSetMass B)
          (fun R => candidateRootWeight B L τ C S χ e R.val)
      let latentCandidateKernel (B L T H M : ℕ) (τ C : ℝ)
          (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) : Fin M → Fin M → ℝ :=
        candidateMatrix (fun e : blockCandidates B L T H M τ C S => e.val.1.1)
          (fun e => e.val.1.2) (fun e => candidateMeanWeight B L τ C S χ e.val)
      let candidateSiteKernel (B L T H M : ℕ) (τ C : ℝ)
          (χ : BlockCandidateIndex M → ℝ) (i k : Fin M) (a b : Finset ℕ) : ℝ :=
        latentCandidateKernel B L T H M τ C (Function.update (fun _ => a) k b) χ i k
      let latentPrimeSiteKernel (B L T H M : ℕ) (τ C : ℝ)
          (χ : BlockCandidateIndex M → ℝ) (i k : Fin M)
          (a b : (auxiliaryPrimes B).powerset) : ℝ :=
        candidateSiteKernel B L T H M τ C χ i k a.val b.val
      fun B L T H M t C w i => siteRowSquareMass (fun _ : Fin M => independentPrimeSetMass B)
        (latentPrimeSiteKernel B L T H M t C w) i) := ⟨_,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem kr : ∃ f : MvPolynomial (Fin 4) ℝ → ((Fin 4 →₀ ℕ) → ℕ) → (B : ℕ) → ℕ → ((Fin 4 →₀ ℕ) → ℕ → ℝ) →
      ((Fin 4 →₀ ℕ) → ℕ) → ℝ → ℝ → (((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p) → Bool) → (((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p) → Bool) → ℝ,
    f = (
      let smoothCorrection (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
        ⟨fun n => if n = 0 then 0 else
          if n.primeFactors ⊆ E then (-z) ^ cardFactors n else 0, by simp⟩
      let largePrimeSet (N y : ℝ) : Finset ℕ :=
        (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p : ℝ))
      let finiteProductMass {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
          (a : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, a i (x i)
      let bernoulliBitMass (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q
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
      let fairRetentionBitMass (hit retained : Bool) : ℝ :=
        if hit then bernoulliBitMass (1 / 2) retained else if retained then 0 else 1
      let fairRetentionMass {ι : Type} [Fintype ι] [DecidableEq ι]
          (x y : ι → Bool) : ℝ := finiteProductMass (fun i => fairRetentionBitMass (x i)) y
      let retainedPrimeProduct (Q : Finset ℕ) (y : Q → Bool) : ℕ :=
        ∏ p, if y p then p.val else 1
      let optionCellMass {E A : Type} [Fintype E] [DecidableEq A] (v : E → ℝ) (cell : E → Option A) (a : A) : ℝ :=
        ∑ e, if cell e = some a then v e else 0
      let logResidueCell {D : Type} (B q : ℕ) (lower upper : D → ℝ)
          (n : ℕ) : Option (D × (ZMod q)ˣ) :=
        if hn : n.Coprime q then
          if hi : ∃ d, Real.log n / B ∈ Set.Ioc (lower d) (upper d) then
            some (hi.choose, ZMod.unitOfCoprime n hn)
          else none
        else none
      let coefficientScale (B : ℕ) : ℝ :=
        Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 2 : ℝ)
      let coefficientDensity (c : ℕ → ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
        coefficientScale B * roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) H (B * s)
      let amplificationBump : ContDiffBump (11/8 : ℝ) := {
        rIn := 1/8
        rOut := 1/4
        rIn_pos := by norm_num
        rIn_lt_rOut := by norm_num }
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
      let geometricHistogramWindow (m B : ℕ) (t L U : ℝ) (k : ℤ) :
          Finset (Fin (channelFineCount m B)) :=
        histogramWindowCells (channelFineCount m B) (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)
      let channelIndexEquiv (m B : ℕ) :
          Fin m × Fin (channelBlockCount m B) ≃ Fin (channelFineCount m B) := finProdFinEquiv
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
      let primeGroupedTransition (m B : ℕ) (x : auxiliaryPrimes B → Bool)
          (a : Fin m × Fin (channelBlockCount m B)) : ℝ :=
        partialFairPrimeTransition (auxiliaryPrimes B)
          (logarithmicCell B (groupedLower m (channelBlockCount m B))
            (groupedUpper m (channelBlockCount m B))) x a
      let primeCoarseFeature (m B : ℕ) (d : Fin m)
          (x : auxiliaryPrimes B → Bool) : ℝ :=
        (∑ r : Fin (channelBlockCount m B), primeGroupedTransition m B x (d,r))/channelMesh m
      let groupedKernelCoefficient {D R : Type} [Fintype R]
          (δ : ℝ) (K : D × R → D × R → ℝ) (d e : D) : ℝ :=
        δ^2*∑ r, ∑ s, K (d,r) (e,s)
      let primeCoarseCoefficient (m B : ℕ)
          (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) :
          Fin m → Fin m → ℝ :=
        groupedKernelCoefficient (channelMesh (channelFineCount m B))
          (fun a b => K (channelIndexEquiv m B a) (channelIndexEquiv m B b))
      let primeCoarseKernel (m B : ℕ)
          (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
          (x y : auxiliaryPrimes B → Bool) : ℝ :=
        ∑ d, ∑ e, primeCoarseCoefficient m B K d e*
          primeCoarseFeature m B d x*primeCoarseFeature m B e y
      let tensorBoxBump : ContDiffBump (9/4 : ℝ) := {
        rIn := 7/4
        rOut := 2
        rIn_pos := by norm_num
        rIn_lt_rOut := by norm_num }
      let tensorPowerFactor (n : ℕ) : 𝓢(ℝ,ℝ) :=
        (tensorBoxBump.hasCompactSupport.mul_left (f := fun x : ℝ => x^n)).toSchwartzMap
          ((contDiff_id.pow n).mul tensorBoxBump.contDiff)
      let weightedPolynomialTermKernel (P : MvPolynomial (Fin 4) ℝ)
          (d : Fin 4 →₀ ℕ) (m B j : ℕ) (c : ℕ → ℝ) (H : ℕ)
          (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ) :
          (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ :=
        primeCoarseKernel m B
          (geometricWindowKernel m B t (Real.log (1/4)) (Real.log (17/4)) S
            (endpointSpatialWeight m B t (T/j)
              (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
                coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
              (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2))))
      let weightedPolynomialPrimeKernel (P : MvPolynomial (Fin 4) ℝ)
          (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
          (H : (Fin 4 →₀ ℕ) → ℕ) (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ)
          (x y : auxiliaryPrimes B → Bool) : ℝ :=
        ∑ d ∈ P.support, weightedPolynomialTermKernel P d (m d) B j (c d) (H d) T t S s r x y
      let dyadicBoxIndices (L U : ℕ) : Finset ℤ :=
        (Ico L U).image (fun k => ((k+1 : ℕ) : ℤ))
      let dyadicBoxLower (B : ℕ) (T : ℝ) : ℕ :=
        ⌊((B : ℝ)+Real.log T)/Real.log 2⌋₊-1
      let dyadicBoxUpper (B : ℕ) (T : ℝ) : ℕ :=
        ⌈(2*(B : ℝ)+Real.log T)/Real.log 2⌉₊+1
      let countingPrimeKernel (P : MvPolynomial (Fin 4) ℝ)
          (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
          (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) :
          (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ :=
        weightedPolynomialPrimeKernel P m B j c H T (Real.log 2)
          (dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T))
          (fun _ => σ)
          (fun k => amplificationBump (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B))
      countingPrimeKernel) := ⟨_,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem testSum : ∃ f : MvPolynomial (Fin 4) ℝ → ((Fin 4 →₀ ℕ) → ℕ) → (B : ℕ) → ℕ → ℕ → ℕ → (M : ℕ) →
    ℝ → ℝ → ℝ → ((Fin 4 →₀ ℕ) → ℕ → ℝ) → ((Fin 4 →₀ ℕ) → ℕ) → ℝ →
    (Fin M → ((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p).powerset → ℝ) → (Fin M → ((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p).powerset → ℝ) → ℝ,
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
      let finiteProductMass {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type}
          (a : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, a i (x i)
      let bernoulliBitMass (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q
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
      let fairRetentionBitMass (hit retained : Bool) : ℝ :=
        if hit then bernoulliBitMass (1 / 2) retained else if retained then 0 else 1
      let fairRetentionMass {ι : Type} [Fintype ι] [DecidableEq ι]
          (x y : ι → Bool) : ℝ := finiteProductMass (fun i => fairRetentionBitMass (x i)) y
      let retainedPrimeProduct (Q : Finset ℕ) (y : Q → Bool) : ℕ :=
        ∏ p, if y p then p.val else 1
      let optionCellMass {E A : Type} [Fintype E] [DecidableEq A] (v : E → ℝ) (cell : E → Option A) (a : A) : ℝ :=
        ∑ e, if cell e = some a then v e else 0
      let logResidueCell {D : Type} (B q : ℕ) (lower upper : D → ℝ)
          (n : ℕ) : Option (D × (ZMod q)ˣ) :=
        if hn : n.Coprime q then
          if hi : ∃ d, Real.log n / B ∈ Set.Ioc (lower d) (upper d) then
            some (hi.choose, ZMod.unitOfCoprime n hn)
          else none
        else none
      let averagingRamp (a b x : ℝ) : ℝ :=
        (min b (max a x) - a) / (b - a)
      let coefficientScale (B : ℕ) : ℝ :=
        Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 2 : ℝ)
      let coefficientWeight (B n : ℕ) : ℝ :=
        coefficientScale B * roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n
      let coefficientDensity (c : ℕ → ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
        coefficientScale B * roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) H (B * s)
      let auxiliaryLogLength (B : ℕ) : ℝ := Real.log (auxiliaryRatio B)
      let primePrefix (B : ℕ) (g : ℝ) (S : Finset ℕ) : Finset ℕ :=
        if g < 1 then S.filter (fun p : ℕ => Real.log p ≤ (B : ℝ) ^ g) else S
      let primeTailEndpoint (B i : ℕ) : ℝ :=
        (2 : ℝ) ^ i * Real.log (auxiliaryCutoff B)
      let RegularPrimeSet (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : Prop :=
        (∀ i ∈ Icc 1 L, (((i : ℝ) / L) / 2 - τ) * auxiliaryLogLength B ≤
            (primePrefix B ((i : ℝ) / L) S).card ∧
          ((primePrefix B ((i : ℝ) / L) S).card : ℝ) ≤
            (((i : ℝ) / L) / 2 + τ) * auxiliaryLogLength B) ∧
        (∀ i : ℕ, (2 / 5 : ℝ) * Real.log ((B : ℝ) / primeTailEndpoint B i) - C ≤
          ((S.filter (fun p : ℕ => primeTailEndpoint B i < Real.log p)).card : ℝ))
      let coefficientPrimeSet (B n : ℕ) : Finset ℕ :=
        (auxiliaryPrimes B).filter (fun p => p ∣ n)
      let residueBaseWeight (B : ℕ) (S : Finset ℕ) : ℝ :=
        auxiliaryRatio B ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ S.card
      let regularResidueWeight (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : ℝ :=
        @ite ℝ (RegularPrimeSet B L τ C S) (Classical.propDecidable _) (residueBaseWeight B S) 0
      let regularCoefficientWeight (B L : ℕ) (τ C : ℝ) (n : ℕ) : ℝ :=
        @ite ℝ (RegularPrimeSet B L τ C (coefficientPrimeSet B n)) (Classical.propDecidable _) (coefficientWeight B n) 0
      let amplificationBump : ContDiffBump (11/8 : ℝ) := {
        rIn := 1/8
        rOut := 1/4
        rIn_pos := by norm_num
        rIn_lt_rOut := by norm_num }
      let amplificationOuterWeight (B c : ℕ) : ℝ :=
        amplificationBump (Real.log c / B)
      let amplificationInnerWeight (T a c : ℕ) : ℝ :=
        amplificationBump ((a : ℝ) / ((T : ℝ)*c))
      letI : ∀ (B L : ℕ) (τ C : ℝ) (S : Finset ℕ), Decidable (RegularPrimeSet B L τ C S) := fun _ _ _ _ _ => Classical.propDecidable _
        let endpointSplits (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : Finset (Finset ℕ) :=
        S.powerset.filter (fun A => RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A))
      let BlockCandidateIndex (M : ℕ) := (Fin M × Fin M) × (Finset ℕ × Finset ℕ)
      let candidateLow {M : ℕ} (e : BlockCandidateIndex M) : ℕ := ∏ p ∈ e.2.1, p
      let candidateHigh {M : ℕ} (e : BlockCandidateIndex M) : ℕ := ∏ p ∈ e.2.2, p
      let candidateLag {M : ℕ} (e : BlockCandidateIndex M) : ℕ := e.1.2.val-e.1.1.val
      let candidateQuotient {M : ℕ} (e : BlockCandidateIndex M) : ℕ :=
        (candidateHigh e-candidateLow e)/candidateLag e
      let blockCandidatePool (B L M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ) :
          Finset (BlockCandidateIndex M) :=
        (univ : Finset (Fin M × Fin M)).biUnion (fun ik =>
          ((endpointSplits B L τ C (S ik.1)).product (endpointSplits B L τ C (S ik.2))).image
            (fun ab => (ik,ab)))
      let BlockCandidateAdmissible {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
          (e : BlockCandidateIndex M) : Prop :=
        e.1.1 < e.1.2 ∧ H < candidateLag e ∧ candidateLag e < T ∧
        0 < candidateQuotient e ∧
        candidateHigh e = candidateLow e+candidateLag e*candidateQuotient e ∧
        (candidateLow e).Coprime (candidateHigh e) ∧
        (candidateLow e).Coprime (candidateQuotient e) ∧
        (candidateHigh e).Coprime (candidateQuotient e) ∧
        candidateQuotient e = ∏ p ∈ coefficientPrimeSet B (candidateQuotient e), p ∧
        RegularPrimeSet B L τ C (coefficientPrimeSet B (candidateQuotient e)) ∧
        (B : ℝ) ≤ Real.log (candidateQuotient e) ∧
        Real.log (candidateQuotient e) ≤ 2*B ∧
        T*candidateQuotient e ≤ candidateLow e ∧ candidateLow e ≤ 2*T*candidateQuotient e ∧
        T*candidateQuotient e ≤ candidateHigh e ∧ candidateHigh e ≤ 2*T*candidateQuotient e
      let blockCandidates (B L T H M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ) :
          Finset (BlockCandidateIndex M) :=
        @Finset.filter _ (BlockCandidateAdmissible B L T H τ C) (Classical.decPred _) (blockCandidatePool B L M τ C S)
      let finiteExpectation {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
        ∑ x, w x * f x
      let siteProductMass {ι A : Type} [Fintype ι]
          (p : ι → A → ℝ) (x : ι → A) : ℝ := ∏ i, p i (x i)
      let candidateMatrix {ι κ : Type} [Fintype ι] [DecidableEq κ]
          (row col : ι → κ) (v : ι → ℝ) (i k : κ) : ℝ :=
        ∑ e, ((if i = row e then if k = col e then v e else 0 else 0)+
          (if i = col e then if k = row e then v e else 0 else 0))
      let candidateRootWeight {M : ℕ} (B L : ℕ) (τ C : ℝ)
          (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
          (e : BlockCandidateIndex M) (R : Finset ℕ) : ℝ :=
        (regularCoefficientWeight B L τ C (candidateLow e) *
          regularResidueWeight B L τ C (S e.1.1 \ e.2.1) *
          (regularCoefficientWeight B L τ C (candidateHigh e) *
            regularResidueWeight B L τ C (S e.1.2 \ e.2.2)) *
          (regularCoefficientWeight B L τ C (candidateQuotient e) *
            regularResidueWeight B L τ C R))/(B : ℝ) * χ e
      let independentPrimeSetMass (B : ℕ) (R : (auxiliaryPrimes B).powerset) : ℝ :=
        bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R.val
      let candidateMeanWeight {M : ℕ} (B L : ℕ) (τ C : ℝ)
          (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ)
          (e : BlockCandidateIndex M) : ℝ :=
        finiteExpectation (independentPrimeSetMass B)
          (fun R => candidateRootWeight B L τ C S χ e R.val)
      let latentCandidateKernel (B L T H M : ℕ) (τ C : ℝ)
          (S : Fin M → Finset ℕ) (χ : BlockCandidateIndex M → ℝ) : Fin M → Fin M → ℝ :=
        candidateMatrix (fun e : blockCandidates B L T H M τ C S => e.val.1.1)
          (fun e => e.val.1.2) (fun e => candidateMeanWeight B L τ C S χ e.val)
      let candidateCutoff {M : ℕ} (w : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
          (e : BlockCandidateIndex M) : ℝ :=
        w (candidateQuotient e)*v (candidateHigh e) (candidateQuotient e)*
          v (candidateLow e) (candidateQuotient e)
      let independentRootMean (B L : ℕ) (τ C : ℝ) : ℝ :=
        finiteExpectation (independentPrimeSetMass B)
          (fun R => regularResidueWeight B L τ C R.val)
      let countingRamp (δ s x : ℝ) : ℝ := averagingRamp s (s+δ) x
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
      let geometricHistogramWindow (m B : ℕ) (t L U : ℝ) (k : ℤ) :
          Finset (Fin (channelFineCount m B)) :=
        histogramWindowCells (channelFineCount m B) (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)
      let singularSeriesCoefficient (j q : ℕ) : ℝ :=
        if q.Coprime j then (μ q : ℝ)/(q.totient : ℝ)^2 else 0
      let singularSeries (j : ℕ) : ℝ :=
        (j : ℝ)/j.totient * ∑' q, singularSeriesCoefficient j q
      let channelIndexEquiv (m B : ℕ) :
          Fin m × Fin (channelBlockCount m B) ≃ Fin (channelFineCount m B) := finProdFinEquiv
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
      let primeGroupedTransition (m B : ℕ) (x : auxiliaryPrimes B → Bool)
          (a : Fin m × Fin (channelBlockCount m B)) : ℝ :=
        partialFairPrimeTransition (auxiliaryPrimes B)
          (logarithmicCell B (groupedLower m (channelBlockCount m B))
            (groupedUpper m (channelBlockCount m B))) x a
      let primeCoarseFeature (m B : ℕ) (d : Fin m)
          (x : auxiliaryPrimes B → Bool) : ℝ :=
        (∑ r : Fin (channelBlockCount m B), primeGroupedTransition m B x (d,r))/channelMesh m
      let groupedKernelCoefficient {D R : Type} [Fintype R]
          (δ : ℝ) (K : D × R → D × R → ℝ) (d e : D) : ℝ :=
        δ^2*∑ r, ∑ s, K (d,r) (e,s)
      let primeCoarseCoefficient (m B : ℕ)
          (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) :
          Fin m → Fin m → ℝ :=
        groupedKernelCoefficient (channelMesh (channelFineCount m B))
          (fun a b => K (channelIndexEquiv m B a) (channelIndexEquiv m B b))
      let primeCoarseKernel (m B : ℕ)
          (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
          (x y : auxiliaryPrimes B → Bool) : ℝ :=
        ∑ d, ∑ e, primeCoarseCoefficient m B K d e*
          primeCoarseFeature m B d x*primeCoarseFeature m B e y
      let tensorBoxBump : ContDiffBump (9/4 : ℝ) := {
        rIn := 7/4
        rOut := 2
        rIn_pos := by norm_num
        rIn_lt_rOut := by norm_num }
      let tensorPowerFactor (n : ℕ) : 𝓢(ℝ,ℝ) :=
        (tensorBoxBump.hasCompactSupport.mul_left (f := fun x : ℝ => x^n)).toSchwartzMap
          ((contDiff_id.pow n).mul tensorBoxBump.contDiff)
      let weightedPolynomialTermKernel (P : MvPolynomial (Fin 4) ℝ)
          (d : Fin 4 →₀ ℕ) (m B j : ℕ) (c : ℕ → ℝ) (H : ℕ)
          (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ) :
          (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ :=
        primeCoarseKernel m B
          (geometricWindowKernel m B t (Real.log (1/4)) (Real.log (17/4)) S
            (endpointSpatialWeight m B t (T/j)
              (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
                coefficientDensity c H B (Real.log (Real.exp ((k : ℝ)*t)/T)/B))
              (tensorPowerFactor (d 0)) (tensorPowerFactor (d 1)) (tensorPowerFactor (d 2))))
      let weightedPolynomialPrimeKernel (P : MvPolynomial (Fin 4) ℝ)
          (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
          (H : (Fin 4 →₀ ℕ) → ℕ) (T t : ℝ) (S : Finset ℤ) (s r : ℤ → ℝ)
          (x y : auxiliaryPrimes B → Bool) : ℝ :=
        ∑ d ∈ P.support, weightedPolynomialTermKernel P d (m d) B j (c d) (H d) T t S s r x y
      let dyadicBoxIndices (L U : ℕ) : Finset ℤ :=
        (Ico L U).image (fun k => ((k+1 : ℕ) : ℤ))
      let dyadicBoxLower (B : ℕ) (T : ℝ) : ℕ :=
        ⌊((B : ℝ)+Real.log T)/Real.log 2⌋₊-1
      let dyadicBoxUpper (B : ℕ) (T : ℝ) : ℕ :=
        ⌈(2*(B : ℝ)+Real.log T)/Real.log 2⌉₊+1
      let countingPrimeKernel (P : MvPolynomial (Fin 4) ℝ)
          (m : (Fin 4 →₀ ℕ) → ℕ) (B j : ℕ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
          (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) :
          (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ :=
        weightedPolynomialPrimeKernel P m B j c H T (Real.log 2)
          (dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T))
          (fun _ => σ)
          (fun k => amplificationBump (Real.log (Real.exp ((k : ℝ)*Real.log 2)/T)/B))
      let candidateSiteKernel (B L T H M : ℕ) (τ C : ℝ)
          (χ : BlockCandidateIndex M → ℝ) (i k : Fin M) (a b : Finset ℕ) : ℝ :=
        latentCandidateKernel B L T H M τ C (Function.update (fun _ => a) k b) χ i k
      let rampedCandidateCutoff {M : ℕ} (B T : ℕ) (δ σ : ℝ)
          (e : BlockCandidateIndex M) : ℝ :=
        candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e*
          countingRamp δ σ ((candidateLow e : ℝ)/(T*candidateQuotient e))
      let subsetPrimeModel (B : ℕ)
          (K : (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ)
          (S R : Finset ℕ) : ℝ :=
        K (fun p => decide (p.val ∈ S)) (fun p => decide (p.val ∈ R))
      let countingCandidateModel (P : MvPolynomial (Fin 4) ℝ)
          (m : (Fin 4 →₀ ℕ) → ℕ) (B L j : ℕ) (τ C : ℝ)
          (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (H : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ)
          (S R : Finset ℕ) : ℝ :=
        (independentRootMean B L τ C*(singularSeries j/(j : ℝ)))*
          subsetPrimeModel B (fun x y => countingPrimeKernel P m B j c H T σ y x) S R
      let countingSiteModel (P : MvPolynomial (Fin 4) ℝ)
          (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C : ℝ)
          (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
          (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) : ℝ :=
        if i < k then
          if H < k.val-i.val ∧ k.val-i.val < T then
            countingCandidateModel P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
        else if k < i then
          if H < i.val-k.val ∧ i.val-k.val < T then
            countingCandidateModel P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
        else 0
      let latentPrimeSiteKernel (B L T H M : ℕ) (τ C : ℝ)
          (χ : BlockCandidateIndex M → ℝ) (i k : Fin M)
          (a b : (auxiliaryPrimes B).powerset) : ℝ :=
        candidateSiteKernel B L T H M τ C χ i k a.val b.val
      let siteTestMean {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] (p : ι → A → ℝ) (E : ι → ι → A → A → ℝ)
          (g h : ι → A → ℝ) : ℝ :=
        finiteExpectation (siteProductMass p)
          (fun x => ∑ i, ∑ j, E i j (x i) (x j) * g i (x i) * h j (x j))
      let countingSiteError (P : MvPolynomial (Fin 4) ℝ)
          (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
          (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
          (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) : ℝ :=
        latentPrimeSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i k a b-
          countingSiteModel P m B L T H M τ C c D σ i k a b
      fun P m B L T H M t C w c D s g h => siteTestMean (fun _ : Fin M => independentPrimeSetMass B)
        (countingSiteError P m B L T H M t C w c D s) g h) := ⟨_,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem boxes : ∃ f : ℕ → ℕ → Finset ℤ,
    f = (
      let dyadicBoxIndices (L U : ℕ) : Finset ℤ :=
        (Ico L U).image (fun k => ((k+1 : ℕ) : ℤ))
      let dyadicBoxLower (B : ℕ) (T : ℝ) : ℕ :=
        ⌊((B : ℝ)+Real.log T)/Real.log 2⌋₊-1
      let dyadicBoxUpper (B : ℕ) (T : ℝ) : ℕ :=
        ⌈(2*(B : ℝ)+Real.log T)/Real.log 2⌉₊+1
      fun B T : ℕ => dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)) := ⟨_,rfl⟩

open Real

def H1 : Prop :=
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∀ L:ℕ,10000≤L→∀ a b:ℝ,0<a→0<b→∃ t K:ℝ,0<t∧t≤b∧t≤1/1000∧0<K∧
  ∀ᶠ B:ℕ in atTop,∀ T H M:ℕ,∀ C:ℝ,0<T→(T:ℝ)≤exp ((1/10:ℝ)*B)→T≤B^1000→(T:ℝ)≤(B:ℝ)^2→
  a*(B:ℝ)^(32/100:ℝ)≤H→∀ w:((Fin M×Fin M)×(Finset ℕ×Finset ℕ))→ℝ,(∀ e,0≤w e∧w e≤1)→
  ∀ i:Fin M,row.choose B L T H M t C w i≤K*(B:ℝ)^(-(21/100:ℝ)))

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
  (let D:=Fin 4 →₀ ℕ
  ∀ L:ℕ,∀ t a w d:ℝ,0<L→0<t→0<a→0<w→0<d→∃ K:ℝ,0≤K∧∃ P:MvPolynomial (Fin 4) ℝ,
  ∃ c:D→ℕ→ℝ,(∀ i,c i 0=leading.choose∧0<c i 0)∧∃ s m:D→ℕ,(∀ i,0< m i)∧
  ∃ y:ℝ,0≤y∧∃ e:ℕ→ℝ,(∀ B,0≤e B)∧Tendsto e atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
  let R:=((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p)
  ∀ C:ℝ,∀ T H M U V Q:ℕ,0≤C→0<T→T≤⌊(B:ℝ)^(8/25:ℝ)⌋₊→log T≤(B:ℝ)/10→
  (∏ p∈R,p)≤U→⌊exp (2*(B:ℝ))⌋₊≤V→
  (∀ k∈boxes.choose B T,⌊(17/4:ℝ)*exp (k*log 2)⌋₊≤U)→
  (∀ k∈boxes.choose B T,⌊(17/4:ℝ)*(exp (k*log 2)/T)⌋₊≤V)→
  0<Q→(B:ℝ)^(2/5:ℝ)≤Q→T*Q≤B→a*T≤H→T≤M→∀ z:ℝ,|z|≤3→
  (∀ j:ℕ,H<j→j<T→∀ x b,|kr.choose P m B j c s T z x b|≤y)∧
  ∀ g h:Fin M→R.powerset→ℝ,(∀ i q,|g i q|≤1)→(∀ i q,|h i q|≤1)→
  testSum.choose P m B L T H M t C w c s z g h≤(M:ℝ)*(2*(e B+K*exp (-(1/10:ℝ)*C)+d)*exp 24))

def H3 : Prop :=
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∀ L:ℕ,10000≤L→∀ a b:ℝ,0<a→0<b→∃ t K:ℝ,0<t∧t≤b∧t≤1/1000∧0<K∧
  ∀ᶠ B:ℕ in atTop,∀ T H M:ℕ,∀ C:ℝ,0<T→(T:ℝ)≤exp ((1/10:ℝ)*B)→T≤B^1000→(T:ℝ)≤(B:ℝ)^2→
  a*(B:ℝ)^(32/100:ℝ)≤H→∀ w:((Fin M×Fin M)×(Finset ℕ×Finset ℕ))→ℝ,(∀ e,0≤w e∧w e≤1)→
  ∀ i:Fin M,row.choose B L T H M t C w i≤K*(B:ℝ)^(-(21/100:ℝ))) →
  (let D:=Fin 4 →₀ ℕ
  ∀ L:ℕ,∀ t a w d:ℝ,0<L→0<t→0<a→0<w→0<d→∃ K:ℝ,0≤K∧∃ P:MvPolynomial (Fin 4) ℝ,
  ∃ c:D→ℕ→ℝ,(∀ i,c i 0=leading.choose∧0<c i 0)∧∃ s m:D→ℕ,(∀ i,0< m i)∧
  ∃ y:ℝ,0≤y∧∃ e:ℕ→ℝ,(∀ B,0≤e B)∧Tendsto e atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
  let R:=((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p)
  ∀ C:ℝ,∀ T H M U V Q:ℕ,0≤C→0<T→T≤⌊(B:ℝ)^(8/25:ℝ)⌋₊→log T≤(B:ℝ)/10→
  (∏ p∈R,p)≤U→⌊exp (2*(B:ℝ))⌋₊≤V→
  (∀ k∈boxes.choose B T,⌊(17/4:ℝ)*exp (k*log 2)⌋₊≤U)→
  (∀ k∈boxes.choose B T,⌊(17/4:ℝ)*(exp (k*log 2)/T)⌋₊≤V)→
  0<Q→(B:ℝ)^(2/5:ℝ)≤Q→T*Q≤B→a*T≤H→T≤M→∀ z:ℝ,|z|≤3→
  (∀ j:ℕ,H<j→j<T→∀ x b,|kr.choose P m B j c s T z x b|≤y)∧
  ∀ g h:Fin M→R.powerset→ℝ,(∀ i q,|g i q|≤1)→(∀ i q,|h i q|≤1)→
  testSum.choose P m B L T H M t C w c s z g h≤(M:ℝ)*(2*(e B+K*exp (-(1/10:ℝ)*C)+d)*exp 24)) →
  (let D:=Fin 4 →₀ ℕ
  ∀L A:ℕ,∀b:ℝ,10000≤L→0<A→0<b→∃t:ℝ,0<t∧t≤b∧t≤1/1000∧∀w e:ℝ,0<w→0<e→∃P:MvPolynomial (Fin 4) ℝ,∃c:D→ℕ→ℝ,(∀d,c d 0=leading.choose∧0<c d 0)∧∃s m:D→ℕ,(∀d,0< m d)∧∃a r:ℝ,0≤a∧0≤r∧∀ᶠ B:ℕ in atTop,let T:=⌊(B:ℝ)^(8/25:ℝ)⌋₊;∀C:ℝ,a≤C→∀J:ℕ,∀d:ℝ,0<d→∀ᶠ N:ℕ in atTop,(∑u∈range (J*N),cutModel.choose P m B L T (T/A) (A*T) t C w c s (min 3 ((u:ℝ)/((T:ℝ)*(N+1)))) u)/(N:ℝ)<J*(e+r/B)+d)

theorem main : H1 → H2 → H3 → OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1.H1 := by
  intro hrow hblock h hsd hsw hmp hmr
  exact h hmr hmp (hrow hmr) (hblock hsd hsw hmp hmr)

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1
