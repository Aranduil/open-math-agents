import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 中 JointDickman 的
Counting 和 Amplification。先以有限和刻画采样误差和算术核，再分别估计其截范数
与中心化能量。最后一步用这些估计和斜坡逼近控制短区间的二次型。
-/

open Filter Topology Finset
open ArithmeticFunction (cardFactors)
open scoped Classical ComplexConjugate BigOperators SchwartzMap ArithmeticFunction.Moebius
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem cutModel :
    ∃ K : MvPolynomial (Fin 4) ℝ → ((Fin 4 →₀ ℕ) → ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ((Fin 4 →₀ ℕ) → ℕ → ℝ) → ((Fin 4 →₀ ℕ) → ℕ) → ℝ → ℕ → ℝ,
      K = (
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
        let subsetHitEquiv {α : Type} [DecidableEq α] (P : Finset α) :
            P.powerset ≃ (P → Bool) := {
          toFun S i := decide (i.val ∈ S.val)
          invFun f := ⟨P.filter (fun i => ∃ hi : i ∈ P, f ⟨i, hi⟩ = true),
            Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
          left_inv S := by
            apply Subtype.ext
            ext i
            simp only [Finset.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ⟨_, _, hi⟩
              exact hi
            · intro hi
              have hiP := Finset.mem_powerset.mp S.property hi
              exact ⟨hiP, hiP, hi⟩
          right_inv f := by
            funext i
            change decide (i.val ∈ P.filter (fun j => ∃ hj : j ∈ P, f ⟨j, hj⟩ = true)) = f i
            cases hf : f i <;> simp [Finset.mem_filter, i.property, hf] }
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
        let rootHitSet {ι : Type} [DecidableEq ι]
            (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (r : ZMod p) : Finset ι :=
          I.filter (fun i => root i = r)
        let rootHitType {ι : Type} [DecidableEq ι]
            (I : Finset ι) {p : ℕ} (root : ι → ZMod p) (r : ZMod p) : I.powerset :=
          ⟨rootHitSet I root r, mem_powerset.mpr (filter_subset _ _)⟩
        let blockSiteRoot (M p : ℕ) (i : Fin M) : ZMod p :=
          -((i.val+1 : ℕ) : ZMod p)
        let blockPrimeHit (M p : ℕ) (r : ZMod p) : (univ : Finset (Fin M)).powerset :=
          rootHitType univ (blockSiteRoot M p) r
        let cutSign (b : Bool) : ℝ := if b then 1 else -1
        let realBilinear {ι : Type} [Fintype ι]
            (K : ι → ι → ℝ) (f g : ι → ℝ) : ℝ :=
          ∑ i, ∑ j, K i j * f i * g j
        let finiteExpectation {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
          ∑ x, w x * f x
        let kernelCutMaximum {ι : Type} [Fintype ι] [DecidableEq ι] (K : ι → ι → ℝ) : ℝ :=
          (univ : Finset ((ι → Bool) × (ι → Bool))).sup' univ_nonempty
            (fun st => |realBilinear K (fun i => cutSign (st.1 i)) (fun j => cutSign (st.2 j))|)
        let kernelCutNorm {ι : Type} [Fintype ι] [DecidableEq ι] (K : ι → ι → ℝ) : ℝ :=
          kernelCutMaximum K / Fintype.card ι
        let realizedSiteKernel {ι A : Type} (E : ι → ι → A → A → ℝ) (x : ι → A) (i j : ι) : ℝ :=
          E i j (x i) (x j)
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
        let primeSiteTranspose {ι : Type} [DecidableEq ι]
            (I : Finset ι) (P : Finset ℕ) : (P → I.powerset) ≃ (I → P.powerset) :=
          (Equiv.piCongrRight (fun _ : P => subsetHitEquiv I)).trans
            ((Equiv.piComm (fun (_ : P) (_ : I) => Bool)).trans
              (Equiv.piCongrRight (fun _ : I => (subsetHitEquiv P).symm)))
        let BlockPrimePatterns (B M : ℕ) := auxiliaryPrimes B → (univ : Finset (Fin M)).powerset
        let arithmeticPrimePatterns (B M u : ℕ) : BlockPrimePatterns B M :=
          fun p => blockPrimeHit M p.val (u : ZMod p.val)
        let candidateCutoff {M : ℕ} (w : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
            (e : BlockCandidateIndex M) : ℝ :=
          w (candidateQuotient e)*v (candidateHigh e) (candidateQuotient e)*
            v (candidateLow e) (candidateQuotient e)
        let univPiEquiv (α β : Type) [Fintype α] :
            (↥(univ : Finset α) → β) ≃ (α → β) := {
          toFun f a := f ⟨a,mem_univ a⟩
          invFun f a := f a.val
          left_inv f := by funext a; rfl
          right_inv f := rfl }
        let blockPatternEquiv (B M : ℕ) :
            BlockPrimePatterns B M ≃ (Fin M → (auxiliaryPrimes B).powerset) :=
          (primeSiteTranspose (univ : Finset (Fin M)) (auxiliaryPrimes B)).trans
            (univPiEquiv (Fin M) ((auxiliaryPrimes B).powerset))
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
        let countingSiteError (P : MvPolynomial (Fin 4) ℝ)
            (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
            (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
            (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) : ℝ :=
          latentPrimeSiteKernel B L T H M τ C (rampedCandidateCutoff B T w σ) i k a b-
            countingSiteModel P m B L T H M τ C c D σ i k a b
        let countingArithmeticCutError (P : MvPolynomial (Fin 4) ℝ)
            (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M : ℕ) (τ C w : ℝ)
            (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ) (u : ℕ) : ℝ :=
          kernelCutNorm (realizedSiteKernel (countingSiteError P m B L T H M τ C w c D σ)
            (blockPatternEquiv B M (arithmeticPrimePatterns B M u)))
        countingArithmeticCutError) := by
  exact ⟨_, rfl⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem arithmeticModel :
    ∃ K : (ℕ → ℝ) → MvPolynomial (Fin 4) ℝ → ((Fin 4 →₀ ℕ) → ℕ) → ℕ → ℕ → ℕ → ℕ → (M : ℕ) → ℕ → ℝ → ℝ → ((Fin 4 →₀ ℕ) → ℕ → ℝ) → ((Fin 4 →₀ ℕ) → ℕ) → ℝ → Fin M → Fin M → ℝ,
      K = (
        let smoothCorrection (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
          ⟨fun n => if n = 0 then 0 else
            if n.primeFactors ⊆ E then (-z) ^ cardFactors n else 0, by simp⟩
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
        let coefficientScale (B : ℕ) : ℝ :=
          Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 2 : ℝ)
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
        let amplificationBump : ContDiffBump (11/8 : ℝ) := {
          rIn := 1/8
          rOut := 1/4
          rIn_pos := by norm_num
          rIn_lt_rOut := by norm_num }
        let finiteExpectation {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
          ∑ x, w x * f x
        let independentPrimeSetMass (B : ℕ) (R : (auxiliaryPrimes B).powerset) : ℝ :=
          bernoulliSubsetMass (auxiliaryPrimes B) (fun p => 1/(p : ℝ)) R.val
        let independentRootMean (B L : ℕ) (τ C : ℝ) : ℝ :=
          finiteExpectation (independentPrimeSetMass B)
            (fun R => regularResidueWeight B L τ C R.val)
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
        let subsetPrimeModel (B : ℕ)
            (K : (auxiliaryPrimes B → Bool) → (auxiliaryPrimes B → Bool) → ℝ)
            (S R : Finset ℕ) : ℝ :=
          K (fun p => decide (p.val ∈ S)) (fun p => decide (p.val ∈ R))
        let countingCandidateWithSeries (F : ℕ → ℝ)
            (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
            (B L j : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
            (D : (Fin 4 →₀ ℕ) → ℕ) (T σ : ℝ) (S R : Finset ℕ) : ℝ :=
          (independentRootMean B L τ C*(F j/(j : ℝ)))*
            subsetPrimeModel B (fun x y => countingPrimeKernel P m B j c D T σ y x) S R
        let countingSiteWithSeries (F : ℕ → ℝ)
            (P : MvPolynomial (Fin 4) ℝ) (m : (Fin 4 →₀ ℕ) → ℕ)
            (B L T H M : ℕ) (τ C : ℝ) (c : (Fin 4 →₀ ℕ) → ℕ → ℝ)
            (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
            (i k : Fin M) (a b : (auxiliaryPrimes B).powerset) : ℝ :=
          if i < k then
            if H < k.val-i.val ∧ k.val-i.val < T then
              countingCandidateWithSeries F P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
          else if k < i then
            if H < i.val-k.val ∧ i.val-k.val < T then
              countingCandidateWithSeries F P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
          else 0
        let countingArithmeticKernel (F : ℕ → ℝ) (P : MvPolynomial (Fin 4) ℝ)
            (m : (Fin 4 →₀ ℕ) → ℕ) (B L T H M u : ℕ) (τ C : ℝ)
            (c : (Fin 4 →₀ ℕ) → ℕ → ℝ) (D : (Fin 4 →₀ ℕ) → ℕ) (σ : ℝ)
            (i k : Fin M) : ℝ :=
          countingSiteWithSeries F P m B L T H M τ C c D σ i k
            ⟨coefficientPrimeSet B (u+(i.val+1)),by simp [coefficientPrimeSet]⟩
            ⟨coefficientPrimeSet B (u+(k.val+1)),by simp [coefficientPrimeSet]⟩
        countingArithmeticKernel) := by
  exact ⟨_, rfl⟩

theorem leading : ∃ c : ℝ, c =
    (∏' p : {p : ℕ // p.Prime},
      (1 + (1/2 : ℝ) / (p.val : ℝ)) * (1 - 1 / (p.val : ℝ)) ^ (1/2 : ℝ)) /
        Real.Gamma (1/2) := ⟨_, rfl⟩

theorem series : ∃ f : ℕ → ℝ, f = fun j : ℕ =>
    (j : ℝ)/j.totient * ∑' q : ℕ,
      if q.Coprime j then (μ q : ℝ)/(q.totient : ℝ)^2 else 0 := ⟨_, rfl⟩

theorem bin : ∃ f : (J : ℕ) → (Fin (J-1) → ℂ) → ℝ → ℕ → ℂ,
    f = fun (J : ℕ) (z : Fin (J-1) → ℂ) (x : ℝ) (n : ℕ) => if n = 0 then 0 else
      ∏ i, z i ^ (∑ p ∈ (Ioc ⌊x^(((i.val+1:ℕ):ℝ)/J)⌋₊
        ⌊x^((((i.val+1:ℕ):ℝ)+1)/J)⌋₊).filter Nat.Prime, n.factorization p) :=
  ⟨_, rfl⟩

theorem center : ∃ f : (J : ℕ) → (Fin (J-1) → ℂ) → ℂ → ℝ → ℝ → ℂ,
    f = fun (J : ℕ) (z : Fin (J-1) → ℂ) (v : ℂ) (a x : ℝ) =>
      (∑ n ∈ Ioc 0 ⌊a*x⌋₊, (bin.choose J z x n-v))/(a*x:ℂ) := ⟨_, rfl⟩

theorem energy : ∃ E : (J : ℕ) → (Fin (J-1) → ℂ) → ℂ → ℝ → (M : ℕ) → ℕ →
    (Fin M → Fin M → ℝ) → ℂ,
    E = fun (J : ℕ) (z : Fin (J-1) → ℂ) (v : ℂ) (x : ℝ) (M u : ℕ) (K : Fin M → Fin M → ℝ) =>
      let w := fun i : Fin M => bin.choose J z x (u+(i.val+1))-v
      ∑ i, ∑ j, (K i j : ℂ) * conj (w i) * w j := ⟨_, rfl⟩

open Real
theorem graphMean : ∃ q : ℕ → ℝ → ℝ → ℕ → ℕ → (ℕ → ℂ) → ℝ,
    q = (fun (B:ℕ)(t C:ℝ)(N A:ℕ)(f:ℕ→ℂ)↦
       let T:=⌊(B:ℝ)^(8/25:ℝ)⌋₊;let M:=A*T;let y:=B^1000
       let r:=(B:ℝ)/(1000*log B)
       let P:=(Nat.primesLE ⌊exp (4*(B:ℝ))⌋₊).filter fun p:ℕ↦(y:ℝ)<p
       let V:=(∏p∈P,p)*N;let S:=fun n:ℕ↦P.filter fun p↦p∣n
       let e:=fun i:ℕ↦(2:ℝ)^i*log y
       let R:=fun n:ℕ↦(∀i∈Icc 1 (10000:ℕ),let g:=(i:ℝ)/(10000:ℕ);let u:ℝ:=(if g<1 then (S n).filter fun p:ℕ↦log p≤(B:ℝ)^g else S n).card;(g/2-t)*log r≤u∧u≤(g/2+t)*log r)∧∀i,2/5*log (B/e i)-C≤(((S n).filter fun p:ℕ↦e i<log p).card:ℝ)
       let w:=fun n:ℕ↦if R n then r^(1/2:ℝ)*(1/2)^(S n).card else 0
       let v:=fun n:ℕ↦if R n then log y*r^(1/2:ℝ)*(if Disjoint n.primeFactors (Nat.primesLE y)then if Squarefree n then (1/2:ℝ)^cardFactors n else 0 else 0)else 0
       let h:ContDiffBump (11/8:ℝ):=⟨1/8,1/4,by norm_num,by norm_num⟩
       let U:=P.powerset;let p:=fun z:Finset ℕ↦∏i∈z,i
       let d:=fun z:Finset ℕ×Finset ℕ×Finset ℕ↦((p z.2.1:ℤ)-p z.2.2)/p z.1
       let G:=(U×ˢ U×ˢ U).filter fun z↦z.2.1≠z.2.2∧d z≠0∧(d z).natAbs<T∧(p z.2.1:ℤ)-p z.2.2=d z*p z.1∧(p z.2.1).Coprime (d z).natAbs
       let J:=fun x:ℕ↦(Icc (-(x:ℤ)) x).erase 0
       (∑s∈Icc (1-(M:ℤ)) V,∑j∈J T \ J (T/A),∑i∈(Icc 1 (M:ℤ)).filter (fun i↦i+j∈Icc 1 (M:ℤ)),if s+i∈Icc 1 (V:ℤ)then let n:=(s+i).toNat;(∑z∈G,let a:=p z.2.1;let b:=p z.2.2;let c:=p z.1;let m:=(c*(n/b)-1)/a;if d z=j∧n∈((Icc 1 (b*N)).filter fun x↦let l:=(c*(x/b)-1)/a;b∣x∧(a:ℤ)∣(x:ℤ)+d z∧a*l<N∧b*l<N) then h (log c/B)*v c*w m*(v a*w (n/b)*h (a/((T:ℝ)*c)))*(v b*w (((n:ℤ)+d z).toNat/a)*h (b/((T:ℝ)*c)))else 0)*(star (f n)*f ((n:ℤ)+j).toNat).re/((B:ℝ)*T*N)else 0)/(M:ℝ)) := ⟨_, rfl⟩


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
  (let D:=Fin 4 →₀ ℕ
  ∀L A:ℕ,∀b:ℝ,10000≤L→0<A→0<b→∃t:ℝ,0<t∧t≤b∧t≤1/1000∧∀w e:ℝ,0<w→0<e→∃P:MvPolynomial (Fin 4) ℝ,∃c:D→ℕ→ℝ,(∀d,c d 0=leading.choose∧0<c d 0)∧∃s m:D→ℕ,(∀d,0< m d)∧∃a r:ℝ,0≤a∧0≤r∧∀ᶠ B:ℕ in atTop,let T:=⌊(B:ℝ)^(8/25:ℝ)⌋₊;∀C:ℝ,a≤C→∀J:ℕ,∀d:ℝ,0<d→∀ᶠ N:ℕ in atTop,(∑u∈range (J*N),cutModel.choose P m B L T (T/A) (A*T) t C w c s (min 3 ((u:ℝ)/((T:ℝ)*(N+1)))) u)/(N:ℝ)<J*(e+r/B)+d)

def H2 : Prop :=
  (∀ z:ℝ,z=1/4∨z=1/2→∃ c:ℕ→ℝ,c 0=(∏' p:{p:ℕ // p.Prime},(1+z/(p.val:ℝ))*(1-1/(p.val:ℝ))^z)/Real.Gamma z∧0<c 0∧∀ H:ℕ,∃ C:ℝ,0≤C∧∀ Y:ℝ,3≤Y→|(∑ n∈Ioc 0 ⌊Y⌋₊,if Squarefree n then z^cardFactors n else 0)- Y*∑ j∈range (H+1),c j*(log Y)^(z-1-j)|≤C*Y*(log Y)^(z-2-H)) →
  (∀ z:ℝ,z=1/4∨z=1/2→∀ C D:ℝ,0<C→0≤D→∃ K:ℝ,0≤K∧∀ Y:ℝ,3≤Y→∀ q:ℕ,∀ [NeZero q],(q:ℝ)≤(log Y)^C→∀ χ:DirichletCharacter ℂ q,χ≠1→‖∑ n∈Ioc 0 ⌊Y⌋₊,((if Squarefree n then z^cardFactors n else 0:ℝ):ℂ)*χ (n:ZMod q)‖≤K*Y*(log Y)^(-D)) →
  ((Tendsto (fun x:ℝ=> log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ))) atTop (𝓝 (exp (-eulerMascheroniConstant))))∧(∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x)∧(∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1→∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t|≤X→R≤∑ p∈(Icc 2 ⌊X⌋₊).filter Nat.Prime,(1-((if p=0 then 0 else χ (p:ZMod q))*Complex.exp (-((t*log p:ℝ):ℂ)*Complex.I)).re)/(p:ℝ))∧(∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ))) →
  (let D:=Fin 4 →₀ ℕ
  ∀J:ℕ,0<J→∀z:Fin (J-1)→ℂ,(∀i,‖z i‖=1)→∀v:ℂ,‖v‖≤1→(∀a:ℝ,0<a→Tendsto (center.choose J z v a) atTop (𝓝 0))→∀P:MvPolynomial (Fin 4) ℝ,∀m:D→ℕ,(∀d,0< m d)→∀c:D→ℕ→ℝ,(∀d,c d 0=leading.choose)→∀s:D→ℕ,∀h k:ℝ,0<h→0<k→∀x:ℕ→ℝ,∀T H R M:ℕ→ℕ,∀L:ℕ,∀t C:ℝ,Tendsto x atTop atTop→Tendsto R atTop atTop→Tendsto (fun i↦(R i:ℝ)/T i) atTop (𝓝 0)→(∀ᶠ i in atTop,0<T i∧log (T i)≤(i:ℝ)/10∧h*T i≤H i)→(∀ᶠ i in atTop,0<M i)→∀e:ℝ,0<e→∀ᶠ i in atTop,∀ᶠ n in atTop,∀f:ℕ→ℝ,(∀u,|f u|≤3)→
  (∑u∈range ⌊k*T i*x n⌋₊,|(energy.choose J z v (x n) (M i) u (arithmeticModel.choose series.choose P m i L (T i) (H i) (M i) u t C c s (f u))).re|/(M i:ℝ))/(T i*x n)<e)

def H3 : Prop :=
  (let D:=Fin 4 →₀ ℕ
  ∀L A:ℕ,∀b:ℝ,10000≤L→0<A→0<b→∃t:ℝ,0<t∧t≤b∧t≤1/1000∧∀w e:ℝ,0<w→0<e→∃P:MvPolynomial (Fin 4) ℝ,∃c:D→ℕ→ℝ,(∀d,c d 0=leading.choose∧0<c d 0)∧∃s m:D→ℕ,(∀d,0< m d)∧∃a r:ℝ,0≤a∧0≤r∧∀ᶠ B:ℕ in atTop,let T:=⌊(B:ℝ)^(8/25:ℝ)⌋₊;∀C:ℝ,a≤C→∀J:ℕ,∀d:ℝ,0<d→∀ᶠ N:ℕ in atTop,(∑u∈range (J*N),cutModel.choose P m B L T (T/A) (A*T) t C w c s (min 3 ((u:ℝ)/((T:ℝ)*(N+1)))) u)/(N:ℝ)<J*(e+r/B)+d) →
  (let D:=Fin 4 →₀ ℕ
  ∀J:ℕ,0<J→∀z:Fin (J-1)→ℂ,(∀i,‖z i‖=1)→∀v:ℂ,‖v‖≤1→(∀a:ℝ,0<a→Tendsto (center.choose J z v a) atTop (𝓝 0))→∀P:MvPolynomial (Fin 4) ℝ,∀m:D→ℕ,(∀d,0< m d)→∀c:D→ℕ→ℝ,(∀d,c d 0=leading.choose)→∀s:D→ℕ,∀h k:ℝ,0<h→0<k→∀x:ℕ→ℝ,∀T H R M:ℕ→ℕ,∀L:ℕ,∀t C:ℝ,Tendsto x atTop atTop→Tendsto R atTop atTop→Tendsto (fun i↦(R i:ℝ)/T i) atTop (𝓝 0)→(∀ᶠ i in atTop,0<T i∧log (T i)≤(i:ℝ)/10∧h*T i≤H i)→(∀ᶠ i in atTop,0<M i)→∀e:ℝ,0<e→∀ᶠ i in atTop,∀ᶠ n in atTop,∀f:ℕ→ℝ,(∀u,|f u|≤3)→
  (∑u∈range ⌊k*T i*x n⌋₊,|(energy.choose J z v (x n) (M i) u (arithmeticModel.choose series.choose P m i L (T i) (H i) (M i) u t C c s (f u))).re|/(M i:ℝ))/(T i*x n)<e) →
  ∀J:ℕ,0<J→let D:=Fin (J-1)→ℂ;let L:=fun(z:D)(x:ℝ)(n:ℕ)↦if n=0 then 0 else ∏i,z i^(∑p∈(Ioc ⌊x^(((i.val+1:ℕ):ℝ)/J)⌋₊ ⌊x^((((i.val+1:ℕ):ℝ)+1)/J)⌋₊).filter Nat.Prime,n.factorization p)
    ∀w:D,(∀i,‖w i‖=1)→∀u:ℂ,‖u‖≤1→(∀a:ℝ,0<a→Tendsto (fun x:ℝ↦(∑n∈Ioc 0 ⌊a*x⌋₊,(L w x n-u))/(a*x:ℂ)) atTop (𝓝 0))→
    ∀A:ℕ,0<A→∃t:ℝ,0<t∧t≤1/1000∧∀e:ℝ,0<e→∀ᶠ C:ℝ in atTop,∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,graphMean.choose B t C N A (fun n↦L w N n-u)<e

theorem main : H1 → H2 → H3 → OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1.H3 := by
  intro hs hm ht hd hw h
  have hp := ht (hs hd hw h.1 h.2.1) (hm hd hw h)
  rw [graphMean.choose_spec] at hp
  rw [OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1.graphMean.choose_spec]
  exact hp

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
