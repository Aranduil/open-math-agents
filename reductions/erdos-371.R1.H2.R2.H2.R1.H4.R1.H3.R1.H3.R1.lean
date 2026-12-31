import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1

/-!
改编自 OpenAI/math 的 JointDickman.Counting。固定参数后，有限图核与隐变量候选核
在截范数下的平均误差趋于零。用该估计、采样和中心化能量估计控制算术区间均值。
-/
open Filter Topology Finset
open ArithmeticFunction (cardFactors)
open scoped Classical ComplexConjugate BigOperators SchwartzMap
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem latentError :
    ∃ K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ,
      K = (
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
        let arithmeticResidueWeight (B L : ℕ) (τ C : ℝ) (n : ℕ) : ℝ :=
          regularResidueWeight B L τ C (coefficientPrimeSet B n)
        let amplificationBump : ContDiffBump (11/8 : ℝ) := {
          rIn := 1/8
          rOut := 1/4
          rIn_pos := by norm_num
          rIn_lt_rOut := by norm_num }
        let amplificationOuterWeight (B c : ℕ) : ℝ :=
          amplificationBump (Real.log c / B)
        let amplificationInnerWeight (T a c : ℕ) : ℝ :=
          amplificationBump ((a : ℝ) / ((T : ℝ)*c))
        let divisorEdgeInverse (a b c n : ℕ) : ℕ := (c*(n/b)-1)/a
        let divisorEdgeNew (a b c N : ℕ) (j : ℤ) : Finset ℕ :=
          (Icc 1 (b*N)).filter (fun n => b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j ∧
            a*divisorEdgeInverse a b c n < N ∧ b*divisorEdgeInverse a b c n < N)
        let arithmeticGraphPairWeight (B L : ℕ) (τ C : ℝ)
            (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (a b c : ℕ) (j : ℤ) (n : ℕ) : ℝ :=
          (u c * regularCoefficientWeight B L τ C c *
            arithmeticResidueWeight B L τ C (divisorEdgeInverse a b c n)) *
          (regularCoefficientWeight B L τ C a * arithmeticResidueWeight B L τ C (n/b) * v a c) *
          (regularCoefficientWeight B L τ C b *
            arithmeticResidueWeight B L τ C (((n : ℤ)+j).toNat/a) * v b c)
        let coefficientPairLag (D A E : Finset ℕ) : ℤ :=
          (((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ))/(∏ p ∈ D, p : ℕ)
        let GraphCoefficientAdmissible (T : ℕ) (D A E : Finset ℕ) : Prop :=
          A ≠ E ∧ coefficientPairLag D A E ≠ 0 ∧ (coefficientPairLag D A E).natAbs < T ∧
            ((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ) = coefficientPairLag D A E*(∏ p ∈ D, p : ℕ) ∧
            (∏ p ∈ A, p).Coprime (coefficientPairLag D A E).natAbs
        let GraphCoefficientTriple := Finset ℕ × (Finset ℕ × Finset ℕ)
        let arithmeticGraphTriples (B T : ℕ) : Finset GraphCoefficientTriple :=
          ((auxiliaryPrimes B).powerset ×ˢ
            ((auxiliaryPrimes B).powerset ×ˢ (auxiliaryPrimes B).powerset)).filter
              (fun i => GraphCoefficientAdmissible T i.1 i.2.1 i.2.2)
        let graphTripleLag (i : GraphCoefficientTriple) : ℤ :=
          coefficientPairLag i.1 i.2.1 i.2.2
        let graphTripleEdges (N : ℕ) (i : GraphCoefficientTriple) : Finset ℕ :=
          divisorEdgeNew (∏ p ∈ i.2.1, p) (∏ p ∈ i.2.2, p) (∏ p ∈ i.1, p) N (graphTripleLag i)
        let graphTripleWeight (B L : ℕ) (τ C : ℝ) (T : ℕ)
            (i : GraphCoefficientTriple) (n : ℕ) : ℝ :=
          arithmeticGraphPairWeight B L τ C (amplificationOuterWeight B) (amplificationInnerWeight T)
            (∏ p ∈ i.2.1, p) (∏ p ∈ i.2.2, p) (∏ p ∈ i.1, p) (graphTripleLag i) n
        let rawArithmeticGraphKernel (B L : ℕ) (τ C : ℝ) (T N : ℕ)
            (j : ℤ) (n : ℕ) : ℝ :=
          ∑ i ∈ arithmeticGraphTriples B T,
            if graphTripleLag i = j ∧ n ∈ graphTripleEdges N i then graphTripleWeight B L τ C T i n else 0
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
        let finiteCandidateCutoff {M : ℕ} (B T N u : ℕ)
            (e : BlockCandidateIndex M) : ℝ :=
          if candidateQuotient e*(u+(e.1.1.val+1)) < candidateLow e*(N+1) then
            candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e else 0
        let finiteGraphKernel (B L T H M N u : ℕ) (τ C : ℝ) (i k : Fin M) : ℝ :=
          if H < ((k.val : ℤ)-i.val).natAbs then
            rawArithmeticGraphKernel B L τ C T N ((k.val : ℤ)-i.val) (u+(i.val+1))/(B : ℝ)
          else 0
        let finiteGraphLatentError (B L T H M N u : ℕ) (τ C : ℝ) : ℝ :=
          kernelCutNorm (fun i k => finiteGraphKernel B L T H M N u τ C i k-
            latentCandidateKernel B L T H M τ C (fun i => coefficientPrimeSet B (u+(i.val+1)))
              (finiteCandidateCutoff B T N u) i k)
        finiteGraphLatentError) := by
  exact ⟨_, rfl⟩

open Real

def H1 : Prop :=
  ∀L:ℕ,1≤L→∀t:ℝ,0≤t→t≤1/1000→∃E:ℕ→ℝ,Tendsto E atTop (𝓝 0)∧
  ∀ᶠ B:ℕ in atTop,∀C:ℝ,∀T H M:ℕ,0<T→(T:ℝ)≤exp ((1/10:ℝ)*B)→T≤B^1000→0<M→M≤B^2→(M:ℝ)≤exp B→
  ∀e:ℝ,0<e→∀ᶠ K:ℕ in atTop,∀N:ℕ,(∑u∈range K,latentError.choose B L T H M N u t C)/(K:ℝ)<E B+e

def H2 : Prop :=
  (∀L:ℕ,1≤L→∀t:ℝ,0≤t→t≤1/1000→∃E:ℕ→ℝ,Tendsto E atTop (𝓝 0)∧
  ∀ᶠ B:ℕ in atTop,∀C:ℝ,∀T H M:ℕ,0<T→(T:ℝ)≤exp ((1/10:ℝ)*B)→T≤B^1000→0<M→M≤B^2→(M:ℝ)≤exp B→
  ∀e:ℝ,0<e→∀ᶠ K:ℕ in atTop,∀N:ℕ,(∑u∈range K,latentError.choose B L T H M N u t C)/(K:ℝ)<E B+e) →
  (let D:=Fin 4 →₀ ℕ
  ∀L A:ℕ,∀b:ℝ,10000≤L→0<A→0<b→∃t:ℝ,0<t∧t≤b∧t≤1/1000∧∀w e:ℝ,0<w→0<e→∃P:MvPolynomial (Fin 4) ℝ,∃c:D→ℕ→ℝ,(∀d,c d 0=leading.choose∧0<c d 0)∧∃s m:D→ℕ,(∀d,0< m d)∧∃a r:ℝ,0≤a∧0≤r∧∀ᶠ B:ℕ in atTop,let T:=⌊(B:ℝ)^(8/25:ℝ)⌋₊;∀C:ℝ,a≤C→∀J:ℕ,∀d:ℝ,0<d→∀ᶠ N:ℕ in atTop,(∑u∈range (J*N),cutModel.choose P m B L T (T/A) (A*T) t C w c s (min 3 ((u:ℝ)/((T:ℝ)*(N+1)))) u)/(N:ℝ)<J*(e+r/B)+d) →
  (let D:=Fin 4 →₀ ℕ
  ∀J:ℕ,0<J→∀z:Fin (J-1)→ℂ,(∀i,‖z i‖=1)→∀v:ℂ,‖v‖≤1→(∀a:ℝ,0<a→Tendsto (center.choose J z v a) atTop (𝓝 0))→∀P:MvPolynomial (Fin 4) ℝ,∀m:D→ℕ,(∀d,0< m d)→∀c:D→ℕ→ℝ,(∀d,c d 0=leading.choose)→∀s:D→ℕ,∀h k:ℝ,0<h→0<k→∀x:ℕ→ℝ,∀T H R M:ℕ→ℕ,∀L:ℕ,∀t C:ℝ,Tendsto x atTop atTop→Tendsto R atTop atTop→Tendsto (fun i↦(R i:ℝ)/T i) atTop (𝓝 0)→(∀ᶠ i in atTop,0<T i∧log (T i)≤(i:ℝ)/10∧h*T i≤H i)→(∀ᶠ i in atTop,0<M i)→∀e:ℝ,0<e→∀ᶠ i in atTop,∀ᶠ n in atTop,∀f:ℕ→ℝ,(∀u,|f u|≤3)→
  (∑u∈range ⌊k*T i*x n⌋₊,|(energy.choose J z v (x n) (M i) u (arithmeticModel.choose series.choose P m i L (T i) (H i) (M i) u t C c s (f u))).re|/(M i:ℝ))/(T i*x n)<e) →
  ∀J:ℕ,0<J→let D:=Fin (J-1)→ℂ;let L:=fun(z:D)(x:ℝ)(n:ℕ)↦if n=0 then 0 else ∏i,z i^(∑p∈(Ioc ⌊x^(((i.val+1:ℕ):ℝ)/J)⌋₊ ⌊x^((((i.val+1:ℕ):ℝ)+1)/J)⌋₊).filter Nat.Prime,n.factorization p)
    ∀w:D,(∀i,‖w i‖=1)→∀u:ℂ,‖u‖≤1→(∀a:ℝ,0<a→Tendsto (fun x:ℝ↦(∑n∈Ioc 0 ⌊a*x⌋₊,(L w x n-u))/(a*x:ℂ)) atTop (𝓝 0))→
    ∀A:ℕ,0<A→∃t:ℝ,0<t∧t≤1/1000∧∀e:ℝ,0<e→∀ᶠ C:ℝ in atTop,∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,graphMean.choose B t C N A (fun n↦L w N n-u)<e

theorem main : H1 → H2 → OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1.H3 := by
  intro fluctuation transfer
  exact transfer fluctuation

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H3_R1
