import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1
open Filter Topology Finset
open ArithmeticFunction (cardFactors)
open scoped Classical ComplexConjugate BigOperators SchwartzMap ArithmeticFunction.Moebius
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-!
改编自 OpenAI/math 的 JointDickman。由 Schwartz 权下的比较推出有限区间测试界。
-/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem grid : ∃ f : ℕ → ℝ → Set ℤ,
    f = (
      
      fun (B : ℕ) (t : ℝ) => {k : ℤ | (k:ℝ)*t ∈ Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B)}) := ⟨_,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem feature : ∃ f : ℝ → ℝ → ℝ → ℝ → ℝ → 𝓢(ℝ,ℝ) → 𝓢(ℝ,ℝ) → 𝓢(ℝ,ℝ) → (ℕ → ℝ) →
      ℕ → ℕ → (B : ℕ) → ℕ → ℝ → Finset ℤ → (ℤ → ℝ) → ((((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p) → Bool) → ℝ) → ((((Nat.primesLE ⌊Real.exp (4*(B:ℝ))⌋₊).filter fun p : ℕ => ((B^1000:ℕ):ℝ)<p) → Bool) → ℝ) → ℝ,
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
      let bernoulliSiteMass {ι : Type} [Fintype ι] [DecidableEq ι]
          (q : ι → ℝ) (x : ι → Bool) : ℝ := finiteProductMass (fun i => bernoulliBitMass (q i)) x
      let fairRetentionMass {ι : Type} [Fintype ι] [DecidableEq ι]
          (x y : ι → Bool) : ℝ := finiteProductMass (fun i => fairRetentionBitMass (x i)) y
      let retainedPrimeProduct (Q : Finset ℕ) (y : Q → Bool) : ℕ :=
        ∏ p, if y p then p.val else 1
      let optionCellMass {E A : Type} [Fintype E] [DecidableEq A] (v : E → ℝ) (cell : E → Option A) (a : A) : ℝ :=
        ∑ e, if cell e = some a then v e else 0
      let fullPrimeMass (Q : Finset ℕ) : (Q → Bool) → ℝ :=
        bernoulliSiteMass (fun p : Q => 1 / (p.val : ℝ))
      let logResidueCell {D : Type} (B q : ℕ) (lower upper : D → ℝ)
          (n : ℕ) : Option (D × (ZMod q)ˣ) :=
        if hn : n.Coprime q then
          if hi : ∃ d, Real.log n / B ∈ Set.Ioc (lower d) (upper d) then
            some (hi.choose, ZMod.unitOfCoprime n hn)
          else none
        else none
      let coefficientScale (B : ℕ) : ℝ :=
        Real.log (auxiliaryCutoff B) * auxiliaryRatio B ^ (1 / 2 : ℝ)
      let coefficientWeight (B n : ℕ) : ℝ :=
        coefficientScale B * roughSquarefreeWeight (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) n
      let coefficientDensity (c : ℕ → ℝ) (H B : ℕ) (s : ℝ) : ℝ :=
        coefficientScale B * roughDensityPolynomial c (Nat.primesLE (auxiliaryCutoff B)) (1 / 2) H (B * s)
      let subsetRetentionMass {α : Type} [DecidableEq α]
          (S T : Finset α) : ℝ := if T ⊆ S then (1 / 2 : ℝ)^S.card else 0
      let splitProductMass (P S : Finset ℕ) (n : ℕ) : ℝ :=
        ∑ A ∈ P.powerset, subsetRetentionMass S A*(if (∏ p ∈ A, p) = n then 1 else 0)
      let signedSplitProductMass (P : Finset ℕ) (g : Finset ℕ → ℝ) (n : ℕ) : ℝ :=
        ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p : ℝ)) S * g S *
          splitProductMass P S n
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
      let weightedGeometricArithmeticSum (B j : ℕ) (a b l u T t : ℝ)
          (S : Finset ℤ) (r : ℤ → ℝ) (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ w : ℝ → ℝ) : ℝ :=
        B*∑ k ∈ S, r k*
          ∑ c ∈ Ioc ⌊l*(Real.exp ((k : ℝ)*t)/T)⌋₊ ⌊u*(Real.exp ((k : ℝ)*t)/T)⌋₊,
          ∑ n₂ ∈ Ioc ⌊a*Real.exp ((k : ℝ)*t)⌋₊ ⌊b*Real.exp ((k : ℝ)*t)⌋₊,
          ∑ n₁ ∈ Ioc ⌊a*Real.exp ((k : ℝ)*t)⌋₊ ⌊b*Real.exp ((k : ℝ)*t)⌋₊,
            if n₁ = n₂+j*c then
              (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) n₁*
                w₁ (n₁/Real.exp ((k : ℝ)*t)))*
              (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) h) n₂*
                w₂ (n₂/Real.exp ((k : ℝ)*t)))*
              (coefficientWeight B c*w (c/(Real.exp ((k : ℝ)*t)/T)))
            else 0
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
      fun (a b l u t : ℝ) (x y w : 𝓢(ℝ,ℝ)) (c : ℕ → ℝ) (d m B j : ℕ) (T : ℝ)
          (S : Finset ℤ) (r : ℤ → ℝ) (g p : (auxiliaryPrimes B → Bool) → ℝ) =>
        let v := fun k : ℤ => r k*coefficientDensity c d B (Real.log (Real.exp ((k : ℝ)*t)/T)/B)
        let K := geometricWindowKernel m B t (Real.log a) (Real.log b) S
          (endpointSpatialWeight m B t (T/j) v x y w)
        T*|weightedGeometricArithmeticSum B j a b l u T t S r g p x y w-
          (singularSeries j/(j : ℝ))*(∑ i, ∑ k, fullPrimeMass (auxiliaryPrimes B) i*
            fullPrimeMass (auxiliaryPrimes B) k*g i*p k*primeCoarseKernel m B K i k)|) := ⟨_,rfl⟩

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
  (∀ a b l u t v R:ℝ,0<a→a≤b→0<l→l≤u→0<t→0<v→0≤R→∀ x y w:𝓢(ℝ,ℝ),(∀ i,i≤a∨b< i→x i=0)→(∀ i,i≤a∨b< i→y i=0)→(∀ i,i≤l∨u< i→w i=0)→∃ c:ℕ→ℝ,c 0=leading.choose∧0<c 0∧∃ d:ℕ,∃ e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ h:ℝ,0<h→∃ m:ℕ,0< m∧∀ᶠ B:ℕ in atTop,∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0<Q→j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→∀ T:ℝ,0<T→v*T≤j→∀ S:Finset ℤ,(∀ k∈S,k∈grid.choose B t)→(∀ k∈S,log (exp ((k:ℝ)*t)/T)∈Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→∀ r:ℤ→ℝ,(∀ k∈S,|r k|≤R)→∀ g p:_→ℝ,(∀ i,|g i|≤1)→(∀ i,|p i|≤1)→feature.choose a b l u t x y w c d m B j T S r g p≤e B+h*(T/j)*series.choose j)

def H2 : Prop :=
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∀ a b l u t v R:ℝ,0<a→a≤b→0<l→l≤u→0<t→0<v→0≤R→∀ x y w:𝓢(ℝ,ℝ),(∀ i,i≤a∨b< i→x i=0)→(∀ i,i≤a∨b< i→y i=0)→(∀ i,i≤l∨u< i→w i=0)→∃ c:ℕ→ℝ,c 0=leading.choose∧0<c 0∧∃ d:ℕ,∃ e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ h:ℝ,0<h→∃ m:ℕ,0< m∧∀ᶠ B:ℕ in atTop,∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0<Q→j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→∀ T:ℝ,0<T→v*T≤j→∀ S:Finset ℤ,(∀ k∈S,k∈grid.choose B t)→(∀ k∈S,log (exp ((k:ℝ)*t)/T)∈Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→∀ r:ℤ→ℝ,(∀ k∈S,|r k|≤R)→∀ g p:_→ℝ,(∀ i,|g i|≤1)→(∀ i,|p i|≤1)→feature.choose a b l u t x y w c d m B j T S r g p≤e B+h*(T/j)*series.choose j) →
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

theorem main : H1 → H2 → OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro hf h hd hw hp hr
  exact h hr hp (hf hd hw hp hr)

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
