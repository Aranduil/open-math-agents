import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1

/-!
改编自 OpenAI/math 的 TwoPointCorrelations 及 JointDickman。
分别估计 Halász 均值、分箱余因子、Mellin 频带上的谱能量，再推导扭转短区间均方。
-/
open Filter Topology Finset Real
open scoped ComplexConjugate

open scoped Classical
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
set_option maxHeartbeats 800000 in
theorem distChar : ∃ f : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ → ℝ,
    f = (fun (q : ℕ) (χ : DirichletCharacter ℂ q) (X t : ℝ) =>
      ∑ p∈(Icc 2 ⌊X⌋₊).filter Nat.Prime,
        (1-((if p=0 then 0 else χ (p:ZMod q))*Complex.exp (-((t*log p:ℝ):ℂ)*Complex.I)).re)/(p:ℝ)) := ⟨_,rfl⟩
set_option maxHeartbeats 800000 in
theorem multLaw : ∃ f : (ℕ → ℂ) → Prop,
    f = (fun f : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m * f n) := ⟨_,rfl⟩
set_option maxHeartbeats 800000 in
theorem lastP : ∃ f : ℝ → ℝ,
    f = (fun H : ℝ => H^(1/2 : ℝ)) := ⟨_,rfl⟩
set_option maxHeartbeats 800000 in
theorem res : ∃ f : ℝ → ℝ → ℝ,
    f = (let mrtBaseResolution (P Q η : ℝ) : ℝ :=   Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
      fun P Q : ℝ => mrtBaseResolution P Q (1/12)) := ⟨_,rfl⟩
set_option maxHeartbeats 800000 in
theorem bins : ∃ f : ℝ → ℝ → ℝ → ℕ → Finset ℕ,
    f = (let auxiliaryLogBins (H α β X : ℝ) : Finset ℕ :=   Icc ⌊H*Real.log (X^α)⌋₊ ⌊H*Real.log (X^β)⌋₊
      fun (H a b : ℝ) (N : ℕ) => auxiliaryLogBins H a b N) := ⟨_,rfl⟩
theorem bandUpper (Q : ℝ) (j : ℕ) (hj : 1 ≤ j)
    (hlogQ : 1 ≤ Real.log Q) : (j : ℝ) ≤ Real.log (Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q) ^ j)) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  simp only [Real.log_exp]
  calc
    (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
      simpa using pow_le_pow_right₀ hj1 (show 1 ≤ 4 * j + 2 by omega)
    _ ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q ^ j := by
      have hh := one_le_pow₀ (n := j) hlogQ
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ j) (4 * j + 2)]
theorem bandExists (Q Y : ℝ) (hQ : 1 ≤ Real.log Q) :
    ∃ j : ℕ, Y < Real.log (Real.exp (((j+1 : ℕ) : ℝ) ^ (4 * (j+1) + 2) * (Real.log Q) ^ (j+1))) := by
  obtain ⟨j, hj⟩ := exists_nat_gt Y
  refine ⟨j, hj.trans_le ?_⟩
  have hjs : (j : ℝ) ≤ (j+1 : ℕ) := by exact_mod_cast (show j ≤ j+1 by omega)
  exact hjs.trans (bandUpper Q (j+1) (by omega) hQ)
set_option maxHeartbeats 800000 in
theorem band : ∃ f : ℝ → (Q : ℝ) → 1 ≤ log Q → ℕ → (ℕ → ℂ) → Set ℝ,
    f = (let mrtExponentialPolynomial {ι : Type} (S : Finset ι)     (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) : ℂ :=   ∑ i ∈ S, a i * Complex.exp ((freq i * t : ℝ) * Complex.I)
      let sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
      let mrtPrimeBand (P Q : ℝ) : Finset ℕ :=   sievePrimesUpTo Q \ sievePrimesUpTo P
      let mrtSmallFrequencyBand {κ : Type} (K : ℕ → Finset κ)     (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=   {t | ∀ k ∈ K j, ‖Q j k t‖ ≤ A j k}
      let mrtNoSmallBand {κ : Type} (K : ℕ → Finset κ)     (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) : Set ℝ :=   (⋃ j ∈ range J, mrtSmallFrequencyBand K Q A j)ᶜ
      let mrtBandLower (P Q : ℝ) (j : ℕ) : ℝ :=   Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q) ^ (j - 1) * Real.log P)
      let mrtBandUpper (Q : ℝ) (j : ℕ) : ℝ :=   Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q) ^ j)
      let mrtFrequencyExponent (η : ℝ) (j : ℕ) : ℝ :=   1 / 4 - η * (1 + 1 / (2 * ((j : ℝ) + 1)))
      let mrtPrimeLogBin (H : ℝ) (p : ℕ) : ℕ :=   ⌊H * Real.log (p : ℝ)⌋₊
      let mrtPrimeLogLower (H : ℝ) (k : ℕ) : ℝ :=   Real.exp ((k : ℝ) / H)
      let mrtLogBins (H P Q : ℝ) : Finset ℕ :=   Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊
      let mrtBaseResolution (P Q η : ℝ) : ℝ :=   Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
      let mrtResolution (P Q η : ℝ) (j : ℕ) : ℝ :=   (j : ℝ) ^ 2 * mrtBaseResolution P Q η
      fun (P Q : ℝ) (h : 1 ≤ log Q) (N : ℕ) (F : ℕ → ℂ) =>
        let J := Nat.find (bandExists Q (Real.sqrt (log N)) h)
        let keys := fun j : ℕ => mrtLogBins (mrtResolution P Q (1/12) (j+1))
          (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))
        let poly := fun j k t =>
          mrtExponentialPolynomial
            ((mrtPrimeBand (mrtBandLower P Q (j+1)) (mrtBandUpper Q (j+1))).filter
              (fun p => mrtPrimeLogBin (mrtResolution P Q (1/12) (j+1)) p = k))
            (fun p => F p / (p : ℂ)) (fun p => -Real.log (p : ℝ)) t
        let cutoff := fun j k => Real.exp (-mrtFrequencyExponent (1/12) j *
          Real.log (mrtPrimeLogLower (mrtResolution P Q (1/12) (j+1)) k))
        mrtNoSmallBand keys poly cutoff J) := ⟨_,rfl⟩
set_option maxHeartbeats 800000 in
theorem cof : ∃ f : ℝ → ℝ → ℝ → ℕ → (ℕ → ℂ) → ℕ → ℝ → ℂ,
    f = (let finitePrimeDivisorCount (P : Finset ℕ) (n : ℕ) : ℕ :=   ∑ p ∈ P, if p ∣ n then 1 else 0
      let mrtDirichletAtom (F : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=   F n / (n : ℂ) * Complex.exp (((-Real.log (n : ℝ)) * t : ℝ) * Complex.I)
      let mrtCofactorPolynomial (P : Finset ℕ) (F : ℕ → ℂ)     (N : ℕ) (a t : ℝ) : ℂ :=   ∑ m ∈ Icc 1 (4 * N),     if (N : ℝ) < a * m ∧ a * m ≤ 2 * N then       mrtDirichletAtom F m t / ((finitePrimeDivisorCount P m + 1 : ℕ) : ℂ)     else 0
      let sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
      let mrtPrimeBand (P Q : ℝ) : Finset ℕ :=   sievePrimesUpTo Q \ sievePrimesUpTo P
      let mrtPrimeLogLower (H : ℝ) (k : ℕ) : ℝ :=   Real.exp ((k : ℝ) / H)
      fun (H a b : ℝ) (N : ℕ) (F : ℕ → ℂ) (k : ℕ) =>
        mrtCofactorPolynomial (mrtPrimeBand ((N:ℝ)^a) ((N:ℝ)^b)) F N (mrtPrimeLogLower H k)) := ⟨_,rfl⟩
set_option maxHeartbeats 800000 in
theorem wm : ∃ f : (J : ℕ) → Finset ℕ → ℝ → ℝ → ℝ → ℕ → ℝ → (Fin (J-1) → ℂ) → (ℕ → ℝ) → ℕ → ℝ → ℂ,
    f = (let finitePrimeWeight (P : Finset ℕ) (t : ℕ → ℝ) : ArithmeticFunction ℝ :=   ⟨fun n => if n = 0 then 0 else ∏ p ∈ P, if p ∣ n then t p else 1, by simp⟩
      fun (J : ℕ) (E : Finset ℕ) (H a b : ℝ) (N : ℕ) (x : ℝ) (z : Fin (J-1) → ℂ) (w : ℕ → ℝ) =>
        cof.choose H a b N (fun n => bin.choose J z x n * (finitePrimeWeight E w n : ℂ))) := ⟨_,rfl⟩
set_option maxHeartbeats 800000 in
theorem loss : ∃ f : ℝ → (H : ℝ) → 1 ≤ log (lastP.choose H) → ℕ → (ℕ → ℂ) → Set ℝ → ℝ → ℝ,
    f = (let angularMellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=   ∑ n ∈ S, (a n / (n : ℂ)) * Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
      let mrtBaseResolution (P Q η : ℝ) : ℝ :=   Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
      let mellinFirstPrime (H : ℝ) : ℝ := (Real.log H)^(300000 : ℝ)
      let mellinLastPrime (H : ℝ) : ℝ := H^(1/2 : ℝ)
      let mellinResolution (H : ℝ) : ℝ :=   mrtBaseResolution (mellinFirstPrime H) (mellinLastPrime H) (1/12)
      let canonicalAffineBase (C H : ℝ) : ℝ :=   5632*Real.exp 1*(8/mellinFirstPrime H+4/mellinResolution H)+     2048*Real.exp 2/mellinResolution H+4/mellinFirstPrime H+     96*Real.exp 1*C*Real.log (mellinFirstPrime H)/Real.log (mellinLastPrime H)
      let canonicalAffineSlope (C H : ℝ) : ℝ :=   5632*Real.exp 1*(8/mellinFirstPrime H+4/mellinResolution H)+     2048*Real.exp 2*mellinLastPrime H/mellinResolution H+4/mellinFirstPrime H+     48*Real.exp 1*C*Real.log (mellinFirstPrime H)/Real.log (mellinLastPrime H)
      fun (C H : ℝ) (h : 1 ≤ log (lastP.choose H)) (N : ℕ) (F : ℕ → ℂ) (S : Set ℝ) (T : ℝ) =>
        (∫ t in S, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) -
        (4*(∫ t in S ∩ band.choose (mellinFirstPrime H) (lastP.choose H) h N F,
          ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2)+
        canonicalAffineBase C H+canonicalAffineSlope C H*T/N)) := ⟨_,rfl⟩
set_option maxHeartbeats 800000 in
theorem powerLoss : ∃ f : ℝ → ℝ → ℝ → ℕ → (ℕ → ℂ) → Set ℝ → ℝ → ℝ → ℝ,
    f = (let angularMellinPolynomial (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=   ∑ n ∈ S, (a n / (n : ℂ)) * Complex.exp (((-Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)
      let sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
      let mrtPrimeBand (P Q : ℝ) : Finset ℕ :=   sievePrimesUpTo Q \ sievePrimesUpTo P
      let mrtPrimeAvoids (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n
      fun (H a b : ℝ) (N : ℕ) (F : ℕ → ℂ) (E : Set ℝ) (D c : ℝ) =>
        let P := mrtPrimeBand ((N:ℝ)^a) ((N:ℝ)^b)
        (∫ t in E, ‖angularMellinPolynomial (Ioc N (2*N)) F t‖^2) -
        (22528*Real.exp 1/H+D*c^2+
        48*Real.exp 1*((@Finset.filter ℕ (mrtPrimeAvoids P) (fun _ => Classical.propDecidable _) (Ioc N (2*N))).card:ℝ)/N)) := ⟨_,rfl⟩

def H1 : Prop :=
  ∃ C b:ℝ,0<C∧∀ N:ℕ,b≤N→∀ f:ℕ→ℂ,f 1=1→(∀ m n:ℕ,0< m→0<n→m.Coprime n→f (m*n)=f m*f n)→(∀ n:ℕ,0<n→‖f n‖≤1)→∀ M:ℝ,0≤M→(∀ t∈Set.Icc (-(log N^8)) (log N^8),M≤∑ p∈(range (N+1)).filter Nat.Prime,(1-(f p*conj (Complex.exp (((t*log p:ℝ):ℂ)*Complex.I))).re)/(p:ℝ))→‖∑ n∈Icc 1 N,f n‖≤C*N*((M+1)*exp (-M)+log (log N)/log N)

def H2 : Prop :=
  (∃ C b:ℝ,0<C∧∀ N:ℕ,b≤N→∀ f:ℕ→ℂ,f 1=1→(∀ m n:ℕ,0< m→0<n→m.Coprime n→f (m*n)=f m*f n)→(∀ n:ℕ,0<n→‖f n‖≤1)→∀ M:ℝ,0≤M→(∀ t∈Set.Icc (-(log N^8)) (log N^8),M≤∑ p∈(range (N+1)).filter Nat.Prime,(1-(f p*conj (Complex.exp (((t*log p:ℝ):ℂ)*Complex.I))).re)/(p:ℝ))→‖∑ n∈Icc 1 N,f n‖≤C*N*((M+1)*exp (-M)+log (log N)/log N)) →
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ)) →
  (∀ J:ℕ,0<J→∀ E:Finset ℕ,(∀ p∈E,p.Prime)→∀ A H a b:ℝ,0<A→2≤H→0<a→a≤b→a≤1/J→b<1/12→∀ e:ℝ,0<e→∃ T:ℝ,0<T∧∀ᶠ N:ℕ in atTop,∀ x:ℝ,N/A≤x→∀ z:Fin (J-1)→ℂ,(∀ i,‖z i‖≤1)→∀ w:ℕ→ℝ,(∀ p∈E,0≤w p∧w p≤1)→∀ k∈bins.choose H a b N,∀ t:ℝ,T≤|t|→|t|≤N→‖wm.choose J E H a b N x z w k t‖≤e)

def H3 : Prop :=
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ)) →
  ((∃ C:ℝ,0<C∧∀ᶠ H:ℝ in atTop,∀ h:1≤log (lastP.choose H),∀ᶠ N:ℕ in atTop,∀ F:ℕ→ℂ,multLaw.choose F→(∀ n,‖F n‖≤1)→∀ S:Set ℝ,∀ T:ℝ,MeasurableSet S→0<T→S⊆Set.Ioc (-T) T→loss.choose C H h N F S T≤0) ∧
  (∀ P Q H:ℝ,2*exp 1≤P→P≤Q→1≤log P→∀ h:1≤log Q,2≤res.choose P Q→2≤H→∀ a b:ℝ,0<a→a≤b→b<1/12→∃ D:ℝ,0<D∧∀ e:ℝ,0<e→∀ᶠ N:ℕ in atTop,∀ F:ℕ→ℂ,multLaw.choose F→(∀ n,‖F n‖≤1)→∀ E:Set ℝ,∀ T c:ℝ,MeasurableSet E→0<T→T≤N→E⊆Set.Ioc (-T) T→E⊆band.choose P Q h N F→(∀ k∈bins.choose H a b N,∀ t∈E,‖cof.choose H a b N F k t‖≤c)→powerLoss.choose H a b N F E D c≤e))

def H4 : Prop :=
  (∃ C:ℝ,0<C∧∀ᶠ H:ℝ in atTop,∀ h:1≤log (lastP.choose H),∀ᶠ N:ℕ in atTop,∀ F:ℕ→ℂ,multLaw.choose F→(∀ n,‖F n‖≤1)→∀ S:Set ℝ,∀ T:ℝ,MeasurableSet S→0<T→S⊆Set.Ioc (-T) T→loss.choose C H h N F S T≤0) →
  (∀ P Q H:ℝ,2*exp 1≤P→P≤Q→1≤log P→∀ h:1≤log Q,2≤res.choose P Q→2≤H→∀ a b:ℝ,0<a→a≤b→b<1/12→∃ D:ℝ,0<D∧∀ e:ℝ,0<e→∀ᶠ N:ℕ in atTop,∀ F:ℕ→ℂ,multLaw.choose F→(∀ n,‖F n‖≤1)→∀ E:Set ℝ,∀ T c:ℝ,MeasurableSet E→0<T→T≤N→E⊆Set.Ioc (-T) T→E⊆band.choose P Q h N F→(∀ k∈bins.choose H a b N,∀ t∈E,‖cof.choose H a b N F k t‖≤c)→powerLoss.choose H a b N F E D c≤e) →
  (∀ J:ℕ,0<J→∀ E:Finset ℕ,(∀ p∈E,p.Prime)→∀ A H a b:ℝ,0<A→2≤H→0<a→a≤b→a≤1/J→b<1/12→∀ e:ℝ,0<e→∃ T:ℝ,0<T∧∀ᶠ N:ℕ in atTop,∀ x:ℝ,N/A≤x→∀ z:Fin (J-1)→ℂ,(∀ i,‖z i‖≤1)→∀ w:ℕ→ℝ,(∀ p∈E,0≤w p∧w p≤1)→∀ k∈bins.choose H a b N,∀ t:ℝ,T≤|t|→|t|≤N→‖wm.choose J E H a b N x z w k t‖≤e) →
  (∃ C b:ℝ,0<C∧∀ N:ℕ,b≤N→∀ f:ℕ→ℂ,f 1=1→(∀ m n:ℕ,0< m→0<n→m.Coprime n→f (m*n)=f m*f n)→(∀ n:ℕ,0<n→‖f n‖≤1)→∀ M:ℝ,0≤M→(∀ t∈Set.Icc (-(log N^8)) (log N^8),M≤∑ p∈(range (N+1)).filter Nat.Prime,(1-(f p*conj (Complex.exp (((t*log p:ℝ):ℂ)*Complex.I))).re)/(p:ℝ))→‖∑ n∈Icc 1 N,f n‖≤C*N*((M+1)*exp (-M)+log (log N)/log N)) →
  (∀ q:ℕ,∀ [NeZero q],∀ χ:DirichletCharacter ℂ q,χ≠1→∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t|≤X→R≤distChar.choose q χ X t) →
  (∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ)) →
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  (∀ J:ℕ,0<J→∀ z:Fin (J-1)→ℂ,(∀ i,‖z i‖≤1)→∀ u:ℂ,‖u‖≤1→(∀ d:ℝ,0<d→Tendsto (center.choose J z u d) atTop (𝓝 0))→∀ P:ℕ→Finset ℕ,(∀ B p,p∈P B→p.Prime)→∀ t:ℕ→ℕ→ℝ,(∀ B p,p∈P B→0≤t B p∧t B p≤1)→∀ q:ℕ,∀ [NeZero q],∀ A x H:ℕ→ℝ,(∀ B,0<A B)→Tendsto x atTop atTop→Tendsto H atTop atTop→∀ e:ℝ,0<e→∀ᶠ B in atTop,∀ᶠ n in atTop,∀ χ:DirichletCharacter ℂ q,(1/(A B*x n))*(∫ y in (A B*x n)..2*(A B*x n),‖twist.choose J z u (P B) (t B) q χ (x n) (H B) y‖^2)<e)

theorem main : H1 → H2 → H3 → H4 → OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro hMean hCof hEnergy hShort h
  have e := hEnergy h.1 h.2.1 h.2.2.2
  have k := h.2.2.1
  unfold H4 at hShort
  rw [distChar.choose_spec] at hShort
  exact hShort e.1 e.2 (hCof hMean h.2.1 h.2.2.2) hMean k h.2.2.2 h.2.1

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
