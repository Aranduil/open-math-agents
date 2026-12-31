import OMAReductions.R_oeis_a349229_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a349229_R1_H2_R1_H1_R1_H1_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Real (sqrt)
open scoped Real
open MeasureTheory
/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
def H1 : Prop :=
  let Z:=Complex.exp
  let L:=Real.log
  let E:=Real.exp
  let A (f:ℕ→ℂ):=∀n:ℕ,0< n→‖f n‖≤1
  let B (f:ℕ→ℂ):=∀a b:ℕ,0< a→0< b→a.Coprime b→f (a*b)=f a*f b
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀j∈Icc 1 J,∃p∈S (u Q j)\S (l P Q j),p∣n then f n else 0
  let T (f:ℕ→ℂ) (X:ℕ) (t:ℝ):=∑p∈(range (X+1)).filter Nat.Prime,(1-(f p*conj (Z ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  let W (s:Finset ℕ) (f:ℕ→ℂ) (N:ℕ) (a t:ℝ):=‖∑m∈Icc 1 (4*N),if (N:ℝ)< a*m∧a*m≤2*N then f m/(m:ℂ)*Z ((-L m*t:ℝ)*Complex.I)/(((∑p∈s,if p∣m then 1 else 0)+1:ℕ):ℂ) else 0‖
  ((∃C B:ℝ,0< C∧1< B∧∀(x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀p∈P,p.Prime∧x<(p:ℝ)∧(p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H)∧(∃c C:ℝ,0< c∧0≤ C∧∀x:ℝ,2≤ x→|(∑n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*sqrt (L x))))→(∀ᶠ X:ℕ in atTop,∀u:ℝ,(L X)^20≤|u|→|u|≤2*X→
  (1/10:ℝ)*L (L X)≤∑p∈(range (X+1)).filter Nat.Prime,(1-|Real.cos (u*L p/2)|)/(p:ℝ))→(∀ᶠ N:ℕ in atTop,∀f:ℕ→ℂ,f 1=1→B f→A f→∀(P Q:ℝ) (J:ℕ),1≤ L Q→u Q J≤ E (sqrt (L N))→∀S:Finset ℕ,(∀p∈S,p.Prime)→∀a:ℝ,1≤ a→a≤ E (L N/L (L N))→∀t τ:ℝ,|t|≤ N→|τ|≤2*N→(∀v:ℝ,|v|≤2*N→T f (2*N) τ≤ T f (2*N) v)→(L N)^(1/16:ℝ)≤|t-τ|→W S (F P Q J f) N a t≤2*(L N)^(-1/40:ℝ))∧(∀ᶠ N:ℕ in atTop,∀f:ℕ→ℂ,f 1=1→B f→A f→(∀v:ℝ,|v|≤2*N→1/10*L (L (2*N:ℕ))≤ T f (2*N) v)→∀(P Q:ℝ) (J:ℕ),1≤ L Q→u Q J≤ E (sqrt (L N))→∀S:Finset ℕ,(∀p∈S,p.Prime)→∀a:ℝ,1≤ a→a≤ E (L N/L (L N))→∀t:ℝ,|t|≤ N→W S (F P Q J f) N a t≤2*(L N)^(-1/40:ℝ))

def H2 : Prop :=
  let Z:=Complex.exp
  let L:=Real.log
  let E:=Real.exp
  let A (f:ℕ→ℂ):=∀n:ℕ,0< n→‖f n‖≤1
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀j∈Icc 1 J,∃p∈S (u Q j)\S (l P Q j),p∣n then f n else 0
  let T (f:ℕ→ℂ) (X:ℕ) (t:ℝ):=∑p∈(range (X+1)).filter Nat.Prime,(1-(f p*conj (Z ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  let G (s:Finset ℕ) (f:ℕ→ℂ) (t:ℝ):=∑p∈s,f p/(p:ℂ)*Z ((-L p*t:ℝ)*Complex.I)
  (∃C B:ℝ,0< C∧1< B∧∀(x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀p∈P,p.Prime∧x<(p:ℝ)∧(p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H)→∃C:ℝ,0< C∧∀ᶠ N:ℕ in atTop,∀(P Q:ℝ) (J:ℕ),2≤ P→P≤ Q→1< L P→1≤ J→
  (∀j∈Icc 1 J,u Q j≤ E (sqrt (L N)))→∀X:ℕ,N≤2*X→X≤ N^3→∀f:ℕ→ℂ,f 1=1→(∀a b,0< a→0< b→f (a*b)=f a*f b)→A f→
  ∀τ M:ℝ,0≤ M→(∀t:ℝ,|t|≤(N:ℝ)/2→M≤ T f X t)→T f (2*N) τ≤ L (L (2*N:ℕ))/10→
  ∀s:Set ℝ,s⊆Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4)→s⊆Set.Ioc (τ-(L N)^(1/16:ℝ)) (τ+(L N)^(1/16:ℝ))→
  (∫t in s,‖G (Ioc N (2*N)) (F P Q J f) t‖^2)≤ C*(E (-4*M/5)+(L N)^(-1/32:ℝ))

def H3 : Prop :=
  let Z:=Complex.exp
  let L:=Real.log
  let E:=Real.exp
  let A (f:ℕ→ℂ):=∀n:ℕ,0< n→‖f n‖≤1
  let B (f:ℕ→ℂ):=∀a b:ℕ,0< a→0< b→a.Coprime b→f (a*b)=f a*f b
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let V (P Q:ℝ) (j:ℕ):=S (u Q j)\S (l P Q j)
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀j∈Icc 1 J,∃p∈V P Q j,p∣n then f n else 0
  let b (P Q:ℝ):=E ((1/6-1/100)*L P-1/3*L (L Q))
  let G (s:Finset ℕ) (f:ℕ→ℂ) (t:ℝ):=∑p∈s,f p/(p:ℂ)*Z ((-L p*t:ℝ)*Complex.I)
  let U (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ):=(⋃ r∈range J,
    let j:=r+1
    let h:=(j:ℝ)^2*b P Q
    {t|∀k∈Icc ⌊h*L (l P Q j)⌋₊ ⌊h*L (u Q j)⌋₊,‖G ((V P Q j).filter (fun p↦⌊h*L p⌋₊=k)) f t‖≤ E (-(1/4-1/100*(1+1/(2*((r:ℝ)+1))))*L (E (k/h)))})ᶜ
  let W (s:Finset ℕ) (f:ℕ→ℂ) (N:ℕ) (a t:ℝ):=‖∑m∈Icc 1 (4*N),if (N:ℝ)< a*m∧a*m≤2*N then f m/(m:ℂ)*Z ((-L m*t:ℝ)*Complex.I)/(((∑p∈s,if p∣m then 1 else 0)+1:ℕ):ℂ) else 0‖
  (∃C B:ℝ,0< C∧1< B∧∀(x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀p∈P,p.Prime∧x<(p:ℝ)∧(p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H)→(∃C B:ℝ,0< C∧∀x y:ℝ,B≤ x→1≤ x→2≤ y→∀P:Finset ℕ,(∀p∈P,p.Prime∧y≤ p∧(p:ℝ)≤2*y)→
  ∀(a:ℕ→ℂ) (S:Finset ℝ),(∀t∈S,|t|≤ E x)→(∀t∈S,∀s∈S,t≠s→1≤|t-s|)→
  (∑t∈S,‖∑p∈P,a p*Z ((-L p*t:ℝ)*Complex.I)‖^2)≤
  C*(y+S.card*y*E (-L y/x^(3/4:ℝ))*x^2)*∑p∈P,‖a p‖^2/L p)→∃C:ℝ,0< C∧∀ᶠ N:ℕ in atTop,∀f:ℕ→ℂ,B f→A f→
  ∀P Q:ℝ,1≤ P→P≤ Q→1≤ L Q→2≤ b P Q→∀J:ℕ,1≤ J→200*L (L N)+1≤ L (l P Q J)→u Q J≤ E (sqrt (L N))→
  ∀τ r:ℝ,(∀a:ℝ,1≤ a→a≤ E (L N/L (L N))→∀t:ℝ,|t|≤ N→ r≤|t-τ|→
  W (S (E (L N/L (L N)))\S (E (2*(L N)^(79/80:ℝ)))) (F P Q J f) N a t≤2*(L N)^(-1/40:ℝ))→
  (∫t in Set.Ioc (-(N:ℝ)) N ∩ U P Q J f ∩ {t|r≤|t-τ|},‖G (Ioc N (2*N)) (F P Q J f) t‖^2)≤ C*L (L N)/(L N)^(1/80:ℝ)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a349229_R1_H2_R1_H1_R1.H1 := by
  intro cof nearEst total aux hprime hhigh
  let mrtExponentialPolynomial {ι : Type} (S : Finset ι)
      (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) : ℂ :=
    ∑ i ∈ S, a i * Complex.exp ((freq i * t : ℝ) * Complex.I)
  have mrtExponentialPolynomial_continuous {ι : Type} (S : Finset ι)
      (a : ι → ℂ) (freq : ι → ℝ) : Continuous (mrtExponentialPolynomial S a freq) := by
    unfold mrtExponentialPolynomial
    fun_prop
  let Multiplicative (f : ℕ → ℂ) : Prop :=
    ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n
  let OneBounded (f : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
  let primesUpTo (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let squaredDistance (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
    ∑ p ∈ primesUpTo N, (1 - (f p * conj (g p)).re) / (p : ℝ)
  let mrtArchimedeanTwist (t : ℝ) (n : ℕ) : ℂ :=
    Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let mrtTypical {ι : Type} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) : Prop :=
    ∀ j ∈ J, ∃ p ∈ P j, p ∣ n
  let mrtDyadicPolynomial (b : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
    mrtExponentialPolynomial (Ioc N (2 * N))
      (fun n => b n / (n : ℂ)) (fun n => -Real.log (n : ℝ)) t
  let sievePrimesUpTo (y : ℝ) : Finset ℕ := (Iic ⌊y⌋₊).filter Nat.Prime
  have sievePrimesUpTo_prime (y : ℝ) (p : ℕ) (hp : p ∈ sievePrimesUpTo y) :
      Nat.Prime p := (mem_filter.mp hp).2
  let mrtPrimeBand (P Q : ℝ) : Finset ℕ :=
    sievePrimesUpTo Q \ sievePrimesUpTo P
  have mrtPrimeBand_prime {P Q : ℝ} {p : ℕ} (hp : p ∈ mrtPrimeBand P Q) : p.Prime :=
    sievePrimesUpTo_prime Q p (mem_sdiff.mp hp).1
  let mrtTypicalCoefficient {ι : Type} (J : Finset ι)
      (P : ι → Finset ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
    if mrtTypical J P n then F n else 0
  let mrtSmallFrequencyBand {κ : Type} (K : ℕ → Finset κ)
      (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (j : ℕ) : Set ℝ :=
    {t | ∀ k ∈ K j, ‖Q j k t‖ ≤ A j k}
  let mrtNoSmallBand {κ : Type} (K : ℕ → Finset κ)
      (Q : ℕ → κ → ℝ → ℂ) (A : ℕ → κ → ℝ) (J : ℕ) : Set ℝ :=
    (⋃ j ∈ range J, mrtSmallFrequencyBand K Q A j)ᶜ
  let mrtBandLower (P Q : ℝ) (j : ℕ) : ℝ :=
    Real.exp ((j : ℝ) ^ (4 * j) * (Real.log Q) ^ (j - 1) * Real.log P)
  let mrtBandUpper (Q : ℝ) (j : ℕ) : ℝ :=
    Real.exp ((j : ℝ) ^ (4 * j + 2) * (Real.log Q) ^ j)
  let mrtFrequencyExponent (η : ℝ) (j : ℕ) : ℝ :=
    1 / 4 - η * (1 + 1 / (2 * ((j : ℝ) + 1)))
  let mrtPrimeLogBin (H : ℝ) (p : ℕ) : ℕ :=
    ⌊H * Real.log (p : ℝ)⌋₊
  let mrtPrimeLogLower (H : ℝ) (k : ℕ) : ℝ :=
    Real.exp ((k : ℝ) / H)
  let mrtLogBins (H P Q : ℝ) : Finset ℕ :=
    Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊
  let mrtBaseResolution (P Q η : ℝ) : ℝ :=
    Real.exp ((1 / 6 - η) * Real.log P - (1 / 3) * Real.log (Real.log Q))
  let mrtResolution (P Q η : ℝ) (j : ℕ) : ℝ :=
    (j : ℝ) ^ 2 * mrtBaseResolution P Q η
  let mrtLogPrimePolynomial (S : Finset ℕ) (F : ℕ → ℂ)
      (H : ℝ) (k : ℕ) : ℝ → ℂ :=
    mrtExponentialPolynomial (S.filter (fun p => mrtPrimeLogBin H p = k))
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ))
  let mrtLogFamilyBins (P Q η : ℝ) (r : ℕ) : Finset ℕ :=
    mrtLogBins (mrtResolution P Q η (r+1))
      (mrtBandLower P Q (r+1)) (mrtBandUpper Q (r+1))
  let mrtLogFamilyPolynomial (V : ℕ → Finset ℕ) (F : ℕ → ℂ)
      (P Q η : ℝ) (r k : ℕ) : ℝ → ℂ :=
    mrtLogPrimePolynomial (V (r+1)) F (mrtResolution P Q η (r+1)) k
  let mrtLogFamilyThreshold (P Q η : ℝ) (r k : ℕ) : ℝ :=
    Real.exp (-mrtFrequencyExponent η r *
      Real.log (mrtPrimeLogLower (mrtResolution P Q η (r+1)) k))
  have mrt_band_upper_log_mono {Q : ℝ} (hQ : 1 ≤ Real.log Q)
      {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
      Real.log (mrtBandUpper Q i) ≤ Real.log (mrtBandUpper Q j) := by
    have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hi.trans hij
    have hbase : (i:ℝ)^(4*i+2) ≤ (j:ℝ)^(4*j+2) :=
      (pow_le_pow_left₀ hi0 (Nat.cast_le.mpr hij) _).trans
        (pow_le_pow_right₀ hj1 (by omega))
    simp only [mrtBandUpper,Real.log_exp]
    exact mul_le_mul hbase (pow_le_pow_right₀ hQ hij)
      (by positivity) (by positivity)
  have halasz_distance_continuous (F : ℕ → ℂ) (N : ℕ) :
      Continuous (fun t : ℝ => squaredDistance F (mrtArchimedeanTwist t) N) := by
    unfold squaredDistance mrtArchimedeanTwist
    fun_prop
  have halasz_minimizing_twist (F : ℕ → ℂ) (N : ℕ) :
      ∃ t₁ : ℝ, |t₁| ≤ (N : ℝ) ∧ ∀ t : ℝ, |t| ≤ (N : ℝ) →
        squaredDistance F (mrtArchimedeanTwist t₁) N ≤
          squaredDistance F (mrtArchimedeanTwist t) N := by
    have hn : -(N : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) N]
    obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hn) (halasz_distance_continuous F N).continuousOn
    refine ⟨t₁, abs_le.mpr ht₁, fun t ht => hmin (abs_le.mp ht)⟩
  let mrtExtraPrimeLower (L : ℝ) : ℝ :=
    Real.exp (2*L^(79/80:ℝ))
  let mrtExtraPrimeUpper (L : ℝ) : ℝ :=
    Real.exp (L/Real.log L)
  let L:=Real.log
  let E:=Real.exp
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let V (P Q:ℝ) (j:ℕ):=S (u Q j) \ S (l P Q j)
  let F' (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀ j∈Icc 1 J,∃ p∈V P Q j,p∣n then f n else 0
  let b (P Q:ℝ):=E ((1/6-1/100)*L P-1/3*L (L Q))
  let G' (s:Finset ℕ) (f:ℕ→ℂ) (t:ℝ):=∑ p∈s,f p/(p:ℂ)*Complex.exp ((-L p*t:ℝ)*Complex.I)
  let U (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ):=(⋃ r∈range J,
    let j:=r+1
    let h:=(j:ℝ)^2*b P Q
    {t|∀ k∈Icc ⌊h*L (l P Q j)⌋₊ ⌊h*L (u Q j)⌋₊,‖G' ((V P Q j).filter (fun p=>⌊h*L p⌋₊=k)) f t‖≤ E (-(1/4-1/100*(1+1/(2*((r:ℝ)+1))))*L (E (k/h)))})ᶜ

  let mrtActualNoSmall (P Q:ℝ) (J N:ℕ) (f:ℕ→ℂ):= Set.Ioc (-(N:ℝ)) N ∩ U P Q J f
  let mrtNoSmallOffCenter (P Q:ℝ) (J N:ℕ) (f:ℕ→ℂ) (τ:ℝ):=
    mrtActualNoSmall P Q J N f ∩ {t|(Real.log N)^(1/16:ℝ) ≤ |t-τ|}
  obtain ⟨hco, hbig⟩ := cof aux hhigh
  obtain ⟨C₁,hC₁,hnear⟩ := nearEst aux.1
  obtain ⟨C₂,hC₂,hoff⟩ := total aux.1 hprime
  obtain ⟨C₃,hC₃,hfull⟩ := total aux.1 hprime
  refine ⟨C₁+C₂+C₃,by positivity,?_⟩
  have hlog : Tendsto (fun N:ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hnear,hoff,hfull,hbig,hco,
    hlog.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop (1:ℝ))]
    with N hnear hoff hfull hlarge hco hL hLL
  intro F hF1 hFc hFb P Q hP hPQ hlogP hQ hres J hJ hlo hu X hNX hXN M hM hd
  have hFm : Multiplicative F := fun a b ha hb _ => hFc a b ha hb
  let V := fun j => mrtPrimeBand (mrtBandLower P Q j) (mrtBandUpper Q j)
  let B := F' P Q J F
  let E := mrtActualNoSmall P Q J N F ∩ Set.Ioc (-((N:ℝ)/4)) ((N:ℝ)/4)
  let G := fun t:ℝ => ‖G' (Ioc N (2*N)) B t‖^2
  let δ := Real.log (Real.log N)/(Real.log N)^(1/80:ℝ)
  let R : ℝ := 0
  have hR : 0 ≤ R := le_rfl
  have hδ : 0 ≤ δ := div_nonneg (by exact hLL.trans' (by norm_num)) (by positivity)
  have hE : E ⊆ Set.Ioc (-(N:ℝ)) N := fun _ ht => ht.1.1
  have hmax : ∀ j ∈ Icc 1 J, mrtBandUpper Q j ≤ Real.exp (Real.sqrt (Real.log N)) := by
    intro j hj
    have hh := Real.exp_le_exp.mpr (mrt_band_upper_log_mono hQ
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    rw [Real.exp_log (show 0 < mrtBandUpper Q j from Real.exp_pos _),
      Real.exp_log (show 0 < mrtBandUpper Q J from Real.exp_pos _)] at hh
    exact hh.trans hu
  have hGc : Continuous G := by
    unfold G G'
    fun_prop
  have hGi : IntegrableOn G (Set.Ioc (-(N:ℝ)) N) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) N])).mp
      (hGc.intervalIntegrable _ _)
  obtain ⟨τ,hτ,hmin⟩ := halasz_minimizing_twist F (2*N)
  have hτ' : |τ| ≤ 2*(N:ℝ) := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hτ
  have hmin' : ∀ v:ℝ, |v| ≤ 2*N →
      squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
        squaredDistance F (mrtArchimedeanTwist v) (2*N) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hmin
  by_cases hsmall : squaredDistance F (mrtArchimedeanTwist τ) (2*N) ≤
      Real.log (Real.log (2*N:ℕ))/10
  · let I := Set.Ioc (τ-(Real.log N)^(1/16:ℝ)) (τ+(Real.log N)^(1/16:ℝ))
    have hn := hnear P Q J hP hPQ hlogP hJ hmax X hNX hXN
      F hF1 hFc hFb τ M hM hd hsmall (E∩I)
      (fun _ ht => ht.1.2) Set.inter_subset_right
    have ho := hoff F hFm hFb P Q (by linarith) hPQ hQ hres J hJ hlo hu τ ((Real.log N)^(1/16:ℝ))
      (fun a ha hb t ht hd => hco F hF1 hFm hFb P Q J hQ hu _
        (fun _ hp => mrtPrimeBand_prime hp) a ha hb t τ ht hτ' hmin' hd)
    have hsub : E \ I ⊆ mrtNoSmallOffCenter P Q J N F τ := by
      intro t ht
      refine ⟨ht.1.1,?_⟩
      change (Real.log N)^(1/16:ℝ) ≤ |t-τ|
      have hout := ht.2
      change ¬(τ-(Real.log N)^(1/16:ℝ) < t ∧ t ≤ τ+(Real.log N)^(1/16:ℝ)) at hout
      by_cases htlo : τ-(Real.log N)^(1/16:ℝ) < t
      · have hhi : τ+(Real.log N)^(1/16:ℝ) < t := by
          push Not at hout
          exact hout htlo
        rw [abs_of_nonneg (by
          have hp := Real.rpow_nonneg (show 0≤ Real.log (N:ℝ) by linarith) (1/16:ℝ)
          linarith)]
        linarith
      · have hle : t ≤ τ-(Real.log N)^(1/16:ℝ) := le_of_not_gt htlo
        rw [abs_of_nonpos (by
          have hp := Real.rpow_nonneg (show 0≤ Real.log (N:ℝ) by linarith) (1/16:ℝ)
          linarith)]
        linarith
    have hOff : mrtNoSmallOffCenter P Q J N F τ ⊆ Set.Ioc (-(N:ℝ)) N :=
      fun _ ht => ht.1.1
    have ho₀ : (∫ t in mrtNoSmallOffCenter P Q J N F τ, G t) ≤ C₂*δ := by
      simpa only [G,B,δ,mul_div_assoc] using ho
    have ho' : (∫ t in E \ I, G t) ≤ C₂*δ := by
      apply le_trans _ ho₀
      exact setIntegral_mono_set (hGi.mono_set hOff)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hsub)
    have hpow : (Real.log N)^(-1/32:ℝ) ≤ δ := by
      calc
        _ ≤ (Real.log N)^(-1/80:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ = 1/(Real.log N)^(1/80:ℝ) := by
          rw [show (-1/80:ℝ)=-(1/80:ℝ) by ring,Real.rpow_neg (by linarith : 0≤ Real.log (N:ℝ))]
          simp only [one_div]
        _ ≤ δ := div_le_div_of_nonneg_right hLL (by positivity)
    have hn' : (∫ t in E∩I, G t) ≤ C₁*(R+Real.exp (-4*M/5)+δ) := by
      apply hn.trans
      apply mul_le_mul_of_nonneg_left _ hC₁.le
      dsimp only [R]
      linarith
    have hsplit := integral_inter_add_sdiff (f := G) (s := E) (t := I)
      measurableSet_Ioc (hGi.mono_set hE)
    change (∫ t in E, G t) ≤ _
    rw [← hsplit]
    have hs := add_le_add hn' ho'
    have he : 0 ≤ Real.exp (-4*M/5) := (Real.exp_pos _).le
    dsimp [R] at *
    nlinarith [mul_nonneg hC₂.le (add_nonneg hR he),
      mul_nonneg hC₃.le (add_nonneg (add_nonneg hR he) hδ)]
  · have hminlarge : ∀ v:ℝ, |v| ≤ 2*N →
        (1/10:ℝ)*Real.log (Real.log (2*N:ℕ)) ≤
          squaredDistance F (mrtArchimedeanTwist v) (2*N) := by
      intro v hv
      have hh := hmin' v hv
      linarith
    have hb := hlarge F hF1 hFm hFb hminlarge P Q J hQ hu
      (mrtPrimeBand (mrtExtraPrimeLower (Real.log N)) (mrtExtraPrimeUpper (Real.log N)))
      (fun _ hp => mrtPrimeBand_prime hp)
    have hh := hfull F hFm hFb P Q (by linarith) hPQ hQ hres J hJ hlo hu 0 0
      (fun a ha hb₁ t ht _ => hb a ha hb₁ t ht)
    change (∫ t in E, G t) ≤ _
    have hh' : (∫ t in E, G t) ≤ C₃*δ := by
      apply le_trans _ (show (∫ t in mrtActualNoSmall P Q J N F ∩ {t | (0:ℝ) ≤ |t-0|},G t) ≤ C₃*δ by
        simpa only [G,B,δ,mul_div_assoc] using hh)
      exact setIntegral_mono_set
        (hGi.mono_set (fun _ ht => ht.1.1))
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (fun t ht => ⟨ht.1, abs_nonneg (t-0)⟩))
    have he : 0 ≤ Real.exp (-4*M/5) := (Real.exp_pos _).le
    dsimp [R] at *
    nlinarith [mul_nonneg (add_nonneg hC₁.le hC₂.le) hδ,
      mul_nonneg (show 0≤ C₁+C₂+C₃ by positivity) (add_nonneg hR he)]
end OMA.R_oeis_a349229_R1_H2_R1_H1_R1_H1_R1
