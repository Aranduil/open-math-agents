import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1

/-!
平滑放大权重的一阶矩下界与二阶矩上界将非零相关转化为正的区间均值。
另一方向以采样和中心化消去这一均值。改编自 OpenAI/math 的 JointDickman。
-/
open Filter Topology Finset
open ArithmeticFunction (cardFactors)
open scoped Classical
namespace OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem moments : ∃ k : ℕ → ℕ → ℝ → ℝ → ℕ → ℕ → ℝ, k = (
        let squarefreeWeight (z : ℝ) : ArithmeticFunction ℝ :=
          ⟨fun n => if Squarefree n then z ^ cardFactors n else 0, by simp⟩
        let roughSquarefreeWeight (E : Finset ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
          ⟨fun n => if Disjoint n.primeFactors E then squarefreeWeight z n else 0, by simp⟩
        let largePrimeSet (N y : ℝ) : Finset ℕ :=
          (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p : ℝ))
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
        let arithmeticSubsetAmplification (B L : ℕ) (τ C : ℝ)
            (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
          (1 / (B : ℝ)) * ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
            if (∏ p ∈ A, p) ∣ n ∧ (∏ p ∈ D, p) ∣ n + 1 then
              (regularCoefficientWeight B L τ C (∏ p ∈ A, p) *
                regularResidueWeight B L τ C (coefficientPrimeSet B (n / (∏ p ∈ A, p)))) *
              (regularCoefficientWeight B L τ C (∏ p ∈ D, p) *
                regularResidueWeight B L τ C (coefficientPrimeSet B ((n + 1) / (∏ p ∈ D, p)))) *
              w (∏ p ∈ A, p) (∏ p ∈ D, p) else 0
        let auxiliarySquarePeriod (B : ℕ) : ℕ :=
          (∏ p ∈ auxiliaryPrimes B, p)^2
        letI : ∀ B, NeZero (auxiliarySquarePeriod B) := fun B => by
          constructor
          apply pow_ne_zero
          apply Finset.prod_ne_zero_iff.mpr
          intro p hp
          have hu := (Finset.mem_filter.mp hp).1
          exact (Nat.mem_primesLE.mp hu).2.ne_zero

        let arithmeticAmplificationMoment (B L : ℕ) (τ C : ℝ)
            (w : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
          (∑ a : ZMod (auxiliarySquarePeriod B),
            (arithmeticSubsetAmplification B L τ C w a.val)^k) / (auxiliarySquarePeriod B : ℝ)
        let amplificationBump : ContDiffBump (11/8 : ℝ) := {
          rIn := 1/8
          rOut := 1/4
          rIn_pos := by norm_num
          rIn_lt_rOut := by norm_num }
        let amplificationSmoothWeight (B T a c : ℕ) : ℝ :=
          amplificationBump (Real.log c / B) * amplificationBump ((a : ℝ) / ((T : ℝ)*c))
        fun B L t C T n => arithmeticAmplificationMoment B L t C (amplificationSmoothWeight B T) n) :=
  ⟨_, rfl⟩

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
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) →
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  ((∃ d:ℝ,0<d ∧ ∀ L:ℕ,∀ t:ℝ,0<L → 0<t → ∃ a:ℝ,0≤a ∧
  ∀ᶠ B:ℕ in atTop,∀ C:ℝ,∀ T:ℕ,a≤C → 0<T → (T:ℝ)≤exp ((1/10:ℝ)*B) → d≤ moments.choose B L t C T 1) ∧
  (∀ L:ℕ,∀ t C:ℝ,∃ K:ℝ,0<K ∧ ∀ᶠ B:ℕ in atTop,
  ∀ T:ℕ,0<T → (T:ℝ)≤exp ((1/10:ℝ)*B) → moments.choose B L t C T 2≤K))

def H2 : Prop :=
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) →
  ((∃ d:ℝ,0<d ∧ ∀ L:ℕ,∀ t:ℝ,0<L → 0<t → ∃ a:ℝ,0≤a ∧
  ∀ᶠ B:ℕ in atTop,∀ C:ℝ,∀ T:ℕ,a≤C → 0<T → (T:ℝ)≤exp ((1/10:ℝ)*B) → d≤ moments.choose B L t C T 1) ∧
  (∀ L:ℕ,∀ t C:ℝ,∃ K:ℝ,0<K ∧ ∀ᶠ B:ℕ in atTop,
  ∀ T:ℕ,0<T → (T:ℝ)≤exp ((1/10:ℝ)*B) → moments.choose B L t C T 2≤K)) →
  (∀J:ℕ,0<J→let D:=Fin (J-1)→ℂ;let L:=fun(z:D)(x:ℝ)(n:ℕ)↦if n=0 then 0 else ∏i,z i^(∑p∈(Ioc ⌊x^(((i.val+1:ℕ):ℝ)/J)⌋₊ ⌊x^((((i.val+1:ℕ):ℝ)+1)/J)⌋₊).filter Nat.Prime,n.factorization p)
  ∀w:D,(∀i,‖w i‖=1)→∀u:ℂ,‖u‖≤1→(∀a:ℝ,0<a→Tendsto (fun x:ℝ↦(∑n∈Ioc 0 ⌊a*x⌋₊,(L w x n-u))/(a*x:ℂ)) atTop (𝓝 0))→
  ∀A:ℕ,0<A→∃t:ℝ,0<t∧t≤1/1000∧∀e:ℝ,0<e→∀ᶠ C:ℝ in atTop,∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,graphMean.choose B t C N A (fun n↦L w N n-u)<e) →
  (∀ J : ℕ, 0 < J →
    let L := fun (z : Fin (J-1) → ℂ) (x : ℝ) (n : ℕ) =>
      if n = 0 then (0 : ℂ) else ∏ i, z i ^
        (∑ p ∈ (Ioc ⌊x ^ (((i.val+1 : ℕ) : ℝ) / J)⌋₊
            ⌊x ^ ((((i.val+1 : ℕ) : ℝ)+1) / J)⌋₊).filter Nat.Prime, n.factorization p)
    ∀ z w : Fin (J-1) → ℂ, (∀ i, ‖z i‖ = 1) → (∀ i, ‖w i‖ = 1) →
    ∀ μ : ℂ, ‖μ‖ ≤ 1 →
      (∀ A : ℝ, 0 < A → Tendsto (fun x : ℝ =>
        (∑ n ∈ Ioc 0 ⌊A*x⌋₊, (L w x n - μ))/(A*x : ℂ)) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => (∑ n ∈ range N,
        star (L z N n) * (L w N (n+1) - μ))/(N : ℂ)) atTop (𝓝 0))

def H3 : Prop :=
  (∀ z:ℝ,z=1/4 ∨ z=1/2 →
   ∃ c:ℕ→ℝ,c 0=(∏' p:{p:ℕ // p.Prime},(1+z/(p.val:ℝ))*(1-1/(p.val:ℝ))^z)/Real.Gamma z ∧ 0<c 0 ∧
   ∀ H:ℕ,∃ C:ℝ,0≤C ∧ ∀ Y:ℝ,3≤Y →
    |(∑ n∈Ioc 0 ⌊Y⌋₊,if Squarefree n then z^cardFactors n else 0)-
       Y*∑ j∈range (H+1),c j*(log Y)^(z-1-j)|≤C*Y*(log Y)^(z-2-H)) →
  (∀ z:ℝ,z=1/4 ∨ z=1/2 → ∀ C D:ℝ,0<C → 0≤D → ∃ K:ℝ,0≤K ∧
   ∀ Y:ℝ,3≤Y → ∀ q:ℕ,∀ [NeZero q],(q:ℝ)≤(log Y)^C →
   ∀ χ:DirichletCharacter ℂ q,χ≠1 →
    ‖∑ n∈Ioc 0 ⌊Y⌋₊,((if Squarefree n then z^cardFactors n else 0:ℝ):ℂ)*χ (n:ZMod q)‖≤K*Y*(log Y)^(-D)) →
  ((Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) ∧
  (∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
  |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) ∧
  (∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1 → ∀ R:ℝ,∀ᶠ X:ℝ in atTop,∀ t:ℝ,|t|≤X →
    R≤∑ p∈(Icc 2 ⌊X⌋₊).filter Nat.Prime,
     (1-((if p=0 then 0 else χ (p:ZMod q))*Complex.exp (-((t*log p:ℝ):ℂ)*Complex.I)).re)/(p:ℝ)) ∧
  (∀ B:ℝ,1/2≤B → ∃ A δ:ℝ,0<A ∧ 0<δ ∧ ∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),
  U^(1/2:ℝ)≤|Z| → |Z|≤U^B → U≤(L:ℝ) → (R:ℝ)≤2*U →
  ‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ))) →
  (∀J:ℕ,0<J→let D:=Fin (J-1)→ℂ;let L:=fun(z:D)(x:ℝ)(n:ℕ)↦if n=0 then 0 else ∏i,z i^(∑p∈(Ioc ⌊x^(((i.val+1:ℕ):ℝ)/J)⌋₊ ⌊x^((((i.val+1:ℕ):ℝ)+1)/J)⌋₊).filter Nat.Prime,n.factorization p)
  ∀w:D,(∀i,‖w i‖=1)→∀u:ℂ,‖u‖≤1→(∀a:ℝ,0<a→Tendsto (fun x:ℝ↦(∑n∈Ioc 0 ⌊a*x⌋₊,(L w x n-u))/(a*x:ℂ)) atTop (𝓝 0))→
  ∀A:ℕ,0<A→∃t:ℝ,0<t∧t≤1/1000∧∀e:ℝ,0<e→∀ᶠ C:ℝ in atTop,∀ᶠ B:ℕ in atTop,∀ᶠ N:ℕ in atTop,graphMean.choose B t C N A (fun n↦L w N n-u)<e)

theorem main : H1 → H2 → H3 → OMA.R_erdos_371_R1_H2_R2_H2_R1.H4 := by
  intro bounds applyBounds average hsd hsw h
  exact applyBounds h.2.1 (bounds hsd h.1 h.2.1) (average hsd hsw h)

end OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1
