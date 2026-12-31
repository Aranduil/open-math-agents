import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib
namespace TailSharedZero
noncomputable section

open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
private def Interval185 : Prop :=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A)

namespace TailBalancedZero

private def ShortCharacters : Prop :=
  ∀ k A B:ℕ,∀ η>(0:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ Y:ℝ,x^η≤Y→Y≤x→∀ (y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool),
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→(∀ D∈boxes,∃ l h:ℕ,D=Ioc l h)→
  ∀ q:ℕ,0<q→(q:ℝ)≤(log Y)^B→∀ χ:DirichletCharacter ℂ q,χ≠1→
  ‖∑ n∈Icc 1 ⌊2*Y⌋₊,((if Y<(n:ℝ)∧(n:ℝ)≤2*Y∧Squarefree n∧n.Coprime P
  then F.prod n else 0:ℝ):ℂ)*χ (n:ZMod q)‖≤C*Y/(log Y)^A

private def ZeroMode : Prop :=
  ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
  (U V:Finset ℕ)(M:ℝ)(f:ℕ→ℝ),
  η≤v→v≤1→s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A

private structure Inputs : Prop where
  siegel : ∃ a > (0:ℝ), ∀ A > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {d:ℕ} [NeZero d] (χ:DirichletCharacter ℂ d), χ ≠ 1 →
    ∀ {y:ℕ}, 2 ≤ y → (d:ℝ) ≤ (Real.log y)^A →
    ‖∑ n∈Icc 1 y, (ArithmeticFunction.vonMangoldt n:ℂ)*χ (n:ZMod d)‖ ≤
      C*((y:ℝ)*Real.exp (-(a*Real.sqrt (Real.log y))))
  conductor : ∃ C > (0:ℝ), ∀ {X:ℝ}, 2 ≤ X → ∀ R Q:ℕ, 1 ≤ R → R ≤ Q →
    (∑ d∈Ioc R Q,
      (∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive).erase 1,
        (range (⌊X⌋₊+1)).sup' (by simp) (fun y =>
          ‖∑ n∈Icc 1 y, (ArithmeticFunction.vonMangoldt n:ℂ)*χ (n:ZMod d)‖)) / (d.totient:ℝ)) ≤
      (C*(Real.log (X*(Q:ℝ)))^3)*
        (2*X/(R:ℝ)+X^(5/6:ℝ)*(2+Real.log Q)+2*X^(1/2:ℝ)*(Q:ℝ))
end TailBalancedZero

namespace AnalyticNumberTheory.LargeSieve
end AnalyticNumberTheory.LargeSieve
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace BombieriVinogradov.VaughanMeanValue
end BombieriVinogradov.VaughanMeanValue
namespace H1LowTail
end H1LowTail
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.CharacterBilinear
end TwinH2.CharacterBilinear
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
/-- The ordered `k`-fold divisor function, with the usual value zero at zero. -/
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

@[simp] theorem fouvryTau_zero (k : ℕ) : fouvryTau k 0 = 0 :=
  ArithmeticFunction.map_zero

theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow

@[simp] theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one

theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]

theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)

theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp

theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)

private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)

private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl

/-- Products of divisor coefficients are dominated with explicit multiplied
order. This holds without any squarefree restriction. -/
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _

/-- The sharp fixed-order square majorant holds for every integer, not merely
for squarefree integers. -/
theorem fouvryTau_sq_le (k n : ℕ) : fouvryTau k n ^ 2 ≤ fouvryTau (k ^ 2) n := by
  simpa only [pow_two] using fouvryTau_mul_le k k n

/-- All integral moments have an explicit divisor-function majorant. The
nonzero hypothesis is needed only for the zeroth moment. -/
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]

/-- A divisor-sum consequence of `∑ d ∣ n, φ(d) = n`. -/
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]

/-- Replace a totient denominator by an ordinary reciprocal while doubling
the fixed divisor order. -/
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le

private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹

private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)

private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)

private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]

private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp

private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]

private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)


/-- Reciprocal divisor means at a real endpoint. -/
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)

/-- A global totient-weighted divisor mean, with no order-dependent
implicit constant. -/
theorem sum_fouvryTau_div_totient_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n.totient) ≤
      (1 + Real.log x) ^ (2 * k) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (2 * k) n : ℝ) / n :=
      sum_le_sum (fun n _ => fouvryTau_div_totient_le k n)
    _ ≤ _ := sum_fouvryTau_div_le_real _ hx
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
private def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
private def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private def coprimeMass (N : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q then β n else 0
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- BombieriVinogradov.Proof.LargeSieve.AdditiveOrthogonality -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem star_stdAddChar_apply {q : Nat} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := ZMod.stdAddChar) x)
theorem stdAddCharOrthogonality {q : Nat} [NeZero q] (x y : ZMod q) :
    (∑ a : ZMod q,
        star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) =
      if x = y then (q : Complex) else 0 := by
  have rearrange (a : ZMod q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul, rearrange]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := ZMod q) (R' := Complex) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
private def additiveTransform {q : Nat} [NeZero q] (f : ZMod q -> Complex)
    (a : ZMod q) : Complex :=
  ∑ x, f x * ZMod.stdAddChar (x * a)
theorem additiveParseval {q : Nat} [NeZero q] (f : ZMod q -> Complex) :
    (∑ a : ZMod q, star (additiveTransform f a) * additiveTransform f a) =
      (q : Complex) * ∑ x, star (f x) * f x := by
  classical
  unfold additiveTransform
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  have rearrange (a x y : ZMod q) :
      star (ZMod.stdAddChar (x * a)) * star (f x) *
          (f y * ZMod.stdAddChar (y * a)) =
        (star (f x) * f y) *
          (star (ZMod.stdAddChar (x * a)) * ZMod.stdAddChar (y * a)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [stdAddCharOrthogonality]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
end BombieriVinogradov.LargeSieve
end
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
private def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
end AnalyticNumberTheory.Mertens
end
/- AnalyticNumberTheory.LargeSieve.Additive -/
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem complexCauchySchwarz {ι : Type*} (s : Finset ι) (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * star (y i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) := by
  calc
    ‖∑ i ∈ s, x i * star (y i)‖ ≤ ∑ i ∈ s, ‖x i * star (y i)‖ :=
      norm_sum_le s _
    _ = ∑ i ∈ s, ‖x i‖ * ‖y i‖ := by simp only [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖y i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖x i‖) (fun i => ‖y i‖)
theorem largeSieveDuality_primalToDual {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hPrimal : ∀ a : κ → ℂ,
      ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) :
    ∀ b : ι → ℂ,
      ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  intro b
  let bStar : κ → ℂ := fun j => ∑ i ∈ s, star (A i j) * b i
  let AAb : ι → ℂ := fun i => ∑ j ∈ t, A i j * bStar j
  have hsquare : (∑ j ∈ t, ‖bStar j‖ ^ 2) =
      ‖∑ i ∈ s, b i * star (AAb i)‖ := by
    have hnonneg : 0 ≤ (∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) :=
      Finset.sum_nonneg (fun j hj => sq_nonneg _)
    symm
    calc
      ‖∑ i ∈ s, b i * star (AAb i)‖
          = ‖∑ i ∈ s, ∑ j ∈ t, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            calc
              b i * star (∑ j ∈ t, A i j * bStar j)
                  = b i * (∑ j ∈ t, star (A i j) * star (bStar j)) := by
                    congr 1
                    exact (map_sum (starRingEnd ℂ) (fun j => A i j * bStar j) t).trans
                      (Finset.sum_congr rfl (fun j hj =>
                        map_mul (starRingEnd ℂ) (A i j) (bStar j)))
              _ = ∑ j ∈ t, b i * (star (A i j) * star (bStar j)) := by
                    rw [Finset.mul_sum]
              _ = ∑ j ∈ t, b i * star (A i j) * star (bStar j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [← mul_assoc]
      _ = ‖∑ j ∈ t, ∑ i ∈ s, b i * star (A i j) * star (bStar j)‖ := by
            congr 1
            rw [Finset.sum_comm]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, b i * star (A i j)) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_mul]
      _ = ‖∑ j ∈ t, (∑ i ∈ s, star (A i j) * b i) * star (bStar j)‖ := by
            congr 1
            apply Finset.sum_congr rfl
            intro j hj
            simp [mul_comm]
      _ = ‖∑ j ∈ t, bStar j * star (bStar j)‖ := rfl
      _ = ‖((∑ j ∈ t, ‖bStar j‖ ^ 2 : ℝ) : ℂ)‖ := by
            congr 1
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro j hj
            exact (Complex.mul_conj (bStar j)).trans (by rw [Complex.normSq_eq_norm_sq])
      _ = ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hcs : ‖∑ i ∈ s, b i * star (AAb i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := by
    exact complexCauchySchwarz s b AAb
  have hnorm : (∑ i ∈ s, ‖AAb i‖ ^ 2) ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 := by
    simpa [AAb] using hPrimal bStar
  have hchain : (∑ j ∈ t, ‖bStar j‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
    calc
      (∑ j ∈ t, ‖bStar j‖ ^ 2) = ‖∑ i ∈ s, b i * star (AAb i)‖ := hsquare
      _ ≤
          Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖AAb i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * Real.sqrt (C * ∑ j ∈ t, ‖bStar j‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            exact Real.sqrt_le_sqrt hnorm
  by_cases hD0 : (∑ j ∈ t, ‖bStar j‖ ^ 2) = 0
  · rw [hD0]
    exact mul_nonneg hC (Finset.sum_nonneg (fun i hi => sq_nonneg _))
  · have hDpos : 0 < (∑ j ∈ t, ‖bStar j‖ ^ 2) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun j hj => sq_nonneg _)) (Ne.symm hD0)
    have hS : 0 ≤ ∑ i ∈ s, ‖b i‖ ^ 2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have hCD : 0 ≤ C * ∑ j ∈ t, ‖bStar j‖ ^ 2 :=
      mul_nonneg hC (Finset.sum_nonneg (fun j hj => sq_nonneg _))
    have hsq2 := pow_le_pow_left₀ hDpos.le hchain 2
    rw [mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hCD] at hsq2
    nlinarith
theorem largeSieveDuality {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ a : κ → ℂ, ∑ i ∈ s, ‖∑ j ∈ t, A i j * a j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖a j‖ ^ 2) ↔
      (∀ b : ι → ℂ, ∑ j ∈ t, ‖∑ i ∈ s, star (A i j) * b i‖ ^ 2 ≤ C * ∑ i ∈ s, ‖b i‖ ^ 2) := by
  constructor
  · exact largeSieveDuality_primalToDual s t A hC
  · intro hDual a
    have hPrim := largeSieveDuality_primalToDual (s := t) (t := s)
      (A := fun j i => star (A i j)) hC hDual
    simpa [star_star] using hPrim a
end
end AnalyticNumberTheory.LargeSieve
end
/- AnalyticNumberTheory.LargeSieve.GeomSum -/
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem fract_nonneg (x : ℝ) : 0 ≤ Int.fract x :=
  Int.fract_nonneg x
theorem fract_lt_one (x : ℝ) : Int.fract x < 1 :=
  Int.fract_lt_one x
private noncomputable def distToInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)
theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  dsimp [distToInt]
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · have h' : 1 - Int.fract x ≤ 1 / 2 := by linarith
    exact le_trans (min_le_right _ _) h'
private noncomputable def charReal (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (x : ℂ)) * Complex.I)
private lemma norm_charReal (x : ℝ) : ‖charReal x‖ = 1 := by
  dsimp [charReal]
  simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
theorem charReal_nat_mul (n : ℕ) (x : ℝ) : charReal (n * x) = (charReal x) ^ n := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((n * x : ℝ) : ℂ)) * Complex.I =
      n • ((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [nsmul_eq_mul]
        norm_num [Complex.ofReal_mul]
        ring]
  rw [Complex.exp_nsmul]
theorem charReal_add (a b : ℝ) : charReal (a + b) = charReal a * charReal b := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((a + b : ℝ) : ℂ)) * Complex.I =
      (2 * Real.pi * (a : ℂ)) * Complex.I + (2 * Real.pi * (b : ℂ)) * Complex.I by
        rw [Complex.ofReal_add]
        ring]
  rw [Complex.exp_add]
theorem mul_charReal_arg (c : ℂ) :
    (2 * Real.pi * c) * Complex.I = c * (2 * Real.pi * Complex.I) := by
  ring
theorem charReal_eq_charReal_fract (x : ℝ) : charReal x = charReal (Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_lhs => rw [hx]
  rw [charReal_add]
  have he : charReal ((⌊x⌋ : ℝ)) = 1 := by
    dsimp [charReal]
    rw [show (2 * Real.pi * (⌊x⌋ : ℂ)) * Complex.I =
        (⌊x⌋ : ℂ) * (2 * Real.pi * Complex.I) by
          exact mul_charReal_arg (⌊x⌋ : ℂ)]
    rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [he, mul_one]
theorem geomSum_exp_eq_geomSeries (N : ℕ) {x : ℝ} (hz : charReal x ≠ 1) :
    (∑ n ∈ Finset.range N, charReal (n * x)) = (charReal (N * x) - 1) / (charReal x - 1) := by
  rw [Finset.sum_congr rfl (fun n hn => charReal_nat_mul n x)]
  rw [charReal_nat_mul N x]
  exact geom_sum_eq hz N
theorem geomSum_exp_bound_trivial (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ N := by
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ ∑ n ∈ Finset.range N, ‖charReal (n * x)‖ :=
      norm_sum_le _ _
    _ = N := by simp only [norm_charReal, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
theorem abs_charReal_sub_one (x : ℝ) :
    ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : charReal x = (Complex.exp (Real.pi * (x : ℂ) * Complex.I)) ^ 2 := by
    dsimp [charReal]
    rw [pow_two, ← Complex.exp_add]
    congr 1
    ring
  have h2 : (1 : ℂ) = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    simp
  have hsq : charReal x - 1 = Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
      (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
        Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))) := by
    rw [h1, h2]
    ring
  have hsub : Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
      Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)) =
      2 * Complex.I * Complex.sin (Real.pi * (x : ℂ)) := by
    rw [Complex.exp_mul_I]
    rw [show -(Real.pi * (x : ℂ) * Complex.I) = -(Real.pi * (x : ℂ)) * Complex.I by ring]
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  calc
    ‖charReal x - 1‖ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) *
        (Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
          Complex.exp (-(Real.pi * (x : ℂ) * Complex.I)))‖ := by rw [hsq]
    _ = ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I)‖ *
          ‖Complex.exp (Real.pi * (x : ℂ) * Complex.I) -
            Complex.exp (-(Real.pi * (x : ℂ) * Complex.I))‖ := by rw [norm_mul]
    _ = 1 * ‖2 * Complex.I * Complex.sin (Real.pi * (x : ℂ))‖ := by
          rw [hsub]
          congr 1
          simpa using Complex.norm_exp_ofReal_mul_I (Real.pi * x)
    _ = 2 * |Real.sin (Real.pi * x)| := by
          have hsin : Complex.sin (Real.pi * (x : ℂ)) = (Real.sin (Real.pi * x) : ℂ) := by
            have harg : Real.pi * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul]
            rw [harg, ← Complex.ofReal_sin]
          rw [norm_mul, norm_mul, Complex.norm_I, hsin, Complex.norm_real]
          norm_num
theorem abs_sin_pi_mul_ge_two_min (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * min t (1 - t) ≤ |Real.sin (Real.pi * t)| := by
  have hsmall (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
      2 * u ≤ Real.sin (Real.pi * u) := by
    have hangle0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
    have hangle1 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin hangle0 hangle1
    field_simp [Real.pi_ne_zero] at hsin ⊢
    exact hsin
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith : t ≤ 1 - t)]
    exact (hsmall t ht0 ht).trans (le_abs_self _)
  · rw [min_eq_right (by linarith : 1 - t ≤ t)]
    have hreflect : Real.sin (Real.pi * t) = Real.sin (Real.pi * (1 - t)) := by
      rw [show Real.pi * t = Real.pi - Real.pi * (1 - t) by ring, Real.sin_pi_sub]
    rw [hreflect]
    exact (hsmall (1 - t) (sub_nonneg.mpr ht1) (by linarith)).trans (le_abs_self _)
theorem charReal_ne_one_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    charReal x ≠ 1 := by
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hpos : 0 < ‖charReal x - 1‖ := by
    rw [charReal_eq_charReal_fract, abs_charReal_sub_one]
    have ht0 : 0 < Int.fract x := lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx')
    have hs : 0 < Real.sin (Real.pi * Int.fract x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
        (by nlinarith [fract_lt_one x, Real.pi_pos])
    have hsinabs : 0 < |Real.sin (Real.pi * Int.fract x)| := abs_pos.mpr (ne_of_gt hs)
    nlinarith [hsinabs]
  intro h
  have hzero : ‖charReal x - 1‖ = 0 := by simp [h]
  exact (ne_of_gt hpos) hzero
theorem geomSum_exp_bound_far (N : ℕ) {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖ ≤ 1 / (2 * distToInt x) := by
  have hz : charReal x ≠ 1 := charReal_ne_one_of_not_int hx
  have hx' : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hd : 0 < 2 * distToInt x := by
    have hd0 : 0 < distToInt x := by
      dsimp [distToInt]
      exact lt_min (lt_of_le_of_ne (fract_nonneg x) (Ne.symm hx'))
        (by linarith [fract_lt_one x])
    nlinarith
  have hsin : 2 * distToInt x ≤ |Real.sin (Real.pi * Int.fract x)| := by
    dsimp [distToInt]
    exact abs_sin_pi_mul_ge_two_min (Int.fract x) (fract_nonneg x) (le_of_lt (fract_lt_one x))
  have hs : 0 < |Real.sin (Real.pi * Int.fract x)| := hd.trans_le hsin
  calc
    ‖∑ n ∈ Finset.range N, charReal (n * x)‖
        = ‖(charReal (N * x) - 1) / (charReal x - 1)‖ := by
          rw [geomSum_exp_eq_geomSeries N hz]
    _ = ‖charReal (N * x) - 1‖ / ‖charReal x - 1‖ := by rw [norm_div]
    _ ≤ 2 / ‖charReal x - 1‖ := by
          have htop : ‖charReal (N * x) - 1‖ ≤ 2 := by
            simpa only [norm_charReal, norm_one, one_add_one_eq_two] using
              norm_sub_le (charReal (N * x)) (1 : ℂ)
          exact div_le_div_of_nonneg_right htop (norm_nonneg _)
    _ = 1 / |Real.sin (Real.pi * Int.fract x)| := by
          have hz1' : ‖charReal x - 1‖ = 2 * |Real.sin (Real.pi * Int.fract x)| := by
            rw [charReal_eq_charReal_fract x, abs_charReal_sub_one]
          rw [hz1']
          field_simp [hs]
    _ ≤ 1 / (2 * distToInt x) := by
          exact one_div_le_one_div_of_le hd hsin
theorem charReal_neg (x : ℝ) : charReal (-x) = star (charReal x) := by
  dsimp [charReal]
  rw [show (2 * Real.pi * ((-x : ℝ) : ℂ)) * Complex.I =
      -((2 * Real.pi * (x : ℂ)) * Complex.I) by
        rw [Complex.ofReal_neg]
        ring]
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [map_mul (starRingEnd ℂ)]
  rw [Complex.conj_ofNat]
  rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring
theorem charReal_sub (a b : ℝ) : charReal (a - b) = charReal a * star (charReal b) := by
  rw [sub_eq_add_neg, charReal_add, charReal_neg]
private noncomputable def charRealSubIcc (M : ℤ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * x)
lemma charRealSubIcc_succ (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M (N + 1) x =
      charRealSubIcc M N x + charReal (((M + N + 1 : ℤ) : ℝ) * x) := by
  dsimp [charRealSubIcc]
  have hIcc : Finset.Icc (M + 1) (M + (N + 1) : ℤ) =
      insert (M + N + 1) (Finset.Icc (M + 1) (M + N)) := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem : M + N + 1 ∉ Finset.Icc (M + 1) (M + N) := by
    rw [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hmem]
  simp [add_comm]
theorem charRealSubIcc_eq_shift (M : ℤ) (N : ℕ) (x : ℝ) :
    charRealSubIcc M N x =
      charReal (((M + 1 : ℤ) : ℝ) * x) * ∑ k ∈ Finset.range N, charReal ((k : ℝ) * x) := by
  induction N with
  | zero =>
      dsimp [charRealSubIcc]
      simp
  | succ N ih =>
      rw [charRealSubIcc_succ, ih]
      rw [Finset.sum_range_succ]
      have htop : charReal (((M + N + 1 : ℤ) : ℝ) * x) =
          charReal (((M + 1 : ℤ) : ℝ) * x) * charReal ((N : ℝ) * x) := by
        have hz : (((M + N + 1 : ℤ) : ℝ) * x) =
            (((M + 1 : ℤ) : ℝ) * x) + ((N : ℝ) * x) := by
          have hzℤ : (M + N + 1 : ℤ) = (M + 1) + (N : ℤ) := by omega
          rw [hzℤ]
          push_cast
          ring
        rw [hz, charReal_add]
      rw [htop]
      ring
theorem geomSum_exp_bound_Icc_trivial (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N := by
  rw [charRealSubIcc_eq_shift, norm_mul, norm_charReal, one_mul]
  exact geomSum_exp_bound_trivial N x
theorem geomSum_exp_bound_Icc_far (M : ℤ) (N : ℕ) {x : ℝ}
    (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x) := by
  rw [charRealSubIcc_eq_shift, norm_mul, norm_charReal, one_mul]
  exact geomSum_exp_bound_far N hx
theorem geomSum_exp_bound_Icc (M : ℤ) (N : ℕ) (x : ℝ) :
    ‖charRealSubIcc M N x‖ ≤ N ∧
      ((¬ ∃ k : ℤ, (k : ℝ) = x) →
        ‖charRealSubIcc M N x‖ ≤ 1 / (2 * distToInt x)) := by
  constructor
  · exact geomSum_exp_bound_Icc_trivial M N x
  · intro hx
    exact geomSum_exp_bound_Icc_far M N hx
end
end AnalyticNumberTheory.LargeSieve
end
/- AnalyticNumberTheory.LargeSieve.Duality -/
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
theorem normSq_sum_eq_sum_mul_star {ι : Type*} (s : Finset ι) (c : ι → ℂ) :
    (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ∑ x ∈ s, ∑ y ∈ s, c x * star (c y) := by
  have hcast : (‖∑ x ∈ s, c x‖ : ℂ) ^ 2 = ((‖∑ x ∈ s, c x‖ ^ 2 : ℝ) : ℂ) :=
    (map_pow (algebraMap ℝ ℂ) (‖∑ x ∈ s, c x‖) 2).symm
  rw [hcast]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  change (∑ x ∈ s, c x) * star (∑ x ∈ s, c x) = _
  rw [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
theorem dualExpansion {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (φ : ι → κ → ℂ) (b : κ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
  let f : ι → κ → κ → ℂ := fun n x y => b x * star (b y) * (star (φ n x) * φ n y)
  calc
    (∑ n ∈ s, ‖∑ x ∈ t, star (φ n x) * b x‖ ^ 2)
        = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, (star (φ n x) * b x) * star (star (φ n y) * b y) := by
          push_cast
          apply Finset.sum_congr rfl
          intro n hn
          rw [normSq_sum_eq_sum_mul_star]
    _ = ∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y := by
          apply Finset.sum_congr rfl; intro n hn
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          have hst : star (star (φ n y) * b y) = star (b y) * φ n y := by
            rw [star_mul, star_star]
          rw [hst]
          simp [f]
          ring
    _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
          calc
            (∑ n ∈ s, ∑ x ∈ t, ∑ y ∈ t, f n x y)
                = ∑ x ∈ t, ∑ n ∈ s, ∑ y ∈ t, f n x y := by
                  rw [Finset.sum_comm]
            _ = ∑ x ∈ t, ∑ y ∈ t, ∑ n ∈ s, f n x y := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [Finset.sum_comm]
    _ = ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) * (∑ n ∈ s, star (φ n x) * φ n y) := by
          apply Finset.sum_congr rfl; intro x hx
          apply Finset.sum_congr rfl; intro y hy
          simp [f]
          rw [← Finset.mul_sum]
theorem charReal_cross (n : ℤ) (x y : ℝ) :
    star (charReal ((n : ℝ) * x)) * charReal ((n : ℝ) * y) =
      star (charReal ((n : ℝ) * (x - y))) := by
  rw [mul_sub, charReal_sub, star_mul, star_star, mul_comm]
theorem dualQuadraticIdentity (s : Finset ℤ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ s, ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ s, star (charReal ((n : ℝ) * (x - y)))) := by
  simpa only [charReal_cross] using
    dualExpansion s t (fun n x => charReal ((n : ℝ) * x)) b
theorem dualQuadraticIdentity_Icc (M : ℤ) (N : ℕ) (t : Finset ℝ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ t, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2) =
      ∑ x ∈ t, ∑ y ∈ t, b x * star (b y) *
        (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) :=
  dualQuadraticIdentity (Finset.Icc (M + 1) (M + N)) t b
end
end AnalyticNumberTheory.LargeSieve
end
/- AnalyticNumberTheory.LargeSieve.WellSpaced -/
section
namespace AnalyticNumberTheory.LargeSieve
open scoped BigOperators
noncomputable section
private def wellSpacedReal (X : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ ⦃x : ℝ⦄, x ∈ X → ∀ ⦃y : ℝ⦄, y ∈ X → x ≠ y → δ ≤ distToInt (x - y)
theorem distToInt_le_sub (z : ℝ) (k : ℤ) : distToInt z ≤ |z - (k : ℝ)| := by
  dsimp [distToInt]
  by_cases hk : (k : ℝ) ≤ ⌊z⌋
  · have hnonneg : 0 ≤ z - (k : ℝ) := by
      have hz : (k : ℝ) ≤ z := le_trans hk (Int.floor_le z)
      linarith
    have hz : z - (k : ℝ) = Int.fract z + ((⌊z⌋ : ℝ) - (k : ℝ)) := by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_of_nonneg hnonneg, hz]
    have h1 : Int.fract z ≤ Int.fract z + ((⌊z⌋ : ℝ) - (k : ℝ)) := by linarith
    exact le_trans (min_le_left _ _) h1
  · have hklt : ⌊z⌋ < (k : ℝ) := lt_of_not_ge hk
    have hkz : ⌊z⌋ < k := by exact_mod_cast hklt
    have hk1 : ⌊z⌋ + 1 ≤ k := by omega
    have hk1r : (⌊z⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
    have hnonneg : 0 ≤ (k : ℝ) - z := by
      have hzlt : z < (k : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one z) hk1r
      linarith
    have hz : (k : ℝ) - z = ((k : ℝ) - (⌊z⌋ : ℝ)) - Int.fract z := by
      rw [← Int.self_sub_floor z]
      ring
    rw [abs_sub_comm, abs_of_nonneg hnonneg, hz]
    have h1 : 1 - Int.fract z ≤ ((k : ℝ) - (⌊z⌋ : ℝ)) - Int.fract z := by
      have hkdiff : 1 ≤ (k : ℝ) - (⌊z⌋ : ℝ) := by linarith
      linarith [Int.fract_lt_one z]
    exact le_trans (min_le_right _ _) h1
theorem distToInt_le_fract (a b : ℝ) :
    distToInt (a - b) ≤ |Int.fract a - Int.fract b| := by
  have hsub : a - b - ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ)) = Int.fract a - Int.fract b := by
    rw [← Int.self_sub_floor a, ← Int.self_sub_floor b]
    ring
  have hd := distToInt_le_sub (a - b) (⌊a⌋ - ⌊b⌋)
  simpa [hsub] using hd
theorem distToInt_neg (w : ℝ) : distToInt (-w) = distToInt w := by
  unfold distToInt
  by_cases hw : Int.fract w = 0
  · rw [Int.fract_neg_eq_zero.mpr hw, hw]
  · rw [Int.fract_neg hw, sub_sub_cancel, min_comm]
theorem distToInt_sub_comm (a b : ℝ) : distToInt (a - b) = distToInt (b - a) := by
  simpa only [neg_sub] using distToInt_neg (b - a)
theorem distToInt_eq_zero_iff (z : ℝ) : distToInt z = 0 ↔ ∃ k : ℤ, (k : ℝ) = z := by
  have hfract : distToInt z = 0 ↔ Int.fract z = 0 := by
    unfold distToInt
    rw [min_eq_iff]
    have hright : 0 < 1 - Int.fract z := sub_pos.mpr (Int.fract_lt_one z)
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨h, h.le.trans hright.le⟩
  exact hfract.trans Int.fract_eq_zero_iff
theorem sepCard_le_interval (a L : ℝ) {δ : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (S : Finset ℝ)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + L)
    (hsep : ∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃y : ℝ⦄, y ∈ S → x ≠ y → δ ≤ |x - y|) :
    (S.card : ℝ) ≤ L / δ + 1 := by
  have hmain : ∀ n : ℕ, ∀ S : Finset ℝ, S.card = n →
      ∀ L : ℝ, 0 ≤ L → (∀ x ∈ S, a ≤ x ∧ x ≤ a + L) →
      (∀ ⦃x : ℝ⦄, x ∈ S → ∀ ⦃y : ℝ⦄, y ∈ S → x ≠ y → δ ≤ |x - y|) →
      (S.card : ℝ) ≤ L / δ + 1 := by
    intro n
    induction n with
    | zero =>
        intro S hcard L' hL' hS' hsep'
        have h0 : (S.card : ℝ) = 0 := by simp [hcard]
        rw [h0]
        have h1 : 0 ≤ L' / δ := div_nonneg hL' (le_of_lt hδ)
        nlinarith
    | succ n ih =>
        intro S hcard L' hL' hS' hsep'
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        let m : ℝ := S.max' hne
        let S' : Finset ℝ := S.erase m
        have hm : m ∈ S := S.max'_mem hne
        have hcard' : S'.card + 1 = S.card := by
          dsimp [S']
          exact Finset.card_erase_add_one hm
        have hcardS' : S'.card = n := by omega
        have hS'' : ∀ x ∈ S', a ≤ x ∧ x ≤ m - δ := by
          intro x hx
          have hxS : x ∈ S := (Finset.erase_subset m S) hx
          have hxm : x ≤ m := by
            dsimp [m]
            exact S.le_max' x hxS
          have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
          have hδx : δ ≤ m - x := by
            simpa only [abs_of_nonneg (sub_nonneg.mpr hxm)] using hsep' hm hxS hxne.symm
          exact ⟨(hS' x hxS).1, by linarith⟩
        have hsep'' : ∀ ⦃x : ℝ⦄, x ∈ S' → ∀ ⦃y : ℝ⦄, y ∈ S' → x ≠ y → δ ≤ |x - y| := by
          intro x hx y hy hxy
          exact hsep' (Finset.erase_subset m S hx) (Finset.erase_subset m S hy) hxy
        by_cases hS'empty : S' = ∅
        · have hS'card0 : S'.card = 0 := by
            simpa using congrArg Finset.card hS'empty
          have hcardS : S.card = 1 := by omega
          have hc1 : (S.card : ℝ) = 1 := by exact_mod_cast hcardS
          rw [hc1]
          have h1 : 0 ≤ L' / δ := div_nonneg hL' (le_of_lt hδ)
          nlinarith
        · have hS'ne : S'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS'empty
          rcases hS'ne with ⟨w, hw⟩
          have hw1 : a ≤ w := (hS'' w hw).1
          have hw2 : w ≤ m - δ := (hS'' w hw).2
          have hL'' : 0 ≤ m - δ - a := by linarith
          have hIH := ih S' hcardS' (m - δ - a) hL''
            (by
              intro x hx
              have hx' := hS'' x hx
              exact ⟨hx'.1, by linarith [hx'.2]⟩) hsep''
          have hmle : m ≤ a + L' := (hS' m hm).2
          calc
            (S.card : ℝ) = (S'.card : ℝ) + 1 := by
              exact_mod_cast hcard'.symm
            _ ≤ ((m - δ - a) / δ + 1) + 1 := by linarith [hIH]
            _ = (m - a) / δ + 1 := by
              field_simp [hδ.ne']
              ring
            _ ≤ L' / δ + 1 := by
              have hma : m - a ≤ L' := by linarith
              have hd : (m - a) / δ ≤ L' / δ := div_le_div_of_nonneg_right hma (le_of_lt hδ)
              linarith
  exact hmain S.card S rfl L hL hS hsep
private lemma distToInt_sub_le_fract_sub (x y z : ℝ) :
    distToInt (y - z) ≤ |Int.fract (x - y) - Int.fract (x - z)| := by
  have h := distToInt_le_fract (x - y) (x - z)
  rw [show (x - y) - (x - z) = -(y - z) by ring, distToInt_neg] at h
  exact h
theorem wellSpaced_fract_left_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun y => Int.fract (x - y) ≤ r).card : ℝ) ≤ r / δ + 1 := by
  let S : Finset ℝ := X.filter fun y => Int.fract (x - y) ≤ r
  let T : Finset ℝ := S.image fun y => Int.fract (x - y)
  have hcard : T.card = S.card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    have hdiff : |Int.fract (x - y) - Int.fract (x - z)| = 0 := by
      have hfz' : Int.fract (x - y) = Int.fract (x - z) := by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT : ∀ t ∈ T, 0 ≤ t ∧ t ≤ r := by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    exact ⟨Int.fract_nonneg (x - y), (Finset.mem_filter.mp hy).2⟩
  have hTsep : ∀ ⦃t : ℝ⦄, t ∈ T → ∀ ⦃u : ℝ⦄, u ∈ T → t ≠ u → δ ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z, hz, rfl⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hyz : y ≠ z := by
      intro hyz
      apply htu
      congr
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    linarith
  have hcardT : (T.card : ℝ) ≤ r / δ + 1 :=
    sepCard_le_interval 0 r hδ hr T (by simpa using hT) hTsep
  change (S.card : ℝ) ≤ r / δ + 1
  rw [← hcard]
  exact hcardT
theorem wellSpaced_fract_right_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((X.filter fun y => 1 - Int.fract (x - y) ≤ r).card : ℝ) ≤ r / δ + 1 := by
  let S : Finset ℝ := X.filter fun y => 1 - Int.fract (x - y) ≤ r
  let T : Finset ℝ := S.image fun y => Int.fract (x - y)
  have hcard : T.card = S.card := by
    dsimp [T]
    apply Finset.card_image_of_injOn
    intro y hy z hz hfz
    by_contra hyz
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    have hdiff : |Int.fract (x - y) - Int.fract (x - z)| = 0 := by
      have hfz' : Int.fract (x - y) = Int.fract (x - z) := by simpa using hfz
      rw [hfz']
      norm_num
    linarith
  have hT : ∀ t ∈ T, 1 - r ≤ t ∧ t ≤ 1 := by
    intro t ht
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    have hyr : 1 - Int.fract (x - y) ≤ r := (Finset.mem_filter.mp hy).2
    exact ⟨by linarith, le_of_lt (Int.fract_lt_one (x - y))⟩
  have hTsep : ∀ ⦃t : ℝ⦄, t ∈ T → ∀ ⦃u : ℝ⦄, u ∈ T → t ≠ u → δ ≤ |t - u| := by
    intro t ht u hu htu
    rcases (Finset.mem_image.mp ht) with ⟨y, hy, rfl⟩
    rcases (Finset.mem_image.mp hu) with ⟨z, hz, rfl⟩
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hzX : z ∈ X := (Finset.mem_filter.mp hz).1
    have hyz : y ≠ z := by
      intro hyz
      apply htu
      congr
    have hδyz : δ ≤ distToInt (y - z) := hws hyX hzX hyz
    have hle := distToInt_sub_le_fract_sub x y z
    linarith
  have hcardT : (T.card : ℝ) ≤ r / δ + 1 :=
    sepCard_le_interval (1 - r) r hδ hr T (by simpa [sub_add_cancel] using hT) hTsep
  change (S.card : ℝ) ≤ r / δ + 1
  rw [← hcard]
  exact hcardT
theorem wellSpaced_ball_card_le (X : Finset ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hws : wellSpacedReal X δ) (x : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (_hr1 : r ≤ 1 / 2) :
    ((X.filter fun y => distToInt (x - y) ≤ r).card : ℝ) ≤ 2 * r / δ + 2 := by
  let B : Finset ℝ := X.filter fun y => distToInt (x - y) ≤ r
  let L : Finset ℝ := X.filter fun y => Int.fract (x - y) ≤ r
  let R : Finset ℝ := X.filter fun y => 1 - Int.fract (x - y) ≤ r
  have hsub : B ⊆ L ∪ R := by
    intro y hy
    have hyX : y ∈ X := (Finset.mem_filter.mp hy).1
    have hyB : distToInt (x - y) ≤ r := (Finset.mem_filter.mp hy).2
    have hmin : min (Int.fract (x - y)) (1 - Int.fract (x - y)) ≤ r := by
      dsimp [distToInt] at hyB
      exact hyB
    rcases (min_le_iff.mp hmin) with hf | hf
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hyX, hf⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hyX, hf⟩))
  have hB : B.card ≤ L.card + R.card := by
    have h1 : B.card ≤ (L ∪ R).card := Finset.card_le_card hsub
    exact le_trans h1 (Finset.card_union_le L R)
  have hL : (L.card : ℝ) ≤ r / δ + 1 := wellSpaced_fract_left_card_le X hδ hws x hr0
  have hR : (R.card : ℝ) ≤ r / δ + 1 := wellSpaced_fract_right_card_le X hδ hws x hr0
  calc
    (B.card : ℝ) ≤ (L.card : ℝ) + (R.card : ℝ) := by exact_mod_cast hB
    _ ≤ (r / δ + 1) + (r / δ + 1) := by linarith
    _ = 2 * r / δ + 2 := by ring
theorem charReal_zero : charReal 0 = 1 := by
  dsimp [charReal]
  simp
theorem charRealSubIcc_zero (M : ℤ) (N : ℕ) : charRealSubIcc M N 0 = (N : ℂ) := by
  simp [charRealSubIcc_eq_shift, charReal_zero]
theorem charRealSubIcc_neg (M : ℤ) (N : ℕ) (z : ℝ) :
    charRealSubIcc M N (-z) = star (charRealSubIcc M N z) := by
  simp only [charRealSubIcc, mul_neg, charReal_neg, star_sum]
theorem charRealSubIcc_norm_sym (M : ℤ) (N : ℕ) (x y : ℝ) :
    ‖charRealSubIcc M N (x - y)‖ = ‖charRealSubIcc M N (y - x)‖ := by
  rw [show y - x = -(x - y) from (neg_sub x y).symm, charRealSubIcc_neg, norm_star]
theorem shell_geom_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {J : ℕ}
    (hJ : (1 / 2 : ℝ) ^ J < ρ) :
    1 / (2 * ρ) ≤
      ∑ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
  let p : ℕ → Prop := fun j => (1 / 2 : ℝ) ^ j < ρ
  have hp : ∃ j, p j := ⟨J, hJ⟩
  let k : ℕ := Nat.find hp
  have hk : p k := Nat.find_spec hp
  have hkmin : ∀ j < k, ¬p j := by
    intro j hj hj'
    have hle : Nat.find hp ≤ j := Nat.find_min' hp hj'
    omega
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with hk0 | hk1
    · have : (1 : ℝ) < ρ := by simpa [p, hk0] using hk
      linarith
    · have : (1 / 2 : ℝ) < ρ := by simpa [p, hk1] using hk
      linarith
  have hkJ : k ≤ J := by
    by_contra h
    have hJk : J < k := lt_of_not_ge h
    have hnp : ¬p J := hkmin J hJk
    exact hnp hJ
  have hρk : (1 / 2 : ℝ) ^ k < ρ := hk
  have h2ρ : (1 / 2 : ℝ) ^ (k - 1) < 2 * ρ := by
    have hmul : 2 * ((1 / 2 : ℝ) ^ k) < 2 * ρ := by
      exact mul_lt_mul_of_pos_left hρk (by norm_num : 0 < (2 : ℝ))
    have hred : 2 * ((1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ (k - 1) := by
      have hkform : k = (k - 1) + 1 := by omega
      nth_rewrite 1 [hkform]
      rw [pow_succ']
      ring_nf
    rwa [hred] at hmul
  have hbound : 1 / (2 * ρ) < (2 : ℝ) ^ (k - 1) := by
    have hpos1 : 0 < (1 / 2 : ℝ) ^ (k - 1) := pow_pos (by norm_num) (k - 1)
    have hpos2 : 0 < 2 * ρ := by nlinarith [hρ0]
    have h1 : 1 / (2 * ρ) < 1 / ((1 / 2 : ℝ) ^ (k - 1)) :=
      one_div_lt_one_div_of_lt hpos1 h2ρ
    have h2 : 1 / ((1 / 2 : ℝ) ^ (k - 1)) = (2 : ℝ) ^ (k - 1) := by
      rw [one_div_pow]
      field_simp
    simpa [h2] using h1
  have hind : ∀ j ∈ Finset.Icc 2 k, ρ ≤ (1 / 2 : ℝ) ^ (j - 1) := by
    intro j hj
    have hj' : 2 ≤ j ∧ j ≤ k := Finset.mem_Icc.mp hj
    have hj1 : j - 1 < k := by omega
    have hnp : ¬p (j - 1) := hkmin (j - 1) hj1
    dsimp [p] at hnp
    exact le_of_not_gt hnp
  have hcong : (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1)) =
      ∑ j ∈ Finset.Icc 2 k,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (hind j hj)]
    ring
  have hsub : Finset.Icc 2 k ⊆ Finset.Icc 2 J := Finset.Icc_subset_Icc (by norm_num) hkJ
  have hnonneg : ∀ j ∈ Finset.Icc 2 J, j ∉ Finset.Icc 2 k →
      0 ≤ (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    intro j hj hjn
    by_cases hc : ρ ≤ (1 / 2 : ℝ) ^ (j - 1)
    · rw [if_pos hc]
      positivity
    · rw [if_neg hc]
      positivity
  have hsum_low : (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1)) ≤
      ∑ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
    calc
      (∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1))
          = ∑ j ∈ Finset.Icc 2 k,
              (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := hcong
      _ ≤ ∑ j ∈ Finset.Icc 2 J,
              (2 : ℝ) ^ (j - 1) * if ρ ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hlast : (2 : ℝ) ^ (k - 1) ≤ ∑ j ∈ Finset.Icc 2 k, (2 : ℝ) ^ (j - 1) := by
    have hnon : ∀ j ∈ Finset.Icc 2 k, 0 ≤ (2 : ℝ) ^ (j - 1) := by
      intro j hj
      positivity
    have hk2mem : k ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hk2, le_rfl⟩
    exact Finset.single_le_sum hnon hk2mem
  exact le_of_lt (lt_of_lt_of_le hbound (le_trans hlast hsum_low))
theorem half_pow_mul_two_pow (m : ℕ) : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
  rw [one_div_pow]
  exact div_mul_cancel₀ (1 : ℝ) (pow_ne_zero m (by norm_num))
theorem half_pow_le_half {m : ℕ} (hm : 1 ≤ m) : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
  rw [one_div_pow]
  have h2m : 2 ≤ (2 : ℝ) ^ m := by
    have hpow1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    simpa using hpow1
  have hpos : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  exact one_div_le_one_div_of_le (by norm_num : 0 < (2 : ℝ)) h2m
private noncomputable def largeSieveBound (N : ℕ) (δ : ℝ) : ℝ :=
  (N : ℝ) + (2 * (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) + 12) / δ
theorem largeSieveBound_nonneg (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ largeSieveBound N δ := by
  unfold largeSieveBound
  positivity
theorem log2_ceil_half_lt {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    (1 / 2 : ℝ) ^ (Nat.ceil (Real.log (1 / δ) / Real.log 2) + 1) < δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil : Real.log (1 / δ) / Real.log 2 <
      (Nat.ceil (Real.log (1 / δ) / Real.log 2) : ℝ) + 1 := by
    have hle := Nat.le_ceil (Real.log (1 / δ) / Real.log 2)
    linarith
  have hlog := (div_lt_iff₀ hlog2).mp hceil
  apply (Real.log_lt_log_iff (pow_pos (by norm_num) _) hδ).mp
  rw [Real.log_pow]
  simp only [Nat.cast_add, Nat.cast_one, one_div, Real.log_inv] at hlog ⊢
  nlinarith
theorem log2_ceil_two_pow_lt {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 : ℝ) ^ Nat.ceil (Real.log (1 / δ) / Real.log 2) < 2 / δ := by
  let a : ℝ := Real.log (1 / δ) / Real.log 2
  let K : ℕ := Nat.ceil a
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : 1 < (2 : ℝ))
  have ha0 : 0 ≤ a := by
    dsimp [a]
    have h1d : 1 ≤ 1 / δ := one_le_one_div hδ hδ1
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h1d
    exact div_nonneg hlog (le_of_lt hlog2pos)
  have hK : (K : ℝ) < a + 1 := by
    dsimp [K]
    exact Nat.ceil_lt_add_one ha0
  have hmono : (2 : ℝ) ^ (K : ℝ) < (2 : ℝ) ^ (a + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hK
  have hmono' : (2 : ℝ) ^ K < (2 : ℝ) ^ (a + 1) := by
    simpa [Real.rpow_natCast] using hmono
  have h2a : (2 : ℝ) ^ a = 1 / δ := by
    dsimp [a]
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    have harg : Real.log 2 * (Real.log (1 / δ) / Real.log 2) = Real.log (1 / δ) := by
      field_simp [hlog2pos.ne']
    have hpos : 0 < 1 / δ := by positivity
    calc
      Real.exp (Real.log 2 * (Real.log (1 / δ) / Real.log 2))
          = Real.exp (Real.log (1 / δ)) := by rw [harg]
      _ = 1 / δ := Real.exp_log hpos
  have h2 : (2 : ℝ) ^ (a + 1) = 2 / δ := by
    calc
      (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ a * (2 : ℝ) ^ 1 := Real.rpow_add (by norm_num) a 1
      _ = (1 / δ) * 2 := by
        rw [h2a]
        norm_num
      _ = 2 / δ := by ring
  exact lt_of_lt_of_eq hmono' h2
theorem wellSpacedRowSum (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (X : Finset ℝ)
    (hws : wellSpacedReal X δ) (x : ℝ) (hx : x ∈ X) :
    (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖) ≤ largeSieveBound N δ := by
  by_cases hδhalf : δ ≤ 1 / 2
  · let K : ℕ := Nat.ceil (Real.log (1 / δ) / Real.log 2)
    let J : ℕ := K + 1
    have hδle1 : δ ≤ 1 := le_trans hδhalf (by norm_num)
    have hJδ : (1 / 2 : ℝ) ^ J < δ := by
      dsimp [J, K]
      exact log2_ceil_half_lt hδ hδle1
    have hsplit : (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖) =
        (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
      calc
        (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖)
            = ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ + ‖charRealSubIcc M N (x - x)‖ := by
              exact (Finset.sum_erase_add X (fun y => ‖charRealSubIcc M N (x - y)‖) hx).symm
        _ = ‖charRealSubIcc M N (x - x)‖ + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
              rw [add_comm]
        _ = (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := by
              have hz : charRealSubIcc M N 0 = (N : ℂ) := charRealSubIcc_zero M N
              rw [show x - x = 0 by ring, hz]
              norm_num
    have hfar : (∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖) ≤
        ∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)) := by
      apply Finset.sum_le_sum
      intro y hy
      have hyX : y ∈ X := (Finset.erase_subset x X) hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hδy0 : δ ≤ distToInt (y - x) := hws hyX hx hyx
      have hδy : δ ≤ distToInt (x - y) := by
        rwa [distToInt_sub_comm y x] at hδy0
      have hnotint : ¬ ∃ k : ℤ, (k : ℝ) = x - y := by
        intro hk
        have h0 : distToInt (x - y) = 0 := (distToInt_eq_zero_iff (x - y)).mpr hk
        linarith
      exact (geomSum_exp_bound_Icc M N (x - y)).2 hnotint
    have hpt : ∀ y ∈ X.erase x,
        1 / (2 * distToInt (x - y)) ≤
          ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
            if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
      intro y hy
      have hyX : y ∈ X := (Finset.erase_subset x X) hy
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      have hδy0 : δ ≤ distToInt (y - x) := hws hyX hx hyx
      have hδy : δ ≤ distToInt (x - y) := by
        rwa [distToInt_sub_comm y x] at hδy0
      have hρ0 : 0 < distToInt (x - y) := lt_of_lt_of_le hδ hδy
      have hρ : distToInt (x - y) ≤ 1 / 2 := distToInt_le_half (x - y)
      have hJρ : (1 / 2 : ℝ) ^ J < distToInt (x - y) := lt_of_lt_of_le hJδ hδy
      exact shell_geom_bound hρ0 hρ hJρ
    have hshell : (∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y))) ≤
        ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
          ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
      calc
        (∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)))
            ≤ ∑ y ∈ X.erase x,
                ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
                  if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
                  exact Finset.sum_le_sum hpt
        _ = ∑ j ∈ Finset.Icc 2 J,
                ∑ y ∈ X.erase x, (2 : ℝ) ^ (j - 1) *
                  if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0 := by
                  rw [Finset.sum_comm]
        _ ≤ ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
              ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
              apply Finset.sum_le_sum
              intro j hj
              have hle : (∑ y ∈ X.erase x, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) ≤
                  (∑ y ∈ X, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) := by
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x X)
                  (by intro y hy hyneg; positivity)
              have hb : (∑ y ∈ X, (2 : ℝ) ^ (j - 1) *
                    if distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1) then (1 : ℝ) else 0) =
                  (2 : ℝ) ^ (j - 1) *
                    ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) := by
                rw [← Finset.mul_sum]
                congr 1
                exact Finset.sum_boole (fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)) X
              rw [← hb]
              exact hle
    have hballs : ∀ j ∈ Finset.Icc 2 J,
        ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ) ≤
          2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2 := by
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm1 : 1 ≤ j - 1 := by omega
      have hjr : (1 / 2 : ℝ) ^ (j - 1) ≤ 1 / 2 := half_pow_le_half hjm1
      have hjr0 : 0 ≤ (1 / 2 : ℝ) ^ (j - 1) := by positivity
      exact wellSpaced_ball_card_le X hδ hws x hjr0 hjr
    have hshell2 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
          ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ)) ≤
        ∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (hballs j hj) (pow_nonneg (by norm_num) (j - 1))
    have hterm : ∀ j ∈ Finset.Icc 2 J,
        (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2) =
          (2 : ℝ) / δ + (2 : ℝ) ^ j := by
      intro j hj
      have hcancel : (1 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1) = 1 :=
        half_pow_mul_two_pow (j - 1)
      have h1 : (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ) = (2 : ℝ) / δ := by
        calc
          (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ)
              = (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1)) / δ := by ring
          _ = 2 * ((1 / 2 : ℝ) ^ (j - 1) * (2 : ℝ) ^ (j - 1)) / δ := by ring
          _ = 2 / δ := by rw [hcancel]; ring
      have h2 : (2 : ℝ) ^ (j - 1) * 2 = (2 : ℝ) ^ j := by
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        have hjj : j - 1 + 1 = j := by omega
        nth_rewrite 2 [← hjj]
        rw [pow_succ]
      calc
        (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)
            = (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ) + (2 : ℝ) ^ (j - 1) * 2 := by ring
        _ = (2 : ℝ) / δ + (2 : ℝ) ^ j := by rw [h1, h2]
    have hshell3 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) =
        (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) := by
      have hcong : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) =
          ∑ j ∈ Finset.Icc 2 J, ((2 : ℝ) / δ + (2 : ℝ) ^ j) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hterm j hj
      rw [hcong, Finset.sum_add_distrib]
    have hcardJ : ((Finset.Icc 2 J).card : ℝ) ≤ (J : ℝ) + 1 := by
      have hsub : Finset.Icc 2 J ⊆ Finset.range (J + 1) := by
        intro j hj
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hc : (Finset.Icc 2 J).card ≤ (Finset.range (J + 1)).card := Finset.card_le_card hsub
      have hcr : (Finset.range (J + 1)).card = J + 1 := by simp
      have hc' : (Finset.Icc 2 J).card ≤ J + 1 := by
        rw [hcr] at hc
        exact hc
      exact_mod_cast hc'
    have hsum2 : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) ≤ (2 * (K : ℝ) + 4) / δ := by
      have hsc : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) =
          (2 / δ) * ((Finset.Icc 2 J).card : ℝ) := by
        rw [Finset.sum_const]
        simp [nsmul_eq_mul]
        ring
      rw [hsc]
      have hpos : 0 ≤ 2 / δ := by positivity
      have hm : (2 / δ) * ((Finset.Icc 2 J).card : ℝ) ≤ (2 / δ) * ((J : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hcardJ hpos
      have hcalc : (2 / δ) * ((J : ℝ) + 1) = (2 * (K : ℝ) + 4) / δ := by
        have hJ : (J : ℝ) = (K : ℝ) + 1 := by
          simp [J]
        rw [hJ]
        ring
      exact le_trans hm (le_of_eq hcalc)
    have hsumj : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ (J + 1) := by
      have hsub : Finset.Icc 2 J ⊆ Finset.range (J + 1) := by
        intro j hj
        have hj' : 2 ≤ j ∧ j ≤ J := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hle : (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤
          ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hjn => by positivity)
      have hgeom : (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) = (2 : ℝ) ^ (J + 1) - 1 := by
        have hg := geom_sum_mul (2 : ℝ) (J + 1)
        have htwo : (2 : ℝ) - 1 = 1 := by norm_num
        rw [htwo] at hg
        simpa using hg
      calc
        (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j) ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := hle
        _ = (2 : ℝ) ^ (J + 1) - 1 := hgeom
        _ ≤ (2 : ℝ) ^ (J + 1) := by linarith
    have hpowK : (2 : ℝ) ^ (K + 2) ≤ 8 / δ := by
      have hK : (2 : ℝ) ^ K < 2 / δ := log2_ceil_two_pow_lt hδ hδle1
      calc
        (2 : ℝ) ^ (K + 2) = (2 : ℝ) ^ K * (2 : ℝ) ^ 2 := by
          rw [pow_add]
        _ ≤ (2 / δ) * 4 := by nlinarith [hK]
        _ = 8 / δ := by ring
    have hpowJ : (2 : ℝ) ^ (J + 1) ≤ 8 / δ := by
      dsimp [J]
      simpa [Nat.add_assoc] using hpowK
    calc
      (∑ y ∈ X, ‖charRealSubIcc M N (x - y)‖)
          = (N : ℝ) + ∑ y ∈ X.erase x, ‖charRealSubIcc M N (x - y)‖ := hsplit
      _ ≤ (N : ℝ) + ∑ y ∈ X.erase x, 1 / (2 * distToInt (x - y)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hfar
      _ ≤ (N : ℝ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ (j - 1) *
            ((X.filter fun y => distToInt (x - y) ≤ (1 / 2 : ℝ) ^ (j - 1)).card : ℝ)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hshell
      _ ≤ (N : ℝ) + (∑ j ∈ Finset.Icc 2 J,
            (2 : ℝ) ^ (j - 1) * (2 * (1 / 2 : ℝ) ^ (j - 1) / δ + 2)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) hshell2
      _ = (N : ℝ) + ((∑ j ∈ Finset.Icc 2 J, (2 : ℝ) / δ) + (∑ j ∈ Finset.Icc 2 J, (2 : ℝ) ^ j)) := by
            rw [hshell3]
      _ ≤ (N : ℝ) + ((2 * (K : ℝ) + 4) / δ + (2 : ℝ) ^ (J + 1)) := by
            exact add_le_add (le_rfl : (N : ℝ) ≤ (N : ℝ)) (add_le_add hsum2 hsumj)
      _ ≤ (N : ℝ) + (2 * (K : ℝ) + 12) / δ := by
            have h1 : (2 * (K : ℝ) + 4) / δ + (2 : ℝ) ^ (J + 1) ≤ (2 * (K : ℝ) + 4) / δ + 8 / δ := by
              exact add_le_add (le_rfl : (2 * (K : ℝ) + 4) / δ ≤ (2 * (K : ℝ) + 4) / δ) hpowJ
            have h2 : (2 * (K : ℝ) + 4) / δ + 8 / δ = (2 * (K : ℝ) + 12) / δ := by ring
            linarith
      _ = largeSieveBound N δ := by
            dsimp [largeSieveBound, K]
  ·
    have hX : X = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, ?_⟩
      intro y hy
      by_contra hyx
      have hsep := hws hy hx hyx
      have hhalf := distToInt_le_half (y - x)
      linarith
    have hbound : (N : ℝ) ≤ largeSieveBound N δ := by
      unfold largeSieveBound
      exact le_add_of_nonneg_right (by positivity)
    simpa [hX, charRealSubIcc_zero] using hbound
theorem quadraticFormBound {ι : Type*} (s : Finset ι) (K : ι → ι → ℂ) (b : ι → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hsym : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ = ‖K y x‖)
    (hrow : ∀ x ∈ s, (∑ y ∈ s, ‖K x y‖) ≤ C) :
    ‖(∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y : ℂ)‖ ≤ C * ∑ x ∈ s, ‖b x‖ ^ 2 := by
  let u : ι × ι → ℝ := fun p => ‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)
  let v : ι × ι → ℝ := fun p => ‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)
  have htri : ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖ ≤
      ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
    calc
      ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖
          ≤ ∑ x ∈ s, ‖∑ y ∈ s, b x * star (b y) * K x y‖ :=
            norm_sum_le s (fun x => ∑ y ∈ s, b x * star (b y) * K x y)
      _ ≤ ∑ x ∈ s, ∑ y ∈ s, ‖b x * star (b y) * K x y‖ := by
            apply Finset.sum_le_sum
            intro x hx
            exact norm_sum_le s (fun y => b x * star (b y) * K x y)
      _ = ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := by
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [norm_mul, norm_mul, norm_star]
  have hsumU : (∑ p ∈ s ×ˢ s, u p ^ 2) ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
    calc
      (∑ p ∈ s ×ˢ s, (‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)) ^ 2)
          = ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ ^ 2 * ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ = ∑ x ∈ s, ‖b x‖ ^ 2 * (∑ y ∈ s, ‖K x y‖) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ s, ‖b x‖ ^ 2 * C := by
            apply Finset.sum_le_sum
            intro x hx
            exact mul_le_mul_of_nonneg_left (hrow x hx) (sq_nonneg _)
      _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hsumV : (∑ p ∈ s ×ˢ s, v p ^ 2) ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
    calc
      (∑ p ∈ s ×ˢ s, (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)) ^ 2)
          = ∑ x ∈ s, ∑ y ∈ s, ‖b y‖ ^ 2 * ‖K x y‖ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro x hx
            apply Finset.sum_congr rfl
            intro y hy
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      _ = ∑ y ∈ s, ‖b y‖ ^ 2 * (∑ x ∈ s, ‖K x y‖) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.mul_sum]
      _ ≤ ∑ y ∈ s, ‖b y‖ ^ 2 * C := by
            apply Finset.sum_le_sum
            intro y hy
            have hxy : (∑ x ∈ s, ‖K x y‖) = ∑ x ∈ s, ‖K y x‖ := by
              apply Finset.sum_congr rfl
              intro x hx
              exact hsym x hx y hy
            have hle : (∑ x ∈ s, ‖K y x‖) ≤ C := hrow y hy
            rw [hxy]
            exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
  have hcs : (∑ p ∈ s ×ˢ s, u p * v p) ≤
      Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ s) u v
  have htri2 : ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖ ≤
      ∑ p ∈ s ×ˢ s, u p * v p := by
    calc
      ‖∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y‖
          ≤ ∑ x ∈ s, ∑ y ∈ s, ‖b x‖ * ‖b y‖ * ‖K x y‖ := htri
      _ = ∑ p ∈ s ×ˢ s, ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖ := by
            rw [Finset.sum_product]
      _ = ∑ p ∈ s ×ˢ s, u p * v p := by
            apply Finset.sum_congr rfl
            intro p hp
            dsimp [u, v]
            have hsq : Real.sqrt (‖K p.1 p.2‖) * Real.sqrt (‖K p.1 p.2‖) = ‖K p.1 p.2‖ := by
              rw [← pow_two, Real.sq_sqrt (norm_nonneg _)]
            calc
              ‖b p.1‖ * ‖b p.2‖ * ‖K p.1 p.2‖
                  = (‖b p.1‖ * Real.sqrt (‖K p.1 p.2‖)) *
                      (‖b p.2‖ * Real.sqrt (‖K p.1 p.2‖)) := by
                    conv_lhs =>
                      rw [hsq.symm]
                    ring
              _ = u p * v p := rfl
  have hS : 0 ≤ ∑ x ∈ s, ‖b x‖ ^ 2 := Finset.sum_nonneg (fun x hx => sq_nonneg _)
  have hCS : 0 ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := mul_nonneg hC hS
  calc
    ‖(∑ x ∈ s, ∑ y ∈ s, b x * star (b y) * K x y : ℂ)‖
        ≤ ∑ p ∈ s ×ˢ s, u p * v p := htri2
    _ ≤ Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) := hcs
    _ ≤ C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
          have hU : Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) ≤
              Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumU
          have hV : Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2) ≤
              Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
            (Real.sqrt_le_sqrt_iff hCS).2 hsumV
          calc
            Real.sqrt (∑ p ∈ s ×ˢ s, u p ^ 2) * Real.sqrt (∑ p ∈ s ×ˢ s, v p ^ 2)
                ≤ Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) * Real.sqrt (C * ∑ x ∈ s, ‖b x‖ ^ 2) :=
                  mul_le_mul hU hV (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = C * (∑ x ∈ s, ‖b x‖ ^ 2) := by
                  rw [← pow_two, Real.sq_sqrt hCS]
theorem largeSieveDual_wellSpaced (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hws : wellSpacedReal X δ) (b : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2)
      ≤ largeSieveBound N δ * (∑ x ∈ X, ‖b x‖ ^ 2) := by
  let S : ℝ := ∑ n ∈ Finset.Icc (M + 1) (M + N),
    ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2
  have hS : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun n hn => sq_nonneg _)
  have hnorm : S = ‖(S : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hS]
  have hdq := dualQuadraticIdentity_Icc M N X b
  have hinner : ∀ x y : ℝ,
      (∑ n ∈ Finset.Icc (M + 1) (M + N), star (charReal ((n : ℝ) * (x - y)))) =
        star (charRealSubIcc M N (x - y)) := by
    intro x y
    have hm1 := star_sum (s := Finset.Icc (M + 1) (M + N))
      (fun n : ℤ => charReal ((n : ℝ) * (x - y)))
    exact hm1.symm
  have hqb := quadraticFormBound X (fun x y => star (charRealSubIcc M N (x - y))) b
    (largeSieveBound_nonneg N hδ)
    (by
      intro x hx y hy
      rw [norm_star, norm_star, charRealSubIcc_norm_sym])
    (by
      intro x hx
      simpa [norm_star] using wellSpacedRowSum M N hδ X hws x hx)
  have hchain : (↑(∑ n ∈ Finset.Icc (M + 1) (M + N),
        ‖∑ x ∈ X, star (charReal ((n : ℝ) * x)) * b x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ X, ∑ y ∈ X, b x * star (b y) * star (charRealSubIcc M N (x - y)) := by
    rw [hdq]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hinner x y]
  calc
    S = ‖(S : ℂ)‖ := hnorm
    _ = ‖(∑ x ∈ X, ∑ y ∈ X, b x * star (b y) * star (charRealSubIcc M N (x - y)) : ℂ)‖ := by
          rw [hchain]
    _ ≤ largeSieveBound N δ * (∑ x ∈ X, ‖b x‖ ^ 2) := hqb
theorem largeSievePrimal_wellSpaced (M : ℤ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (X : Finset ℝ) (hws : wellSpacedReal X δ) (a : ℤ → ℂ) :
    (∑ x ∈ X, ‖∑ n ∈ Finset.Icc (M + 1) (M + N), (charReal ((n : ℝ) * x) : ℂ) * a n‖ ^ 2)
      ≤ largeSieveBound N δ * (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖a n‖ ^ 2) := by
  have hdual := largeSieveDual_wellSpaced M N hδ X hws
  exact (largeSieveDuality (s := X) (t := Finset.Icc (M + 1) (M + N))
    (A := fun x n => (charReal ((n : ℝ) * x) : ℂ)) (largeSieveBound_nonneg N hδ)).2 hdual a
end
end AnalyticNumberTheory.LargeSieve
end
/- H2PTotient -/
section
namespace TwinH2.PrimeConditions
private theorem totient_square_bounds (n : ℕ) :
    (n % 2 = 1 → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have hp1 : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have hpk : p ^ k ≤ (p ^ k) ^ 2 := by nlinarith
      by_cases hp2 : p = 2
      · subst p
        constructor
        · intro hodd
          simp [pow_succ, Nat.mul_mod] at hodd
        · simp only [Nat.reduceSub, mul_one, pow_succ]
          nlinarith
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
        have hbase : p ≤ (p - 1) ^ 2 := by nlinarith
        have hprod := Nat.mul_le_mul hpk hbase
        have hbound : p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2 := by
          rw [pow_succ]
          nlinarith [hprod]
        exact ⟨fun _ => hbound, by omega⟩
  | coprime m n hm hn hmn ihm ihn =>
    rw [Nat.totient_mul hmn]
    have hoddm (ho : (m * n) % 2 = 1) : m % 2 = 1 := by
      have hlt := Nat.mod_lt m (by omega : 0 < 2)
      by_contra h
      have hz : m % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    have hoddn (ho : (m * n) % 2 = 1) : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by omega : 0 < 2)
      by_contra h
      have hz : n % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    constructor
    · intro ho
      have hprod := Nat.mul_le_mul (ihm.1 (hoddm ho)) (ihn.1 (hoddn ho))
      simpa [mul_pow] using hprod
    · by_cases hm0 : m % 2 = 0
      · have hn1 : n % 2 = 1 := by
          have hlt := Nat.mod_lt n (by omega : 0 < 2)
          by_contra h
          have hn0 : n % 2 = 0 := by omega
          exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
            (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn0) hmn
        have hprod := Nat.mul_le_mul ihm.2 (ihn.1 hn1)
        nlinarith [hprod]
      · have hm1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by omega : 0 < 2)
          omega
        have hprod := Nat.mul_le_mul (ihm.1 hm1) ihn.2
        nlinarith [hprod]
theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2
theorem reciprocal_totient_le_two_div_sqrt {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) / q.totient ≤ 2 / Real.sqrt q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hqR
  have hbound : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast le_two_totient_sq q
  have hsquare := Real.sq_sqrt hqR.le
  have hroot : Real.sqrt q ≤ 2 * (q.totient : ℝ) := by nlinarith
  exact (div_le_div_iff₀ hφ hs).2 (by simpa using hroot)
end TwinH2.PrimeConditions
end
/- PrimeNumberTheoremAnd.Defs -/
section
section
open ArithmeticFunction hiding log
open _root_.Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev
open Classical in
private noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊
end
end
/- BombieriVinogradov.Definitions.PrimeCounting -/
section
section
private noncomputable def countPrimeResidue (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard
namespace BombieriVinogradov
private noncomputable def primeCounting (x : ℝ) : ℝ :=
  pi x
end BombieriVinogradov
end
end
/- BombieriVinogradov.Definitions.WeightedBombieriVinogradov -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
private noncomputable def psiGlobal (x : Nat) : Real :=
  Finset.sum (Finset.Icc 1 x) ArithmeticFunction.vonMangoldt
private noncomputable def psiProgression (x N : Nat) (a : ZMod N) : Real :=
  Finset.sum (Finset.Icc 1 x)
    (fun n => if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.Definitions -/
section
namespace BombieriVinogradov.PrimeCountingConversion
private noncomputable def thetaGlobalNat (N : Nat) : Real :=
  Finset.sum (Finset.Icc 1 N) (fun n => if n.Prime then Real.log (n : Real) else 0)
private noncomputable def thetaProgressionNat (N q : Nat) (a : ZMod q) : Real :=
  Finset.sum (Finset.Icc 1 N)
    (fun n : Nat => if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0)
private def primeProgressionNat (N q : Nat) (a : ZMod q) : Nat :=
  ((Finset.Icc 1 N).filter (fun n : Nat => And n.Prime ((n : ZMod q) = a))).card
private def primeGlobalNat (N : Nat) : Nat :=
  ((Finset.Icc 1 N).filter Nat.Prime).card
private noncomputable def centeredPsiCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
    ArithmeticFunction.vonMangoldt n / (q.totient : Real)
private noncomputable def centeredThetaCoefficient (n q : Nat) (a : ZMod q) : Real :=
  (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) -
    (if n.Prime then Real.log (n : Real) else 0) / (q.totient : Real)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimeCountBridge -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeGlobalNat_eq_primeCounting (N : Nat) :
    primeGlobalNat N = N.primeCounting := by
  unfold primeGlobalNat
  calc
    ((Finset.Icc 1 N).filter Nat.Prime).card = N.primesLE.card :=
      congrArg Finset.card (Nat.primesLE_eq_filter_Icc_one N).symm
    _ = N.primeCounting := Nat.primesLE_card_eq_primeCounting N
theorem primeProgressionNat_eq_primeCountingZMod {x : Real} (hx : 0 <= x)
    (q : Nat) (a : ZMod q) :
    primeProgressionNat (Nat.floor x) q a = countPrimeResidue x q a := by
  let S : Set Nat := {n | And n.Prime (And ((n : ZMod q) = a) ((n : Real) <= x))}
  have hSubset : S <= Set.Iic (Nat.floor x) := by
    intro n hn
    exact Nat.le_floor hn.2.2
  have hFinite : S.Finite := (Set.finite_Iic (Nat.floor x)).subset hSubset
  have hSet : {n : Nat | And n.Prime
      (And ((n : ZMod q) = a) ((n : Real) <= x))} = S := by rfl
  unfold countPrimeResidue
  rw [hSet, Set.ncard_eq_toFinset_card S hFinite]
  unfold primeProgressionNat
  apply congrArg Finset.card
  ext n
  rw [hFinite.mem_toFinset]
  apply Iff.intro
  case mp =>
    intro hn
    have hData := Finset.mem_filter.mp hn
    have hRange := Finset.mem_Icc.mp hData.1
    have hnCast : (n : Real) <= (Nat.floor x : Real) := Nat.cast_le.mpr hRange.2
    exact And.intro hData.2.1
      (And.intro hData.2.2 (hnCast.trans (Nat.floor_le hx)))
  case mpr =>
    intro hn
    have hUpper : n <= Nat.floor x := Nat.le_floor hn.2.2
    exact Finset.mem_filter.mpr
      (And.intro (Finset.mem_Icc.mpr (And.intro hn.1.one_le hUpper))
        (And.intro hn.1 hn.2.1))
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Definitions.Statement -/
section
section
open Finset _root_.Nat Real
private def BVStatement : Prop :=
  ∀ theta < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ theta⌋₊,
      ⨆ a : (ZMod q)ˣ,
        |((countPrimeResidue x q a : ℝ) - pi x / q.totient : ℝ)| ≤
          c * x / x.log ^ A
namespace BombieriVinogradov
private noncomputable def primeDiscrepancy (x : Real) (q : Nat) (a : (ZMod q)ˣ) : Real :=
  |(countPrimeResidue x q a : Real) - primeCounting x / q.totient|
private noncomputable def maxPrimeDiscrepancy (x : Real) (q : Nat) : Real :=
  ⨆ a : (ZMod q)ˣ, primeDiscrepancy x q a
private noncomputable def averagePrimeDiscrepancy (x theta : Real) : Real :=
  ∑ q ∈ Icc (1 : Nat) ⌊x ^ theta⌋₊, maxPrimeDiscrepancy x q
private def Statement : Prop :=
  TailSharedZero.BVStatement
theorem statement_iff_average : Statement ↔
    ∀ theta < (1 / 2 : Real), ∀ A ≥ (1 : Real), ∃ c > (0 : Real), ∀ x ≥ (3 : Real),
      averagePrimeDiscrepancy x theta ≤ c * x / x.log ^ A := by
  rfl
end BombieriVinogradov
end
end
/- H2PBasic -/
section
open Filter Finset
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
theorem primeProgressionNat_le_div_add_one (N q : ℕ) (a : ZMod q) :
    primeProgressionNat N q a ≤ N / q + 1 := by
  classical
  let S := (Icc 1 N).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a)
  have hinj : Set.InjOn (fun n : ℕ => n / q) S := by
    intro m hm n hn he
    have hcast : (m : ZMod q) = n :=
      (mem_filter.mp hm).2.2.trans (mem_filter.mp hn).2.2.symm
    have hmod : m % q = n % q := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
    change m / q = n / q at he
    calc
      m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
      _ = n % q + q * (n / q) := by rw [hmod, he]
      _ = n := Nat.mod_add_div n q
  have himage : S.image (fun n => n / q) ⊆ range (N / q + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  calc
    primeProgressionNat N q a = S.card := rfl
    _ = (S.image (fun n => n / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (N / q + 1)).card := card_le_card himage
    _ = _ := card_range _
theorem primeGlobalNat_le (N : ℕ) : primeGlobalNat N ≤ N := by
  unfold primeGlobalNat
  calc
    _ ≤ (Icc 1 N).card := card_filter_le _ _
    _ = N := by simp
theorem primeCounting_le {x : ℝ} (hx : 0 ≤ x) :
    BombieriVinogradov.primeCounting x ≤ x := by
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x
  rw [← primeGlobalNat_eq_primeCounting]
  exact (Nat.cast_le.mpr (primeGlobalNat_le _)).trans (Nat.floor_le hx)
theorem primeCountingZMod_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (a : ZMod q) :
    (countPrimeResidue x q a : ℝ) ≤ x / q + 1 := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  have hn := Nat.mul_le_mul_left q (primeProgressionNat_le_div_add_one ⌊x⌋₊ q a)
  have hd := Nat.mul_div_le ⌊x⌋₊ q
  have hb : q * primeProgressionNat ⌊x⌋₊ q a ≤ ⌊x⌋₊ + q := by
    nlinarith
  have hcast : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤ x + q :=
    (by exact_mod_cast hb : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤
      (⌊x⌋₊ : ℝ) + q).trans (add_le_add (Nat.floor_le hx) le_rfl)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : (primeProgressionNat ⌊x⌋₊ q a : ℝ) ≤ (x + (q : ℝ)) / q :=
    (le_div_iff₀ hqR).2 (by simpa [mul_comm] using hcast)
  calc
    _ ≤ (x + q) / q := hh
    _ = x / q + 1 := by field_simp
theorem large_modulus_scalar {x : ℝ} (hx : 1 ≤ x) {q : ℕ}
    (hq : 0 < q) (hlarge : x ^ (1/3 : ℝ) ≤ (q : ℝ)) :
    x / q + 1 + 2*x / Real.sqrt q ≤ 4 * x ^ (5/6 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : 0 < x ^ (1/6 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsix : x ^ (1/6 : ℝ) ≤ x ^ (1/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsqrt : x ^ (1/6 : ℝ) ≤ Real.sqrt q := by
    calc
      _ = Real.sqrt (x ^ (1/3 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        norm_num
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hlarge
  have hdiv : x / x ^ (1/6 : ℝ) = x ^ (5/6 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) / x ^ (1/6 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) - 1/6) := (Real.rpow_sub hx0 _ _).symm
      _ = _ := by norm_num
  have hqbound : x / q ≤ x ^ (5/6 : ℝ) := by
    rw [← hdiv]
    exact div_le_div_of_nonneg_left hx0.le hpow (hsix.trans hlarge)
  have hsbound : 2 * x / Real.sqrt q ≤ 2 * x ^ (5/6 : ℝ) := by
    calc
      _ ≤ 2 * x / x ^ (1/6 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hpow hsqrt
      _ = _ := by rw [mul_div_assoc, hdiv]
  have hone : 1 ≤ x ^ (5/6 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith
theorem log_rpow_le_rpow_eventually (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) δ), one_mul] using hb
end TwinH2.PrimeConditions
end
/- TwinH2PrimeConditions -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
private noncomputable def classDefect (q r p : ℕ) : ℝ :=
  (if p % q = r % q then 1 else 0) -
    (if p.Coprime q then 1 else 0) / (q.totient : ℝ)
theorem abs_classDefect_le_one {q : ℕ} (hq : 0 < q) (r p : ℕ) :
    |classDefect q r p| ≤ 1 := by
  have hnat : 1 ≤ q.totient := Nat.totient_pos.mpr hq
  have hφ : (1:ℝ) ≤ (q.totient:ℝ) := by exact_mod_cast hnat
  have hpos : (0:ℝ) < (q.totient:ℝ) := by linarith
  have hlo : 0 ≤ (1:ℝ) / (q.totient:ℝ) := by positivity
  have hhi : (1:ℝ) / (q.totient:ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  unfold classDefect
  split_ifs <;> rw [abs_le] <;> constructor <;> (try simp only [zero_div]) <;> linarith
theorem prime_deletion_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {d : ℕ}
    (hd : d ≠ 0) (f : ℕ → ℝ) (hf : ∀ p ∈ s, |f p| ≤ 1) :
    |(∑ p ∈ s.filter (fun p => p.Coprime d), f p) - ∑ p ∈ s, f p| ≤
      (d.primeFactors.card : ℝ) := by
  classical
  let bad := s.filter (fun p => ¬p.Coprime d)
  have hsub : bad ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hps, hnc⟩ := Finset.mem_filter.mp hp
    have hpprime := hs p hps
    have hdvd : p ∣ d := by
      by_contra hn
      exact hnc (hpprime.coprime_iff_not_dvd.mpr hn)
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hdvd, hd⟩
  have hpart := Finset.sum_filter_add_sum_filter_not s (fun p => p.Coprime d) f
  have he : (∑ p ∈ s.filter (fun p => p.Coprime d), f p) - ∑ p ∈ s, f p =
      -(∑ p ∈ bad, f p) := by
    rw [← hpart]
    dsimp only [bad]
    abel
  rw [he, abs_neg]
  calc
    _ ≤ ∑ p ∈ bad, |f p| := by simpa only [Real.norm_eq_abs] using (norm_sum_le bad f)
    _ ≤ ∑ _ ∈ bad, (1:ℝ) := Finset.sum_le_sum (fun p hp => hf p (Finset.mem_filter.mp hp).1)
    _ = (bad.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (Finset.card_le_card hsub)
theorem siegelWalfisz_auxiliary (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {q d : ℕ} (hq : 0 < q) (hd : d ≠ 0) (r : ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p| ≤
      |∑ p ∈ s, classDefect q r p| + (d.primeFactors.card:ℝ) := by
  have h := prime_deletion_bound s hs hd (classDefect q r)
    (fun p _ => abs_classDefect_le_one hq r p)
  let u := ∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p
  let v := ∑ p ∈ s, classDefect q r p
  change |u - v| ≤ _ at h
  change |u| ≤ |v| + _
  calc
    |u| = |(u-v) + v| := by rw [sub_add_cancel]
    _ ≤ |u-v| + |v| := abs_add_le _ _
    _ ≤ _ := by linarith
end TwinH2.PrimeConditions
end
/- TwinH2PrimeCentering -/
section
open Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
private noncomputable def ordinaryDefect (s : Finset ℕ) (q r : ℕ) : ℝ :=
  ((s.filter (fun p => p % q = r % q)).card : ℝ) - (s.card : ℝ) / q.totient
theorem short_prime_two_corrections (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {q d : ℕ}
    (hq : 0 < q) (hd : d ≠ 0) (r : ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p| ≤ |ordinaryDefect s q r| +
      (q.primeFactors.card : ℝ) / q.totient + (d.primeFactors.card : ℝ) := by
  classical
  let G : ℝ := ((s.filter (fun p => p.Coprime q)).card : ℝ)
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcount : |G - (s.card : ℝ)| ≤ (q.primeFactors.card : ℝ) := by
    simpa [G] using prime_deletion_bound s hs hq.ne' (fun _ => (1:ℝ)) (by simp)
  have hsum : (∑ p ∈ s, classDefect q r p) =
      ordinaryDefect s q r - (G - s.card) / q.totient := by
    simp only [classDefect, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_boole,
      ordinaryDefect, G]
    ring
  have hsieve := siegelWalfisz_auxiliary s hs hq hd r
  rw [hsum] at hsieve
  refine hsieve.trans (add_le_add ?_ le_rfl)
  apply (abs_sub _ _).trans
  rw [abs_div, abs_of_pos hφ]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hcount hφ.le)
end TwinH2.PrimeConditions
end
/- H2PFinite -/
section
open Filter Finset
open scoped BigOperators
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
private noncomputable def endpointPrimes (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime
private noncomputable def shortPrimeInterval (u v : ℝ) : Finset ℕ :=
  endpointPrimes v \ endpointPrimes u
private noncomputable def centeredPrimeEndpoint (x : ℝ) (q r : ℕ) : ℝ :=
  ∑ p ∈ endpointPrimes x, classDefect q r p
theorem endpointPrimes_prime {x : ℝ} {p : ℕ} (hp : p ∈ endpointPrimes x) : p.Prime :=
  (mem_filter.mp hp).2
theorem endpointPrimes_mono {u v : ℝ} (huv : u ≤ v) :
    endpointPrimes u ⊆ endpointPrimes v := by
  apply filter_subset_filter
  exact Icc_subset_Icc_right (Nat.floor_mono huv)
theorem mem_endpointPrimes {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ endpointPrimes x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  constructor
  · intro hp
    obtain ⟨hI, hP⟩ := mem_filter.mp hp
    exact ⟨hP, (Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le hx)⟩
  · rintro ⟨hP, hpx⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.one_le, Nat.le_floor hpx⟩, hP⟩
theorem mem_shortPrimeInterval {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (p : ℕ) :
    p ∈ shortPrimeInterval u v ↔ p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  constructor
  · intro hp
    obtain ⟨hpv, hpu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hP, hv⟩ := (mem_endpointPrimes (hu.trans huv) p).mp hpv
    refine ⟨hP, ?_, hv⟩
    exact lt_of_not_ge (fun h => hpu ((mem_endpointPrimes hu p).mpr ⟨hP, h⟩))
  · rintro ⟨hP, hpu, hpv⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_endpointPrimes (hu.trans huv) p).mpr ⟨hP, hpv⟩, ?_⟩
    intro h
    exact (not_le_of_gt hpu) ((mem_endpointPrimes hu p).mp h).2
theorem endpointPrimes_card (x : ℝ) :
    ((endpointPrimes x).card : ℝ) = BombieriVinogradov.primeCounting x := by
  change (primeGlobalNat ⌊x⌋₊ : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ)
  rw [primeGlobalNat_eq_primeCounting]
theorem endpointPrimes_residue_card {x : ℝ} (hx : 0 ≤ x) (q r : ℕ) :
    ((endpointPrimes x).filter (fun p => p % q = r % q)).card =
      countPrimeResidue x q (r : ZMod q) := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  unfold endpointPrimes primeProgressionNat
  rw [filter_filter]
  congr 1
  ext p
  simp only [mem_filter, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
theorem ordinaryDefect_endpoint {x : ℝ} (hx : 0 ≤ x) {q r : ℕ} (hr : r.Coprime q) :
    |ordinaryDefect (endpointPrimes x) q r| =
      BombieriVinogradov.primeDiscrepancy x q (ZMod.unitOfCoprime r hr) := by
  unfold ordinaryDefect BombieriVinogradov.primeDiscrepancy
  rw [endpointPrimes_residue_card hx, endpointPrimes_card, ZMod.coe_unitOfCoprime]
theorem primeFactors_card_le (q : ℕ) : q.primeFactors.card ≤ q := by
  have hsub : q.primeFactors ⊆ Icc 1 q := by
    intro p hp
    obtain ⟨hpP, hpq, hq⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hpP.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq⟩
  calc
    _ ≤ (Icc 1 q).card := card_le_card hsub
    _ = q := by simp
theorem centeredPrimeEndpoint_le_ordinary {x : ℝ} {q r : ℕ} (hq : 0 < q) :
    |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| + q := by
  have h := short_prime_two_corrections (endpointPrimes x)
    (fun p hp => endpointPrimes_prime hp) hq (by decide : (1 : ℕ) ≠ 0) r
  have h' : |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| +
      (q.primeFactors.card : ℝ) / q.totient := by
    simpa [centeredPrimeEndpoint] using h
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcorrection : (q.primeFactors.card : ℝ) / q.totient ≤ q := by
    calc
      _ ≤ (q.primeFactors.card : ℝ) := div_le_self (Nat.cast_nonneg _) hφ
      _ ≤ (q : ℝ) := by exact_mod_cast primeFactors_card_le q
  exact h'.trans (add_le_add le_rfl hcorrection)
theorem centeredPrimeEndpoint_trivial {x : ℝ} (hx : 0 ≤ x) {q r : ℕ}
    (hq : 0 < q) :
    |centeredPrimeEndpoint x q r| ≤ x / q + 1 + 2*x / Real.sqrt q := by
  classical
  let s := endpointPrimes x
  have hAP : (((s.filter (fun p => p % q = r % q)).card : ℕ) : ℝ) ≤ x / q + 1 := by
    dsimp only [s]
    rw [endpointPrimes_residue_card hx]
    exact primeCountingZMod_le hx hq _
  have htotal : ((s.filter (fun p => p.Coprime q)).card : ℝ) ≤ x := by
    calc
      _ ≤ (s.card : ℝ) := by exact_mod_cast card_filter_le s (fun p : ℕ => p.Coprime q)
      _ = BombieriVinogradov.primeCounting x := endpointPrimes_card x
      _ ≤ x := primeCounting_le hx
  have hsum : centeredPrimeEndpoint x q r =
      ((s.filter (fun p => p % q = r % q)).card : ℝ) -
        ((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient := by
    simp only [centeredPrimeEndpoint, classDefect, s, sum_sub_distrib,
      ← sum_div, sum_boole]
  rw [hsum]
  calc
    _ ≤ |((s.filter (fun p => p % q = r % q)).card : ℝ)| +
      |((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient| := abs_sub _ _
    _ = ((s.filter (fun p => p % q = r % q)).card : ℝ) +
      ((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (x / q + 1) + x / (q.totient : ℝ) :=
      add_le_add hAP (div_le_div_of_nonneg_right htotal (Nat.cast_nonneg _))
    _ ≤ (x / q + 1) + 2*x / Real.sqrt q := by
      apply add_le_add le_rfl
      have hφ := mul_le_mul_of_nonneg_left (reciprocal_totient_le_two_div_sqrt hq) hx
      convert hφ using 1 <;> ring
theorem centeredPrimeInterval_eq_sub {u v : ℝ} (huv : u ≤ v) (q r : ℕ) :
    (∑ p ∈ shortPrimeInterval u v, classDefect q r p) =
      centeredPrimeEndpoint v q r - centeredPrimeEndpoint u q r := by
  exact sum_sdiff_eq_sub (endpointPrimes_mono huv)
theorem primeFactors_card_le_divisors_card {d : ℕ} (hd : d ≠ 0) :
    d.primeFactors.card ≤ d.divisors.card := by
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hd⟩
theorem divisors_card_pos {d : ℕ} (hd : d ≠ 0) : 0 < d.divisors.card := by
  apply card_pos.mpr
  exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hd⟩⟩
end TwinH2.PrimeConditions
end
/- BombieriVinogradov.Definitions.WeightedDiscrepancy -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
private noncomputable def maximalWeightedDiscrepancy (X : Real) (q : Nat) : Real :=
  iSup (fun a : Units (ZMod q) => iSup (fun y : Fin (Nat.floor X + 1) =>
    abs (psiProgression y.val q (a : ZMod q) - psiGlobal y.val / (q.totient : Real))))
private noncomputable def averageWeightedDiscrepancy (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.FiniteAbelSum -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Ioc_mul_eq_abel (F g : Nat -> Real) {R Q : Nat} (hRQ : R <= Q) :
    Finset.sum (Finset.Ioc R Q) (fun n => F n * g n) =
      Finset.sum (Finset.Icc 1 Q) F * g Q -
        Finset.sum (Finset.Icc 1 R) F * g R +
          Finset.sum (Finset.Ico R Q)
            (fun k => Finset.sum (Finset.Icc 1 k) F * (g k - g (k + 1))) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.LogReciprocalAbel -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Icc_div_log_eq_abel (F : Nat -> Real) {N : Nat}
    (hN : 2 <= N) (hOne : F 1 = 0) :
    Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real)) =
      Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
  have hAbel := sum_Ioc_mul_eq_abel F (fun n => 1 / Real.log (n : Real)) hN
  have hInitial : Finset.sum (Finset.Icc 1 2) F = F 2 := by
    norm_num [Finset.sum_Icc_succ_top, hOne]
  have hIntervals : Finset.Icc 2 N = insert 2 (Finset.Ioc 2 N) :=
    (Finset.Ioc_insert_left hN).symm
  calc
    Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real)) =
        F 2 / Real.log ((2 : Nat) : Real) +
          Finset.sum (Finset.Ioc 2 N) (fun n => F n / Real.log (n : Real)) := by
      rw [hIntervals, Finset.sum_insert]
      simp
    _ = F 2 / Real.log ((2 : Nat) : Real) +
        Finset.sum (Finset.Ioc 2 N) (fun n => F n * (1 / Real.log (n : Real))) := by
      apply congrArg (fun z : Real => F 2 / Real.log ((2 : Nat) : Real) + z)
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = F 2 / Real.log ((2 : Nat) : Real) +
        (Finset.sum (Finset.Icc 1 N) F * (1 / Real.log (N : Real)) -
          Finset.sum (Finset.Icc 1 2) F * (1 / Real.log ((2 : Nat) : Real)) +
            Finset.sum (Finset.Ico 2 N) (fun k =>
              Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) := by
      congr 1
      simpa only [Nat.cast_add, Nat.cast_one] using hAbel
    _ = Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
      rw [hInitial]
      ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.LogReciprocalAbelBound -/
section
namespace BombieriVinogradov.RealAnalysis
theorem log_reciprocal_difference_nonneg {k : Nat} (hk : 2 <= k) :
    0 <= 1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1) := by
  have hkPos : (0 : Real) < (k : Real) := by positivity
  have hLogPos : 0 < Real.log (k : Real) := Real.log_pos (by
    have hkCast : (2 : Real) <= (k : Real) := Nat.cast_le.mpr hk
    linarith)
  have hLogLe : Real.log (k : Real) <= Real.log ((k : Real) + 1) :=
    Real.log_le_log hkPos (by linarith)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hLogPos hLogLe)
theorem sum_log_reciprocal_differences {N : Nat} (hN : 2 <= N) :
    Finset.sum (Finset.Ico 2 N) (fun k =>
      1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)) =
        1 / Real.log (2 : Real) - 1 / Real.log (N : Real) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
theorem abs_sum_Icc_div_log_le (F : Nat -> Real) {N : Nat} {D : Real}
    (hN : 2 <= N) (hOne : F 1 = 0)
    (hBound : forall k : Nat, 1 <= k -> k <= N ->
      abs (Finset.sum (Finset.Icc 1 k) F) <= D) :
    abs (Finset.sum (Finset.Icc 2 N) (fun n => F n / Real.log (n : Real))) <=
      D / Real.log (2 : Real) := by
  have hLogN : 0 < Real.log (N : Real) := Real.log_pos (by
    have hNCast : (2 : Real) <= (N : Real) := Nat.cast_le.mpr hN
    linarith)
  rw [sum_Icc_div_log_eq_abel F hN hOne]
  calc
    abs (Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) <=
      abs (Finset.sum (Finset.Icc 1 N) F / Real.log (N : Real)) +
        abs (Finset.sum (Finset.Ico 2 N) (fun k =>
          Finset.sum (Finset.Icc 1 k) F *
            (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) :=
      abs_add_le _ _
    _ <= D / Real.log (N : Real) +
        Finset.sum (Finset.Ico 2 N) (fun k =>
          D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
      exact add_le_add (by
        rw [abs_div, abs_of_pos hLogN]
        exact div_le_div_of_nonneg_right
          (hBound N (by linarith) (le_refl N)) hLogN.le) (by
        calc
          abs (Finset.sum (Finset.Ico 2 N) (fun k =>
              Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) <=
            Finset.sum (Finset.Ico 2 N) (fun k =>
              abs (Finset.sum (Finset.Icc 1 k) F *
                (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)))) :=
              Finset.abs_sum_le_sum_abs _ _
          _ <= Finset.sum (Finset.Ico 2 N) (fun k =>
              D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkData := Finset.mem_Ico.mp hk
            have hDiff := log_reciprocal_difference_nonneg hkData.1
            rw [abs_mul, abs_of_nonneg hDiff]
            exact mul_le_mul_of_nonneg_right
              (hBound k (by linarith) hkData.2.le) hDiff)
    _ = D / Real.log (2 : Real) := by
      rw [show Finset.sum (Finset.Ico 2 N) (fun k =>
        D * (1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1))) =
          D * Finset.sum (Finset.Ico 2 N) (fun k =>
            1 / Real.log (k : Real) - 1 / Real.log ((k : Real) + 1)) by
              exact (Finset.mul_sum _ _ _).symm,
        sum_log_reciprocal_differences hN]
      ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.CenteredCoefficientSums -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_centeredPsiCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredPsiCoefficient n q a) =
      WeightedBombieriVinogradov.psiProgression N q a -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real) := by
  unfold centeredPsiCoefficient WeightedBombieriVinogradov.psiProgression
    WeightedBombieriVinogradov.psiGlobal
  rw [Finset.sum_sub_distrib, Finset.sum_div]
theorem sum_centeredThetaCoefficient (N q : Nat) (a : ZMod q) :
    Finset.sum (Finset.Icc 1 N) (fun n => centeredThetaCoefficient n q a) =
      thetaProgressionNat N q a - thetaGlobalNat N / (q.totient : Real) := by
  unfold centeredThetaCoefficient thetaProgressionNat thetaGlobalNat
  rw [Finset.sum_sub_distrib, Finset.sum_div]
theorem centeredThetaCoefficient_one (q : Nat) (a : ZMod q) :
    centeredThetaCoefficient 1 q a = 0 := by
  simp [centeredThetaCoefficient]
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimeLogGlobal -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_globalPrimeLog_div_log (N : Nat) :
    Finset.sum (Finset.Icc 2 N) (fun n =>
      (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      (primeGlobalNat N : Real) := by
  have hSets : (Finset.Icc 2 N).filter Nat.Prime =
      (Finset.Icc 1 N).filter Nat.Prime := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    apply Iff.intro
    case mp =>
      intro h
      exact And.intro (And.intro (by linarith) h.1.2) h.2
    case mpr =>
      intro h
      exact And.intro (And.intro h.2.two_le h.1.2) h.2
  have hRewrite : Finset.sum (Finset.Icc 2 N) (fun n =>
      (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      Finset.sum (Finset.Icc 2 N) (fun n =>
        if n.Prime then Real.log (n : Real) / Real.log (n : Real) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n.Prime
    case pos => simp [h]
    case neg => simp [h]
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) =
      Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
        (fun n => Real.log (n : Real) / Real.log (n : Real)) := by
          rw [hRewrite, Finset.sum_filter]
    _ = Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun n => (1 : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnPrime := (Finset.mem_filter.mp hn).2
      have hLogPos : 0 < Real.log (n : Real) := by
        apply Real.log_pos
        have hnRaw : (((2 : Nat) : Real) <= (n : Real)) := Nat.cast_le.mpr hnPrime.two_le
        have hnTwo : (2 : Real) <= (n : Real) := by
          simpa only [Nat.cast_ofNat] using hnRaw
        linarith
      exact div_self (ne_of_gt hLogPos)
    _ = (((Finset.Icc 2 N).filter Nat.Prime).card : Real) := by simp
    _ = (((Finset.Icc 1 N).filter Nat.Prime).card : Real) := by rw [hSets]
    _ = (primeGlobalNat N : Real) := by rfl
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimeLogProgression -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_progressionPrimeLog_div_log {N q : Nat} (a : ZMod q) :
    Finset.sum (Finset.Icc 2 N) (fun n =>
      (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
        Real.log (n : Real)) = (primeProgressionNat N q a : Real) := by
  let P : Nat -> Prop := fun n => And n.Prime ((n : ZMod q) = a)
  have hSets : (Finset.Icc 2 N).filter P = (Finset.Icc 1 N).filter P := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    apply Iff.intro
    case mp =>
      intro h
      exact And.intro (And.intro (by linarith) h.1.2) h.2
    case mpr =>
      intro h
      exact And.intro (And.intro h.2.1.two_le h.1.2) h.2
  have hRewrite : Finset.sum (Finset.Icc 2 N) (fun n =>
      (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
        Real.log (n : Real)) = Finset.sum (Finset.Icc 2 N) (fun n =>
      if P n then Real.log (n : Real) / Real.log (n : Real) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : P n
    case pos => simp [P, h]
    case neg => simp [P, h]
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real)) =
      Finset.sum ((Finset.Icc 2 N).filter P)
        (fun n => Real.log (n : Real) / Real.log (n : Real)) := by
          rw [hRewrite, Finset.sum_filter]
    _ = Finset.sum ((Finset.Icc 2 N).filter P) (fun n => (1 : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnPrime := (Finset.mem_filter.mp hn).2.1
      have hLogPos : 0 < Real.log (n : Real) := by
        apply Real.log_pos
        have hnRaw : (((2 : Nat) : Real) <= (n : Real)) := Nat.cast_le.mpr hnPrime.two_le
        have hnTwo : (2 : Real) <= (n : Real) := by
          simpa only [Nat.cast_ofNat] using hnRaw
        linarith
      exact div_self (ne_of_gt hLogPos)
    _ = (((Finset.Icc 2 N).filter P).card : Real) := by simp
    _ = (((Finset.Icc 1 N).filter P).card : Real) := by rw [hSets]
    _ = (primeProgressionNat N q a : Real) := by rfl
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.CenteredPrimeLog -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_centeredTheta_div_log {N q : Nat} (a : ZMod q) :
    Finset.sum (Finset.Icc 2 N)
      (fun n => centeredThetaCoefficient n q a / Real.log (n : Real)) =
      (primeProgressionNat N q a : Real) -
        (primeGlobalNat N : Real) / (q.totient : Real) := by
  unfold centeredThetaCoefficient
  calc
    Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) -
          (if n.Prime then Real.log (n : Real) else 0) / (q.totient : Real)) /
            Real.log (n : Real)) =
      Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real) -
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) := by
      apply Finset.sum_congr rfl
      intro n hn
      ring
    _ = Finset.sum (Finset.Icc 2 N) (fun n =>
        (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) /
          Real.log (n : Real)) -
      Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) := by rw [Finset.sum_sub_distrib]
    _ = (primeProgressionNat N q a : Real) -
        (primeGlobalNat N : Real) / (q.totient : Real) := by
      rw [show Finset.sum (Finset.Icc 2 N) (fun n =>
        ((if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
          (q.totient : Real)) =
        Finset.sum (Finset.Icc 2 N) (fun n =>
          (if n.Prime then Real.log (n : Real) else 0) / Real.log (n : Real)) /
            (q.totient : Real) from by rw [Finset.sum_div],
        sum_progressionPrimeLog_div_log a, sum_globalPrimeLog_div_log N]
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.CenteredPsiMax -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem abs_sum_centeredPsiCoefficient_le_maximal {X : Real} {q k : Nat}
    (a : Units (ZMod q)) (hk : k <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q := by
  let F : Units (ZMod q) -> Real := fun u =>
    iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (WeightedBombieriVinogradov.psiProgression y.val q (u : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real)))
  let H : Fin (Nat.floor X + 1) -> Real := fun y =>
    abs (WeightedBombieriVinogradov.psiProgression y.val q (a : ZMod q) -
      WeightedBombieriVinogradov.psiGlobal y.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) :=
    { val := k, isLt := Nat.lt_succ_of_le hk }
  unfold WeightedBombieriVinogradov.maximalWeightedDiscrepancy
  change abs (Finset.sum (Finset.Icc 1 k)
    (fun n => centeredPsiCoefficient n q (a : ZMod q))) <= iSup F
  calc
    abs (Finset.sum (Finset.Icc 1 k)
      (fun n => centeredPsiCoefficient n q (a : ZMod q))) = H y := by
        dsimp [H, y]
        rw [sum_centeredPsiCoefficient]
    _ <= iSup H := le_ciSup (Set.finite_range H).bddAbove y
    _ = F a := by rfl
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove a
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerError -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem psiGlobal_eq_chebyshevPsi (N : Nat) :
    WeightedBombieriVinogradov.psiGlobal N = Chebyshev.psi (N : Real) := by
  unfold WeightedBombieriVinogradov.psiGlobal Chebyshev.psi
  simp only [Nat.floor_natCast]
  apply Finset.sum_congr
  exact Finset.Icc_succ_left_eq_Ioc 0 N
  intro n hn
  rfl
theorem thetaGlobalNat_eq_chebyshevTheta (N : Nat) :
    thetaGlobalNat N = Chebyshev.theta (N : Real) := by
  unfold thetaGlobalNat Chebyshev.theta
  simp only [Nat.floor_natCast, Finset.sum_filter]
  apply Finset.sum_congr
  exact Finset.Icc_succ_left_eq_Ioc 0 N
  intro n hn
  rfl
theorem progression_primePower_error_bounds (N q : Nat) (a : ZMod q) :
    And (0 <= WeightedBombieriVinogradov.psiProgression N q a -
      thetaProgressionNat N q a)
      (WeightedBombieriVinogradov.psiProgression N q a - thetaProgressionNat N q a <=
        WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) := by
  have hProgression : WeightedBombieriVinogradov.psiProgression N q a -
      thetaProgressionNat N q a =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          if And (Not n.Prime) (a = (n : ZMod q))
          then ArithmeticFunction.vonMangoldt n else 0) := by
    unfold WeightedBombieriVinogradov.psiProgression thetaProgressionNat
    calc
      Finset.sum (Finset.Icc 1 N)
          (fun n => if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
          Finset.sum (Finset.Icc 1 N) (fun n =>
            if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0) =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          (if a = (n : ZMod q) then ArithmeticFunction.vonMangoldt n else 0) -
            (if And n.Prime ((n : ZMod q) = a) then Real.log (n : Real) else 0)) := by
          rw [Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.Icc 1 N) (fun n =>
          if And (Not n.Prime) (a = (n : ZMod q))
          then ArithmeticFunction.vonMangoldt n else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp : n.Prime
        case pos => simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp, eq_comm]
        case neg => simp [hp, eq_comm]
  have hGlobal : WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N =
      Finset.sum (Finset.Icc 1 N) (fun n =>
        if Not n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
    unfold WeightedBombieriVinogradov.psiGlobal thetaGlobalNat
    calc
      Finset.sum (Finset.Icc 1 N) ArithmeticFunction.vonMangoldt -
          Finset.sum (Finset.Icc 1 N)
            (fun n => if n.Prime then Real.log (n : Real) else 0) =
        Finset.sum (Finset.Icc 1 N) (fun n =>
          ArithmeticFunction.vonMangoldt n -
            (if n.Prime then Real.log (n : Real) else 0)) := by
          rw [Finset.sum_sub_distrib]
      _ = Finset.sum (Finset.Icc 1 N) (fun n =>
          if Not n.Prime then ArithmeticFunction.vonMangoldt n else 0) := by
        apply Finset.sum_congr rfl
        intro n hn
        by_cases hp : n.Prime
        case pos => simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
        case neg => simp [hp]
  rw [hProgression, hGlobal]
  refine And.intro (Finset.sum_nonneg (fun n hn => by
    split <;> positivity)) ?_
  apply Finset.sum_le_sum
  intro n hn
  by_cases hp : n.Prime
  case pos => simp [hp]
  case neg =>
    by_cases ha : a = (n : ZMod q)
    case pos => simp [hp, ha]
    case neg => simp [hp, ha, ArithmeticFunction.vonMangoldt_nonneg]
theorem progression_primePower_error_le {N q : Nat} (a : ZMod q) (hN : 1 <= N) :
    WeightedBombieriVinogradov.psiProgression N q a - thetaProgressionNat N q a <=
      2 * Real.sqrt (N : Real) * Real.log (N : Real) := by
  have hGlobal := (progression_primePower_error_bounds N q a).2
  rw [psiGlobal_eq_chebyshevPsi, thetaGlobalNat_eq_chebyshevTheta] at hGlobal
  have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
  have hNReal : (1 : Real) <= (N : Real) := by simpa only [Nat.cast_one] using hNRaw
  exact hGlobal.trans (Chebyshev.psi_sub_theta_le hNReal)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.GlobalPrimePowerError -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem global_primePower_error_bounds {N : Nat} (hN : 1 <= N) :
    And (0 <= WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N)
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N <=
        2 * Real.sqrt (N : Real) * Real.log (N : Real)) := by
  rw [psiGlobal_eq_chebyshevPsi, thetaGlobalNat_eq_chebyshevTheta]
  have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
  have hNReal : (1 : Real) <= (N : Real) := by simpa only [Nat.cast_one] using hNRaw
  exact And.intro (sub_nonneg.mpr (Chebyshev.theta_le_psi (N : Real)))
    (Chebyshev.psi_sub_theta_le hNReal)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.ThetaPrefixBound -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem abs_sum_centeredThetaCoefficient_le {X : Real} {q N : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q)
    (hN : 1 <= N) (hNX : N <= Nat.floor X) :
    abs (Finset.sum (Finset.Icc 1 N)
      (fun n => centeredThetaCoefficient n q (a : ZMod q))) <=
      WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X := by
  have hXPos : 0 < X := by linarith
  have hNPos : (0 : Real) < (N : Real) := by
    have hNRaw : (((1 : Nat) : Real) <= (N : Real)) := Nat.cast_le.mpr hN
    have hNOne : (1 : Real) <= (N : Real) := by
      simpa only [Nat.cast_one] using hNRaw
    linarith
  have hNXCast : (N : Real) <= X := by
    have hFloorCast : (N : Real) <= (Nat.floor X : Real) := Nat.cast_le.mpr hNX
    exact hFloorCast.trans (Nat.floor_le hXPos.le)
  have hErrorScale :
      2 * Real.sqrt (N : Real) * Real.log (N : Real) <=
        2 * Real.sqrt X * Real.log X := by
    gcongr
  have hProgression := progression_primePower_error_bounds N q (a : ZMod q)
  have hProgressionX := (progression_primePower_error_le (a : ZMod q) hN).trans hErrorScale
  have hGlobal := global_primePower_error_bounds hN
  have hGlobalX := hGlobal.2.trans hErrorScale
  have hPhiNat : 1 <= q.totient :=
    Nat.totient_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hPhiRaw : (((1 : Nat) : Real) <= (q.totient : Real)) := Nat.cast_le.mpr hPhiNat
  have hPhiOne : (1 : Real) <= (q.totient : Real) := by
    simpa only [Nat.cast_one] using hPhiRaw
  have hPhiPos : (0 : Real) < (q.totient : Real) := by linarith
  have hGlobalDiv :
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real) <=
        2 * Real.sqrt X * Real.log X :=
    (div_le_self hGlobal.1 hPhiOne).trans hGlobalX
  have hPsi := abs_sum_centeredPsiCoefficient_le_maximal (X := X)
    (q := q) a hNX
  rw [sum_centeredThetaCoefficient]
  rw [sum_centeredPsiCoefficient] at hPsi
  have hRelation : thetaProgressionNat N q (a : ZMod q) -
      thetaGlobalNat N / (q.totient : Real) =
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q)) +
        (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real) := by ring
  rw [hRelation]
  have hAbs : abs ((WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
      (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        thetaProgressionNat N q (a : ZMod q)) +
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
        (q.totient : Real)) <=
      abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) +
      (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
        thetaProgressionNat N q (a : ZMod q)) +
      (WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
        (q.totient : Real) := by
    calc
      _ <= abs ((WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) -
        (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q))) +
        abs ((WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real)) := abs_add_le _ _
      _ <= (abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          WeightedBombieriVinogradov.psiGlobal N / (q.totient : Real)) +
        abs (WeightedBombieriVinogradov.psiProgression N q (a : ZMod q) -
          thetaProgressionNat N q (a : ZMod q))) +
        abs ((WeightedBombieriVinogradov.psiGlobal N - thetaGlobalNat N) /
          (q.totient : Real)) := by
        exact add_le_add (abs_sub _ _) (le_refl _)
      _ = _ := by
        rw [abs_of_nonneg hProgression.1, abs_div, abs_of_nonneg hGlobal.1,
          abs_of_pos hPhiPos]
  linarith
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimeNatDiscrepancy -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeNatDiscrepancy_le {X : Real} {q : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q) :
    abs ((primeProgressionNat (Nat.floor X) q (a : ZMod q) : Real) -
      (primeGlobalNat (Nat.floor X) : Real) / (q.totient : Real)) <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  have hTwoThree : (2 : Real) <= 3 := by norm_num
  have hFloor : 2 <= Nat.floor X := Nat.le_floor (hTwoThree.trans hX)
  rw [Eq.symm (sum_centeredTheta_div_log (N := Nat.floor X)
    (q := q) (a : ZMod q))]
  exact RealAnalysis.abs_sum_Icc_div_log_le
    (fun n => centeredThetaCoefficient n q (a : ZMod q)) hFloor
    (centeredThetaCoefficient_one q (a : ZMod q)) (by
      intro k hk hkFloor
      exact abs_sum_centeredThetaCoefficient_le a hX hq hk hkFloor)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Assembly.PrimeCountingConversion.Pointwise -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primeDiscrepancy_le {X : Real} {q : Nat}
    (a : Units (ZMod q)) (hX : 3 <= X) (hq : 1 <= q) :
    primeDiscrepancy X q a <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  have hXNonneg : 0 <= X := le_trans (by norm_num) hX
  have hBound := primeNatDiscrepancy_le a hX hq
  rw [primeProgressionNat_eq_primeCountingZMod hXNonneg q (a : ZMod q),
    primeGlobalNat_eq_primeCounting] at hBound
  simpa only [primeDiscrepancy, primeCounting, TailSharedZero.pi] using hBound
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Assembly.PrimeCountingConversion.Maximal -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem maxPrimeDiscrepancy_le {X : Real} {q : Nat}
    (hX : 3 <= X) (hq : 1 <= q) :
    maxPrimeDiscrepancy X q <=
      (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
        4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
  unfold maxPrimeDiscrepancy
  apply ciSup_le
  intro a
  exact primeDiscrepancy_le a hX hq
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Assembly.PrimeCountingConversion.Average -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem sum_maxPrimeDiscrepancy_le {X : Real} (Q : Nat) (hX : 3 <= X) :
    Finset.sum (Finset.Icc 1 Q) (maxPrimeDiscrepancy X) <=
      (WeightedBombieriVinogradov.averageWeightedDiscrepancy X Q +
        (Q : Real) * (4 * Real.sqrt X * Real.log X)) / Real.log (2 : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (maxPrimeDiscrepancy X) <=
        Finset.sum (Finset.Icc 1 Q) (fun q =>
          (WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
            4 * Real.sqrt X * Real.log X) / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact maxPrimeDiscrepancy_le hX (Finset.mem_Icc.mp hq).1
    _ = Finset.sum (Finset.Icc 1 Q) (fun q =>
        WeightedBombieriVinogradov.maximalWeightedDiscrepancy X q +
          4 * Real.sqrt X * Real.log X) / Real.log (2 : Real) := by
      rw [Finset.sum_div]
    _ = (WeightedBombieriVinogradov.averageWeightedDiscrepancy X Q +
        (Q : Real) * (4 * Real.sqrt X * Real.log X)) /
          Real.log (2 : Real) := by
      unfold WeightedBombieriVinogradov.averageWeightedDiscrepancy
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
theorem averagePrimeDiscrepancy_le {X theta : Real} (hX : 3 <= X) :
    averagePrimeDiscrepancy X theta <=
      (WeightedBombieriVinogradov.averageWeightedDiscrepancy X
          (Nat.floor (X ^ theta)) +
        (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X)) / Real.log (2 : Real) := by
  unfold averagePrimeDiscrepancy
  exact sum_maxPrimeDiscrepancy_le (Nat.floor (X ^ theta)) hX
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Definitions.CharacterSums -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
private def primitiveCharacters (q : Nat) : Finset (DirichletCharacter Complex q) := by
  classical
  exact Finset.univ.filter DirichletCharacter.IsPrimitive
private def intervalCharacterSum (a : Int -> Complex) (M : Int) (N q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)), a n * chi (n : ZMod q)
private def unitCharacterSum {q : Nat} (a : (ZMod q)ˣ -> Complex)
    (chi : DirichletCharacter Complex q) : Complex := by
  letI : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * chi (x : ZMod q)
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Definitions.VaughanMeanValue -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanMeanValue
open BombieriVinogradov.LargeSieve
private def psiCharacterSum (y q : Nat) (chi : DirichletCharacter Complex q) : Complex :=
  ∑ n ∈ Icc 1 y,
    (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)
private def maximalPsiNorm (x : Real) {q : Nat}
    (chi : DirichletCharacter Complex q) : Real :=
  (range (⌊x⌋₊ + 1)).sup' (by simp) fun y => ‖psiCharacterSum y q chi‖
private def positiveIntervalCoefficients (a : Nat -> Complex) (n : Int) : Complex :=
  a n.toNat
private def positiveCharacterSum (a : Nat -> Complex) (M q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  intervalCharacterSum (positiveIntervalCoefficients a) 0 M q chi
private def bilinearCharacterProduct (a b : Nat -> Complex) (M N q : Nat)
    (chi : DirichletCharacter Complex q) : Complex :=
  positiveCharacterSum a M q chi * positiveCharacterSum b N q chi
end BombieriVinogradov.VaughanMeanValue
end
end
/- BombieriVinogradov.Proof.LargeSieve.CharacterOrthogonality -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
noncomputable local instance unitFintype (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem star_character_apply_unit {q : Nat} (chi : DirichletCharacter Complex q)
    (x : (ZMod q)ˣ) :
    star (chi (x : ZMod q)) = chi ((x : ZMod q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
theorem characterOrthogonalityOnUnits {q : Nat} [NeZero q]
    (x y : (ZMod q)ˣ) :
    (∑ chi : DirichletCharacter Complex q,
        star (chi (x : ZMod q)) * chi (y : ZMod q)) =
      if x = y then (q.totient : Complex) else 0 := by
  simp_rw [star_character_apply_unit]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex)
      x.isUnit (y : ZMod q))
theorem characterParseval {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q,
        star (unitCharacterSum a chi) * unitCharacterSum a chi) =
      (q.totient : Complex) * ∑ x, star (a x) * a x := by
  classical
  unfold unitCharacterSum
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  have rearrange (chi : DirichletCharacter Complex q) (x y : (ZMod q)ˣ) :
      star (chi (x : ZMod q)) * star (a x) *
          (a y * chi (y : ZMod q)) =
        (star (a x) * a y) *
          (star (chi (x : ZMod q)) * chi (y : ZMod q)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [characterOrthogonalityOnUnits]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring
theorem characterParseval_normSq {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    (∑ chi : DirichletCharacter Complex q, ‖unitCharacterSum a chi‖ ^ 2) =
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using
    (characterParseval a)
theorem primitiveSum_le_all (q : Nat) (f : DirichletCharacter Complex q -> Real)
    (hf : ∀ chi, 0 <= f chi) :
    ∑ chi ∈ primitiveCharacters q, f chi <= ∑ chi, f chi := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := primitiveCharacters q) hf

theorem primitiveCharacterParseval_le {q : Nat} [NeZero q]
    (a : (ZMod q)ˣ -> Complex) :
    ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum a chi‖ ^ 2 <=
      (q.totient : Real) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ <= ∑ chi : DirichletCharacter Complex q,
        ‖unitCharacterSum a chi‖ ^ 2 :=
      primitiveSum_le_all q _ (fun chi => sq_nonneg ‖unitCharacterSum a chi‖)
    _ = _ := characterParseval_normSq a
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.GaussSum -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem dirichletCharacterEnergy {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ x : ZMod q, star (chi x) * chi x) = (q.totient : Complex) := by
  calc
    _ = ∑ x : ZMod q, (star chi * chi) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : ZMod q, (1 : DirichletCharacter Complex q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      exact ZMod.card_units_eq_totient q
theorem gaussSumShiftParseval {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q : Complex) * (q.totient : Complex) := by
  calc
    _ = ∑ a : ZMod q,
        star (additiveTransform (fun x => chi x) a) *
          additiveTransform (fun x => chi x) a := by
      simp only [additiveTransform, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : Complex) * ∑ x : ZMod q, star (chi x) * chi x :=
      additiveParseval (fun x => chi x)
    _ = _ := by rw [dirichletCharacterEnergy]
theorem gaussSumShiftEnergy_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    (∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a)) =
      (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchi]
  simp_rw [star_mul]
  have rearrange (a : ZMod q) :
      star (gaussSum chi ZMod.stdAddChar) * star (chi⁻¹ a) *
          (chi⁻¹ a * gaussSum chi ZMod.stdAddChar) =
        (star (chi⁻¹ a) * chi⁻¹ a) *
          (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) := by
    ring
  simp_rw [rearrange]
  rw [← Finset.sum_mul]
  rw [dirichletCharacterEnergy (chi := chi⁻¹)]
theorem gaussSum_star_mul_self_of_isPrimitive {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar =
      (q : Complex) := by
  have htotient : (q.totient : Complex) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ htotient
  calc
    (q.totient : Complex) *
        (star (gaussSum chi ZMod.stdAddChar) * gaussSum chi ZMod.stdAddChar) =
      ∑ a : ZMod q,
        star (gaussSum chi ((ZMod.stdAddChar).mulShift a)) *
          gaussSum chi ((ZMod.stdAddChar).mulShift a) :=
      (gaussSumShiftEnergy_of_isPrimitive hchi).symm
    _ = (q : Complex) * (q.totient : Complex) := gaussSumShiftParseval chi
    _ = (q.totient : Complex) * (q : Complex) := by ring
theorem normSq_gaussSum_stdAddChar {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    Complex.normSq (gaussSum chi ZMod.stdAddChar) = (q : Real) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simpa only [RCLike.star_def] using gaussSum_star_mul_self_of_isPrimitive hchi
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.Farey -/
section
namespace BombieriVinogradov.LargeSieve
private def unitFraction {q : Nat} (a : (ZMod q)ˣ) : Rat :=
  (a.val.val : Rat) / (q : Rat)
theorem unitFraction_coprime {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    Nat.Coprime a.val.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit

theorem unitFraction_den {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).den = q := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  have hden : ((unitFraction a).den : Int) = (q : Int) := by
    simpa [unitFraction] using Rat.den_div_eq_of_coprime hqInt hcInt
  exact Int.ofNat_inj.mp hden
theorem unitFraction_num {q : Nat} [NeZero q] (a : (ZMod q)ˣ) :
    (unitFraction a).num = (a.val.val : Int) := by
  have hqInt : (0 : Int) < q := by exact_mod_cast NeZero.pos q
  have hcInt : Nat.Coprime (a.val.val : Int).natAbs (q : Int).natAbs := by
    change Nat.Coprime a.val.val q
    exact unitFraction_coprime a
  simpa [unitFraction] using Rat.num_div_eq_of_coprime hqInt hcInt
private def fareyValue {Q : Nat} (i : (Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ)) : Rat :=
  unitFraction i.2
theorem fareyValue_den {Q : Nat} (i : (Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ)) :
    (fareyValue i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.1.2).1⟩
  exact unitFraction_den i.2

theorem fareyValue_injective (Q : Nat) :
    Function.Injective (fareyValue (Q := Q)) := by
  intro x y hxy
  have hxpos : 0 < x.1.1 := (Finset.mem_Icc.mp x.1.2).1
  have hypos : 0 < y.1.1 := (Finset.mem_Icc.mp y.1.2).1
  let _ : NeZero x.1.1 := ⟨hxpos.ne'⟩
  let _ : NeZero y.1.1 := ⟨hypos.ne'⟩
  have hq : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (fareyValue x).den := (fareyValue_den x).symm
      _ = (fareyValue y).den := congrArg Rat.den hxy
      _ = y.1.1 := fareyValue_den y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at hq
          have hqr : q = r := Subtype.ext hq
          subst r
          have hnum : (a.val.val : Int) = (b.val.val : Int) := by
            calc
              (a.val.val : Int) = (unitFraction a).num := (unitFraction_num a).symm
              _ = (unitFraction b).num := congrArg Rat.num hxy
              _ = (b.val.val : Int) := unitFraction_num b
          have habNat : a.val.val = b.val.val := Int.ofNat_inj.mp hnum
          have habZMod : a.val = b.val := ZMod.val_injective q.1 habNat
          have hab : a = b := Units.ext habZMod
          subst b
          rfl
end BombieriVinogradov.LargeSieve
end
/- BombieriVinogradov.Proof.LargeSieve.Fejer -/
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
private def additivePhase (x : Real) : Complex :=
  circleMap 0 1 (2 * Real.pi * x)
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.FareyRow -/
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
private def fareyIndices (Q : Nat) : Finset ((Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ)) :=
  (Icc 1 Q).attach.sigma fun q => by
    letI : Fintype (ZMod q.1)ˣ := Fintype.ofFinite _
    exact Finset.univ
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Proof.LargeSieve.CharacterReduction -/
section
noncomputable section
open Complex Finset Real
open scoped BigOperators ComplexConjugate
namespace BombieriVinogradov.LargeSieve
noncomputable local instance characterReductionUnitFintype
    (q : Nat) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _
theorem additivePhase_int_unitFraction {q : Nat} [NeZero q]
    (n : Int) (u : (ZMod q)ˣ) :
    additivePhase ((n : Real) * (unitFraction u : Real)) =
      ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
  rw [show (n : ZMod q) * (u : ZMod q) =
    (n * u.val.val : Int) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [additivePhase, circleMap_zero]
  unfold unitFraction
  push_cast
  field_simp [NeZero.ne q]
theorem sum_units_eq_sum_residues {q : Nat} [NeZero q]
    (chi : DirichletCharacter Complex q) (f : ZMod q -> Complex) :
    ∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u =
      ∑ x : ZMod q, chi x * f x := by
  classical
  let s : Finset (ZMod q) := Finset.univ.filter IsUnit
  have hunits : (∑ u : (ZMod q)ˣ, chi (u : ZMod q) * f u) =
      ∑ x ∈ s, chi x * f x := by
    apply Finset.sum_bij (s := (Finset.univ : Finset (ZMod q)ˣ))
      (t := s) (fun u hu => (u : ZMod q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv huv
      exact Units.ext huv
    · intro x hx
      have hxunit : IsUnit x := by simpa [s] using hx
      exact ⟨hxunit.unit, Finset.mem_univ _, hxunit.unit_spec⟩
    · intro u hu
      rfl
  rw [hunits]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hxuniv hxnot
  have hxnonunit : ¬IsUnit x := by simpa [s] using hxnot
  rw [MulChar.map_nonunit chi hxnonunit, zero_mul]
private def intervalAdditiveResidueSum (a : Int -> Complex) (M : Int) (N q : Nat)
    [NeZero q] (u : (ZMod q)ˣ) : Complex :=
  ∑ n ∈ Ioc M (M + (N : Int)),
    a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))
theorem gauss_mul_intervalCharacterSum {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi =
      unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹ := by
  classical
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  have hshift (n : Int) :
      ∑ u : (ZMod q)ˣ,
          chi⁻¹ (u : ZMod q) *
            ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) =
        chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar := by
    calc
      _ = ∑ x : ZMod q,
          chi⁻¹ x * ZMod.stdAddChar ((n : ZMod q) * x) :=
        sum_units_eq_sum_residues chi⁻¹ _
      _ = gaussSum chi⁻¹ (ZMod.stdAddChar.mulShift (n : ZMod q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hchiInv (n : ZMod q))
  unfold intervalCharacterSum unitCharacterSum intervalAdditiveResidueSum
  rw [Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    gaussSum chi⁻¹ ZMod.stdAddChar * (a n * chi (n : ZMod q)) =
        a n * (chi (n : ZMod q) * gaussSum chi⁻¹ ZMod.stdAddChar) := by ring
    _ = a n * ∑ u : (ZMod q)ˣ,
        chi⁻¹ (u : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) := by
      rw [hshift n]
    _ = ∑ u : (ZMod q)ˣ,
        a n * (chi⁻¹ (u : ZMod q) *
          ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))) := by
      rw [Finset.mul_sum]
    _ = ∑ u : (ZMod q)ˣ,
        a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) *
          chi⁻¹ (u : ZMod q) := by
      apply Finset.sum_congr rfl
      intro u hu
      ring
theorem norm_gaussSum_stdAddChar_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi) :
    ‖gaussSum chi ZMod.stdAddChar‖ ^ 2 = (q : Real) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact normSq_gaussSum_stdAddChar hchi

theorem q_mul_norm_intervalCharacterSum_sq {q : Nat} [NeZero q]
    {chi : DirichletCharacter Complex q} (hchi : DirichletCharacter.IsPrimitive chi)
    (a : Int -> Complex) (M : Int) (N : Nat) :
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
      ‖unitCharacterSum (intervalAdditiveResidueSum a M N q) chi⁻¹‖ ^ 2 := by
  have hchiInv : DirichletCharacter.IsPrimitive chi⁻¹ := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hchi
  calc
    (q : Real) * ‖intervalCharacterSum a M N q chi‖ ^ 2 =
        ‖gaussSum chi⁻¹ ZMod.stdAddChar‖ ^ 2 *
          ‖intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_gaussSum_stdAddChar_sq hchiInv]
    _ = ‖gaussSum chi⁻¹ ZMod.stdAddChar * intervalCharacterSum a M N q chi‖ ^ 2 := by
      rw [norm_mul]
      ring
    _ = _ := by
      rw [gauss_mul_intervalCharacterSum hchi a M N]
theorem sum_primitive_inv (q : Nat) (f : DirichletCharacter Complex q -> Real) :
    ∑ chi ∈ primitiveCharacters q, f chi⁻¹ =
      ∑ chi ∈ primitiveCharacters q, f chi := by
  classical
  apply Finset.sum_bij (s := primitiveCharacters q) (t := primitiveCharacters q)
    (fun chi hchi => chi⁻¹)
  · intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    have hinv : DirichletCharacter.IsPrimitive chi⁻¹ := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hprimitive
    simpa [primitiveCharacters] using hinv
  · intro chi hchi psi hpsi heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro psi hpsi
    refine ⟨psi⁻¹, ?_, ?_⟩
    · have hprimitive : DirichletCharacter.IsPrimitive psi := by
        simpa [primitiveCharacters] using hpsi
      have hinv : DirichletCharacter.IsPrimitive psi⁻¹ := by
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
        exact hprimitive
      simpa [primitiveCharacters] using hinv
    · simp
  · intro chi hchi
    rfl
theorem weightedPrimitiveCharacterSum_le_additive {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    ((q : Real) / (q.totient : Real)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖intervalCharacterSum a M N q chi‖ ^ 2 <=
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  classical
  let b : (ZMod q)ˣ -> Complex := intervalAdditiveResidueSum a M N q
  let S : Real := ∑ chi ∈ primitiveCharacters q,
    ‖intervalCharacterSum a M N q chi‖ ^ 2
  let E : Real := ∑ u : (ZMod q)ˣ, ‖b u‖ ^ 2
  have hscaled : (q : Real) * S =
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro chi hchi
    have hprimitive : DirichletCharacter.IsPrimitive chi := by
      simpa [primitiveCharacters] using hchi
    exact q_mul_norm_intervalCharacterSum_sq hprimitive a M N
  have hinv :
      (∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi⁻¹‖ ^ 2) =
        ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 := by
    exact sum_primitive_inv q (fun chi => ‖unitCharacterSum b chi‖ ^ 2)
  have hparseval :
      ∑ chi ∈ primitiveCharacters q, ‖unitCharacterSum b chi‖ ^ 2 <=
        (q.totient : Real) * E := by
    simpa [E] using primitiveCharacterParseval_le b
  have hcore : (q : Real) * S <= (q.totient : Real) * E := by
    rw [hscaled, hinv]
    exact hparseval
  have hphi : 0 < (q.totient : Real) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  change ((q : Real) / (q.totient : Real)) * S <= E
  calc
    ((q : Real) / (q.totient : Real)) * S =
        ((q : Real) * S) / (q.totient : Real) := by ring
    _ <= ((q.totient : Real) * E) / (q.totient : Real) := by
      exact (div_le_div_iff_of_pos_right hphi).2 hcore
    _ = E := by field_simp
theorem sum_fareyIndices_eq_sum_attach {Q : Nat} (f : (Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ) -> Real) :
    ∑ i ∈ fareyIndices Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (ZMod q.1)ˣ, f ⟨q, u⟩ := by
  unfold fareyIndices
  rw [Finset.sum_sigma]
private def modulusAdditiveEnergy (a : Int -> Complex) (M : Int) (N q : Nat) : Real :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2
theorem modulusAdditiveEnergy_eq {q : Nat} [NeZero q]
    (a : Int -> Complex) (M : Int) (N : Nat) :
    modulusAdditiveEnergy a M N q =
      ∑ u : (ZMod q)ˣ, ‖intervalAdditiveResidueSum a M N q u‖ ^ 2 := by
  simp [modulusAdditiveEnergy, NeZero.ne q]
end BombieriVinogradov.LargeSieve
end
end
/- BombieriVinogradov.Definitions.VaughanIdentity -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
private def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
private def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- BombieriVinogradov.Definitions.PrimitiveMaximalSum -/
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
private noncomputable def nonprincipalPrimitiveMaximalSum (X : Real) (q : Nat) : Real :=
  Finset.sum ((LargeSieve.primitiveCharacters q).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)
private noncomputable def primitiveConductorMean (X : Real) (Q : Nat) : Real :=
  Finset.sum (Finset.Icc 1 Q)
    (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.DirichletCharacter.MaximalChebyshev -/
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_maximalPsiNorm {X : Real} {y q : Nat}
    (chi : _root_.DirichletCharacter Complex q) (hy : y <= Nat.floor X) :
    norm (psiCharacterSum y q chi) <= maximalPsiNorm X chi := by
  unfold maximalPsiNorm
  exact Finset.le_sup' (fun n => norm (psiCharacterSum n q chi))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))
theorem maximalPsiNorm_nonneg (X : Real) {q : Nat}
    (chi : _root_.DirichletCharacter Complex q) : 0 <= maximalPsiNorm X chi :=
  (norm_nonneg (psiCharacterSum 0 q chi)).trans
    (norm_psiCharacterSum_le_maximalPsiNorm chi (Nat.zero_le _))
end BombieriVinogradov.VaughanMeanValue
end
/- BombieriVinogradov.Helpers.RealAnalysis.LogProductCutoff -/
section
namespace BombieriVinogradov.RealAnalysis
theorem log_mul_nat_nonneg {X : Real} {m : Nat} (hX : 1 <= X) (hm : 1 <= m) :
    0 <= Real.log (X * (m : Real)) := by
  apply Real.log_nonneg
  have hRaw : (((1 : Nat) : Real) <= (m : Real)) := Nat.cast_le.mpr hm
  have hM : (1 : Real) <= (m : Real) := by simpa only [Nat.cast_one] using hRaw
  calc
    (1 : Real) = 1 * 1 := by ring
    _ <= X * (m : Real) := by gcongr
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveMaximalNonneg -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem nonprincipalPrimitiveMaximalSum_nonneg (X : Real) (q : Nat) :
    0 <= nonprincipalPrimitiveMaximalSum X q := by
  unfold nonprincipalPrimitiveMaximalSum
  exact Finset.sum_nonneg (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.LargeConductors.Mean -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem large_conductor_primitive_mean (hInput : TailBalancedZero.Inputs) :
    exists C : Real, And (0 < C)
      (forall {X : Real}, 2 <= X -> forall R Q : Nat, 1 <= R -> R <= Q ->
        Finset.sum (Finset.Ioc R Q)
            (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real)) <=
          (C * Real.log (X * (Q : Real)) ^ 3) *
            (2 * X / (R : Real) + X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) +
              2 * X ^ (1 / 2 : Real) * (Q : Real))) :=
  hInput.conductor
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Definitions -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.SiegelWalfisz
private def characterChebyshevSum {N : Nat} (x : Nat)
    (chi : DirichletCharacter Complex N) : Complex :=
  BombieriVinogradov.VaughanMeanValue.psiCharacterSum x N chi
end BombieriVinogradov.SiegelWalfisz
end
end
/- BombieriVinogradov.Helpers.DirichletCharacter.CompletePeriod -/
section
open Finset
namespace BombieriVinogradov
theorem sum_character_range_modulus_eq_zero {N : ℕ} [NeZero N]
    (chi : DirichletCharacter ℂ N) (hchi : chi ≠ 1) :
    ∑ n ∈ range N, chi n = 0 := by
  calc
    ∑ n ∈ range N, chi n = ∑ a : ZMod N, chi a := by
      refine Finset.sum_bij (s := range N) (t := univ)
        (f := fun n : ℕ => chi n) (g := fun a : ZMod N => chi a)
        (fun n _hn => (n : ZMod N)) ?_ ?_ ?_ ?_
      · intro n hn
        simp
      · intro a ha b hb hab
        have hval := congrArg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt (mem_range.mp ha),
          ZMod.val_natCast_of_lt (mem_range.mp hb)] using hval
      · intro a ha
        exact ⟨a.val, mem_range.mpr a.val_lt, a.natCast_zmod_val⟩
      · intro n hn
        rfl
    _ = 0 := chi.sum_eq_zero_of_ne_one hchi
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.PolynomialExponentialAbsorption -/
section
namespace BombieriVinogradov.RealAnalysis
theorem pow_mul_exp_neg_le_factorial {u : Real} (hu : 0 <= u) (n : Nat) :
    u ^ n * Real.exp (-u) <= (Nat.factorial n : Real) := by
  have hFactorial : 0 < (Nat.factorial n : Real) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hFactorialNe : Ne (Nat.factorial n : Real) 0 := ne_of_gt hFactorial
  have hExpNe : Ne (Real.exp u) 0 := ne_of_gt (Real.exp_pos u)
  have hTaylor := Real.pow_div_factorial_le_exp u hu n
  have hBound := mul_le_mul_of_nonneg_right hTaylor
    (show 0 <= (Nat.factorial n : Real) * Real.exp (-u) by positivity)
  calc
    u ^ n * Real.exp (-u) =
        (u ^ n / (Nat.factorial n : Real)) *
          ((Nat.factorial n : Real) * Real.exp (-u)) := by field_simp
    _ <= Real.exp u * ((Nat.factorial n : Real) * Real.exp (-u)) := hBound
    _ = (Nat.factorial n : Real) := by
      rw [Real.exp_neg]
      field_simp
theorem pow_mul_exp_neg_mul_le_factorial_div_pow
    {a t : Real} (ha : 0 < a) (ht : 0 <= t) (n : Nat) :
    t ^ n * Real.exp (-(a * t)) <= (Nat.factorial n : Real) / a ^ n := by
  have hPower : 0 < a ^ n := pow_pos ha n
  have hPowerNe : Ne (a ^ n) 0 := ne_of_gt hPower
  have hScaled := pow_mul_exp_neg_le_factorial (show 0 <= a * t by positivity) n
  have hBound := mul_le_mul_of_nonneg_right hScaled
    (show 0 <= 1 / a ^ n by positivity)
  calc
    t ^ n * Real.exp (-(a * t)) =
        ((a * t) ^ n * Real.exp (-(a * t))) * (1 / a ^ n) := by
      rw [mul_pow]
      field_simp
    _ <= (Nat.factorial n : Real) * (1 / a ^ n) := hBound
    _ = (Nat.factorial n : Real) / a ^ n := by ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.DirichletCharacter.ConductorFacts -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitiveCharacter_ne_one_of_ne_one {N : Nat} [NeZero N]
    (chi : _root_.DirichletCharacter Complex N) (hchi : chi ≠ 1) :
    chi.primitiveCharacter ≠ 1 := by
  intro hprimitive
  apply hchi
  rw [← chi.changeLevel_primitiveCharacter, hprimitive]
  simp
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.Nat.BadPrimePowerCover -/
section
namespace BombieriVinogradov
theorem exists_primeFactor_pow_with_log_bound
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    exists p k : Nat, And ((N.primeFactors : Set Nat) p)
      (And (0 < k) (And (k <= Nat.log 2 x) (n = p ^ k))) := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  let k : Nat := hWitness.choose
  have hkBound : k <= Nat.log 2 n := hWitness.choose_spec.1
  have hkPos : 0 < k := hWitness.choose_spec.2.1
  have hPrimeWitness : exists p : Nat,
      And (p <= n) (And (n = p ^ k) (Nat.Prime p)) := hWitness.choose_spec.2.2
  let p : Nat := hPrimeWitness.choose
  have hPower : n = p ^ k := hPrimeWitness.choose_spec.2.1
  have hPrime : Nat.Prime p := hPrimeWitness.choose_spec.2.2
  have hDiv : Dvd.dvd p N := by
    by_cases h : Dvd.dvd p N
    case pos => exact h
    case neg =>
      have hCoprime : Nat.Coprime p N := hPrime.coprime_iff_not_dvd.mpr h
      have hPowerCoprime : Nat.Coprime (p ^ k) N := hCoprime.pow_left k
      have hNCoprime : Nat.Coprime n N := by
        rw [hPower]
        exact hPowerCoprime
      exact False.elim (hBad hNCoprime)
  have hpMem : (N.primeFactors : Set Nat) p :=
    Nat.mem_primeFactors.mpr (And.intro hPrime (And.intro hDiv hN))
  have hLogMono : Nat.log 2 n <= Nat.log 2 x := Nat.log_mono_right hn
  exact Exists.intro p (Exists.intro k
    (And.intro hpMem (And.intro hkPos (And.intro (hkBound.trans hLogMono) hPower))))
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.BadPrimePowerDivisor -/
section
namespace BombieriVinogradov
theorem badPrimePower_dvd_level_pow_log
    {N n x : Nat} (hN : Ne N 0) (hn : n <= x)
    (hBad : Not (Nat.Coprime n N)) (hPrimePow : IsPrimePow n) :
    Dvd.dvd n (N ^ Nat.log 2 x) := by
  have hWitness := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  let p : Nat := hWitness.choose
  let k : Nat := hWitness.choose_spec.choose
  have hData := hWitness.choose_spec.choose_spec
  have hDiv : Dvd.dvd p N := (Nat.mem_primeFactors.mp hData.1).2.1
  have hExponent : k <= Nat.log 2 x := hData.2.2.1
  have hPower : n = p ^ k := hData.2.2.2
  have hPowerDiv : Dvd.dvd (p ^ k) (N ^ Nat.log 2 x) :=
    pow_dvd_pow_of_dvd_of_le hDiv hExponent
  rw [hPower]
  exact hPowerDiv
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.ArithmeticFunction.NonCoprimeMangoldtIntegerBound -/
section
namespace BombieriVinogradov
theorem nonCoprimeMangoldtSum_le_natLog_mul_log
    {N : Nat} (hN : Ne N 0) (x : Nat) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        (Nat.log 2 x : Real) * Real.log N := by
  classical
  let s : Finset Nat := (Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N))
  have hPowerNe : Ne (N ^ Nat.log 2 x) 0 := pow_ne_zero _ hN
  have hCover : forall n : Nat,
      (s.filter (fun m => Ne (ArithmeticFunction.vonMangoldt m) 0) : Set Nat) n ->
        ((N ^ Nat.log 2 x).divisors : Set Nat) n := by
    intro n hn
    have hNonzeroData :
        And ((s : Set Nat) n) (Ne (ArithmeticFunction.vonMangoldt n) 0) :=
      (Finset.mem_filter (s := s) (a := n)
        (p := fun m : Nat => Ne (ArithmeticFunction.vonMangoldt m) 0)).mp hn
    have hBadData :
        And ((Finset.Icc 1 x : Set Nat) n) (Not (Nat.Coprime n N)) :=
      (Finset.mem_filter (s := Finset.Icc 1 x) (a := n)
        (p := fun m : Nat => Not (Nat.Coprime m N))).mp hNonzeroData.1
    have hnLe : n <= x := (Finset.mem_Icc.mp hBadData.1).2
    have hDiv := badPrimePower_dvd_level_pow_log hN hnLe hBadData.2
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hNonzeroData.2)
    exact Nat.mem_divisors.mpr (And.intro hDiv hPowerNe)
  change Finset.sum s ArithmeticFunction.vonMangoldt <= _
  calc
    Finset.sum s ArithmeticFunction.vonMangoldt =
        Finset.sum (s.filter (fun n => Ne (ArithmeticFunction.vonMangoldt n) 0))
          ArithmeticFunction.vonMangoldt :=
      (Finset.sum_filter_ne_zero s).symm
    _ <= Finset.sum (N ^ Nat.log 2 x).divisors ArithmeticFunction.vonMangoldt :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((N ^ Nat.log 2 x : Nat) : Real) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : Real) * Real.log N := by
      rw [Nat.cast_pow, Real.log_pow]
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.NatLogarithm -/
section
namespace BombieriVinogradov.RealAnalysis
theorem natLog_two_le_real_log_div {x : Nat} (hx : 0 < x) :
    (Nat.log 2 x : Real) <= Real.log x / Real.log (2 : Real) := by
  have hxNe : Ne x 0 := by omega
  have hPower : 2 ^ Nat.log 2 x <= x := Nat.pow_log_le_self 2 hxNe
  have hRaw : ((2 ^ Nat.log 2 x : Nat) : Real) <= (x : Real) :=
    Nat.cast_le.mpr hPower
  norm_num only [Nat.cast_pow] at hRaw
  have hLogPower : Real.log ((2 : Real) ^ Nat.log 2 x) <= Real.log x :=
    Real.log_le_log (by positivity) hRaw
  rw [Real.log_pow] at hLogPower
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  have hLogTwoNe : Ne (Real.log (2 : Real)) 0 := by linarith
  have hCancel :
      (Real.log x / Real.log (2 : Real)) * Real.log (2 : Real) = Real.log x := by
    field_simp [hLogTwoNe]
  nlinarith
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.ArithmeticFunction.NonCoprimeMangoldtBound -/
section
namespace BombieriVinogradov
theorem nonCoprimeMangoldtSum_le_log_mul_log
    {N x : Nat} (hN : Ne N 0) (hx : 0 < x) :
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
      ArithmeticFunction.vonMangoldt <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  calc
    Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt <=
          (Nat.log 2 x : Real) * Real.log N :=
      nonCoprimeMangoldtSum_le_natLog_mul_log hN x
    _ <= (Real.log x / Real.log (2 : Real)) * Real.log N :=
      mul_le_mul_of_nonneg_right (RealAnalysis.natLog_two_le_real_log_div hx)
        (Real.log_natCast_nonneg N)
    _ = Real.log N * Real.log x / Real.log (2 : Real) := by ring
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveDifference -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem natCast_sub_primitiveCharacter_eq {N : Nat}
    (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor) =
      if Nat.Coprime n N then 0
      else -chi.primitiveCharacter (n : ZMod chi.conductor) := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    have hInt := chi.primitiveCharacter_apply_of_isCoprime
      (Nat.isCoprime_iff_coprime.mpr h)
    have hNat :
        chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod N) := by
      simpa only [Int.cast_natCast] using hInt
    rw [hNat]
    ring
  case neg =>
    rw [if_neg h]
    have hZero : chi (n : ZMod N) = 0 :=
      chi.map_nonunit (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
    rw [hZero]
    ring
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.MangoldtPrimitiveDifference -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem norm_mangoldt_mul_natCast_sub_primitive_le
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (n : Nat) :
    norm ((ArithmeticFunction.vonMangoldt n : Complex) *
      (chi (n : ZMod N) - chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n := by
  rw [natCast_sub_primitiveCharacter_eq]
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h, if_pos h]
    simp only [mul_zero, norm_zero, le_refl]
  case neg =>
    simp only [h, if_false]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (chi.primitiveCharacter.norm_le_one n)
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveSumDifference -/
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_sub_primitive_le_mangoldt
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi -
      psiCharacterSum x chi.conductor chi.primitiveCharacter) <=
        Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
          ArithmeticFunction.vonMangoldt := by
  classical
  unfold psiCharacterSum
  rw [<- Finset.sum_sub_distrib]
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
          (ArithmeticFunction.vonMangoldt n : Complex) *
            chi.primitiveCharacter (n : ZMod chi.conductor))) <=
        Finset.sum (Finset.Icc 1 x) (fun n => norm
          ((ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N) -
            (ArithmeticFunction.vonMangoldt n : Complex) *
              chi.primitiveCharacter (n : ZMod chi.conductor))) := norm_sum_le _ _
    _ <= Finset.sum (Finset.Icc 1 x) (fun n =>
        if Nat.Coprime n N then 0 else ArithmeticFunction.vonMangoldt n) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [<- mul_sub]
      exact DirichletCharacter.norm_mangoldt_mul_natCast_sub_primitive_le chi n
    _ = Finset.sum ((Finset.Icc 1 x).filter (fun n => Not (Nat.Coprime n N)))
        ArithmeticFunction.vonMangoldt := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : Nat.Coprime n N
      case pos =>
        have hh : Not (Not (Nat.Coprime n N)) := fun hn => hn h
        rw [if_pos h, if_neg hh]
      case neg => rw [if_neg h, if_pos h]
end BombieriVinogradov.VaughanMeanValue
end
/- BombieriVinogradov.Helpers.RealAnalysis.QuadraticExponentialAbsorption -/
section
namespace BombieriVinogradov.RealAnalysis
theorem pow_mul_exp_quadratic_le_factorial_div_pow
    {r b a t : Real} (hr : 0 <= r) (hb : 0 < b)
    (hRate : a + b <= r) (ht : 1 <= t) (n : Nat) :
    t ^ n * Real.exp (-r * t ^ 2 + a * t) <=
      (Nat.factorial n : Real) / b ^ n := by
  have htNonneg : 0 <= t := by linarith
  have hSquare : t <= t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ht htNonneg
    nlinarith
  have hR := mul_le_mul_of_nonneg_left hSquare hr
  have hAB := mul_le_mul_of_nonneg_right hRate htNonneg
  have hDecay : Real.exp (-r * t ^ 2 + a * t) <= Real.exp (-(b * t)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hTaylor := pow_mul_exp_neg_mul_le_factorial_div_pow hb htNonneg n
  exact (mul_le_mul_of_nonneg_left hDecay (show 0 <= t ^ n by positivity)).trans hTaylor
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.DirichletCharacter.ElementaryChebyshev -/
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_mul_log
    {N : Nat} (chi : _root_.DirichletCharacter Complex N) (x : Nat) :
    norm (psiCharacterSum x N chi) <= (x : Real) * Real.log x := by
  unfold psiCharacterSum
  calc
    norm (Finset.sum (Finset.Icc 1 x) (fun n =>
        (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod N))) <=
        Finset.sum (Finset.Icc 1 x) (fun _ => Real.log x) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro n hn
      have hBounds := Finset.mem_Icc.mp hn
      have hnPos : (0 : Real) < (n : Real) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hBounds.1)
      have hnLe : (n : Real) <= (x : Real) := Nat.cast_le.mpr hBounds.2
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
        (chi.norm_le_one n)).trans
          (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hnPos hnLe))
    _ = (x : Real) * Real.log x := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
end BombieriVinogradov.VaughanMeanValue
end
/- BombieriVinogradov.Assembly.SiegelWalfisz.Main -/
section
namespace BombieriVinogradov.SiegelWalfisz
section
theorem siegel_walfisz (hInput : TailBalancedZero.Inputs) :
    exists a : Real, And (0 < a)
      (forall A : Real, 0 < A -> exists C : Real, And (0 < C)
        (forall {N : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N),
          Ne chi 1 -> forall {x : Nat}, 2 <= x ->
            (N : Real) <= (Real.log x) ^ A ->
              norm (characterChebyshevSum x chi) <=
                C * ((x : Real) * Real.exp (-(a * Real.sqrt (Real.log x)))))) :=
  hInput.siegel
end
end BombieriVinogradov.SiegelWalfisz
end
/- BombieriVinogradov.Helpers.RealAnalysis.PolylogConductorTransfer -/
section
namespace BombieriVinogradov.RealAnalysis
theorem rpow_le_rpow_twice_of_le_two_mul {L m B : Real}
    (hL : 4 <= L) (hm : L <= 2 * m) (hB : 0 <= B) :
    L ^ B <= m ^ (2 * B) := by
  have hLNonneg : 0 <= L := by linarith
  have hmNonneg : 0 <= m := by linarith
  have hmTwo : 2 <= m := by linarith
  have hProduct := mul_le_mul_of_nonneg_right hmTwo hmNonneg
  have hSquare : L <= m ^ 2 := by nlinarith
  calc
    L ^ B <= (m ^ 2) ^ B := Real.rpow_le_rpow hLNonneg hSquare hB
    _ = m ^ (2 * B) := by rw [Real.rpow_mul hmNonneg, Real.rpow_two]
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.SqrtEndpointLog -/
section
namespace BombieriVinogradov.RealAnalysis
theorem log_le_two_mul_log_of_sqrt_le {X y : Real}
    (hX : 1 <= X) (hy : Real.sqrt X <= y) :
    Real.log X <= 2 * Real.log y := by
  have hXPos : 0 < X := by linarith
  have hLog := Real.log_le_log (Real.sqrt_pos.mpr hXPos) hy
  rw [Real.log_sqrt hXPos.le] at hLog
  linarith
theorem sqrt_log_le_two_mul_sqrt_log_of_sqrt_le {X y : Real}
    (hX : 1 <= X) (hy : Real.sqrt X <= y) :
    Real.sqrt (Real.log X) <= 2 * Real.sqrt (Real.log y) := by
  have hLog := log_le_two_mul_log_of_sqrt_le hX hy
  have hLogX : 0 <= Real.log X := Real.log_nonneg hX
  have hLogY : 0 <= Real.log y := by linarith
  have hSquare := Real.sq_sqrt hLogY
  apply Real.sqrt_le_iff.mpr
  exact And.intro (by positivity) (by nlinarith)
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.SqrtEndpointDecay -/
section
namespace BombieriVinogradov.RealAnalysis
theorem mul_exp_neg_sqrt_log_le_of_sqrt_le {X y a : Real}
    (hX : 1 <= X) (hy : Real.sqrt X <= y) (hyX : y <= X) (ha : 0 <= a) :
    y * Real.exp (-(a * Real.sqrt (Real.log y))) <=
      X * Real.exp (-((a / 2) * Real.sqrt (Real.log X))) := by
  have hRoot := sqrt_log_le_two_mul_sqrt_log_of_sqrt_le hX hy
  have hRate := mul_le_mul_of_nonneg_left hRoot ha
  have hDecay : Real.exp (-(a * Real.sqrt (Real.log y))) <=
      Real.exp (-((a / 2) * Real.sqrt (Real.log X))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hXNonneg : 0 <= X := by linarith
  calc
    y * Real.exp (-(a * Real.sqrt (Real.log y))) <=
        X * Real.exp (-(a * Real.sqrt (Real.log y))) :=
      mul_le_mul_of_nonneg_right hyX (Real.exp_pos _).le
    _ <= X * Real.exp (-((a / 2) * Real.sqrt (Real.log X))) :=
      mul_le_mul_of_nonneg_left hDecay hXNonneg
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.SmallConductors.LargeEndpoint -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem siegel_walfisz_large_endpoint (hInput : TailBalancedZero.Inputs) :
    exists a : Real, And (0 < a)
      (forall B : Real, 0 < B -> exists C : Real, And (0 < C)
        (forall {N : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N),
          Ne chi 1 -> forall {X : Real}, 0 < X -> 4 <= Real.log X ->
            (N : Real) <= (Real.log X) ^ B -> forall {y : Nat},
              Real.sqrt X <= (y : Real) -> (y : Real) <= X ->
                norm (VaughanMeanValue.psiCharacterSum y N chi) <=
                  C * (X * Real.exp (-(a * Real.sqrt (Real.log X)))))) := by
  choose a ha hSW using (SiegelWalfisz.siegel_walfisz hInput)
  refine Exists.intro (a / 2) (And.intro (by linarith) ?_)
  intro B hB
  have hTwiceB : 0 < 2 * B := by linarith
  choose C hC hPointwise using hSW (2 * B) hTwiceB
  refine Exists.intro C (And.intro hC ?_)
  intro N inst chi hchi X hX hLogFour hMod y hyRoot hyX
  have hSize := Real.log_le_sub_one_of_pos hX
  have hXOne : 1 <= X := by linarith
  have hyPos : 0 < (y : Real) := (Real.sqrt_pos.mpr hX).trans_le hyRoot
  have hLogCompare := RealAnalysis.log_le_two_mul_log_of_sqrt_le hXOne hyRoot
  have hYSize := Real.log_le_sub_one_of_pos hyPos
  have hYTwoReal : (2 : Real) <= (y : Real) := by linarith
  have hYTwoCast : (((2 : Nat) : Real) <= (y : Real)) := by simpa using hYTwoReal
  have hYTwo : 2 <= y := Nat.cast_le.mp hYTwoCast
  have hModY : (N : Real) <= (Real.log y) ^ (2 * B) :=
    hMod.trans (RealAnalysis.rpow_le_rpow_twice_of_le_two_mul hLogFour hLogCompare hB.le)
  have hBound : norm (VaughanMeanValue.psiCharacterSum y N chi) <=
      C * ((y : Real) * Real.exp (-(a * Real.sqrt (Real.log y)))) :=
    hPointwise chi hchi hYTwo hModY
  exact hBound.trans (mul_le_mul_of_nonneg_left
    (RealAnalysis.mul_exp_neg_sqrt_log_le_of_sqrt_le hXOne hyRoot hyX ha.le) hC.le)
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.NatLogSqrtEndpoint -/
section
namespace BombieriVinogradov.RealAnalysis
theorem nat_mul_log_le_sqrt_mul_log {X : Real} {y : Nat}
    (hX : 1 <= X) (hy : (y : Real) <= Real.sqrt X) :
    (y : Real) * Real.log y <= Real.sqrt X * Real.log X := by
  by_cases hZero : y = 0
  case pos =>
    subst y
    simpa using mul_nonneg (Real.sqrt_nonneg X) (Real.log_nonneg hX)
  case neg =>
    have hyPos : 0 < (y : Real) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZero)
    have hyX : (y : Real) <= X := hy.trans (Real.sqrt_le_self_iff.mpr (Or.inr hX))
    have hLog : Real.log y <= Real.log X := Real.log_le_log hyPos hyX
    calc
      (y : Real) * Real.log y <= (y : Real) * Real.log X :=
        mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg y)
      _ <= Real.sqrt X * Real.log X :=
        mul_le_mul_of_nonneg_right hy (Real.log_nonneg hX)
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.SqrtExponentialLogFactorization -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sqrt_exponentialLog_scale_factorization {x t a : Real}
    (hx : 0 < x) (hSquare : t ^ 2 = Real.log x) :
    (x * Real.exp (-(a * t))) *
        Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t) = Real.sqrt x := by
  have hxExp : x = Real.exp (t ^ 2) := by rw [hSquare, Real.exp_log hx]
  have hRoot : Real.exp (t ^ 2 / 2) = Real.sqrt x := by
    rw [hSquare, <- Real.log_sqrt hx.le, Real.exp_log (Real.sqrt_pos.mpr hx)]
  have hCancel : t ^ 2 + (-(a * t)) + (-(1 / 2 : Real) * t ^ 2 + a * t) =
      t ^ 2 / 2 := by ring
  calc
    (x * Real.exp (-(a * t))) * Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t) =
        (Real.exp (t ^ 2) * Real.exp (-(a * t))) *
          Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t) := by rw [hxExp]
    _ = Real.exp (t ^ 2 + (-(a * t)) +
        (-(1 / 2 : Real) * t ^ 2 + a * t)) := by
      rw [<- Real.exp_add, <- Real.exp_add]
    _ = Real.exp (t ^ 2 / 2) := by rw [hCancel]
    _ = Real.sqrt x := hRoot
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.SqrtLogElementaryAbsorption -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sqrt_mul_sq_le_exponentialLog_scale {x t a : Real}
    (hx : 0 < x) (hSquare : t ^ 2 = Real.log x) (ht : 1 <= t)
    (ha : a <= (1 / 4 : Real)) :
    Real.sqrt x * t ^ 2 <= 32 * (x * Real.exp (-(a * t))) := by
  have hQuadratic :
      t ^ 2 * Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t) <= 32 := by
    have hRate : a + (1 / 4 : Real) <= (1 / 2 : Real) := by linarith
    have h := pow_mul_exp_quadratic_le_factorial_div_pow
      (r := (1 / 2 : Real)) (b := (1 / 4 : Real)) (a := a) (t := t)
      (by norm_num) (by norm_num) hRate ht 2
    convert h using 1
    norm_num
  have hFactor := sqrt_exponentialLog_scale_factorization (a := a) hx hSquare
  have hScale : 0 <= x * Real.exp (-(a * t)) := by positivity
  calc
    Real.sqrt x * t ^ 2 = ((x * Real.exp (-(a * t))) *
        Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t)) * t ^ 2 := by rw [hFactor]
    _ = (x * Real.exp (-(a * t))) *
        (t ^ 2 * Real.exp (-(1 / 2 : Real) * t ^ 2 + a * t)) := by ring
    _ <= (x * Real.exp (-(a * t))) * 32 :=
      mul_le_mul_of_nonneg_left hQuadratic hScale
    _ = 32 * (x * Real.exp (-(a * t))) := by ring
theorem sqrt_mul_log_le_exponentialLog_scale {x a : Real}
    (hx : 0 < x) (hLog : 1 <= Real.log x) (ha : a <= (1 / 4 : Real)) :
    Real.sqrt x * Real.log x <=
      32 * (x * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  have hLogNonneg : 0 <= Real.log x := by linarith
  have hSquare := Real.sq_sqrt hLogNonneg
  have h := sqrt_mul_sq_le_exponentialLog_scale (a := a) hx hSquare
    (Real.one_le_sqrt.mpr hLog) ha
  rw [hSquare] at h
  exact h
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.DirichletCharacter.SmallEndpointChebyshev -/
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_smallEndpoint {X a : Real} {N y : Nat}
    (chi : _root_.DirichletCharacter Complex N) (hX : 1 <= X)
    (hLog : 1 <= Real.log X) (ha : a <= (1 / 4 : Real))
    (hy : (y : Real) <= Real.sqrt X) :
    norm (psiCharacterSum y N chi) <=
      32 * (X * Real.exp (-(a * Real.sqrt (Real.log X)))) := by
  have hXPos : 0 < X := by linarith
  exact (norm_psiCharacterSum_le_mul_log chi y).trans
    ((RealAnalysis.nat_mul_log_le_sqrt_mul_log hX hy).trans
      (RealAnalysis.sqrt_mul_log_le_exponentialLog_scale hXPos hLog ha))
end BombieriVinogradov.VaughanMeanValue
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.SmallConductors.Maximal -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem maximal_siegel_walfisz (hInput : TailBalancedZero.Inputs) :
    exists a : Real, And (0 < a)
      (forall B : Real, 0 < B -> exists C : Real, And (0 < C)
        (forall {N : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N),
          Ne chi 1 -> forall {X : Real}, Real.exp (4 : Real) <= X ->
            (N : Real) <= (Real.log X) ^ B ->
              VaughanMeanValue.maximalPsiNorm X chi <=
                C * (X * Real.exp (-(a * Real.sqrt (Real.log X)))))) := by
  choose a ha hUniform using (siegel_walfisz_large_endpoint hInput)
  let c : Real := min a (1 / 4 : Real)
  have hcPos : 0 < c := by
    dsimp [c]
    positivity
  have hcRate : c <= a := by
    dsimp [c]
    exact min_le_left a (1 / 4 : Real)
  have hcQuarter : c <= (1 / 4 : Real) := by
    dsimp [c]
    exact min_le_right a (1 / 4 : Real)
  refine Exists.intro c (And.intro hcPos ?_)
  intro B hB
  choose C hC hLarge using hUniform B hB
  refine Exists.intro (C + 32) (And.intro (by linarith) ?_)
  intro N inst chi hchi X hX hMod
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hSize := Real.log_le_sub_one_of_pos hXPos
  have hXOne : 1 <= X := by linarith
  have hScale : 0 <= X * Real.exp (-(c * Real.sqrt (Real.log X))) := by positivity
  have hDecay : Real.exp (-(a * Real.sqrt (Real.log X))) <=
      Real.exp (-(c * Real.sqrt (Real.log X))) :=
    Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hcRate (Real.sqrt_nonneg _)))
  unfold VaughanMeanValue.maximalPsiNorm
  apply Finset.sup'_le
  intro y hy
  have hyFloor : y <= Nat.floor X := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
  have hyX : (y : Real) <= X := (Nat.le_floor_iff hXPos.le).mp hyFloor
  by_cases hSmall : (y : Real) <= Real.sqrt X
  case pos =>
    exact (VaughanMeanValue.norm_psiCharacterSum_le_smallEndpoint
      chi hXOne hLogOne hcQuarter hSmall).trans
        (mul_le_mul_of_nonneg_right (show (32 : Real) <= C + 32 by linarith) hScale)
  case neg =>
    have hBound := hLarge chi hchi (X := X) hXPos hLogFour hMod
      (y := y) (lt_of_not_ge hSmall).le hyX
    calc
      norm (VaughanMeanValue.psiCharacterSum y N chi) <=
          C * (X * Real.exp (-(a * Real.sqrt (Real.log X)))) := hBound
      _ <= C * (X * Real.exp (-(c * Real.sqrt (Real.log X)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hDecay hXPos.le) hC.le
      _ <= (C + 32) * (X * Real.exp (-(c * Real.sqrt (Real.log X)))) :=
        mul_le_mul_of_nonneg_right (show C <= C + 32 by linarith) hScale
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.DirichletCharacter.NonprincipalCard -/
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_nonprincipal_add_one_eq_totient {N : Nat} [NeZero N] :
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 = N.totient := by
  have hCard := Finset.card_erase_add_one
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [Finset.card_univ, <- Nat.card_eq_fintype_card,
    _root_.DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity Complex N] at hCard
  exact hCard
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveNonprincipalCard -/
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem card_primitive_nonprincipal_le_totient {N : Nat} [NeZero N] :
    ((LargeSieve.primitiveCharacters N).erase 1).card <= N.totient := by
  calc
    ((LargeSieve.primitiveCharacters N).erase 1).card <=
        (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card :=
      Finset.card_le_card (Finset.erase_subset_erase 1
        (Finset.subset_univ (LargeSieve.primitiveCharacters N)))
    _ <= (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card + 1 :=
      Nat.le_succ _
    _ = N.totient := card_nonprincipal_add_one_eq_totient
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.RealAnalysis.FiniteAverageBound -/
section
universe u
namespace BombieriVinogradov.RealAnalysis
theorem sum_div_le_of_card_le {I : Type u} (s : Finset I) (f : I -> Real)
    {t K : Real} (ht : 0 < t) (hCard : (s.card : Real) <= t)
    (hK : 0 <= K) (hf : forall i, (s : Set I) i -> f i <= K) :
    Finset.sum s f / t <= K := by
  have hSum : Finset.sum s f <= t * K := by
    calc
      Finset.sum s f <= Finset.sum s (fun _ => K) :=
        Finset.sum_le_sum (fun i hi => hf i hi)
      _ = (s.card : Real) * K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ <= t * K := mul_le_mul_of_nonneg_right hCard hK
  calc
    Finset.sum s f / t <= t * K / t := div_le_div_of_nonneg_right hSum ht.le
    _ = K := by field_simp
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveMaximalAverage -/
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem nonprincipalPrimitiveMaximalSum_div_totient_le
    {X K : Real} {N : Nat} [NeZero N] (hK : 0 <= K)
    (hBound : forall chi : _root_.DirichletCharacter Complex N,
      Ne chi 1 -> VaughanMeanValue.maximalPsiNorm X chi <= K) :
    nonprincipalPrimitiveMaximalSum X N / (N.totient : Real) <= K := by
  have hPhi : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hCard : ((((LargeSieve.primitiveCharacters N).erase 1).card : Nat) : Real) <=
      (N.totient : Real) :=
    Nat.cast_le.mpr (DirichletCharacter.card_primitive_nonprincipal_le_totient (N := N))
  unfold nonprincipalPrimitiveMaximalSum
  have h := RealAnalysis.sum_div_le_of_card_le
    ((LargeSieve.primitiveCharacters N).erase 1)
    (fun chi => VaughanMeanValue.maximalPsiNorm X chi)
    (t := (N.totient : Real)) (K := K) hPhi hCard hK
    (fun chi hchi => hBound chi (Finset.ne_of_mem_erase hchi))
  convert h using 2 <;> congr <;> exact Subsingleton.elim _ _
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.SmallConductors.Mean -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem small_conductor_primitive_mean (hInput : TailBalancedZero.Inputs) :
    exists a : Real, And (0 < a)
      (forall B : Real, 0 < B -> exists C : Real, And (0 < C)
        (forall {X : Real}, Real.exp (4 : Real) <= X -> forall R : Nat,
          (R : Real) <= (Real.log X) ^ B ->
            primitiveConductorMean X R <=
              C * ((R : Real) * X * Real.exp (-(a * Real.sqrt (Real.log X)))))) := by
  choose a ha hUniform using (maximal_siegel_walfisz hInput)
  refine Exists.intro a (And.intro ha ?_)
  intro B hB
  choose C hC hMax using hUniform B hB
  refine Exists.intro C (And.intro hC ?_)
  intro X hX R hR
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hScale : 0 <= C * (X * Real.exp (-(a * Real.sqrt (Real.log X)))) := by
    positivity
  unfold primitiveConductorMean
  calc
    Finset.sum (Finset.Icc 1 R)
        (fun q => nonprincipalPrimitiveMaximalSum X q / (q.totient : Real)) <=
        Finset.sum (Finset.Icc 1 R)
          (fun _ => C * (X * Real.exp (-(a * Real.sqrt (Real.log X))))) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      let : NeZero q := NeZero.mk (Nat.ne_of_gt hqPos)
      have hqR : (q : Real) <= (R : Real) := Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2
      have hMod : (q : Real) <= (Real.log X) ^ B := hqR.trans hR
      exact nonprincipalPrimitiveMaximalSum_div_totient_le hScale
        (fun chi hchi => hMax chi hchi (X := X) hX hMod)
    _ = (R : Real) * (C * (X * Real.exp (-(a * Real.sqrt (Real.log X))))) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = C * ((R : Real) * X * Real.exp (-(a * Real.sqrt (Real.log X)))) := by ring
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.PositiveIntervalSplit -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_Icc_le_sum_Icc_add_sum_Ioc (F : Nat -> Real) (hF : forall n, 0 <= F n)
    (R Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) F <=
      Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F := by
  have hCover : forall n, (Finset.Icc 1 Q : Set Nat) n ->
      ((Union.union (Finset.Icc 1 R) (Finset.Ioc R Q) : Finset Nat) : Set Nat) n := by
    intro n hn
    have hAlternatives : Or ((Finset.Icc 1 R : Set Nat) n)
        ((Finset.Ioc R Q : Set Nat) n) := by
      by_cases hnR : n <= R
      case pos =>
        exact Or.inl (Finset.mem_Icc.mpr (And.intro (Finset.mem_Icc.mp hn).1 hnR))
      case neg =>
        exact Or.inr (Finset.mem_Ioc.mpr (And.intro (Nat.lt_of_not_ge hnR)
          (Finset.mem_Icc.mp hn).2))
    exact (Finset.mem_union (a := n) (s := Finset.Icc 1 R)
      (t := Finset.Ioc R Q)).mpr hAlternatives
  have hDisjoint : Disjoint (Finset.Icc 1 R) (Finset.Ioc R Q) :=
    Finset.disjoint_left.mpr (fun _ hn hnTail =>
      (Nat.not_lt_of_ge (Finset.mem_Icc.mp hn).2) (Finset.mem_Ioc.mp hnTail).1)
  calc
    Finset.sum (Finset.Icc 1 Q) F <=
        Finset.sum (Union.union (Finset.Icc 1 R) (Finset.Ioc R Q)) F :=
      Finset.sum_le_sum_of_subset_of_nonneg hCover (fun n _ _ => hF n)
    _ = Finset.sum (Finset.Icc 1 R) F + Finset.sum (Finset.Ioc R Q) F :=
      Finset.sum_union hDisjoint
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.ConductorSplit -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem primitive_conductor_mean_split (hInput : TailBalancedZero.Inputs) :
    exists a Cv : Real, And (0 < a) (And (0 < Cv)
      (forall B : Real, 0 < B -> exists Cs : Real, And (0 < Cs)
        (forall {X : Real}, Real.exp (4 : Real) <= X -> forall R Q : Nat,
          1 <= R -> (R : Real) <= (Real.log X) ^ B -> 1 <= Q ->
          primitiveConductorMean X Q <=
            Cs * ((R : Real) * X * Real.exp (-(a * Real.sqrt (Real.log X)))) +
              (Cv * Real.log (X * (Q : Real)) ^ 3) *
                (2 * X / (R : Real) + X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) +
                  2 * X ^ (1 / 2 : Real) * (Q : Real))))) := by
  choose a ha hSmall using (small_conductor_primitive_mean hInput)
  choose Cv hCv hLarge using (large_conductor_primitive_mean hInput)
  refine Exists.intro a (Exists.intro Cv (And.intro ha (And.intro hCv ?_)))
  intro B hB
  choose Cs hCs hSmallB using hSmall B hB
  refine Exists.intro Cs (And.intro hCs ?_)
  intro X hX R Q hR hRPoly hQ
  have hExp := Real.add_one_le_exp (4 : Real)
  have hXTwo : 2 <= X := by linarith
  have hXOne : 1 <= X := by linarith
  have hXPos : 0 < X := by linarith
  have hQRaw : (((1 : Nat) : Real) <= (Q : Real)) := Nat.cast_le.mpr hQ
  have hQReal : (1 : Real) <= (Q : Real) := by simpa only [Nat.cast_one] using hQRaw
  have hLogQ := Real.log_nonneg hQReal
  have hLogProduct := RealAnalysis.log_mul_nat_nonneg hXOne hQ
  have hTail :
      Finset.sum (Finset.Ioc R Q)
        (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real)) <=
      (Cv * Real.log (X * (Q : Real)) ^ 3) *
        (2 * X / (R : Real) + X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) +
          2 * X ^ (1 / 2 : Real) * (Q : Real)) := by
    by_cases hRQ : R <= Q
    case pos => exact hLarge (X := X) hXTwo R Q hR hRQ
    case neg =>
      have hQR : Q <= R := (Nat.lt_of_not_ge hRQ).le
      rw [Finset.Ioc_eq_empty_of_le hQR, Finset.sum_empty]
      positivity
  have hSplit : primitiveConductorMean X Q <= primitiveConductorMean X R +
      Finset.sum (Finset.Ioc R Q)
        (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real)) := by
    unfold primitiveConductorMean
    exact RealAnalysis.sum_Icc_le_sum_Icc_add_sum_Ioc
      (fun d => nonprincipalPrimitiveMaximalSum X d / (d.totient : Real))
      (fun d => div_nonneg (nonprincipalPrimitiveMaximalSum_nonneg X d)
        (Nat.cast_nonneg d.totient)) R Q
  exact hSplit.trans (add_le_add (hSmallB (X := X) hX R hRPoly) hTail)
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.FloorHalfBound -/
section
namespace BombieriVinogradov.RealAnalysis
theorem floor_half_bounds {T : Real} (hT : 2 <= T) :
    And (1 <= Nat.floor T)
      (And ((Nat.floor T : Real) <= T) (T / 2 <= (Nat.floor T : Real))) := by
  have hOne : (1 : Real) <= T := by linarith
  have hRaw : (((1 : Nat) : Real) <= T) := by simpa only [Nat.cast_one] using hOne
  have hUpper : (Nat.floor T : Real) <= T := Nat.floor_le (show 0 <= T by linarith)
  refine And.intro (Nat.le_floor hRaw) (And.intro hUpper ?_)
  have hFloor := Nat.lt_floor_add_one T
  linarith
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.PolylogFloorCutoff -/
section
namespace BombieriVinogradov.RealAnalysis
theorem polylog_floor_cutoff_bounds {X B : Real}
    (hX : Real.exp (4 : Real) <= X) (hB : 1 <= B) :
    And (1 <= Nat.floor ((Real.log X) ^ B))
      (And ((Nat.floor ((Real.log X) ^ B) : Real) <= (Real.log X) ^ B)
        ((Real.log X) ^ B / 2 <= (Nat.floor ((Real.log X) ^ B) : Real))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hPower : Real.log X <= (Real.log X) ^ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hLogOne hB
  have hTwo : 2 <= (Real.log X) ^ B := by linarith
  exact floor_half_bounds hTwo
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.ConductorLogRange -/
section
namespace BombieriVinogradov.RealAnalysis
theorem conductor_log_range {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (4 <= Real.log X)
      (And (0 <= Real.log (Q : Real))
        (And (Real.log (Q : Real) <= Real.log X)
          (And (0 <= Real.log (X * (Q : Real)))
            (Real.log (X * (Q : Real)) <= 2 * Real.log X)))) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hQPos : (0 : Real) < (Q : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ)
  have hQNonneg : 0 <= Real.log (Q : Real) := Real.log_natCast_nonneg Q
  have hQLe : Real.log (Q : Real) <= Real.log X := Real.log_le_log hQPos hQX
  have hProduct : Real.log (X * (Q : Real)) = Real.log X + Real.log (Q : Real) :=
    Real.log_mul (ne_of_gt hXPos) (ne_of_gt hQPos)
  have hProductNonneg : 0 <= Real.log (X * (Q : Real)) := by rw [hProduct]; linarith
  have hProductLe : Real.log (X * (Q : Real)) <= 2 * Real.log X := by rw [hProduct]; linarith
  exact And.intro hLogFour (And.intro hQNonneg
    (And.intro hQLe (And.intro hProductNonneg hProductLe)))
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.ConductorLogEnvelope -/
section
namespace BombieriVinogradov.RealAnalysis
theorem conductor_log_envelopes {X : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X) :
    And (Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3)
      (And ((1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2)
        (2 + Real.log (Q : Real) <= 3 * Real.log X)) := by
  have hRange := conductor_log_range hX hQ hQX
  have hLogFour := hRange.1
  have hQNonneg := hRange.2.1
  have hQLe := hRange.2.2.1
  have hProductNonneg := hRange.2.2.2.1
  have hProductLe := hRange.2.2.2.2
  have hCube : Real.log (X * (Q : Real)) ^ 3 <= 8 * (Real.log X) ^ 3 := by
    calc
      Real.log (X * (Q : Real)) ^ 3 <= (2 * Real.log X) ^ 3 := by gcongr
      _ = 8 * (Real.log X) ^ 3 := by ring
  have hSquareRange : 1 + Real.log (Q : Real) <= 2 * Real.log X := by linarith
  have hSquareNonneg : 0 <= 1 + Real.log (Q : Real) := by linarith
  have hSquare : (1 + Real.log (Q : Real)) ^ 2 <= 4 * (Real.log X) ^ 2 := by
    calc
      (1 + Real.log (Q : Real)) ^ 2 <= (2 * Real.log X) ^ 2 := by gcongr
      _ = 4 * (Real.log X) ^ 2 := by ring
  exact And.intro hCube (And.intro hSquare (by linarith))
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.HalfCutoffReciprocal -/
section
namespace BombieriVinogradov.RealAnalysis
theorem two_mul_div_le_of_half_le {T r X : Real}
    (hT : 0 < T) (hCut : T / 2 <= r) (hX : 0 <= X) :
    2 * X / r <= 4 * X / T := by
  calc
    2 * X / r <= 2 * X / (T / 2) :=
      div_le_div_of_nonneg_left (a := 2 * X) (b := r) (c := T / 2)
        (by positivity) (by positivity) hCut
    _ = 4 * X / T := by ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.RpowDenominatorScale -/
section
namespace BombieriVinogradov.RealAnalysis
theorem rpow_mul_div_le_div {L X u v w : Real}
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : u + w <= v) :
    L ^ u * (X / L ^ v) <= X / L ^ w := by
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hVPos : 0 < L ^ v := Real.rpow_pos_of_pos hLPos v
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hVNe : Ne (L ^ v) 0 := ne_of_gt hVPos
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hProduct : (L ^ u * (X / L ^ v)) * L ^ w <= X := by
    calc
      (L ^ u * (X / L ^ v)) * L ^ w = X * L ^ (u + w) / L ^ v := by
        rw [Real.rpow_add hLPos u w]
        ring
      _ <= X * L ^ v / L ^ v :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hDegree) hX)
          hVPos.le
      _ = X := by field_simp
  calc
    L ^ u * (X / L ^ v) = (L ^ u * (X / L ^ v)) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le
theorem pow_mul_div_le_div {L X v w : Real} (n : Nat)
    (hL : 1 <= L) (hX : 0 <= X) (hDegree : (n : Real) + w <= v) :
    L ^ n * (X / L ^ v) <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_div_le_div (L := L) (X := X) (u := (n : Real)) (v := v) (w := w)
      hL hX hDegree)
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.Normalization.InverseTerm -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem normalized_inverse_term {X A C : Real} {R Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hR : (Real.log X) ^ (A + 8) / 2 <= (R : Real)) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
      32 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hLogPos : 0 < Real.log X := by linarith
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hInverse := RealAnalysis.two_mul_div_le_of_half_le
    (T := (Real.log X) ^ (A + 8)) (r := (R : Real)) (X := X)
    (Real.rpow_pos_of_pos hLogPos (A + 8)) hR hXPos.le
  have hDenominator := RealAnalysis.pow_mul_div_le_div
    (L := Real.log X) (X := X) (v := A + 8) (w := A + 2) 3
    hLogOne hXPos.le (show (3 : Real) + (A + 2) <= A + 8 by linarith)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (4 * X / (Real.log X) ^ (A + 8)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hInverse
        (by positivity) (by positivity)
    _ = 32 * C * ((Real.log X) ^ 3 * (X / (Real.log X) ^ (A + 8))) := by ring
    _ <= 32 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hDenominator (by positivity)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.RpowSavingTransfer -/
section
namespace BombieriVinogradov.RealAnalysis
theorem rpow_mul_rpow_le_div_of_saving {X L b t delta w p : Real}
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + p <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  have hXPos : 0 < X := zero_lt_one.trans_le hX
  have hLPos : 0 < L := zero_lt_one.trans_le hL
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hLPos w
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hLogDegree : L ^ (w + p) <= X ^ delta :=
    (Real.rpow_le_rpow_of_exponent_le hL hDegree).trans hLog
  have hProduct : (X ^ t * L ^ p) * L ^ w <= X := by
    calc
      (X ^ t * L ^ p) * L ^ w = X ^ t * L ^ (w + p) := by
        rw [Real.rpow_add hLPos w p]
        ring
      _ <= X ^ t * X ^ delta :=
        mul_le_mul_of_nonneg_left hLogDegree (Real.rpow_nonneg hXPos.le t)
      _ = X ^ (t + delta) := (Real.rpow_add hXPos t delta).symm
      _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hGap
      _ = X := Real.rpow_one X
  calc
    X ^ t * L ^ p = (X ^ t * L ^ p) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le
theorem rpow_mul_pow_le_div_of_saving {X L b t delta w : Real} (p : Nat)
    (hX : 1 <= X) (hL : 1 <= L) (hLog : L ^ b <= X ^ delta)
    (hDegree : w + (p : Real) <= b) (hGap : t + delta <= 1) :
    X ^ t * L ^ p <= X / L ^ w := by
  simpa only [Real.rpow_natCast] using
    (rpow_mul_rpow_le_div_of_saving (X := X) (L := L) (b := b) (t := t)
      (delta := delta) (w := w) (p := (p : Real)) hX hL hLog hDegree hGap)
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.Normalization.MixedTerm -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem normalized_mixed_term {X A C delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta) (hDelta : delta <= 1 / 6) :
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      24 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hQLogNonneg : 0 <= Real.log (Q : Real) := hRange.2.1
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (5 / 6 : Real))
    (delta := delta) (w := A + 2) 4 hXOne hLogOne hSaving
    (show (A + 2) + (4 : Real) <= A + 8 by linarith) (by linarith)
  have hLinear : X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) <=
      X ^ (5 / 6 : Real) * (3 * Real.log X) :=
    mul_le_mul_of_nonneg_left hEnvelope.2.2 (Real.rpow_nonneg hXPos.le (5 / 6))
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) *
        (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) <=
      (C * (8 * (Real.log X) ^ 3)) * (X ^ (5 / 6 : Real) * (3 * Real.log X)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hLinear
        (by positivity) (by positivity)
    _ = 24 * C * (X ^ (5 / 6 : Real) * (Real.log X) ^ 4) := by ring
    _ <= 24 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.Normalization.RootTerm -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem normalized_root_term {X A C theta delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hQ : 1 <= Q) (hQX : (Q : Real) <= X) (hPowerQ : (Q : Real) <= X ^ theta)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta)
    (hGap : theta + delta <= 1 / 2) :
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
      16 * C * (X / (Real.log X) ^ (A + 2)) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := RealAnalysis.conductor_log_envelopes hX hQ hQX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := (1 / 2 : Real) + theta)
    (delta := delta) (w := A + 2) 3 hXOne hLogOne hSaving
    (show (A + 2) + (3 : Real) <= A + 8 by linarith) (by linarith)
  have hRoot : 2 * X ^ (1 / 2 : Real) * (Q : Real) <=
      2 * X ^ (1 / 2 : Real) * X ^ theta :=
    mul_le_mul_of_nonneg_left hPowerQ (by positivity)
  calc
    (C * Real.log (X * (Q : Real)) ^ 3) * (2 * X ^ (1 / 2 : Real) * (Q : Real)) <=
        (C * (8 * (Real.log X) ^ 3)) * (2 * X ^ (1 / 2 : Real) * X ^ theta) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEnvelope.1 hC) hRoot
        (by positivity) (by positivity)
    _ = 16 * C * (X ^ ((1 / 2 : Real) + theta) * (Real.log X) ^ 3) := by
      rw [Real.rpow_add hXPos (1 / 2) theta]
      ring
    _ <= 16 * C * (X / (Real.log X) ^ (A + 2)) :=
      mul_le_mul_of_nonneg_left hPower (by positivity)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.RpowDecayTransfer -/
section
namespace BombieriVinogradov.RealAnalysis
theorem cutoff_mul_mul_le_div_of_decay {L X E r B w : Real}
    (hL : 0 < L) (hX : 0 <= X) (hE : 0 <= E) (hR : r <= L ^ B)
    (hDecay : L ^ (B + w) * E <= 1) :
    r * X * E <= X / L ^ w := by
  have hWPos : 0 < L ^ w := Real.rpow_pos_of_pos hL w
  have hWNe : Ne (L ^ w) 0 := ne_of_gt hWPos
  have hScalar : r * L ^ w * E <= 1 := by
    calc
      r * L ^ w * E <= L ^ B * L ^ w * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR hWPos.le) hE
      _ = L ^ (B + w) * E := by rw [Real.rpow_add hL B w]
      _ <= 1 := hDecay
  have hProduct : (r * X * E) * L ^ w <= X := by
    calc
      (r * X * E) * L ^ w = X * (r * L ^ w * E) := by ring
      _ <= X * 1 := mul_le_mul_of_nonneg_left hScalar hX
      _ = X := by ring
  calc
    r * X * E = (r * X * E) * L ^ w / L ^ w := by field_simp
    _ <= X / L ^ w := div_le_div_of_nonneg_right hProduct hWPos.le
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.Normalization.SmallTerm -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem normalized_small_term {X A C a : Real} {R : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C)
    (hR : (R : Real) <= (Real.log X) ^ (A + 8))
    (hDecay : (Real.log X) ^ ((A + 8) + (A + 2)) *
      Real.exp (-(a * Real.sqrt (Real.log X))) <= 1) :
    C * ((R : Real) * X * Real.exp (-(a * Real.sqrt (Real.log X)))) <=
      C * (X / (Real.log X) ^ (A + 2)) := by
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogPos : 0 < Real.log X := by linarith
  exact mul_le_mul_of_nonneg_left
    (RealAnalysis.cutoff_mul_mul_le_div_of_decay
      (L := Real.log X) (X := X) (E := Real.exp (-(a * Real.sqrt (Real.log X))))
      (r := (R : Real)) (B := A + 8) (w := A + 2)
      hLogPos hXPos.le (Real.exp_pos _).le hR hDecay) hC
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.NormalizedMean -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem primitive_conductor_mean_normalized (hInput : TailBalancedZero.Inputs) :
    exists a Cv : Real, And (0 < a) (And (0 < Cv)
      (forall A : Real, 1 <= A -> exists Cs : Real, And (0 < Cs)
        (forall {X theta delta : Real}, Real.exp (4 : Real) <= X ->
          delta <= 1 / 6 -> theta + delta <= 1 / 2 ->
          (Real.log X) ^ (A + 8) <= X ^ delta ->
          (Real.log X) ^ ((A + 8) + (A + 2)) *
            Real.exp (-(a * Real.sqrt (Real.log X))) <= 1 ->
          forall Q : Nat, 1 <= Q -> (Q : Real) <= X -> (Q : Real) <= X ^ theta ->
            primitiveConductorMean X Q <= (Cs + 72 * Cv) *
              (X / (Real.log X) ^ (A + 2))))) := by
  choose a Cv ha hCv hSplit using (primitive_conductor_mean_split hInput)
  refine Exists.intro a (Exists.intro Cv (And.intro ha (And.intro hCv ?_)))
  intro A hA
  have hB : 0 < A + 8 := by linarith
  choose Cs hCs hBound using hSplit (A + 8) hB
  refine Exists.intro Cs (And.intro hCs ?_)
  intro X theta delta hX hDelta hGap hSaving hDecay Q hQ hQX hPowerQ
  let R : Nat := Nat.floor ((Real.log X) ^ (A + 8))
  have hCut := RealAnalysis.polylog_floor_cutoff_bounds (X := X) (B := A + 8)
    hX (by linarith)
  have hInitial := hBound (X := X) hX R Q hCut.1 hCut.2.1 hQ
  have hSmall := normalized_small_term (X := X) (A := A) (C := Cs) (a := a)
    (R := R) hX hCs.le hCut.2.1 hDecay
  have hInverse := normalized_inverse_term (X := X) (A := A) (C := Cv)
    (R := R) (Q := Q) hX hCv.le hQ hQX hCut.2.2
  have hMixed := normalized_mixed_term (X := X) (A := A) (C := Cv)
    (delta := delta) (Q := Q) hX hCv.le hQ hQX hSaving hDelta
  have hRoot := normalized_root_term (X := X) (A := A) (C := Cv)
    (theta := theta) (delta := delta) (Q := Q) hX hCv.le hQ hQX hPowerQ hSaving hGap
  calc
    primitiveConductorMean X Q <=
        Cs * ((R : Real) * X * Real.exp (-(a * Real.sqrt (Real.log X)))) +
          (Cv * Real.log (X * (Q : Real)) ^ 3) *
            (2 * X / (R : Real) + X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real)) +
              2 * X ^ (1 / 2 : Real) * (Q : Real)) := hInitial
    _ = Cs * ((R : Real) * X * Real.exp (-(a * Real.sqrt (Real.log X)))) +
        ((Cv * Real.log (X * (Q : Real)) ^ 3) * (2 * X / (R : Real)) +
          (Cv * Real.log (X * (Q : Real)) ^ 3) *
            (X ^ (5 / 6 : Real) * (2 + Real.log (Q : Real))) +
          (Cv * Real.log (X * (Q : Real)) ^ 3) *
            (2 * X ^ (1 / 2 : Real) * (Q : Real))) := by ring
    _ <= Cs * (X / (Real.log X) ^ (A + 2)) +
        (32 * Cv * (X / (Real.log X) ^ (A + 2)) +
          24 * Cv * (X / (Real.log X) ^ (A + 2)) +
          16 * Cv * (X / (Real.log X) ^ (A + 2))) :=
      add_le_add hSmall (add_le_add (add_le_add hInverse hMixed) hRoot)
    _ = (Cs + 72 * Cv) * (X / (Real.log X) ^ (A + 2)) := by ring
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.DivisorHyperbolaPairs -/
section
namespace BombieriVinogradov
theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)
theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := Finset.mem_sigma.mp hp
  have hRange := Finset.mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.DivisorSumComparison -/
section
namespace BombieriVinogradov
theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (Finset.Icc 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (Finset.Icc 1 Q : Set Nat) a ->
      (Finset.Icc 1 Q : Set Nat) b -> 0 <= g a b) :
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      Finset.sum_le_sum (fun p hp =>
        hBound p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (Finset.sum_image (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => g z.1 z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (Finset.mem_product.mp hz).1
          (Finset.mem_product.mp hz).2)
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.DivisorReciprocal -/
section
namespace BombieriVinogradov
theorem one_div_nat_eq_divisor_reciprocal_product {n d : Nat} (hd : Dvd.dvd d n) :
    1 / (n : Real) = 1 / (d : Real) * (1 / ((n / d : Nat) : Real)) := by
  rw [one_div_mul_one_div, <- Nat.cast_mul, Nat.mul_div_cancel' hd]
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.DivisorHarmonicBound -/
section
namespace BombieriVinogradov
theorem sum_divisor_card_div_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  have hExpand :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := by
    rw [Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
      (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real))]
    apply Finset.sum_congr rfl
    intro n _hn
    change (n.divisors.card : Real) / (n : Real) =
      Finset.sum n.divisors (fun _ => 1 / (n : Real))
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hSubset : forall z : Prod Nat Nat,
      ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)) :
          Set (Prod Nat Nat)) z ->
      ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat)) z := by
    intro z hz
    have hData := Finset.mem_image.mp hz
    rw [<- hData.choose_spec.2]
    exact divisorSigma_pair_mem_product hData.choose hData.choose_spec.1
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => 1 / (p.1 : Real)) := hExpand
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
          (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) := by
      rw [Finset.sum_image (divisorSigma_pair_inj Q)]
      apply Finset.sum_congr rfl
      intro p hp
      exact one_div_nat_eq_divisor_reciprocal_product
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => 1 / (z.1 : Real) * (1 / (z.2 : Real))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ =>
        mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg z.1))
          (one_div_nonneg.mpr (Nat.cast_nonneg z.2)))
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q)
        (fun b => 1 / (a : Real) * (1 / (b : Real)))) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun z : Prod Nat Nat => 1 / (z.1 : Real) * (1 / (z.2 : Real)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
      rw [<- Finset.sum_mul_sum]
      ring
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.TotientDivisorBound -/
section
namespace BombieriVinogradov
theorem le_totient_mul_card_divisors {n : Nat} (hn : 0 < n) :
    n <= n.totient * n.divisors.card := by
  calc
    n = Finset.sum n.divisors Nat.totient := (Nat.sum_totient n).symm
    _ <= Finset.sum n.divisors (fun _ => n.totient) :=
      Finset.sum_le_sum (fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = n.totient * n.divisors.card := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.ReciprocalTotient -/
section
namespace BombieriVinogradov
theorem one_div_totient_le_divisor_card_div {n : Nat} (hn : 0 < n) :
    1 / (n.totient : Real) <= (n.divisors.card : Real) / (n : Real) := by
  have hnReal : (0 : Real) < (n : Real) := Nat.cast_pos.mpr hn
  have hPhi : (0 : Real) < (n.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hCast : (n : Real) <= ((n.totient * n.divisors.card : Nat) : Real) :=
    Nat.cast_le.mpr (le_totient_mul_card_divisors hn)
  rw [Nat.cast_mul] at hCast
  have hFirst := div_le_div_of_nonneg_right hCast hPhi.le
  have hCancel :
      ((n.totient : Real) * (n.divisors.card : Real)) / (n.totient : Real) =
        (n.divisors.card : Real) := by field_simp
  rw [hCancel] at hFirst
  have hSecond := div_le_div_of_nonneg_right hFirst hnReal.le
  have hNormalize :
      (n : Real) / (n.totient : Real) / (n : Real) = 1 / (n.totient : Real) := by field_simp
  rw [hNormalize] at hSecond
  exact hSecond
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.ReciprocalTotientSum -/
section
namespace BombieriVinogradov
theorem sum_one_div_totient_le_sum_one_div_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => (n.divisors.card : Real) / (n : Real)) :=
      Finset.sum_le_sum (fun n hn => one_div_totient_le_divisor_card_div
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1))
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_divisor_card_div_le_sum_one_div_sq Q
theorem sum_one_div_totient_le_one_add_log_sq (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
      (1 + Real.log (Q : Real)) ^ 2 := by
  have hUpper := RealAnalysis.sum_one_div_Icc_le_one_add_log Q
  have hNonneg : 0 <= Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) :=
    Finset.sum_nonneg (fun n _ => one_div_nonneg.mpr (Nat.cast_nonneg n))
  have hSquare :
      Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) :=
    (mul_le_mul_of_nonneg_right hUpper hNonneg).trans
      (mul_le_mul_of_nonneg_left hUpper (hNonneg.trans hUpper))
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real))) ^ 2 :=
      sum_one_div_totient_le_sum_one_div_sq Q
    _ = Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) *
        Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) := by ring
    _ <= (1 + Real.log (Q : Real)) * (1 + Real.log (Q : Real)) := hSquare
    _ = (1 + Real.log (Q : Real)) ^ 2 := by ring
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.TotientProductWeight -/
section
namespace BombieriVinogradov
theorem one_div_totient_mul_le_product {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    1 / ((a * b).totient : Real) <=
      1 / (a.totient : Real) * (1 / (b.totient : Real)) := by
  have hPositive : (0 : Real) < (a.totient : Real) * (b.totient : Real) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha))
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb))
  have hCast : ((a.totient * b.totient : Nat) : Real) <= ((a * b).totient : Real) :=
    Nat.cast_le.mpr (Nat.totient_super_multiplicative a b)
  rw [Nat.cast_mul] at hCast
  calc
    1 / ((a * b).totient : Real) <= 1 / ((a.totient : Real) * (b.totient : Real)) :=
      one_div_le_one_div_of_le hPositive hCast
    _ = 1 / (a.totient : Real) * (1 / (b.totient : Real)) :=
      (one_div_mul_one_div (a := (a.totient : Real)) (b := (b.totient : Real))).symm
theorem div_totient_le_divisor_quotient_weight {n d : Nat}
    (hn : 0 < n) (hd : Dvd.dvd d n) (hdPos : 0 < d) (w : Real) (hw : 0 <= w) :
    w / (n.totient : Real) <=
      w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by
  have hQuotientPos := Nat.div_pos (Nat.le_of_dvd hn hd) hdPos
  have hWeight := one_div_totient_mul_le_product hdPos hQuotientPos
  rw [Nat.mul_div_cancel' hd] at hWeight
  calc
    w / (n.totient : Real) = w * (1 / (n.totient : Real)) := by ring
    _ <= w * (1 / (d.totient : Real) * (1 / ((n / d).totient : Real))) :=
      mul_le_mul_of_nonneg_left hWeight hw
    _ = w / (d.totient : Real) * (1 / ((n / d).totient : Real)) := by ring
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.Nat.WeightedDivisorTotient -/
section
namespace BombieriVinogradov
theorem sum_weighted_divisors_div_totient_le_product (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) := by
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) =
        Finset.sum (Finset.Icc 1 Q)
          (fun n => Finset.sum n.divisors (fun d => F d / (n.totient : Real))) :=
      Finset.sum_congr rfl (fun n _ => Finset.sum_div n.divisors F (n.totient : Real))
    _ <= Finset.sum (Finset.Icc 1 Q) (fun d => Finset.sum (Finset.Icc 1 Q)
        (fun k => F d / (d.totient : Real) * (1 / (k.totient : Real)))) :=
      sum_divisors_le_sum_product Q
        (fun n d => F d / (n.totient : Real))
        (fun d k => F d / (d.totient : Real) * (1 / (k.totient : Real)))
        (fun n d hn hd => div_totient_le_divisor_quotient_weight
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hn).1)
          (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd) (F d) (hF d))
        (fun a b _ _ => mul_nonneg (div_nonneg (hF a) (Nat.cast_nonneg a.totient))
          (one_div_nonneg.mpr (Nat.cast_nonneg b.totient)))
    _ = (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      (Finset.sum_mul_sum (Finset.Icc 1 Q) (Finset.Icc 1 Q)
        (fun d => F d / (d.totient : Real)) (fun k => 1 / (k.totient : Real))).symm
theorem sum_weighted_divisors_div_totient_le_log_sq (Q : Nat) (F : Nat -> Real)
    (hF : forall n, 0 <= F n) :
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
      (1 + Real.log Q) ^ 2 *
        Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) := by
  have hNonneg : 0 <=
      Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
    Finset.sum_nonneg (fun d _ => div_nonneg (hF d) (Nat.cast_nonneg d.totient))
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun n => Finset.sum n.divisors F / (n.totient : Real)) <=
        (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
          Finset.sum (Finset.Icc 1 Q) (fun k => 1 / (k.totient : Real)) :=
      sum_weighted_divisors_div_totient_le_product Q F hF
    _ <= (Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real))) *
        (1 + Real.log Q) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_one_div_totient_le_one_add_log_sq Q) hNonneg
    _ = (1 + Real.log Q) ^ 2 *
        Finset.sum (Finset.Icc 1 Q) (fun d => F d / (d.totient : Real)) :=
      mul_comm _ _
end BombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.LogarithmicCorrectionSum -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_log_mul_log_div_log_two_le (Q : Nat) {X : Real} (hX : 1 <= X) :
    Finset.sum (Finset.Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
      (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hLogX : 0 <= Real.log X := Real.log_nonneg hX
  have hLogTwo : 0 <= Real.log (2 : Real) := Real.log_nonneg (by norm_num)
  calc
    Finset.sum (Finset.Icc 1 Q)
        (fun q => Real.log q * Real.log X / Real.log (2 : Real)) <=
        Finset.sum (Finset.Icc 1 Q)
          (fun _ => Real.log Q * Real.log X / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      have hCast : (q : Real) <= (Q : Real) :=
        Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2
      have hLog : Real.log q <= Real.log Q :=
        Real.log_le_log (Nat.cast_pos.mpr hqPos) hCast
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLog hLogX) hLogTwo
    _ = (Q : Real) * (Real.log Q * Real.log X / Real.log (2 : Real)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp
    _ = (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.ArithmeticFunction.WeightedMangoldtZero -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem psiGlobal_zero : psiGlobal 0 = 0 := by
  simp [psiGlobal]
theorem psiProgression_zero (N : Nat) (a : ZMod N) : psiProgression 0 N a = 0 := by
  simp [psiProgression]
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.LogarithmicEndpoint -/
section
namespace BombieriVinogradov.RealAnalysis
theorem log_mul_log_nat_le_of_le_floor {N y : Nat} {X : Real}
    (hX : 0 <= X) (hy : 0 < y) (hyX : y <= Nat.floor X) :
    Real.log N * Real.log y / Real.log (2 : Real) <=
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hLog := Real.log_le_log (Nat.cast_pos.mpr hy)
    ((Nat.cast_le.mpr hyX).trans (Nat.floor_le hX))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLog (Real.log_natCast_nonneg N))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le
theorem log_mul_log_div_log_two_nonneg (N : Nat) {X : Real} (hX : 1 <= X) :
    0 <= Real.log N * Real.log X / Real.log (2 : Real) :=
  div_nonneg (mul_nonneg (Real.log_natCast_nonneg N) (Real.log_nonneg hX))
    (Real.log_pos (by norm_num : (1 : Real) < 2)).le
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveLiftUniqueness -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem primitive_sigma_eq_of_lift_eq {d e N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (he : Dvd.dvd e N)
    (chi : _root_.DirichletCharacter Complex d) (psi : _root_.DirichletCharacter Complex e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : _root_.DirichletCharacter.changeLevel hd chi =
      _root_.DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) =
      Sigma.mk e psi := by
  have hConductor := congrArg
    (fun eta : _root_.DirichletCharacter Complex N => eta.conductor) h
  rw [_root_.DirichletCharacter.conductor_changeLevel,
    _root_.DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(_root_.DirichletCharacter.isPrimitive_def chi).mp hchi,
    (_root_.DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := _root_.DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl
theorem primitiveCharacter_sigma_changeLevel_eq {d N : Nat} [NeZero N]
    (hd : Dvd.dvd d N) (chi : _root_.DirichletCharacter Complex d)
    (hchi : chi.IsPrimitive) :
    (Sigma.mk (_root_.DirichletCharacter.changeLevel hd chi).conductor
      (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter :
        Sigma (fun q : Nat => _root_.DirichletCharacter Complex q)) = Sigma.mk d chi := by
  exact primitive_sigma_eq_of_lift_eq
    (_root_.DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (_root_.DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (_root_.DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.ConductorSumReindex -/
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem sum_nonprincipal_eq_sum_primitive_conductors {N : Nat} [NeZero N]
    (F : (q : Nat) -> _root_.DirichletCharacter Complex q -> Real) :
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => F chi.conductor chi.primitiveCharacter) =
    Finset.sum N.divisors (fun q =>
      Finset.sum ((LargeSieve.primitiveCharacters q).erase 1) (F q)) := by
  symm
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p hp => _root_.DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    ?mem ?inj ?surj ?weight
  case mem =>
    intro p hp
    have hChar := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    apply Finset.mem_erase.mpr
    exact And.intro
      (fun h => hChar ((_root_.DirichletCharacter.changeLevel_eq_one_iff _).mp h))
      (Finset.mem_univ _)
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2).2 h
  case surj =>
    intro chi hchi
    exact Exists.intro (Sigma.mk chi.conductor chi.primitiveCharacter)
      (Exists.intro (Finset.mem_sigma.mpr (And.intro
        (Nat.mem_divisors.mpr (And.intro chi.conductor_dvd_level (NeZero.ne N)))
        (Finset.mem_erase.mpr (And.intro
          (primitiveCharacter_ne_one_of_ne_one chi (Finset.mem_erase.mp hchi).1)
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            chi.primitiveCharacter_isPrimitive)))))) chi.changeLevel_primitiveCharacter)
  case weight =>
    intro p hp
    exact (congrArg (fun z : Sigma (fun q : Nat => _root_.DirichletCharacter Complex q) =>
      F z.1 z.2) (primitiveCharacter_sigma_changeLevel_eq
        (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).2).2)).symm
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveMangoldtBound -/
section
namespace BombieriVinogradov.VaughanMeanValue
theorem norm_psiCharacterSum_le_primitive_add_log_mul_log
    {N x : Nat} [NeZero N] (chi : _root_.DirichletCharacter Complex N) (hx : 0 < x) :
    norm (psiCharacterSum x N chi) <=
      norm (psiCharacterSum x chi.conductor chi.primitiveCharacter) +
        Real.log N * Real.log x / Real.log (2 : Real) := by
  exact (norm_le_norm_add_norm_sub' (psiCharacterSum x N chi)
    (psiCharacterSum x chi.conductor chi.primitiveCharacter)).trans
    (add_le_add (le_refl _) ((norm_psiCharacterSum_sub_primitive_le_mangoldt chi x).trans
      (nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx)))
end BombieriVinogradov.VaughanMeanValue
end
/- BombieriVinogradov.Helpers.RealAnalysis.FiniteAverageError -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_div_add_error_div_le_sum_div_add_error
    {I : Type} (s : Finset I) (f g : I -> Real) {B t : Real}
    (ht : 0 < t) (hCard : (s.card : Real) + 1 = t)
    (hfg : forall i : I, (s : Set I) i -> f i <= g i + B) :
    Finset.sum s f / t + B / t <= Finset.sum s g / t + B := by
  have hSum := Finset.sum_le_sum hfg
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSum
  have hDiv := div_le_div_of_nonneg_right hSum ht.le
  have hCancel : t * B / t = B := by field_simp
  calc
    Finset.sum s f / t + B / t <=
        (Finset.sum s g + (s.card : Real) * B) / t + B / t :=
      add_le_add hDiv (le_refl _)
    _ = Finset.sum s g / t + ((s.card : Real) + 1) * B / t := by ring
    _ = Finset.sum s g / t + B := by rw [hCard, hCancel]
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.ComplexAnalysis.WeightedMangoldtCast -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem ofReal_psiGlobal (x : Nat) :
    (psiGlobal x : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex)) := by
  rw [psiGlobal, Complex.ofReal_sum]
theorem ofReal_psiProgression (x N : Nat) (a : ZMod N) :
    (psiProgression x N a : Complex) =
      Finset.sum (Finset.Icc 1 x) (fun n =>
        if a = (n : ZMod N) then (ArithmeticFunction.vonMangoldt n : Complex) else 0) := by
  rw [psiProgression, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases h : a = (n : ZMod N)
  case pos => simp only [if_pos h]
  case neg => simp only [if_neg h, Complex.ofReal_zero]
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.DirichletCharacter.FiniteWeightedOrthogonality -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem sum_characters_weighted_eq_totient_mul_residue
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
      chi (Inv.inv (a : ZMod N)) *
        Finset.sum s (fun n => f n * chi (n : ZMod N))) =
      (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _hn
  calc
    Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
        chi (Inv.inv (a : ZMod N)) * (f n * chi (n : ZMod N))) =
        f n * Finset.sum Finset.univ (fun chi : _root_.DirichletCharacter Complex N =>
          chi (Inv.inv (a : ZMod N)) * chi (n : ZMod N)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro chi _hchi
      ring
    _ = f n * (if (a : ZMod N) = (n : ZMod N) then (N.totient : Complex) else 0) := by
      rw [_root_.DirichletCharacter.sum_char_inv_mul_char_eq (R := Complex) a.isUnit]
    _ = (N.totient : Complex) *
        (if (a : ZMod N) = (n : ZMod N) then f n else 0) := by
      by_cases h : (a : ZMod N) = (n : ZMod N)
      case pos => rw [if_pos h, if_pos h]; ring
      case neg => rw [if_neg h, if_neg h]; ring
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.FinitePrincipalSeparation -/
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem totient_mul_residue_eq_nonprincipal_add_principal
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    (N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) =
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) +
        Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) := by
  have hOne : (1 : _root_.DirichletCharacter Complex N)
      (Inv.inv (a : ZMod N)) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe (Inv.inv a)
  have hSplit := Finset.sum_erase_add
    (Finset.univ : Finset (_root_.DirichletCharacter Complex N))
    (fun chi => chi (Inv.inv (a : ZMod N)) *
      Finset.sum s (fun n => f n * chi (n : ZMod N)))
    (Finset.mem_univ (1 : _root_.DirichletCharacter Complex N))
  rw [hOne, one_mul, sum_characters_weighted_eq_totient_mul_residue] at hSplit
  exact hSplit.symm
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.FiniteResidueNormBound -/
section
open scoped Classical
namespace BombieriVinogradov.DirichletCharacter
theorem norm_totient_mul_residue_sub_sum_le
    {N : Nat} [NeZero N] (a : Units (ZMod N))
    (s : Finset Nat) (f : Nat -> Complex) :
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
      norm (Finset.sum s f - Finset.sum s (fun n => f n *
        (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := by
  have hRest :
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro chi _hchi
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (chi.norm_le_one (Inv.inv (a : ZMod N)))
  calc
    norm ((N.totient : Complex) *
        Finset.sum s (fun n => if (a : ZMod N) = (n : ZMod N) then f n else 0) -
          Finset.sum s f) =
      norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N))) -
        (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)))) := by
      rw [totient_mul_residue_eq_nonprincipal_add_principal]
      congr 1
      ring
    _ <= norm (Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => chi (Inv.inv (a : ZMod N)) *
          Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) := norm_sub_le _ _
    _ <= Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (Finset.sum s (fun n => f n * chi (n : ZMod N)))) +
        norm (Finset.sum s f - Finset.sum s (fun n => f n *
          (1 : _root_.DirichletCharacter Complex N) (n : ZMod N))) :=
      add_le_add hRest (le_refl _)
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrincipalValues -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem principal_natCast_eq_indicator (N n : Nat) :
    (1 : _root_.DirichletCharacter Complex N) (n : ZMod N) =
      if Nat.Coprime n N then 1 else 0 := by
  by_cases h : Nat.Coprime n N
  case pos =>
    rw [if_pos h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  case neg =>
    rw [if_neg h]
    exact (1 : _root_.DirichletCharacter Complex N).map_nonunit
      (fun hUnit => h ((ZMod.isUnit_iff_coprime n N).mp hUnit))
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrincipalSumDifference -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem sum_sub_principal_eq_sum_filter (N : Nat)
    (s : Finset Nat) (f : Nat -> Complex) :
    Finset.sum s f - Finset.sum s (fun n =>
      f n * (1 : _root_.DirichletCharacter Complex N) (n : ZMod N)) =
      Finset.sum (s.filter (fun n => Not (Nat.Coprime n N))) f := by
  rw [<- Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [principal_natCast_eq_indicator]
  by_cases h : Nat.Coprime n N
  case pos =>
    have hNot : Not (Not (Nat.Coprime n N)) := fun hBad => hBad h
    rw [if_pos h, if_neg hNot, mul_one, sub_self]
  case neg =>
    rw [if_neg h, if_pos h, mul_zero, sub_zero]
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.DirichletCharacter.PrincipalMangoldtBound -/
section
namespace BombieriVinogradov.DirichletCharacter
theorem norm_psiGlobal_sub_principal_le_log_mul_log
    {N x : Nat} [NeZero N] (hx : 0 < x) :
    norm ((WeightedBombieriVinogradov.psiGlobal x : Complex) -
      VaughanMeanValue.psiCharacterSum x N (1 : _root_.DirichletCharacter Complex N)) <=
        Real.log N * Real.log x / Real.log (2 : Real) := by
  rw [WeightedBombieriVinogradov.ofReal_psiGlobal, VaughanMeanValue.psiCharacterSum,
    sum_sub_principal_eq_sum_filter, <- Complex.ofReal_sum]
  rw [Complex.norm_of_nonneg
    (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
  exact nonCoprimeMangoldtSum_le_log_mul_log (NeZero.ne N) hx
end BombieriVinogradov.DirichletCharacter
end
/- BombieriVinogradov.Helpers.RealAnalysis.ScaleQuotientBound -/
section
namespace BombieriVinogradov.RealAnalysis
theorem abs_sub_div_le_of_abs_mul_sub_le {t p q B : Real}
    (ht : 0 < t) (h : abs (t * p - q) <= B) :
    abs (p - q / t) <= B / t := by
  have hId : t * (p - q / t) = t * p - q := by field_simp
  have hQuotient : t * (B / t) = B := by field_simp
  have hAbs : abs (t * p - q) = t * abs (p - q / t) := by
    rw [<- hId, abs_mul, abs_of_pos ht]
  have hScaled : t * abs (p - q / t) <= t * (B / t) := by
    rw [<- hAbs, hQuotient]
    exact h
  exact le_of_mul_le_mul_left hScaled ht
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.Pointwise -/
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem abs_psiProgression_sub_psiGlobal_div_totient_le
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
        (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) / (N.totient : Real) +
      Real.log N * Real.log x / ((N.totient : Real) * Real.log (2 : Real)) := by
  have hFinite := DirichletCharacter.norm_totient_mul_residue_sub_sum_le a
    (Finset.Icc 1 x) (fun n => (ArithmeticFunction.vonMangoldt n : Complex))
  rw [<- ofReal_psiProgression, <- ofReal_psiGlobal] at hFinite
  change norm ((N.totient : Complex) * (psiProgression x N (a : ZMod N) : Complex) -
      (psiGlobal x : Complex)) <=
    Finset.sum (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
      (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi)) +
    norm ((psiGlobal x : Complex) - VaughanMeanValue.psiCharacterSum x N
      (1 : _root_.DirichletCharacter Complex N)) at hFinite
  have hBound := hFinite.trans (add_le_add (le_refl _)
    (DirichletCharacter.norm_psiGlobal_sub_principal_le_log_mul_log hx))
  rw [<- Complex.ofReal_natCast N.totient, <- Complex.ofReal_mul,
    <- Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hBound
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hNormalized := RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le hTotient hBound
  simpa only [add_div, div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)]
    using hNormalized
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.PrimitivePointwise -/
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem abs_psiProgression_sub_psiGlobal_div_totient_le_primitive
    {N x : Nat} [NeZero N] (a : Units (ZMod N)) (hx : 0 < x) :
    abs (psiProgression x N (a : ZMod N) - psiGlobal x / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => norm (VaughanMeanValue.psiCharacterSum x d chi))) / (N.totient : Real) +
      Real.log N * Real.log x / Real.log (2 : Real) := by
  have hCard :
      ((Finset.univ.erase (1 : _root_.DirichletCharacter Complex N)).card : Real) + 1 =
        (N.totient : Real) := by
    have hCast := congrArg (fun m : Nat => (m : Real))
      (DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := N))
    simpa only [Nat.cast_add, Nat.cast_one] using hCast
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hAverage := RealAnalysis.sum_div_add_error_div_le_sum_div_add_error
    (Finset.univ.erase (1 : _root_.DirichletCharacter Complex N))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x N chi))
    (fun chi => norm (VaughanMeanValue.psiCharacterSum x chi.conductor chi.primitiveCharacter))
    hTotient hCard
    (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_primitive_add_log_mul_log chi hx)
  simp only [div_div, mul_comm (Real.log (2 : Real)) (N.totient : Real)] at hAverage
  have hCombined := (abs_psiProgression_sub_psiGlobal_div_totient_le a hx).trans hAverage
  rw [DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors (N := N)
    (fun d chi => norm (VaughanMeanValue.psiCharacterSum x d chi))] at hCombined
  exact hCombined
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.MaximalPointwise -/
section
open scoped Classical
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
    {X : Real} {N y : Nat} [NeZero N] (a : Units (ZMod N))
    (hX : 2 <= X) (hy : y <= Nat.floor X) :
    abs (psiProgression y N (a : ZMod N) - psiGlobal y / (N.totient : Real)) <=
      Finset.sum N.divisors (fun d =>
        Finset.sum ((LargeSieve.primitiveCharacters d).erase 1)
          (fun chi => VaughanMeanValue.maximalPsiNorm X chi)) / (N.totient : Real) +
      Real.log N * Real.log X / Real.log (2 : Real) := by
  have hX0 : 0 <= X := by linarith
  have hX1 : 1 <= X := by linarith
  have hTotient : (0 : Real) < (N.totient : Real) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  by_cases hZero : y = 0
  case pos =>
    subst y
    rw [psiProgression_zero, psiGlobal_zero, zero_div, sub_zero, abs_zero]
    exact add_nonneg (div_nonneg
      (Finset.sum_nonneg (fun d _ => Finset.sum_nonneg
        (fun chi _ => VaughanMeanValue.maximalPsiNorm_nonneg X chi))) hTotient.le)
      (RealAnalysis.log_mul_log_div_log_two_nonneg N hX1)
  case neg =>
    apply (abs_psiProgression_sub_psiGlobal_div_totient_le_primitive a
      (Nat.pos_of_ne_zero hZero)).trans
    exact add_le_add (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun d _ => Finset.sum_le_sum
        (fun chi _ => VaughanMeanValue.norm_psiCharacterSum_le_maximalPsiNorm chi hy)))
      hTotient.le) (RealAnalysis.log_mul_log_nat_le_of_le_floor hX0
        (Nat.pos_of_ne_zero hZero) hy)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.Maximal -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem maximalWeightedDiscrepancy_le_primitive
    {X : Real} {N : Nat} [NeZero N] (hX : 2 <= X) :
    maximalWeightedDiscrepancy X N <=
      Finset.sum N.divisors (nonprincipalPrimitiveMaximalSum X) / (N.totient : Real) +
        Real.log N * Real.log X / Real.log (2 : Real) := by
  unfold maximalWeightedDiscrepancy
  exact ciSup_le (fun a => ciSup_le (fun y =>
    abs_psiProgression_sub_psiGlobal_div_totient_le_maximal_primitive
      a hX (Nat.le_of_lt_succ y.isLt)))
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.Mean -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem averageWeightedDiscrepancy_le_primitiveConductorMean
    (Q : Nat) {X : Real} (hX : 2 <= X) :
    averageWeightedDiscrepancy X Q <=
      (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) := by
  have hX1 : 1 <= X := by linarith
  unfold averageWeightedDiscrepancy
  calc
    Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X) <=
        Finset.sum (Finset.Icc 1 Q) (fun q =>
          Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) / (q.totient : Real) +
            Real.log q * Real.log X / Real.log (2 : Real)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqPos : 0 < q :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
      let : NeZero q := NeZero.mk (Nat.ne_of_gt hqPos)
      exact maximalWeightedDiscrepancy_le_primitive hX
    _ = Finset.sum (Finset.Icc 1 Q)
          (fun q => Finset.sum q.divisors (nonprincipalPrimitiveMaximalSum X) /
            (q.totient : Real)) +
        Finset.sum (Finset.Icc 1 Q)
          (fun q => Real.log q * Real.log X / Real.log (2 : Real)) :=
      Finset.sum_add_distrib
    _ <= (1 + Real.log Q) ^ 2 * primitiveConductorMean X Q +
        (Q : Real) * Real.log Q * Real.log X / Real.log (2 : Real) :=
      add_le_add
        (sum_weighted_divisors_div_totient_le_log_sq Q
          (nonprincipalPrimitiveMaximalSum X) (nonprincipalPrimitiveMaximalSum_nonneg X))
        (RealAnalysis.sum_log_mul_log_div_log_two_le Q (X := X) hX1)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.Normalization.CorrectionTerm -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem normalized_correction_term {X A theta delta : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hQ : 1 <= Q) (hQX : (Q : Real) <= X)
    (hPowerQ : (Q : Real) <= X ^ theta)
    (hSaving : (Real.log X) ^ (A + 8) <= X ^ delta) (hGap : theta + delta <= 1) :
    (Q : Real) * Real.log (Q : Real) * Real.log X / Real.log (2 : Real) <=
      (1 / Real.log (2 : Real)) * (X / (Real.log X) ^ A) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hLogPos : 0 < Real.log X := by linarith
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by linarith)
  have hPower := RealAnalysis.rpow_mul_pow_le_div_of_saving
    (X := X) (L := Real.log X) (b := A + 8) (t := theta)
    (delta := delta) (w := A) 2 hXOne hLogOne hSaving
    (show A + (2 : Real) <= A + 8 by linarith) hGap
  have hNumerator : (Q : Real) * Real.log (Q : Real) * Real.log X <=
      X ^ theta * (Real.log X) ^ 2 := by
    calc
      (Q : Real) * Real.log (Q : Real) * Real.log X <=
          (X ^ theta * Real.log X) * Real.log X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hPowerQ hRange.2.2.1 hRange.2.1
            (Real.rpow_nonneg hXPos.le theta)) hLogPos.le
      _ = X ^ theta * (Real.log X) ^ 2 := by ring
  calc
    (Q : Real) * Real.log (Q : Real) * Real.log X / Real.log (2 : Real) <=
        (X ^ theta * (Real.log X) ^ 2) / Real.log (2 : Real) :=
      div_le_div_of_nonneg_right hNumerator hLogTwo.le
    _ <= (X / (Real.log X) ^ A) / Real.log (2 : Real) :=
      div_le_div_of_nonneg_right hPower hLogTwo.le
    _ = (1 / Real.log (2 : Real)) * (X / (Real.log X) ^ A) := by ring
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.Normalization.LiftingTerm -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem normalized_lifting_term {X A C M : Real} {Q : Nat}
    (hX : Real.exp (4 : Real) <= X) (hC : 0 <= C) (hQ : 1 <= Q)
    (hQX : (Q : Real) <= X) (hM : M <= C * (X / (Real.log X) ^ (A + 2))) :
    (1 + Real.log (Q : Real)) ^ 2 * M <= 4 * C * (X / (Real.log X) ^ A) := by
  have hRange := RealAnalysis.conductor_log_range hX hQ hQX
  have hLogOne : 1 <= Real.log X := by linarith [hRange.1]
  have hLogPos : 0 < Real.log X := by linarith
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hEnvelope := (RealAnalysis.conductor_log_envelopes hX hQ hQX).2.1
  have hDenominator := RealAnalysis.pow_mul_div_le_div
    (L := Real.log X) (X := X) (v := A + 2) (w := A) 2
    hLogOne hXPos.le (show (2 : Real) + A <= A + 2 by linarith)
  calc
    (1 + Real.log (Q : Real)) ^ 2 * M <=
        (1 + Real.log (Q : Real)) ^ 2 * (C * (X / (Real.log X) ^ (A + 2))) :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    _ <= (4 * (Real.log X) ^ 2) * (C * (X / (Real.log X) ^ (A + 2))) :=
      mul_le_mul_of_nonneg_right hEnvelope (by positivity)
    _ = 4 * C * ((Real.log X) ^ 2 * (X / (Real.log X) ^ (A + 2))) := by ring
    _ <= 4 * C * (X / (Real.log X) ^ A) :=
      mul_le_mul_of_nonneg_left hDenominator (by positivity)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.NormalizedDiscrepancy -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem weighted_discrepancy_normalized (hInput : TailBalancedZero.Inputs) :
    exists a : Real, And (0 < a)
      (forall A : Real, 1 <= A -> exists C : Real, And (0 < C)
        (forall {X theta delta : Real}, Real.exp (4 : Real) <= X ->
          delta <= 1 / 6 -> theta + delta <= 1 / 2 ->
          (Real.log X) ^ (A + 8) <= X ^ delta ->
          (Real.log X) ^ ((A + 8) + (A + 2)) *
            Real.exp (-(a * Real.sqrt (Real.log X))) <= 1 ->
          forall Q : Nat, 1 <= Q -> (Q : Real) <= X -> (Q : Real) <= X ^ theta ->
            averageWeightedDiscrepancy X Q <= C * (X / (Real.log X) ^ A))) := by
  choose a Cv ha hCv hMean using (primitive_conductor_mean_normalized hInput)
  refine Exists.intro a (And.intro ha ?_)
  intro A hA
  choose Cs hCs hPrimitive using hMean A hA
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by linarith)
  refine Exists.intro (4 * Cs + 288 * Cv + 1 / Real.log (2 : Real))
    (And.intro (by positivity) ?_)
  intro X theta delta hX hDelta hGap hSaving hDecay Q hQ hQX hPowerQ
  have hExp := Real.add_one_le_exp (4 : Real)
  have hXTwo : 2 <= X := by linarith
  have hPrimitiveBound := hPrimitive (X := X) (theta := theta) (delta := delta)
    hX hDelta hGap hSaving hDecay Q hQ hQX hPowerQ
  have hLifting := normalized_lifting_term (X := X) (A := A)
    (C := Cs + 72 * Cv) (M := primitiveConductorMean X Q) (Q := Q)
    hX (by positivity) hQ hQX hPrimitiveBound
  have hCorrection := normalized_correction_term (X := X) (A := A)
    (theta := theta) (delta := delta) (Q := Q)
    hX hQ hQX hPowerQ hSaving (by linarith)
  calc
    averageWeightedDiscrepancy X Q <=
        (1 + Real.log (Q : Real)) ^ 2 * primitiveConductorMean X Q +
          (Q : Real) * Real.log (Q : Real) * Real.log X / Real.log (2 : Real) :=
      averageWeightedDiscrepancy_le_primitiveConductorMean Q hXTwo
    _ <= 4 * (Cs + 72 * Cv) * (X / (Real.log X) ^ A) +
        (1 / Real.log (2 : Real)) * (X / (Real.log X) ^ A) :=
      add_le_add hLifting hCorrection
    _ = (4 * Cs + 288 * Cv + 1 / Real.log (2 : Real)) *
        (X / (Real.log X) ^ A) := by ring
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.HalfPowerGap -/
section
namespace BombieriVinogradov.RealAnalysis
theorem exists_bounded_half_power_gap {theta : Real} (hTheta : theta < 1 / 2) :
    exists delta : Real, And (0 < delta) (And (delta <= 1 / 6) (theta + delta <= 1 / 2)) := by
  have hPos : 0 < min (1 / 6 : Real) (1 / 2 - theta) :=
    lt_min (by linarith) (by linarith)
  have hCap := min_le_left (1 / 6 : Real) (1 / 2 - theta)
  have hGap := min_le_right (1 / 6 : Real) (1 / 2 - theta)
  exact Exists.intro (min (1 / 6 : Real) (1 / 2 - theta))
    (And.intro hPos (And.intro hCap (by linarith)))
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.LogarithmicAbsorption -/
section
namespace BombieriVinogradov.RealAnalysis
theorem eventually_log_rpow_le_rpow (b : Real) {delta : Real} (hDelta : 0 < delta) :
    Filter.Eventually (fun X : Real => (Real.log X) ^ b <= X ^ delta) Filter.atTop := by
  have hBound := (_root_.isLittleO_log_rpow_rpow_atTop b hDelta).def
    (show (0 : Real) < 1 from zero_lt_one)
  refine (hBound.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hX : 0 <= X := zero_le_one.trans h.2
  have hLog : 0 <= (Real.log X) ^ b := Real.rpow_nonneg (Real.log_nonneg h.2) b
  have hPower : 0 <= X ^ delta := Real.rpow_nonneg hX delta
  simpa only [Real.norm_of_nonneg hLog, Real.norm_of_nonneg hPower, one_mul] using h.1
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.PowerFloorCutoff -/
section
namespace BombieriVinogradov.RealAnalysis
theorem floor_rpow_le_self {X theta : Real} (hX : 1 <= X) (hTheta : theta <= 1) :
    (Nat.floor (X ^ theta) : Real) <= X := by
  calc
    (Nat.floor (X ^ theta) : Real) <= X ^ theta :=
      Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hX) theta)
    _ <= X ^ (1 : Real) := Real.rpow_le_rpow_of_exponent_le hX hTheta
    _ = X := Real.rpow_one X
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.SqrtRpow -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sqrt_rpow_twice {t : Real} (ht : 0 <= t) (b : Real) :
    (Real.sqrt t) ^ (2 * b) = t ^ b := by
  rw [Real.rpow_mul (Real.sqrt_nonneg t), Real.rpow_two, Real.sq_sqrt ht]
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Helpers.RealAnalysis.SqrtLogAbsorption -/
section
namespace BombieriVinogradov.RealAnalysis
theorem eventually_log_rpow_mul_exp_sqrt_le_one (b : Real) {a : Real} (ha : 0 < a) :
    Filter.Eventually
      (fun X : Real => (Real.log X) ^ b * Real.exp (-(a * Real.sqrt (Real.log X))) <= 1)
      Filter.atTop := by
  have hLimit := (_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * b) a ha).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hSmall := (tendsto_order.mp hLimit).2 (1 : Real) zero_lt_one
  refine (hSmall.and (Filter.eventually_ge_atTop (1 : Real))).mono ?_
  intro X h
  have hBound : (Real.sqrt (Real.log X)) ^ (2 * b) *
      Real.exp (-a * Real.sqrt (Real.log X)) < 1 := h.1
  rw [sqrt_rpow_twice (Real.log_nonneg h.2) b, neg_mul] at hBound
  exact hBound.le
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.Eventual -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem eventually_weighted_bombieri_vinogradov (hInput : TailBalancedZero.Inputs)
    (theta : Real) (hTheta : theta < 1 / 2) (A : Real) (hA : 1 <= A) :
    exists C : Real, And (0 < C)
      (Filter.Eventually (fun X : Real =>
        averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) <=
          C * (X / (Real.log X) ^ A)) Filter.atTop) := by
  choose a ha hNormalized using (weighted_discrepancy_normalized hInput)
  choose C hC hBound using hNormalized A hA
  choose delta hDeltaPos hDelta hGap using
    RealAnalysis.exists_bounded_half_power_gap hTheta
  refine Exists.intro C (And.intro hC ?_)
  have hSaving := RealAnalysis.eventually_log_rpow_le_rpow (A + 8) hDeltaPos
  have hDecay := RealAnalysis.eventually_log_rpow_mul_exp_sqrt_le_one
    ((A + 8) + (A + 2)) ha
  have hLarge := Filter.eventually_ge_atTop (Real.exp (4 : Real))
  refine (hSaving.and (hDecay.and hLarge)).mono ?_
  intro X h
  have hX : Real.exp (4 : Real) <= X := h.2.2
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hXOne : 1 <= X := (Real.one_le_exp (show (0 : Real) <= 4 by linarith)).trans hX
  have hLogFour : 4 <= Real.log X := (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogPos : 0 < Real.log X := by linarith
  let Q : Nat := Nat.floor (X ^ theta)
  change averageWeightedDiscrepancy X Q <= C * (X / (Real.log X) ^ A)
  by_cases hQ : Q = 0
  case pos =>
    have hEmpty : averageWeightedDiscrepancy X Q = 0 := by
      simp [averageWeightedDiscrepancy, hQ]
    rw [hEmpty]
    positivity
  case neg =>
    have hQOne : 1 <= Q := Nat.pos_of_ne_zero hQ
    have hQX : (Q : Real) <= X :=
      RealAnalysis.floor_rpow_le_self hXOne (by linarith)
    have hPowerQ : (Q : Real) <= X ^ theta :=
      Nat.floor_le (Real.rpow_nonneg hXPos.le theta)
    exact hBound (X := X) (theta := theta) (delta := delta)
      hX hDelta hGap h.1 h.2.1 Q hQOne hQX hPowerQ
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.EndpointMonotonicity -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem maximalWeightedDiscrepancy_nonneg (X : Real) (q : Nat) :
    0 <= maximalWeightedDiscrepancy X q := by
  unfold maximalWeightedDiscrepancy
  let F : Units (ZMod q) -> Real := fun a =>
    iSup (fun z : Fin (Nat.floor X + 1) =>
      abs (psiProgression z.val q (a : ZMod q) -
        psiGlobal z.val / (q.totient : Real)))
  change 0 <= iSup F
  let H : Fin (Nat.floor X + 1) -> Real := fun z =>
    abs (psiProgression z.val q (1 : ZMod q) -
      psiGlobal z.val / (q.totient : Real))
  let y : Fin (Nat.floor X + 1) := Fin.last (Nat.floor X)
  have hAbs : 0 <= H y := by
    dsimp [H]
    exact abs_nonneg _
  have hH : 0 <= iSup H :=
    hAbs.trans (le_ciSup (Set.finite_range H).bddAbove y)
  have hFH : F 1 = iSup H := by rfl
  calc
    0 <= iSup H := hH
    _ = F 1 := hFH.symm
    _ <= iSup F := le_ciSup (Set.finite_range F).bddAbove 1
theorem maximalWeightedDiscrepancy_mono {X M : Real} (q : Nat)
    (hFloor : Nat.floor X <= Nat.floor M) :
    maximalWeightedDiscrepancy X q <= maximalWeightedDiscrepancy M q := by
  unfold maximalWeightedDiscrepancy
  let F : Units (ZMod q) -> Real := fun a =>
    iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (psiProgression y.val q (a : ZMod q) -
        psiGlobal y.val / (q.totient : Real)))
  let G : Units (ZMod q) -> Real := fun a =>
    iSup (fun z : Fin (Nat.floor M + 1) =>
      abs (psiProgression z.val q (a : ZMod q) -
        psiGlobal z.val / (q.totient : Real)))
  change iSup F <= iSup G
  refine ciSup_le (fun a => ?_)
  have hInner : F a <= G a := by
    let H : Fin (Nat.floor M + 1) -> Real := fun z =>
      abs (psiProgression z.val q (a : ZMod q) -
        psiGlobal z.val / (q.totient : Real))
    change iSup (fun y : Fin (Nat.floor X + 1) =>
      abs (psiProgression y.val q (a : ZMod q) -
        psiGlobal y.val / (q.totient : Real))) <= iSup H
    refine ciSup_le (fun y => ?_)
    let z : Fin (Nat.floor M + 1) :=
      { val := y.val
        isLt := lt_of_lt_of_le y.isLt (Nat.add_le_add_right hFloor 1) }
    exact le_ciSup_of_le (Set.finite_range H).bddAbove z (le_refl _)
  exact hInner.trans (le_ciSup (Set.finite_range G).bddAbove a)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.AverageMonotonicity -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem averageWeightedDiscrepancy_mono {X M : Real} {Q N : Nat}
    (hFloor : Nat.floor X <= Nat.floor M) (hQN : Q <= N) :
    averageWeightedDiscrepancy X Q <= averageWeightedDiscrepancy M N := by
  unfold averageWeightedDiscrepancy
  have hEndpoint : Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy X) <=
      Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy M) := by
    apply Finset.sum_le_sum
    intro q hq
    exact maximalWeightedDiscrepancy_mono q hFloor
  have hCutoff : Finset.sum (Finset.Icc 1 Q) (maximalWeightedDiscrepancy M) <=
      Finset.sum (Finset.Icc 1 N) (maximalWeightedDiscrepancy M) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQN)
      (fun q hq hnot => maximalWeightedDiscrepancy_nonneg M q)
  exact hEndpoint.trans hCutoff
theorem averageWeightedDiscrepancy_nonneg (X : Real) (Q : Nat) :
    0 <= averageWeightedDiscrepancy X Q := by
  unfold averageWeightedDiscrepancy
  exact Finset.sum_nonneg (fun q hq => maximalWeightedDiscrepancy_nonneg X q)
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Proof.WeightedBombieriVinogradov.BoundedRescaling -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
theorem bounded_weighted_rescaling {X T A K : Real}
    (hX : 3 <= X) (hXT : X <= T) (hA : 1 <= A) (hK : 0 <= K) :
    K <= ((K + 1) * (Real.log T) ^ A) * (X / (Real.log X) ^ A) := by
  have hXPos : 0 < X := by linarith
  have hTPos : 0 < T := hXPos.trans_le hXT
  have hXOne : 1 <= X := by linarith
  have hLogXOne : 1 <= Real.log X := by
    have hLogThree : 1 <= Real.log (3 : Real) := by
      rw [Real.le_log_iff_exp_le (by linarith : (0 : Real) < 3)]
      exact Real.exp_one_lt_three.le
    exact hLogThree.trans (Real.log_le_log (by linarith) hX)
  have hLogOrder : Real.log X <= Real.log T := Real.log_le_log hXPos hXT
  have hPower : (Real.log X) ^ A <= (Real.log T) ^ A :=
    Real.rpow_le_rpow (by linarith) hLogOrder (by linarith)
  have hPowerPos : 0 < (Real.log X) ^ A :=
    Real.rpow_pos_of_pos (by linarith) A
  have hProduct : (Real.log X) ^ A <= (Real.log T) ^ A * X := by
    calc
      (Real.log X) ^ A = (Real.log X) ^ A * 1 := by ring
        _ <= (Real.log T) ^ A * X :=
        mul_le_mul hPower hXOne (by linarith) (Real.rpow_nonneg (by linarith) A)
  have hScale : 1 <= (Real.log T) ^ A * (X / (Real.log X) ^ A) := by
    apply le_of_mul_le_mul_right
    case a0 => exact hPowerPos
    case bc =>
      calc
        1 * (Real.log X) ^ A = (Real.log X) ^ A := by ring
        _ <= (Real.log T) ^ A * X := hProduct
        _ = ((Real.log T) ^ A * (X / (Real.log X) ^ A)) *
            (Real.log X) ^ A := by field_simp
  calc
    K <= K + 1 := by linarith
    _ = (K + 1) * 1 := by ring
    _ <= (K + 1) * ((Real.log T) ^ A * (X / (Real.log X) ^ A)) :=
      mul_le_mul_of_nonneg_left hScale (by linarith)
    _ = ((K + 1) * (Real.log T) ^ A) * (X / (Real.log X) ^ A) := by ring
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Assembly.WeightedBombieriVinogradov.Main -/
section
namespace BombieriVinogradov.WeightedBombieriVinogradov
section
theorem weighted_bombieri_vinogradov (hInput : TailBalancedZero.Inputs)
    (theta : Real) (hTheta : theta < 1 / 2) (A : Real) (hA : 1 <= A) :
    exists C : Real, And (0 < C) (forall {X : Real}, 3 <= X ->
      averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) <=
        C * (X / (Real.log X) ^ A)) := by
  choose Ce hCe hEventually using (eventually_weighted_bombieri_vinogradov hInput) theta hTheta A hA
  choose M hTail using (Filter.eventually_atTop.mp hEventually)
  let T : Real := max 3 M
  let K : Real := averageWeightedDiscrepancy T (Nat.floor T)
  let Cb : Real := (K + 1) * (Real.log T) ^ A
  have hMT : M <= T := le_max_right 3 M
  have hThreeT : 3 <= T := le_max_left 3 M
  have hTPos : 0 < T := by linarith
  have hK : 0 <= K := averageWeightedDiscrepancy_nonneg T (Nat.floor T)
  have hLogTPos : 0 < Real.log T := Real.log_pos (by linarith)
  have hCb : 0 < Cb := by
    dsimp [Cb]
    positivity
  refine Exists.intro (Ce + Cb) (And.intro (by positivity) ?_)
  intro X hX
  have hXPos : 0 < X := by linarith
  have hXOne : 1 <= X := by linarith
  have hLogXPos : 0 < Real.log X := Real.log_pos (by linarith)
  have hScaleNonneg : 0 <= X / (Real.log X) ^ A :=
    div_nonneg hXPos.le (Real.rpow_nonneg hLogXPos.le A)
  by_cases hLarge : T <= X
  case pos =>
    have hEvent := hTail X (hMT.trans hLarge)
    calc
      averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) <=
          Ce * (X / (Real.log X) ^ A) := hEvent
      _ <= (Ce + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
  case neg =>
    have hXT : X <= T := (lt_of_not_ge hLarge).le
    have hFloor : Nat.floor X <= Nat.floor T := Nat.floor_mono hXT
    have hPowerEndpoint : X ^ theta <= X := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (x := X) (y := theta) (z := (1 : Real))
          hXOne (by linarith))
    have hCutoff : Nat.floor (X ^ theta) <= Nat.floor T :=
      Nat.floor_mono (hPowerEndpoint.trans hXT)
    have hMono : averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) <= K := by
      dsimp [K]
      exact averageWeightedDiscrepancy_mono hFloor hCutoff
    have hBound : K <= Cb * (X / (Real.log X) ^ A) := by
      dsimp [Cb]
      exact bounded_weighted_rescaling hX hXT hA hK
    calc
      averageWeightedDiscrepancy X (Nat.floor (X ^ theta)) <=
          Cb * (X / (Real.log X) ^ A) := hMono.trans hBound
      _ <= (Ce + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
end
end BombieriVinogradov.WeightedBombieriVinogradov
end
/- BombieriVinogradov.Helpers.RealAnalysis.BoundedLogRescaling -/
section
namespace BombieriVinogradov.RealAnalysis
theorem bounded_log_rescaling {X T A K : Real}
    (hX : 3 <= X) (hXT : X <= T) (hA : 1 <= A) (hK : 0 <= K) :
    K <= ((K + 1) * (Real.log T) ^ A) *
      (X / (Real.log X) ^ A) := by
  have hXPos : 0 < X := by linarith
  have hTPos : 0 < T := hXPos.trans_le hXT
  have hXOne : 1 <= X := by linarith
  have hLogXOne : 1 <= Real.log X := by
    have hLogThree : 1 <= Real.log (3 : Real) := by
      rw [Real.le_log_iff_exp_le (by linarith : (0 : Real) < 3)]
      exact Real.exp_one_lt_three.le
    exact hLogThree.trans (Real.log_le_log (by linarith) hX)
  have hLogOrder : Real.log X <= Real.log T :=
    Real.log_le_log hXPos hXT
  have hPower : (Real.log X) ^ A <= (Real.log T) ^ A :=
    Real.rpow_le_rpow (by linarith) hLogOrder (by linarith)
  have hPowerPos : 0 < (Real.log X) ^ A :=
    Real.rpow_pos_of_pos (by linarith) A
  have hProduct :
      (Real.log X) ^ A <= (Real.log T) ^ A * X := by
    calc
      (Real.log X) ^ A = (Real.log X) ^ A * 1 := by ring
      _ <= (Real.log T) ^ A * X :=
        mul_le_mul hPower hXOne (by linarith)
          (Real.rpow_nonneg (by linarith) A)
  have hScale :
      1 <= (Real.log T) ^ A * (X / (Real.log X) ^ A) := by
    apply le_of_mul_le_mul_right
    case a0 => exact hPowerPos
    case bc =>
      calc
        1 * (Real.log X) ^ A = (Real.log X) ^ A := by ring
        _ <= (Real.log T) ^ A * X := hProduct
        _ = ((Real.log T) ^ A * (X / (Real.log X) ^ A)) *
            (Real.log X) ^ A := by field_simp
  calc
    K <= K + 1 := by linarith
    _ = (K + 1) * 1 := by ring
    _ <= (K + 1) *
        ((Real.log T) ^ A * (X / (Real.log X) ^ A)) :=
      mul_le_mul_of_nonneg_left hScale (by linarith)
    _ = ((K + 1) * (Real.log T) ^ A) *
        (X / (Real.log X) ^ A) := by ring
end BombieriVinogradov.RealAnalysis
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerEventual -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem eventually_primePowerMeanError
    (theta : Real) (hTheta : theta < 1 / 2) (A : Real) :
    Filter.Eventually (fun X : Real =>
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        4 * (X / (Real.log X) ^ A)) Filter.atTop := by
  let delta : Real := 1 / 2 - theta
  have hDelta : 0 < delta := by
    dsimp [delta]
    linarith
  have hSaving :=
    RealAnalysis.eventually_log_rpow_le_rpow (A + 1) hDelta
  have hLarge := Filter.eventually_ge_atTop (Real.exp (4 : Real))
  refine (hSaving.and hLarge).mono ?_
  intro X h
  have hX : Real.exp (4 : Real) <= X := h.2
  have hXPos : 0 < X := (Real.exp_pos (4 : Real)).trans_le hX
  have hXOne : 1 <= X :=
    (Real.one_le_exp (show (0 : Real) <= 4 by positivity)).trans hX
  have hLogFour : 4 <= Real.log X :=
    (Real.le_log_iff_exp_le hXPos).mpr hX
  have hLogOne : 1 <= Real.log X := by linarith
  have hCutoff : (Nat.floor (X ^ theta) : Real) <= X ^ theta :=
    Nat.floor_le (Real.rpow_nonneg hXPos.le theta)
  have hTransfer :
      X ^ (theta + 1 / 2) * (Real.log X) ^ (1 : Real) <=
        X / (Real.log X) ^ A :=
    RealAnalysis.rpow_mul_rpow_le_div_of_saving hXOne hLogOne h.1
      (by linarith) (by dsimp [delta]; linarith)
  calc
    (Nat.floor (X ^ theta) : Real) *
        (4 * Real.sqrt X * Real.log X) <=
      X ^ theta * (4 * Real.sqrt X * Real.log X) :=
        mul_le_mul_of_nonneg_right hCutoff (by positivity)
    _ = 4 * (X ^ (theta + 1 / 2) * (Real.log X) ^ (1 : Real)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_add hXPos theta (1 / 2),
        Real.rpow_one]
      ring
    _ <= 4 * (X / (Real.log X) ^ A) :=
      mul_le_mul_of_nonneg_left hTransfer (by positivity)
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Proof.PrimeCountingConversion.PrimePowerGlobal -/
section
namespace BombieriVinogradov.PrimeCountingConversion
theorem primePowerMeanError_global
    (theta : Real) (hTheta : theta < 1 / 2)
    (A : Real) (hA : 1 <= A) :
    exists C : Real, And (0 < C) (forall {X : Real}, 3 <= X ->
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        C * (X / (Real.log X) ^ A)) := by
  have hEventually := eventually_primePowerMeanError theta hTheta A
  choose M hTail using Filter.eventually_atTop.mp hEventually
  let T : Real := max 3 M
  let K : Real := T * (4 * Real.sqrt T * Real.log T)
  let Cb : Real := (K + 1) * (Real.log T) ^ A
  have hMT : M <= T := le_max_right 3 M
  have hThreeT : 3 <= T := le_max_left 3 M
  have hTPos : 0 < T := by linarith
  have hLogTPos : 0 < Real.log T := Real.log_pos (by linarith)
  have hK : 0 <= K := by
    dsimp [K]
    positivity
  have hCb : 0 < Cb := by
    dsimp [Cb]
    positivity
  refine Exists.intro (4 + Cb) (And.intro (by positivity) ?_)
  intro X hX
  have hXPos : 0 < X := by linarith
  have hXOne : 1 <= X := by linarith
  have hLogXPos : 0 < Real.log X := Real.log_pos (by linarith)
  have hScaleNonneg : 0 <= X / (Real.log X) ^ A :=
    div_nonneg hXPos.le (Real.rpow_nonneg hLogXPos.le A)
  by_cases hLarge : T <= X
  case pos =>
    have hEvent := hTail X (hMT.trans hLarge)
    calc
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        4 * (X / (Real.log X) ^ A) := hEvent
      _ <= (4 + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
  case neg =>
    have hXT : X <= T := (lt_of_not_ge hLarge).le
    have hThetaOne : theta <= 1 := by linarith
    have hCutoffX : (Nat.floor (X ^ theta) : Real) <= X :=
      RealAnalysis.floor_rpow_le_self hXOne hThetaOne
    have hCutoffT : (Nat.floor (X ^ theta) : Real) <= T :=
      hCutoffX.trans hXT
    have hLogOrder : Real.log X <= Real.log T :=
      Real.log_le_log hXPos hXT
    have hFourSqrt : 4 * Real.sqrt X <= 4 * Real.sqrt T :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXT) (by positivity)
    have hInner : 4 * Real.sqrt X * Real.log X <=
        4 * Real.sqrt T * Real.log T :=
      mul_le_mul hFourSqrt hLogOrder (Real.log_nonneg hXOne) (by positivity)
    have hBound : (Nat.floor (X ^ theta) : Real) *
        (4 * Real.sqrt X * Real.log X) <= K := by
      dsimp [K]
      exact mul_le_mul hCutoffT hInner (by positivity) (by linarith)
    have hRescale : K <= Cb * (X / (Real.log X) ^ A) := by
      simpa only [Cb] using
        (RealAnalysis.bounded_log_rescaling hX hXT hA hK)
    calc
      (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
        Cb * (X / (Real.log X) ^ A) := hBound.trans hRescale
      _ <= (4 + Cb) * (X / (Real.log X) ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) hScaleNonneg
end BombieriVinogradov.PrimeCountingConversion
end
/- BombieriVinogradov.Assembly.PrimeCountingConversion.Main -/
section
namespace BombieriVinogradov.PrimeCountingConversion
section
theorem weighted_to_prime_counting (hInput : TailBalancedZero.Inputs) : Statement := by
  rw [statement_iff_average]
  intro theta hTheta A hA
  choose Cw hCw hWeighted using
    (WeightedBombieriVinogradov.weighted_bombieri_vinogradov hInput)
      theta hTheta A hA
  choose Cp hCp hPrimePower using
    primePowerMeanError_global theta hTheta A hA
  have hLogTwo : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  let C : Real := (Cw + Cp) / Real.log (2 : Real)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine Exists.intro C (And.intro hC ?_)
  intro X hX
  have hWeightedX := hWeighted hX
  have hPrimePowerX := hPrimePower hX
  have hAverage :=
    averagePrimeDiscrepancy_le (theta := theta) hX
  have hNumerator :
      WeightedBombieriVinogradov.averageWeightedDiscrepancy X
          (Nat.floor (X ^ theta)) +
        (Nat.floor (X ^ theta) : Real) *
          (4 * Real.sqrt X * Real.log X) <=
      (Cw + Cp) * (X / (Real.log X) ^ A) := by
    calc
      WeightedBombieriVinogradov.averageWeightedDiscrepancy X
            (Nat.floor (X ^ theta)) +
          (Nat.floor (X ^ theta) : Real) *
            (4 * Real.sqrt X * Real.log X) <=
        Cw * (X / (Real.log X) ^ A) +
          Cp * (X / (Real.log X) ^ A) :=
            add_le_add hWeightedX hPrimePowerX
      _ = (Cw + Cp) * (X / (Real.log X) ^ A) := by ring
  calc
    averagePrimeDiscrepancy X theta <=
        (WeightedBombieriVinogradov.averageWeightedDiscrepancy X
            (Nat.floor (X ^ theta)) +
          (Nat.floor (X ^ theta) : Real) *
            (4 * Real.sqrt X * Real.log X)) /
              Real.log (2 : Real) := hAverage
    _ <= ((Cw + Cp) * (X / (Real.log X) ^ A)) /
        Real.log (2 : Real) :=
      div_le_div_of_nonneg_right hNumerator hLogTwo.le
    _ = C * X / (Real.log X) ^ A := by
      dsimp [C]
      ring
end
end BombieriVinogradov.PrimeCountingConversion
end
/- Solution -/
section
namespace BombieriVinogradov
section
theorem bombieriVinogradov (hInput : TailBalancedZero.Inputs) : TailSharedZero.BVStatement := by
  exact (PrimeCountingConversion.weighted_to_prime_counting hInput)
end
end BombieriVinogradov
end
/- TwinH2PrimeDistribution -/
section
open Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
private theorem residue_discrepancy_le {x : ℝ} {q : ℕ} (hq : 0 < q) (a : (ZMod q)ˣ) :
    BombieriVinogradov.primeDiscrepancy x q a ≤ BombieriVinogradov.maxPrimeDiscrepancy x q := by
  letI : NeZero q := ⟨hq.ne'⟩
  exact le_ciSup (Set.finite_range (BombieriVinogradov.primeDiscrepancy x q)).bddAbove a
private theorem residue_max_nonneg (x : ℝ) (q : ℕ) (hq : 0 < q) :
    0 ≤ BombieriVinogradov.maxPrimeDiscrepancy x q :=
  (abs_nonneg _).trans (residue_discrepancy_le hq 1)
section
theorem prime_residue_endpoint (hInput : TailBalancedZero.Inputs) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ x ^ (1/3 : ℝ) →
      ∀ a : (ZMod q)ˣ, BombieriVinogradov.primeDiscrepancy x q a ≤ C*x/(Real.log x)^A := by
  obtain ⟨C, hC, h⟩ := (BombieriVinogradov.statement_iff_average.mp
    (BombieriVinogradov.bombieriVinogradov hInput)) (1/3 : ℝ) (by norm_num) A hA
  refine ⟨C, hC, ?_⟩
  intro x hx q hq hbound a
  have hmem : q ∈ Icc (1:ℕ) ⌊x^(1/3 : ℝ)⌋₊ := Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hbound⟩
  calc
    _ ≤ BombieriVinogradov.maxPrimeDiscrepancy x q := residue_discrepancy_le hq a
    _ ≤ BombieriVinogradov.averagePrimeDiscrepancy x (1/3) := by
      apply Finset.single_le_sum _ hmem
      exact fun i hi => residue_max_nonneg x i (Finset.mem_Icc.mp hi).1
    _ ≤ _ := h x hx
end
end TwinH2.PrimeConditions
end
/- H2PAllModuli -/
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem five_sixths_le_log_quotient {x A : ℝ} (hx : 1 < x)
    (hlog : (Real.log x)^A ≤ x^(1/6 : ℝ)) :
    x^(5/6 : ℝ) ≤ x / (Real.log x)^A := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos hx) _
  apply (le_div_iff₀ hl).2
  calc
    x^(5/6 : ℝ) * (Real.log x)^A ≤ x^(5/6 : ℝ) * x^(1/6 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num
section
theorem centered_prime_endpoint_all_moduli (hInput : TailBalancedZero.Inputs) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 0 < q →
      ∀ r : ℕ, r.Coprime q →
      |centeredPrimeEndpoint x q r| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C, hC, hsmall⟩ := (prime_residue_endpoint hInput) hA
  refine ⟨C+4, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num : (0:ℝ)<1/6)] with x hx hlog
  intro q hq r hr
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos hx1) _
  have hpower := five_sixths_le_log_quotient hx1 hlog
  by_cases hqsmall : (q:ℝ) ≤ x^(1/3 : ℝ)
  · have hs := hsmall x hx q hq hqsmall (ZMod.unitOfCoprime r hr)
    rw [← ordinaryDefect_endpoint hx0.le hr] at hs
    have hqbound : (q:ℝ) ≤ x / (Real.log x)^A :=
      hqsmall.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans hpower)
    calc
      _ ≤ |ordinaryDefect (endpointPrimes x) q r| + q :=
        centeredPrimeEndpoint_le_ordinary hq
      _ ≤ C*x/(Real.log x)^A + x/(Real.log x)^A := add_le_add hs hqbound
      _ = (C+1)*x/(Real.log x)^A := by ring
      _ ≤ (C+4)*x/(Real.log x)^A :=
        div_le_div_of_nonneg_right (by nlinarith) hl.le
  · have hlarge : x^(1/3 : ℝ) ≤ (q:ℝ) := le_of_lt (lt_of_not_ge hqsmall)
    calc
      _ ≤ x/q + 1 + 2*x/Real.sqrt q := centeredPrimeEndpoint_trivial hx0.le hq
      _ ≤ 4*x^(5/6 : ℝ) := large_modulus_scalar hx1.le hq hlarge
      _ ≤ 4*(x/(Real.log x)^A) := mul_le_mul_of_nonneg_left hpower (by norm_num)
      _ ≤ (C+4)*(x/(Real.log x)^A) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (C+4)*x/(Real.log x)^A := by ring
end
section
theorem centered_prime_interval_all_moduli (hInput : TailBalancedZero.Inputs) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q : ℕ, 0 < q → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ shortPrimeInterval u v, classDefect q r p| ≤ C*T/(Real.log T)^A := by
  obtain ⟨C, hC, he⟩ := (centered_prime_endpoint_all_moduli hInput) hA
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 he
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max T₀ 3)] with T hT
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hpT : 0 < (Real.log T)^A := Real.rpow_pos_of_pos hlogT _
  have hscale (x : ℝ) (hx : T ≤ x) (hx2 : x ≤ 2*T) :
      C*x/(Real.log x)^A ≤ 2*C*T/(Real.log T)^A := by
    have hx0 : 0 ≤ x := hTpos.le.trans hx
    have hlogx : Real.log T ≤ Real.log x := Real.log_le_log hTpos hx
    have hpow : (Real.log T)^A ≤ (Real.log x)^A :=
      Real.rpow_le_rpow hlogT.le hlogx (by linarith)
    calc
      _ ≤ C*x/(Real.log T)^A :=
        div_le_div_of_nonneg_left (by positivity) hpT hpow
      _ ≤ C*(2*T)/(Real.log T)^A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hC.le) hpT.le
      _ = _ := by ring
  intro u v hTu huv hvT q hq r hr
  have hu := (hT₀ u (hT0.trans hTu) q hq r hr).trans (hscale u hTu (huv.trans hvT))
  have hv := (hT₀ v (hT0.trans (hTu.trans huv)) q hq r hr).trans
    (hscale v (hTu.trans huv) hvT)
  rw [centeredPrimeInterval_eq_sub huv]
  calc
    _ ≤ |centeredPrimeEndpoint v q r| + |centeredPrimeEndpoint u q r| := abs_sub _ _
    _ ≤ 2*C*T/(Real.log T)^A + 2*C*T/(Real.log T)^A := add_le_add hv hu
    _ = _ := by ring
end
section

private theorem shortPrimeInterval_physical185 (u v : ℝ) :
    shortPrimeInterval u v = (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime := by
  classical
  ext p
  simp only [shortPrimeInterval,endpointPrimes,Finset.mem_sdiff,mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hp,hv⟩,hprime⟩,hu⟩
    exact ⟨⟨lt_of_not_ge (fun h => hu ⟨⟨hp,h⟩,hprime⟩),hv⟩,hprime⟩
  · rintro ⟨⟨hu,hv⟩,hprime⟩
    exact ⟨⟨⟨hprime.pos,hv⟩,hprime⟩,fun h => (not_le_of_gt hu) h.1.2⟩

/-- The actually available uniform centered prime interval, with the original
    order of the residue and positivity quantifiers. No effective SW is inferred. -/
private theorem centered_prime_interval_live185 (hInput : TailSharedZero.Interval185)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q : ℕ, 0 < q → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ shortPrimeInterval u v, classDefect q r p| ≤ C*T/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := hInput A hA
  refine ⟨C,hC,h.mono ?_⟩
  intro T hT u v hTu huv hvT q hq r hr
  rw [shortPrimeInterval_physical185]
  simpa only [classDefect] using hT u v hTu huv hvT q r hq hr

theorem prime_interval_siegelWalfisz (hInput : TailSharedZero.Interval185) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C, hC, hinterval⟩ := (centered_prime_interval_live185 hInput) hA
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [hinterval, eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num : (0:ℝ)<1)] with T hT hT3 hlog
  intro u v hTu huv hvT q d hq hd r hr
  have hlogT : 0 < (Real.log T)^A :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hbase : 1 ≤ T/(Real.log T)^A := by
    apply (le_div_iff₀ hlogT).2
    simpa only [one_mul, Real.rpow_one] using hlog
  have hτ : (1:ℝ) ≤ d.divisors.card := by exact_mod_cast divisors_card_pos hd.ne'
  have hω : (d.primeFactors.card : ℝ) ≤ d.divisors.card := by
    exact_mod_cast primeFactors_card_le_divisors_card hd.ne'
  have he := siegelWalfisz_auxiliary (shortPrimeInterval u v)
    (fun p hp => endpointPrimes_prime (Finset.mem_sdiff.mp hp).1) hq hd.ne' r
  have hc := hT u v hTu huv hvT q hq r hr
  calc
    _ ≤ |∑ p ∈ shortPrimeInterval u v, classDefect q r p| + d.primeFactors.card := he
    _ ≤ C*T/(Real.log T)^A + (d.divisors.card : ℝ) := add_le_add hc hω
    _ ≤ C*(T/(Real.log T)^A)*(d.divisors.card : ℝ) +
        (T/(Real.log T)^A)*(d.divisors.card : ℝ) := by
      apply add_le_add
      · have hmul := mul_le_mul_of_nonneg_left hτ
          (mul_nonneg hC.le (by linarith : 0 ≤ T/(Real.log T)^A))
        simpa only [mul_one, mul_div_assoc] using hmul
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase
          (Nat.cast_nonneg d.divisors.card)
    _ = (C+1)*T*(d.divisors.card : ℝ)/(Real.log T)^A := by ring
end
section
theorem prime_interval_siegelWalfisz_any_power (hInput : TailSharedZero.Interval185) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := prime_interval_siegelWalfisz hInput (A := max 1 A) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (3:ℝ)] with T hT hlog hT3
  intro u v hTu huv hvT q d hq hd r hr
  have hp : (Real.log T)^A ≤ (Real.log T)^(max 1 A) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  exact (hT u v hTu huv hvT q d hq hd r hr).trans
    (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by linarith : 0 < Real.log T) A) hp)
end
section
theorem prime_interval_siegelWalfisz_complex (hInput : TailSharedZero.Interval185) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          (classDefect q r p : ℂ)‖ ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := (prime_interval_siegelWalfisz_any_power hInput) A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  intro u v hTu huv hvT q d hq hd r hr
  simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using
    hT u v hTu huv hvT q d hq hd r hr
end
end TwinH2.PrimeConditions
end
/- H2PCharacter -/
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem character_residue_expansion (s : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ p ∈ s, χ (p : ZMod q)) =
      ∑ r ∈ range q, χ (r : ZMod q) *
        ∑ p ∈ s, (classDefect q r p : ℂ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hz : (∑ r ∈ range q, χ (r : ZMod q)) = 0 :=
    BombieriVinogradov.sum_character_range_modulus_eq_zero χ hχ
  have he (p : ℕ) :
      (∑ r ∈ range q, χ (r : ZMod q) *
        (classDefect q r p : ℂ)) = χ (p : ZMod q) := by
    have hi :
        (∑ r ∈ range q, χ (r : ZMod q) *
          (if p % q = r % q then (1 : ℂ) else 0)) = χ (p : ZMod q) := by
      calc
        _ = ∑ r ∈ range q, if r = p % q then χ (r : ZMod q) else 0 := by
          apply sum_congr rfl
          intro r hr
          have hrmod : r % q = r := Nat.mod_eq_of_lt (mem_range.mp hr)
          rw [hrmod]
          by_cases hp : r = p % q
          · simp [hp]
          · simp [hp, Ne.symm hp]
        _ = χ ((p % q : ℕ) : ZMod q) := by
          simp [Nat.mod_lt _ hq]
        _ = χ (p : ZMod q) := by simp
    simp only [classDefect, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, apply_ite, Complex.ofReal_one,
      Complex.ofReal_zero]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, hi, ← sum_mul, hz, zero_mul, sub_zero]
  calc
    _ = ∑ p ∈ s, ∑ r ∈ range q,
        χ (r : ZMod q) * (classDefect q r p : ℂ) := by
      apply sum_congr rfl
      intro p _
      exact (he p).symm
    _ = ∑ r ∈ range q, ∑ p ∈ s,
        χ (r : ZMod q) * (classDefect q r p : ℂ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [mul_sum]
theorem character_norm_le_residue_bound (s : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {K : ℝ} (hK : 0 ≤ K)
    (hres : ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ s, (classDefect q r p : ℂ)‖ ≤ K) :
    ‖∑ p ∈ s, χ (p : ZMod q)‖ ≤ (q : ℝ)*K := by
  classical
  rw [character_residue_expansion s hq χ hχ]
  calc
    _ ≤ ∑ r ∈ range q, ‖χ (r : ZMod q) *
        ∑ p ∈ s, (classDefect q r p : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range q, K := by
      apply sum_le_sum
      intro r _
      by_cases hr : r.Coprime q
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hres r hr)
      · have hzero : χ (r : ZMod q) = 0 :=
          χ.map_nonunit (fun hu => hr ((ZMod.isUnit_iff_coprime r q).mp hu))
        simpa only [hzero, zero_mul, norm_zero] using hK
    _ = _ := by simp
section
theorem prime_character_siegelWalfisz_auxiliary (hInput : TailSharedZero.Interval185) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → (q : ℝ) ≤ (Real.log T)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          χ (p : ZMod q)‖ ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,he⟩ := (prime_interval_siegelWalfisz_complex hInput) (A+B)
  refine ⟨C,hC,?_⟩
  filter_upwards [he, eventually_ge_atTop (3:ℝ)] with T hT hT3
  intro u v hTu huv hvT q d hq hd hqB χ hχ
  have hTpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hA : 0 < (Real.log T)^A := Real.rpow_pos_of_pos hlog _
  have hB : 0 < (Real.log T)^B := Real.rpow_pos_of_pos hlog _
  have hK : 0 ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B) := by positivity
  calc
    _ ≤ (q : ℝ) * (C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B)) :=
      character_norm_le_residue_bound _ hq χ hχ hK
        (fun r hr => hT u v hTu huv hvT q d hq hd r hr)
    _ ≤ (Real.log T)^B *
        (C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B)) :=
      mul_le_mul_of_nonneg_right hqB hK
    _ = _ := by
      rw [Real.rpow_add hlog]
      field_simp
end
section
theorem prime_character_siegelWalfisz (hInput : TailSharedZero.Interval185) (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log T)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ shortPrimeInterval u v, χ (p : ZMod q)‖ ≤
        C*T/(Real.log T)^A := by
  obtain ⟨C,hC,he⟩ := (prime_character_siegelWalfisz_auxiliary hInput) A B
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with T hT
  intro u v hTu huv hvT q hq hqB χ hχ
  simpa using hT u v hTu huv hvT q 1 hq (by norm_num) hqB χ hχ
end
end TwinH2.PrimeConditions
end
/- H2CharacterBilinear -/
section
noncomputable section
open Finset Real
open scoped BigOperators
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
private def coprimeMask (a : ℕ → ℂ) (k : ℕ) (n : ℕ) : ℂ :=
  if n.Coprime k then a n else 0
end TwinH2.CharacterBilinear
end
end
/- H2ConductorMasks -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue
namespace TwinH2.CharacterBilinear
theorem changeLevel_nat_mask (q k n : ℕ) (chi : DirichletCharacter ℂ q) :
    DirichletCharacter.changeLevel (dvd_mul_right q k) chi (n : ZMod (q * k)) =
      if n.Coprime k then chi (n : ZMod q) else 0 := by
  by_cases hnk : n.Coprime k
  · rw [if_pos hnk]
    by_cases hnq : n.Coprime q
    · have hh := DirichletCharacter.changeLevel_eq_cast_of_dvd' chi
        (dvd_mul_right q k) (Nat.isCoprime_iff_coprime.mpr (hnq.mul_right hnk))
      simpa only [Int.cast_natCast] using hh
    · have hqzero : chi (n : ZMod q) = 0 :=
        chi.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hnq)
      have hfull : ¬ n.Coprime (q * k) := fun h => hnq (h.of_dvd_right (dvd_mul_right q k))
      rw [hqzero]
      exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
        (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
  · rw [if_neg hnk]
    have hfull : ¬ n.Coprime (q * k) := fun h => hnk (h.of_dvd_right (dvd_mul_left k q))
    exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
      (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
theorem positive_sum_changeLevel_mask (a : ℕ → ℂ) (M q k : ℕ)
    (chi : DirichletCharacter ℂ q) :
    positiveCharacterSum a M (q * k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi) =
      positiveCharacterSum (coprimeMask a k) M q chi := by
  unfold positiveCharacterSum intervalCharacterSum positiveIntervalCoefficients
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 ≤ n := le_of_lt (mem_Ioc.mp hn).1
  have hcast (d : ℕ) : (n.toNat : ZMod d) = (n : ZMod d) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  rw [← hcast (q * k), ← hcast q, changeLevel_nat_mask]
  unfold coprimeMask
  split_ifs <;> simp
theorem bilinear_changeLevel_mask (a b : ℕ → ℂ) (M N q k : ℕ)
    (chi : DirichletCharacter ℂ q) :
    bilinearCharacterProduct a b M N (q * k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi) =
      bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi := by
  unfold bilinearCharacterProduct
  rw [positive_sum_changeLevel_mask, positive_sum_changeLevel_mask]
theorem bilinear_changeLevel_mask_of_dvd (a b : ℕ → ℂ) (M N : ℕ)
    {d q : ℕ} (hd : d ∣ q) (hq : 0 < q) (chi : DirichletCharacter ℂ d) :
    bilinearCharacterProduct a b M N q (DirichletCharacter.changeLevel hd chi) =
      bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
        M N d chi := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨k, rfl⟩ := hd
  simpa only [Nat.mul_div_cancel_left _ hdpos] using
    bilinear_changeLevel_mask a b M N d k chi
theorem nonprincipal_bilinear_conductor_eq (a b : ℕ → ℂ) (M N q : ℕ)
    (hq : 0 < q) :
    (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖bilinearCharacterProduct a b M N q chi‖) =
      ∑ d ∈ q.divisors, ∑ chi ∈ (primitiveCharacters d).erase 1,
        ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
          M N d chi‖ := by
  letI : NeZero q := ⟨hq.ne'⟩
  let F := fun (d : ℕ) (chi : DirichletCharacter ℂ d) =>
    ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
      M N d chi‖
  calc
    _ = ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        F chi.conductor chi.primitiveCharacter := by
      refine sum_congr ?_ ?_
      · ext chi
        simp only [mem_erase]
      intro chi hchi
      dsimp only [F]
      rw [← bilinear_changeLevel_mask_of_dvd a b M N chi.conductor_dvd_level hq,
        chi.changeLevel_primitiveCharacter]
    _ = _ := BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors F
end TwinH2.CharacterBilinear
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
private def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
private instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCovariance -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private def betaReducedResidues (δ : ℕ) : Finset ℕ :=
  (Finset.range δ).filter (fun b ↦ b.Coprime δ)
theorem betaReducedResidues_card (δ : ℕ) :
    (betaReducedResidues δ).card = δ.totient := by
  simp only [betaReducedResidues, Nat.totient_eq_card_coprime, Nat.coprime_comm]
private def betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ) (q δ b : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q ∧ Nat.ModEq δ n b then β n else 0
theorem sum_betaReducedResidues_indicator {δ n : ℕ}
    (hδ : 0 < δ) (hn : n.Coprime δ) (z : ℝ) :
    (∑ b ∈ betaReducedResidues δ, if Nat.ModEq δ n b then z else 0) = z := by
  have hm : n % δ ∈ betaReducedResidues δ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hδ), ?_⟩
    change (n % δ).gcd δ = 1
    rw [(Nat.mod_modEq n δ).gcd_eq, hn.gcd_eq_one]
  rw [Finset.sum_eq_single (n % δ)]
  · simp [Nat.ModEq]
  · intro b hb hne
    apply if_neg
    intro he
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have he' : n % δ = b := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb'] using he
    exact hne he'.symm
  · exact fun h ↦ (h hm).elim
theorem sum_betaResidueMass (N : Finset ℕ) (β : ℕ → ℝ)
    {q δ : ℕ} (hδ : 0 < δ) (hdq : δ ∣ q) :
    (∑ b ∈ betaReducedResidues δ, betaResidueMass N β q δ b) =
      coprimeMass N β q := by
  unfold betaResidueMass coprimeMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n.Coprime q
  · have hn' := hn
    simp only [Nat.Coprime] at hn ⊢
    simp only [hn, true_and, if_true]
    exact sum_betaReducedResidues_indicator hδ (hn'.of_dvd_right hdq) _
  · simp [hn]
theorem beta_pair_indicator {q r n₁ n₂ : ℕ}
    (hq : 0 < q) (z₁ z₂ : ℝ) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      (if n₁.Coprime q ∧ Nat.ModEq (q.gcd r) n₁ b then z₁ else 0) *
      (if n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₂ b then z₂ else 0)) =
        if WCompatible q r n₁ n₂ then z₁ * z₂ else 0 := by
  classical
  by_cases h₁ : n₁.Coprime q
  · by_cases h₂ : n₂.Coprime r
    · have h₁' := h₁
      simp only [Nat.Coprime] at h₁ h₂
      simp only [WCompatible, Nat.Coprime, h₁, h₂, true_and]
      by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
      · rw [if_pos hc]
        have he (b : ℕ) :
            Nat.ModEq (q.gcd r) n₁ b ↔ Nat.ModEq (q.gcd r) n₂ b :=
          ⟨fun h ↦ hc.symm.trans h, fun h ↦ hc.trans h⟩
        simp_rw [← he]
        simp only [ite_mul_ite, mul_zero]
        exact sum_betaReducedResidues_indicator (Nat.gcd_pos_of_pos_left r hq)
          (h₁'.of_dvd_right (Nat.gcd_dvd_left q r)) _
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro b _
        by_cases hb : Nat.ModEq (q.gcd r) n₁ b
        · have hb' : ¬Nat.ModEq (q.gcd r) n₂ b :=
            fun h ↦ hc (hb.trans h.symm)
          simp [hb']
        · simp [hb]
    · simp [h₂, WCompatible]
  · simp [h₁, WCompatible]
theorem compatible_beta_sum_eq_residue_products
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0) =
        ∑ b ∈ betaReducedResidues (q.gcd r),
          betaResidueMass N β q (q.gcd r) b *
          betaResidueMass N β r (q.gcd r) b := by
  classical
  simp only [betaResidueMass, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₂ _
  exact (beta_pair_indicator hq (β n₁) (β n₂)).symm
private def betaCovariance (N : Finset ℕ) (β : ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∑ b ∈ betaReducedResidues (q.gcd r),
    (betaResidueMass N β q (q.gcd r) b -
      coprimeMass N β q / ((q.gcd r).totient : ℝ)) *
    (betaResidueMass N β r (q.gcd r) b -
      coprimeMass N β r / ((q.gcd r).totient : ℝ))
theorem beta_covariance_identity
    (N : Finset ℕ) (β : ℕ → ℝ) {q r : ℕ} (hq : 0 < q) :
    (∑ b ∈ betaReducedResidues (q.gcd r),
      betaResidueMass N β q (q.gcd r) b *
      betaResidueMass N β r (q.gcd r) b) -
        coprimeMass N β q * coprimeMass N β r / ((q.gcd r).totient : ℝ) =
      betaCovariance N β q r := by
  have hδ := Nat.gcd_pos_of_pos_left r hq
  have hφ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hδ).ne'
  unfold betaCovariance
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, betaReducedResidues_card,
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_left q r),
    sum_betaResidueMass N β hδ (Nat.gcd_dvd_right q r)]
  field_simp
  ring
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- H2LinnikMainMode -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private def centeredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass/(d1.lcm d2:ℝ))*
    ((if Nat.ModEq (d1.gcd d2) n1 n2 then (1:ℝ) else 0)-1/((d1.gcd d2).totient:ℝ))
private def unitCenteredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if n1.Coprime d1 ∧ n2.Coprime d2 then centeredZeroMode M d1 d2 n1 n2 else 0
end TwinH2.Linnik
end
end
/- H2QCommonSpacing -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
private theorem le_distToInt_of_all_int (z δ : ℝ)
    (h : ∀ k : ℤ, δ ≤ |z-(k:ℝ)|) : δ ≤ distToInt z := by
  unfold distToInt
  apply le_min
  · have he : z-(⌊z⌋:ℝ) = Int.fract z := rfl
    simpa only [he,abs_of_nonneg (Int.fract_nonneg z)] using h ⌊z⌋
  · have he : z-((⌊z⌋+1:ℤ):ℝ) = -(1-Int.fract z) := by
      push_cast
      unfold Int.fract
      ring
    simpa only [he,abs_neg,abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one z).le)]
      using h (⌊z⌋+1)
theorem common_fraction_spacing {u V v₁ v₂ a₁ a₂ : ℕ}
    (hu : 0 < u) (hV : 0 < V) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hv₁V : v₁ ≤ V) (hv₂V : v₂ ≤ V)
    (ha₁ : a₁ < u*v₁) (ha₂ : a₂ < u*v₂)
    (hne : (a₁:ℝ)/((u:ℝ)*v₁) ≠ (a₂:ℝ)/((u:ℝ)*v₂)) :
    1/((u:ℝ)*(V:ℝ)^2) ≤
      distToInt ((a₁:ℝ)/((u:ℝ)*v₁)-(a₂:ℝ)/((u:ℝ)*v₂)) := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hv₁R : 0 < (v₁:ℝ) := by exact_mod_cast hv₁
  have hv₂R : 0 < (v₂:ℝ) := by exact_mod_cast hv₂
  let x : ℝ := (a₁:ℝ)/((u:ℝ)*v₁)
  let y : ℝ := (a₂:ℝ)/((u:ℝ)*v₂)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hx1 : x < 1 := by
    apply (div_lt_one (mul_pos huR hv₁R)).2
    exact_mod_cast ha₁
  have hy1 : y < 1 := by
    apply (div_lt_one (mul_pos huR hv₂R)).2
    exact_mod_cast ha₂
  change 1/((u:ℝ)*(V:ℝ)^2) ≤ distToInt (x-y)
  apply le_distToInt_of_all_int
  intro k
  let z : ℤ := (a₁:ℤ)*v₂-(a₂:ℤ)*v₁-k*u*v₁*v₂
  have he : (x-y-(k:ℝ))*((u:ℝ)*v₁*v₂) = (z:ℝ) := by
    dsimp [x,y,z]
    push_cast
    field_simp [huR.ne',hv₁R.ne',hv₂R.ne'] <;> ring
  have hz : z ≠ 0 := by
    intro hz
    have hxyk : x-y = (k:ℝ) := by
      rw [hz,Int.cast_zero] at he
      have hd : (u:ℝ)*v₁*v₂ ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
    have hklo : (-1:ℝ) < (k:ℝ) := by linarith
    have hkhi : (k:ℝ) < 1 := by linarith
    have hkloI : (-1:ℤ) < k := by exact_mod_cast hklo
    have hkhiI : k < (1:ℤ) := by exact_mod_cast hkhi
    have hk : k = 0 := by omega
    apply hne
    change x = y
    rw [hk,Int.cast_zero] at hxyk
    exact sub_eq_zero.mp hxyk
  have hzabs : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hd : 0 < (u:ℝ)*v₁*v₂ := by positivity
  have hden : (u:ℝ)*v₁*v₂ ≤ (u:ℝ)*(V:ℝ)^2 := by
    have hh₁ : (v₁:ℝ) ≤ V := by exact_mod_cast hv₁V
    have hh₂ : (v₂:ℝ) ≤ V := by exact_mod_cast hv₂V
    calc
      _ = (u:ℝ)*((v₁:ℝ)*v₂) := by ring
      _ ≤ (u:ℝ)*((V:ℝ)*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul hh₁ hh₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)) huR.le
      _ = _ := by ring
  calc
    _ ≤ 1/((u:ℝ)*v₁*v₂) := one_div_le_one_div_of_le hd hden
    _ ≤ |x-y-(k:ℝ)| := by
      apply (div_le_iff₀ hd).2
      rw [← abs_of_pos hd,← abs_mul,he]
      exact hzabs
private noncomputable def commonIndices (u V : ℕ) : Finset ((Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 (u*V)} => (ZMod q.1)ˣ)) :=
  (fareyIndices (u*V)).filter (fun i => u ∣ i.1.1)
private noncomputable def commonPoints (u V : ℕ) : Finset ℝ :=
  (commonIndices u V).image (fun i => (fareyValue i:ℝ))
theorem commonPoints_wellSpaced {u V : ℕ} (hu : 0 < u) (hV : 0 < V) :
    wellSpacedReal (commonPoints u V) (1/((u:ℝ)*(V:ℝ)^2)) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨v₁,hv₁⟩ := (mem_filter.mp hi).2
  obtain ⟨v₂,hv₂⟩ := (mem_filter.mp hj).2
  have hipos : 0 < i.1.1 := (mem_Icc.mp i.1.2).1
  have hjpos : 0 < j.1.1 := (mem_Icc.mp j.1.2).1
  letI : NeZero i.1.1 := ⟨hipos.ne'⟩
  letI : NeZero j.1.1 := ⟨hjpos.ne'⟩
  have hv₁pos : 0 < v₁ := by
    have h := hipos
    rw [hv₁] at h
    by_contra! hn
    have hz : v₁ = 0 := by omega
    simp [hz] at h
  have hv₂pos : 0 < v₂ := by
    have h := hjpos
    rw [hv₂] at h
    by_contra! hn
    have hz : v₂ = 0 := by omega
    simp [hz] at h
  have hv₁V : v₁ ≤ V := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hu
    have hiV := (mem_Icc.mp i.1.2).2
    rw [hv₁] at hiV
    omega
  have hv₂V : v₂ ≤ V := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hu
    have hjV := (mem_Icc.mp j.1.2).2
    rw [hv₂] at hjV
    omega
  have hiEq : (fareyValue i:ℝ) = (i.2.val.val:ℝ)/((u:ℝ)*v₁) := by
    unfold fareyValue unitFraction
    push_cast
    congr 1
    exact_mod_cast hv₁
  have hjEq : (fareyValue j:ℝ) = (j.2.val.val:ℝ)/((u:ℝ)*v₂) := by
    unfold fareyValue unitFraction
    push_cast
    congr 1
    exact_mod_cast hv₂
  have hai : i.2.val.val < u*v₁ := by rw [← hv₁]; exact ZMod.val_lt _
  have haj : j.2.val.val < u*v₂ := by rw [← hv₂]; exact ZMod.val_lt _
  rw [hiEq,hjEq] at hxy ⊢
  exact common_fraction_spacing hu hV hv₁pos hv₂pos hv₁V hv₂V hai haj hxy
theorem common_additive_large_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    (∑ x ∈ commonPoints u V,
      ‖∑ n ∈ Icc (M+1) (M+N), charReal ((n:ℝ)*x)*a n‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Icc (M+1) (M+N), ‖a n‖^2 := by
  apply largeSievePrimal_wellSpaced M N (by positivity)
  exact commonPoints_wellSpaced hu hV
end TwinH2.CommonModulusLS
end
/- H2QCommonPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
theorem common_charReal_eq_additivePhase (x : ℝ) :
    charReal x = additivePhase x := by
  simp only [charReal,additivePhase,circleMap_zero,one_mul]
    <;> congr 1 <;> push_cast <;> ring
private noncomputable def commonDirectSample (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    {Q : ℕ} (i : (Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ)) : ℂ :=
  ∑ n ∈ Ioc M (M+N), charReal ((n:ℝ)*(fareyValue i:ℝ))*a n
theorem interval_residue_eq_common_sample {Q q : ℕ} [NeZero q]
    (hq : q ∈ Icc 1 Q) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (z : (ZMod q)ˣ) :
    intervalAdditiveResidueSum a M N q z =
      commonDirectSample a M N (⟨⟨q,hq⟩,z⟩ : (Sigma fun q : {q : Nat // q ∈ Finset.Icc 1 Q} => (ZMod q.1)ˣ)) := by
  unfold intervalAdditiveResidueSum commonDirectSample fareyValue
  apply sum_congr rfl
  intro n hn
  rw [← additivePhase_int_unitFraction n z,← common_charReal_eq_additivePhase]
  ring
theorem common_modulus_energy_eq (u V : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q), modulusAdditiveEnergy a M N q) =
      ∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2 := by
  simp only [commonIndices,sum_filter]
  rw [sum_fareyIndices_eq_sum_attach]
  rw [← Finset.sum_attach (Icc 1 (u*V))
    (fun q => if u ∣ q then modulusAdditiveEnergy a M N q else 0)]
  apply sum_congr rfl
  intro q hq
  letI : NeZero q.1 := ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩
  by_cases hd : u ∣ q.1
  · simp only [hd,if_true]
    rw [modulusAdditiveEnergy_eq]
    apply sum_congr rfl
    intro z hz
    rw [interval_residue_eq_common_sample q.2 a M N z]
  · simp [hd]
theorem common_direct_additive_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have h := common_additive_large_sieve hu hV M N a
  have hi : Icc (M+1) (M+(N:ℤ)) = Ioc M (M+(N:ℤ)) := by
    ext n
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [hi] at h
  have he :
      (∑ x ∈ commonPoints u V,
        ‖∑ n ∈ Ioc M (M+N), charReal ((n:ℝ)*x)*a n‖^2) =
      ∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2 := by
    unfold commonPoints commonDirectSample
    apply Finset.sum_image
    intro i hi j hj hij
    apply fareyValue_injective (u*V)
    have hij' : (fareyValue i:ℝ) = (fareyValue j:ℝ) := hij
    exact_mod_cast hij'
  rwa [he] at h
theorem common_primitive_large_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q),
      ((q:ℝ)/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  calc
    _ ≤ ∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q),
        modulusAdditiveEnergy a M N q := by
      apply sum_le_sum
      intro q hq
      letI : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1⟩
      rw [modulusAdditiveEnergy_eq]
      exact weightedPrimitiveCharacterSum_le_additive a M N
    _ = _ := common_modulus_energy_eq u V a M N
    _ ≤ _ := common_direct_additive_sieve hu hV a M N
theorem common_primitive_dyadic_block {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      (1/((u:ℝ)*V)) * (largeSieveBound N (1/((u:ℝ)*(2*(V:ℝ))^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2) := by
  have huV : 0 < (u:ℝ)*V := by exact_mod_cast Nat.mul_pos hu hV
  have hsub : (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q) ⊆
      (Icc 1 (u*(2*V))).filter (fun q => u ∣ q) := by
    intro q hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hu hV).ne').trans (mem_Icc.mp hq).1,
        (mem_Icc.mp hq).2⟩,hdiv⟩
  have hmajor (q : ℕ)
      (hq : q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q)) :
      1/(q.totient:ℝ) ≤ (1/((u:ℝ)*V))*((q:ℝ)/(q.totient:ℝ)) := by
    have hlo : (u:ℝ)*V ≤ (q:ℝ) := by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
    have hone : (1:ℝ) ≤ (q:ℝ)/((u:ℝ)*V) :=
      (le_div_iff₀ huV).2 (by simpa using hlo)
    calc
      _ ≤ ((q:ℝ)/((u:ℝ)*V))/(q.totient:ℝ) :=
        div_le_div_of_nonneg_right hone (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
        (1/((u:ℝ)*V))*(((q:ℝ)/(q.totient:ℝ)) *
          ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) := by
      apply sum_le_sum
      intro q hq
      exact (mul_le_mul_of_nonneg_right (hmajor q hq) (by positivity)).trans_eq (by ring)
    _ = (1/((u:ℝ)*V)) *
        ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          ((q:ℝ)/(q.totient:ℝ)) *
            ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2 :=
      (mul_sum _ _ _).symm
    _ ≤ (1/((u:ℝ)*V)) *
        ∑ q ∈ (Icc 1 (u*(2*V))).filter (fun q => u ∣ q),
          ((q:ℝ)/(q.totient:ℝ)) *
            ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have h := common_primitive_large_sieve hu (show 0 < 2*V by omega) a M N
      have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/((u:ℝ)*V))
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh
end TwinH2.CommonModulusLS
end
/- H2QCommonPrimitiveBounds -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve
theorem largeSieveBound_reciprocal_log (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    largeSieveBound N (1/T) ≤
      (N:ℝ)+(2*(Real.log T/Real.log 2)+14)*T := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hlog : 0 ≤ Real.log T/Real.log 2 :=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hc := (Nat.ceil_lt_add_one hlog).le
  rw [largeSieveBound,one_div_one_div,div_div_eq_mul_div,div_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hT0.le)
theorem common_primitive_dyadic_block_log {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hT : 1 ≤ (u:ℝ)*(2*(V:ℝ))^2 := by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hbound := largeSieveBound_reciprocal_log N hT
  calc
    _ ≤ (1/((u:ℝ)*V)) *
        (largeSieveBound N (1/((u:ℝ)*(2*(V:ℝ))^2)) *
          ∑ n ∈ Ioc M (M+N), ‖a n‖^2) :=
      common_primitive_dyadic_block hu hV a M N
    _ ≤ (1/((u:ℝ)*V)) *
        (((N:ℝ)+(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)*
          ((u:ℝ)*(2*(V:ℝ))^2)) *
          ∑ n ∈ Ioc M (M+N), ‖a n‖^2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbound (by positivity)) (by positivity)
    _ = _ := by
      field_simp [huR.ne',hVR.ne']
      <;> ring
theorem common_primitive_dyadic_unit_bound {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      (N:ℝ)^2/((u:ℝ)*V) +
        4*(N:ℝ)*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14) := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hT : 1 ≤ (u:ℝ)*(2*(V:ℝ))^2 := by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hlog : 0 ≤ Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2 :=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hmass : (∑ n ∈ Ioc M (M+N), ‖a n‖^2) ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ n ∈ Ioc M (M+N), (1:ℝ) := by
        apply sum_le_sum
        intro n hn
        nlinarith [ha n hn,norm_nonneg (a n)]
      _ = _ := by simp
  calc
    _ ≤ ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 :=
      common_primitive_dyadic_block_log hu hV a M N
    _ ≤ ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) * (N:ℝ) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring
end TwinH2.CommonModulusLS
end
/- H2QCommonConductor -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem common_inv_totient_sum_le (R : ℕ) (hR : 1 ≤ R) :
    (∑ t ∈ Icc 1 R, 1/(t.totient:ℝ)) ≤ (1+Real.log R)^2 := by
  have h := sum_fouvryTau_div_totient_le_real 1 (x:=(R:ℝ))
    (by exact_mod_cast hR)
  have hi : Ioc 0 R = Icc 1 R := by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [Nat.floor_natCast,hi] at h
  have he : (∑ t ∈ Icc 1 R, (fouvryTau 1 t:ℝ)/(t.totient:ℝ)) =
      ∑ t ∈ Icc 1 R, 1/(t.totient:ℝ) := by
    apply sum_congr rfl
    intro t ht
    rw [fouvryTau_order_one (Nat.ne_of_gt (mem_Icc.mp ht).1),Nat.cast_one]
  simpa only [he,Nat.mul_one] using h
end TwinH2.CommonModulusLS
end
/- H2QCommonDyadic -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
private noncomputable def commonDyadicCell (R k : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun v => Nat.log2 v = k)
theorem common_dyadic_index {R v : ℕ} (hv : v ∈ Icc 1 R) :
    Nat.log2 v < Nat.log2 R+1 := by
  have h := Nat.log_mono_right (b:=2) (mem_Icc.mp hv).2
  simp only [← Nat.log2_eq_log_two] at h
  omega
theorem common_dyadic_bounds {R k v : ℕ} (hv : v ∈ commonDyadicCell R k) :
    2^k ≤ v ∧ v ≤ 2*(2^k) ∧ 2^k ≤ R := by
  obtain ⟨hv,hk⟩ := mem_filter.mp hv
  have hv0 : 0 < v := (mem_Icc.mp hv).1
  have hlo : 2^k ≤ v := by rw [← hk]; exact Nat.log2_self_le hv0.ne'
  have hhi : v < 2^(k+1) := by rw [← hk]; exact Nat.lt_log2_self
  have he : 2^(k+1) = 2*(2^k) := by ring
  rw [he] at hhi
  exact ⟨hlo,hhi.le,hlo.trans (mem_Icc.mp hv).2⟩
theorem common_dyadic_sum_eq (R : ℕ) (F : ℕ → ℝ) :
    (∑ k ∈ range (Nat.log2 R+1), ∑ v ∈ commonDyadicCell R k, F v) =
      ∑ v ∈ Icc 1 R, F v := by
  simp_rw [commonDyadicCell,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have hidx := common_dyadic_index hv
  simp only [sum_ite_eq,mem_range,if_pos hidx]
theorem common_dyadic_image_subset {u R k : ℕ} (hu : 0 < u) :
    (commonDyadicCell R k).image (fun v => u*v) ⊆
      (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u ∣ q) := by
  intro q hq
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  obtain ⟨hlo,hhi,hR⟩ := common_dyadic_bounds hv
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.mul_le_mul_left u hlo,Nat.mul_le_mul_left u hhi⟩,dvd_mul_right u v⟩
theorem common_dyadic_cell_le (u R k : ℕ) (hu : 0 < u)
    (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ v ∈ commonDyadicCell R k, F (u*v)) ≤
      ∑ q ∈ (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u ∣ q), F q := by
  have hi : ∀ v ∈ commonDyadicCell R k, ∀ w ∈ commonDyadicCell R k,
      u*v = u*w → v = w :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hu he
  calc
    _ = ∑ q ∈ (commonDyadicCell R k).image (fun v => u*v), F q :=
      (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (common_dyadic_image_subset hu)
      (fun q _ _ => hF q)
private noncomputable def commonLogCost (u R : ℕ) : ℝ :=
  2*(Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2)+14
theorem commonLogCost_nonneg {u R : ℕ} (hu : 0 < u) (hR : 0 < R) :
    0 ≤ commonLogCost u R := by
  have ht : 1 ≤ (u:ℝ)*(2*(R:ℝ))^2 := by
    exact_mod_cast (Nat.mul_pos hu (pow_pos (by omega : 0 < 2*R) 2))
  have hl : 0 ≤ Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2 :=
    div_nonneg (Real.log_nonneg ht) (Real.log_pos (by norm_num)).le
  unfold commonLogCost
  positivity
theorem commonLogCost_mono {u U v V : ℕ}
    (hu : 0 < u) (hv : 0 < v) (huU : u ≤ U) (hvV : v ≤ V) :
    commonLogCost u v ≤ commonLogCost U V := by
  have hmul : (u:ℝ)*(2*(v:ℝ))^2 ≤ (U:ℝ)*(2*(V:ℝ))^2 := by
    exact_mod_cast Nat.mul_le_mul huU
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hvV) 2)
  have hl := Real.log_le_log (by positivity : 0 < (u:ℝ)*(2*(v:ℝ))^2) hmul
  have hd := div_le_div_of_nonneg_right hl (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  unfold commonLogCost
  linarith
end TwinH2.CommonModulusLS
end
/- H2SplitDistributionBFIAtom -/
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.PrimeConditions TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik
theorem reduced_gcd_eq_iff {t j s : ℕ} (ht : 0<t) :
    (t*j).gcd (t*s)=t ↔ j.Coprime s := by
  rw [Nat.gcd_mul_left]
  change t*(j.gcd s)=t ↔ j.gcd s=1
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left ht (h.trans (Nat.mul_one t).symm),
    fun h => by rw [h,Nat.mul_one]⟩
end TwinH2.Linnik
end
end
/- H2SplitDistributionBFIGcdRows -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik
private def reducedGcdAxis (t : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (U.filter (t ∣ ·)).image (·/t)
theorem mem_reducedGcdAxis {t j : ℕ} (ht : 0<t) (U : Finset ℕ) :
    j∈reducedGcdAxis t U ↔ t*j∈U := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    rwa [Nat.mul_div_cancel' hd]
  · intro h
    exact mem_image.mpr ⟨t*j,mem_filter.mpr ⟨h,dvd_mul_right ..⟩,Nat.mul_div_cancel_left j ht⟩
theorem reducedGcdAxis_subset_Icc_div {t S : ℕ} (ht : 0<t) {U : Finset ℕ}
    (hU : U⊆Icc 1 S) : reducedGcdAxis t U ⊆ Icc 1 (S/t) := by
  intro j hj
  obtain ⟨hl,hh⟩ := mem_Icc.mp (hU ((mem_reducedGcdAxis ht U).mp hj))
  exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,(Nat.le_div_iff_mul_le ht).mpr
    ((Nat.mul_comm j t).le.trans hh)⟩
theorem sum_divisible_to_axis (t : ℕ) (_ht : 0<t) (U : Finset ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ U, if t∣i then f i else 0) = ∑ j ∈ reducedGcdAxis t U, f (t*j) := by
  let T := U.filter (t∣·)
  have hinj : Set.InjOn (fun i : ℕ => i/t) T := by
    intro i hi b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (t*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  unfold reducedGcdAxis
  rw [sum_image hinj,← sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]
theorem sum_gcd_fiber_to_axes (t : ℕ) (ht : 0<t) (U : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ i ∈ U, ∑ b ∈ U, if i.gcd b=t then F i b else 0) =
    ∑ j ∈ reducedGcdAxis t U, ∑ s ∈ reducedGcdAxis t U,
      if j.Coprime s then F (t*j) (t*s) else 0 := by
  calc
    _ = ∑ i ∈ U, if t∣i then
        ∑ b ∈ U, if t∣b then (if i.gcd b=t then F i b else 0) else 0 else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : t∣i
      · rw [if_pos hi]
        apply sum_congr rfl
        intro b _
        by_cases hb : t∣b
        · rw [if_pos hb]
        · have hne : i.gcd b ≠ t := fun he => hb (he ▸ Nat.gcd_dvd_right i b)
          rw [if_neg hb,if_neg hne]
      · rw [if_neg hi]
        apply sum_eq_zero
        intro b _
        have hne : i.gcd b ≠ t := fun he => hi (he ▸ Nat.gcd_dvd_left i b)
        rw [if_neg hne]
    _ = _ := by
      simp_rw [sum_divisible_to_axis t ht U,reduced_gcd_eq_iff ht]
end TwinH2.Linnik
end
end
/- H2CenteredResidues -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem abs_centered_product_le (x e1 e2 : ℝ) :
    |(x-e1)*(x-e2)| ≤ 2*x^2+e1^2+e2^2 := by
  apply abs_le.mpr
  constructor <;>
    nlinarith [sq_nonneg (x+e1), sq_nonneg (x+e2),
      sq_nonneg ((x-e1)+(x-e2)), sq_nonneg ((x-e1)-(x-e2))]
end TwinH2.Linnik
end
end
/- H2PrimeResidueParseval -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem nat_character_pair_orthogonality {q : ℕ} [NeZero q] (n1 n2 : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ (n1 : ZMod q)) * χ (n2 : ZMod q)) =
      if WCompatible q q n1 n2 then (q.totient : ℂ) else 0 := by
  by_cases hn1 : n1.Coprime q
  · let u : (ZMod q)ˣ := ZMod.unitOfCoprime n1 hn1
    have hu : (u : ZMod q) = (n1 : ZMod q) := rfl
    have hs (χ : DirichletCharacter ℂ q) :
        star (χ (n1 : ZMod q)) = χ ((n1 : ZMod q)⁻¹) := by
      simpa only [hu] using star_character_apply_unit χ u
    simp_rw [hs]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      ((ZMod.isUnit_iff_coprime n1 q).mpr hn1)]
    have he : WCompatible q q n1 n2 ↔ (n1 : ZMod q) = (n2 : ZMod q) := by
      constructor
      · intro h
        apply (ZMod.natCast_eq_natCast_iff n1 n2 q).mpr
        simpa only [Nat.gcd_self] using h.2.2
      · intro h
        have hn2 : n2.Coprime q := (ZMod.isUnit_iff_coprime n2 q).mp
          (h ▸ (ZMod.isUnit_iff_coprime n1 q).mpr hn1)
        exact ⟨hn1, hn2, by
          simpa only [Nat.gcd_self] using (ZMod.natCast_eq_natCast_iff n1 n2 q).mp h⟩
    simp only [he]
  · have hz (χ : DirichletCharacter ℂ q) : χ (n1 : ZMod q) = 0 :=
      χ.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hn1)
    have hc : ¬WCompatible q q n1 n2 := fun h => hn1 h.1
    simp only [hz, star_zero, zero_mul, sum_const_zero, if_neg hc]
end TwinH2.Linnik
end
end
/- H2LinnikZeroCovariance -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem unitCenteredZeroMode_expand (M : ℝ) (d1 d2 n1 n2 : ℕ) :
    unitCenteredZeroMode M d1 d2 n1 n2 =
      (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*
      ((if WCompatible d1 d2 n1 n2 then (1 : ℝ) else 0) -
       (if n1.Coprime d1 then (1 : ℝ) else 0)*
         (if n2.Coprime d2 then (1 : ℝ) else 0)/((d1.gcd d2).totient : ℝ)) := by
  unfold unitCenteredZeroMode centeredZeroMode WCompatible
  by_cases h1 : n1.Coprime d1 <;> by_cases h2 : n2.Coprime d2 <;>
    by_cases h3 : Nat.ModEq (d1.gcd d2) n1 n2
  all_goals
    simp only [Nat.Coprime] at h1 h2 ⊢
    simp [h1,h2,h3]
end TwinH2.Linnik
end
end
/- H2QCommonHighPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
private noncomputable def commonPrimitiveEnergy (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2
theorem commonPrimitiveEnergy_nonneg (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ commonPrimitiveEnergy a M N q := by
  unfold commonPrimitiveEnergy
  positivity
private noncomputable def commonHighPrimitiveEnergy (H : ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if H < (q:ℝ) then commonPrimitiveEnergy a M N q else 0
theorem commonHighPrimitiveEnergy_nonneg (H : ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ commonHighPrimitiveEnergy H a M N q := by
  unfold commonHighPrimitiveEnergy
  split_ifs
  · exact commonPrimitiveEnergy_nonneg a M N q
  · rfl
private noncomputable def commonHighCost (u R N : ℕ) (H : ℝ) : ℝ :=
  2*(N:ℝ)^2/H + 4*(N:ℝ)*(R:ℝ)*commonLogCost u R
theorem commonHighCost_nonneg {u R N : ℕ} {H : ℝ}
    (hu : 0 < u) (hR : 0 < R) (hH : 0 < H) :
    0 ≤ commonHighCost u R N H := by
  have hlog := commonLogCost_nonneg hu hR
  unfold commonHighCost
  positivity
theorem common_high_dyadic_cell {u R : ℕ} (hu : 0 < u) (hR : 0 < R)
    (H : ℝ) (hH : 0 < H) (a : ℤ → ℂ) (M : ℤ) (N k : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ commonDyadicCell R k,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      commonHighCost u R N H := by
  let V : ℕ := 2^k
  have hV : 0 < V := pow_pos (by norm_num) _
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  by_cases hhas : ∃ v ∈ commonDyadicCell R k, H < ((u*v:ℕ):ℝ)
  · obtain ⟨v,hv,hHv⟩ := hhas
    have hb := common_dyadic_bounds hv
    have hVleR : V ≤ R := hb.2.2
    have hVleRR : (V:ℝ) ≤ R := by exact_mod_cast hVleR
    have hvupper : (v:ℝ) ≤ 2*(V:ℝ) := by exact_mod_cast hb.2.1
    have hHden : H ≤ 2*((u:ℝ)*V) := by
      have hmul := mul_le_mul_of_nonneg_left hvupper huR.le
      push_cast at hHv
      nlinarith
    have hfirst : (N:ℝ)^2/((u:ℝ)*V) ≤ 2*(N:ℝ)^2/H := by
      apply (div_le_div_iff₀ (mul_pos huR hVR) hH).2
      nlinarith [mul_le_mul_of_nonneg_left hHden (sq_nonneg (N:ℝ))]
    have hlog := commonLogCost_mono hu hV le_rfl hVleR
    have hlog0 := commonLogCost_nonneg hu hV
    have hsecond : 4*(N:ℝ)*(V:ℝ)*commonLogCost u V ≤
        4*(N:ℝ)*(R:ℝ)*commonLogCost u R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hVleRR (by positivity))
        hlog hlog0 (by positivity)
    calc
      _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          commonHighPrimitiveEnergy H a M N q/(q.totient:ℝ) :=
        common_dyadic_cell_le u R k hu
          (fun q => commonHighPrimitiveEnergy H a M N q/(q.totient:ℝ))
          (fun q => div_nonneg (commonHighPrimitiveEnergy_nonneg H a M N q)
            (Nat.cast_nonneg _))
      _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          (1/(q.totient:ℝ))*commonPrimitiveEnergy a M N q := by
        apply sum_le_sum
        intro q hq
        unfold commonHighPrimitiveEnergy
        split_ifs
        · exact le_of_eq (by ring)
        · simp only [zero_div]
          exact mul_nonneg (by positivity) (commonPrimitiveEnergy_nonneg a M N q)
      _ ≤ (N:ℝ)^2/((u:ℝ)*V) + 4*(N:ℝ)*(V:ℝ)*commonLogCost u V := by
        simpa only [commonPrimitiveEnergy,commonLogCost] using
          common_primitive_dyadic_unit_bound hu hV a M N ha
      _ ≤ _ := by
        unfold commonHighCost
        exact add_le_add hfirst hsecond
  · have hzero : (∑ v ∈ commonDyadicCell R k,
        commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) = 0 := by
      apply sum_eq_zero
      intro v hv
      have hn : ¬ H < ((u*v:ℕ):ℝ) := fun h => hhas ⟨v,hv,h⟩
      simp only [commonHighPrimitiveEnergy,if_neg hn,zero_div]
    rw [hzero]
    exact commonHighCost_nonneg hu hR hH
theorem common_primitive_high_conductor_bound {u R : ℕ}
    (hu : 0 < u) (hR : 0 < R) (H : ℝ) (hH : 0 < H)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ Icc 1 R,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      ((Nat.log2 R+1:ℕ):ℝ)*commonHighCost u R N H := by
  rw [← common_dyadic_sum_eq R
    (fun v => commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ))]
  calc
    _ ≤ ∑ k ∈ range (Nat.log2 R+1), commonHighCost u R N H :=
      sum_le_sum (fun k hk => common_high_dyadic_cell hu hR H hH a M N k ha)
    _ = _ := by simp
end TwinH2.CommonModulusLS
end
/- H2QCommonLowPrimitive -/
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
open BombieriVinogradov.LargeSieve
open TwinH2.Linnik
private noncomputable def commonLowEnergy (H : ℝ) (E : ℕ → ℝ) (d : ℕ) : ℝ :=
  if (d:ℝ) ≤ H then E d else 0
theorem common_low_divisor_sum_le (G : ℕ) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d)
    (hpoint : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ H → E d ≤ (d:ℝ)*K) :
    (∑ d ∈ G.divisors, commonLowEnergy H E d) ≤ H^2*K := by
  have hsub : G.divisors.filter (fun d : ℕ => (d:ℝ) ≤ H) ⊆ Icc 1 ⌊H⌋₊ := by
    intro d hd
    obtain ⟨hd,hHd⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hHd⟩
  calc
    _ = ∑ d ∈ G.divisors.filter (fun d : ℕ => (d:ℝ) ≤ H), E d := by
      rw [sum_filter]
      rfl
    _ ≤ ∑ d ∈ Icc 1 ⌊H⌋₊, E d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hE d)
    _ ≤ ∑ _d ∈ Icc 1 ⌊H⌋₊, H*K := by
      apply sum_le_sum
      intro d hd
      have hdH : (d:ℝ) ≤ H :=
        (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hH)
      exact (hpoint d (mem_Icc.mp hd).1 hdH).trans
        (mul_le_mul_of_nonneg_right hdH hK)
    _ = (⌊H⌋₊:ℝ)*(H*K) := by simp
    _ ≤ H*(H*K) := mul_le_mul_of_nonneg_right (Nat.floor_le hH) (mul_nonneg hH hK)
    _ = _ := by ring
theorem common_harmonic_sum_le (S : ℕ) :
    (∑ h ∈ Icc 1 S, 1/(h:ℝ)) ≤ 1+Real.log S := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S
end TwinH2.CommonModulusLS
end
/- H1CZeroModeExact -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedZeroMode_eq_covariance (P : Finset ℕ) (β : ℕ → ℝ) (M : ℝ)
    {q r : ℕ} (hq : 0 < q) :
    (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁ * β n₂ * unitCenteredZeroMode M q r n₁ n₂) =
      (M*dyadicCutoffMass/(q.lcm r : ℝ)) * betaCovariance P β q r := by
  let L := M*dyadicCutoffMass/(q.lcm r : ℝ)
  let h := ((q.gcd r).totient : ℝ)
  let U : ℕ → ℝ := fun n => if n.Coprime q then β n else 0
  let V : ℕ → ℝ := fun n => if n.Coprime r then β n else 0
  let C : ℕ → ℕ → ℝ := fun n₁ n₂ => if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0
  have hpoint (n₁ n₂ : ℕ) :
      β n₁ * β n₂ * unitCenteredZeroMode M q r n₁ n₂ =
        L * (C n₁ n₂ - U n₁ * V n₂ / h) := by
    rw [unitCenteredZeroMode_expand]
    unfold L C U V h
    split_ifs <;> ring
  simp_rw [hpoint]
  calc
    _ = L * ((∑ n₁ ∈ P, ∑ n₂ ∈ P, C n₁ n₂) -
          (∑ n₁ ∈ P, U n₁)*(∑ n₂ ∈ P, V n₂)/h) := by
      simp only [← mul_sum, sum_sub_distrib, ← sum_div, ← sum_mul]
    _ = _ := by
      unfold C U V h
      rw [compatible_beta_sum_eq_residue_products P β (r := r) hq]
      exact congrArg (fun z : ℝ => L*z) (beta_covariance_identity P β (r := r) hq)
end H1LowTail
end
end
/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
private def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardOriginalAsymptotic -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
private def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
theorem roughSiftingPrimeProduct_primeFactors (z : ℝ) :
    (roughSiftingPrimeProduct z).primeFactors =
      (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z) := by
  exact Nat.primeFactors_prod fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1
theorem roughSiftingPrimeProduct_squarefree (z : ℝ) :
    Squarefree (roughSiftingPrimeProduct z) := by
  have hsf (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have hpP := hS p (mem_insert_self _ _)
      have hSP : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hSq := ih hSP
      rw [prod_insert hp]
      refine Nat.squarefree_mul_iff.mpr ⟨hpP.coprime_iff_not_dvd.mpr ?_, hpP.squarefree, hSq⟩
      intro hd
      have hmem := Nat.mem_primeFactors.mpr ⟨hpP, hd, hSq.ne_zero⟩
      exact hp (Nat.primeFactors_prod hSP ▸ hmem)
  exact hsf _ (fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def hardHBOrderedFactors : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | j+1, n => n.divisorsAntidiagonal.biUnion
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1))
theorem mem_hardHBOrderedFactors_iff {j n : ℕ} {a : List ℕ} :
    a ∈ hardHBOrderedFactors j n ↔ n ≠ 0 ∧ a.length = j ∧ a.prod = n := by
  induction j generalizing n a with
  | zero =>
      cases a with
      | nil =>
          by_cases hn : n = 1
          · simp [hardHBOrderedFactors,hn]
          · have h₁ : (1 : ℕ) ≠ n := Ne.symm hn
            simp [hardHBOrderedFactors,hn,h₁]
      | cons a A =>
          by_cases hn : n = 1 <;> simp [hardHBOrderedFactors,hn]
  | succ j ih =>
      cases a with
      | nil => simp [hardHBOrderedFactors,mem_biUnion,mem_image]
      | cons a A =>
          constructor
          · intro ha
            rw [hardHBOrderedFactors] at ha
            obtain ⟨ab,hab,hmem⟩ := mem_biUnion.mp ha
            obtain ⟨l,hl,he⟩ := mem_image.mp hmem
            obtain ⟨ha',hl'⟩ := List.cons.inj he
            obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
            obtain ⟨_,hlen,hp⟩ := ih.mp hl
            refine ⟨hn,by simpa only [List.length_cons,← hl'] using congrArg Nat.succ hlen,?_⟩
            simpa only [List.prod_cons,← ha',← hl',hp] using hprod
          · rintro ⟨hn,hlen,hprod⟩
            have haA : a*A.prod = n := hprod
            have hA : A.prod ≠ 0 := by
              intro hz
              apply hn
              simpa [hz] using haA.symm
            have hlen' : A.length = j := by simpa only [List.length_cons,Nat.succ.injEq] using hlen
            have hTail : A ∈ hardHBOrderedFactors j A.prod := ih.mpr ⟨hA,hlen',rfl⟩
            rw [hardHBOrderedFactors]
            exact mem_biUnion.mpr
              ⟨(a,A.prod),Nat.mem_divisorsAntidiagonal.mpr ⟨haA,hn⟩,
                mem_image.mpr ⟨A,hTail,rfl⟩⟩
private def hardHBOrderedValue (fs : List (ArithmeticFunction ℝ)) (a : List ℕ) : ℝ :=
  (List.zipWith (fun f n => f n) fs a).prod
private theorem hardHBOrderedFactors_pairwiseDisjoint (j n : ℕ) :
    (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1)) := by
  intro ab hab cd hcd hne
  apply Finset.disjoint_left.mpr
  intro l hl hl'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
  obtain ⟨u,hu,he⟩ := mem_image.mp hl'
  obtain ⟨he₁,he₂⟩ := List.cons.inj he
  have hp₁ := (mem_hardHBOrderedFactors_iff.mp hv).2.2
  have hp₂ := (mem_hardHBOrderedFactors_iff.mp hu).2.2
  have hp₂' : v.prod = cd.2 := by simpa only [he₂] using hp₂
  exact hne (Prod.ext he₁.symm (hp₁.symm.trans hp₂'))

theorem hardHBOrderedConvolution_apply (fs : List (ArithmeticFunction ℝ)) (n : ℕ) :
    fs.prod n =
      ∑ a ∈ hardHBOrderedFactors fs.length n, hardHBOrderedValue fs a := by
  induction fs generalizing n with
  | nil =>
      by_cases hn : n = 1 <;> simp [List.prod_nil,hardHBOrderedFactors,hardHBOrderedValue,hn]
  | cons f fs ih =>
      rw [List.prod_cons,mul_apply,List.length_cons,hardHBOrderedFactors,
        sum_biUnion (hardHBOrderedFactors_pairwiseDisjoint fs.length n)]
      apply sum_congr rfl
      intro ab hab
      rw [ih ab.2,mul_sum,sum_image]
      · apply sum_congr rfl
        intro a ha
        rfl
      · intro a ha b hb he
        exact (List.cons.inj he).2
private def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
theorem hardHBOrderedFunctions_length (y : ℕ) (j : Fin 6) :
    (hardHBOrderedFunctions y j).length = 2*(j.val+1) := by
  simp only [hardHBOrderedFunctions,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelOrderedTuple -/
section
noncomputable section
open Finset ArithmeticFunction
open scoped BigOperators Classical
namespace H1Tail.TypeIII
theorem hardHBOrderedConvolution_apply_fin (fs : List (ArithmeticFunction ℝ))
    {n : ℕ} (hn : 0 < n) :
    fs.prod n =
      ∑ w ∈ (Fintype.piFinset (fun _ : Fin fs.length => n.divisors)).filter
        (fun w => (∏ i, w i) = n),
        ∏ i : Fin fs.length, fs[i.val] (w i) := by
  let T := (Fintype.piFinset (fun _ : Fin fs.length => n.divisors)).filter
    (fun w => (∏ i, w i) = n)
  have hT (w : Fin fs.length → ℕ) : w ∈ T ↔ (∏ i, w i) = n := by
    refine ⟨fun hw => (mem_filter.mp hw).2,fun hw => ?_⟩
    apply mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩),hw⟩
    rw [← hw]
    exact dvd_prod_of_mem w (mem_univ i)
  have hset : T.image List.ofFn = hardHBOrderedFactors fs.length n := by
    ext a
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      exact mem_hardHBOrderedFactors_iff.mpr
        ⟨hn.ne',List.length_ofFn, List.prod_ofFn.trans ((hT w).mp hw)⟩
    · obtain ⟨_,hlen,hprod⟩ := mem_hardHBOrderedFactors_iff.mp ha
      let w (i : Fin fs.length) : ℕ := a[i.val]'(by simpa only [hlen] using i.isLt)
      have hw : List.ofFn w = a := by
        apply List.ext_getElem (by simp only [List.length_ofFn,hlen])
        intro i hi hj
        simp only [List.getElem_ofFn,w]
      refine mem_image.mpr ⟨w,(hT w).mpr ?_,hw⟩
      rw [← List.prod_ofFn,hw,hprod]
  rw [hardHBOrderedConvolution_apply, ← hset, sum_image List.ofFn_injective.injOn]
  apply sum_congr rfl
  intro w _
  have hw : List.zipWith (fun (f : ArithmeticFunction ℝ) (m : ℕ) => f m) fs (List.ofFn w) =
      List.ofFn (fun i : Fin fs.length => fs[i.val] (w i)) := by
    apply List.ext_getElem (by simp only [List.length_zipWith,List.length_ofFn,min_self])
    intro i hi hj
    simp only [List.getElem_zipWith,List.getElem_ofFn]
  rw [hardHBOrderedValue,hw,List.prod_ofFn]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBTypeICoefficient -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem hardHBArithmeticProduct_norm_le
    (fs : List (ArithmeticFunction ℝ)) {m : ℕ} (hm : 0 < m)
    {L : ℝ} (hL : 0 ≤ L) (hfs : ∀ f ∈ fs, ∀ d : ℕ, d ∣ m → ‖f d‖ ≤ L) :
    ‖fs.prod m‖ ≤ (L * (m.divisors.card : ℝ))^fs.length := by
  induction fs generalizing m with
  | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
  | cons f fs ih =>
      have hcard : m.divisorsAntidiagonal.card = m.divisors.card := by
        rw [← Nat.map_div_right_divisors, card_map]
      rw [List.prod_cons, ArithmeticFunction.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _v ∈ m.divisorsAntidiagonal, L * (L * (m.divisors.card : ℝ))^fs.length := by
          apply sum_le_sum
          intro v hv
          have hleft := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hv)).1
          have hright := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hv)).1
          have hr : 0 < v.2 := Nat.pos_of_dvd_of_pos hright hm
          have hsub : v.2.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' hright
          have hpow : (L * (v.2.divisors.card : ℝ))^fs.length ≤
              (L * (m.divisors.card : ℝ))^fs.length :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hL) _
          have hbound := ih hr (fun g hg d hd => hfs g (List.mem_cons_of_mem _ hg) d (hd.trans hright))
          rw [norm_mul]
          exact mul_le_mul (hfs f List.mem_cons_self _ hleft) (hbound.trans hpow)
            (norm_nonneg _) hL
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, hcard, List.length_cons, pow_succ]
          ring
theorem hardHBOrderedFunction_norm_le (y : ℕ) (j : Fin 6)
    {f : ArithmeticFunction ℝ} (hf : f ∈ hardHBOrderedFunctions y j)
    {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ X) :
    ‖f d‖ ≤ 1 + Real.log X := by
  have hL : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  simp only [hardHBOrderedFunctions, List.mem_append, List.mem_replicate,
    List.mem_singleton, or_assoc] at hf
  rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
  · apply le_trans _ hL
    rw [moebiusHead, truncateLE_apply]
    split_ifs
    · rw [ArithmeticFunction.intCoe_apply, Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · simp
  · simpa only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hd.ne',
      Nat.cast_one, norm_one] using hL
  · rw [ArithmeticFunction.log_apply, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hd) hdX]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelRoughWeights -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
theorem roughSiftingThreshold_le_prime_of_coprime {z : ℝ} {n p : ℕ}
    (hn : n.Coprime (roughSiftingPrimeProduct z)) (hp : p.Prime) (hd : p ∣ n) :
    z ≤ (p : ℝ) := by
  by_contra! h
  have hmem : p ∈ (roughSiftingPrimeProduct z).primeFactors := by
    rw [roughSiftingPrimeProduct_primeFactors]
    exact mem_filter.mpr
      ⟨AnalyticNumberTheory.Mertens.mem_primesUpTo.mpr ⟨hp, Nat.le_floor h.le⟩, h⟩
  have hg := Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hmem)
  rw [show n.gcd (roughSiftingPrimeProduct z) = 1 from hn] at hg
  exact hp.ne_one (Nat.dvd_one.mp hg)
theorem roughWeight_prod_cast_rpow (P : Finset ℕ) (f : ℕ → ℕ) (a : ℝ) :
    (∏ p ∈ P, ((f p : ℕ) : ℝ)^a) = ((∏ p ∈ P, f p : ℕ) : ℝ)^a := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
theorem roughOrdered_divisors_le_log_sq {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    {n : ℕ} (hn : n ≠ 0) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : ∀ p ∈ n.primeFactors, roughSiftingThreshold x ≤ (p : ℝ)) :
    (n.divisors.card : ℝ) ≤ (Real.log x)^2 := by
  let a := Real.log (Real.log x) / Real.log x
  have hx₀ : 0 < x := by linarith
  have hlog₀ : 0 < Real.log x := zero_lt_one.trans hlog
  have hll₀ : 0 < Real.log (Real.log x) := Real.log_pos hlog
  have ha : 0 ≤ a := div_nonneg hll₀.le hlog₀.le
  have hz : (roughSiftingThreshold x)^a = Real.exp 1 := by
    rw [roughSiftingThreshold, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx₀ _),
      Real.log_rpow hx₀]
    congr 1
    dsimp only [a]
    field_simp
  have hxpow : x^a = Real.log x := by
    have heq : Real.log x * a = Real.log (Real.log x) := by
      dsimp only [a]
      field_simp
    rw [Real.rpow_def_of_pos hx₀, heq, Real.exp_log hlog₀]
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℕ) : ℝ)+1 ≤ ((p^n.factorization p : ℕ) : ℝ)^a := by
    have hp₂ : (2 : ℝ) ≤ (p : ℝ)^a := calc
      _ ≤ Real.exp 1 := by simpa only [add_comm, one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
      _ ≤ _ := hz ▸ Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) (hrough p hp) ha
    let m := n.factorization p
    change (m : ℝ)+1 ≤ ((p^m : ℕ) : ℝ)^a
    have htwo (k : ℕ) : (k : ℝ)+1 ≤ (2 : ℝ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (2 : ℝ)^m := htwo m
      _ ≤ ((p : ℝ)^a)^m := pow_le_pow_left₀ (by norm_num) hp₂ m
      _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm a, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hprod : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  calc
    _ = ∏ p ∈ n.primeFactors, (((n.factorization p : ℕ) : ℝ)+1) := by
      rw [Nat.card_divisors hn, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one]
    _ ≤ ∏ p ∈ n.primeFactors, ((p^n.factorization p : ℕ) : ℝ)^a :=
      prod_le_prod (fun _ _ => by positivity) hlocal
    _ = (n : ℝ)^a := by rw [roughWeight_prod_cast_rpow, hprod]
    _ ≤ (x*x)^a :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (hnx.trans (mul_le_mul_of_nonneg_right hx hx₀.le)) ha
    _ = _ := by rw [Real.mul_rpow hx₀.le hx₀.le, hxpow, pow_two]
end H1Tail.TypeIII
end
end
/- H1CZeroPrimeSlice -/
section
open Finset
open scoped BigOperators
namespace H1LowTail
private theorem squarefreePrimeAxis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (factor : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (hs : Squarefree (∏ i, factor i)) (hd : p ∣ ∏ i, factor i) :
    ∃! i, p ∣ factor i := by
  obtain ⟨i,_,hi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff factor).mp hd
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hij
  have hpairs := prod_dvd_prod_of_subset ({j,i} : Finset ι) univ factor (subset_univ _)
  rw [prod_pair hij] at hpairs
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) ((mul_dvd_mul hj hi).trans hpairs)
theorem squarefreeLargestPrimeSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (factor : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (hs : Squarefree (∏ i, factor i)) (hd : p ∣ ∏ i, factor i)
    (hmax : ∀ r : ℕ, r.Prime → r ∣ (∏ i, factor i) → r ≤ p) :
    ∃! z : ι × (ι → ℕ),
      factor = Function.update z.2 z.1 (z.2 z.1*p) ∧
      (∏ i, factor i) = (∏ i, z.2 i)*p ∧
      ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.2 i) → r < p := by
  obtain ⟨i,hi,hunique⟩ := squarefreePrimeAxis factor hp hs hd
  let m := Function.update factor i (factor i / p)
  have hm : m i*p = factor i := by
    simpa only [m,Function.update_self] using Nat.div_mul_cancel hi
  have hmi : ∀ j, j ≠ i → m j = factor j :=
    fun j hj => Function.update_of_ne hj _ _
  have h0 : factor = Function.update m i (m i*p) := by
    funext j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using hm.symm
    · rw [Function.update_of_ne hj,hmi j hj]
  have hprod : (∏ j, factor j) = (∏ j, m j)*p := by
    have he : (∏ j ∈ (univ : Finset ι).erase i, m j) =
        ∏ j ∈ (univ : Finset ι).erase i, factor j := by
      exact prod_congr rfl (fun j hj => hmi j (mem_erase.mp hj).1)
    calc
      _ = (∏ j ∈ (univ : Finset ι).erase i, factor j)*factor i :=
        (prod_erase_mul _ _ (mem_univ i)).symm
      _ = ((∏ j ∈ (univ : Finset ι).erase i, m j)*m i)*p := by
        rw [he,mul_assoc,hm]
      _ = _ := by rw [prod_erase_mul _ _ (mem_univ i)]
  have hn : ¬ p ∣ ∏ j, m j := by
    rintro ⟨k,hk⟩
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    refine ⟨k,?_⟩
    rw [hprod,hk]
    ac_rfl
  have hlt (r : ℕ) (hr : r.Prime) (hrm : r ∣ ∏ j, m j) : r < p := by
    have hdiv : r ∣ ∏ j, factor j := by
      rw [hprod]
      exact hrm.trans (dvd_mul_right _ p)
    have hle := hmax r hr hdiv
    exact lt_of_le_of_ne hle (fun e => hn (e ▸ hrm))
  refine ⟨(i,m),⟨h0,hprod,hlt⟩,?_⟩
  rintro ⟨j,a⟩ ⟨ha,_,_⟩
  have ha' : factor j = a j*p := by
    simpa only [Function.update_self] using congrFun ha j
  have hj : j = i := hunique j (by
    change p ∣ factor j
    rw [ha']
    exact dvd_mul_left p (a j))
  subst j
  have hae : a = m := by
    funext k
    by_cases hk : k = i
    · subst k
      exact Nat.eq_of_mul_eq_mul_right hp.pos (ha'.symm.trans hm.symm)
    · have h := congrFun ha k
      change factor k = Function.update a i (a i*p) k at h
      rw [Function.update_of_ne hk] at h
      exact h.symm.trans (hmi k hk).symm
  exact congrArg (fun g => (i,g)) hae
end H1LowTail
end
/- H1CZeroSliceReindex -/
section
open Finset
open scoped BigOperators Classical
namespace H1LowTail
private def reinsertLargestPrime {ι : Type*} [DecidableEq ι]
    (z : (ι × (ι → ℕ)) × ℕ) : ι → ℕ :=
  Function.update z.1.2 z.1.1 (z.1.2 z.1.1*z.2)
theorem reinsertLargestPrime_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : (ι × (ι → ℕ)) × ℕ) :
    (∏ j, reinsertLargestPrime z j) = (∏ j, z.1.2 j)*z.2 := by
  unfold reinsertLargestPrime
  rw [prod_update_of_mem (mem_univ z.1.1),sdiff_singleton_eq_erase,
    ← mul_prod_erase univ z.1.2 (mem_univ z.1.1)]
  ac_rfl
private theorem reinsertLargestPrime_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : (ι × (ι → ℕ)) × ℕ) (hp : z.2.Prime)
    (hrest : ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.1.2 i) → r < z.2) :
    ∀ r : ℕ, r.Prime → r ∣ (∏ i, reinsertLargestPrime z i) → r ≤ z.2 := by
  intro r hr hd
  rw [reinsertLargestPrime_prod] at hd
  rcases hr.dvd_mul.mp hd with hm | hp'
  · exact (hrest r hr hm).le
  · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp hp').le
theorem squarefreeLargestPrimeSlices_reindex {ι A : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommMonoid A] (T : Finset (ι → ℕ))
    (hs : ∀ w ∈ T, Squarefree (∏ j, w j)) (hgt : ∀ w ∈ T, 1 < (∏ j, w j))
    (F : (ι → ℕ) → A) :
    ∃ S : Finset ((ι × (ι → ℕ)) × ℕ),
      (∀ z, z ∈ S ↔ reinsertLargestPrime z ∈ T ∧ z.2.Prime ∧
        ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.1.2 i) → r < z.2) ∧
      (∑ w ∈ T, F w) = ∑ z ∈ S, F (reinsertLargestPrime z) := by
  have hextract (w : {w // w ∈ T}) :
      ∃ z : (ι × (ι → ℕ)) × ℕ, reinsertLargestPrime z = w.val ∧ z.2.Prime ∧
        ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.1.2 i) → r < z.2 := by
    let n := ∏ i, w.val i
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (hgt w.val w.property)
    let p := n.primeFactors.max' hne
    obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp (max'_mem n.primeFactors hne)
    have hmax (r : ℕ) (hr : r.Prime) (hrn : r ∣ n) : r ≤ p :=
      le_max' n.primeFactors r (Nat.mem_primeFactors.mpr ⟨hr,hrn,hn0⟩)
    obtain ⟨z,⟨hz,_,hrest⟩,_⟩ := squarefreeLargestPrimeSlice w.val hp
      (hs w.val w.property) hd hmax
    exact ⟨(z,p),hz.symm,hp,hrest⟩
  choose extract hex using hextract
  let S := T.attach.image extract
  have hmem (z : (ι × (ι → ℕ)) × ℕ) : z ∈ S ↔ reinsertLargestPrime z ∈ T ∧
      z.2.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ (∏ i, z.1.2 i) → r < z.2 := by
    constructor
    · intro hz
      obtain ⟨w,_,rfl⟩ := mem_image.mp hz
      exact ⟨(hex w).1.symm ▸ w.property,(hex w).2⟩
    · rintro ⟨hz,hp,hrest⟩
      let w : {w // w ∈ T} := ⟨reinsertLargestPrime z,hz⟩
      let y := extract w
      have hy : reinsertLargestPrime y = w.val := (hex w).1
      have hpy : y.2.Prime := (hex w).2.1
      have hdy : y.2 ∣ (∏ i, w.val i) := by
        rw [← hy,reinsertLargestPrime_prod]
        exact dvd_mul_left _ _
      have hdz : z.2 ∣ (∏ i, w.val i) := by
        change z.2 ∣ (∏ i, reinsertLargestPrime z i)
        rw [reinsertLargestPrime_prod]
        exact dvd_mul_left _ _
      have hmz : ∀ r : ℕ, r.Prime → r ∣ (∏ i, w.val i) → r ≤ z.2 :=
        reinsertLargestPrime_max z hp hrest
      have hmy : ∀ r : ℕ, r.Prime → r ∣ (∏ i, w.val i) → r ≤ y.2 := by
        rw [← hy]
        exact reinsertLargestPrime_max y hpy (hex w).2.2
      have he : y.2 = z.2 := le_antisymm (hmz _ hpy hdy) (hmy _ hp hdz)
      let good (t : ι × (ι → ℕ)) : Prop :=
        w.val = reinsertLargestPrime (t,z.2) ∧
        (∏ i, w.val i) = (∏ i, t.2 i)*z.2 ∧
        ∀ r : ℕ, r.Prime → r ∣ (∏ i, t.2 i) → r < z.2
      have huniq : ∃! t, good t :=
        squarefreeLargestPrimeSlice w.val hp (hs w.val w.property) hdz hmz
      have hgZ : good z.1 := by
        change (reinsertLargestPrime z = reinsertLargestPrime (z.1,z.2)) ∧
          (∏ i, reinsertLargestPrime z i) = (∏ i, z.1.2 i)*z.2 ∧ _
        exact ⟨rfl,reinsertLargestPrime_prod z,hrest⟩
      have hgY : good y.1 := by
        unfold good
        rw [← he]
        exact ⟨hy.symm,by rw [← hy,reinsertLargestPrime_prod],(hex w).2.2⟩
      obtain ⟨t,_,ht⟩ := huniq
      have hc : y.1 = z.1 := (ht y.1 hgY).trans (ht z.1 hgZ).symm
      exact mem_image.mpr ⟨w,by simp,Prod.ext hc he⟩
  refine ⟨S,hmem,?_⟩
  have hinj : Set.InjOn extract (T.attach : Set {w // w ∈ T}) := by
    intro w _ w' _ he
    apply Subtype.ext
    exact (hex w).1.symm.trans ((congrArg reinsertLargestPrime he).trans (hex w').1)
  calc
    _ = ∑ w ∈ T.attach, F w.val := (sum_attach T F).symm
    _ = ∑ w ∈ T.attach, F (reinsertLargestPrime (extract w)) :=
      sum_congr rfl (fun w _ => congrArg F (hex w).1.symm)
    _ = _ := by
      unfold S
      rw [sum_image hinj]
end H1LowTail
end
/- H1CZeroSliceWeights -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1LowTail
private inductive HeathBrownFactorWeight
  | constant
  | moebius
  | logarithm
private def HeathBrownFactorWeight.eval : HeathBrownFactorWeight → ℕ → ℝ
  | .constant, _ => 1
  | .moebius, n => ArithmeticFunction.moebius n
  | .logarithm, n => Real.log (n:ℝ)
private def heathBrownSliceWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weights : ι → HeathBrownFactorWeight) (i : ι) (m : ι → ℕ) : ℝ × ℝ :=
  let c := ∏ j ∈ (univ : Finset ι).erase i, (weights j).eval (m j)
  match weights i with
  | .constant => (c,0)
  | .moebius => (-((ArithmeticFunction.moebius (m i):ℤ):ℝ)*c,0)
  | .logarithm => (Real.log (m i:ℝ)*c,c)
theorem heathBrownWeights_reinsertLargestPrime {ι : Type*} [Fintype ι] [DecidableEq ι]
    (weights : ι → HeathBrownFactorWeight) (i : ι) (m : ι → ℕ) (p : ℕ)
    (hm : 0 < m i) (hp : p.Prime)
    (hrest : ∀ r : ℕ, r.Prime → r ∣ (∏ j, m j) → r < p) :
    (∏ j, (weights j).eval (reinsertLargestPrime ((i,m),p) j)) =
      (heathBrownSliceWeights weights i m).1 +
        (heathBrownSliceWeights weights i m).2 * Real.log (p:ℝ) := by
  have ht : (fun j => (weights j).eval (reinsertLargestPrime ((i,m),p) j)) =
      Function.update (fun j => (weights j).eval (m j)) i ((weights i).eval (m i*p)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [reinsertLargestPrime,Function.update_self]
    · simp only [reinsertLargestPrime,Function.update_of_ne hj]
  have hnd : ¬ p ∣ m i := fun h =>
    (lt_irrefl p) (hrest p hp (h.trans (dvd_prod_of_mem m (mem_univ i))))
  have hμ : (ArithmeticFunction.moebius (m i*p):ℝ) =
      -(ArithmeticFunction.moebius (m i):ℝ) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hnd).symm,ArithmeticFunction.moebius_apply_prime hp]
    simp
  have hlog : Real.log ((m i*p : ℕ):ℝ) = Real.log (m i:ℝ)+Real.log (p:ℝ) := by
    rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [ht,prod_update_of_mem (mem_univ i),sdiff_singleton_eq_erase]
  cases h : weights i <;> simp only [heathBrownSliceWeights,HeathBrownFactorWeight.eval,h,hμ,hlog] <;> ring
end H1LowTail
end
end
/- H1BTypeIIOrderedBox -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity H1LowTail
open scoped BigOperators Classical ArithmeticFunction.zeta
namespace H1Tail.TypeIII
private def hardHBBoxFactor (P : ℕ) (F : ArithmeticFunction ℝ) (B : Finset ℕ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ B ∧ n.Coprime P then F n else 0, by
    split_ifs <;> simp⟩
private def hardHBBoxFunctions (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ)) :
    List (ArithmeticFunction ℝ) := fs.zipWith (hardHBBoxFactor P) boxes
private def hardHBBoxAxis (fs : List (ArithmeticFunction ℝ)) (labels : List Bool) (b : Bool) :
    ArithmeticFunction ℝ := (((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst).prod
theorem mem_hardHBBoxFunctions (P : ℕ) (F : ArithmeticFunction ℝ)
    (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ))
    (hF : F ∈ hardHBBoxFunctions P fs boxes) :
    ∃ f ∈ fs, ∃ B ∈ boxes, F = hardHBBoxFactor P f B := by
  change F ∈ fs.zipWith (hardHBBoxFactor P) boxes at hF
  induction fs generalizing boxes with
  | nil => simp at hF
  | cons f fs ih =>
    cases boxes with
    | nil => simp at hF
    | cons B boxes =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hF
      rcases hF with rfl | hF
      · exact ⟨f,List.mem_cons_self,B,List.mem_cons_self,rfl⟩
      · obtain ⟨g,hg,C,hC,hFC⟩ := ih boxes hF
        exact ⟨g,List.mem_cons_of_mem _ hg,C,List.mem_cons_of_mem _ hC,hFC⟩
private theorem mem_hardHBBoxAxisFactor {fs : List (ArithmeticFunction ℝ)} {labels : List Bool}
    {b : Bool} {F : ArithmeticFunction ℝ}
    (hF : F ∈ ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst) : F ∈ fs := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hF
  exact (List.of_mem_zip (List.mem_of_mem_filter hp)).1
theorem hardHBBoxAxis_norm_le {x : ℝ} (hx : 2 ≤ x) (hlog : 1 < Real.log x)
    (y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ)) (labels : List Bool) (b : Bool)
    {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ 2*x)
    (hrough : n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))) :
    ‖hardHBBoxAxis (hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
        (hardHBOrderedFunctions y j) boxes) labels b n‖ ≤
      ((1+Real.log (2*x))*(Real.log x)^2)^12 := by
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let fs := hardHBOrderedFunctions y j
  let gs := hardHBBoxFunctions P fs boxes
  let axis := ((gs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
  let L := 1+Real.log (2*x)
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg (show 1 ≤ 2*x by linarith)]
  have hdiv : (n.divisors.card : ℝ) ≤ (Real.log x)^2 :=
    roughOrdered_divisors_le_log_sq hx hlog hn.ne' hnx (fun p hp =>
      roughSiftingThreshold_le_prime_of_coprime hrough (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp))
  have hlen : axis.length ≤ 12 := by
    have hs : axis.length ≤ gs.length := by
      dsimp only [axis]
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact min_le_left _ _)
    have ht : gs.length ≤ fs.length := by
      simp only [gs,hardHBBoxFunctions,List.length_zipWith]
      exact min_le_left _ _
    exact hs.trans (ht.trans (by
      dsimp only [fs]
      rw [hardHBOrderedFunctions_length]
      have hj := j.isLt
      omega))
  have hf (F : ArithmeticFunction ℝ) (hF : F ∈ axis) (d : ℕ) (hd : d ∣ n) : ‖F d‖ ≤ L := by
    obtain ⟨f,hf,B,_,rfl⟩ := mem_hardHBBoxFunctions P F fs boxes (mem_hardHBBoxAxisFactor hF)
    have hd₀ := Nat.pos_of_dvd_of_pos hd hn
    have hdX : (d : ℝ) ≤ 2*x := (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans hnx
    change ‖if d ∈ B ∧ d.Coprime P then f d else 0‖ ≤ L
    split_ifs
    · exact hardHBOrderedFunction_norm_le y j hf (by linarith) hd₀ hdX
    · simpa only [norm_zero] using (zero_le_one.trans hL)
  change ‖axis.prod n‖ ≤ (L*(Real.log x)^2)^12
  calc
    _ ≤ (L*(n.divisors.card : ℝ))^axis.length :=
      hardHBArithmeticProduct_norm_le axis hn (zero_le_one.trans hL) hf
    _ ≤ (L*(Real.log x)^2)^axis.length :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hdiv (zero_le_one.trans hL)) _
    _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL
      (one_le_pow₀ hlog.le)) hlen
theorem hardHBBoxAxis_factors (P y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ))
    (labels : List Bool) (b : Bool) (hBoxes : ∀ B ∈ boxes, ∃ a c : ℕ, B = Ioc a c) :
    let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
    let axis := ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
    ∃ lo hi : Fin axis.length → ℕ, ∃ kind : Fin axis.length → HeathBrownFactorWeight,
      ∀ (i : Fin axis.length) (n : ℕ), 0 < n →
        axis[i.val] n =
          if lo i < n ∧ n ≤ hi i ∧ n.Coprime P then (kind i).eval n else 0 := by
  intro fs axis
  have hfactor (i : Fin axis.length) :
      ∃ lo hi : ℕ, ∃ kind : HeathBrownFactorWeight, ∀ n : ℕ, 0 < n →
        axis[i.val] n = if lo < n ∧ n ≤ hi ∧ n.Coprime P then kind.eval n else 0 := by
    have hmem : axis[i.val] ∈ fs := mem_hardHBBoxAxisFactor (List.getElem_mem _)
    obtain ⟨f,hf,B,hB,hEq⟩ := mem_hardHBBoxFunctions P _ _ boxes hmem
    obtain ⟨lo,hi,rfl⟩ := hBoxes _ hB
    simp only [hardHBOrderedFunctions,List.mem_append,List.mem_replicate,List.mem_singleton,or_assoc] at hf
    rcases hf with ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl
    · refine ⟨lo,min hi y,.moebius,fun n _ => ?_⟩
      rw [hEq]
      change (if (n ∈ Ioc lo hi ∧ n.Coprime P) then moebiusHead y n else 0) = _
      rw [moebiusHead,truncateLE_apply]
      simp only [mem_Ioc,le_min_iff,HeathBrownFactorWeight.eval,ArithmeticFunction.intCoe_apply]
      split_ifs <;> simp_all
    · refine ⟨lo,hi,.constant,fun n hn => ?_⟩
      rw [hEq]
      change (if (n ∈ Ioc lo hi ∧ n.Coprime P) then (ζ : ArithmeticFunction ℝ) n else 0) = _
      simp only [mem_Ioc,HeathBrownFactorWeight.eval,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne hn.ne',Nat.cast_one,and_assoc]
    · refine ⟨lo,hi,.logarithm,fun n _ => ?_⟩
      rw [hEq]
      change (if (n ∈ Ioc lo hi ∧ n.Coprime P) then ArithmeticFunction.log n else 0) = _
      simp only [mem_Ioc,HeathBrownFactorWeight.eval,ArithmeticFunction.log_apply,and_assoc]
  choose lo hi kind hKind using hfactor
  exact ⟨lo,hi,kind,hKind⟩
end H1Tail.TypeIII
end
end
/- H1CZeroPrimeFibers -/
section
open Finset
open scoped BigOperators
namespace H1LowTail
theorem heathBrownPrimeFibers_reindex {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (T : Finset (ι → ℕ)) (kind : ι → HeathBrownFactorWeight) (χ : DirichletCharacter ℂ q)
    (hs : ∀ w ∈ T, Squarefree (∏ j, w j)) (hgt : ∀ w ∈ T, 1 < (∏ j, w j)) :
    ∃ (I : Finset (ι × (ι → ℕ))) (P : (ι × (ι → ℕ)) → Finset ℕ),
      (∀ b, b ∈ I ↔ (P b).Nonempty) ∧
      (∀ b p, p ∈ P b ↔ reinsertLargestPrime (b,p) ∈ T ∧ p.Prime ∧
        ∀ r : ℕ, r.Prime → r ∣ (∏ i, b.2 i) → r < p) ∧
      (∑ w ∈ T, (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q)) =
        ∑ b ∈ I,
          ((((heathBrownSliceWeights kind b.1 b.2).1:ℝ):ℂ) *
            (∑ p ∈ P b, χ ((((∏ j, b.2 j)*p):ℕ):ZMod q)) +
          (((heathBrownSliceWeights kind b.1 b.2).2:ℝ):ℂ) *
            (∑ p ∈ P b, Real.log (p:ℝ) • χ ((((∏ j, b.2 j)*p):ℕ):ZMod q))) := by
  classical
  let F (w : ι → ℕ) : ℂ :=
    (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q)
  obtain ⟨S,hS,hSum⟩ := squarefreeLargestPrimeSlices_reindex T hs hgt F
  let I := S.image Prod.fst
  let P (b : ι × (ι → ℕ)) := (S.filter (fun z => z.1 = b)).image Prod.snd
  let K (b : ι × (ι → ℕ)) (p : ℕ) : ℂ :=
    (((heathBrownSliceWeights kind b.1 b.2).1:ℝ):ℂ) * χ ((((∏ j, b.2 j)*p):ℕ):ZMod q) +
      (((heathBrownSliceWeights kind b.1 b.2).2:ℝ):ℂ) *
        (Real.log (p:ℝ) • χ ((((∏ j, b.2 j)*p):ℕ):ZMod q))
  have hp (b : ι × (ι → ℕ)) (p : ℕ) : p ∈ P b ↔ (b,p) ∈ S := by
    constructor
    · intro h
      obtain ⟨z,hz,hzp⟩ := mem_image.mp h
      obtain ⟨hzS,hzb⟩ := mem_filter.mp hz
      have hzpair : z = (b,p) := Prod.ext hzb hzp
      simpa only [hzpair] using hzS
    · intro h
      exact mem_image.mpr ⟨(b,p),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have hI (b : ι × (ι → ℕ)) : b ∈ I ↔ (P b).Nonempty := by
    constructor
    · intro hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      exact ⟨z.2,(hp z.1 z.2).mpr hz⟩
    · rintro ⟨p,hp'⟩
      exact mem_image.mpr ⟨(b,p),(hp b p).mp hp',rfl⟩
  have hpoint (z : (ι × (ι → ℕ)) × ℕ) (hz : z ∈ S) :
      F (reinsertLargestPrime z) = K z.1 z.2 := by
    rcases z with ⟨⟨i,m⟩,p⟩
    obtain ⟨hw,hprime,hmax⟩ := (hS ((i,m),p)).mp hz
    have hpos : 0 < m i := by
      apply Nat.pos_of_ne_zero
      intro hzero
      have hd := dvd_prod_of_mem (reinsertLargestPrime ((i,m),p)) (mem_univ i)
      have haxis : reinsertLargestPrime ((i,m),p) i = 0 := by
        simp only [reinsertLargestPrime,Function.update_self,hzero,zero_mul]
      rw [haxis] at hd
      obtain ⟨d,hd⟩ := hd
      have hproduct : (∏ j, reinsertLargestPrime ((i,m),p) j) = 0 := by
        simpa only [zero_mul] using hd
      exact (Nat.zero_lt_one.trans (hgt _ hw)).ne' hproduct
    unfold F K
    rw [reinsertLargestPrime_prod,heathBrownWeights_reinsertLargestPrime kind i m p hpos hprime hmax]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
    ring
  refine ⟨I,P,hI,(fun b p => (hp b p).trans (hS (b,p))),hSum.trans ?_⟩
  calc
    _ = ∑ z ∈ S, K z.1 z.2 := sum_congr rfl hpoint
    _ = ∑ b ∈ I, ∑ z ∈ S.filter (fun z => z.1 = b), K z.1 z.2 :=
      (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem Prod.fst hz) (fun z => K z.1 z.2)).symm
    _ = ∑ b ∈ I, ∑ p ∈ P b, K b p := by
      apply sum_congr rfl
      intro b _
      unfold P
      rw [sum_image]
      · exact sum_congr rfl (fun z hz => by rw [(mem_filter.mp hz).2])
      · intro z hz w hw he
        exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
    _ = _ := by simp only [K,sum_add_distrib,← mul_sum]
end H1LowTail
end
/- H1CZeroSliceInterval -/
section
open Finset
open scoped BigOperators
namespace H1LowTail
theorem shortSliceBox_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (m : ι → ℕ) (lo hi : ι → ℝ) (N Z R : ℝ)
    (hm : 0 < m i) (hM : 0 < (∏ j, m j))
    (hother : ∀ j, j ≠ i → lo j < (m j:ℝ) ∧ (m j:ℝ) ≤ hi j) (p : ℕ) :
    ((∀ j, lo j < (reinsertLargestPrime ((i,m),p) j:ℝ) ∧
      (reinsertLargestPrime ((i,m),p) j:ℝ) ≤ hi j) ∧
      N < ((∏ j, reinsertLargestPrime ((i,m),p) j : ℕ):ℝ) ∧
      ((∏ j, reinsertLargestPrime ((i,m),p) j : ℕ):ℝ) ≤ 2*N ∧
      Z < (p:ℝ) ∧ R < (p:ℝ)) ↔
    max (max (lo i/(m i:ℝ)) (N/((∏ j, m j : ℕ):ℝ))) (max Z R) < (p:ℝ) ∧
      (p:ℝ) ≤ min (hi i/(m i:ℝ)) (2*N/((∏ j, m j : ℕ):ℝ)) := by
  have haxis : (∀ j, lo j < (reinsertLargestPrime ((i,m),p) j:ℝ) ∧
      (reinsertLargestPrime ((i,m),p) j:ℝ) ≤ hi j) ↔
        lo i < (m i:ℝ)*(p:ℝ) ∧ (m i:ℝ)*(p:ℝ) ≤ hi i := by
    constructor
    · intro h
      simpa only [reinsertLargestPrime,Function.update_self,Nat.cast_mul] using h i
    · intro h j
      by_cases hj : j = i
      · subst j
        simpa only [reinsertLargestPrime,Function.update_self,Nat.cast_mul] using h
      · simpa only [reinsertLargestPrime,Function.update_of_ne hj] using hother j hj
  have hmr : (0:ℝ) < m i := by exact_mod_cast hm
  have hMr : (0:ℝ) < (∏ j, m j : ℕ) := by exact_mod_cast hM
  have h₁ : lo i < (m i:ℝ)*(p:ℝ) ↔ lo i/(m i:ℝ) < p := by
    rw [div_lt_iff₀ hmr,mul_comm (p:ℝ)]
  have h₂ : (m i:ℝ)*(p:ℝ) ≤ hi i ↔ (p:ℝ) ≤ hi i/(m i:ℝ) := by
    rw [le_div_iff₀ hmr,mul_comm (p:ℝ)]
  have h₃ : N < ((∏ j, m j : ℕ):ℝ)*(p:ℝ) ↔ N/((∏ j, m j : ℕ):ℝ) < p := by
    rw [div_lt_iff₀ hMr,mul_comm (p:ℝ)]
  have h₄ : ((∏ j, m j : ℕ):ℝ)*(p:ℝ) ≤ 2*N ↔ (p:ℝ) ≤ 2*N/((∏ j, m j : ℕ):ℝ) := by
    rw [le_div_iff₀ hMr,mul_comm (p:ℝ)]
  rw [haxis,reinsertLargestPrime_prod,Nat.cast_mul, h₁,h₂,h₃,h₄]
  simp only [max_lt_iff,le_min_iff]
  tauto
end H1LowTail
end
/- H1CZeroBoxFiber -/
section
open Finset
open scoped BigOperators
open TwinH2.PrimeConditions
namespace H1LowTail
theorem heathBrownPrimeFiber_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset (ι → ℕ)) (lo hi : ι → ℝ) (N Z : ℝ)
    (hN : 0 < N) (hZ : 2 * Real.exp (Real.sqrt (Real.log N)) ≤ Z)
    (hT : ∀ w, w ∈ T ↔
      (∀ j, lo j < (w j:ℝ) ∧ (w j:ℝ) ≤ hi j) ∧
      N < ((∏ j, w j : ℕ):ℝ) ∧ ((∏ j, w j : ℕ):ℝ) ≤ 2*N ∧
      Squarefree (∏ j, w j) ∧ ∀ r : ℕ, r.Prime → r ∣ (∏ j, w j) → Z < (r:ℝ))
    (i : ι) (m : ι → ℕ) (P : Finset ℕ) (hne : P.Nonempty)
    (hP : ∀ p, p ∈ P ↔ reinsertLargestPrime ((i,m),p) ∈ T ∧ p.Prime ∧
      ∀ r : ℕ, r.Prime → r ∣ (∏ j, m j) → r < p) :
    ∃ u v : ℝ, 0 < (∏ j, m j) ∧
      Real.exp (Real.sqrt (Real.log N)) ≤ N/((∏ j, m j : ℕ):ℝ) ∧
      N/((∏ j, m j : ℕ):ℝ) ≤ u ∧ u ≤ v ∧ v ≤ 2*N/((∏ j, m j : ℕ):ℝ) ∧
      P = shortPrimeInterval u v := by
  classical
  let c : ℕ := ∏ j, m j
  obtain ⟨p₀,hp₀⟩ := hne
  obtain ⟨ht₀,hprime₀,_⟩ := (hP p₀).mp hp₀
  obtain ⟨hbox₀,hsize₀,_,hsq₀,hrough₀⟩ := (hT _).mp ht₀
  rw [reinsertLargestPrime_prod] at hsize₀ hsq₀ hrough₀
  have hc : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hsize : N < ((c*p₀:ℕ):ℝ) := hsize₀
    simp [hzero] at hsize
    linarith
  have hmi : 0 < m i := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hdvd : m i ∣ c := dvd_prod_of_mem m (mem_univ i)
    rw [hzero] at hdvd
    obtain ⟨b,hb⟩ := hdvd
    exact hc.ne' (by simpa only [zero_mul] using hb)
  have hcofactorSquarefree : Squarefree c :=
    hsq₀.squarefree_of_dvd (show c ∣ c*p₀ from ⟨p₀,rfl⟩)
  have hcofactorRough (r : ℕ) (hr : r.Prime) (hd : r ∣ c) : Z < (r:ℝ) :=
    hrough₀ r hr (hd.trans (show c ∣ c*p₀ from ⟨p₀,rfl⟩))
  have hother (j : ι) (hj : j ≠ i) : lo j < (m j:ℝ) ∧ (m j:ℝ) ≤ hi j := by
    simpa only [reinsertLargestPrime, Function.update_of_ne hj] using hbox₀ j
  let R : ℕ := c.primeFactors.sup id
  have hmax (p : ℕ) (hp : p.Prime) :
      (∀ r : ℕ, r.Prime → r ∣ c → r < p) ↔ (R:ℝ) < (p:ℝ) := by
    constructor
    · intro h
      have hle : R ≤ p-1 := Finset.sup_le_iff.mpr (fun r hr => by
        obtain ⟨hrP,hrc,_⟩ := Nat.mem_primeFactors.mp hr
        have hlt := h r hrP hrc
        change r ≤ p-1
        omega)
      have hp0 := hp.pos
      have hlt : R < p := by omega
      exact_mod_cast hlt
    · intro h r hr hd
      have hpR : R < p := by exact_mod_cast h
      have hrR : r ≤ R := Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hr,hd,hc.ne'⟩)
      exact hrR.trans_lt hpR
  let u := max (max (lo i/(m i:ℝ)) (N/(c:ℝ))) (max Z (R:ℝ))
  let v := min (hi i/(m i:ℝ)) (2*N/(c:ℝ))
  have hinterval (p : ℕ) (hp : p.Prime) : p ∈ P ↔ u < (p:ℝ) ∧ (p:ℝ) ≤ v := by
    have hbox := shortSliceBox_interval i m lo hi N Z (R:ℝ) hmi hc hother p
    constructor
    · intro hpP
      obtain ⟨hT',_,hmax'⟩ := (hP p).mp hpP
      obtain ⟨haxis,hsize,hupper,_,hrough⟩ := (hT _).mp hT'
      have hpdiv : p ∣ ∏ j, reinsertLargestPrime ((i,m),p) j := by
        rw [reinsertLargestPrime_prod]
        exact ⟨c,Nat.mul_comm c p⟩
      exact hbox.mp ⟨haxis,hsize,hupper,hrough p hp hpdiv,(hmax p hp).mp hmax'⟩
    · intro hpI
      obtain ⟨haxis,hsize,hupper,hroughP,hpR⟩ := hbox.mpr hpI
      have hmax' := (hmax p hp).mpr hpR
      have hnd : ¬p ∣ c := fun h => (lt_irrefl p) (hmax' p hp h)
      have hcop : c.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd).symm
      have hsq : Squarefree (∏ j, reinsertLargestPrime ((i,m),p) j) := by
        rw [reinsertLargestPrime_prod]
        exact (Nat.squarefree_mul hcop).mpr ⟨hcofactorSquarefree,hp.squarefree⟩
      have hrough (r : ℕ) (hr : r.Prime) (hd : r ∣ ∏ j, reinsertLargestPrime ((i,m),p) j) :
          Z < (r:ℝ) := by
        rw [reinsertLargestPrime_prod] at hd
        rcases hr.dvd_mul.mp hd with hd | hd
        · exact hcofactorRough r hr hd
        · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]
          exact hroughP
      exact (hP p).mpr ⟨(hT _).mpr ⟨haxis,hsize,hupper,hsq,hrough⟩,hp,hmax'⟩
  obtain ⟨hu₀,hv₀⟩ := (hinterval p₀ hprime₀).mp hp₀
  have huv : u ≤ v := hu₀.le.trans hv₀
  have hu : N/(c:ℝ) ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
  have hv : v ≤ 2*N/(c:ℝ) := min_le_right _ _
  have hu0 : 0 ≤ u := (div_nonneg hN.le (Nat.cast_nonneg c)).trans hu
  have hpZ : Z < (p₀:ℝ) := hrough₀ p₀ hprime₀ ⟨c,Nat.mul_comm c p₀⟩
  have hscale : Real.exp (Real.sqrt (Real.log N)) ≤ N/(c:ℝ) := by
    have hpSize := hv₀.trans hv
    rw [mul_div_assoc] at hpSize
    linarith
  refine ⟨u,v,hc,hscale,hu,huv,hv,?_⟩
  ext p
  rw [mem_shortPrimeInterval hu0 huv]
  exact ⟨fun h => let hp := ((hP p).mp h).2.1; ⟨hp,(hinterval p hp).mp h⟩,
    fun ⟨hp,h⟩ => (hinterval p hp).mpr h⟩
end H1LowTail
end
/- H1CZeroSliceLog -/
section
open Finset
open scoped BigOperators
namespace H1LowTail
private theorem monotoneShortWeight_norm_le (w : ℕ → ℝ) (a : ℕ → ℂ) (L : ℕ)
    (hw : Monotone w) (h₀ : 0 ≤ w 0) {K : ℝ} (hK : 0 ≤ K)
    (hpartial : ∀ k ≤ L, ‖∑ i ∈ range (k+1), a i‖ ≤ K) :
    ‖∑ i ∈ range (L+1), w i • a i‖ ≤ 2*w L*K := by
  let S (k : ℕ) := ∑ i ∈ range (k+1), a i
  have hsum (k : ℕ) : (∑ i ∈ range k, (w (i+1)-w i)) = w k-w 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [sum_range_succ,ih]
        ring
  have hLw : 0 ≤ w L := h₀.trans (hw (Nat.zero_le L))
  have hb : (∑ i ∈ range (L+1), w i • a i) =
      w L • S L - ∑ i ∈ range L, (w (i+1)-w i) • S i := by
    simpa only [S,Nat.add_sub_cancel] using sum_range_by_parts w a (n := L+1)
  rw [hb]
  calc
    _ ≤ ‖w L • S L‖ + ‖∑ i ∈ range L, (w (i+1)-w i) • S i‖ := norm_sub_le _ _
    _ ≤ w L*K + ∑ i ∈ range L, (w (i+1)-w i)*K := by
      apply add_le_add
      · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hLw]
        exact mul_le_mul_of_nonneg_left (hpartial L le_rfl) hLw
      · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i hi
        have hn : 0 ≤ w (i+1)-w i := sub_nonneg.mpr (hw (Nat.le_succ i))
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left (hpartial i (mem_range.mp hi).le) hn
    _ = w L*K + (w L-w 0)*K := by rw [← sum_mul,hsum L]
    _ = 2*w L*K - w 0*K := by ring
    _ ≤ _ := sub_le_self _ (mul_nonneg h₀ hK)
theorem monotoneShortSliceWeight_norm_le (P : Finset ℕ) (L : ℕ)
    (hP : P ⊆ range (L+1)) (w : ℕ → ℝ) (a : ℕ → ℂ)
    (hw : Monotone w) (h₀ : 0 ≤ w 0) {K : ℝ} (hK : 0 ≤ K)
    (hpartial : ∀ k ≤ L, ‖∑ i ∈ P.filter (fun n => n ≤ k), a i‖ ≤ K) :
    ‖∑ i ∈ P, w i • a i‖ ≤ 2*w L*K := by
  let f (n : ℕ) := if n ∈ P then a n else 0
  have hmain : (∑ i ∈ P, w i • a i) = ∑ i ∈ range (L+1), w i • f i := by
    calc
      _ = ∑ i ∈ P, w i • f i := by
        exact sum_congr rfl (fun n hn => by simp only [f,if_pos hn])
      _ = _ := sum_subset hP (fun n _ hn => by simp only [f,if_neg hn,smul_zero])
  rw [hmain]
  apply monotoneShortWeight_norm_le w f L hw h₀ hK
  intro k hk
  have he : (range (k+1)).filter (fun n => n ∈ P) = P.filter (fun n => n ≤ k) := by
    ext n
    simp only [mem_filter,mem_range,Nat.lt_succ_iff,and_comm]
  have hs : (∑ i ∈ range (k+1), f i) = ∑ i ∈ P.filter (fun n => n ≤ k), a i := by
    rw [← he,sum_filter]
  rw [hs]
  exact hpartial k hk
theorem shortSliceLogWeight_norm_le (P : Finset ℕ) (L : ℕ) (hL : 1 ≤ L)
    (hP : P ⊆ range (L+1)) (hpos : ∀ n ∈ P, 0 < n) (a : ℕ → ℂ)
    {K : ℝ} (hK : 0 ≤ K)
    (hpartial : ∀ k ≤ L, ‖∑ i ∈ P.filter (fun n => n ≤ k), a i‖ ≤ K) :
    ‖∑ i ∈ P, Real.log (i:ℝ) • a i‖ ≤ 2*Real.log (L:ℝ)*K := by
  let w (n : ℕ) := Real.log ((max 1 n : ℕ):ℝ)
  have hw : Monotone w := by
    intro i j hij
    apply Real.log_le_log
    · exact_mod_cast lt_of_lt_of_le (by decide : (0:ℕ) < 1) (le_max_left 1 i)
    · exact_mod_cast max_le_max_left 1 hij
  have he : (∑ i ∈ P, Real.log (i:ℝ) • a i) = ∑ i ∈ P, w i • a i := by
    exact sum_congr rfl (fun n hn => by
      simp only [w,max_eq_right (Nat.one_le_of_lt (hpos n hn))])
  rw [he]
  simpa only [w,max_eq_right hL] using
    monotoneShortSliceWeight_norm_le P L hP w a hw (by simp [w]) hK hpartial
end H1LowTail
end
/- H1CZeroDilatedPrimeSW -/
section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.PrimeConditions
namespace H1LowTail
section
theorem dilatedPrimeSlice_character_siegelWalfisz (hInput : TailSharedZero.Interval185) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (m : ℕ) (u v : ℝ), 0 < m →
        Real.exp (Real.sqrt (Real.log N)) ≤ N/(m:ℝ) →
        N/(m:ℝ) ≤ u → u ≤ v → v ≤ 2*(N/(m:ℝ)) →
        ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ p ∈ shortPrimeInterval u v, χ ((m*p : ℕ) : ZMod q)‖ ≤
            C*(N/(m:ℝ))/(Real.log N)^A ∧
          ‖∑ p ∈ shortPrimeInterval u v, Real.log (p:ℝ) • χ ((m*p : ℕ) : ZMod q)‖ ≤
            2*Real.log (2*N)*(C*(N/(m:ℝ))/(Real.log N)^A) := by
  obtain ⟨C,hC,hSW⟩ := (prime_character_siegelWalfisz hInput) (2*A) (2*B)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hSW
  let T₁ := max T₀ 3
  have hT₁ : 1 < T₁ := (by norm_num : (1:ℝ)<3).trans_le (le_max_right _ _)
  have hlogT₁ := Real.log_pos hT₁
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log T₁)^2)] with N hN hlogN
  intro m u v hm hscale hTu huv hvT q hq hqB χ hχ
  letI : NeZero q := ⟨hq.ne'⟩
  let T := N/(m:ℝ)
  let K := C*T/(Real.log N)^A
  let P := shortPrimeInterval u v
  let a : ℕ → ℂ := fun p => χ ((m*p : ℕ) : ZMod q)
  have hNpos : 0 < N := by linarith
  have hlogNpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hTpos : 0 < T := (Real.exp_pos _).trans_le hscale
  have hlogT : Real.sqrt (Real.log N) ≤ Real.log T := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hscale
  have hT₁exp : T₁ ≤ Real.exp (Real.sqrt (Real.log N)) := by
    rw [← Real.exp_log (zero_lt_one.trans hT₁)]
    exact Real.exp_le_exp.2 ((Real.le_sqrt hlogT₁.le hlogNpos.le).2 hlogN)
  have hT₀T : T₀ ≤ T := ((le_max_left _ _).trans hT₁exp).trans hscale
  have hpow2 : Real.log N ≤ (Real.log T)^2 := by
    have hb := pow_le_pow_left₀ (Real.sqrt_nonneg (Real.log N)) hlogT 2
    rwa [Real.sq_sqrt hlogNpos.le] at hb
  have hpow (D : ℝ) (hD : 0 ≤ D) : (Real.log N)^D ≤ (Real.log T)^(2*D) := by
    calc
      _ ≤ ((Real.log T)^2)^D := Real.rpow_le_rpow hlogNpos.le hpow2 hD
      _ = _ := by rw [Real.rpow_mul ((Real.sqrt_nonneg (Real.log N)).trans hlogT),Real.rpow_two]
  have hK : 0 ≤ K := by
    exact div_nonneg (mul_nonneg hC.le hTpos.le) (Real.rpow_pos_of_pos hlogNpos _).le
  have hsub (b : ℝ) (hub : u ≤ b) (hbv : b ≤ v) :
      ‖∑ p ∈ shortPrimeInterval u b, a p‖ ≤ K := by
    have h := hT₀ T hT₀T u b hTu hub (hbv.trans hvT) q hq
      (hqB.trans (hpow B hB)) χ hχ
    have hp : ‖∑ p ∈ shortPrimeInterval u b, χ (p : ZMod q)‖ ≤ K :=
      h.trans (div_le_div_of_nonneg_left (mul_nonneg hC.le hTpos.le)
        (Real.rpow_pos_of_pos hlogNpos _) (hpow A hA))
    simp only [a,Nat.cast_mul,map_mul,← mul_sum,norm_mul]
    exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hp)
  have hu0 : 0 ≤ u := hTpos.le.trans hTu
  have hvN : v ≤ 2*N := hvT.trans (mul_le_mul_of_nonneg_left
    (div_le_self hNpos.le (by exact_mod_cast (show 1 ≤ m from hm))) (by norm_num))
  let L := ⌊2*N⌋₊
  have hTwo : (1:ℝ) ≤ 2*N := by linarith
  have hL : 1 ≤ L := Nat.le_floor (by simpa only [Nat.cast_one] using hTwo)
  have hpP {p : ℕ} (hp : p ∈ P) : p.Prime ∧ u < (p:ℝ) ∧ (p:ℝ) ≤ v :=
    (mem_shortPrimeInterval hu0 huv p).mp hp
  have hP : P ⊆ range (L+1) :=
    fun p hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((hpP hp).2.2.trans hvN)))
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hpP hp).1.pos
  have hprefix (k : ℕ) (_ : k ≤ L) : ‖∑ p ∈ P.filter (fun n => n ≤ k), a p‖ ≤ K := by
    by_cases huk : u ≤ (k:ℝ)
    · have hub : u ≤ min v (k:ℝ) := le_min huv huk
      have he : P.filter (fun n => n ≤ k) = shortPrimeInterval u (min v (k:ℝ)) := by
        ext p
        simp only [P,mem_filter,mem_shortPrimeInterval hu0 huv,
          mem_shortPrimeInterval hu0 hub,le_min_iff,Nat.cast_le]
        tauto
      rw [he]
      exact hsub (min v (k:ℝ)) hub (min_le_left _ _)
    · have he : P.filter (fun n => n ≤ k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,hpk⟩ := mem_filter.mp hp
        exact huk ((hpP hp).2.1.le.trans (Nat.cast_le.mpr hpk))
      rw [he,sum_empty,norm_zero]
      exact hK
  refine ⟨hsub v huv le_rfl,?_⟩
  calc
    _ ≤ 2*Real.log (L:ℝ)*K := shortSliceLogWeight_norm_le P L hL hP hpos a hK hprefix
    _ ≤ 2*Real.log (2*N)*K := by
      have hLp : (0:ℝ) < L := by exact_mod_cast (show 0 < L from hL)
      have hLN : (L:ℝ) ≤ 2*N := Nat.floor_le (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_log hLp hLN) (by norm_num)) hK
end
end H1LowTail
end
/- H1CZeroPrimeSlicesSW -/
section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.PrimeConditions
namespace H1LowTail
section
theorem weightedDilatedPrimeSlicesSW (hInput : TailSharedZero.Interval185) {ι : Type*} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (I : Finset ι) (m : ι → ℕ) (u v : ι → ℝ) (α γ : ι → ℂ),
        (∀ i ∈ I, 0 < m i ∧ Real.exp (Real.sqrt (Real.log N)) ≤ N/(m i:ℝ) ∧
          N/(m i:ℝ) ≤ u i ∧ u i ≤ v i ∧ v i ≤ 2*(N/(m i:ℝ))) →
        ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^B →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ i ∈ I, (α i * (∑ p ∈ shortPrimeInterval (u i) (v i), χ ((m i*p : ℕ) : ZMod q)) +
            γ i * ∑ p ∈ shortPrimeInterval (u i) (v i),
              Real.log (p:ℝ) • χ ((m i*p : ℕ) : ZMod q))‖ ≤
          (C*N/(Real.log N)^A) *
            ∑ i ∈ I, ((‖α i‖+2*Real.log (2*N)*‖γ i‖)/(m i:ℝ)) := by
  obtain ⟨C,hC,hSW⟩ := (dilatedPrimeSlice_character_siegelWalfisz hInput) hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW] with N hN
  intro I m u v α γ hI q hq hqB χ hχ
  let X (i : ι) := ∑ p ∈ shortPrimeInterval (u i) (v i), χ ((m i*p : ℕ) : ZMod q)
  let Y (i : ι) := ∑ p ∈ shortPrimeInterval (u i) (v i),
    Real.log (p:ℝ) • χ ((m i*p : ℕ) : ZMod q)
  change ‖∑ i ∈ I, (α i*X i+γ i*Y i)‖ ≤ _
  calc
    _ ≤ ∑ i ∈ I, ‖α i*X i+γ i*Y i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ I,
        (C*N/(Real.log N)^A)*((‖α i‖+2*Real.log (2*N)*‖γ i‖)/(m i:ℝ)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hm,hscale,hTu,huv,hvT⟩ := hI i hi
      obtain ⟨hX,hY⟩ := hN (m i) (u i) (v i) hm hscale hTu huv hvT q hq hqB χ hχ
      calc
        _ ≤ ‖α i‖*‖X i‖ + ‖γ i‖*‖Y i‖ := by simpa only [norm_mul] using norm_add_le (α i*X i) (γ i*Y i)
        _ ≤ ‖α i‖*(C*(N/(m i:ℝ))/(Real.log N)^A) +
              ‖γ i‖*(2*Real.log (2*N)*(C*(N/(m i:ℝ))/(Real.log N)^A)) :=
          add_le_add (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
        _ = _ := by ring
    _ = _ := (mul_sum _ _ _).symm
end
end H1LowTail
end
/- H1CZeroSliceHarmonic -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1LowTail
theorem shortSliceHarmonicMass_le {ι K : Type*} [Fintype ι] [Fintype K]
    (P : Finset (K × (ι → ℕ))) (N : ℕ)
    (hP : ∀ z ∈ P, ∀ j, z.2 j ∈ Icc 1 N) :
    (∑ z ∈ P, 1/((∏ j, z.2 j : ℕ):ℝ)) ≤
      (Fintype.card K:ℝ) * (∑ n ∈ Icc 1 N, 1/(n:ℝ))^(Fintype.card ι) := by
  let I := Icc 1 N
  let grid := Fintype.piFinset (fun _ : ι => I)
  have hsub : P ⊆ (univ : Finset K) ×ˢ grid := by
    intro z hz
    exact mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr (hP z hz)⟩
  have hinv (m : ι → ℕ) : 1/((∏ j, m j : ℕ):ℝ) = ∏ j, 1/(m j:ℝ) := by
    simp only [Nat.cast_prod,one_div,prod_inv_distrib]
  have hgrid : (∑ m ∈ grid, ∏ j, 1/(m j:ℝ)) =
      (∑ n ∈ I, 1/(n:ℝ))^(Fintype.card ι) := by
    unfold grid
    rw [← prod_univ_sum (fun _ : ι => I) (fun _ n => 1/(n:ℝ))]
    simp
  calc
    _ = ∑ z ∈ P, ∏ j, 1/(z.2 j:ℝ) := sum_congr rfl (fun z _ => hinv z.2)
    _ ≤ ∑ z ∈ (univ : Finset K) ×ˢ grid, ∏ j, 1/(z.2 j:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ =>
        prod_nonneg (fun j _ => div_nonneg zero_le_one (Nat.cast_nonneg (z.2 j))))
    _ = _ := by
      rw [sum_product]
      simp only [hgrid,sum_const,nsmul_eq_mul,card_univ,I]
end H1LowTail
end
end
/- H1CZeroShortBoxSW -/
section
open Filter Finset
open scoped BigOperators Topology
open TwinH2.PrimeConditions
namespace H1LowTail
theorem heathBrownShortCoefficient_characterSum {ι : Type*} [Fintype ι] {q : ℕ}
    (T : Finset (ι → ℕ)) (kind : ι → HeathBrownFactorWeight) (N : ℕ) (β : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q)
    (hT : ∀ w ∈ T, (∏ j, w j) ∈ Icc 1 N)
    (hβ : ∀ n ∈ Icc 1 N, β n =
      ∑ w ∈ T.filter (fun w => (∏ j, w j) = n), ∏ j, (kind j).eval (w j)) :
    (∑ n ∈ Icc 1 N, (β n:ℂ)*χ (n:ZMod q)) =
      ∑ w ∈ T, (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q) := by
  classical
  let product (w : ι → ℕ) := ∏ j, w j
  let weight (w : ι → ℕ) : ℝ := ∏ j, (kind j).eval (w j)
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ w ∈ T.filter (fun w => product w = n),
          (weight w:ℂ)*χ (n:ZMod q) := by
      refine sum_congr rfl (fun n hn => ?_)
      rw [hβ n hn,Complex.ofReal_sum,sum_mul]
    _ = ∑ n ∈ Icc 1 N, ∑ w ∈ T.filter (fun w => product w = n),
          (weight w:ℂ)*χ (product w:ZMod q) := by
      refine sum_congr rfl (fun _ _ => sum_congr rfl (fun w hw => ?_))
      rw [(mem_filter.mp hw).2]
    _ = _ := sum_fiberwise_of_maps_to hT (fun w => (weight w:ℂ)*χ (product w:ZMod q))
section
theorem heathBrownShortBox_character_siegelWalfisz (hInput : TailSharedZero.Interval185) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (T : Finset (ι → ℕ)) (lo hi : ι → ℝ) (Z : ℝ) (kind : ι → HeathBrownFactorWeight),
      2 * Real.exp (Real.sqrt (Real.log N)) ≤ Z →
      (∀ w, w ∈ T ↔
        (∀ j, lo j < (w j:ℝ) ∧ (w j:ℝ) ≤ hi j) ∧
        N < ((∏ j, w j : ℕ):ℝ) ∧ ((∏ j, w j : ℕ):ℝ) ≤ 2*N ∧
        Squarefree (∏ j, w j) ∧ ∀ r : ℕ, r.Prime → r ∣ (∏ j, w j) → Z < (r:ℝ)) →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∃ I : Finset (ι × (ι → ℕ)),
        (∀ b ∈ I, ∀ j, b.2 j ∈ Icc 1 ⌊2*N⌋₊) ∧
        ‖∑ w ∈ T, (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q)‖ ≤
          (C*N/(Real.log N)^A) * ∑ b ∈ I,
            ((|(heathBrownSliceWeights kind b.1 b.2).1| +
              2*Real.log (2*N)*|(heathBrownSliceWeights kind b.1 b.2).2|) /
              ((∏ j, b.2 j : ℕ):ℝ)) := by
  classical
  obtain ⟨C,hC,hSW⟩ := weightedDilatedPrimeSlicesSW hInput (ι:=ι × (ι → ℕ)) hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW, eventually_ge_atTop (1:ℝ)] with N hN hN₀
  intro T lo hi Z kind hZ hT q hq hqB χ hχ
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hN₀
  have hs (w : ι → ℕ) (hw : w ∈ T) : Squarefree (∏ j, w j) := ((hT w).mp hw).2.2.2.1
  have hgt (w : ι → ℕ) (hw : w ∈ T) : 1 < (∏ j, w j) := by
    have h := hN₀.trans_lt ((hT w).mp hw).2.1
    exact_mod_cast h
  obtain ⟨I,P,hI,hP,hSum⟩ := heathBrownPrimeFibers_reindex T kind χ hs hgt
  let c (b : ι × (ι → ℕ)) : ℕ := ∏ j, b.2 j
  let α (b : ι × (ι → ℕ)) : ℂ := (heathBrownSliceWeights kind b.1 b.2).1
  let γ (b : ι × (ι → ℕ)) : ℂ := (heathBrownSliceWeights kind b.1 b.2).2
  have hFiber (b : ι × (ι → ℕ)) (hb : b ∈ I) :
      ∃ u v : ℝ, 0 < c b ∧ Real.exp (Real.sqrt (Real.log N)) ≤ N/(c b:ℝ) ∧
        N/(c b:ℝ) ≤ u ∧ u ≤ v ∧ v ≤ 2*N/(c b:ℝ) ∧ P b = shortPrimeInterval u v :=
    heathBrownPrimeFiber_interval T lo hi N Z hn hZ hT b.1 b.2 (P b) ((hI b).mp hb) (hP b)
  choose! u v hInterval using hFiber
  have hScale (b : ι × (ι → ℕ)) (hb : b ∈ I) :
      0 < c b ∧ Real.exp (Real.sqrt (Real.log N)) ≤ N/(c b:ℝ) ∧
        N/(c b:ℝ) ≤ u b ∧ u b ≤ v b ∧ v b ≤ 2*(N/(c b:ℝ)) := by
    obtain ⟨hp,hscale,hl,hlu,hh,_⟩ := hInterval b hb
    exact ⟨hp,hscale,hl,hlu,by simpa only [mul_div_assoc] using hh⟩
  have hBound := hN I c u v α γ hScale q hq hqB χ hχ
  have hsumIntervals :
      (∑ w ∈ T, (((∏ j, (kind j).eval (w j)):ℝ):ℂ) * χ (((∏ j, w j):ℕ):ZMod q)) =
        ∑ b ∈ I,
          (α b * (∑ p ∈ shortPrimeInterval (u b) (v b), χ ((c b*p:ℕ):ZMod q)) +
          γ b * (∑ p ∈ shortPrimeInterval (u b) (v b), Real.log (p:ℝ) • χ ((c b*p:ℕ):ZMod q))) := by
    rw [hSum]
    refine sum_congr rfl ?_
    intro b hb
    rw [(hInterval b hb).2.2.2.2.2]
  refine ⟨I, ?_, ?_⟩
  · intro b hb j
    obtain ⟨p,hp⟩ := (hI b).mp hb
    obtain ⟨hw,hprime,_⟩ := (hP b p).mp hp
    have hN₂ := ((hT _).mp hw).2.2.1
    rw [reinsertLargestPrime_prod] at hN₂
    have hc : 0 < c b := (hScale b hb).1
    have hdvd : b.2 j ∣ c b := dvd_prod_of_mem b.2 (mem_univ j)
    have hjpos : 0 < b.2 j := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he] at hdvd
      obtain ⟨r,hr⟩ := hdvd
      exact hc.ne' (by simpa only [zero_mul] using hr)
    have hc_le : c b ≤ c b*p := calc
      c b = c b*1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left (c b) (show 1 ≤ p from hprime.pos)
    have hj_le := (Nat.le_of_dvd hc hdvd).trans hc_le
    have hjR : (b.2 j:ℝ) ≤ ((c b*p:ℕ):ℝ) := by exact_mod_cast hj_le
    exact mem_Icc.mpr ⟨hjpos,Nat.le_floor (hjR.trans hN₂)⟩
  · rw [hsumIntervals]
    simpa only [α,γ,c,Complex.norm_real,Real.norm_eq_abs] using hBound
end
private theorem heathBrownSliceWeights_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kind : ι → HeathBrownFactorWeight) (i : ι) (m : ι → ℕ) {H : ℝ} (hH : 1 ≤ H)
    (hlog : ∀ j, 0 ≤ Real.log (m j:ℝ) ∧ Real.log (m j:ℝ) ≤ H) :
    |(heathBrownSliceWeights kind i m).1| ≤ H^(Fintype.card ι) ∧
      |(heathBrownSliceWeights kind i m).2| ≤ H^((univ.erase i).card) := by
  let s := (univ : Finset ι).erase i
  let w := ∏ j ∈ s, (kind j).eval (m j)
  have hH₀ : 0 ≤ H := (by norm_num : (0:ℝ) ≤ 1).trans hH
  have hμ (j : ι) : |(ArithmeticFunction.moebius (m j):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m j))
  have hweight (j : ι) : |(kind j).eval (m j)| ≤ H := by
    cases hj : kind j with
    | constant => simpa only [hj,HeathBrownFactorWeight.eval,abs_one] using hH
    | moebius =>
      simpa only [hj,HeathBrownFactorWeight.eval] using (hμ j).trans hH
    | logarithm =>
      simpa only [hj,HeathBrownFactorWeight.eval,abs_of_nonneg (hlog j).1] using (hlog j).2
  have hw : |w| ≤ H^s.card := by
    change |∏ j ∈ s, (kind j).eval (m j)| ≤ H^s.card
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _j ∈ s, H := prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hweight j)
      _ = _ := by simp
  have hpows : H^s.card*H = H^(Fintype.card ι) := by
    rw [← pow_succ]
    congr 1
    simpa only [s,card_univ] using card_erase_add_one (mem_univ i)
  have hwsmall : |w| ≤ H^(Fintype.card ι) :=
    hw.trans (by rw [← hpows]; exact le_mul_of_one_le_right (pow_nonneg hH₀ _) hH)
  cases hi : kind i with
  | constant =>
    simpa only [heathBrownSliceWeights,hi,abs_zero] using
      And.intro hwsmall (pow_nonneg hH₀ s.card)
  | moebius =>
    have habs : |-(ArithmeticFunction.moebius (m i):ℝ)*w| ≤ H^(Fintype.card ι) := by
      rw [abs_mul,abs_neg]
      calc
        _ ≤ 1*|w| := mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hwsmall
    simpa only [heathBrownSliceWeights,hi,abs_zero] using
      And.intro habs (pow_nonneg hH₀ s.card)
  | logarithm =>
    have habs : |Real.log (m i:ℝ)*w| ≤ H^(Fintype.card ι) := by
      rw [abs_mul,abs_of_nonneg (hlog i).1,← hpows,mul_comm (H^s.card) H]
      exact mul_le_mul (hlog i).2 hw (abs_nonneg _) hH₀
    simpa only [heathBrownSliceWeights,hi] using And.intro habs hw
theorem heathBrownShortBoxSliceMass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kind : ι → HeathBrownFactorWeight) {N : ℝ} (hN : 1 ≤ N) (I : Finset (ι × (ι → ℕ)))
    (hI : ∀ b ∈ I, ∀ j, b.2 j ∈ Icc 1 ⌊2*N⌋₊) :
    let H := max 1 (Real.log (2*N))
    (∑ b ∈ I, ((|(heathBrownSliceWeights kind b.1 b.2).1| +
      2*Real.log (2*N)*|(heathBrownSliceWeights kind b.1 b.2).2|) / ((∏ j, b.2 j : ℕ):ℝ))) ≤
      (3*H^(Fintype.card ι)) * ((Fintype.card ι:ℝ) *
        (∑ j ∈ Icc 1 ⌊2*N⌋₊, 1/(j:ℝ))^(Fintype.card ι)) := by
  classical
  let H := max 1 (Real.log (2*N))
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ : 0 ≤ H := (by norm_num : (0:ℝ) ≤ 1).trans hH
  have hterm (b : ι × (ι → ℕ)) (hb : b ∈ I) :
      |(heathBrownSliceWeights kind b.1 b.2).1| +
        2*Real.log (2*N)*|(heathBrownSliceWeights kind b.1 b.2).2| ≤ 3*H^(Fintype.card ι) := by
    have hm (j : ι) := mem_Icc.mp (hI b hb j)
    have hlog (j : ι) : 0 ≤ Real.log (b.2 j:ℝ) ∧ Real.log (b.2 j:ℝ) ≤ H := by
      have hj : (1:ℝ) ≤ b.2 j := by exact_mod_cast (hm j).1
      have hjFloor : (b.2 j:ℝ) ≤ (⌊2*N⌋₊:ℝ) := by exact_mod_cast (hm j).2
      have hj₂ : (b.2 j:ℝ) ≤ 2*N := hjFloor.trans (Nat.floor_le (by linarith))
      exact ⟨Real.log_nonneg hj, (Real.log_le_log (by linarith) hj₂).trans (le_max_right _ _)⟩
    obtain ⟨hα,hγ⟩ := heathBrownSliceWeights_abs_le kind b.1 b.2 hH hlog
    have hpow : H^((univ.erase b.1).card)*H = H^(Fintype.card ι) := by
      rw [← pow_succ]
      congr 1
      simpa only [card_univ] using card_erase_add_one (mem_univ b.1)
    calc
      _ ≤ H^(Fintype.card ι) + (2*H)*H^((univ.erase b.1).card) := by
        apply add_le_add hα
        exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
          hγ (abs_nonneg _) (by positivity)
      _ = 3*H^(Fintype.card ι) := by rw [← hpow]; ring
  dsimp only
  calc
    _ ≤ ∑ b ∈ I, (3*H^(Fintype.card ι)) * (1/((∏ j, b.2 j : ℕ):ℝ)) := by
      apply sum_le_sum
      intro b hb
      simpa only [div_eq_mul_inv,one_mul] using
        (mul_le_mul_of_nonneg_right (hterm b hb) (by positivity :
          0 ≤ (((∏ j, b.2 j : ℕ):ℝ))⁻¹))
    _ = (3*H^(Fintype.card ι)) * (∑ b ∈ I, 1/((∏ j, b.2 j : ℕ):ℝ)) :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (shortSliceHarmonicMass_le I ⌊2*N⌋₊ hI) (by positivity)
end H1LowTail
end
/- H1BTypeIIFullLevelShortCharacter -/
section
noncomputable section
open Filter Finset TwinH2.CommonModulusLS
open scoped BigOperators Topology Classical
namespace H1LowTail
section
theorem eventually_heathBrownShortCoefficient_character_logSaving (hInput : TailSharedZero.Interval185)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℝ in atTop,
      ∀ (T : Finset (ι → ℕ)) (lo hi : ι → ℝ) (Z : ℝ) (kind : ι → HeathBrownFactorWeight),
      2*Real.exp (Real.sqrt (Real.log N)) ≤ Z →
      (∀ w, w ∈ T ↔
        (∀ j, lo j < (w j : ℝ) ∧ (w j : ℝ) ≤ hi j) ∧
        N < ((∏ j, w j : ℕ) : ℝ) ∧ ((∏ j, w j : ℕ) : ℝ) ≤ 2*N ∧
        Squarefree (∏ j, w j) ∧ ∀ p : ℕ, p.Prime → p ∣ (∏ j, w j) → Z < (p : ℝ)) →
      ∀ β : ℕ → ℝ,
      (∀ n ∈ Icc 1 ⌊2*N⌋₊, β n =
        ∑ w ∈ T.filter (fun w => (∏ j, w j) = n), ∏ j, (kind j).eval (w j)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log N)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 ⌊2*N⌋₊, (β n : ℂ)*χ (n : ZMod q)‖ ≤ C*N/(Real.log N)^A := by
  let k := Fintype.card ι
  obtain ⟨C,hC,hSW⟩ := heathBrownShortBox_character_siegelWalfisz hInput (ι := ι)
    (A := ((A+2*k : ℕ) : ℝ)) (B := (B : ℝ)) (by positivity) (by positivity)
  let K := (3 : ℝ)*(k : ℝ)*(6 : ℝ)^k
  refine ⟨C*K+1, by dsimp only [K]; positivity, ?_⟩
  filter_upwards [hSW, eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with N hAt hN hL
  let L := Real.log N
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₀ : 0 < N := by linarith
  intro T lo hi Z kind hZ hT β hβ q hq hqB χ hχ
  have hP (w : ι → ℕ) (hw : w ∈ T) : (∏ j, w j) ∈ Icc 1 ⌊2*N⌋₊ := by
    obtain ⟨_, hlow, hhigh, _, _⟩ := (hT w).mp hw
    exact mem_Icc.mpr ⟨Nat.cast_pos.mp (hN₀.trans hlow), Nat.le_floor hhigh⟩
  rw [heathBrownShortCoefficient_characterSum T kind _ β χ hP hβ]
  obtain ⟨I,hI,hBound⟩ := hAt T lo hi Z kind hZ hT q hq
    (by simpa only [Real.rpow_natCast] using hqB) χ hχ
  rw [Real.rpow_natCast] at hBound
  have hlog : Real.log (2*N) ≤ 2*L := by
    rw [Real.log_mul (by norm_num) hN₀.ne']
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN]
  have hH : max 1 (Real.log (2*N)) ≤ 2*L := max_le (by linarith only [hL]) hlog
  have hfloor : (1 : ℝ) ≤ (⌊2*N⌋₊ : ℕ) := by
    have h : (1 : ℕ) ≤ ⌊2*N⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ 2*N by push_cast; linarith)
    exact_mod_cast h
  have hfloor_log : Real.log (⌊2*N⌋₊ : ℕ) ≤ Real.log (2*N) :=
    Real.log_le_log (zero_lt_one.trans_le hfloor) (Nat.floor_le (by positivity))
  have hHarmonic : (∑ j ∈ Icc 1 ⌊2*N⌋₊, 1/(j : ℝ)) ≤ 3*L :=
    (common_harmonic_sum_le _).trans (by linarith only [hfloor_log,hlog,hL])
  have hMass := heathBrownShortBoxSliceMass_le kind (show 1 ≤ N by linarith) I hI
  dsimp only at hMass
  calc
    _ ≤ (C*N/L^(A+2*k)) * ((3*(max 1 (Real.log (2*N)))^k) *
        ((k : ℝ)*(∑ j ∈ Icc 1 ⌊2*N⌋₊, 1/(j : ℝ))^k)) :=
      hBound.trans (mul_le_mul_of_nonneg_left hMass (by positivity))
    _ ≤ (C*N/L^(A+2*k)) * ((3*(2*L)^k)*((k : ℝ)*(3*L)^k)) := by
      gcongr
    _ = (C*K)*N/L^A := by
      dsimp only [K]
      rw [show (6 : ℝ) = 2*3 by norm_num]
      rw [pow_add, pow_mul]
      simp only [mul_pow]
      field_simp [hL₀.ne']
      ring
    _ ≤ _ := by gcongr; linarith
end
end H1LowTail
end
end
/- H1BTypeIIFullLevelRoughCutoff -/
section
noncomputable section
open Filter
open scoped Topology
namespace H1Tail.TypeIII
theorem eventually_roughOrdered_integerCutoff (B : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      let z := ⌈roughSiftingThreshold x⌉₊-1
      1 ≤ z ∧ (Real.log x)^B ≤ (z : ℝ) ∧
      (∀ N : ℝ, 1 ≤ N → N ≤ x → 2*Real.exp (Real.sqrt (Real.log N)) ≤ (z : ℝ)) ∧
      ∀ p : ℕ, z < p ↔ roughSiftingThreshold x ≤ (p : ℝ) := by
  have hlarge : Tendsto (fun x : ℝ => (Real.log x)^(1/4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ),
    hlarge.eventually_ge_atTop (4*((B : ℝ)+4))] with x hx hL hu
  let L := Real.log x
  let u := L^(1/4 : ℝ)
  let Z := roughSiftingThreshold x
  let z := ⌈Z⌉₊-1
  have hx₀ : 0 < x := by linarith
  have hL₀ : 0 < L := by positivity
  have hu₀ : 0 < u := by dsimp only [u]; positivity
  have hBu : 4*(B : ℝ)+16 ≤ u := by linarith only [hu]
  have hu₁ : 1 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hlogL : Real.log L ≤ 4*u := by
    have h := Real.log_le_sub_one_of_pos hu₀
    dsimp only [u] at h
    rw [Real.log_rpow hL₀] at h
    linarith
  have hu₂ : u^2 = Real.sqrt L := by
    dsimp only [u]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hu₄ : u^4 = L := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    norm_num
  have hlogZ : Real.log Z = L/Real.log L := by
    dsimp only [Z, roughSiftingThreshold, L]
    rw [Real.log_rpow hx₀]
    ring
  have hroot : 2*u^2 ≤ Real.log Z := by
    rw [hlogZ, le_div_iff₀ (Real.log_pos hL), ← hu₄]
    calc
      _ ≤ 2*u^2*(4*u) := mul_le_mul_of_nonneg_left hlogL (by positivity)
      _ = u^3*8 := by ring
      _ ≤ u^3*u := by
        refine mul_le_mul_of_nonneg_left (show 8 ≤ u by linarith [Nat.cast_nonneg (α := ℝ) B])
          (by positivity)
      _ = _ := by ring
  have hBlog : (B : ℝ)*Real.log L ≤ u^2 := calc
    _ ≤ (B : ℝ)*(4*u) := mul_le_mul_of_nonneg_left hlogL (Nat.cast_nonneg _)
    _ = (4*(B : ℝ))*u := by ring
    _ ≤ u*u := mul_le_mul_of_nonneg_right (by linarith only [hBu]) hu₀.le
    _ = _ := by ring
  have h4 : Real.log 4 ≤ u^2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    have hu₄' : 4 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) B]
    nlinarith only [h,hu₄',mul_nonneg hu₀.le (sub_nonneg.mpr hu₁)]
  have hZ₀ : 0 < Z := Real.rpow_pos_of_pos hx₀ _
  have hlogCut : 2*L^B ≤ Z := by
    apply (Real.log_le_log_iff (by positivity) hZ₀).mp
    rw [Real.log_mul (by norm_num) (pow_pos hL₀ _).ne',Real.log_pow]
    have h2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ 4 by norm_num)
    linarith only [hroot,hBlog,h4,h2]
  have hZ2 : 2 ≤ Z := by nlinarith only [hlogCut,one_le_pow₀ hL.le (n := B)]
  have hceil : Z ≤ (⌈Z⌉₊ : ℝ) := Nat.le_ceil _
  have hceil₁ : 1 ≤ ⌈Z⌉₊ := by
    exact_mod_cast (show (1 : ℝ) ≤ (⌈Z⌉₊ : ℝ) by linarith)
  have hz : Z/2 ≤ (z : ℝ) := by
    dsimp only [z]
    rw [Nat.cast_sub hceil₁, Nat.cast_one]
    linarith
  refine ⟨?_,by linarith only [hlogCut,hz],?_,?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ (z : ℝ) by linarith)
  · intro N hN hNx
    have hNs : Real.sqrt (Real.log N) ≤ u^2 := by
      rw [hu₂]
      exact Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hNx)
    have hExp : 4*Real.exp (Real.sqrt (Real.log N)) ≤ Z := by
      apply (Real.log_le_log_iff (by positivity) hZ₀).mp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]
      linarith only [hroot,hNs,h4]
    linarith only [hExp,hz]
  · intro p
    change ⌈Z⌉₊-1 < p ↔ Z ≤ (p : ℝ)
    rw [← Nat.ceil_le]
    omega
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelOrderedCharacter -/
section
noncomputable section
open Filter Finset ArithmeticFunction H1LowTail
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
private theorem roughCutoff_product_coprime_iff (z : ℝ) (n : ℕ) :
    n.Coprime (roughSiftingPrimeProduct z) ↔
      ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ) := by
  refine ⟨fun h _ hp hd => roughSiftingThreshold_le_prime_of_coprime h hp hd,fun h => ?_⟩
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n.gcd (roughSiftingPrimeProduct z) ≠ 1 from hn)
  have hpP : p ∈ (roughSiftingPrimeProduct z).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,hd.trans (Nat.gcd_dvd_right _ _),(roughSiftingPrimeProduct_squarefree z).ne_zero⟩
  rw [roughSiftingPrimeProduct_primeFactors] at hpP
  exact (mem_filter.mp hpP).2.not_ge (h p hp (hd.trans (Nat.gcd_dvd_left _ _)))
theorem hardHBOrderedConvolution_eq_squarefreeBox
    (fs : List (ArithmeticFunction ℝ)) (P : ℕ) (z : ℕ) (N : ℝ)
    (lo hi : Fin fs.length → ℕ) (kind : Fin fs.length → HeathBrownFactorWeight)
    (hP : ∀ n : ℕ, n.Coprime P ↔ ∀ p : ℕ, p.Prime → p ∣ n → z < p)
    (hF : ∀ (i : Fin fs.length) (n : ℕ), 0 < n →
      fs[i.val] n = if lo i < n ∧ n ≤ hi i ∧ n.Coprime P then (kind i).eval n else 0) :
    let T := (Fintype.piFinset (fun i => Ioc (lo i) (hi i))).filter
      (fun w => N < ((∏ i, w i : ℕ) : ℝ) ∧ ((∏ i, w i : ℕ) : ℝ) ≤ 2*N ∧
        Squarefree (∏ i, w i) ∧ ∀ p : ℕ, p.Prime → p ∣ (∏ i, w i : ℕ) → z < p)
    ∀ n : ℕ, 0 < n →
      (if N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N ∧ Squarefree n ∧ n.Coprime P then fs.prod n else 0) =
        ∑ w ∈ T.filter (fun w => (∏ i, w i) = n), ∏ i, (kind i).eval (w i) := by
  intro T n hn
  let isInBand (m : ℕ) := N < (m : ℝ) ∧ (m : ℝ) ≤ 2*N ∧ Squarefree m ∧ m.Coprime P
  let U := (Fintype.piFinset (fun _ : Fin fs.length => n.divisors)).filter
    (fun w => (∏ i, w i) = n)
  have hU (w : Fin fs.length → ℕ) (hw : w ∈ U) :
      (∏ i, w i) = n ∧ ∀ i, 0 < w i ∧ w i ∣ n := by
    refine ⟨(mem_filter.mp hw).2, fun i => ?_⟩
    have hd := Fintype.mem_piFinset.mp (mem_filter.mp hw).1 i
    exact ⟨Nat.pos_of_mem_divisors hd, Nat.dvd_of_mem_divisors hd⟩
  have hT (w : Fin fs.length → ℕ) :
      w ∈ T.filter (fun w => (∏ i, w i) = n) ↔
        (∀ i, lo i < w i ∧ w i ≤ hi i) ∧ (∏ i, w i) = n ∧ isInBand n := by
    change w ∈ _ ↔ _
    simp only [T,mem_filter,Fintype.mem_piFinset,mem_Ioc,isInBand,hP]
    constructor
    · rintro ⟨⟨hbox,hband⟩,he⟩
      exact ⟨hbox,he,he ▸ hband⟩
    · rintro ⟨hbox,he,hband⟩
      exact ⟨⟨hbox,he.symm ▸ hband⟩,he⟩
  change (if isInBand n then fs.prod n else 0) = _
  by_cases hband : isInBand n
  · rw [if_pos hband,hardHBOrderedConvolution_apply_fin fs hn]
    have hsub : T.filter (fun w => (∏ i, w i) = n) ⊆ U := by
      intro w hw
      have he := ((hT w).mp hw).2.1
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩),he⟩
      rw [← he]
      exact dvd_prod_of_mem w (mem_univ i)
    have hcop (w : Fin fs.length → ℕ) (hw : w ∈ U) (i : Fin fs.length) :
        (w i).Coprime P := by
      apply (hP _).mpr
      intro p hp hd
      exact (hP n).mp hband.2.2.2 p hp (hd.trans ((hU w hw).2 i).2)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro w hw
      apply prod_congr rfl
      intro i _
      have hb := ((hT w).mp hw).1 i
      rw [hF i (w i) ((hU w (hsub hw)).2 i).1,if_pos ⟨hb.1,hb.2,hcop w (hsub hw) i⟩]
    · intro w hw hnot
      have hnbox : ¬ ∀ i, lo i < w i ∧ w i ≤ hi i :=
        fun hb => hnot ((hT w).mpr ⟨hb,(hU w hw).1,hband⟩)
      obtain ⟨i,hi'⟩ := not_forall.mp hnbox
      apply prod_eq_zero (mem_univ i)
      rw [hF i (w i) ((hU w hw).2 i).1]
      exact if_neg (fun h => hi' ⟨h.1,h.2.1⟩)
  · rw [if_neg hband]
    exact (sum_eq_zero (fun w hw => (hband ((hT w).mp hw).2.2).elim)).symm
section
theorem eventually_hardHBBoxAxis_squarefree_character_logSaving (hInput : TailSharedZero.Interval185) (k A B : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℝ in atTop,
      ∀ (P z y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ)) (labels : List Bool) (b : Bool),
      let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
      let axis := ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
      axis.length = k →
      (∀ B₀ ∈ boxes, ∃ lo hi : ℕ, B₀ = Ioc lo hi) →
      (∀ n : ℕ, n.Coprime P ↔ ∀ p : ℕ, p.Prime → p ∣ n → z < p) →
      2*Real.exp (Real.sqrt (Real.log N)) ≤ (z : ℝ) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log N)^B → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 ⌊2*N⌋₊,
        ((if N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N ∧ Squarefree n ∧ n.Coprime P then
            hardHBBoxAxis fs labels b n else 0 : ℝ) : ℂ)*χ (n : ZMod q)‖ ≤
        C*N/(Real.log N)^A := by
  obtain ⟨C,hC,hSW⟩ := eventually_heathBrownShortCoefficient_character_logSaving hInput (ι := Fin k) A B
  refine ⟨C,hC,?_⟩
  filter_upwards [hSW] with N hAt
  intro P z y j boxes labels b fs axis hk hBoxes hP hZ q hq hqB χ hχ
  obtain ⟨lo,hi,kind,hF⟩ := hardHBBoxAxis_factors P y j boxes labels b hBoxes
  subst k
  let T := (Fintype.piFinset (fun i => Ioc (lo i) (hi i))).filter
    (fun w => N < ((∏ i, w i : ℕ) : ℝ) ∧ ((∏ i, w i : ℕ) : ℝ) ≤ 2*N ∧
      Squarefree (∏ i, w i) ∧ ∀ p : ℕ, p.Prime → p ∣ (∏ i, w i : ℕ) → z < p)
  refine hAt T (fun i => lo i) (fun i => hi i) z kind hZ ?_ _ ?_ q hq hqB χ hχ
  · intro w
    simp only [T,mem_filter,Fintype.mem_piFinset,mem_Ioc,Nat.cast_lt,Nat.cast_le]
    rfl
  · intro n hn
    exact hardHBOrderedConvolution_eq_squarefreeBox axis P z N lo hi kind hP hF n (mem_Icc.mp hn).1
end
section
theorem eventually_hardHBBoxAxis_rough_squarefree_character_logSaving (hInput : TailSharedZero.Interval185)
    (k A B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ (N : ℝ), x^η ≤ N → N ≤ x →
      ∀ (y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ)) (labels : List Bool) (b : Bool),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let fs := hardHBBoxFunctions P (hardHBOrderedFunctions y j) boxes
      let axis := ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
      axis.length = k →
      (∀ B₀ ∈ boxes, ∃ lo hi : ℕ, B₀ = Ioc lo hi) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log N)^B → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 ⌊2*N⌋₊,
        ((if N < (n : ℝ) ∧ (n : ℝ) ≤ 2*N ∧ Squarefree n ∧ n.Coprime P then
            hardHBBoxAxis fs labels b n else 0 : ℝ) : ℂ)*χ (n : ZMod q)‖ ≤
        C*N/(Real.log N)^A := by
  obtain ⟨C,hC,hSW⟩ := (eventually_hardHBBoxAxis_squarefree_character_logSaving hInput) k A B
  obtain ⟨N₀,hAt⟩ := eventually_atTop.1 hSW
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_roughOrdered_integerCutoff 0,
    (tendsto_rpow_atTop hη).eventually_ge_atTop (max 1 N₀)] with x hZ hx
  intro N hxN hNx y j boxes labels b P fs axis hk hBoxes
  let z := ⌈roughSiftingThreshold x⌉₊-1
  have hNP : N₀ ≤ N := (le_max_right 1 N₀).trans (hx.trans hxN)
  have hN : 1 ≤ N := (le_max_left 1 N₀).trans (hx.trans hxN)
  have hP (n : ℕ) : n.Coprime P ↔ ∀ p : ℕ, p.Prime → p ∣ n → z < p :=
    (roughCutoff_product_coprime_iff _ n).trans
      (forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ => (hZ.2.2.2 p).symm)
  exact hAt N hNP P z y j boxes labels b hk hBoxes hP (hZ.2.2.1 N hN hNx)
end
end H1Tail.TypeIII
end
end
/- H1CZeroCrude -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem residueFiber_card_le (N q b : ℕ) :
    ((Icc 1 N).filter fun n => n.Coprime q ∧ Nat.ModEq q n b).card ≤ N/q+1 := by
  let F := (Icc 1 N).filter fun n => n.Coprime q ∧ Nat.ModEq q n b
  have hm : Set.MapsTo (fun n : ℕ => n/q) (F : Set ℕ) (range (N/q+1) : Set ℕ) := by
    intro n hn
    have hn' : n ∈ F := hn
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn').1).2))
  have hi : (F : Set ℕ).InjOn (fun n : ℕ => n/q) := by
    intro n hn m hm heq
    change n/q = m/q at heq
    have hn' : n ∈ F := hn
    have hm' : m ∈ F := hm
    have hmod : n % q = m % q :=
      (mem_filter.mp hn').2.2.trans (mem_filter.mp hm').2.2.symm
    calc
      n = n % q + q*(n/q) := (Nat.mod_add_div n q).symm
      _ = m % q + q*(m/q) := by rw [hmod,heq]
      _ = m := Nat.mod_add_div m q
  simpa only [card_range] using card_le_card_of_injOn (fun n : ℕ => n/q) hm hi
theorem shortVariance_nonneg (N q : ℕ) (β : ℕ → ℝ) :
    0 ≤ betaCovariance (Icc 1 N) β q q := by
  unfold betaCovariance
  exact sum_nonneg (fun b _ => mul_self_nonneg _)
theorem shortVariance_le_pointwise (N q : ℕ) (hq : 0 < q) (β : ℕ → ℝ) :
    betaCovariance (Icc 1 N) β q q ≤
      (((N/q:ℕ):ℝ)+1) * coprimeMass (Icc 1 N) (fun n => (β n)^2) q := by
  have hme :=
    beta_covariance_identity (Icc 1 N) β (q := q) (r := q) hq
  simp only [Nat.gcd_self, ← pow_two] at hme
  rw [← hme]
  calc
    _ ≤ ∑ b ∈ betaReducedResidues q, (betaResidueMass (Icc 1 N) β q q b)^2 :=
      sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ ≤ ∑ b ∈ betaReducedResidues q,
        (((N/q:ℕ):ℝ)+1) * betaResidueMass (Icc 1 N) (fun n => (β n)^2) q q b := by
      apply sum_le_sum
      intro b _
      let F := (Icc 1 N).filter fun n => n.Coprime q ∧ Nat.ModEq q n b
      have hF : (F.card : ℝ) ≤ ((N/q:ℕ):ℝ)+1 := by
        exact_mod_cast residueFiber_card_le N q b
      have hcs : (∑ n ∈ F, β n)^2 ≤ (F.card : ℝ) * ∑ n ∈ F, (β n)^2 := by
        simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
          (sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) β)
      simp only [betaResidueMass, ← sum_filter]
      exact hcs.trans (mul_le_mul_of_nonneg_right hF (sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = _ := by
      rw [← mul_sum, sum_betaResidueMass _ _ hq (dvd_refl q)]
theorem shortVariance_le_pointwise_uniform (N q : ℕ) (hq : 0 < q) (β : ℕ → ℝ) {B : ℝ}
    (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B) :
    betaCovariance (Icc 1 N) β q q ≤ (((N/q:ℕ):ℝ)+1) * (N:ℝ)*B^2 := by
  calc
    _ ≤ (((N/q:ℕ):ℝ)+1) * coprimeMass (Icc 1 N) (fun n => (β n)^2) q :=
      shortVariance_le_pointwise N q hq β
    _ ≤ (((N/q:ℕ):ℝ)+1) * ((N:ℝ)*B^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold coprimeMass
      calc
        _ ≤ ∑ n ∈ Icc 1 N, B^2 := by
          apply sum_le_sum
          intro n hn
          split_ifs
          · change (β n)^2 ≤ B^2
            rw [← sq_abs (β n)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hβ n hn) 2
          · exact sq_nonneg _
        _ = _ := by simp
    _ = _ := by ring
end H1LowTail
end
end
/- H1CZeroMask -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem primeFactorCount_le_log2 {j Q : ℕ} (hj : 0 < j) (hjQ : j ≤ Q) :
    j.primeFactors.card ≤ Q.log2 := by
  rw [Nat.log2_eq_log_two]
  apply Nat.le_log_of_pow_le Nat.one_lt_two
  calc
    2^j.primeFactors.card = ∏ p ∈ j.primeFactors, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ j.primeFactors, p :=
      prod_le_prod' (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ j := Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)
    _ ≤ Q := hjQ
private def removedShortCoefficient (β : ℕ → ℝ) (j n : ℕ) : ℝ :=
  if n.Coprime j then 0 else β n
theorem shortResidueMass_sub_mask_eq (P : Finset ℕ) (β : ℕ → ℝ) (S j b : ℕ) :
    betaResidueMass P β S S b - betaResidueMass P β (S*j) S b =
      betaResidueMass P (removedShortCoefficient β j) S S b := by
  unfold betaResidueMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [removedShortCoefficient,Nat.coprime_mul_iff_right]
  simp only [Nat.Coprime]
  by_cases h1 : n.gcd S = 1 <;> by_cases h2 : n.gcd j = 1 <;> by_cases h3 : Nat.ModEq S n b <;>
    simp [h1,h2,h3]
private theorem roughMasked_card_le (N Z j : ℕ) (hZ : 0 < Z) (hj : j ≠ 0) (P : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    (P.filter fun n => ¬ n.Coprime j).card ≤ j.primeFactors.card * (N/Z) := by
  let J := j.primeFactors.filter (fun p => Z ≤ p)
  let multiples := fun p : ℕ => (range (N+1)).filter (fun n => n ≠ 0 ∧ p ∣ n)
  have hsub : P.filter (fun n => ¬ n.Coprime j) ⊆ J.biUnion multiples := by
    intro n hn
    obtain ⟨hnP,hnj⟩ := mem_filter.mp hn
    have hnN := mem_Icc.mp (hP hnP)
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show n.gcd j ≠ 1 from hnj)
    have hpn := hpd.trans (Nat.gcd_dvd_left n j)
    have hpj := hpd.trans (Nat.gcd_dvd_right n j)
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpj,hj⟩,
      hrough n hnP p hp hpn⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnN.2),
        Nat.ne_of_gt hnN.1,hpn⟩⟩
  calc
    _ ≤ (J.biUnion multiples).card := card_le_card hsub
    _ ≤ J.card*(N/Z) := by
      apply card_biUnion_le_card_mul
      intro p hp
      rw [show (multiples p).card = N/p from Nat.card_multiples' N p]
      exact Nat.div_le_div_left (mem_filter.mp hp).2 hZ
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
theorem roughShortCoprimeMask_l1 (N Z j : ℕ) (hZ : 0 < Z) (hj : j ≠ 0)
    (P : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    (β : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ n ∈ P, |β n| ≤ B) :
    (∑ n ∈ P, if n.Coprime j then 0 else |β n|) ≤
      B * (j.primeFactors.card : ℝ) * ((N/Z:ℕ):ℝ) := by
  have hf :
      (∑ n ∈ P, if n.Coprime j then 0 else |β n|) =
        ∑ n ∈ P.filter (fun n => ¬ n.Coprime j), |β n| := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Coprime j <;> simp [h]
  rw [hf]
  calc
    _ ≤ ∑ n ∈ P.filter (fun n => ¬ n.Coprime j), B :=
      sum_le_sum (fun n hn => hβ n (mem_filter.mp hn).1)
    _ = ((P.filter (fun n => ¬ n.Coprime j)).card : ℝ)*B := by simp
    _ ≤ ((j.primeFactors.card : ℝ)*((N/Z:ℕ):ℝ))*B := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast roughMasked_card_le N Z j hZ hj P hP hrough
    _ = _ := by ring
theorem roughShortCharacterMask_loss (N Z j : ℕ) (hZ : 0 < Z) (hj : j ≠ 0) (P : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    (β : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ n ∈ P, |β n| ≤ B)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖(∑ n ∈ P, (β n:ℂ)*χ (n : ZMod q)) -
      ∑ n ∈ P.filter (fun n => n.Coprime j), (β n:ℂ)*χ (n : ZMod q)‖ ≤
      B * (j.primeFactors.card : ℝ) * ((N/Z:ℕ):ℝ) := by
  rw [sum_filter, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum ?_).trans (roughShortCoprimeMask_l1 N Z j hZ hj P hP hrough β hB hβ)
  intro n _
  by_cases hnj : n.Coprime j
  · simp only [if_pos hnj, sub_self,norm_zero,le_rfl]
  · simp only [if_neg hnj,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (χ.norm_le_one (n : ZMod q)) (abs_nonneg (β n))
end H1LowTail
end
end
/- H1CZeroMaskedCovariance -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem centeredShortMask_eq (P : Finset ℕ) (β : ℕ → ℝ)
    {S : ℕ} (hS : 0 < S) (j b : ℕ) :
    betaResidueMass P β (S*j) S b - coprimeMass P β (S*j)/(S.totient:ℝ) =
      (betaResidueMass P β S S b - coprimeMass P β S/(S.totient:ℝ)) -
        (betaResidueMass P (removedShortCoefficient β j) S S b -
          coprimeMass P (removedShortCoefficient β j) S/(S.totient:ℝ)) := by
  have ht : coprimeMass P β S - coprimeMass P β (S*j) =
      coprimeMass P (removedShortCoefficient β j) S := by
    rw [← sum_betaResidueMass P β hS (dvd_refl S),
      ← sum_betaResidueMass P β hS (dvd_mul_right S j),
      ← sum_betaResidueMass P (removedShortCoefficient β j) hS (dvd_refl S),
      ← sum_sub_distrib]
    exact sum_congr rfl (fun u _ => shortResidueMass_sub_mask_eq P β S j u)
  rw [← shortResidueMass_sub_mask_eq P β S j b, ← ht]
  ring
theorem shortCovariance_le_commonVariance (P : Finset ℕ) (β : ℕ → ℝ)
    {S j₁ j₂ : ℕ} (hS : 0 < S) (hj : j₁.Coprime j₂) :
    |betaCovariance P β (S*j₁) (S*j₂)| ≤ 2*betaCovariance P β S S +
      betaCovariance P (removedShortCoefficient β j₁) S S +
      betaCovariance P (removedShortCoefficient β j₂) S S := by
  let X (b : ℕ) := betaResidueMass P β S S b - coprimeMass P β S/(S.totient:ℝ)
  let E (j b : ℕ) := betaResidueMass P (removedShortCoefficient β j) S S b -
    coprimeMass P (removedShortCoefficient β j) S/(S.totient:ℝ)
  have hG : (S*j₁).gcd (S*j₂) = S := by rw [Nat.gcd_mul_left,hj.gcd_eq_one,mul_one]
  have hC : betaCovariance P β (S*j₁) (S*j₂) =
      ∑ b ∈ betaReducedResidues S, (X b - E j₁ b)*(X b - E j₂ b) := by
    simp only [betaCovariance,hG,X,E,centeredShortMask_eq P β hS j₁,centeredShortMask_eq P β hS j₂]
  rw [hC]
  calc
    _ ≤ ∑ b ∈ betaReducedResidues S, |(X b - E j₁ b)*(X b - E j₂ b)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ betaReducedResidues S, (2*(X b)^2 + (E j₁ b)^2 + (E j₂ b)^2) :=
      sum_le_sum (fun b _ => abs_centered_product_le (X b) (E j₁ b) (E j₂ b))
    _ = _ := by
      simp only [X,E,betaCovariance,Nat.gcd_self,pow_two,sum_add_distrib,mul_sum]
private theorem shortRemovedVariance_le (N Z j S : ℕ) (β : ℕ → ℝ)
    (hZ : 0 < Z) (hj : j ≠ 0) (hS : 0 < S) {B : ℝ}
    (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    betaCovariance (Icc 1 N) (removedShortCoefficient β j) S S ≤
      (((N/S:ℕ):ℝ)+1)*(B^2*(j.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ)) := by
  let I := Icc 1 N
  let P := I.filter (fun n => β n ≠ 0)
  let f : ℕ → ℝ := fun n => if n.Coprime j then 0 else |(β n)^2|
  have hP : P ⊆ I := filter_subset _ _
  have he : (∑ n ∈ P, f n) = ∑ n ∈ I, f n := by
    apply sum_subset hP
    intro n hn hnp
    have hz : β n = 0 := by
      by_contra h
      exact hnp (mem_filter.mpr ⟨hn,h⟩)
    simp [f,hz]
  have hm : coprimeMass I (fun n => (removedShortCoefficient β j n)^2) S ≤
      ∑ n ∈ I, f n := by
    unfold coprimeMass
    apply sum_le_sum
    intro n _
    simp only [removedShortCoefficient,f,Nat.Coprime]
    by_cases h1 : n.gcd S = 1 <;> by_cases h2 : n.gcd j = 1 <;>
      simp [h1,h2,sq_nonneg]
  have hf := roughShortCoprimeMask_l1 N Z j hZ hj P hP
    (fun n hn => hrough n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    (fun n => (β n)^2) (sq_nonneg B)
    (fun n hn => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (β n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hβ n (hP hn)) 2)
  change (∑ n ∈ P, f n) ≤ _ at hf
  rw [he] at hf
  exact (shortVariance_le_pointwise N S hS (removedShortCoefficient β j)).trans
    (mul_le_mul_of_nonneg_left (hm.trans hf) (by positivity))
theorem roughShortCovariance_le_commonVariance (N Z S j₁ j₂ : ℕ) (β : ℕ → ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (h₁ : j₁ ≠ 0) (h₂ : j₂ ≠ 0)
    (hj : j₁.Coprime j₂) {B : ℝ} (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    |betaCovariance (Icc 1 N) β (S*j₁) (S*j₂)| ≤
      2*betaCovariance (Icc 1 N) β S S +
      (((N/S:ℕ):ℝ)+1)*(B^2*((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))*((N/Z:ℕ):ℝ)) := by
  refine (shortCovariance_le_commonVariance (Icc 1 N) β hS hj).trans ?_
  have hh1 := shortRemovedVariance_le N Z j₁ S β hZ h₁ hS hβ hrough
  have hh2 := shortRemovedVariance_le N Z j₂ S β hZ h₂ hS hβ hrough
  calc
    _ ≤ 2*betaCovariance (Icc 1 N) β S S + _ + _ :=
      add_le_add (add_le_add le_rfl hh1) hh2
    _ = _ := by ring
end H1LowTail
end
end
/- H1CZeroCenteredSum -/
section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedRoughZeroMode_le (N Z S j₁ j₂ : ℕ) (β : ℕ → ℝ) (M : ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (h₁ : 0 < j₁) (h₂ : 0 < j₂)
    (hj : j₁.Coprime j₂) {B : ℝ} (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    |∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
      β n₁*β n₂*unitCenteredZeroMode M (S*j₁) (S*j₂) n₁ n₂| ≤
      |M*dyadicCutoffMass/((S*j₁).lcm (S*j₂):ℝ)| *
        (2*betaCovariance (Icc 1 N) β S S +
          (((N/S:ℕ):ℝ)+1)*(B^2*((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))*((N/Z:ℕ):ℝ))) := by
  rw [weightedZeroMode_eq_covariance (Icc 1 N) β M (Nat.mul_pos hS h₁),abs_mul]
  exact mul_le_mul_of_nonneg_left
    (roughShortCovariance_le_commonVariance N Z S j₁ j₂ β hZ hS h₁.ne' h₂.ne' hj hβ hrough)
    (abs_nonneg _)
end H1LowTail
end
end
/- H1CZeroModuliAverage -/
section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedRoughZeroMode_moduli_le (N Z S Q : ℕ) (β : ℕ → ℝ) (M : ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (J₁ J₂ : Finset ℕ)
    (hJ₁ : J₁ ⊆ Icc 1 Q) (hJ₂ : J₂ ⊆ Icc 1 Q)
    (weight₁ weight₂ : ℕ → ℝ) (hweight₁ : ∀ j ∈ J₁, |weight₁ j| ≤ 1) (hweight₂ : ∀ j ∈ J₂, |weight₂ j| ≤ 1)
    {B : ℝ} (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p) :
    (∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂.filter (fun j => j₁.Coprime j),
      |weight₁ j₁*weight₂ j₂*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        β n₁*β n₂*unitCenteredZeroMode M (S*j₁) (S*j₂) n₁ n₂)|) ≤
      (1+Real.log Q)^2 * (|M*dyadicCutoffMass|/(S:ℝ) *
        (2*betaCovariance (Icc 1 N) β S S +
          (((N/S:ℕ):ℝ)+1)*(B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))) := by
  classical
  let V := betaCovariance (Icc 1 N) β S S
  let L := |M*dyadicCutoffMass|
  let E (x : ℝ) := (((N/S:ℕ):ℝ)+1)*(B^2*x*((N/Z:ℕ):ℝ))
  let D := L/(S:ℝ)*(2*V+E (2*(Nat.log2 Q:ℝ)))
  let row (j₁ j₂ : ℕ) := ∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
    β n₁*β n₂*unitCenteredZeroMode M (S*j₁) (S*j₂) n₁ n₂
  have hV : 0 ≤ V := shortVariance_nonneg N S β
  have hD : 0 ≤ D := by positivity
  have hE {x y : ℝ} (h : x ≤ y) : E x ≤ E y := by
    unfold E
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg B))
        (Nat.cast_nonneg _)) (by positivity)
  have hrow (j₁ j₂ : ℕ) (h₁ : j₁ ∈ J₁) (h₂ : j₂ ∈ J₂.filter (fun j => j₁.Coprime j)) :
      |weight₁ j₁*weight₂ j₂*row j₁ j₂| ≤ ((1/(j₁:ℝ))*(1/(j₂:ℝ)))*D := by
    obtain ⟨h₂J,hcop⟩ := mem_filter.mp h₂
    have ha := mem_Icc.mp (hJ₁ h₁)
    have hb := mem_Icc.mp (hJ₂ h₂J)
    have hsumcard : (j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ) ≤
        2*(Nat.log2 Q:ℝ) := by
      have h₁c : (j₁.primeFactors.card:ℝ) ≤ (Nat.log2 Q:ℝ) := by
        exact_mod_cast primeFactorCount_le_log2 ha.1 ha.2
      have h₂c : (j₂.primeFactors.card:ℝ) ≤ (Nat.log2 Q:ℝ) := by
        exact_mod_cast primeFactorCount_le_log2 hb.1 hb.2
      linarith
    have hlcm : (S*j₁).lcm (S*j₂) = S*(j₁*j₂) := by
      apply Nat.eq_of_mul_eq_mul_left hS
      calc
        _ = (S*j₁)*(S*j₂) := by
          simpa only [Nat.gcd_mul_left,hcop.gcd_eq_one,mul_one] using
            Nat.gcd_mul_lcm (S*j₁) (S*j₂)
        _ = _ := by ac_rfl
    have hcov := weightedRoughZeroMode_le N Z S j₁ j₂ β M hZ hS ha.1 hb.1 hcop hβ hrough
    change |row j₁ j₂| ≤ |M*dyadicCutoffMass/((S*j₁).lcm (S*j₂):ℝ)| *
      (2*V+E ((j₁.primeFactors.card:ℝ)+(j₂.primeFactors.card:ℝ))) at hcov
    have habs : |((S*(j₁*j₂):ℕ):ℝ)| = ((S*(j₁*j₂):ℕ):ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [hlcm, abs_div, habs] at hcov
    calc
      _ = |weight₁ j₁| * |weight₂ j₂| * |row j₁ j₂| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |row j₁ j₂| := mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using
          mul_le_mul (hweight₁ j₁ h₁) (hweight₂ j₂ h₂J) (abs_nonneg _) (by norm_num)) (abs_nonneg _)
      _ = |row j₁ j₂| := one_mul _
      _ ≤ (L/((S*(j₁*j₂):ℕ):ℝ))*(2*V+E (2*(Nat.log2 Q:ℝ))) :=
        hcov.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hE hsumcard)) (by positivity))
      _ = _ := by
        simp only [D, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
        ring
  let F (j : ℕ) := 1/(j:ℝ)
  let I := Icc 1 Q
  have hF (j : ℕ) : 0 ≤ F j := by positivity
  calc
    _ ≤ ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂.filter (fun j => j₁.Coprime j), (F j₁*F j₂)*D :=
      sum_le_sum (fun j₁ hj₁ => sum_le_sum (fun j₂ hj₂ => hrow j₁ j₂ hj₁ hj₂))
    _ ≤ ∑ j₁ ∈ J₁, ∑ j₂ ∈ I, (F j₁*F j₂)*D := by
      apply sum_le_sum
      intro j₁ _
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hJ₂)
        (fun j₂ _ _ => mul_nonneg (mul_nonneg (hF j₁) (hF j₂)) hD)
    _ ≤ ∑ j₁ ∈ I, ∑ j₂ ∈ I, (F j₁*F j₂)*D :=
      sum_le_sum_of_subset_of_nonneg hJ₁ (fun j₁ _ _ =>
        sum_nonneg (fun j₂ _ => mul_nonneg (mul_nonneg (hF j₁) (hF j₂)) hD))
    _ = (∑ j ∈ I, F j)^2*D := by
      calc
        _ = ∑ j₁ ∈ I, (F j₁ * (∑ j ∈ I, F j)) * D := by
          refine sum_congr rfl ?_
          intro j _
          rw [← sum_mul, ← mul_sum]
        _ = ((∑ j₁ ∈ I, F j₁) * (∑ j ∈ I, F j)) * D := by
          rw [← sum_mul, ← sum_mul]
        _ = _ := by rw [pow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun j _ => hF j)) (common_harmonic_sum_le Q) 2) hD
end H1LowTail
end
end
/- H1CZeroGCDAverage -/
section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem shortVariance_commonBlockAverage_le (β : ℕ → ℝ) (N R Q G : ℕ)
    (hR : 1 ≤ R) (hG : 1 ≤ G) {B U : ℝ}
    (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hU : (∑ q ∈ Icc 1 (2*R*G), betaCovariance (Icc 1 N) β q q) ≤ U) :
    (∑ g ∈ Icc 1 Q, (1/(g:ℝ)) *
      ∑ s ∈ Icc R (2*R), betaCovariance (Icc 1 N) β (s*g) (s*g)) ≤
      (1+Real.log G)*U + (1+Real.log Q) *
        ((2*(R:ℝ))*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)*B^2)) := by
  classical
  let F (q : ℕ) := betaCovariance (Icc 1 N) β q q
  let S := Icc R (2*R)
  let I := Icc 1 Q
  let D := ((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)*B^2
  have hF (q : ℕ) : 0 ≤ F q := shortVariance_nonneg N q β
  have hU0 : 0 ≤ U := (sum_nonneg (fun q _ => hF q)).trans hU
  have hD : 0 ≤ D := by positivity
  have hsmall (g : ℕ) (hg : 0 < g) (hgG : g ≤ G) : (∑ s ∈ S, F (s*g)) ≤ U := by
    have hinj : Set.InjOn (fun s : ℕ => s*g) (S : Set ℕ) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hg h
    have hsub : S.image (fun s => s*g) ⊆ Icc 1 (2*R*G) := by
      intro q hq
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
      have hS := mem_Icc.mp hs
      exact mem_Icc.mpr ⟨Nat.mul_pos (hR.trans hS.1) hg,Nat.mul_le_mul hS.2 hgG⟩
    have hi : (∑ s ∈ S, F (s*g)) = ∑ q ∈ S.image (fun s => s*g), F q := by
      rw [sum_image hinj]
    exact hi.le.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hF q)).trans hU)
  have hcard : (S.card:ℝ) ≤ 2*(R:ℝ) := by
    have hn : S.card ≤ 2*R := by
      unfold S
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hn
  have hRr : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from hR)
  have hGr : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G from hG)
  have hbig (g : ℕ) (hgG : G ≤ g) : (∑ s ∈ S, F (s*g)) ≤ (2*(R:ℝ))*D := by
    calc
      _ ≤ ∑ _s ∈ S, D := by
        apply sum_le_sum
        intro s hs
        have hsPos : 0 < s := hR.trans (mem_Icc.mp hs).1
        have hgPos : 0 < g := hG.trans hgG
        have hprod : (R:ℝ)*G ≤ ((s*g:ℕ):ℝ) := by
          exact_mod_cast Nat.mul_le_mul (mem_Icc.mp hs).1 hgG
        have hdiv : ((N/(s*g):ℕ):ℝ) ≤ (N:ℝ)/((R:ℝ)*G) := by
          refine Nat.cast_div_le.trans ?_
          simpa only [Nat.cast_mul] using
            div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hRr hGr) hprod
        refine (shortVariance_le_pointwise_uniform N (s*g) (Nat.mul_pos hsPos hgPos) β hβ).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (Nat.cast_nonneg N)) (sq_nonneg B)
      _ = (S.card:ℝ)*D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hD
  let W (g : ℕ) := (1/(g:ℝ))*∑ s ∈ S, F (s*g)
  have hsplit : (∑ g ∈ I, W g) =
      (∑ g ∈ I.filter (fun g => g≤G), W g) +
        ∑ g ∈ I.filter (fun g => ¬g≤G), W g := by
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : g≤G <;> simp [hg]
  have hfirst : (∑ g ∈ I.filter (fun g => g≤G), W g) ≤ (1+Real.log G)*U := by
    have hsub : I.filter (fun g => g≤G) ⊆ Icc 1 G := by
      intro g hg
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩
    calc
      _ ≤ ∑ g ∈ I.filter (fun g => g≤G), (1/(g:ℝ))*U := by
        apply sum_le_sum
        intro g hg
        exact mul_le_mul_of_nonneg_left (hsmall g (mem_Icc.mp (hsub hg)).1 (mem_filter.mp hg).2)
          (by positivity)
      _ ≤ ∑ g ∈ Icc 1 G, (1/(g:ℝ))*U :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (by positivity) hU0)
      _ = (∑ g ∈ Icc 1 G, 1/(g:ℝ))*U := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (common_harmonic_sum_le G) hU0
  have hsecond : (∑ g ∈ I.filter (fun g => ¬g≤G), W g) ≤ (1+Real.log Q)*((2*(R:ℝ))*D) := by
    have hD' : 0 ≤ (2*(R:ℝ))*D := by positivity
    calc
      _ ≤ ∑ g ∈ I.filter (fun g => ¬g≤G), (1/(g:ℝ))*((2*(R:ℝ))*D) := by
        apply sum_le_sum
        intro g hg
        exact mul_le_mul_of_nonneg_left (hbig g (le_of_lt (lt_of_not_ge (mem_filter.mp hg).2)))
          (by positivity)
      _ ≤ ∑ g ∈ I, (1/(g:ℝ))*((2*(R:ℝ))*D) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hD')
      _ = (∑ g ∈ I, 1/(g:ℝ))*((2*(R:ℝ))*D) := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (common_harmonic_sum_le Q) hD'
  change (∑ g ∈ I, W g) ≤ _
  rw [hsplit]
  exact add_le_add hfirst hsecond
end H1LowTail
end
end
/- H1CZeroParseval -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
open TwinH2.Linnik
private def shortCharacterSum (P : Finset ℕ) (β : ℕ → ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ P, (β n : ℂ) * χ (n : ZMod q)
theorem shortCharacterSum_principal (P : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) :
    shortCharacterSum P β q 1 = (coprimeMass P β q : ℂ) := by
  unfold shortCharacterSum coprimeMass
  push_cast
  apply sum_congr rfl
  intro n _
  rw [BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]
  split_ifs <;> simp
theorem shortCharacterSum_parseval (P : Finset ℕ) (β : ℕ → ℝ) {q : ℕ} [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q, ‖shortCharacterSum P β q χ‖^2) =
      (q.totient : ℝ) * ∑ b ∈ betaReducedResidues q, (betaResidueMass P β q q b)^2 := by
  have hC :
      (∑ χ : DirichletCharacter ℂ q,
        star (shortCharacterSum P β q χ) * shortCharacterSum P β q χ) =
      (q.totient : ℂ) * ∑ b ∈ betaReducedResidues q, (betaResidueMass P β q q b : ℂ)^2 := by
    calc
      _ = ∑ n₁ ∈ P, ∑ n₂ ∈ P, (β n₁ : ℂ) * (β n₂ : ℂ) *
          ∑ χ : DirichletCharacter ℂ q, star (χ (n₁ : ZMod q)) * χ (n₂ : ZMod q) := by
        simp only [shortCharacterSum, star_sum, sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro n₁ _
        rw [sum_comm]
        apply sum_congr rfl
        intro n₂ _
        rw [mul_sum]
        apply sum_congr rfl
        intro χ _
        simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
        ring
      _ = (q.totient : ℂ) * ∑ n₁ ∈ P, ∑ n₂ ∈ P,
          if WCompatible q q n₁ n₂ then (β n₁ : ℂ) * (β n₂ : ℂ) else 0 := by
        simp_rw [nat_character_pair_orthogonality, mul_sum]
        apply sum_congr rfl
        intro n₁ _
        apply sum_congr rfl
        intro n₂ _
        split_ifs <;> ring
      _ = _ := by
        congr 1
        have hr := compatible_beta_sum_eq_residue_products P β (q := q) (r := q) (NeZero.pos q)
        have hrC := congrArg Complex.ofReal hr
        push_cast at hrC
        simpa only [Nat.gcd_self, pow_two, apply_ite, Complex.ofReal_zero,
          Complex.ofReal_mul] using hrC
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using hC
theorem shortVariance_eq_nonprincipal (P : Finset ℕ) (β : ℕ → ℝ)
    {q : ℕ} [NeZero q] :
    betaCovariance P β q q = (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖shortCharacterSum P β q χ‖^2) / (q.totient : ℝ) := by
  have h₁ : ‖shortCharacterSum P β q 1‖^2 = (coprimeMass P β q)^2 := by
    rw [shortCharacterSum_principal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs := sum_erase_add (univ : Finset (DirichletCharacter ℂ q))
    (fun χ => ‖shortCharacterSum P β q χ‖^2) (mem_univ (1 : DirichletCharacter ℂ q))
  rw [h₁, shortCharacterSum_parseval] at hs
  have hid := beta_covariance_identity P β (q := q) (r := q) (NeZero.pos q)
  simp only [Nat.gcd_self, ← pow_two] at hid
  have hφ : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [← hid]
  apply (eq_div_iff hφ).mpr
  field_simp
  simpa only [mul_comm] using (eq_sub_of_add_eq hs).symm
end H1LowTail
end
end
/- H1CZeroHigh -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.CommonModulusLS
namespace H1LowTail
private theorem bounded_divisor_sum_reindex {A : Type*} [AddCommMonoid A]
    (Q : ℕ) (F : ℕ → ℕ → A) :
    (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, F (q/d) d) =
      ∑ k ∈ Icc 1 Q, ∑ d ∈ Icc 1 (Q/k), F k d := by
  let I := Icc 1 Q
  let pairs := I ×ˢ I
  have hanti (q : ℕ) (hq : q ∈ I) : q.divisorsAntidiagonal =
      pairs.filter (fun e : ℕ × ℕ => e.1 * e.2 = q) := by
    ext ⟨k,d⟩
    have hq' : 1 ≤ q ∧ q ≤ Q := mem_Icc.mp hq
    simp only [pairs, I, Nat.mem_divisorsAntidiagonal, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨h,hq0⟩
      have hk : 0 < k := Nat.pos_of_ne_zero (fun he => hq0 (by simpa only [he,zero_mul] using h.symm))
      have hd : 0 < d := Nat.pos_of_ne_zero (fun he => hq0 (by simpa only [he,mul_zero] using h.symm))
      have hkQ : k ≤ Q := (Nat.le_of_dvd hq'.1 ⟨d,h.symm⟩).trans hq'.2
      have hdQ : d ≤ Q := (Nat.le_of_dvd hq'.1 ⟨k,by simpa only [Nat.mul_comm] using h.symm⟩).trans hq'.2
      exact ⟨⟨⟨hk,hkQ⟩,⟨hd,hdQ⟩⟩,h⟩
    · rintro ⟨_,h⟩
      exact ⟨h,Nat.ne_of_gt hq'.1⟩
  have hinner (k : ℕ) (hk : k ∈ I) :
      I.filter (fun d => k*d ∈ I) = Icc 1 (Q/k) := by
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    ext d
    simp only [I, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,_,hprod⟩
      exact ⟨hd,(Nat.le_div_iff_mul_le hk0).mpr (by simpa only [Nat.mul_comm] using hprod)⟩
    · rintro ⟨hd,hdQ⟩
      have hprod : k*d ≤ Q := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hk0).mp hdQ
      have hdle : d ≤ k*d := by
        have hk1 : 1 ≤ k := hk0
        simpa only [one_mul] using Nat.mul_le_mul_right d hk1
      exact ⟨⟨hd,hdle.trans hprod⟩,Nat.mul_pos hk0 hd,hprod⟩
  change (∑ q ∈ I, ∑ d ∈ q.divisors, F (q/d) d) = ∑ k ∈ I, ∑ d ∈ Icc 1 (Q/k), F k d
  calc
    _ = ∑ q ∈ I, ∑ e ∈ pairs, if e.1 * e.2 = q then F e.1 e.2 else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [← sum_filter, ← hanti q hq, ← Nat.map_div_left_divisors, sum_map]
      rfl
    _ = ∑ e ∈ pairs, if e.1 * e.2 ∈ I then F e.1 e.2 else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp only [sum_ite_eq]
    _ = _ := by
      rw [show pairs = I ×ˢ I from rfl, sum_product]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, hinner k hk]
theorem shortHighConductor_bound (a : ℕ → ℤ → ℂ) (M : ℤ) (N Q : ℕ)
    (hQ : 1 ≤ Q) {T : ℝ} (hT : 0 < T)
    (ha : ∀ k ∈ Icc 1 Q, ∀ n ∈ Ioc M (M+N), ‖a k n‖ ≤ 1) :
    (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors,
      commonHighPrimitiveEnergy T (a (q/d)) M N d / (q.totient : ℝ)) ≤
      (1+Real.log Q)^2 * ((Nat.log2 Q+1:ℕ):ℝ) * commonHighCost 1 Q N T := by
  let E (k d : ℕ) := commonHighPrimitiveEnergy T (a k) M N d
  let B := ((Nat.log2 Q+1:ℕ):ℝ) * commonHighCost 1 Q N T
  have hE (k d : ℕ) : 0 ≤ E k d := commonHighPrimitiveEnergy_nonneg T (a k) M N d
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (commonHighCost_nonneg (by norm_num) hQ hT)
  have hbound (k : ℕ) (hk : k ∈ Icc 1 Q) :
      (∑ d ∈ Icc 1 (Q/k), E k d/(d.totient:ℝ)) ≤ B := by
    have hk' := mem_Icc.mp hk
    have hR : 0 < Q/k := Nat.div_pos hk'.2 hk'.1
    have hRQ : Q/k ≤ Q := Nat.div_le_self Q k
    have hlog : ((Nat.log2 (Q/k)+1:ℕ):ℝ) ≤ ((Nat.log2 Q+1:ℕ):ℝ) := by
      exact_mod_cast Nat.add_le_add_right (by
        simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) hRQ)) 1
    have hcost : commonHighCost 1 (Q/k) N T ≤ commonHighCost 1 Q N T := by
      unfold commonHighCost
      have hL := commonLogCost_mono (u := 1) (U := 1) (v := Q/k) (V := Q)
        (by norm_num) hR le_rfl hRQ
      have hL0 := commonLogCost_nonneg (u := 1) (R := Q/k) (by norm_num) hR
      gcongr
    calc
      _ ≤ ((Nat.log2 (Q/k)+1:ℕ):ℝ) * commonHighCost 1 (Q/k) N T := by
        simpa only [one_mul, E] using
          common_primitive_high_conductor_bound (u := 1) (by norm_num) hR T hT (a k) M N (ha k hk)
      _ ≤ B := mul_le_mul hlog hcost (commonHighCost_nonneg (by norm_num) hR hT) (Nat.cast_nonneg _)
  change (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, E (q/d) d/(q.totient:ℝ)) ≤ _
  calc
    _ = ∑ k ∈ Icc 1 Q, ∑ d ∈ Icc 1 (Q/k), E k d/((d*k).totient:ℝ) := by
      rw [← bounded_divisor_sum_reindex Q (fun k d => E k d/((d*k).totient:ℝ))]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ ≤ ∑ k ∈ Icc 1 Q, (1/(k.totient:ℝ))*B := by
      apply sum_le_sum
      intro k hk
      calc
        _ ≤ ∑ d ∈ Icc 1 (Q/k), (1/(k.totient:ℝ)) * (E k d/(d.totient:ℝ)) := by
          apply sum_le_sum
          intro d hd
          have hdφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
          have hkφ : 0 < (k.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hk).1
          have hsuper : (d.totient:ℝ)*k.totient ≤ ((d*k).totient:ℝ) := by
            exact_mod_cast Nat.totient_super_multiplicative d k
          have hφ : 1/((d*k).totient:ℝ) ≤ (1/(d.totient:ℝ))*(1/(k.totient:ℝ)) := by
            calc
              _ ≤ 1/((d.totient:ℝ)*(k.totient:ℝ)) :=
                one_div_le_one_div_of_le (mul_pos hdφ hkφ) hsuper
              _ = _ := by ring
          calc
            _ = E k d * (1/((d*k).totient:ℝ)) := by ring
            _ ≤ E k d * ((1/(d.totient:ℝ))*(1/(k.totient:ℝ))) :=
              mul_le_mul_of_nonneg_left hφ (hE k d)
            _ = _ := by ring
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hbound k hk) (by positivity)
    _ = (∑ k ∈ Icc 1 Q, 1/(k.totient:ℝ))*B := (sum_mul _ _ _).symm
    _ ≤ _ := by
      simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_right (common_inv_totient_sum_le Q hQ) hB
end H1LowTail
end
end
/- H1CZeroVariance -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open BombieriVinogradov.LargeSieve BombieriVinogradov.VaughanMeanValue
open TwinH2.CharacterBilinear TwinH2.CommonModulusLS
namespace H1LowTail
theorem shortCharacterSum_Icc (β : ℕ → ℝ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    shortCharacterSum (Icc 1 N) β q χ = positiveCharacterSum (fun n => (β n : ℂ)) N q χ := by
  unfold shortCharacterSum positiveCharacterSum intervalCharacterSum
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := mem_Icc.mp hn
    apply mem_Ioc.mpr
    constructor
    · exact_mod_cast hn'.1
    · simpa only [zero_add] using (Int.ofNat_le.mpr hn'.2)
  · intro n _ m _ h
    exact_mod_cast h
  · intro n hn
    have hn' := mem_Ioc.mp hn
    have hn0 : 0 ≤ n := le_of_lt hn'.1
    refine ⟨n.toNat,mem_Icc.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg hn0⟩
    · have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
      omega
    · exact Int.toNat_le.mpr (by simpa only [zero_add] using hn'.2)
  · intro n _
    simp [positiveIntervalCoefficients]
private def shortPrimitiveNonprincipal (a : ℕ → ℂ) (N k d : ℕ) : ℝ :=
  ∑ χ ∈ (primitiveCharacters d).erase 1, ‖positiveCharacterSum (coprimeMask a k) N d χ‖^2
theorem shortVariance_eq_maskedConductor (β : ℕ → ℝ) (N q : ℕ) [NeZero q] :
    betaCovariance (Icc 1 N) β q q =
      (∑ d ∈ q.divisors, shortPrimitiveNonprincipal (fun n => (β n : ℂ)) N (q/d) d) /
        (q.totient : ℝ) := by
  rw [shortVariance_eq_nonprincipal]
  simp_rw [shortCharacterSum_Icc]
  have he := nonprincipal_bilinear_conductor_eq (fun n => (β n : ℂ)) (fun n => (β n : ℂ))
    N N q (NeZero.pos q)
  have herase : @Finset.erase (DirichletCharacter ℂ q)
      (fun a b => Classical.propDecidable (a = b)) univ 1 =
      (univ : Finset (DirichletCharacter ℂ q)).erase 1 := by
    ext χ
    simp only [mem_erase]
  simp only [bilinearCharacterProduct, ← pow_two, norm_pow, herase] at he
  simpa only [shortPrimitiveNonprincipal] using congrArg (fun z : ℝ => z / (q.totient:ℝ)) he
private theorem short_primitive_small_le (a : ℕ → ℂ) (N q : ℕ) (hq : q ≠ 0)
    {T U : ℝ} (hT : 0 < T)
    (hSW : ∀ d ∈ q.divisors, (d:ℝ) ≤ T → ∀ χ ∈ (primitiveCharacters d).erase 1,
      ‖positiveCharacterSum (coprimeMask a (q/d)) N d χ‖ ≤ U) :
    (∑ d ∈ q.divisors, if (d:ℝ) ≤ T then shortPrimitiveNonprincipal a N (q/d) d else 0) ≤ T^2*U^2 := by
  let E (d : ℕ) := if d ∣ q then shortPrimitiveNonprincipal a N (q/d) d else 0
  have hE (d : ℕ) : 0 ≤ E d := by
    unfold E shortPrimitiveNonprincipal
    split_ifs <;> positivity
  have hpoint (d : ℕ) (hd : 0 < d) (hdT : (d:ℝ) ≤ T) : E d ≤ (d:ℝ)*U^2 := by
    by_cases hdq : d ∈ q.divisors
    · have hc : (((primitiveCharacters d).erase 1).card:ℝ) ≤ d := by
        have hcard : ((primitiveCharacters d).erase 1).card ≤ d := by
          letI : NeZero d := ⟨hd.ne'⟩
          have h := (BombieriVinogradov.DirichletCharacter.card_primitive_nonprincipal_le_totient
            (N:=d)).trans (Nat.totient_le d)
          convert h using 2 <;> congr <;> exact Subsingleton.elim _ _
        exact_mod_cast hcard
      rw [show E d = shortPrimitiveNonprincipal a N (q/d) d from if_pos (Nat.dvd_of_mem_divisors hdq)]
      calc
        _ ≤ ∑ χ ∈ (primitiveCharacters d).erase 1, U^2 :=
          sum_le_sum (fun χ hχ => pow_le_pow_left₀ (norm_nonneg _) (hSW d hdq hdT χ hχ) 2)
        _ = (((primitiveCharacters d).erase 1).card:ℝ)*U^2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg U)
    · have hnot : ¬ d ∣ q := fun hm => hdq (Nat.mem_divisors.mpr ⟨hm,hq⟩)
      simp only [E, if_neg hnot]
      positivity
  have hb := common_low_divisor_sum_le q hT.le (sq_nonneg U) E hE hpoint
  refine le_trans (le_of_eq ?_) hb
  apply sum_congr rfl
  intro d hd
  simp only [commonLowEnergy, E, if_pos (Nat.dvd_of_mem_divisors hd)]
theorem shortVariance_sum_le (β : ℕ → ℝ) (N Q : ℕ) (hQ : 1 ≤ Q)
    (levels : Finset ℕ) (hlevels : levels ⊆ Icc 1 Q)
    (hβ : ∀ n, |β n| ≤ 1) {T U : ℝ} (hT : 0 < T)
    (hSW : ∀ q ∈ levels, ∀ d ∈ q.divisors, (d:ℝ) ≤ T →
      ∀ χ ∈ (primitiveCharacters d).erase 1,
        ‖positiveCharacterSum (coprimeMask (fun n => (β n:ℂ)) (q/d)) N d χ‖ ≤ U) :
    (∑ q ∈ levels, betaCovariance (Icc 1 N) β q q) ≤
      (1+Real.log Q)^2 * (((Nat.log2 Q+1:ℕ):ℝ)*commonHighCost 1 Q N T + T^2*U^2) := by
  let a : ℕ → ℂ := fun n => (β n : ℂ)
  let A : ℕ → ℤ → ℂ := fun k => positiveIntervalCoefficients (coprimeMask a k)
  let F (q d : ℕ) := commonHighPrimitiveEnergy T (A (q/d)) 0 N d
  have hA (k : ℕ) (_ : k ∈ Icc 1 Q) (n : ℤ) (_ : n ∈ Ioc (0:ℤ) (0+(N:ℤ))) : ‖A k n‖ ≤ 1 := by
    unfold A positiveIntervalCoefficients coprimeMask
    split_ifs
    · simpa only [a, Complex.norm_real, Real.norm_eq_abs] using hβ n.toNat
    · simp
  have hterm (q : ℕ) (hq : q ∈ levels) : betaCovariance (Icc 1 N) β q q ≤
      (∑ d ∈ q.divisors, F q d/(q.totient:ℝ)) + T^2*U^2/(q.totient:ℝ) := by
    letI : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp (hlevels hq)).1⟩
    rw [shortVariance_eq_maskedConductor, ← sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ d ∈ q.divisors,
          (F q d + (if (d:ℝ) ≤ T then shortPrimitiveNonprincipal a N (q/d) d else 0)) := by
        apply sum_le_sum
        intro d _
        by_cases hd : (d:ℝ) ≤ T
        · simp only [F, commonHighPrimitiveEnergy, if_neg (not_lt.mpr hd), if_pos hd, zero_add,a] <;>
            exact le_rfl
        · simp only [F, commonHighPrimitiveEnergy, if_pos (lt_of_not_ge hd), if_neg hd, add_zero]
          unfold commonPrimitiveEnergy shortPrimitiveNonprincipal
          apply sum_le_sum_of_subset_of_nonneg (erase_subset 1 _)
          intro χ _ _
          exact sq_nonneg _
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add le_rfl (short_primitive_small_le a N q (NeZero.ne q) hT (hSW q hq))
  calc
    _ ≤ ∑ q ∈ levels, ((∑ d ∈ q.divisors, F q d/(q.totient:ℝ)) + T^2*U^2/(q.totient:ℝ)) :=
      sum_le_sum hterm
    _ = (∑ q ∈ levels, ∑ d ∈ q.divisors, F q d/(q.totient:ℝ)) +
          T^2*U^2*(∑ q ∈ levels, 1/(q.totient:ℝ)) := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ (1+Real.log Q)^2 * ((Nat.log2 Q+1:ℕ):ℝ) * commonHighCost 1 Q N T +
          T^2*U^2*((1+Real.log Q)^2) := by
      apply add_le_add
      · refine (sum_le_sum_of_subset_of_nonneg hlevels (fun q _ _ => sum_nonneg (fun d _ => ?_))).trans
          (shortHighConductor_bound A 0 N Q hQ hT hA)
        exact div_nonneg (commonHighPrimitiveEnergy_nonneg T (A (q/d)) 0 N d) (Nat.cast_nonneg _)
      · have hm := sum_le_sum_of_subset_of_nonneg hlevels (f := fun q => 1/(q.totient:ℝ))
          (fun _ _ _ => by positivity)
        exact mul_le_mul_of_nonneg_left (hm.trans (common_inv_totient_sum_le Q hQ)) (by positivity)
    _ = _ := by ring
end H1LowTail
end
end
/- H1CZeroSW -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.CharacterBilinear TwinH2.PrimeConditions TwinH2.CommonModulusLS
open BombieriVinogradov.VaughanMeanValue
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem positiveCharacterSum_eq_maskedFinite (β : ℕ → ℝ) (N k q : ℕ)
    (χ : DirichletCharacter ℂ q) :
    positiveCharacterSum (coprimeMask (fun n => (β n:ℂ)) k) N q χ =
       ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime k), (β n:ℂ)*χ (n : ZMod q) := by
  let B : ℕ → ℝ := fun n => if n.Coprime k then β n else 0
  have hB : (fun n => (B n:ℂ)) = coprimeMask (fun n => (β n:ℂ)) k := by
    funext n
    unfold B coprimeMask
    split_ifs <;> simp
  have hch : shortCharacterSum (Icc 1 N) B q χ =
      ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime k), (β n:ℂ)*χ (n : ZMod q) := by
    unfold shortCharacterSum
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold B
    split_ifs <;> simp
  rw [← hB, ← shortCharacterSum_Icc B N q χ,hch]
theorem maskedRoughShortCharacterSW (β : ℕ → ℝ) (N Z k q : ℕ)
    (hZ : 0 < Z) (hk : 0 < k) (hq : 0 < q)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    {B : ℝ} (hB : 0 ≤ B) (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (χ : DirichletCharacter ℂ q) {U : ℝ}
    (hun : ‖∑ n ∈ Icc 1 N, (β n:ℂ)*χ (n : ZMod q)‖ ≤ U) :
    ‖positiveCharacterSum (coprimeMask (fun n => (β n:ℂ)) k) N q χ‖ ≤
      U + B*(k.primeFactors.card:ℝ)*((N/Z:ℕ):ℝ) := by
  letI : NeZero q := ⟨hq.ne'⟩
  let I := Icc 1 N
  let P := I.filter (fun n => β n ≠ 0)
  let f : ℕ → ℂ := fun n => (β n:ℂ)*χ (n : ZMod q)
  have hP : P ⊆ I := filter_subset _ _
  have hunmasked : (∑ n ∈ P, f n) = ∑ n ∈ I, f n := by
    apply sum_subset hP
    intro n hn hnp
    have hz : β n = 0 := by
      by_contra h
      exact hnp (mem_filter.mpr ⟨hn,h⟩)
    simp [f,hz]
  have hm : P.filter (fun n => n.Coprime k) ⊆ I.filter (fun n => n.Coprime k) := by
    intro n hn
    exact mem_filter.mpr ⟨hP (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩
  have hmasked : (∑ n ∈ P.filter (fun n => n.Coprime k), f n) =
      ∑ n ∈ I.filter (fun n => n.Coprime k), f n := by
    apply sum_subset hm
    intro n hn hnp
    have hz : β n = 0 := by
      by_contra h
      exact hnp (mem_filter.mpr
        ⟨mem_filter.mpr ⟨(mem_filter.mp hn).1,h⟩,(mem_filter.mp hn).2⟩)
    simp [f,hz]
  have hd := roughShortCharacterMask_loss N Z k hZ hk.ne' P hP
    (fun n hn => hrough n (mem_filter.mp hn).1 (mem_filter.mp hn).2)
    β hB (fun n hn => hβ n (hP hn)) χ
  change ‖(∑ n ∈ P, f n) - ∑ n ∈ P.filter (fun n => n.Coprime k), f n‖ ≤ _ at hd
  rw [hunmasked,hmasked] at hd
  have hu : ‖∑ n ∈ I, f n‖ ≤ U := hun
  rw [positiveCharacterSum_eq_maskedFinite]
  change ‖∑ n ∈ I.filter (fun n => n.Coprime k), f n‖ ≤ _
  calc
    _ = ‖(∑ n ∈ I, f n) - ((∑ n ∈ I, f n) - ∑ n ∈ I.filter (fun n => n.Coprime k), f n)‖ := by
      rw [sub_sub_cancel]
    _ ≤ ‖∑ n ∈ I, f n‖ +
        ‖(∑ n ∈ I, f n) - ∑ n ∈ I.filter (fun n => n.Coprime k), f n‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hu hd
theorem roughShortVariance_sum_le_of_characterSW (β : ℕ → ℝ) (N Z Q : ℕ)
    (hZ : 0 < Z) (hQ : 1 ≤ Q) (levels : Finset ℕ) (hlevels : levels ⊆ Icc 1 Q)
    (hβ : ∀ n, |β n| ≤ 1)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    {T U : ℝ} (hT : 0 < T)
    (hChar : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ T → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 N, (β n : ℂ) * χ (n : ZMod d)‖ ≤ U) :
    (∑ q ∈ levels, betaCovariance (Icc 1 N) β q q) ≤
      (1+Real.log Q)^2 * (((Nat.log2 Q+1:ℕ):ℝ)*commonHighCost 1 Q N T +
        T^2*(U+(Nat.log2 Q:ℝ)*((N/Z:ℕ):ℝ))^2) := by
  apply shortVariance_sum_le β N Q hQ levels hlevels hβ hT
  intro q hq d hd hdT χ hχ
  have hq' := mem_Icc.mp (hlevels hq)
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hk : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq'.1 hdvd) hd0
  have hkQ : q/d ≤ Q := (Nat.div_le_self q d).trans hq'.2
  have hχ' := (mem_erase.mp hχ).1
  refine (maskedRoughShortCharacterSW β N Z (q/d) d hZ hk hd0 hrough
    (by norm_num) (fun n _ => hβ n) χ (hChar d hd0 hdT χ hχ')).trans ?_
  have hcard : ((q/d).primeFactors.card:ℝ) ≤ (Nat.log2 Q:ℝ) := by
    exact_mod_cast primeFactorCount_le_log2 hk hkQ
  exact add_le_add le_rfl (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α:=ℝ) (N/Z)))
end H1LowTail
end
end
/- H1CZeroCommonBlock -/
section
noncomputable section
open Finset
open scoped BigOperators
open TwinH2.Linnik TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem weightedRoughZeroMode_commonBlock_le (N Z R Q : ℕ) (β : ℕ → ℝ) (M : ℝ)
    (hZ : 0 < Z) (hR : 1 ≤ R) (J₁ J₂ : ℕ → ℕ → Finset ℕ)
    (weight₁ weight₂ : ℕ → ℕ → ℕ → ℝ)
    (hJ₁ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), J₁ g s ⊆ Icc 1 Q)
    (hJ₂ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), J₂ g s ⊆ Icc 1 Q)
    (hweight₁ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), ∀ j ∈ J₁ g s, |weight₁ g s j| ≤ 1)
    (hweight₂ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), ∀ j ∈ J₂ g s, |weight₂ g s j| ≤ 1)
    {B U : ℝ} (hβ : ∀ n ∈ Icc 1 N, |β n| ≤ B)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    (hVAvg : (∑ g ∈ Icc 1 Q, (1/(g:ℝ)) *
      ∑ s ∈ Icc R (2*R), betaCovariance (Icc 1 N) β (s*g) (s*g)) ≤ U) :
    (∑ g ∈ Icc 1 Q, ∑ s ∈ Icc R (2*R),
      ∑ j₁ ∈ J₁ g s, ∑ j₂ ∈ (J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        β n₁*β n₂*unitCenteredZeroMode M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|) ≤
      ((1+Real.log Q)^2*(|M*dyadicCutoffMass|/(R:ℝ))) *
        (2*U+(2*(R:ℝ))*(((N:ℝ)/(R:ℝ)+1)*(B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))*(1+Real.log Q)) := by
  classical
  let I := Icc 1 Q
  let S := Icc R (2*R)
  let V (s g : ℕ) := betaCovariance (Icc 1 N) β (s*g) (s*g)
  let F (g : ℕ) := 1/(g:ℝ)
  let H := (1+Real.log Q)^2*(|M*dyadicCutoffMass|/(R:ℝ))
  let L := B^2*(2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)
  let E := ((N:ℝ)/(R:ℝ)+1)*L
  let Row (g s : ℕ) := ∑ j₁ ∈ J₁ g s, ∑ j₂ ∈ (J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        β n₁*β n₂*unitCenteredZeroMode M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|
  have hH : 0 ≤ H := by positivity
  have hE : 0 ≤ E := by positivity
  have hcard : (S.card:ℝ) ≤ 2*(R:ℝ) := by
    have hNcard : S.card ≤ 2*R := by
      unfold S
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hNcard
  have hrow (g : ℕ) (hg : g ∈ I) (s : ℕ) (hs : s ∈ S) :
      Row g s ≤ H*F g*(2*V s g+E) := by
    have hg0 : 0 < g := (mem_Icc.mp hg).1
    have hs0 : 0 < s := hR.trans (mem_Icc.mp hs).1
    have hRr : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from hR)
    have hgr : 0 < (g:ℝ) := by exact_mod_cast hg0
    have hV : 0 ≤ V s g := shortVariance_nonneg N (s*g) β
    have hsg : (R:ℝ)*(g:ℝ) ≤ ((s*g:ℕ):ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right g (mem_Icc.mp hs).1
    have hrsg : (R:ℝ) ≤ ((s*g:ℕ):ℝ) := by
      have h : R*1 ≤ s*g := Nat.mul_le_mul (mem_Icc.mp hs).1 (mem_Icc.mp hg).1
      exact_mod_cast (show R ≤ s*g by simpa only [mul_one] using h)
    have hdiv : ((N/(s*g):ℕ):ℝ) ≤ (N:ℝ)/(R:ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hRr hrsg)
    have hEsg : (((N/(s*g):ℕ):ℝ)+1)*L ≤ E :=
      mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (by positivity)
    have hscale : |M*dyadicCutoffMass|/((s*g:ℕ):ℝ) ≤
        |M*dyadicCutoffMass|/((R:ℝ)*(g:ℝ)) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hRr hgr) hsg
    have h := weightedRoughZeroMode_moduli_le N Z (s*g) Q β M hZ (Nat.mul_pos hs0 hg0)
      (J₁ g s) (J₂ g s) (hJ₁ g hg s hs) (hJ₂ g hg s hs)
      (weight₁ g s) (weight₂ g s) (hweight₁ g hg s hs) (hweight₂ g hg s hs) hβ hrough
    change Row g s ≤ (1+Real.log Q)^2 *
      (|M*dyadicCutoffMass|/((s*g:ℕ):ℝ)*(2*V s g+(((N/(s*g):ℕ):ℝ)+1)*L)) at h
    calc
      _ ≤ _ := h
      _ ≤ (1+Real.log Q)^2 * (|M*dyadicCutoffMass|/((R:ℝ)*(g:ℝ))*(2*V s g+E)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul hscale (add_le_add le_rfl hEsg) (by positivity) (by positivity)
      _ = _ := by
        simp only [H,F,div_eq_mul_inv,mul_inv_rev]
        ring
  have hSsum (g : ℕ) :
      (∑ s ∈ S, H*F g*(2*V s g+E)) =
        H*F g*(2*(∑ s ∈ S, V s g)+(S.card:ℝ)*E) := by
    rw [← mul_sum,sum_add_distrib,← mul_sum]
    simp
  have hGsum : (∑ g ∈ I, ∑ s ∈ S, H*F g*(2*V s g+E)) =
      H*(2*(∑ g ∈ I, F g*(∑ s ∈ S, V s g))+
        ((S.card:ℝ)*E)*(∑ g ∈ I, F g)) := by
    calc
      _ = ∑ g ∈ I, H*(F g*(2*(∑ s ∈ S, V s g)+(S.card:ℝ)*E)) := by
        exact sum_congr rfl (fun g _ => by simpa only [mul_assoc] using hSsum g)
      _ = H*(∑ g ∈ I, F g*(2*(∑ s ∈ S, V s g)+(S.card:ℝ)*E)) := (mul_sum _ _ _).symm
      _ = _ := by
        congr 1
        simp only [mul_add,sum_add_distrib]
        congr 1
        · calc
            _ = ∑ g ∈ I, (2:ℝ) * (F g * (∑ s ∈ S, V s g)) :=
              sum_congr rfl (fun _ _ => by ring)
            _ = _ := (mul_sum _ _ _).symm
        · calc
            _ = ∑ g ∈ I, ((S.card:ℝ)*E) * F g :=
              sum_congr rfl (fun _ _ => by ring)
            _ = _ := (mul_sum _ _ _).symm
  have hsumF : 0 ≤ ∑ g ∈ I, F g := sum_nonneg (fun _ _ => by positivity)
  have hrowcount : ((S.card:ℝ)*E)*(∑ g ∈ I, F g) ≤ (2*(R:ℝ))*E*(1+Real.log Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcard hE) (common_harmonic_sum_le Q)
      hsumF (by positivity)
  change (∑ g ∈ I, ∑ s ∈ S, Row g s) ≤ _
  calc
    _ ≤ ∑ g ∈ I, ∑ s ∈ S, H*F g*(2*V s g+E) :=
      sum_le_sum (fun g hg => sum_le_sum (hrow g hg))
    _ = _ := hGsum
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hVAvg (by norm_num)) hrowcount) hH
theorem weightedRoughZeroMode_commonBlock_le_of_characterSW
    (N Z R Q G : ℕ) (β : ℕ → ℝ) (M : ℝ)
    (hZ : 0 < Z) (hR : 1 ≤ R) (hG : 1 ≤ G) (J₁ J₂ : ℕ → ℕ → Finset ℕ)
    (weight₁ weight₂ : ℕ → ℕ → ℕ → ℝ)
    (hJ₁ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), J₁ g s ⊆ Icc 1 Q)
    (hJ₂ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), J₂ g s ⊆ Icc 1 Q)
    (hweight₁ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), ∀ j ∈ J₁ g s, |weight₁ g s j| ≤ 1)
    (hweight₂ : ∀ g ∈ Icc 1 Q, ∀ s ∈ Icc R (2*R), ∀ j ∈ J₂ g s, |weight₂ g s j| ≤ 1)
    (hβ : ∀ n, |β n| ≤ 1)
    (hrough : ∀ n ∈ Icc 1 N, β n ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    {T U : ℝ} (hT : 0 < T)
    (hChar : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ T → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ Icc 1 N, (β n:ℂ)*χ (n:ZMod d)‖ ≤ U) :
    (∑ g ∈ Icc 1 Q, ∑ s ∈ Icc R (2*R),
      ∑ j₁ ∈ J₁ g s, ∑ j₂ ∈ (J₂ g s).filter (fun j => j₁.Coprime j),
      |weight₁ g s j₁*weight₂ g s j₂*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
        β n₁*β n₂*unitCenteredZeroMode M ((s*g)*j₁) ((s*g)*j₂) n₁ n₂)|) ≤
      (let D := 2*R*G
       let V := (1+Real.log D)^2 * (((Nat.log2 D+1:ℕ):ℝ)*commonHighCost 1 D N T +
         T^2*(U+(Nat.log2 D:ℝ)*((N/Z:ℕ):ℝ))^2)
       let W := (1+Real.log G)*V +
         (1+Real.log Q)*((2*(R:ℝ))*(((N:ℝ)/((R:ℝ)*G)+1)*(N:ℝ)))
       ((1+Real.log Q)^2*(|M*dyadicCutoffMass|/(R:ℝ))) *
         (2*W+(2*(R:ℝ))*(((N:ℝ)/(R:ℝ)+1)*((2*(Nat.log2 Q:ℝ))*((N/Z:ℕ):ℝ)))*
           (1+Real.log Q))) := by
  let D := 2*R*G
  have hD : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by decide) hR) hG
  have hVar := roughShortVariance_sum_le_of_characterSW β N Z D hZ hD (Icc 1 D)
    (fun _ hm => hm) hβ hrough hT hChar
  have hAverage := shortVariance_commonBlockAverage_le β N R Q G hR hG
    (fun n _ => hβ n) hVar
  simpa only [one_pow, one_mul, mul_one] using
    weightedRoughZeroMode_commonBlock_le N Z R Q β M hZ hR J₁ J₂ weight₁ weight₂
      hJ₁ hJ₂ hweight₁ hweight₂ (fun n _ => hβ n) hrough hAverage
end H1LowTail
end
end
/- H1CZeroOriginalBox -/
section
noncomputable section
open Finset TwinH2.BFISection8 TwinH2.Linnik
open scoped BigOperators Classical
namespace H1LowTail
private theorem real_sum_gcd_fiber_to_axes (g : ℕ) (hg : 0 < g) (U : Finset ℕ)
    (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, if i.gcd j = g then F i j else 0) =
      ∑ a ∈ reducedGcdAxis g U, ∑ b ∈ (reducedGcdAxis g U).filter (fun j => a.Coprime j),
        F (g*a) (g*b) := by
  simp only [sum_filter]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, apply_ite, Complex.ofReal_zero] using
    sum_gcd_fiber_to_axes g hg U (fun i j => (F i j:ℂ))
private theorem signedZero_sum_moduli_reindex {Q : ℕ} {U : Finset ℕ}
    (hU : U ⊆ Icc 1 Q) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ U, ∑ j ∈ U, F i j) =
      ∑ g ∈ Icc 1 Q, ∑ a ∈ reducedGcdAxis g U,
        ∑ b ∈ (reducedGcdAxis g U).filter (fun j => a.Coprime j), F (g*a) (g*b) := by
  let gcdOf (p : ℕ × ℕ) := p.1.gcd p.2
  have hMaps (p : ℕ × ℕ) (hp : p ∈ U ×ˢ U) : gcdOf p ∈ Icc 1 Q := by
    have hi := mem_Icc.mp (hU (mem_product.mp hp).1)
    have hi₀ : 0 < p.1 := hi.1
    have hg₀ : 0 < gcdOf p := Nat.gcd_pos_of_pos_left p.2 hi₀
    have hgQ : gcdOf p ≤ Q := (Nat.le_of_dvd hi₀ (Nat.gcd_dvd_left _ _)).trans hi.2
    exact mem_Icc.mpr ⟨hg₀,hgQ⟩
  calc
    _ = ∑ p ∈ U ×ˢ U, F p.1 p.2 := (sum_product _ _ _).symm
    _ = ∑ g ∈ Icc 1 Q, ∑ p ∈ (U ×ˢ U).filter (fun p => gcdOf p = g), F p.1 p.2 :=
      (sum_fiberwise_of_maps_to hMaps (fun p => F p.1 p.2)).symm
    _ = ∑ g ∈ Icc 1 Q, ∑ i ∈ U, ∑ j ∈ U, if i.gcd j = g then F i j else 0 :=
      sum_congr rfl (fun _ _ => by rw [sum_filter, sum_product])
    _ = _ := sum_congr rfl
      (fun g hg => real_sum_gcd_fiber_to_axes g (mem_Icc.mp hg).1 U F)
theorem originalLowTailZero_le_commonRows (M : ℝ) (N R Q : ℕ) (P U V : Finset ℕ)
    (hP : P ⊆ Icc 1 N) (hU : U ⊆ Icc 1 Q) (hV : V ⊆ Icc R (2*R))
    (β f : ℕ → ℝ) :
    let padded (n : ℕ) := if n ∈ P then β n else 0
    (∑ s ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j *
      (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (s*i) (s*j) n₁ n₂)) ≤
    ∑ g ∈ Icc 1 Q, ∑ s ∈ Icc R (2*R),
      ∑ a ∈ reducedGcdAxis g U, ∑ b ∈ (reducedGcdAxis g U).filter (fun j => a.Coprime j),
        |f (g*a)*f (g*b)*(∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
          padded n₁*padded n₂*unitCenteredZeroMode M ((s*g)*a) ((s*g)*b) n₁ n₂)| := by
  let padded (n : ℕ) : ℝ := if n ∈ P then β n else 0
  let Z (q r : ℕ) := ∑ n₁ ∈ Icc 1 N, ∑ n₂ ∈ Icc 1 N,
    padded n₁*padded n₂*unitCenteredZeroMode M q r n₁ n₂
  have hpad (q r : ℕ) :
      (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M q r n₁ n₂) = Z q r := by
    calc
      _ = ∑ n₁ ∈ P, ∑ n₂ ∈ P,
          padded n₁*padded n₂*unitCenteredZeroMode M q r n₁ n₂ :=
        sum_congr rfl (fun n₁ h₁ => sum_congr rfl (fun n₂ h₂ => by simp only [padded,h₁,h₂,if_pos]))
      _ = ∑ n₁ ∈ P, ∑ n₂ ∈ Icc 1 N,
          padded n₁*padded n₂*unitCenteredZeroMode M q r n₁ n₂ :=
        sum_congr rfl (fun n₁ _ => sum_subset hP (fun n₂ _ hn₂ => by simp [padded,hn₂]))
      _ = Z q r := sum_subset hP (fun n₁ _ hn₁ => by simp [padded,hn₁])
  let Row (g s : ℕ) := ∑ a ∈ reducedGcdAxis g U,
      ∑ b ∈ (reducedGcdAxis g U).filter (fun j => a.Coprime j),
        |f (g*a)*f (g*b)*Z ((s*g)*a) ((s*g)*b)|
  simp_rw [hpad]
  calc
    _ ≤ ∑ s ∈ V, ∑ g ∈ Icc 1 Q, Row g s := by
      refine sum_le_sum (fun s _ => ?_)
      rw [signedZero_sum_moduli_reindex hU (fun i j => f i*f j*Z (s*i) (s*j))]
      exact sum_le_sum (fun g _ => sum_le_sum (fun a _ => sum_le_sum (fun b _ => by
        simpa only [Row,mul_assoc] using le_abs_self (f (g*a)*f (g*b)*Z ((s*g)*a) ((s*g)*b)))))
    _ = ∑ g ∈ Icc 1 Q, ∑ s ∈ V, Row g s := sum_comm
    _ ≤ _ := sum_le_sum (fun g _ => sum_le_sum_of_subset_of_nonneg hV (fun s _ _ =>
      sum_nonneg (fun a _ => sum_nonneg (fun b _ => abs_nonneg _))))
end H1LowTail
end
end
/- H1BTypeIIFullLevelZeroMode -/
section
noncomputable section
open Finset TwinH2.Linnik TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical
namespace H1LowTail
private def fullLevelZeroModeCost (N R Q G Z : ℕ) (M T S : ℝ) : ℝ :=
  let D := 2*R*G
  let V := (1+Real.log D)^2 * (((Nat.log2 D+1 : ℕ) : ℝ)*commonHighCost 1 D N T +
    T^2*(S+(Nat.log2 D : ℝ)*((N/Z : ℕ) : ℝ))^2)
  let A := (1+Real.log G)*V +
    (1+Real.log Q)*((2*(R : ℝ))*(((N : ℝ)/((R : ℝ)*G)+1)*(N : ℝ)))
  ((1+Real.log Q)^2*(|M*dyadicCutoffMass|/(R : ℝ))) *
    (2*A+(2*(R : ℝ))*(((N : ℝ)/(R : ℝ)+1)*((2*(Nat.log2 Q : ℝ))*((N/Z : ℕ) : ℝ)))*
      (1+Real.log Q))
theorem originalLowTailZero_le_characterSW
    (M : ℝ) (N R Q G Z : ℕ) (hR : 1 ≤ R) (hG : 1 ≤ G) (hZ : 0 < Z)
    (P U V : Finset ℕ) (hP : P ⊆ Icc 1 N) (hU : U ⊆ Icc 1 Q) (hV : V ⊆ Icc R (2*R))
    (β f : ℕ → ℝ) {W T S : ℝ} (hW : 0 < W) (hT : 0 < T)
    (hβ : ∀ n ∈ P, |β n| ≤ W) (hf : ∀ i ∈ U, |f i| ≤ 1)
    (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z ≤ p)
    (hChar : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ T → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ P, (β n : ℂ)*χ (n : ZMod d)‖ ≤ W*S) :
    (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
      ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (q*i) (q*j) n₁ n₂) ≤
      W^2 * fullLevelZeroModeCost N R Q G Z M T S := by
  let b (n : ℕ) : ℝ := if n ∈ P then β n/W else 0
  have hb (n : ℕ) : |b n| ≤ 1 := by
    by_cases hn : n ∈ P
    · change |if n ∈ P then β n/W else 0| ≤ 1
      rw [if_pos hn, abs_div, abs_of_pos hW, div_le_iff₀ hW, one_mul]
      exact hβ n hn
    · simp [b, hn]
  have hbmem {n : ℕ} (hn : b n ≠ 0) : n ∈ P := by
    by_contra h
    exact hn (by simp [b,h])
  have hbc {n : ℕ} (hn : n ∈ P) : β n = W*b n := by
    simp only [b, if_pos hn]
    field_simp
  have hpad (n : ℕ) : (if n ∈ P then b n else 0) = b n := by
    by_cases hn : n ∈ P <;> simp [b, hn]
  have hCharB (d : ℕ) (hd : 0 < d) (hdT : (d : ℝ) ≤ T)
      (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
      ‖∑ n ∈ Icc 1 N, (b n : ℂ)*χ (n : ZMod d)‖ ≤ S := by
    have heq : (∑ n ∈ Icc 1 N, (b n : ℂ)*χ (n : ZMod d)) =
        (∑ n ∈ P, (β n : ℂ)*χ (n : ZMod d))/(W : ℂ) := by
      calc
        _ = ∑ n ∈ P, (b n : ℂ)*χ (n : ZMod d) :=
          (sum_subset hP (fun n _ hn => by simp [b,hn])).symm
        _ = _ := by
          rw [sum_div]
          apply sum_congr rfl
          intro n hn
          simp only [b, if_pos hn, Complex.ofReal_div]
          ring
    rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hW.le, div_le_iff₀ hW, mul_comm]
    exact hChar d hd hdT χ hχ
  have hAxis {g : ℕ} (hg : g ∈ Icc 1 Q) : reducedGcdAxis g U ⊆ Icc 1 Q :=
    (reducedGcdAxis_subset_Icc_div (mem_Icc.mp hg).1 hU).trans
      (Icc_subset_Icc_right (Nat.div_le_self Q g))
  have hWeight {g i : ℕ} (hg : g ∈ Icc 1 Q) (hi : i ∈ reducedGcdAxis g U) :
      |f (g*i)| ≤ 1 :=
    hf _ ((mem_reducedGcdAxis (mem_Icc.mp hg).1 U).mp hi)
  have hrows := weightedRoughZeroMode_commonBlock_le_of_characterSW
    N Z R Q G b M hZ hR hG (fun g _ => reducedGcdAxis g U) (fun g _ => reducedGcdAxis g U)
    (fun g _ i => f (g*i)) (fun g _ i => f (g*i))
    (fun _ hg _ _ => hAxis hg) (fun _ hg _ _ => hAxis hg)
    (fun _ hg _ _ _ hi => hWeight hg hi) (fun _ hg _ _ _ hi => hWeight hg hi) hb
    (fun n _ hn => hrough n (hbmem hn)) hT hCharB
  have hsum := originalLowTailZero_le_commonRows M N R Q P U V hP hU hV b f
  dsimp only at hsum
  simp_rw [hpad] at hsum
  have hnorm := hsum.trans (show _ ≤ fullLevelZeroModeCost N R Q G Z M T S by
    simpa only [fullLevelZeroModeCost] using hrows)
  have hscale (q i j : ℕ) :
      (∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (q*i) (q*j) n₁ n₂) =
      W^2 * ∑ n₁ ∈ P, ∑ n₂ ∈ P, b n₁*b n₂*unitCenteredZeroMode M (q*i) (q*j) n₁ n₂ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n₁ hn₁
    rw [mul_sum]
    apply sum_congr rfl
    intro n₂ hn₂
    rw [hbc hn₁, hbc hn₂]
    ring
  calc
    _ = W^2 * (∑ q ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
          ∑ n₁ ∈ P, ∑ n₂ ∈ P, b n₁*b n₂*unitCenteredZeroMode M (q*i) (q*j) n₁ n₂) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hscale]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (sq_nonneg W)
end H1LowTail
end
end
/- H1BTypeIIFullLevelZeroScale -/
section
noncomputable section
open TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem fullLevelZeroModeCost_le (N R Q G Z : ℕ) (M T S E J : ℝ)
    (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hE : 1 ≤ E) (hJ : 1 ≤ J)
    (hT : J ≤ T) (hG : J ≤ (G : ℝ)) (hZ : T*E*J ≤ Z)
    (hS : 0 ≤ S) (hSmall : T*S ≤ (N : ℝ)/J)
    (hLogQ : 1+Real.log Q ≤ E) (hLog₂Q : (Nat.log2 Q : ℝ) ≤ E)
    (hLogG : 1+Real.log G ≤ E) :
    let D := 2*R*G
    (D : ℝ)*J ≤ N → 1+Real.log D ≤ E → ((Nat.log2 D+1 : ℕ) : ℝ) ≤ E →
    commonLogCost 1 D ≤ E →
    fullLevelZeroModeCost N R Q G Z M T S ≤
      36*E^7*(|M*dyadicCutoffMass|/(R : ℝ))*((N : ℝ)^2/J) := by
  intro D hD hLogD hLog₂D hCost
  have hE₀ : 0 < E := zero_lt_one.trans_le hE
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hT₀ : 0 < T := hJ₀.trans_le hT
  have hR₀ : 0 < (R : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hR)
  have hG₁ : (1 : ℝ) ≤ G := hJ.trans hG
  have hG₀ : 0 < (G : ℝ) := zero_lt_one.trans_le hG₁
  have hD₁ : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by decide) (zero_lt_one.trans_le hR))
    (Nat.cast_pos.mp hG₀)
  have hLogD₀ : 0 ≤ 1+Real.log D := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hD₁)]
  have hLogQ₀ : 0 ≤ 1+Real.log Q := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hQ)]
  have hLog₂D' : (Nat.log2 D : ℝ) ≤ E := (by exact_mod_cast Nat.le_succ (Nat.log2 D) :
    (Nat.log2 D : ℝ) ≤ ((Nat.log2 D+1 : ℕ) : ℝ)).trans hLog₂D
  have hDcut : (D : ℝ) ≤ (N : ℝ)/J := (le_div_iff₀ hJ₀).2 hD
  have hRcut : (R : ℝ) ≤ (N : ℝ)/J := by
    apply le_trans _ hDcut
    dsimp only [D]
    push_cast
    nlinarith only [mul_nonneg hR₀.le (sub_nonneg.mpr hG₁)]
  have hRN : (R : ℝ) ≤ N := hRcut.trans (div_le_self (Nat.cast_nonneg N) hJ)
  let K : ℝ := (N : ℝ)^2/J
  let F : ℝ := ((N/Z : ℕ) : ℝ)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hTE : 1 ≤ T*E := one_le_mul_of_one_le_of_one_le (hJ.trans hT) hE
  have hTJ : 0 < T*E*J := by positivity
  have hFcut : F ≤ (N : ℝ)/(T*E*J) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hTJ hZ)
  have hFJ : F ≤ (N : ℝ)/J := hFcut.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hJ₀ (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hTE hJ₀.le))
  have hConductor : T*(S+(Nat.log2 D : ℝ)*F) ≤ 2*((N : ℝ)/J) := by
    have hMask : T*((Nat.log2 D : ℝ)*F) ≤ (N : ℝ)/J := calc
      _ ≤ T*(E*((N : ℝ)/(T*E*J))) := by gcongr
      _ = _ := by field_simp [hT₀.ne', hE₀.ne']
    rw [mul_add]
    linarith only [hSmall,hMask]
  have hSmallCost : T^2*(S+(Nat.log2 D : ℝ)*F)^2 ≤ 4*K := calc
    _ = (T*(S+(Nat.log2 D : ℝ)*F))^2 := by ring
    _ ≤ (2*((N : ℝ)/J))^2 := pow_le_pow_left₀ (by positivity) hConductor 2
    _ = 4*(K/J) := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_self hK hJ) (by norm_num)
  have hHigh : commonHighCost 1 D N T ≤ 6*E*K := by
    unfold commonHighCost
    have h₁ : 2*(N : ℝ)^2/T ≤ 2*K := by
      dsimp only [K]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hJ₀ hT)
        (by norm_num)
    have h₂ : 4*(N : ℝ)*(D : ℝ)*commonLogCost 1 D ≤ 4*E*K := calc
      _ ≤ 4*(N : ℝ)*((N : ℝ)/J)*E := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hDcut (by positivity)) hCost
          (commonLogCost_nonneg (by decide) hD₁) (by positivity)
      _ = _ := by dsimp only [K]; ring
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hE) hK]
  have hV : (1+Real.log D)^2 * (((Nat.log2 D+1 : ℕ) : ℝ)*commonHighCost 1 D N T +
      T^2*(S+(Nat.log2 D : ℝ)*F)^2) ≤ 10*E^4*K := calc
    _ ≤ E^2*(E*(6*E*K)+4*K) := by
      have hHigh₀ := commonHighCost_nonneg (u := 1) (N := N) (by decide) hD₁ hT₀
      gcongr
    _ = 6*E^4*K + 4*E^2*K := by ring
    _ ≤ _ := by
      have hp : E^2 ≤ E^4 := pow_le_pow_right₀ hE (by decide)
      linarith [mul_le_mul_of_nonneg_right hp hK]
  have hLargeG : 2*(R : ℝ)*(((N : ℝ)/((R : ℝ)*G)+1)*(N : ℝ)) ≤ 4*K := calc
    _ = 2*((N : ℝ)^2/G) + 2*(R : ℝ)*(N : ℝ) := by field_simp [hR₀.ne',hG₀.ne']
    _ ≤ 2*K+2*((N : ℝ)/J)*(N : ℝ) := add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hJ₀ hG) (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRcut (by norm_num)) (by positivity))
    _ = _ := by dsimp only [K]; ring
  have hA : (1+Real.log G) *
        ((1+Real.log D)^2 * (((Nat.log2 D+1 : ℕ) : ℝ)*commonHighCost 1 D N T +
          T^2*(S+(Nat.log2 D : ℝ)*F)^2)) +
      (1+Real.log Q)*(2*(R : ℝ)*(((N : ℝ)/((R : ℝ)*G)+1)*(N : ℝ))) ≤ 14*E^5*K := calc
    _ ≤ E*(10*E^4*K) + E*(4*K) := by
      apply add_le_add
      · have hHigh₀ := commonHighCost_nonneg (u := 1) (N := N) (by decide) hD₁ hT₀
        exact mul_le_mul hLogG hV (by positivity) hE₀.le
      · exact mul_le_mul hLogQ hLargeG (by positivity) hE₀.le
    _ ≤ _ := by
      have hp : E^1 ≤ E^5 := pow_le_pow_right₀ hE (by decide)
      rw [pow_one] at hp
      nlinarith only [mul_le_mul_of_nonneg_right hp hK]
  have hMask : (2*(R : ℝ))*(((N : ℝ)/(R : ℝ)+1)*
      ((2*(Nat.log2 Q : ℝ))*F))*(1+Real.log Q) ≤ 8*E^2*K := calc
    _ = (2*((N : ℝ)+R))*((2*(Nat.log2 Q : ℝ))*F)*(1+Real.log Q) := by field_simp [hR₀.ne']
    _ ≤ (4*(N : ℝ))*(2*E*((N : ℝ)/J))*E := by
      have h : 2*((N : ℝ)+R) ≤ 4*(N : ℝ) := by linarith
      gcongr
    _ = _ := by dsimp only [K]; ring
  calc
    _ ≤ E^2*(|M*dyadicCutoffMass|/(R : ℝ))*(2*(14*E^5*K)+8*E^2*K) := by
      dsimp only [fullLevelZeroModeCost]
      have hHigh₀ := commonHighCost_nonneg (u := 1) (N := N) (by decide) hD₁ hT₀
      gcongr
    _ ≤ E^2*(|M*dyadicCutoffMass|/(R : ℝ))*(36*E^5*K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp : E^2 ≤ E^5 := pow_le_pow_right₀ hE (by decide)
      linarith [mul_le_mul_of_nonneg_right hp hK]
    _ = _ := by dsimp only [K]; ring
end H1LowTail
end
end
/- H1BTypeIIFullLevelZeroSeparation -/
section
noncomputable section
open Filter Real
open scoped Topology
namespace H1LowTail
theorem eventually_fullLevelZeroGcd_scale (B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (v s : ℝ) (N R : ℕ),
      s+η ≤ v → (R : ℝ) ≤ x^s → x^v ≤ (N : ℝ) →
      let J := (Real.log x)^B
      let G := ⌈J⌉₊
      1 ≤ J ∧ J ≤ (G : ℝ) ∧ ((2*R*G : ℕ) : ℝ)*J ≤ (N : ℝ) := by
  let cost (x : ℝ) := 4*(Real.log x)^(2*B)/x^η
  have hsmall : Tendsto cost atTop (𝓝 0) := by
    simpa only [cost, Real.rpow_natCast, mul_div_assoc, mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop ((2*B : ℕ) : ℝ) hη).tendsto_div_nhds_zero).const_mul 4
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with x hx hL hcost
  intro v s N R hvs hR hN
  let J := (Real.log x)^B
  let G := ⌈J⌉₊
  have hx₀ : 0 < x := by linarith
  have hJ : 1 ≤ J := one_le_pow₀ hL
  have hG : (G : ℝ) ≤ 2*J := (Nat.ceil_lt_add_one (zero_le_one.trans hJ)).le.trans (by linarith)
  have hcost' : 4*J^2 ≤ x^η := by
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hx₀ η)).mp hcost
    change 4*(Real.log x)^(2*B) < 1*x^η at h
    rw [one_mul, Nat.mul_comm 2 B, pow_mul] at h
    exact h.le
  refine ⟨hJ,Nat.le_ceil _,?_⟩
  change ((2*R*G : ℕ) : ℝ)*J ≤ (N : ℝ)
  push_cast
  calc
    _ ≤ (2*x^s*(2*J))*J :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hG (Nat.cast_nonneg _) (by positivity))
        (zero_le_one.trans hJ)
    _ = x^s*(4*J^2) := by ring
    _ ≤ x^s*x^η := mul_le_mul_of_nonneg_left hcost' (by positivity)
    _ = x^(s+η) := (Real.rpow_add hx₀ _ _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx.le hvs).trans hN
end H1LowTail
end
end
/- H1BTypeIIFullLevelZeroBox -/
section
noncomputable section
open Filter Finset TwinH2.Linnik TwinH2.CommonModulusLS H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
private theorem fullLevelZero_logBounds {x K : ℝ} (hx : 2 ≤ x) (hlog : 1 ≤ Real.log x)
    (hK : K = 20+12/Real.log 2) {m : ℕ} (hm : 1 ≤ m) (hmX : (m : ℝ) ≤ 2*x) :
    1+Real.log m ≤ K*Real.log x ∧
      ((Nat.log2 m+1 : ℕ) : ℝ) ≤ K*Real.log x ∧ commonLogCost 1 m ≤ K*Real.log x := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₀ : 20 ≤ K := by rw [hK]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 12) h₂.le]
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hm)
  have hx₀ : 0 < x := by linarith
  have hlog₂x := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hmLog : Real.log m ≤ 2*Real.log x := calc
    _ ≤ Real.log (2*x) := Real.log_le_log hm₀ hmX
    _ = Real.log 2+Real.log x := Real.log_mul (by norm_num) hx₀.ne'
    _ ≤ _ := by linarith only [hlog₂x]
  have hlog2m : (Nat.log2 m : ℝ)*Real.log 2 ≤ 2*Real.log x := by
    have hpow : (2 : ℝ)^(Nat.log2 m) ≤ (m : ℝ) := by
      have h : 2^Nat.log2 m ≤ m := by
        rw [Nat.log2_eq_log_two]
        exact Nat.pow_log_le_self 2 (zero_lt_one.trans_le hm).ne'
      exact_mod_cast h
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h
    exact h.trans hmLog
  have hLog₂Div := (le_div_iff₀ h₂).2 hlog2m
  refine ⟨?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hK₀ (show 0 ≤ Real.log x by linarith)
    linarith only [hmLog,hlog,h]
  · rw [Nat.cast_add,Nat.cast_one,hK]
    have hDiv : 2*Real.log x/Real.log 2 ≤ (12/Real.log 2)*Real.log x := calc
      _ ≤ (12*Real.log x)/Real.log 2 := div_le_div_of_nonneg_right (by linarith) h₂.le
      _ = _ := by ring
    linarith only [hLog₂Div,hDiv,hlog]
  · rw [commonLogCost,hK]
    simp only [Nat.cast_one,one_mul]
    rw [Real.log_pow,Real.log_mul (by norm_num) hm₀.ne']
    have hDiv : (2 : ℝ)*(2*(Real.log 2+Real.log m) / Real.log 2) ≤
        (12/Real.log 2)*Real.log x := calc
      _ = (4*(Real.log 2+Real.log m))/Real.log 2 := by ring
      _ ≤ (12*Real.log x)/Real.log 2 :=
        div_le_div_of_nonneg_right (by linarith only [hlog₂x,hmLog]) h₂.le
      _ = _ := by ring
    linarith only [hDiv,hlog]
section
theorem eventually_hardHBBoxAxis_zeroMode_logSaving (hInput : TailSharedZero.Interval185)
    (k A : ℕ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ (v s : ℝ) (R Q y : ℕ) (j : Fin 6) (boxes : List (Finset ℕ))
        (labels : List Bool) (b : Bool) (U V : Finset ℕ) (M : ℝ) (f : ℕ → ℝ),
      η ≤ v → v ≤ 1 → s+δ ≤ v → 1 ≤ R → 1 ≤ Q → (R : ℝ) ≤ x^s → (Q : ℝ) ≤ 2*x →
      U ⊆ Icc 1 Q → V ⊆ Icc R (2*R) → (∀ i ∈ U, |f i| ≤ 1) →
      (∀ B₀ ∈ boxes, ∃ lo hi : ℕ, B₀ = Ioc lo hi) →
      let P₀ := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let fs := hardHBBoxFunctions P₀ (hardHBOrderedFunctions y j) boxes
      let axis := ((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst
      let β := hardHBBoxAxis fs labels b
      let Y := x^v
      let P := (Icc (1 : ℕ) ⌊2*Y⌋₊).filter (fun n : ℕ =>
        Y < (n : ℝ) ∧ (n : ℝ) ≤ 2*Y ∧ Squarefree n ∧ n.Coprime P₀)
      let W := ((1+Real.log (2*x))*(Real.log x)^2)^12
      axis.length = k →
      (∑ q ∈ V, ∑ i ∈ U, ∑ j' ∈ U, f i*f j'*
        ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (q*i) (q*j') n₁ n₂) ≤
        C*W^2*(|M*dyadicCutoffMass|/(R : ℝ))*Y^2/(Real.log x)^A := by
  let B := A+7
  let K := 20+12/Real.log 2
  have hK : 20 ≤ K := by
    dsimp only [K]
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 12)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hK₀ : 0 < K := by linarith
  obtain ⟨C₀,hC₀,hChar⟩ := (eventually_hardHBBoxAxis_rough_squarefree_character_logSaving hInput)
    k (2*B+1) B hη
  refine ⟨144*K^7/η^B,by positivity,?_⟩
  filter_upwards [hChar, eventually_fullLevelZeroGcd_scale B hδ,
    eventually_roughOrdered_integerCutoff (2*B+2),
    eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max K (max 2 (max 1 C₀/η))),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (1 : ℝ)]
    with x hAt hSep hZ hx hlog hpow
  intro v s R Q y j boxes labels b U V M f hηv hv hs hR hQ hRx hQx hU hV hf hBoxes
    P₀ fs axis β Y P W hk
  let L := Real.log x
  let E := K*L
  let J := (Real.log Y)^B
  let G := ⌈J⌉₊
  let N := ⌊2*Y⌋₊
  let D := 2*R*G
  let z := ⌈roughSiftingThreshold x⌉₊-1
  let S := C₀*Y/(Real.log Y)^(2*B+1)
  have hY : 1 ≤ Y := hpow.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hηv)
  have hYx : Y ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith) hv).trans_eq (Real.rpow_one _)
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hL2 : (2 : ℝ) ≤ L := ((le_max_left 2 _).trans (le_max_right K _)).trans hlog
  have hL₁ : 1 < L := by linarith only [hL2]
  have hL₀ : 0 < L := zero_lt_one.trans hL₁
  have hLE : K ≤ L := (le_max_left _ _).trans hlog
  have hLsmall : max 1 C₀/η ≤ L := ((le_max_right 2 _).trans (le_max_right K _)).trans hlog
  have hYL : η*L ≤ Real.log Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) η)
      (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hηv)
    rw [Real.log_rpow (by linarith : 0 < x)] at h
    simpa only [L,Y,mul_comm] using h
  have hYLog₀ : 0 < Real.log Y := (mul_pos hη hL₀).trans_le hYL
  have hYLogMax : max 1 C₀ ≤ Real.log Y :=
    ((div_le_iff₀ hη).mp hLsmall).trans (by simpa only [mul_comm] using hYL)
  have hYLog : 1 ≤ Real.log Y := (le_max_left 1 C₀).trans hYLogMax
  have hJ : 1 ≤ J := one_le_pow₀ hYLog
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hG : J ≤ (G : ℝ) := Nat.le_ceil _
  have hG₁ : 1 ≤ G := by exact_mod_cast hJ.trans hG
  have hYFloor : Y ≤ (N : ℝ) := by
    have hh := Nat.lt_floor_add_one (2*Y)
    dsimp only [N]
    linarith
  have hN : (N : ℝ) ≤ 2*Y := Nat.floor_le (by positivity)
  have hJx : J ≤ L^B := pow_le_pow_left₀ hYLog₀.le (Real.log_le_log hY₀ hYx) _
  have hGx : G ≤ ⌈L^B⌉₊ := Nat.ceil_mono hJx
  have hD : (D : ℝ)*J ≤ (N : ℝ) :=
    (mul_le_mul (Nat.cast_le.mpr (Nat.mul_le_mul_left (2*R) hGx)) hJx hJ₀.le
      (Nat.cast_nonneg _)).trans (hSep v s N R hs hRx hYFloor).2.2
  have hDx : (D : ℝ) ≤ 2*x :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hJ).trans (hD.trans
      (hN.trans (mul_le_mul_of_nonneg_left hYx (by norm_num))))
  have hD₁ : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by decide) hR) hG₁
  have hGx' : (G : ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (by simpa only [one_mul] using (Nat.mul_le_mul_right G (show 1 ≤ 2*R by omega)))).trans hDx
  obtain ⟨hLogD,hLog₂D,hCost⟩ := fullLevelZero_logBounds hx hL₁.le rfl hD₁ hDx
  obtain ⟨hLogQ,hLog₂Q',_⟩ := fullLevelZero_logBounds hx hL₁.le rfl hQ hQx
  obtain ⟨hLogG,_,_⟩ := fullLevelZero_logBounds hx hL₁.le rfl hG₁ hGx'
  have hLog₂Q : (Nat.log2 Q : ℝ) ≤ E := by push_cast at hLog₂Q'; linarith
  have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le (by linarith) hL₁.le
  have hZcut : J*E*J ≤ (z : ℝ) := calc
    _ ≤ L^B*(L*L)*L^B := by dsimp only [E]; gcongr
    _ = L^(2*B+2) := by
      rw [show 2*B+2 = B*2+2 by omega, pow_add L (B*2) 2, pow_mul L B 2]
      ring
    _ ≤ _ := hZ.2.1
  have hSmall : J*S ≤ (N : ℝ)/J := by
    have hC : C₀ ≤ Real.log Y := (le_max_right 1 C₀).trans hYLogMax
    apply (le_div_iff₀ hJ₀).2
    have hdenom : (Real.log Y)^(2*B+1) = J^2*Real.log Y := by
      rw [show 2*B+1 = B*2+1 by omega, pow_add (Real.log Y) (B*2) 1,
        pow_mul (Real.log Y) B 2, pow_one]
    have he : J*S*J = C₀*Y/Real.log Y := by
      dsimp only [S]
      rw [hdenom]
      field_simp [hYLog₀.ne',hJ₀.ne']
    rw [he]
    have h : C₀*Y/Real.log Y ≤ Y := (div_le_iff₀ hYLog₀).2 (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hC hY₀.le)
    exact h.trans hYFloor
  have hW : 1 ≤ W := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by linarith [Real.log_nonneg (show 1 ≤ 2*x by linarith)]) (one_le_pow₀ hL₁.le))
  have hP : P ⊆ Icc (1 : ℕ) N := filter_subset _ _
  have hβPoint (n : ℕ) (hn : n ∈ P) : |β n| ≤ W := by
    have hb := (mem_filter.mp hn).2
    simpa only [Real.norm_eq_abs] using hardHBBoxAxis_norm_le hx hL₁ y j boxes labels b
      (mem_Icc.mp (hP hn)).1 (hb.2.1.trans (by linarith)) hb.2.2.2
  have hRough (n : ℕ) (hn : n ∈ P) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : z ≤ p :=
    ((hZ.2.2.2 p).mpr (roughSiftingThreshold_le_prime_of_coprime
      (mem_filter.mp hn).2.2.2.2 hp hd)).le
  have hShort (d : ℕ) (hd : 0 < d) (hdJ : (d : ℝ) ≤ J)
      (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
      ‖∑ n ∈ P, (β n : ℂ)*χ (n : ZMod d)‖ ≤ W*S := by
    have hh := hAt Y (Real.rpow_le_rpow_of_exponent_le (by linarith) hηv)
      hYx y j boxes labels b hk hBoxes d hd hdJ χ hχ
    have h' : ‖∑ n ∈ P, (β n : ℂ)*χ (n : ZMod d)‖ ≤ S := by
      change _ ≤ C₀*Y/(Real.log Y)^(2*B+1)
      simpa only [P,sum_filter,apply_ite (fun z : ℝ => (z : ℂ)),Complex.ofReal_zero,
        ite_mul,zero_mul] using hh
    exact h'.trans (le_mul_of_one_le_left (by positivity) hW)
  have hb := originalLowTailZero_le_characterSW M N R Q G z hR hG₁ hZ.1
    P U V hP hU hV β f (zero_lt_one.trans_le hW) hJ₀ hβPoint hf hRough hShort
  have hc := fullLevelZeroModeCost_le N R Q G z M J S E J hR hQ hE hJ le_rfl hG hZcut
    (by positivity) hSmall hLogQ hLog₂Q hLogG hD hLogD hLog₂D hCost
  refine hb.trans ((mul_le_mul_of_nonneg_left hc (sq_nonneg W)).trans ?_)
  have hJlower : (η*L)^B ≤ J := pow_le_pow_left₀ (by positivity) hYL _
  have hJlower₀ : 0 < (η*L)^B := pow_pos (mul_pos hη hL₀) _
  calc
    _ ≤ W^2*(36*E^7*(|M*dyadicCutoffMass|/(R : ℝ))*((2*Y)^2/(η*L)^B)) := by
      gcongr
    _ = _ := by
      dsimp only [E,B,L]
      simp only [mul_pow,pow_add]
      field_simp [hη.ne',show Real.log x ≠ 0 from hL₀.ne']
      ring
end
end H1LowTail
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open H1Tail.TypeIII H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TailBalancedZero

theorem printed_product (x : ℝ) :
    roughSiftingPrimeProduct (roughSiftingThreshold x) = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  P := by
  unfold roughSiftingPrimeProduct roughSiftingThreshold AnalyticNumberTheory.Mertens.primesUpTo
  refine prod_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter]
  tauto
theorem printed_weight (x : ℝ) (y : ℕ) (o : Fin 6)
    (boxes : List (Finset ℕ)) (lab : List Bool) (b : Bool) :
    ((hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
        (hardHBOrderedFunctions y o) boxes).zip lab |>.filter (fun p=>p.2==b)).map Prod.fst =
      let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F := by
  have hf (P : ℕ) (fs : List (ArithmeticFunction ℝ)) : hardHBBoxFunctions P fs boxes =
      fs.zipWith (fun (f : ArithmeticFunction ℝ) (B : Finset ℕ) => ⟨fun n =>
        if n∈B∧n.Coprime P then f n else 0, by split_ifs <;> simp⟩) boxes := rfl
  have hμ : BombieriVinogradov.VaughanIdentity.moebiusHead y =
      (⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩ : ArithmeticFunction ℝ) := by
    ext n
    simp only [BombieriVinogradov.VaughanIdentity.moebiusHead,
      BombieriVinogradov.VaughanIdentity.truncateLE_apply,ArithmeticFunction.coe_mk] <;> split_ifs <;> rfl
  simp only [hardHBOrderedFunctions,hf,hμ,printed_product]
end TailBalancedZero
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open H1Tail.TypeIII H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TailBalancedZero

theorem checked (hInput : TailSharedZero.Interval185) : ZeroMode := by
  intro k A η δ hη hδ
  obtain ⟨C,hC,hMode⟩ := (eventually_hardHBBoxAxis_zeroMode_logSaving hInput) k A hη hδ
  refine ⟨C,hC,hMode.mono ?_⟩
  intro x hMode
  dsimp only
  intro v s R Q y o boxes lab b U V M f hv hv' hs hR hQ hRs hQx hU hV hf hb hLen
  have hp := TailBalancedZero.printed_product x
  have hA := TailBalancedZero.printed_weight x y o boxes lab b
  have h := hMode v s R Q y o boxes lab b U V M f hv hv' hs hR hQ hRs hQx hU hV hf hb
    (by rw [hA]; exact hLen)
  have hBump : (⇑dyadicCutoffSchwartz : ℝ→ℂ) =
      fun u => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ) := by
    funext u
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  have hMass : dyadicCutoffMass =
       ((𝓕 (fun u:ℝ=>((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ))) (0:ℝ)).re := by
    simp only [dyadicCutoffMass,SchwartzMap.fourier_coe,hBump]
  simp only [hardHBBoxAxis, hA] at h
  simpa only [hp,hMass,unitCenteredZeroMode,centeredZeroMode] using h

end TailBalancedZero
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open ArithmeticFunction (vonMangoldt)
open Finset Real
theorem checkedCenteredCovariance185 :
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
  ∀ k A:ℕ,∀ η δ:ℝ,0<η→0<δ→∃ C>0,∀ᶠ x:ℝ in atTop,
  ∀ (v s:ℝ)(R Q y:ℕ)(o:Fin 6)(boxes:List (Finset ℕ))(lab:List Bool)(b:Bool)
  (U V:Finset ℕ)(M:ℝ)(f:ℕ→ℝ),
  η≤v→v≤1→s+δ≤v→1≤R→1≤Q→(R:ℝ)≤x^s→(Q:ℝ)≤2*x→
  U⊆Icc 1 Q→V⊆Icc R (2*R)→(∀ i∈U,|f i|≤1)→(∀ B∈boxes,∃ l h:ℕ,B=Ioc l h)→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let Fs:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=Fs.zipWith (fun f B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) boxes;
  let F:=((W.zip lab).filter (fun p=>p.2==b)).map Prod.fst;
  F.length=k→
  let w:ℝ:=((1+log (2*x))*(log x)^2)^12;
  let b₀:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let m:=((𝓕 (fun u:ℝ=>(b₀ u:ℂ))) (0:ℝ)).re;
  let z₀(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
  (M*m/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ))
  else 0;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧Squarefree n∧n.Coprime P);
  (∑ q∈V,∑ i∈U,∑ j∈U,f i*f j*∑ n∈J,∑ k∈J,F.prod n*F.prod k*z₀ (q*i) (q*j) n k)≤C*w^2*(|M*m|/(R:ℝ))*(x^v)^2/(log x)^A := by
  intro h
  exact TailBalancedZero.checked h
end
end TailSharedZero

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H2 := TailSharedZero.checkedCenteredCovariance185
