import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
The sparse nonsquarefree short axis in a Type III rectangle.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace TypeIIISquarefull
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
end MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def bilinearDiscrepancy (M N : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  (∑ m ∈ M, ∑ n ∈ N,
      if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) -
    (∑ m ∈ M, ∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℝ)
def reducedModuli (Q : Finset ℕ) (a : ℤ) : Finset ℕ :=
  Q.filter (fun q => Int.gcd a q = 1)
def signedError (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, c q * bilinearDiscrepancy M N α β a q
theorem coprime_of_product_congruent {a : ℤ} {q m n : ℕ}
    (ha : Int.gcd a q = 1) (h : Int.ModEq q ((m : ℤ) * n) a) : m.Coprime q ∧ n.Coprime q := by
  have hg : Int.gcd ((m : ℤ) * n) q = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n) q, h.eq, Int.gcd_emod, ha]
  have hmn : (m * n).Coprime q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
end AnalyticNumberTheory.Mertens
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFPrimeSquareMass -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
open Finset
open scoped BigOperators
noncomputable def harmonicSum (T : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 T, (n : ℝ)⁻¹
theorem sum_multiples_le (T d : ℕ) (hd : 0 < d)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ (Icc 1 T).filter (d ∣ ·), f n ≤
      ∑ m ∈ Icc 1 T, f (d * m) := by
  have hsub : (Icc 1 T).filter (d ∣ ·) ⊆ (Icc 1 T).image (d * ·) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, m, rfl⟩
    rcases mem_Icc.mp hn with ⟨hn1, hnT⟩
    apply mem_image.mpr
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm
      have : m = 0 := by omega
      simp [this] at hn1
    · exact (Nat.le_mul_of_pos_left m hd).trans hnT
  calc
    _ ≤ ∑ n ∈ (Icc 1 T).image (d * ·), f n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
    _ = _ := sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h)
theorem inv_totient_le_divisor_sum (n : ℕ) (hn : 0 < n) :
    (n.totient : ℝ)⁻¹ ≤ ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ := by
  have hφ : 0 < n.totient := Nat.totient_pos.mpr hn
  have h : n ≤ n.divisors.card * n.totient := by
    calc
      n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient :=
        sum_le_sum fun d hd =>
          Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hφR : 0 < (n.totient : ℝ) := by exact_mod_cast hφ
  have hR : (n : ℝ) ≤ (n.divisors.card : ℝ) * n.totient := by exact_mod_cast h
  simp only [sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hφR hnR]
  simpa using hR
theorem sum_inv_totient_le_harmonic_sq (T : ℕ) :
    ∑ n ∈ Icc 1 T, (n.totient : ℝ)⁻¹ ≤ harmonicSum T ^ 2 := by
  have hdiv (n : ℕ) (hn : n ∈ Icc 1 T) :
      n.divisors = (Icc 1 T).filter (· ∣ n) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    rcases mem_Icc.mp hn with ⟨hn1, hnT⟩
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hnT⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 T, ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ :=
      sum_le_sum fun n hn => inv_totient_le_divisor_sum n (mem_Icc.mp hn).1
    _ = ∑ d ∈ Icc 1 T, ∑ n ∈ (Icc 1 T).filter (d ∣ ·), (n : ℝ)⁻¹ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [hdiv n hn, sum_filter]
    _ ≤ ∑ d ∈ Icc 1 T, ∑ m ∈ Icc 1 T, ((d * m : ℕ) : ℝ)⁻¹ :=
      sum_le_sum fun d hd => sum_multiples_le T d (mem_Icc.mp hd).1
        (fun n => (n : ℝ)⁻¹) (fun n => by positivity)
    _ = harmonicSum T ^ 2 := by
      simp_rw [Nat.cast_mul, mul_inv, ← mul_sum]
      rw [← sum_mul, ← pow_two]
      rfl
theorem harmonicSum_nonneg (T : ℕ) : 0 ≤ harmonicSum T :=
  sum_nonneg fun n _ => by positivity
theorem harmonicSum_le_one_add_log (T : ℕ) :
    harmonicSum T ≤ 1 + Real.log T := by
  simpa only [harmonicSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log T
end MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
end
/- BombieriVinogradov.Definitions.VaughanIdentity -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenAngle (x u : ℝ) (p : ℕ) : ℝ := log (p : ℝ)/(u*log x)
end
end H1AWu
end
/- H1TailEndpoints -/
section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
def tailPrimeBand (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ (2*x)^2
end
end H1Tail
end
/- H1TailRevisedInterior -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2
open scoped Topology
namespace H1Tail
def tailInteriorPrimeBand (x : ℝ) : Finset ℕ :=
  (tailPrimeBand x).filter (fun q : ℕ => 2*x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ x^2)
end H1Tail
end
end
/- H1WuUniformTail -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
def level (t : ℝ) : ℝ := (2-4*t)/3-1/1000000
def markTime (x : ℝ) (q : ℕ) : ℝ := chenAngle x 1 q
end H1Tail.Uniform
end
end
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def box (x a b : ℝ) : Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
end H1Tail.Uniform
end
end
/- H1WuPaths -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
structure Band where
  a : ℝ
  b : ℝ
  lo : 1/3 ≤ a
  lt : a < b
  hi : b ≤ 2/5
  narrow : b-a ≤ 1/100000000
end H1Tail.Flow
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
def roughSiftingThreshold (x : ℝ) : ℝ :=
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
def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
theorem roughSiftingPrimeProduct_primeFactors (z : ℝ) :
    (roughSiftingPrimeProduct z).primeFactors =
      (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z) := by
  exact Nat.primeFactors_prod fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBLabelReturn -/
section
noncomputable section
open Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators
namespace H1Tail.TypeIII
variable {Tag Short Family : Type*}
def hardHBCofactorDyadicIndex (s : ℕ) : ℕ := Nat.log 2 s
theorem hardHBCofactorDyadicIndex_mem {s : ℕ} (hs : 0 < s) :
    s ∈ Ico (2^hardHBCofactorDyadicIndex s) (2*2^hardHBCofactorDyadicIndex s) := by
  apply mem_Ico.mpr
  refine ⟨Nat.pow_log_le_self 2 hs.ne',?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) s
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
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
private theorem roughWeight_prod_cast_rpow (P : Finset ℕ) (f : ℕ → ℕ) (a : ℝ) :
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
def hardHBBoxFunctions (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ)) :
    List (ArithmeticFunction ℝ) := fs.zipWith (hardHBBoxFactor P) boxes
def hardHBBoxAxis (fs : List (ArithmeticFunction ℝ)) (labels : List Bool) (b : Bool) :
    ArithmeticFunction ℝ := (((fs.zip labels).filter (fun p => p.2 == b)).map Prod.fst).prod
private theorem mem_hardHBBoxFunctions (P : ℕ) (F : ArithmeticFunction ℝ)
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
end H1Tail.TypeIII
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
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
def fullLevelShortSupport (x v : ℝ) : Finset ℕ :=
  (Icc (1 : ℕ) ⌊2*x^v⌋₊).filter (fun n : ℕ =>
    x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
def fullLevelHBWeight (x : ℝ) : ℝ :=
  ((1+Real.log (2*x))*(Real.log x)^2)^12
end H1LowTail
end
end
/- H1BTypeIIFullLevelSquarefree -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Tail.TypeIII
theorem roughShort_not_squarefree_card_le (N Z : ℕ) (hZ : 1 ≤ Z) (hZN : Z ≤ N)
    (P : Finset ℕ) (hP : P ⊆ Ioc 0 N)
    (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z < p) :
    ((P.filter (fun n => ¬Squarefree n)).card : ℝ) ≤ (N : ℝ)/Z := by
  let U := Ico Z N
  let E (d : ℕ) := (Ioc 0 N).filter (fun n => (d+1)*(d+1) ∣ n)
  have hsub : P.filter (fun n => ¬Squarefree n) ⊆ U.biUnion E := by
    intro n hn
    have hPn := (mem_filter.mp hn).1
    have hnN := mem_Ioc.mp (hP hPn)
    have hs := (mem_filter.mp hn).2
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hpp⟩ := hs
    have hpd : p ∣ n := (dvd_mul_right p p).trans hpp
    have hpN := (Nat.le_of_dvd hnN.1 hpd).trans hnN.2
    have hpZ := hrough n hPn p hp hpd
    let d := p-1
    have hdp : d+1 = p := by dsimp only [d]; omega
    refine mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨hP hPn, ?_⟩⟩
    rw [hdp]
    exact hpp
  have hc : ((P.filter (fun n => ¬Squarefree n)).card : ℝ) ≤ ∑ d ∈ U, ((E d).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le (s := U) (t := E))
  have hpoint (d : ℕ) (hd : d ∈ U) :
      ((E d).card : ℝ) ≤ (N : ℝ)*(1/(d : ℝ)-1/((d : ℝ)+1)) := by
    have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr (hZ.trans (mem_Ico.mp hd).1)
    have hstep : 0 < (d : ℝ)+1 := by positivity
    dsimp only [E]
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    calc
      _ ≤ (N : ℝ) / (((d+1)*(d+1) : ℕ) : ℝ) := Nat.cast_div_le
      _ = (N : ℝ)*(1/((d : ℝ)+1)^2) := by push_cast; ring
      _ ≤ (N : ℝ)*(1/((d : ℝ)*((d : ℝ)+1))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hd₀ hstep)
        nlinarith only [hstep]
      _ = _ := by field_simp; ring
  have hsum : (∑ d ∈ U, (1/(d : ℝ)-1/((d : ℝ)+1))) = 1/(Z : ℝ)-1/(N : ℝ) := by
    have he := sum_Ico_sub (fun k : ℕ => -(1/(k : ℝ))) hZN
    simpa only [U, Nat.cast_add, Nat.cast_one, neg_sub_neg] using he
  calc
    _ ≤ ∑ d ∈ U, (N : ℝ)*(1/(d : ℝ)-1/((d : ℝ)+1)) := hc.trans (sum_le_sum hpoint)
    _ = (N : ℝ)*(1/(Z : ℝ)-1/(N : ℝ)) := by rw [← mul_sum, hsum]
    _ ≤ _ := by
      calc
        _ ≤ (N : ℝ)*(1/(Z : ℝ)) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity : 0 ≤ 1/(N : ℝ)))
            (Nat.cast_nonneg _)
        _ = _ := mul_one_div _ _
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelSquarefreeReturn -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private theorem shortAxis_progression_card_le {n d M : ℕ} {a : ℤ}
    (ha : Int.gcd a d = 1) (T : Finset ℕ) (hT : T ⊆ Icc 1 M) :
    ((T.filter (fun m : ℕ => Int.ModEq d ((m : ℤ)*n) a)).card : ℝ) ≤ (M : ℝ)/d+1 := by
  let P := T.filter (fun m : ℕ => Int.ModEq d ((m : ℤ)*n) a)
  have hinj : Set.InjOn (fun m : ℕ => m/d) (P : Set ℕ) := by
    intro m hm m' hm' he
    have h₁ := (mem_filter.mp (show m ∈ P from hm)).2
    have h₂ := (mem_filter.mp (show m' ∈ P from hm')).2
    have hc := (coprime_of_product_congruent ha h₁).2
    have hn' : n*m ≡ n*m' [MOD d] := Int.natCast_modEq_iff.mp
      (by simpa only [Nat.cast_mul,mul_comm] using h₁.trans h₂.symm)
    have heq := Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one hn'
    change m%d = m'%d at heq
    change m/d = m'/d at he
    have hv := Nat.mod_add_div m d
    rw [heq,he,Nat.mod_add_div] at hv
    exact hv.symm
  have hcard : P.card ≤ M/d+1 := by
    calc
      _ ≤ (Icc 0 (M/d)).card := card_le_card_of_injOn (fun m : ℕ => m/d)
        (fun m hm => mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right
          (mem_Icc.mp (hT (mem_filter.mp hm).1)).2⟩) hinj
      _ = _ := by rw [Nat.card_Icc,Nat.sub_zero]
  have hcast : (P.card : ℝ) ≤ ((M/d : ℕ) : ℝ)+1 := by exact_mod_cast hcard
  exact hcast.trans (add_le_add (show ((M/d : ℕ) : ℝ) ≤ (M : ℝ)/d from Nat.cast_div_le) le_rfl)
private theorem abs_shortAxis_bilinearDiscrepancy_le {d M : ℕ} {a : ℤ}
    (ha : Int.gcd a d = 1) (T E : Finset ℕ) (hT : T ⊆ Icc 1 M)
    (α β : ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ m ∈ T, |α m| ≤ A) (hβ : ∀ n ∈ E, |β n| ≤ B) :
    |bilinearDiscrepancy T E α β a d| ≤
      (A*B)*(E.card : ℝ)*((M : ℝ)/d+1+(M : ℝ)/(d.totient : ℝ)) := by
  have hc : (T.card : ℝ) ≤ M := by
    have hh := card_le_card hT
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  have hp (n : ℕ) (hn : n ∈ E) :
      |∑ m ∈ T, if Int.ModEq d ((m : ℤ)*n) a then α m*β n else 0| ≤
        ((M : ℝ)/d+1)*(A*B) := by
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ T.filter (fun m : ℕ => Int.ModEq d ((m : ℤ)*n) a), A*B :=
        sum_le_sum (fun m hm => by
          rw [abs_mul]
          exact mul_le_mul (hα m (mem_filter.mp hm).1) (hβ n hn) (abs_nonneg _) hA)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (shortAxis_progression_card_le ha T hT) (mul_nonneg hA hB)
  have hr (n : ℕ) (hn : n ∈ E) :
      |∑ m ∈ T, if (m*n).Coprime d then α m*β n else 0| ≤ (M : ℝ)*(A*B) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ T, A*B := sum_le_sum (fun m hm => by
        split_ifs
        · rw [abs_mul]
          exact mul_le_mul (hα m hm) (hβ n hn) (abs_nonneg _) hA
        · rw [abs_zero]
          exact mul_nonneg hA hB)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc (mul_nonneg hA hB)
  unfold bilinearDiscrepancy
  rw [sum_comm (s := T) (t := E),sum_comm (s := T) (t := E)]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg d.totient : 0 ≤ (d.totient : ℝ))]
  have hprog := (abs_sum_le_sum_abs _ E).trans (sum_le_sum hp)
  have hmain := (abs_sum_le_sum_abs _ E).trans (sum_le_sum hr)
  rw [sum_const,nsmul_eq_mul] at hprog hmain
  calc
    _ ≤ (E.card : ℝ)*(((M : ℝ)/d+1)*(A*B)) +
        ((E.card : ℝ)*((M : ℝ)*(A*B)))/(d.totient : ℝ) :=
      add_le_add hprog (div_le_div_of_nonneg_right hmain (Nat.cast_nonneg _))
    _ = _ := by ring
theorem abs_signedError_sub_squarefree_le {M N Z : ℕ} (hZ : 1 ≤ Z) (hZN : Z ≤ N)
    (T P D : Finset ℕ) (hT : T ⊆ Icc 1 M) (hP : P ⊆ Ioc 0 N) (α β f : ℕ → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ m ∈ T, |α m| ≤ A) (hβ : ∀ n ∈ P, |β n| ≤ B)
    (hrough : ∀ n ∈ P, ∀ p : ℕ, p.Prime → p ∣ n → Z < p) :
    |signedError T P D α β f (-2) - signedError T (P.filter Squarefree) D α β f (-2)| ≤
      (A*B)*((N : ℝ)/Z)*
        ∑ d ∈ reducedModuli D (-2), |f d| * ((M : ℝ)/d+1+(M : ℝ)/(d.totient : ℝ)) := by
  let E := P.filter (fun n => ¬ Squarefree n)
  have hsplit (g : ℕ → ℝ) : (∑ n ∈ P, g n) =
      (∑ n ∈ P.filter Squarefree, g n) + ∑ n ∈ E, g n := by
    simpa only [E] using (sum_filter_add_sum_filter_not P Squarefree g).symm
  have he : signedError T P D α β f (-2) - signedError T (P.filter Squarefree) D α β f (-2) =
      signedError T E D α β f (-2) := by
    unfold signedError
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    unfold bilinearDiscrepancy
    simp_rw [hsplit]
    rw [sum_add_distrib,sum_add_distrib]
    ring
  have hE := H1Tail.TypeIII.roughShort_not_squarefree_card_le N Z hZ hZN P hP hrough
  rw [he,signedError]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  rw [abs_mul]
  have hh := abs_shortAxis_bilinearDiscrepancy_le (mem_filter.mp hd).2 T E hT α β hA hB
    hα (fun n hn => hβ n (mem_filter.mp hn).1)
  calc
    _ ≤ |f d| * ((A*B)*(E.card : ℝ)*((M : ℝ)/d+1+(M : ℝ)/(d.totient : ℝ))) :=
      mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ ≤ _ := by
      calc
        _ ≤ |f d| * ((A*B)*((N : ℝ)/Z)*((M : ℝ)/d+1+(M : ℝ)/(d.totient : ℝ))) := by gcongr
        _ = _ := by ring
end H1LowTail
end
end
/- H1BTypeIIFullLevelSquarefreePrice -/
section
noncomputable section
open Filter Finset H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
open scoped BigOperators Classical Topology
namespace H1LowTail
private theorem box_invTotient_sum_le {X : ℝ} (hX : 1 ≤ X) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ X) :
    (∑ n ∈ S, (n.totient : ℝ)⁻¹) ≤ (1+Real.log X)^2 := by
  have hSub : S ⊆ Icc 1 ⌊X⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(hS n hn).1,Nat.le_floor (hS n hn).2⟩
  have hfloor : 0 < (⌊X⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_one] using hX) : 1 ≤ ⌊X⌋₊)
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊X⌋₊, (n.totient : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hSub (fun n _ _ => by positivity)
    _ ≤ (harmonicSum ⌊X⌋₊)^2 := sum_inv_totient_le_harmonic_sq _
    _ ≤ (1+Real.log X)^2 := by
      apply pow_le_pow_left₀ (harmonicSum_nonneg _)
      exact (harmonicSum_le_one_add_log _).trans (add_le_add le_rfl
        (Real.log_le_log hfloor (Nat.floor_le (by linarith))))
private theorem box_invTotient_mul_le {q i : ℕ} (hq : 0 < q) (hi : 0 < i) :
    ((q*i).totient : ℝ)⁻¹ ≤ (q.totient : ℝ)⁻¹*(i.totient : ℝ)⁻¹ := by
  have hqφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hiφ : 0 < (i.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hi
  have hm : (q.totient : ℝ)*i.totient ≤ (q*i).totient := by
    exact_mod_cast Nat.totient_super_multiplicative q i
  simpa only [one_div,mul_inv] using one_div_le_one_div_of_le (mul_pos hqφ hiφ) hm
private theorem box_squarefree_price_le {x v r s : ℝ} (hx : 1 < x) (hlog : 1 ≤ Real.log x)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : 0 ≤ v) (hWidth : v+r+s ≤ 1)
    (U V : Finset ℕ) (f : ℕ → ℝ)
    (hU : ∀ i ∈ U, 0 < i ∧ (i : ℝ) ≤ x^r ∧ |f i| ≤ 1)
    (hV : ∀ q ∈ V, 0 < q ∧ (q : ℝ) ≤ 2*x^s) :
    let M := x^(1-v)
    let L := ⌊2*M⌋₊
    (∑ q ∈ V, ∑ d ∈ reducedModuli (U.image (q*·)) (-2),
      |f (d/q)| * ((L : ℝ)/d+1+(L : ℝ)/(d.totient : ℝ))) ≤
      486*M*(Real.log x)^4 := by
  intro M L
  have hx₀ := zero_lt_one.trans hx
  have hL : (L : ℝ) ≤ 2*M := Nat.floor_le (by positivity)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hXr : x^r ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx.le (show r ≤ 1 by linarith only [hr,hs,hv,hWidth])
  have hXs : x^s ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx.le (show s ≤ 1 by linarith only [hr,hs,hv,hWidth])
  have hUCard : (U.card : ℝ) ≤ x^r := by
    have hSub : U ⊆ Icc 1 ⌊x^r⌋₊ := fun i hi =>
      mem_Icc.mpr ⟨(hU i hi).1,Nat.le_floor (hU i hi).2.1⟩
    have h : U.card ≤ ⌊x^r⌋₊ := (card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hVCard : (V.card : ℝ) ≤ 2*x^s := by
    have hSub : V ⊆ Icc 1 ⌊2*x^s⌋₊ := fun q hq =>
      mem_Icc.mpr ⟨(hV q hq).1,Nat.le_floor (hV q hq).2⟩
    have h : V.card ≤ ⌊2*x^s⌋₊ := (card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hRow (q : ℕ) (hq : q ∈ V) :
      (∑ d ∈ reducedModuli (U.image (q*·)) (-2),
        |f (d/q)| * ((L : ℝ)/d+1+(L : ℝ)/(d.totient : ℝ))) ≤
        ∑ i ∈ U, (1+2*(L : ℝ)*((q.totient : ℝ)⁻¹*(i.totient : ℝ)⁻¹)) := by
    have hq₀ := (hV q hq).1
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq₀ he)]
    apply sum_le_sum
    intro i hi
    have hi₀ := (hU i hi).1
    have hφ : 0 < ((q*i).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq₀ hi₀)
    have hmul := box_invTotient_mul_le hq₀ hi₀
    have hdiv : (L : ℝ)/(q*i : ℕ) ≤ (L : ℝ)/((q*i).totient : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hφ (by exact_mod_cast Nat.totient_le (q*i))
    rw [Nat.mul_div_cancel_left i hq₀]
    calc
      _ ≤ 1*((L : ℝ)/(q*i : ℕ)+1+(L : ℝ)/((q*i).totient : ℝ)) :=
        mul_le_mul_of_nonneg_right (hU i hi).2.2 (by positivity)
      _ ≤ 1+2*(L : ℝ)*((q.totient : ℝ)⁻¹*(i.totient : ℝ)⁻¹) := by
        have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) L)
        simp only [div_eq_mul_inv] at hdiv ⊢
        linarith only [hdiv,hmul']
  let H := 1+Real.log (2*x)
  have hH : 1 ≤ H := by dsimp only [H]; linarith [Real.log_nonneg (show 1 ≤ 2*x by linarith)]
  have hInvU : (∑ i ∈ U, (i.totient : ℝ)⁻¹) ≤ H^2 :=
    box_invTotient_sum_le (show 1 ≤ 2*x by linarith) U
      (fun i hi => ⟨(hU i hi).1,(hU i hi).2.1.trans (by linarith only [hXr,hx₀])⟩)
  have hInvV : (∑ q ∈ V, (q.totient : ℝ)⁻¹) ≤ H^2 :=
    box_invTotient_sum_le (show 1 ≤ 2*x by linarith) V
      (fun q hq => ⟨(hV q hq).1,(hV q hq).2.trans (by linarith only [hXs])⟩)
  have hProd : (V.card : ℝ)*(U.card : ℝ) ≤ 2*M := calc
    _ ≤ (2*x^s)*x^r := mul_le_mul hVCard hUCard (Nat.cast_nonneg _) (by positivity)
    _ = 2*x^(s+r) := by rw [Real.rpow_add hx₀]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hWidth])) (by norm_num)
  have hHlog : H ≤ 3*Real.log x := by
    dsimp only [H]
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),hlog]
  calc
    _ ≤ ∑ q ∈ V, ∑ i ∈ U, (1+2*(L : ℝ)*((q.totient : ℝ)⁻¹*(i.totient : ℝ)⁻¹)) :=
      sum_le_sum hRow
    _ = (V.card : ℝ)*(U.card : ℝ) +
        2*(L : ℝ)*((∑ q ∈ V, (q.totient : ℝ)⁻¹)*(∑ i ∈ U, (i.totient : ℝ)⁻¹)) := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,mul_assoc,← mul_sum,← sum_mul]
    _ ≤ 2*M + 2*(2*M)*(H^2*H^2) := by
      refine add_le_add hProd (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul hInvV hInvU (sum_nonneg fun _ _ => by positivity) (by positivity))
        (by positivity) (by positivity))
    _ ≤ 6*M*H^4 := by
      have h₁ : 1 ≤ H^4 := one_le_pow₀ hH
      nlinarith only [mul_nonneg hM (sub_nonneg.mpr h₁)]
    _ ≤ 486*M*(Real.log x)^4 := calc
      _ ≤ 6*M*(3*Real.log x)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hH]) hHlog _) (by positivity)
      _ = _ := by ring
theorem eventually_fullLevelBox_squarefree_error_le_of_short_lower (A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ (v r s : ℝ) (T U V : Finset ℕ) (α β ρ f : ℕ → ℝ)
      (A₀ B₀ W : ℝ),
      η ≤ v → 0 ≤ r → 0 ≤ s → v+r+s ≤ 1 →
      (∀ m ∈ T, 0 < m ∧ (m : ℝ) ≤ 2*x^(1-v) ∧ |α m| ≤ A₀) →
      (∀ i ∈ U, 0 < i ∧ (i : ℝ) ≤ x^r ∧ |f i| ≤ 1) →
      (∀ q ∈ V, 0 < q ∧ (q : ℝ) ≤ 2*x^s ∧ |ρ q| ≤ B₀) →
      0 ≤ A₀ → 0 ≤ B₀ → 0 ≤ W →
      let P := fullLevelShortSupport x v
      (∀ n ∈ P, |β n| ≤ W) →
      |(∑ q ∈ V, ρ q*signedError T P (U.image (q*·)) α β (fun d => f (d/q)) (-2)) -
        (∑ q ∈ V, ρ q*signedError T (P.filter Squarefree) (U.image (q*·)) α β
          (fun d => f (d/q)) (-2))| ≤ 972*A₀*B₀*W*x/(Real.log x)^A := by
  have hLogs := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_roughOrdered_integerCutoff (A+4),eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,hLogs.eventually_ge_atTop (1/η)] with x hCut hx hlog hloglog
  intro v r s T U V α β ρ f A₀ B₀ W hv hr hs hWidth hT hU hV hA₀ hB₀ hW P hβ
  let M := x^(1-v)
  let L := ⌊2*M⌋₊
  let N := ⌊2*x^v⌋₊
  let Z := ⌈roughSiftingThreshold x⌉₊-1
  obtain ⟨hZ,hZpow,_,hCutIff⟩ := hCut
  have hx₀ := zero_lt_one.trans hx
  have hlog₀ := Real.log_pos hx
  change 1/η ≤ Real.log (Real.log x) at hloglog
  have hZlt : (Z : ℝ) < roughSiftingThreshold x := lt_of_not_ge (fun hh =>
    (lt_irrefl Z) ((hCutIff Z).mpr hh))
  have hZle : Z ≤ N := by
    apply Nat.le_floor
    refine hZlt.le.trans ?_
    have hZx : roughSiftingThreshold x ≤ x^v := Real.rpow_le_rpow_of_exponent_le hx.le
      (((div_le_iff₀ ((div_pos zero_lt_one hη).trans_le hloglog)).mpr
        (((div_le_iff₀ hη).mp hloglog).trans_eq (mul_comm _ _))).trans hv)
    linarith only [hZx,Real.rpow_nonneg hx₀.le v]
  have hT' : T ⊆ Icc 1 L := fun m hm => mem_Icc.mpr ⟨(hT m hm).1,Nat.le_floor (hT m hm).2.1⟩
  have hP : P ⊆ Ioc 0 N := by
    intro n hn
    have h := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨h.1,h.2⟩
  have hRough (n : ℕ) (hn : n ∈ P) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : Z < p :=
    (hCutIff p).mpr (roughSiftingThreshold_le_prime_of_coprime (mem_filter.mp hn).2.2.2 hp hd)
  let G (q : ℕ) (P : Finset ℕ) := signedError T P (U.image (q*·)) α β (fun d => f (d/q)) (-2)
  let F (q : ℕ) := ∑ d ∈ reducedModuli (U.image (q*·)) (-2),
    |f (d/q)| * ((L : ℝ)/d+1+(L : ℝ)/(d.totient : ℝ))
  have hPrice := box_squarefree_price_le hx hlog hr hs (hη.le.trans hv) hWidth U V f hU
    (fun q hq => ⟨(hV q hq).1,(hV q hq).2.1⟩)
  have hProduct : x^v*M = x := by
    dsimp only [M]
    rw [← Real.rpow_add hx₀,show v+(1-v) = (1 : ℝ) by ring,Real.rpow_one]
  have hNprice : (N : ℝ)/Z ≤ 2*x^v/(Real.log x)^(A+4) :=
    div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (pow_pos hlog₀ _) hZpow
  change |(∑ q ∈ V, ρ q*G q P) - (∑ q ∈ V, ρ q*G q (P.filter Squarefree))| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ V, |ρ q*G q P-ρ q*G q (P.filter Squarefree)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ V, (B₀*(A₀*W)*((N : ℝ)/Z))*F q := by
      apply sum_le_sum
      intro q hq
      rw [← mul_sub,abs_mul]
      have he := abs_signedError_sub_squarefree_le hZ hZle T P (U.image (q*·)) hT' hP
        α β (fun d => f (d/q)) hA₀ hW (fun m hm => (hT m hm).2.2) hβ hRough
      change |G q P-G q (P.filter Squarefree)| ≤ (A₀*W)*((N : ℝ)/Z)*F q at he
      calc
        _ ≤ B₀*((A₀*W)*((N : ℝ)/Z)*F q) := mul_le_mul (hV q hq).2.2 he (abs_nonneg _) hB₀
        _ = _ := by ring
    _ = (B₀*(A₀*W)*((N : ℝ)/Z))*(∑ q ∈ V, F q) := (mul_sum ..).symm
    _ ≤ (B₀*(A₀*W)*(2*x^v/(Real.log x)^(A+4)))*(486*M*(Real.log x)^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hNprice (by positivity)) hPrice
        (sum_nonneg fun q _ => sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 972*A₀*B₀*W*(x^v*M)/(Real.log x)^A := by
      rw [pow_add]
      field_simp [hlog₀.ne']
      ring
    _ = _ := by rw [hProduct]
end H1LowTail
end
end
/- H1BTypeIIIHardHBWuGridBridge -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBWuInteriorMark (x : ℝ) (q : ℕ) : Prop :=
  (q : ℝ)^5 ≤ x^2 ∧ 2*x < (q : ℝ)^3
end H1Tail.TypeIII
end
end
/- H1BTypeIIIWuDyadicLabels -/
section
noncomputable section
open Filter
namespace H1Tail.TypeIII
def wuMarkExponent (x : ℝ) (q : ℕ) : ℝ := Real.log (q : ℝ) / Real.log x
def wuTailBoxExponent (x : ℝ) (Q : ℕ) : ℝ :=
  min (2/5) (max (1/3) (wuMarkExponent x Q))
theorem wuTailBoxExponent_mem (x : ℝ) (Q : ℕ) :
    1/3 ≤ wuTailBoxExponent x Q ∧ wuTailBoxExponent x Q ≤ 2/5 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
private theorem wu_rpow_log_ratio {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x^(Real.log y/Real.log x) = y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx),
    show Real.log x*(Real.log y/Real.log x) = Real.log y by
      field_simp [(Real.log_pos hx).ne'], Real.exp_log hy]
theorem wuTailMark_scale_of_band {x : ℝ} {q : ℕ} (hx : 1 < x)
    (hlo : x ≤ (q : ℝ)^3) (hhi : (q : ℝ)^5 ≤ (2*x)^2) :
    x^(1/3 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^(2/5 : ℝ) := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx.le
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  constructor
  · calc
      x^(1/3 : ℝ) ≤ ((q : ℝ)^3)^(1/3 : ℝ) :=
        Real.rpow_le_rpow hx₀ hlo (by norm_num)
      _ = q := by rw [← Real.rpow_natCast_mul hq₀ 3]; norm_num
  · calc
      (q : ℝ) = ((q : ℝ)^5)^(1/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul hq₀ 5]; norm_num
      _ ≤ ((2*x)^2)^(1/5 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hq₀ _) hhi (by norm_num)
      _ = (2*x)^(2/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul (mul_nonneg (by norm_num) hx₀) 2]; norm_num
      _ = 2^(2/5 : ℝ)*x^(2/5 : ℝ) := Real.mul_rpow (by norm_num) hx₀
      _ ≤ 2*x^(2/5 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx₀ _)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (2/5 : ℝ) ≤ 1))
theorem wuTailBoxExponent_mark {x : ℝ} {Q q : ℕ} (hx : 1 < x)
    (hQq : Q < q) (hqQ : q ≤ 2*Q) (hlo : x^(1/3 : ℝ) ≤ (q : ℝ))
    (hhi : (q : ℝ) ≤ 2*x^(2/5 : ℝ)) :
    let t := wuTailBoxExponent x Q
    x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ wuMarkExponent x q ∧
      wuMarkExponent x q ≤ t+Real.log 2/Real.log x := by
  let t := wuTailBoxExponent x Q
  change x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ wuMarkExponent x q ∧
    wuMarkExponent x q ≤ t+Real.log 2/Real.log x
  have hQ : 0 < Q := by omega
  have hq : 0 < q := hQ.trans hQq
  have hXQ : x^(wuMarkExponent x Q) = (Q : ℝ) :=
    wu_rpow_log_ratio hx (Nat.cast_pos.mpr hQ)
  have hXq : x^(wuMarkExponent x q) = (q : ℝ) :=
    wu_rpow_log_ratio hx (Nat.cast_pos.mpr hq)
  have hX2 : x^(Real.log 2/Real.log x) = 2 := wu_rpow_log_ratio hx (by norm_num)
  have hLower : x^t ≤ (q : ℝ) := by
    have h₁ : (1/3 : ℝ) ≤ wuMarkExponent x q := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      rwa [hXq]
    have h₂ : wuMarkExponent x Q ≤ wuMarkExponent x q := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      rw [hXQ, hXq]
      exact_mod_cast hQq.le
    rw [← hXq]
    exact Real.rpow_le_rpow_of_exponent_le hx.le
      ((min_le_right _ _).trans (max_le h₁ h₂))
  have hUpper : (q : ℝ) ≤ 2*x^t := by
    by_cases hcap : max (1/3 : ℝ) (wuMarkExponent x Q) ≤ 2/5
    · dsimp only [t, wuTailBoxExponent]
      rw [min_eq_right hcap]
      have hs : (Q : ℝ) ≤ x^(max (1/3 : ℝ) (wuMarkExponent x Q)) := by
        rw [← hXQ]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (le_max_right _ _)
      exact (show (q : ℝ) ≤ 2*(Q : ℝ) by exact_mod_cast hqQ).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    · dsimp only [t, wuTailBoxExponent]
      rwa [min_eq_left (le_of_lt (lt_of_not_ge hcap))]
  refine ⟨hLower, hUpper, ?_, ?_⟩
  · apply (Real.rpow_le_rpow_left_iff hx).mp
    rwa [hXq]
  · apply (Real.rpow_le_rpow_left_iff hx).mp
    rw [hXq, Real.rpow_add (zero_lt_one.trans hx), hX2, mul_comm]
    exact hUpper
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBWuDyadicReturn -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBWuFirstDyadicIndex (q : ℕ) : ℕ := Nat.log 2 (q-1)
theorem hardHBWuFirstDyadicIndex_mem {q : ℕ} (hq : 2 ≤ q) :
    q ∈ Ioc (2^hardHBWuFirstDyadicIndex q) (2*2^hardHBWuFirstDyadicIndex q) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (hardHBCofactorDyadicIndex_mem
    (s := q-1) (by omega : 0 < q-1))
  change 2^hardHBWuFirstDyadicIndex q ≤ q-1 at hl
  change q-1 < 2*2^hardHBWuFirstDyadicIndex q at hu
  exact mem_Ioc.mpr ⟨by omega,by omega⟩
def hardHBWuFirstDyadicRange (x : ℝ) : Finset ℕ :=
  range (Nat.log 2 (⌊2*x+2⌋₊-1)+1)
theorem hardHBWuFirstDyadicRange_card_le {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x) :
    ((hardHBWuFirstDyadicRange x).card : ℝ) ≤ (3+1/Real.log 2)*Real.log x := by
  let N := ⌊2*x+2⌋₊-1
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hN : 0 < N := by
    have hfloor : 2 ≤ ⌊2*x+2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx])
    change 0 < ⌊2*x+2⌋₊-1
    omega
  have hUp : (N : ℝ) ≤ 4*x := calc
    _ ≤ (⌊2*x+2⌋₊ : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    _ ≤ 2*x+2 := Nat.floor_le (by positivity)
    _ ≤ 4*x := by linarith
  have hpow : (2 : ℝ)^(Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(Nat.log 2 N)) (hpow.trans hUp)
  have hlog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have hLog : (Nat.log 2 N : ℝ)*Real.log 2 ≤ 2*Real.log 2+Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
      hx₀.ne',hlog4] using h
  change ((range (Nat.log 2 N+1)).card : ℝ) ≤ _
  rw [card_range,Nat.cast_add,Nat.cast_one]
  have hidx : (Nat.log 2 N : ℝ) ≤ 2+Real.log x/Real.log 2 := calc
    _ ≤ (2*Real.log 2+Real.log x)/Real.log 2 := (le_div_iff₀ hlog2).mpr hLog
    _ = _ := by field_simp [hlog2.ne'] <;> ring
  calc
    _ ≤ 3+Real.log x/Real.log 2 := (add_le_add hidx (le_refl 1)).trans_eq (by ring)
    _ = 3+Real.log x*(Real.log 2)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ 3*Real.log x+Real.log x*(Real.log 2)⁻¹ := add_le_add (by linarith only [hlog]) (le_refl _)
    _ = _ := by rw [one_div]; ring
end H1Tail.TypeIII
end
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
theorem κ_max : κ ≤ 1/1000 := by norm_num [κ]
def marks (A : Band) (x : ℝ) (j : ℕ) :=
  (Uniform.box x A.a A.b).filter (fun q => hardHBWuFirstDyadicIndex q = j)
def residual (A : Band) (x : ℝ) :=
  (Icc 1 ⌊x^(Uniform.level A.a)⌋₊).filter (fun d => d.Coprime 2)
variable {A : Band} {x : ℝ} {j : ℕ} {f : ArithmeticFunction ℝ} {o : Fin 4}
theorem mark_data {q : ℕ} (h : q ∈ marks A x j) :
    q ∈ tailPrimeBand x ∧ hardHBWuInteriorMark x q ∧
    q ∈ Ioc (2^j) (2*2^j) ∧ A.a < wuMarkExponent x q ∧ wuMarkExponent x q ≤ A.b := by
  obtain ⟨hq,he⟩ := mem_filter.mp h
  obtain ⟨hin,hl,hr⟩ := mem_filter.mp hq
  obtain ⟨ht,h₃,h₅⟩ := mem_filter.mp hin
  have hp := (mem_filter.mp ht).2.1
  refine ⟨ht,⟨h₅,h₃⟩,he ▸ hardHBWuFirstDyadicIndex_mem hp.two_le,?_,?_⟩
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hl
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hr
end H1Tail.Flow.PrimeBox
end
end
/- H1BTypeIIFullLevelWuOrderedSaving -/
section
noncomputable section
open Finset Filter H1Transfer H1LowTail
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
theorem fullLevelHBWeight_le_logPower {x : ℝ} (hx : 1 < x) (hlog : 1 ≤ Real.log x) :
    fullLevelHBWeight x ≤ (3 : ℝ)^12*(Real.log x)^36 := by
  have hTwo : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
  have hBase : 1+Real.log (2*x) ≤ 3*Real.log x := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans hx).ne']
    linarith only [hTwo,hlog]
  have hBase₀ : 0 ≤ 1+Real.log (2*x) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx]))
  unfold fullLevelHBWeight
  calc
    _ ≤ ((3*Real.log x)*(Real.log x)^2)^12 :=
      pow_le_pow_left₀ (mul_nonneg hBase₀ (sq_nonneg _)) (mul_le_mul_of_nonneg_right hBase (sq_nonneg _)) _
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1WuRectangle -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def array (x : ℝ) (j : Fin 6) (b : List (Finset ℕ)) :=
  hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
    (hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j) b
def matrix (Q R T U : Finset ℕ) (α β : ℕ → ℝ) (f : ArithmeticFunction ℝ) :=
  ∑ q ∈ Q, ∑ r ∈ R, f r * bilinearDiscrepancy T U α β (-2) (q*r)
end H1Tail.Flow.PrimeBox
end
end
/- H1WuDyad -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def part (A : Band) (x : ℝ) (k : ℕ) :=
  (residual A x).filter fun r => Nat.log 2 r = k
def span (x : ℝ) := range (Nat.log 2 ⌊x⌋₊ + 1)
def exponent (x : ℝ) (k : ℕ) := wuMarkExponent x (2^k)
def level (x : ℝ) (i k : ℕ) := wuTailBoxExponent x (2^i) + exponent x k
def moduli (Q R : Finset ℕ) := (Q ×ˢ R).image (fun p => p.1*p.2)
def lifted (Q R : Finset ℕ) (f : ArithmeticFunction ℝ) (d : ℕ) :=
  ∑ p ∈ (Q ×ˢ R).filter (fun p => p.1*p.2 = d), f p.2
variable {A : Band} {x : ℝ} {i k q r : ℕ}
theorem mark_scale (hx : 1 < x) (hq : q ∈ marks A x i) :
    let t := wuTailBoxExponent x (2^i)
    q.Prime ∧ q.Coprime 2 ∧ x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ A.b := by
  obtain ⟨ht,hI,hD,_,hb⟩ := mark_data hq
  obtain ⟨hp,h₃,h₅⟩ := (mem_filter.mp ht).2
  obtain ⟨hlo,hhi⟩ := wuTailMark_scale_of_band hx h₃.le h₅
  have he := wuTailBoxExponent_mark hx (mem_Ioc.mp hD).1 (mem_Ioc.mp hD).2 hlo hhi
  refine ⟨hp,(Nat.coprime_primes hp Nat.prime_two).mpr ?_,he.1,he.2.1,he.2.2.1.trans hb⟩
  intro h
  subst q
  have hpp := hI.1
  have hcube := hI.2
  norm_num at hpp hcube
  nlinarith
theorem small_cofactor (hx : 1 < x) (hr : r ∈ residual A x) :
    0 < r ∧ r.Coprime 2 ∧ (r : ℝ) ≤ x^(Uniform.level A.a) ∧ (r : ℝ) < x^(1/3 : ℝ) := by
  obtain ⟨h,ho⟩ := mem_filter.mp hr
  have h₀ := (Nat.le_floor_iff (rpow_nonneg (zero_lt_one.trans hx).le _)).mp (mem_Icc.mp h).2
  exact ⟨(mem_Icc.mp h).1,ho,h₀,h₀.trans_lt (rpow_lt_rpow_of_exponent_lt hx
    (by unfold Uniform.level; linarith only [A.lo]))⟩
theorem part_scale (hx : 1 < x) (hr : r ∈ part A x k) :
    0 ≤ exponent x k ∧ exponent x k ≤ Uniform.level A.a ∧
      x^(exponent x k) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 2*x^(exponent x k) := by
  obtain ⟨hr,hk⟩ := mem_filter.mp hr
  obtain ⟨hr₀,_,hr',_⟩ := small_cofactor hx hr
  have hL : 2^k ≤ r := hk ▸ Nat.pow_log_le_self 2 hr₀.ne'
  have hU : r ≤ 2*2^k := by
    simpa only [hk,pow_succ,Nat.mul_comm] using
      (Nat.lt_pow_succ_log_self (x := r) (b := 2) (by decide)).le
  have hp : 0 < ((2^k : ℕ) : ℝ) := by positivity
  have he : x^(exponent x k) = ((2^k : ℕ) : ℝ) := by
    unfold exponent wuMarkExponent
    rw [rpow_def_of_pos (zero_lt_one.trans hx),
      show log x * (log ((2^k : ℕ) : ℝ) / log x) = log ((2^k : ℕ) : ℝ) by
        field_simp [(log_pos hx).ne'],exp_log hp]
  have hl : x^(exponent x k) ≤ (r : ℝ) := he.le.trans (Nat.cast_le.mpr hL)
  refine ⟨(rpow_le_rpow_left_iff hx).mp ?_,(rpow_le_rpow_left_iff hx).mp (hl.trans hr'),hl,?_⟩
  · rw [he,rpow_zero]
    exact_mod_cast Nat.one_le_pow k 2 (by decide)
  rw [he]
  exact_mod_cast hU
theorem parts (hx : 1 < x) (A : Band) (Q T U : Finset ℕ) (α β : ℕ → ℝ)
    (f : ArithmeticFunction ℝ) :
    matrix Q (residual A x) T U α β f = ∑ k ∈ span x, matrix Q (part A x k) T U α β f := by
  have hm (n : ℕ) (hn : n ∈ residual A x) : Nat.log 2 n ∈ span x := by
    have h := (small_cofactor hx hn).2.2.2
    have hle : (n : ℝ) ≤ x := h.le.trans (by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1 : ℝ)/3 ≤ 1))
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor hle)))
  simp only [matrix]
  rw [sum_comm (s := span x)]
  exact sum_congr rfl fun q _ => (sum_fiberwise_of_maps_to hm _).symm
theorem level_bound (hx : 1 < x) (hq : q ∈ marks A x i) (hr : r ∈ part A x k) :
    let t := wuTailBoxExponent x (2^i)
    0 ≤ level x i k ∧ level x i k ≤ (2-t)/3-κ ∧ level x i k ≤ 5/9 := by
  intro t
  have ht : 1/3 ≤ t := (wuTailBoxExponent_mem x (2^i)).1
  have htb : t ≤ A.b := (mark_scale hx hq).2.2.2.2
  obtain ⟨he,he',_⟩ := part_scale hx hr
  change 0 ≤ t+exponent x k ∧ t+exponent x k ≤ (2-t)/3-κ ∧ t+exponent x k ≤ 5/9
  unfold Uniform.level at he'
  unfold κ
  constructor
  · linarith only [ht,he]
  constructor <;> linarith only [ht,htb,A.narrow,he']
theorem product_inj (hx : 1 < x) (A : Band) (i k : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1*p.2) (↑(marks A x i ×ˢ part A x k) : Set (ℕ × ℕ)) := by
  rintro ⟨p,u⟩ hp ⟨q,v⟩ hq h
  obtain ⟨hp,hu⟩ := mem_product.mp hp
  obtain ⟨hq,hv⟩ := mem_product.mp hq
  obtain ⟨hp',_,hpL,_⟩ := mark_scale hx hp
  change p*u = q*v at h
  have hd : p ∣ q*v := h ▸ dvd_mul_right p u
  have he : p = q := by
    rcases hp'.dvd_mul.mp hd with hq' | hv'
    · exact ((Nat.dvd_prime (mark_scale hx hq).1).mp hq').resolve_left hp'.ne_one
    obtain ⟨hv₀,_,_,hvU⟩ := small_cofactor hx (mem_filter.mp hv).1
    have hle := rpow_le_rpow_of_exponent_le hx.le (wuTailBoxExponent_mem x (2^i)).1
    exact (hvU.not_ge ((hle.trans hpL).trans (Nat.cast_le.mpr (Nat.le_of_dvd hv₀ hv')))).elim
  subst q
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp'.pos h)
theorem lifted_mul (hx : 1 < x) (f : ArithmeticFunction ℝ)
    (hq : q ∈ marks A x i) (hr : r ∈ part A x k) :
    lifted (marks A x i) (part A x k) f (q*r) = f r := by
  have h : (q,r) ∈ marks A x i ×ˢ part A x k := mem_product.mpr ⟨hq,hr⟩
  have he : (marks A x i ×ˢ part A x k).filter (fun p => p.1*p.2 = q*r) = {(q,r)} := by
    ext p
    rw [mem_filter,mem_singleton]
    exact ⟨fun hp => product_inj hx A i k hp.1 h hp.2,fun he => he.symm ▸ ⟨h,rfl⟩⟩
  rw [lifted,he,sum_singleton]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuMerged -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
theorem moduli_data {x : ℝ} (hx : 1 < x) (A : Band) (i k : ℕ) {f : ArithmeticFunction ℝ}
    (hf : BoundedOne f) :
    let Q := marks A x i
    let R := part A x k
    ∀ d ∈ moduli Q R, x^(level x i k) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 4*x^(level x i k) ∧
      d.Coprime 2 ∧ |lifted Q R f d| ≤ 1 := by
  intro Q R d hd
  obtain ⟨⟨q,r⟩,h,rfl⟩ := mem_image.mp hd
  obtain ⟨hq,hr⟩ := mem_product.mp h
  obtain ⟨_,hoq,hqL,hqU,_⟩ := mark_scale hx hq
  obtain ⟨_,_,hrL,hrU⟩ := part_scale hx hr
  have hor := (small_cofactor hx (mem_filter.mp hr).1).2.1
  dsimp only [Q,R]
  rw [lifted_mul hx f hq hr,level,rpow_add (zero_lt_one.trans hx),Nat.cast_mul]
  refine ⟨mul_le_mul hqL hrL (by positivity) (by positivity),?_,hoq.mul_left hor,hf _⟩
  exact (mul_le_mul hqU hrU (by positivity) (by positivity)).trans_eq (by ring)
theorem matrix_eq_signed {x : ℝ} (hx : 1 < x) (A : Band) (i k : ℕ)
    (T U : Finset ℕ) (α β : ℕ → ℝ) {f : ArithmeticFunction ℝ} (hf : BoundedOne f) :
    let Q := marks A x i
    let R := part A x k
    matrix Q R T U α β f = signedError T U (moduli Q R) α β (lifted Q R f) (-2) := by
  intro Q R
  have hred : reducedModuli (moduli Q R) (-2) = moduli Q R :=
    filter_eq_self.mpr fun d hd => (moduli_data hx A i k hf d hd).2.2.1.symm.gcd_eq_one
  rw [signedError,hred,moduli,sum_image (product_inj hx A i k),sum_product,matrix]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  dsimp only [Q,R]
  rw [lifted_mul hx f hq hr]
theorem card_span {x : ℝ} (hx : 1 ≤ x) (hl : 1 ≤ log x) :
    ((span x).card : ℝ) ≤ (3+1/log 2)*log x := by
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hardHBWuFirstDyadicRange_card_le hx hl)
  apply range_mono
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  have h : ⌊x⌋₊+1 ≤ ⌊2*x+2⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ x)])
  omega
end H1Tail.Flow.PrimeBox
end
end

noncomputable section
open Filter Finset Real H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1Tail.TypeIII
open H1ShellCounts H1Transfer TwinH2 H1AWu
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators

namespace TailLambdaReturn

open H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace TypeIIIAssembly

private theorem box_data (x a b : ℝ) :
    Uniform.box x a b =
    (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b) := by
  ext q
  simp only [Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,chenAngle,
    one_mul,Finset.mem_filter,and_assoc]

private theorem rough_product_eq (z : ℝ) :
    roughSiftingPrimeProduct z =
      ((range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  apply Finset.prod_congr
  · ext p
    simp only [mem_filter]
    tauto
  · intro p _
    rfl



def PrintedSquarefree : Prop :=
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let D:=(Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2);
  let V(f:ArithmeticFunction ℝ)(R:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤R;
  ∀ w:ArithmeticFunction ℝ,V w (x^d)→(∃ E:Finset ℕ,2∉E∧∀ n,w n≠0→n.primeFactors⊆E)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)→
  ∀ o:Fin 6,∀ B:List (Finset ℕ),∀ L:List Bool,L.length=2*(o.val+1)→
  (∀ J∈B,∃ u v:ℕ,J=Ioc u v)→∀ T:Finset ℕ,
  (∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν)∧m.Coprime P)→
  let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)).filter (fun n=>Squarefree n);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
  let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
  |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
  (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N

def PrintedSquarefull : Prop :=
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let D:=(Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2);
  let V(f:ArithmeticFunction ℝ)(R:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤R;
  ∀ w:ArithmeticFunction ℝ,V w (x^d)→(∃ E:Finset ℕ,2∉E∧∀ n,w n≠0→n.primeFactors⊆E)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)→
  ∀ o:Fin 6,∀ B:List (Finset ℕ),∀ L:List Bool,L.length=2*(o.val+1)→
  (∀ J∈B,∃ u v:ℕ,J=Ioc u v)→∀ T:Finset ℕ,
  (∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν)∧m.Coprime P)→
  let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)).filter (fun n=>¬Squarefree n);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
  let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
  |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
  (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N

private theorem rectangle_partition (Q R T U : Finset ℕ) (α β : ℕ → ℝ)
    (f : ArithmeticFunction ℝ) (p : ℕ → Prop) [DecidablePred p] :
    matrix Q R T U α β f =
      matrix Q R T (U.filter p) α β f + matrix Q R T (U.filter fun n => ¬p n) α β f := by
  unfold matrix
  rw [←Finset.sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [←Finset.sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [←mul_add]
  apply congrArg (fun z : ℝ => f r*z)
  unfold bilinearDiscrepancy
  have hSum (g : ℕ → ℕ → ℝ) : (∑ m ∈ T,∑ n ∈ U,g m n) =
      (∑ m ∈ T,∑ n ∈ U.filter p,g m n) + (∑ m ∈ T,∑ n ∈ U.filter (fun n => ¬p n),g m n) := by
    rw [←Finset.sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    exact sum_congr rfl fun n _ => by by_cases h : p n <;> simp [h]
  rw [hSum (fun m n => if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then α m*β n else 0),
    hSum (fun m n => if (m*n).Coprime (q*r) then α m*β n else 0)]
  ring

open H1LowTail

set_option maxHeartbeats 2500000 in
theorem printed_squarefull : PrintedSquarefull := by
  intro N a b ha hab hb hn
  let A : Band := ⟨a,b,ha,hab,hb,hn⟩
  let η : ℝ := 19*κ/20
  have hη : 0 < η := by have := κ_pos; positivity
  let C : ℝ := 972*(3:ℝ)^24
  have hlog₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
  refine ⟨(3+1/log 2)*C,by positivity,?_⟩
  filter_upwards [eventually_fullLevelBox_squarefree_error_le_of_short_lower (N+73) hη,
    eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_rpow_atTop (div_pos κ_pos (by norm_num : (0:ℝ)<4))).eventually_ge_atTop (4:ℝ)]
    with x hPrice hx hl hWide
  dsimp only
  intro i ν hνl hνu w hw _ _ o B L _ hB T hT
  have hx₁ : 1 < x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans hx₁
  have hlog := log_pos hx₁
  let P := fullLevelShortSupport x ν
  let U := P.filter (fun n => ¬Squarefree n)
  let α := hardHBBoxAxis (array x o B) L true
  let β := hardHBBoxAxis (array x o B) L false
  let W := fullLevelHBWeight x
  have hν₀ : η ≤ ν := hνl
  have hu := (wuTailBoxExponent_mem x (2^i)).2
  have hν' : ν ≤ 1/8 := by
    change ν ≤ (3*wuTailBoxExponent x (2^i)-1)/2+1/20000000 at hνu
    linarith only [hνu,hu]
  have hW : 0 ≤ W := by unfold W fullLevelHBWeight; positivity
  have hX (v : ℝ) (hv : v ≤ 1) : x^v ≤ x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁.le hv
  have hLong (m : ℕ) (hm : m ∈ T) : 0 < m ∧ (m:ℝ) ≤ 2*x^(1-ν) ∧ |α m| ≤ W := by
    obtain ⟨hm₁,hm₂,hmP⟩ := hT m hm
    have hm₀ := Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le hm₁)
    refine ⟨hm₀,hm₂,?_⟩
    have hmP' : m.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)) := by
      simpa only [rough_product_eq,roughSiftingThreshold] using hmP
    simpa only [α,array,W,fullLevelHBWeight,Real.norm_eq_abs] using
      hardHBBoxAxis_norm_le hx hl ⌊(2*x)^(1/6:ℝ)⌋₊ o B L true hm₀
        (hm₂.trans (mul_le_mul_of_nonneg_left (hX _ (by linarith only [hη,hν₀])) (by norm_num))) hmP'
  have hShort (n : ℕ) (hn : n ∈ P) : |β n| ≤ W := by
    obtain ⟨hnI,_,hn₂,hnP⟩ := mem_filter.mp hn
    simpa only [β,array,W,fullLevelHBWeight,Real.norm_eq_abs] using
      hardHBBoxAxis_norm_le hx hl ⌊(2*x)^(1/6:ℝ)⌋₊ o B L false (mem_Icc.mp hnI).1
        (hn₂.trans (mul_le_mul_of_nonneg_left (hX _ (by linarith only [hν'])) (by norm_num))) hnP
  have hPiece (k : ℕ) (_ : k ∈ span x) :
      |matrix (marks A x i) (part A x k) T U α β w| ≤ C*x/(log x)^(N+1) := by
    rcases (marks A x i).eq_empty_or_nonempty with hQ | ⟨q,hq⟩
    · simp only [matrix,hQ,sum_empty,abs_zero]; positivity
    rcases (part A x k).eq_empty_or_nonempty with hR | ⟨r,hr⟩
    · simp only [matrix,hR,sum_empty,mul_zero,sum_const_zero,abs_zero]; positivity
    let v := level x i k
    let Q := marks A x i
    let R := part A x k
    let D := moduli Q R
    let c := lifted Q R w
    obtain ⟨hv,_,hv'⟩ := level_bound hx₁ hq hr
    have hD (d : ℕ) (hd : d ∈ D) : 0 < d ∧ (d:ℝ) ≤ x^(v+κ/4) ∧ |c d| ≤ 1 := by
      obtain ⟨hlo,hhi,_,hc⟩ := moduli_data hx₁ A i k hw.1 d hd
      refine ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le hlo),hhi.trans ?_,hc⟩
      rw [rpow_add hx₀]
      simpa only [v,mul_comm (4:ℝ)] using
        mul_le_mul_of_nonneg_left hWide (show 0 ≤ x^v by positivity)
    have hPrice' := hPrice ν (v+κ/4) 0 T D {1} α β (fun _=>1) c W 1 W hν₀
      (by linarith only [hv,κ_pos]) (by norm_num) (by linarith only [hv',hν',κ_max])
      hLong hD (by simp) hW (by norm_num) hW hShort
    have hprice : |signedError T P D α β c (-2)-signedError T (P.filter Squarefree) D α β c (-2)| ≤
        972*W*1*W*x/(log x)^(N+73) := by
      have imageD : D.image (fun d:ℕ=>d) = D := Finset.image_id
      simpa only [sum_singleton,one_mul,Nat.div_one,imageD,P] using hPrice'
    rw [←matrix_eq_signed hx₁ A i k _ _ _ _ hw.1, ←matrix_eq_signed hx₁ A i k _ _ _ _ hw.1,
      rectangle_partition Q R T P α β w Squarefree,add_sub_cancel_left] at hprice
    refine hprice.trans ?_
    have hW' := fullLevelHBWeight_le_logPower hx₁ hl.le
    calc
      _ ≤ 972*((3:ℝ)^12*(log x)^36)*1*((3:ℝ)^12*(log x)^36)*x/(log x)^(N+73) := by
        dsimp only [W]; gcongr
      _ = C*x/(log x)^(N+1) := by
        unfold C
        rw [show N+73 = (N+1)+72 by omega,pow_add]
        field_simp <;> ring
  have h := calc
      |matrix (marks A x i) (H1Tail.Flow.PrimeBox.residual A x) T U α β w| = _ := by rw [parts hx₁]
      _ ≤ ∑ k ∈ span x, |matrix (marks A x i) (part A x k) T U α β w| := abs_sum_le_sum_abs ..
      _ ≤ ((span x).card:ℝ)*(C*x/(log x)^(N+1)) := by
          simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hPiece
      _ ≤ (3+1/log 2)*C*x/(log x)^N := by
          refine (mul_le_mul_of_nonneg_right (card_span hx₁.le hl.le) (by positivity)).trans_eq ?_
          rw [pow_succ]; field_simp
  let p := ((range (⌊x^(1/log (log x))⌋₊+1)).filter
      (fun p : ℕ => p.Prime ∧ (p:ℝ) < x^(1/log (log x)))).prod id
  let G : ArithmeticFunction ℝ :=
    ⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0, by simp⟩
  let F := List.replicate (o.val+1) G ++ List.replicate o.val (ζ:ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
  let Z : List (ArithmeticFunction ℝ) := F.zipWith (fun f J =>
    ⟨fun n=>if n∈J∧n.Coprime p then f n else 0, by split_ifs <;> simp⟩) B
  have hArray : array x o B = Z := by
    unfold array
    rw [rough_product_eq] <;> rfl
  simpa only [matrix,bilinearDiscrepancy,marks,box_data,hardHBWuFirstDyadicIndex,
    H1Tail.Flow.PrimeBox.residual,Uniform.level,fullLevelShortSupport,rough_product_eq,
    roughSiftingThreshold,α,β,hArray,hardHBBoxAxis,Z,F,G,p,P,U,A] using h

end TypeIIIAssembly
end TailLambdaReturn
end
end TypeIIISquarefull

open Filter Finset Real
open scoped BigOperators Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem nonsquarefree_exact_rectangle :
∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∃ C>0,∀ᶠ x:ℝ in atTop,∀ i:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let D:=(Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2);
  let V(f:ArithmeticFunction ℝ)(R:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤R;
  ∀ w:ArithmeticFunction ℝ,V w (x^d)→(∃ E:Finset ℕ,2∉E∧∀ n,w n≠0→n.primeFactors⊆E)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)→
  ∀ o:Fin 6,∀ B:List (Finset ℕ),∀ L:List Bool,L.length=2*(o.val+1)→
  (∀ J∈B,∃ u v:ℕ,J=Ioc u v)→∀ T:Finset ℕ,
  (∀ m∈T,x^(1-ν)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-ν)∧m.Coprime P)→
  let U:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime P)).filter (fun n=>¬Squarefree n);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let F:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let Z:List (ArithmeticFunction ℝ):=F.zipWith (fun f J=>⟨fun n=>if n∈J∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B;
  let A(c:Bool):ArithmeticFunction ℝ:=List.prod (α:=ArithmeticFunction ℝ) (((Z.zip L).filter (fun p=>p.2==c)).map Prod.fst);
  |∑ q∈S,∑ r∈D,w r*((∑ m∈T,∑ n∈U,if Int.ModEq (↑(q*r):ℤ) ((m:ℤ)*n) (-2) then A true m*A false n else 0)-
  (∑ m∈T,∑ n∈U,if (m*n).Coprime (q*r) then A true m*A false n else 0)/((q*r).totient:ℝ))|≤C*x/(log x)^N :=
  TypeIIISquarefull.TailLambdaReturn.TypeIIIAssembly.printed_squarefull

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

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  nonsquarefree_exact_rectangle
