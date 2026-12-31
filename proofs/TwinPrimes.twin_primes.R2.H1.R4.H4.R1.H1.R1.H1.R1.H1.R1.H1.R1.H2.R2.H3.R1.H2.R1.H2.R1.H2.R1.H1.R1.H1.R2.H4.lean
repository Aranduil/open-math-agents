import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

namespace H4TypeIII.StrictSquarefreeMode
namespace TypeIIILongPeriod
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
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
private def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
@[simp]
theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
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
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
private def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
private def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
@[simp]
theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
private def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))

theorem scaledDyadicCutoffSchwartz_apply (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl

theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring
theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
private def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
private def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one,
    add_sub_cancel_left, dyadicCutoffPoissonRemainder]
theorem scaledDyadicCutoff_poisson_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M D : ℝ, 0 < M → 0 < D → ∀ b : ℝ,
      ‖(∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
          (M / D) • (𝓕 dyadicCutoffSchwartz) 0‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  refine ⟨C, hC, fun M D hM hD b ↦ ?_⟩
  rw [scaledDyadicCutoff_poisson_mainTerm hM hD]
  exact (hbound (M / D) (div_pos hM hD) (b / D)).2
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private def progressionMass (N : Finset ℕ) (β : ℕ → ℝ) (a : ℤ) (q m : ℕ) : ℝ :=
  ∑ n ∈ N, if Int.ModEq q ((m : ℤ) * n) a then β n else 0
private def coprimeMass (N : Finset ℕ) (β : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ N, if n.Coprime q then β n else 0
private def bilinearDiscrepancy (M N : Finset ℕ) (α β : ℕ → ℝ) (a : ℤ) (q : ℕ) : ℝ :=
  (∑ m ∈ M, ∑ n ∈ N,
      if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) -
    (∑ m ∈ M, ∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℝ)
private def reducedModuli (Q : Finset ℕ) (a : ℤ) : Finset ℕ :=
  Q.filter (fun q => Int.gcd a q = 1)
private def signedError (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, c q * bilinearDiscrepancy M N α β a q
private def progressionRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * progressionMass N β a q m else 0
private def principalRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * coprimeMass N β q / (q.totient : ℝ) else 0
theorem coprime_of_product_congruent {a : ℤ} {q m n : ℕ}
    (ha : Int.gcd a q = 1) (h : Int.ModEq q ((m : ℤ) * n) a) :
    m.Coprime q ∧ n.Coprime q := by
  have hg : Int.gcd ((m : ℤ) * n) q = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n) q, h.eq, Int.gcd_emod, ha]
  have hmn : (m * n).Coprime q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn
theorem progressionMass_eq_zero_of_not_coprime
    (N : Finset ℕ) (β : ℕ → ℝ) {a : ℤ} {q m : ℕ}
    (ha : Int.gcd a q = 1) (hm : ¬m.Coprime q) :
    progressionMass N β a q m = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  exact if_neg (fun h => hm (coprime_of_product_congruent ha h).1)
theorem sum_coprime_product_factor (N : Finset ℕ) (α β : ℕ → ℝ) (m q : ℕ) :
    (∑ n ∈ N, if (m * n).Coprime q then α m * β n else 0) =
      if m.Coprime q then α m * coprimeMass N β q else 0 := by
  by_cases hm : m.Coprime q
  · simp only [Nat.coprime_mul_iff_left, Nat.Coprime, hm, true_and, ite_true,
      coprimeMass, Finset.mul_sum, mul_ite, mul_zero]
  · simp [Nat.coprime_mul_iff_left, hm]
theorem bilinearDiscrepancy_eq_rows
    (M N : Finset ℕ) (α β : ℕ → ℝ) {a : ℤ} {q : ℕ}
    (ha : Int.gcd a q = 1) :
    bilinearDiscrepancy M N α β a q =
      ∑ m ∈ M, α m * (if m.Coprime q then
        progressionMass N β a q m - coprimeMass N β q / (q.totient : ℝ)
        else 0) := by
  have hp (m : ℕ) :
      (∑ n ∈ N, if Int.ModEq q ((m : ℤ) * n) a then α m * β n else 0) =
        α m * progressionMass N β a q m := by
    simp [progressionMass, Finset.mul_sum, mul_ite]
  simp_rw [bilinearDiscrepancy, hp, sum_coprime_product_factor]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m.Coprime q
  · simp only [if_pos hm]
    ring
  · simp [hm, progressionMass_eq_zero_of_not_coprime N β ha hm]
theorem signedError_eq_rows
    (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError M N Q α β c a =
      ∑ m ∈ M, α m * (progressionRow N Q β c a m - principalRow N Q β c a m) := by
  calc
    _ = ∑ q ∈ reducedModuli Q a, ∑ m ∈ M, α m *
        (if m.Coprime q then c q *
          (progressionMass N β a q m - coprimeMass N β q / (q.totient : ℝ))
          else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [bilinearDiscrepancy_eq_rows M N α β (Finset.mem_filter.mp hq).2,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.Coprime q
      · simp only [if_pos hm]
        ring
      · simp only [if_neg hm, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      unfold progressionRow principalRow
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hm : m.Coprime q
      · simp only [if_pos hm]
        ring
      · simp only [if_neg hm, sub_self]
private def dispersionW (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m ^ 2
private def dispersionV (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m * principalRow N Q β c a m
private def dispersionU (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * principalRow N Q β c a m ^ 2
theorem dispersion_identity
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    (∑ m ∈ S, w m * (progressionRow N Q β c a m - principalRow N Q β c a m) ^ 2) =
      dispersionW S N Q w β c a - 2 * dispersionV S N Q w β c a +
        dispersionU S N Q w β c a := by
  unfold dispersionW dispersionV dispersionU
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  ring
theorem signedError_sq_le_dispersion
    (M N Q : Finset ℕ) (α β c : ℕ → ℝ) (a : ℤ) :
    signedError M N Q α β c a ^ 2 ≤
      (∑ m ∈ M, α m ^ 2) *
        (dispersionW M N Q (fun _ => 1) β c a -
          2 * dispersionV M N Q (fun _ => 1) β c a +
          dispersionU M N Q (fun _ => 1) β c a) := by
  rw [signedError_eq_rows, ← dispersion_identity]
  simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq M α
    (fun m => progressionRow N Q β c a m - principalRow N Q β c a m)
theorem signedError_sq_le_smoothed_dispersion
    (M S N Q : Finset ℕ) (α β c w : ℕ → ℝ) (a : ℤ)
    (hMS : M ⊆ S) (hw : ∀ m ∈ S, 0 ≤ w m) (hmajor : ∀ m ∈ M, 1 ≤ w m) :
    signedError M N Q α β c a ^ 2 ≤
      (∑ m ∈ M, α m ^ 2) *
        (dispersionW S N Q w β c a - 2 * dispersionV S N Q w β c a +
          dispersionU S N Q w β c a) := by
  apply (signedError_sq_le_dispersion M N Q α β c a).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← dispersion_identity, ← dispersion_identity]
  apply (Finset.sum_le_sum (s := M) (fun m hm =>
    mul_le_mul_of_nonneg_right (hmajor m hm) (sq_nonneg _))).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg hMS
    (fun m hm _ => mul_nonneg (hw m hm) (sq_nonneg _))
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainTerm -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h
theorem coprime_indicator_eq_moebius {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (if m.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg : m.gcd q ≠ 0 :=
    (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hq)).ne'
  have hd : q.divisors.filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hd, sum_moebius_divisors]
theorem coprime_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q : ℕ} (hq : q ≠ 0) :
    (∑ m ∈ S, if m.Coprime q then w m else 0) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m then w m else 0 := by
  calc
    _ = ∑ m ∈ S,
        (∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0) *
          w m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← coprime_indicator_eq_moebius hq]
      split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> simp
private theorem weighted_row_product
    (S Q : Finset ℕ) (w : ℕ → ℝ) (F G : ℕ → ℕ → ℝ) :
    (∑ m ∈ S, w m * (∑ q ∈ Q, F q m) * (∑ r ∈ Q, G r m)) =
      ∑ q ∈ Q, ∑ r ∈ Q, ∑ m ∈ S, w m * F q m * G r m := by
  simp_rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]
theorem dispersionU_eq_double_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionU S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        (c q * c r / ((q.totient : ℝ) * (r.totient : ℝ))) *
          coprimeMass N β q * coprimeMass N β r *
            ∑ m ∈ S, if m.Coprime (q * r) then w m else 0 := by
  unfold dispersionU principalRow
  simp_rw [pow_two, ← mul_assoc]
  rw [weighted_row_product]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Nat.coprime_mul_iff_right]
  by_cases hq : m.Coprime q <;> by_cases hr : m.Coprime r
  all_goals
    simp only [Nat.Coprime] at hq hr ⊢
    simp [hq, hr, div_eq_mul_inv, mul_inv_rev]
    <;> ring
theorem dispersionV_eq_progression_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionV S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        (c q * c r / (r.totient : ℝ)) * coprimeMass N β r *
          ∑ n ∈ N, β n * ∑ m ∈ S,
            if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
              then w m else 0 := by
  unfold dispersionV progressionRow principalRow
  rw [weighted_row_product]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  have ha : Int.gcd a q = 1 := (Finset.mem_filter.mp hq).2
  calc
    _ = ∑ m ∈ S, ∑ n ∈ N,
        (c q * c r / (r.totient : ℝ)) * coprimeMass N β r *
          (β n * (if n.Coprime q ∧ m.Coprime r ∧
              Int.ModEq q ((m : ℤ) * n) a then w m else 0)) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.Coprime q
      · rw [if_pos hm]
        unfold progressionMass
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hmn : Int.ModEq q ((m : ℤ) * n) a
        · have hn : n.Coprime q := (coprime_of_product_congruent ha hmn).2
          by_cases hr : m.Coprime r
          · have hc : n.Coprime q ∧ m.Coprime r ∧
                Int.ModEq q ((m : ℤ) * n) a := ⟨hn, hr, hmn⟩
            simp only [if_pos hmn, if_pos hr, if_pos hc]
            ring
          · have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
                Int.ModEq q ((m : ℤ) * n) a) := fun h => hr h.2.1
            simp only [if_pos hmn, if_neg hr, if_neg hc, mul_zero]
        · have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
              Int.ModEq q ((m : ℤ) * n) a) := fun h => hmn h.2.2
          simp only [if_neg hmn, if_neg hc, mul_zero, zero_mul]
      · rw [if_neg hm, mul_zero, zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro n _
        have hc : ¬(n.Coprime q ∧ m.Coprime r ∧
            Int.ModEq q ((m : ℤ) * n) a) :=
          fun h => hm (coprime_of_product_congruent ha h.2.2).1
        simp only [if_neg hc, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum, Finset.mul_sum]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimeCount -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private def coprimePrefix (H q : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 H, if m.Coprime q then 1 else 0
theorem coprimePrefix_eq_divisor_sum (H : ℕ) {q : ℕ} (hq : q ≠ 0) :
    coprimePrefix H q =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (H / d : ℕ) := by
  rw [coprimePrefix, coprime_weight_eq_moebius (Ioc 0 H) (fun _ => 1) hq]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div]
theorem coprimePrefix_period (q : ℕ) :
    coprimePrefix q q = (q.totient : ℝ) := by
  have hI : Ioc 0 q = Ico 1 (1 + q) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  unfold coprimePrefix
  simp_rw [Nat.coprime_comm]
  rw [← Finset.sum_filter, hI]
  simp [Nat.filter_coprime_Ico_eq_totient]
theorem moebius_density {q : ℕ} (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      (q.totient : ℝ) / (q : ℝ) := by
  rw [← coprimePrefix_period, coprimePrefix_eq_divisor_sum q hq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  field_simp
private def uModulusCoefficient (N : Finset ℕ) (β c : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (c q * c r / ((q.totient : ℝ) * (r.totient : ℝ))) *
    coprimeMass N β q * coprimeMass N β r
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
private def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re
theorem scaledDyadicCutoff_finset_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, 0 < q → ∀ a : ℤ,
      |(∑ m ∈ S, if Int.ModEq q (m : ℤ) a then scaledDyadicCutoff M m else 0) -
          (M / q) * dyadicCutoffMass| ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_poisson_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq a ↦ ?_⟩
  have h := hbound M q hM (by exact_mod_cast hq) a
  rw [← scaledDyadicCutoff_finset_progression_eq_tsum hM S hS hq a] at h
  apply (Complex.abs_re_le_norm _).trans h |>.trans_eq'
  congr 1
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, dyadicCutoffMass]
theorem scaledDyadicCutoff_finset_multiples_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ d : ℕ, 0 < d →
      |(∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS d hd ↦ ?_⟩
  simpa only [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
    using hbound M hM S hS d hd 0
theorem scaledDyadicCutoff_finset_coprime_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q : ℕ, q ≠ 0 →
      |(∑ m ∈ S, if m.Coprime q then scaledDyadicCutoff M m else 0) -
          (M * dyadicCutoffMass) * (q.totient : ℝ) / q| ≤ C * q.divisors.card := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_multiples_uniform_error
  refine ⟨C, hC, fun M hM S hS q hq ↦ ?_⟩
  calc
    _ = |∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := by
      rw [coprime_weight_eq_moebius S _ hq, mul_div_assoc, ← moebius_density hq,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ S, if d ∣ m then scaledDyadicCutoff M m else 0) -
          (M / d) * dyadicCutoffMass)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, C := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu (hbound M hM S hS d (Nat.pos_of_mem_divisors hd))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [mul_comm]
theorem exists_progression_for_divisor_congruence {q d n : ℕ}
    (hd : d.Coprime q) (hn : n.Coprime q) (a : ℤ) :
    ∃ b : ℤ, ∀ m : ℕ,
      (d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a) ↔ Int.ModEq (q * d : ℕ) (m : ℤ) b := by
  obtain ⟨y, hy⟩ := Int.mod_coprime (Nat.coprime_mul_iff_left.mpr ⟨hd, hn⟩)
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  let b : ℤ := d * y * a
  have hb : Int.ModEq q (b * n) a := by
    simpa only [b, Nat.cast_mul, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm]
      using hy.mul_right a
  have hb0 : Int.ModEq d b 0 := Int.modEq_zero_iff_dvd.mpr ⟨y * a, by dsimp [b]; ring⟩
  refine ⟨b, fun m ↦ ?_⟩
  have hc : Int.ModEq q ((m : ℤ) * n) a ↔ Int.ModEq q (m : ℤ) b := by
    constructor
    · intro h
      have h' := (h.trans hb.symm).mul_right v
      have hm' : Int.ModEq q ((m : ℤ) * n * v) m := by
        simpa only [mul_assoc, mul_one] using hv.mul_left (m : ℤ)
      have hb' : Int.ModEq q (b * n * v) b := by
        simpa only [mul_assoc, mul_one] using hv.mul_left b
      exact hm'.symm.trans (h'.trans hb')
    · intro h
      exact (h.mul_right n).trans hb
  have hd' : d ∣ m ↔ Int.ModEq d (m : ℤ) b := by
    rw [← Int.natCast_dvd_natCast, ← Int.modEq_zero_iff_dvd]
    exact ⟨fun h ↦ h.trans hb0.symm, fun h ↦ h.trans hb0⟩
  rw [hc, hd', and_comm]
  exact Int.modEq_and_modEq_iff_modEq_mul (by simpa using hd.symm)
theorem scaledDyadicCutoff_finset_divisor_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q d n : ℕ, 0 < q → 0 < d → d.Coprime q → n.Coprime q → ∀ a : ℤ,
      |(∑ m ∈ S,
          if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) / d| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q d n hq hd hdq hn a ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_progression_for_divisor_congruence hdq hn a
  have h := hbound M hM S hS (q * d) (Nat.mul_pos hq hd) b
  simp_rw [← hb] at h
  have he : (M * dyadicCutoffMass / q) / d = M / (q * d : ℕ) * dyadicCutoffMass := by
    push_cast
    ring
  rw [he]
  exact h
theorem coprime_product_progression_weight_eq_moebius
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n : ℕ} (hr : r ≠ 0)
    {a : ℤ} (ha : Int.gcd a q = 1) :
    (∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) =
      ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
  classical
  calc
    _ = ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0 := by
      simp only [ite_and]
      exact coprime_weight_eq_moebius S
        (fun m ↦ if Int.ModEq q ((m : ℤ) * n) a then w m else 0) hr
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hdq : d.Coprime q
      · simp only [if_pos hdq]
      · rw [if_neg hdq]
        have hz : (∑ m ∈ S,
            if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a then w m else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro m _
          apply if_neg
          intro hm
          exact hdq (Nat.Coprime.of_dvd_left hm.1 (coprime_of_product_congruent ha hm.2).1)
        rw [hz, mul_zero]
theorem scaledDyadicCutoff_finset_coprime_progression_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ q r n : ℕ, 0 < q → r ≠ 0 → n.Coprime q → ∀ a : ℤ, Int.gcd a q = 1 →
      |(∑ m ∈ S, if m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
          then scaledDyadicCutoff M m else 0) -
        (M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d| ≤ C * r.divisors.card := by
  classical
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_divisor_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS q r n hq hr hn a ha ↦ ?_⟩
  calc
    _ = |∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| := by
      rw [coprime_product_progression_weight_eq_moebius S _ hr ha,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        |(ArithmeticFunction.moebius d : ℝ) *
          ((∑ m ∈ S, if d ∣ m ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (M * dyadicCutoffMass / q) / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ r.divisors.filter (fun d ↦ d.Coprime q), C := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdr, hdq⟩ := Finset.mem_filter.mp hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu
        (hbound M hM S hS q d n hq (Nat.pos_of_mem_divisors hdr) hdq hn a)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = C * (r.divisors.filter (fun d ↦ d.Coprime q)).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Finset.card_filter_le r.divisors (fun d ↦ d.Coprime q)) hC.le
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
private def SupportedAt (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ Q
private def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
private def WellFactorable (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b : ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSeparated -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
private def PrimeSupported (B : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ B
end MathlibNt.SieveTheory.LiLiuPrereqWF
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
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem product_congruences_compatible {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a m : ℤ} (ha : Int.gcd a q = 1)
    (h₁ : Int.ModEq q (m * n₁) a) (h₂ : Int.ModEq r (m * n₂) a) :
    Nat.ModEq (q.gcd r) n₁ n₂ := by
  have hdq : (q.gcd r : ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q r
  have hdr : (q.gcd r : ℤ) ∣ r := by exact_mod_cast Nat.gcd_dvd_right q r
  have hag : Int.gcd a (q.gcd r) = 1 :=
    Nat.dvd_one.mp (ha ▸ Int.gcd_dvd_gcd_of_dvd_right a hdq)
  have hcross : Int.ModEq (q.gcd r) (a * n₁) (a * n₂) := by
    have hleft := (h₂.of_dvd hdr).mul_right (n₁ : ℤ)
    have hright := (h₁.of_dvd hdq).mul_right (n₂ : ℤ)
    exact hleft.symm.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using hright)
  have hgpos : (0 : ℤ) < q.gcd r := by
    exact_mod_cast Nat.gcd_pos_of_pos_left r hq
  apply Int.natCast_modEq_iff.mp
  simpa only [Int.gcd_comm (q.gcd r : ℤ) a, hag, Nat.cast_one, Int.ediv_one]
    using hcross.cancel_left_div_gcd hgpos
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
private def productProgressionWeight (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ)
    (q r n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ S, if Int.ModEq q ((m : ℤ) * n₁) a ∧
    Int.ModEq r ((m : ℤ) * n₂) a then w m else 0
theorem productProgressionWeight_eq_zero_of_incompatible
    (S : Finset ℕ) (w : ℕ → ℝ) {q r n₁ n₂ : ℕ} (hq : 0 < q)
    {a : ℤ} (ha : Int.gcd a q = 1) (hc : ¬Nat.ModEq (q.gcd r) n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  exact if_neg fun h ↦ hc (product_congruences_compatible hq ha h.1 h.2)
private theorem progressionRow_eq_unrestricted (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) :
    progressionRow N Q β c a m =
      ∑ q ∈ reducedModuli Q a, c q * progressionMass N β a q m := by
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hm : m.Coprime q
  · simp only [if_pos hm]
  · rw [if_neg hm, progressionMass_eq_zero_of_not_coprime N β
      (Finset.mem_filter.mp hq).2 hm, mul_zero]
theorem dispersionW_eq_product_progression_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) :
    dispersionW S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if n₁.Coprime q ∧ n₂.Coprime r then
            (c q * c r * β n₁ * β n₂) * productProgressionWeight S w a q r n₁ n₂
          else 0 := by
  unfold dispersionW
  simp_rw [progressionRow_eq_unrestricted, pow_two, Finset.sum_mul_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp_rw [progressionMass, mul_assoc, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hn : n₁.Coprime q ∧ n₂.Coprime r
  · rw [if_pos hn]
    unfold productProgressionWeight
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp_all
    ring
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro m _
    have hc : ¬(Int.ModEq q ((m : ℤ) * n₁) a ∧
        Int.ModEq r ((m : ℤ) * n₂) a) := fun h ↦ hn
      ⟨(coprime_of_product_congruent (Finset.mem_filter.mp hq).2 h.1).2,
        (coprime_of_product_congruent (Finset.mem_filter.mp hr).2 h.2).2⟩
    split_ifs <;> simp_all
private def WCompatible (q r n₁ n₂ : ℕ) : Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
private instance wCompatibleDecidable (q r n₁ n₂ : ℕ) : Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
private def productCRTResidue (q r n₁ n₂ : ℕ) (a : ℤ) : ℤ :=
  if h : WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂ : ℕ} (a : ℤ)
    (hc : WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a) := by
  simpa only [productCRTResidue, dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
theorem productProgressionWeight_eq_crt_progression
    (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ =
      ∑ m ∈ S, if Int.ModEq (q.lcm r) (m : ℤ) (productCRTResidue q r n₁ n₂ a)
        then w m else 0 := by
  unfold productProgressionWeight
  simp_rw [(productCRTResidue_spec a hc).2.2]
theorem dispersionW_eq_compatible_sum
    (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    dispersionW S N Q w β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then
            (c q * c r * β n₁ * β n₂) * productProgressionWeight S w a q r n₁ n₂
          else 0 := by
  classical
  rw [dispersionW_eq_product_progression_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc : Nat.ModEq (q.gcd r) n₁ n₂
  · simp only [WCompatible, hc, and_true]
  · rw [productProgressionWeight_eq_zero_of_incompatible S w
      (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
      (Finset.mem_filter.mp hq).2 hc]
    simp [WCompatible, hc]
theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (b : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m : ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h : ℤ, dyadicCutoffPoissonRemainder (M / q) ((b : ℝ) / q) h).re := by
  have he := congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D := (q : ℝ)) hM
      (by exact_mod_cast hq) (b : ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
private def wPoissonFrequency (M : ℝ) (a : ℤ) (q r n₁ n₂ : ℕ) (h : ℤ) : ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a : ℝ) / (q.lcm r)) h
theorem productProgressionWeight_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) (a : ℤ) {q r n₁ n₂ : ℕ}
    (hq : q ≠ 0) (hr : r ≠ 0) (hc : WCompatible q r n₁ n₂) :
    productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ =
      (M / (q.lcm r)) * dyadicCutoffMass +
        (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re := by
  rw [productProgressionWeight_eq_crt_progression _ _ a hc]
  exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)) _
private def smoothWMain (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  (M * dyadicCutoffMass) *
    ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      (c q * c r / (q.lcm r : ℝ)) *
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then β n₁ * β n₂ else 0
private def smoothWNonzeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    ∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if WCompatible q r n₁ n₂ then
        (c q * c r * β n₁ * β n₂) * (∑' h : ℤ, wPoissonFrequency M a q r n₁ n₂ h).re
      else 0
theorem smoothWMain_eq_compatible_sum
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    smoothWMain M N Q β c a =
      ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          if WCompatible q r n₁ n₂ then
            (c q * c r * β n₁ * β n₂) * ((M / (q.lcm r)) * dyadicCutoffMass)
          else 0 := by
  classical
  unfold smoothWMain
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  split_ifs <;> ring
theorem dispersionW_eq_smoothWMain_add_nonzeroMode
    {M : ℝ} (hM : 0 < M) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    dispersionW (dyadicCutoffNatSupport M) N Q
        (fun m ↦ scaledDyadicCutoff M m) β c a =
      smoothWMain M N Q β c a + smoothWNonzeroMode M N Q β c a := by
  classical
  rw [dispersionW_eq_compatible_sum _ _ _ _ _ _ _ hQ,
    smoothWMain_eq_compatible_sum]
  unfold smoothWNonzeroMode
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro n₁ _
  apply Finset.sum_congr rfl
  intro n₂ _
  by_cases hc : WCompatible q r n₁ n₂
  · simp only [if_pos hc]
    rw [productProgressionWeight_eq_main_add_fourier hM a
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1) hc]
    ring
  · simp only [if_neg hc, add_zero]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothMainTerm -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
private theorem totient_real_prod (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa only [map_natCast, map_mul, map_sub, map_one, map_inv₀, map_prod] using h
theorem restricted_moebius_density_prod (q : ℕ) {r : ℕ} (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) =
        ∏ p ∈ r.primeFactors.filter (fun p ↦ p.Coprime q), (1 - (p : ℝ)⁻¹) := by
  let t := r.primeFactors.filter (fun p ↦ p.Coprime q)
  let k := ∏ p ∈ t, p
  have ht : ∀ p ∈ t, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hk : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (ht p hp).ne_zero
  have hkr : k ∣ r :=
    (Finset.prod_dvd_prod_of_subset t r.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd r)
  have hkq : k.Coprime q :=
    Nat.Coprime.prod_left fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hsub : k.divisors ⊆ r.divisors.filter (fun d ↦ d.Coprime q) := by
    intro d hd
    have hdk := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdk.trans hkr, hr⟩, hkq.of_dvd_left hdk⟩
  have hsum :
      (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
        (ArithmeticFunction.moebius d : ℝ) / d) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) / d := by
    symm
    apply Finset.sum_subset hsub
    intro d hd hdk
    have hsf : ¬Squarefree d := by
      intro hsf
      apply hdk
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hk⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            hpd.trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1), hr⟩,
          (Finset.mem_filter.mp hd).2.of_dvd_left hpd⟩
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
  rw [hsum, moebius_density hk, totient_real_prod, Nat.primeFactors_prod ht]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  exact mul_div_cancel_left₀ _ hkR
theorem restricted_moebius_density {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
      (ArithmeticFunction.moebius d : ℝ) / d) / q =
        ((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ)) := by
  have hfilter : r.primeFactors.filter (fun p ↦ p.Coprime q) =
      r.primeFactors \ q.primeFactors := by
    ext p
    by_cases hp : p ∈ r.primeFactors
    · simp only [Finset.mem_filter, Finset.mem_sdiff, hp, true_and,
        (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd,
        Nat.mem_primeFactors_of_ne_zero hq, Nat.prime_of_mem_primeFactors hp]
    · simp [hp]
  have hprod :
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) =
        ∏ p ∈ (q * r).primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [Nat.primeFactors_mul hq hr, ← Finset.prod_union
      (Finset.disjoint_left.mpr fun p hp hpd ↦ (Finset.mem_sdiff.mp hpd).2 hp),
      Finset.union_sdiff_self_eq_union]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hqrR : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hphi : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  rw [restricted_moebius_density_prod q hr, hfilter]
  apply (div_eq_div_iff hqR (mul_ne_zero hphi hqrR)).mpr
  rw [totient_real_prod q, totient_real_prod (q * r)]
  calc
    _ = ((q : ℝ) * (q * r : ℕ)) *
        ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ r.primeFactors \ q.primeFactors, (1 - (p : ℝ)⁻¹)) := by ring
    _ = _ := by rw [hprod]; ring
private def smoothUMain (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    uModulusCoefficient N β c q r *
      ((M * dyadicCutoffMass) * ((q * r).totient : ℝ) / (q * r : ℕ))
private def vModulusCoefficient (N : Finset ℕ) (β c : ℕ → ℝ) (q r : ℕ) : ℝ :=
  (c q * c r / (r.totient : ℝ)) * coprimeMass N β r
private def smoothVZeroMode (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    vModulusCoefficient N β c q r *
      (coprimeMass N β q * ((M * dyadicCutoffMass / q) *
        ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
          (ArithmeticFunction.moebius d : ℝ) / d))
theorem smoothVZeroMode_eq_smoothUMain
    (M : ℝ) (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    smoothVZeroMode M N Q β c a = smoothUMain M N Q β c a := by
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro r hr
  have hd :
      (M * dyadicCutoffMass / q) *
          (∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d) =
        (M * dyadicCutoffMass) *
          (((q * r).totient : ℝ) / ((q.totient : ℝ) * (q * r : ℕ))) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, restricted_moebius_density
      (hQ q (Finset.mem_filter.mp hq).1) (hQ r (Finset.mem_filter.mp hr).1)]
  rw [hd]
  simp only [vModulusCoefficient, uModulusCoefficient, div_eq_mul_inv, mul_inv_rev]
  ring
private def smoothUErrorEnvelope (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    |uModulusCoefficient N β c q r| * ((q * r).divisors.card : ℝ)
private def smoothVErrorEnvelope (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
    |vModulusCoefficient N β c q r| *
      coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ)
theorem smoothUErrorEnvelope_nonneg
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    0 ≤ smoothUErrorEnvelope N Q β c a := by
  exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun r _ ↦
    mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
theorem smoothVErrorEnvelope_nonneg
    (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) :
    0 ≤ smoothVErrorEnvelope N Q β c a := by
  apply Finset.sum_nonneg
  intro q _
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg (abs_nonneg _)
  exact Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
theorem dispersionU_smooth_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      (∀ q ∈ Q, q ≠ 0) →
      |dispersionU S N Q (fun m ↦ scaledDyadicCutoff M m) β c a -
          smoothUMain M N Q β c a| ≤ C * smoothUErrorEnvelope N Q β c a := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_coprime_uniform_error
  refine ⟨C, hC, fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [dispersionU_eq_double_sum]
  change |(∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      uModulusCoefficient N β c q r *
        ∑ m ∈ S, if m.Coprime (q * r) then scaledDyadicCutoff M m else 0) -
    (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      uModulusCoefficient N β c q r *
        ((M * dyadicCutoffMass) * ((q * r).totient : ℝ) / (q * r : ℕ)))| ≤ _
  conv_rhs => simp only [smoothUErrorEnvelope, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ |uModulusCoefficient N β c q r| * (C * ((q * r).divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (hbound M hM S hS (q * r)
          (mul_ne_zero (hQ q (Finset.mem_filter.mp hq).1)
            (hQ r (Finset.mem_filter.mp hr).1))) (abs_nonneg _)
    _ = _ := by ring
theorem dispersionV_smooth_uniform_error :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ S : Finset ℕ,
      (∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S) →
      ∀ N Q : Finset ℕ, ∀ β c : ℕ → ℝ, ∀ a : ℤ,
      (∀ q ∈ Q, q ≠ 0) →
      |dispersionV S N Q (fun m ↦ scaledDyadicCutoff M m) β c a -
          smoothUMain M N Q β c a| ≤ C * smoothVErrorEnvelope N Q β c a := by
  obtain ⟨C, hC, hbound⟩ := scaledDyadicCutoff_finset_coprime_progression_uniform_error
  refine ⟨C, hC, fun M hM S hS N Q β c a hQ ↦ ?_⟩
  rw [dispersionV_eq_progression_sum, ← smoothVZeroMode_eq_smoothUMain M N Q β c a hQ]
  change |(∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      vModulusCoefficient N β c q r *
        ∑ n ∈ N, β n * ∑ m ∈ S,
          if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) -
    (∑ q ∈ reducedModuli Q a, ∑ r ∈ reducedModuli Q a,
      vModulusCoefficient N β c q r *
        (coprimeMass N β q * ((M * dyadicCutoffMass / q) *
          ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q),
            (ArithmeticFunction.moebius d : ℝ) / d)))| ≤ _
  conv_rhs => simp only [smoothVErrorEnvelope, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← mul_sub, abs_mul]
  let z := (M * dyadicCutoffMass / q) *
    ∑ d ∈ r.divisors.filter (fun d ↦ d.Coprime q), (ArithmeticFunction.moebius d : ℝ) / d
  have hinner :
      |(∑ n ∈ N, β n * ∑ m ∈ S,
          if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - coprimeMass N β q * z| ≤
        C * coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ) := by
    unfold coprimeMass
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ N, |β n *
          (∑ m ∈ S, if n.Coprime q ∧ m.Coprime r ∧ Int.ModEq q ((m : ℤ) * n) a
            then scaledDyadicCutoff M m else 0) - (if n.Coprime q then β n else 0) * z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ N, C * (if n.Coprime q then |β n| else 0) * (r.divisors.card : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn : n.Coprime q
        · simp only [Nat.Coprime] at hn ⊢
          simp only [hn, true_and, if_true]
          rw [← mul_sub, abs_mul]
          calc
            _ ≤ |β n| * (C * (r.divisors.card : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (hbound M hM S hS q r n
                  (Nat.pos_of_ne_zero (hQ q (Finset.mem_filter.mp hq).1))
                  (hQ r (Finset.mem_filter.mp hr).1) hn a (Finset.mem_filter.mp hq).2)
                (abs_nonneg _)
            _ = _ := by ring
        · simp only [Nat.Coprime] at hn ⊢
          simp [hn]
      _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ |vModulusCoefficient N β c q r| *
        (C * coprimeMass N (fun n ↦ |β n|) q * (r.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _ = _ := by ring
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
private theorem sum_betaReducedResidues_indicator {δ n : ℕ}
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
private theorem beta_pair_indicator {q r n₁ n₂ : ℕ}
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
theorem totient_pair_density_eq_lcm {q r : ℕ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ((q * r).totient : ℝ) /
        ((q.totient : ℝ) * (r.totient : ℝ) * (q * r : ℕ)) =
      1 / ((q.lcm r : ℝ) * ((q.gcd r).totient : ℝ)) := by
  have hφq : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq)).ne'
  have hφr : (r.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hr)).ne'
  have hqr : ((q * r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hq hr)
  have hl : (q.lcm r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero hq hr)
  have hφδ : ((q.gcd r).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero hq))).ne'
  have ht : ((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ) =
      (q.totient : ℝ) * (r.totient : ℝ) * (q.gcd r : ℝ) := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul q r
  have hlcm : (q.gcd r : ℝ) * (q.lcm r : ℝ) = (q * r : ℕ) := by
    exact_mod_cast Nat.gcd_mul_lcm q r
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hφq hφr) hqr)
    (mul_ne_zero hl hφδ)).mpr
  calc
    _ = (((q.gcd r).totient : ℝ) * ((q * r).totient : ℝ)) * (q.lcm r : ℝ) := by ring
    _ = _ := by rw [ht, mul_assoc _ (q.gcd r : ℝ), hlcm, one_mul]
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
private def principalZeroMode (M : ℝ) (d1 d2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass)/((d1.lcm d2:ℝ)*((d1.gcd d2).totient:ℝ))
private def centeredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass/(d1.lcm d2:ℝ))*
    ((if Nat.ModEq (d1.gcd d2) n1 n2 then (1:ℝ) else 0)-1/((d1.gcd d2).totient:ℝ))
theorem coprime_zero_density {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (M : ℝ) :
    ((M*dyadicCutoffMass)*((d1*d2).totient:ℝ)/(d1*d2:ℕ))/
      ((d1.totient:ℝ)*(d2.totient:ℝ)) = principalZeroMode M d1 d2 := by
  calc
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)*(d1*d2:ℕ))) := by ring
    _ = _ := by rw [totient_pair_density_eq_lcm hd1.ne' hd2.ne']; unfold principalZeroMode; ring
private def unitCenteredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if n1.Coprime d1 ∧ n2.Coprime d2 then centeredZeroMode M d1 d2 n1 n2 else 0
end TwinH2.Linnik
end
end
/- H2SplitBFIBoxSum -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
private abbrev BoxKernel := ℕ → ℕ → ℕ → ℕ → ℕ → ℂ
private def bfiCellSum (P U V : Finset ℕ) (F : BoxKernel) : ℂ :=
  ∑ r ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ n ∈ P, F r i j p n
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
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
private def chenAngle (x u : ℝ) (p : ℕ) : ℝ := log (p : ℝ)/(u*log x)
end
end H1AWu
end
/- H1TailEndpoints -/
section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
private def tailPrimeBand (x : ℝ) : Finset ℕ :=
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
private def tailInteriorPrimeBand (x : ℝ) : Finset ℕ :=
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
private def level (t : ℝ) : ℝ := (2-4*t)/3-1/1000000
private def markTime (x : ℝ) (q : ℕ) : ℝ := chenAngle x 1 q
end H1Tail.Uniform
end
end
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
private def box (x a b : ℝ) : Finset ℕ :=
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
private structure Band where
  a : ℝ
  b : ℝ
  lo : 1/3 ≤ a
  lt : a < b
  hi : b ≤ 2/5
  narrow : b-a ≤ 1/100000000
end H1Tail.Flow
end
end
/- H1WuFoldWeights -/
section
noncomputable section
open ArithmeticFunction Finset Real H1AWu H1Transfer H1ShellCounts TwinH2
open H1Head.Pascadi MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
private def OddSupport (f : ArithmeticFunction ℝ) : Prop :=
  ∃ P : Finset ℕ, 2 ∉ P ∧ PrimeSupported P f
end H1Tail.Flow
end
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
/- H1CFourierSquare -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private def smoothShortCovariance (M : ℝ) (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ d₁ ∈ reducedModuli D a, ∑ d₂ ∈ reducedModuli D a,
    c d₁*c d₂*((M*dyadicCutoffMass/(d₁.lcm d₂ : ℝ))*betaCovariance P β d₁ d₂)
theorem smoothWMain_sub_smoothUMain_eq_covariance (M : ℝ) (P D : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (hD : ∀ d ∈ D, 0 < d) :
    smoothWMain M P D β c a - smoothUMain M P D β c a =
      smoothShortCovariance M P D β c a := by
  rw [smoothWMain_eq_compatible_sum]
  unfold smoothUMain smoothShortCovariance
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro d₁ hd₁
  apply sum_congr rfl
  intro d₂ hd₂
  have h₁ := hD d₁ (mem_filter.mp hd₁).1
  have h₂ := hD d₂ (mem_filter.mp hd₂).1
  rw [← weightedZeroMode_eq_covariance P β M h₁, mul_sum]
  simp only [mul_sum]
  let A := c d₁*c d₂
  let B := M*dyadicCutoffMass/(d₁.lcm d₂ : ℝ)
  let φ := ((d₁.gcd d₂).totient : ℝ)
  have hPrincipal : uModulusCoefficient P β c d₁ d₂ *
        ((M*dyadicCutoffMass)*((d₁*d₂).totient : ℝ)/(d₁*d₂ : ℕ)) =
      A*B*(coprimeMass P β d₁*coprimeMass P β d₂/φ) := calc
    _ = A*coprimeMass P β d₁*coprimeMass P β d₂*
        (((M*dyadicCutoffMass)*((d₁*d₂).totient : ℝ)/(d₁*d₂ : ℕ))/
          ((d₁.totient : ℝ)*(d₂.totient : ℝ))) := by
      unfold A uModulusCoefficient
      ring
    _ = _ := by
      rw [coprime_zero_density h₁ h₂ M]
      unfold B φ principalZeroMode
      ring
  have hMass : A*B*(coprimeMass P β d₁*coprimeMass P β d₂/φ) =
      ∑ n₁ ∈ P, ∑ n₂ ∈ P, A*B*
        ((if n₁.Coprime d₁ then β n₁ else 0)*(if n₂.Coprime d₂ then β n₂ else 0)/φ) := by
    unfold coprimeMass
    rw [sum_mul_sum]
    simp only [sum_div, mul_sum]
  rw [hPrincipal, hMass]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  rw [unitCenteredZeroMode_expand]
  unfold A B φ
  split_ifs <;> ring
private def lowTailSmoothSquare (M : ℝ) (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m *
    (progressionRow P D β c a m - principalRow P D β c a m)^2
theorem lowTailSmoothSquare_eq_fourier_covariance {M : ℝ} (hM : 0 < M)
    (P D : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (hD : ∀ d ∈ D, 0 < d) :
    let T := dyadicCutoffNatSupport M
    let w := fun m : ℕ => scaledDyadicCutoff M m
    let U₀ := smoothUMain M P D β c a
    lowTailSmoothSquare M P D β c a =
      smoothWNonzeroMode M P D β c a + smoothShortCovariance M P D β c a +
        (dispersionU T P D w β c a - U₀) - 2*(dispersionV T P D w β c a - U₀) := by
  dsimp only
  rw [lowTailSmoothSquare, dispersion_identity,
    dispersionW_eq_smoothWMain_add_nonzeroMode hM P D β c a (fun d hd => (hD d hd).ne'),
    ← smoothWMain_sub_smoothUMain_eq_covariance M P D β c a hD]
  ring
theorem lowTailSignedError_sq_le_commonSmoothSquare (M : ℝ)
    (V T P U : Finset ℕ) (ρ α β f : ℕ → ℝ) (a : ℤ)
    (hT : T ⊆ dyadicCutoffNatSupport M)
    (hW : ∀ m ∈ dyadicCutoffNatSupport M, 0 ≤ scaledDyadicCutoff M m)
    (hmajor : ∀ m ∈ T, 1 ≤ scaledDyadicCutoff M m) :
    (∑ s ∈ V, ρ s * signedError T P (U.image (s*·)) α β (fun d => f (d/s)) a)^2 ≤
      ((∑ s ∈ V, (ρ s)^2)*(∑ m ∈ T, (α m)^2))*
        ∑ s ∈ V, lowTailSmoothSquare M P (U.image (s*·)) β (fun d => f (d/s)) a := by
  apply (sum_mul_sq_le_sq_mul_sq V ρ _).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  have h := signedError_sq_le_smoothed_dispersion T (dyadicCutoffNatSupport M)
    P (U.image (s*·)) α β (fun d => f (d/s)) (fun m => scaledDyadicCutoff M m) a hT hW hmajor
  rw [← dispersion_identity] at h
  simpa only [lowTailSmoothSquare] using h
private theorem reducedModuli_common_eq_image (U : Finset ℕ) (s : ℕ) (a : ℤ)
    (h : ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    reducedModuli (U.image (s*·)) a = U.image (s*·) := by
  apply filter_eq_self.mpr
  intro d hd
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
  exact h j hj
theorem lowTailSmoothWNonzero_common_eq_physical (M : ℝ) (P U V : Finset ℕ)
    (β f : ℕ → ℝ) (a : ℤ) (hV : ∀ s ∈ V, 0 < s)
    (ha : ∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    (∑ s ∈ V, smoothWNonzeroMode M P (U.image (s*·)) β (fun d => f (d/s)) a) =
      (bfiCellSum P U V fun s i j n₁ n₂ =>
        if WCompatible (s*i) (s*j) n₁ n₂ then
          (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
            ∑' h : ℤ, wPoissonFrequency M a (s*i) (s*j) n₁ n₂ h
        else 0).re := by
  simp only [bfiCellSum, Complex.re_sum]
  apply sum_congr rfl
  intro s hs
  have hred := reducedModuli_common_eq_image U s a (ha s hs)
  have hinj : Function.Injective (s*·) := fun _ _ => Nat.eq_of_mul_eq_mul_left (hV s hs)
  have hdiv (i : ℕ) : (s*i)/s = i := Nat.mul_div_cancel_left i (hV s hs)
  simp only [smoothWNonzeroMode, hred, sum_image hinj.injOn, hdiv]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro n₁ _
  apply sum_congr rfl
  intro n₂ _
  by_cases h : WCompatible (s*i) (s*j) n₁ n₂
  · simp only [if_pos h, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    <;> ring
  · simp only [if_neg h, Complex.zero_re]
theorem lowTailSmoothCovariance_common_eq_zero (M : ℝ) (P U V : Finset ℕ)
    (β f : ℕ → ℝ) (a : ℤ) (hV : ∀ s ∈ V, 0 < s) (hU : ∀ j ∈ U, 0 < j)
    (ha : ∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) :
    (∑ s ∈ V, smoothShortCovariance M P (U.image (s*·)) β (fun d => f (d/s)) a) =
      ∑ s ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
        ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (s*i) (s*j) n₁ n₂ := by
  apply sum_congr rfl
  intro s hs
  have hred := reducedModuli_common_eq_image U s a (ha s hs)
  have hinj : Function.Injective (s*·) := fun _ _ => Nat.eq_of_mul_eq_mul_left (hV s hs)
  have hdiv (i : ℕ) : (s*i)/s = i := Nat.mul_div_cancel_left i (hV s hs)
  simp only [smoothShortCovariance, hred, sum_image hinj.injOn, hdiv]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  rw [weightedZeroMode_eq_covariance P β M (r := s*j) (Nat.mul_pos (hV s hs) (hU i hi))]
theorem lowTailCommonSmoothSquare_le_fourier_zero :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 0 < M → ∀ (P U V : Finset ℕ) (β f : ℕ → ℝ) (a : ℤ),
      (∀ s ∈ V, 0 < s) → (∀ j ∈ U, 0 < j) →
      (∀ s ∈ V, ∀ j ∈ U, Int.gcd a (s*j) = 1) →
      (∑ s ∈ V, lowTailSmoothSquare M P (U.image (s*·)) β (fun d => f (d/s)) a) ≤
        (bfiCellSum P U V fun s i j n₁ n₂ =>
          if WCompatible (s*i) (s*j) n₁ n₂ then
            (β n₁ : ℂ)*conj (β n₂ : ℂ)*(f i : ℂ)*conj (f j : ℂ)*
              ∑' h : ℤ, wPoissonFrequency M a (s*i) (s*j) n₁ n₂ h
          else 0).re +
        (∑ s ∈ V, ∑ i ∈ U, ∑ j ∈ U, f i*f j*
          ∑ n₁ ∈ P, ∑ n₂ ∈ P, β n₁*β n₂*unitCenteredZeroMode M (s*i) (s*j) n₁ n₂) +
        C*(∑ s ∈ V, (smoothUErrorEnvelope P (U.image (s*·)) β (fun d => f (d/s)) a +
          2*smoothVErrorEnvelope P (U.image (s*·)) β (fun d => f (d/s)) a)) := by
  obtain ⟨CU,hCU,hUE⟩ := dispersionU_smooth_uniform_error
  obtain ⟨CV,hCV,hVE⟩ := dispersionV_smooth_uniform_error
  refine ⟨CU+CV, add_pos hCU hCV, ?_⟩
  intro M hM P U V β f a hV hU ha
  rw [← lowTailSmoothWNonzero_common_eq_physical M P U V β f a hV ha,
    ← lowTailSmoothCovariance_common_eq_zero M P U V β f a hV hU ha,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  let D := U.image (s*·)
  let c : ℕ → ℝ := fun d => f (d/s)
  have hD (d : ℕ) (hd : d ∈ D) : 0 < d := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    exact Nat.mul_pos (hV s hs) (hU j hj)
  let T := dyadicCutoffNatSupport M
  let w : ℕ → ℝ := fun m => scaledDyadicCutoff M m
  let u := dispersionU T P D w β c a - smoothUMain M P D β c a
  let v := dispersionV T P D w β c a - smoothUMain M P D β c a
  let eu := smoothUErrorEnvelope P D β c a
  let ev := smoothVErrorEnvelope P D β c a
  have hu : u ≤ CU*eu := (le_abs_self _).trans
    (hUE M hM T (scaledDyadicCutoff_mem_natSupport hM) P D β c a (fun d hd => (hD d hd).ne'))
  have hv : -v ≤ CV*ev := (neg_le_abs _).trans
    (hVE M hM T (scaledDyadicCutoff_mem_natSupport hM) P D β c a (fun d hd => (hD d hd).ne'))
  have hu' : CU*eu ≤ (CU+CV)*eu := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCV.le)
    (smoothUErrorEnvelope_nonneg P D β c a)
  have hv' : CV*ev ≤ (CU+CV)*ev := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCU.le)
    (smoothVErrorEnvelope_nonneg P D β c a)
  change lowTailSmoothSquare M P D β c a ≤
    smoothWNonzeroMode M P D β c a + smoothShortCovariance M P D β c a + (CU+CV)*(eu+2*ev)
  rw [lowTailSmoothSquare_eq_fourier_covariance hM P D β c a hD]
  change _ + _ + u - 2*v ≤ _ + _ + (CU+CV)*(eu+2*ev)
  rw [show (CU+CV)*(eu+2*ev) = (CU+CV)*eu+2*((CU+CV)*ev) by ring]
  linarith only [hu, hv, hu', hv']
end H1LowTail
end
end
/- H1BTypeIIILogAbsorption -/
section
noncomputable section
namespace H1Tail.TypeIII
theorem powerSaving_absorbs_logLoss {σ : ℝ} (hσ : 0 < σ) (A C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ}, 1 ≤ x →
      x^(1-σ)*(1+Real.log x)^C ≤ K*x/(1+Real.log x)^A := by
  let n := A+C
  let d : ℝ := σ/((n : ℝ)+1)
  let K : ℝ := (1+d⁻¹)^n
  have hd : 0 < d := by dsimp only [d]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hx₁ : (1 : ℝ) ≤ x^d := Real.one_le_rpow hx hd.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
  rw [Real.log_rpow hx₀] at hl
  have hlog : Real.log x ≤ x^d/d := (le_div_iff₀ hd).mpr (by linarith)
  have hL : 0 < 1+Real.log x := by linarith [Real.log_nonneg hx]
  have hbase : 1+Real.log x ≤ (1+d⁻¹)*x^d := by
    simpa only [add_mul, one_mul, div_eq_mul_inv, mul_comm (d⁻¹)] using add_le_add hx₁ hlog
  have hdeg : d*(n : ℝ) ≤ σ := by
    change (σ/((n : ℝ)+1))*(n : ℝ) ≤ σ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mpr
    nlinarith
  have hmon : (x^d)^n ≤ x^σ := by
    have he : (x^d)^n = x^(d*(n : ℝ)) := by
      rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hx hdeg
  have hpow : (1+Real.log x)^n ≤ K*x^σ := by
    calc
      _ ≤ ((1+d⁻¹)*x^d)^n := pow_le_pow_left₀ hL.le hbase n
      _ = K*(x^d)^n := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmon hK.le
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = x^(1-σ)*(1+Real.log x)^n := by
      simp only [n, pow_add]; ring
    _ ≤ x^(1-σ)*(K*x^σ) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
    _ = K*x := by
      have hp : x^(1-σ)*x^σ = x := by
        rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
      rw [mul_left_comm (x^(1-σ)), hp]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIDivisorSubpower -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega
private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]
private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]
private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]
private theorem fouvryTau_order_succ_le_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau (k+1) n ≤ (fouvryTau 2 n)^k := by
  induction k generalizing n with
  | zero => simp [fouvryTau_order_one hn]
  | succ k ih =>
    have hmono (d : ℕ) (hd : d ∈ n.divisors) : fouvryTau 2 d ≤ fouvryTau 2 n := by
      rw [fouvryTau_two, fouvryTau_two]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd), hn⟩
    rw [fouvryTau_succ]
    calc
      _ ≤ ∑ _d ∈ n.divisors, (fouvryTau 2 n)^k := by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _ = n.divisors.card*(fouvryTau 2 n)^k := by simp [nsmul_eq_mul]
      _ = _ := by rw [← fouvryTau_two, pow_succ, mul_comm]
theorem fouvryTau_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C*(n : ℝ)^δ := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n hn
    have hτ : fouvryTau 0 n ≤ 1 := by
      rw [fouvryTau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n : ℝ) ≤ 1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ : ℝ := δ/((k : ℝ)+1)
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩ := fouvryTau_two_subpower hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hρk : ρ*(k : ℝ) ≤ δ := by
      change (δ/((k : ℝ)+1))*(k : ℝ) ≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _ ≤ (fouvryTau 2 n : ℝ)^k := by exact_mod_cast fouvryTau_order_succ_le_two_pow k hn.ne'
      _ ≤ (C*(n : ℝ)^ρ)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _ = C^k*(n : ℝ)^(ρ*(k : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hn₀, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)
theorem fouvryTau_rpow_subpower (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ)^A ≤ C*(n : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_subpower k (div_pos hε hA)
  refine ⟨C^A, Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _ ≤ (C*(n : ℝ)^(ε/A))^A :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ ε hA.ne']
private theorem fixed_log_power_subpower (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → (1+Real.log x)^B ≤ C*x^δ := by
  obtain ⟨C,hC,hbound⟩ := powerSaving_absorbs_logLoss hδ 0 B
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hpow : x^(1-δ)*(C*x^δ) = C*x := calc
    _ = C*(x^(1-δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, show 1-δ+δ = 1 by ring, Real.rpow_one]
  have hb : x^(1-δ)*(1+Real.log x)^B ≤ C*x := by
    simpa only [pow_zero, div_one] using hbound hx
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx₀ (1-δ))).mp (hb.trans_eq hpow.symm)
theorem fouvryTau_log_rpow_of_cap (k B : ℕ) {A ε K d : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hK : 0 < K) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n)
      (hcap : (n : ℝ) ≤ K*x^d),
      (fouvryTau k n : ℝ)^A*(1+Real.log x)^B ≤ C*x^ε := by
  let δ := ε/(d+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨C,hC,hτ⟩ := fouvryTau_rpow_subpower k hA hδ
  obtain ⟨L,hL,hlog⟩ := fixed_log_power_subpower B hδ
  refine ⟨(C*K^δ)*L, by positivity, ?_⟩
  intro x hx n hn hcap
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hbound : (fouvryTau k n : ℝ)^A ≤ (C*K^δ)*x^(d*δ) := calc
    _ ≤ C*(n : ℝ)^δ := hτ n hn
    _ ≤ C*(K*x^d)^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcap hδ.le) hC.le
    _ = _ := by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le, mul_assoc]
  have htotal : d*δ+δ = ε := calc
    _ = δ*(d+1) := by ring
    _ = ε := div_mul_cancel₀ _ (show d+1 ≠ 0 by linarith)
  have hln : 0 ≤ (1+Real.log x)^B := pow_nonneg (by linarith [Real.log_nonneg hx]) _
  calc
    _ ≤ ((C*K^δ)*x^(d*δ))*(L*x^δ) := mul_le_mul hbound (hlog hx) hln (by positivity)
    _ = ((C*K^δ)*L)*(x^(d*δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, htotal]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelResidual -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem real_card_le_of_pos_le (S : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ b) : (S.card : ℝ) ≤ b := by
  have hSub : S ⊆ Icc 1 ⌊b⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(h n hn).1, Nat.le_floor (h n hn).2⟩
  have hc : (S.card : ℝ) ≤ (⌊b⌋₊ : ℕ) := by
    exact_mod_cast (card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
  exact hc.trans (Nat.floor_le hb)
private theorem coprimeMass_abs_le_card (P : Finset ℕ) (β : ℕ → ℝ) (d : ℕ)
    {W : ℝ} (hW : 0 ≤ W) (hβ : ∀ n ∈ P, |β n| ≤ W) :
    |coprimeMass P β d| ≤ (P.card : ℝ)*W := by
  unfold coprimeMass
  calc
    _ ≤ ∑ n ∈ P, |if n.Coprime d then β n else 0| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le P (fun n => if n.Coprime d then β n else 0)
    _ ≤ ∑ _n ∈ P, W := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · exact hβ n hn
      · simpa only [abs_zero] using hW
    _ = _ := by simp only [sum_const, nsmul_eq_mul]
theorem principalEnvelope_le_card (P D : Finset ℕ) (β f : ℕ → ℝ) (a : ℤ)
    {W I K : ℝ} (hW : 0 ≤ W) (hI : 0 ≤ I) (hK : 0 ≤ K)
    (hβ : ∀ n ∈ P, |β n| ≤ W)
    (hD : ∀ d ∈ D, 0 < d ∧ |f d| ≤ 1 ∧ 1/(d.totient : ℝ) ≤ I ∧ (d.divisors.card : ℝ) ≤ K)
    (hτ : ∀ d ∈ D, ∀ j ∈ D, ((d*j).divisors.card : ℝ) ≤ K) :
    smoothUErrorEnvelope P D β f a + 2*smoothVErrorEnvelope P D β f a ≤
      (D.card : ℝ)^2*(3*((P.card : ℝ)*W)^2*I*K) := by
  let A := (P.card : ℝ)*W
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hMass (d : ℕ) : |coprimeMass P β d| ≤ A := coprimeMass_abs_le_card P β d hW hβ
  have hMass' (d : ℕ) : coprimeMass P (fun n => |β n|) d ≤ A :=
    (le_abs_self _).trans (coprimeMass_abs_le_card P (fun n => |β n|) d hW
      (fun n hn => by simpa only [abs_abs] using hβ n hn))
  let D' := reducedModuli D a
  have hSub : D' ⊆ D := filter_subset _ _
  have hTerm (d : ℕ) (hd : d ∈ D') (j : ℕ) (hj : j ∈ D') :
      |uModulusCoefficient P β f d j| * ((d*j).divisors.card : ℝ) +
        2*(|vModulusCoefficient P β f d j| * coprimeMass P (fun n => |β n|) d *
          (j.divisors.card : ℝ)) ≤ 3*A^2*I*K := by
    obtain ⟨hdp,hfd,_,_⟩ := hD d (hSub hd)
    obtain ⟨hjp,hfj,hφj,hτj⟩ := hD j (hSub hj)
    have hφd : 1/(d.totient : ℝ) ≤ 1 := by
      apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hdp)).mpr
      simpa only [one_mul] using (show (1 : ℝ) ≤ d.totient by
        exact_mod_cast Nat.totient_pos.mpr hdp)
    have hτdj := hτ d (hSub hd) j (hSub hj)
    have hPosMass : 0 ≤ coprimeMass P (fun n => |β n|) d := by
      unfold coprimeMass
      exact sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hInvAbs (u : ℕ) : |((u.totient : ℝ)⁻¹)| = (u.totient : ℝ)⁻¹ :=
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hu : |uModulusCoefficient P β f d j| ≤ I*A*A := calc
      _ = (|f d| * |f j| * (1/(d.totient : ℝ))*(1/(j.totient : ℝ)))*
          |coprimeMass P β d| * |coprimeMass P β j| := by
        simp only [uModulusCoefficient, div_eq_mul_inv, mul_inv, abs_mul, hInvAbs, one_mul] <;> ring
      _ ≤ (1*1*1*I)*A*A := by gcongr <;> first | assumption | exact hMass _
      _ = _ := by ring
    have hv : |vModulusCoefficient P β f d j| ≤ I*A := calc
      _ = (|f d| * |f j| * (1/(j.totient : ℝ))) * |coprimeMass P β j| := by
        simp only [vModulusCoefficient, div_eq_mul_inv, abs_mul, hInvAbs, one_mul]
      _ ≤ (1*1*I)*A := by gcongr <;> first | assumption | exact hMass _
      _ = _ := by ring
    calc
      _ ≤ (I*A*A)*K + 2*((I*A)*A*K) := by
        apply add_le_add (mul_le_mul hu hτdj (Nat.cast_nonneg _) (by positivity))
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul hv (hMass' d) hPosMass (by positivity))
          hτj (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  change smoothUErrorEnvelope P D β f a + 2*smoothVErrorEnvelope P D β f a ≤ _
  simp only [smoothUErrorEnvelope, smoothVErrorEnvelope, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _d ∈ D', ∑ _j ∈ D', 3*A^2*I*K :=
      sum_le_sum fun d hd => sum_le_sum fun j hj => hTerm d hd j hj
    _ = (D'.card : ℝ)^2*(3*A^2*I*K) := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hSub) 2) (by positivity)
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
private def hardHBCofactorDyadicIndex (s : ℕ) : ℕ := Nat.log 2 s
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
private def hardHBBoxFunctions (P : ℕ) (fs : List (ArithmeticFunction ℝ)) (boxes : List (Finset ℕ)) :
    List (ArithmeticFunction ℝ) := fs.zipWith (hardHBBoxFactor P) boxes
private def hardHBBoxAxis (fs : List (ArithmeticFunction ℝ)) (labels : List Bool) (b : Bool) :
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
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1LowTail
private def fullLevelShortSupport (x v : ℝ) : Finset ℕ :=
  (Icc (1 : ℕ) ⌊2*x^v⌋₊).filter (fun n : ℕ =>
    x^v < (n : ℝ) ∧ (n : ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
private def fullLevelHBWeight (x : ℝ) : ℝ :=
  ((1+Real.log (2*x))*(Real.log x)^2)^12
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
private def hardHBWuInteriorMark (x : ℝ) (q : ℕ) : Prop :=
  (q : ℝ)^5 ≤ x^2 ∧ 2*x < (q : ℝ)^3
end H1Tail.TypeIII
end
end
/- H1BTypeIIIWuDyadicLabels -/
section
noncomputable section
open Filter
namespace H1Tail.TypeIII
private def wuMarkExponent (x : ℝ) (q : ℕ) : ℝ := Real.log (q : ℝ) / Real.log x
private def wuTailBoxExponent (x : ℝ) (Q : ℕ) : ℝ :=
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
private def hardHBWuFirstDyadicIndex (q : ℕ) : ℕ := Nat.log 2 (q-1)
theorem hardHBWuFirstDyadicIndex_mem {q : ℕ} (hq : 2 ≤ q) :
    q ∈ Ioc (2^hardHBWuFirstDyadicIndex q) (2*2^hardHBWuFirstDyadicIndex q) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (hardHBCofactorDyadicIndex_mem
    (s := q-1) (by omega : 0 < q-1))
  change 2^hardHBWuFirstDyadicIndex q ≤ q-1 at hl
  change q-1 < 2*2^hardHBWuFirstDyadicIndex q at hu
  exact mem_Ioc.mpr ⟨by omega,by omega⟩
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
private def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
theorem κ_max : κ ≤ 1/1000 := by norm_num [κ]
private def marks (A : Band) (x : ℝ) (j : ℕ) :=
  (Uniform.box x A.a A.b).filter (fun q => hardHBWuFirstDyadicIndex q = j)
private def residual (A : Band) (x : ℝ) :=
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
/- H1BTypeIIFullLevelWuShortPrincipal -/
section
noncomputable section
open Finset Real H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail.TypeIII
theorem wuShort_principalEnvelope_le :
    ∃ C > (0 : ℝ), ∀ {x ν q r W : ℝ}, 1 < x → ν ≤ 1/8 → q+r ≤ 5/9 → 0 ≤ W →
      ∀ (P U J : Finset ℕ) (β f : ℕ → ℝ),
      (∀ n ∈ P, 0 < n ∧ (n : ℝ) ≤ 2*x^ν ∧ |β n| ≤ W) →
      (∀ u ∈ U, x^r ≤ (u : ℝ) ∧ (u : ℝ) ≤ 4*x^r ∧ |f u| ≤ 1) →
      (∀ l ∈ J, x^q ≤ (l : ℝ) ∧ (l : ℝ) ≤ 2*x^q) →
      (∑ l ∈ J, (smoothUErrorEnvelope P (U.image (l*·)) β (fun a => f (a/l)) (-2) +
        2*smoothVErrorEnvelope P (U.image (l*·)) β (fun a => f (a/l)) (-2))) ≤
        C*W^2*x^(1+ν-q-1/8) := by
  let ε : ℝ := 1/24
  obtain ⟨K,hK,hTau⟩ := fouvryTau_log_rpow_of_cap 2 0 (A := 1) (ε := ε)
    (K := 64) (d := 2) (by norm_num) (by dsimp only [ε]; positivity) (by norm_num) (by norm_num)
  refine ⟨384*K^2,by positivity,?_⟩
  intro x ν q r W hx hν hLevel hW P U J β f hP hU hJ
  have hx₀ : 0 < x := zero_lt_one.trans hx
  let I := K*x^ε/x^(q+r)
  let L := K*x^ε
  have hI : 0 ≤ I := by dsimp only [I]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hTau' {d : ℕ} (hd : 0 < d) (hcap : (d : ℝ) ≤ 64*x^2) :
      (d.divisors.card : ℝ) ≤ L := by
    simpa only [L,fouvryTau_two,rpow_one,rpow_two,pow_zero,mul_one] using
      hTau hx.le hd (by simpa only [rpow_two] using hcap)
  have hQpos (l : ℕ) (hl : l ∈ J) : 0 < l :=
    Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hJ l hl).1)
  have hUpos (u : ℕ) (hu : u ∈ U) : 0 < u :=
    Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hU u hu).1)
  have hPcard : (P.card : ℝ) ≤ 2*x^ν :=
    real_card_le_of_pos_le P (by positivity) (fun n hn => ⟨(hP n hn).1,(hP n hn).2.1⟩)
  have hUcard : (U.card : ℝ) ≤ 4*x^r :=
    real_card_le_of_pos_le U (by positivity) (fun u hu => ⟨hUpos u hu,(hU u hu).2.1⟩)
  have hJcard : (J.card : ℝ) ≤ 2*x^q :=
    real_card_le_of_pos_le J (by positivity) (fun l hl => ⟨hQpos l hl,(hJ l hl).2⟩)
  have hRow (l : ℕ) (hl : l ∈ J) :
      smoothUErrorEnvelope P (U.image (l*·)) β (fun a => f (a/l)) (-2) +
        2*smoothVErrorEnvelope P (U.image (l*·)) β (fun a => f (a/l)) (-2) ≤
        (4*x^r)^2*(3*((2*x^ν)*W)^2*I*L) := by
    let D := U.image (l*·)
    have hD (d : ℕ) (hd : d ∈ D) :
        0 < d ∧ x^(q+r) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 8*x := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
      refine ⟨Nat.mul_pos (hQpos l hl) (hUpos u hu),?_,?_⟩
      · rw [rpow_add hx₀,Nat.cast_mul]
        exact mul_le_mul (hJ l hl).1 (hU u hu).1 (by positivity) (Nat.cast_nonneg _)
      · rw [Nat.cast_mul]
        calc
          _ ≤ (2*x^q)*(4*x^r) := mul_le_mul (hJ l hl).2 (hU u hu).2.1 (Nat.cast_nonneg _) (by positivity)
          _ = 8*x^(q+r) := by rw [rpow_add hx₀]; ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le
              (show q+r ≤ 1 by linarith only [hLevel])
    have hDb (d : ℕ) (hd : d ∈ D) : (d.divisors.card : ℝ) ≤ L :=
      hTau' (hD d hd).1 ((hD d hd).2.2.trans
        (by nlinarith only [mul_le_mul_of_nonneg_right hx.le hx₀.le,hx₀.le]))
    have hU' (d : ℕ) (hd : d ∈ D) :
        0 < d ∧ |f (d/l)| ≤ 1 ∧ 1/(d.totient : ℝ) ≤ I ∧ (d.divisors.card : ℝ) ≤ L := by
      have hd₀ := (hD d hd).1
      refine ⟨hd₀,?_,?_,hDb d hd⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
        simpa only [Nat.mul_div_cancel_left u (hQpos l hl)] using (hU u hu).2.2
      · have hφ : (d : ℝ) ≤ (d.totient : ℝ)*(d.divisors.card : ℝ) := by
          exact_mod_cast (show d ≤ d.totient*d.divisors.card from by
            simpa only [fouvryTau_two] using le_totient_mul_fouvryTau_two d)
        calc
          _ ≤ (d.divisors.card : ℝ)/d :=
            (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd₀)) (Nat.cast_pos.mpr hd₀)).mpr
              (by simpa only [one_mul,mul_one,mul_comm] using hφ)
          _ ≤ L/d := div_le_div_of_nonneg_right (hDb d hd) (Nat.cast_nonneg _)
          _ ≤ I := div_le_div_of_nonneg_left hL (by positivity) (hD d hd).2.1
    have hUV (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
        ((d*e).divisors.card : ℝ) ≤ L := by
      apply hTau' (Nat.mul_pos (hD d hd).1 (hD e he).1)
      rw [Nat.cast_mul]
      exact (mul_le_mul (hD d hd).2.2 (hD e he).2.2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    have hDcard : (D.card : ℝ) ≤ 4*x^r := (Nat.cast_le.mpr card_image_le).trans hUcard
    apply (principalEnvelope_le_card P D β (fun a => f (a/l)) (-2) hW hI hL
      (fun n hn => (hP n hn).2.2) hU' hUV).trans
    gcongr
  calc
    _ ≤ ∑ _l ∈ J, (4*x^r)^2*(3*((2*x^ν)*W)^2*I*L) := sum_le_sum hRow
    _ ≤ (2*x^q)*((4*x^r)^2*(3*((2*x^ν)*W)^2*I*L)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hJcard (by positivity)
    _ = (384*K^2)*W^2*x^(2*ν+r+2*ε) := by
      dsimp only [I,L]
      have he : 2*ν+r+2*ε = q+r+r+ν+ν+ε+ε-(q+r) := by ring
      rw [he,rpow_sub hx₀]
      simp only [rpow_add hx₀]
      ring
    _ ≤ _ := by
      have he : 2*ν+r+2*ε ≤ 1+ν-q-1/8 := by
        dsimp only [ε]
        linarith only [hν,hLevel]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx.le he) (by positivity)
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
private def array (x : ℝ) (j : Fin 6) (b : List (Finset ℕ)) :=
  hardHBBoxFunctions (roughSiftingPrimeProduct (roughSiftingThreshold x))
    (hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j) b
private def matrix (Q R T U : Finset ℕ) (α β : ℕ → ℝ) (f : ArithmeticFunction ℝ) :=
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
private def part (A : Band) (x : ℝ) (k : ℕ) :=
  (residual A x).filter fun r => Nat.log 2 r = k
private def exponent (x : ℝ) (k : ℕ) := wuMarkExponent x (2^k)
private def level (x : ℝ) (i k : ℕ) := wuTailBoxExponent x (2^i) + exponent x k
private def moduli (Q R : Finset ℕ) := (Q ×ˢ R).image (fun p => p.1*p.2)
private def lifted (Q R : Finset ℕ) (f : ArithmeticFunction ℝ) (d : ℕ) :=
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
/- H1WuMode -/
section
noncomputable section
open Filter Finset Real H1LowTail TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def ModeBound (x ν v : ℝ) (D : Finset ℕ) (β c : ℕ → ℝ) (A : ℕ) : Prop :=
  1-κ < 2*v+ν →
    smoothWNonzeroMode (x^(1-ν)) ((fullLevelShortSupport x ν).filter Squarefree) D β c (-2) ≤
      (fullLevelHBWeight x)^2*x^(1+ν)/(log x)^A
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
end H1Tail.Flow.PrimeBox
end
end
/- H1WuLongRange -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private structure Active (A : Band) (x : ℝ) (i k : ℕ) (ν : ℝ) : Prop where
  prime : (marks A x i).Nonempty
  residual : (part A x k).Nonempty
  lower : 19*κ/20 ≤ ν
  upper : ν ≤ (3*wuTailBoxExponent x (2^i)-1)/2 + κ/10
  large : 1-κ < 2*level x i k + ν
private def squared (x ν : ℝ) := (fullLevelShortSupport x ν).filter Squarefree
private def Modes (A : Band) (N : ℕ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ (i k : ℕ) (ν : ℝ), Active A x i k ν →
    ∀ (f : ArithmeticFunction ℝ), WellFactorable f (x^(Uniform.level A.a)) → OddSupport f →
    ∀ (β : ℕ → ℝ), (∀ n ∈ squared x ν, |β n| ≤ fullLevelHBWeight x) →
    let Q := marks A x i
    let R := part A x k
    smoothWNonzeroMode (x^(1-ν)) (squared x ν) (moduli Q R) β (lifted Q R f) (-2) ≤
      (fullLevelHBWeight x)^2*x^(1+ν)/(log x)^N
end H1Tail.Flow.PrimeBox
end
end


/-! Transfer the smoothed second moment to the squarefree short-axis discrepancy. -/
noncomputable section
open Filter Finset Real H1LowTail TwinH2.Linnik H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical ComplexConjugate Topology

noncomputable section
open Finset Filter Real H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators FourierTransform

namespace TailAboveNonzero

private def printed (M : ℝ) (P Q : Finset ℕ) (β c : ℕ → ℝ) : ℝ :=
  let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
  let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
  if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
  (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
  (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
  if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)

private theorem printed_eq {M : ℝ} (hM : 0 < M) (P Q : Finset ℕ) (β c : ℕ → ℝ)
    (hQ : ∀ q ∈ Q, q ≠ 0) :
    smoothWNonzeroMode M P Q β c (-2) = printed M P Q β c := by
  have hSchwartz : (⇑dyadicCutoffSchwartz : ℝ → ℂ) =
      fun u => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) u:ℂ) := by
    funext u
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  calc
    _ = dispersionW (dyadicCutoffNatSupport M) P Q (fun n : ℕ => scaledDyadicCutoff M n) β c (-2) -
          smoothWMain M P Q β c (-2) := by
      rw [dispersionW_eq_smoothWMain_add_nonzeroMode hM P Q β c (-2) hQ]
      ring
    _ = _ := by
      simp only [printed,dispersionW,progressionRow,progressionMass,dyadicCutoffNatSupport,
        scaledDyadicCutoff,dyadicCutoff,dyadicBump,smoothWMain,dyadicCutoffMass,
        SchwartzMap.fourier_coe,hSchwartz,reducedModuli,WCompatible] <;>
        first
        | rfl
        | apply congrArg₂ (fun p q : ℝ => p-q) rfl
          apply congrArg₂ (fun p q : ℝ => p*q) rfl
          refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
          apply congrArg (fun t : ℝ => (c d*c e/(d.lcm e:ℝ))*t)
          refine sum_congr rfl fun n _ => sum_congr rfl fun k _ => ?_
          by_cases h : n.Coprime d ∧ k.Coprime e ∧ Nat.ModEq (d.gcd e) n k
          · simp only [if_pos h]
          · simp only [if_neg h]
end TailAboveNonzero
end


open Finset Filter Real H1Tail.TypeIII TwinH2.Linnik H1LowTail
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators FourierTransform
set_option maxHeartbeats 2200000 in
theorem mode_rectangle_return (A : ℕ) :
∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W Z:ℝ,
 0≤ν→ν≤1/8→v≤5/9→0≤W→0≤Z→
 ∀ (T P D:Finset ℕ)(α β c:ℕ→ℝ),
 let M:=x^(1-ν)
 (∀ m∈T,(m:ℝ)∈Set.Icc M (2*M)∧|α m|≤W)→
 (∀ n∈P,0<n∧(n:ℝ)≤2*x^ν∧|β n|≤W)→
 (∀ d∈D,x^v≤(d:ℝ)∧(d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
 let b:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩
 let μ₀:=((𝓕 (fun u:ℝ=>(b u:ℂ))) (0:ℝ)).re
 let L(d e n k:ℕ):ℝ:=if n.Coprime d∧k.Coprime e then
   (M*μ₀/(d.lcm e:ℝ))*((if Nat.ModEq (d.gcd e) n k then 1 else 0)-1/((d.gcd e).totient:ℝ)) else 0
 let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0
 let S:=M*μ₀*(∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
   if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)
 (∑ d∈D,∑ e∈D,c d*c e*∑ n∈P,∑ k∈P,β n*β k*L d e n k)≤Z*W^2*x^(1+ν)/(log x)^(2*A)→
 (∑ m∈Icc 0 ⌈3*M⌉₊,b ((m:ℝ)/M)*R m^2)-S≤Z*W^2*x^(1+ν)/(log x)^(2*A)→
 |∑ d∈D,c d*((∑ m∈T,∑ n∈P,if Int.ModEq (d:ℤ) ((m:ℤ)*n) (-2) then α m*β n else 0)-
   (∑ m∈T,∑ n∈P,if (m*n).Coprime d then α m*β n else 0)/(d.totient:ℝ))|
 ≤C*(1+Z)*W^2*x/(log x)^A
 := by
  obtain ⟨Ce,hCe,hConv⟩ := lowTailCommonSmoothSquare_le_fourier_zero
  obtain ⟨Cp,hCp,hPrincipal⟩ := wuShort_principalEnvelope_le
  let B := Ce*Cp
  let C : ℝ := 2*(1+B)
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hPower := (isLittleO_log_rpow_rpow_atTop ((2*A:ℕ):ℝ) (by norm_num : (0:ℝ)<1/8)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [eventually_ge_atTop (2:ℝ),hPower] with x hx hPow
  intro ν v W Z hν hν' hv hW hZ T P D α β c M hT hP hD b μ₀ L R S hZero hNonzero
  have hx₁ : 1<x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hLog := log_pos hx₁
  have hM : 0<M := rpow_pos_of_pos hx₀ _
  have hd (d : ℕ) (hd : d∈D) : 0<d := Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hD d hd).1)
  have hOdd (d : ℕ) (hd : d∈D) : Int.gcd (-2) (d:ℤ)=1 := (hD d hd).2.2.1.symm.gcd_eq_one
  have hRed : reducedModuli D (-2)=D := Finset.filter_eq_self.mpr hOdd
  have hUnit (s : ℕ) (hs : s∈({1}:Finset ℕ)) : 0<s := by simpa using mem_singleton.mp hs ▸ Nat.one_pos
  have hOdd' (s : ℕ) (hs : s∈({1}:Finset ℕ)) (d : ℕ) (hd : d∈D) : Int.gcd (-2) (s*d:ℕ)=1 := by
    rw [mem_singleton.mp hs,one_mul]
    exact hOdd d hd
  have hSchwartz : (⇑dyadicCutoffSchwartz : ℝ→ℂ) = fun u => (b u:ℂ) := by
    funext u
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump,b]
  have hMass : dyadicCutoffMass=μ₀ := by
    unfold dyadicCutoffMass μ₀
    rw [SchwartzMap.fourier_coe,hSchwartz]
  have hNZ : smoothWNonzeroMode M P D β c (-2)≤Z*W^2*x^(1+ν)/(log x)^(2*A) := by
    rw [TailAboveNonzero.printed_eq hM _ _ _ _ (fun d hD=>(hd d hD).ne')]
    simpa only [TailAboveNonzero.printed,show D.filter (fun d : ℕ=>Int.gcd (-2) (d:ℤ)=1)=D
      from Finset.filter_eq_self.mpr hOdd,b,μ₀,R,S] using hNonzero
  have hZ₀ : (∑ d∈D,∑ e∈D,c d*c e*∑ n∈P,∑ k∈P,β n*β k*unitCenteredZeroMode M d e n k)≤
      Z*W^2*x^(1+ν)/(log x)^(2*A) := by
    simpa only [unitCenteredZeroMode,centeredZeroMode,hMass,L] using hZero
  have hE := hConv M hM P D {1} β c (-2) hUnit hd hOdd'
  rw [← lowTailSmoothWNonzero_common_eq_physical M P D {1} β c (-2) hUnit hOdd'] at hE
  have hE' : lowTailSmoothSquare M P D β c (-2)≤
      smoothWNonzeroMode M P D β c (-2)+
      (∑ d∈D,∑ e∈D,c d*c e*∑ n∈P,∑ k∈P,β n*β k*unitCenteredZeroMode M d e n k)+
      Ce*(smoothUErrorEnvelope P D β c (-2)+2*smoothVErrorEnvelope P D β c (-2)) := by
    simpa [image_id] using hE
  have hp := hPrincipal (x := x) (ν := ν) (q := 0) (r := v) hx₁ hν'
    (by simpa using hv) hW P D {1} β c hP
    (fun d hd=>⟨(hD d hd).1,(hD d hd).2.1,(hD d hd).2.2.2⟩) (by simp)
  have hAbsorb : (log x)^(2*A)≤x^(1/8:ℝ) := by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hLog.le _),
      abs_of_nonneg (rpow_nonneg hx₀.le _),one_mul] using hPow
  have hp' : smoothUErrorEnvelope P D β c (-2)+2*smoothVErrorEnvelope P D β c (-2)≤
      Cp*W^2*x^(1+ν)/(log x)^(2*A) := by
    simp only [sum_singleton,one_mul,image_id',Nat.div_one,sub_zero] at hp
    refine hp.trans ?_
    rw [rpow_sub hx₀,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hLog _) hAbsorb
  have hSmooth : lowTailSmoothSquare M P D β c (-2)≤(2*Z+B)*W^2*x^(1+ν)/(log x)^(2*A) := by
    refine hE'.trans ((add_le_add (add_le_add hNZ hZ₀) (mul_le_mul_of_nonneg_left hp' hCe.le)).trans_eq ?_)
    unfold B
    ring
  have hSupport : T ⊆ dyadicCutoffNatSupport M := fun m hm => mem_Icc.mpr
    ⟨Nat.zero_le _,Nat.cast_le.mp ((hT m hm).1.2.trans ((by linarith only [hM] : 2*M≤3*M).trans (Nat.le_ceil _)))⟩
  have hMajor (m : ℕ) (hm : m∈T) : 1 ≤ scaledDyadicCutoff M m :=
    (scaledDyadicCutoff_eq_one hM (hT m hm).1).ge
  have hSmoothed := lowTailSignedError_sq_le_commonSmoothSquare M {1} T P D
    (fun _=>1) α β c (-2) hSupport (fun m _=>scaledDyadicCutoff_nonneg M m) hMajor
  have hSmoothed' : (signedError T P D α β c (-2))^2≤
      (∑ m∈T,(α m)^2)*lowTailSmoothSquare M P D β c (-2) := by simpa [image_id] using hSmoothed
  have hCard : (T.card:ℝ)≤2*M := real_card_le_of_pos_le T (by positivity) (fun m hm=>
    ⟨Nat.cast_pos.mp (hM.trans_le (hT m hm).1.1),(hT m hm).1.2⟩)
  have hα : ∑ m∈T,(α m)^2≤2*M*W^2 := calc
    _ ≤ ∑ _m∈T,W^2 := sum_le_sum fun m hm => by
      rw [← sq_abs (α m)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hT m hm).2 _
    _ = (T.card:ℝ)*W^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
  have hScale : M*x^(1+ν)=x^2 := by
    dsimp only [M]
    rw [← rpow_add hx₀,show 1-ν+(1+ν)=(2:ℝ) by ring,rpow_two]
  have hNum : 2*(2*Z+B)≤(C*(1+Z))^2 := by
    have h₁ : 2*(2*Z+B)≤4*((1+B)*(1+Z)) := by nlinarith only [hB,mul_nonneg hB hZ]
    have h₂ : 1≤(1+B)*(1+Z) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    calc
      _ ≤ 4*((1+B)*(1+Z)) := h₁
      _ ≤ 4*((1+B)*(1+Z))*((1+B)*(1+Z)) := le_mul_of_one_le_right (by positivity) h₂
      _ = _ := by unfold C; ring
  have hBound : |signedError T P D α β c (-2)|≤C*(1+Z)*W^2*x/(log x)^A := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (2*M*W^2)*((2*Z+B)*W^2*x^(1+ν)/(log x)^(2*A)) :=
        (hSmoothed'.trans (mul_le_mul_of_nonneg_left hSmooth (by positivity))).trans
          (mul_le_mul_of_nonneg_right hα (by positivity))
      _ = (2*(2*Z+B))*W^4*x^2/((log x)^A)^2 := by
        rw [show 2*A=A*2 by omega,pow_mul,← hScale]
        ring
      _ ≤ _ := by
        rw [div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        calc
          _ ≤ (C*(1+Z))^2*W^4*x^2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNum (by positivity)) (sq_nonneg _)
          _ = _ := by ring
  simpa only [signedError,hRed,bilinearDiscrepancy] using hBound


open BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem exact_rough_product (z : ℝ) :
    roughSiftingPrimeProduct z =
      ((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  apply Finset.prod_congr
  · ext p
    simp only [Finset.mem_filter]
    tauto
  · intro p _
    rfl

theorem hard_hb_axis_explicit :
∀ x:ℝ,2≤x→1<log x→∀ (y:ℕ)(o:Fin 6)(B:List (Finset ℕ))(L:List Bool)(b:Bool)(n:ℕ),
 let z:=x^(1/log (log x))
 let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
 0<n→(n:ℝ)≤2*x→n.Coprime P→
 let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤y then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
 let V:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
 let F:=V.zipWith (fun f E=>⟨fun n=>if n∈E∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) B
 |List.prod (α:=ArithmeticFunction ℝ) (((F.zip L).filter (fun p=>p.2==b)).map Prod.fst) n|
 ≤((1+log (2*x))*(log x)^2)^12 := by
  intro x hx hlog y o B L b n z P hn hn2 hcop G V F
  have href : n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)) := by
    simpa only [roughSiftingThreshold,exact_rough_product,P,z] using hcop
  have h := hardHBBoxAxis_norm_le hx hlog y o B L b hn hn2 href
  have hHead : moebiusHead y = G := rfl
  have hFactor (P : ℕ) : hardHBBoxFactor P =
      (fun (f : ArithmeticFunction ℝ) (E : Finset ℕ) =>
        ⟨fun n => if n ∈ E ∧ n.Coprime P then f n else 0, by split_ifs <;> simp⟩) := by
    funext f E
    rfl
  simpa only [hardHBBoxAxis,hardHBBoxFunctions,hardHBOrderedFunctions,hHead,hFactor,
    roughSiftingThreshold,exact_rough_product,Real.norm_eq_abs,F,V,P,z] using h

end
end TypeIIILongPeriod
end H4TypeIII.StrictSquarefreeMode

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H4 :=
  ⟨H4TypeIII.StrictSquarefreeMode.TypeIIILongPeriod.mode_rectangle_return,
   H4TypeIII.StrictSquarefreeMode.TypeIIILongPeriod.hard_hb_axis_explicit⟩
