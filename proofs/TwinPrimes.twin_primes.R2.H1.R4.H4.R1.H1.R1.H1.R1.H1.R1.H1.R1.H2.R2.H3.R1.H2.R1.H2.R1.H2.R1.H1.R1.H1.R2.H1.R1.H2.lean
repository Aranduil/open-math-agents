import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

namespace HBShortPeriod
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
private def claim : Prop :=
  ∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W:ℝ,
 ν≤1→v≤1→2*v+ν≤1-1/2000000→0≤W→
 ∀ (P Q:Finset ℕ)(β c:ℕ→ℝ),
 (∀ n∈P,0 < n ∧ (n:ℝ)≤2*x^ν∧|β n|≤W)→
 (∀ d∈Q,0 < d ∧ (d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
 let M:=x^(1-ν);
 let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
 let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
 let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
 let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
   if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
 (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
 (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
   if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2/x^2
/-!
The short-period nonzero contribution to the Type III second moment.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1LowTail
end H1LowTail
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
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
private def reducedModuli (Q : Finset ℕ) (a : ℤ) : Finset ℕ :=
  Q.filter (fun q => Int.gcd a q = 1)
private def progressionRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * progressionMass N β a q m else 0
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
private def dispersionW (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m ^ 2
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H2LinnikCRT -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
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
private def crtCompatible (d1 d2 n1 n2 : ℕ) : Prop :=
  n1.Coprime d1 ∧ n2.Coprime d2 ∧ Nat.ModEq (d1.gcd d2) n1 n2
private def productCRTResidue (d1 d2 n1 n2 : ℕ) : ℤ :=
  if h : crtCompatible d1 d2 n1 n2 then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 (2 : ℤ))
  else 0
theorem productCRTResidue_spec {d1 d2 n1 n2 : ℕ}
    (hc : crtCompatible d1 d2 n1 n2) :
    ∀ m : ℤ, (Int.ModEq d1 (m*n1) 2 ∧ Int.ModEq d2 (m*n2) 2) ↔
      Int.ModEq (d1.lcm d2) m (productCRTResidue d1 d2 n1 n2) := by
  simpa only [productCRTResidue, dif_pos hc] using
    (Classical.choose_spec
      (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 (2 : ℤ))).2.2
end TwinH2.Linnik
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
/- H2LinnikShortPeriod -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem dyadic_nonzero_short_period (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C / (1+t)^k := by
  obtain ⟨C,hC,hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k+2)
  refine ⟨2*C,by positivity,fun t ht x => ?_⟩
  obtain ⟨hs,hMass⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) : ‖dyadicCutoffPoissonRemainder t x h‖ ≤
      (C / (1+t)^k) * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,hh]
    · have hi : (1:ℤ) ≤ |h| := by
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · rw [abs_of_neg hneg]; omega
        · rw [abs_of_pos hpos]; omega
      have h1 : (1:ℝ) ≤ |(h:ℝ)| := by exact_mod_cast hi
      have hbase : 1+t ≤ 1+|t*(h:ℝ)| := by
        rw [abs_mul,abs_of_pos ht]
        simpa only [mul_one] using add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left h1 ht.le)
      simp only [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,if_neg hh,
        norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,fourier_apply,Circle.norm_coe,mul_one]
      calc
        _ ≤ t*(C/(1+|t*(h:ℝ)|)^(k+2)) :=
          mul_le_mul_of_nonneg_left (hdecay _) ht.le
        _ = (C*t/(1+|t*(h:ℝ)|)^2)/(1+|t*(h:ℝ)|)^k := by
          simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
          ring
        _ ≤ (C*t/(1+|t*(h:ℝ)|)^2)/(1+t)^k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hbase k)
        _ = _ := by ring
  have hn := (hs.mul_left (C/(1+t)^k)).of_nonneg_of_le
    (fun h : ℤ => norm_nonneg (dyadicCutoffPoissonRemainder t x h)) hpoint
  calc
    _ ≤ ∑' h : ℤ, ‖dyadicCutoffPoissonRemainder t x h‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' h : ℤ, (C/(1+t)^k)*poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hpoint (hs.mul_left _)
    _ = (C/(1+t)^k)*∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ (C/(1+t)^k)*2 := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by ring
end TwinH2.Linnik
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem wPhase_circle_eq_of_modEq {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y) :
    (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := by
  obtain ⟨z, hz⟩ := h.dvd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-z, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz' : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
/- H1CFourierSquare -/
section
noncomputable section
open Finset TwinH2.Linnik
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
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
end H1LowTail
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
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuShortCRT -/
section
noncomputable section
open Finset
open scoped FourierTransform BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry TwinH2.Linnik
namespace H1Tail.TypeIII
theorem wuShort_negTwoResidue_spec {d1 d2 n1 n2 : ℕ} (hc : crtCompatible d1 d2 n1 n2) (m : ℤ) :
    (Int.ModEq d1 (m*n1) (-2) ∧ Int.ModEq d2 (m*n2) (-2)) ↔
      Int.ModEq (d1.lcm d2) m (-TwinH2.Linnik.productCRTResidue d1 d2 n1 n2) := by
  have h := TwinH2.Linnik.productCRTResidue_spec hc (-m)
  constructor
  · rintro ⟨h1,h2⟩
    have hn := (h.mp ⟨by simpa only [neg_mul,neg_neg] using h1.neg,
      by simpa only [neg_mul,neg_neg] using h2.neg⟩).neg
    simpa only [neg_neg] using hn
  · intro hneg
    obtain ⟨h1,h2⟩ := h.mpr (by simpa only [neg_neg] using hneg.neg)
    exact ⟨by simpa only [neg_mul,neg_neg] using h1.neg,by simpa only [neg_mul,neg_neg] using h2.neg⟩
private def wuShort_negTwoFrequency (M : ℝ) (d1 d2 n1 n2 : ℕ) (h : ℤ) : ℂ :=
  if crtCompatible d1 d2 n1 n2 then
    dyadicCutoffPoissonRemainder (M/(d1.lcm d2))
      (-(TwinH2.Linnik.productCRTResidue d1 d2 n1 n2 : ℝ)/(d1.lcm d2)) h
  else 0
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortFourier -/
section
noncomputable section
open Finset TwinH2.MaynardW4
open TwinH2.Linnik (crtCompatible)
open scoped Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
theorem wuShort_negTwoFrequency_eq_original {d₁ d₂ n₁ n₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (M : ℝ) (h : ℤ) :
    wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h =
      if WCompatible d₁ d₂ n₁ n₂ then wPoissonFrequency M (-2) d₁ d₂ n₁ n₂ h else 0 := by
  by_cases hc : WCompatible d₁ d₂ n₁ n₂
  · have hc' : crtCompatible d₁ d₂ n₁ n₂ := hc
    let b := productCRTResidue d₁ d₂ n₁ n₂ (-2)
    have hb := productCRTResidue_spec (-2) hc
    have hPhase := wPhase_circle_eq_of_modEq
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne'))
      ((wuShort_negTwoResidue_spec hc' b).mp ⟨hb.1, hb.2.1⟩)
    simp only [wuShort_negTwoFrequency, wPoissonFrequency, if_pos hc, if_pos hc',
      dyadicCutoffPoissonRemainder, Int.cast_neg] at *
    rw [← hPhase]
  · have hc' : ¬ crtCompatible d₁ d₂ n₁ n₂ := hc
    simp only [wuShort_negTwoFrequency, if_neg hc, if_neg hc']
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortCrtTail -/
section
noncomputable section
open Filter Finset Real
open TwinH2.Linnik (crtCompatible dyadic_nonzero_short_period)
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.TypeIII
theorem wuShort_negTwoFrequency_short_period (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {M : ℝ}, 0 < M → ∀ {d₁ d₂ : ℕ}, 0 < d₁ → 0 < d₂ →
      ∀ (n₁ n₂ : ℕ), ‖∑' h : ℤ, wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h‖ ≤
        C/(1+M/(d₁.lcm d₂ : ℝ))^k := by
  obtain ⟨C,hC,hBound⟩ := dyadic_nonzero_short_period k
  refine ⟨C,hC,?_⟩
  intro M hM d₁ d₂ hd₁ hd₂ n₁ n₂
  have ht : 0 < M/(d₁.lcm d₂ : ℝ) :=
    div_pos hM (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne')))
  by_cases hc : crtCompatible d₁ d₂ n₁ n₂
  · simp only [wuShort_negTwoFrequency, if_pos hc]
    exact hBound _ ht _
  · simp only [wuShort_negTwoFrequency, if_neg hc, tsum_zero,norm_zero]
    positivity
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuLiShortPeriod -/
section
noncomputable section
open Filter Finset Real H1LowTail TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ComplexConjugate Topology
namespace H1Tail.TypeIII
theorem eventually_wuLi_merged_nonzero_shortPeriod_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop, ∀ (ν v W : ℝ),
      ν ≤ 1 → v ≤ 1 → 2*v+ν ≤ 1-δ → 0 ≤ W →
      ∀ (P D : Finset ℕ) (β c : ℕ → ℝ),
      (∀ n ∈ P, 0 < n ∧ (n : ℝ) ≤ 2*x^ν ∧ |β n| ≤ W) →
      (∀ d ∈ D, 0 < d ∧ (d : ℝ) ≤ 4*x^v ∧ d.Coprime 2 ∧ |c d| ≤ 1) →
      smoothWNonzeroMode (x^(1-ν)) P D β c (-2) ≤ C*W^2/x^2 := by
  obtain ⟨k,hk⟩ := exists_nat_ge (12/δ)
  have hk' : 6 ≤ (δ/2)*(k : ℝ) := by
    linarith only [(div_le_iff₀ hδ).mp hk,mul_comm δ (k : ℝ)]
  obtain ⟨C,hC,hBound⟩ := wuShort_negTwoFrequency_short_period k
  refine ⟨64*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop (16 : ℝ)] with x hx hXδ
  intro ν v W hν hv hSep hW P D β c hP hD
  let M := x^(1-ν)
  have hx₀ := zero_lt_one.trans hx
  have hM : 0 < M := rpow_pos_of_pos hx₀ _
  have hScale (z : ℝ) (hz : z ≤ 1) : x^z ≤ x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le hz
  have hCardP : (P.card : ℝ) ≤ 2*x := real_card_le_of_pos_le P (by positivity) fun n hn =>
    ⟨(hP n hn).1,(hP n hn).2.1.trans (mul_le_mul_of_nonneg_left (hScale ν hν) (by norm_num))⟩
  have hCardD : (D.card : ℝ) ≤ 4*x := real_card_le_of_pos_le D (by positivity) fun d hd =>
    ⟨(hD d hd).1,(hD d hd).2.1.trans (mul_le_mul_of_nonneg_left (hScale v hv) (by norm_num))⟩
  have hTerm (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) (n m : ℕ) :
      ‖∑' h : ℤ, wuShort_negTwoFrequency M d e n m h‖ ≤ C/x^6 := by
    have hd₀ := (hD d hd).1
    have he₀ := (hD e he).1
    have hL₀ : 0 < (d.lcm e : ℝ) := Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₀.ne' he₀.ne'))
    have hL : (d.lcm e : ℝ) ≤ 16*x^(2*v) := calc
      _ ≤ (d : ℝ)*e := by
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd₀ he₀)
          (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
      _ ≤ (4*x^v)*(4*x^v) :=
        mul_le_mul (hD d hd).2.1 (hD e he).2.1 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [two_mul,rpow_add hx₀]; ring
    have hRatio : x^(δ/2) ≤ M/(d.lcm e : ℝ) := (le_div_iff₀ hL₀).mpr (calc
      _ ≤ x^(δ/2)*(16*x^(2*v)) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ x^(δ/2)*(x^(δ/2)*x^(2*v)) := by gcongr
      _ = x^(2*v+δ) := by
        rw [← mul_assoc,← rpow_add hx₀,← rpow_add hx₀]
        congr 1
        ring
      _ ≤ M := rpow_le_rpow_of_exponent_le hx.le (by linarith only [hSep]))
    have hPow : x^6 ≤ (1+M/(d.lcm e : ℝ))^k := calc
      _ ≤ x^((δ/2)*(k : ℝ)) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hx.le hk'
      _ = (x^(δ/2))^k := by rw [rpow_mul hx₀.le,rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hRatio]) _
    exact (hBound hM hd₀ he₀ n m).trans
      (div_le_div_of_nonneg_left hC.le (by positivity) hPow)
  have hPos (s : ℕ) (hs : s ∈ ({1} : Finset ℕ)) : 0 < s := by
    rw [mem_singleton.mp hs]
    exact Nat.one_pos
  have hOdd (s : ℕ) (hs : s ∈ ({1} : Finset ℕ)) (d : ℕ) (hd : d ∈ D) :
      Int.gcd (-2) (s*d : ℕ) = 1 := by
    rw [mem_singleton.mp hs,one_mul]
    exact (hD d hd).2.2.1.symm.gcd_eq_one
  let F (d e n m : ℕ) : ℂ :=
    if WCompatible d e n m then
      (β n : ℂ)*conj (β m : ℂ)*(c d : ℂ)*conj (c e : ℂ)*
        ∑' h : ℤ, wPoissonFrequency M (-2) d e n m h
    else 0
  have hEq : smoothWNonzeroMode M P D β c (-2) =
      ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ P, ∑ m ∈ P, (F d e n m).re := by
    simpa [bfiCellSum,Complex.re_sum,F,image_id] using
      lowTailSmoothWNonzero_common_eq_physical M P D {1} β c (-2) hPos hOdd
  have hRow (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) (n : ℕ) (hn : n ∈ P)
      (m : ℕ) (hm : m ∈ P) : (F d e n m).re ≤ W^2*(C/x^6) := by
    by_cases h : WCompatible d e n m
    · have h' := hTerm d hd e he n m
      simp only [wuShort_negTwoFrequency_eq_original (hD d hd).1 (hD e he).1,if_pos h] at h'
      apply (Complex.re_le_norm _).trans
      simp only [F,if_pos h,Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ W*W*1*1*(C/x^6) := by
          gcongr
          · exact (hP n hn).2.2
          · exact (hP m hm).2.2
          · exact (hD d hd).2.2.2
          · exact (hD e he).2.2.2
        _ = _ := by ring
    · simp only [F,if_neg h,Complex.zero_re]
      positivity
  rw [show x^(1-ν) = M from rfl,hEq]
  calc
    _ ≤ ∑ _d ∈ D, ∑ _e ∈ D, ∑ _n ∈ P, ∑ _m ∈ P, W^2*(C/x^6) :=
      sum_le_sum fun d hd => sum_le_sum fun e he => sum_le_sum fun n hn =>
        sum_le_sum fun m hm => hRow d hd e he n hn m hm
    _ = (D.card : ℝ)^2*(P.card : ℝ)^2*(W^2*(C/x^6)) := by
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ ≤ (4*x)^2*(2*x)^2*(W^2*(C/x^6)) := by gcongr
    _ = _ := by field_simp; ring
end H1Tail.TypeIII
end
end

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

private def ShortMode : Prop :=
  ∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W:ℝ,
  ν≤1→v≤1→2*v+ν≤1-1/2000000→0≤W→
  ∀ (P Q:Finset ℕ)(β c:ℕ→ℝ),
  (∀ n∈P,0 < n ∧ (n:ℝ)≤2*x^ν∧|β n|≤W)→
  (∀ d∈Q,0 < d ∧ (d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
  let M:=x^(1-ν);
  let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
  let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
  if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
  (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
  (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
  if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2/x^2

set_option maxHeartbeats 1200000 in
theorem short_mode : ShortMode := by
  unfold ShortMode
  obtain ⟨C,hC,hAt⟩ := eventually_wuLi_merged_nonzero_shortPeriod_le
    (by norm_num : (0:ℝ) < 1/2000000)
  refine ⟨C,hC,?_⟩
  filter_upwards [hAt,eventually_gt_atTop (0:ℝ)] with x hx hx₀
  intro ν v W hν hv hsep hW P Q β c hP hQ
  have h := hx ν v W hν hv hsep hW P Q β c hP hQ
  rw [printed_eq (rpow_pos_of_pos hx₀ _) P Q β c (fun d hd => (hQ d hd).1.ne')] at h
  exact h

end TailAboveNonzero
end

theorem squarefree_short_period_exact :
∃ C>0,∀ᶠ x:ℝ in atTop,∀ ν v W:ℝ,
 ν≤1→v≤1→2*v+ν≤1-1/2000000→0≤W→
 ∀ (P Q:Finset ℕ)(β c:ℕ→ℝ),
 (∀ n∈P,0 < n ∧ (n:ℝ)≤2*x^ν∧|β n|≤W)→
 (∀ d∈Q,0 < d ∧ (d:ℝ)≤4*x^v∧d.Coprime 2∧|c d|≤1)→
 let M:=x^(1-ν);
 let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
 let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
 let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
 let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
   if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
 (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
 (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
   if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2/x^2 :=
  TailAboveNonzero.short_mode
end HBShortPeriod


namespace HBLayer11
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
private def previousEstimate : Prop :=
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
 ∀ᶠ x:ℝ in atTop,∀ i k:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
 ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
 1-1/2000000<2*(min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))+log ((2^k:ℕ):ℝ)/log x)+ν→
 let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
 let d:ℝ:=(2-4*a)/3-1/1000000;
 let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
 S.Nonempty→ E.Nonempty→
 let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q;
 ∀ w:ArithmeticFunction ℝ,V w (x^d)→
 (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)→
 (∃ J:Finset ℕ,2∉J∧∀ n,w n≠0→n.primeFactors⊆J)→
 let z:=x^(1/log (log x));
 let A:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let P:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime A)).filter Squarefree;
 let W:=((1+log (2*x))*(log x)^2)^12;
 ∀ β:ℕ→ℝ,(∀ n∈P,|β n|≤W)→
 let Q:=(S×ˢE).image (fun e=>e.1*e.2);
 let c(j:ℕ):=∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2;
 let M:=x^(1-ν);
 let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
 let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
 let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
 let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
   if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
 (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
 (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
   if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤W^2*x^(1+ν)/(log x)^N
/-!
Use the physical second moment for the long CRT period.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/

namespace TypeIIIRawMoment
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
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
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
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
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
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
theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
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
private def reducedModuli (Q : Finset ℕ) (a : ℤ) : Finset ℕ :=
  Q.filter (fun q => Int.gcd a q = 1)
private def progressionRow (N Q : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ) (m : ℕ) : ℝ :=
  ∑ q ∈ reducedModuli Q a,
    if m.Coprime q then c q * progressionMass N β a q m else 0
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
private def dispersionW (S N Q : Finset ℕ) (w β c : ℕ → ℝ) (a : ℤ) : ℝ :=
  ∑ m ∈ S, w m * progressionRow N Q β c a m ^ 2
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
private def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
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
/- H2LinnikCRT -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
open _root_.HBLayer11.TypeIIIRawMoment.TwinH2.PrimeConditions _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Dispersion
namespace TwinH2.Linnik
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
private def crtCompatible (d1 d2 n1 n2 : ℕ) : Prop :=
  n1.Coprime d1 ∧ n2.Coprime d2 ∧ Nat.ModEq (d1.gcd d2) n1 n2
private def productCRTResidue (d1 d2 n1 n2 : ℕ) : ℤ :=
  if h : crtCompatible d1 d2 n1 n2 then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 (2 : ℤ))
  else 0
theorem productCRTResidue_spec {d1 d2 n1 n2 : ℕ}
    (hc : crtCompatible d1 d2 n1 n2) :
    ∀ m : ℤ, (Int.ModEq d1 (m*n1) 2 ∧ Int.ModEq d2 (m*n2) 2) ↔
      Int.ModEq (d1.lcm d2) m (productCRTResidue d1 d2 n1 n2) := by
  simpa only [productCRTResidue, dif_pos hc] using
    (Classical.choose_spec
      (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 (2 : ℤ))).2.2
end TwinH2.Linnik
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
/- H2LinnikShortPeriod -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem dyadic_nonzero_short_period (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C / (1+t)^k := by
  obtain ⟨C,hC,hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k+2)
  refine ⟨2*C,by positivity,fun t ht x => ?_⟩
  obtain ⟨hs,hMass⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) : ‖dyadicCutoffPoissonRemainder t x h‖ ≤
      (C / (1+t)^k) * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,hh]
    · have hi : (1:ℤ) ≤ |h| := by
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · rw [abs_of_neg hneg]; omega
        · rw [abs_of_pos hpos]; omega
      have h1 : (1:ℝ) ≤ |(h:ℝ)| := by exact_mod_cast hi
      have hbase : 1+t ≤ 1+|t*(h:ℝ)| := by
        rw [abs_mul,abs_of_pos ht]
        simpa only [mul_one] using add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left h1 ht.le)
      simp only [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,if_neg hh,
        norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,fourier_apply,Circle.norm_coe,mul_one]
      calc
        _ ≤ t*(C/(1+|t*(h:ℝ)|)^(k+2)) :=
          mul_le_mul_of_nonneg_left (hdecay _) ht.le
        _ = (C*t/(1+|t*(h:ℝ)|)^2)/(1+|t*(h:ℝ)|)^k := by
          simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
          ring
        _ ≤ (C*t/(1+|t*(h:ℝ)|)^2)/(1+t)^k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hbase k)
        _ = _ := by ring
  have hn := (hs.mul_left (C/(1+t)^k)).of_nonneg_of_le
    (fun h : ℤ => norm_nonneg (dyadicCutoffPoissonRemainder t x h)) hpoint
  calc
    _ ≤ ∑' h : ℤ, ‖dyadicCutoffPoissonRemainder t x h‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' h : ℤ, (C/(1+t)^k)*poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hpoint (hs.mul_left _)
    _ = (C/(1+t)^k)*∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ (C/(1+t)^k)*2 := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by ring
end TwinH2.Linnik
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoissonTail -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def dyadicPoissonTail (t x : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h.natAbs ≤ H then 0 else dyadicCutoffPoissonRemainder t x h
theorem dyadicPoissonTail_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ H : ℕ,
      Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h : ℤ, dyadicPoissonTail t x H h‖ ≤ C / (1 + t * H) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht x H ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ) ≤ |(h : ℝ)| := by
        have hi : (H : ℤ) ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1 + t * (H : ℝ) ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * (H : ℝ)) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, if_neg hh, dyadicCutoffPoissonRemainder,
        if_neg hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
theorem dyadicPoissonRemainder_eq_truncation {t : ℝ} (ht : 0 < t)
    (x : ℝ) (H : ℕ) :
    (∑' h : ℤ, dyadicCutoffPoissonRemainder t x h) =
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, dyadicCutoffPoissonRemainder t x h) +
        ∑' h : ℤ, dyadicPoissonTail t x H h := by
  classical
  let g : ℤ → ℂ := fun h ↦
    if h ∈ Finset.Icc (-(H : ℤ)) H then dyadicCutoffPoissonRemainder t x h else 0
  have hmem (h : ℤ) : h ∈ Finset.Icc (-(H : ℤ)) H ↔ h.natAbs ≤ H := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hg : Summable g := summable_of_ne_finset_zero
    (s := Finset.Icc (-(H : ℤ)) H) (fun h hh ↦ by simp only [g, if_neg hh])
  obtain ⟨C, _, htail⟩ := dyadicPoissonTail_uniform 0
  have hr := (htail t ht x H).1.of_norm
  have he : dyadicCutoffPoissonRemainder t x =
      fun h ↦ g h + dyadicPoissonTail t x H h := by
    funext h
    by_cases hh : h.natAbs ≤ H <;> simp [g, hmem, dyadicPoissonTail, hh]
  calc
    _ = ∑' h : ℤ, (g h + dyadicPoissonTail t x H h) := congrArg tsum he
    _ = (∑' h : ℤ, g h) + ∑' h : ℤ, dyadicPoissonTail t x H h := hg.tsum_add hr
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) H)
        (fun h hh ↦ by simp only [g, if_neg hh])]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [g, if_pos hh]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private def wPhaseInverse (n m : ℕ) : ℤ := n.gcdA m
theorem wPhaseInverse_spec {n m : ℕ} (h : n.Coprime m) :
    Int.ModEq m ((n : ℤ) * wPhaseInverse n m) 1 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨n.gcdB m, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one, Nat.cast_one] at hb
  dsimp [wPhaseInverse]
  linarith
theorem wPhase_circle_eq_of_modEq : ∀ {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y), (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.wPhase_circle_eq_of_modEq
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H2BFISeparatedFourier -/
section
noncomputable section
open MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private theorem integral_affine_div (g : ℝ → ℂ) {D M : ℝ} (hD : 0<D) (hM : 0<M)
    (T : ℝ) :
    (∫ ξ : ℝ, g ((D*ξ+T)/M)) = (M/D) • ∫ x : ℝ, g x := by
  have harg (ξ : ℝ) : (D*ξ+T)/M = (ξ+T/D)/(M/D) := by
    field_simp
  calc
    _ = ∫ ξ : ℝ, g ((ξ+T/D)/(M/D)) := by simp only [harg]
    _ = ∫ ξ : ℝ, g (ξ/(M/D)) := integral_add_right_eq_self (fun x : ℝ => g (x/(M/D))) _
    _ = _ := by simpa only [abs_of_pos (div_pos hM hD)] using
                  Measure.integral_comp_div g (M/D)
theorem dyadicFourier_smallPhase_separated {D j M : ℝ} (hD : 0<D) (hj : 0<j)
    (hM : 0<M) (T : ℝ) (h : ℤ) :
    (M/(D*j)) • (𝓕 dyadicCutoffSchwartz) ((M/(D*j))*(h : ℝ)) *
      fourier h ((T/(D*j) : ℝ) : UnitAddCircle) =
    (1/j : ℝ) • ∫ ξ : ℝ, dyadicCutoffSchwartz ((D*ξ+T)/M) *
      fourier h ((-ξ/j : ℝ) : UnitAddCircle) := by
  let E (x : ℝ) := Real.fourierChar (-(x*((M/(D*j))*(h : ℝ)))) • dyadicCutoffSchwartz x
  let A := fourier h ((T/(D*j) : ℝ) : UnitAddCircle)
  have hphase (ξ : ℝ) :
      (Real.fourierChar (-(((D*ξ+T)/M)*((M/(D*j))*(h : ℝ)))) : ℂ) * A =
        fourier h ((-ξ/j : ℝ) : UnitAddCircle) := by
    dsimp only [A]
    rw [Real.fourierChar_apply,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
    congr 1
    push_cast
    have h₁ : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have h₂ : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have h₃ : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    field_simp [h₁,h₂,h₃]
    ring
  have hchange : (∫ ξ : ℝ, dyadicCutoffSchwartz ((D*ξ+T)/M) *
      fourier h ((-ξ/j : ℝ) : UnitAddCircle)) = (M/D) • ((∫ x : ℝ, E x)*A) := by
    calc
      _ = ∫ ξ : ℝ, (fun x : ℝ => E x*A) ((D*ξ+T)/M) := by
        apply integral_congr_ae
        filter_upwards with ξ
        rw [← hphase]
        simp only [E,Circle.smul_def,smul_eq_mul]
        ring
      _ = (M/D) • ∫ x : ℝ, E x*A := integral_affine_div (fun x => E x*A) hD hM T
      _ = _ := by rw [integral_mul_const]
  rw [hchange,SchwartzMap.fourier_coe,Real.fourier_real_eq]
  change ((M/(D*j)) • (∫ x : ℝ, E x))*A = (1/j : ℝ) • ((M/D) • ((∫ x : ℝ, E x)*A))
  rw [smul_smul,show (1/j)*(M/D)=M/(D*j) by ring,smul_mul_assoc]
end TwinH2.Linnik
end
end
/- H2BFISeparatedCutoff -/
section
noncomputable section
open Set MeasureTheory Real
open scoped FourierTransform Classical
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private def separatedCutoff (D M T ξ : ℝ) : ℂ :=
  dyadicCutoffSchwartz ((D*ξ+T)/M)
theorem separatedCutoff_continuous (D M T : ℝ) : Continuous (separatedCutoff D M T) :=
  dyadicCutoffSchwartz.continuous.comp
    (((continuous_const.mul continuous_id).add continuous_const).div_const _)
theorem norm_separatedCutoff_le (D M T ξ : ℝ) : ‖separatedCutoff D M T ξ‖ ≤ 1 := by
  simpa [separatedCutoff,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (dyadicCutoff_nonneg _)] using dyadicCutoff_le_one ((D*ξ+T)/M)
theorem separatedCutoff_tsupport_subset {D M : ℝ} (hD : 0<D) (hM : 0<M) (T : ℝ) :
    tsupport (separatedCutoff D M T) ⊆ Icc ((M/2-T)/D) ((5*M/2-T)/D) := by
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  change separatedCutoff D M T ξ ≠ 0 at hξ
  have hz : (D*ξ+T)/M ∈ tsupport (dyadicBump : ℝ → ℝ) := by
    apply subset_closure
    change dyadicCutoff ((D*ξ+T)/M) ≠ 0
    intro h
    apply hξ
    simp [separatedCutoff,h]
  rw [dyadicBump.tsupport_eq] at hz
  change |(D*ξ+T)/M-3/2| ≤ 1 at hz
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hlow := (le_div_iff₀ hM).mp (show 1/2 ≤ (D*ξ+T)/M by linarith)
  have hupp := (div_le_iff₀ hM).mp (show (D*ξ+T)/M ≤ 5/2 by linarith)
  exact ⟨(div_le_iff₀ hD).mpr (by linarith), (le_div_iff₀ hD).mpr (by linarith)⟩
theorem separatedCutoff_mul_integrable {D M : ℝ} (hD : 0<D) (hM : 0<M) (T : ℝ)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun ξ => separatedCutoff D M T ξ*g ξ) := by
  apply ((separatedCutoff_continuous D M T).mul hg).integrable_of_hasCompactSupport
  have hcompact : IsCompact (Icc ((M/2-T)/D) ((5*M/2-T)/D)) := isCompact_Icc
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  apply separatedCutoff_tsupport_subset hD hM T
  apply subset_closure
  change separatedCutoff D M T ξ ≠ 0
  intro hz
  exact hξ (by simp [hz])
end TwinH2.Linnik
end
end
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set _root_.HBLayer11.TypeIIIRawMoment.H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
private def chenAngle (x u : ℝ) (p : ℕ) : ℝ := log (p : ℝ)/(u*log x)
end
end H1AWu
end
/- H1TailEndpoints -/
section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.H1Transfer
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
open Filter Finset Real _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.TwinH2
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
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.TwinH2 _root_.HBLayer11.TypeIIIRawMoment.H1AWu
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
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.TwinH2 _root_.HBLayer11.TypeIIIRawMoment.H1AWu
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
open Filter Finset Real _root_.HBLayer11.TypeIIIRawMoment.H1AWu _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1Head.Pascadi _root_.HBLayer11.TypeIIIRawMoment.H1Tail.WuGrid.Fixed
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
open ArithmeticFunction Finset Real _root_.HBLayer11.TypeIIIRawMoment.H1AWu _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.TwinH2
open _root_.HBLayer11.TypeIIIRawMoment.H1Head.Pascadi _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
namespace H1Tail.Flow
private def OddSupport (f : ArithmeticFunction ℝ) : Prop :=
  ∃ P : Finset ℕ, 2 ∉ P ∧ PrimeSupported P f
end H1Tail.Flow
end
end
/- H1BTypeIIIDivisorSubpower -/
section
open Finset
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
theorem divisors_card_rpow_subpower {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ)^A ≤ C*(n : ℝ)^ε := by
  simpa only [fouvryTau_two] using fouvryTau_rpow_subpower 2 hA hε
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelResidual -/
section
noncomputable section
open Finset _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik
open scoped BigOperators Classical
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
theorem real_card_le_of_pos_le (S : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ b) : (S.card : ℝ) ≤ b := by
  have hSub : S ⊆ Icc 1 ⌊b⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(h n hn).1, Nat.le_floor (h n hn).2⟩
  have hc : (S.card : ℝ) ≤ (⌊b⌋₊ : ℕ) := by
    exact_mod_cast (card_le_card hSub).trans_eq (by simp [Nat.card_Icc])
  exact hc.trans (Nat.floor_le hb)
end H1LowTail
end
end
/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open _root_.HBLayer11.TypeIIIRawMoment.AnalyticNumberTheory.Mertens
open _root_.HBLayer11.TypeIIIRawMoment.H1Transfer.TwoDivisor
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
open _root_.HBLayer11.TypeIIIRawMoment.AnalyticNumberTheory.Mertens
open _root_.HBLayer11.TypeIIIRawMoment.H1Transfer.TwoDivisor
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
private def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBLabelReturn -/
section
noncomputable section
open Finset
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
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
/- H1BTypeIIFullLevelZeroSquare -/
section
noncomputable section
open Filter Finset _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
open Finset Filter _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.TwinH2 _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Iwaniec _root_.HBLayer11.TypeIIIRawMoment.H1Transfer
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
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
open Finset Filter _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.TwinH2 _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Iwaniec _root_.HBLayer11.TypeIIIRawMoment.H1Transfer
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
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
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1AWu _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.TwinH2
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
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
/- H1BTypeIIFullLevelWuShortProgression -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Tail.TypeIII
theorem shortProgression_card_le {q N : ℕ} (hq : 0 < q) (a : ZMod q) (T : Finset ℕ)
    (hT : T ⊆ Ioc 0 N) :
    ((T.filter (fun n : ℕ => a = (n : ZMod q))).card : ℝ) ≤ (N : ℝ)/q+1 := by
  have hCard : (T.filter (fun n : ℕ => a = (n : ZMod q))).card ≤ (range (N/q+1)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp (hT (mem_filter.mp hn).1)).2))
    · intro n hn m hm h
      change n/q = m/q at h
      have hEq := (ZMod.natCast_eq_natCast_iff' n m q).mp ((mem_filter.mp hn).2.symm.trans (mem_filter.mp hm).2)
      calc
        _ = n%q+q*(n/q) := (Nat.mod_add_div n q).symm
        _ = m%q+q*(m/q) := by rw [hEq,h]
        _ = _ := Nat.mod_add_div m q
  rw [card_range] at hCard
  calc
    _ ≤ ((N/q+1 : ℕ) : ℝ) := Nat.cast_le.mpr hCard
    _ ≤ _ := by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add Nat.cast_div_le le_rfl
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortZeroGcd -/
section
noncomputable section
open Finset
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass
open scoped Classical
namespace H1Tail.TypeIII
theorem wuShort_progression_modEq_card_le {q N : ℕ} (hq : 0 < q) (u : ℕ) (T : Finset ℕ)
    (hT : T ⊆ Ioc 0 N) :
    ((T.filter (fun v => Nat.ModEq q u v)).card : ℝ) ≤ (N : ℝ)/q+1 := by
  have hf : (T.filter (fun v => Nat.ModEq q u v)) = T.filter (fun v : ℕ => (u : ZMod q) = (v : ZMod q)) := by
    ext v
    rw [mem_filter,mem_filter]
    exact and_congr_right (fun _ => (ZMod.natCast_eq_natCast_iff' u v q).symm)
  rw [hf]
  exact shortProgression_card_le hq (u : ZMod q) T hT
theorem wuShort_multiples_card_le {d B : ℕ} (_hd : 0 < d) (T : Finset ℕ) (hT : T ⊆ Ioc 0 B) :
    ((T.filter (fun n => d ∣ n)).card : ℝ) ≤ (B : ℝ)/d := by
  have hCard : (T.filter (fun n => d ∣ n)).card ≤ (Ioc 0 (B/d)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/d)
    · intro n hn
      obtain ⟨hTn,hD⟩ := mem_filter.mp hn
      obtain ⟨hn₀,hnB⟩ := mem_Ioc.mp (hT hTn)
      refine mem_Ioc.mpr ⟨?_,Nat.div_le_div_right hnB⟩
      by_contra! h
      have he := Nat.div_mul_cancel hD
      rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
      omega
    · intro n hn m hm he
      change n/d = m/d at he
      calc
        n = (n/d)*d := (Nat.div_mul_cancel (mem_filter.mp hn).2).symm
        _ = m := by rw [he,Nat.div_mul_cancel (mem_filter.mp hm).2]
  have hNat : (Ioc 0 (B/d)).card = B/d := by simp
  rw [hNat] at hCard
  exact (Nat.cast_le.mpr hCard).trans Nat.cast_div_le
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortCRT -/
section
noncomputable section
open Finset
open scoped FourierTransform BigOperators Classical
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik
namespace H1Tail.TypeIII
theorem wuShort_negTwoResidue_spec : ∀ {d1 d2 n1 n2 : ℕ} (hc : crtCompatible d1 d2 n1 n2) (m : ℤ), (Int.ModEq d1 (m*n1) (-2) ∧ Int.ModEq d2 (m*n2) (-2)) ↔
      Int.ModEq (d1.lcm d2) m (-TwinH2.Linnik.productCRTResidue d1 d2 n1 n2) := @HBShortPeriod.H1Tail.TypeIII.wuShort_negTwoResidue_spec
private def wuShort_negTwoFrequency (M : ℝ) (d1 d2 n1 n2 : ℕ) (h : ℤ) : ℂ :=
  if crtCompatible d1 d2 n1 n2 then
    dyadicCutoffPoissonRemainder (M/(d1.lcm d2))
      (-(TwinH2.Linnik.productCRTResidue d1 d2 n1 n2 : ℝ)/(d1.lcm d2)) h
  else 0
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortFourier -/
section
noncomputable section
open Finset _root_.HBLayer11.TypeIIIRawMoment.TwinH2.MaynardW4
open _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik (crtCompatible dyadicFourier_smallPhase_separated)
open scoped Classical FourierTransform
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
theorem wuShort_negTwoFrequency_eq_original {d₁ d₂ n₁ n₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (M : ℝ) (h : ℤ) :
    wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h =
      if WCompatible d₁ d₂ n₁ n₂ then wPoissonFrequency M (-2) d₁ d₂ n₁ n₂ h else 0 := by
  by_cases hc : WCompatible d₁ d₂ n₁ n₂
  · have hc' : crtCompatible d₁ d₂ n₁ n₂ := hc
    let b := productCRTResidue d₁ d₂ n₁ n₂ (-2)
    have hb := productCRTResidue_spec (-2) hc
    have hPhase := wPhase_circle_eq_of_modEq
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne'))
      ((wuShort_negTwoResidue_spec hc' b).mp ⟨hb.1, hb.2.1⟩)
    simp only [wuShort_negTwoFrequency, wPoissonFrequency, if_pos hc, if_pos hc',
      dyadicCutoffPoissonRemainder, Int.cast_neg] at *
    rw [← hPhase]
  · have hc' : ¬ crtCompatible d₁ d₂ n₁ n₂ := hc
    simp only [wuShort_negTwoFrequency, if_neg hc, if_neg hc']
theorem wuShort_negTwoFrequency_truncation (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {M : ℝ}, 0 < M → ∀ {d₁ d₂ : ℕ}, 0 < d₁ → 0 < d₂ →
      ∀ (n₁ n₂ H : ℕ),
      ‖(∑' h : ℤ, wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h) -
        (∑ h ∈ Icc (-(H : ℤ)) H, wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h)‖ ≤
        C/(1+(M/(d₁.lcm d₂ : ℝ))*H)^k := by
  obtain ⟨C, hC, hBound⟩ := dyadicPoissonTail_uniform k
  refine ⟨C, hC, ?_⟩
  intro M hM d₁ d₂ hd₁ hd₂ n₁ n₂ H
  have ht : 0 < M/(d₁.lcm d₂ : ℝ) :=
    div_pos hM (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne')))
  by_cases hc : crtCompatible d₁ d₂ n₁ n₂
  · simp only [wuShort_negTwoFrequency, if_pos hc]
    rw [dyadicPoissonRemainder_eq_truncation ht, add_sub_cancel_left]
    exact (hBound _ ht _ H).2
  · simp only [wuShort_negTwoFrequency, if_neg hc, tsum_zero, sum_const_zero, sub_zero, norm_zero]
    positivity
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortEnergy -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Tail.TypeIII
open _root_.HBLayer11.TypeIIIRawMoment.TwinH2.BFISection8
private def shortSignedRange (N : ℕ) : Finset ℤ := (Icc (-(N : ℤ)) (N : ℤ)).erase 0
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelWuShortCrtTail -/
section
noncomputable section
open Filter Finset Real
open _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik (crtCompatible dyadic_nonzero_short_period)
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.TypeIII
theorem wuShort_negTwoFrequency_short_period (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {M : ℝ}, 0 < M → ∀ {d₁ d₂ : ℕ}, 0 < d₁ → 0 < d₂ →
      ∀ (n₁ n₂ : ℕ), ‖∑' h : ℤ, wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h‖ ≤
        C/(1+M/(d₁.lcm d₂ : ℝ))^k := by
  obtain ⟨C,hC,hBound⟩ := dyadic_nonzero_short_period k
  refine ⟨C,hC,?_⟩
  intro M hM d₁ d₂ hd₁ hd₂ n₁ n₂
  have ht : 0 < M/(d₁.lcm d₂ : ℝ) :=
    div_pos hM (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne')))
  by_cases hc : crtCompatible d₁ d₂ n₁ n₂
  · simp only [wuShort_negTwoFrequency, if_pos hc]
    exact hBound _ ht _
  · simp only [wuShort_negTwoFrequency, if_neg hc, tsum_zero,norm_zero]
    positivity
theorem wuShort_negTwoFrequency_power_tail (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ {M T Z J : ℝ}, 0 < M → 0 < T → 0 < Z → 0 < J →
      ∀ {d₁ d₂ : ℕ}, 0 < d₁ → 0 < d₂ → (d₁.lcm d₂ : ℝ) ≤ T*M → T*Z ≤ J →
      ∀ (n₁ n₂ : ℕ),
      ‖(∑' h : ℤ, wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h) -
        (∑ h ∈ shortSignedRange ⌊J⌋₊, wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h)‖ ≤ C/Z^k := by
  obtain ⟨C,hC,hTail⟩ := wuShort_negTwoFrequency_truncation k
  obtain ⟨D,hD,hShort⟩ := wuShort_negTwoFrequency_short_period k
  refine ⟨C*2^k+D,by positivity,?_⟩
  intro M T Z J hM hT hZ hJ d₁ d₂ hd₁ hd₂ hL hScale n₁ n₂
  let t := M/(d₁.lcm d₂ : ℝ)
  have hL₀ : 0 < (d₁.lcm d₂ : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁.ne' hd₂.ne'))
  have ht : 0 < t := div_pos hM hL₀
  have htInv : 1/T ≤ t := (div_le_div_iff₀ hT hL₀).mpr (by simpa only [one_mul,mul_one,mul_comm] using hL)
  have hzero : wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ 0 = 0 := by
    by_cases hc : crtCompatible d₁ d₂ n₁ n₂ <;> simp [wuShort_negTwoFrequency,hc,dyadicCutoffPoissonRemainder]
  have hSum : (∑ h ∈ shortSignedRange ⌊J⌋₊, wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h) =
      ∑ h ∈ Icc (-(⌊J⌋₊ : ℤ)) (⌊J⌋₊ : ℤ), wuShort_negTwoFrequency M d₁ d₂ n₁ n₂ h := by
    unfold shortSignedRange
    exact sum_subset (erase_subset _ _) fun h hm hh => by
      have hz : h = 0 := by by_contra hn; exact hh (mem_erase.mpr ⟨hn,hm⟩)
      rw [hz,hzero]
  by_cases hJ₁ : 1 ≤ J
  · have hFloor : J/2 ≤ (⌊J⌋₊ : ℝ) := by
      have hF₁ : (1:ℝ) ≤ ⌊J⌋₊ := by exact_mod_cast (Nat.le_floor (by simpa using hJ₁) : 1 ≤ ⌊J⌋₊)
      have hNext := Nat.lt_floor_add_one J
      linarith only [hF₁,hNext]
    have hb : Z/2 ≤ t*(⌊J⌋₊ : ℝ) := calc
      _ ≤ (1/T)*(J/2) := by
        have hh := (le_div_iff₀ hT).mpr (show Z*T ≤ J by linarith only [hScale,mul_comm T Z])
        linarith only [hh,show (1/T)*(J/2) = (J/T)/2 by ring]
      _ ≤ _ := mul_le_mul htInv hFloor (by positivity) ht.le
    rw [hSum]
    apply (hTail hM hd₁ hd₂ n₁ n₂ ⌊J⌋₊).trans
    change C/(1+t*(⌊J⌋₊ : ℝ))^k ≤ _
    have he : C/(Z/2)^k = C*2^k/Z^k := by rw [div_pow,div_div_eq_mul_div]
    calc
      _ ≤ C/(Z/2)^k := div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith only [hb]) k)
      _ = _ := he
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)
  · have hFloor : ⌊J⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hJ₁)
    have hb : Z ≤ t := ((le_div_iff₀ hT).mpr
      (show Z*T ≤ 1 by rw [mul_comm]; exact hScale.trans (lt_of_not_ge hJ₁).le)).trans
        (by simpa only [one_div] using htInv)
    rw [hSum,hFloor]
    simp only [Nat.cast_zero,neg_zero,Icc_self,sum_singleton,hzero,sub_zero]
    apply (hShort hM hd₁ hd₂ n₁ n₂).trans
    change D/(1+t)^k ≤ _
    calc
      _ ≤ D/Z^k := div_le_div_of_nonneg_left hD.le (by positivity)
        (pow_le_pow_left₀ hZ.le (by linarith only [hb]) k)
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
end H1Tail.TypeIII
end
end
/- H1WuDyad -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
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
/- H1WuMerged -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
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
end H1Tail.Flow.PrimeBox
end
end
/- H1WuLongRange -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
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
variable {A : Band} {x ν : ℝ} {i k : ℕ}
theorem Active.exponents (ha : Active A x i k ν) (hx : 1 < x) :
    let t := wuTailBoxExponent x (2^i)
    let r := exponent x k
    1/3+κ/2 < t ∧ t ≤ 2/5 ∧ 49/1000 < r ∧ r ≤ (2-4*t)/3-κ ∧
      19*κ/20 ≤ ν ∧ ν ≤ 101/1000 ∧ 1-κ < 2*(t+r)+ν ∧ t+r ≤ 5/9 := by
  intro t r
  obtain ⟨q,hq⟩ := ha.prime
  obtain ⟨u,hu⟩ := ha.residual
  have ht : t ≤ 2/5 := (wuTailBoxExponent_mem x (2^i)).2
  have hν₀ := ha.lower
  have hν : ν ≤ (3*t-1)/2+κ/10 := ha.upper
  have hL : 1-κ < 2*(t+r)+ν := ha.large
  have htr : t+r ≤ (2-t)/3-κ := (level_bound hx hq hu).2.1
  refine ⟨?_,ht,?_,?_,hν₀,?_,hL,(level_bound hx hq hu).2.2⟩
  all_goals unfold κ at *; linarith only [ht,hν₀,hν,hL,htr]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuRareRows -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def rare (F : ℝ) (d e u v : ℕ) : Prop :=
  F < (d.gcd e : ℝ) ∨ F < (u.gcd v : ℝ)
private def excluded (F : ℝ) (d u v : ℕ) : Prop :=
  (∃ a ∈ d.divisors, F < (a : ℝ) ∧ Nat.ModEq a u v) ∨
  (∃ a ∈ u.divisors, F < (a : ℝ) ∧ a ∣ v)
theorem rare_excluded {F : ℝ} {d e u v : ℕ} (hd : 0 < d) (hu : 0 < u)
    (hc : WCompatible d e u v) (h : rare F d e u v) : excluded F d u v := by
  rcases h with h | h
  · exact Or.inl ⟨_,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d e,hd.ne'⟩,h,hc.2.2⟩
  exact Or.inr ⟨_,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left u v,hu.ne'⟩,h,Nat.gcd_dvd_right u v⟩
theorem excluded_count {F K : ℝ} (hF : 0 < F) {P : Finset ℕ} {N d u : ℕ}
    (hP : P ⊆ Ioc 0 N) (hd : (d.divisors.card : ℝ) ≤ K) (hu : (u.divisors.card : ℝ) ≤ K) :
    ((P.filter (excluded F d u)).card : ℝ) ≤ 2*K*((N : ℝ)/F+1) := by
  let U := d.divisors.filter fun a : ℕ => F < (a : ℝ)
  let V := u.divisors.filter fun a : ℕ => F < (a : ℝ)
  let A := fun a => P.filter fun v => Nat.ModEq a u v
  let B := fun a => P.filter fun v => a ∣ v
  have hs : P.filter (excluded F d u) ⊆ U.biUnion A ∪ V.biUnion B := by
    intro v hv
    obtain ⟨hv,h⟩ := mem_filter.mp hv
    rcases h with ⟨a,ha,hF',hm⟩|⟨a,ha,hF',hm⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hF'⟩,mem_filter.mpr ⟨hv,hm⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,hF'⟩,mem_filter.mpr ⟨hv,hm⟩⟩)
  have hc (S : Finset ℕ) (f : ℕ → Finset ℕ) (hS : (S.card : ℝ) ≤ K)
      (hf : ∀ a ∈ S, ((f a).card : ℝ) ≤ (N : ℝ)/F+1) :
      ((S.biUnion f).card : ℝ) ≤ K*((N : ℝ)/F+1) := by
    refine (Nat.cast_le.mpr (card_biUnion_le (s := S) (t := f))).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum hf).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hA : ((U.biUnion A).card : ℝ) ≤ K*((N : ℝ)/F+1) := by
    refine hc U A ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hd) ?_
    intro a ha
    have h := (mem_filter.mp ha).2
    exact (wuShort_progression_modEq_card_le (Nat.cast_pos.mp (hF.trans h)) u P hP).trans
      (add_le_add_left (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hF h.le) _)
  have hB : ((V.biUnion B).card : ℝ) ≤ K*((N : ℝ)/F+1) := by
    refine hc V B ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hu) ?_
    intro a ha
    have h := (mem_filter.mp ha).2
    exact (wuShort_multiples_card_le (Nat.cast_pos.mp (hF.trans h)) P hP).trans
      ((div_le_div_of_nonneg_left (Nat.cast_nonneg N) hF h.le).trans (le_add_of_nonneg_right zero_le_one))
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hA hB).trans_eq (by ring)
theorem lcm_row {Y : ℝ} (hY : 0 < Y) {D : Finset ℕ} {d : ℕ}
    (hD : ∀ e ∈ D, Y ≤ (e : ℝ) ∧ (e : ℝ) ≤ 4*Y) (hd : d ∈ D) :
    ∑ e ∈ D, ((d.lcm e : ℝ))⁻¹ ≤ 4*(d.divisors.card : ℝ)/Y := by
  have hd₀ := Nat.cast_pos.mp (hY.trans_le (hD d hd).1)
  let V := fun a => D.filter (fun e => d.gcd e = a)
  have hmap (e : ℕ) (_ : e ∈ D) : d.gcd e ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd₀.ne'⟩
  have hsub : D ⊆ Ioc 0 ⌊4*Y⌋₊ := fun e he => mem_Ioc.mpr
    ⟨Nat.cast_pos.mp (hY.trans_le (hD e he).1),Nat.le_floor (hD e he).2⟩
  have hs (a : ℕ) (ha : a ∈ d.divisors) : ∑ e ∈ V a, ((d.lcm e : ℝ))⁻¹ ≤ 4/Y := by
    have ha₀ := Nat.pos_of_mem_divisors ha
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha₀
    have hcard : ((V a).card : ℝ) ≤ 4*Y/a := by
      have hi : V a ⊆ D.filter (fun e => a ∣ e) := by
        intro e he
        obtain ⟨he,heq⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨he,heq ▸ Nat.gcd_dvd_right d e⟩
      exact (Nat.cast_le.mpr (card_le_card hi)).trans ((wuShort_multiples_card_le ha₀ D hsub).trans
        (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) ha'.le))
    have hterm (e : ℕ) (he : e ∈ V a) : ((d.lcm e : ℝ))⁻¹ ≤ a/Y^2 := by
      obtain ⟨he,heq⟩ := mem_filter.mp he
      have he₀ := Nat.cast_pos.mp (hY.trans_le (hD e he).1)
      have hpos : 0 < (d.lcm e : ℝ) := Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₀.ne' he₀.ne'))
      have he' : (a : ℝ)*(d.lcm e : ℝ) = (d : ℝ)*e := by
        rw [← heq]
        exact_mod_cast Nat.gcd_mul_lcm d e
      rw [inv_eq_one_div,div_le_div_iff₀ hpos (by positivity),one_mul,he',sq]
      exact mul_le_mul (hD d hd).1 (hD e he).1 hY.le (by positivity)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (a : ℝ)/Y^2)).trans_eq
      (by field_simp)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum hs).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring
end H1Tail.Flow.PrimeBox
end
end
/- H1WuRareMass -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def total (D P : Finset ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ P, ∑ v ∈ P, w d e u v
private def packet (D P : Finset ℕ) (F : ℝ) (w : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  ∑ u ∈ P, ∑ d ∈ D, ∑ v ∈ P.filter (excluded F d u), ∑ e ∈ D, w d e u v
private def hit (m d e u v : ℕ) : ℝ :=
  if d ∣ m*u+2 ∧ e ∣ m*v+2 then 1 else 0
theorem packet_eq (D P : Finset ℕ) (F : ℝ) (w : ℕ → ℕ → ℕ → ℕ → ℝ) :
    packet D P F w = total D P (fun d e u v => if excluded F d u v then w d e u v else 0) := by
  unfold packet total
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm (s := D)]
  apply sum_congr rfl
  intro u hu
  rw [sum_filter,sum_comm (s := D)]
  exact sum_congr rfl fun v _ => by by_cases h : excluded F d u v <;> simp [h]
variable {D P : Finset ℕ} {F Y K : ℝ} {N : ℕ}
theorem packet_hit (hF : 0 < F) (hK : 0 ≤ K) (hP : P ⊆ Ioc 0 N)
    (hd : ∀ d ∈ D, (d.divisors.card : ℝ) ≤ K)
    (hu : ∀ u ∈ P, (u.divisors.card : ℝ) ≤ K) (m : ℕ)
    (hτ : ∀ u ∈ P, ((m*u+2).divisors.card : ℝ) ≤ K) :
    packet D P F (hit m) ≤ (P.card : ℝ)*K*(2*K*((N : ℝ)/F+1))*K := by
  let E := 2*K*((N : ℝ)/F+1)
  have hE : 0 ≤ E := by unfold E; positivity
  have hc (v : ℕ) (hv : v ∈ P) : ((D.filter (fun e => e ∣ m*v+2)).card : ℝ) ≤ K := by
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hτ v hv)
    exact fun e he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,by omega⟩
  have hrow (u : ℕ) (hu' : u ∈ P) :
      (∑ d ∈ D, ∑ v ∈ P.filter (excluded F d u), ∑ e ∈ D, hit m d e u v) ≤ K*(E*K) := by
    let G := fun d => ∑ v ∈ P.filter (excluded F d u), ∑ e ∈ D, hit m d e u v
    have heq : (∑ d ∈ D, G d) = ∑ d ∈ D.filter (fun d => d ∣ m*u+2), G d := by
      symm
      apply sum_subset (filter_subset _ _)
      intro d hh hn
      have hno : ¬d ∣ m*u+2 := fun hy => hn (mem_filter.mpr ⟨hh,hy⟩)
      simp [G,hit,hno]
    rw [heq]
    have hle (d : ℕ) (h : d ∈ D.filter (fun d => d ∣ m*u+2)) : G d ≤ E*K := by
      obtain ⟨h,hdv⟩ := mem_filter.mp h
      have hsub (v : ℕ) (hv : v ∈ P.filter (excluded F d u)) : ∑ e ∈ D, hit m d e u v ≤ K := by
        simpa only [hit,hdv,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using
          (show (∑ e ∈ D, if e ∣ m*v+2 then (1 : ℝ) else 0) ≤ K by
            rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; exact hc v (mem_filter.mp hv).1)
      refine (sum_le_sum hsub).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (excluded_count hF hP (hd d h) (hu u hu')) hK
    refine (sum_le_sum hle).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc u hu') (by positivity)
  refine (sum_le_sum hrow).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  unfold E
  ring
theorem packet_density (hF : 0 < F) (hK : 0 ≤ K) (hP : P ⊆ Ioc 0 N)
    (hd : ∀ d ∈ D, (d.divisors.card : ℝ) ≤ K)
    (hu : ∀ u ∈ P, (u.divisors.card : ℝ) ≤ K)
    (hY : 0 < Y) (hD : ∀ d ∈ D, Y ≤ (d : ℝ) ∧ (d : ℝ) ≤ 4*Y) :
    packet D P F (fun d e _ _ => (d.lcm e : ℝ)⁻¹) ≤
      (P.card : ℝ)*(2*K*((N : ℝ)/F+1))*(16*K) := by
  let E := 2*K*((N : ℝ)/F+1)
  have hE : 0 ≤ E := by unfold E; positivity
  have hc : (D.card : ℝ) ≤ 4*Y := real_card_le_of_pos_le D (by positivity) fun d h =>
    ⟨Nat.cast_pos.mp (hY.trans_le (hD d h).1),(hD d h).2⟩
  unfold packet
  have hrow (u : ℕ) (h : u ∈ P) (d : ℕ) (h' : d ∈ D) :
      (∑ _v ∈ P.filter (excluded F d u), ∑ e ∈ D, ((d.lcm e : ℝ))⁻¹) ≤ E*(4*K/Y) := by
    rw [sum_const,nsmul_eq_mul]
    have h1 : (∑ e ∈ D, ((d.lcm e : ℝ))⁻¹) ≤ 4*K/Y :=
      (lcm_row hY hD h').trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd d h') (by norm_num)) hY.le)
    exact mul_le_mul (excluded_count hF hP (hd d h') (hu u h)) h1
      (sum_nonneg fun e _ => by positivity) hE
  refine (sum_le_sum (fun u h => sum_le_sum (hrow u h))).trans ?_
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ E*(4*K/Y))) (Nat.cast_nonneg _)).trans_eq ?_
  unfold E
  field_simp
  <;> ring
end H1Tail.Flow.PrimeBox
end
end
/- H1WuRarePoisson -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def oscillation (M : ℝ) (d e u v : ℕ) : ℝ :=
  (∑' h : ℤ, wPoissonFrequency M (-2) d e u v h).re
private def bad (M F : ℝ) (d e u v : ℕ) : ℝ :=
  if rare F d e u v ∧ WCompatible d e u v then |oscillation M d e u v| else 0
theorem shift_iff (D m n : ℕ) :
    Int.ModEq (D : ℤ) ((m : ℤ)*n) (-2) ↔ D ∣ m*n+2 := by
  have he : (m : ℤ)*n - -2 = ((m*n+2 : ℕ) : ℤ) := by push_cast; ring
  constructor
  · intro h
    have hd := Int.modEq_iff_dvd.mp h.symm
    rw [he] at hd
    exact_mod_cast hd
  · intro h
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [he]
    exact_mod_cast h
theorem oscillation_bound {M : ℝ} (hM : 0 < M) {d e u v : ℕ}
    (hd : 0 < d) (he : 0 < e) (hc : WCompatible d e u v) :
    |oscillation M d e u v| ≤ (∑ m ∈ dyadicCutoffNatSupport M, hit m d e u v) +
      |M*dyadicCutoffMass| * (d.lcm e : ℝ)⁻¹ := by
  have hP := productProgressionWeight_eq_main_add_fourier hM (-2) hd.ne' he.ne' hc
  let w := fun m : ℕ => scaledDyadicCutoff M m
  let P := productProgressionWeight (dyadicCutoffNatSupport M) w (-2) d e u v
  have hEq : oscillation M d e u v = P-(M*dyadicCutoffMass)*(d.lcm e : ℝ)⁻¹ := by
    unfold oscillation
    change P = _ at hP
    rw [hP,div_eq_mul_inv]
    ring
  have hcount : |P| ≤ ∑ m ∈ dyadicCutoffNatSupport M, hit m d e u v := by
    unfold P productProgressionWeight
    simp only [shift_iff]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro m _
    unfold hit
    split_ifs
    · exact (abs_of_nonneg (scaledDyadicCutoff_nonneg M m)).trans_le (scaledDyadicCutoff_le_one M m)
    norm_num
  rw [hEq]
  refine (abs_sub _ _).trans (add_le_add hcount ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d.lcm e : ℝ)⁻¹)]
theorem packet_split (D P T : Finset ℕ) (F c : ℝ) :
    packet D P F (fun d e u v => (∑ m ∈ T, hit m d e u v) + c*(d.lcm e : ℝ)⁻¹) =
    (∑ m ∈ T, packet D P F (hit m)) + c*packet D P F (fun d e _ _ => (d.lcm e : ℝ)⁻¹) := by
  simp only [packet,sum_add_distrib,mul_sum]
  congr 1
  symm
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_comm
theorem total_bad {M F K Y : ℝ} {N : ℕ} {D P : Finset ℕ} (hM : 1 ≤ M)
    (hF : 0 < F) (hK : 1 ≤ K) (hY : 0 < Y)
    (hD : ∀ d ∈ D, Y ≤ (d : ℝ) ∧ (d : ℝ) ≤ 4*Y)
    (hP : P ⊆ Ioc 0 N) (hd : ∀ d ∈ D, (d.divisors.card : ℝ) ≤ K)
    (hu : ∀ u ∈ P, (u.divisors.card : ℝ) ≤ K)
    (hτ : ∀ m ∈ dyadicCutoffNatSupport M, ∀ u ∈ P, ((m*u+2).divisors.card : ℝ) ≤ K) :
    total D P (bad M F) ≤
      (10+32*|dyadicCutoffMass|)*M*P.card*K^3*((N : ℝ)/F+1) := by
  let T := dyadicCutoffNatSupport M
  let B := fun d e u v => (∑ m ∈ T, hit m d e u v) + |M*dyadicCutoffMass| * (d.lcm e : ℝ)⁻¹
  have hM₀ := zero_lt_one.trans_le hM
  have hK₀ := zero_lt_one.trans_le hK
  have hT : (T.card : ℝ) ≤ 5*M := by
    simp only [T,dyadicCutoffNatSupport,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 3*M)]
  have hle : total D P (bad M F) ≤ packet D P F B := by
    rw [packet_eq,total,total]
    refine sum_le_sum fun d hD₁ => sum_le_sum fun e hD₂ => sum_le_sum fun u hU =>
      sum_le_sum fun v _ => ?_
    have hd₀ := Nat.cast_pos.mp (hY.trans_le (hD d hD₁).1)
    have he₀ := Nat.cast_pos.mp (hY.trans_le (hD e hD₂).1)
    by_cases hb : rare F d e u v ∧ WCompatible d e u v
    · rw [bad,if_pos hb,if_pos (rare_excluded hd₀ (mem_Ioc.mp (hP hU)).1 hb.2 hb.1)]
      exact oscillation_bound hM₀ hd₀ he₀ hb.2
    rw [bad,if_neg hb]
    split
    · exact add_nonneg (sum_nonneg fun m _ => by unfold hit; split <;> norm_num) (by positivity)
    · exact le_rfl
  refine hle.trans ?_
  unfold B
  rw [packet_split]
  have hm := sum_le_sum (fun m hm => packet_hit hF hK₀.le hP hd hu m (hτ m hm))
  rw [sum_const,nsmul_eq_mul] at hm
  have hm' := hm.trans (mul_le_mul_of_nonneg_right hT (by positivity))
  have hz := mul_le_mul_of_nonneg_left (packet_density hF hK₀.le hP hd hu hY hD)
    (abs_nonneg (M*dyadicCutoffMass))
  refine (add_le_add hm' hz).trans ?_
  rw [abs_mul,abs_of_pos hM₀]
  have hk : K^2 ≤ K^3 := pow_le_pow_right₀ hK (by decide)
  have he := mul_le_mul_of_nonneg_left hk (by positivity :
    0 ≤ 32*|dyadicCutoffMass| * M*(P.card : ℝ)*((N : ℝ)/F+1))
  linarith only [he]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuRareSaving -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def ρ : ℝ := κ/10000
private def limitG (x : ℝ) := x^(4*ρ)
private def rareCost : ℝ := 6*(10+32*|dyadicCutoffMass|)
theorem ρ_pos : 0 < ρ := by norm_num [ρ,κ]
theorem rareCost_pos : 0 < rareCost := by unfold rareCost; positivity
theorem divisor_uniform :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x^2 →
      (n.divisors.card : ℝ) ≤ x^ρ := by
  have hρ := ρ_pos
  obtain ⟨C,hC,hτ⟩ := divisors_card_rpow_subpower (show (0:ℝ) < 1 by norm_num)
    (show 0 < ρ/4 by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),(tendsto_rpow_atTop
    (show 0 < ρ/2 by positivity)).eventually_ge_atTop C] with x hx hc
  intro n hn hn'
  have hx₀ := zero_lt_one.trans hx
  have h := hτ n hn
  rw [rpow_one] at h
  refine h.trans ((mul_le_mul hc (rpow_le_rpow (Nat.cast_nonneg n) hn'
    (by positivity : 0 ≤ ρ/4)) (by positivity) (by positivity)).trans_eq ?_)
  rw [← rpow_two,← rpow_mul hx₀.le,← rpow_add hx₀]
  congr 1
  ring
theorem product_cap {x ν : ℝ} (hx : 10 ≤ x) (hν : ν ≤ 1/8)
    {m u : ℕ} (hm : m ∈ dyadicCutoffNatSupport (x^(1-ν)))
    (hu : u ∈ squared x ν) : ((m*u+2 : ℕ) : ℝ) ≤ x^2 := by
  have hx₀ : 0 < x := by linarith
  have hM := one_le_rpow (by linarith : 1 ≤ x) (by linarith : 0 ≤ 1-ν)
  have hu' : (u : ℝ) ≤ 2*x^ν := (mem_filter.mp (mem_filter.mp hu).1).2.2.1
  have hm' : (m : ℝ) ≤ 4*x^(1-ν) :=
    (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (by
      linarith only [hM,Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*x^(1-ν))])
  push_cast
  calc
    _ ≤ 4*x^(1-ν)*(2*x^ν)+2 := by gcongr
    _ = 8*x+2 := by
      rw [show 4*x^(1-ν)*(2*x^ν) = 8*(x^(1-ν)*x^ν) by ring,
        ← rpow_add hx₀,sub_add_cancel,rpow_one]
    _ ≤ _ := by nlinarith
theorem short_sub (x ν : ℝ) : squared x ν ⊆ Ioc 0 ⌊2*x^ν⌋₊ := by
  intro u hu
  exact mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp (mem_filter.mp hu).1).1)
theorem short_card {x : ℝ} (hx : 0 ≤ x) (ν : ℝ) :
    ((squared x ν).card : ℝ) ≤ 2*x^ν := by
  have h := card_le_card (short_sub x ν)
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
theorem bad_power :
    ∀ᶠ x : ℝ in atTop, ∀ ν v : ℝ, 19*κ/20 ≤ ν → ν ≤ 1/8 → v ≤ 5/9 →
    ∀ D : Finset ℕ, (∀ d ∈ D, x^v ≤ (d : ℝ) ∧ (d : ℝ) ≤ 4*x^v) →
    total D (squared x ν) (bad (x^(1-ν)) (limitG x)) ≤ rareCost*x^(1+ν-ρ) := by
  filter_upwards [divisor_uniform,eventually_ge_atTop (10:ℝ)] with x hτ hx
  intro ν v hν₀ hν hv D hD
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_lt_one.trans_le hx₁
  have hρ := ρ_pos
  have hK := one_le_rpow hx₁ hρ.le
  have hF : 0 < limitG x := rpow_pos_of_pos hx₀ _
  have hFN : limitG x ≤ x^ν := rpow_le_rpow_of_exponent_le hx₁
    (by unfold ρ; linarith only [hν₀,κ_pos])
  have hcap (t : ℝ) (ht : t ≤ 1) : 4*x^t ≤ x^2 := by
    have h : x^t ≤ x := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁ ht
    nlinarith only [hx,h]
  have hτD (d : ℕ) (hd : d ∈ D) : (d.divisors.card : ℝ) ≤ x^ρ :=
    hτ d (Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hD d hd).1))
      ((hD d hd).2.trans (hcap v (by linarith)))
  have hτP (u : ℕ) (hu : u ∈ squared x ν) : (u.divisors.card : ℝ) ≤ x^ρ := by
    have h := mem_Ioc.mp (short_sub x ν hu)
    refine hτ u h.1 ((Nat.cast_le.mpr h.2).trans ((Nat.floor_le (by positivity)).trans ?_))
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (by positivity)).trans
      (hcap ν (by linarith))
  have h0 := total_bad (one_le_rpow hx₁ (by linarith : 0 ≤ 1-ν)) hF hK
    (rpow_pos_of_pos hx₀ v) hD (short_sub x ν) hτD hτP
    (fun m hm u hu => hτ _ (by omega) (product_cap hx hν hm hu))
  have hb : (⌊2*x^ν⌋₊ : ℝ)/limitG x + 1 ≤ 3*x^ν/limitG x := by
    rw [div_add_one hF.ne',div_le_div_iff_of_pos_right hF]
    linarith only [hFN,Nat.floor_le (by positivity : 0 ≤ 2*x^ν)]
  refine h0.trans ?_
  calc
    _ ≤ (10+32*|dyadicCutoffMass|)*x^(1-ν)*(2*x^ν)*(x^ρ)^3*(3*x^ν/limitG x) := by
      have hc := short_card hx₀.le ν
      gcongr
    _ = _ := by
      unfold limitG rareCost
      have he : x^(1-ν)*x^ν*(x^ρ)^3*x^ν/x^(4*ρ) = x^(1+ν-ρ) := by
        rw [← rpow_mul_natCast hx₀.le,← rpow_add hx₀,← rpow_add hx₀,← rpow_add hx₀,
          ← rpow_sub hx₀]
        congr 1
        push_cast
        ring
      rw [← he]
      ring
end H1Tail.Flow.PrimeBox
end
end
/- H1WuFiniteModes -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def window (x M : ℝ) (d e : ℕ) :=
  shortSignedRange ⌊((d.lcm e : ℝ)/M)*x^ρ⌋₊
private def partialMode (x M : ℝ) (d e u v : ℕ) : ℝ :=
  (∑ h ∈ window x M d e, wPoissonFrequency M (-2) d e u v h).re
private def regular (x : ℝ) (d e u v : ℕ) : Prop :=
  WCompatible d e u v ∧ ¬rare (limitG x) d e u v
private def finiteModes (x M : ℝ) (P D : Finset ℕ) (β c : ℕ → ℝ) : ℝ :=
  total D P (fun d e u v => if regular x d e u v then
    c d*c e*β u*β v*partialMode x M d e u v else 0)
theorem truncation :
    ∃ C > (0 : ℝ), ∀ {x M : ℝ}, 1 ≤ x → 0 < M →
    ∀ {d e u v : ℕ}, 0 < d → 0 < e → WCompatible d e u v →
    |oscillation M d e u v-partialMode x M d e u v| ≤ C/x^6 := by
  have hρ := ρ_pos
  obtain ⟨k,hk⟩ := exists_nat_ge (6/ρ)
  have h6 : (6:ℝ) ≤ ρ*k := by simpa only [mul_comm] using (div_le_iff₀ hρ).mp hk
  obtain ⟨C,hC,hTail⟩ := wuShort_negTwoFrequency_power_tail k
  refine ⟨C,hC,?_⟩
  intro x M hx hM d e u v hd he hc
  have hx₀ := zero_lt_one.trans_le hx
  have hpos : 0 < (d.lcm e : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne'))
  let T := (d.lcm e : ℝ)/M
  have ht := div_pos hpos hM
  have hZ := rpow_pos_of_pos hx₀ ρ
  have h := hTail hM ht hZ (mul_pos ht hZ) hd he (div_mul_cancel₀ _ hM.ne').ge le_rfl u v
  simp only [wuShort_negTwoFrequency_eq_original hd he,if_pos hc] at h
  unfold oscillation partialMode window
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h.trans (div_le_div_of_nonneg_left hC.le (by positivity) ?_))
  rw [← rpow_mul_natCast hx₀.le,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hx (by simpa using h6)
theorem total_decomposition {x M W B : ℝ} {D P : Finset ℕ} {β c : ℕ → ℝ}
    (hB : 0 ≤ B) (hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2 ∧ |c d| ≤ 1)
    (hP : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W)
    (htr : ∀ {d e u v : ℕ}, 0 < d → 0 < e → WCompatible d e u v →
      |oscillation M d e u v-partialMode x M d e u v| ≤ B) :
    |smoothWNonzeroMode M P D β c (-2) - finiteModes x M P D β c| ≤
      W^2*(total D P (bad M (limitG x)) + (D.card : ℝ)^2*(P.card : ℝ)^2*B) := by
  have hred : reducedModuli D (-2) = D :=
    filter_eq_self.mpr fun d hd => (hD d hd).2.1.symm.gcd_eq_one
  rw [smoothWNonzeroMode,hred,finiteModes,total]
  simp only [← sum_sub_distrib]
  trans ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ P, ∑ v ∈ P, W^2*(bad M (limitG x) d e u v+B)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_))))
    have hcoef : |c d*c e*β u*β v| ≤ W^2 := by
      simp only [abs_mul]
      have h₁ := (hD d hd).2.2
      have h₂ := (hD e he).2.2
      exact (mul_le_mul (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one)
        (hP u hu) (abs_nonneg _) (by norm_num)) (hP v hv) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    by_cases hc : WCompatible d e u v
    · by_cases hr : rare (limitG x) d e u v
      · simp only [hc,regular,hr,bad,not_true_eq_false,and_false,and_self,if_true,if_false,
          sub_zero,abs_mul (c d*c e*β u*β v)]
        exact mul_le_mul hcoef (le_add_of_nonneg_right hB) (abs_nonneg _) (sq_nonneg _)
      · simp only [hc,regular,hr,bad,not_false_eq_true,and_self,false_and,if_true,if_false,zero_add]
        rw [← mul_sub,abs_mul]
        exact mul_le_mul hcoef (htr (hD d hd).1 (hD e he).1 hc) (abs_nonneg _) (sq_nonneg _)
    · simp only [hc,regular,bad,false_and,and_false,if_false,sub_zero,abs_zero,zero_add]
      positivity
  · simp only [total,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
end H1Tail.Flow.PrimeBox
end
end
/- H1WuFiniteReturn -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail _root_.HBLayer11.TypeIIIRawMoment.H1Transfer
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
theorem finite_remainder :
    ∃ C > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ A : Band, ∀ i k : ℕ, ∀ ν : ℝ, Active A x i k ν →
      ∀ f : ArithmeticFunction ℝ, BoundedOne f →
      ∀ β : ℕ → ℝ, (∀ n ∈ squared x ν, |β n| ≤ fullLevelHBWeight x) →
      let M := x^(1-ν)
      let P := squared x ν
      let D := moduli (marks A x i) (part A x k)
      let c := lifted (marks A x i) (part A x k) f
      |smoothWNonzeroMode M P D β c (-2) - finiteModes x M P D β c| ≤
        C*(fullLevelHBWeight x)^2*x^(1+ν-ρ) := by
  obtain ⟨K,hK,hT⟩ := truncation
  refine ⟨rareCost+64*K,add_pos rareCost_pos (by positivity),?_⟩
  filter_upwards [bad_power,eventually_gt_atTop (1:ℝ)] with x hbad hx
  intro A i k ν ha f hf β hβ M P D c
  have hx₀ := zero_lt_one.trans hx
  have hM : 0 < M := rpow_pos_of_pos hx₀ _
  let v := level x i k
  have he := ha.exponents hx
  have hν : ν ≤ 1/8 := he.2.2.2.2.2.1.trans (by norm_num)
  have hv : v ≤ 5/9 := he.2.2.2.2.2.2.2
  have hd := moduli_data hx A i k hf
  have hD (d : ℕ) (h : d ∈ D) : 0 < d ∧ d.Coprime 2 ∧ |c d| ≤ 1 :=
    ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hd d h).1),(hd d h).2.2⟩
  have hD' (d : ℕ) (h : d ∈ D) : x^v ≤ (d : ℝ) ∧ (d : ℝ) ≤ 4*x^v :=
    ⟨(hd d h).1,(hd d h).2.1⟩
  have hW : 0 ≤ fullLevelHBWeight x := by unfold fullLevelHBWeight; positivity
  have hCard : (D.card : ℝ) ≤ 4*x := by
    have hle : x^v ≤ x := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (show v ≤ 1 by linarith)
    exact real_card_le_of_pos_le D (by positivity) fun d h =>
      ⟨(hD d h).1,(hD' d h).2.trans (mul_le_mul_of_nonneg_left hle (by norm_num))⟩
  have hCard' : (P.card : ℝ) ≤ 2*x := by
    refine (short_card hx₀.le ν).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (show ν ≤ 1 by linarith)
  have hPower : 1 ≤ x^(1+ν-ρ) := one_le_rpow hx.le
    (by unfold ρ; linarith only [ha.lower,κ_pos])
  have hSmall : (D.card : ℝ)^2*(P.card : ℝ)^2*(K/x^6) ≤ 64*K*x^(1+ν-ρ) := calc
    _ ≤ (4*x)^2*(2*x)^2*(K/x^6) := by gcongr
    _ = 64*K/x^2 := by field_simp; ring
    _ ≤ 64*K := div_le_self (by positivity) (one_le_pow₀ hx.le)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hPower
  refine (total_decomposition (x := x) (M := M) (by positivity : 0 ≤ K/x^6) hD hβ hW
    (hT hx.le hM)).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hbad ν v ha.lower hν hv D hD') hSmall)
    (sq_nonneg _)).trans_eq (by ring)
private def FiniteBound (A : Band) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ i k : ℕ, ∀ ν : ℝ, Active A x i k ν →
    ∀ f : ArithmeticFunction ℝ, WellFactorable f (x^(Uniform.level A.a)) → OddSupport f →
    ∀ β : ℕ → ℝ, (∀ n ∈ squared x ν, |β n| ≤ fullLevelHBWeight x) →
    let Q := marks A x i
    let R := part A x k
    finiteModes x (x^(1-ν)) (squared x ν) (moduli Q R) β (lifted Q R f) ≤
      C*(fullLevelHBWeight x)^2*x^(1+ν-ρ)
theorem modes_of_finite (A : Band) (h : FiniteBound A) (N : ℕ) : Modes A N := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨C,hC,hc⟩ := finite_remainder
  have hBC : 0 < C+B := add_pos_of_pos_of_nonneg hC hB
  have hlog := (isLittleO_log_rpow_rpow_atTop (N : ℝ) ρ_pos).bound (one_div_pos.mpr hBC)
  filter_upwards [hb,hc,hlog,eventually_gt_atTop (1:ℝ)] with x hb hc hp hx
  intro i k ν ha f hf ho β hβ Q R
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hpow : (log x)^N ≤ (1/(C+B))*x^ρ := by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl.le _),
      abs_of_nonneg (rpow_nonneg hx₀.le _)] using hp
  have h₁ := (abs_le.mp (hc A i k ν ha f hf.2.1 β hβ)).2
  have h₂ := hb i k ν ha f hf ho β hβ
  let W := fullLevelHBWeight x
  let L := (C+B)*W^2*x^(1+ν-ρ)
  have hs : L ≤ W^2*x^(1+ν)/(log x)^N := by
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    have hL : 0 ≤ L := by unfold L; positivity
    refine (mul_le_mul_of_nonneg_left hpow hL).trans_eq ?_
    unfold L
    rw [rpow_sub hx₀]
    field_simp
  refine le_trans ?_ hs
  unfold L W
  dsimp only [Q,R] at *
  linarith only [h₁,h₂]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuCommonWindow -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def height (x M Y : ℝ) := ((4*Y)^2/M)*x^ρ
private def common (x M Y : ℝ) := shortSignedRange ⌊height x M Y⌋₊
private def signedRow (M : ℝ) (H : Finset ℤ) (β c : ℕ → ℝ) (d e u v : ℕ) : ℂ :=
  ((c d*c e*β u*β v:ℝ):ℂ)*(∑ h ∈ H, wPoissonFrequency M (-2) d e u v h)
private def rigid (x M : ℝ) (H : Finset ℤ) (P D : Finset ℕ) (β c : ℕ → ℝ) : ℂ :=
  ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ P, ∑ v ∈ P, if regular x d e u v then
    signedRow M H β c d e u v else 0
theorem common_mem {x M Y : ℝ} (hx : 1 ≤ x) (hM : 0 < M) {h : ℤ}
    (hh : h ∈ common x M Y) : h ≠ 0 ∧ |(h:ℝ)| ≤ height x M Y := by
  obtain ⟨hne,hb⟩ := mem_erase.mp hh
  have hb' := abs_le.mpr (mem_Icc.mp hb)
  exact ⟨hne,le_trans (by exact_mod_cast hb' : |(h:ℝ)| ≤ (⌊height x M Y⌋₊:ℝ))
    (Nat.floor_le (by unfold height; positivity))⟩
theorem common_error :
    ∃ C > (0 : ℝ), ∀ {x M Y : ℝ}, 1 ≤ x → 0 < M → 0 < Y →
    ∀ {d e u v : ℕ}, 0 < d → 0 < e → (d:ℝ) ≤ 4*Y → (e:ℝ) ≤ 4*Y →
      WCompatible d e u v →
    |partialMode x M d e u v -
      (∑ h ∈ common x M Y, wPoissonFrequency M (-2) d e u v h).re| ≤ C/x^6 := by
  obtain ⟨C,hC,hsmall⟩ := truncation
  have hρ := ρ_pos
  obtain ⟨k,hk⟩ := exists_nat_ge (6/ρ)
  have h6 : (6:ℝ) ≤ ρ*k := by simpa only [mul_comm] using (div_le_iff₀ hρ).mp hk
  obtain ⟨L,hL,hTail⟩ := wuShort_negTwoFrequency_power_tail k
  refine ⟨C+L,add_pos hC hL,?_⟩
  intro x M Y hx hM hY d e u v hd he hd' he' hc
  have hx₀ := zero_lt_one.trans_le hx
  have hl : (d.lcm e:ℝ) ≤ (4*Y)^2/M*M := by
    rw [div_mul_cancel₀ _ hM.ne',sq]
    refine (Nat.cast_le.mpr (Nat.lcm_le_mul hd he)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hd' he' (by positivity) (by positivity)
  have ht : 0 < (4*Y)^2/M := by positivity
  have hZ := rpow_pos_of_pos hx₀ ρ
  have h := hTail hM ht hZ (mul_pos ht hZ) hd he hl le_rfl u v
  simp only [wuShort_negTwoFrequency_eq_original hd he,if_pos hc] at h
  rw [add_div]
  refine (abs_sub_le _ (oscillation M d e u v) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact hsmall hx hM hd he hc
  unfold oscillation common height
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h.trans (div_le_div_of_nonneg_left hL.le (by positivity) ?_))
  rw [← rpow_mul_natCast hx₀.le,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hx (by simpa using h6)
theorem common_total {x M Y W C : ℝ} {D P : Finset ℕ} {β c : ℕ → ℝ}
    (hD : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ 4*Y ∧ |c d| ≤ 1)
    (hP : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (htr : ∀ {d e u v : ℕ}, 0 < d → 0 < e → (d:ℝ) ≤ 4*Y → (e:ℝ) ≤ 4*Y →
      WCompatible d e u v → |partialMode x M d e u v -
        (∑ h ∈ common x M Y, wPoissonFrequency M (-2) d e u v h).re| ≤ C) :
    |finiteModes x M P D β c - (rigid x M (common x M Y) P D β c).re| ≤
      (D.card : ℝ)^2*(P.card : ℝ)^2*(W^2*C) := by
  simp only [finiteModes,total,rigid,Complex.re_sum,← sum_sub_distrib]
  trans ∑ _d ∈ D, ∑ _e ∈ D, ∑ _u ∈ P, ∑ _v ∈ P, W^2*C
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_))))
    by_cases hr : regular x d e u v
    · rw [if_pos hr,if_pos hr,signedRow,Complex.re_ofReal_mul,← mul_sub,abs_mul]
      refine mul_le_mul ?_ (htr (hD d hd).1 (hD e he).1 (hD d hd).2.1 (hD e he).2.1 hr.1)
        (abs_nonneg _) (sq_nonneg _)
      simp only [abs_mul]
      exact (mul_le_mul (mul_le_mul (mul_le_mul (hD d hd).2.2 (hD e he).2.2 (abs_nonneg _)
        zero_le_one) (hP u hu) (abs_nonneg _) (by norm_num)) (hP v hv) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    simp only [if_neg hr,Complex.zero_re,sub_zero,abs_zero]
    positivity
  simp only [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)
end H1Tail.Flow.PrimeBox
end
end
/- H1S1BFIWShared -/
section
open Finset Real
namespace H1Transfer
noncomputable section
private def BFIIShared (p d g : ℕ) : Prop :=
  0 < g ∧ g ∣ p ∧ (∃ e : ℕ,0 < e ∧ g ∣ d^e) ∧ (p/g).Coprime d
private theorem bfiII_shared_factor {p : ℕ} (hp : 0 < p) (d : ℕ) :
    ∃ g u e : ℕ, 0 < g ∧ 0 < e ∧ g*u = p ∧ g ∣ d^e ∧ u.Coprime d := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p.Coprime d
    · exact ⟨1,p,1,Nat.one_pos,Nat.one_pos,one_mul _,one_dvd _,h⟩
    have hpos := Nat.gcd_pos_of_pos_left d hp
    have hne : p.gcd d ≠ 1 := h
    have hlarge : 1 < p.gcd d := by omega
    obtain ⟨a,ha⟩ := Nat.gcd_dvd_left p d
    have ha₀ : 0 < a := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at ha; omega)
    have ha' : a < p := by
      exact (lt_mul_of_one_lt_left ha₀ hlarge).trans_eq ha.symm
    obtain ⟨g,u,e,hg,he,hgu,hgd,hu⟩ := ih a ha' ha₀
    refine ⟨p.gcd d*g,u,e+1,Nat.mul_pos hpos hg,Nat.succ_pos _,?_,?_,hu⟩
    · rw [mul_assoc,hgu,← ha]
    · rw [pow_succ']
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_right p d) hgd
theorem bfiIIShared_exists {p : ℕ} (hp : 0 < p) (d : ℕ) : ∃ g, BFIIShared p d g := by
  obtain ⟨g,u,e,hg,he,hgu,hgd,hu⟩ := bfiII_shared_factor hp d
  exact ⟨g,hg,⟨u,hgu.symm⟩,⟨e,he,hgd⟩,by rwa [← hgu,Nat.mul_div_cancel_left _ hg]⟩
theorem BFIIShared.coprime {p d g z : ℕ} (hg : BFIIShared p d g) (hz : z.Coprime d) :
    z.Coprime g := by
  obtain ⟨e,_,he⟩ := hg.2.2.1
  exact (hz.pow_right e).of_dvd_right he
theorem BFIIShared.dvd {p d g a : ℕ} (hg : BFIIShared p d g) (ha : BFIIShared p d a) : g ∣ a := by
  have hc := hg.coprime ha.2.2.2
  exact hc.symm.dvd_of_dvd_mul_right (show g ∣ a*(p/a) by rw [Nat.mul_div_cancel' ha.2.1]; exact hg.2.1)
theorem BFIIShared.unique {p d g a : ℕ} (hg : BFIIShared p d g) (ha : BFIIShared p d a) : g = a :=
  Nat.dvd_antisymm (hg.dvd ha) (ha.dvd hg)
theorem BFIIShared.masks {p d g j s : ℕ} (hg : BFIIShared p d g)
    (hpj : p.Coprime j) (hds : d.Coprime s) (hjs : j.Coprime s) :
    g.Coprime (p/g*s) ∧ (p/g*s).Coprime (g*d*j) := by
  have hu := hg.coprime hg.2.2.2
  have hs := hg.coprime hds.symm
  have huj := hpj.of_dvd_left (Nat.div_dvd_of_dvd hg.2.1)
  have hgc := hu.mul_left hs
  exact ⟨hgc.symm,(hgc.mul_right (hg.2.2.2.mul_left hds.symm)).mul_right (huj.mul_left hjs.symm)⟩
end
end H1Transfer
end
/- H1WuAllocate -/
section
noncomputable section
open _root_.HBLayer11.TypeIIIRawMoment.H1Transfer
namespace H1Tail.Flow.PrimeBox
private structure Split (z w a b : ℕ) : Prop where
  left : 0 < z
  right : 0 < w
  a_pos : 0 < a
  b_pos : 0 < b
  za : z ∣ a
  wb : w ∣ b
  high : ∃ j : ℕ, 0 < j ∧ w ∣ (b/w)^j
  unit : a.Coprime b
theorem split_exists {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    ∃ z w a b, Split z w a b ∧ w*a = r ∧ z*b = s := by
  let g := r.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  let u := r/g
  let v := s/g
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left _ _)) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right _ _)) hg
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨w,hw⟩ := bfiIIShared_exists hg v
  let z := g/w
  have hz : 0 < z := Nat.div_pos (Nat.le_of_dvd hg hw.2.1) hw.1
  have hwz : w*z = g := Nat.mul_div_cancel' hw.2.1
  have hzv : z.Coprime v := hw.2.2.2
  have hzw : z.Coprime w := hw.coprime hzv
  have huw : u.Coprime w := hw.coprime huv
  refine ⟨z,w,z*u,w*v,⟨hz,hw.1,Nat.mul_pos hz hu,Nat.mul_pos hw.1 hv,
    dvd_mul_right ..,dvd_mul_right ..,?_,(hzw.mul_right hzv).mul_left (huw.mul_right huv)⟩,?_,?_⟩
  · rw [Nat.mul_div_cancel_left _ hw.1]
    exact hw.2.2.1
  · rw [← Nat.mul_assoc,hwz]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  · rw [← Nat.mul_assoc,Nat.mul_comm z w,hwz]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
namespace Split
variable {z w a b : ℕ}
theorem gcd_eq (h : Split z w a b) : (w*a).gcd (z*b) = z*w := by
  have hc : (a/z).Coprime (b/w) :=
    (h.unit.of_dvd_left (Nat.div_dvd_of_dvd h.za)).of_dvd_right (Nat.div_dvd_of_dvd h.wb)
  have hl : w*a = z*w*(a/z) := by
    rw [Nat.mul_comm z w,Nat.mul_assoc,Nat.mul_div_cancel' h.za]
  have hr : z*b = z*w*(b/w) := by rw [Nat.mul_assoc,Nat.mul_div_cancel' h.wb]
  rw [hl,hr,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
theorem lcm_eq (h : Split z w a b) : (w*a).lcm (z*b) = a*b := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos h.left h.right)
  rw [← h.gcd_eq,Nat.gcd_mul_lcm,h.gcd_eq]
  ring
theorem shared (h : Split z w a b) :
    BFIIShared ((w*a).gcd (z*b)) (z*b/((w*a).gcd (z*b))) w := by
  have hr : z*b/(z*w) = b/w := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ h.left]
  rw [h.gcd_eq,hr]
  refine ⟨h.right,dvd_mul_left _ _,h.high,?_⟩
  rw [Nat.mul_div_cancel _ h.right]
  exact (h.unit.of_dvd_left h.za).of_dvd_right (Nat.div_dvd_of_dvd h.wb)
theorem unique (h : Split z w a b) {z' w' a' b' : ℕ} (h' : Split z' w' a' b')
    (hl : w*a = w'*a') (hr : z*b = z'*b') :
    z = z' ∧ w = w' ∧ a = a' ∧ b = b' := by
  have hs := h.shared
  rw [hl,hr] at hs
  have hw := hs.unique h'.shared
  have hg := h.gcd_eq
  rw [hl,hr,h'.gcd_eq,hw] at hg
  have hz := (Nat.eq_of_mul_eq_mul_right h'.right hg).symm
  subst w'
  subst z'
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left h.right hl,Nat.eq_of_mul_eq_mul_left h.left hr⟩
theorem primes (h : Split z w a b) {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (hqp : q.Coprime p) (hqb : q.Coprime b) (hap : a.Coprime p) :
    Split z w (q*a) (p*b) := by
  refine ⟨h.left,h.right,Nat.mul_pos hq h.a_pos,Nat.mul_pos hp h.b_pos,
    h.za.trans (dvd_mul_left ..),h.wb.trans (dvd_mul_left ..),?_,
    (hqp.mul_right hqb).mul_left (hap.mul_right h.unit)⟩
  obtain ⟨j,hj,he⟩ := h.high
  refine ⟨j,hj,he.trans (pow_dvd_pow_of_dvd ?_ j)⟩
  rw [Nat.mul_div_assoc _ h.wb]
  exact dvd_mul_left _ _
end Split
end H1Tail.Flow.PrimeBox
end
end
/- H1S1BFIWSharedPhase -/
section
open Finset Real
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1Transfer
noncomputable section
private theorem bfiII_shared_congruences (w j s g u d b ell k z A B : ℤ)
    (hw : w ≠ 0) (h1 : b*(g*u) - -2 = w*j*ell) (h2 : b*d - -2 = w*s*z)
    (hk : d-g*u = w*k)
    (hA : Int.ModEq (u*s) (g*d*j*A) 1) (hB : Int.ModEq g (w*j*(u*s)*B) 1) :
    let R := g*(2*k*A)+(u*s)*(2*B)
    Int.ModEq g ell R ∧ Int.ModEq (u*s) ell R := by
  obtain ⟨zA,hzA⟩ := hA.dvd
  obtain ⟨zB,hzB⟩ := hB.dvd
  have hmul : j*ell*d = 2*k+(g*u)*s*z := by
    apply mul_left_cancel₀ hw
    linear_combination -d*h1+(g*u)*h2+2*hk
  dsimp only
  constructor
  · apply Int.modEq_iff_dvd.2
    refine ⟨2*k*A-(u*s)*B*b*u-zB*ell,?_⟩
    linear_combination (u*s)*B*h1-ell*hzB
  · apply Int.modEq_iff_dvd.2
    refine ⟨2*B-g^2*A*z-zA*ell,?_⟩
    linear_combination -g*A*hmul-ell*hzA
private theorem bfiII_shared_circle {w j s g u d : ℕ} (hw : 0 < w) (hj : 0 < j) (hs : 0 < s)
    (hg : 0 < g) (hu : 0 < u) (hgu : g.Coprime (u*s)) (hA : (g*d*j).Coprime (u*s))
    (hB : (w*j*(u*s)).Coprime g) (b k : ℤ)
    (h1 : Int.ModEq (w*j:ℕ) (b*(g*u:ℕ)) (-2)) (h2 : Int.ModEq (w*s:ℕ) (b*d) (-2))
    (hk : (d:ℤ)-(g*u:ℕ) = (w:ℤ)*k) :
    (((b:ℝ)/((w:ℝ)*j*s):ℝ):UnitAddCircle) =
      (((-2:ℝ)/(((g*u:ℕ):ℝ)*w*j*s):ℝ):UnitAddCircle) +
      (((2:ℝ)*k*(wPhaseInverse (g*d*j) (u*s):ℝ)/(u*s:ℕ):ℝ):UnitAddCircle) +
      (((2:ℝ)*(wPhaseInverse (w*j*(u*s)) g:ℝ)/g:ℝ):UnitAddCircle) := by
  let A := wPhaseInverse (g*d*j) (u*s)
  let B := wPhaseInverse (w*j*(u*s)) g
  obtain ⟨ell,hell⟩ := h1.symm.dvd
  obtain ⟨z,hz⟩ := h2.symm.dvd
  have hAB := bfiII_shared_congruences w j s g u d b ell k z A B
    (by exact_mod_cast hw.ne') (by simpa only [Nat.cast_mul] using hell)
    (by simpa only [Nat.cast_mul] using hz) (by simpa only [Nat.cast_mul] using hk)
    (by simpa only [A,Nat.cast_mul] using wPhaseInverse_spec hA)
    (by simpa only [B,Nat.cast_mul] using wPhaseInverse_spec hB)
  let R := (g:ℤ)*(2*k*A)+(u:ℤ)*s*(2*B)
  have hcrt : Int.ModEq (g*(u*s):ℕ) ell R := by
    have hc : (g:ℤ).natAbs.Coprime ((u*s:ℕ):ℤ).natAbs := by
      simpa only [Int.natAbs_natCast] using hgu
    have h' := (Int.modEq_and_modEq_iff_modEq_mul hc).mp
      (show Int.ModEq (g:ℤ) ell R ∧ Int.ModEq (u*s:ℕ) ell R by
        simpa only [Nat.cast_mul] using hAB)
    simpa only [Nat.cast_mul] using h'
  have hphase := wPhase_circle_eq_of_modEq (Nat.mul_pos hg (Nat.mul_pos hu hs)) hcrt
  have hell' : (b:ℝ)*((g*u:ℕ):ℝ)- -2 = ((w*j:ℕ):ℝ)*(ell:ℝ) := by exact_mod_cast hell
  have ht : (b:ℝ)/((w:ℝ)*j*s) = (-2:ℝ)/(((g*u:ℕ):ℝ)*w*j*s)+(ell:ℝ)/(g*(u*s):ℕ) := by
    push_cast at hell' ⊢
    field_simp
    linarith only [hell']
  rw [ht,AddCircle.coe_add,hphase,add_assoc]
  congr 1
  rw [← AddCircle.coe_add]
  congr 1
  dsimp only [R,A,B]
  push_cast
  field_simp
theorem bfiIIShared_phase {w j s p d g : ℕ} (hw : 0 < w) (hj : 0 < j) (hs : 0 < s)
    (hp : 0 < p) (hg : BFIIShared p d g) (hjs : j.Coprime s)
    (hc : WCompatible (w*j) (w*s) p d) {k : ℤ} (hk : (d:ℤ)-p = (w:ℤ)*k) :
    let c := p/g*s
    let b := productCRTResidue (w*j) (w*s) p d (-2)
    (((b:ℝ)/((w*j).lcm (w*s):ℝ):ℝ):UnitAddCircle) =
      (((-2:ℝ)/((p:ℝ)*w*j*s):ℝ):UnitAddCircle) +
      (((2:ℝ)*k*(wPhaseInverse (g*d*j) c:ℝ)/c:ℝ):UnitAddCircle) +
      (((2:ℝ)*(wPhaseInverse (w*j*c) g:ℝ)/g:ℝ):UnitAddCircle) := by
  intro c b
  have hpg : g*(p/g) = p := Nat.mul_div_cancel' hg.2.1
  have hu := Nat.div_pos (Nat.le_of_dvd hp hg.2.1) hg.1
  have hpj := (Nat.coprime_mul_iff_right.1 hc.1).2
  have hds := (Nat.coprime_mul_iff_right.1 hc.2.1).2
  obtain ⟨hgc,hcA⟩ := hg.masks hpj hds hjs
  have hcB := ((hc.1.symm.of_dvd_right hg.2.1).mul_left hgc.symm)
  have hb := productCRTResidue_spec (-2) hc
  have he := bfiII_shared_circle hw hj hs hg.1 hu hgc hcA.symm hcB b k
    (by rw [hpg]; exact hb.1) hb.2.1 (by rwa [hpg])
  rw [hpg] at he
  rw [Nat.lcm_mul_left,hjs.lcm_eq_mul,← Nat.mul_assoc,Nat.cast_mul,Nat.cast_mul]
  exact he
open _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik _root_.HBLayer11.TypeIIIRawMoment.TwinH2.BFISection8 MeasureTheory
private def bfiIIAuxCharacter (g v j : ℕ) (h : ℤ) : ℂ :=
  fourier h (((2:ℝ)*(wPhaseInverse (v*j) g:ℝ)/g:ℝ):UnitAddCircle)
theorem norm_bfiIIAuxCharacter (g v j : ℕ) (h : ℤ) :
    ‖bfiIIAuxCharacter g v j h‖ = 1 := by
  simp only [bfiIIAuxCharacter,fourier_apply,Circle.norm_coe]
theorem bfiIIAuxCharacter_mod {g v j : ℕ} (hg : 0 < g) (hv : (v*j).Coprime g) (h : ℤ) :
    bfiIIAuxCharacter g v j h = bfiIIAuxCharacter g (v%g) j h := by
  have hmod : Int.ModEq (g:ℤ) ((v*j:ℕ):ℤ) ((v%g*j:ℕ):ℤ) := by
    exact Int.natCast_modEq_iff.2 ((Nat.mod_modEq v g).symm.mul_right j)
  have hh : (v%g*j).Coprime g := by
    obtain ⟨hv',hj⟩ := Nat.coprime_mul_iff_left.1 hv
    have hvg : (v%g).Coprime g := by
      rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec g v]
      exact hv'.symm.gcd_eq_one
    exact hvg.mul_left hj
  have hinv : Int.ModEq g (wPhaseInverse (v*j) g) (wPhaseInverse (v%g*j) g) := by
    let A := wPhaseInverse (v*j) g
    let B := wPhaseInverse (v%g*j) g
    have ha := (wPhaseInverse_spec hv).mul_right B
    have hb := ((hmod.mul_right B).trans (wPhaseInverse_spec hh)).mul_right A
    rw [one_mul] at ha hb
    rw [mul_right_comm] at hb
    exact hb.symm.trans ha
  have he := wPhase_circle_eq_of_modEq hg (hinv.mul_left 2)
  push_cast at he
  exact congrArg (fun z : UnitAddCircle => fourier h z) he
end
end H1Transfer
end
/- H1WuSplitPhase -/
section
noncomputable section
open _root_.HBLayer11.TypeIIIRawMoment.H1Transfer
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1Tail.Flow.PrimeBox
namespace Split
variable {z w a b u v : ℕ}
theorem reduce (s : Split z w a b) (h : WCompatible (w*a) (z*b) u v) :
    WCompatible a b u v := by
  exact ⟨(Nat.coprime_mul_iff_right.mp h.1).2,(Nat.coprime_mul_iff_right.mp h.2.1).2,
    by rw [s.unit.gcd_eq_one]; exact Nat.modEq_one⟩
theorem residue (s : Split z w a b) (h : WCompatible (w*a) (z*b) u v) (t : ℤ) :
    Int.ModEq (a*b:ℕ) (productCRTResidue (w*a) (z*b) u v t)
      (productCRTResidue a b u v t) := by
  have hs := productCRTResidue_spec t h
  rw [← s.unit.lcm_eq_mul]
  apply ((productCRTResidue_spec t (s.reduce h)).2.2 _).mp
  exact ⟨Int.ModEq.of_dvd (by exact_mod_cast (dvd_mul_left a w)) hs.1,
    Int.ModEq.of_dvd (by exact_mod_cast (dvd_mul_left b z)) hs.2.1⟩
theorem frequency (s : Split z w a b) (h : WCompatible (w*a) (z*b) u v)
    (M : ℝ) (t j : ℤ) :
    wPoissonFrequency M t (w*a) (z*b) u v j = wPoissonFrequency M t a b u v j := by
  have he := wPhase_circle_eq_of_modEq (Nat.mul_pos s.a_pos s.b_pos) (s.residue h t)
  simp only [wPoissonFrequency,s.lcm_eq,s.unit.lcm_eq_mul,dyadicCutoffPoissonRemainder,he]
end Split
theorem common_shared {k n m : ℕ} (hk : 0 < k) (hu : Squarefree (k*n)) (hc : n.Coprime m) :
    BFIIShared (k*n) (k*m) k := by
  refine ⟨hk,dvd_mul_right ..,⟨1,one_pos,by rw [pow_one]; exact dvd_mul_right ..⟩,?_⟩
  rw [Nat.mul_div_cancel_left _ hk]
  exact (Nat.coprime_of_squarefree_mul hu).symm.mul_right hc
end H1Tail.Flow.PrimeBox
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquare -/
section
noncomputable section
open Finset
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ComplexConjugate FourierTransform
namespace H1LowTail
private structure FouvrySmallFactorRow where
  u : ℕ
  s : ℕ
  h : ℤ
  deriving DecidableEq
private def FouvrySmallFactorRow.phase (a : ℤ) (d b c n : ℕ) (z : FouvrySmallFactorRow) : UnitAddCircle :=
  ((((a*z.h*((d : ℤ)*n-z.u) : ℤ) : ℝ)*
    (wPhaseInverse (b*z.u) (c*z.s) : ℝ)/((c : ℝ)*z.s) : ℝ) : UnitAddCircle)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorUncolored -/
section
noncomputable section
open Finset Real _root_.HBLayer11.TypeIIIRawMoment.H1.ShortC2
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ContDiff FourierTransform
namespace H1LowTail
variable {d U : ℕ} {P S : Finset ℕ} {H : Finset ℤ} {T : ℕ → Finset FouvrySmallFactorRow}
private def fouvrySmallFactorFixedSquare (a : ℤ) (d b r : ℕ) (P : Finset ℕ)
    (T : ℕ → Finset FouvrySmallFactorRow) (weight : ℕ → FouvrySmallFactorRow → ℂ) : ℝ :=
  ∑ n ∈ P, ‖∑ z ∈ T n,
    if (b*z.u).Coprime ((n*r)*z.s) then
      weight n z*fourier 1 (z.phase a d b (n*r) n) else 0‖^2
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorRawSquare -/
section
noncomputable section
open Finset Real _root_.HBLayer11.TypeIIIRawMoment.H1.ShortC2
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ContDiff FourierTransform
namespace H1LowTail
private def fouvrySmallFactorRawSquare (a : ℤ) (d d₀ : ℕ) (I L P : Finset ℕ)
    (T : ℕ → Finset FouvrySmallFactorRow) (weight : ℕ → FouvrySmallFactorRow → ℂ) : ℝ :=
  ∑ r ∈ I, ∑ k ∈ L, fouvrySmallFactorFixedSquare a d (d₀*k) r P T weight
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorPhysical -/
section
noncomputable section
open Finset Real Filter
open scoped Topology
namespace H1LowTail
private structure FouvrySmallFactorPhysical (d d₀ : ℕ) (P S : Finset ℕ) (H : Finset ℤ)
    (T : ℕ → Finset FouvrySmallFactorRow) (x N Q R F C D : ℝ) : Prop where
  hd : (d:ℝ) ≤ F
  hd₀ : 0 < d₀
  hd₀F : (d₀:ℝ) ≤ F
  hP : ∀ n ∈ P, (n:ℝ) ∈ Set.Icc (N/F) (F*N)
  hS : ∀ s ∈ S, (s:ℝ) ∈ Set.Icc (R/F) (F*R)
  hH : ∀ h ∈ H, |(h:ℝ)| ≤ F*(N*Q^2*R^2/x)
  hC : 1 ≤ C
  hD : 1 ≤ D
  hCQ : C ∈ Set.Icc (Q/F) (F*Q)
  hDQR : D ∈ Set.Icc (Q*R/F) (F*(Q*R))
  mem : ∀ n ∈ P, ∀ z ∈ T n, z.u ∈ P ∧ z.s ∈ S ∧ z.h ∈ H
  prim : ∀ n ∈ P, ∀ z ∈ T n, z.h ≠ 0 ∧ (d:ℤ)*n ≠ z.u ∧ IsCoprime (z.u:ℤ) ((d:ℤ)*n)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorThreeLong -/
section
noncomputable section
open Filter Finset Real _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open scoped Topology
namespace H1Tail.TypeIII.ThreeLong
theorem aboveCut_liSmallFactor_exceptional {x N Q R t κ ν : ℝ}
    (hx : 1 < x) (hκ : 0 < κ) (ht : t ≤ 2/5) (hν : ν ≤ (3*t-1)/2+κ/10)
    (hN : N = x^ν) (hR : 1 ≤ R) (hQ : 1 ≤ Q) (hTwo : 2 ≤ x^(κ/100))
    (hR' : R ≤ 2*x^((2-4*t)/3-κ))
    (hExc : N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2 ≤ x^(119/120:ℝ)) :
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ) ≤ x^(1-1/320:ℝ) := by
  subst N
  have hx₀ := zero_lt_one.trans hx
  have hb : (x^ν)^2*R ≤ x^(1/3:ℝ) := by
    calc
      _ ≤ (x^ν)^2*(x^(κ/100)*x^((2-4*t)/3-κ)) := mul_le_mul_of_nonneg_left
        (hR'.trans (mul_le_mul_of_nonneg_right hTwo (by positivity))) (by positivity)
      _ = x^(ν*2+(κ/100+((2-4*t)/3-κ))) := by
        rw [← rpow_mul_natCast hx₀.le,← rpow_add hx₀,← rpow_add hx₀]
        push_cast
        rfl
      _ ≤ x^(1/3:ℝ) := rpow_le_rpow_of_exponent_le hx.le (by linarith only [hκ,hν,ht])
  refine (mul_le_mul hExc (rpow_le_rpow (by positivity) hb (by norm_num : (0:ℝ) ≤ 1/64))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← rpow_mul hx₀.le,← rpow_add hx₀]
  norm_num
end H1Tail.TypeIII.ThreeLong
end
end
/- H1WuRowPhase -/
section
noncomputable section
open _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1LowTail _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik MeasureTheory
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1Tail.Flow.PrimeBox
theorem cancelInverse {k a c : ℕ} (ha : (k*a).Coprime c) :
    Int.ModEq c ((k:ℤ)*wPhaseInverse (k*a) c) (wPhaseInverse a c) := by
  let A := wPhaseInverse (k*a) c
  let B := wPhaseInverse a c
  have h₁ := (wPhaseInverse_spec ha).mul_right B
  have h₂ := (wPhaseInverse_spec (Nat.coprime_mul_iff_left.mp ha).2).mul_right ((k:ℤ)*A)
  rw [Nat.cast_mul,one_mul] at h₁
  rw [one_mul] at h₂
  exact h₂.symm.trans ((show (a:ℤ)*B*(k*A) = k*a*A*B by ring) ▸ h₁)
theorem principal_phase {k B m n p b : ℕ} (hn : 0 < n) (hp : 0 < p) (hb : 0 < b)
    (ha : (k*(k*m)*B).Coprime (n*(p*b))) (h : ℤ) :
    let c := n*(p*b)
    fourier h (((2:ℝ)*(((↑(k*m:ℕ):ℤ)-(k*n:ℕ):ℤ):ℝ)*(wPhaseInverse (k*(k*m)*B) c:ℝ)/c:ℝ):UnitAddCircle) =
      fourier 1 (FouvrySmallFactorRow.phase (-2) 1 (k*B) (n*p) n ⟨m,b,h⟩) := by
  intro c
  have he : k*(k*m)*B = k*(k*B*m) := by ring
  rw [he] at ha ⊢
  have hc : 0 < c := by unfold c; positivity
  have hi := wPhase_circle_eq_of_modEq hc
    ((cancelInverse ha).mul_left (2*((m:ℤ)-n)))
  have heq : (2:ℝ)*((↑((↑(k*m:ℕ):ℤ)-(k*n:ℕ))):ℝ)*
      (wPhaseInverse (k*(k*B*m)) c:ℝ) =
      ((2*((m:ℤ)-n)*(k*wPhaseInverse (k*(k*B*m)) c):ℤ):ℝ) := by
    push_cast
    ring
  rw [heq,hi,FouvrySmallFactorRow.phase,fourier_coe_apply,fourier_coe_apply]
  dsimp only [c]
  rw [← Nat.mul_assoc n p b]
  push_cast
  congr 1
  ring
theorem row_aux {k B m n p b : ℕ} (hk : 0 < k) (hu : Squarefree (k*n))
    (hc : WCompatible B (p*b) (k*n) (k*m)) (h : ℤ) :
    fourier h (((2:ℝ)*(wPhaseInverse (B*(n*(p*b))) k:ℝ)/k:ℝ):UnitAddCircle) =
      bfiIIAuxCharacter k ((B*n*p)%k) b h := by
  have hn := Nat.coprime_of_squarefree_mul hu
  have hB := (Nat.coprime_mul_iff_left.mp hc.1).1
  have hp := (Nat.coprime_mul_iff_left.mp hc.2.1).1
  have hg : (B*n*p*b).Coprime k := by
    rw [mul_assoc]
    exact (hB.symm.mul_left hn.symm).mul_left hp.symm
  rw [← bfiIIAuxCharacter_mod hk hg h]
  simp only [bfiIIAuxCharacter,mul_assoc]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuSeparatedRow -/
section
noncomputable section
open _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1LowTail _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik MeasureTheory
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1Tail.Flow.PrimeBox
private def rowCutoff (M : ℝ) (k B p n : ℕ) (ξ : ℝ) : ℂ :=
  separatedCutoff ((B:ℝ)*p) M (-2/(k*n:ℕ)) ξ
private def wave (b : ℕ) (h : ℤ) (ξ : ℝ) : ℂ :=
  fourier h ((-ξ/(b:ℝ):ℝ):UnitAddCircle)
private def rowChar (k B p n : ℕ) (z : FouvrySmallFactorRow) : ℂ :=
  fourier 1 (z.phase (-2) 1 (k*B) (n*p) n)
theorem separate {k B m n p b : ℕ} (hk : 0 < k) (hB : 0 < B)
    (hn : 0 < n) (hp : 0 < p) (hb : 0 < b) (hu : Squarefree (k*n))
    (hnm : n.Coprime m) (hs : B.Coprime (p*b)) (hc : WCompatible B (p*b) (k*n) (k*m))
    {M : ℝ} (hM : 0 < M) {h : ℤ} (hh : h ≠ 0) :
    wPoissonFrequency M (-2) B (p*b) (k*n) (k*m) h =
      ((1/(b:ℝ)) • ∫ ξ : ℝ, rowCutoff M k B p n ξ * wave b h ξ) *
      rowChar k B p n ⟨m,b,h⟩ * bfiIIAuxCharacter k ((B*n*p)%k) b h := by
  have hg := common_shared hk hu hnm
  have hc' : WCompatible (1*B) (1*(p*b)) (k*n) (k*m) := by simpa only [one_mul]
  have hphase := bfiIIShared_phase Nat.one_pos hB (Nat.mul_pos hp hb) (Nat.mul_pos hk hn)
    hg hs hc' (k := (↑(k*m:ℕ):ℤ)-(k*n:ℕ)) (by rw [Nat.cast_one,one_mul])
  simp only [one_mul,Nat.cast_one,mul_one,Nat.mul_div_cancel_left _ hk] at hphase
  have ha := (hg.masks hc.1 hc.2.1 hs).2.symm
  rw [Nat.mul_div_cancel_left _ hk] at ha
  have he (z y : UnitAddCircle) : fourier h (z+y) = fourier h z*fourier h y := by
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  have hlcm : ((B.lcm (p*b):ℕ):ℝ) = ((B:ℝ)*p)*b := by
    rw [hs.lcm_eq_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  have hsmall : (-2:ℝ)/(((k*n:ℕ):ℝ)*B*(p*b:ℕ)) =
      (-2/(k*n:ℕ))/(((B:ℝ)*p)*b) := by rw [Nat.cast_mul p b]; ring
  rw [wPoissonFrequency,dyadicCutoffPoissonRemainder,if_neg hh,hphase,he,he,
    principal_phase hn hp hb ha h,row_aux hk hu hc h,hlcm,hsmall,← mul_assoc,← mul_assoc,
    dyadicFourier_smallPhase_separated (by positivity : 0 < (B:ℝ)*p) (by positivity) hM]
  rfl
theorem separate_split {z w k B m n p b : ℕ} (s : Split z w B (p*b))
    (hk : 0 < k) (hn : 0 < n) (hp : 0 < p) (hb : 0 < b) (hu : Squarefree (k*n))
    (hnm : n.Coprime m) (hc : WCompatible (w*B) (z*(p*b)) (k*n) (k*m))
    {M : ℝ} (hM : 0 < M) {h : ℤ} (hh : h ≠ 0) :
    wPoissonFrequency M (-2) (w*B) (z*(p*b)) (k*n) (k*m) h =
      ((1/(b:ℝ)) • ∫ ξ : ℝ, rowCutoff M k B p n ξ * wave b h ξ) *
      rowChar k B p n ⟨m,b,h⟩ * bfiIIAuxCharacter k ((B*n*p)%k) b h :=
  (s.frequency hc M (-2) h).trans (separate hk s.a_pos hn hp hb hu hnm s.unit (s.reduce hc) hM hh)
end H1Tail.Flow.PrimeBox
end
end
/- H1WuClass -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private structure Grid (x : ℝ) (Q R P : Finset ℕ) : Prop where
  prime : ∀ q ∈ Q, q.Prime ∧ limitG x < (q:ℝ)
  small : ∀ r ∈ R, 0 < r ∧ ∀ q ∈ Q, r < q
  short : ∀ u ∈ P, 0 < u ∧ Squarefree u ∧ limitG x < (u:ℝ)
  inj : Set.InjOn (fun p : ℕ × ℕ => p.1*p.2) (↑(Q ×ˢ R) : Set (ℕ × ℕ))
theorem Active.grid {A : Band} {x ν : ℝ} {i k : ℕ}
    (ha : Active A x i k ν) (hx : 1 < x) :
    Grid x (marks A x i) (part A x k) (squared x ν) := by
  have h₀ : limitG x < x^(1/3:ℝ) := rpow_lt_rpow_of_exponent_lt hx (by norm_num [ρ,κ])
  have h₁ (q : ℕ) (hq : q ∈ marks A x i) : x^(1/3:ℝ) ≤ (q:ℝ) :=
    (rpow_le_rpow_of_exponent_le hx.le (wuTailBoxExponent_mem x (2^i)).1).trans
      (mark_scale hx hq).2.2.1
  refine ⟨fun q hq => ⟨(mark_scale hx hq).1,h₀.trans_le (h₁ q hq)⟩,?_,?_,product_inj hx A i k⟩
  · intro r hr
    obtain ⟨hr₀,_,_,hu⟩ := small_cofactor hx (mem_filter.mp hr).1
    exact ⟨hr₀,fun q hq => Nat.cast_lt.mp (hu.trans_le (h₁ q hq))⟩
  intro u hu
  obtain ⟨h,s⟩ := mem_filter.mp hu
  have he : limitG x < x^ν := rpow_lt_rpow_of_exponent_lt hx
    (by unfold ρ; linarith only [ha.lower,κ_pos])
  exact ⟨(mem_Ioc.mp (short_sub x ν hu)).1,s,he.trans (mem_filter.mp h).2.1⟩
private def quotients (k : ℕ) (S : Finset ℕ) := (S.filter (k ∣ ·)).image (· / k)
theorem mem_quotients {k n : ℕ} {S : Finset ℕ} (hk : 0 < k) :
    n ∈ quotients k S ↔ k*n ∈ S := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hd⟩ := mem_filter.mp hu
    rwa [Nat.mul_div_cancel' hd]
  exact fun h => mem_image.mpr ⟨k*n,mem_filter.mpr ⟨h,dvd_mul_right ..⟩,
    Nat.mul_div_cancel_left n hk⟩
private structure Slice where
  z : ℕ
  w : ℕ
  k : ℕ
  j : ℕ
  deriving DecidableEq
namespace Slice
private structure Valid (L : Slice) (x : ℝ) : Prop where
  hz : 0 < L.z
  hw : 0 < L.w
  hk : 0 < L.k
  hg : ((L.z*L.w:ℕ):ℝ) ≤ limitG x
  hsmall : (L.k:ℝ) ≤ limitG x
  hj : L.j < L.k
private def family (x : ℝ) : Finset Slice :=
  let T := range (⌊limitG x⌋₊+1)
  ((T ×ˢ T ×ˢ T ×ˢ T).image fun t => Slice.mk t.1 t.2.1 t.2.2.1 t.2.2.2).filter (·.Valid x)
theorem mem_family {L : Slice} {x : ℝ} : L ∈ family x ↔ L.Valid x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have h₁ := Nat.le_floor h.hg
  have h₂ := Nat.le_floor h.hsmall
  have hz := (Nat.le_mul_of_pos_right L.z h.hw).trans h₁
  have hw := (Nat.le_mul_of_pos_left L.w h.hz).trans h₁
  have hj := h.hj.le.trans h₂
  exact mem_image.mpr ⟨(L.z,L.w,L.k,L.j),by
    simp only [mem_product,mem_range,Nat.lt_succ_iff]
    exact ⟨hz,hw,h₂,hj⟩,rfl⟩
theorem card_family {x : ℝ} (hx : 1 ≤ x) :
    ((family x).card:ℝ) ≤ (2*limitG x)^4 := by
  let T := range (⌊limitG x⌋₊+1)
  have hG : 1 ≤ limitG x := one_le_rpow hx (by have := ρ_pos; positivity)
  have hT : (T.card:ℝ) ≤ 2*limitG x := by
    unfold T
    rw [card_range,Nat.cast_add,Nat.cast_one]
    linarith only [hG,Nat.floor_le (zero_le_one.trans hG)]
  have hc : (family x).card ≤ (T ×ˢ T ×ˢ T ×ˢ T).card :=
    (card_filter_le _ _).trans card_image_le
  refine (Nat.cast_le.mpr hc).trans ?_
  simp only [card_product,Nat.cast_mul]
  rw [show (T.card:ℝ)*(T.card*(T.card*T.card:ℝ):ℝ) = (T.card:ℝ)^4 by ring]
  exact pow_le_pow_left₀ (by positivity) hT 4
end Slice
end H1Tail.Flow.PrimeBox
end
end
/- H1WuMasks -/
section
noncomputable section
open Finset _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail.Flow.PrimeBox.Slice
private def outer (L : Slice) (p B n : ℕ) : Prop :=
  L.z ∣ B ∧ (L.k*n).Coprime (L.w*B) ∧ (B*n*p)%L.k = L.j
private def inner (L : Slice) (n m b : ℕ) : Prop :=
  L.w ∣ b ∧ (∃ i : ℕ, 0 < i ∧ L.w ∣ (b/L.w)^i) ∧ (L.k*m).Coprime L.z ∧
  Nat.ModEq (L.z*L.w) (L.k*n) (L.k*m) ∧ n.Coprime m ∧ n ≠ m
private def gate (L : Slice) (p B n m b : ℕ) : Prop :=
  (L.k*B*m).Coprime ((n*p)*b)
private structure Legal (L : Slice) (Q R P : Finset ℕ) (p B n m b : ℕ) : Prop where
  prime : p ∈ Q
  left : L.w*B ∈ moduli Q R
  first : L.k*n ∈ P
  second : L.k*m ∈ P
  right : L.z*b ∈ R
  front : L.outer p B n
  back : L.inner n m b
  unit : L.gate p B n m b
variable {x : ℝ} {Q R P : Finset ℕ} {L : Slice} {p B n m b : ℕ}
theorem Legal.positive (h : L.Legal Q R P p B n m b) (g : Grid x Q R P) :
    0 < p ∧ 0 < B ∧ 0 < n ∧ 0 < m ∧ 0 < b := by
  obtain ⟨⟨q,r⟩,ht,he⟩ := mem_image.mp h.left
  obtain ⟨hq,hr⟩ := mem_product.mp ht
  have hd : 0 < L.w*B := he ▸ Nat.mul_pos (g.prime q hq).1.pos (g.small r hr).1
  exact ⟨(g.prime p h.prime).1.pos,Nat.pos_of_mul_pos_left hd,
    Nat.pos_of_mul_pos_left (g.short _ h.first).1,Nat.pos_of_mul_pos_left (g.short _ h.second).1,
    Nat.pos_of_mul_pos_left (g.small _ h.right).1⟩
theorem Legal.split (h : L.Legal Q R P p B n m b) (g : Grid x Q R P) (v : L.Valid x) :
    Split L.z L.w B (p*b) := by
  obtain ⟨hp,hB,_,_,hb⟩ := h.positive g
  have hu := h.unit
  rw [gate,Nat.mul_assoc n p b] at hu
  have hc := (Nat.coprime_mul_iff_right.mp hu).2.of_dvd_left
    ((dvd_mul_left B L.k).trans (dvd_mul_right ..))
  refine ⟨v.hz,v.hw,hB,Nat.mul_pos hp hb,h.front.1,h.back.1.trans (dvd_mul_left ..),?_,hc⟩
  obtain ⟨i,hi,hd⟩ := h.back.2.1
  refine ⟨i,hi,hd.trans (pow_dvd_pow_of_dvd ?_ i)⟩
  rw [Nat.mul_div_assoc _ h.back.1]
  exact dvd_mul_left _ _
theorem Legal.compatible (h : L.Legal Q R P p B n m b) (g : Grid x Q R P) (v : L.Valid x) :
    WCompatible (L.w*B) (L.z*(p*b)) (L.k*n) (L.k*m) := by
  have hu := h.unit
  rw [gate,Nat.mul_assoc n p b] at hu
  have hc := (Nat.coprime_mul_iff_right.mp hu).2
  have hr : (L.k*m).Coprime (p*b) := hc.of_dvd_left
    (Nat.mul_dvd_mul (dvd_mul_right L.k B) (dvd_refl m))
  exact ⟨h.front.2.1,h.back.2.2.1.mul_right hr,by
    rw [(h.split g v).gcd_eq]; exact h.back.2.2.2.1⟩
theorem Legal.regular (h : L.Legal Q R P p B n m b) (g : Grid x Q R P) (v : L.Valid x) :
    PrimeBox.regular x (L.w*B) (L.z*(p*b)) (L.k*n) (L.k*m) := by
  refine ⟨h.compatible g v,?_⟩
  rw [rare,(h.split g v).gcd_eq,Nat.gcd_mul_left,h.back.2.2.2.2.1.gcd_eq_one,mul_one]
  exact not_or.mpr ⟨v.hg.not_gt,v.hsmall.not_gt⟩
theorem gate_of_compatible {z w k : ℕ} (s : Split z w B (p*b)) (hs : Squarefree (k*n))
    (hnm : n.Coprime m) (hc : WCompatible (w*B) (z*(p*b)) (k*n) (k*m)) :
    (k*B*m).Coprime ((n*p)*b) := by
  have hu := s.reduce hc
  obtain ⟨hk,hm⟩ := Nat.coprime_mul_iff_left.mp hu.2.1
  have hB := (Nat.coprime_mul_iff_left.mp hu.1).2.symm
  rw [Nat.mul_assoc n p b]
  exact (((Nat.coprime_of_squarefree_mul hs).mul_left hB).mul_left hnm.symm).mul_right
    ((hk.mul_left s.unit).mul_left hm)
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuCover -/
section
noncomputable section
open Finset _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail.Flow.PrimeBox
variable {x : ℝ} {Q R P : Finset ℕ}
theorem Grid.disjoint (g : Grid x Q R P) {p r a : ℕ} (hp : p ∈ Q) (hr : r ∈ R)
    (ha : a ∣ r) : p.Coprime a := by
  apply (g.prime p hp).1.coprime_iff_not_dvd.mpr
  exact fun h => (g.small r hr).2 p hp |>.not_ge (Nat.le_of_dvd (g.small r hr).1 (h.trans ha))
theorem Grid.pair_split (g : Grid x Q R P) {q p r s u v : ℕ}
    (hq : q ∈ Q) (hp : p ∈ Q) (hr : r ∈ R) (hs : s ∈ R)
    (h : regular x (q*r) (p*s) u v) :
    ∃ z w B b : ℕ, Split z w B (p*b) ∧ w*B = q*r ∧ z*b = s ∧
      w ∣ b ∧ (∃ i : ℕ, 0 < i ∧ w ∣ (b/w)^i) := by
  have hne : q ≠ p := by
    rintro rfl
    have hd : q ∣ (q*r).gcd (q*s) := Nat.dvd_gcd (dvd_mul_right ..) (dvd_mul_right ..)
    have hg := Nat.gcd_pos_of_pos_left (q*s) (Nat.mul_pos (g.prime q hq).1.pos (g.small r hr).1)
    exact h.2 (Or.inl ((g.prime q hq).2.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hg hd))))
  obtain ⟨z,w,a,b,hsp,h₁,h₂⟩ := split_exists (g.small r hr).1 (g.small s hs).1
  have hqp := (Nat.coprime_primes (g.prime q hq).1 (g.prime p hp).1).mpr hne
  have hqb := g.disjoint hq hs (show b ∣ s by rw [← h₂]; exact dvd_mul_left ..)
  have hpa := g.disjoint hp hr (show a ∣ r by rw [← h₁]; exact dvd_mul_left ..)
  exact ⟨z,w,q*a,b,hsp.primes (g.prime q hq).1.pos (g.prime p hp).1.pos hqp hqb hpa.symm,
    by rw [mul_left_comm,h₁],h₂,hsp.wb,hsp.high⟩
namespace Slice
theorem cover (g : Grid x Q R P) {d e u v : ℕ}
    (hd : d ∈ moduli Q R) (he : e ∈ moduli Q R) (hu : u ∈ P) (hv : v ∈ P)
    (h : regular x d e u v) :
    ∃ (L : Slice) (p B n m b : ℕ), L.Valid x ∧ L.Legal Q R P p B n m b ∧
      L.w*B = d ∧ L.z*(p*b) = e ∧ L.k*n = u ∧ L.k*m = v := by
  obtain ⟨⟨q,r⟩,hqr,hd'⟩ := mem_image.mp hd
  obtain ⟨⟨p,s⟩,hps,he'⟩ := mem_image.mp he
  obtain ⟨hq,hr⟩ := mem_product.mp hqr
  obtain ⟨hp,hs⟩ := mem_product.mp hps
  change q*r = d at hd'
  change p*s = e at he'
  obtain ⟨z,w,B,b,hsplit,hw,hz,hwb,hhigh⟩ :=
    g.pair_split hq hp hr hs (by rwa [hd',he'])
  have hD := hw.trans hd'
  have hE : z*(p*b) = e := by rw [mul_left_comm,hz,he']
  let k := u.gcd v
  let n := u/k
  let m := v/k
  have hk : 0 < k := Nat.gcd_pos_of_pos_left _ (g.short u hu).1
  have hn : k*n = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hm : k*m = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hnm : n.Coprime m := Nat.coprime_div_gcd_div_gcd hk
  have hsmall : (k:ℝ) ≤ limitG x := le_of_not_gt fun hh => h.2 (Or.inr hh)
  have hne : n ≠ m := by
    intro heq
    have heq' : u = v := by rw [← hn,← hm,heq]
    have hs' : k = u := by dsimp only [k]; rw [← heq',Nat.gcd_self]
    exact (g.short u hu).2.2.not_ge (hs' ▸ hsmall)
  let L : Slice := ⟨z,w,k,(B*n*p)%k⟩
  have hc : WCompatible (w*B) (z*(p*b)) (k*n) (k*m) := by rw [hD,hE,hn,hm]; exact h.1
  have hcommon : ((z*w:ℕ):ℝ) ≤ limitG x := by
    rw [← hsplit.gcd_eq,hD,hE]
    exact le_of_not_gt fun hh => h.2 (Or.inl hh)
  refine ⟨L,p,B,n,m,b,⟨hsplit.left,hsplit.right,hk,hcommon,hsmall,Nat.mod_lt _ hk⟩,
    ⟨hp,by change w*B ∈ _; rwa [hD],by change k*n ∈ _; rwa [hn],
      by change k*m ∈ _; rwa [hm],by change z*b ∈ _; rwa [hz],
      ⟨hsplit.za,hc.1,rfl⟩,⟨hwb,hhigh,(Nat.coprime_mul_iff_right.mp hc.2.1).1,
        ?_,hnm,hne⟩,gate_of_compatible hsplit ?_ hnm hc⟩,hD,hE,hn,hm⟩
  · change Nat.ModEq (z*w) (k*n) (k*m)
    rw [← hsplit.gcd_eq]
    exact hc.2.2
  · rw [hn]
    exact (g.short u hu).2.1
end Slice
end H1Tail.Flow.PrimeBox
end
end
/- H1WuOneSlice -/
section
noncomputable section
open Finset _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open scoped Classical
namespace H1Tail.Flow.PrimeBox.Slice
variable {x : ℝ} {Q R P : Finset ℕ} {L L' : Slice} {p B n m b p' B' n' m' b' : ℕ}
theorem Legal.unique (g : Grid x Q R P) (v : L.Valid x) (v' : L'.Valid x)
    (h : L.Legal Q R P p B n m b) (h' : L'.Legal Q R P p' B' n' m' b')
    (hd : L.w*B = L'.w*B') (he : L.z*(p*b) = L'.z*(p'*b'))
    (hu : L.k*n = L'.k*n') (hv : L.k*m = L'.k*m') :
    L = L' ∧ p = p' ∧ B = B' ∧ n = n' ∧ m = m' ∧ b = b' := by
  obtain ⟨hz,hw,hB,_⟩ := (h.split g v).unique (h'.split g v') hd he
  have hp' : (p,L.z*b) = (p',L'.z*b') := by
    apply g.inj (mem_product.mpr ⟨h.prime,h.right⟩) (mem_product.mpr ⟨h'.prime,h'.right⟩)
    change p*(L.z*b) = p'*(L'.z*b')
    rwa [mul_left_comm p,mul_left_comm p']
  have hp := (Prod.mk.inj hp').1
  have hb := (Prod.mk.inj hp').2
  rw [hz] at hb
  have hb' := Nat.eq_of_mul_eq_mul_left v'.hz hb
  have hk : L.k = L'.k := by
    have h₁ := congrArg₂ Nat.gcd hu hv
    rw [Nat.gcd_mul_left,Nat.gcd_mul_left,h.back.2.2.2.2.1.gcd_eq_one,
      h'.back.2.2.2.2.1.gcd_eq_one,mul_one,mul_one] at h₁
    exact h₁
  rw [hk] at hu hv
  have hn := Nat.eq_of_mul_eq_mul_left v'.hk hu
  have hm := Nat.eq_of_mul_eq_mul_left v'.hk hv
  have hj : L.j = L'.j := by
    rw [← h.front.2.2,← h'.front.2.2,hB,hp,hn,hk]
  refine ⟨?_,hp,hB,hn,hm,hb'⟩
  cases L; cases L'
  exact Slice.mk.injEq .. |>.mpr ⟨hz,hw,hk,hj⟩
private abbrev Point := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Quad := ℕ × ℕ × ℕ × ℕ
private def coordinates (L : Slice) (Q R P : Finset ℕ) : Finset Point :=
  (Q ×ˢ quotients L.w (moduli Q R) ×ˢ quotients L.k P ×ˢ quotients L.k P ×ˢ
    quotients L.z R).filter fun ⟨p,B,n,m,b⟩ => L.outer p B n ∧ L.inner n m b ∧ L.gate p B n m b
theorem mem_coordinates (v : L.Valid x) :
    (p,B,n,m,b) ∈ L.coordinates Q R P ↔ L.Legal Q R P p B n m b := by
  simp only [coordinates,mem_filter,mem_product,mem_quotients v.hw,mem_quotients v.hk,mem_quotients v.hz]
  exact ⟨fun ⟨⟨hp,hB,hn,hm,hb⟩,ho,hi,hg⟩ => ⟨hp,hB,hn,hm,hb,ho,hi,hg⟩,
    fun h => ⟨⟨h.prime,h.left,h.first,h.second,h.right⟩,h.front,h.back,h.unit⟩⟩
private def project (L : Slice) : Point → Quad
  | ⟨p,B,n,m,b⟩ => (L.w*B,L.z*(p*b),L.k*n,L.k*m)
private def base (x : ℝ) (Q R P : Finset ℕ) : Finset Quad :=
  (moduli Q R ×ˢ moduli Q R ×ˢ P ×ˢ P).filter fun ⟨d,e,u,v⟩ => regular x d e u v
theorem bijection (g : Grid x Q R P) (f : Quad → ℂ) :
    (∑ L ∈ family x, ∑ t ∈ L.coordinates Q R P, f (L.project t)) =
      ∑ a ∈ base x Q R P, f a := by
  rw [sum_sigma']
  refine sum_bij (fun t _ => t.1.project t.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨L,p,B,n,m,b⟩ ht
    obtain ⟨hh,ht⟩ := mem_sigma.mp ht
    have v := mem_family.mp hh
    have h := (mem_coordinates v).mp ht
    have he : L.z*(p*b) ∈ moduli Q R := mem_image.mpr ⟨(p,L.z*b),
      mem_product.mpr ⟨h.prime,h.right⟩,mul_left_comm ..⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h.left,mem_product.mpr ⟨he,
      mem_product.mpr ⟨h.first,h.second⟩⟩⟩,h.regular g v⟩
  · rintro ⟨L,p,B,n,m,b⟩ ht ⟨L',p',B',n',m',b'⟩ ht' he
    obtain ⟨hh,ht⟩ := mem_sigma.mp ht
    obtain ⟨hh',ht'⟩ := mem_sigma.mp ht'
    have v := mem_family.mp hh
    have v' := mem_family.mp hh'
    simp only [project,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := Legal.unique g v v' ((mem_coordinates v).mp ht)
      ((mem_coordinates v').mp ht') he.1 he.2.1 he.2.2.1 he.2.2.2
    rfl
  · rintro ⟨d,e,u,v⟩ ht
    simp only [base,mem_filter,mem_product] at ht
    obtain ⟨L,p,B,n,m,b,hL,h,hd,he,hu,hv⟩ :=
      cover g ht.1.1 ht.1.2.1 ht.1.2.2.1 ht.1.2.2.2 ht.2
    refine ⟨⟨L,p,B,n,m,b⟩,mem_sigma.mpr ⟨mem_family.mpr hL,(mem_coordinates hL).mpr h⟩,?_⟩
    simp only [project,hd,he,hu,hv]
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuRows -/
section
noncomputable section
open Finset _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail.Flow.PrimeBox.Slice
private def rows (L : Slice) (P R : Finset ℕ) (H : Finset ℤ) (n : ℕ) : Finset FouvrySmallFactorRow :=
  (((quotients L.k P ×ˢ quotients L.z R ×ˢ H).filter fun ⟨m,b,_⟩ => L.inner n m b).image
    fun ⟨m,b,h⟩ => FouvrySmallFactorRow.mk m b h)
variable {x : ℝ} {Q R P : Finset ℕ} {L : Slice} {p B n : ℕ} {H : Finset ℤ}
theorem mem_rows {r : FouvrySmallFactorRow} :
    r ∈ L.rows P R H n ↔ r.u ∈ quotients L.k P ∧ r.s ∈ quotients L.z R ∧
      r.h ∈ H ∧ L.inner n r.u r.s := by
  constructor
  · intro h
    obtain ⟨⟨m,b,h⟩,ht,rfl⟩ := mem_image.mp h
    simp only [mem_filter,mem_product] at ht
    exact ⟨ht.1.1,ht.1.2.1,ht.1.2.2,ht.2⟩
  rintro ⟨hm,hb,hh,hi⟩
  exact mem_image.mpr ⟨(r.u,r.s,r.h),mem_filter.mpr ⟨mem_product.mpr
    ⟨hm,mem_product.mpr ⟨hb,hh⟩⟩,hi⟩,by cases r; rfl⟩
theorem sum_rows (L : Slice) (P R : Finset ℕ) (H : Finset ℤ) (n : ℕ)
    (f : FouvrySmallFactorRow → ℂ) :
    (∑ r ∈ L.rows P R H n, f r) =
      ∑ m ∈ quotients L.k P, ∑ b ∈ quotients L.z R, ∑ h ∈ H,
        if L.inner n m b then f ⟨m,b,h⟩ else 0 := by
  rw [rows,sum_image,sum_filter]
  · simp only [sum_product]
  rintro ⟨m,b,h⟩ _ ⟨m',b',h'⟩ _ he
  obtain ⟨rfl,rfl,rfl⟩ := FouvrySmallFactorRow.mk.inj he
  rfl
private def physical (L : Slice) (M : ℝ) (β c : ℕ → ℝ) (p B n : ℕ) (r : FouvrySmallFactorRow) : ℂ :=
  ((c (L.w*B)*c (L.z*(p*r.s))*β (L.k*n)*β (L.k*r.u):ℝ):ℂ)*
    wPoissonFrequency M (-2) (L.w*B) (L.z*(p*r.s)) (L.k*n) (L.k*r.u) r.h
private def block (L : Slice) (M : ℝ) (Q R P : Finset ℕ) (H : Finset ℤ) (β c : ℕ → ℝ) : ℂ :=
  ∑ p ∈ Q, ∑ B ∈ quotients L.w (moduli Q R), ∑ n ∈ quotients L.k P,
    if L.outer p B n then ∑ r ∈ L.rows P R H n,
      if L.gate p B n r.u r.s then L.physical M β c p B n r else 0 else 0
private def fromQuad (M : ℝ) (H : Finset ℤ) (β c : ℕ → ℝ) : Quad → ℂ
  | ⟨d,e,u,v⟩ => signedRow M H β c d e u v
theorem block_eq (L : Slice) (M : ℝ) (Q R P : Finset ℕ) (H : Finset ℤ) (β c : ℕ → ℝ) :
    L.block M Q R P H β c =
    ∑ t ∈ L.coordinates Q R P, fromQuad M H β c (L.project t) := by
  simp only [block,coordinates,sum_filter,sum_product,project,fromQuad,signedRow,mul_sum,sum_rows]
  refine sum_congr rfl fun p _ => sum_congr rfl fun B _ => sum_congr rfl fun n _ => ?_
  by_cases ho : L.outer p B n
  · rw [if_pos ho]
    refine sum_congr rfl fun m _ => sum_congr rfl fun b _ => ?_
    by_cases hi : L.inner n m b <;> by_cases hg : L.gate p B n m b <;>
      simp only [ho,hi,hg,physical,and_self,and_false,false_and,true_and,if_true,if_false,
        sum_const_zero]
  simp only [ho,false_and,if_false,sum_const_zero]
theorem rigid_eq (g : Grid x Q R P) (M : ℝ) (H : Finset ℤ) (β c : ℕ → ℝ) :
    rigid x M H P (moduli Q R) β c = ∑ L ∈ family x, L.block M Q R P H β c := by
  simp_rw [block_eq]
  rw [bijection g (fromQuad M H β c)]
  simp only [base,sum_filter,sum_product,fromQuad,rigid]
theorem legal_of_row (v : L.Valid x) (hp : p ∈ Q)
    (hB : B ∈ quotients L.w (moduli Q R)) (hn : n ∈ quotients L.k P) (ho : L.outer p B n)
    {r : FouvrySmallFactorRow} (hr : r ∈ L.rows P R H n) (hg : L.gate p B n r.u r.s) :
    L.Legal Q R P p B n r.u r.s := by
  obtain ⟨hm,hb,_,hi⟩ := mem_rows.mp hr
  exact ⟨hp,(mem_quotients v.hw).mp hB,(mem_quotients v.hk).mp hn,(mem_quotients v.hk).mp hm,
    (mem_quotients v.hz).mp hb,ho,hi,hg⟩
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuSquareInput -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Slice
private def Raw (x N Q R F K : ℝ) : Prop :=
  ∀ {k : ℕ} {P S : Finset ℕ} {H : Finset ℤ} {T : ℕ → Finset FouvrySmallFactorRow}
      {D : ℝ}, FouvrySmallFactorPhysical 1 k P S H T x N Q R F Q D →
    ∀ (I J : Finset ℕ), (∀ p ∈ I, (p:ℝ) ∈ Set.Icc Q (2*Q)) →
      (∀ B ∈ J, (B:ℝ) ∈ Set.Icc D (2*D)) →
    ∀ (a : ℕ → FouvrySmallFactorRow → ℂ) {W : ℝ}, 0 ≤ W →
      (∀ n ∈ P, ∀ z ∈ T n, ‖a n z‖ ≤ W) →
      fouvrySmallFactorRawSquare (-2) 1 k I J P T a ≤
        K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuPhysicalRows -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Slice
private structure Box (x M N Q R F : ℝ) (I S P : Finset ℕ) (H : Finset ℤ) : Prop where
  grid : Grid x I S P
  hx : 1 < x
  hM : 1 ≤ M
  hN : 1 ≤ N
  hQ : 1 ≤ Q
  hR : 1 ≤ R
  hF : 2 ≤ F
  hG : limitG x ≤ F
  small : F ≤ Q*R
  primes : ∀ p ∈ I, (p:ℝ) ∈ Set.Icc Q (2*Q)
  cofactors : ∀ s ∈ S, (s:ℝ) ∈ Set.Icc R (2*R)
  shorts : ∀ n ∈ P, (n:ℝ) ∈ Set.Icc N (2*N)
  frequencies : ∀ h ∈ H, h ≠ 0 ∧ |(h:ℝ)| ≤ F*(N*Q^2*R^2/x)
variable {x M N Q R F K : ℝ} {I S P : Finset ℕ} {H : Finset ℤ} {L : Slice}
theorem Valid.small (v : L.Valid x) : (L.w:ℝ) ≤ limitG x ∧ (L.z:ℝ) ≤ limitG x :=
  ⟨(Nat.cast_le.mpr (Nat.le_mul_of_pos_left L.w v.hz)).trans v.hg,
   (Nat.cast_le.mpr (Nat.le_mul_of_pos_right L.z v.hw)).trans v.hg⟩
theorem quotient_scale {A C : ℝ} {V : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (hV : ∀ a ∈ V, (a:ℝ) ∈ Set.Icc A (C*A)) :
    ∀ a ∈ quotients d V, (a:ℝ) ∈ Set.Icc (A/d) (C*(A/d)) := by
  intro a ha
  obtain ⟨hl,hu⟩ := hV _ ((mem_quotients hd).mp ha)
  rw [Nat.cast_mul,mul_comm] at hl hu
  rw [mul_div_assoc']
  exact ⟨(div_le_iff₀ (by positivity)).mpr hl,(le_div_iff₀ (by positivity)).mpr hu⟩
theorem quotient_wide {A : ℝ} {V : Finset ℕ} {d : ℕ} (hd : 0 < d) (hA : 0 ≤ A)
    (hF : 2 ≤ F) (hd' : (d:ℝ) ≤ F) (hV : ∀ a ∈ V, (a:ℝ) ∈ Set.Icc A (2*A)) :
    ∀ a ∈ quotients d V, (a:ℝ) ∈ Set.Icc (A/F) (F*A) := by
  intro a ha
  have h := quotient_scale hd hV a ha
  have hOne : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨(div_le_div_of_nonneg_left hA (by positivity) hd').trans h.1,h.2.trans ?_⟩
  exact mul_le_mul hF (div_le_self hA hOne) (by positivity) (by linarith)
theorem Box.axes (e : Box x M N Q R F I S P H) (v : L.Valid x) :
    ∀ B ∈ quotients L.w (moduli I S), (B:ℝ) ∈ Set.Icc (Q*R/L.w) (4*(Q*R/L.w)) := by
  apply quotient_scale v.hw
  intro d hd
  obtain ⟨⟨q,s⟩,h,rfl⟩ := mem_image.mp hd
  obtain ⟨hq,hs⟩ := mem_product.mp h
  obtain ⟨hq₁,hq₂⟩ := e.primes q hq
  obtain ⟨hs₁,hs₂⟩ := e.cofactors s hs
  have hQ := zero_le_one.trans e.hQ
  simp only [Nat.cast_mul,Set.mem_Icc]
  exact ⟨mul_le_mul hq₁ hs₁ (zero_le_one.trans e.hR) (Nat.cast_nonneg _),
    (mul_le_mul hq₂ hs₂ (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)⟩
theorem Box.physical (e : Box x M N Q R F I S P H) (v : L.Valid x) {D : ℝ}
    (hd : Q*R/L.w ≤ D) (hd' : D ≤ 2*(Q*R/L.w)) :
    FouvrySmallFactorPhysical 1 L.k (quotients L.k P) (quotients L.z S) H
      (L.rows P S H) x N Q R F Q D := by
  have hw := v.small.1.trans e.hG
  have hz := v.small.2.trans e.hG
  have hw₁ : (1:ℝ) ≤ L.w := by exact_mod_cast v.hw
  have hF : 1 ≤ F := by linarith only [e.hF]
  have hQ := zero_le_one.trans e.hQ
  have hR := zero_le_one.trans e.hR
  have hqr := mul_nonneg hQ hR
  refine ⟨by simpa only [Nat.cast_one] using hF,v.hk,v.hsmall.trans e.hG,
    quotient_wide v.hk (zero_le_one.trans e.hN) e.hF (v.hsmall.trans e.hG) e.shorts,
    quotient_wide v.hz hR e.hF hz e.cofactors,fun h hh => (e.frequencies h hh).2,
    e.hQ,?_,⟨div_le_self hQ hF,le_mul_of_one_le_left hQ hF⟩,⟨?_,?_⟩,?_,?_⟩
  · exact (one_le_div (zero_lt_one.trans_le hw₁)).mpr (hw.trans e.small) |>.trans hd
  · exact (div_le_div_of_nonneg_left hqr (zero_lt_one.trans_le hw₁) hw).trans hd
  · exact hd'.trans (mul_le_mul e.hF (div_le_self hqr hw₁) (by positivity) (zero_le_one.trans hF))
  · intro n hn r hr
    obtain ⟨hm,hb,hh,_⟩ := mem_rows.mp hr
    exact ⟨hm,hb,hh⟩
  intro n hn r hr
  obtain ⟨_,_,hh,hi⟩ := mem_rows.mp hr
  refine ⟨(e.frequencies r.h hh).1,?_,?_⟩
  · simpa only [Nat.cast_one,one_mul,ne_eq,Nat.cast_inj] using hi.2.2.2.2.2
  rw [Nat.cast_one,one_mul,Nat.isCoprime_iff_coprime]
  exact hi.2.2.2.2.1.symm
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuActiveBox -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Slice
theorem frequency_scale {x : ℝ} (hx : 1 < x) (h16 : 16 ≤ x^(κ/100-ρ)) (t r ν : ℝ) :
    height x (x^(1-ν)) (x^(t+r)) ≤ x^(κ/100)*(x^ν*(x^t)^2*(x^r)^2/x) := by
  have hx₀ := zero_lt_one.trans hx
  have h : 16*x^ρ ≤ x^(κ/100) := by
    rw [rpow_sub hx₀] at h16
    exact (le_div_iff₀ (by positivity)).mp h16
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  unfold height
  rw [rpow_sub hx₀,rpow_one,rpow_add hx₀]
  exact le_of_eq (by field_simp; ring)
theorem eventually_box :
    ∀ᶠ x : ℝ in atTop, ∀ {A : Band} {i j : ℕ} {ν : ℝ}, Active A x i j ν →
    let t := wuTailBoxExponent x (2^i)
    let r := exponent x j
    let M := x^(1-ν)
    let H := common x M (x^(level x i j))
    Box x M (x^ν) (x^t) (x^r) (x^(κ/100)) (marks A x i) (part A x j) (squared x ν) H := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num [κ,ρ] : 0 < κ/100-ρ)).eventually_ge_atTop 16,
    (tendsto_rpow_atTop (by norm_num [κ] : 0 < κ/100)).eventually_ge_atTop 2]
    with x hx h16 htwo
  intro A i j ν ha t r M H
  obtain ⟨ht,_,hr,_,hν,hu,_,_⟩ := ha.exponents hx
  change 1/3+κ/2 < t at ht
  change 49/1000 < r at hr
  have hM : 1 ≤ M := one_le_rpow hx.le (by linarith only [hu])
  have hκ := κ_pos
  refine ⟨ha.grid hx,hx,hM,one_le_rpow hx.le (by linarith only [hκ,hν]),
    one_le_rpow hx.le (by linarith only [hκ,ht]),one_le_rpow hx.le (by linarith only [hr]),
    htwo,rpow_le_rpow_of_exponent_le hx.le (by norm_num [ρ,κ]),?_,?_,?_,?_,?_⟩
  · rw [← rpow_add (zero_lt_one.trans hx)]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [ht,hr,hκ])
  · intro q hq
    obtain ⟨_,_,hl,hu,_⟩ := mark_scale hx hq
    exact ⟨hl,hu⟩
  · intro s hs
    exact (part_scale hx hs).2.2
  · intro n hn
    have h := (mem_filter.mp (mem_filter.mp hn).1).2
    exact ⟨h.1.le,h.2.1⟩
  intro h hh
  obtain ⟨hne,hb⟩ := common_mem hx.le (zero_lt_one.trans_le hM) hh
  exact ⟨hne,hb.trans (frequency_scale hx h16 t r ν)⟩
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuRowIntegral -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1LowTail _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik MeasureTheory
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform Topology
namespace H1Tail.Flow.PrimeBox.Slice
private def weight (L : Slice) (β f : ℕ → ℝ) (ξ : ℝ) (_n : ℕ) (r : FouvrySmallFactorRow) : ℂ :=
  ((f (L.z*r.s)*β (L.k*r.u)*(1/(r.s:ℝ)):ℝ):ℂ) *
    wave r.s r.h ξ * bfiIIAuxCharacter L.k L.j r.s r.h
private def major (L : Slice) (M : ℝ) (β c : ℕ → ℝ) (ξ : ℝ) (p B n : ℕ) : ℂ :=
  if L.outer p B n then
    ((c (L.w*B)*β (L.k*n):ℝ):ℂ) * rowCutoff M L.k B p n ξ else 0
private def minor (L : Slice) (P R : Finset ℕ) (H : Finset ℤ) (β f : ℕ → ℝ) (ξ : ℝ) (p B n : ℕ) : ℂ :=
  ∑ r ∈ L.rows P R H n, if L.gate p B n r.u r.s then
    L.weight β f ξ n r * rowChar L.k B p n r else 0
private def integrand (L : Slice) (M : ℝ) (Q R P : Finset ℕ) (H : Finset ℤ)
    (β c f : ℕ → ℝ) (ξ : ℝ) : ℂ :=
  ∑ p ∈ Q, ∑ B ∈ quotients L.w (moduli Q R), ∑ n ∈ quotients L.k P,
    L.major M β c ξ p B n * L.minor P R H β f ξ p B n
variable {x M : ℝ} {Q R P : Finset ℕ} {H : Finset ℤ} {L : Slice}
  {p B n : ℕ} {β c f : ℕ → ℝ}
theorem weight_continuous (L : Slice) (β f : ℕ → ℝ) (n : ℕ) (r : FouvrySmallFactorRow) :
    Continuous (fun ξ => L.weight β f ξ n r) := by
  simp only [weight,wave,fourier_coe_apply]
  fun_prop
theorem term_integrable (hM : 0 < M) (hp : 0 < p) (hB : 0 < B)
    (L : Slice) (β c f : ℕ → ℝ) (n : ℕ) (r : FouvrySmallFactorRow) :
    Integrable (fun ξ => L.major M β c ξ p B n * (if L.gate p B n r.u r.s then
      L.weight β f ξ n r * rowChar L.k B p n r else 0)) := by
  by_cases ho : L.outer p B n
  · by_cases hg : L.gate p B n r.u r.s
    · simp only [major,if_pos ho,if_pos hg,mul_assoc,rowCutoff]
      exact (separatedCutoff_mul_integrable (by positivity : 0 < (B:ℝ)*p) hM _
        ((weight_continuous L β f n r).mul continuous_const)).const_mul _
    simp only [if_neg hg,mul_zero]
    exact integrable_zero _ _ _
  simp only [major,if_neg ho,zero_mul]
  exact integrable_zero _ _ _
theorem physical_eq (g : Grid x Q R P) (v : L.Valid x) (hM : 0 < M)
    (hcoef : ∀ p ∈ Q, ∀ s ∈ R, c (p*s) = f s)
    (β : ℕ → ℝ) {r : FouvrySmallFactorRow} (hr : r.h ≠ 0)
    (h : L.Legal Q R P p B n r.u r.s) :
    L.physical M β c p B n r =
    ∫ ξ : ℝ, L.major M β c ξ p B n * (L.weight β f ξ n r * rowChar L.k B p n r) := by
  obtain ⟨hp,hB,hn,_,hb⟩ := h.positive g
  have he := separate_split (h.split g v) v.hk hn hp hb (g.short _ h.first).2.1
    h.back.2.2.2.2.1 (h.compatible g v) hM hr
  have hc : c (L.z*(p*r.s)) = f (L.z*r.s) := by
    rw [mul_left_comm]
    exact hcoef p h.prime _ h.right
  rw [physical,hc,he,h.front.2.2,Complex.real_smul]
  let A : ℂ := ((c (L.w*B)*f (L.z*r.s)*β (L.k*n)*β (L.k*r.u):ℝ):ℂ) *
    ((1/(r.s:ℝ):ℝ):ℂ) * rowChar L.k B p n r * bfiIIAuxCharacter L.k L.j r.s r.h
  trans (∫ ξ : ℝ, rowCutoff M L.k B p n ξ * wave r.s r.h ξ) * A
  · dsimp only [A]
    cases r
    dsimp only
    ring
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [A,weight,major,if_pos h.front,Complex.ofReal_mul]
  ring
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuIntegralSum -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1LowTail _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik MeasureTheory
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform Topology
namespace H1Tail.Flow.PrimeBox.Slice
variable {x M : ℝ} {Q R P : Finset ℕ} {H : Finset ℤ} {L : Slice}
  {p B n : ℕ} {β c f : ℕ → ℝ}
theorem left_positive (g : Grid x Q R P) (v : L.Valid x)
    (hB : B ∈ quotients L.w (moduli Q R)) : 0 < B := by
  obtain ⟨⟨q,r⟩,h,he⟩ := mem_image.mp ((mem_quotients v.hw).mp hB)
  obtain ⟨hq,hr⟩ := mem_product.mp h
  exact Nat.pos_of_mul_pos_left
    (show 0 < L.w*B by rw [← he]; exact Nat.mul_pos (g.prime q hq).1.pos (g.small r hr).1)
theorem inner_integrable (g : Grid x Q R P) (v : L.Valid x) (hM : 0 < M)
    (hp : p ∈ Q) (hB : B ∈ quotients L.w (moduli Q R)) (n : ℕ)
    (H : Finset ℤ) (β c f : ℕ → ℝ) :
    Integrable fun ξ => L.major M β c ξ p B n * L.minor P R H β f ξ p B n := by
  simp only [minor,mul_sum]
  exact integrable_finsetSum _ fun r _ => term_integrable hM (g.prime p hp).1.pos
    (left_positive g v hB) L β c f n r
theorem row_integral (g : Grid x Q R P) (v : L.Valid x) (hM : 0 < M)
    (hH : ∀ h ∈ H, h ≠ 0) (hcoef : ∀ p ∈ Q, ∀ s ∈ R, c (p*s) = f s)
    (β : ℕ → ℝ) (hp : p ∈ Q) (hB : B ∈ quotients L.w (moduli Q R))
    (hn : n ∈ quotients L.k P) :
    (if L.outer p B n then ∑ r ∈ L.rows P R H n,
      if L.gate p B n r.u r.s then L.physical M β c p B n r else 0 else 0) =
    ∫ ξ : ℝ, L.major M β c ξ p B n * L.minor P R H β f ξ p B n := by
  by_cases ho : L.outer p B n
  · simp only [if_pos ho,minor,mul_sum]
    rw [integral_finsetSum _ (fun r _ => term_integrable hM (g.prime p hp).1.pos
      (left_positive g v hB) L β c f n r)]
    apply sum_congr rfl
    intro r hr
    by_cases hg : L.gate p B n r.u r.s
    · simp only [if_pos hg]
      exact physical_eq g v hM hcoef β (hH r.h (mem_rows.mp hr).2.2.1)
        (legal_of_row v hp hB hn ho hr hg)
    simp only [if_neg hg,mul_zero,integral_zero]
  simp only [if_neg ho,major,zero_mul,integral_zero]
theorem block_integral (g : Grid x Q R P) (v : L.Valid x) (hM : 0 < M)
    (hH : ∀ h ∈ H, h ≠ 0) (hcoef : ∀ p ∈ Q, ∀ s ∈ R, c (p*s) = f s)
    (β : ℕ → ℝ) :
    L.block M Q R P H β c = ∫ ξ : ℝ, L.integrand M Q R P H β c f ξ := by
  have hI := fun p hp B hB n => inner_integrable g v hM (p:=p) hp (B:=B) hB n H β c f
  rw [block,show L.integrand M Q R P H β c f =
    fun ξ => ∑ p ∈ Q, ∑ B ∈ quotients L.w (moduli Q R), ∑ n ∈ quotients L.k P,
      L.major M β c ξ p B n * L.minor P R H β f ξ p B n from rfl]
  rw [integral_finsetSum Q (fun p hp => integrable_finsetSum _ fun B hB =>
    integrable_finsetSum _ fun n _ => hI p hp B hB n)]
  refine sum_congr rfl fun p hp => ?_
  rw [integral_finsetSum _ (fun B hB => integrable_finsetSum _ fun n _ => hI p hp B hB n)]
  refine sum_congr rfl fun B hB => ?_
  rw [integral_finsetSum _ (fun n _ => hI p hp B hB n)]
  exact sum_congr rfl fun n hn => row_integral g v hM hH hcoef β hp hB hn
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuSquareDyads -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform Topology
namespace H1Tail.Flow.PrimeBox.Slice
variable {x M N Q R F K W : ℝ} {I S P : Finset ℕ} {H : Finset ℤ} {L : Slice}
theorem Box.weight_le (e : Box x M N Q R F I S P H) (v : L.Valid x)
    {β f : ℕ → ℝ} (hf : ∀ s ∈ S, |f s| ≤ 1) (hβ : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W)
    (ξ : ℝ) (n : ℕ) (r : FouvrySmallFactorRow) (hr : r ∈ L.rows P S H n) :
    ‖L.weight β f ξ n r‖ ≤ W*F/R := by
  obtain ⟨hm,hb,_,_⟩ := mem_rows.mp hr
  have hR := zero_lt_one.trans_le e.hR
  have hF := (by linarith only [e.hF] : 0 < F)
  have hmin := (quotient_wide v.hz hR.le e.hF (v.small.2.trans e.hG) e.cofactors _ hb).1
  have hl : 1/(r.s:ℝ) ≤ F/R :=
    (one_div_le_one_div_of_le (div_pos hR hF) hmin).trans_eq (by field_simp)
  have hc := hf _ ((mem_quotients v.hz).mp hb)
  have hβ' := hβ _ ((mem_quotients v.hk).mp hm)
  simp only [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/(r.s:ℝ)),wave,fourier_apply,Circle.norm_coe,
    norm_bfiIIAuxCharacter,mul_one]
  exact (mul_le_mul (mul_le_mul hc hβ' (abs_nonneg _) zero_le_one) hl
    (by positivity) (by positivity)).trans_eq (by ring)
theorem Box.minor_square (e : Box x M N Q R F I S P H) (v : L.Valid x)
    (raw : Raw x N Q R F K) {β f : ℕ → ℝ}
    (hf : ∀ s ∈ S, |f s| ≤ 1) (hβ : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W)
    (ξ : ℝ) :
    (∑ p ∈ I, ∑ B ∈ quotients L.w (moduli I S), ∑ n ∈ quotients L.k P,
      ‖L.minor P S H β f ξ p B n‖^2) ≤
      2*(K*(W*F/R)^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))) := by
  let D := Q*R/L.w
  let J := quotients L.w (moduli I S)
  let test := fun B : ℕ => (B:ℝ) ≤ 2*D
  let G := fun p B => ∑ n ∈ quotients L.k P, ‖L.minor P S H β f ξ p B n‖^2
  let T := K*(W*F/R)^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
  have hF : 0 ≤ F := by linarith only [e.hF]
  have hR := zero_le_one.trans e.hR
  have hQ := zero_le_one.trans e.hQ
  have hD : D ≤ 2*D := le_mul_of_one_le_left (by unfold D; positivity) (by norm_num)
  have hbound (U : Finset ℕ) (Y : ℝ) (hY : D ≤ Y) (hY' : Y ≤ 2*D)
      (hU : ∀ B ∈ U, (B:ℝ) ∈ Set.Icc Y (2*Y)) :
      ∑ p ∈ I, ∑ B ∈ U, G p B ≤ T := by
    have h' := raw (e.physical v hY hY') I U e.primes hU (L.weight β f ξ)
      (by positivity : 0 ≤ W*F/R) (fun n _ r hr => e.weight_le v hf hβ hW ξ n r hr)
    refine le_trans (le_of_eq ?_) h'
    unfold fouvrySmallFactorRawSquare fouvrySmallFactorFixedSquare G minor
    refine sum_congr rfl fun p _ => sum_congr rfl fun B _ => sum_congr rfl fun n _ => ?_
    congr 2
    apply sum_congr rfl
    intro r _
    unfold gate rowChar
    split_ifs <;> rfl
  have hlo := hbound (J.filter test) D le_rfl hD (fun B h => by
    obtain ⟨hb,ht⟩ := mem_filter.mp h
    exact ⟨(e.axes v B hb).1,ht⟩)
  have hhi := hbound (J.filter fun B => ¬test B) (2*D) hD le_rfl (fun B h => by
    obtain ⟨hb,ht⟩ := mem_filter.mp h
    exact ⟨(lt_of_not_ge ht).le,(e.axes v B hb).2.trans_eq (by unfold D; ring)⟩)
  rw [two_mul]
  refine le_trans ?_ (add_le_add hlo hhi)
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun p _ => (sum_filter_add_sum_filter_not J test (G p)).symm)
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuOuterEnergy -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform Topology
namespace H1Tail.Flow.PrimeBox.Slice
variable {x M N Q R F K W : ℝ} {I S P : Finset ℕ} {H : Finset ℤ} {L : Slice}
theorem Box.major_le (e : Box x M N Q R F I S P H) (v : L.Valid x)
    {β c : ℕ → ℝ} (hc : ∀ d ∈ moduli I S, |c d| ≤ 1)
    (hβ : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W) (ξ : ℝ) (p : ℕ)
    {B n : ℕ} (hB : B ∈ quotients L.w (moduli I S)) (hn : n ∈ quotients L.k P) :
    ‖L.major M β c ξ p B n‖ ≤ W := by
  by_cases ho : L.outer p B n
  · rw [major,if_pos ho,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,rowCutoff]
    exact (mul_le_mul (mul_le_mul (hc _ ((mem_quotients v.hw).mp hB))
      (hβ _ ((mem_quotients v.hk).mp hn)) (abs_nonneg _) zero_le_one)
      (norm_separatedCutoff_le ..) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rwa [major,if_neg ho,norm_zero]
theorem Box.major_square (e : Box x M N Q R F I S P H) (v : L.Valid x)
    {β c : ℕ → ℝ} (hc : ∀ d ∈ moduli I S, |c d| ≤ 1)
    (hβ : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W) (ξ : ℝ) :
    (∑ p ∈ I, ∑ B ∈ quotients L.w (moduli I S), ∑ n ∈ quotients L.k P,
      ‖L.major M β c ξ p B n‖^2) ≤ 16*W^2*Q^2*R*N := by
  have hQ := zero_lt_one.trans_le e.hQ
  have hR := zero_lt_one.trans_le e.hR
  have hN := zero_lt_one.trans_le e.hN
  have hw : (1:ℝ) ≤ L.w := by exact_mod_cast v.hw
  have hk : (1:ℝ) ≤ L.k := by exact_mod_cast v.hk
  have hI : (I.card:ℝ) ≤ 2*Q := real_card_le_of_pos_le I (by positivity)
    fun p hp => ⟨(e.grid.prime p hp).1.pos,(e.primes p hp).2⟩
  have hJ : ((quotients L.w (moduli I S)).card:ℝ) ≤ 4*(Q*R) := by
    exact real_card_le_of_pos_le _ (by positivity) fun B hB =>
      ⟨left_positive e.grid v hB,(e.axes v B hB).2.trans
        (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hw) (by norm_num))⟩
  have hP : ((quotients L.k P).card:ℝ) ≤ 2*N := by
    refine real_card_le_of_pos_le _ (by positivity) fun n hn => ⟨?_,?_⟩
    · exact Nat.pos_of_mul_pos_left (e.grid.short _ ((mem_quotients v.hk).mp hn)).1
    exact (quotient_scale v.hk e.shorts n hn).2.trans
      (mul_le_mul_of_nonneg_left (div_le_self hN.le hk) (by norm_num))
  trans ∑ _p ∈ I, ∑ _B ∈ quotients L.w (moduli I S), ∑ _n ∈ quotients L.k P, W^2
  · exact sum_le_sum fun p _ => sum_le_sum fun _ hB => sum_le_sum fun _ hn =>
      pow_le_pow_left₀ (norm_nonneg _) (e.major_le v hc hβ hW ξ p hB hn) 2
  simp only [sum_const,nsmul_eq_mul]
  trans (2*Q)*(4*(Q*R)*(2*N*W^2))
  · gcongr
  exact le_of_eq (by ring)
theorem cauchy (I J P : Finset ℕ) (a b : ℕ → ℕ → ℕ → ℂ) :
    ‖∑ p ∈ I, ∑ B ∈ J, ∑ n ∈ P, a p B n*b p B n‖^2 ≤
      (∑ p ∈ I, ∑ B ∈ J, ∑ n ∈ P, ‖a p B n‖^2) *
      (∑ p ∈ I, ∑ B ∈ J, ∑ n ∈ P, ‖b p B n‖^2) := by
  let T := I ×ˢ J ×ˢ P
  let A := fun t : ℕ × ℕ × ℕ => a t.1 t.2.1 t.2.2
  let B := fun t : ℕ × ℕ × ℕ => b t.1 t.2.1 t.2.2
  have h := norm_sum_le T (fun t => A t*B t)
  simp only [norm_mul] at h
  have hh := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq T (fun t => ‖A t‖) (fun t => ‖B t‖))
  simpa only [T,A,B,sum_product] using hh
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuCutoffLength -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail _root_.HBLayer11.TypeIIIRawMoment.TwinH2.Linnik MeasureTheory
open scoped Classical FourierTransform Topology
namespace H1Tail.Flow.PrimeBox.Slice
variable {x M N Q R F K W : ℝ} {I S P : Finset ℕ} {H : Finset ℤ} {L : Slice}
theorem Box.cutoff (e : Box x M N Q R F I S P H) (v : L.Valid x) {p B n : ℕ}
    (hp : p ∈ I) (hB : B ∈ quotients L.w (moduli I S)) (hn : n ∈ quotients L.k P) :
    tsupport (rowCutoff M L.k B p n) ⊆ Set.Icc 0 (5*M*F/(Q^2*R)) := by
  have hM := zero_lt_one.trans_le e.hM
  have hQ := zero_lt_one.trans_le e.hQ
  have hR := zero_lt_one.trans_le e.hR
  have hF : 0 < F := by linarith only [e.hF]
  have hw := v.hw
  have hx₀ : 0 < Q^2*R/F := by positivity
  have hD : Q^2*R/F ≤ (B:ℝ)*p := calc
    _ = Q*R/F*Q := by ring
    _ ≤ _ := mul_le_mul ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (v.small.1.trans e.hG)).trans (e.axes v B hB).1) (e.primes p hp).1 hQ.le (by positivity)
  have hu : (1:ℝ) ≤ (L.k*n:ℕ) := by
    exact_mod_cast (e.grid.short _ ((mem_quotients v.hk).mp hn)).1
  have hs : -2/(L.k*n:ℕ) ≤ (0:ℝ) := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hs' : (2:ℝ)/(L.k*n:ℕ) ≤ 2 := div_le_self (by norm_num) hu
  intro ξ hξ
  obtain ⟨hl,hh⟩ := separatedCutoff_tsupport_subset (hx₀.trans_le hD) hM
    (-2/(L.k*n:ℕ)) hξ
  refine ⟨(div_nonneg (by linarith only [hs,hM]) (by positivity)).trans hl,hh.trans ?_⟩
  trans (5*M)/((B:ℝ)*p)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [neg_div]
    linarith only [hs',e.hM]
  exact (div_le_div_of_nonneg_left (by positivity) hx₀ hD).trans_eq (by field_simp)
theorem Box.integrand_zero (e : Box x M N Q R F I S P H) (v : L.Valid x)
    (β c f : ℕ → ℝ) (ξ : ℝ) (hξ : ξ ∉ Set.Icc 0 (5*M*F/(Q^2*R))) :
    L.integrand M I S P H β c f ξ = 0 := by
  refine sum_eq_zero fun p hp => sum_eq_zero fun B hB => sum_eq_zero fun n hn => ?_
  have hz : rowCutoff M L.k B p n ξ = 0 := by
    by_contra h
    exact hξ (e.cutoff v hp hB hn (subset_closure h))
  simp only [major,hz,mul_zero,ite_self,zero_mul]
theorem Box.integral_bound (e : Box x M N Q R F I S P H) (v : L.Valid x)
    {β c f : ℕ → ℝ} (hcoef : ∀ p ∈ I, ∀ s ∈ S, c (p*s) = f s) {U : ℝ}
    (hu : ∀ ξ, ‖L.integrand M I S P H β c f ξ‖ ≤ U) :
    ‖L.block M I S P H β c‖ ≤ U*(5*M*F/(Q^2*R)) := by
  have hQ := zero_le_one.trans e.hQ
  have hR := zero_le_one.trans e.hR
  have hM := zero_lt_one.trans_le e.hM
  have hF : 0 < F := by linarith only [e.hF]
  rw [block_integral e.grid v hM (fun h hh => (e.frequencies h hh).1) hcoef β,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (e.integrand_zero v β c f)]
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_Icc.measure_lt_top)
    (fun ξ _ => hu ξ)).trans_eq ?_
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity)]
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuBlockSaving -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Slice
variable {x M N Q R F K W : ℝ} {I S P : Finset ℕ} {H : Finset ℤ} {L : Slice}
theorem Box.integrand_bound (e : Box x M N Q R F I S P H) (v : L.Valid x)
    (raw : Raw x N Q R F K) (hK : 0 ≤ K)
    {β c f : ℕ → ℝ} (hc : ∀ d ∈ moduli I S, |c d| ≤ 1)
    (hf : ∀ s ∈ S, |f s| ≤ 1) (hβ : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W) (ξ : ℝ) :
    ‖L.integrand M I S P H β c f ξ‖ ≤
      sqrt (32*K)*W^2*F*N^2*Q^2*R*x^(-(1/1280:ℝ)) := by
  have hF : 0 < F := by linarith only [e.hF]
  have hR := zero_lt_one.trans_le e.hR
  have hN := zero_lt_one.trans_le e.hN
  have hQ := zero_lt_one.trans_le e.hQ
  have hx := zero_lt_one.trans e.hx
  let a := L.major M β c ξ
  let b := L.minor P S H β f ξ
  let J := quotients L.w (moduli I S)
  let U := quotients L.k P
  have h := (cauchy I J U a b).trans (mul_le_mul (e.major_square v hc hβ hW ξ)
    (e.minor_square v raw hf hβ hW ξ)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans_eq ?_
  have he : x^(-(1/640:ℝ)) = (x^(-(1/1280:ℝ)))^2 := by
    rw [← rpow_mul_natCast hx.le]
    norm_num
  rw [he]
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 32*K)]
  field_simp
  <;> ring
theorem Box.block_bound (e : Box x M N Q R F I S P H) (v : L.Valid x)
    (raw : Raw x N Q R F K) (hK : 0 ≤ K)
    {β c f : ℕ → ℝ} (hcoef : ∀ p ∈ I, ∀ s ∈ S, c (p*s) = f s)
    (hc : ∀ d ∈ moduli I S, |c d| ≤ 1)
    (hf : ∀ s ∈ S, |f s| ≤ 1) (hβ : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W) :
    ‖L.block M I S P H β c‖ ≤
      5*sqrt (32*K)*W^2*M*N^2*F^2*x^(-(1/1280:ℝ)) := by
  have hR := zero_lt_one.trans_le e.hR
  have hQ := zero_lt_one.trans_le e.hQ
  refine (e.integral_bound v hcoef (e.integrand_bound v raw hK hc hf hβ hW)).trans_eq ?_
  field_simp
  <;> ring
theorem Box.rigid_bound (e : Box x M N Q R F I S P H)
    (raw : Raw x N Q R F K) (hK : 0 ≤ K)
    {β c f : ℕ → ℝ} (hcoef : ∀ p ∈ I, ∀ s ∈ S, c (p*s) = f s)
    (hc : ∀ d ∈ moduli I S, |c d| ≤ 1)
    (hf : ∀ s ∈ S, |f s| ≤ 1) (hβ : ∀ u ∈ P, |β u| ≤ W) (hW : 0 ≤ W) :
    ‖rigid x M H P (moduli I S) β c‖ ≤
      (2*limitG x)^4*(5*sqrt (32*K)*W^2*M*N^2*F^2*x^(-(1/1280:ℝ))) := by
  have hM := zero_le_one.trans e.hM
  have hx := zero_lt_one.trans e.hx
  rw [rigid_eq e.grid]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun L hL =>
    e.block_bound (mem_family.mp hL) raw hK hcoef hc hf hβ hW)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_family e.hx.le) (by positivity)
end H1Tail.Flow.PrimeBox.Slice
end
end
/- H1WuRigidReturn -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
private def RigidBound (A : Band) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ i k : ℕ, ∀ ν : ℝ, Active A x i k ν →
    ∀ f : ArithmeticFunction ℝ, BoundedOne f →
    ∀ β : ℕ → ℝ, (∀ n ∈ squared x ν, |β n| ≤ fullLevelHBWeight x) →
    let Q := marks A x i
    let R := part A x k
    let M := x^(1-ν)
    let H := common x M (x^(level x i k))
    ‖rigid x M H (squared x ν) (moduli Q R) β (lifted Q R f)‖ ≤
      C*(fullLevelHBWeight x)^2*x^(1+ν-ρ)
theorem finite_of_rigid {A : Band} (h : RigidBound A) : FiniteBound A := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨C,hC,hc⟩ := common_error
  refine ⟨64*C+B,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop (1:ℝ)] with x hb hx
  intro i k ν ha f hf _ β hβ Q R
  let Y := x^(level x i k)
  let M := x^(1-ν)
  let W := fullLevelHBWeight x
  let P := squared x ν
  let D := moduli Q R
  let c := lifted Q R f
  let z := rigid x M (common x M Y) P D β c
  have hx₀ := zero_lt_one.trans hx
  have hY : 0 < Y := rpow_pos_of_pos hx₀ _
  have hM : 0 < M := rpow_pos_of_pos hx₀ _
  have hW : 0 ≤ W := by unfold W fullLevelHBWeight; positivity
  have hd := moduli_data hx A i k hf.2.1
  have hD (d : ℕ) (h : d ∈ D) : 0 < d ∧ (d:ℝ) ≤ 4*Y ∧ |c d| ≤ 1 :=
    ⟨Nat.cast_pos.mp (hY.trans_le (hd d h).1),(hd d h).2.1,(hd d h).2.2.2⟩
  have h₀ : (D.card : ℝ) ≤ 4*x := by
    have hle : Y ≤ x := by
      have hv : level x i k ≤ 5/9 := (ha.exponents hx).2.2.2.2.2.2.2
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le
        (show level x i k ≤ 1 by linarith only [hv])
    exact real_card_le_of_pos_le D (by positivity) fun d h =>
      ⟨(hD d h).1,(hD d h).2.1.trans (mul_le_mul_of_nonneg_left hle (by norm_num))⟩
  have h₁ : (P.card : ℝ) ≤ 2*x := by
    have hν := (ha.exponents hx).2.2.2.2.2.1
    refine (short_card hx₀.le ν).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (show ν ≤ 1 by linarith only [hν])
  have hbig : 1 ≤ x^(1+ν-ρ) := one_le_rpow hx.le
    (by unfold ρ; linarith only [ha.lower,κ_pos])
  have herr : |finiteModes x M P D β c - z.re| ≤ 64*C*W^2*x^(1+ν-ρ) := calc
    _ ≤ (D.card : ℝ)^2*(P.card : ℝ)^2*(W^2*(C/x^6)) :=
      common_total hD hβ hW (by positivity) (hc hx.le hM hY)
    _ ≤ (4*x)^2*(2*x)^2*(W^2*(C/x^6)) := by gcongr
    _ = 64*C*W^2/x^2 := by field_simp; ring
    _ ≤ 64*C*W^2 := div_le_self (by positivity) (one_le_pow₀ hx.le)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hbig
  have hRe : z.re ≤ B*W^2*x^(1+ν-ρ) :=
    (Complex.re_le_norm z).trans (hb i k ν ha f hf.2.1 β hβ)
  change finiteModes x M P D β c ≤ (64*C+B)*W^2*x^(1+ν-ρ)
  linarith only [(abs_le.mp herr).2,hRe]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuThreeLongDone -/
section
noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
theorem saving_budget {x : ℝ} (hx : 1 < x) (K W ν : ℝ) :
    (2*limitG x)^4*(5*sqrt (32*K)*W^2*x^(1-ν)*(x^ν)^2*(x^(κ/100))^2*x^(-(1/1280:ℝ))) ≤
      80*sqrt (32*K)*W^2*x^(1+ν-ρ) := by
  have hx₀ := zero_lt_one.trans hx
  let t := 4*ρ*4+(1-ν)+ν*2+κ/100*2+ -(1/1280:ℝ)
  have he : t ≤ 1+ν-ρ := by unfold t ρ κ; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx.le he) (by positivity))
  unfold limitG t
  simp only [rpow_add hx₀,rpow_mul_natCast hx₀.le]
  rw [show x^(4*ρ*4) = (x^(4*ρ))^4 by rw [← rpow_mul_natCast hx₀.le]; norm_num,
    show x^(ν*2) = (x^ν)^2 by rw [← rpow_mul_natCast hx₀.le]; norm_num,
    show x^(κ/100*2) = (x^(κ/100))^2 by rw [← rpow_mul_natCast hx₀.le]; norm_num]
  exact le_of_eq (by ring)
end H1Tail.Flow.PrimeBox
end
end


noncomputable section
open Filter Finset Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail _root_.HBLayer11.TypeIIIRawMoment.H1Tail.Flow _root_.HBLayer11.TypeIIIRawMoment.H1Tail.Flow.PrimeBox _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.TwinH2 _root_.HBLayer11.TypeIIIRawMoment.H1AWu _root_.HBLayer11.TypeIIIRawMoment.H1Tail.Flow.PrimeBox.Slice
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators FourierTransform

noncomputable section
open Finset Filter Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
        rfl

end TailAboveNonzero
end

namespace TailAboveRaw


private theorem box_data (x a b : ℝ) :
    Uniform.box x a b =
    (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b) := by
  ext q
  simp only [Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,H1AWu.chenAngle,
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



private def PrintedLongMode : Prop :=
  ∀ N:ℕ,∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∀ᶠ x:ℝ in atTop,∀ i k:ℕ,∀ ν:ℝ,19*(1/2000000)/20≤ν→
  ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
  1-1/2000000<2*(min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))+log ((2^k:ℕ):ℝ)/log x)+ν→
  let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
  let d:ℝ:=(2-4*a)/3-1/1000000;
  let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
  S.Nonempty→ E.Nonempty→
  let V(f:ArithmeticFunction ℝ)(Q:ℝ):=(∀ n,|f n|≤1)∧∀ n,f n≠0→(n:ℝ)≤Q;
  ∀ w:ArithmeticFunction ℝ,V w (x^d)→
  (∀ Q R:ℝ,1≤Q→1≤R→Q*R=x^d→∃ f g,V f Q∧V g R∧w=f*g)→
  (∃ J:Finset ℕ,2∉J∧∀ n,w n≠0→n.primeFactors⊆J)→
  let z:=x^(1/log (log x));
  let A:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let P:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime A)).filter Squarefree;
  let W:=((1+log (2*x))*(log x)^2)^12;
  ∀ β:ℕ→ℝ,(∀ n∈P,|β n|≤W)→
  let Q:=(S×ˢE).image (fun e=>e.1*e.2);
  let c(j:ℕ):=∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2;
  let M:=x^(1-ν);
  let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
  let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
  let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
  if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
  (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
  (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
  if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤W^2*x^(1+ν)/(log x)^N

private theorem long_moduli_ne_zero {x : ℝ} (hx : 1 < x) (A : Band) (i k : ℕ)
    {w : ArithmeticFunction ℝ} (hw : BoundedOne w) :
    ∀ m ∈ moduli (marks A x i) (part A x k), m ≠ 0 := by
  intro m hm
  exact (Nat.cast_pos.mp ((rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le
    (moduli_data hx A i k hw m hm).1)).ne'

set_option maxHeartbeats 2200000 in
theorem printed_long_mode (modes : ∀ A : Band, ∀ N : ℕ, Modes A N) : PrintedLongMode := by
  intro N a b ha hab hb narrow
  let A : Band := ⟨a,b,ha,hab,hb,narrow⟩
  filter_upwards [modes A N,eventually_gt_atTop (1:ℝ)] with x hMode hx
  intro i k ν hlo hhi hSep S d E hS hE V w hw hSplit hOdd z K P W β hβ Q c M
  have hd : 0 ≤ d := by dsimp only [d]; linarith only [hab,hb]
  have hw' : WellFactorable w (x^(Uniform.level A.a)) := by
    refine ⟨one_le_rpow hx.le hd,hw.1,hw.2,?_⟩
    intro U V hU hV hUV
    obtain ⟨f,g,hf,hg,he⟩ := hSplit U V hU hV hUV
    exact ⟨f,g,hf.1,hf.2,hg.1,hg.2,he⟩
  have hS' : marks A x i = S := by
    simp only [marks,box_data,hardHBWuFirstDyadicIndex,A,S]
  have hP : squared x ν = P := by
    simp only [squared,fullLevelShortSupport,rough_product_eq,roughSiftingThreshold,P,K,z]
  have hM : 0 < M := rpow_pos_of_pos (zero_lt_one.trans hx) _
  have hκ : κ/10 = (1:ℝ)/20000000 := by norm_num [κ]
  have hE' : part A x k = E := by rfl
  have h := hMode i k ν ⟨hS'.symm ▸ hS,hE'.symm ▸ hE,hlo,
    by simpa only [hκ,wuTailBoxExponent,wuMarkExponent] using hhi,hSep⟩ w hw' hOdd β (hP.symm ▸ hβ)
  dsimp only at h
  rw [TailAboveNonzero.printed_eq hM _ _ _ _ (long_moduli_ne_zero hx A i k hw.1)] at h
  simpa only [hS',hP,part,H1Tail.Flow.PrimeBox.residual,Uniform.level,moduli,lifted,
    TailAboveNonzero.printed,A,d,E,Q,c,M,W,fullLevelHBWeight] using h

private def PrintedRaw : Prop :=
  ∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;
  let F:=x^e;
  x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
  (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))

private def PrintedScales : Prop :=
  ∀ t ν q r e : ℝ, 0 ≤ e → t ≤ 2/5 → ν ≤ (3*t-1)/2+10*e → q ≤ t+e → r ≤ (2-4*t)/3-99*e →
  2*q+r≤14/15∧(5/2)*ν+q+(5/2)*r≤59/60∧(5/4)*ν+(3/2)*q+2*r≤119/120

private theorem margin_of_scales (scales : PrintedScales) {A : Band} {x ν : ℝ} {i j : ℕ} (ha : Active A x i j ν)
    (hx : 1 < x) (htwo : 2 ≤ x^(κ/100)) :
    let t := wuTailBoxExponent x (2^i)
    let r := exponent x j
    let N := x^ν
    let Q := x^t
    let R := x^r
    x^(8*(κ/100)) ≤ N ∧ 1 ≤ Q ∧ 1 ≤ R ∧ Q^2*R ≤ x^(1-1/320:ℝ) ∧
      N^(5/2:ℝ)*Q*R^(5/2:ℝ) ≤ x^(1-1/320:ℝ) ∧
      N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ) ≤ x^(1-1/320:ℝ) := by
  intro t r N Q R
  obtain ⟨ht₀,ht,hr₀,hr,hν,_,_,_⟩ := ha.exponents hx
  have hx₀ := zero_lt_one.trans hx
  have he := κ_pos
  have hν' : ν ≤ (3*t-1)/2+κ/10 := ha.upper
  change 1/3+κ/2 < t at ht₀
  change t ≤ 2/5 at ht
  change 49/1000 < r at hr₀
  change r ≤ (2-4*t)/3-κ at hr
  obtain ⟨hd,hg,hb⟩ := scales t ν t r (κ/100)
    (by positivity) ht (by linarith only [hν'])
    (by linarith only [he]) (by linarith only [he,hr])
  have hQ : 1 ≤ Q := one_le_rpow hx.le (by linarith only [ht₀,he])
  have hR : 1 ≤ R := one_le_rpow hx.le (by linarith only [hr₀])
  refine ⟨rpow_le_rpow_of_exponent_le hx.le (by linarith only [he,hν]),hQ,hR,?_,?_,?_⟩
  · unfold Q R
    rw [← rpow_two,← rpow_mul hx₀.le,← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hd])
  · unfold N Q R
    rw [← rpow_mul hx₀.le,← rpow_mul hx₀.le,← rpow_add hx₀,← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hg])
  apply ThreeLong.aboveCut_liSmallFactor_exceptional hx he ht hν' rfl hR hQ htwo
  · exact (rpow_le_rpow_of_exponent_le hx.le hr).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  unfold Q R
  rw [← rpow_two,← rpow_mul hx₀.le,← rpow_mul hx₀.le,← rpow_mul hx₀.le,
    ← rpow_add hx₀,← rpow_add hx₀]
  exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hb])


private def rows_equiv : FouvrySmallFactorRow ≃ ℕ × ℕ × ℤ where
  toFun z := (z.u,z.s,z.h)
  invFun z := ⟨z.1,z.2.1,z.2.2⟩
  left_inv z := by cases z; rfl
  right_inv z := by rcases z with ⟨u,s,h⟩; rfl

set_option maxHeartbeats 2000000 in
theorem raw_of_printed (estimate : PrintedRaw) (scales : PrintedScales) :
    ∃ K > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ {A : Band} {i j : ℕ} {ν : ℝ},
      Active A x i j ν →
      Slice.Raw x (x^ν) (x^(wuTailBoxExponent x (2^i))) (x^(exponent x j)) (x^(κ/100)) K := by
  obtain ⟨K,hK,hAt⟩ := estimate
  refine ⟨K,hK,?_⟩
  have hη : 0 < κ/100 := div_pos κ_pos (by norm_num)
  filter_upwards [hAt,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (2:ℝ)] with x hAt hx htwo
  intro A i j ν ha d P S H T D h I J hI hJ a W hW hw
  obtain ⟨hN,hQ,hR,hDiag,hReg,hExc⟩ := margin_of_scales scales ha hx htwo
  let U n := (T n).map rows_equiv.toEmbedding
  let w (n : ℕ) (z : ℕ × ℕ × ℤ) := a n (rows_equiv.symm z)
  have hRows : ∀ n ∈ P, ∀ z ∈ U n,
      z.1 ∈ P ∧ z.2.1 ∈ S ∧ z.2.2 ∈ H ∧ z.2.2 ≠ 0 ∧ (n:ℤ) ≠ z.1 ∧ IsCoprime (z.1:ℤ) n := by
    intro n hn z hz
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hz
    obtain ⟨hU,hS,hH⟩ := h.mem n hn r hr
    obtain ⟨he,hnr,hcoprime⟩ := h.prim n hn r hr
    exact ⟨hU,hS,hH,he,
      by simpa only [Equiv.toEmbedding_apply,rows_equiv,Equiv.coe_fn_mk,Nat.cast_one,one_mul] using hnr,
      by simpa only [Equiv.toEmbedding_apply,rows_equiv,Equiv.coe_fn_mk,Nat.cast_one,one_mul] using hcoprime⟩
  have hWeight : ∀ n ∈ P, ∀ z ∈ U n, ‖w n z‖ ≤ W := by
    intro n hn z hz
    obtain ⟨r,hr,rfl⟩ := mem_map.mp hz
    simpa only [w,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hw n hn r hr
  have hBound := hAt (x^ν) (x^(wuTailBoxExponent x (2^i))) (x^(exponent x j)) D
    hN hQ hR h.hD h.hDQR hDiag hReg hExc d h.hd₀ h.hd₀F P S I J H
    h.hP h.hS h.hH hI hJ U hRows w W hW hWeight
  dsimp only [fouvrySmallFactorRawSquare,fouvrySmallFactorFixedSquare,U]
  simp only [U,sum_map,w,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at hBound
  simpa only [rows_equiv,Equiv.coe_fn_mk,FouvrySmallFactorRow.phase,wPhaseInverse,
    Nat.cast_one,one_mul] using hBound

theorem rigid_of_raw (estimate : PrintedRaw) (scales : PrintedScales) (A : Band) : RigidBound A := by
  obtain ⟨K,hK,hraw⟩ := raw_of_printed estimate scales
  refine ⟨80*sqrt (32*K),by positivity,?_⟩
  filter_upwards [Slice.eventually_box,hraw,eventually_gt_atTop (1:ℝ)] with x e raw hx
  intro i k ν ha f hf β hβ Q R M H
  have hW : 0 ≤ fullLevelHBWeight x := by unfold fullLevelHBWeight; positivity
  have hc : ∀ d ∈ moduli Q R, |lifted Q R f d| ≤ 1 :=
    fun d hd => (moduli_data hx A i k hf d hd).2.2.2
  have hcoef : ∀ p ∈ Q, ∀ s ∈ R, lifted Q R f (p*s) = f s :=
    fun p hp s hs => lifted_mul hx f hp hs
  exact ((e ha).rigid_bound (raw ha) hK.le hcoef hc (fun s _ => hf s) hβ hW).trans
    (saving_budget hx K (fullLevelHBWeight x) ν)

theorem long_mode_of_raw (estimate : PrintedRaw) (scales : PrintedScales) : PrintedLongMode :=
  printed_long_mode (fun A N => modes_of_finite A (finite_of_rigid (rigid_of_raw estimate scales A)) N)


private def longCoeff (S E : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) :=
  ∑ e ∈ (S ×ˢ E).filter (fun e => e.1*e.2=d), w e.2

private theorem long_grid {x t r ν : ℝ} {S E P : Finset ℕ} (hx : 1 < x)
    (h2 : 2 < x^(1/9:ℝ)) (ht : 1/3 < t) (hr : r ≤ (2-4*t)/3-κ)
    (hν : 19*κ/20 ≤ ν)
    (hs : ∀ q ∈ S, q.Prime ∧ (q:ℝ) ∈ Set.Icc (x^t) (2*x^t))
    (he : ∀ d ∈ E, d.Coprime 2 ∧ (d:ℝ) ∈ Set.Icc (x^r) (2*x^r))
    (hp : ∀ n ∈ P, Squarefree n ∧ (n:ℝ) ∈ Set.Icc (x^ν) (2*x^ν)) :
    Grid x S E P := by
  have hx₀ := zero_lt_one.trans hx
  have hsmall (n : ℕ) (hn : n ∈ E) : 0 < n ∧ ∀ q ∈ S, n < q := by
    have hgap : (1:ℝ)/9+r ≤ t := by linarith only [ht,hr,κ_pos]
    refine ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (he n hn).2.1),?_⟩
    intro q hq
    have hlt : (n : ℝ) < (q : ℝ) := by
      refine (he n hn).2.2.trans_lt ((mul_lt_mul_of_pos_right h2 (rpow_pos_of_pos hx₀ r)).trans_le ?_)
      rw [← rpow_add hx₀]
      exact (rpow_le_rpow_of_exponent_le hx.le hgap).trans (hs q hq).2.1
    exact_mod_cast hlt
  refine ⟨?_,hsmall,?_,?_⟩
  · intro q hq
    exact ⟨(hs q hq).1,(rpow_lt_rpow_of_exponent_lt hx
      (show 4*ρ < t by unfold ρ κ; linarith)).trans_le (hs q hq).2.1⟩
  · intro n hn
    exact ⟨Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hp n hn).2.1),
      (hp n hn).1,(rpow_lt_rpow_of_exponent_lt hx
        (show 4*ρ < ν by unfold ρ κ at *; linarith)).trans_le (hp n hn).2.1⟩
  · rintro ⟨p,u⟩ hp' ⟨q,v⟩ hq' h
    obtain ⟨hp,hu⟩ := mem_product.mp hp'
    obtain ⟨hq,hv⟩ := mem_product.mp hq'
    change p*u = q*v at h
    have hp0 := (hs p hp).1
    have hdiv : p ∣ q*v := h ▸ dvd_mul_right p u
    have hpq : p=q := by
      rcases hp0.dvd_mul.mp hdiv with hq0 | hv0
      · exact ((Nat.dvd_prime (hs q hq).1).mp hq0).resolve_left hp0.ne_one
      exact (((hsmall v hv).2 p hp).not_ge (Nat.le_of_dvd (hsmall v hv).1 hv0)).elim
    subst q
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp0.pos h)

private theorem long_lifted_apply {x : ℝ} {S E P : Finset ℕ} (g : Grid x S E P)
    (w : ℕ → ℝ) {q d : ℕ} (hq : q∈S) (hd : d∈E) :
    longCoeff S E w (q*d) = w d := by
  have h : (q,d)∈S ×ˢ E := mem_product.mpr ⟨hq,hd⟩
  have he : (S ×ˢ E).filter (fun p => p.1*p.2=q*d) = {(q,d)} := by
    ext p
    rw [mem_filter,mem_singleton]
    exact ⟨fun hp => g.inj hp.1 h hp.2,fun hp => hp.symm ▸ ⟨h,rfl⟩⟩
  rw [longCoeff,he,sum_singleton]

private theorem long_moduli_data {x t r : ℝ} {S E P : Finset ℕ} (hx : 1<x)
    (h2 : 2<x^(1/9:ℝ)) (ht : (1:ℝ)/3<t) (g : Grid x S E P)
    (hs : ∀ q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))
    (he : ∀ d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))
    {w : ℕ → ℝ} (hw : ∀ d∈E,|w d|≤1) :
    ∀ d∈moduli S E,x^(t+r)≤(d:ℝ)∧(d:ℝ)≤4*x^(t+r)∧d.Coprime 2∧|longCoeff S E w d|≤1 := by
  intro d hd
  obtain ⟨⟨q,v⟩,h,rfl⟩ := mem_image.mp hd
  obtain ⟨hq,hv⟩ := mem_product.mp h
  obtain ⟨hp,hqL,hqU⟩ := hs q hq
  obtain ⟨hvOdd,hvL,hvU⟩ := he v hv
  have hqOdd : q.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by
    intro hh
    have hq2 := h2.trans_le ((rpow_le_rpow_of_exponent_le hx.le
      (show (1:ℝ)/9≤t by linarith)).trans hqL)
    norm_num [hh] at hq2)
  rw [long_lifted_apply g w hq hv,rpow_add (zero_lt_one.trans hx),Nat.cast_mul]
  refine ⟨mul_le_mul hqL hvL (by positivity) (by positivity),?_,hqOdd.mul_left hvOdd,hw v hv⟩
  exact (mul_le_mul hqU hvU (by positivity) (by positivity)).trans_eq (by ring)

private theorem long_power_from_raw :
∀ K>(0:ℝ),∃ C>(0:ℝ),∀ᶠ x:ℝ in atTop,
 (∀ N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;
  let F:=x^e;
  x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
  (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)))→
 ∀ t r ν:ℝ,
 1/3<t→t≤2/5→49/1000<r → r≤(2-4*t)/3-1/2000000→
 19/40000000≤ν→ν≤(3*t-1)/2+1/20000000→1-1/2000000<2*(t+r)+ν→
 ∀ S E:Finset ℕ,
 (∀q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))→
 (∀d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))→
 let z:=x^(1/log (log x));
 let A:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let P:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime A)).filter Squarefree;
 ∀ (w β:ℕ→ℝ)(W:ℝ),0≤W→(∀d∈E,|w d|≤1)→(∀n∈P,|β n|≤W)→
 let Q:=(S×ˢE).image (fun e=>e.1*e.2);
 let c(j:ℕ):=∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2;
 let M:=x^(1-ν);
 let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
 let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
 let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
 let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
   if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
 (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
 (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
   if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2*x^(1+ν-1/20000000000)
 := by
  intro K hK
  obtain ⟨A,hA,hT⟩ := truncation
  obtain ⟨B,hB,hU⟩ := common_error
  let C := 80*sqrt (32*K)+64*B+(rareCost+64*A)
  refine ⟨C,by dsimp [C]; have := rareCost_pos; positivity,?_⟩
  filter_upwards [bad_power,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num [κ,ρ] : 0<κ/100-ρ)).eventually_ge_atTop 16,
    (tendsto_rpow_atTop (by norm_num [κ] : 0<κ/100)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/9)).eventually_ge_atTop 3]
    with x hBad hx h16 hTwo hLarge
  intro raw t r ν ht ht' hr hr' hν hν' hsep S E hs he z E₀ P w β W hW hw hβ
  intro Q c M Bump mass D row
  have hx₀ := zero_lt_one.trans hx
  let N := x^ν
  let U := x^t
  let V := x^r
  let Z := x^(t+r)
  let F := x^(κ/100)
  let H := common x M Z
  have hv : t+r ≤ 5/9 := by linarith only [ht,hr',κ_pos]
  have hn : ν ≤ 1/8 := by linarith only [ht',hν']
  have hlo : 19*κ/20≤ν := by convert hν using 1 <;> norm_num [κ]
  have hκ : κ/10=(1:ℝ)/20000000 := by norm_num [κ]
  have hupp : ν≤(3*t-1)/2+κ/10 := by simpa only [hκ] using hν'
  have hrup : r≤(2-4*t)/3-κ := hr'
  have hM : 1≤M := one_le_rpow hx.le (by linarith only [hn])
  have hN : 1≤N := one_le_rpow hx.le (by linarith only [hlo,κ_pos])
  have hU₀ : 1≤U := one_le_rpow hx.le (by linarith)
  have hV : 1≤V := one_le_rpow hx.le (by linarith)
  have hZ : 0<Z := rpow_pos_of_pos hx₀ _
  have hM₀ : 0<M := zero_lt_one.trans_le hM
  have hPexact : squared x ν=P := by
    simp only [squared,fullLevelShortSupport,rough_product_eq,roughSiftingThreshold,P,E₀,z]
  have hp (n : ℕ) (hn : n∈P) : Squarefree n ∧ (n:ℝ)∈Set.Icc (x^ν) (2*x^ν) := by
    obtain ⟨hn,hSq⟩ := Finset.mem_filter.mp hn
    obtain ⟨_,hn⟩ := Finset.mem_filter.mp hn
    exact ⟨hSq,hn.1.le,hn.2.1⟩
  have hlarge : 2<x^(1/9:ℝ) := (by norm_num : (2:ℝ)<3).trans_le hLarge
  have g := long_grid hx hlarge ht hrup hlo hs he hp
  have hgF : limitG x≤F := rpow_le_rpow_of_exponent_le hx.le (by norm_num [κ,ρ])
  have hsmall : F≤U*V := by
    dsimp only [F,U,V]
    rw [← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by norm_num [κ]; linarith only [ht,hr])
  have hBox : Slice.Box x M N U V F S E P H :=
    ⟨g,hx,hM,hN,hU₀,hV,hTwo,hgF,hsmall,fun q hq=>(hs q hq).2,
      fun d hd=>(he d hd).2,fun n hn=>(hp n hn).2,fun h hh=>by
        obtain ⟨hne,hb⟩ := common_mem hx.le hM₀ hh
        exact ⟨hne,hb.trans (frequency_scale hx h16 t r ν)⟩⟩
  have hD (d : ℕ) (hd : d∈Q) :
      Z≤(d:ℝ)∧(d:ℝ)≤4*Z∧d.Coprime 2∧|c d|≤1 :=
    long_moduli_data hx hlarge ht g hs he hw d hd
  have hpos (d : ℕ) (hd : d∈Q) : 0<d :=
    Nat.cast_pos.mp (hZ.trans_le (hD d hd).1)
  have hPc (n : ℕ) (hn : n∈P) : 0<n :=
    Nat.cast_pos.mp ((rpow_pos_of_pos hx₀ _).trans_le (hp n hn).2.1)
  have hQcard : (Q.card:ℝ)≤4*x := by
    have hZx : Z≤x := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (show t+r≤1 by linarith)
    exact real_card_le_of_pos_le Q (by positivity) (fun d hd=>
      ⟨hpos d hd,(hD d hd).2.1.trans (mul_le_mul_of_nonneg_left hZx (by norm_num))⟩)
  have hPcard : (P.card:ℝ)≤2*x := by
    have hNx : N≤x := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (show ν≤1 by linarith)
    exact real_card_le_of_pos_le P (by positivity) (fun n hn=>
      ⟨hPc n hn,(hp n hn).2.2.trans (mul_le_mul_of_nonneg_left hNx (by norm_num))⟩)
  have hBig : 1≤x^(1+ν-ρ) := one_le_rpow hx.le (by unfold ρ; linarith only [hlo,κ_pos])
  have hcount (J : ℝ) (hJ : 0≤J) : (Q.card:ℝ)^2*(P.card:ℝ)^2*(J/x^6)≤64*J*x^(1+ν-ρ) := calc
    _ ≤ (4*x)^2*(2*x)^2*(J/x^6) := by gcongr
    _ = 64*J/x^2 := by field_simp; ring
    _ ≤ 64*J := div_le_self (by positivity) (one_le_pow₀ hx.le)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hBig
  obtain ⟨hdiag,hreg,hexc⟩ : 2*t+r≤14/15∧(5/2)*ν+t+(5/2)*r≤59/60∧
      (5/4)*ν+(3/2)*t+2*r≤119/120 := by
    refine ⟨?_,?_,?_⟩ <;> linarith only [ht',hupp,hrup,κ_pos]
  have hNmin : x^(8*(κ/100))≤N := rpow_le_rpow_of_exponent_le hx.le (by linarith only [hlo,κ_pos])
  have hGdiag : U^2*V≤x^(1-1/320:ℝ) := by
    unfold U V
    rw [← rpow_two,← rpow_mul hx₀.le,← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hdiag])
  have hGreg : N^(5/2:ℝ)*U*V^(5/2:ℝ)≤x^(1-1/320:ℝ) := by
    unfold N U V
    rw [← rpow_mul hx₀.le,← rpow_mul hx₀.le,← rpow_add hx₀,← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hreg])
  have hGexc : N^(5/4:ℝ)*U^(3/2:ℝ)*V^2*(N^2*V)^(1/64:ℝ)≤x^(1-1/320:ℝ) := by
    apply ThreeLong.aboveCut_liSmallFactor_exceptional hx (show 0<κ from κ_pos) ht' hupp rfl hV hU₀ hTwo
    · exact (rpow_le_rpow_of_exponent_le hx.le hrup).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    unfold U V
    rw [← rpow_two,← rpow_mul hx₀.le,← rpow_mul hx₀.le,← rpow_mul hx₀.le,
      ← rpow_add hx₀,← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith only [hexc])
  have raw' : Slice.Raw x N U V F K := by
    intro d P' S' H' T' D' h I' J' hI' hJ' a W' hW' hw'
    let L n := (T' n).map rows_equiv.toEmbedding
    let b (n : ℕ) (z : ℕ×ℕ×ℤ) := a n (rows_equiv.symm z)
    have hRows : ∀ n∈P',∀ z∈L n,z.1∈P'∧z.2.1∈S'∧z.2.2∈H'∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n := by
      intro n hn z hz
      obtain ⟨r,hr,rfl⟩ := mem_map.mp hz
      obtain ⟨h₁,h₂,h₃⟩ := h.mem n hn r hr
      obtain ⟨h₄,h₅,h₆⟩ := h.prim n hn r hr
      exact ⟨h₁,h₂,h₃,h₄,
        by simpa only [Equiv.toEmbedding_apply,rows_equiv,Equiv.coe_fn_mk,Nat.cast_one,one_mul] using h₅,
        by simpa only [Equiv.toEmbedding_apply,rows_equiv,Equiv.coe_fn_mk,Nat.cast_one,one_mul] using h₆⟩
    have hWeight : ∀ n∈P',∀ z∈L n,‖b n z‖≤W' := by
      intro n hn z hz
      obtain ⟨r,hr,rfl⟩ := mem_map.mp hz
      simpa only [b,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hw' n hn r hr
    have hBound := raw N U V D' hNmin hU₀ hV h.hD h.hDQR hGdiag hGreg hGexc
      d h.hd₀ h.hd₀F P' S' I' J' H' h.hP h.hS h.hH hI' hJ' L hRows b W' hW' hWeight
    dsimp only [fouvrySmallFactorRawSquare,fouvrySmallFactorFixedSquare,L]
    simp only [L,sum_map,b,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at hBound
    simpa only [rows_equiv,Equiv.coe_fn_mk,FouvrySmallFactorRow.phase,wPhaseInverse,
      Nat.cast_one,one_mul] using hBound
  have hCoeff (p : ℕ) (hp : p∈S) (e : ℕ) (he : e∈E) : c (p*e)=w e :=
    long_lifted_apply g w hp he
  have hRigid := ((hBox.rigid_bound raw' hK.le hCoeff
    (fun d hd=>(hD d hd).2.2.2) hw hβ hW).trans (saving_budget hx K W ν))
  let Z₁ := rigid x M H P Q β c
  have hm : |finiteModes x M P Q β c-Z₁.re|≤64*B*W^2*x^(1+ν-ρ) := calc
    _ ≤ (Q.card:ℝ)^2*(P.card:ℝ)^2*(W^2*(B/x^6)) :=
      common_total (fun d hd=>⟨hpos d hd,(hD d hd).2.1,(hD d hd).2.2.2⟩)
        hβ hW (by positivity) (hU hx.le hM₀ hZ)
    _ = W^2*((Q.card:ℝ)^2*(P.card:ℝ)^2*(B/x^6)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hcount B hB.le) (sq_nonneg W)).trans_eq (by ring)
  have htr : |smoothWNonzeroMode M P Q β c (-2)-finiteModes x M P Q β c|≤
      (rareCost+64*A)*W^2*x^(1+ν-ρ) := by
    refine (total_decomposition (x := x) (M := M) (by positivity : 0≤A/x^6)
      (fun d hd=>⟨hpos d hd,(hD d hd).2.2⟩) hβ hW (hT hx.le hM₀)).trans ?_
    exact (mul_le_mul_of_nonneg_left (add_le_add
      (hPexact ▸ hBad ν (t+r) hlo hn hv Q (fun d hd=>⟨(hD d hd).1,(hD d hd).2.1⟩))
      (hcount A hA.le)) (sq_nonneg W)).trans_eq (by ring)
  have hR : Z₁.re≤80*sqrt (32*K)*W^2*x^(1+ν-ρ) := (Complex.re_le_norm Z₁).trans hRigid
  have hfull : smoothWNonzeroMode M P Q β c (-2)≤C*W^2*x^(1+ν-ρ) := by
    dsimp only [C]
    linarith only [(abs_le.mp htr).2,(abs_le.mp hm).2,hR]
  have hprint := TailAboveNonzero.printed_eq hM₀ P Q β c (fun d hd=>(hpos d hd).ne')
  rw [hprint] at hfull
  have hrho : ρ=(1:ℝ)/20000000000 := by norm_num [ρ,κ]
  rw [hrho] at hfull
  exact hfull


end TailAboveRaw
end
end TypeIIIRawMoment

open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform
namespace Return11

private def firstPart : Prop :=
  ∃ K>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;
  let F:=x^e;
  x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
  (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))

private def secondPart : Prop :=
  ∀ t ν q r e : ℝ, 0 ≤ e → t ≤ 2/5 → ν ≤ (3*t-1)/2+10*e → q ≤ t+e → r ≤ (2-4*t)/3-99*e →
  2*q+r≤14/15∧(5/2)*ν+q+(5/2)*r≤59/60∧(5/4)*ν+(3/2)*q+2*r≤119/120

theorem combineBounds : firstPart → secondPart → previousEstimate :=
  TypeIIIRawMoment.TailAboveRaw.long_mode_of_raw
end Return11
end HBLayer11

namespace HBScales
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
private def claim : Prop :=
  ∀ t ν q r e : ℝ, 0 ≤ e → t ≤ 2/5 → ν ≤ (3*t-1)/2+10*e → q ≤ t+e → r ≤ (2-4*t)/3-99*e →
  2*q+r≤14/15∧(5/2)*ν+q+(5/2)*r≤59/60∧(5/4)*ν+(3/2)*q+2*r≤119/120
theorem established : claim := by
  intro t ν q r e he ht hν hq hr
  exact ⟨by linarith only [he,ht,hq,hr],by linarith only [he,ht,hν,hq,hr],
    by linarith only [he,ht,hν,hq,hr]⟩
end HBScales

open Filter Finset Real
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval

theorem generic_long_power_exact :
∀ K>(0:ℝ),∃ C>(0:ℝ),∀ᶠ x:ℝ in atTop,
 (∀ N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;
  let F:=x^e;
  x^(8*e)≤N→1≤Q→1≤R→1≤D→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d:ℕ,0<d→(d:ℝ)≤F→∀ (P S I J:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→(∀ r∈I,(r:ℝ)∈Set.Icc Q (2*Q))→
  (∀ k∈J,(k:ℝ)∈Set.Icc D (2*D))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈I,∑ k∈J,∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2)≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ)))→
 ∀ t r ν:ℝ,
 1/3<t→t≤2/5→49/1000<r → r≤(2-4*t)/3-1/2000000→
 19/40000000≤ν→ν≤(3*t-1)/2+1/20000000→1-1/2000000<2*(t+r)+ν→
 ∀ S E:Finset ℕ,
 (∀q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))→
 (∀d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))→
 let z:=x^(1/log (log x));
 let A:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
 let P:=((Icc 1 ⌊2*x^ν⌋₊).filter (fun n:ℕ=>x^ν<(n:ℝ)∧(n:ℝ)≤2*x^ν∧n.Coprime A)).filter Squarefree;
 ∀ (w β:ℕ→ℝ)(W:ℝ),0≤W→(∀d∈E,|w d|≤1)→(∀n∈P,|β n|≤W)→
 let Q:=(S×ˢE).image (fun e=>e.1*e.2);
 let c(j:ℕ):=∑ e∈(S×ˢE).filter (fun e=>e.1*e.2=j),w e.2;
 let M:=x^(1-ν);
 let B:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
 let F:=((𝓕 (fun s:ℝ=>(B s:ℂ))) (0:ℝ)).re;
 let D:Finset ℕ:=Q.filter (fun d:ℕ=>Int.gcd (-2) (d:ℤ)=1);
 let R(m:ℕ):=∑ d∈D,if m.Coprime d then c d*∑ n∈P,
   if Int.ModEq (↑d:ℤ) ((m:ℤ)*n) (-2) then β n else 0 else 0;
 (∑ m∈Icc 0 ⌈3*M⌉₊,B ((m:ℝ)/M)*R m^2) - M*F*
 (∑ d∈D,∑ e∈D,(c d*c e/(d.lcm e:ℝ))*∑ n∈P,∑ k∈P,
   if n.Coprime d∧k.Coprime e∧Nat.ModEq (d.gcd e) n k then β n*β k else 0)≤C*W^2*x^(1+ν-1/20000000000) :=
  HBLayer11.TypeIIIRawMoment.TailAboveRaw.long_power_from_raw

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 :=
  generic_long_power_exact
