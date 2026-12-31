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
noncomputable section
open Filter Finset Real _root_.HBLayer11.TypeIIIRawMoment.H1Tail _root_.HBLayer11.TypeIIIRawMoment.H1Tail.Flow _root_.HBLayer11.TypeIIIRawMoment.H1Tail.Flow.PrimeBox _root_.HBLayer11.TypeIIIRawMoment.H1Tail.TypeIII _root_.HBLayer11.TypeIIIRawMoment.H1LowTail
open _root_.HBLayer11.TypeIIIRawMoment.H1ShellCounts _root_.HBLayer11.TypeIIIRawMoment.H1Transfer _root_.HBLayer11.TypeIIIRawMoment.TwinH2 _root_.HBLayer11.TypeIIIRawMoment.H1AWu
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open _root_.HBLayer11.TypeIIIRawMoment.MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators FourierTransform

namespace TailAboveRaw


private theorem box_data (x a b : ℝ) :
    Uniform.box x a b =
    (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b) := by
  ext q
  simp only [Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,H1AWu.chenAngle,
    one_mul,Finset.mem_filter,and_assoc]

theorem long_band_scale_exact :
∀ a b:ℝ,1/3≤a→a<b→b≤2/5→b-a≤1/100000000→
  ∀ x : ℝ, 1 < x → ∀ i k : ℕ, ∀ ν:ℝ,19*(1/2000000)/20≤ν→
 ν≤(3*min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))-1)/2+1/20000000→
 1-1/2000000<2*(min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x))+log ((2^k:ℕ):ℝ)/log x)+ν→
 let S:=((Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b)).filter (fun q=>Nat.log 2 (q-1)=i);
 let d:ℝ:=(2-4*a)/3-1/1000000;
 let E:=((Icc 1 ⌊x^d⌋₊).filter (fun r=>r.Coprime 2)).filter (fun r=>Nat.log 2 r=k);
 S.Nonempty→ E.Nonempty→
 let t:=min (2/5) (max (1/3) (log ((2^i:ℕ):ℝ)/log x));
 let r:=log ((2^k:ℕ):ℝ)/log x;
 1/3<t∧t≤2/5∧49/1000<r∧r≤(2-4*t)/3-1/2000000∧
 (∀ q∈S,q.Prime∧(q:ℝ)∈Set.Icc (x^t) (2*x^t))∧
 (∀ d∈E,d.Coprime 2∧(d:ℝ)∈Set.Icc (x^r) (2*x^r))
 := by
  intro a b ha hab hb narrow x hx i k ν hlo hhi hSep S d E hS hE t r
  let A : Band := ⟨a,b,ha,hab,hb,narrow⟩
  have hS₀ : marks A x i = S := by
    simp only [marks,box_data,hardHBWuFirstDyadicIndex,A,S]
  have hE₀ : part A x k = E := by rfl
  have hhlo : 19*κ/20≤ν := by simpa only [κ] using hlo
  have hκ : κ/10=(1:ℝ)/20000000 := by norm_num [κ]
  have hActive : Active A x i k ν := ⟨hS₀.symm ▸ hS,hE₀.symm ▸ hE,hhlo,
    by simpa only [hκ,wuTailBoxExponent,wuMarkExponent] using hhi,hSep⟩
  obtain ⟨ht,ht',hr,hr',he₁,he₂,he₃,he₄⟩ := hActive.exponents hx
  change (1:ℝ)/3+κ/2<t at ht
  change t≤2/5 at ht'
  change 49/1000<r at hr
  change r≤(2-4*t)/3-κ at hr'
  refine ⟨by linarith only [ht,κ_pos],ht',hr,hr',?_,?_⟩
  · intro q hq
    obtain ⟨h₁,_,h₂,h₃,_⟩ := mark_scale hx (hS₀.symm ▸ hq)
    exact ⟨h₁,h₂,h₃⟩
  · intro e he
    have he' : e∈part A x k := hE₀.symm ▸ he
    obtain ⟨_,_,h₂,h₃⟩ := part_scale hx he'
    exact ⟨(small_cofactor hx (Finset.mem_filter.mp he').1).2.1,h₂,h₃⟩

end TailAboveRaw
end
end TypeIIIRawMoment
end HBLayer11

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.H3 :=
  HBLayer11.TypeIIIRawMoment.TailAboveRaw.long_band_scale_exact
