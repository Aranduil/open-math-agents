import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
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


/-! The translated completion needs one Fourier tail and the joint pair of estimates. -/
section
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval
open MeasureTheory
private def sharedGoalSmooth : Prop :=
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
    ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
    let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
    9≤x→144≤F→1≤N→1≤Q→1≤R→1≤D→Q/F≤Q→Q≤F*Q→D∈Set.Icc (Q*R/F) (F*(Q*R))→
    F^6≤E→16*F^5≤E→2*E≤N→E^2*Q^2*R≤x→256*E^6≤x→E^5*Q^2≤x→
    Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
    N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
    ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
    ∀ (P S:Finset ℕ)(H:Finset ℤ),
    (∀ n∈P,0<n∧n≤U)→(∀ s∈S,0<s∧s≤U)→(∀ h∈H,h.natAbs≤U)→
    (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
    (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
    (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
    ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
    (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
    if u.Coprime v then w n z*fourier 1
    (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
    else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
/-!
The fixed-cutoff second moment follows from the completed Poisson rectangle bound.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
open Finset Real
open scoped Classical ContDiff FourierTransform
namespace SharedPhysicalSmooth

private def firstEstimate : Prop :=
  let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
let f(C D:ℝ)(u s K:ℕ)(j l:ℤ):ℂ:=
 ∑ r∈Icc 1 (K/s),(v ((r:ℝ)/C):ℂ)*(let c:=r*s;
 if u.Coprime c then if hc:0<c then
   (letI:NeZero c:=⟨hc.ne'⟩;
   ((D/(c:ℝ)) • (𝓕 (fun y:ℝ=>(v y:ℂ))) (D/(c:ℝ)*j))*
   ∑ z:ZMod c,ZMod.stdAddChar ((j:ZMod c)*z)*
     (if IsUnit z then ZMod.stdAddChar (((l*u.gcdA c:ℤ):ZMod c)*z⁻¹) else 0))
 else 0 else 0);
∀ b:Bool,∀ e>(0:ℝ),∃ V≥(0:ℝ),∀ P N L S U C D μ:ℝ,
1≤P→P≤L→1≤N→N≤L→0<S→0≤U→0<C→0≤D→0≤μ→
∀ T:Finset (ℕ×ℕ), (∀ q:T,let u:=q.1.1;let s:=q.1.2;1<u∧0<s∧u.Coprime s∧
 ((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤U∧(s:ℝ)∈Set.Icc S (2*S)∧((u*s).divisors.card:ℝ)≤μ)→
∀ (A B:ℤ)(I J:ℕ),P≤(A:ℝ)→(I:ℝ)≤2*P→(J:ℝ)≤2*N→
(∀ i∈range I,((A+(i:ℤ)):ℝ)≤2*P)→
(∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))→
(∀ j∈range J,if b then 0<B+(j:ℤ) else B+(j:ℤ)<0)→
∀ (d:T→ℕ→ℂ)(K:ℕ),
let X:=sqrt (P*N/L)/(C*sqrt S);let Y:=X⁻¹;let a:=(1/4096)/(2*(P+N)*Y);
let Z:=max 1 (Y*Y/(P*(L/P)^(31/16:ℝ)));
X≤1/16→⌊sqrt ((64/Y)/a)/a⌋₊≤K→
(∀ q:T,∀ i∈range I,∀ j∈range J,∀ c∈Icc 1 K,
 q.1.2∣c→q.1.1.Coprime c→
 sqrt (((B+(j:ℤ)).natAbs:ℝ)*(A+(i:ℤ)).natAbs)/(c*sqrt q.1.1)≤1)→
‖∑ q∈T.attach,∑ i∈range I,∑ j∈range J,d q j*f C D q.1.1 q.1.2 K (A+i) (B+j)‖≤
 V*(1+log Y)^2*(sqrt ((T.card:ℝ)*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*Z/L))*(1+sqrt (N/L))))*
 (D*sqrt U)*sqrt (∑ q∈T.attach,∑ j∈range J,‖d q j‖^2)

private def secondEstimate : Prop :=
  ∀ x η δ U D:ℝ,1≤x→0<η→180*η≤δ→0≤U→U≤x^3→1≤D→
 (x^η)^8*(x^(7*η))^3*(D*U^η)^20*x^(-δ)≤D^20*x^(-(δ/2))

end SharedPhysicalSmooth
namespace TypeIIIFixedSmooth
noncomputable section
open Finset Real
open scoped Classical ContDiff FourierTransform

private structure FixedSmoothInputs : Prop where
  rectangle : SharedPhysicalSmooth.firstEstimate
  absorb : SharedPhysicalSmooth.secondEstimate

namespace H1.ShortC2
end H1.ShortC2
namespace H1AWu
end H1AWu
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Spectrum
end H1Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
private def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
private def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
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
/- H1APascadiRamanujan -/
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Head.Pascadi
noncomputable section
private def zeroFrequencyPhase (q : ℕ) (m : ℤ) (j : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else
    letI : NeZero q := ⟨hq⟩
    ZMod.stdAddChar ((m : ZMod q) * (j : ZMod q))
private def ramanujan (q : ℕ) (m : ℤ) : ℂ :=
  ∑ j ∈ (range q).filter (fun j => j.Coprime q), zeroFrequencyPhase q m j
theorem ramanujan_eq_unit_sum {q : ℕ} [NeZero q] (m : ℤ) (v : (ZMod q)ˣ) :
    ramanujan q m =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar ((m : ZMod q) * (↑((v * u)⁻¹) : ZMod q)) := by
  classical
  let E : (ZMod q)ˣ ≃ (ZMod q)ˣ := (Equiv.mulLeft v).trans (Equiv.inv _)
  have hE (u : (ZMod q)ˣ) : E u = (v * u)⁻¹ := rfl
  have hu (u : (ZMod q)ˣ) : ((u : ZMod q).val).Coprime q := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit
  have hmain : (∑ u : (ZMod q)ˣ,
      ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q))) = ramanujan q m := by
    unfold ramanujan
    refine sum_bij (fun u _ => (u : ZMod q).val) ?_ ?_ ?_ ?_
    · intro u _
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hu u⟩
    · intro u _ w _ h
      exact Units.ext (ZMod.val_injective q h)
    · intro j hj
      have ha := (mem_filter.mp hj)
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime j q).mpr ha.2
      exact ⟨u, mem_univ _, by rw [hu, ZMod.val_cast_of_lt (mem_range.mp ha.1)]⟩
    · intro u _
      unfold zeroFrequencyPhase
      rw [dif_neg (NeZero.ne q), ZMod.natCast_zmod_val]
  apply hmain.symm.trans
  simpa only [hE] using
    (E.sum_comp (fun u => ZMod.stdAddChar ((m : ZMod q) * (u : ZMod q)))).symm
private theorem moebius_coprime_indicator {q : ℕ} (hq : 0 < q) (j : ℕ) :
    (∑ d ∈ q.divisors, if d ∣ j then ((μ d : ℤ) : ℂ) else 0) =
      (if j.Coprime q then 1 else 0) := by
  have hg : q.gcd j ≠ 0 := (Nat.gcd_pos_of_pos_left j hq).ne'
  have he : q.divisors.filter (fun d => d ∣ j) = (q.gcd j).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, hg⟩, fun h => ⟨⟨h.1.1, hq.ne'⟩, h.1.2⟩⟩
  rw [← sum_filter, he]
  calc
    _ = ((μ : ArithmeticFunction ℂ) * ζ) (q.gcd j) := by
      rw [coe_mul_zeta_apply]
      simp only [intCoe_apply]
    _ = _ := by
      rw [coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
      by_cases h : j.Coprime q
      · have hg1 : q.gcd j = 1 := Nat.coprime_comm.mp h
        simp only [if_pos hg1, if_pos h]
      · have hg1 : q.gcd j ≠ 1 := fun g => h (Nat.coprime_comm.mp g)
        simp only [if_neg hg1, if_neg h]
private theorem sum_phase_multiples {q d : ℕ} (hq : 0 < q) (hdq : d ∣ q) (m : ℤ) :
    (∑ j ∈ range q, if d ∣ j then zeroFrequencyPhase q m j else 0) =
      (if q/d ∣ m.natAbs then ((q/d : ℕ) : ℂ) else 0) := by
  obtain ⟨k, rfl⟩ := hdq
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hq
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have : NeZero (d * k) := ⟨hq.ne'⟩
  rw [Nat.mul_div_cancel_left _ hd, ← sum_filter]
  let z : ℂ := ZMod.stdAddChar ((m : ZMod (d*k)) * (d : ZMod (d*k)))
  have hpower (j : ℕ) : zeroFrequencyPhase (d*k) m (d*j) = z^j := by
    unfold zeroFrequencyPhase
    rw [dif_neg hq.ne']
    dsimp only [z]
    rw [← AddChar.map_nsmul_eq_pow]
    simp only [Nat.cast_mul, nsmul_eq_mul]
    congr 1
    ring
  have hsum : (∑ j ∈ range k, z^j) =
      ∑ j ∈ (range (d*k)).filter (fun j => d ∣ j), zeroFrequencyPhase (d*k) m j := by
    refine sum_bij (fun j _ => d*j) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hd),
        dvd_mul_right _ _⟩
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hd h
    · intro i hi
      obtain ⟨j,rfl⟩ := (mem_filter.mp hi).2
      exact ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp (mem_filter.mp hi).1)),rfl⟩
    · intro j _
      exact (hpower j).symm
  rw [← hsum]
  have hz_1 : z = 1 ↔ k ∣ m.natAbs := by
    change (ZMod.stdAddChar ((m : ZMod (d*k)) * (d : ZMod (d*k))) = 1) ↔ _
    rw [← (ZMod.stdAddChar (N := d*k)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, ← Int.cast_natCast d, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
    have hnat : k ∣ m.natAbs ↔ (k : ℤ) ∣ m := by
      simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a := (k : ℤ)) (b := m))
    rw [hnat]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t, mul_right_cancel₀ hdZ ?_⟩
      calc
        _ = ((d : ℤ) * (k : ℤ)) * t := ht
        _ = _ := by ring
    · rintro ⟨t,ht⟩
      exact ⟨t,by rw [ht]; ring⟩
  by_cases hk : k ∣ m.natAbs
  · simp [hk, hz_1.mpr hk]
  · rw [if_neg hk]
    have hp : z^k = 1 := by
      rw [← hpower, zeroFrequencyPhase, dif_neg hq.ne']
      simp
    have hgeom := geom_sum_mul z k
    rw [hp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (fun h => hk (hz_1.mp h)))
theorem ramanujan_divisor_formula {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ramanujan q m =
      ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) * (if q/d ∣ m.natAbs then ((q/d : ℕ) : ℂ) else 0) := by
  classical
  unfold ramanujan
  rw [sum_filter]
  calc
    _ = ∑ j ∈ range q, (∑ d ∈ q.divisors, if d ∣ j then ((μ d : ℤ) : ℂ) else 0) *
        zeroFrequencyPhase q m j := by
      apply sum_congr rfl
      intro j _
      rw [moebius_coprime_indicator hq]
      split_ifs <;> simp
    _ = ∑ d ∈ q.divisors, ((μ d : ℤ) : ℂ) *
        (∑ j ∈ range q, if d ∣ j then zeroFrequencyPhase q m j else 0) := by
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [sum_phase_multiples hq (Nat.dvd_of_mem_divisors hd)]
theorem ramanujan_norm_le_divisor_majorant {q : ℕ} (hq : 0 < q) {m : ℤ} (hm : m ≠ 0) :
    ‖ramanujan q m‖ ≤ ∑ r ∈ m.natAbs.divisors, if r ∣ q then (r : ℝ) else 0 := by
  rw [ramanujan_divisor_formula hq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ q.divisors, if q/d ∣ m.natAbs then ((q/d : ℕ) : ℝ) else 0 := by
      apply sum_le_sum
      intro d _
      by_cases h : q/d ∣ m.natAbs
      · simp only [if_pos h, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
        have hmub : |((μ d : ℤ) : ℝ)| ≤ 1 := by
          rw [← Int.cast_abs]
          exact_mod_cast (abs_moebius_le_one (n := d))
        exact (mul_le_mul_of_nonneg_right hmub (Nat.cast_nonneg _)).trans_eq (one_mul _)
      · simp [h]
    _ = ∑ d ∈ q.divisors, if d ∣ m.natAbs then (d : ℝ) else 0 :=
      Nat.sum_div_divisors q (fun d => if d ∣ m.natAbs then (d : ℝ) else 0)
    _ = _ := by
      rw [← sum_filter, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2, Int.natAbs_ne_zero.mpr hm⟩, h.1.1⟩,
        fun h => ⟨⟨h.2, hq.ne'⟩, h.1.1⟩⟩
end
end H1Head.Pascadi
end
/- H1APascadiW6 -/
section
open Finset
open scoped ComplexConjugate
namespace H1Head.Pascadi
noncomputable section
theorem sum_dvd_scaled_reciprocal_le
    (Q : Finset ℕ) {L U d : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U) :
    (∑ c ∈ Q, if d ∣ c then (d : ℝ)/(c : ℝ) else 0) ≤ (U : ℝ)/L := by
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_div, ite_self, sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  rw [← sum_filter]
  let T := Q.filter (d ∣ ·)
  change (∑ c ∈ T, (d : ℝ)/(c : ℝ)) ≤ _
  have hcount : T.card ≤ U/d := by
    have hI : (Icc 1 (U/d)).card = U/d := by simp
    rw [← hI]
    refine card_le_card_of_injOn (fun c => c/d) ?_ ?_
    · intro c hc
      have htc : c ∈ T := hc
      have hmem := mem_filter.mp htc
      have hpos := hL.trans_le (mem_Icc.mp (hQ hmem.1)).1
      have hn : c/d ≠ 0 := by
        intro he
        have hz := Nat.div_mul_cancel hmem.2
        rw [he,zero_mul] at hz
        omega
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,
        Nat.div_le_div_right (mem_Icc.mp (hQ hmem.1)).2⟩
    · intro c hc c' hc' he
      have htc : c ∈ T := hc
      have htc' : c' ∈ T := hc'
      change c/d = c'/d at he
      exact (Nat.div_mul_cancel (mem_filter.mp htc).2).symm.trans
        ((congrArg (fun n : ℕ => n*d) he).trans (Nat.div_mul_cancel (mem_filter.mp htc').2))
  have hmass : (T.card : ℝ)*(d : ℝ) ≤ U := by
    exact_mod_cast (Nat.mul_le_mul_right d hcount).trans (Nat.div_mul_le_self U d)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ ∑ _ ∈ T, (d : ℝ)/L := by
      apply sum_le_sum
      intro c hc
      have hLc := (mem_Icc.mp (hQ (mem_filter.mp hc).1)).1
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hL' (by exact_mod_cast hLc)
    _ = (T.card : ℝ)*(d/L) := by simp
    _ = ((T.card : ℝ)*d)/L := by rw [mul_div_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right hmass hL'.le
end
end H1Head.Pascadi
end
/- H1ABackGramJacobian -/
section
noncomputable section
namespace H1Head.BFI
private def gramScale (n m c : ℝ) : ℝ :=
  Real.sqrt (n * m) / c
end H1Head.BFI
end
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
theorem dyadicCutoff_tsupport_subset : tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff_tsupport_subset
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
theorem scaledDyadicCutoff_tsupport_subset : ∀ {M : ℝ} (hM : 0 < M), tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.scaledDyadicCutoff_tsupport_subset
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
@[simp]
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
theorem schwartz_norm_le_rapidDecay : ∀ (f : 𝓢(ℝ, ℂ)) (k : ℕ), ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.schwartz_norm_le_rapidDecay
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
theorem poisson_decay_step : ∀ {t : ℝ} (ht : 0 < t) (n : ℕ), t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.poisson_decay_step
theorem poisson_decay_sum_range_le : ∀ {t : ℝ} (ht : 0 < t) (N : ℕ), (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.poisson_decay_sum_range_le
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
private def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le : ∀ {t : ℝ} (ht : 0 < t), Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.poissonNonzeroDecay_summable_tsum_le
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
theorem scaledDyadicCutoff_mem_natSupport : ∀ {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0), m ∈ dyadicCutoffNatSupport M := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.scaledDyadicCutoff_mem_natSupport
theorem scaledDyadicCutoff_finset_progression_eq_tsum : ∀ {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ), (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := @HBShortPeriod.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.scaledDyadicCutoff_finset_progression_eq_tsum
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1S1Poisson -/
section
open Finset
open scoped BigOperators FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Spectrum
noncomputable section
private def fractionRowS1 (c : ℕ) [NeZero c] (D : ℝ) (r : (ZMod c)ˣ) (n : ℤ) : ℂ :=
  ∑ u : (ZMod c)ˣ,
    (∑ d ∈ dyadicCutoffNatSupport D, if Int.ModEq c (d : ℤ) ((u : ZMod c).val : ℤ)
      then (scaledDyadicCutoff D d : ℂ) else 0) *
        ZMod.stdAddChar ((n : ZMod c) * (↑((r*u)⁻¹) : ZMod c))
theorem fractionRowS1_eq_original {c : ℕ} [NeZero c] (D : ℝ) (r : (ZMod c)ˣ) (n : ℤ) :
    fractionRowS1 c D r n = ∑ d ∈ dyadicCutoffNatSupport D,
      if d.Coprime c then
        (scaledDyadicCutoff D d : ℂ) * ZMod.stdAddChar ((n : ZMod c)*((r : ZMod c)*(d : ZMod c))⁻¹)
      else 0 := by
  classical
  have hcond (d : ℕ) (u : (ZMod c)ˣ) : Int.ModEq c (d : ℤ) ((u : ZMod c).val : ℤ) ↔
      (d : ZMod c) = (u : ZMod c) := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold fractionRowS1
  simp_rw [sum_mul, ite_mul, zero_mul, hcond]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Coprime c
  · rw [if_pos hd]
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d c).2 hd
    rw [sum_eq_single u]
    · rw [if_pos hu.symm, ← hu, ← Units.val_mul, ZMod.inv_coe_unit]
    · intro v _ hv
      exact if_neg (fun he => hv (Units.ext (he.symm.trans hu.symm)))
    · simp
  · rw [if_neg hd]
    exact sum_eq_zero fun u _ => if_neg (fun hu => hd ((ZMod.isUnit_iff_coprime d c).1 ⟨u, hu.symm⟩))
private def bfiPoissonWeight (D c : ℝ) (j : ℤ) : ℂ :=
  (D / c) • (𝓕 dyadicCutoffSchwartz) ((D / c) * j)
theorem bfiS1_fourierCoefficient {c : ℕ} [NeZero c] (r : (ZMod c)ˣ) (j n : ℤ) :
    (∑ u : (ZMod c)ˣ, ZMod.stdAddChar ((j : ZMod c)*(u : ZMod c)) *
      ZMod.stdAddChar ((n : ZMod c)*(↑((r*u)⁻¹) : ZMod c))) =
      completeKloosterman c ((j : ZMod c)*(↑r⁻¹ : ZMod c)) n := by
  rw [completeKloosterman_eq_sum_units]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft r).symm
  intro v
  obtain ⟨u, rfl⟩ := (Equiv.mulLeft r).surjective v
  rw [(Equiv.mulLeft r).symm_apply_apply u]
  change ZMod.stdAddChar ((j : ZMod c)*(↑r⁻¹ : ZMod c) * ((r*u : (ZMod c)ˣ) : ZMod c) +
      (n : ZMod c)*(↑((r*u)⁻¹) : ZMod c)) = _
  rw [AddChar.map_add_eq_mul, Units.val_mul, mul_assoc (j : ZMod c),
    ← mul_assoc (↑r⁻¹ : ZMod c), ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
end
end H1Spectrum
end
/- H1TwoCuspOrbits -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
private abbrev TwoCuspModulus (r s : ℕ) := {c : ℕ // 0 < c ∧ s ∣ c ∧ r.Coprime c}
end
end H1.ShortC2
end
/- H1TwoCuspHorizontal -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane MeasureTheory Set
open H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
private def twoCuspWidth {r s : ℕ} (c : TwoCuspModulus r s) : ℝ := (c.val:ℝ)*Real.sqrt (r:ℝ)
theorem twoCuspWidth_one_le {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) :
    1 ≤ twoCuspWidth c := by
  have hc : 1 ≤ (c.val:ℝ) := by exact_mod_cast c.property.1
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hs : 1 ≤ Real.sqrt (r:ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hr
  exact one_le_mul_of_one_le_of_one_le hc hs
theorem twoCuspWidth_pos {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) :
    0 < twoCuspWidth c := zero_lt_one.trans_le (twoCuspWidth_one_le hr c)
end
end H1.ShortC2
end
/- H1TwoCuspFiniteGram -/
section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
private def twoCuspModuli (r s C : ℕ) : Finset (TwoCuspModulus r s) := by
  classical
  let t := (Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)
  let e (c : t) : TwoCuspModulus r s :=
    ⟨c.val, (Finset.mem_Icc.mp (Finset.mem_filter.mp c.property).1).1,
      (Finset.mem_filter.mp c.property).2⟩
  exact t.attach.map ⟨e, fun _ _ h => Subtype.ext (congrArg (fun c : TwoCuspModulus r s => c.val) h)⟩
@[simp]
theorem mem_twoCuspModuli {r s C : ℕ} (c : TwoCuspModulus r s) :
    c ∈ twoCuspModuli r s C ↔ c.val ≤ C := by
  classical
  unfold twoCuspModuli
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c',_,he⟩
    have hc := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).2
    exact (congrArg Subtype.val he) ▸ hc
  · intro hc
    let c' : ((Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)) :=
      ⟨c.val,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.property.1,hc⟩,c.property.2⟩⟩
    exact ⟨c',Finset.mem_attach _ _,Subtype.ext rfl⟩
end
end H1.ShortC2
end
/- H1AWuFourierSign -/
section
open Finset Real
namespace H1AWu
private noncomputable def completionKloosterman (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ d : (ZMod q)ˣ, ZMod.stdAddChar (a*(d : ZMod q) + b*(↑d⁻¹ : ZMod q))
theorem completionKloosterman_unit_change (q : ℕ) [NeZero q]
    (u : (ZMod q)ˣ) (a b : ZMod q) :
    completionKloosterman q a b =
      completionKloosterman q (a*(u : ZMod q)) (b*(↑u⁻¹ : ZMod q)) := by
  unfold completionKloosterman
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro v
  change ZMod.stdAddChar ((a*(u : ZMod q))*(v : ZMod q) +
      (b*(↑u⁻¹ : ZMod q))*(↑v⁻¹ : ZMod q)) =
    ZMod.stdAddChar (a*(↑(u*v) : ZMod q)+b*(↑(u*v)⁻¹ : ZMod q))
  rw [Units.val_mul,mul_inv_rev,Units.val_mul]
  congr 1
  ring
theorem completionKloosterman_neg_neg (q : ℕ) [NeZero q] (a b : ZMod q) :
    completionKloosterman q (-a) (-b) = completionKloosterman q a b := by
  let u : (ZMod q)ˣ := ⟨-1,-1,by simp,by simp⟩
  have h := (completionKloosterman_unit_change q u a b).symm
  change completionKloosterman q (a*(-1)) (b*(-1)) = _ at h
  simpa only [mul_neg_one] using h
end H1AWu
end
/- H1S1CompletedPoissonScales -/
section
open Real Set H1Spectrum
namespace H1.ShortC2
noncomputable section
private def completedPoissonScale (C M N R : ℝ) : ℝ := sqrt (M*N/R)/C
theorem completedPoissonScale_pos {C M N R : ℝ} (hC : 0 < C)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) : 0 < completedPoissonScale C M N R :=
  div_pos (sqrt_pos.2 (div_pos (mul_pos hM hN) hR)) hC
theorem completedPoissonScale_sq {C M N R : ℝ} (_hC : 0 < C)
    (hM : 0 < M) (hN : 0 < N) (hR : 0 < R) :
    completedPoissonScale C M N R ^ 2 = M*N/(C^2*R) := by
  rw [completedPoissonScale,div_pow,sq_sqrt (by positivity),div_div,mul_comm R]
end
end H1.ShortC2
end
/- H1S1CompletedTaylorPrefixBound -/
section
open Finset Real Set H1Spectrum
namespace H1.ShortC2
noncomputable section
private def completedGramLowerHeight (P N Y : ℝ) : ℝ := (1/4096)/(2*(P+N)*Y)
private def completedGramUpperHeight (Y : ℝ) : ℝ := 64/Y
private def completedGramModulusLimit (P N Y : ℝ) : ℕ :=
  let lo := completedGramLowerHeight P N Y
  let hi := completedGramUpperHeight Y
  ⌊sqrt (hi/lo)/lo⌋₊
end
end H1.ShortC2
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
/- H1S1PoissonFrequencyTail -/
section
open Finset
open scoped FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Spectrum
noncomputable section
private theorem tail_fourier_residue {c : ℕ} [NeZero c] (a : ZMod c) (j : ℤ) :
    fourier j (((a.val:ℝ)/(c:ℝ)):UnitAddCircle) = ZMod.stdAddChar ((j:ZMod c)*a) := by
  have ha : ((a.val:ℤ):ZMod c) = a := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [fourier_coe_apply]
  conv_rhs => rw [← ha,← Int.cast_mul,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring
theorem norm_fractionRowS1_sub_completed_interval_le (A : ℕ) :
    ∃ C > (0:ℝ), ∀ {c : ℕ} [NeZero c] {D : ℝ} (hD : 0 < D)
      (r : (ZMod c)ˣ) (n : ℤ) (J : ℕ),
      ‖fractionRowS1 c D r n-∑ j ∈ Finset.Icc (-(J:ℤ)) (J:ℤ),
        bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n‖ ≤
        C*(c:ℝ)/(1+(D/c)*(J:ℝ))^A := by
  obtain ⟨C,hC,hBound⟩ := dyadicPoissonTail_uniform A
  refine ⟨C,hC,?_⟩
  intro c hc D hD r n J
  let t := D/(c:ℝ)
  let S := Finset.Icc (-(J:ℤ)) (J:ℤ)
  let e (u : (ZMod c)ˣ) := ZMod.stdAddChar ((n:ZMod c)*(↑((r*u)⁻¹):ZMod c))
  let x (u : (ZMod c)ˣ) := ((u:ZMod c).val:ℝ)/(c:ℝ)
  let F (u : (ZMod c)ˣ) (j : ℤ) := bfiPoissonWeight D c j * fourier j (x u:UnitAddCircle)
  let E (u : (ZMod c)ˣ) := ∑' j : ℤ, dyadicPoissonTail t (x u) J j
  have hc₀ : (0:ℝ) < c := Nat.cast_pos.2 (NeZero.pos c)
  have ht : 0 < t := div_pos hD hc₀
  have hS : (0:ℤ) ∈ S := mem_Icc.2 ⟨neg_nonpos.2 (Int.natCast_nonneg _),Int.natCast_nonneg _⟩
  have hTerms (u : (ZMod c)ˣ) :
      (∑ m ∈ dyadicCutoffNatSupport D, if Int.ModEq c (m:ℤ) ((u:ZMod c).val:ℤ)
        then (scaledDyadicCutoff D m:ℂ) else 0) = (∑ j ∈ S, F u j)+E u := by
    rw [scaledDyadicCutoff_progression_eq_tsum hD (NeZero.pos c)]
    have h := scaledDyadicCutoff_poisson_mainTerm hD hc₀ ((u:ZMod c).val:ℝ)
    have hZero : bfiPoissonWeight D c 0 = (D/(c:ℝ)) • (𝓕 dyadicCutoffSchwartz) 0 := by simp [bfiPoissonWeight]
    rw [← hZero] at h
    change (∑' z : ℤ,(scaledDyadicCutoff D ((u:ZMod c).val+(c:ℝ)*z):ℂ))-bfiPoissonWeight D c 0 =
      ∑' j : ℤ, dyadicCutoffPoissonRemainder t (x u) j at h
    rw [dyadicPoissonRemainder_eq_truncation ht (x u) J] at h
    have hSum : (∑ j ∈ S, dyadicCutoffPoissonRemainder t (x u) j) =
        (∑ j ∈ S,F u j)-bfiPoissonWeight D c 0 := by
      have hEq (j : ℤ) : dyadicCutoffPoissonRemainder t (x u) j =
          F u j - if j = 0 then bfiPoissonWeight D c 0 else 0 := by
        by_cases hj : j = 0 <;> simp [dyadicCutoffPoissonRemainder,F,bfiPoissonWeight,hj,t]
      simp_rw [hEq,sum_sub_distrib,sum_ite_eq',hS,if_true]
    rw [hSum] at h
    dsimp only [E]
    exact (eq_add_of_sub_eq h).trans (by ring)
  have hFinite : (∑ u : (ZMod c)ˣ,(∑ j ∈ S,F u j)*e u) =
      ∑ j ∈ S,bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n := by
    simp only [Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← bfiS1_fourierCoefficient r j n,mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [F,e,x,tail_fourier_residue,mul_assoc]
  have hRow : fractionRowS1 c D r n =
      (∑ j ∈ S,bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n)+
      ∑ u : (ZMod c)ˣ,E u*e u := by
    simp only [fractionRowS1,hTerms]
    change (∑ u : (ZMod c)ˣ,((∑ j ∈ S,F u j)+E u)*e u) = _
    simp only [add_mul,sum_add_distrib,hFinite]
  change ‖fractionRowS1 c D r n-∑ j ∈ S,bfiPoissonWeight D c j*completeKloosterman c ((j:ZMod c)*(↑r⁻¹:ZMod c)) n‖ ≤ _
  rw [hRow,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : (ZMod c)ˣ,C/(1+t*J)^A := by
      apply sum_le_sum
      intro u _
      rw [norm_mul,show ‖e u‖ = 1 from Circle.norm_coe _,mul_one]
      exact (hBound t ht (x u) J).2
    _ ≤ (c:ℝ)*(C/(1+t*J)^A) := by
      rw [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le c) (by positivity)
    _ = _ := by dsimp only [t]; ring
end
end H1Spectrum
end
/- H1S1SignedDyadicPartition -/
section
open Finset
namespace H1.ShortC2
noncomputable section
private def bfiNatDyad (U k : ℕ) : Finset ℕ := (Icc 1 U).filter (fun n => Nat.log 2 n = k)
theorem mem_bfiNatDyad {U k n : ℕ} : n ∈ bfiNatDyad U k ↔ 2^k ≤ n ∧ n < 2^(k+1) ∧ n ≤ U := by
  unfold bfiNatDyad
  rw [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hn,hU⟩,hk⟩
    rw [← hk]
    exact ⟨Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by decide) _,hU⟩
  · rintro ⟨h₁,h₂,hU⟩
    exact ⟨⟨(pow_pos (show 0 < (2:ℕ) by decide) k).trans_le h₁,hU⟩,Nat.log_eq_of_pow_le_of_lt_pow h₁ h₂⟩
theorem sum_bfiNatDyad {A : Type*} [AddCommMonoid A] (U : ℕ) (F : ℕ → A) :
    (∑ n ∈ Icc 1 U,F n) = ∑ k ∈ range (Nat.log 2 U+1),∑ n ∈ bfiNatDyad U k,F n := by
  have h (n : ℕ) (hn : n ∈ Icc 1 U) : Nat.log 2 n ∈ range (Nat.log 2 U+1) :=
    mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.1 hn).2))
  exact (sum_fiberwise_of_maps_to h F).symm
private def bfiSignedFrequency (positive : Bool) : ℕ ↪ ℤ :=
  ⟨if positive then fun n => (n:ℤ) else fun n => -(n:ℤ),by
    cases positive
    · exact fun a b h => Int.ofNat_inj.1 (neg_injective h)
    · exact fun a b h => Int.ofNat_inj.1 h⟩
theorem bfiSignedFrequency_natAbs (positive : Bool) (m : ℕ) : (bfiSignedFrequency positive m).natAbs = m := by
  cases positive <;> simp [bfiSignedFrequency]
theorem sum_bfiSignedFrequencies {A : Type*} [AddCommMonoid A] (U : ℕ) (F : ℤ → A) :
    (∑ n ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0,F n) =
      ∑ positive : Bool,∑ k ∈ range (Nat.log 2 U+1),∑ m ∈ bfiNatDyad U k,F (bfiSignedFrequency positive m) := by
  let S := Icc 1 U
  have hCoverage : ((Icc (-(U:ℤ)) (U:ℤ)).erase 0) =
      S.map (bfiSignedFrequency false) ∪ S.map (bfiSignedFrequency true) := by
    ext n
    constructor
    · intro h
      obtain ⟨hn,hu⟩ := mem_erase.1 h
      have hN : n.natAbs ∈ S := by
        apply mem_Icc.2
        refine ⟨Int.natAbs_pos.2 hn,?_⟩
        exact_mod_cast (show (n.natAbs:ℤ) ≤ U by rw [Int.natCast_natAbs]; exact abs_le.mpr (mem_Icc.1 hu))
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · have he : bfiSignedFrequency false n.natAbs = n := by
          change -(n.natAbs:ℤ) = n
          rw [Int.natCast_natAbs,abs_of_neg hneg,neg_neg]
        exact mem_union.2 (Or.inl (mem_map.2 ⟨_,hN,he⟩))
      · have he : bfiSignedFrequency true n.natAbs = n := (Int.natAbs_of_nonneg hpos.le)
        exact mem_union.2 (Or.inr (mem_map.2 ⟨_,hN,he⟩))
    · intro h
      obtain h | h := mem_union.1 h
      · obtain ⟨m,hm,he⟩ := mem_map.1 h
        rw [← he]
        change -(m:ℤ) ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0
        have h := mem_Icc.1 hm
        have h' : (1:ℤ) ≤ m ∧ (m:ℤ) ≤ U := by exact_mod_cast h
        exact mem_erase.2 ⟨by omega,mem_Icc.2 ⟨by omega,by omega⟩⟩
      · obtain ⟨m,hm,he⟩ := mem_map.1 h
        rw [← he]
        change (m:ℤ) ∈ (Icc (-(U:ℤ)) (U:ℤ)).erase 0
        have h := mem_Icc.1 hm
        have h' : (1:ℤ) ≤ m ∧ (m:ℤ) ≤ U := by exact_mod_cast h
        exact mem_erase.2 ⟨by omega,mem_Icc.2 ⟨by omega,by omega⟩⟩
  have hDisj : Disjoint (S.map (bfiSignedFrequency false)) (S.map (bfiSignedFrequency true)) := by
    apply disjoint_left.2
    intro n hn hn'
    obtain ⟨a,ha,he⟩ := mem_map.1 hn
    obtain ⟨b,hb,hf⟩ := mem_map.1 hn'
    have h := he.trans hf.symm
    change -(a:ℤ) = (b:ℤ) at h
    have ha₀ := (mem_Icc.1 ha).1
    omega
  rw [hCoverage,sum_union hDisj,sum_map,sum_map,Fintype.sum_bool]
  rw [← sum_bfiNatDyad U (fun m => F (bfiSignedFrequency false m)),
    ← sum_bfiNatDyad U (fun m => F (bfiSignedFrequency true m))]
  ac_rfl
end
end H1.ShortC2
end
/- H1S1SignedDyadicCoordinates -/
section
open Finset
namespace H1.ShortC2
noncomputable section
private def bfiDyadLength (U k : ℕ) : ℕ := min (2^k) (U+1-2^k)
private def bfiSignedDyadBase (U k : ℕ) (positive : Bool) : ℤ :=
  if positive then ((2^k:ℕ):ℤ) else -((2^k:ℕ):ℤ) - (bfiDyadLength U k:ℤ) + 1
theorem bfiDyadLength_le (U k : ℕ) : bfiDyadLength U k ≤ 2^k := min_le_left _ _
theorem bfiNatDyad_eq_Ico (U k : ℕ) : bfiNatDyad U k = Ico (2^k) (2^k+bfiDyadLength U k) := by
  ext n
  rw [mem_bfiNatDyad,mem_Ico,pow_succ,mul_two,bfiDyadLength]
  omega
private def bfiIntTranslation (B : ℤ) : ℕ ↪ ℤ :=
  ⟨fun j => B+(j:ℤ),fun _ _ h => Int.ofNat.inj (add_left_cancel h)⟩
theorem bfiSignedDyad_eq_translated_range (U k : ℕ) (positive : Bool) :
    (bfiNatDyad U k).map (bfiSignedFrequency positive) =
      (range (bfiDyadLength U k)).map (bfiIntTranslation (bfiSignedDyadBase U k positive)) := by
  have h (P J : ℕ) : (Ico P (P+J)).map (bfiSignedFrequency positive) =
      (range J).map (bfiIntTranslation (if positive then (P:ℤ) else -(P:ℤ)-(J:ℤ)+1)) := by
    ext z
    simp only [Finset.mem_map, Finset.mem_Ico, Finset.mem_range]
    cases positive
    · change (∃ n : ℕ, (P ≤ n ∧ n < P+J) ∧ -(n:ℤ) = z) ↔
        ∃ j : ℕ, j < J ∧ -(P:ℤ)-(J:ℤ)+1+(j:ℤ) = z
      constructor
      · rintro ⟨n,hn,rfl⟩
        exact ⟨P+J-1-n,by omega,by omega⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨P+J-1-j,⟨by omega,by omega⟩,by omega⟩
    · change (∃ n : ℕ, (P ≤ n ∧ n < P+J) ∧ (n:ℤ) = z) ↔
        ∃ j : ℕ, j < J ∧ (P:ℤ)+(j:ℤ) = z
      constructor
      · rintro ⟨n,hn,rfl⟩
        exact ⟨n-P,by omega,by omega⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨P+j,⟨by omega,by omega⟩,by omega⟩
  rw [bfiNatDyad_eq_Ico]
  exact h _ _
theorem sum_bfiSignedDyad {A : Type*} [AddCommMonoid A] (U k : ℕ) (positive : Bool) (F : ℤ → A) :
    (∑ n ∈ bfiNatDyad U k,F (bfiSignedFrequency positive n)) =
      ∑ j ∈ range (bfiDyadLength U k),F (bfiSignedDyadBase U k positive+(j:ℤ)) := by
  rw [← sum_map _ _ F,bfiSignedDyad_eq_translated_range,sum_map]
  rfl
theorem bfiSignedDyad_coordinate_spec {U k j : ℕ} (positive : Bool) (hj : j ∈ range (bfiDyadLength U k)) :
    ∃ n ∈ bfiNatDyad U k, bfiSignedFrequency positive n = bfiSignedDyadBase U k positive+(j:ℤ) := by
  apply Finset.mem_map.mp
  rw [bfiSignedDyad_eq_translated_range]
  exact Finset.mem_map.mpr ⟨j,hj,rfl⟩
theorem bfiSignedFrequency_not (positive : Bool) (m : ℕ) :
    bfiSignedFrequency (!positive) m = -(bfiSignedFrequency positive m) := by
  cases positive <;> simp [bfiSignedFrequency]
end
end H1.ShortC2
end
/- H1S1CompletedPoissonSigns -/
section
open Finset MeasureTheory
open H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate FourierTransform
namespace H1.ShortC2
noncomputable section
theorem bfiPoissonWeight_neg (D c : ℝ) (j : ℤ) :
    bfiPoissonWeight D c (-j) = conj (bfiPoissonWeight D c j) := by
  have hFourier (x : ℝ) : (𝓕 dyadicCutoffSchwartz) (-x) = conj ((𝓕 dyadicCutoffSchwartz) x) := by
    simp only [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
    change _ = Complex.conjLIE.toLinearIsometry (∫ u : ℝ,
      Complex.exp (↑(-2*Real.pi*u*x)*Complex.I) • dyadicCutoffSchwartz u)
    rw [← Complex.conjLIE.toLinearIsometry.integral_comp_comm]
    apply integral_congr_ae
    filter_upwards with u
    change _ = conj (Complex.exp (↑(-2*Real.pi*u*x)*Complex.I) • dyadicCutoffSchwartz u)
    simp only [smul_eq_mul,map_mul,dyadicCutoffSchwartz_apply,
      Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul,map_neg,neg_neg]
  simp only [bfiPoissonWeight,Int.cast_neg,mul_neg,hFourier,Complex.real_smul,map_mul,Complex.conj_ofReal]
private theorem stdAddChar_conj {c : ℕ} [NeZero c] (x : ZMod c) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,← AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply]
theorem completeKloosterman_conj {c : ℕ} [NeZero c] (m : ZMod c) (n : ℤ) :
    conj (completeKloosterman c m n) = completeKloosterman c m n := by
  simp only [completeKloosterman_eq_sum_units,map_sum,stdAddChar_conj,neg_add_rev]
  simpa only [H1AWu.completionKloosterman,neg_mul,add_comm,Int.cast_neg] using
    H1AWu.completionKloosterman_neg_neg c m (n:ZMod c)
end
end H1.ShortC2
end
/- H1BTypeIIFullLevelWuLiPhase -/
section
noncomputable section
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1LowTail
private theorem inverse_congr {m a s t : ℤ}
    (hs : Int.ModEq m (a*s) 1) (ht : Int.ModEq m (a*t) 1) : Int.ModEq m s t := by
  calc
    s ≡ (a*t)*s [ZMOD m] := by simpa only [one_mul] using (ht.mul_right s).symm
    _ ≡ (a*s)*t [ZMOD m] := by rw [show (a*t)*s = (a*s)*t by ring]
    _ ≡ t [ZMOD m] := by simpa only [one_mul] using hs.mul_right t
private theorem liDispersion_inversePhase_common {n₁ n₂ r₁ r₂ s₁ s₂ L : ℕ}
    (hn : 0 < n₁) (hr : 0 < r₂) (hs : 0 < s₂) (hL₀ : 0 < L)
    (hrL : r₂ ∣ L) (hsL : s₂ ∣ L)
    (hc : (n₂*r₁*s₁).Coprime (n₁*L)) (h h' : ℤ) :
    (((h : ℝ)*(wPhaseInverse (n₂*r₁) (n₁*r₂) : ℝ)/((n₁ : ℝ)*r₂) : ℝ) : UnitAddCircle) -
      (((h' : ℝ)*(wPhaseInverse (n₂*s₁) (n₁*s₂) : ℝ)/((n₁ : ℝ)*s₂) : ℝ) : UnitAddCircle) =
      (((((h*s₁*(L/r₂ : ℕ)-h'*r₁*(L/s₂ : ℕ) : ℤ) : ℝ)*
        (wPhaseInverse (n₂*r₁*s₁) (n₁*L) : ℝ))/((n₁ : ℝ)*(L : ℝ)) : ℝ) : UnitAddCircle) := by
  let X := wPhaseInverse (n₂*r₁*s₁) (n₁*L)
  have hA : n₁*r₂ ∣ n₁*L := Nat.mul_dvd_mul_left _ hrL
  have hB : n₁*s₂ ∣ n₁*L := Nat.mul_dvd_mul_left _ hsL
  have hc₁ : (n₂*r₁).Coprime (n₁*r₂) := (hc.of_dvd_left (dvd_mul_right _ _)).of_dvd_right hA
  have hc₂ : (n₂*s₁).Coprime (n₁*s₂) := by
    apply (hc.of_dvd_left ?_).of_dvd_right hB
    exact ⟨r₁,by ring⟩
  have hSpec : Int.ModEq (n₁*L : ℕ) (((n₂*r₁*s₁ : ℕ) : ℤ)*X) 1 := wPhaseInverse_spec hc
  have hAZ : ((n₁*r₂ : ℕ) : ℤ) ∣ ((n₁*L : ℕ) : ℤ) := by exact_mod_cast hA
  have hBZ : ((n₁*s₂ : ℕ) : ℤ) ∣ ((n₁*L : ℕ) : ℤ) := by exact_mod_cast hB
  have hSpec₁ : Int.ModEq (n₁*r₂ : ℕ) (((n₂*r₁ : ℕ) : ℤ)*((s₁ : ℤ)*X)) 1 := by
    convert hSpec.of_dvd hAZ using 1 <;> push_cast <;> ring
  have hSpec₂ : Int.ModEq (n₁*s₂ : ℕ) (((n₂*s₁ : ℕ) : ℤ)*((r₁ : ℤ)*X)) 1 := by
    convert hSpec.of_dvd hBZ using 1 <;> push_cast <;> ring
  have hCong₁ := inverse_congr (wPhaseInverse_spec hc₁) hSpec₁
  have hCong₂ := inverse_congr (wPhaseInverse_spec hc₂) hSpec₂
  have h₁ := wPhase_circle_eq_of_modEq (Nat.mul_pos hn hr) (hCong₁.mul_left h)
  have h₂ := wPhase_circle_eq_of_modEq (Nat.mul_pos hn hs) (hCong₂.mul_left h')
  push_cast at h₁ h₂
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr hL₀
  have hR₁ : ((L/r₂ : ℕ) : ℝ) = (L : ℝ)/(r₂ : ℝ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr hr.ne')).mpr (by exact_mod_cast Nat.div_mul_cancel hrL)
  have hR₂ : ((L/s₂ : ℕ) : ℝ) = (L : ℝ)/(s₂ : ℝ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr hs.ne')).mpr (by exact_mod_cast Nat.div_mul_cancel hsL)
  rw [h₁,h₂,← AddCircle.coe_sub]
  congr 1
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [hR₁,hR₂]
  field_simp [hL.ne',Nat.cast_ne_zero.mpr hn.ne',Nat.cast_ne_zero.mpr hr.ne',Nat.cast_ne_zero.mpr hs.ne']
  <;> ring
theorem wuFouvry_inversePhase_product {c d n₁ n₂ m₁ m₂ : ℕ}
    (hc : 0 < c) (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (hCo : (d*m₁*m₂).Coprime (c*(n₁*n₂))) (f₁ f₂ : ℤ) :
    (((f₁ : ℝ)*(wPhaseInverse (d*m₁) (c*n₁) : ℝ)/((c : ℝ)*n₁) : ℝ) : UnitAddCircle) -
      (((f₂ : ℝ)*(wPhaseInverse (d*m₂) (c*n₂) : ℝ)/((c : ℝ)*n₂) : ℝ) : UnitAddCircle) =
      (((((f₁*m₂*n₂-f₂*m₁*n₁ : ℤ) : ℝ)*
        (wPhaseInverse (d*m₁*m₂) (c*(n₁*n₂)) : ℝ))/((c : ℝ)*((n₁*n₂ : ℕ) : ℝ)) : ℝ) : UnitAddCircle) := by
  have hA : n₁*n₂/n₁ = n₂ := Nat.mul_div_cancel_left _ h₁
  have hB : n₁*n₂/n₂ = n₁ := by rw [Nat.mul_comm n₁ n₂,Nat.mul_div_cancel_left _ h₂]
  simpa only [hA,hB] using liDispersion_inversePhase_common hc h₁ h₂ (Nat.mul_pos h₁ h₂)
    (dvd_mul_right n₁ n₂) (dvd_mul_left n₂ n₁) hCo f₁ f₂
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorMoment -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform
namespace H1LowTail
private structure FouvrySmallFactorArguments where
  n : ℕ
  u : ℕ
  v : ℕ
  s : ℕ
  t : ℕ
  deriving DecidableEq
private def FouvrySmallFactorArguments.left (d : ℕ) (p : FouvrySmallFactorArguments) : ℤ :=
  (p.v : ℤ)*p.t*((d : ℤ)*p.n-p.u)
private def FouvrySmallFactorArguments.right (d : ℕ) (p : FouvrySmallFactorArguments) : ℤ :=
  (p.u : ℤ)*p.s*((d : ℤ)*p.n-p.v)
private def FouvrySmallFactorArguments.products (p : FouvrySmallFactorArguments) : ℕ × ℕ :=
  (p.u*p.v,p.n*p.s*p.t)
private abbrev FouvrySmallFactorTerm := FouvrySmallFactorArguments × (ℤ × ℤ)
private def fouvrySmallFactorFrequency (a : ℤ) (d : ℕ) (z : FouvrySmallFactorTerm) : ℤ :=
  a*(z.2.1*z.1.left d-z.2.2*z.1.right d)
theorem fouvrySmallFactor_inversePhase (a h h' : ℤ) (d : ℕ)
    (p : FouvrySmallFactorArguments) {b c : ℕ} (hc : 0 < c) (hs : 0 < p.s) (ht : 0 < p.t)
    (hCo : (b*p.u*p.v).Coprime (c*(p.s*p.t))) :
    (((((a*h*((d : ℤ)*p.n-p.u) : ℤ) : ℝ)*
        (wPhaseInverse (b*p.u) (c*p.s) : ℝ)/((c : ℝ)*p.s) : ℝ)) : UnitAddCircle) -
      (((((a*h'*((d : ℤ)*p.n-p.v) : ℤ) : ℝ)*
        (wPhaseInverse (b*p.v) (c*p.t) : ℝ)/((c : ℝ)*p.t) : ℝ)) : UnitAddCircle) =
      (((fouvrySmallFactorFrequency a d (p,h,h') : ℝ)*
        (wPhaseInverse (b*p.u*p.v) (c*(p.s*p.t)) : ℝ)/((c : ℝ)*((p.s*p.t : ℕ) : ℝ)) : ℝ) :
        UnitAddCircle) := by
  have hFreq : (a*h*((d : ℤ)*p.n-p.u))*p.v*p.t -
      (a*h'*((d : ℤ)*p.n-p.v))*p.u*p.s = fouvrySmallFactorFrequency a d (p,h,h') := by
    simp only [fouvrySmallFactorFrequency,FouvrySmallFactorArguments.left,FouvrySmallFactorArguments.right]
    ring
  rw [← hFreq]
  exact wuFouvry_inversePhase_product (d := b) hc hs ht hCo
    (a*h*((d : ℤ)*p.n-p.u)) (a*h'*((d : ℤ)*p.n-p.v))
private theorem int_mem_natAbs_divisors {m : ℕ} {b : ℤ}
    (hb : b ≠ 0) (hDiv : (m : ℤ) ∣ b) : m ∈ b.natAbs.divisors := by
  obtain ⟨z,hz⟩ := hDiv
  exact Nat.mem_divisors.mpr ⟨⟨z.natAbs,by rw [hz,Int.natAbs_mul,Int.natAbs_natCast]⟩,
    fun h => hb (Int.natAbs_eq_zero.mp h)⟩
private theorem fouvrySmallFactor_collision_dvd {d n u v t : ℕ} {s : ℕ} {l r : ℤ}
    (hu : IsCoprime (u : ℤ) ((d : ℤ)*n))
    (he : (v : ℤ)*t*((d : ℤ)*n-u)*l = (u : ℤ)*s*((d : ℤ)*n-v)*r) :
    (u : ℤ) ∣ (v : ℤ)*t*l := by
  have hDiv : (u : ℤ) ∣ ((v : ℤ)*t*l)*((d : ℤ)*n) := by
    refine ⟨(s : ℤ)*((d : ℤ)*n-v)*r+(v : ℤ)*t*l,?_⟩
    linear_combination he
  obtain ⟨a,b,hOne⟩ := hu
  obtain ⟨c,hc⟩ := hDiv
  refine ⟨a*((v : ℤ)*t*l)+b*c,?_⟩
  calc
    _ = (a*(u : ℤ)+b*((d : ℤ)*n))*((v : ℤ)*t*l) := by rw [hOne,one_mul]
    _ = a*(u : ℤ)*((v : ℤ)*t*l)+b*(((v : ℤ)*t*l)*((d : ℤ)*n)) := by ring
    _ = _ := by rw [hc]; ring
theorem fouvrySmallFactor_collision_fiber_card_le {d n v t : ℕ} {h h' g : ℤ}
    (hv : 0 < v) (ht : 0 < t) (hDiff : h ≠ g) (hvDiff : (d : ℤ)*n ≠ v)
    (J : Finset (ℕ × ℕ × ℤ))
    (hJ : ∀ z ∈ J, 0 < z.1 ∧ 0 < z.2.1 ∧ (d : ℤ)*n ≠ z.1 ∧
      IsCoprime (z.1 : ℤ) ((d : ℤ)*n) ∧
      (v : ℤ)*t*((d : ℤ)*n-z.1)*(h-g) =
        (z.1 : ℤ)*z.2.1*((d : ℤ)*n-v)*(h'-z.2.2)) :
    let A := (v : ℤ)*t*(h-g)
    J.card ≤ ∑ u ∈ A.natAbs.divisors, (A*((d : ℤ)*n-u)).natAbs.divisors.card := by
  intro A
  let B (u : ℕ) := A*((d : ℤ)*n-u)
  let D := A.natAbs.divisors.sigma (fun u => (B u).natAbs.divisors)
  let key (z : ℕ × ℕ × ℤ) : Sigma (fun _ : ℕ => ℕ) := ⟨z.1,z.2.1⟩
  have hA : A ≠ 0 := by
    dsimp only [A]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hv.ne') (Nat.cast_ne_zero.mpr ht.ne'))
      (sub_ne_zero.mpr hDiff)
  have hValue (z : ℕ × ℕ × ℤ) (hz : z ∈ J) :
      B z.1 = (z.1 : ℤ)*z.2.1*((d : ℤ)*n-v)*(h'-z.2.2) := by
    dsimp only [B,A]
    linear_combination (hJ z hz).2.2.2.2
  have hKey (z : ℕ × ℕ × ℤ) (hz : z ∈ J) : key z ∈ D := by
    obtain ⟨_,_,hn,hCoprime,hEq⟩ := hJ z hz
    have hDiv : (z.1 : ℤ) ∣ A := fouvrySmallFactor_collision_dvd hCoprime hEq
    have hDiv' : (z.2.1 : ℤ) ∣ B z.1 := by
      refine ⟨(z.1 : ℤ)*((d : ℤ)*n-v)*(h'-z.2.2),?_⟩
      rw [hValue z hz]
      ring
    exact mem_sigma.mpr ⟨int_mem_natAbs_divisors hA hDiv,
      int_mem_natAbs_divisors (mul_ne_zero hA (sub_ne_zero.mpr hn)) hDiv'⟩
  have hInj : Set.InjOn key (↑J : Set (ℕ × ℕ × ℤ)) := by
    rintro ⟨u,s,j⟩ hz ⟨u',s',j'⟩ hz' he
    have hu : u = u' := congrArg Sigma.fst he
    have hs : s = s' := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) he
    subst u' s'
    obtain ⟨hu,hs,_,_,_⟩ := hJ (u,s,j) hz
    have hFactor : (u : ℤ)*s*((d : ℤ)*n-v) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hu.ne') (Nat.cast_ne_zero.mpr hs.ne'))
        (sub_ne_zero.mpr hvDiff)
    have hEqual : h'-j = h'-j' :=
      mul_left_cancel₀ hFactor ((hValue (u,s,j) hz).symm.trans (hValue (u,s,j') hz'))
    have hj : j = j' := by omega
    subst j'
    rfl
  simpa only [D,B,card_sigma] using card_le_card_of_injOn key hKey hInj
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorEnergy -/
section
noncomputable section
open Finset
open scoped Classical
namespace H1LowTail
private structure FouvrySmallFactorArguments.InBox (d : ℕ) (N S : Finset ℕ)
    (p : FouvrySmallFactorArguments) : Prop where
  n_mem : p.n ∈ N
  u_mem : p.u ∈ N
  v_mem : p.v ∈ N
  s_mem : p.s ∈ S
  t_mem : p.t ∈ S
  n_ne_u : (d : ℤ)*p.n ≠ p.u
  n_ne_v : (d : ℤ)*p.n ≠ p.v
  u_coprime : IsCoprime (p.u : ℤ) ((d : ℤ)*p.n)
private abbrev FouvrySmallFactorCollision := FouvrySmallFactorTerm × FouvrySmallFactorTerm
private def fouvrySmallFactorCollisions (a : ℤ) (d : ℕ) (J : Finset FouvrySmallFactorTerm) :
    Finset FouvrySmallFactorCollision :=
  (J ×ˢ J).filter fun z => z.1.1 = z.2.1 ∧
    fouvrySmallFactorFrequency a d z.1 = fouvrySmallFactorFrequency a d z.2
private theorem card_eq_sum_fibers {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (key : α → β) (hKey : ∀ x ∈ A, key x ∈ B) :
    A.card = ∑ b ∈ B, (A.filter (fun x => key x = b)).card := by
  simpa using (sum_fiberwise_of_maps_to hKey (fun _ => (1 : ℕ))).symm
private theorem fouvrySmallFactor_collision_card_le {a : ℤ} (ha : a ≠ 0) (d : ℕ)
    (J : Finset FouvrySmallFactorTerm) (N S : Finset ℕ) (H : Finset ℤ) (K : ℕ)
    (hN : ∀ n ∈ N, 0 < n) (hS : ∀ s ∈ S, 0 < s)
    (hJ : ∀ z ∈ J, z.1.InBox d N S ∧ z.2.1 ∈ H ∧ z.2.2 ∈ H)
    (hDiv : ∀ v ∈ N, ∀ t ∈ S, ∀ h ∈ H, ∀ g ∈ H,
      ((v : ℤ)*t*(h-g)).natAbs.divisors.card ≤ K)
    (hDiv' : ∀ v ∈ N, ∀ t ∈ S, ∀ h ∈ H, ∀ g ∈ H, ∀ n ∈ N,
      ∀ u ∈ ((v : ℤ)*t*(h-g)).natAbs.divisors,
      (((v : ℤ)*t*(h-g))*((d : ℤ)*n-u)).natAbs.divisors.card ≤ K) :
    (fouvrySmallFactorCollisions a d J).card ≤ J.card+N.card^2*S.card*H.card^3*K^2 := by
  let C := fouvrySmallFactorCollisions a d J
  let diag (z : FouvrySmallFactorCollision) : Prop := z.1.2.1 = z.2.2.1
  let same := C.filter diag
  let diff := C.filter fun z => ¬diag z
  have hC (z : FouvrySmallFactorCollision) (hz : z ∈ C) :
      (z.1 ∈ J ∧ z.2 ∈ J) ∧ z.1.1 = z.2.1 ∧
        fouvrySmallFactorFrequency a d z.1 = fouvrySmallFactorFrequency a d z.2 := by
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    exact ⟨mem_product.mp hz,h⟩
  have hEq {p : FouvrySmallFactorArguments} {h h' g g' : ℤ}
      (he : fouvrySmallFactorFrequency a d (p,h,h') = fouvrySmallFactorFrequency a d (p,g,g')) :
      p.left d*(h-g) = p.right d*(h'-g') := by
    have he' : h*p.left d-h'*p.right d = g*p.left d-g'*p.right d :=
      mul_left_cancel₀ ha he
    linear_combination he'
  have hSamePoint (z : FouvrySmallFactorCollision) (hz : z ∈ same) : z.2 = z.1 := by
    rcases z with ⟨⟨p,h,h'⟩,⟨p',g,g'⟩⟩
    obtain ⟨hz,hg⟩ := mem_filter.mp hz
    obtain ⟨⟨hz,_⟩,hp,hFreq⟩ := hC _ hz
    change p = p' at hp
    change h = g at hg
    subst p' g
    have hb := (hJ _ hz).1
    have hRight : p.right d ≠ 0 := by
      unfold FouvrySmallFactorArguments.right
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (hN _ hb.u_mem).ne')
        (Nat.cast_ne_zero.mpr (hS _ hb.s_mem).ne')) (sub_ne_zero.mpr hb.n_ne_v)
    have he := hEq hFreq
    rw [sub_self,mul_zero] at he
    have he' := (mul_eq_zero.mp he.symm).resolve_left hRight
    have hg' := sub_eq_zero.mp he'
    subst g'
    rfl
  have hSame : same.card ≤ J.card :=
    card_le_card_of_injOn Prod.fst
      (fun z hz => (hC z (mem_filter.mp hz).1).1.1)
      (by
        intro z hz w hw he
        exact Prod.ext he ((hSamePoint z hz).trans (he.trans (hSamePoint w hw).symm)))
  let B := N ×ˢ (N ×ˢ (S ×ˢ (H ×ˢ (H ×ˢ H))))
  let box (z : FouvrySmallFactorCollision) : ℕ × ℕ × ℕ × ℤ × ℤ × ℤ :=
    (z.1.1.n,z.1.1.v,z.1.1.t,z.1.2.1,z.1.2.2,z.2.2.1)
  have hBox (z : FouvrySmallFactorCollision) (hz : z ∈ diff) : box z ∈ B := by
    obtain ⟨⟨hz₁,hz₂⟩,_⟩ := hC z (mem_filter.mp hz).1
    obtain ⟨hb,hh,hh'⟩ := hJ _ hz₁
    exact mem_product.mpr ⟨hb.n_mem,mem_product.mpr ⟨hb.v_mem,mem_product.mpr
      ⟨hb.t_mem,mem_product.mpr ⟨hh,mem_product.mpr ⟨hh',(hJ _ hz₂).2.1⟩⟩⟩⟩⟩
  have hDiff : diff.card ≤ B.card*K^2 := by
    rw [card_eq_sum_fibers diff B box hBox,
      ← (show (∑ _ ∈ B, K^2) = B.card*K^2 by simp)]
    apply sum_le_sum
    rintro ⟨n,v,t,h,h',g⟩ hMem
    let F := diff.filter (fun z => box z = (n,v,t,h,h',g))
    let key (z : FouvrySmallFactorCollision) : ℕ × ℕ × ℤ := (z.1.1.u,z.1.1.s,z.2.2.2)
    change F.card ≤ K^2
    by_cases hNE : F.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hNE,card_empty]
      exact Nat.zero_le _
    have hInfo (z : FouvrySmallFactorCollision) (hz : z ∈ F) :
        z.1 ∈ J ∧ z.1.1 = z.2.1 ∧
        z.1.1.n = n ∧ z.1.1.v = v ∧ z.1.1.t = t ∧ z.1.2.1 = h ∧ z.1.2.2 = h' ∧
        z.2.2.1 = g ∧ ¬diag z ∧
        fouvrySmallFactorFrequency a d z.1 = fouvrySmallFactorFrequency a d z.2 := by
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      obtain ⟨hz'',hne⟩ := mem_filter.mp hz'
      obtain ⟨⟨hz₁,_⟩,hp,hf⟩ := hC z hz''
      obtain ⟨hn,hv,ht,hh,hh',hg⟩ : z.1.1.n = n ∧ z.1.1.v = v ∧ z.1.1.t = t ∧ z.1.2.1 = h ∧
          z.1.2.2 = h' ∧ z.2.2.1 = g := by
        simpa only [box,Prod.mk.injEq] using he
      exact ⟨hz₁,hp,hn,hv,ht,hh,hh',hg,hne,hf⟩
    have hInject : Set.InjOn key (↑F : Set FouvrySmallFactorCollision) := by
      rintro ⟨⟨p,i,i'⟩,⟨p',j,j'⟩⟩ hz ⟨⟨q,k,k'⟩,⟨q',l,l'⟩⟩ hw he
      change (p.u,p.s,j') = (q.u,q.s,l') at he
      obtain ⟨hu,hs,rfl⟩ := by simpa only [Prod.mk.injEq] using he
      obtain ⟨_,hp,hn,hv,ht,hh,hh',hg,_,_⟩ := hInfo _ hz
      obtain ⟨_,hq,hn',hv',ht',hi,hi',hl,_,_⟩ := hInfo _ hw
      change p = p' at hp
      change q = q' at hq
      subst p' q'
      have hpq : p = q := by
        cases p
        cases q
        simp only [FouvrySmallFactorArguments.mk.injEq]
        exact ⟨hn.trans hn'.symm,hu,hv.trans hv'.symm,hs,ht.trans ht'.symm⟩
      subst q
      change i = h at hh
      change i' = h' at hh'
      change j = g at hg
      change k = h at hi
      change k' = h' at hi'
      change l = g at hl
      subst i i' j k k' l
      rfl
    obtain ⟨z,hz⟩ := hNE
    obtain ⟨hz₁,_,hn,hv,ht,hh,hh',hg,hne,_⟩ := hInfo z hz
    obtain ⟨hNn,hNv,hSt,hHh,_,hHg⟩ : n ∈ N ∧ v ∈ N ∧ t ∈ S ∧ h ∈ H ∧ h' ∈ H ∧ g ∈ H := by
      simpa only [B,mem_product] using hMem
    have hVNe : (d : ℤ)*n ≠ v := by
      simpa only [hn,hv] using (hJ _ hz₁).1.n_ne_v
    have hHg' : h ≠ g := fun he => hne (hh.trans (he.trans hg.symm))
    have hData (p : ℕ × ℕ × ℤ) (hp : p ∈ F.image key) :
        0 < p.1 ∧ 0 < p.2.1 ∧ (d : ℤ)*n ≠ p.1 ∧ IsCoprime (p.1 : ℤ) ((d : ℤ)*n) ∧
        (v : ℤ)*t*((d : ℤ)*n-p.1)*(h-g) = (p.1 : ℤ)*p.2.1*((d : ℤ)*n-v)*(h'-p.2.2) := by
      obtain ⟨⟨⟨q,i,i'⟩,⟨q',j,j'⟩⟩,hw,rfl⟩ := mem_image.mp hp
      obtain ⟨hw₁,hq,hn,hv,ht,hi,hi',hj,_,hFreq⟩ := hInfo _ hw
      change q = q' at hq
      subst q'
      obtain hb := (hJ _ hw₁).1
      change q.n = n at hn
      change q.v = v at hv
      change q.t = t at ht
      change i = h at hi
      change i' = h' at hi'
      change j = g at hj
      rw [hi,hi',hj] at hFreq
      refine ⟨hN _ hb.u_mem,hS _ hb.s_mem,?_,?_,?_⟩
      · simpa only [key,hn] using hb.n_ne_u
      · simpa only [key,hn] using hb.u_coprime
      · simpa only [key,FouvrySmallFactorArguments.left,FouvrySmallFactorArguments.right,hn,hv,ht]
          using hEq hFreq
    rw [← card_image_of_injOn hInject]
    refine (fouvrySmallFactor_collision_fiber_card_le (hN _ hNv) (hS _ hSt) hHg' hVNe
      (F.image key) hData).trans ?_
    calc
      _ ≤ ∑ _ ∈ ((v : ℤ)*t*(h-g)).natAbs.divisors, K :=
        sum_le_sum fun u hu => hDiv' v hNv t hSt h hHh g hHg n hNn u hu
      _ ≤ K^2 := by
        simp only [sum_const,nsmul_eq_mul,pow_two]
        exact Nat.mul_le_mul_right K (hDiv v hNv t hSt h hHh g hHg)
  change C.card ≤ _
  rw [show C.card = same.card+diff.card from (card_filter_add_card_filter_not diag).symm]
  refine (Nat.add_le_add hSame hDiff).trans_eq ?_
  simp only [B,card_product]
  ring
private theorem fouvrySmallFactor_productFiber_card_le
    (P : Finset FouvrySmallFactorArguments) {r s : ℕ}
    (hData : ∀ p ∈ P, 0 < p.u ∧ 0 < p.n ∧ 0 < p.s ∧ p.products = (r,s))
    (hr : r ≠ 0) (hs : s ≠ 0) :
    P.card ≤ r.divisors.card*s.divisors.card^2 := by
  let code (p : FouvrySmallFactorArguments) := (p.u,p.n,p.s)
  let B := r.divisors ×ˢ (s.divisors ×ˢ s.divisors)
  have hInto (p : FouvrySmallFactorArguments) (hp : p ∈ P) : code p ∈ B := by
    have hProd := (hData p hp).2.2.2
    have hR : p.u*p.v = r := congrArg Prod.fst hProd
    have hS : p.n*p.s*p.t = s := congrArg Prod.snd hProd
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.v,hR.symm⟩,hr⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · exact Nat.mem_divisors.mpr ⟨⟨p.s*p.t,by rw [← hS]; ring⟩,hs⟩
    · exact Nat.mem_divisors.mpr ⟨⟨p.n*p.t,by rw [← hS]; ring⟩,hs⟩
  have hInj : Set.InjOn code (↑P : Set FouvrySmallFactorArguments) := by
    intro p hp q hq he
    obtain ⟨hu,hn,hS⟩ : p.u = q.u ∧ p.n = q.n ∧ p.s = q.s := by
      simpa only [code,Prod.mk.injEq] using he
    obtain ⟨hu₀,hn₀,hs₀,hp'⟩ := hData p hp
    have hProds := hp'.trans (hData q hq).2.2.2.symm
    have hOne : p.u*p.v = q.u*q.v := congrArg Prod.fst hProds
    have hTwo : p.n*p.s*p.t = q.n*q.s*q.t := congrArg Prod.snd hProds
    rw [← hu] at hOne
    rw [← hn,← hS] at hTwo
    have hv := Nat.eq_of_mul_eq_mul_left hu₀ hOne
    have ht := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn₀ hs₀) hTwo
    cases p
    cases q
    simp only [FouvrySmallFactorArguments.mk.injEq]
    exact ⟨hn,hu,hv,hS,ht⟩
  simpa only [B,card_product,pow_two,Nat.mul_assoc] using card_le_card_of_injOn code hInto hInj
private def fouvrySmallFactorCoefficient (a : ℤ) (d : ℕ) (J : Finset FouvrySmallFactorTerm)
    (weight : FouvrySmallFactorTerm → ℂ) (key : (ℕ × ℕ) × ℤ) : ℂ :=
  ∑ z ∈ J.filter (fun z => (z.1.products,fouvrySmallFactorFrequency a d z) = key), weight z
theorem fouvrySmallFactor_coefficient_energy_le {a : ℤ} (ha : a ≠ 0) (d : ℕ)
    (J : Finset FouvrySmallFactorTerm) (N S : Finset ℕ) (H : Finset ℤ) (K : ℕ)
    (weight : FouvrySmallFactorTerm → ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hN : ∀ n ∈ N, 0 < n) (hS : ∀ s ∈ S, 0 < s)
    (hJ : ∀ z ∈ J, z.1.InBox d N S ∧ z.2.1 ∈ H ∧ z.2.2 ∈ H)
    (hWeight : ∀ z ∈ J, ‖weight z‖ ≤ W)
    (hU : ∀ z ∈ J, z.1.products.1.divisors.card ≤ K)
    (hV : ∀ z ∈ J, z.1.products.2.divisors.card ≤ K)
    (hDiv : ∀ v ∈ N, ∀ t ∈ S, ∀ h ∈ H, ∀ g ∈ H,
      ((v : ℤ)*t*(h-g)).natAbs.divisors.card ≤ K)
    (hDiv' : ∀ v ∈ N, ∀ t ∈ S, ∀ h ∈ H, ∀ g ∈ H, ∀ n ∈ N,
      ∀ u ∈ ((v : ℤ)*t*(h-g)).natAbs.divisors,
      (((v : ℤ)*t*(h-g))*((d : ℤ)*n-u)).natAbs.divisors.card ≤ K) :
    (∑ key ∈ J.image (fun z => (z.1.products,fouvrySmallFactorFrequency a d z)),
      ‖fouvrySmallFactorCoefficient a d J weight key‖^2) ≤
      (K : ℝ)^3*W^2*((J.card : ℝ)+(N.card : ℝ)^2*S.card*(H.card : ℝ)^3*(K : ℝ)^2) := by
  let key (z : FouvrySmallFactorTerm) := (z.1.products,fouvrySmallFactorFrequency a d z)
  let keys := J.image key
  let C := fouvrySmallFactorCollisions a d J
  let CF (b : (ℕ × ℕ) × ℤ) := C.filter (fun z => key z.1 = b)
  have hCJ (z : FouvrySmallFactorCollision) (hz : z ∈ C) : z.1 ∈ J ∧ z.2 ∈ J :=
    mem_product.mp (mem_filter.mp hz).1
  have hOne (b : (ℕ × ℕ) × ℤ) (hb : b ∈ keys) :
      ‖fouvrySmallFactorCoefficient a d J weight b‖^2 ≤ (K : ℝ)^3*W^2*(CF b).card := by
    let F := J.filter (fun z => key z = b)
    let P := F.image Prod.fst
    let FP (p : FouvrySmallFactorArguments) := F.filter (fun z => z.1 = p)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have hPdata (p : FouvrySmallFactorArguments) (hp : p ∈ P) :
        0 < p.u ∧ 0 < p.n ∧ 0 < p.s ∧ p.products = v.1.products := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
      obtain ⟨huJ,huEq⟩ := mem_filter.mp hu
      have hB := (hJ u huJ).1
      exact ⟨hN _ hB.u_mem,hN _ hB.n_mem,hS _ hB.s_mem,congrArg Prod.fst huEq⟩
    have hVbox := (hJ v hv).1
    have hPosU : v.1.products.1 ≠ 0 := Nat.ne_of_gt
      (Nat.mul_pos (hN _ hVbox.u_mem) (hN _ hVbox.v_mem))
    have hPosV : v.1.products.2 ≠ 0 := Nat.ne_of_gt
      (Nat.mul_pos (Nat.mul_pos (hN _ hVbox.n_mem) (hS _ hVbox.s_mem)) (hS _ hVbox.t_mem))
    have hP : P.card ≤ K^3 := by
      refine (fouvrySmallFactor_productFiber_card_le P hPdata hPosU hPosV).trans ?_
      calc
        _ ≤ K*K^2 := Nat.mul_le_mul (hU v hv) (Nat.pow_le_pow_left (hV v hv) 2)
        _ = _ := by ring
    have hP' : (P.card : ℝ) ≤ (K : ℝ)^3 := by exact_mod_cast hP
    have hIntoP (z : FouvrySmallFactorCollision) (hz : z ∈ CF (key v)) : z.1.1 ∈ P := by
      obtain ⟨hzC,he⟩ := mem_filter.mp hz
      exact mem_image_of_mem Prod.fst (mem_filter.mpr ⟨(hCJ z hzC).1,he⟩)
    have hPair (p : FouvrySmallFactorArguments) :
        (CF (key v)).filter (fun z => z.1.1 = p) = FP p ×ˢ FP p := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,hp⟩ := mem_filter.mp hz
        obtain ⟨hzC,he⟩ := mem_filter.mp hz
        obtain ⟨hPair,hArgs,hFreq⟩ := mem_filter.mp hzC
        obtain ⟨hz₁,hz₂⟩ := mem_product.mp hPair
        have he' : key z.2 = key v :=
          (Prod.ext (congrArg FouvrySmallFactorArguments.products hArgs.symm) hFreq.symm).trans he
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hz₁,he⟩,hp⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hz₂,he'⟩,hArgs.symm.trans hp⟩⟩
      · intro hz
        obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
        obtain ⟨hz₁,hp⟩ := mem_filter.mp hz₁
        obtain ⟨hz₂,hp'⟩ := mem_filter.mp hz₂
        obtain ⟨hm₁,he₁⟩ := mem_filter.mp hz₁
        obtain ⟨hm₂,he₂⟩ := mem_filter.mp hz₂
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm₁,hm₂⟩,
          hp.trans hp'.symm,congrArg Prod.snd (he₁.trans he₂.symm)⟩,he₁⟩,hp⟩
    have hCount : (CF (key v)).card = ∑ p ∈ P, (FP p).card^2 := by
      rw [card_eq_sum_fibers (CF (key v)) P (fun z => z.1.1) hIntoP]
      exact sum_congr rfl fun p _ => by rw [hPair,card_product,pow_two]
    have hWeightSq (p : FouvrySmallFactorArguments) :
        ‖∑ u ∈ FP p, weight u‖^2 ≤ W^2*((FP p).card : ℝ)^2 := by
      have h := (norm_sum_le (FP p) weight).trans
        (show (∑ u ∈ FP p, ‖weight u‖) ≤ ((FP p).card : ℝ)*W by
          simpa using sum_le_sum (fun u hu => hWeight u (mem_filter.mp (mem_filter.mp hu).1).1))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
    change ‖∑ u ∈ F, weight u‖^2 ≤ _
    rw [← sum_fiberwise_of_maps_to (fun u hu => (mem_image_of_mem Prod.fst hu : u.1 ∈ P)) weight]
    calc
      _ ≤ (P.card : ℝ)*∑ p ∈ P, ‖∑ u ∈ FP p, weight u‖^2 := by
        apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
        simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (fun p => ‖∑ u ∈ FP p, weight u‖)
      _ ≤ (K : ℝ)^3*∑ p ∈ P, W^2*((FP p).card : ℝ)^2 :=
        mul_le_mul hP' (sum_le_sum fun p _ => hWeightSq p) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by
        rw [← mul_sum,← mul_assoc]
        congr 1
        exact_mod_cast hCount.symm
  have hCount : C.card = ∑ b ∈ keys, (CF b).card :=
    card_eq_sum_fibers C keys (fun z => key z.1) (fun z hz => mem_image_of_mem _ (hCJ z hz).1)
  have hLast : (C.card : ℝ) ≤
      (J.card : ℝ)+(N.card : ℝ)^2*S.card*(H.card : ℝ)^3*(K : ℝ)^2 := by
    exact_mod_cast fouvrySmallFactor_collision_card_le ha d J N S H K hN hS hJ hDiv hDiv'
  change (∑ b ∈ keys, ‖fouvrySmallFactorCoefficient a d J weight b‖^2) ≤ _
  calc
    _ ≤ ∑ b ∈ keys, (K : ℝ)^3*W^2*(CF b).card := sum_le_sum hOne
    _ = (K : ℝ)^3*W^2*(C.card : ℝ) := by
      rw [← mul_sum]
      congr 1
      exact_mod_cast hCount.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hLast (by positivity)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquare -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
private def fouvrySmallFactorPair
    (z : Sigma (fun _ : ℕ => FouvrySmallFactorRow × FouvrySmallFactorRow)) :
    FouvrySmallFactorTerm :=
  (⟨z.1,z.2.1.u,z.2.2.u,z.2.1.s,z.2.2.s⟩,z.2.1.h,z.2.2.h)
private def fouvrySmallFactorProductPhase (b r : ℕ) (key : (ℕ × ℕ) × ℤ) : ℂ :=
  if (b*key.1.1).Coprime (r*key.1.2) then
    fourier 1 (((key.2 : ℝ)*(wPhaseInverse (b*key.1.1) (r*key.1.2) : ℝ)/
      ((r : ℝ)*key.1.2) : ℝ) : UnitAddCircle)
  else 0
private theorem fouvrySmallFactorPair_injective : Function.Injective fouvrySmallFactorPair := by
  rintro ⟨n,⟨⟨u,s,h⟩,⟨v,t,g⟩⟩⟩ ⟨n',⟨⟨u',s',h'⟩,⟨v',t',g'⟩⟩⟩ he
  simp only [fouvrySmallFactorPair,Prod.mk.injEq,FouvrySmallFactorArguments.mk.injEq] at he
  obtain ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩ := he
  rfl
private theorem fourier_mul_conj_eq_sub (u v : UnitAddCircle) :
    fourier 1 u*conj (fourier 1 v) = fourier 1 (u-v) := by
  have hConj : (AddCircle.toCircle (-v) : ℂ) = conj (AddCircle.toCircle v : ℂ) := by
    have hUnit : (AddCircle.toCircle v : ℂ) ≠ 0 := by
      have hn := Circle.norm_coe (AddCircle.toCircle v)
      intro h
      rw [h,norm_zero] at hn
      exact zero_ne_one hn
    apply mul_left_cancel₀ hUnit
    calc
      _ = (AddCircle.toCircle (v + -v) : ℂ) := by rw [AddCircle.toCircle_add,Circle.coe_mul]
      _ = 1 := by simp
      _ = _ := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]; norm_num
  simp only [fourier_apply,one_zsmul,sub_eq_add_neg,AddCircle.toCircle_add,Circle.coe_mul,hConj]
theorem fouvrySmallFactor_grouped_square (a : ℤ) (d b r : ℕ)
    (N : Finset ℕ) (T : ℕ → Finset FouvrySmallFactorRow) (weight : ℕ → FouvrySmallFactorRow → ℂ)
    (hr : 0 < r) (hN : ∀ n ∈ N, 0 < n)
    (hs : ∀ n ∈ N, ∀ z ∈ T n, 0 < z.s)
    (hCross : ∀ n ∈ N, ∀ u ∈ T n, ∀ v ∈ T n, u.u.Coprime v.s) :
    let J := (N.sigma (fun n => T n ×ˢ T n)).image fouvrySmallFactorPair
    let key (z : FouvrySmallFactorTerm) := (z.1.products,fouvrySmallFactorFrequency a d z)
    let w (z : FouvrySmallFactorTerm) :=
      weight z.1.n ⟨z.1.u,z.1.s,z.2.1⟩ * conj (weight z.1.n ⟨z.1.v,z.1.t,z.2.2⟩)
    (∑ n ∈ N, ‖∑ z ∈ T n,
      if (b*z.u).Coprime ((n*r)*z.s) then
        weight n z*fourier 1 (z.phase a d b (n*r) n) else 0‖^2) =
      (∑ z ∈ J.image key,
        fouvrySmallFactorCoefficient a d J w z * fouvrySmallFactorProductPhase b r z).re := by
  intro J key w
  let f (n : ℕ) (z : FouvrySmallFactorRow) : ℂ :=
    if (b*z.u).Coprime ((n*r)*z.s) then weight n z*fourier 1 (z.phase a d b (n*r) n) else 0
  have hFold (k : (ℕ × ℕ) × ℤ) :
      fouvrySmallFactorCoefficient a d J w k * fouvrySmallFactorProductPhase b r k =
        ∑ z ∈ J.filter (fun z => key z = k), w z*fouvrySmallFactorProductPhase b r (key z) := by
    unfold fouvrySmallFactorCoefficient
    rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  have hNorm (n : ℕ) : ((‖∑ z ∈ T n, f n z‖^2 : ℝ) : ℂ) =
      (∑ z ∈ T n, f n z)*conj (∑ z ∈ T n, f n z) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hSum : (∑ k ∈ J.image key,
      fouvrySmallFactorCoefficient a d J w k * fouvrySmallFactorProductPhase b r k) =
      ∑ z ∈ J, w z*fouvrySmallFactorProductPhase b r (key z) := by
    simp_rw [hFold]
    exact sum_fiberwise_of_maps_to (fun _ hz => mem_image_of_mem key hz) _
  change (∑ n ∈ N, ‖∑ z ∈ T n, f n z‖^2) = _
  rw [hSum,← Complex.ofReal_re (∑ n ∈ N, ‖∑ z ∈ T n, f n z‖^2),Complex.ofReal_sum]
  apply congrArg Complex.re
  simp only [hNorm,map_sum,sum_mul_sum]
  rw [show J = (N.sigma (fun n => T n ×ˢ T n)).image fouvrySmallFactorPair from rfl,
    sum_image fouvrySmallFactorPair_injective.injOn,sum_sigma]
  apply sum_congr rfl
  intro n hn
  rw [sum_product]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  let c := n*r
  let p : FouvrySmallFactorArguments := ⟨n,u.u,v.u,u.s,v.s⟩
  have hRow (z : FouvrySmallFactorRow) : f n z =
      if (b*z.u).Coprime (c*z.s) then weight n z*fourier 1 (z.phase a d b c n) else 0 :=
    rfl
  have hMod : c*(u.s*v.s) = r*(n*u.s*v.s) := by dsimp only [c]; ring
  have hNum : b*u.u*v.u = b*(u.u*v.u) := by ring
  have hMask : (b*u.u*v.u).Coprime (c*(u.s*v.s)) ↔
      (b*u.u).Coprime (c*u.s) ∧ (b*v.u).Coprime (c*v.s) := by
    have h₁ := hCross n hn u hu v hv
    have h₂ := hCross n hn v hv u hu
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    tauto
  change f n u*conj (f n v) =
    (weight n u*conj (weight n v))*fouvrySmallFactorProductPhase b r
      (p.products,fouvrySmallFactorFrequency a d (p,u.h,v.h))
  by_cases hC : (b*u.u*v.u).Coprime (c*(u.s*v.s))
  · obtain ⟨hu',hv'⟩ := hMask.mp hC
    have hPhase := fouvrySmallFactor_inversePhase (b := b) (c := c) a u.h v.h d p
      (Nat.mul_pos (hN n hn) hr) (hs n hn u hu) (hs n hn v hv) hC
    have hC' : (b*p.products.1).Coprime (r*p.products.2) := by
      simpa only [p,FouvrySmallFactorArguments.products,← hNum,← hMod] using hC
    rw [hRow u,hRow v,if_pos hu',if_pos hv',fouvrySmallFactorProductPhase,if_pos hC',map_mul]
    calc
      _ = (weight n u*conj (weight n v))*
          (fourier 1 (u.phase a d b c n)*conj (fourier 1 (v.phase a d b c n))) := by ring
      _ = _ := by
        rw [fourier_mul_conj_eq_sub]
        congr 1
        have he : u.phase a d b c n-v.phase a d b c n = _ := hPhase
        rw [he]
        simp only [p,FouvrySmallFactorArguments.products,hMod,hNum]
        dsimp only [c]
        push_cast
        ring
  · have hC' : ¬(b*p.products.1).Coprime (r*p.products.2) := by
      simpa only [p,FouvrySmallFactorArguments.products,← hNum,← hMod] using hC
    rw [fouvrySmallFactorProductPhase,if_neg hC',mul_zero,hRow u,hRow v]
    by_cases hu' : (b*u.u).Coprime (c*u.s)
    · have hv' : ¬(b*v.u).Coprime (c*v.s) := fun hv' => hC (hMask.mpr ⟨hu',hv'⟩)
      simp only [if_neg hv',map_zero,mul_zero]
    · simp only [if_neg hu',zero_mul]
end H1LowTail
end
end
/- H1AWuLiZeroAverage -/
section
open Finset
namespace H1AWu
theorem sum_scaled_dvd_mul_reciprocal_le
    (Q : Finset ℕ) {L U d : ℕ} (hL : 0 < L) (hQ : Q ⊆ Icc L U) (hd : 0 < d)
    (s : ℕ) :
    (∑ c ∈ Q, if d ∣ c*s then (d : ℝ)/(c : ℝ) else 0) ≤
      ((U : ℝ)/L)*(d.gcd s : ℝ) := by
  let g := d.gcd s
  let d₀ := d/g
  let s₀ := s/g
  have hg : g ≠ 0 := Nat.gcd_ne_zero_left hd.ne'
  have hd₀ : d₀*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d s)
  have hs₀ : s₀*g = s := Nat.div_mul_cancel (Nat.gcd_dvd_right d s)
  have hc : d₀.Coprime s₀ := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg)
  have hRed (c : ℕ) : d ∣ c*s ↔ d₀ ∣ c := calc
    d ∣ c*s ↔ d₀*g ∣ (c*s₀)*g := by rw [hd₀,mul_assoc,hs₀]
    _ ↔ d₀ ∣ c*s₀ := mul_dvd_mul_iff_right hg
    _ ↔ d₀ ∣ c := ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩
  have hCast : (d : ℝ) = (g : ℝ)*(d₀ : ℝ) := by
    exact_mod_cast (hd₀.symm.trans (mul_comm d₀ g))
  calc
    _ = (g : ℝ)*∑ c ∈ Q, if d₀ ∣ c then (d₀ : ℝ)/(c : ℝ) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro c _
      by_cases hh : d₀ ∣ c
      · rw [if_pos ((hRed c).2 hh),if_pos hh,hCast,mul_div_assoc]
      · have hu : ¬ d ∣ c*s := fun h => hh ((hRed c).1 h)
        simp only [if_neg hu,if_neg hh,mul_zero]
    _ ≤ (g : ℝ)*((U : ℝ)/L) := mul_le_mul_of_nonneg_left
      (H1Head.Pascadi.sum_dvd_scaled_reciprocal_le (d := d₀) Q hL hQ)
      (Nat.cast_nonneg _)
    _ = _ := mul_comm ..
theorem sum_norm_ramanujan_fixed_factor_div_le (Q : Finset ℕ) {L U s : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hQ : Q ⊆ Icc L U) {y : ℤ} (hy : y ≠ 0) :
    (∑ c ∈ Q, ‖H1Head.Pascadi.ramanujan (c*s) y‖/(c : ℝ)) ≤
      ((U : ℝ)/L)*∑ d ∈ y.natAbs.divisors, (d.gcd s : ℝ) := by
  calc
    _ ≤ ∑ c ∈ Q, ∑ d ∈ y.natAbs.divisors, if d ∣ c*s then (d : ℝ)/(c : ℝ) else 0 := by
      apply sum_le_sum
      intro c hc
      have hc' := hL.trans_le (mem_Icc.mp (hQ hc)).1
      apply (div_le_div_of_nonneg_right
        (H1Head.Pascadi.ramanujan_norm_le_divisor_majorant (Nat.mul_pos hc' hs) hy)
        (Nat.cast_nonneg _)).trans
      rw [div_eq_mul_inv, sum_mul]
      apply le_of_eq
      apply sum_congr rfl
      intro d _
      by_cases h : d ∣ c*s <;> simp [h,div_eq_mul_inv]
    _ = ∑ d ∈ y.natAbs.divisors, ∑ c ∈ Q, if d ∣ c*s then (d : ℝ)/(c : ℝ) else 0 := by
      rw [sum_comm]
    _ ≤ ∑ d ∈ y.natAbs.divisors, ((U : ℝ)/L)*(d.gcd s : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd' : 0 < d := Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp hd).1 (Int.natAbs_pos.mpr hy)
      exact sum_scaled_dvd_mul_reciprocal_le Q hL hQ hd' s
    _ = _ := (mul_sum ..).symm
theorem sum_norm_ramanujan_fixed_factor_div_le_gcd (Q : Finset ℕ) {L U s : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hQ : Q ⊆ Icc L U) {y : ℤ} (hy : y ≠ 0) :
    (∑ c ∈ Q, ‖H1Head.Pascadi.ramanujan (c*s) y‖/(c : ℝ)) ≤
      ((U : ℝ)/L)*(y.natAbs.divisors.card : ℝ)*(y.natAbs.gcd s : ℝ) := by
  apply (sum_norm_ramanujan_fixed_factor_div_le Q hL hs hQ hy).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ y.natAbs.divisors, (y.natAbs.gcd s : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hDvd := Nat.dvd_gcd
        ((Nat.gcd_dvd_left d s).trans (Nat.mem_divisors.mp hd).1) (Nat.gcd_dvd_right d s)
      exact_mod_cast Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (Int.natAbs_ne_zero.mpr hy))) hDvd
    _ = _ := by simp
end H1AWu
end
/- H1BTypeIIFullLevelWuLiSmallFactorPoissonZero -/
section
noncomputable section
open Finset H1Head.Pascadi H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform
namespace H1LowTail
private theorem fouvrySmallFactor_levelUnit_inv {u q : ℕ} [NeZero q] (hu : u.Coprime q) :
    (↑(ZMod.unitOfCoprime u hu)⁻¹ : ZMod q) = (wPhaseInverse u q : ZMod q) := by
  rw [← ZMod.inv_coe_unit,ZMod.coe_unitOfCoprime]
  apply ZMod.inv_eq_of_mul_eq_one
  have he := (ZMod.intCast_eq_intCast_iff ((u : ℤ)*wPhaseInverse u q) 1 q).mpr
    (wPhaseInverse_spec hu)
  simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using he
theorem fouvrySmallFactor_completeKloosterman_level_unit {q u : ℕ} [NeZero q]
    (hu : u.Coprime q) (j ℓ : ℤ) :
    completeKloosterman q (j : ZMod q) (ℓ*wPhaseInverse u q) =
      completeKloosterman q ((j : ZMod q)*(u : ZMod q)⁻¹) ℓ := by
  let v := ZMod.unitOfCoprime u hu
  have hV : (↑v⁻¹ : ZMod q) = (wPhaseInverse u q : ZMod q) :=
    fouvrySmallFactor_levelUnit_inv hu
  have hAct : (↑v⁻¹ : ZMod q) = (u : ZMod q)⁻¹ := by
    rw [← ZMod.inv_coe_unit,show (v : ZMod q) = u from rfl]
  have hInv : (↑v⁻¹ : ZMod q)*(v : ZMod q) = 1 := by
    rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  rw [← hAct,completeKloosterman_eq_sum_units,completeKloosterman_eq_sum_units]
  apply Fintype.sum_equiv (Equiv.mulLeft v)
  intro z
  change ZMod.stdAddChar ((j : ZMod q)*(z : ZMod q) +
    ((ℓ*wPhaseInverse u q : ℤ) : ZMod q)*(↑z⁻¹ : ZMod q)) =
      ZMod.stdAddChar (((j : ZMod q)*(↑v⁻¹ : ZMod q))*((v*z : (ZMod q)ˣ) : ZMod q) +
        (ℓ : ZMod q)*(↑((v*z)⁻¹) : ZMod q))
  simp only [Int.cast_mul,← hV,mul_inv_rev,Units.val_mul]
  congr 1
  calc
    _ = (j : ZMod q)*(z : ZMod q) + (ℓ : ZMod q)*((↑z⁻¹ : ZMod q)*(↑v⁻¹ : ZMod q)) := by ring
    _ = _ := by
      rw [show ((j : ZMod q)*(↑v⁻¹ : ZMod q))*((v : ZMod q)*(z : ZMod q)) =
        (j : ZMod q)*((↑v⁻¹ : ZMod q)*(v : ZMod q))*(z : ZMod q) by ring,hInv,mul_one]
theorem fouvrySmallFactor_poissonZero_eq (d r : ℕ) (key : (ℕ × ℕ) × ℤ)
    [NeZero (r*key.1.2)] (D : ℝ) :
    let q := r*key.1.2
    let u := d*key.1.1
    (if u.Coprime q then
      ((D/(q : ℝ)) • (𝓕 dyadicCutoffSchwartz) 0) *
        completeKloosterman q 0 (key.2*wPhaseInverse u q)
    else 0) = if u.Coprime q then
      ((D : ℂ)*(𝓕 dyadicCutoffSchwartz) 0)*ramanujan q key.2/(q : ℂ)
    else 0 := by
  intro q u
  by_cases hu : u.Coprime q
  · have hK : completeKloosterman q 0 (key.2*wPhaseInverse u q) = ramanujan q key.2 := by
      have h := fouvrySmallFactor_completeKloosterman_level_unit hu 0 key.2
      simp only [Int.cast_zero,zero_mul] at h
      rw [h,completeKloosterman_eq_sum_units,ramanujan_eq_unit_sum key.2 (1 : (ZMod q)ˣ)]
      simp only [zero_mul,zero_add,one_mul]
    rw [if_pos hu,if_pos hu,hK]
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast]
    ring
  · rw [if_neg hu,if_neg hu]
theorem norm_fouvrySmallFactor_poissonZero_sum_le (R : Finset ℕ) {L U s : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hR : R ⊆ Icc L U) (u : ℕ) {ℓ : ℤ} (hℓ : ℓ ≠ 0)
    (w : ℕ → ℂ) (hw : ∀ r ∈ R, ‖w r‖ ≤ 1) (F : ℂ) :
    ‖∑ r ∈ R, w r*(if u.Coprime (r*s) then F*ramanujan (r*s) ℓ/(↑(r*s) : ℂ) else 0)‖ ≤
      ‖F‖*((U : ℝ)/L)*(ℓ.natAbs.divisors.card : ℝ) := by
  have hTerm (r : ℕ) (hr : r ∈ R) :
      ‖w r*(if u.Coprime (r*s) then F*ramanujan (r*s) ℓ/(↑(r*s) : ℂ) else 0)‖ ≤
        (‖F‖/(s : ℝ))*(‖ramanujan (r*s) ℓ‖/(r : ℝ)) := by
    by_cases hu : u.Coprime (r*s)
    · have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr (hL.trans_le (mem_Icc.mp (hR hr)).1)
      have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
      simp only [if_pos hu,norm_mul,norm_div,Complex.norm_natCast,Nat.cast_mul]
      calc
        _ ≤ 1*(‖F‖*‖ramanujan (r*s) ℓ‖/((r : ℝ)*s)) :=
          mul_le_mul_of_nonneg_right (hw r hr) (by positivity)
        _ = _ := by field_simp [hr₀.ne',hs₀.ne']
    · simp only [if_neg hu,mul_zero,norm_zero]
      positivity
  calc
    _ ≤ ∑ r ∈ R, (‖F‖/(s : ℝ))*(‖ramanujan (r*s) ℓ‖/(r : ℝ)) :=
      (norm_sum_le _ _).trans (sum_le_sum hTerm)
    _ = (‖F‖/(s : ℝ))*∑ r ∈ R, ‖ramanujan (r*s) ℓ‖/(r : ℝ) :=
      (mul_sum ..).symm
    _ ≤ (‖F‖/(s : ℝ))*(((U : ℝ)/L)*(ℓ.natAbs.divisors.card : ℝ)*(ℓ.natAbs.gcd s : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_norm_ramanujan_fixed_factor_div_le_gcd R hL hs hR hℓ)
        (by positivity)
    _ ≤ (‖F‖/(s : ℝ))*(((U : ℝ)/L)*(ℓ.natAbs.divisors.card : ℝ)*(s : ℝ)) := by
      gcongr
      exact_mod_cast Nat.gcd_le_right ℓ.natAbs hs
    _ = _ := by field_simp [(Nat.cast_pos.mpr hs : (0 : ℝ) < s).ne']
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorCusp -/
section
noncomputable section
open Finset Real MeasureTheory Set H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform ComplexConjugate InnerProductSpace
namespace H1LowTail
private def fouvrySmallFactorCompletedFrequency (u q : ℕ) (D : ℝ) (j ℓ : ℤ) : ℂ :=
  if hq : 0 < q then
    letI : NeZero q := ⟨hq.ne'⟩
    ((D/(q:ℝ)) • (𝓕 dyadicCutoffSchwartz) ((D/(q:ℝ))*j)) *
      completeKloosterman q (j : ZMod q) (ℓ*wPhaseInverse u q)
  else 0
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorInterval -/
section
noncomputable section
open Finset Real Set H1Spectrum H1.ShortC2
namespace H1LowTail
theorem twoCusp_pair_level_fiber_card_le (T : Finset (ℕ × ℕ)) {l : ℕ} (hl : 0 < l) :
    (T.filter (fun p => p.1*p.2 = l)).card ≤ l.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr
      ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hl.ne'⟩
  · intro p hp v hv hpv
    have hpL := (mem_filter.mp hp).2
    have hvL := (mem_filter.mp hv).2
    have hp₀ : 0 < p.1 := Nat.pos_of_ne_zero (fun h =>
      hl.ne' (by simpa only [h,zero_mul] using hpL.symm))
    have he : p.1*p.2 = p.1*v.2 := by rw [← hpv] at hvL; exact hpL.trans hvL.symm
    exact Prod.ext hpv (Nat.mul_left_cancel hp₀ he)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorAbel -/
section
noncomputable section
open Real Set H1.ShortC2 H1Spectrum H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform ContDiff
namespace H1LowTail
theorem fouvrySmallFactor_cusp_gramScale_le_one {u s : ℕ} (hu : 0 < u)
    (c : TwoCuspModulus u s) {x N Q R E : ℝ}
    (hx : 0 < x) (hN : 0 < N) (hR : 0 < R) (hE : 0 < E)
    {j ℓ : ℤ} (hj : (j.natAbs:ℝ) ≤ E*(N*R))
    (hℓ : (ℓ.natAbs:ℝ) ≤ E*(N^3*Q^2*R^3/x))
    (huN : N^2/E ≤ (u:ℝ)) (hsN : N*R^2/E ≤ (s:ℝ))
    (hSave : E^5*Q^2 ≤ x) :
    gramScale (ℓ.natAbs:ℝ) (j.natAbs:ℝ) (twoCuspWidth c) ≤ 1 := by
  have hWidth := twoCuspWidth_pos hu c
  have hsc : (s:ℝ) ≤ c.val := by
    exact_mod_cast Nat.le_of_dvd c.property.1 c.property.2.1
  have hc : N*R^2/E ≤ (c.val:ℝ) := hsN.trans hsc
  have hSmall : E^2*Q^2/x ≤ 1/E^3 := by
    apply (div_le_div_iff₀ hx (by positivity : 0 < E^3)).2
    simpa only [one_mul,show (E^2*Q^2)*E^3 = E^5*Q^2 by ring] using hSave
  apply (div_le_iff₀ hWidth).2
  rw [one_mul]
  apply (sqrt_le_left hWidth.le).2
  have hWidthSq : (twoCuspWidth c)^2 = (c.val:ℝ)^2*(u:ℝ) := by
    rw [twoCuspWidth,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [hWidthSq]
  calc
    _ ≤ (E*(N^3*Q^2*R^3/x))*(E*(N*R)) :=
      mul_le_mul hℓ hj (Nat.cast_nonneg _) (by positivity)
    _ = (N^4*R^4)*(E^2*Q^2/x) := by ring
    _ ≤ (N^4*R^4)*(1/E^3) := mul_le_mul_of_nonneg_left hSmall (by positivity)
    _ = (N*R^2/E)^2*(N^2/E) := by field_simp [hE.ne']
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2)
      huN (by positivity) (sq_nonneg (c.val:ℝ))
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorAbelReturn -/
section
noncomputable section
open Finset MeasureTheory Real Set H1Spectrum H1.ShortC2 H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
private def fouvrySmallFactorPoissonRow {u s : ℕ} (K : ℕ) (w : ℝ → ℂ) (C D : ℝ) (j ℓ : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (K/s), w ((r:ℝ)/C) * (if u.Coprime (r*s) then
    fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorBudget -/
section
noncomputable section
open Real
namespace H1.ShortC2
theorem fouvrySmallFactor_completed_exceptional_budget
    {C S P P₀ L F : ℝ} (hC : 0 < C) (hS : 0 < S)
    (hP : 0 < P) (hPP : P ≤ P₀) (hPL : P₀ ≤ L) (hF : 0 < F) (hFL : F ≤ L) :
    let A := P*(L/P)^(31/16:ℝ)
    let Z := max 1 (C^2*S*L/(P*F*A))
    P*L*(1+sqrt (F*Z/L))*(1+sqrt (F/L)) ≤
      4*P₀*L+2*C*sqrt S*P₀*(L/P₀)^(1/32:ℝ) := by
  intro A Z
  have hP₀ := hP.trans_le hPP
  have hL := hP₀.trans_le hPL
  have hRatio : 0 < L/P := div_pos hL hP
  have hA : 0 < A := mul_pos hP (rpow_pos_of_pos hRatio _)
  let B := C*sqrt S/sqrt (P*A)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hZS : F*Z/L = max (F/L) (C^2*S/(P*A)) := by
    change F*max 1 (C^2*S*L/(P*F*A))/L = _
    rw [mul_max_of_nonneg _ _ hF.le, ← max_div_div_right hL.le, mul_one]
    congr 1
    field_simp <;> ring
  have hSQ : sqrt (C^2*S/(P*A)) = B := by
    rw [sqrt_div (mul_nonneg (sq_nonneg _) hS.le),sqrt_mul (sq_nonneg C),sqrt_sq hC.le]
  have hF₁ : sqrt (F/L) ≤ 1 := by rw [← sqrt_one]; exact sqrt_le_sqrt ((div_le_one hL).2 hFL)
  have hZb : 1+sqrt (F*Z/L) ≤ 2+B := by
    have hMono : Monotone sqrt := fun _ _ h => sqrt_le_sqrt h
    rw [hZS,hMono.map_max,hSQ]
    have h := max_le (hF₁.trans (le_add_of_nonneg_right hB))
      (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num))
    linarith only [h]
  have hSqrtPA : sqrt (P*A) = P*(L/P)^(31/32:ℝ) := by
    rw [show P*A = P^2*(L/P)^(31/16:ℝ) by dsimp only [A]; ring,
      sqrt_mul (sq_nonneg _),sqrt_sq hP.le,sqrt_eq_rpow,← rpow_mul hRatio.le]
    norm_num
  have hPow : (L/P)^(31/32:ℝ)*(L/P)^(1/32:ℝ) = L/P := by
    rw [← rpow_add hRatio,show (31/32:ℝ)+1/32 = 1 by norm_num,rpow_one]
  have hEval : P*L*B = C*sqrt S*P*(L/P)^(1/32:ℝ) := by
    dsimp only [B]
    have hDen : 0 < sqrt (P*A) := sqrt_pos.mpr (mul_pos hP hA)
    have he : L/sqrt (P*A) = (L/P)^(1/32:ℝ) := by
      apply (div_eq_iff hDen.ne').2
      rw [hSqrtPA,mul_left_comm,(mul_comm ((L/P)^(1/32:ℝ))),hPow]
      field_simp
    calc
      _ = C*sqrt S*P*(L/sqrt (P*A)) := by ring
      _ = _ := by rw [he]
  have hInc :
      P*(L/P)^(1/32:ℝ) ≤ P₀*(L/P₀)^(1/32:ℝ) := by
    have hForm (m : ℝ) (hm : 0 < m) : m*(L/m)^(1/32:ℝ) = L^(1/32:ℝ)*m^(31/32:ℝ) := calc
      _ = L^(1/32:ℝ)*(m/m^(1/32:ℝ)) := by rw [div_rpow hL.le hm.le]; ring
      _ = _ := by
        rw [show (31/32:ℝ) = 1-1/32 by norm_num,rpow_sub hm,rpow_one]
    rw [hForm P hP,hForm P₀ hP₀]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hP.le hPP (by norm_num)) (by positivity)
  calc
    _ ≤ P*L*(2+B)*2 := by gcongr; linarith only [hF₁]
    _ = 4*(P*L)+2*(P*L*B) := by ring
    _ ≤ 4*(P₀*L)+2*(C*sqrt S*(P₀*(L/P₀)^(1/32:ℝ))) := by
      rw [hEval]
      have h := mul_le_mul_of_nonneg_left hInc (show 0 ≤ C*sqrt S by positivity)
      rw [← mul_assoc] at h
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPP hL.le) (by norm_num))
        (mul_le_mul_of_nonneg_left h (by norm_num))
    _ = _ := by ring
theorem fouvrySmallFactor_completed_physical_budget {N Q R E C D U S L : ℝ}
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hE : 1 ≤ E)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hU : 0 ≤ U) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hCQ : C ≤ E*Q) (hDQR : D ≤ E*(Q*R)) (hUN : U ≤ E*N^2)
    (hSNR : S ≤ E*(N*R^2)) (hLNR : L ≤ E*(N^3*R^2)) :
    let P₀ := E*(N*R)
    D^2*U*(4*P₀*L+2*C*sqrt S*P₀*(L/P₀)^(1/32:ℝ)) ≤
      E^6*(4*N^6*Q^2*R^5+
        2*N^3*sqrt N*Q^3*R^4*(N^2*R)^(1/32:ℝ)) := by
  intro P₀
  have hE₀ : 0 < E := zero_lt_one.trans_le hE
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hP₀ : 0 < P₀ := mul_pos hE₀ (mul_pos hN₀ hR₀)
  have hr : L/P₀ ≤ N^2*R := by
    apply (div_le_iff₀ hP₀).2
    exact hLNR.trans_eq (by dsimp only [P₀]; ring)
  have hRoot : sqrt S ≤ E*sqrt N*R := calc
    _ ≤ sqrt (E*(N*R^2)) := sqrt_le_sqrt hSNR
    _ = sqrt E*sqrt N*R := by
      rw [sqrt_mul hE₀.le,sqrt_mul hN₀.le,sqrt_sq hR₀.le,mul_assoc]
    _ ≤ _ := by
      have he : sqrt E ≤ E := (sqrt_le_left hE₀.le).2
        (by simpa only [pow_two] using le_mul_of_one_le_right hE₀.le hE)
      gcongr
  have hReg : D^2*U*(4*P₀*L) ≤ E^6*(4*N^6*Q^2*R^5) := by
    calc
      _ ≤ (E*(Q*R))^2*(E*N^2)*(4*(E*(N*R))*(E*(N^3*R^2))) := by
        dsimp only [P₀]
        gcongr
      _ = E^5*(4*N^6*Q^2*R^5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hE (by decide)) (by positivity)
  have hExc : D^2*U*(2*C*sqrt S*P₀*(L/P₀)^(1/32:ℝ)) ≤
      E^6*(2*N^3*sqrt N*Q^3*R^4*(N^2*R)^(1/32:ℝ)) := by
    calc
      _ ≤ (E*(Q*R))^2*(E*N^2)*(2*(E*Q)*(E*sqrt N*R)*(E*(N*R))*(N^2*R)^(1/32:ℝ)) := by
        dsimp only [P₀]
        have he := rpow_le_rpow (div_nonneg hL hP₀.le) hr (by norm_num : (0:ℝ) ≤ 1/32)
        gcongr
      _ = _ := by ring
  rw [mul_add,mul_add]
  exact add_le_add hReg hExc
end H1.ShortC2
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorParameters -/
section
noncomputable section
open Real Set H1.ShortC2
namespace H1LowTail
theorem fouvrySmallFactor_small_completed_parameter
    {x N Q R E P F L S C : ℝ} (hx : 0 < x) (hN : 0 < N) (hQ : 0 < Q)
    (hR : 0 < R) (hE : 0 < E) (hP : 0 < P) (hF : 0 < F)
    (hL : N^3*R^2/E ≤ L) (hS : N*R^2/E ≤ S) (hC : Q/E ≤ C)
    (hP₀ : P ≤ E*(N*R)) (hF₀ : F ≤ E*(N^3*Q^2*R^3/x)) (hSave : 256*E^6 ≤ x) :
    completedPoissonScale (C*sqrt S) P F L ≤ 1/16 := by
  have hL₀ : 0 < L := (by positivity : 0 < N^3*R^2/E).trans_le hL
  have hS₀ : 0 < S := (by positivity : 0 < N*R^2/E).trans_le hS
  have hC₀ : 0 < C := (div_pos hQ hE).trans_le hC
  have hC' : 0 < C*sqrt S := mul_pos hC₀ (sqrt_pos.mpr hS₀)
  apply (sq_le_sq₀ (completedPoissonScale_pos hC' hP hF hL₀).le (by norm_num)).1
  rw [completedPoissonScale_sq hC' hP hF hL₀,mul_pow,sq_sqrt hS₀.le]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ (E*(N*R))*(E*(N^3*Q^2*R^3/x)) := mul_le_mul hP₀ hF₀ hF.le (by positivity)
    _ = (N^4*Q^2*R^4)*(E^2/x) := by ring
    _ ≤ (N^4*Q^2*R^4)*((1/16:ℝ)^2/E^4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ hx (by positivity : 0 < E^4)).2
      nlinarith only [hSave,show E^2*E^4 = E^6 by ring]
    _ = (1/16:ℝ)^2*((Q/E)^2*(N*R^2/E)*(N^3*R^2/E)) := by field_simp [hE.ne']
    _ ≤ _ := by gcongr
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorPhysicalBudget -/
section
noncomputable section
open Real H1.ShortC2
namespace H1LowTail
theorem fouvrySmallFactor_completed_amplitude_le {N Q R E C D U S L P F μ M ε : ℝ}
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hE : 1 ≤ E)
    (hC : 0 < C) (hD : 0 ≤ D) (hU : 0 ≤ U) (hS : 0 < S)
    (hP : 1 ≤ P) (hF : 0 < F) (hFL : F ≤ L) (hμ : 0 ≤ μ) (hε : 0 ≤ ε)
    (hM : M ≤ 2*μ*L)
    (hCQ : C ≤ E*Q) (hDQR : D ≤ E*(Q*R)) (hUN : U ≤ E*N^2)
    (hSNR : S ≤ E*(N*R^2)) (hLNR : L ≤ E*(N^3*R^2))
    (hP₀ : P ≤ E*(N*R)) (hPL : E*(N*R) ≤ L) :
    let A := P*(L/P)^(31/16:ℝ)
    let Z := max 1 (C^2*S*L/(P*F*A))
    (sqrt (M*P)+sqrt (μ*(L*P)*(L*P)^ε*(1+sqrt (F*Z/L))*(1+sqrt (F/L))))*
      (D*sqrt U) ≤
      4*E^3*sqrt (μ*(L*P)^ε)*
        (N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)) := by
  intro A Z
  let P₀ := E*(N*R)
  let T := 4*P₀*L+2*C*sqrt S*P₀*(L/P₀)^(1/32:ℝ)
  let W := μ*(L*P)^ε
  let G := N^3*Q*R^(5/2:ℝ)
  let B := N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)
  have hN₀ := zero_lt_one.trans_le hN
  have hQ₀ := zero_lt_one.trans_le hQ
  have hR₀ := zero_lt_one.trans_le hR
  have hE₀ := zero_lt_one.trans_le hE
  have hP₁ := zero_lt_one.trans_le hP
  have hL := hF.trans_le hFL
  have hL₁ : 1 ≤ L := hP.trans (hP₀.trans hPL)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hT : 0 ≤ T := by dsimp only [T,P₀]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hμW : μ ≤ W := le_mul_of_one_le_right hμ
    (one_le_rpow (one_le_mul_of_one_le_of_one_le hL₁ hP) hε)
  have hOrd : M*P ≤ W*T := calc
    _ ≤ (2*μ*L)*P := mul_le_mul_of_nonneg_right hM hP₁.le
    _ = μ*(2*P*L) := by ring
    _ ≤ W*T := by
      apply mul_le_mul hμW _ (by positivity) hW
      dsimp only [T]
      calc
        _ ≤ 2*P₀*L := by gcongr
        _ ≤ 4*P₀*L := by dsimp only [P₀]; gcongr; norm_num
        _ ≤ _ := le_add_of_nonneg_right (by dsimp only [P₀]; positivity)
  have hExc : μ*(L*P)*(L*P)^ε*(1+sqrt (F*Z/L))*(1+sqrt (F/L)) ≤ W*T := calc
    _ = W*(P*L*(1+sqrt (F*Z/L))*(1+sqrt (F/L))) := by dsimp only [W]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fouvrySmallFactor_completed_exceptional_budget hC hS hP₁ hP₀ hPL hF hFL) hW
  have hRealPowSq (u α : ℝ) (hu : 0 ≤ u) : (u^α)^2 = u^(α*2) := by
    rw [← rpow_mul_natCast hu,Nat.cast_ofNat]
  have hGSq : G^2 = N^6*Q^2*R^5 := by
    dsimp only [G]
    rw [mul_pow,mul_pow,hRealPowSq R _ hR₀.le]
    have hRpow : R^((5/2:ℝ)*2) = R^(5:ℕ) := by
      calc
        _ = R^(((5:ℕ):ℝ)) := congrArg (fun a : ℝ => R^a) (by norm_num)
        _ = _ := Real.rpow_natCast R 5
    rw [hRpow]
    ring
  have hNSqrt : N^(7/2:ℝ) = N^3*sqrt N := calc
    _ = N^((3:ℕ)+(1/2:ℝ)) := by norm_num
    _ = _ := by rw [rpow_add hN₀,rpow_natCast,sqrt_eq_rpow]
  have hBSq : B^2 = N^3*sqrt N*Q^3*R^4*(N^2*R)^(1/32:ℝ) := by
    dsimp only [B]
    simp only [mul_pow,hRealPowSq _ _ hN₀.le,hRealPowSq _ _ hQ₀.le,
      hRealPowSq _ _ (show 0 ≤ N^2*R by positivity)]
    have hQpow : Q^((3/2:ℝ)*2) = Q^(3:ℕ) := by
      calc
        _ = Q^(((3:ℕ):ℝ)) := congrArg (fun a : ℝ => Q^a) (by norm_num)
        _ = _ := Real.rpow_natCast Q 3
    rw [hQpow,show (7/4:ℝ)*2 = 7/2 by norm_num,show (1/64:ℝ)*2 = 1/32 by norm_num,hNSqrt]
    ring
  have hAmp : D*sqrt U*sqrt T ≤ 2*E^3*(G+B) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    calc
      _ = D^2*U*T := by rw [mul_pow,mul_pow,sq_sqrt hU,sq_sqrt hT]
      _ ≤ E^6*(4*G^2+2*B^2) := by
        rw [hGSq,hBSq]
        convert fouvrySmallFactor_completed_physical_budget hN hQ hR hE hC.le hD hU hS.le hL.le
          hCQ hDQR hUN hSNR hLNR using 1 <;> (try dsimp only [T,P₀]) <;> ring
      _ ≤ E^6*(2*(G+B))^2 := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg hG hB,sq_nonneg B]) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (sqrt (W*T)+sqrt (W*T))*(D*sqrt U) :=
      mul_le_mul_of_nonneg_right (add_le_add (sqrt_le_sqrt hOrd) (sqrt_le_sqrt hExc)) (by positivity)
    _ = 2*sqrt W*(D*sqrt U*sqrt T) := by rw [sqrt_mul hW]; ring
    _ ≤ 2*sqrt W*(2*E^3*(G+B)) := mul_le_mul_of_nonneg_left hAmp (by positivity)
    _ = _ := by ring
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorWeightedBox -/
section
section
noncomputable section
open Finset Function Real Set H1.ShortC2 H1Spectrum H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff
namespace H1LowTail
private def fouvrySmallFactorCompletedRect (Q : Finset (ℕ × ℕ)) (K : ℕ)
    (w : ℝ → ℂ) (C D : ℝ) (A B : ℤ) (I J : ℕ) (d : Q → ℕ → ℂ) : ℂ :=
  ∑ q ∈ Q.attach,∑ i ∈ range I,∑ j ∈ range J,d q j*
    fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K w C D (A+i) (B+j)
section
theorem norm_fouvrySmallFactorCompletedRect_le (hEst : FixedSmoothInputs) (positive : Bool) {ε : ℝ} (hε : 0 < ε) :
    let w : ℝ → ℂ := (fun u : ℝ => (dyadicCutoff u : ℂ))
    ∃ L ≥ 0, ∀ {P R N S U C D : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hN : 1 ≤ N) (hNR : N ≤ R)
      (hS : 0 < S) (hU : 0 ≤ U) (hC : 0 < C) (hD : 0 ≤ D)
      (Q : Finset (ℕ × ℕ)) (hQ : ∀ q : Q, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc R (2*R))
      (hQu : ∀ q : Q, (q.val.1:ℝ) ≤ U) (hQs : ∀ q : Q, (q.val.2:ℝ) ∈ Set.Icc S (2*S))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : Q, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (A B : ℤ) (I J : ℕ) (hA : P ≤ (A:ℝ)) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*N)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P)
      (hBu : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Set.Icc N (2*N))
      (hSign : ∀ j ∈ range J, if positive then 0 < B+(j:ℤ) else B+(j:ℤ) < 0)
      (d : Q → ℕ → ℂ) (K : ℕ),
      let X := completedPoissonScale (C*sqrt S) P N R
      let Z := max 1 ((X⁻¹*X⁻¹)/(P*(R/P)^(31/16:ℝ)))
      X ≤ 1/16 → completedGramModulusLimit P N X⁻¹ ≤ K →
      (∀ q : Q, ∀ i ∈ range I, ∀ j ∈ range J, ∀ c ∈ twoCuspModuli q.val.1 q.val.2 K,
        gramScale ((B+(j:ℤ)).natAbs:ℝ) ((A+(i:ℤ)).natAbs:ℝ) (twoCuspWidth c) ≤ 1) →
      ‖fouvrySmallFactorCompletedRect Q K w C D A B I J d‖ ≤
        L*(1+log X⁻¹)^2*(sqrt ((Q.card:ℝ)*P)+
          sqrt (μ*(R*P)*(R*P)^ε*(1+sqrt (N*Z/R))*(1+sqrt (N/R))))*
        (D*sqrt U)*sqrt (∑ q ∈ Q.attach,∑ j ∈ range J,‖d q j‖^2) :=
  by
  intro w
  obtain ⟨V,hV,hBound⟩ := hEst.rectangle positive ε hε
  refine ⟨V,hV,?_⟩
  intro P R N S U C D hP hPR hN hNR hS hU hC hD Q hQ hQu hQs μ hμ hDiv
    A B I J hA hI hJ hAu hBu hSign d K X Z hX hK hGram
  have hG (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J)
      (c : ℕ) (hc : c ∈ Finset.Icc 1 K) (hd : q.val.2 ∣ c) (hcop : q.val.1.Coprime c) :
      sqrt (((B+(j:ℤ)).natAbs:ℝ)*(A+(i:ℤ)).natAbs)/(c*sqrt q.val.1) ≤ 1 := by
    let c' : TwoCuspModulus q.val.1 q.val.2 :=
      ⟨c,(Finset.mem_Icc.mp hc).1,hd,hcop⟩
    exact hGram q i hi j hj c' ((mem_twoCuspModuli c').mpr (Finset.mem_Icc.mp hc).2)
  have h := hBound P N R S U C D μ hP hPR hN hNR hS hU hC hD hμ Q
    (fun q => ⟨(hQ q).1,(hQ q).2.1,(hQ q).2.2.1,(hQ q).2.2.2,hQu q,hQs q,hDiv q⟩)
    A B I J hA hI hJ hAu hBu hSign d K hX hK hG
  have hCutoff : (⇑dyadicCutoffSchwartz : ℝ → ℂ) =
      fun y => ((⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ)) y : ℂ) := by
    funext y
    simp only [dyadicCutoffSchwartz_apply,dyadicCutoff,dyadicBump]
  simpa only [fouvrySmallFactorCompletedRect,fouvrySmallFactorPoissonRow,
    fouvrySmallFactorCompletedFrequency,completeKloosterman,reciprocalPhase,wPhaseInverse,
    SchwartzMap.fourier_coe,hCutoff,w,dyadicCutoff,dyadicBump,X,Z,completedPoissonScale] using h
end
end H1LowTail
end
end
section
noncomputable section
open Finset Real Set H1.ShortC2 H1Spectrum H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff
namespace H1LowTail
theorem fouvrySmallFactor_pair_card_le (T : Finset (ℕ × ℕ)) {L μ : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hT : ∀ q : T, 0 < q.val.1 ∧ 0 < q.val.2 ∧ ((q.val.1*q.val.2:ℕ):ℝ) ≤ 2*L)
    (hDiv : ∀ q : T, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ) :
    (T.card:ℝ) ≤ 2*μ*L := by
  let f (q : ℕ × ℕ) := q.1*q.2
  let W := T.image f
  have hw (l : ℕ) (hl : l ∈ W) : 0 < l ∧ (l:ℝ) ≤ 2*L ∧ (l.divisors.card:ℝ) ≤ μ := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
    obtain ⟨hu,hs,hm⟩ := hT ⟨q,hq⟩
    exact ⟨Nat.mul_pos hu hs,hm,hDiv ⟨q,hq⟩⟩
  have hW : W ⊆ Finset.Icc 1 ⌊2*L⌋₊ := fun l hl =>
    Finset.mem_Icc.mpr ⟨(hw l hl).1,Nat.le_floor (hw l hl).2.1⟩
  have hCard : (W.card:ℝ) ≤ 2*L := by
    have hc : W.card ≤ ⌊2*L⌋₊ := by simpa using Finset.card_le_card hW
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  calc
    (T.card:ℝ) = ∑ _q ∈ T, (1:ℝ) := by simp
    _ = ∑ l ∈ W,∑ _q ∈ T.filter (fun q => f q = l), (1:ℝ) :=
      (sum_fiberwise_of_maps_to (t := W) (fun _ hq => mem_image_of_mem f hq)
        (fun _ => (1:ℝ))).symm
    _ ≤ ∑ _l ∈ W, μ := by
      refine sum_le_sum (fun l hl => ?_)
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr (twoCusp_pair_level_fiber_card_le T (hw l hl).1)).trans (hw l hl).2.2
    _ = (W.card:ℝ)*μ := by simp
    _ ≤ 2*L*μ := mul_le_mul_of_nonneg_right hCard hμ
    _ = _ := by ring
section
theorem norm_fouvrySmallFactorCompletedRect_physical_le (hEst : FixedSmoothInputs) (positive : Bool) {ε : ℝ} (hε : 0 < ε) :
    let w : ℝ → ℂ := (fun u : ℝ => (dyadicCutoff u : ℂ))
    ∃ V ≥ 0, ∀ {x N Q R E P F L S C D : ℝ} (hx : 0 < x) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
      (hR : 1 ≤ R) (hE : 1 ≤ E) (hP : 1 ≤ P) (hF : 1 ≤ F) (hD : 0 ≤ D)
      (hCQ : Q/E ≤ C) (hCQ' : C ≤ E*Q) (hDQR : D ≤ E*(Q*R))
      (hSNR : N*R^2/E ≤ S) (hSNR' : S ≤ E*(N*R^2))
      (hLNR : N^3*R^2/E ≤ L) (hLNR' : L ≤ E*(N^3*R^2))
      (hP₀ : 2*P ≤ E*(N*R)) (hPL : E*(N*R) ≤ L)
      (hF₀ : 2*F ≤ E*(N^3*Q^2*R^3/x)) (hFL : F ≤ L)
      (hSaveX : 256*E^6 ≤ x) (hSaveQ : E^5*Q^2 ≤ x)
      (T : Finset (ℕ × ℕ)) (hT : ∀ q : T, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L))
      (hTu : ∀ q : T, (q.val.1:ℝ) ∈ Set.Icc (N^2/E) (E*N^2))
      (hTs : ∀ q : T, (q.val.2:ℝ) ∈ Set.Icc S (2*S))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : T, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (A B : ℤ) (I J : ℕ) (hA : P ≤ (A:ℝ)) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*F)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P)
      (hBu : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Set.Icc F (2*F))
      (hSign : ∀ j ∈ range J, if positive then 0 < B+(j:ℤ) else B+(j:ℤ) < 0)
      (d : T → ℕ → ℂ) (K : ℕ),
      let X := completedPoissonScale (C*sqrt S) P F L
      completedGramModulusLimit P F X⁻¹ ≤ K →
      ‖fouvrySmallFactorCompletedRect T K w C D A B I J d‖ ≤
        V*(1+log X⁻¹)^2 * E^3 * sqrt (μ*(L*P)^ε) *
          (N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)) * sqrt (∑ q ∈ T.attach, ∑ j ∈ range J, ‖d q j‖^2) := by
  intro w
  obtain ⟨V,hV,hBound⟩ := norm_fouvrySmallFactorCompletedRect_le hEst positive hε
  refine ⟨4*V, by positivity, ?_⟩
  intro x N Q R E P F L S C D hx hN hQ hR hE hP hF hD hCQ hCQ' hDQR hSNR hSNR'
    hLNR hLNR' hP₀ hPL hF₀ hFL hSaveX hSaveQ T hT hTu hTs μ hμ hDiv A B I J hA hI hJ
    hAu hBu hSign d K X hK
  have hN₀ := zero_lt_one.trans_le hN
  have hQ₀ := zero_lt_one.trans_le hQ
  have hR₀ := zero_lt_one.trans_le hR
  have hE₀ := zero_lt_one.trans_le hE
  have hP' := zero_lt_one.trans_le hP
  have hF' := zero_lt_one.trans_le hF
  have hS : 0 < S := (by positivity : 0 < N*R^2/E).trans_le hSNR
  have hC : 0 < C := (div_pos hQ₀ hE₀).trans_le hCQ
  have hL : 0 < L := hF'.trans_le hFL
  have hP₁ : P ≤ E*(N*R) := by linarith only [hP',hP₀]
  have hF₁ : F ≤ E*(N^3*Q^2*R^3/x) := by linarith only [hF',hF₀]
  have hX : X ≤ 1/16 := fouvrySmallFactor_small_completed_parameter hx hN₀ hQ₀ hR₀ hE₀ hP' hF'
    hLNR hSNR hCQ hP₁ hF₁ hSaveX
  have hG (q : T) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J)
      (c : TwoCuspModulus q.val.1 q.val.2) (_ : c ∈ twoCuspModuli q.val.1 q.val.2 K) :
      gramScale ((B+(j:ℤ)).natAbs:ℝ) ((A+(i:ℤ)).natAbs:ℝ) (twoCuspWidth c) ≤ 1 := by
    have hAi : 0 < A+(i:ℤ) := by
      exact_mod_cast hP'.trans_le (hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg i)))
    have hAi' : ((A+(i:ℤ)).natAbs:ℝ) = ((A+(i:ℤ)):ℝ) := by
      simpa only [Int.cast_add,Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hAi.le)
    exact fouvrySmallFactor_cusp_gramScale_le_one (zero_lt_one.trans (hT q).1) c hx hN₀ hR₀ hE₀
      (j := A+i) (ℓ := B+j) (hAi'.trans_le ((hAu i hi).trans hP₀)) ((hBu j hj).2.trans hF₀)
      (hTu q).1 (hSNR.trans (hTs q).1) hSaveQ
  have hCount := fouvrySmallFactor_pair_card_le T hμ hL.le
    (fun q => ⟨zero_lt_one.trans (hT q).1,(hT q).2.1,(hT q).2.2.2.2⟩) hDiv
  have hb := hBound hP (hP₁.trans hPL) hF hFL hS (by positivity : 0 ≤ E*N^2) hC hD T hT
    (fun q => (hTu q).2) hTs hμ hDiv A B I J hA hI hJ hAu hBu hSign d K hX hK hG
  have hAmp := fouvrySmallFactor_completed_amplitude_le hN hQ hR hE hC hD (by positivity : 0 ≤ E*N^2)
    hS hP hF' hFL hμ hε.le hCount hCQ' hDQR le_rfl hSNR' hLNR' hP₁ hPL
  have hXSq : X^2 = P*F/(C^2*S*L) := by
    rw [show X^2 = _ from completedPoissonScale_sq (mul_pos hC (sqrt_pos.2 hS)) hP' hF' hL,
      mul_pow,sq_sqrt hS.le]
  have hZ : X⁻¹*X⁻¹/(P*(L/P)^(31/16:ℝ)) = C^2*S*L/(P*F*(P*(L/P)^(31/16:ℝ))) := by
    rw [← mul_inv,← pow_two,hXSq,inv_div]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  let c := V*(1+log X⁻¹)^2
  let M := sqrt (∑ q ∈ T.attach, ∑ j ∈ range J, ‖d q j‖^2)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hM : 0 ≤ M := sqrt_nonneg _
  dsimp only at hb hAmp
  rw [hZ] at hb
  refine hb.trans ?_
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hAmp hc) hM
  convert h using 1 <;> dsimp only [c,M] <;> ring
end
end H1LowTail
end
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorCutoff -/
section
noncomputable section
open Finset H1Spectrum H1Head.Pascadi
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1LowTail
theorem norm_fouvrySmallFactor_completed_tail_le (A : ℕ) :
    ∃ C > (0:ℝ), ∀ {u r s : ℕ} (hr : 0 < r) (hs : 0 < s)
      {D : ℝ} (hD : 0 < D) (ℓ : ℤ) (J : ℕ),
      ‖(∑ k ∈ dyadicCutoffNatSupport D, (scaledDyadicCutoff D k:ℂ) *
          fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)) -
        (if u.Coprime (r*s) then ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ),
          fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0)‖ ≤
        C*((r*s:ℕ):ℝ)/(1+(D/((r*s:ℕ):ℝ))*(J:ℝ))^A := by
  obtain ⟨C,hC,hBound⟩ := norm_fractionRowS1_sub_completed_interval_le A
  refine ⟨C,hC,?_⟩
  intro u r s hr hs D hD ℓ J
  let q := r*s
  have hq : 0 < q := Nat.mul_pos hr hs
  have : NeZero q := ⟨hq.ne'⟩
  by_cases hu : u.Coprime q
  · let U := ZMod.unitOfCoprime u hu
    have hU : (U:ZMod q) = (u:ZMod q) := rfl
    have hUinv : (↑U⁻¹:ZMod q) = (u:ZMod q)⁻¹ := by rw [← ZMod.inv_coe_unit,hU]
    have hf (z : ℤ) :
        fourier 1 ((((z:ℝ)/(q:ℝ)):ℝ):UnitAddCircle) = ZMod.stdAddChar (z:ZMod q) := by
      rw [fourier_coe_apply,ZMod.stdAddChar_coe]
      push_cast
      ring_nf
    have hInv {k : ℕ} (hk : (u*k).Coprime q) :
        (wPhaseInverse (u*k) q:ZMod q) = (((u*k:ℕ):ZMod q))⁻¹ := by
      symm
      apply ZMod.inv_eq_of_mul_eq_one
      have h := (ZMod.intCast_eq_intCast_iff (((u*k:ℕ):ℤ)*wPhaseInverse (u*k) q) 1 q).mpr
        (wPhaseInverse_spec hk)
      simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_one] using h
    have hEq :
        (∑ k ∈ dyadicCutoffNatSupport D, (scaledDyadicCutoff D k:ℂ) *
          fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)) = fractionRowS1 q D U ℓ := by
      rw [fractionRowS1_eq_original]
      apply sum_congr rfl
      intro k _
      let Ck := (scaledDyadicCutoff D k:ℂ)
      have hProd : ((u*k)*1).Coprime q ↔ k.Coprime q := by
        rw [mul_one,Nat.coprime_mul_iff_left]
        exact ⟨And.right,fun hk => ⟨hu,hk⟩⟩
      change Ck * (if ((u*k)*1).Coprime q then
        fourier 1 ((((ℓ:ℝ)*(wPhaseInverse ((u*k)*1) q:ℝ)/((r:ℝ)*s)):ℝ):UnitAddCircle)
        else 0) = _
      simp only [hProd]
      by_cases hk : k.Coprime q
      · have hCast : (r:ℝ)*(s:ℝ) = (q:ℝ) := by simp only [q,Nat.cast_mul]
        rw [if_pos hk,if_pos hk,mul_one,hCast,show
          ((ℓ:ℝ)*(wPhaseInverse (u*k) q:ℝ)) = ((ℓ*wPhaseInverse (u*k) q:ℤ):ℝ) by
            norm_cast,hf]
        rw [Int.cast_mul,hInv (hu.mul_left hk),Nat.cast_mul,hU]
      · rw [if_neg hk,if_neg hk,mul_zero]
    have hTerms (j : ℤ) :
        fouvrySmallFactorCompletedFrequency u q D j ℓ =
          bfiPoissonWeight D q j * completeKloosterman q ((j:ZMod q)*(↑U⁻¹:ZMod q)) ℓ := by
      simp only [fouvrySmallFactorCompletedFrequency,dif_pos hq,bfiPoissonWeight,hUinv,
        fouvrySmallFactor_completeKloosterman_level_unit hu]
    change ‖_-(if u.Coprime q then ∑ j ∈ Icc (-(J:ℤ)) (J:ℤ),
      fouvrySmallFactorCompletedFrequency u q D j ℓ else 0)‖ ≤ _
    rw [hEq,if_pos hu]
    simp_rw [hTerms]
    exact hBound hD U ℓ J
  · have hZero (k : ℕ) : fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ) = 0 := by
      simp only [fouvrySmallFactorProductPhase,mul_one]
      exact if_neg (fun h => hu (Nat.coprime_mul_iff_left.mp h).1)
    change ‖_-(if u.Coprime q then _ else 0)‖ ≤ _
    rw [if_neg hu,sum_eq_zero (fun k _ => by rw [hZero,mul_zero]),sub_zero,norm_zero]
    positivity
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorRowReturn -/
section
noncomputable section
open Finset H1Spectrum H1Head.Pascadi H1Head.BFI H1.ShortC2 H1AWu
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform
namespace H1LowTail
private def fouvrySmallFactorInverseRow (u s a b : ℕ) (w : ℝ → ℂ) (C D : ℝ) (ℓ : ℤ) : ℂ :=
  ∑ r ∈ Icc a b, w ((r:ℝ)/C) * ∑ k ∈ dyadicCutoffNatSupport D,
    (scaledDyadicCutoff D k:ℂ) * fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)
theorem norm_fouvrySmallFactorInverseRow_sub_nonzero_le (A : ℕ) :
    ∃ V > (0:ℝ), ∀ (u s a b J K : ℕ) (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s)
      (hK : b*s ≤ K) (w : ℝ → ℂ) (C : ℝ) {D : ℝ} (hD : 0 < D)
      (hw : ∀ r ∈ Icc a b, ‖w ((r:ℝ)/C)‖ ≤ 1)
      (hws : ∀ r ∈ Icc 1 (K/s), r ∉ Icc a b → w ((r:ℝ)/C) = 0)
      {ℓ : ℤ} (hℓ : ℓ ≠ 0),
      let U := (Icc (-(J:ℤ)) (J:ℤ)).erase 0
      ‖fouvrySmallFactorInverseRow u s a b w C D ℓ -
        ∑ j ∈ U, fouvrySmallFactorPoissonRow (u := u) (s := s) K w C D j ℓ‖ ≤
        (b:ℝ)*(V*((b*s:ℕ):ℝ)/(1+(D/((b*s:ℕ):ℝ))*(J:ℝ))^A) +
        ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/a)*(ℓ.natAbs.divisors.card:ℝ) := by
  obtain ⟨V,hV,hTail⟩ := norm_fouvrySmallFactor_completed_tail_le A
  refine ⟨V,hV,?_⟩
  intro u s a b J K ha hab hs hK w C D hD hw hws ℓ hℓ U
  let T := Icc a b
  let I := Icc (-(J:ℤ)) (J:ℤ)
  let W (r : ℕ) := w ((r:ℝ)/C)
  let f (r : ℕ) (j : ℤ) := if u.Coprime (r*s) then
    fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0
  let g (r : ℕ) := ∑ k ∈ dyadicCutoffNatSupport D,
    (scaledDyadicCutoff D k:ℂ) * fouvrySmallFactorProductPhase (u*k) r ((1,s),ℓ)
  let E := V*((b*s:ℕ):ℝ)/(1+(D/((b*s:ℕ):ℝ))*(J:ℝ))^A
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hb := ha.trans_le hab
  have h0 : (0:ℤ) ∈ I := mem_Icc.mpr ⟨by omega,by omega⟩
  have hsub : T ⊆ Icc 1 (K/s) := fun r hr =>
    mem_Icc.mpr ⟨ha.trans_le (mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans ((Nat.le_div_iff_mul_le hs).mpr hK)⟩
  have hrPos (r : ℕ) (hr : r ∈ T) := ha.trans_le (mem_Icc.mp hr).1
  have hf (r : ℕ) : (∑ j ∈ I, f r j) =
      (if u.Coprime (r*s) then ∑ j ∈ I, fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0) := by
    by_cases hc : u.Coprime (r*s)
    · simp only [f,if_pos hc]
    · simp only [f,if_neg hc,sum_const_zero]
  have hCut (r : ℕ) (hr : r ∈ T) : ‖W r*g r-W r*(∑ j ∈ I,f r j)‖ ≤ E := by
    have hr₀ := hrPos r hr
    have hrs : 0 < ((r*s:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hr₀ hs)
    have hbs : ((r*s:ℕ):ℝ) ≤ ((b*s:ℕ):ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_right s (mem_Icc.mp hr).2)
    have hD' := div_le_div_of_nonneg_left hD.le hrs hbs
    rw [← mul_sub,norm_mul,hf]
    calc
      _ ≤ ‖g r-(if u.Coprime (r*s) then ∑ j ∈ I,
            fouvrySmallFactorCompletedFrequency u (r*s) D j ℓ else 0)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (hw r hr)
      _ ≤ V*((r*s:ℕ):ℝ)/(1+(D/((r*s:ℕ):ℝ))*(J:ℝ))^A := hTail hr₀ hs hD ℓ J
      _ ≤ E := by
        dsimp only [E]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hbs hV.le)
          (by positivity) (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hD' (Nat.cast_nonneg _))) A)
  have hAll : ‖(∑ r ∈ T,W r*g r)-(∑ r ∈ T,W r*∑ j ∈ I,f r j)‖ ≤ (b:ℝ)*E := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hCut).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hcard : T.card ≤ b := by rw [show T = Icc a b from rfl,Nat.card_Icc]; omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hE
  have hZero : ‖∑ r ∈ T,W r*f r 0‖ ≤
      ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/a)*(ℓ.natAbs.divisors.card:ℝ) := by
    let F := (D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0
    have he (r : ℕ) (hr : r ∈ T) : f r 0 = if u.Coprime (r*s) then
        F*ramanujan (r*s) ℓ/(↑(r*s):ℂ) else 0 := by
      have hrs := Nat.mul_pos (hrPos r hr) hs
      haveI : NeZero (r*s) := ⟨hrs.ne'⟩
      simpa only [f,fouvrySmallFactorCompletedFrequency,dif_pos hrs,Int.cast_zero,mul_zero,F,mul_one]
        using fouvrySmallFactor_poissonZero_eq u r ((1,s),ℓ) D
    rw [sum_congr rfl (fun r hr => congrArg (fun z => W r*z) (he r hr))]
    exact norm_fouvrySmallFactor_poissonZero_sum_le T ha hs (U := b) (Subset.rfl) u hℓ W hw F
  have hExt (j : ℤ) :
      fouvrySmallFactorPoissonRow (u := u) (s := s) K w C D j ℓ = ∑ r ∈ T,W r*f r j := by
    symm
    exact sum_subset hsub (fun r hr hn => by rw [show W r = 0 from hws r hr hn,zero_mul])
  have hSplit : (∑ r ∈ T,W r*∑ j ∈ I,f r j) =
      (∑ j ∈ U, fouvrySmallFactorPoissonRow (u := u) (s := s) K w C D j ℓ) +
      ∑ r ∈ T,W r*f r 0 := by
    simp_rw [hExt]
    rw [sum_comm (s := U) (t := T),← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [← mul_sum,← mul_add,sum_erase_add _ _ h0]
  change ‖(∑ r ∈ T,W r*g r)-_‖ ≤ _
  rw [hSplit] at hAll
  have hCombine (a b c : ℂ) : ‖a-b‖ ≤ ‖a-(b+c)‖ + ‖c‖ := by
    simpa only [sub_add_eq_sub_sub,sub_add_cancel] using norm_add_le (a-(b+c)) c
  exact (hCombine _ _ _).trans (add_le_add hAll hZero)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSignedReturn -/
section
section
noncomputable section
open Finset Real H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff ComplexConjugate FourierTransform
namespace H1LowTail
theorem fouvrySmallFactorCompletedFrequency_neg (u q : ℕ) (D : ℝ) (j ℓ : ℤ) :
    fouvrySmallFactorCompletedFrequency u q D (-j) ℓ =
      conj (fouvrySmallFactorCompletedFrequency u q D j (-ℓ)) := by
  by_cases hq : 0 < q
  · haveI : NeZero q := ⟨hq.ne'⟩
    let k := ℓ*wPhaseInverse u q
    have hk : -ℓ*wPhaseInverse u q = -k := neg_mul _ _
    have hNeg : completeKloosterman q ((-j:ℤ):ZMod q) k =
        completeKloosterman q (j:ZMod q) (-k) := by
      simpa only [H1AWu.completionKloosterman,completeKloosterman_eq_sum_units,Int.cast_neg,
        neg_neg] using H1AWu.completionKloosterman_neg_neg q (j:ZMod q) (-(k:ZMod q))
    simp only [fouvrySmallFactorCompletedFrequency,dif_pos hq,hk]
    change bfiPoissonWeight D q (-j) * completeKloosterman q ((-j:ℤ):ZMod q) k =
      conj (bfiPoissonWeight D q j * completeKloosterman q (j:ZMod q) (-k))
    rw [map_mul,bfiPoissonWeight_neg,completeKloosterman_conj,hNeg]
  · simp only [fouvrySmallFactorCompletedFrequency,dif_neg hq,map_zero]
theorem fouvrySmallFactorPoissonRow_neg {u s : ℕ} (K : ℕ) (w : ℝ → ℝ)
    (C D : ℝ) (j ℓ : ℤ) :
    fouvrySmallFactorPoissonRow (u := u) (s := s) K (fun t => (w t:ℂ)) C D (-j) ℓ =
      conj (fouvrySmallFactorPoissonRow (u := u) (s := s) K (fun t => (w t:ℂ)) C D j (-ℓ)) := by
  simp only [fouvrySmallFactorPoissonRow,map_sum,map_mul,Complex.conj_ofReal,
    apply_ite (conj : ℂ → ℂ),map_zero,fouvrySmallFactorCompletedFrequency_neg]
private def fouvrySmallFactorSignedDyad (T : Finset (ℕ × ℕ)) (N P : Finset ℕ)
    (σ τ : Bool) (K : ℕ) (w : ℝ → ℝ) (C D : ℝ) (a : T → ℤ → ℂ) : ℂ :=
  ∑ q ∈ T.attach,∑ n ∈ N, a q (bfiSignedFrequency τ n) * ∑ j ∈ P,
    fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K (fun t => (w t:ℂ))
      C D (bfiSignedFrequency σ j) (bfiSignedFrequency τ n)
theorem fouvrySmallFactor_signedDyad_neg (T : Finset (ℕ × ℕ)) (N P : Finset ℕ)
    (τ : Bool) (K : ℕ) (w : ℝ → ℝ) (C D : ℝ) (a : T → ℤ → ℂ) :
    fouvrySmallFactorSignedDyad T N P false τ K w C D a =
      conj (fouvrySmallFactorSignedDyad T N P true (!τ) K w C D (fun q l => conj (a q (-l)))) := by
  have hRow (q : T) (j n : ℕ) :
      fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K (fun t => (w t:ℂ))
        C D (bfiSignedFrequency false j) (bfiSignedFrequency τ n) =
      conj (fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K (fun t => (w t:ℂ))
        C D (bfiSignedFrequency true j) (bfiSignedFrequency (!τ) n)) := by
    rw [bfiSignedFrequency_not]
    exact fouvrySmallFactorPoissonRow_neg K w C D j (bfiSignedFrequency τ n)
  have hCoe (q : T) (m : ℕ) : conj (conj (a q (-(bfiSignedFrequency (!τ) m)))) =
      a q (bfiSignedFrequency τ m) := by
    rw [bfiSignedFrequency_not,neg_neg]
    exact star_star _
  simp only [fouvrySmallFactorSignedDyad,map_sum,map_mul,hRow,hCoe]
private def fouvrySmallFactorDyadCost (N Q R E P F L S C μ ε : ℝ) : ℝ :=
  let X := completedPoissonScale (C*sqrt S) P F L
  (1+log X⁻¹)^2 * E^3 * sqrt (μ*(L*P)^ε) *
    (N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ))
section
theorem norm_fouvrySmallFactorSignedDyad_le (hEst : FixedSmoothInputs) {ε : ℝ} (hε : 0 < ε) :
    let w : ℝ → ℝ := dyadicCutoff
    ∃ V ≥ 0, ∀ {x N Q R E L S C D : ℝ} (hx : 0 < x) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
      (hR : 1 ≤ R) (hE : 1 ≤ E) (hD : 0 ≤ D)
      (hCQ : Q/E ≤ C) (hCQ' : C ≤ E*Q) (hDQR : D ≤ E*(Q*R))
      (hSNR : N*R^2/E ≤ S) (hSNR' : S ≤ E*(N*R^2))
      (hLNR : N^3*R^2/E ≤ L) (hLNR' : L ≤ E*(N^3*R^2))
      (hPL : E*(N*R) ≤ L) (hSaveX : 256*E^6 ≤ x) (hSaveQ : E^5*Q^2 ≤ x)
      (T : Finset (ℕ × ℕ)) (hT : ∀ q : T, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L))
      (hTu : ∀ q : T, (q.val.1:ℝ) ∈ Set.Icc (N^2/E) (E*N^2))
      (hTs : ∀ q : T, (q.val.2:ℝ) ∈ Set.Icc S (2*S))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : T, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (M J n j K : ℕ) (σ τ : Bool) (a : T → ℤ → ℂ),
      let P := ((2^j:ℕ):ℝ)
      let F := ((2^n:ℕ):ℝ)
      let X := completedPoissonScale (C*sqrt S) P F L
      2*P ≤ E*(N*R) → 2*F ≤ E*(N^3*Q^2*R^3/x) → F ≤ L →
      completedGramModulusLimit P F X⁻¹ ≤ K →
      ‖fouvrySmallFactorSignedDyad T (bfiNatDyad M n) (bfiNatDyad J j) σ τ K w C D a‖ ≤
        V*fouvrySmallFactorDyadCost N Q R E P F L S C μ ε*
          sqrt (∑ q ∈ T.attach, ∑ m ∈ bfiNatDyad M n, ‖a q (bfiSignedFrequency τ m)‖^2) := by
  intro w
  let wC (u : ℝ) : ℂ := w u
  obtain ⟨V₀,hV₀,h₀⟩ := norm_fouvrySmallFactorCompletedRect_physical_le hEst false hε
  obtain ⟨V₁,hV₁,h₁⟩ := norm_fouvrySmallFactorCompletedRect_physical_le hEst true hε
  let V := max V₀ V₁
  refine ⟨V,hV₀.trans (le_max_left _ _),?_⟩
  intro x N Q R E L S C D hx hN hQ hR hE hD hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR'
    hPL hSaveX hSaveQ T hT hTu hTs μ hμ hDiv M J n j K σ τ a P F X hP₀ hF₀ hFL hK
  have hN₀ := zero_lt_one.trans_le hN
  have hQ₀ := zero_lt_one.trans_le hQ
  have hR₀ := zero_lt_one.trans_le hR
  have hE₀ := zero_lt_one.trans_le hE
  have hP : 1 ≤ P := by
    change (1:ℝ) ≤ ((2^j:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by decide))
  have hF : 1 ≤ F := by
    change (1:ℝ) ≤ ((2^n:ℕ):ℝ)
    exact_mod_cast (show 1 ≤ (2:ℕ)^n from one_le_pow₀ (by decide))
  let cost := fouvrySmallFactorDyadCost N Q R E P F L S C μ ε
  have hCost : 0 ≤ cost := by dsimp only [cost,fouvrySmallFactorDyadCost]; positivity
  have hPositive (t : Bool) (b : T → ℤ → ℂ) :
      ‖fouvrySmallFactorSignedDyad T (bfiNatDyad M n) (bfiNatDyad J j) true t K w C D b‖ ≤
        V*cost*sqrt (∑ q ∈ T.attach, ∑ m ∈ bfiNatDyad M n, ‖b q (bfiSignedFrequency t m)‖^2) := by
    let A : ℕ := 2^j
    let I := bfiDyadLength J j
    let B := bfiSignedDyadBase M n t
    let O := bfiDyadLength M n
    have hI : (I:ℝ) ≤ 2*P := by
      have h : (I:ℝ) ≤ P := by
        change (bfiDyadLength J j:ℝ) ≤ ((2^j:ℕ):ℝ)
        exact_mod_cast bfiDyadLength_le J j
      linarith only [h,hP]
    have hO : (O:ℝ) ≤ 2*F := by
      have h : (O:ℝ) ≤ F := by
        change (bfiDyadLength M n:ℝ) ≤ ((2^n:ℕ):ℝ)
        exact_mod_cast bfiDyadLength_le M n
      linarith only [h,hF]
    have hA (i : ℕ) (hi : i ∈ range I) : (((A:ℤ)+i):ℝ) ≤ 2*P := by
      have h : (i:ℝ) ≤ P := by
        change (i:ℝ) ≤ ((2^j:ℕ):ℝ)
        exact_mod_cast ((mem_range.1 hi).le.trans (bfiDyadLength_le J j))
      push_cast
      change P+(i:ℝ) ≤ 2*P
      linarith only [h]
    have hSupport (m : ℕ) (hm : m ∈ range O) :
        (B+(m:ℤ)).natAbs ∈ bfiNatDyad M n ∧ (if t then 0 < B+(m:ℤ) else B+(m:ℤ) < 0) := by
      obtain ⟨l,hl,he⟩ := bfiSignedDyad_coordinate_spec t hm
      rw [show B+(m:ℤ) = bfiSignedFrequency t l from he.symm,bfiSignedFrequency_natAbs]
      refine ⟨hl,?_⟩
      have hl₀ := (pow_pos (show 0 < (2:ℕ) by decide) n).trans_le (mem_bfiNatDyad.1 hl).1
      cases t
      · change -(l:ℤ) < 0
        omega
      · change 0 < (l:ℤ)
        omega
    have hB (m : ℕ) (hm : m ∈ range O) : ((B+(m:ℤ)).natAbs:ℝ) ∈ Set.Icc F (2*F) := by
      obtain ⟨h₁',h₂',_⟩ := mem_bfiNatDyad.1 (hSupport m hm).1
      change ((2^n:ℕ):ℝ) ≤ ((B+(m:ℤ)).natAbs:ℝ) ∧ ((B+(m:ℤ)).natAbs:ℝ) ≤ 2*((2^n:ℕ):ℝ)
      refine ⟨by exact_mod_cast h₁',?_⟩
      rw [pow_succ,mul_comm] at h₂'
      exact_mod_cast h₂'.le
    have hCoeff : (∑ q ∈ T.attach,∑ m ∈ bfiNatDyad M n,‖b q (bfiSignedFrequency t m)‖^2) =
        ∑ q ∈ T.attach,∑ m ∈ range O, ‖b q (B+(m:ℤ))‖^2 :=
      sum_congr rfl (fun q _ => sum_bfiSignedDyad M n t (fun v => ‖b q v‖^2))
    have hEq : fouvrySmallFactorSignedDyad T (bfiNatDyad M n) (bfiNatDyad J j) true t K w C D b =
        fouvrySmallFactorCompletedRect T K wC C D A B I O (fun q m => b q (B+(m:ℤ))) := by
      unfold fouvrySmallFactorSignedDyad fouvrySmallFactorCompletedRect
      apply sum_congr rfl
      intro q _
      rw [sum_bfiSignedDyad M n t (fun v => b q v * ∑ m ∈ bfiNatDyad J j,
        fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K wC C D (bfiSignedFrequency true m) v),sum_comm]
      apply sum_congr rfl
      intro m _
      rw [sum_bfiSignedDyad J j true (fun v =>
        fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K wC C D v (B+(m:ℤ))),mul_sum]
      rfl
    have hBase : P ≤ ((A:ℤ):ℝ) := by rw [Int.cast_natCast]
    rw [hEq,hCoeff]
    have hBound (V' : ℝ) (hV' : V' ≤ V)
        (hEstimate : ‖fouvrySmallFactorCompletedRect T K wC C D A B I O (fun q m => b q (B+(m:ℤ)))‖ ≤
          V'*cost*sqrt (∑ q ∈ T.attach, ∑ m ∈ range O, ‖b q (B+(m:ℤ))‖^2)) :
        ‖fouvrySmallFactorCompletedRect T K wC C D A B I O (fun q m => b q (B+(m:ℤ)))‖ ≤
          V*cost*sqrt (∑ q ∈ T.attach, ∑ m ∈ range O, ‖b q (B+(m:ℤ))‖^2) :=
      hEstimate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV' hCost) (sqrt_nonneg _))
    cases t
    · apply hBound V₀ (le_max_left _ _)
      simpa only [cost,fouvrySmallFactorDyadCost,pow_zero,div_one,mul_assoc] using
        h₀ hx hN hQ hR hE hP hF hD hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR' hP₀ hPL hF₀ hFL
          hSaveX hSaveQ T hT hTu hTs hμ hDiv A B I O hBase hI hO hA hB
          (fun m hm => (hSupport m hm).2) (fun q m => b q (B+(m:ℤ))) K hK
    · apply hBound V₁ (le_max_right _ _)
      simpa only [cost,fouvrySmallFactorDyadCost,pow_zero,div_one,mul_assoc] using
        h₁ hx hN hQ hR hE hP hF hD hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR' hP₀ hPL hF₀ hFL
          hSaveX hSaveQ T hT hTu hTs hμ hDiv A B I O hBase hI hO hA hB
          (fun m hm => (hSupport m hm).2) (fun q m => b q (B+(m:ℤ))) K hK
  cases σ
  · rw [fouvrySmallFactor_signedDyad_neg,Complex.norm_conj]
    simpa only [bfiSignedFrequency_not,neg_neg,Complex.norm_conj] using
      hPositive (!τ) (fun q l => conj (a q (-l)))
  · exact hPositive τ a
end
end H1LowTail
end
end
section
noncomputable section
open Finset Real H1.ShortC2
open scoped ContDiff
namespace H1LowTail
private def fouvrySmallFactorNonzero (M : ℕ) := (Icc (-(M:ℤ)) (M:ℤ)).erase 0
theorem fouvrySmallFactor_nonzero_partition (T : Finset (ℕ × ℕ)) (M J K : ℕ)
    (w : ℝ → ℝ) (C D : ℝ) (a : T → ℤ → ℂ) :
    (∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, a q ℓ * ∑ j ∈ fouvrySmallFactorNonzero J,
      fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K (fun t => (w t:ℂ)) C D j ℓ) =
      ∑ τ : Bool,∑ n ∈ range (Nat.log 2 M+1),∑ σ : Bool,∑ j ∈ range (Nat.log 2 J+1),
        fouvrySmallFactorSignedDyad T (bfiNatDyad M n) (bfiNatDyad J j) σ τ K w C D a := by
  let U := range (Nat.log 2 M+1)
  let V := range (Nat.log 2 J+1)
  let f (q : T) (ℓ j : ℤ) := a q ℓ * fouvrySmallFactorPoissonRow (u := q.val.1)
    (s := q.val.2) K (fun t => (w t:ℂ)) C D j ℓ
  simp only [fouvrySmallFactorNonzero,Finset.mul_sum,sum_bfiSignedFrequencies M,sum_bfiSignedFrequencies J,
    fouvrySmallFactorSignedDyad]
  change (∑ q ∈ T.attach,∑ τ : Bool,∑ n ∈ U,∑ m ∈ bfiNatDyad M n,∑ σ : Bool,∑ j ∈ V,
    ∑ k ∈ bfiNatDyad J j, f q (bfiSignedFrequency τ m) (bfiSignedFrequency σ k)) =
      ∑ τ : Bool,∑ n ∈ U,∑ σ : Bool,∑ j ∈ V,∑ q ∈ T.attach,∑ m ∈ bfiNatDyad M n,
        ∑ k ∈ bfiNatDyad J j, f q (bfiSignedFrequency τ m) (bfiSignedFrequency σ k)
  rw [sum_comm (s := T.attach) (t := (univ : Finset Bool))]
  refine sum_congr rfl (fun τ _ => ?_)
  rw [sum_comm (s := T.attach) (t := U)]
  refine sum_congr rfl (fun n _ => ?_)
  simp_rw [sum_comm (s := bfiNatDyad M n) (t := (univ : Finset Bool))]
  rw [sum_comm (s := T.attach) (t := (univ : Finset Bool))]
  refine sum_congr rfl (fun σ _ => ?_)
  simp_rw [sum_comm (s := bfiNatDyad M n) (t := V)]
  exact sum_comm
theorem fouvrySmallFactor_signedDyad_mass_le (T : Finset (ℕ × ℕ)) (M n : ℕ)
    (τ : Bool) (a : T → ℤ → ℂ) :
    (∑ q ∈ T.attach, ∑ m ∈ bfiNatDyad M n, ‖a q (bfiSignedFrequency τ m)‖^2) ≤
      ∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, ‖a q ℓ‖^2 := by
  have hs : (bfiNatDyad M n).map (bfiSignedFrequency τ) ⊆ fouvrySmallFactorNonzero M := by
    intro l hl
    obtain ⟨m,hm,rfl⟩ := mem_map.mp hl
    have hp := (pow_pos (show 0 < (2:ℕ) by decide) n).trans_le (mem_bfiNatDyad.mp hm).1
    have hM := (mem_bfiNatDyad.mp hm).2.2
    have he : (bfiSignedFrequency τ m).natAbs = m := bfiSignedFrequency_natAbs τ m
    exact mem_erase.mpr ⟨Int.natAbs_pos.mp (he.symm ▸ hp),mem_Icc.mpr (abs_le.mp (by
      rw [← Int.natCast_natAbs,he]; exact_mod_cast hM))⟩
  refine sum_le_sum (fun q _ => ?_)
  rw [← sum_map _ _ (fun l => ‖a q l‖^2)]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
section
theorem norm_fouvrySmallFactor_nonzero_le (hEst : FixedSmoothInputs) {ε : ℝ} (hε : 0 < ε) :
    let w : ℝ → ℝ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff
    ∃ V ≥ 0, ∀ {x N Q R E L S C D : ℝ} (hx : 0 < x) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
      (hR : 1 ≤ R) (hE : 1 ≤ E) (hD : 0 ≤ D)
      (hCQ : Q/E ≤ C) (hCQ' : C ≤ E*Q) (hDQR : D ≤ E*(Q*R))
      (hSNR : N*R^2/E ≤ S) (hSNR' : S ≤ E*(N*R^2))
      (hLNR : N^3*R^2/E ≤ L) (hLNR' : L ≤ E*(N^3*R^2))
      (hPL : E*(N*R) ≤ L) (hSaveX : 256*E^6 ≤ x) (hSaveQ : E^5*Q^2 ≤ x)
      (T : Finset (ℕ × ℕ)) (hT : ∀ q : T, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L))
      (hTu : ∀ q : T, (q.val.1:ℝ) ∈ Set.Icc (N^2/E) (E*N^2))
      (hTs : ∀ q : T, (q.val.2:ℝ) ∈ Set.Icc S (2*S))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : T, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (M J K : ℕ) (a : T → ℤ → ℂ) (hM : 0 < M) (hJ : 0 < J)
      (hP₀ : 2*(J:ℝ) ≤ E*(N*R)) (hF₀ : 2*(M:ℝ) ≤ E*(N^3*Q^2*R^3/x)) (hFL : (M:ℝ) ≤ L)
      (hK : ∀ n ∈ range (Nat.log 2 M+1), ∀ j ∈ range (Nat.log 2 J+1),
        completedGramModulusLimit (2^j) (2^n) (completedPoissonScale (C*sqrt S) (2^j) (2^n) L)⁻¹ ≤ K),
      ‖∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, a q ℓ * ∑ j ∈ fouvrySmallFactorNonzero J,
        fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K (fun t => (w t:ℂ)) C D j ℓ‖ ≤
      V * (∑ n ∈ range (Nat.log 2 M+1), ∑ j ∈ range (Nat.log 2 J+1),
        fouvrySmallFactorDyadCost N Q R E (2^j) (2^n) L S C μ ε) *
        sqrt (∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, ‖a q ℓ‖^2) := by
  intro w
  obtain ⟨V,hV,hDyad⟩ := norm_fouvrySmallFactorSignedDyad_le hEst hε
  refine ⟨4*V,by positivity,?_⟩
  intro x N Q R E L S C D hx hN hQ hR hE hD hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR'
    hPL hSaveX hSaveQ T hT hTu hTs μ hμ hDiv M J K a hM hJ hP₀ hF₀ hFL hK
  let U := range (Nat.log 2 M+1)
  let W := range (Nat.log 2 J+1)
  let mass := sqrt (∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, ‖a q ℓ‖^2)
  let cost (n j : ℕ) := fouvrySmallFactorDyadCost N Q R E (2^j) (2^n) L S C μ ε
  have hN₀ := zero_lt_one.trans_le hN
  have hQ₀ := zero_lt_one.trans_le hQ
  have hR₀ := zero_lt_one.trans_le hR
  have hE₀ := zero_lt_one.trans_le hE
  have hPow {B m : ℕ} (hb : 0 < B) (hm : m ∈ range (Nat.log 2 B+1)) : ((2^m:ℕ):ℝ) ≤ (B:ℝ) :=
    Nat.cast_le.mpr ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_lt_succ (mem_range.mp hm))).trans
      (Nat.pow_log_le_self 2 hb.ne'))
  have hdyad (τ : Bool) (n : ℕ) (hn : n ∈ U) (σ : Bool) (j : ℕ) (hj : j ∈ W) :
      ‖fouvrySmallFactorSignedDyad T (bfiNatDyad M n) (bfiNatDyad J j) σ τ K w C D a‖ ≤
        V*cost n j*mass := by
    have hc : 0 ≤ cost n j := by dsimp only [cost,fouvrySmallFactorDyadCost]; positivity
    have hb := hDyad hx hN hQ hR hE hD hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR' hPL hSaveX hSaveQ
      T hT hTu hTs hμ hDiv M J n j K σ τ a
      ((mul_le_mul_of_nonneg_left (hPow hJ hj) (by norm_num : (0:ℝ) ≤ 2)).trans hP₀)
      ((mul_le_mul_of_nonneg_left (hPow hM hn) (by norm_num : (0:ℝ) ≤ 2)).trans hF₀)
      ((hPow hM hn).trans hFL) (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hK n hn j hj)
    have hm := sqrt_le_sqrt (fouvrySmallFactor_signedDyad_mass_le T M n τ a)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (mul_nonneg hV hc))
    simpa only [Nat.cast_pow, Nat.cast_ofNat, cost, w] using hb
  have hSum {ι : Type} (S : Finset ι) (f : ι → ℂ) (g : ι → ℝ) (h : ∀ p ∈ S, ‖f p‖ ≤ g p) :
      ‖∑ p ∈ S,f p‖ ≤ ∑ p ∈ S,g p := (norm_sum_le _ _).trans (sum_le_sum h)
  rw [fouvrySmallFactor_nonzero_partition]
  calc
    _ ≤ ∑ _τ : Bool, ∑ n ∈ U, ∑ _σ : Bool, ∑ j ∈ W, V*cost n j*mass := by
      refine hSum _ _ _ (fun τ _ => hSum _ _ _ (fun n hn => hSum _ _ _ (fun σ _ =>
        hSum _ _ _ (fun j hj => hdyad τ n hn σ j hj))))
    _ = _ := by
      simp only [Fintype.sum_bool,← Finset.sum_add_distrib]
      simp only [show ∀ v : ℝ, v+v+(v+v) = 4*v by intro v; ring,
        show ∀ v : ℝ, 4*(V*v*mass) = (4*V)*v*mass by intro v; ring,
        ← Finset.sum_mul,← Finset.mul_sum,U,W,cost,mass]
end
end H1LowTail
end
end
section
noncomputable section
open Finset Real H1.ShortC2
namespace H1LowTail
theorem fouvrySmallFactor_height_log_le {P F C S L : ℝ}
    (hP : 1 ≤ P) (hF : 1 ≤ F) (hC : 0 < C) (hS : 0 < S) (hL : 0 < L)
    (hX : completedPoissonScale (C*sqrt S) P F L ≤ 1/16) :
    (1+log (completedPoissonScale (C*sqrt S) P F L)⁻¹)^2 ≤ (1+log (C^2*S*L))^2 := by
  let X := completedPoissonScale (C*sqrt S) P F L
  have hP₀ := zero_lt_one.trans_le hP
  have hF₀ := zero_lt_one.trans_le hF
  have hC' := mul_pos hC (sqrt_pos.mpr hS)
  have hx : 0 < X := completedPoissonScale_pos hC' hP₀ hF₀ hL
  have hY : 1 ≤ X⁻¹ := (one_le_inv₀ hx).mpr (hX.trans (by norm_num))
  have hY' : X⁻¹ ≤ C^2*S*L := calc
    _ ≤ (X⁻¹)^2 := by rw [pow_two]; exact le_mul_of_one_le_right (inv_pos.mpr hx).le hY
    _ = C^2*S*L/(P*F) := by
      rw [inv_pow,show X^2 = _ from completedPoissonScale_sq hC' hP₀ hF₀ hL,
        mul_pow,sq_sqrt hS.le,inv_div]
    _ ≤ _ := div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hP hF)
  exact pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hY))
    (add_le_add le_rfl (log_le_log (inv_pos.mpr hx) hY')) 2
theorem sum_fouvrySmallFactorDyadCost_le {x N Q R E L S C μ ε : ℝ}
    (hx : 0 < x) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hE : 1 ≤ E)
    (hCQ : Q/E ≤ C) (hSNR : N*R^2/E ≤ S) (hLNR : N^3*R^2/E ≤ L)
    (hSaveX : 256*E^6 ≤ x) (hμ : 0 ≤ μ) (hε : 0 ≤ ε)
    (M J : ℕ) (hM : 0 < M) (hJ : 0 < J) (hP₀ : (J:ℝ) ≤ E*(N*R))
    (hF₀ : (M:ℝ) ≤ E*(N^3*Q^2*R^3/x)) :
    (∑ n ∈ range (Nat.log 2 M+1), ∑ j ∈ range (Nat.log 2 J+1),
      fouvrySmallFactorDyadCost N Q R E (2^j) (2^n) L S C μ ε) ≤
    ((Nat.log 2 M+1:ℕ):ℝ) * (((Nat.log 2 J+1:ℕ):ℝ) *
      ((1+log (C^2*S*L))^2 * E^3 * sqrt (μ*(L*(J:ℝ))^ε) *
        (N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)))) := by
  have hN' := zero_lt_one.trans_le hN
  have hQ' := zero_lt_one.trans_le hQ
  have hR' := zero_lt_one.trans_le hR
  have hE' := zero_lt_one.trans_le hE
  have hL := (by positivity : 0 < N^3*R^2/E).trans_le hLNR
  have hS := (by positivity : 0 < N*R^2/E).trans_le hSNR
  have hC := (div_pos hQ' hE').trans_le hCQ
  have hPow {b i : ℕ} (hb : 0 < b) (hi : i ∈ range (Nat.log 2 b+1)) :
      1 ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ b := by
    refine ⟨one_le_pow₀ (by norm_num),?_⟩
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_lt_succ (mem_range.mp hi))).trans
      (Nat.pow_log_le_self 2 hb.ne')
  let G := N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)
  let W := (1+log (C^2*S*L))^2*E^3*sqrt (μ*(L*(J:ℝ))^ε)*G
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  calc
    _ ≤ ∑ _n ∈ range (Nat.log 2 M+1), ∑ _j ∈ range (Nat.log 2 J+1), W := by
      refine sum_le_sum (fun n hn => sum_le_sum (fun j hj => ?_))
      obtain ⟨hP,hP'⟩ := hPow hJ hj
      obtain ⟨hF,hF'⟩ := hPow hM hn
      have hX := fouvrySmallFactor_small_completed_parameter hx hN' hQ' hR' hE'
        (zero_lt_one.trans_le hP) (zero_lt_one.trans_le hF) hLNR hSNR hCQ (hP'.trans hP₀) (hF'.trans hF₀) hSaveX
      have hLog := fouvrySmallFactor_height_log_le hP hF hC hS hL hX
      have hRpow := rpow_le_rpow (by positivity : 0 ≤ L*(2:ℝ)^j)
        (mul_le_mul_of_nonneg_left hP' hL.le) hε
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right hLog (by positivity : 0 ≤ E^3))
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hRpow hμ)) (sqrt_nonneg _) (by positivity)) hG
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,W,G]
end H1LowTail
end
end
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
section
theorem norm_fouvrySmallFactorWeightedSum_le (hEst : FixedSmoothInputs) {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    let w : ℝ → ℝ := dyadicCutoff
    ∃ V ≥ 0, ∃ W > (0:ℝ), ∀ {x N Q R E L S C D : ℝ} (hx : 0 < x) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
      (hR : 1 ≤ R) (hE : 1 ≤ E) (hD : 0 < D)
      (hCQ : Q/E ≤ C) (hCQ' : C ≤ E*Q) (hDQR : D ≤ E*(Q*R))
      (hSNR : N*R^2/E ≤ S) (hSNR' : S ≤ E*(N*R^2))
      (hLNR : N^3*R^2/E ≤ L) (hLNR' : L ≤ E*(N^3*R^2))
      (hPL : E*(N*R) ≤ L) (hSaveX : 256*E^6 ≤ x) (hSaveQ : E^5*Q^2 ≤ x)
      (T : Finset (ℕ × ℕ)) (hT : ∀ q : T, 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
        ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L))
      (hTu : ∀ q : T, (q.val.1:ℝ) ∈ Set.Icc (N^2/E) (E*N^2))
      (hTs : ∀ q : T, (q.val.2:ℝ) ∈ Set.Icc S (2*S))
      {μ : ℝ} (hμ : 0 ≤ μ) (hDiv : ∀ q : T, ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ)
      (M J : ℕ) (a : T → ℤ → ℂ) (hM : 0 < M) (hJ : 0 < J)
      (hP₀ : 2*(J:ℝ) ≤ E*(N*R)) (hF₀ : 2*(M:ℝ) ≤ E*(N^3*Q^2*R^3/x)) (hFL : (M:ℝ) ≤ L)
      (l b : ℕ) (hl : 0 < l) (hlb : l ≤ b)
      (hw₁ : ∀ r ∈ Icc l b, |w ((r:ℝ)/C)| ≤ 1)
      (hw₂ : ∀ r : ℕ, 0 < r → r ∉ Icc l b → w ((r:ℝ)/C) = 0),
      ‖∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, a q ℓ *
        fouvrySmallFactorInverseRow q.val.1 q.val.2 l b (fun t => (w t:ℂ)) C D ℓ‖ ≤
      V * (∑ n ∈ range (Nat.log 2 M+1), ∑ j ∈ range (Nat.log 2 J+1),
        fouvrySmallFactorDyadCost N Q R E (2^j) (2^n) L S C μ ε) *
        sqrt (∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, ‖a q ℓ‖^2) +
      ∑ q ∈ T.attach, ∑ ℓ ∈ fouvrySmallFactorNonzero M, ‖a q ℓ‖ *
        ((b:ℝ)*(W*((b*q.val.2:ℕ):ℝ)/(1+(D/((b*q.val.2:ℕ):ℝ))*(J:ℝ))^A) +
          ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/l)*(ℓ.natAbs.divisors.card:ℝ)) := by
  intro w
  obtain ⟨V,hV,hSpectral⟩ := norm_fouvrySmallFactor_nonzero_le hEst hε
  obtain ⟨W,hW,hRow⟩ := norm_fouvrySmallFactorInverseRow_sub_nonzero_le A
  refine ⟨V,hV,W,hW,?_⟩
  intro x N Q R E L S C D hx hN hQ hR hE hD hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR'
    hPL hSaveX hSaveQ T hT hTu hTs μ hμ hDiv M J a hM hJ hP₀ hF₀ hFL l b hl hlb hw₁ hw₂
  let U := range (Nat.log 2 M+1)
  let P := range (Nat.log 2 J+1)
  let cap (p : ℕ × ℕ) := completedGramModulusLimit (2^p.2) (2^p.1)
    (completedPoissonScale (C*sqrt S) (2^p.2) (2^p.1) L)⁻¹
  let K := T.attach.sup (fun q => b*q.val.2) + (U ×ˢ P).sup cap
  have hK₁ (q : T) : b*q.val.2 ≤ K :=
    (Finset.le_sup (f := fun q : T => b*q.val.2) (mem_attach T q)).trans (Nat.le_add_right _ _)
  have hK₂ (n : ℕ) (hn : n ∈ U) (j : ℕ) (hj : j ∈ P) : cap (n,j) ≤ K :=
    (Finset.le_sup (f := cap) (mem_product.mpr ⟨hn,hj⟩)).trans (Nat.le_add_left _ _)
  let wC (t : ℝ) : ℂ := w t
  let B (q : T) (ℓ : ℤ) := ∑ j ∈ fouvrySmallFactorNonzero J,
    fouvrySmallFactorPoissonRow (u := q.val.1) (s := q.val.2) K wC C D j ℓ
  let G (q : T) (ℓ : ℤ) := fouvrySmallFactorInverseRow q.val.1 q.val.2 l b wC C D ℓ
  let err (q : T) (ℓ : ℤ) := (b:ℝ)*(W*((b*q.val.2:ℕ):ℝ)/(1+(D/((b*q.val.2:ℕ):ℝ))*(J:ℝ))^A) +
    ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/l)*(ℓ.natAbs.divisors.card:ℝ)
  have hB := hSpectral hx hN hQ hR hE hD.le hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR'
    hPL hSaveX hSaveQ T hT hTu hTs hμ hDiv M J K a hM hJ hP₀ hF₀ hFL hK₂
  have hErr (q : T) (ℓ : ℤ) (hℓ : ℓ ∈ fouvrySmallFactorNonzero M) :
      ‖a q ℓ*G q ℓ-a q ℓ*B q ℓ‖ ≤ ‖a q ℓ‖*err q ℓ := by
    rw [← mul_sub,norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact hRow q.val.1 q.val.2 l b J K hl hlb (hT q).2.1 (hK₁ q) wC C hD
      (fun r hr => by simpa only [wC,Complex.norm_real,Real.norm_eq_abs] using hw₁ r hr)
      (fun r hr hn => by simp only [wC,hw₂ r (mem_Icc.mp hr).1 hn,Complex.ofReal_zero])
      (mem_erase.mp hℓ).1
  have hJoin (v z : ℂ) : ‖v‖ ≤ ‖z‖+‖v-z‖ := by simpa using norm_add_le z (v-z)
  refine (hJoin _ _).trans (add_le_add hB ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun q _ => ?_))
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum (hErr q))
end
end H1LowTail
end
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSparse -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
private def fouvrySmallFactorOuterRow (d l b : ℕ) (w : ℝ → ℝ) (C D : ℝ)
    (p : (ℕ × ℕ) × ℤ) : ℂ :=
  ∑ r ∈ Icc l b, (w ((r:ℝ)/C):ℂ) * ∑ k ∈ dyadicCutoffNatSupport D,
    (scaledDyadicCutoff D k:ℂ) * fouvrySmallFactorProductPhase (d*k) r p
theorem fouvrySmallFactorOuterRow_eq (d l b : ℕ) (w : ℝ → ℝ) (C D : ℝ)
    (p : (ℕ × ℕ) × ℤ) :
    fouvrySmallFactorOuterRow d l b w C D p =
      fouvrySmallFactorInverseRow (d*p.1.1) p.1.2 l b (fun t => (w t:ℂ)) C D p.2 := by
  have h (r k : ℕ) : fouvrySmallFactorProductPhase (d*k) r p =
      fouvrySmallFactorProductPhase ((d*p.1.1)*k) r ((1,p.1.2),p.2) := by
    simp only [fouvrySmallFactorProductPhase,mul_one,show d*k*p.1.1 = d*p.1.1*k from by ac_rfl]
  simp only [fouvrySmallFactorOuterRow,fouvrySmallFactorInverseRow,h]
private def fouvrySmallFactorActive (d : ℕ) (Z : Finset ((ℕ × ℕ) × ℤ)) :=
  Z.filter (fun p => p.2 ≠ 0 ∧ (d*p.1.1).Coprime p.1.2)
theorem fouvrySmallFactorOuterRow_split (d l b : ℕ) (w : ℝ → ℝ) (C D : ℝ)
    (Z : Finset ((ℕ × ℕ) × ℤ)) (a : (ℕ × ℕ) × ℤ → ℂ) :
    (∑ p ∈ Z,a p*fouvrySmallFactorOuterRow d l b w C D p) =
      (∑ p ∈ Z.filter (fun p => p.2 = 0),a p*fouvrySmallFactorOuterRow d l b w C D p) +
      ∑ p ∈ fouvrySmallFactorActive d Z,a p*fouvrySmallFactorOuterRow d l b w C D p := by
  rw [← sum_filter_add_sum_filter_not Z (fun p => p.2 = 0)]
  congr 1
  symm
  refine sum_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩) ?_
  intro p hp hn
  have hbad : ¬(d*p.1.1).Coprime p.1.2 := fun hc =>
    hn (mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2,hc⟩)
  have hZero (r k : ℕ) : fouvrySmallFactorProductPhase (d*k) r p = 0 := by
    apply if_neg
    intro hc
    rw [show d*k*p.1.1 = d*p.1.1*k from by ac_rfl] at hc
    exact hbad (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).1).2
  simp only [fouvrySmallFactorOuterRow,hZero,mul_zero,sum_const_zero]
private def fouvrySmallFactorLevel (d : ℕ) (p : (ℕ × ℕ) × ℤ) := (d*p.1.1,p.1.2)
private def fouvrySmallFactorPacked (d : ℕ) (Z : Finset ((ℕ × ℕ) × ℤ)) (a : (ℕ × ℕ) × ℤ → ℂ)
    (q : Z.image (fouvrySmallFactorLevel d)) (ℓ : ℤ) : ℂ :=
  let p := ((q.val.1/d,q.val.2),ℓ)
  if p ∈ Z then a p else 0
theorem sum_fouvrySmallFactorPacked {α : Type*} [AddCommMonoid α]
    {d : ℕ} (hd : 0 < d) (Z : Finset ((ℕ × ℕ) × ℤ)) (a : (ℕ × ℕ) × ℤ → ℂ)
    (M : ℕ) (hZ : ∀ p ∈ Z, p.2 ≠ 0 ∧ p.2.natAbs ≤ M)
    (g : ℕ × ℕ → ℤ → ℂ → α) (hg : ∀ q ℓ, g q ℓ 0 = 0) :
    (∑ q ∈ (Z.image (fouvrySmallFactorLevel d)).attach,∑ ℓ ∈ fouvrySmallFactorNonzero M,
      g q.val ℓ (fouvrySmallFactorPacked d Z a q ℓ)) =
      ∑ p ∈ Z, g (fouvrySmallFactorLevel d p) p.2 (a p) := by
  let T := Z.image (fouvrySmallFactorLevel d)
  let A := T ×ˢ fouvrySmallFactorNonzero M
  let f (p : (ℕ × ℕ) × ℤ) := (fouvrySmallFactorLevel d p,p.2)
  let r (z : (ℕ × ℕ) × ℤ) := ((z.1.1/d,z.1.2),z.2)
  let F (z : (ℕ × ℕ) × ℤ) := g z.1 z.2 (if r z ∈ Z then a (r z) else 0)
  have hr (p : (ℕ × ℕ) × ℤ) : r (f p) = p := by
    simp only [r,f,fouvrySmallFactorLevel,Nat.mul_div_cancel_left _ hd]
  have hinj : Function.Injective f := Function.LeftInverse.injective (g := r) hr
  have hsub : Z.image f ⊆ A := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hM⟩ := hZ p hp
    have hm : |p.2| ≤ (M:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hM
    exact mem_product.mpr ⟨mem_image_of_mem _ hp,mem_erase.mpr ⟨hne,mem_Icc.mpr (abs_le.mp hm)⟩⟩
  have hzero (z : (ℕ × ℕ) × ℤ) (hz : z ∈ A) (hzn : z ∉ Z.image f) : F z = 0 := by
    have h : r z ∉ Z := by
      intro hrz
      obtain ⟨p,_,hp⟩ := mem_image.mp (mem_product.mp hz).1
      have h₁ : f (r z) = z := by
        change ((d*(z.1.1/d),z.1.2),z.2) = z
        have hdv : d ∣ z.1.1 := ⟨p.1.1,(congrArg Prod.fst hp).symm⟩
        rw [Nat.mul_div_cancel' hdv]
      exact hzn (h₁ ▸ mem_image_of_mem f hrz)
    simp only [F,if_neg h,hg]
  calc
    _ = ∑ q ∈ T, ∑ ℓ ∈ fouvrySmallFactorNonzero M,F (q,ℓ) :=
      sum_attach T (fun q => ∑ ℓ ∈ fouvrySmallFactorNonzero M,F (q,ℓ))
    _ = ∑ z ∈ A,F z := (sum_product ..).symm
    _ = ∑ z ∈ Z.image f,F z := (sum_subset hsub hzero).symm
    _ = _ := by
      rw [sum_image hinj.injOn]
      apply sum_congr rfl
      intro p hp
      change g (f p).1 (f p).2 (if r (f p) ∈ Z then a (r (f p)) else 0) = _
      rw [hr,if_pos hp]
section
theorem norm_fouvrySmallFactorSparse_le (hEst : FixedSmoothInputs) {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    let w : ℝ → ℝ := dyadicCutoff
    ∃ V ≥ 0, ∃ W > (0:ℝ), ∀ {x N Q R E L S C D : ℝ} (hx : 0 < x) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
      (hR : 1 ≤ R) (hE : 1 ≤ E) (hD : 0 < D)
      (hCQ : Q/E ≤ C) (hCQ' : C ≤ E*Q) (hDQR : D ≤ E*(Q*R))
      (hSNR : N*R^2/E ≤ S) (hSNR' : S ≤ E*(N*R^2))
      (hLNR : N^3*R^2/E ≤ L) (hLNR' : L ≤ E*(N^3*R^2))
      (hPL : E*(N*R) ≤ L) (hSaveX : 256*E^6 ≤ x) (hSaveQ : E^5*Q^2 ≤ x)
      (d : ℕ) (hd : 0 < d) (Z : Finset ((ℕ × ℕ) × ℤ)) (a : (ℕ × ℕ) × ℤ → ℂ)
      {μ : ℝ} (hμ : 0 ≤ μ) (M J : ℕ) (hM : 0 < M) (hJ : 0 < J)
      (hP₀ : 2*(J:ℝ) ≤ E*(N*R)) (hF₀ : 2*(M:ℝ) ≤ E*(N^3*Q^2*R^3/x)) (hFL : (M:ℝ) ≤ L)
      (hZ : ∀ p ∈ Z, p.2 ≠ 0 ∧ p.2.natAbs ≤ M)
      (hBox : ∀ p ∈ Z, let q := fouvrySmallFactorLevel d p
        1 < q.1 ∧ 0 < q.2 ∧ q.1.Coprime q.2 ∧ ((q.1*q.2:ℕ):ℝ) ∈ Set.Icc L (2*L) ∧
        (q.1:ℝ) ∈ Set.Icc (N^2/E) (E*N^2) ∧ (q.2:ℝ) ∈ Set.Icc S (2*S) ∧
        ((q.1*q.2).divisors.card:ℝ) ≤ μ)
      (l b : ℕ) (hl : 0 < l) (hlb : l ≤ b)
      (hw₁ : ∀ r ∈ Icc l b, |w ((r:ℝ)/C)| ≤ 1)
      (hw₂ : ∀ r : ℕ, 0 < r → r ∉ Icc l b → w ((r:ℝ)/C) = 0),
      ‖∑ p ∈ Z,a p*fouvrySmallFactorOuterRow d l b w C D p‖ ≤
      V * (((Nat.log 2 M+1:ℕ):ℝ) * (((Nat.log 2 J+1:ℕ):ℝ) *
        ((1+log (C^2*S*L))^2 * E^3 * sqrt (μ*(L*(J:ℝ))^ε) *
          (N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ))))) *
        sqrt (∑ p ∈ Z, ‖a p‖^2) +
      ∑ p ∈ Z, ‖a p‖ *
        ((b:ℝ)*(W*((b*p.1.2:ℕ):ℝ)/(1+(D/((b*p.1.2:ℕ):ℝ))*(J:ℝ))^A) +
          ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/l)*(p.2.natAbs.divisors.card:ℝ)) := by
  intro w
  obtain ⟨V,hV,W,hW,hBound⟩ := norm_fouvrySmallFactorWeightedSum_le hEst hε A
  refine ⟨V,hV,W,hW,?_⟩
  intro x N Q R E L S C D hx hN hQ hR hE hD hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR'
    hPL hSaveX hSaveQ d hd Z a μ hμ M J hM hJ hP₀ hF₀ hFL hZ hBox l b hl hlb hw₁ hw₂
  let T := Z.image (fouvrySmallFactorLevel d)
  have hT (q : T) : 1 < q.val.1 ∧ 0 < q.val.2 ∧ q.val.1.Coprime q.val.2 ∧
      ((q.val.1*q.val.2:ℕ):ℝ) ∈ Set.Icc L (2*L) ∧ (q.val.1:ℝ) ∈ Set.Icc (N^2/E) (E*N^2) ∧
      (q.val.2:ℝ) ∈ Set.Icc S (2*S) ∧ ((q.val.1*q.val.2).divisors.card:ℝ) ≤ μ := by
    obtain ⟨p,hp,he⟩ := mem_image.mp q.property
    rw [← he]
    exact hBox p hp
  have h := hBound hx hN hQ hR hE hD hCQ hCQ' hDQR hSNR hSNR' hLNR hLNR' hPL hSaveX hSaveQ
    T (fun q => ⟨(hT q).1,(hT q).2.1,(hT q).2.2.1,(hT q).2.2.2.1⟩)
    (fun q => (hT q).2.2.2.2.1) (fun q => (hT q).2.2.2.2.2.1) hμ (fun q => (hT q).2.2.2.2.2.2)
    M J (fouvrySmallFactorPacked d Z a) hM hJ hP₀ hF₀ hFL l b hl hlb hw₁ hw₂
  have hval := sum_fouvrySmallFactorPacked hd Z a M hZ
    (fun q ℓ c => c*fouvrySmallFactorInverseRow q.1 q.2 l b (fun t => (w t:ℂ)) C D ℓ)
    (fun _ _ => zero_mul _)
  have hmass := sum_fouvrySmallFactorPacked hd Z a M hZ (fun _ _ c => ‖c‖^2) (fun _ _ => by simp)
  have herr := sum_fouvrySmallFactorPacked hd Z a M hZ
    (fun q ℓ c => ‖c‖ * ((b:ℝ)*(W*((b*q.2:ℕ):ℝ)/(1+(D/((b*q.2:ℕ):ℝ))*(J:ℝ))^A) +
      ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/l)*(ℓ.natAbs.divisors.card:ℝ)))
    (fun _ _ => by rw [norm_zero,zero_mul])
  dsimp only [T] at h
  rw [hval,hmass,herr] at h
  simp_rw [fouvrySmallFactorOuterRow_eq]
  have hCost := sum_fouvrySmallFactorDyadCost_le hx hN hQ hR hE hCQ hSNR hLNR hSaveX hμ hε.le M J hM hJ
    ((le_mul_of_one_le_left (Nat.cast_nonneg J) (by norm_num : (1:ℝ) ≤ 2)).trans hP₀)
    ((le_mul_of_one_le_left (Nat.cast_nonneg M) (by norm_num : (1:ℝ) ≤ 2)).trans hF₀)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCost hV)
    (sqrt_nonneg _)) le_rfl)
end
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorBoxCover -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ContDiff FourierTransform
namespace H1LowTail
theorem fouvrySmallFactor_dyadic_cover {α : Type*} (Z : Finset α) (f g : α → ℕ)
    (F : α → ℂ) (err : α → ℝ) {B : ℕ} {U : ℝ} (hU : 0 ≤ U)
    (hZ : ∀ p ∈ Z, 0 < f p ∧ f p ≤ B ∧ 0 < g p ∧ g p ≤ B)
    (hlocal : ∀ Y ⊆ Z, ∀ i ∈ Y, ∀ j ∈ Y,
      (∀ p ∈ Y, f p ∈ Icc (f i) (2*f i) ∧ g p ∈ Icc (g j) (2*g j)) →
      ‖∑ p ∈ Y,F p‖ ≤ U + ∑ p ∈ Y,err p) :
    ‖∑ p ∈ Z,F p‖ ≤ ((Nat.log 2 B+1:ℕ):ℝ)^2*U + ∑ p ∈ Z,err p := by
  let K := range (Nat.log 2 B+1)
  let G := K ×ˢ K
  let key (p : α) := (Nat.log 2 (f p),Nat.log 2 (g p))
  let fiber (k : ℕ × ℕ) := Z.filter (fun p => key p = k)
  have hinto {x : ℕ} (hx : x ≤ B) : Nat.log 2 x ∈ K :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hx))
  have hmap (p : α) (hp : p ∈ Z) : key p ∈ G :=
    mem_product.mpr ⟨hinto (hZ p hp).2.1,hinto (hZ p hp).2.2.2⟩
  have hlog {x y : ℕ} (hx : 0 < x) (hxy : Nat.log 2 y = Nat.log 2 x) : y ≤ 2*x := by
    calc
      y ≤ 2^(Nat.log 2 y+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) y).le
      _ = 2*2^(Nat.log 2 x) := by rw [hxy,pow_succ,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hx.ne')
  have hpart (k : ℕ × ℕ) : ‖∑ p ∈ fiber k,F p‖ ≤ U + ∑ p ∈ fiber k,err p := by
    by_cases he : (fiber k).Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image (fiber k) f he
      obtain ⟨j,hj,hmin'⟩ := exists_min_image (fiber k) g he
      refine hlocal (fiber k) (filter_subset _ _) i hi j hj ?_
      intro p hp
      have h₁ := (mem_filter.mp hp).2.trans (mem_filter.mp hi).2.symm
      have h₂ := (mem_filter.mp hp).2.trans (mem_filter.mp hj).2.symm
      have hk₁ := congrArg Prod.fst h₁
      have hk₂ := congrArg Prod.snd h₂
      exact ⟨mem_Icc.mpr ⟨hmin p hp,hlog (hZ i (mem_filter.mp hi).1).1 hk₁⟩,
        mem_Icc.mpr ⟨hmin' p hp,hlog (hZ j (mem_filter.mp hj).1).2.2.1 hk₂⟩⟩
    · simpa only [not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero,add_zero] using hU
  rw [← sum_fiberwise_of_maps_to hmap F]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hpart k).trans_eq ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hG : (G.card:ℝ) = ((Nat.log 2 B+1:ℕ):ℝ)^2 := by
    simp only [G,K,card_product,card_range,Nat.cast_mul,pow_two]
  rw [hG]
  exact congrArg (_ + ·) (sum_fiberwise_of_maps_to hmap err)
private def fouvrySmallFactorBoxCost (N Q R E C μ ε L S : ℝ) (M J : ℕ) : ℝ :=
  ((Nat.log 2 M+1:ℕ):ℝ) * (((Nat.log 2 J+1:ℕ):ℝ) *
    ((1+log (C^2*S*L))^2 * E^3 * sqrt (μ*(L*(J:ℝ))^ε) *
      (N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ))))
private def fouvrySmallFactorBoxError (b l J A : ℕ) (D W : ℝ) (p : (ℕ × ℕ) × ℤ) : ℝ :=
  (b:ℝ)*(W*((b*p.1.2:ℕ):ℝ)/(1+(D/((b*p.1.2:ℕ):ℝ))*(J:ℝ))^A) +
    ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/l)*(p.2.natAbs.divisors.card:ℝ)
theorem fouvrySmallFactorBoxCost_nonneg {N Q R E : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hR : 1 ≤ R) (hE : 1 ≤ E) (C μ ε L S : ℝ) (M J : ℕ) :
    0 ≤ fouvrySmallFactorBoxCost N Q R E C μ ε L S M J := by
  unfold fouvrySmallFactorBoxCost
  positivity
theorem fouvrySmallFactorBoxCost_mono {N Q R E C μ ε L S B : ℝ}
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hE : 1 ≤ E) (hC : 1 ≤ C)
    (hμ : 0 ≤ μ) (hε : 0 ≤ ε) (hL : 1 ≤ L) (hS : 1 ≤ S) (hLB : L ≤ B) (hSB : S ≤ B)
    (M J : ℕ) :
    fouvrySmallFactorBoxCost N Q R E C μ ε L S M J ≤
      fouvrySmallFactorBoxCost N Q R E C μ ε B B M J := by
  have hbase : 1 ≤ C^2*S*L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) hS) hL
  have hlog := log_le_log (zero_lt_one.trans_le hbase)
    (show C^2*S*L ≤ C^2*B*B from mul_le_mul (mul_le_mul_of_nonneg_left hSB (sq_nonneg _)) hLB
      (zero_le_one.trans hL) (mul_nonneg (sq_nonneg _) (zero_le_one.trans (hS.trans hSB))))
  have hlog' := pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hbase))
    (add_le_add_right hlog 1) 2
  have hsqrt := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (rpow_le_rpow
    (mul_nonneg (zero_le_one.trans hL) (Nat.cast_nonneg J))
    (mul_le_mul_of_nonneg_right hLB (Nat.cast_nonneg J)) hε) hμ)
  unfold fouvrySmallFactorBoxCost
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hlog' (by positivity)) hsqrt
    (sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (by positivity))
section
theorem norm_fouvrySmallFactorCovered_le (hEst : FixedSmoothInputs) {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    let w : ℝ → ℝ := dyadicCutoff
    ∃ V ≥ 0, ∃ W > (0:ℝ), ∀ {x N Q R E C D : ℝ} (hx : 0 < x) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
      (hR : 1 ≤ R) (hE : 1 ≤ E) (hC : 1 ≤ C) (hD : 0 < D)
      (hCQ : Q/E ≤ C) (hCQ' : C ≤ E*Q) (hDQR : D ≤ E*(Q*R))
      (hSaveX : 256*E^6 ≤ x) (hSaveQ : E^5*Q^2 ≤ x)
      (d : ℕ) (hd : 0 < d) (Z : Finset ((ℕ × ℕ) × ℤ)) (a : (ℕ × ℕ) × ℤ → ℂ)
      {μ : ℝ} (hμ : 0 ≤ μ) (M J B : ℕ) (hM : 0 < M) (hJ : 0 < J)
      (hP₀ : 2*(J:ℝ) ≤ E*(N*R)) (hF₀ : 2*(M:ℝ) ≤ E*(N^3*Q^2*R^3/x))
      (hZ : ∀ p ∈ Z, p.2 ≠ 0 ∧ p.2.natAbs ≤ M)
      (hBox : ∀ p ∈ Z, let q := fouvrySmallFactorLevel d p
        1 < q.1 ∧ 0 < q.2 ∧ q.1.Coprime q.2 ∧ q.1*q.2 ≤ B ∧
        (q.1:ℝ) ∈ Set.Icc (N^2/E) (E*N^2) ∧ (q.2:ℝ) ∈ Set.Icc (N*R^2/E) (E*(N*R^2)) ∧
        ((q.1*q.2:ℕ):ℝ) ∈ Set.Icc (N^3*R^2/E) (E*(N^3*R^2)) ∧
        E*(N*R) ≤ ((q.1*q.2:ℕ):ℝ) ∧ M ≤ q.1*q.2 ∧ ((q.1*q.2).divisors.card:ℝ) ≤ μ)
      (l b : ℕ) (hl : 0 < l) (hlb : l ≤ b)
      (hw₁ : ∀ r ∈ Icc l b, |w ((r:ℝ)/C)| ≤ 1)
      (hw₂ : ∀ r : ℕ, 0 < r → r ∉ Icc l b → w ((r:ℝ)/C) = 0),
      ‖∑ p ∈ Z,a p*fouvrySmallFactorOuterRow d l b w C D p‖ ≤
      ((Nat.log 2 B+1:ℕ):ℝ)^2 * (V * fouvrySmallFactorBoxCost N Q R E C μ ε B B M J *
        sqrt (∑ p ∈ Z, ‖a p‖^2)) +
      ∑ p ∈ Z, ‖a p‖ * fouvrySmallFactorBoxError b l J A D W p := by
  intro w
  obtain ⟨V,hV,W,hW,hBound⟩ := norm_fouvrySmallFactorSparse_le hEst hε A
  refine ⟨V,hV,W,hW,?_⟩
  intro x N Q R E C D hx hN hQ hR hE hC hD hCQ hCQ' hDQR hSaveX hSaveQ
    d hd Z a μ hμ M J B hM hJ hP₀ hF₀ hZ hBox l b hl hlb hw₁ hw₂
  let f (p : (ℕ × ℕ) × ℤ) := (d*p.1.1)*p.1.2
  let g (p : (ℕ × ℕ) × ℤ) := p.1.2
  have hpos (p) (hp : p ∈ Z) : 0 < f p ∧ f p ≤ B ∧ 0 < g p ∧ g p ≤ B := by
    obtain ⟨hu,hs,_,hb,_⟩ := hBox p hp
    exact ⟨Nat.mul_pos (Nat.zero_lt_of_lt hu) hs,hb,hs,
      (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hu)).trans hb⟩
  have hcost := fouvrySmallFactorBoxCost_nonneg hN hQ hR hE C μ ε B B M J
  refine fouvrySmallFactor_dyadic_cover Z f g _ _ (mul_nonneg (mul_nonneg hV hcost)
    (sqrt_nonneg _)) hpos ?_
  intro Y hY i hi j hj hpart
  obtain ⟨_,_,_,_,_,_,hL,hPL,hFL,_⟩ := hBox i (hY hi)
  obtain ⟨_,_,_,_,_,hS,_⟩ := hBox j (hY hj)
  have hcast {u v : ℕ} (huv : u ∈ Icc v (2*v)) : (u:ℝ) ∈ Set.Icc (v:ℝ) (2*(v:ℝ)) := by
    rw [Set.mem_Icc]
    exact_mod_cast mem_Icc.mp huv
  have hlocal := hBound hx hN hQ hR hE hD hCQ hCQ' hDQR hS.1 hS.2 hL.1 hL.2
    hPL hSaveX hSaveQ d hd Y a hμ M J hM hJ hP₀ hF₀ (Nat.cast_le.mpr hFL)
    (fun p hp => hZ p (hY hp)) (by
      intro p hp
      obtain ⟨hu,hs,hc,_,hu',_,_,_,_,hdiv⟩ := hBox p (hY hp)
      obtain ⟨h₁,h₂⟩ := hpart p hp
      exact ⟨hu,hs,hc,hcast h₁,hu',hcast h₂,hdiv⟩) l b hl hlb hw₁ hw₂
  have hi' := hpos i (hY hi)
  have hj' := hpos j (hY hj)
  have hmono := fouvrySmallFactorBoxCost_mono hN hQ hR hE hC hμ hε.le
    (show 1 ≤ (f i:ℝ) from by exact_mod_cast hi'.1)
    (show 1 ≤ (g j:ℝ) from by exact_mod_cast hj'.2.2.1)
    (Nat.cast_le.mpr hi'.2.1) (Nat.cast_le.mpr hj'.2.2.2) M J
  have hmass : (∑ p ∈ Y,‖a p‖^2) ≤ ∑ p ∈ Z,‖a p‖^2 :=
    sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => sq_nonneg _)
  exact hlocal.trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hmono hV)
    (sqrt_le_sqrt hmass) (sqrt_nonneg _) (mul_nonneg hV hcost)) le_rfl)
end
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorZero -/
section
noncomputable section
open Finset
open scoped Classical
namespace H1LowTail
theorem fouvrySmallFactor_frequencyZero_card_le {a : ℤ} (ha : a ≠ 0) (d : ℕ)
    (J : Finset FouvrySmallFactorTerm) (N S : Finset ℕ) (H : Finset ℤ) (K : ℕ)
    (hN : ∀ n ∈ N, 0 < n) (hS : ∀ s ∈ S, 0 < s)
    (hJ : ∀ z ∈ J, z.1.InBox d N S ∧ z.2.1 ∈ H ∧ z.2.1 ≠ 0)
    (hDiv : ∀ v ∈ N, ∀ t ∈ S, ∀ h ∈ H, ((v : ℤ)*t*h).natAbs.divisors.card ≤ K)
    (hDiv' : ∀ v ∈ N, ∀ t ∈ S, ∀ h ∈ H, ∀ n ∈ N,
      ∀ u ∈ ((v : ℤ)*t*h).natAbs.divisors,
      (((v : ℤ)*t*h)*((d : ℤ)*n-u)).natAbs.divisors.card ≤ K) :
    (J.filter (fun z => fouvrySmallFactorFrequency a d z = 0)).card ≤
      N.card^2*S.card*H.card*K^2 := by
  let Z := J.filter (fun z => fouvrySmallFactorFrequency a d z = 0)
  let B := N ×ˢ (N ×ˢ (S ×ˢ H))
  let outer (z : FouvrySmallFactorTerm) : ℕ × ℕ × ℕ × ℤ :=
    (z.1.n,z.1.v,z.1.t,z.2.1)
  have hOuter (z : FouvrySmallFactorTerm) (hz : z ∈ Z) : outer z ∈ B := by
    obtain ⟨hb,hh,_⟩ := hJ z (mem_filter.mp hz).1
    exact mem_product.mpr ⟨hb.n_mem,mem_product.mpr
      ⟨hb.v_mem,mem_product.mpr ⟨hb.t_mem,hh⟩⟩⟩
  have hGroup : Z.card = ∑ b ∈ B, (Z.filter (fun z => outer z = b)).card := by
    simpa using (sum_fiberwise_of_maps_to hOuter (fun _ => (1 : ℕ))).symm
  have hCard : B.card*K^2 = N.card^2*S.card*H.card*K^2 := by
    simp only [B,card_product,pow_two]
    ring
  change Z.card ≤ _
  rw [hGroup,← hCard,← (show (∑ _ ∈ B, K^2) = B.card*K^2 by simp)]
  apply sum_le_sum
  rintro ⟨n,v,t,h⟩ hb
  obtain ⟨hn,hv,ht,hh⟩ : n ∈ N ∧ v ∈ N ∧ t ∈ S ∧ h ∈ H := by
    simpa only [B,mem_product] using hb
  let F := Z.filter (fun z => outer z = (n,v,t,h))
  change F.card ≤ K^2
  by_cases hNonempty : F.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hNonempty,card_empty]
    exact Nat.zero_le _
  let inner (z : FouvrySmallFactorTerm) : ℕ × ℕ × ℤ := (z.1.u,z.1.s,-z.2.2)
  have hCoords (z : FouvrySmallFactorTerm) (hz : z ∈ F) :
      z.1.n = n ∧ z.1.v = v ∧ z.1.t = t ∧ z.2.1 = h := by
    simpa only [outer,Prod.mk.injEq] using (mem_filter.mp hz).2
  have hInject : Set.InjOn inner (↑F : Set FouvrySmallFactorTerm) := by
    rintro ⟨p,i,i'⟩ hp ⟨q,j,j'⟩ hq he
    obtain ⟨hpN,hpV,hpT,hi⟩ := hCoords _ hp
    obtain ⟨hqN,hqV,hqT,hj⟩ := hCoords _ hq
    obtain ⟨hU,hS',hFreq⟩ : p.u = q.u ∧ p.s = q.s ∧ -i' = -j' := by
      simpa only [inner,Prod.mk.injEq] using he
    have hpq : p = q := by
      cases p
      cases q
      simp only [FouvrySmallFactorArguments.mk.injEq]
      exact ⟨hpN.trans hqN.symm,hU,hpV.trans hqV.symm,hS',hpT.trans hqT.symm⟩
    have he' : i' = j' := neg_injective hFreq
    cases hpq
    cases hi.trans hj.symm
    cases he'
    rfl
  obtain ⟨z,hz⟩ := hNonempty
  obtain ⟨hzN,hzV,_,hzH⟩ := hCoords z hz
  have hzB := hJ z (mem_filter.mp (mem_filter.mp hz).1).1
  have hNonzero : h ≠ 0 := by simpa only [hzH] using hzB.2.2
  have hvNe : (d : ℤ)*n ≠ v := by simpa only [hzN,hzV] using hzB.1.n_ne_v
  have hData (y : ℕ × ℕ × ℤ) (hy : y ∈ F.image inner) :
      0 < y.1 ∧ 0 < y.2.1 ∧ (d : ℤ)*n ≠ y.1 ∧
        IsCoprime (y.1 : ℤ) ((d : ℤ)*n) ∧
        (v : ℤ)*t*((d : ℤ)*n-y.1)*(h-0) =
          (y.1 : ℤ)*y.2.1*((d : ℤ)*n-v)*(0-y.2.2) := by
    obtain ⟨⟨p,i,j⟩,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hpN,hpV,hpT,hi⟩ := hCoords (p,i,j) hp
    change p.n = n at hpN
    change p.v = v at hpV
    change p.t = t at hpT
    change i = h at hi
    obtain ⟨hpJ,hZero⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hBox := (hJ _ hpJ).1
    refine ⟨hN _ hBox.u_mem,hS _ hBox.s_mem,?_,?_,?_⟩
    · simpa only [inner,hpN] using hBox.n_ne_u
    · simpa only [inner,hpN] using hBox.u_coprime
    · have he : i*p.left d-j*p.right d = 0 := (mul_eq_zero.mp hZero).resolve_left ha
      simp only [FouvrySmallFactorArguments.left,FouvrySmallFactorArguments.right] at he
      rw [hpN,hpV,hpT,hi] at he
      simp only [inner,sub_zero,zero_sub,neg_neg]
      linear_combination he
  rw [← card_image_of_injOn hInject]
  refine (fouvrySmallFactor_collision_fiber_card_le (hN v hv) (hS t ht)
    hNonzero hvNe (F.image inner) hData).trans ?_
  simp only [sub_zero]
  calc
    _ ≤ ∑ _ ∈ ((v : ℤ)*t*h).natAbs.divisors, K :=
      sum_le_sum fun u hu => hDiv' v hv t ht h hh n hn u hu
    _ ≤ K^2 := by
      simp only [sum_const,nsmul_eq_mul,pow_two]
      exact Nat.mul_le_mul_right K (hDiv v hv t ht h hh)
theorem fouvrySmallFactor_frequencyZero_norm_le {a : ℤ} (ha : a ≠ 0) (d : ℕ)
    (J : Finset FouvrySmallFactorTerm) (N S : Finset ℕ) (H : Finset ℤ) (K : ℕ)
    (weight : FouvrySmallFactorTerm → ℂ) (kernel : (ℕ × ℕ) × ℤ → ℂ)
    {W U : ℝ} (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hN : ∀ n ∈ N, 0 < n) (hS : ∀ s ∈ S, 0 < s)
    (hJ : ∀ z ∈ J, z.1.InBox d N S ∧ z.2.1 ∈ H ∧ z.2.1 ≠ 0)
    (hw : ∀ z ∈ J, ‖weight z‖ ≤ W) (hk : ∀ k, k.2 = 0 → ‖kernel k‖ ≤ U)
    (hDiv : ∀ v ∈ N, ∀ t ∈ S, ∀ h ∈ H, ((v : ℤ)*t*h).natAbs.divisors.card ≤ K)
    (hDiv' : ∀ v ∈ N, ∀ t ∈ S, ∀ h ∈ H, ∀ n ∈ N,
      ∀ u ∈ ((v : ℤ)*t*h).natAbs.divisors,
      (((v : ℤ)*t*h)*((d : ℤ)*n-u)).natAbs.divisors.card ≤ K) :
    let key (z : FouvrySmallFactorTerm) := (z.1.products,fouvrySmallFactorFrequency a d z)
    ‖∑ k ∈ (J.image key).filter (fun k => k.2 = 0),
      fouvrySmallFactorCoefficient a d J weight k*kernel k‖ ≤
      W*U*((N.card^2*S.card*H.card*K^2 : ℕ) : ℝ) := by
  intro key
  let Z := J.filter (fun z => fouvrySmallFactorFrequency a d z = 0)
  have hImage : Z.image key = (J.image key).filter (fun k => k.2 = 0) := by
    ext k
    constructor
    · intro hk'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hk'
      exact mem_filter.mpr ⟨mem_image_of_mem key (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    · intro hk'
      obtain ⟨hk',hZero⟩ := mem_filter.mp hk'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hk'
      exact mem_image_of_mem key (mem_filter.mpr ⟨hz,hZero⟩)
  have hTerm (k : (ℕ × ℕ) × ℤ) (hk' : k ∈ Z.image key) :
      fouvrySmallFactorCoefficient a d J weight k*kernel k =
        ∑ z ∈ Z.filter (fun z => key z = k), weight z*kernel (key z) := by
    have hZero := (mem_filter.mp (hImage ▸ hk')).2
    have hFiber : J.filter (fun z => key z = k) = Z.filter (fun z => key z = k) := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,he⟩ := mem_filter.mp hz
        have hz₀ : fouvrySmallFactorFrequency a d z = 0 := (congrArg Prod.snd he).trans hZero
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz,hz₀⟩,he⟩
      · intro hz
        obtain ⟨hz,he⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1,he⟩
    change (∑ z ∈ J.filter (fun z => key z = k), weight z)*kernel k = _
    rw [hFiber,sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [← hImage, sum_congr rfl hTerm]
  rw [sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem key hz)]
  have hCount : (Z.card : ℝ) ≤ ((N.card^2*S.card*H.card*K^2 : ℕ) : ℝ) := by
    exact_mod_cast fouvrySmallFactor_frequencyZero_card_le ha d J N S H K hN hS hJ hDiv hDiv'
  calc
    _ ≤ ∑ z ∈ Z, ‖weight z*kernel (key z)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Z, W*U := sum_le_sum fun z hz => by
      rw [norm_mul]
      exact mul_le_mul (hw z (mem_filter.mp hz).1) (hk (key z) (mem_filter.mp hz).2)
        (norm_nonneg _) hW
    _ = W*U*(Z.card : ℝ) := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCount (mul_nonneg hW hU)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSecondSquare -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ComplexConjugate FourierTransform
namespace H1LowTail
private def fouvrySmallFactorPairs (P : Finset ℕ) (T : ℕ → Finset FouvrySmallFactorRow) :=
  (P.sigma (fun n => T n ×ˢ T n)).image fouvrySmallFactorPair
private def fouvrySmallFactorPairWeight (weight : ℕ → FouvrySmallFactorRow → ℂ)
    (z : FouvrySmallFactorTerm) : ℂ :=
  weight z.1.n ⟨z.1.u,z.1.s,z.2.1⟩ * conj (weight z.1.n ⟨z.1.v,z.1.t,z.2.2⟩)
private def fouvrySmallFactorKey (a : ℤ) (d : ℕ) (z : FouvrySmallFactorTerm) :=
  (z.1.products,fouvrySmallFactorFrequency a d z)
private def fouvrySmallFactorSecondSquare (a : ℤ) (d d₀ l b : ℕ) (w : ℝ → ℝ) (C D : ℝ)
    (P : Finset ℕ) (T : ℕ → Finset FouvrySmallFactorRow)
    (weight : ℕ → FouvrySmallFactorRow → ℂ) : ℝ :=
  ∑ r ∈ Icc l b, w ((r:ℝ)/C)*∑ k ∈ dyadicCutoffNatSupport D,
    scaledDyadicCutoff D k * ∑ n ∈ P, ‖∑ z ∈ T n,
      if (d₀*k*z.u).Coprime ((n*r)*z.s) then
        weight n z*fourier 1 (z.phase a d (d₀*k) (n*r) n) else 0‖^2
theorem fouvrySmallFactorSecondSquare_eq (a : ℤ) (d d₀ l b : ℕ) (w : ℝ → ℝ) (C D : ℝ)
    (P : Finset ℕ) (T : ℕ → Finset FouvrySmallFactorRow)
    (weight : ℕ → FouvrySmallFactorRow → ℂ) (hl : 0 < l) (hP : ∀ n ∈ P, 0 < n)
    (hs : ∀ n ∈ P, ∀ z ∈ T n, 0 < z.s)
    (hCross : ∀ n ∈ P, ∀ u ∈ T n, ∀ v ∈ T n, u.u.Coprime v.s) :
    let J := fouvrySmallFactorPairs P T
    let c := fouvrySmallFactorCoefficient a d J (fouvrySmallFactorPairWeight weight)
    fouvrySmallFactorSecondSquare a d d₀ l b w C D P T weight =
      (∑ p ∈ J.image (fouvrySmallFactorKey a d),c p*fouvrySmallFactorOuterRow d₀ l b w C D p).re := by
  intro J c
  let Z := J.image (fouvrySmallFactorKey a d)
  have hrow (r k : ℕ) (hr : r ∈ Icc l b) :
      (∑ n ∈ P, ‖∑ z ∈ T n,
        if (d₀*k*z.u).Coprime ((n*r)*z.s) then
          weight n z*fourier 1 (z.phase a d (d₀*k) (n*r) n) else 0‖^2) =
      (∑ p ∈ Z,c p*fouvrySmallFactorProductPhase (d₀*k) r p).re :=
    fouvrySmallFactor_grouped_square a d (d₀*k) r P T weight (hl.trans_le (mem_Icc.mp hr).1)
      hP hs hCross
  have hswap :
      (∑ p ∈ Z,c p*fouvrySmallFactorOuterRow d₀ l b w C D p) =
      ∑ r ∈ Icc l b, (w ((r:ℝ)/C):ℂ) * ∑ k ∈ dyadicCutoffNatSupport D,
        (scaledDyadicCutoff D k:ℂ) * ∑ p ∈ Z,c p*fouvrySmallFactorProductPhase (d₀*k) r p := by
    simp only [fouvrySmallFactorOuterRow,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    exact sum_congr rfl fun p hp => by ring
  have hreal (t : ℝ) (z : ℂ) : ((t:ℂ)*z).re = t*z.re := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hswap,Complex.re_sum]
  apply sum_congr rfl
  intro r hr
  rw [hreal,Complex.re_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [hreal,hrow r k hr]
theorem norm_fouvrySmallFactorOuterRow_le (d₀ l b : ℕ) (w : ℝ → ℝ) (C D : ℝ)
    (hl : 0 < l) (hD : 1 ≤ D) (hw : ∀ r ∈ Icc l b, |w ((r:ℝ)/C)| ≤ 1)
    (p : (ℕ × ℕ) × ℤ) :
    ‖fouvrySmallFactorOuterRow d₀ l b w C D p‖ ≤ (b:ℝ)*(5*D) := by
  have hD₀ := zero_lt_one.trans_le hD
  have hcard : ((dyadicCutoffNatSupport D).card:ℝ) ≤ 5*D := by
    simp only [dyadicCutoffNatSupport,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 3*D by positivity),hD]
  have hsize : ((Icc l b).card:ℝ) ≤ b := by
    apply Nat.cast_le.mpr
    rw [Nat.card_Icc]
    omega
  have hphase (r k : ℕ) : ‖fouvrySmallFactorProductPhase (d₀*k) r p‖ ≤ 1 := by
    unfold fouvrySmallFactorProductPhase
    split_ifs
    · simp only [fourier_apply, Circle.norm_coe,le_refl]
    · simp
  have hinner (r : ℕ) :
      ‖∑ k ∈ dyadicCutoffNatSupport D,
         (scaledDyadicCutoff D k:ℂ)*fouvrySmallFactorProductPhase (d₀*k) r p‖ ≤ 5*D := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ dyadicCutoffNatSupport D,(1:ℝ) := sum_le_sum fun k hk => by
        rw [norm_mul,Complex.norm_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (scaledDyadicCutoff_le_one _ _)).trans (hphase r k)
      _ ≤ _ := by simpa using hcard
  unfold fouvrySmallFactorOuterRow
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc l b,5*D := sum_le_sum fun r hr => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw r hr)).trans (hinner r)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsize (by positivity)
theorem fouvrySmallFactor_coefficient_mass_le (a : ℤ) (d : ℕ)
    (J : Finset FouvrySmallFactorTerm) (weight : FouvrySmallFactorTerm → ℂ)
    {W : ℝ} (hw : ∀ z ∈ J, ‖weight z‖ ≤ W) :
    (∑ p ∈ J.image (fouvrySmallFactorKey a d), ‖fouvrySmallFactorCoefficient a d J weight p‖)
      ≤ (J.card:ℝ)*W := by
  let key := fouvrySmallFactorKey a d
  calc
    _ ≤ ∑ p ∈ J.image key,∑ z ∈ J.filter (fun z => key z = p),‖weight z‖ :=
      sum_le_sum fun p _ => norm_sum_le _ _
    _ = ∑ z ∈ J,‖weight z‖ := sum_fiberwise_of_maps_to (fun _ hz => mem_image_of_mem key hz) _
    _ ≤ ∑ _ ∈ J,W := sum_le_sum hw
    _ = _ := by rw [sum_const,nsmul_eq_mul]
theorem fouvrySmallFactorPairs_card_le (P S : Finset ℕ) (H : Finset ℤ)
    (T : ℕ → Finset FouvrySmallFactorRow)
    (hT : ∀ n ∈ P, ∀ z ∈ T n, z.u ∈ P ∧ z.s ∈ S ∧ z.h ∈ H) :
    (fouvrySmallFactorPairs P T).card ≤ P.card^3*S.card^2*H.card^2 := by
  let coords (z : FouvrySmallFactorRow) := (z.u,z.s,z.h)
  have hinj : Function.Injective coords := by
    rintro ⟨u,s,h⟩ ⟨v,t,g⟩ he
    simpa only [coords,Prod.mk.injEq,FouvrySmallFactorRow.mk.injEq] using he
  have hsmall (n : ℕ) (hn : n ∈ P) : (T n).card ≤ P.card*(S.card*H.card) := by
    have hsub : (T n).image coords ⊆ P ×ˢ (S ×ˢ H) := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨(hT n hn u hu).1,mem_product.mpr (hT n hn u hu).2⟩
    simpa only [card_image_of_injective _ hinj,card_product] using card_le_card hsub
  refine card_image_le.trans ?_
  rw [card_sigma]
  calc
    _ ≤ ∑ _ ∈ P,(P.card*(S.card*H.card))^2 := sum_le_sum fun n hn => by
      rw [card_product,← pow_two]
      exact Nat.pow_le_pow_left (hsmall n hn) 2
    _ = _ := by rw [sum_const,smul_eq_mul]; ring
theorem fouvrySmallFactorPairWeight_le (P : Finset ℕ) (T : ℕ → Finset FouvrySmallFactorRow)
    (weight : ℕ → FouvrySmallFactorRow → ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ n ∈ P, ∀ z ∈ T n, ‖weight n z‖ ≤ W) :
    ∀ z ∈ fouvrySmallFactorPairs P T, ‖fouvrySmallFactorPairWeight weight z‖ ≤ W^2 := by
  intro z hz
  obtain ⟨⟨n,u,v⟩,huv,rfl⟩ := mem_image.mp hz
  obtain ⟨hn,ht⟩ := mem_sigma.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp ht
  change ‖weight n u * conj (weight n v)‖ ≤ W^2
  rw [norm_mul,RCLike.norm_conj,pow_two]
  exact mul_le_mul (hw n hn u hu) (hw n hn v hv) (norm_nonneg _) hW
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquareMass -/
section
noncomputable section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ComplexConjugate FourierTransform
namespace H1LowTail
private def fouvrySmallFactorDivisorCap (U : ℕ) :=
  (range (10*U^6+1)).sup (fun n => n.divisors.card)
theorem le_fouvrySmallFactorDivisorCap {U n : ℕ} (hn : n ≤ 10*U^6) :
    n.divisors.card ≤ fouvrySmallFactorDivisorCap U :=
  le_sup (f := fun n : ℕ => n.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le hn))
theorem fouvrySmallFactorDivisorCap_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ U : ℕ, 1 ≤ U → (fouvrySmallFactorDivisorCap U:ℝ) ≤ C*(U:ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := H1Tail.TypeIII.fouvryTau_log_rpow_of_cap 2 0 (A := 1)
    (K := 10) (d := 6) (by norm_num) hε (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro U hU
  have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hcap : fouvrySmallFactorDivisorCap U ≤ ⌊C*(U:ℝ)^ε⌋₊ := by
    refine Finset.sup_le ?_
    intro n hn
    by_cases hz : n = 0
    · simp [hz]
    have hn' : (n:ℝ) ≤ 10*(U:ℝ)^(6:ℝ) := by
      rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,rpow_natCast]
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hn)
    apply Nat.le_floor
    simpa only [fouvryTau_two,rpow_one,pow_zero,mul_one] using hτ hU' (Nat.pos_of_ne_zero hz) hn'
  exact (Nat.cast_le.mpr hcap).trans (Nat.floor_le (by positivity))
theorem fouvrySmallFactor_collision_divisors {U d v t : ℕ} {h g : ℤ}
    (hU : 1 ≤ U) (hd : d ≤ U) (hv : v ≤ U) (ht : t ≤ U)
    (hh : h.natAbs ≤ U) (hg : g.natAbs ≤ U) :
    let y := (v:ℤ)*t*(h-g)
    y.natAbs.divisors.card ≤ fouvrySmallFactorDivisorCap U ∧
    ∀ n ≤ U, ∀ u ∈ y.natAbs.divisors,
      (y*((d:ℤ)*n-u)).natAbs.divisors.card ≤ fouvrySmallFactorDivisorCap U := by
  intro y
  have hy : y.natAbs ≤ 2*U^3 := by
    dsimp only [y]
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    calc
      _ ≤ U*U*(U+U) := Nat.mul_le_mul (Nat.mul_le_mul hv ht) (by omega)
      _ = _ := by ring
  have h36 : U^3 ≤ U^6 := Nat.pow_le_pow_right hU (by decide)
  refine ⟨le_fouvrySmallFactorDivisorCap (by omega),?_⟩
  intro n hn u hu
  have hu' : u ≤ 2*U^3 := (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2) (Nat.dvd_of_mem_divisors hu)).trans hy
  have hdn : d*n ≤ U^3 := (Nat.mul_le_mul hd hn).trans
    ((pow_two U).symm.le.trans (Nat.pow_le_pow_right hU (by decide)))
  have hdiff : ((d:ℤ)*n-u).natAbs ≤ 3*U^3 := by
    rw [← Int.natCast_mul]
    omega
  apply le_fouvrySmallFactorDivisorCap
  rw [Int.natAbs_mul]
  calc
    _ ≤ (2*U^3)*(3*U^3) := Nat.mul_le_mul hy hdiff
    _ = 6*U^6 := by ring
    _ ≤ _ := by omega
private structure FouvrySmallFactorRowBox (d U : ℕ) (P S : Finset ℕ) (H : Finset ℤ)
    (T : ℕ → Finset FouvrySmallFactorRow) : Prop where
  cap : 1 ≤ U
  d_le : d ≤ U
  p_bounds : ∀ n ∈ P, 0 < n ∧ n ≤ U
  s_bounds : ∀ s ∈ S, 0 < s ∧ s ≤ U
  h_bounds : ∀ h ∈ H, h.natAbs ≤ U
  mem : ∀ n ∈ P, ∀ z ∈ T n, z.u ∈ P ∧ z.s ∈ S ∧ z.h ∈ H
  prim : ∀ n ∈ P, ∀ z ∈ T n, z.h ≠ 0 ∧ (d:ℤ)*n ≠ z.u ∧ IsCoprime (z.u:ℤ) ((d:ℤ)*n)
theorem FouvrySmallFactorRowBox.pairs {d U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
    {T : ℕ → Finset FouvrySmallFactorRow} (hB : FouvrySmallFactorRowBox d U P S H T) :
    ∀ z ∈ fouvrySmallFactorPairs P T, z.1.InBox d P S ∧ z.2.1 ∈ H ∧ z.2.2 ∈ H ∧ z.2.1 ≠ 0 := by
  intro z hz
  obtain ⟨⟨n,u,v⟩,huv,rfl⟩ := mem_image.mp hz
  obtain ⟨hn,ht⟩ := mem_sigma.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp ht
  obtain ⟨huP,huS,huH⟩ := hB.mem n hn u hu
  obtain ⟨hvP,hvS,hvH⟩ := hB.mem n hn v hv
  obtain ⟨hne,hu₀,hcop⟩ := hB.prim n hn u hu
  exact ⟨⟨hn,huP,hvP,huS,hvS,hu₀,(hB.prim n hn v hv).2.1,hcop⟩,huH,hvH,hne⟩
theorem FouvrySmallFactorRowBox.products {d U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
    {T : ℕ → Finset FouvrySmallFactorRow} (hB : FouvrySmallFactorRowBox d U P S H T)
    {z} (hz : z ∈ fouvrySmallFactorPairs P T) :
    z.1.products.1 ≤ U^2 ∧ z.1.products.2 ≤ U^3 := by
  have hb := (hB.pairs z hz).1
  constructor
  · rw [pow_two]
    exact Nat.mul_le_mul (hB.p_bounds _ hb.u_mem).2 (hB.p_bounds _ hb.v_mem).2
  · rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hB.p_bounds _ hb.n_mem).2 (hB.s_bounds _ hb.s_mem).2)
      (hB.s_bounds _ hb.t_mem).2
private def fouvrySmallFactorPairCount (P S : Finset ℕ) (H : Finset ℤ) :=
  P.card^3*S.card^2*H.card^2
private def fouvrySmallFactorEnergyBound (P S : Finset ℕ) (H : Finset ℤ) (K : ℕ) (W : ℝ) : ℝ :=
  (K:ℝ)^3*(W^2)^2*((fouvrySmallFactorPairCount P S H:ℝ)+
    (P.card:ℝ)^2*S.card*(H.card:ℝ)^3*(K:ℝ)^2)
theorem FouvrySmallFactorRowBox.mass {d U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
    {T : ℕ → Finset FouvrySmallFactorRow} (hB : FouvrySmallFactorRowBox d U P S H T)
    {a : ℤ} (ha : a ≠ 0) (d₀ l b : ℕ) (w : ℝ → ℝ) (C D : ℝ)
    (hl : 0 < l) (hD : 1 ≤ D) (hw : ∀ r ∈ Icc l b, |w ((r:ℝ)/C)| ≤ 1)
    (weight : ℕ → FouvrySmallFactorRow → ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hweight : ∀ n ∈ P, ∀ z ∈ T n, ‖weight n z‖ ≤ W) :
    let J := fouvrySmallFactorPairs P T
    let Z := J.image (fouvrySmallFactorKey a d)
    let Z' := fouvrySmallFactorActive d₀ Z
    let c := fouvrySmallFactorCoefficient a d J (fouvrySmallFactorPairWeight weight)
    let K := fouvrySmallFactorDivisorCap U
    (∑ p ∈ Z',‖c p‖) ≤ (fouvrySmallFactorPairCount P S H:ℝ)*W^2 ∧
    (∑ p ∈ Z',‖c p‖^2) ≤ fouvrySmallFactorEnergyBound P S H K W ∧
    ‖∑ p ∈ Z.filter (fun p => p.2 = 0), c p*fouvrySmallFactorOuterRow d₀ l b w C D p‖ ≤
      W^2*((b:ℝ)*(5*D))*((P.card^2*S.card*H.card*K^2:ℕ):ℝ) := by
  intro J Z Z' c K
  have hP := fun n hn => (hB.p_bounds n hn).1
  have hS := fun s hs => (hB.s_bounds s hs).1
  have hτ {v t : ℕ} {h g : ℤ} (hv : v ∈ P) (ht : t ∈ S) (hh : h ∈ H) (hg : g.natAbs ≤ U) :=
    fouvrySmallFactor_collision_divisors hB.cap hB.d_le (hB.p_bounds _ hv).2
      (hB.s_bounds _ ht).2 (hB.h_bounds _ hh) hg
  have hτ₀ {v t : ℕ} {h : ℤ} (hv : v ∈ P) (ht : t ∈ S) (hh : h ∈ H) :
      ((v:ℤ)*t*h).natAbs.divisors.card ≤ K ∧ ∀ n ≤ U, ∀ u ∈ ((v:ℤ)*t*h).natAbs.divisors,
        (((v:ℤ)*t*h)*((d:ℤ)*n-u)).natAbs.divisors.card ≤ K := by
    simpa only [sub_zero] using hτ (g := 0) hv ht hh (Nat.zero_le _)
  have hWeight := fouvrySmallFactorPairWeight_le P T weight hW hweight
  have hCard : (J.card:ℝ) ≤ (fouvrySmallFactorPairCount P S H:ℝ) :=
    Nat.cast_le.mpr (fouvrySmallFactorPairs_card_le P S H T hB.mem)
  have hsub : Z' ⊆ Z := filter_subset _ _
  refine ⟨?_,?_,?_⟩
  · refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans ?_
    exact (fouvrySmallFactor_coefficient_mass_le a d J _ hWeight).trans
      (mul_le_mul_of_nonneg_right hCard (sq_nonneg _))
  · have h26 : U^2 ≤ U^6 := Nat.pow_le_pow_right hB.cap (by decide)
    have h36 : U^3 ≤ U^6 := Nat.pow_le_pow_right hB.cap (by decide)
    have he := fouvrySmallFactor_coefficient_energy_le ha d J P S H K _
      (sq_nonneg W) hP hS (fun z hz =>
        ⟨(hB.pairs z hz).1,(hB.pairs z hz).2.1,(hB.pairs z hz).2.2.1⟩) hWeight
      (fun z hz => le_fouvrySmallFactorDivisorCap ((hB.products hz).1.trans (by omega)))
      (fun z hz => le_fouvrySmallFactorDivisorCap ((hB.products hz).2.trans (by omega)))
      (fun v hv t ht h hh g hg => (hτ hv ht hh (hB.h_bounds _ hg)).1)
      (fun v hv t ht h hh g hg n hn => (hτ hv ht hh (hB.h_bounds _ hg)).2 n (hB.p_bounds _ hn).2)
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans (he.trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left hCard _) (by positivity)
  · exact fouvrySmallFactor_frequencyZero_norm_le ha d J P S H K _
      (fouvrySmallFactorOuterRow d₀ l b w C D) (sq_nonneg W) (by positivity) hP hS
      (fun z hz => ⟨(hB.pairs z hz).1,(hB.pairs z hz).2.1,(hB.pairs z hz).2.2.2⟩) hWeight
      (fun p _ => norm_fouvrySmallFactorOuterRow_le d₀ l b w C D hl hD hw p)
      (fun v hv t ht h hh => (hτ₀ hv ht hh).1)
      (fun v hv t ht h hh n hn => (hτ₀ hv ht hh).2 n (hB.p_bounds _ hn).2)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquareScales -/
section
noncomputable section
open Finset Real
namespace H1LowTail
private def fouvrySmallFactorDetCut (x N Q R E : ℝ) :=
  ⌊E*(N^3*Q^2*R^3/x)/2⌋₊
private structure FouvrySmallFactorWindow (a : ℤ) (d d₀ U : ℕ) (P S : Finset ℕ) (H : Finset ℤ)
    (x N Q R E F : ℝ) : Prop where
  hx : 0 < x
  hN : 1 ≤ N
  hQ : 1 ≤ Q
  hR : 1 ≤ R
  hF : 1 ≤ F
  hFE : F^6 ≤ E
  hAE : 8*|(a:ℝ)| * F^5 ≤ E
  hEN : 2*E ≤ N
  hDiag : E^2*Q^2*R ≤ x
  hd : (d:ℝ) ≤ F
  hd₀ : 0 < d₀
  hd₀U : d₀ ≤ U
  hd₀F : (d₀:ℝ) ≤ F
  hP : ∀ n ∈ P, (n:ℝ) ∈ Set.Icc (N/F) (F*N)
  hS : ∀ t ∈ S, (t:ℝ) ∈ Set.Icc (R/F) (F*R)
  hH : ∀ h ∈ H, |(h:ℝ)| ≤ F*(N*Q^2*R^2/x)
private theorem smallFactorWindow_mul {F G X Y : ℝ} {m n : ℕ}
    (hF : 0 < F) (hG : 0 < G) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hm : (m:ℝ) ∈ Set.Icc (X/F) (F*X)) (hn : (n:ℝ) ∈ Set.Icc (Y/G) (G*Y)) :
    ((m*n:ℕ):ℝ) ∈ Set.Icc ((X*Y)/(F*G)) ((F*G)*(X*Y)) := by
  rw [Nat.cast_mul]
  constructor
  · rw [← div_mul_div_comm]
    exact mul_le_mul hm.1 hn.1 (div_nonneg hY hG.le) (Nat.cast_nonneg _)
  · exact (mul_le_mul hm.2 hn.2 (Nat.cast_nonneg _) (mul_nonneg hF.le hX)).trans_eq (by ring)
private theorem smallFactorWindow_mono {F G X z : ℝ}
    (hF : 0 < F) (hFG : F ≤ G) (hX : 0 ≤ X) (hz : z ∈ Set.Icc (X/F) (F*X)) :
    z ∈ Set.Icc (X/G) (G*X) :=
  ⟨(div_le_div_of_nonneg_left hX hF hFG).trans hz.1,
    hz.2.trans (mul_le_mul_of_nonneg_right hFG hX)⟩
namespace FouvrySmallFactorWindow
variable {a : ℤ} {d d₀ U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
  {x N Q R E F : ℝ} {T : ℕ → Finset FouvrySmallFactorRow}
theorem one_le_E (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F) : 1 ≤ E :=
  (one_le_pow₀ hw.hF).trans hw.hFE
theorem cut_le (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F) :
    2*(fouvrySmallFactorDetCut x N Q R E:ℝ) ≤ E*(N^3*Q^2*R^3/x) ∧
    (fouvrySmallFactorDetCut x N Q R E:ℝ) ≤ N^3*R^2/E ∧
    E*(N*R) ≤ N^3*R^2/E := by
  have hx := hw.hx
  have hN := hw.hN
  have hQ := hw.hQ
  have hR := hw.hR
  have hE := hw.one_le_E
  have hE₀ := zero_lt_one.trans_le hE
  have hsize : 0 ≤ E*(N^3*Q^2*R^3/x) := by positivity
  have hcut : (fouvrySmallFactorDetCut x N Q R E:ℝ) ≤ E*(N^3*Q^2*R^3/x)/2 :=
    Nat.floor_le (by positivity)
  refine ⟨by linarith only [hcut],hcut.trans ((half_le_self hsize).trans ?_),?_⟩
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hx hE₀).mpr
    calc
      _ = (N^3*R^2)*(E^2*Q^2*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw.hDiag (by positivity)
  · apply (le_div_iff₀ hE₀).mpr
    have he : E ≤ N := by linarith only [hE,hw.hEN]
    calc
      _ = E^2*(N*R) := by ring
      _ ≤ N^2*(N*R) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE₀.le he 2) (by positivity)
      _ ≤ N^2*(N*R)*R := le_mul_of_one_le_right (by positivity) hR
      _ = _ := by ring
theorem frequency (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hB : FouvrySmallFactorRowBox d U P S H T) {z} (hz : z ∈ fouvrySmallFactorPairs P T) :
    (fouvrySmallFactorFrequency a d z).natAbs ≤ fouvrySmallFactorDetCut x N Q R E := by
  obtain ⟨hb,hh,hg,_⟩ := hB.pairs _ hz
  have hF := hw.hF
  have hx := hw.hx
  have hN := hw.hN
  have hQ := hw.hQ
  have hR := hw.hR
  have hterm {v t u : ℕ} {h : ℤ} (hv : v ∈ P) (ht : t ∈ S) (hu : u ∈ P) (hh : h ∈ H) :
      |(h:ℝ)*((v:ℝ)*t*((d:ℝ)*z.1.n-u))| ≤
        (F*(N*Q^2*R^2/x))*((F*N)*(F*R)*(2*F^2*N)) := by
    have hdiff : |(d:ℝ)*z.1.n-u| ≤ 2*F^2*N := by
      calc
        _ ≤ |(d:ℝ)*z.1.n| + |(u:ℝ)| := abs_sub _ _
        _ = (d:ℝ)*z.1.n+u := by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
        _ ≤ F*(F*N)+F*(F*N) := add_le_add
          (mul_le_mul hw.hd (hw.hP _ hb.n_mem).2 (Nat.cast_nonneg _) (by positivity))
          ((hw.hP _ hu).2.trans (le_mul_of_one_le_left (by positivity) hF))
        _ = _ := by ring
    have hvtn : 0 ≤ (v:ℝ)*t := by positivity
    rw [abs_mul,abs_mul,abs_of_nonneg hvtn]
    exact mul_le_mul (hw.hH _ hh) (mul_le_mul
      (mul_le_mul (hw.hP _ hv).2 (hw.hS _ ht).2 (Nat.cast_nonneg _) (by positivity))
      hdiff (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  have h₁ := hterm hb.v_mem hb.t_mem hb.u_mem hh
  have h₂ := hterm hb.u_mem hb.s_mem hb.v_mem hg
  apply Nat.le_floor
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [fouvrySmallFactorFrequency,FouvrySmallFactorArguments.left,
    FouvrySmallFactorArguments.right,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)).trans ?_
  calc
    _ = (8*|(a:ℝ)| * F^5)*(N^3*Q^2*R^3/x)/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw.hAE (by positivity))
      (by norm_num)
theorem level (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hB : FouvrySmallFactorRowBox d U P S H T) {z} (hz : z ∈ fouvrySmallFactorPairs P T) :
    let q := fouvrySmallFactorLevel d₀ (fouvrySmallFactorKey a d z)
    1 < q.1 ∧ 0 < q.2 ∧ q.1*q.2 ≤ U^6 ∧
    (q.1:ℝ) ∈ Set.Icc (N^2/E) (E*N^2) ∧ (q.2:ℝ) ∈ Set.Icc (N*R^2/E) (E*(N*R^2)) ∧
    ((q.1*q.2:ℕ):ℝ) ∈ Set.Icc (N^3*R^2/E) (E*(N^3*R^2)) ∧
    E*(N*R) ≤ ((q.1*q.2:ℕ):ℝ) ∧ fouvrySmallFactorDetCut x N Q R E ≤ q.1*q.2 := by
  intro q
  have hb := (hB.pairs _ hz).1
  have hF := hw.hF
  have hF₀ := zero_lt_one.trans_le hF
  have hN := hw.hN
  have hR := hw.hR
  have hN₀ := zero_le_one.trans hN
  have hR₀ := zero_le_one.trans hR
  have hE := hw.one_le_E
  have hE₀ := zero_lt_one.trans_le hE
  have hF3 : F^3 ≤ E := (pow_le_pow_right₀ hF (by decide : 3 ≤ 6)).trans hw.hFE
  have hd₀ : (d₀:ℝ) ∈ Set.Icc (1/F) (F*1) := by
    rw [mul_one]
    exact ⟨(div_le_self zero_le_one hF).trans (by exact_mod_cast hw.hd₀),hw.hd₀F⟩
  have huv := smallFactorWindow_mul hF₀ hF₀ hN₀ hN₀ (hw.hP _ hb.u_mem) (hw.hP _ hb.v_mem)
  have hu : (q.1:ℝ) ∈ Set.Icc (N^2/F^3) (F^3*N^2) := by
    have h := smallFactorWindow_mul hF₀ (mul_pos hF₀ hF₀) zero_le_one
      (mul_nonneg hN₀ hN₀) hd₀ huv
    rw [one_mul,show F*(F*F) = F^3 by ring,← pow_two] at h
    exact h
  have hns := smallFactorWindow_mul hF₀ hF₀ hN₀ hR₀ (hw.hP _ hb.n_mem) (hw.hS _ hb.s_mem)
  have hs : (q.2:ℝ) ∈ Set.Icc (N*R^2/F^3) (F^3*(N*R^2)) := by
    have h := smallFactorWindow_mul (mul_pos hF₀ hF₀) hF₀ (mul_nonneg hN₀ hR₀) hR₀ hns
      (hw.hS _ hb.t_mem)
    rw [show N*R*R = N*R^2 by ring,show F*F*F = F^3 by ring] at h
    exact h
  have hL : ((q.1*q.2:ℕ):ℝ) ∈ Set.Icc (N^3*R^2/E) (E*(N^3*R^2)) := by
    have h := smallFactorWindow_mul (pow_pos hF₀ 3) (pow_pos hF₀ 3)
      (sq_nonneg N) (mul_nonneg hN₀ (sq_nonneg _)) hu hs
    rw [show N^2*(N*R^2) = N^3*R^2 by ring,show F^3*F^3 = F^6 by ring] at h
    exact smallFactorWindow_mono (pow_pos hF₀ 6) hw.hFE (by positivity) h
  have hu' := smallFactorWindow_mono (pow_pos hF₀ 3) hF3 (sq_nonneg N) hu
  have hs' := smallFactorWindow_mono (pow_pos hF₀ 3) hF3 (mul_nonneg hN₀ (sq_nonneg _)) hs
  have hu₁ : 1 < (q.1:ℝ) := by
    apply lt_of_lt_of_le _ hu'.1
    apply (lt_div_iff₀ hE₀).mpr
    have hle := le_self_pow₀ hN (by decide : (2:ℕ) ≠ 0)
    linarith only [hE,hw.hEN,hle]
  have hs₁ : 0 < (q.2:ℝ) := lt_of_lt_of_le (by positivity) hs'.1
  have hcap : q.1*q.2 ≤ U^6 := by
    obtain ⟨hU,hV⟩ := hB.products hz
    exact (Nat.mul_le_mul (Nat.mul_le_mul hw.hd₀U hU) hV).trans_eq (by ring)
  exact ⟨by exact_mod_cast hu₁,by exact_mod_cast hs₁,hcap,hu',hs',hL,
    hw.cut_le.2.2.trans hL.1,Nat.cast_le.mp (hw.cut_le.2.1.trans hL.1)⟩
end FouvrySmallFactorWindow
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquareReturn -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ContDiff FourierTransform
namespace H1LowTail
private structure FouvrySmallFactorSmoothing (w : ℝ → ℝ) (x N Q R E C D : ℝ) (l b J : ℕ) : Prop where
  hC : 1 ≤ C
  hD : 1 ≤ D
  hCQ : Q/E ≤ C
  hCQ' : C ≤ E*Q
  hDQR : D ≤ E*(Q*R)
  hSaveX : 256*E^6 ≤ x
  hSaveQ : E^5*Q^2 ≤ x
  hJ : 0 < J
  hP₀ : 2*(J:ℝ) ≤ E*(N*R)
  hl : 0 < l
  hlb : l ≤ b
  hw₁ : ∀ r ∈ Icc l b, |w ((r:ℝ)/C)| ≤ 1
  hw₂ : ∀ r : ℕ, 0 < r → r ∉ Icc l b → w ((r:ℝ)/C) = 0
private def fouvrySmallFactorErrorCap (b l J A K : ℕ) (D Λ₀ S : ℝ) : ℝ :=
  (b:ℝ)*(Λ₀*((b:ℝ)*S)/(1+(D/((b:ℝ)*S))*(J:ℝ))^A) +
    ‖(D:ℂ)*(𝓕 dyadicCutoffSchwartz) 0‖*((b:ℝ)/l)*(K:ℝ)
theorem fouvrySmallFactorBoxError_le {b l J A K : ℕ} {D Λ₀ S : ℝ}
    (hb : 0 < b) (hD : 0 ≤ D) (hΛ : 0 ≤ Λ₀) {p : (ℕ × ℕ) × ℤ}
    (hs : 0 < p.1.2) (hS : (p.1.2:ℝ) ≤ S) (hk : p.2.natAbs.divisors.card ≤ K) :
    fouvrySmallFactorBoxError b l J A D Λ₀ p ≤ fouvrySmallFactorErrorCap b l J A K D Λ₀ S := by
  have hs₀ : 0 < ((b*p.1.2:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hs)
  have hscale : ((b*p.1.2:ℕ):ℝ) ≤ (b:ℝ)*S := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)
  have hS₀ := hs₀.trans_le hscale
  have hratio := div_le_div_of_nonneg_left hD hs₀ hscale
  have hden := pow_le_pow_left₀ (add_nonneg zero_le_one
    (mul_nonneg (div_nonneg hD hS₀.le) (Nat.cast_nonneg J)))
    (add_le_add_right (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg J)) 1) A
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (div_le_div₀ (mul_nonneg hΛ hS₀.le) (mul_le_mul_of_nonneg_left hscale hΛ)
        (by positivity) hden) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity)
theorem FouvrySmallFactorWindow.secondLevelUpper {a : ℤ} {d d₀ U : ℕ}
    {P S : Finset ℕ} {H : Finset ℤ} {x N Q R E F : ℝ} {T : ℕ → Finset FouvrySmallFactorRow}
    (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hB : FouvrySmallFactorRowBox d U P S H T) {z} (hz : z ∈ fouvrySmallFactorPairs P T) :
    (z.1.products.2:ℝ) ≤ F^3*(N*R^2) := by
  have hb := (hB.pairs _ hz).1
  have hF := hw.hF
  have hN := hw.hN
  have hR := hw.hR
  simp only [FouvrySmallFactorArguments.products,Nat.cast_mul]
  exact (mul_le_mul
    (mul_le_mul (hw.hP _ hb.n_mem).2 (hw.hS _ hb.s_mem).2 (Nat.cast_nonneg _) (by positivity))
    (hw.hS _ hb.t_mem).2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
private def fouvrySmallFactorSquareMajorant (P S : Finset ℕ) (H : Finset ℤ) (U l b J A : ℕ)
    (x N Q R E F C D ε V Λ₀ W : ℝ) : ℝ :=
  let M := fouvrySmallFactorDetCut x N Q R E
  let B := U^6
  let K := fouvrySmallFactorDivisorCap U
  W^2*((b:ℝ)*(5*D))*((P.card^2*S.card*H.card*K^2:ℕ):ℝ) +
    (((Nat.log 2 B+1:ℕ):ℝ)^2 * (V * fouvrySmallFactorBoxCost N Q R E C K ε B B M J *
      sqrt (fouvrySmallFactorEnergyBound P S H K W)) +
      (fouvrySmallFactorPairCount P S H:ℝ)*W^2 *
        fouvrySmallFactorErrorCap b l J A K D Λ₀ (F^3*(N*R^2)))
section
theorem fouvrySmallFactorSecondSquare_cross_le (hEst : FixedSmoothInputs) {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    let w : ℝ → ℝ := dyadicCutoff
    ∃ V ≥ 0, ∃ Λ₀ > (0:ℝ), ∀ {a : ℤ} (ha : a ≠ 0) {d d₀ U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
      {x N Q R E F C D : ℝ} {l b J : ℕ} (hwin : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
      (hsm : FouvrySmallFactorSmoothing w x N Q R E C D l b J)
      (T : ℕ → Finset FouvrySmallFactorRow) (hB : FouvrySmallFactorRowBox d U P S H T)
      (hCross : ∀ n ∈ P, ∀ u ∈ T n, ∀ v ∈ T n, u.u.Coprime v.s)
      (weight : ℕ → FouvrySmallFactorRow → ℂ) {W : ℝ} (hW : 0 ≤ W)
      (hweight : ∀ n ∈ P, ∀ z ∈ T n, ‖weight n z‖ ≤ W),
      fouvrySmallFactorSecondSquare a d d₀ l b w C D P T weight ≤
        fouvrySmallFactorSquareMajorant P S H U l b J A x N Q R E F C D ε V Λ₀ W := by
  intro w
  obtain ⟨V,hV,Λ₀,hΛ,hBound⟩ := norm_fouvrySmallFactorCovered_le hEst hε A
  refine ⟨V,hV,Λ₀,hΛ,?_⟩
  intro a ha d d₀ U P S H x N Q R E F C D l b J hwin hsm T hB hCross weight W hW hweight
  let Y := fouvrySmallFactorPairs P T
  let Z := Y.image (fouvrySmallFactorKey a d)
  let Z' := fouvrySmallFactorActive d₀ Z
  let c := fouvrySmallFactorCoefficient a d Y (fouvrySmallFactorPairWeight weight)
  let M := fouvrySmallFactorDetCut x N Q R E
  let B := U^6
  let K := fouvrySmallFactorDivisorCap U
  let G := fouvrySmallFactorBoxCost N Q R E C K ε B B M J
  let err := fouvrySmallFactorErrorCap b l J A K D Λ₀ (F^3*(N*R^2))
  let row := fouvrySmallFactorOuterRow d₀ l b w C D
  have hE := hwin.one_le_E
  have hF := hwin.hF
  have hN := hwin.hN
  have hR := hwin.hR
  have hD := zero_lt_one.trans_le hsm.hD
  have hG : 0 ≤ G := fouvrySmallFactorBoxCost_nonneg hN hwin.hQ hR hE _ _ _ _ _ _ _
  have herr : 0 ≤ err := by unfold err fouvrySmallFactorErrorCap; positivity
  have hτ {n : ℕ} (hn : n ≤ B) : n.divisors.card ≤ K :=
    le_fouvrySmallFactorDivisorCap (hn.trans (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨hmass,henergy,hzero⟩ := hB.mass ha d₀ l b w C D hsm.hl hsm.hD hsm.hw₁ weight hW hweight
  have hsupport (p : (ℕ × ℕ) × ℤ) (hp : p ∈ Z') :
      p.2 ≠ 0 ∧ p.2.natAbs ≤ M := by
    obtain ⟨hp,hne,_⟩ := mem_filter.mp hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact ⟨hne,hwin.frequency hB hz⟩
  have herror (p : (ℕ × ℕ) × ℤ) (hp : p ∈ Z') :
      fouvrySmallFactorBoxError b l J A D Λ₀ p ≤ err := by
    have hfreq := (hsupport p hp).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    obtain ⟨_,hs,hcap,_,_,_,_,hM⟩ := hwin.level hB hz
    exact fouvrySmallFactorBoxError_le (hsm.hl.trans_le hsm.hlb) hD.le hΛ.le hs
      (hwin.secondLevelUpper hB hz)
      (hτ (hfreq.trans (hM.trans hcap)))
  have htail : (∑ p ∈ Z', ‖c p‖ * fouvrySmallFactorBoxError b l J A D Λ₀ p) ≤
      (fouvrySmallFactorPairCount P S H:ℝ)*W^2*err := by
    calc
      _ ≤ ∑ p ∈ Z', ‖c p‖*err := sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (herror p hp) (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hmass herr
  have hnonzero : ‖∑ p ∈ Z', c p*row p‖ ≤
      ((Nat.log 2 B+1:ℕ):ℝ)^2*(V*G*sqrt (fouvrySmallFactorEnergyBound P S H K W)) +
        (fouvrySmallFactorPairCount P S H:ℝ)*W^2*err := by
    by_cases hne : Z'.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty,norm_zero]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hV hG) (sqrt_nonneg _)))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) herr)
    obtain ⟨p,hp⟩ := hne
    have hM : 0 < M := (Int.natAbs_pos.mpr (hsupport p hp).1).trans_le (hsupport p hp).2
    have h := hBound hwin.hx hN hwin.hQ hR hE hsm.hC hD hsm.hCQ hsm.hCQ' hsm.hDQR
      hsm.hSaveX hsm.hSaveQ d₀ hwin.hd₀ Z' c (Nat.cast_nonneg K) M J B hM hsm.hJ
      hsm.hP₀ hwin.cut_le.1 hsupport (by
        intro q hq
        obtain ⟨hq,_,hcop⟩ := mem_filter.mp hq
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
        obtain ⟨hu,hs,hcap,hu',hs',hlev,hPL,hFL⟩ := hwin.level hB hz
        exact ⟨hu,hs,hcop,hcap,hu',hs',hlev,hPL,hFL,Nat.cast_le.mpr (hτ hcap)⟩)
      l b hsm.hl hsm.hlb hsm.hw₁ hsm.hw₂
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt henergy) (mul_nonneg hV hG)) (sq_nonneg _)) htail)
  rw [fouvrySmallFactorSecondSquare_eq a d d₀ l b w C D P T weight hsm.hl
    (fun n hn => (hB.p_bounds n hn).1)
    (fun n hn z hz => (hB.s_bounds _ (hB.mem n hn z hz).2.1).1) hCross]
  change (∑ p ∈ Z, c p*row p).re ≤ _
  rw [show (∑ p ∈ Z, c p*row p) =
      (∑ p ∈ Z.filter (fun p => p.2 = 0), c p*row p) + ∑ p ∈ Z', c p*row p from
    fouvrySmallFactorOuterRow_split d₀ l b w C D Z c]
  exact (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add hzero hnonzero))
end
end H1LowTail
end
end
/- H1CShortC2Phase -/
section
namespace H1.ShortC2
theorem coloring_count {α : Type*} [DecidableEq α] {P A B : Finset α}
    (ha : A ⊆ P) (hb : B ⊆ P) (hab : Disjoint A B) :
    (P.powerset.filter (fun C => A ⊆ C ∧ Disjoint B C)).card =
      2 ^ (P.card - A.card - B.card) := by
  have hA : A ⊆ P \ B := Finset.subset_sdiff.mpr ⟨ha, hab⟩
  have hcolor : P.powerset.filter (fun C => A ⊆ C ∧ Disjoint B C) =
      Finset.Icc A (P \ B) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc, Finset.subset_sdiff]
    constructor
    · rintro ⟨hCP, hAC, hBC⟩
      exact ⟨hAC, hCP, hBC.symm⟩
    · rintro ⟨hAC, hCP, hCB⟩
      exact ⟨hCP, hAC, hCB.symm⟩
  rw [hcolor, Finset.card_Icc_finset hA, Finset.card_sdiff_of_subset hb]
  congr 1
  omega
theorem coloring_reweighted_count {α : Type*} [DecidableEq α] {P A B : Finset α}
    (ha : A ⊆ P) (hb : B ⊆ P) (hab : Disjoint A B) :
    2 ^ (A.card + B.card) *
      (P.powerset.filter (fun C => A ⊆ C ∧ Disjoint B C)).card = P.powerset.card := by
  have hc := Finset.card_le_card (Finset.union_subset ha hb)
  rw [Finset.card_union_of_disjoint hab] at hc
  rw [coloring_count ha hb hab, Finset.card_powerset, ← pow_add]
  congr 1
  omega
end H1.ShortC2
end
/- H1CShortC2Color -/
section
namespace H1.ShortC2
open Finset
theorem coloring_energy_le {α ι : Type*} [DecidableEq α]
    (P : Finset α) (J : Finset ι) (A B : ι → Finset α) (w : ι → ℂ)
    (hA : ∀ i ∈ J, A i ⊆ P) (hB : ∀ i ∈ J, B i ⊆ P) (hAB : ∀ i ∈ J, Disjoint (A i) (B i)) :
    (P.powerset.card : ℝ) * ‖∑ i ∈ J, w i‖ ^ 2 ≤
      ∑ C ∈ P.powerset, ‖∑ i ∈ J, if A i ⊆ C ∧ Disjoint (B i) C then
        (2 : ℂ) ^ ((A i).card + (B i).card) * w i else 0‖ ^ 2 := by
  let colors := P.powerset
  let term (C : Finset α) (i : ι) := if A i ⊆ C ∧ Disjoint (B i) C then
      (2 : ℂ) ^ ((A i).card + (B i).card) * w i else 0
  have htotal : (∑ C ∈ colors, ∑ i ∈ J, term C i) = (colors.card : ℂ) * ∑ i ∈ J,w i := by
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hcard : ((colors.filter (fun C => A i ⊆ C ∧ Disjoint (B i) C)).card : ℂ) *
        (2 : ℂ) ^ ((A i).card + (B i).card) = colors.card := by
      exact_mod_cast (mul_comm _ _).trans (coloring_reweighted_count (hA i hi) (hB i hi) (hAB i hi))
    dsimp only [term]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, hcard]
  let S (C : Finset α) := ∑ i ∈ J, term C i
  have hcs : ‖∑ C ∈ colors, S C‖^2 ≤ (colors.card : ℝ) * ∑ C ∈ colors, ‖S C‖^2 := by
    calc
      _ ≤ (∑ C ∈ colors, 1 * ‖S C‖)^2 := by
        simp only [one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ (∑ _ ∈ colors, (1 : ℝ)^2) * ∑ C ∈ colors, ‖S C‖^2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by simp
  change ‖∑ C ∈ colors, ∑ i ∈ J, term C i‖^2 ≤ _ at hcs
  rw [htotal,norm_mul,Complex.norm_natCast,mul_pow] at hcs
  have hpos : 0 < (colors.card : ℝ) := by
    have hnonempty : colors.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    exact_mod_cast card_pos.mpr hnonempty
  change (colors.card : ℝ) * ‖∑ i ∈ J,w i‖^2 ≤ ∑ C ∈ colors, ‖S C‖^2
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = (colors.card : ℝ)^2 * ‖∑ i ∈ J, w i‖^2 := by ring
    _ ≤ _ := by simpa only [mul_comm] using hcs
end H1.ShortC2
end
/- H1BTypeIIFullLevelWuLiSmallFactorColor -/
section
noncomputable section
open Finset
open scoped Classical FourierTransform
namespace H1LowTail
private def fouvrySmallFactorCoprimeRows (T : ℕ → Finset FouvrySmallFactorRow) (n : ℕ) :
    Finset FouvrySmallFactorRow :=
  (T n).filter fun z => z.u.Coprime (n*z.s)
private def fouvrySmallFactorColorPrimes (N : Finset ℕ) (T : ℕ → Finset FouvrySmallFactorRow) :
    Finset ℕ :=
  N.biUnion fun n => (fouvrySmallFactorCoprimeRows T n).biUnion fun z =>
    z.u.primeFactors ∪ (n*z.s).primeFactors
private def fouvrySmallFactorColorRows (T : ℕ → Finset FouvrySmallFactorRow) (C : Finset ℕ)
    (n : ℕ) : Finset FouvrySmallFactorRow :=
  (fouvrySmallFactorCoprimeRows T n).filter fun z =>
    z.u.primeFactors ⊆ C ∧ Disjoint (n*z.s).primeFactors C
private def fouvrySmallFactorColorWeight (weight : ℕ → FouvrySmallFactorRow → ℂ) (n : ℕ)
    (z : FouvrySmallFactorRow) : ℂ :=
  (2 : ℂ)^(z.u.primeFactors.card+(n*z.s).primeFactors.card)*weight n z
theorem fouvrySmallFactor_colored_square (a : ℤ) (d b r : ℕ)
    (N : Finset ℕ) (T : ℕ → Finset FouvrySmallFactorRow)
    (weight : ℕ → FouvrySmallFactorRow → ℂ) (hr : 0 < r)
    (hN : ∀ n ∈ N, 0 < n)
    (hRows : ∀ n ∈ N, ∀ z ∈ T n, 0 < z.u ∧ 0 < z.s) :
    let P := fouvrySmallFactorColorPrimes N T
    let J (C : Finset ℕ) := (N.sigma
      (fun n => fouvrySmallFactorColorRows T C n ×ˢ fouvrySmallFactorColorRows T C n)).image
        fouvrySmallFactorPair
    let key (z : FouvrySmallFactorTerm) := (z.1.products,fouvrySmallFactorFrequency a d z)
    let w (z : FouvrySmallFactorTerm) :=
      fouvrySmallFactorColorWeight weight z.1.n ⟨z.1.u,z.1.s,z.2.1⟩ *
        star (fouvrySmallFactorColorWeight weight z.1.n ⟨z.1.v,z.1.t,z.2.2⟩)
    (P.powerset.card : ℝ)*(∑ n ∈ N, ‖∑ z ∈ T n,
      if (b*z.u).Coprime ((n*r)*z.s) then
        weight n z*fourier 1 (z.phase a d b (n*r) n) else 0‖^2) ≤
      ∑ C ∈ P.powerset, (∑ k ∈ (J C).image key,
        fouvrySmallFactorCoefficient a d (J C) w k*
          fouvrySmallFactorProductPhase b r k).re := by
  intro P J key w
  let g (n : ℕ) (z : FouvrySmallFactorRow) : ℂ :=
    if (b*z.u).Coprime ((n*r)*z.s) then
      weight n z*fourier 1 (z.phase a d b (n*r) n) else 0
  let A (z : FouvrySmallFactorRow) := z.u.primeFactors
  let B (n : ℕ) (z : FouvrySmallFactorRow) := (n*z.s).primeFactors
  let gC (n : ℕ) (z : FouvrySmallFactorRow) : ℂ :=
    if (b*z.u).Coprime ((n*r)*z.s) then
      fouvrySmallFactorColorWeight weight n z*fourier 1 (z.phase a d b (n*r) n) else 0
  have hRows' (n : ℕ) (hn : n ∈ N) (z : FouvrySmallFactorRow)
      (hz : z ∈ fouvrySmallFactorCoprimeRows T n) :
      A z ⊆ P ∧ B n z ⊆ P ∧ Disjoint (A z) (B n z) := by
    obtain ⟨hT,hCo⟩ := mem_filter.mp hz
    have hp := hRows n hn z hT
    have hAll : A z ∪ B n z ⊆ P := fun p hp' =>
      mem_biUnion.mpr ⟨n,hn,mem_biUnion.mpr ⟨z,hz,hp'⟩⟩
    exact ⟨subset_union_left.trans hAll,subset_union_right.trans hAll,
      (Nat.disjoint_primeFactors hp.1.ne' (Nat.mul_pos (hN n hn) hp.2).ne').mpr hCo⟩
  have hOriginal (n : ℕ) : (∑ z ∈ T n, g n z) =
      ∑ z ∈ fouvrySmallFactorCoprimeRows T n, g n z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz hz'
    unfold g
    refine if_neg fun hCo => hz' (mem_filter.mpr ⟨hz,?_⟩)
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hCo ⊢
    tauto
  have hCompensated (n : ℕ) (C : Finset ℕ) :
      (∑ z ∈ fouvrySmallFactorCoprimeRows T n,
        if A z ⊆ C ∧ Disjoint (B n z) C then
          (2 : ℂ)^((A z).card+(B n z).card)*g n z else 0) =
      ∑ z ∈ fouvrySmallFactorColorRows T C n, gC n z := by
    rw [fouvrySmallFactorColorRows,sum_filter]
    apply sum_congr rfl
    intro z _
    change (if A z ⊆ C ∧ Disjoint (B n z) C then _ else 0) =
      if A z ⊆ C ∧ Disjoint (B n z) C then _ else 0
    congr 1
    unfold g gC fouvrySmallFactorColorWeight A B
    split_ifs <;> simp only [mul_assoc,mul_zero]
  have hEnergy (n : ℕ) (hn : n ∈ N) :
      (P.powerset.card : ℝ)*‖∑ z ∈ T n, g n z‖^2 ≤
        ∑ C ∈ P.powerset, ‖∑ z ∈ fouvrySmallFactorColorRows T C n, gC n z‖^2 := by
    have h := H1.ShortC2.coloring_energy_le P (fouvrySmallFactorCoprimeRows T n) A (B n)
      (g n) (fun z hz => (hRows' n hn z hz).1) (fun z hz => (hRows' n hn z hz).2.1)
      (fun z hz => (hRows' n hn z hz).2.2)
    simpa only [← hOriginal n,hCompensated] using h
  have hCross (C : Finset ℕ) (n : ℕ) (hn : n ∈ N) :
      ∀ u ∈ fouvrySmallFactorColorRows T C n,
        ∀ v ∈ fouvrySmallFactorColorRows T C n, u.u.Coprime v.s := by
    intro u hu v hv
    obtain ⟨hu,huC,_⟩ := mem_filter.mp hu
    obtain ⟨hv,_,hvC⟩ := mem_filter.mp hv
    have hu' := hRows n hn u (mem_filter.mp hu).1
    have hv' := hRows n hn v (mem_filter.mp hv).1
    have hDis : Disjoint u.u.primeFactors (n*v.s).primeFactors :=
      disjoint_left.mpr fun _ hp hp' => disjoint_left.mp hvC hp' (huC hp)
    have hCo := (Nat.disjoint_primeFactors hu'.1.ne' (Nat.mul_pos (hN n hn) hv'.2).ne').mp hDis
    exact (Nat.coprime_mul_iff_right.mp hCo).2
  change (P.powerset.card : ℝ)*(∑ n ∈ N, ‖∑ z ∈ T n, g n z‖^2) ≤ _
  rw [mul_sum]
  refine (sum_le_sum hEnergy).trans_eq ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  exact fouvrySmallFactor_grouped_square a d b r N
    (fouvrySmallFactorColorRows T C) (fouvrySmallFactorColorWeight weight) hr hN
    (fun n hn z hz => (hRows n hn z (mem_filter.mp (mem_filter.mp hz).1).1).2)
    (hCross C)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorUncolored -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ContDiff FourierTransform
namespace H1LowTail
variable {d U : ℕ} {P S : Finset ℕ} {H : Finset ℤ} {T : ℕ → Finset FouvrySmallFactorRow}
theorem FouvrySmallFactorRowBox.color (hB : FouvrySmallFactorRowBox d U P S H T)
    (L : Finset ℕ) : FouvrySmallFactorRowBox d U P S H (fouvrySmallFactorColorRows T L) ∧
    ∀ n ∈ P, ∀ u ∈ fouvrySmallFactorColorRows T L n,
      ∀ v ∈ fouvrySmallFactorColorRows T L n, u.u.Coprime v.s := by
  have hmem {n z} (hz : z ∈ fouvrySmallFactorColorRows T L n) : z ∈ T n :=
    (mem_filter.mp (mem_filter.mp hz).1).1
  refine ⟨⟨hB.cap,hB.d_le,hB.p_bounds,hB.s_bounds,hB.h_bounds,
    fun n hn z hz => hB.mem n hn z (hmem hz),fun n hn z hz => hB.prim n hn z (hmem hz)⟩,?_⟩
  intro n hn u hu v hv
  have hu₀ := (hB.p_bounds _ (hB.mem n hn u (hmem hu)).1).1
  have hv₀ := (hB.s_bounds _ (hB.mem n hn v (hmem hv)).2.1).1
  have hdis : Disjoint u.u.primeFactors (n*v.s).primeFactors :=
    disjoint_left.mpr fun _ hp hp' =>
      disjoint_left.mp (mem_filter.mp hv).2.2 hp' ((mem_filter.mp hu).2.1 hp)
  have hc := (Nat.disjoint_primeFactors hu₀.ne'
    (Nat.mul_pos (hB.p_bounds n hn).1 hv₀).ne').mp hdis
  exact (Nat.coprime_mul_iff_right.mp hc).2
theorem FouvrySmallFactorRowBox.colorWeight (hB : FouvrySmallFactorRowBox d U P S H T)
    (weight : ℕ → FouvrySmallFactorRow → ℂ) {W : ℝ}
    (hw : ∀ n ∈ P, ∀ z ∈ T n, ‖weight n z‖ ≤ W) :
    ∀ n ∈ P, ∀ z ∈ T n, ‖fouvrySmallFactorColorWeight weight n z‖ ≤
      (fouvrySmallFactorDivisorCap U:ℝ)^2*W := by
  have hpow {m : ℕ} (hm : m ≠ 0) (hmU : m ≤ U^2) :
      (2:ℝ)^m.primeFactors.card ≤ (fouvrySmallFactorDivisorCap U:ℝ) := by
    have hτ : (2:ℕ)^m.primeFactors.card ≤ m.divisors.card := by
      rw [Nat.card_divisors hm,← prod_const]
      apply prod_le_prod'
      intro p hp
      have hpos : 0 < m.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
          simpa only [Nat.support_factorization] using hp))
      omega
    have h26 : U^2 ≤ U^6 := Nat.pow_le_pow_right hB.cap (by decide)
    have hc := hτ.trans (le_fouvrySmallFactorDivisorCap
      (U := U) (hmU.trans (by omega)))
    exact_mod_cast hc
  intro n hn z hz
  obtain ⟨hu,hs,_⟩ := hB.mem n hn z hz
  obtain ⟨hu₀,huU⟩ := hB.p_bounds _ hu
  obtain ⟨hn₀,hnU⟩ := hB.p_bounds _ hn
  obtain ⟨hs₀,hsU⟩ := hB.s_bounds _ hs
  rw [fouvrySmallFactorColorWeight,norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num,pow_add,pow_two]
  exact mul_le_mul (mul_le_mul
    (hpow hu₀.ne' (huU.trans (le_self_pow₀ hB.cap (by decide : (2:ℕ) ≠ 0))))
    (hpow (Nat.mul_pos hn₀ hs₀).ne' (by rw [pow_two]; exact Nat.mul_le_mul hnU hsU))
    (by positivity) (Nat.cast_nonneg _)) (hw n hn z hz) (norm_nonneg _) (by positivity)
private def fouvrySmallFactorFixedSquare (a : ℤ) (d b r : ℕ) (P : Finset ℕ)
    (T : ℕ → Finset FouvrySmallFactorRow) (weight : ℕ → FouvrySmallFactorRow → ℂ) : ℝ :=
  ∑ n ∈ P, ‖∑ z ∈ T n,
    if (b*z.u).Coprime ((n*r)*z.s) then
      weight n z*fourier 1 (z.phase a d b (n*r) n) else 0‖^2
theorem FouvrySmallFactorRowBox.fixedColor (hB : FouvrySmallFactorRowBox d U P S H T)
    (weight : ℕ → FouvrySmallFactorRow → ℂ) (a : ℤ) (b r : ℕ) (hr : 0 < r) :
    let colors := (fouvrySmallFactorColorPrimes P T).powerset
    (colors.card:ℝ) * fouvrySmallFactorFixedSquare a d b r P T weight ≤
      ∑ L ∈ colors, fouvrySmallFactorFixedSquare a d b r P
        (fouvrySmallFactorColorRows T L) (fouvrySmallFactorColorWeight weight) := by
  intro colors
  have hP := fun n hn => (hB.p_bounds n hn).1
  have hrows (n) (hn : n ∈ P) (z) (hz : z ∈ T n) : 0 < z.u ∧ 0 < z.s :=
    ⟨(hB.p_bounds _ (hB.mem n hn z hz).1).1,(hB.s_bounds _ (hB.mem n hn z hz).2.1).1⟩
  refine (fouvrySmallFactor_colored_square a d b r P T weight hr hP hrows).trans_eq ?_
  apply sum_congr rfl
  intro L hL
  exact (fouvrySmallFactor_grouped_square a d b r P (fouvrySmallFactorColorRows T L)
    (fouvrySmallFactorColorWeight weight) hr hP
    (fun n hn z hz => (hrows n hn z (mem_filter.mp (mem_filter.mp hz).1).1).2)
    (hB.color L).2).symm
theorem FouvrySmallFactorRowBox.smoothColor (hB : FouvrySmallFactorRowBox d U P S H T)
    (weight : ℕ → FouvrySmallFactorRow → ℂ) (a : ℤ) (d₀ l b : ℕ) (w : ℝ → ℝ) (C D : ℝ)
    (hl : 0 < l) (hw₀ : ∀ r ∈ Icc l b, 0 ≤ w ((r:ℝ)/C)) :
    let colors := (fouvrySmallFactorColorPrimes P T).powerset
    (colors.card:ℝ)*fouvrySmallFactorSecondSquare a d d₀ l b w C D P T weight ≤
      ∑ L ∈ colors, fouvrySmallFactorSecondSquare a d d₀ l b w C D P
        (fouvrySmallFactorColorRows T L) (fouvrySmallFactorColorWeight weight) := by
  intro colors
  let G (r k : ℕ) := fouvrySmallFactorFixedSquare a d (d₀*k) r P T weight
  let F (r k : ℕ) (L : Finset ℕ) := fouvrySmallFactorFixedSquare a d (d₀*k) r P
    (fouvrySmallFactorColorRows T L) (fouvrySmallFactorColorWeight weight)
  let W (r k : ℕ) := w ((r:ℝ)/C)*scaledDyadicCutoff D k
  calc
    _ = ∑ r ∈ Icc l b, ∑ k ∈ dyadicCutoffNatSupport D,
        W r k*((colors.card:ℝ)*G r k) := by
      rw [fouvrySmallFactorSecondSquare,mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun k _ => by
        dsimp only [W,G,fouvrySmallFactorFixedSquare]
        ring
    _ ≤ ∑ r ∈ Icc l b, ∑ k ∈ dyadicCutoffNatSupport D, W r k*∑ L ∈ colors, F r k L :=
      sum_le_sum fun r hr => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (hB.fixedColor weight a (d₀*k) r (hl.trans_le (mem_Icc.mp hr).1))
        (mul_nonneg (hw₀ r hr) (scaledDyadicCutoff_nonneg _ _))
    _ = _ := by
      simp only [fouvrySmallFactorSecondSquare,mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      exact sum_congr rfl fun L _ => by
        dsimp only [W,F,fouvrySmallFactorFixedSquare]
        rw [mul_assoc,mul_sum,mul_sum]
section
theorem fouvrySmallFactorSecondSquare_le (hEst : FixedSmoothInputs) {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    let w : ℝ → ℝ := dyadicCutoff
    ∃ V ≥ 0, ∃ Λ₀ > (0:ℝ), ∀ {a : ℤ} (ha : a ≠ 0) {d d₀ U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
      {x N Q R E F C D : ℝ} {l b J : ℕ} (hwin : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
      (hsm : FouvrySmallFactorSmoothing w x N Q R E C D l b J)
      (hw₀ : ∀ r ∈ Icc l b, 0 ≤ w ((r:ℝ)/C))
      (T : ℕ → Finset FouvrySmallFactorRow) (hB : FouvrySmallFactorRowBox d U P S H T)
      (weight : ℕ → FouvrySmallFactorRow → ℂ) {W : ℝ} (hW : 0 ≤ W)
      (hweight : ∀ n ∈ P, ∀ z ∈ T n, ‖weight n z‖ ≤ W),
      fouvrySmallFactorSecondSquare a d d₀ l b w C D P T weight ≤
        fouvrySmallFactorSquareMajorant P S H U l b J A x N Q R E F C D ε V Λ₀
          ((fouvrySmallFactorDivisorCap U:ℝ)^2*W) := by
  intro w
  obtain ⟨V,hV,Λ₀,hΛ,hcross⟩ := fouvrySmallFactorSecondSquare_cross_le hEst hε A
  refine ⟨V,hV,Λ₀,hΛ,?_⟩
  intro a ha d d₀ U P S H x N Q R E F C D l b J hwin hsm hw₀ T hB weight W hW hweight
  let colors := (fouvrySmallFactorColorPrimes P T).powerset
  let bound := fouvrySmallFactorSquareMajorant P S H U l b J A x N Q R E F C D ε V Λ₀
    ((fouvrySmallFactorDivisorCap U:ℝ)^2*W)
  have hcol : 0 < (colors.card:ℝ) := by
    dsimp only [colors]
    rw [card_powerset]
    positivity
  refine (mul_le_mul_iff_right₀ hcol).mp ((hB.smoothColor weight a d₀ l b w C D hsm.hl hw₀).trans ?_)
  have hSum : (colors.card : ℝ) * bound = ∑ _ ∈ colors, bound := by
    rw [sum_const, nsmul_eq_mul]
  rw [hSum]
  apply sum_le_sum
  intro L hL
  obtain ⟨hBL,hCL⟩ := hB.color L
  exact hcross ha hwin hsm _ hBL hCL (fouvrySmallFactorColorWeight weight)
    (mul_nonneg (sq_nonneg _) hW) (fun n hn z hz =>
      hB.colorWeight weight hweight n hn z (mem_filter.mp (mem_filter.mp hz).1).1)
end
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSmoothing -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff FourierTransform
namespace H1LowTail
private def fouvrySmallFactorLeft (C : ℝ) := ⌈C/2⌉₊
private def fouvrySmallFactorRight (C : ℝ) := ⌊3*C⌋₊
private def fouvrySmallFactorDualCut (N R E : ℝ) := ⌊E*(N*R)/2⌋₊
private structure FouvrySmallFactorAxes (x Q R E F C D : ℝ) : Prop where
  hC : 1 ≤ C
  hD : 1 ≤ D
  hCQ : Q/F ≤ C
  hCQ' : C ≤ F*Q
  hDQR : Q*R/F ≤ D
  hDQR' : D ≤ F*(Q*R)
  hSaveX : 256*E^6 ≤ x
  hSaveQ : E^5*Q^2 ≤ x
theorem fouvrySmallFactor_dyadic_support (u : ℝ) (hu : u ∉ Set.Icc (1/2:ℝ) 3) :
    dyadicCutoff u = 0 := by
  by_contra h
  exact hu (dyadicCutoff_tsupport_subset (subset_closure
    (show u ∈ Function.support dyadicCutoff from h)))
theorem fouvrySmallFactor_endpoints {C : ℝ} (hC : 1 ≤ C) :
    let l := fouvrySmallFactorLeft C
    let b := fouvrySmallFactorRight C
    0 < l ∧ l ≤ b ∧ C/2 ≤ (l:ℝ) ∧ (b:ℝ) ≤ 3*C ∧ (b:ℝ)/l ≤ 6 := by
  intro l b
  have hC₀ := zero_lt_one.trans_le hC
  have hleft : C/2 ≤ (l:ℝ) := Nat.le_ceil _
  have hright : (b:ℝ) ≤ 3*C := Nat.floor_le (by positivity)
  have hl₀ : 0 < (l:ℝ) := lt_of_lt_of_le (by positivity) hleft
  refine ⟨Nat.cast_pos.mp hl₀,Nat.le_floor ?_,hleft,hright,(div_le_iff₀ hl₀).mpr ?_⟩
  · have hlt : (l:ℝ) < C/2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt,hC]
  · linarith only [hleft,hright]
namespace FouvrySmallFactorWindow
variable {a : ℤ} {d d₀ U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
  {x N Q R E F C D : ℝ}
theorem dual (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F) :
    let J := fouvrySmallFactorDualCut N R E
    0 < J ∧ 2*(J:ℝ) ≤ E*(N*R) ∧ E*(N*R)/4 ≤ (J:ℝ) := by
  intro J
  have hE := hw.one_le_E
  have hN := hw.hN
  have hR := hw.hR
  have hmin : 1 ≤ E*(N*R)/2 := by
    have h₁ := le_mul_of_one_le_right (zero_le_one.trans hN) hR
    have h₂ := le_mul_of_one_le_left (show 0 ≤ N*R by positivity) hE
    linarith only [hE,hw.hEN,h₁,h₂]
  have hJ : 1 ≤ J := Nat.le_floor (by simpa only [Nat.cast_one] using hmin)
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hupper : (J:ℝ) ≤ E*(N*R)/2 := Nat.floor_le (zero_le_one.trans hmin)
  have hlower : E*(N*R)/2 < (J:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨hJ,by linarith only [hupper],by linarith only [hj,hlower]⟩
theorem smoothing (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hax : FouvrySmallFactorAxes x Q R E F C D) :
    FouvrySmallFactorSmoothing dyadicCutoff x N Q R E C D (fouvrySmallFactorLeft C)
      (fouvrySmallFactorRight C) (fouvrySmallFactorDualCut N R E) := by
  have hQ := hw.hQ
  have hR := hw.hR
  have hF := hw.hF
  have hFE : F ≤ E := (le_self_pow₀ hF (by decide : (6:ℕ) ≠ 0)).trans hw.hFE
  obtain ⟨hl,hlb,_⟩ := fouvrySmallFactor_endpoints hax.hC
  refine ⟨hax.hC,hax.hD,
    (div_le_div_of_nonneg_left (zero_le_one.trans hQ) (zero_lt_one.trans_le hF) hFE).trans hax.hCQ,
    hax.hCQ'.trans (mul_le_mul_of_nonneg_right hFE (zero_le_one.trans hQ)),
    hax.hDQR'.trans (mul_le_mul_of_nonneg_right hFE (by positivity)),
    hax.hSaveX,hax.hSaveQ,hw.dual.1,hw.dual.2.1,hl,hlb,?_,?_⟩
  · intro r hr
    rw [abs_of_nonneg (dyadicCutoff_nonneg _)]
    exact dyadicCutoff_le_one _
  · intro r hr hout
    by_contra hne
    have hh := scaledDyadicCutoff_mem_Icc_of_ne_zero (zero_lt_one.trans_le hax.hC)
      (x := (r:ℝ)) hne
    exact hout (mem_Icc.mpr ⟨Nat.ceil_le.mpr hh.1,Nat.le_floor hh.2⟩)
theorem decay (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hax : FouvrySmallFactorAxes x Q R E F C D) :
    let J := fouvrySmallFactorDualCut N R E
    let b := fouvrySmallFactorRight C
    F/12 ≤ (D/((b:ℝ)*(F^3*(N*R^2))))*(J:ℝ) := by
  intro J b
  have hF := hw.hF
  have hN := hw.hN
  have hQ := hw.hQ
  have hR := hw.hR
  have hE := hw.one_le_E
  have hD := hax.hD
  obtain ⟨hl,hlb,_,hb,_⟩ := fouvrySmallFactor_endpoints hax.hC
  have hb₀ : 0 < (b:ℝ) := Nat.cast_pos.mpr (hl.trans_le hlb)
  have hb' : (b:ℝ) ≤ 3*(F*Q) := hb.trans (mul_le_mul_of_nonneg_left hax.hCQ' (by norm_num))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ F/12*(3*(F*Q)*(F^3*(N*R^2))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hb' (by positivity)) (by positivity)
    _ = Q*R/F*(F^6*(N*R)/4) := by
      have hF₀ := zero_lt_one.trans_le hF
      field_simp
      ring
    _ ≤ Q*R/F*(E*(N*R)/4) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw.hFE (by positivity))
        (by norm_num)) (by positivity)
    _ ≤ _ := mul_le_mul hax.hDQR hw.dual.2.2 (by positivity) (by positivity)
theorem errorCap (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hax : FouvrySmallFactorAxes x Q R E F C D) {Λ₀ : ℝ} (hΛ : 0 ≤ Λ₀) (A K : ℕ)
    (hcut : 9*F^5*N*Q*R ≤ (1+F/12)^A) :
    let J := fouvrySmallFactorDualCut N R E
    let l := fouvrySmallFactorLeft C
    let b := fouvrySmallFactorRight C
    fouvrySmallFactorErrorCap b l J A K D Λ₀ (F^3*(N*R^2)) ≤
      (Λ₀+6*‖(𝓕 dyadicCutoffSchwartz) 0‖*F*K)*(Q*R) := by
  intro J l b
  have hF := hw.hF
  have hN := hw.hN
  have hQ := hw.hQ
  have hR := hw.hR
  have hD := hax.hD
  obtain ⟨hl,hlb,_,hb,hratio⟩ := fouvrySmallFactor_endpoints hax.hC
  have hb' : (b:ℝ) ≤ 3*(F*Q) := hb.trans (mul_le_mul_of_nonneg_left hax.hCQ' (by norm_num))
  let Z := 1+(D/((b:ℝ)*(F^3*(N*R^2))))*(J:ℝ)
  have hden : 9*F^5*N*Q*R ≤ Z^A := hcut.trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (hw.decay hax) 1) A)
  have hZ : 0 < Z^A := lt_of_lt_of_le (by positivity) hden
  unfold fouvrySmallFactorErrorCap
  rw [add_mul]
  apply add_le_add
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hZ).mpr
    calc
      _ ≤ 3*(F*Q)*(Λ₀*(3*(F*Q)*(F^3*(N*R^2)))) := mul_le_mul hb'
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' (by positivity)) hΛ)
        (by positivity) (by positivity)
      _ = Λ₀*(Q*R)*(9*F^5*N*Q*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  · rw [norm_mul,Complex.norm_of_nonneg (zero_le_one.trans hD)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right hax.hDQR' (norm_nonneg _)) hratio
      (by positivity) (by positivity)) (Nat.cast_nonneg K)).trans_eq ?_
    ring
end FouvrySmallFactorWindow
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorRawSquare -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical ContDiff FourierTransform
namespace H1LowTail
private def fouvrySmallFactorRawMajorant (P S : Finset ℕ) (H : Finset ℤ) (U : ℕ)
    (x N Q R E F C ε V Λ₀ W : ℝ) : ℝ :=
  let M := fouvrySmallFactorDetCut x N Q R E
  let J := fouvrySmallFactorDualCut N R E
  let B := U^6
  let K := fouvrySmallFactorDivisorCap U
  W^2*(15*F^2*Q^2*R)*((P.card^2*S.card*H.card*K^2:ℕ):ℝ) +
    (((Nat.log 2 B+1:ℕ):ℝ)^2 * (V * fouvrySmallFactorBoxCost N Q R E C K ε B B M J *
      sqrt (fouvrySmallFactorEnergyBound P S H K W)) +
      (fouvrySmallFactorPairCount P S H:ℝ)*W^2 *
        ((Λ₀+6*‖(𝓕 dyadicCutoffSchwartz) 0‖*F*K)*(Q*R)))
theorem FouvrySmallFactorWindow.rawMajorant {a : ℤ} {d d₀ U : ℕ}
    {P S : Finset ℕ} {H : Finset ℤ} {x N Q R E F C D : ℝ}
    (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hax : FouvrySmallFactorAxes x Q R E F C D) {Λ₀ : ℝ} (hΛ : 0 ≤ Λ₀)
    (ε V W : ℝ) (A : ℕ) (hcut : 9*F^5*N*Q*R ≤ (1+F/12)^A) :
    fouvrySmallFactorSquareMajorant P S H U (fouvrySmallFactorLeft C)
      (fouvrySmallFactorRight C) (fouvrySmallFactorDualCut N R E) A x N Q R E F C D ε V Λ₀ W ≤
      fouvrySmallFactorRawMajorant P S H U x N Q R E F C ε V Λ₀ W := by
  have hD := hax.hD
  have hF := hw.hF
  have hQ := hw.hQ
  have hR := hw.hR
  have hb := (fouvrySmallFactor_endpoints hax.hC).2.2.2.1
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hax.hCQ' (by norm_num : (0:ℝ) ≤ 3))
  have hdiag : (fouvrySmallFactorRight C:ℝ)*(5*D) ≤ 15*F^2*Q^2*R :=
    (mul_le_mul hb' (mul_le_mul_of_nonneg_left hax.hDQR' (by norm_num : (0:ℝ) ≤ 5))
      (by positivity) (by positivity)).trans_eq (by ring)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiag (sq_nonneg W))
    (Nat.cast_nonneg _)) (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hw.errorCap hax hΛ A _ hcut) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg W))))
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorMassBudget -/
section
noncomputable section
open Finset Real
namespace H1LowTail
private def fouvrySmallFactorLength (x N Q R : ℝ) := N*Q^2*R^2/x
theorem one_le_fouvrySmallFactorDivisorCap {U : ℕ} (hU : 1 ≤ U) :
    (1:ℝ) ≤ (fouvrySmallFactorDivisorCap U:ℝ) := by
  have h6 : 1 ≤ U^6 := one_le_pow₀ hU
  have h := le_fouvrySmallFactorDivisorCap (U := U) (n := 1) (by omega)
  have h' : 1 ≤ fouvrySmallFactorDivisorCap U := by simpa using h
  exact_mod_cast h'
theorem fouvrySmallFactor_nonzero_card {H : Finset ℤ} {Y : ℝ}
    (hY : 0 ≤ Y) (h0 : 0 ∉ H) (hh : ∀ h ∈ H, |(h:ℝ)| ≤ Y) : (H.card:ℝ) ≤ 2*Y := by
  let M := ⌊Y⌋₊
  let S := Icc (-(M:ℤ)) (M:ℤ)
  have hsub : H ⊆ S.erase 0 := by
    intro h hmem
    have habs : (h.natAbs:ℝ) = |(h:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    have hle : h.natAbs ≤ M := Nat.le_floor (habs.trans_le (hh h hmem))
    have hm : |h| ≤ (M:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hle
    exact mem_erase.mpr ⟨fun he => h0 (he ▸ hmem),mem_Icc.mpr (abs_le.mp hm)⟩
  have hcard : (S.erase 0).card = 2*M := by
    have hmem : (0:ℤ) ∈ S := mem_Icc.mpr ⟨by omega,by omega⟩
    rw [card_erase_of_mem hmem,show S = Icc (-(M:ℤ)) (M:ℤ) from rfl,Int.card_Icc]
    omega
  have hcast : (H.card:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast (card_le_card hsub).trans_eq hcard
  exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hY) (by norm_num))
private theorem smallFactorPositive_card {P : Finset ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hP : ∀ n ∈ P, 0 < n ∧ (n:ℝ) ≤ Y) : (P.card:ℝ) ≤ Y := by
  have hs : P ⊆ Icc 1 ⌊Y⌋₊ := fun n hn => mem_Icc.mpr ⟨(hP n hn).1,Nat.le_floor (hP n hn).2⟩
  have hc : P.card ≤ ⌊Y⌋₊ := (card_le_card hs).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hY)
namespace FouvrySmallFactorWindow
variable {a : ℤ} {d d₀ U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
  {x N Q R E F : ℝ} {T : ℕ → Finset FouvrySmallFactorRow}
theorem length (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F) :
    0 ≤ fouvrySmallFactorLength x N Q R ∧ fouvrySmallFactorLength x N Q R ≤ N*R := by
  have hx := hw.hx
  have hN := hw.hN
  have hQ := hw.hQ
  have hR := hw.hR
  have hE := hw.one_le_E
  unfold fouvrySmallFactorLength
  refine ⟨by positivity,(div_le_iff₀ hx).mpr ?_⟩
  have hQR : Q^2*R ≤ x := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hE : (1:ℝ) ≤ E^2))
    (zero_le_one.trans hR)).trans hw.hDiag
  calc
    _ = N*R*(Q^2*R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hQR (by positivity)
theorem cards (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hB : FouvrySmallFactorRowBox d U P S H T) (h0 : 0 ∉ H) :
    (P.card:ℝ) ≤ F*N ∧ (S.card:ℝ) ≤ F*R ∧
    (H.card:ℝ) ≤ 2*(F*fouvrySmallFactorLength x N Q R) := by
  have hN := hw.hN
  have hR := hw.hR
  have hF := hw.hF
  exact ⟨smallFactorPositive_card (by positivity)
      (fun n hn => ⟨(hB.p_bounds _ hn).1,(hw.hP n hn).2⟩),
    smallFactorPositive_card (by positivity)
      (fun s hs => ⟨(hB.s_bounds _ hs).1,(hw.hS s hs).2⟩),
    fouvrySmallFactor_nonzero_card (mul_nonneg (zero_le_one.trans hF) hw.length.1) h0 hw.hH⟩
theorem counts (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hB : FouvrySmallFactorRowBox d U P S H T) (h0 : 0 ∉ H) :
    let Z := fouvrySmallFactorLength x N Q R
    let K := fouvrySmallFactorDivisorCap U
    ((P.card^2*S.card*H.card*K^2:ℕ):ℝ) ≤ 2*F^4*(K:ℝ)^2*(Z*N^2*R) ∧
    (fouvrySmallFactorPairCount P S H:ℝ) ≤ 4*F^7*(Z^2*N^3*R^2) ∧
    (P.card:ℝ)^2*S.card*(H.card:ℝ)^3*(K:ℝ)^2 ≤
      8*F^6*(K:ℝ)^2*(Z^2*N^3*R^2) := by
  intro Z K
  obtain ⟨hp,hs,hh⟩ := hw.cards hB h0
  have hz : 0 ≤ Z := hw.length.1
  have hF := hw.hF
  have hN := hw.hN
  have hR := hw.hR
  refine ⟨?_,?_,?_⟩
  · push_cast
    calc
      _ ≤ (F*N)^2*(F*R)*(2*(F*Z))*(K:ℝ)^2 := by gcongr
      _ = _ := by ring
  · unfold fouvrySmallFactorPairCount
    push_cast
    calc
      _ ≤ (F*N)^3*(F*R)^2*(2*(F*Z))^2 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (F*N)^2*(F*R)*(2*(F*Z))^3*(K:ℝ)^2 := by gcongr
      _ = (8*F^6*(K:ℝ)^2*(Z^2*N^2*R))*Z := by ring
      _ ≤ (8*F^6*(K:ℝ)^2*(Z^2*N^2*R))*(N*R) :=
        mul_le_mul_of_nonneg_left hw.length.2 (by positivity)
      _ = _ := by ring
theorem sqrt_energy (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hB : FouvrySmallFactorRowBox d U P S H T) (h0 : 0 ∉ H) (W : ℝ) :
    let Z := fouvrySmallFactorLength x N Q R
    let K := fouvrySmallFactorDivisorCap U
    sqrt (fouvrySmallFactorEnergyBound P S H K W) ≤
      4*(K:ℝ)^3*F^4*W^2*(Z*N^(3/2:ℝ)*R) := by
  intro Z K
  obtain ⟨_,hp,hc⟩ := hw.counts hB h0
  have hz : 0 ≤ Z := hw.length.1
  have hK : (1:ℝ) ≤ K := one_le_fouvrySmallFactorDivisorCap hB.cap
  have hF := hw.hF
  have hN := hw.hN
  have hR := hw.hR
  let Y := Z^2*N^3*R^2
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hsum : (fouvrySmallFactorPairCount P S H:ℝ) +
      (P.card:ℝ)^2*S.card*(H.card:ℝ)^3*(K:ℝ)^2 ≤ 12*F^7*(K:ℝ)^2*Y := by
    refine (add_le_add hp hc).trans ?_
    calc
      _ ≤ 4*F^7*(K:ℝ)^2*Y+8*F^7*(K:ℝ)^2*Y := by
        exact add_le_add (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK)) hY)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF (by decide : 6 ≤ 7)) (by norm_num))
              (sq_nonneg _)) hY)
      _ = _ := by ring
  have hN32 : (N^(3/2:ℝ))^2 = N^3 := by
    rw [← rpow_mul_natCast (zero_le_one.trans hN)]
    norm_num
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  unfold fouvrySmallFactorEnergyBound
  refine (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) (sq_nonneg _))).trans ?_
  calc
    _ = 12*(K:ℝ)^5*F^7*(W^2)^2*Y := by ring
    _ ≤ 16*(K:ℝ)^6*F^8*(W^2)^2*Y := by
      gcongr <;> norm_num
    _ = _ := by
      dsimp only [Y]
      rw [mul_pow (4*(K:ℝ)^3*F^4*W^2),mul_pow (Z*N^(3/2:ℝ)),mul_pow Z,hN32]
      ring
end FouvrySmallFactorWindow
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSquareBudget -/
section
noncomputable section
open Real
namespace H1LowTail
theorem fouvrySmallFactor_secondSquare_normalize {x N Q R : ℝ}
    (hx : 0 < x) (hN : 0 < N) (hQ : 0 < Q) (hR : 0 < R) :
    let H := N*Q^2*R^2/x
    let B := N^3*Q^2*R^3
    let E := (N^2*R)^(1/64:ℝ)
    let diag := Q^2*R*H*N^2*R
    let zero := Q*R*H^2*N^3*R^2
    let spectral := H*N^(3/2:ℝ)*R*(N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*E)
    diag+zero+spectral =
      B*(Q^2*R/x+(N*Q^(3/2:ℝ)*R^2/x)^2+
        N^(5/2:ℝ)*Q*R^(5/2:ℝ)/x+N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*E/x) := by
  intro H B E diag zero spectral
  have hsqrt (u : ℝ) (hu : 0 < u) : u^(3/2:ℝ) = u*sqrt u := by
    calc
      _ = u^(1+(1/2):ℝ) := by norm_num
      _ = u*sqrt u := by rw [rpow_add hu,rpow_one,sqrt_eq_rpow]
  have hN₅ : N^(5/2:ℝ) = N^2*sqrt N := by
    rw [sqrt_eq_rpow,← rpow_natCast,← rpow_add hN]
    norm_num
  have hN₇ : N^(7/4:ℝ) = sqrt N*N^(5/4:ℝ) := by
    rw [sqrt_eq_rpow,← rpow_add hN]
    norm_num
  dsimp only [H,B,diag,zero,spectral]
  rw [hsqrt N hN,hsqrt Q hQ,hN₅,hN₇]
  ring_nf
  simp only [sq_sqrt hN.le,sq_sqrt hQ.le]
  ring
theorem fouvrySmallFactor_secondSquare_budget {x N Q R δ : ℝ}
    (hx : 1 ≤ x) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hDiag : Q^2*R ≤ x^(1-δ))
    (hReg : N^(5/2:ℝ)*Q*R^(5/2:ℝ) ≤ x^(1-δ))
    (hExc : N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ) ≤ x^(1-δ)) :
    let H := N*Q^2*R^2/x
    let B := N^3*Q^2*R^3
    let E := (N^2*R)^(1/64:ℝ)
    Q^2*R*H*N^2*R+Q*R*H^2*N^3*R^2+
      H*N^(3/2:ℝ)*R*(N^3*Q*R^(5/2:ℝ)+N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*E) ≤
        4*B*x^(-δ) := by
  intro H B E
  have hx₀ := zero_lt_one.trans_le hx
  have hN₀ := zero_lt_one.trans_le hN
  have hQ₀ := zero_lt_one.trans_le hQ
  have hR₀ := zero_lt_one.trans_le hR
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRatio (v : ℝ) (hv : v ≤ x^(1-δ)) : v/x ≤ x^(-δ) := by
    apply (div_le_iff₀ hx₀).2
    calc
      v ≤ x^(1-δ) := hv
      _ = x^(-δ)*x := by rw [show 1-δ = -δ+1 by ring,rpow_add hx₀,rpow_one]
  have hSmall : N*Q^(3/2:ℝ)*R^2 ≤ x^(1-δ) := by
    have hPow : N ≤ N^(5/4:ℝ) := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN (by norm_num : (1:ℝ) ≤ 5/4)
    have hE : 1 ≤ E := one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hR) (by norm_num)
    calc
      _ ≤ N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2 := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hE
      _ ≤ _ := hExc
  have hZ : (N*Q^(3/2:ℝ)*R^2/x)^2 ≤ x^(-δ) := by
    refine (pow_le_pow_left₀ (by positivity) (hRatio _ hSmall) 2).trans ?_
    rw [← rpow_mul_natCast hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx (by push_cast; linarith only [hδ])
  have hTotal : Q^2*R/x+(N*Q^(3/2:ℝ)*R^2/x)^2+
      N^(5/2:ℝ)*Q*R^(5/2:ℝ)/x+N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*E/x ≤ 4*x^(-δ) := by
    linarith only [hZ,hRatio _ hDiag,hRatio _ hReg,hRatio _ hExc]
  calc
    _ = _ := fouvrySmallFactor_secondSquare_normalize hx₀ hN₀ hQ₀ hR₀
    _ ≤ B*(4*x^(-δ)) := mul_le_mul_of_nonneg_left hTotal hB
    _ = _ := by ring
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorRawBudget -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform
namespace H1LowTail
private def fouvrySmallFactorSpectralSize (N Q R : ℝ) : ℝ :=
  N^3*Q*R^(5/2:ℝ) + N^(7/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)
private def fouvrySmallFactorLogWeight (B M J K : ℕ) (E C ε V : ℝ) : ℝ :=
  ((Nat.log 2 B+1:ℕ):ℝ)^2*(V*(((Nat.log 2 M+1:ℕ):ℝ)*(((Nat.log 2 J+1:ℕ):ℝ)*
    ((1+log (C^2*(B:ℝ)*B))^2 * E^3 * sqrt ((K:ℝ)*((B:ℝ)*J)^ε)))))
private def fouvrySmallFactorSquareLoss (U : ℕ) (x N Q R E F C ε V Λ₀ : ℝ) : ℝ :=
  let M := fouvrySmallFactorDetCut x N Q R E
  let J := fouvrySmallFactorDualCut N R E
  let K := fouvrySmallFactorDivisorCap U
  30*F^6*(K:ℝ)^2 + 4*F^7*(Λ₀+6*‖(𝓕 dyadicCutoffSchwartz) 0‖*F*K) +
    4*(K:ℝ)^3*F^4*fouvrySmallFactorLogWeight (U^6) M J K E C ε V
theorem fouvrySmallFactorLogWeight_nonneg (B M J K : ℕ) {E : ℝ} (hE : 1 ≤ E)
    (C ε : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    0 ≤ fouvrySmallFactorLogWeight B M J K E C ε V := by
  unfold fouvrySmallFactorLogWeight
  positivity
theorem fouvrySmallFactorSquareLoss_nonneg (U : ℕ) (x N Q R : ℝ) {E F : ℝ}
    (hE : 1 ≤ E) (hF : 1 ≤ F) (C ε : ℝ) {V Λ₀ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ₀) :
    0 ≤ fouvrySmallFactorSquareLoss U x N Q R E F C ε V Λ₀ := by
  unfold fouvrySmallFactorSquareLoss
  exact add_nonneg (by positivity) (mul_nonneg (by positivity)
    (fouvrySmallFactorLogWeight_nonneg _ _ _ _ hE C ε hV))
private theorem smallFactor_cost_factor (N Q R E C ε V Z : ℝ) (B M J K : ℕ) :
    ((Nat.log 2 B+1:ℕ):ℝ)^2*(V*fouvrySmallFactorBoxCost N Q R E C K ε B B M J*Z) =
      fouvrySmallFactorLogWeight B M J K E C ε V * fouvrySmallFactorSpectralSize N Q R * Z := by
  unfold fouvrySmallFactorBoxCost fouvrySmallFactorLogWeight fouvrySmallFactorSpectralSize
  ring
private theorem smallFactor_three_terms {c₁ c₂ c₃ q₁ q₂ q₃ : ℝ} (W : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃) :
    W^2*c₁*q₁ + (W^2*c₃*q₃ + W^2*c₂*q₂) ≤ W^2*(c₁+c₂+c₃)*(q₁+q₂+q₃) := by
  have hb {r s : ℝ} (hrs : r ≤ s) {q : ℝ} (hq : 0 ≤ q) : W^2*r*q ≤ W^2*s*q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (sq_nonneg _)) hq
  have h₁ : c₁ ≤ c₁+c₂+c₃ := by linarith only [hc₂,hc₃]
  have h₂ : c₂ ≤ c₁+c₂+c₃ := by linarith only [hc₁,hc₃]
  have h₃ : c₃ ≤ c₁+c₂+c₃ := by linarith only [hc₁,hc₂]
  exact (add_le_add (hb h₁ hq₁) (add_le_add (hb h₃ hq₃) (hb h₂ hq₂))).trans_eq (by ring)
theorem FouvrySmallFactorWindow.rawBudget {a : ℤ} {d d₀ U : ℕ}
    {P S : Finset ℕ} {H : Finset ℤ} {T : ℕ → Finset FouvrySmallFactorRow}
    {x N Q R E F : ℝ} (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hB : FouvrySmallFactorRowBox d U P S H T) (h0 : 0 ∉ H) (C ε : ℝ)
    {V Λ₀ δ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ₀) (W : ℝ) (hx : 1 ≤ x) (hδ : 0 ≤ δ)
    (hDiag : Q^2*R ≤ x^(1-δ))
    (hReg : N^(5/2:ℝ)*Q*R^(5/2:ℝ) ≤ x^(1-δ))
    (hExc : N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ) ≤ x^(1-δ)) :
    fouvrySmallFactorRawMajorant P S H U x N Q R E F C ε V Λ₀ W ≤
      W^2*fouvrySmallFactorSquareLoss U x N Q R E F C ε V Λ₀*(4*(N^3*Q^2*R^3)*x^(-δ)) := by
  let Z := fouvrySmallFactorLength x N Q R
  let M := fouvrySmallFactorDetCut x N Q R E
  let J := fouvrySmallFactorDualCut N R E
  let K := fouvrySmallFactorDivisorCap U
  let G := fouvrySmallFactorLogWeight (U^6) M J K E C ε V
  let L := Λ₀+6*‖(𝓕 dyadicCutoffSchwartz) 0‖*F*K
  let A := fouvrySmallFactorSpectralSize N Q R
  have hN := hw.hN
  have hQ := hw.hQ
  have hR := hw.hR
  have hF := hw.hF
  have hE := hw.one_le_E
  have hZ : 0 ≤ Z := hw.length.1
  have hG : 0 ≤ G := fouvrySmallFactorLogWeight_nonneg _ _ _ _ hE C ε hV
  have hL : 0 ≤ L := by unfold L; positivity
  have hA : 0 ≤ A := by unfold A fouvrySmallFactorSpectralSize; positivity
  let q₁ := Q^2*R*Z*N^2*R
  let q₂ := Q*R*Z^2*N^3*R^2
  let q₃ := Z*N^(3/2:ℝ)*R*A
  obtain ⟨hd,hp,_⟩ := hw.counts hB h0
  have hdiag : W^2*(15*F^2*Q^2*R)*((P.card^2*S.card*H.card*K^2:ℕ):ℝ) ≤
      W^2*(30*F^6*(K:ℝ)^2)*q₁ := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ W^2*(15*F^2*Q^2*R))).trans_eq ?_
    dsimp only [q₁,Z,K]
    ring
  have htail : (fouvrySmallFactorPairCount P S H:ℝ)*W^2*(L*(Q*R)) ≤
      W^2*(4*F^7*L)*q₂ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg W))
      (by positivity : 0 ≤ L*(Q*R))).trans_eq ?_
    dsimp only [q₂,Z]
    ring
  have hspec : ((Nat.log 2 (U^6)+1:ℕ):ℝ)^2*(V*
      fouvrySmallFactorBoxCost N Q R E C K ε ((U^6:ℕ):ℝ) ((U^6:ℕ):ℝ) M J *
      sqrt (fouvrySmallFactorEnergyBound P S H K W)) ≤ W^2*(4*(K:ℝ)^3*F^4*G)*q₃ := by
    rw [smallFactor_cost_factor]
    refine (mul_le_mul_of_nonneg_left (hw.sqrt_energy hB h0 W) (mul_nonneg hG hA)).trans_eq ?_
    dsimp only [q₃,Z,K]
    ring
  refine (add_le_add hdiag (add_le_add hspec htail)).trans ?_
  have hthree := smallFactor_three_terms W (show 0 ≤ 30*F^6*(K:ℝ)^2 by positivity)
    (show 0 ≤ 4*F^7*L by positivity) (show 0 ≤ 4*(K:ℝ)^3*F^4*G by positivity)
    (show 0 ≤ q₁ by unfold q₁; positivity) (show 0 ≤ q₂ by unfold q₂; positivity)
    (show 0 ≤ q₃ by unfold q₃; positivity)
  exact hthree.trans (mul_le_mul_of_nonneg_left
    (fouvrySmallFactor_secondSquare_budget hx hN hQ hR hδ hDiag hReg hExc)
    (mul_nonneg (sq_nonneg _) (fouvrySmallFactorSquareLoss_nonneg U x N Q R hE hF C ε hV hΛ)))
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorEnvelope -/
section
noncomputable section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1LowTail
private structure FouvrySmallFactorEnvelope (U : ℕ) (ε T : ℝ) : Prop where
  one : 1 ≤ T
  power : (U:ℝ)^ε ≤ T
  tau : (fouvrySmallFactorDivisorCap U:ℝ) ≤ T
  dyad : ∀ k ≤ U^6, ((Nat.log 2 k+1:ℕ):ℝ) ≤ T
  realLog : ∀ C : ℝ, 1 ≤ C → C ≤ U →
    1+log (C^2*((U^6:ℕ):ℝ)*((U^6:ℕ):ℝ)) ≤ T
private theorem smallFactor_log_dyad {U k : ℕ} (hU : 1 ≤ U) (hk : k ≤ U^6) :
    ((Nat.log 2 k+1:ℕ):ℝ) ≤ (15+6/log 2)*(1+log (U:ℝ)) := by
  have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
  have h₀ := zero_lt_one.trans_le hU'
  have hL := log_nonneg hU'
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have h2 : (2:ℝ)^(Nat.log 2 k) ≤ (U:ℝ)^6 := by
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.log_mono_right (b := 2) hk)
    have hu : U^6 ≠ 0 := (pow_pos hU 6).ne'
    exact_mod_cast hl.trans (Nat.pow_log_le_self 2 hu)
  have hlog := log_le_log (by positivity) h2
  rw [log_pow,log_pow] at hlog
  have hval : (Nat.log 2 k:ℝ) ≤ 6/log 2 * log (U:ℝ) := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ht).mpr (by simpa only [Nat.cast_ofNat] using hlog)
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hval,hL,show 0 ≤ 6/log (2:ℝ) by positivity]
private theorem smallFactor_log_scale {U : ℕ} (hU : 1 ≤ U) {C : ℝ} (hC : 1 ≤ C) (hc : C ≤ U) :
    1+log (C^2*((U^6:ℕ):ℝ)*((U^6:ℕ):ℝ)) ≤ (15+6/log 2)*(1+log (U:ℝ)) := by
  have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
  have h₀ := zero_lt_one.trans_le hU'
  have hL := log_nonneg hU'
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hlog : log (C^2*((U^6:ℕ):ℝ)*((U^6:ℕ):ℝ)) ≤ log ((U:ℝ)^14) := by
    apply log_le_log (by positivity)
    push_cast
    calc
      _ ≤ (U:ℝ)^2*(U:ℝ)^6*(U:ℝ)^6 := by gcongr
      _ = _ := by ring
  rw [log_pow] at hlog
  push_cast at hlog ⊢
  have hnn : 0 ≤ 6/log 2 * (1+log (U:ℝ)) := by positivity
  linarith only [hlog,hL,hnn]
theorem fouvrySmallFactorEnvelope_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ D ≥ (1:ℝ), ∀ U : ℕ, 1 ≤ U → FouvrySmallFactorEnvelope U ε (D*(U:ℝ)^ε) := by
  obtain ⟨C,hC,hτ⟩ := fouvrySmallFactorDivisorCap_subpower hε
  obtain ⟨L,hL,hlog⟩ := H1Tail.TypeIII.fouvryTau_log_rpow_of_cap 2 1 (A := 1) (K := 1)
    (d := 0) (by norm_num) hε (by norm_num) (by norm_num)
  let A := 15+6/log (2:ℝ)
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hA : 0 ≤ A := by unfold A; positivity
  let D := 1+C+A*L
  have hD : 1 ≤ D := by unfold D; linarith only [hC,mul_nonneg hA hL.le]
  refine ⟨D,hD,?_⟩
  intro U hU
  have hu : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hpow := one_le_rpow hu hε.le
  have hp : (U:ℝ)^ε ≤ D*(U:ℝ)^ε := le_mul_of_one_le_left (zero_le_one.trans hpow) hD
  have htau : (fouvrySmallFactorDivisorCap U:ℝ) ≤ D*(U:ℝ)^ε :=
    (hτ U hU).trans (mul_le_mul_of_nonneg_right
      (show C ≤ D by unfold D; linarith only [mul_nonneg hA hL.le]) (zero_le_one.trans hpow))
  have hln : 1+log (U:ℝ) ≤ L*(U:ℝ)^ε := by
    simpa [fouvryTau_two] using hlog hu (n := 1) (by decide) (by simp)
  have hlog' : A*(1+log (U:ℝ)) ≤ D*(U:ℝ)^ε := by
    refine (mul_le_mul_of_nonneg_left hln hA).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith only [hC]) (zero_le_one.trans hpow)
  exact ⟨hpow.trans hp,hp,htau,fun k hk => (smallFactor_log_dyad hU hk).trans hlog',
    fun _ hC hc => (smallFactor_log_scale hU hC hc).trans hlog'⟩
theorem FouvrySmallFactorEnvelope.sqrt_le {U : ℕ} {ε T : ℝ}
    (henv : FouvrySmallFactorEnvelope U ε T) (hε : 0 ≤ ε) {J : ℕ} (hJ : J ≤ U^6) :
    sqrt ((fouvrySmallFactorDivisorCap U:ℝ)*(((U^6:ℕ):ℝ)*J)^ε) ≤ T^7 := by
  have ht := henv.one
  have hbase : ((U^6:ℕ):ℝ)*J ≤ (U:ℝ)^12 := by
    calc
      _ ≤ ((U^6:ℕ):ℝ)*((U^6:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ) (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hpow : (((U^6:ℕ):ℝ)*J)^ε ≤ T^12 := by
    refine (rpow_le_rpow (by positivity) hbase hε).trans ?_
    rw [← rpow_pow_comm (Nat.cast_nonneg U)]
    exact pow_le_pow_left₀ (by positivity) henv.power _
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,(mul_le_mul henv.tau hpow (by positivity) (by positivity)).trans ?_⟩
  calc
    _ = T^13 := by ring
    _ ≤ T^14 := pow_le_pow_right₀ ht (by decide)
    _ = _ := by ring
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorLossBound -/
section
noncomputable section
open Finset Real H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical FourierTransform
namespace H1LowTail
private def fouvrySmallFactorFixedLoss (V Λ₀ : ℝ) : ℝ :=
  30+4*(Λ₀+6*‖(𝓕 dyadicCutoffSchwartz) 0‖)+4*V
theorem fouvrySmallFactorFixedLoss_pos {V Λ₀ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ₀) :
    0 < fouvrySmallFactorFixedLoss V Λ₀ := by
  unfold fouvrySmallFactorFixedLoss
  positivity
theorem FouvrySmallFactorWindow.cuts_le_cap {a : ℤ} {d d₀ U : ℕ}
    {P S : Finset ℕ} {H : Finset ℤ} {x N Q R E F : ℝ}
    (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (hU : 1 ≤ U) (hn : N ≤ U) (hr : R ≤ U) :
    fouvrySmallFactorDetCut x N Q R E ≤ U^6 ∧ fouvrySmallFactorDualCut N R E ≤ U^6 := by
  have hU' : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hN := hw.hN
  have hR := hw.hR
  have hE := hw.one_le_E
  have he : E ≤ U := (show E ≤ N by linarith only [hE,hw.hEN]).trans hn
  constructor
  · refine Nat.cast_le.mp (show (fouvrySmallFactorDetCut x N Q R E:ℝ) ≤ ((U^6:ℕ):ℝ) from ?_)
    rw [Nat.cast_pow]
    calc
      _ ≤ N^3*R^2/E := hw.cut_le.2.1
      _ ≤ N^3*R^2 := div_le_self (by positivity) hE
      _ ≤ (U:ℝ)^3*(U:ℝ)^2 := by gcongr
      _ = (U:ℝ)^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hU' (by decide)
  · refine Nat.cast_le.mp (show (fouvrySmallFactorDualCut N R E:ℝ) ≤ ((U^6:ℕ):ℝ) from ?_)
    rw [Nat.cast_pow]
    calc
      _ ≤ E*(N*R) := by
        linarith only [hw.dual.2.1,show 0 ≤ (fouvrySmallFactorDualCut N R E:ℝ) from Nat.cast_nonneg _]
      _ ≤ (U:ℝ)*((U:ℝ)*U) := by gcongr
      _ = (U:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hU' (by decide)
theorem FouvrySmallFactorEnvelope.logWeight {U M J : ℕ} {ε T E C V : ℝ}
    (henv : FouvrySmallFactorEnvelope U ε T) (hε : 0 ≤ ε) (hU : 1 ≤ U)
    (hm : M ≤ U^6) (hj : J ≤ U^6) (hE : 1 ≤ E) (hC : 1 ≤ C) (hc : C ≤ U) (hV : 0 ≤ V) :
    fouvrySmallFactorLogWeight (U^6) M J (fouvrySmallFactorDivisorCap U) E C ε V ≤
      V*E^3*T^13 := by
  have ht := henv.one
  have hu : (1:ℝ) ≤ ((U^6:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ hU : 1 ≤ U^6)
  have hbase := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC : 1 ≤ C^2) hu) hu
  have hlog := pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hbase))
    (henv.realLog C hC hc) 2
  have hB := pow_le_pow_left₀ (Nat.cast_nonneg _) (henv.dyad _ le_rfl) 2
  have hM := henv.dyad M hm
  have hJ := henv.dyad J hj
  have hs := henv.sqrt_le hε hj
  unfold fouvrySmallFactorLogWeight
  calc
    _ ≤ T^2*(V*(T*(T*(T^2*E^3*T^7)))) := by
      apply mul_le_mul hB _ (by positivity) (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ hV
      apply mul_le_mul hM _ (by positivity) (zero_le_one.trans ht)
      apply mul_le_mul hJ _ (by positivity) (zero_le_one.trans ht)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hlog (by positivity)) hs
        (sqrt_nonneg _) (by positivity)
    _ = _ := by ring
theorem FouvrySmallFactorWindow.loss {a : ℤ} {d d₀ U : ℕ}
    {P S : Finset ℕ} {H : Finset ℤ} {x N Q R E F ε T C V Λ₀ : ℝ}
    (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (henv : FouvrySmallFactorEnvelope U ε T) (hε : 0 ≤ ε) (hU : 1 ≤ U)
    (hn : N ≤ U) (hr : R ≤ U) (hC : 1 ≤ C) (hc : C ≤ U) (hV : 0 ≤ V) (hΛ : 0 ≤ Λ₀) :
    fouvrySmallFactorSquareLoss U x N Q R E F C ε V Λ₀ ≤
      fouvrySmallFactorFixedLoss V Λ₀ * F^8 * E^3 * T^16 := by
  let M := fouvrySmallFactorDetCut x N Q R E
  let J := fouvrySmallFactorDualCut N R E
  let K := fouvrySmallFactorDivisorCap U
  let G := fouvrySmallFactorLogWeight (U^6) M J K E C ε V
  let c := ‖(𝓕 dyadicCutoffSchwartz) 0‖
  have hF := hw.hF
  have hE := hw.one_le_E
  have ht := henv.one
  have hk : (K:ℝ) ≤ T := henv.tau
  have hc₀ : 0 ≤ c := norm_nonneg _
  obtain ⟨hm,hj⟩ := hw.cuts_le_cap hU hn hr
  have hG : G ≤ V*E^3*T^13 := henv.logWeight hε hU hm hj hE hC hc hV
  have hE₃ : 1 ≤ E^3 := one_le_pow₀ hE
  have hdiag : 30*F^6*(K:ℝ)^2 ≤ 30*F^8*E^3*T^16 := by
    calc
      _ ≤ 30*F^8*T^16 := mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hF (by decide : 6 ≤ 8)) (by norm_num))
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2).trans (pow_le_pow_right₀ ht (by decide)))
        (sq_nonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hE₃) (by positivity)
  have htail : 4*F^7*(Λ₀+6*c*F*K) ≤ 4*(Λ₀+6*c)*F^8*E^3*T^16 := by
    have hl : Λ₀+6*c*F*K ≤ (Λ₀+6*c)*(F*T) := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right hΛ (one_le_mul_of_one_le_of_one_le hF ht))
        ((mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 6*c*F)).trans_eq (by ring))
    calc
      _ ≤ 4*F^7*((Λ₀+6*c)*(F*T)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 4*(Λ₀+6*c)*F^8*T := by ring
      _ ≤ _ := mul_le_mul (le_mul_of_one_le_right (by positivity) hE₃)
        (le_self_pow₀ ht (by decide)) (zero_le_one.trans ht) (by positivity)
  have hspec : 4*(K:ℝ)^3*F^4*G ≤ 4*V*F^8*E^3*T^16 := by
    have hG₀ : 0 ≤ G := fouvrySmallFactorLogWeight_nonneg _ _ _ _ hE C ε hV
    calc
      _ ≤ 4*T^3*F^8*(V*E^3*T^13) := mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 3) (by norm_num))
        (pow_le_pow_right₀ hF (by decide)) (by positivity) (by positivity)) hG hG₀ (by positivity)
      _ = _ := by ring
  refine (add_le_add (add_le_add hdiag htail) hspec).trans_eq ?_
  unfold fouvrySmallFactorFixedLoss
  dsimp only [c]
  ring
theorem FouvrySmallFactorWindow.color_loss {a : ℤ} {d d₀ U : ℕ}
    {P S : Finset ℕ} {H : Finset ℤ} {x N Q R E F ε T C V Λ₀ : ℝ}
    (hw : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
    (henv : FouvrySmallFactorEnvelope U ε T) (hε : 0 ≤ ε) (hU : 1 ≤ U)
    (hn : N ≤ U) (hr : R ≤ U) (hC : 1 ≤ C) (hc : C ≤ U) (hV : 0 ≤ V) (hΛ : 0 ≤ Λ₀)
    (W : ℝ) :
    ((fouvrySmallFactorDivisorCap U:ℝ)^2*W)^2 * fouvrySmallFactorSquareLoss U x N Q R E F C ε V Λ₀ ≤
      W^2 * fouvrySmallFactorFixedLoss V Λ₀ * F^8 * E^3 * T^20 := by
  have ht := henv.one
  have hF := hw.hF
  have hE := hw.one_le_E
  have hk := pow_le_pow_left₀ (Nat.cast_nonneg _) henv.tau 4
  have hW : ((fouvrySmallFactorDivisorCap U:ℝ)^2*W)^2 ≤ T^4*W^2 := by
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  exact (mul_le_mul hW (hw.loss henv hε hU hn hr hC hc hV hΛ)
    (fouvrySmallFactorSquareLoss_nonneg U x N Q R hE hF C ε hV hΛ)
    (by positivity)).trans_eq (by ring)
end H1LowTail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSaving -/
section
noncomputable section
open Finset Real
namespace H1LowTail
theorem fouvrySmallFactor_scale_le {x N Q R δ : ℝ}
    (hx : 1 ≤ x) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (hδ : 0 ≤ δ)
    (hReg : N^(5/2:ℝ)*Q*R^(5/2:ℝ) ≤ x^(1-δ)) :
    N*Q*R ≤ x ∧ N ≤ x ∧ Q ≤ x ∧ R ≤ x := by
  have hpow {A : ℝ} (ha : 1 ≤ A) : A ≤ A^(5/2:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ha (by norm_num : (1:ℝ) ≤ 5/2)
  have hp : N*Q*R ≤ x := by
    calc
      _ ≤ N^(5/2:ℝ)*Q*R^(5/2:ℝ) := mul_le_mul
        (mul_le_mul_of_nonneg_right (hpow hN) (zero_le_one.trans hQ))
        (hpow hR) (zero_le_one.trans hR) (by positivity)
      _ ≤ x^(1-δ) := hReg
      _ ≤ x^((1:ℝ)) := rpow_le_rpow_of_exponent_le hx (by linarith only [hδ])
      _ = x := rpow_one _
  have hp' := (le_mul_of_one_le_right (by positivity : 0 ≤ N*Q) hR).trans hp
  exact ⟨hp,(le_mul_of_one_le_right (zero_le_one.trans hN) hQ).trans hp',
    (le_mul_of_one_le_left (zero_le_one.trans hQ) hN).trans hp',
    (le_mul_of_one_le_left (zero_le_one.trans hR) (one_le_mul_of_one_le_of_one_le hN hQ)).trans hp⟩
theorem fouvrySmallFactor_cutoff_order {η : ℝ} (hη : 0 < η) :
    ∃ A : ℕ, ∀ {x N Q R : ℝ}, 9 ≤ x → 144 ≤ x^η → N*Q*R ≤ x →
      9*(x^η)^5*N*Q*R ≤ (1+x^η/12)^A := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((5*η+2)/η)
  refine ⟨2*k,?_⟩
  intro x N Q R hx hF hNQR
  have hx' : 1 ≤ x := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx'
  have hFs : x^η ≤ (1+x^η/12)^2 := by
    nlinarith only [hF,mul_nonneg (sub_nonneg.mpr hF) (rpow_nonneg hx₀.le η)]
  calc
    _ = (x^η)^5*(9*(N*Q*R)) := by ring
    _ ≤ (x^η)^5*(x*x) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hNQR (by norm_num : (0:ℝ) ≤ 9)).trans
        (mul_le_mul_of_nonneg_right hx hx₀.le)) (by positivity)
    _ = x^(5*η+2) := by
      rw [← rpow_mul_natCast hx₀.le,← sq x,← rpow_natCast x 2,← rpow_add hx₀]
      congr 1
      push_cast
      ring
    _ ≤ x^(η*(k:ℝ)) := rpow_le_rpow_of_exponent_le hx'
      (by simpa only [mul_comm η] using (div_le_iff₀ hη).mp hk)
    _ = (x^η)^k := rpow_mul_natCast hx₀.le _ _
    _ ≤ ((1+x^η/12)^2)^k := pow_le_pow_left₀ (by positivity) hFs k
    _ = _ := (pow_mul _ _ _).symm
section
theorem fouvrySmallFactor_absorb (hEst : FixedSmoothInputs) {x η δ U D : ℝ} (hx : 1 ≤ x) (hη : 0 < η)
    (hδ : 180*η ≤ δ) (hU : 0 ≤ U) (hu : U ≤ x^3) (hD : 1 ≤ D) :
    (x^η)^8*(x^(7*η))^3*(D*U^η)^20*x^(-δ) ≤ D^20*x^(-(δ/2)) :=
  hEst.absorb _ _ _ _ _ hx hη hδ hU hu hD
end
end H1LowTail
end
end

open H1LowTail H1.ShortC2 H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset Real
open scoped Classical ContDiff FourierTransform

namespace H1LowTail
section
set_option maxHeartbeats 900000 in
private theorem smoothSquareBudget (hEst : FixedSmoothInputs) {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ V ≥ 0, ∃ Λ₀ > (0:ℝ), ∀ {a : ℤ} (ha : a ≠ 0) {d d₀ U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
      {x N Q R E F C D δ : ℝ} (hwin : FouvrySmallFactorWindow a d d₀ U P S H x N Q R E F)
      (hax : FouvrySmallFactorAxes x Q R E F C D)
      (hcut : 9*F^5*N*Q*R ≤ (1+F/12)^A)
      (hx : 1 ≤ x) (hδ : 0 ≤ δ)
      (hDiag : Q^2*R ≤ x^(1-δ))
      (hReg : N^(5/2:ℝ)*Q*R^(5/2:ℝ) ≤ x^(1-δ))
      (hExc : N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ) ≤ x^(1-δ))
      (T : ℕ → Finset FouvrySmallFactorRow) (hB : FouvrySmallFactorRowBox d U P S H T)
      (weight : ℕ → FouvrySmallFactorRow → ℂ) {W : ℝ} (hW : 0 ≤ W)
      (hweight : ∀ n ∈ P, ∀ z ∈ T n, ‖weight n z‖ ≤ W),
      fouvrySmallFactorSecondSquare a d d₀ (fouvrySmallFactorLeft C)
        (fouvrySmallFactorRight C) dyadicCutoff C D P T weight ≤
        ((fouvrySmallFactorDivisorCap U:ℝ)^2*W)^2 *
         fouvrySmallFactorSquareLoss U x N Q R E F C ε V Λ₀*(4*(N^3*Q^2*R^3)*x^(-δ)) := by
  obtain ⟨V,hV,Λ₀,hΛ,hBound⟩ := fouvrySmallFactorSecondSquare_le hEst hε A
  refine ⟨V,hV,Λ₀,hΛ,?_⟩
  intro a ha d d₀ U P S H x N Q R E F C D δ hwin hax hcut hx hδ hDiag hReg hExc
    T hB weight W hW hweight
  have hw' : FouvrySmallFactorWindow a d d₀ U P S (H.erase 0) x N Q R E F :=
    { hwin with hH := fun h hh => hwin.hH h (mem_erase.mp hh).2 }
  have hB' : FouvrySmallFactorRowBox d U P S (H.erase 0) T :=
    { hB with
      h_bounds := fun h hh => hB.h_bounds h (mem_erase.mp hh).2
      mem := fun n hn z hz => ⟨(hB.mem n hn z hz).1,(hB.mem n hn z hz).2.1,
        mem_erase.mpr ⟨(hB.prim n hn z hz).1,(hB.mem n hn z hz).2.2⟩⟩ }
  exact (hBound ha hw' (hw'.smoothing hax) (fun r _ => dyadicCutoff_nonneg _)
    T hB' weight hW hweight).trans ((hw'.rawMajorant hax hΛ.le ε V _ A hcut).trans
    (hw'.rawBudget hB' (notMem_erase _ _) C ε hV hΛ.le _ hx hδ hDiag hReg hExc))

set_option maxHeartbeats 1200000 in
private theorem smoothSquareSaving (hEst : FixedSmoothInputs) {η : ℝ} (hη : 0 < η) :
    ∃ K > (0:ℝ), ∀ {a : ℤ} (ha : a ≠ 0) {d d₀ U : ℕ} {P S : Finset ℕ} {H : Finset ℤ}
      {x N Q R C D δ : ℝ} (hx : 9 ≤ x) (hF : 144 ≤ x^η) (hδ : 180*η ≤ δ)
      (hu : (U:ℝ) ≤ x^3) (hn : N ≤ U) (hr : R ≤ U) (hc : C ≤ U)
      (hwin : FouvrySmallFactorWindow a d d₀ U P S H x N Q R (x^(7*η)) (x^η))
      (hax : FouvrySmallFactorAxes x Q R (x^(7*η)) (x^η) C D)
      (hDiag : Q^2*R ≤ x^(1-δ))
      (hReg : N^(5/2:ℝ)*Q*R^(5/2:ℝ) ≤ x^(1-δ))
      (hExc : N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ) ≤ x^(1-δ))
      (T : ℕ → Finset FouvrySmallFactorRow) (hB : FouvrySmallFactorRowBox d U P S H T)
      (weight : ℕ → FouvrySmallFactorRow → ℂ) {W : ℝ} (hW : 0 ≤ W)
      (hweight : ∀ n ∈ P, ∀ z ∈ T n, ‖weight n z‖ ≤ W),
      fouvrySmallFactorSecondSquare a d d₀ (fouvrySmallFactorLeft C)
        (fouvrySmallFactorRight C) dyadicCutoff C D P T weight ≤
        K*W^2*(N^3*Q^2*R^3)*x^(-(δ/2)) := by
  obtain ⟨A,hcut⟩ := fouvrySmallFactor_cutoff_order hη
  obtain ⟨V,hV,Λ₀,hΛ,hraw⟩ := smoothSquareBudget hEst hη A
  obtain ⟨D₀,hD₀,henv⟩ := fouvrySmallFactorEnvelope_exists hη
  have hfixed := fouvrySmallFactorFixedLoss_pos hV hΛ.le
  refine ⟨4*fouvrySmallFactorFixedLoss V Λ₀*D₀^20,by positivity,?_⟩
  intro a ha d d₀ U P S H x N Q R C D δ hx hF hδ hu hn hr hc hwin hax hDiag hReg hExc
    T hB weight W hW hweight
  have hx' : 1 ≤ x := by linarith only [hx]
  have hδ' : 0 ≤ δ := by linarith only [hδ,hη]
  have hN := hwin.hN
  have hQ := hwin.hQ
  have hR := hwin.hR
  have hp := (fouvrySmallFactor_scale_le hx' hN hQ hR hδ' hReg).1
  have hw := hraw ha hwin hax (hcut hx hF hp) hx' hδ' hDiag hReg hExc T hB weight hW hweight
  have hcolor := hwin.color_loss (henv U hB.cap) hη.le hB.cap hn hr hax.hC hc hV hΛ.le W
  have hl := fouvrySmallFactor_absorb hEst hx' hη hδ (Nat.cast_nonneg U) hu hD₀
  refine hw.trans ((mul_le_mul_of_nonneg_right hcolor (by positivity)).trans ?_)
  calc
    _ = (4*fouvrySmallFactorFixedLoss V Λ₀*W^2*(N^3*Q^2*R^3))*
      ((x^η)^8*(x^(7*η))^3*(D₀*(U:ℝ)^η)^20*x^(-δ)) := by ring
    _ ≤ (4*fouvrySmallFactorFixedLoss V Λ₀*W^2*(N^3*Q^2*R^3))*(D₀^20*x^(-(δ/2))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by ring

private def rowEquiv : (ℕ × ℕ × ℤ) ≃ FouvrySmallFactorRow where
  toFun z := ⟨z.1,z.2.1,z.2.2⟩
  invFun z := (z.u,z.s,z.h)
  left_inv z := by rcases z with ⟨u,s,h⟩; rfl
  right_inv z := by cases z; rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
theorem checkedFixedSmooth (hEst : FixedSmoothInputs) : sharedGoalSmooth := by
  classical
  obtain ⟨K,hK,hBound⟩ := smoothSquareSaving hEst (η := 1/2000000/100) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro x N Q R D e F E hx hF hN hQ hR hD hQlo hQhi hDQR hFE hAE hEN hDiag hSaveX hSaveQ
    hDiag' hReg hExc d U hd hdF hdU hU hu hn hr hq P S H hPu hSu hHu hP hS hH T hT w W hW hw
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hF₁ : 1 ≤ F := le_trans (by norm_num : (1:ℝ) ≤ 144) hF
  have hAE' : (8:ℝ) * |((-2:ℤ):ℝ)| * F^5 ≤ E := by
    rw [show (8:ℝ) * |((-2:ℤ):ℝ)| = 16 by norm_num]
    exact hAE
  have hwin : FouvrySmallFactorWindow (-2) 1 d U P S H x N Q R E F :=
    ⟨hx₀,hN,hQ,hR,hF₁,hFE,hAE',hEN,hDiag,(by simpa only [Nat.cast_one] using hF₁),hd,hdU,hdF,hP,hS,hH⟩
  have hax : FouvrySmallFactorAxes x Q R E F Q D :=
    ⟨hQ,hD,hQlo,hQhi,hDQR.1,hDQR.2,hSaveX,hSaveQ⟩
  let T' n := (T n).map rowEquiv.toEmbedding
  let w' (n : ℕ) (z : FouvrySmallFactorRow) := w n (rowEquiv.symm z)
  have hT' (n : ℕ) (hn : n ∈ P) (z : FouvrySmallFactorRow) (hz : z ∈ T' n) :
      z.u ∈ P ∧ z.s ∈ S ∧ z.h ∈ H ∧ z.h ≠ 0 ∧ (n:ℤ) ≠ z.u ∧ IsCoprime (z.u:ℤ) n := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    exact hT n hn a ha
  have hRows : FouvrySmallFactorRowBox 1 U P S H T' :=
    ⟨hU,hU,hPu,hSu,hHu,fun n hn z hz =>
      ⟨(hT' n hn z hz).1,(hT' n hn z hz).2.1,(hT' n hn z hz).2.2.1⟩,
      fun n hn z hz => by simpa only [Nat.cast_one,one_mul] using (hT' n hn z hz).2.2.2⟩
  have hWeight : ∀ n ∈ P, ∀ z ∈ T' n, ‖w' n z‖ ≤ W := by
    intro n hn z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    simpa only [w',Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hw n hn a ha
  have hs := hBound (show (-2:ℤ) ≠ 0 by decide) hx hF
    (show 180*(1/2000000/100:ℝ) ≤ 1/320 by norm_num) hu hn hr hq
    hwin hax hDiag' hReg hExc T' hRows w' hW hWeight
  rw [show (1/320:ℝ)/2 = 1/640 by norm_num] at hs
  refine le_trans ?_ hs
  unfold fouvrySmallFactorSecondSquare fouvrySmallFactorLeft fouvrySmallFactorRight
  have hSub : Icc ⌈D/2⌉₊ ⌊3*D⌋₊ ⊆ dyadicCutoffNatSupport D := by
    intro k hk
    have hFloor : (⌊3*D⌋₊:ℝ) ≤ 3*D := Nat.floor_le (by positivity)
    have hk' : (k:ℝ) ≤ (⌈3*D⌉₊:ℝ) :=
      (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (hFloor.trans (Nat.le_ceil _))
    exact mem_Icc.mpr ⟨Nat.zero_le _,Nat.cast_le.mp hk'⟩
  apply sum_le_sum
  intro r _
  rw [mul_sum (s := dyadicCutoffNatSupport D)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hSub fun k _ _ => ?_)
  · refine le_of_eq (sum_congr rfl fun k _ => ?_)
    simp only [T',sum_map,w',Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    simp only [mul_assoc,rowEquiv,Equiv.coe_fn_mk,FouvrySmallFactorRow.phase,wPhaseInverse,
      Nat.cast_one,one_mul,scaledDyadicCutoff,dyadicCutoff,dyadicBump]
  · exact mul_nonneg (dyadicCutoff_nonneg _) (mul_nonneg (scaledDyadicCutoff_nonneg _ _)
      (sum_nonneg fun _ _ => sq_nonneg _))


end
end H1LowTail

end
end TypeIIIFixedSmooth
namespace SharedPhysicalSmooth

section
set_option maxHeartbeats 3000000 in
theorem transfer : firstEstimate → secondEstimate → sharedGoalSmooth := by
  intro hRect hAbsorb
  let hEst : TypeIIIFixedSmooth.FixedSmoothInputs := ⟨hRect,hAbsorb⟩
  exact TypeIIIFixedSmooth.H1LowTail.checkedFixedSmooth hEst
end
end SharedPhysicalSmooth

namespace SharedPhysicalSmooth
open Finset Real
open scoped Classical ContDiff FourierTransform

private theorem absorbPowerLoss {x η δ U D : ℝ} (hx : 1 ≤ x) (hη : 0 < η)
    (hδ : 180*η ≤ δ) (hU : 0 ≤ U) (hu : U ≤ x^3) (hD : 1 ≤ D) :
    (x^η)^8*(x^(7*η))^3*(D*U^η)^20*x^(-δ) ≤ D^20*x^(-(δ/2)) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hpow : U^η ≤ x^(3*η) := by
    refine (rpow_le_rpow hU hu hη.le).trans_eq ?_
    rw [← rpow_natCast x 3,← rpow_mul hx₀.le]
    norm_num
  calc
    _ ≤ (x^η)^8*(x^(7*η))^3*(D*x^(3*η))^20*x^(-δ) := by gcongr
    _ = D^20*((x^η)^8*(x^(7*η))^3*(x^(3*η))^20*x^(-δ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← rpow_mul_natCast hx₀.le,← rpow_mul_natCast hx₀.le,← rpow_mul_natCast hx₀.le,
        ← rpow_add hx₀,← rpow_add hx₀,← rpow_add hx₀]
      exact rpow_le_rpow_of_exponent_le hx (by push_cast; linarith only [hη,hδ])

theorem cutoff : SharedPhysicalSmooth.secondEstimate := by
  intro x η δ U D hx hη hδ hU hu hD
  exact absorbPowerLoss hx hη hδ hU hu hD
end SharedPhysicalSmooth
open Filter Finset Real
open ArithmeticFunction (vonMangoldt)
open scoped Classical Topology BigOperators FourierTransform ContDiff SchwartzMap Interval
open MeasureTheory
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem jointSmooth : (
  let v:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
let f(C D:ℝ)(u s K:ℕ)(j l:ℤ):ℂ:=
 ∑ r∈Icc 1 (K/s),(v ((r:ℝ)/C):ℂ)*(let c:=r*s;
 if u.Coprime c then if hc:0<c then
   (letI:NeZero c:=⟨hc.ne'⟩;
   ((D/(c:ℝ)) • (𝓕 (fun y:ℝ=>(v y:ℂ))) (D/(c:ℝ)*j))*
   ∑ z:ZMod c,ZMod.stdAddChar ((j:ZMod c)*z)*
     (if IsUnit z then ZMod.stdAddChar (((l*u.gcdA c:ℤ):ZMod c)*z⁻¹) else 0))
 else 0 else 0);
∀ b:Bool,∀ e>(0:ℝ),∃ V≥(0:ℝ),∀ P N L S U C D μ:ℝ,
1≤P→P≤L→1≤N→N≤L→0<S→0≤U→0<C→0≤D→0≤μ→
∀ T:Finset (ℕ×ℕ), (∀ q:T,let u:=q.1.1;let s:=q.1.2;1<u∧0<s∧u.Coprime s∧
 ((u*s:ℕ):ℝ)∈Set.Icc L (2*L)∧(u:ℝ)≤U∧(s:ℝ)∈Set.Icc S (2*S)∧((u*s).divisors.card:ℝ)≤μ)→
∀ (A B:ℤ)(I J:ℕ),P≤(A:ℝ)→(I:ℝ)≤2*P→(J:ℝ)≤2*N→
(∀ i∈range I,((A+(i:ℤ)):ℝ)≤2*P)→
(∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc N (2*N))→
(∀ j∈range J,if b then 0<B+(j:ℤ) else B+(j:ℤ)<0)→
∀ (d:T→ℕ→ℂ)(K:ℕ),
let X:=sqrt (P*N/L)/(C*sqrt S);let Y:=X⁻¹;let a:=(1/4096)/(2*(P+N)*Y);
let Z:=max 1 (Y*Y/(P*(L/P)^(31/16:ℝ)));
X≤1/16→⌊sqrt ((64/Y)/a)/a⌋₊≤K→
(∀ q:T,∀ i∈range I,∀ j∈range J,∀ c∈Icc 1 K,
 q.1.2∣c→q.1.1.Coprime c→
 sqrt (((B+(j:ℤ)).natAbs:ℝ)*(A+(i:ℤ)).natAbs)/(c*sqrt q.1.1)≤1)→
‖∑ q∈T.attach,∑ i∈range I,∑ j∈range J,d q j*f C D q.1.1 q.1.2 K (A+i) (B+j)‖≤
 V*(1+log Y)^2*(sqrt ((T.card:ℝ)*P)+sqrt (μ*(L*P)*(L*P)^e*(1+sqrt (N*Z/L))*(1+sqrt (N/L))))*
 (D*sqrt U)*sqrt (∑ q∈T.attach,∑ j∈range J,‖d q j‖^2)
) → (
  let g:ℝ→ℝ:=(⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (3/2:ℝ));
  ∃ K>(0:ℝ),∀ x N Q R D:ℝ,
  let e:ℝ:=1/2000000/100;let F:=x^e;let E:=x^(7*e);
  9≤x→144≤F→1≤N→1≤Q→1≤R→1≤D→Q/F≤Q→Q≤F*Q→D∈Set.Icc (Q*R/F) (F*(Q*R))→
  F^6≤E→16*F^5≤E→2*E≤N→E^2*Q^2*R≤x→256*E^6≤x→E^5*Q^2≤x→
  Q^2*R≤x^(1-1/320:ℝ)→N^(5/2:ℝ)*Q*R^(5/2:ℝ)≤x^(1-1/320:ℝ)→
  N^(5/4:ℝ)*Q^(3/2:ℝ)*R^2*(N^2*R)^(1/64:ℝ)≤x^(1-1/320:ℝ)→
  ∀ d U:ℕ,0<d→(d:ℝ)≤F→d≤U→1≤U→(U:ℝ)≤x^3→N≤U→R≤U→Q≤U→
  ∀ (P S:Finset ℕ)(H:Finset ℤ),
  (∀ n∈P,0<n∧n≤U)→(∀ s∈S,0<s∧s≤U)→(∀ h∈H,h.natAbs≤U)→
  (∀ n∈P,(n:ℝ)∈Set.Icc (N/F) (F*N))→(∀ s∈S,(s:ℝ)∈Set.Icc (R/F) (F*R))→
  (∀ h∈H,|(h:ℝ)|≤F*(N*Q^2*R^2/x))→∀ T:ℕ→Finset (ℕ×ℕ×ℤ),
  (∀ n∈P,∀ z∈T n,z.1∈P∧z.2.1∈S∧z.2.2∈H∧z.2.2≠0∧(n:ℤ)≠z.1∧IsCoprime (z.1:ℤ) n)→
  ∀ (w:ℕ→(ℕ×ℕ×ℤ)→ℂ)(W:ℝ),0≤W→(∀ n∈P,∀ z∈T n,‖w n z‖≤W)→
  (∑ r∈Icc ⌈Q/2⌉₊ ⌊3*Q⌋₊,∑ k∈Icc ⌈D/2⌉₊ ⌊3*D⌋₊,g ((r:ℝ)/Q)*g ((k:ℝ)/D)*(∑ n∈P,‖∑ z∈T n,let u:=d*k*z.1;let v:=n*r*z.2.1;
  if u.Coprime v then w n z*fourier 1
  (((((-2)*z.2.2*((1:ℤ)*n-z.1):ℤ):ℝ)*(u.gcdA v:ℝ)/(((n*r:ℕ):ℝ)*z.2.1):ℝ):UnitAddCircle)
  else 0‖^2))≤K*W^2*(N^3*Q^2*R^3)*x^(-(1/640:ℝ))
) :=
  fun h => SharedPhysicalSmooth.transfer h SharedPhysicalSmooth.cutoff
end

open Finset Real
open scoped Classical BigOperators ContDiff FourierTransform

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2
  intro hR
  have hs := jointSmooth hR
  exact uncappedSmooth_of_projected_support (projected_support_of_exactSmooth hs)
