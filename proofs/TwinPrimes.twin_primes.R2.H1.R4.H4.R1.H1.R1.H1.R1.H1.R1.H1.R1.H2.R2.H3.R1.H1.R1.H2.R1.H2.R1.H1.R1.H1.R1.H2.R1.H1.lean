import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/- Locally restored original HB estimates; archive and component license provenance are recorded in the source inventory. -/
namespace UpperNative204
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Spectrum
end H1Spectrum
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.ReciprocalWeil
end TwinH2.ReciprocalWeil
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
/-- The real threshold used on the original Heath–Brown free factors. -/
def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
end H1Tail.TypeIII
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
theorem sum_one_div_multiples_eq (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) =
      commonHarmonic (S/h)/(h : ℝ) := by
  rw [← sum_filter]
  symm
  rw [commonHarmonic, sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter, mem_Icc]
    have hk' := mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter, mem_Icc] at hr
    refine ⟨r/h, ?_, Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
end TwinH2.Linnik
end
end

section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
theorem sum_one_div_multiples_le (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
end TwinH2.Linnik
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Fixed inner and outer radii; there is no scale-dependent choice of bump. -/
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- The real-valued fixed cutoff. -/
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Dilation of the same fixed cutoff, not a newly chosen bump. -/
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- A global rapid-decay bound, including frequency zero. -/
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

section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem coprime_of_product_congruent {a : ℤ} {q m n : ℕ}
    (ha : Int.gcd a q = 1) (h : Int.ModEq q ((m : ℤ) * n) a) :
    m.Coprime q ∧ n.Coprime q := by
  have hg : Int.gcd ((m : ℤ) * n) q = 1 := by
    rw [← Int.gcd_emod ((m : ℤ) * n) q, h.eq, Int.gcd_emod, ha]
  have hmn : (m * n).Coprime q := by
    simpa [Int.gcd, Int.natAbs_mul] using hg
  exact Nat.coprime_mul_iff_left.mp hmn
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- A telescoping majorant that remains bounded when the mesh tends to zero. -/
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- The decay majorant with the main (zero-frequency) term removed. -/
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Both halves of the nonzero integer lattice have mass at most one. -/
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- Integer congruences give equal normalized phases, also for modulus one. -/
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

section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
/-- Cancellation uses a genuine Bezout inverse, including for integer operands. -/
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
/-- A common integer solution forces equality of the multipliers modulo the gcd.
Only reducedness modulo `q` is needed for this direction. -/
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
/-- General (not necessarily coprime-modulus) CRT constructs the multiplier
first; its Bezout inverse constructs an actual common product residue. -/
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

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

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- One explicit finite set containing every natural point of the cutoff support. -/
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/-- The actual finite natural arithmetic progression equals the complete affine
integer lattice, even for negative representatives of the residue class. -/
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
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end

end UpperNative204
/-!
Bound the weighted energy for sparse inner support.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1LowTail
end H1LowTail
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail
end H1Tail
namespace H1Tail.Flow
end H1Tail.Flow
namespace H1Tail.Flow.PrimeBox
end H1Tail.Flow.PrimeBox
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
end MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
namespace TwinH2.Linnik
end TwinH2.Linnik
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff -/
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump:ContDiffBump (3 / 2:ℝ) where
  rIn:=1 / 2
  rOut:=1
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
def dyadicCutoff (x:ℝ):ℝ:=dyadicBump x
theorem dyadicCutoff_contDiff:ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x:ℝ):0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x:ℝ):dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_tsupport_subset:tsupport dyadicCutoff ⊆ Icc (1 / 2:ℝ) 3 := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff_tsupport_subset
theorem dyadicCutoff_hasCompactSupport:HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
def scaledDyadicCutoff (M x:ℝ):ℝ:=dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M:ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_nonneg (M x:ℝ):0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_le_one (M x:ℝ):scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
theorem scaledDyadicCutoff_tsupport_subset : ∀ {M:ℝ} (hM:0 < M),tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.scaledDyadicCutoff_tsupport_subset
theorem scaledDyadicCutoff_hasCompactSupport {M:ℝ} (hM:0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
def dyadicCutoffSchwartz:𝓢(ℝ,ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g:=Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
theorem dyadicCutoffSchwartz_apply (x:ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x:ℂ):=rfl
def scaledDyadicCutoffSchwartz (M:ℝ) (hM:0 < M):𝓢(ℝ,ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g:=Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
theorem scaledDyadicCutoffSchwartz_apply
    (M:ℝ) (hM:0 < M) (x:ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x:ℂ):=rfl
theorem scaledDyadicCutoff_fourier {M:ℝ} (hM:0 < M) (w:ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x:ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w):=by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq,Real.fourier_real_eq]
  have hphase (x:ℝ):x / M * (M * w) = x * w:=by
    field_simp
  calc
    _ = ∫ x:ℝ,Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M):=by
      simp only [hphase,dyadicCutoffSchwartz_apply,scaledDyadicCutoff]
    _ = |M| • ∫ x:ℝ,Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x:ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay : ∀ (f:𝓢(ℝ,ℂ)) (k:ℕ), ∃ C:ℝ,0 < C ∧ ∀ x:ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.schwartz_norm_le_rapidDecay
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_poisson_rescaled {M D:ℝ} (hM:0 < M) (hD:0 < D)
    (b:ℝ) :
    (∑' z:ℤ,(scaledDyadicCutoff M (b + D * z):ℂ)) =
      ∑' h:ℤ,(M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D:UnitAddCircle):=by
  have hMD:0 < M / D:=div_pos hM hD
  have hscale (z:ℤ) :
      (b / D + (z:ℝ)) / (M / D) = (b + D * z) / M:=by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply,scaledDyadicCutoff,hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v:ℂ ↦ v * fourier h (b / D:UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step : ∀ {t:ℝ} (ht:0 < t) (n:ℕ),t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.poisson_decay_step
theorem poisson_decay_sum_range_le : ∀ {t:ℝ} (ht:0 < t) (N:ℕ),(∑ n ∈ Finset.range N,t / (1 + t * ((n:ℝ) + 1)) ^ 2) ≤ 1 := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.poisson_decay_sum_range_le
def poissonNonzeroDecay (t:ℝ) (h:ℤ):ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le : ∀ {t:ℝ} (ht:0 < t),Summable (poissonNonzeroDecay t) ∧ (∑' h:ℤ,poissonNonzeroDecay t h) ≤ 2 := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.poissonNonzeroDecay_summable_tsum_le
def dyadicCutoffPoissonRemainder (t x:ℝ) (h:ℤ):ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x:UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C:ℝ,0 < C ∧ ∀ t:ℝ,0 < t → ∀ x:ℝ,
      Summable (fun h:ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h:ℤ,dyadicCutoffPoissonRemainder t x h‖ ≤ C:=by
  obtain ⟨C,hC,hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C,by positivity,fun t ht x ↦ ?_⟩
  obtain ⟨hmajor,hsum⟩:=poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h:ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h:=by
    by_cases hh:h = 0
    · simp [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,hh]
    · simp only [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,if_neg hh,
        norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
        fourier_apply,Circle.norm_coe,mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm:Summable (fun h:ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm,(norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h:ℤ,C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h:ℤ,poissonNonzeroDecay t h:=tsum_mul_left
    _ ≤ C * 2:=mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C:=by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D:ℝ} (hM:0 < M) (hD:0 < D)
    (b:ℝ) :
    (∑' z:ℤ,(scaledDyadicCutoff M (b + D * z):ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h:ℤ,dyadicCutoffPoissonRemainder (M / D) (b / D) h:=by
  obtain ⟨C, _, hbound⟩:=dyadicCutoffPoissonRemainder_uniform
  have hr:=(hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f:ℤ → ℂ:=fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D:UnitAddCircle)
  have hs:Summable (Function.update f 0 0):=by
    apply hr.congr
    intro h
    by_cases hh:h = 0 <;>
      simp [f,dyadicCutoffPoissonRemainder,hh]
  have heq:=Summable.tsum_eq_add_tsum_ite' (f:=f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h:ℤ,f h) - _ = _
  rw [heq]
  simp only [f,Int.cast_zero,mul_zero,fourier_zero,mul_one,
    add_sub_cancel_left,dyadicCutoffPoissonRemainder]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDispersion -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem coprime_of_product_congruent : ∀ {a:ℤ} {q m n:ℕ}
    (ha:Int.gcd a q = 1) (h:Int.ModEq q ((m:ℤ) * n) a),m.Coprime q ∧ n.Coprime q := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.coprime_of_product_congruent
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson -/
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffNatSupport (M:ℝ):Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_natSupport : ∀ {M:ℝ} (hM:0 < M) (m:ℕ)
    (hm:scaledDyadicCutoff M m ≠ 0),m ∈ dyadicCutoffNatSupport M := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.scaledDyadicCutoff_mem_natSupport
theorem scaledDyadicCutoff_finset_progression_eq_tsum : ∀ {M:ℝ} (hM:0 < M) (S:Finset ℕ)
    (hS : ∀ m:ℕ,scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q:ℕ} (hq:0 < q) (a:ℤ),(∑ m ∈ S,if Int.ModEq q (m:ℤ) a
      then (scaledDyadicCutoff M m:ℂ) else 0) =
        ∑' z:ℤ,(scaledDyadicCutoff M ((a:ℝ) + q * z):ℂ) := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.scaledDyadicCutoff_finset_progression_eq_tsum
theorem scaledDyadicCutoff_progression_eq_tsum
    {M:ℝ} (hM:0 < M) {q:ℕ} (hq:0 < q) (a:ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,if Int.ModEq q (m:ℤ) a
      then (scaledDyadicCutoff M m:ℂ) else 0) =
        ∑' z:ℤ,(scaledDyadicCutoff M ((a:ℝ) + q * z):ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
def dyadicCutoffMass:ℝ:=((𝓕 dyadicCutoffSchwartz) 0).re
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x:ℕ):Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
private theorem balancedSparse_mem_primesUpTo {p x:ℕ}:p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x:=by
  simp [primesUpTo,and_comm]
end AnalyticNumberTheory.Mertens
end
/- BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc -/
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : ℕ) :
    ∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / n ≤ 1 + Real.log (Q : ℝ) := by
  calc
    (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / n) = (harmonic Q : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ 1 + Real.log (Q : ℝ) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode -/
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem product_modEq_iff_of_coprime : ∀ {q n:ℕ} (hn:n.Coprime q)
    {a b m:ℤ} (hb:Int.ModEq q (b * n) a),Int.ModEq q (m * n) a ↔ Int.ModEq q m b := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.product_modEq_iff_of_coprime
theorem product_congruences_compatible : ∀ {q r n₁ n₂:ℕ} (hq:0 < q)
    {a m:ℤ} (ha:Int.gcd a q = 1)
    (h₁:Int.ModEq q (m * n₁) a) (h₂:Int.ModEq r (m * n₂) a),Nat.ModEq (q.gcd r) n₁ n₂ := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.product_congruences_compatible
theorem exists_product_crt_residue : ∀ {q r n₁ n₂:ℕ}
    (h₁:n₁.Coprime q) (h₂:n₂.Coprime r)
    (hc:Nat.ModEq (q.gcd r) n₁ n₂) (a:ℤ), ∃ b:ℤ,Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m:ℤ,(Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.exists_product_crt_residue
def productProgressionWeight (S:Finset ℕ) (w:ℕ → ℝ) (a:ℤ)
    (q r n₁ n₂:ℕ):ℝ :=
  ∑ m ∈ S,if Int.ModEq q ((m:ℤ) * n₁) a ∧
    Int.ModEq r ((m:ℤ) * n₂) a then w m else 0
def WCompatible (q r n₁ n₂:ℕ):Prop :=
  n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂
instance wCompatibleDecidable (q r n₁ n₂:ℕ):Decidable (WCompatible q r n₁ n₂) :=
  inferInstanceAs (Decidable (n₁.Coprime q ∧ n₂.Coprime r ∧ Nat.ModEq (q.gcd r) n₁ n₂))
def productCRTResidue (q r n₁ n₂:ℕ) (a:ℤ):ℤ :=
  if h:WCompatible q r n₁ n₂ then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 a)
  else 0
theorem productCRTResidue_spec {q r n₁ n₂:ℕ} (a:ℤ)
    (hc:WCompatible q r n₁ n₂) :
    Int.ModEq q (productCRTResidue q r n₁ n₂ a * n₁) a ∧
      Int.ModEq r (productCRTResidue q r n₁ n₂ a * n₂) a ∧
      ∀ m:ℤ,(Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m (productCRTResidue q r n₁ n₂ a):=by
  simpa only [productCRTResidue,dif_pos hc] using
    Classical.choose_spec (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 a)
theorem productProgressionWeight_eq_crt_progression
    (S:Finset ℕ) (w:ℕ → ℝ) (a:ℤ) {q r n₁ n₂:ℕ}
    (hc:WCompatible q r n₁ n₂) :
    productProgressionWeight S w a q r n₁ n₂ =
      ∑ m ∈ S,if Int.ModEq (q.lcm r) (m:ℤ) (productCRTResidue q r n₁ n₂ a)
        then w m else 0:=by
  unfold productProgressionWeight
  simp_rw [(productCRTResidue_spec a hc).2.2]
theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M:ℝ} (hM:0 < M) {q:ℕ} (hq:0 < q) (b:ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m:ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h:ℤ,dyadicCutoffPoissonRemainder (M / q) ((b:ℝ) / q) h).re:=by
  have he:=congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D:=(q:ℝ)) hM
      (by exact_mod_cast hq) (b:ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re,Complex.re_sum,apply_ite,Complex.ofReal_re,
    Complex.zero_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
def wPoissonFrequency (M:ℝ) (a:ℤ) (q r n₁ n₂:ℕ) (h:ℤ):ℂ :=
  dyadicCutoffPoissonRemainder (M / (q.lcm r))
    ((productCRTResidue q r n₁ n₂ a:ℝ) / (q.lcm r)) h
theorem productProgressionWeight_eq_main_add_fourier
    {M:ℝ} (hM:0 < M) (a:ℤ) {q r n₁ n₂:ℕ}
    (hq:q ≠ 0) (hr:r ≠ 0) (hc:WCompatible q r n₁ n₂) :
    productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m ↦ scaledDyadicCutoff M m) a q r n₁ n₂ =
      (M / (q.lcm r)) * dyadicCutoffMass +
        (∑' h:ℤ,wPoissonFrequency M a q r n₁ n₂ h).re:=by
  rw [productProgressionWeight_eq_crt_progression _ _ a hc]
  exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
    (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hq hr)) _
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoissonTail -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicPoissonTail (t x:ℝ) (H:ℕ) (h:ℤ):ℂ :=
  if h.natAbs ≤ H then 0 else dyadicCutoffPoissonRemainder t x h
theorem dyadicPoissonTail_uniform (k:ℕ) :
    ∃ C:ℝ,0 < C ∧ ∀ t:ℝ,0 < t → ∀ x:ℝ, ∀ H:ℕ,
      Summable (fun h:ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h:ℤ,dyadicPoissonTail t x H h‖ ≤ C / (1 + t * H) ^ k:=by
  obtain ⟨C,hC,hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C,by positivity,fun t ht x H ↦ ?_⟩
  obtain ⟨hs,hb⟩:=poissonNonzeroDecay_summable_tsum_le ht
  have hp (h:ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h:=by
    by_cases hh:h.natAbs ≤ H
    · simp only [dyadicPoissonTail,if_pos hh,norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne:h ≠ 0:=by intro hz; subst h; simp at hh
      have hH:(H:ℝ) ≤ |(h:ℝ)| := by
        have hi:(H:ℤ) ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase:1 + t * (H:ℝ) ≤ 1 + |t * (h:ℝ)| := by
        rw [abs_mul,abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow:(1 + t * (H:ℝ)) ^ k ≤ (1 + |t * (h:ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail,if_neg hh,dyadicCutoffPoissonRemainder,
        if_neg hne,norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
        fourier_apply,Circle.norm_coe,mul_one,poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h:ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h:ℝ)|) ^ 2) /
            (1 + |t * (h:ℝ)|) ^ k:=by
          simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h:ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn:Summable (fun h:ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn,(norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h:ℤ,(C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h:ℤ,poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
theorem dyadicPoissonRemainder_eq_truncation {t:ℝ} (ht:0 < t)
    (x:ℝ) (H:ℕ) :
    (∑' h:ℤ,dyadicCutoffPoissonRemainder t x h) =
      (∑ h ∈ Finset.Icc (-(H:ℤ)) H,dyadicCutoffPoissonRemainder t x h) +
        ∑' h:ℤ,dyadicPoissonTail t x H h:=by
  classical
  let g:ℤ → ℂ:=fun h ↦
    if h ∈ Finset.Icc (-(H:ℤ)) H then dyadicCutoffPoissonRemainder t x h else 0
  have hmem (h:ℤ):h ∈ Finset.Icc (-(H:ℤ)) H ↔ h.natAbs ≤ H:=by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl:h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hg:Summable g:=summable_of_ne_finset_zero
    (s:=Finset.Icc (-(H:ℤ)) H) (fun h hh ↦ by simp only [g,if_neg hh])
  obtain ⟨C, _, htail⟩:=dyadicPoissonTail_uniform 0
  have hr:=(htail t ht x H).1.of_norm
  have he:dyadicCutoffPoissonRemainder t x =
      fun h ↦ g h + dyadicPoissonTail t x H h:=by
    funext h
    by_cases hh:h.natAbs ≤ H <;> simp [g,hmem,dyadicPoissonTail,hh]
  calc
    _ = ∑' h:ℤ,(g h + dyadicPoissonTail t x H h):=congrArg tsum he
    _ = (∑' h:ℤ,g h) + ∑' h:ℤ,dyadicPoissonTail t x H h:=hg.tsum_add hr
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s:=Finset.Icc (-(H:ℤ)) H)
        (fun h hh ↦ by simp only [g,if_neg hh])]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [g,if_pos hh]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhase -/
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem wPhase_circle_eq_of_modEq : ∀ {m:ℕ} (hm:0 < m) {x y:ℤ}
    (h:Int.ModEq m x y),(((x:ℝ) / m:ℝ):UnitAddCircle) = ((y:ℝ) / m:ℝ) := @UpperNative204.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.wPhase_circle_eq_of_modEq
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H2CommonGcdWeight -/
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
def commonHarmonic (S:ℕ):ℝ := ∑ r ∈ Icc 1 S,1/(r:ℝ)
theorem sum_one_div_multiples_eq : ∀ (S h:ℕ) (hh:0 < h),(∑ r ∈ Icc 1 S,if h ∣ r then 1/(r:ℝ) else 0) =
      commonHarmonic (S/h)/(h:ℝ) := @UpperNative204.TwinH2.Linnik.sum_one_div_multiples_eq
theorem sum_one_div_multiples_le : ∀ (S h:ℕ) (hh:0 < h),(∑ r ∈ Icc 1 S,if h ∣ r then 1/(r:ℝ) else 0) ≤
      commonHarmonic S/(h:ℝ) := @UpperNative204.TwinH2.Linnik.sum_one_div_multiples_le
end TwinH2.Linnik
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
def roughSiftingThreshold (x:ℝ):ℝ :=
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
def roughSiftingPrimeProduct (z:ℝ):ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p:ℕ => (p:ℝ) < z),p
private theorem balancedSparse_roughSiftingPrimeProduct_primeFactors (z:ℝ) :
    (roughSiftingPrimeProduct z).primeFactors =
      (primesUpTo ⌊z⌋₊).filter (fun p:ℕ => (p:ℝ) < z):=by
  exact Nat.primeFactors_prod fun p hp => (balancedSparse_mem_primesUpTo.mp (mem_filter.mp hp).1).1
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelRoughWeights -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace H1Tail.TypeIII
private theorem balancedSparse_roughSiftingThreshold_le_prime_of_coprime {z:ℝ} {n p:ℕ}
    (hn:n.Coprime (roughSiftingPrimeProduct z)) (hp:p.Prime) (hd:p ∣ n) :
    z ≤ (p:ℝ):=by
  by_contra! h
  have hmem:p ∈ (roughSiftingPrimeProduct z).primeFactors:=by
    rw [balancedSparse_roughSiftingPrimeProduct_primeFactors]
    exact mem_filter.mpr
      ⟨AnalyticNumberTheory.Mertens.balancedSparse_mem_primesUpTo.mpr ⟨hp,Nat.le_floor h.le⟩,h⟩
  have hg:=Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hmem)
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
private theorem balancedSparse_roughOrdered_divisors_le_log_sq {x:ℝ} (hx:2 ≤ x) (hlog:1 < Real.log x)
    {n:ℕ} (hn:n ≠ 0) (hnx:(n:ℝ) ≤ 2*x)
    (hrough : ∀ p ∈ n.primeFactors,roughSiftingThreshold x ≤ (p:ℝ)) :
    (n.divisors.card:ℝ) ≤ (Real.log x)^2:=by
  let a:=Real.log (Real.log x) / Real.log x
  have hx₀:0 < x:=by linarith
  have hlog₀:0 < Real.log x:=zero_lt_one.trans hlog
  have hll₀:0 < Real.log (Real.log x):=Real.log_pos hlog
  have ha:0 ≤ a:=div_nonneg hll₀.le hlog₀.le
  have hz:(roughSiftingThreshold x)^a = Real.exp 1:=by
    rw [roughSiftingThreshold,Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx₀ _),
      Real.log_rpow hx₀]
    congr 1
    dsimp only [a]
    field_simp
  have hxpow:x^a = Real.log x:=by
    have heq:Real.log x * a = Real.log (Real.log x):=by
      dsimp only [a]
      field_simp
    rw [Real.rpow_def_of_pos hx₀,heq,Real.exp_log hlog₀]
  have hlocal (p:ℕ) (hp:p ∈ n.primeFactors) :
      ((n.factorization p:ℕ):ℝ)+1 ≤ ((p^n.factorization p:ℕ):ℝ)^a:=by
    have hp₂:(2:ℝ) ≤ (p:ℝ)^a:=calc
      _ ≤ Real.exp 1:=by simpa only [add_comm,one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)
      _ ≤ _ := hz ▸ Real.rpow_le_rpow (Real.rpow_nonneg hx₀.le _) (hrough p hp) ha
    let m:=n.factorization p
    change (m:ℝ)+1 ≤ ((p^m:ℕ):ℝ)^a
    have htwo (k:ℕ):(k:ℝ)+1 ≤ (2:ℝ)^k:=by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ,pow_succ]
        linarith [Nat.cast_nonneg (α:=ℝ) k]
    calc
      _ ≤ (2:ℝ)^m:=htwo m
      _ ≤ ((p:ℝ)^a)^m:=pow_le_pow_left₀ (by norm_num) hp₂ m
      _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          mul_comm a,Real.rpow_mul (Nat.cast_nonneg p),Real.rpow_natCast]
  have hprod:(∏ p ∈ n.primeFactors,p^n.factorization p) = n:=by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  calc
    _ = ∏ p ∈ n.primeFactors,(((n.factorization p:ℕ):ℝ)+1):=by
      rw [Nat.card_divisors hn,Nat.cast_prod]
      simp only [Nat.cast_add,Nat.cast_one]
    _ ≤ ∏ p ∈ n.primeFactors,((p^n.factorization p:ℕ):ℝ)^a :=
      prod_le_prod (fun _ _ => by positivity) hlocal
    _ = (n:ℝ)^a:=by rw [roughWeight_prod_cast_rpow,hprod]
    _ ≤ (x*x)^a :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (hnx.trans (mul_le_mul_of_nonneg_right hx hx₀.le)) ha
    _ = _ := by rw [Real.mul_rpow hx₀.le hx₀.le,hxpow,pow_two]
end H1Tail.TypeIII
end
end
/- H1BTypeIIFullLevelRoughCutoff -/
section
noncomputable section
open Filter
open scoped Topology
namespace H1Tail.TypeIII
theorem eventually_roughOrdered_integerCutoff : ∀ (B:ℕ), ∀ᶠ x:ℝ in atTop,
      let z := ⌈roughSiftingThreshold x⌉₊-1
      1 ≤ z ∧ (Real.log x)^B ≤ (z:ℝ) ∧
      (∀ N:ℝ,1 ≤ N → N ≤ x → 2*Real.exp (Real.sqrt (Real.log N)) ≤ (z:ℝ)) ∧
      ∀ p:ℕ,z < p ↔ roughSiftingThreshold x ≤ (p:ℝ) := @UpperNative204.H1Tail.TypeIII.eventually_roughOrdered_integerCutoff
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
def fullLevelShortSupport (x v:ℝ):Finset ℕ :=
  (Icc (1:ℕ) ⌊2*x^v⌋₊).filter (fun n:ℕ =>
    x^v < (n:ℝ) ∧ (n:ℝ) ≤ 2*x^v ∧ n.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x)))
end H1LowTail
end
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def κ:ℝ:=1/2000000
theorem κ_pos:0 < κ:=by norm_num [κ]
end H1Tail.Flow.PrimeBox
end
end
/- H1WuEdgeBV -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2 TwinH2.Iwaniec
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
namespace H1Tail.Uniform
def edge:ℝ:=2/5-1/100000000
end H1Tail.Uniform
end
end
/- H1WuTwoProfile -/
section
noncomputable section
open Filter Finset Real H1LowTail H1Tail.TypeIII
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def slack:ℝ:=κ/10
def gap:ℝ:=2*(slack/100)
structure Profile (t v L:ℝ):Prop where
  lo:1/3 ≤ t
  hi:t ≤ Uniform.edge
  short:t+19*κ/1000 ≤ v
  half:v ≤ 1/2
  pos:0 ≤ L
  inner:L ≤ (2-t)/3-κ-v+gap
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchPoisson -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
def chenRest (M:ℝ) (D b:ℕ):ℝ :=
  (∑' h:ℤ,dyadicCutoffPoissonRemainder (M/D) ((b:ℝ)/D) h).re
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCutoff -/
section
noncomputable section
open Finset Real Filter BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology FourierTransform ComplexConjugate
namespace H1Tail
def chenCut (M P:ℝ) (D:ℕ):ℕ:=⌊P*(D:ℝ)/M⌋₊
def chenFiniteRest (M P:ℝ) (D b:ℕ):ℝ :=
  let H:=chenCut M P D
  (∑ h ∈ Icc (-(H:ℤ)) H,dyadicCutoffPoissonRemainder (M/D) ((b:ℝ)/D) h).re
theorem chenCut_omitted {M P:ℝ} (hM:0 < M) (hP:0 < P) {D:ℕ} (hD:0 < D)
    {h:ℤ} (hh : ¬ h.natAbs ≤ chenCut M P D):P < |M/(D:ℝ)*(h:ℝ)| := by
  have hD':=Nat.cast_pos (α:=ℝ) |>.mpr hD
  have h₁:=(Nat.floor_lt (by positivity:0 ≤ P*(D:ℝ)/M)).mp (lt_of_not_ge hh)
  have hnat:(h.natAbs:ℝ) = |(h:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [hnat] at h₁
  rw [abs_mul,abs_of_pos (div_pos hM hD'),div_mul_eq_mul_div]
  exact (lt_div_iff₀ hD').mpr (by rw [mul_comm M]; exact (div_lt_iff₀ hM).mp h₁)
theorem chenFiniteRest_error (k:ℕ) :
    ∃ C > (0:ℝ), ∀ {M P:ℝ},0 < M → 0 < P → ∀ {D:ℕ},0 < D → ∀ b:ℕ,
      |chenRest M D b-chenFiniteRest M P D b| ≤ C/P^k:=by
  obtain ⟨C,hC,hdecay⟩:=schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k+2)
  refine ⟨2*C,by positivity,?_⟩
  intro M P hM hP D hD b
  let t:=M/(D:ℝ)
  let z:=(b:ℝ)/D
  let H:=chenCut M P D
  have ht:0 < t:=div_pos hM (Nat.cast_pos.mpr hD)
  have hpt (h:ℤ) : ‖dyadicPoissonTail t z H h‖ ≤ (C/P^k)*poissonNonzeroDecay t h:=by
    by_cases hh:h.natAbs ≤ H
    · simp only [dyadicPoissonTail,if_pos hh,norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    have hne:h ≠ 0:=by intro he; subst h; simp at hh
    have hpow:P^k ≤ (1+|t*(h:ℝ)|)^k:=pow_le_pow_left₀ hP.le
      ((chenCut_omitted hM hP hD hh).le.trans (le_add_of_nonneg_left zero_le_one)) k
    simp only [dyadicPoissonTail,if_neg hh,dyadicCutoffPoissonRemainder,if_neg hne,
      norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,fourier_apply,Circle.norm_coe,
      mul_one,poissonNonzeroDecay]
    calc
      _ ≤ t*(C/(1+|t*(h:ℝ)|)^(k+2)):=mul_le_mul_of_nonneg_left (hdecay _) ht.le
      _ = (C/(1+|t*(h:ℝ)|)^k)*(t/(1+|t*(h:ℝ)|)^2):=by
        simp only [pow_add,div_eq_mul_inv,mul_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hC.le (by positivity) hpow) (by positivity)
  obtain ⟨hs,hb⟩:=poissonNonzeroDecay_summable_tsum_le ht
  have hs':=(hs.mul_left (C/P^k)).of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  unfold chenRest chenFiniteRest
  rw [dyadicPoissonRemainder_eq_truncation ht z H,Complex.add_re,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs').trans ?_)
  refine (hs'.tsum_le_tsum hpt (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hb (by positivity:0 ≤ C/P^k)).trans_eq (by ring)
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchRowMass -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
def chenOuter (Q:ℝ):=(Icc 1 ⌊Q⌋₊).filter (fun q => Nat.Coprime 2 q)
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchCompanion -/
section
noncomputable section
open Finset Real H1AWu H1Transfer TwinH2.Linnik
open scoped Classical
namespace H1Tail
variable {X Q R U T z Y : ℝ} {m N q p r : ℕ} {B : Finset ℕ}
theorem chenPrimeFactors_card {r:ℕ} (hr:0 < r) :
    r.primeFactors.card ≤ r.divisors.card:=by
  exact card_le_card (fun p hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,hr.ne'⟩)
theorem chenCommonPrime {r s:ℕ} (hr:0 < r) (h : ¬r.Coprime s) :
    ∃ p ∈ r.primeFactors,p ∣ s:=by
  have hn:r.gcd s ≠ 1:=h
  obtain ⟨p,hp,hg⟩:=Nat.exists_prime_and_dvd hn
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hg.trans (Nat.gcd_dvd_left ..),hr.ne'⟩,
    hg.trans (Nat.gcd_dvd_right ..)⟩
end H1Tail
end
end
/- H1WuEqualKernel -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def hit (q y:ℕ):ℝ:=if q ∣ y+2 then 1 else 0
def plain (q r n y:ℕ):ℝ :=
  hit (q*r) y-(if n.Coprime r then 1/(r:ℝ) else 0)*hit q y
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchBand -/
section
noncomputable section
open Finset Real
open scoped Classical
namespace H1Tail
def chenBlock (L c:ℕ) (v:ℕ → ℝ) (n:ℕ):ℝ:=if n/L = c then v n else 0
theorem chenBlock_pair {C L n:ℕ} (hn:n/L < C) (v w:ℕ → ℝ) (k:ℕ) :
    (∑ c ∈ range C,chenBlock L c v n*chenBlock L c w k) =
      if n/L = k/L then v n*w k else 0:=by
  rw [sum_eq_single_of_mem (n/L) (mem_range.mpr hn)]
  · simp only [chenBlock,if_true,mul_ite,mul_zero,eq_comm]
  · intro c _ hne
    simp [chenBlock,Ne.symm hne]
end H1Tail
end
end
/- H1WuEqualSpacing -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem hit_iff (q m n:ℕ) :
    Int.ModEq q ((m:ℤ)*n) (-2) ↔ q ∣ m*n+2:=by
  constructor
  · intro h
    have h':(q:ℤ) ∣ ((m*n+2:ℕ):ℤ):=by
      simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        dvd_neg.mpr (Int.modEq_iff_dvd.mp h)
    exact_mod_cast h'
  · intro h
    have h':(q:ℤ) ∣ ((m*n+2:ℕ):ℤ):=by exact_mod_cast h
    apply Int.modEq_iff_dvd.mpr
    apply dvd_neg.mp
    simpa only [neg_sub,sub_neg_eq_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h'
theorem hit_coprime {q m k:ℕ} (ho:Nat.Coprime 2 q) (h:q ∣ m*k+2) :
    m.Coprime q ∧ k.Coprime q :=
  coprime_of_product_congruent (a := -2) (q:=q) (by exact ho) ((hit_iff q m k).mpr h)
theorem hit_difference {q m k j:ℕ} (ho:Nat.Coprime 2 q)
    (hk:q ∣ m*k+2) (hj:q ∣ m*j+2) (hkj:k ≤ j):q ∣ j-k:=by
  have hc:=(hit_coprime ho hk).1
  have h:m*k+2 ≡ m*j+2 [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr hk).trans (Nat.modEq_zero_iff_dvd.mpr hj).symm
  exact (Nat.modEq_iff_dvd' hkj).mp (Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one
    (Nat.ModEq.add_right_cancel' 2 h))
theorem spaced_card {V:Finset ℕ} {A L D:ℕ} (hD:0 < D)
    (hV : ∀ k ∈ V,A ≤ k ∧ k ≤ A+L)
    (hp : ∀ k ∈ V, ∀ j ∈ V,k ≤ j → D ∣ j-k) :
    (V.card:ℝ) ≤ (L:ℝ)/D+1:=by
  let f (k:ℕ):=(k-A)/D
  have he (k:ℕ) (hk:k ∈ V) (j:ℕ) (hj:j ∈ V) (hkj:k ≤ j)
      (hf:f k = f j):k = j:=by
    have h₁:=(hV _ hk).1
    have h₂:=(hV _ hj).1
    have h:k-A ≡ j-A [MOD D]:=by
      apply (Nat.modEq_iff_dvd' (Nat.sub_le_sub_right hkj A)).mpr
      rw [show j-A-(k-A) = j-k by omega]
      exact hp k hk j hj hkj
    have hm:(k-A)%D+D*((k-A)/D) = (j-A)%D+D*((j-A)/D):=by
      rw [show (k-A)%D = (j-A)%D from h,show (k-A)/D = (j-A)/D from hf]
    rw [Nat.mod_add_div,Nat.mod_add_div] at hm
    omega
  have hi:Set.InjOn f V:=by
    intro k hk j hj hf
    rcases le_total k j with h|h
    · exact he _ hk _ hj h hf
    · exact (he _ hj _ hk h hf.symm).symm
  have hsub:V.image f ⊆ range (L/D+1):=by
    intro i hi
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hi
    have hk':=hV k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega:k-A ≤ L)))
  have hcard:V.card ≤ L/D+1:=(card_image_iff.mpr hi).symm.trans_le
    ((card_le_card hsub).trans_eq (card_range _))
  have hdiv:((L/D:ℕ):ℝ) ≤ (L:ℝ)/D:=by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hD)).mpr
    exact_mod_cast Nat.div_mul_le_self L D
  exact (Nat.cast_le.mpr hcard).trans (by push_cast; gcongr)
theorem block_interval {L:ℕ} (hL:0 < L) (n k:ℕ) (h:n/L = k/L) :
    L*(n/L) ≤ k ∧ k ≤ L*(n/L)+L:=by
  rw [h]
  have:=Nat.mod_lt k hL
  have:=Nat.mod_add_div k L
  omega
theorem hit_count {B:Finset ℕ} {A L q p:ℕ}
    (hB : ∀ k ∈ B,A ≤ k ∧ k ≤ A+L) (hq:0 < q) (ho:Nat.Coprime 2 q)
    (hp:0 < p) (m:ℕ) :
    (∑ k ∈ B,if p ∣ k then |hit q (m*k)| else 0) ≤ (L:ℝ)/(q*p:ℕ)+1:=by
  let V:=(B.filter fun k => p ∣ k).filter fun k => q ∣ m*k+2
  have he (k:ℕ) : |hit q (m*k)| = if q ∣ m*k+2 then (1:ℝ) else 0:=by
    unfold hit
    split_ifs <;> simp
  rw [← sum_filter]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine spaced_card (V:=V) (A:=A) (Nat.mul_pos hq hp)
    (fun k hk => hB k (mem_filter.mp (mem_filter.mp hk).1).1) ?_
  intro k hk j hj hkj
  obtain ⟨hk,hkq⟩:=mem_filter.mp hk
  obtain ⟨hj,hjq⟩:=mem_filter.mp hj
  have hpk:=(mem_filter.mp hk).2
  have hc:=((hit_coprime ho hkq).2.of_dvd_left hpk).symm
  exact hc.mul_dvd_of_dvd_of_dvd (hit_difference ho hkq hjq hkj)
    (Nat.dvd_sub (mem_filter.mp hj).2 hpk)
theorem hit_count_all {B:Finset ℕ} {A L q:ℕ}
    (hB : ∀ k ∈ B,A ≤ k ∧ k ≤ A+L) (hq:0 < q) (ho:Nat.Coprime 2 q) (m:ℕ) :
    (∑ k ∈ B, |hit q (m*k)|) ≤ (L:ℝ)/q+1:=by
  simpa only [one_dvd,if_true,mul_one] using hit_count hB hq ho Nat.one_pos m
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualDivisors -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem rough_family_card {x:ℝ} (hx:2 ≤ x) (hl:1 < log x)
    {y:ℕ} (hy:0 < y) (hxy:(y:ℝ) ≤ 2*x)
    {S:Finset ℕ} (hd : ∀ d ∈ S,d ∣ y)
    (hr : ∀ d ∈ S, ∀ p ∈ d.primeFactors,roughSiftingThreshold x ≤ (p:ℝ)) :
    (S.card:ℝ) ≤ (log x)^2:=by
  let D:=Nat.gcd y (∏ d ∈ S,d)
  have hD:0 < D:=Nat.gcd_pos_of_pos_left _ hy
  have hs:S ⊆ D.divisors:=by
    intro d hd'
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (hd _ hd') (dvd_prod_of_mem (fun i => i) hd'),hD.ne'⟩
  have hDX:(D:ℝ) ≤ 2*x :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hy (Nat.gcd_dvd_left _ _))).trans hxy
  refine (Nat.cast_le.mpr (card_le_card hs)).trans
    (balancedSparse_roughOrdered_divisors_le_log_sq hx hl hD.ne' hDX ?_)
  intro p hp
  have hp':=Nat.prime_of_mem_primeFactors hp
  have hpD:p ∣ ∏ d ∈ S,d :=
    (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨d,hds,hpd⟩:=((Nat.prime_iff.mp hp').dvd_finsetProd_iff (fun i => i)).mp hpD
  exact hr d hds p (Nat.mem_primeFactors.mpr ⟨hp',hpd,(Nat.pos_of_dvd_of_pos (hd _ hds) hy).ne'⟩)
theorem rough_hit_total {x:ℝ} (hx:2 ≤ x) (hl:1 < log x)
    {S:Finset ℕ} (hr : ∀ d ∈ S, ∀ p ∈ d.primeFactors,roughSiftingThreshold x ≤ (p:ℝ))
    (q y:ℕ) (hxy:(y:ℝ)+2 ≤ 2*x) :
    (∑ r ∈ S, |hit (q*r) y|) ≤ (log x)^2*|hit q y| := by
  by_cases hd:q ∣ y+2
  · let V:=S.filter fun r => q*r ∣ y+2
    have he (r:ℕ) : |hit (q*r) y| = if q*r ∣ y+2 then (1:ℝ) else 0:=by
      unfold hit
      split_ifs <;> simp
    simp_rw [he]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hit,if_pos hd,abs_one,mul_one]
    exact rough_family_card hx hl (show 0 < y+2 by omega) (by push_cast; exact hxy)
      (S:=V) (fun r h => (dvd_mul_left _ _).trans (mem_filter.mp h).2)
      (fun r h => hr r (mem_filter.mp h).1)
  have ht (r:ℕ):hit (q*r) y = 0 :=
    if_neg (fun h => hd ((dvd_mul_right _ _).trans h))
  simp only [ht,abs_zero,sum_const_zero]
  positivity
theorem rough_n_card {x:ℝ} (hx:2 ≤ x) (hl:1 < log x)
    {n:ℕ} (hn:0 < n) (hnx:(n:ℝ) ≤ 2*x)
    (hr : ∀ p ∈ n.primeFactors,roughSiftingThreshold x ≤ (p:ℝ)) :
    (n.primeFactors.card:ℝ) ≤ (log x)^2 :=
  (Nat.cast_le.mpr (chenPrimeFactors_card hn)).trans
    (balancedSparse_roughOrdered_divisors_le_log_sq hx hl hn.ne' hnx hr)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualSplit -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def oddPart (V:Finset ℕ):=V.filter fun q => (2:ℕ).Coprime q
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuWideFold -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open H1Head.Pascadi H1AWu
def pad:ℝ:=gap/2
theorem pad_range:0 < pad ∧ pad < 1/8:=by norm_num [pad,gap,slack,κ]
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualCost -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem card_scale {S:Finset ℕ} {Z:ℝ} (hZ:0 ≤ Z)
    (hS : ∀ m ∈ S,0 < m ∧ (m:ℝ) ≤ Z):(S.card:ℝ) ≤ Z:=by
  have hsub:S ⊆ Icc 1 ⌊Z⌋₊ := fun m hm =>
    mem_Icc.mpr ⟨(hS m hm).1,Nat.le_floor (hS m hm).2⟩
  have hs:S.card ≤ ⌊Z⌋₊ := (card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  exact (Nat.cast_le.mpr hs).trans (Nat.floor_le hZ)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualRow -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
open H1AWu TwinH2.Linnik
structure RowData (B S:Finset ℕ) (m:ℕ) (X Z T:ℝ):Prop where
  scale:2 ≤ X
  large:1 < log X
  logs:(log X)^2 ≤ T
  harm:1+log X ≤ T
  prod : ∀ k ∈ B,((m*k:ℕ):ℝ)+2 ≤ 2*X
  inner : ∀ s ∈ S,0 < s ∧ (s:ℝ) ≤ X ∧ Nat.Coprime 2 s ∧
    ∀ p ∈ s.primeFactors,roughSiftingThreshold X ≤ (p:ℝ)
  zpos:0 < Z
  short : ∀ n ∈ B,0 < n ∧ (n.primeFactors.card:ℝ) ≤ T ∧
    ∀ p ∈ n.primeFactors,Z ≤ (p:ℝ)
  rough : ∀ s ∈ S, ∀ p ∈ s.primeFactors,Z ≤ (p:ℝ)
variable {B S : Finset ℕ} {m q k p : ℕ} {X Z T : ℝ}
theorem RowData.nonneg (h:RowData B S m X Z T):0 ≤ T :=
  (sq_nonneg _).trans h.logs
theorem RowData.div_mass (h:RowData B S m X Z T) (hp:0 < p) :
    (∑ s ∈ S.filter (fun s => p ∣ s),1/(s:ℝ)) ≤ T/p:=by
  have hx:1 ≤ X:=by linarith only [h.scale]
  have hX:1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  have hX':(1:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hX
  have hh:commonHarmonic ⌊X⌋₊ ≤ T :=
    (BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log ⌊X⌋₊).trans
      ((add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hX')
        (Nat.floor_le (zero_le_one.trans hx)))).trans h.harm)
  have hs:S ⊆ Icc 1 ⌊X⌋₊ := fun s hs =>
    mem_Icc.mpr ⟨(h.inner _ hs).1,Nat.le_floor (h.inner _ hs).2.1⟩
  rw [sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split_ifs <;> positivity)).trans ?_
  exact (sum_one_div_multiples_le _ _ hp).trans (div_le_div_of_nonneg_right hh (by positivity))
theorem RowData.div_hits (h:RowData B S m X Z T) (hk:k ∈ B) (q p:ℕ) :
    (∑ s ∈ S.filter (fun s => p ∣ s), |hit (q*s) (m*k)|) ≤ T*|hit (q*p) (m*k)| := by
  by_cases hx:q*p ∣ m*k+2
  · have he:hit q (m*k) = hit (q*p) (m*k):=by
      rw [hit,hit,if_pos hx,if_pos ((dvd_mul_right q p).trans hx)]
    refine (rough_hit_total h.scale h.large (S:=S.filter fun s => p ∣ s)
      (fun s hs => (h.inner s (mem_filter.mp hs).1).2.2.2) q (m*k) (h.prod _ hk)).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right h.logs (abs_nonneg _)
  have hz (s:ℕ) (hs:s ∈ S.filter (fun s => p ∣ s)):hit (q*s) (m*k) = 0 :=
    if_neg (fun hy => hx ((Nat.mul_dvd_mul_left q (mem_filter.mp hs).2).trans hy))
  rw [sum_eq_zero (fun s hs => by rw [hz s hs,abs_zero])]
  exact mul_nonneg h.nonneg (abs_nonneg _)
theorem RowData.div_plain (h:RowData B S m X Z T) (hk:k ∈ B) (q:ℕ) (hp:0 < p) :
    (∑ s ∈ S.filter (fun s => p ∣ s), |plain q s k (m*k)|) ≤
      T*|hit (q*p) (m*k)| + T/p*|hit q (m*k)| := by
  refine le_trans ?_ (add_le_add (h.div_hits hk q p)
    (mul_le_mul_of_nonneg_right (h.div_mass hp) (abs_nonneg _)))
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split_ifs
  · exact (abs_of_nonneg (by positivity:0 ≤ 1/(s:ℝ))).le
  · rw [abs_zero]; positivity
theorem RowData.all_plain (h:RowData B S m X Z T) (hk:k ∈ B) (q:ℕ) :
    (∑ s ∈ S, |plain q s k (m*k)|) ≤ 2*T*|hit q (m*k)| := by
  have hh:=h.div_plain hk q Nat.one_pos
  simp only [one_dvd,filter_true,mul_one,Nat.cast_one,div_one] at hh
  exact hh.trans_eq (by ring)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualCompanion -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S K : Finset ℕ} {m q p A L : ℕ} {X Z T : ℝ}
theorem RowData.mass (h:RowData B S m X Z T) (hK:K ⊆ B)
    (hk : ∀ k ∈ K,A ≤ k ∧ k ≤ A+L) (hq:0 < q) (ho:Nat.Coprime 2 q) :
    (∑ k ∈ K, ∑ s ∈ S, |plain q s k (m*k)|) ≤ 2*T*((L:ℝ)/q+1):=by
  have ht:=h.nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit_count_all hk hq ho m) (by positivity:0 ≤ 2*T))
  rw [mul_sum]
  exact sum_le_sum fun k hkk => h.all_plain (hK hkk) q
theorem RowData.short_pair (h:RowData B S m X Z T) (hK:K ⊆ B)
    (hk : ∀ k ∈ K,A ≤ k ∧ k ≤ A+L) (hq:0 < q) (ho:Nat.Coprime 2 q)
    (hp:0 < p) (hpz:Z ≤ (p:ℝ)) :
    (q:ℝ)*(∑ k ∈ K, ∑ s ∈ S,if p ∣ k then |plain q s k (m*k)| else 0) ≤
      2*T*((L:ℝ)/Z+q):=by
  have ht:=h.nonneg
  have hq':(0:ℝ) < q:=Nat.cast_pos.mpr hq
  have hp':(0:ℝ) < p:=Nat.cast_pos.mpr hp
  have hs:(∑ k ∈ K, ∑ s ∈ S,if p ∣ k then |plain q s k (m*k)| else 0) ≤
      2*T*((L:ℝ)/(q*p:ℕ)+1):=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hit_count hk hq ho hp m) (by positivity:0 ≤ 2*T))
    rw [mul_sum]
    apply sum_le_sum
    intro k hkk
    by_cases hd:p ∣ k
    · simp only [if_pos hd]; exact h.all_plain (hK hkk) q
    · simp only [if_neg hd,sum_const_zero,mul_zero,le_refl]
  refine (mul_le_mul_of_nonneg_left hs hq'.le).trans ?_
  rw [Nat.cast_mul,mul_left_comm (q:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,mul_one,show (q:ℝ)*((L:ℝ)/(q*p:ℝ)) = (L:ℝ)/p by field_simp]
  exact add_le_add (div_le_div_of_nonneg_left (Nat.cast_nonneg _) h.zpos hpz) le_rfl
theorem RowData.inner_pair (h:RowData B S m X Z T) (hK:K ⊆ B)
    (hk : ∀ k ∈ K,A ≤ k ∧ k ≤ A+L) (hq:0 < q) (ho:Nat.Coprime 2 q)
    (hp:0 < p) (hpo:Nat.Coprime 2 p) (hpz:Z ≤ (p:ℝ)) :
    (q:ℝ)*(∑ k ∈ K, ∑ s ∈ S,if p ∣ s then |plain q s k (m*k)| else 0) ≤
      2*T*((L:ℝ)/Z+q):=by
  have ht:=h.nonneg
  have hq':(0:ℝ) < q:=Nat.cast_pos.mpr hq
  have hp':(0:ℝ) < p:=Nat.cast_pos.mpr hp
  have hp₁:(1:ℝ) ≤ p:=by exact_mod_cast hp
  have hs:(∑ k ∈ K, ∑ s ∈ S,if p ∣ s then |plain q s k (m*k)| else 0) ≤
      T*((L:ℝ)/(q*p:ℕ)+1)+T/p*((L:ℝ)/q+1):=by
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (hit_count_all hk (Nat.mul_pos hq hp) (ho.mul_right hpo) m) ht)
      (mul_le_mul_of_nonneg_left (hit_count_all hk hq ho m) (by positivity:0 ≤ T/p)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun k hkk => by rw [← sum_filter]; exact h.div_plain (hK hkk) q hp
  refine (mul_le_mul_of_nonneg_left hs hq'.le).trans ?_
  rw [Nat.cast_mul]
  calc
    _ = T*((L:ℝ)/p+q)+T*((L:ℝ)/p+(q:ℝ)/p):=by field_simp
    _ ≤ T*((L:ℝ)/Z+q)+T*((L:ℝ)/Z+q):=by
      have hh:=div_le_div_of_nonneg_left (Nat.cast_nonneg L) h.zpos hpz
      have hq₁:=div_le_self hq'.le hp₁
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) ht)
        (mul_le_mul_of_nonneg_left (add_le_add hh hq₁) ht)
    _ = _ := by ring
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualSquare -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def row (B S:Finset ℕ) (v g:ℕ → ℝ) (q m:ℕ):ℝ :=
  ∑ n ∈ B, ∑ r ∈ S,v n*g r*plain q r n (m*n)
def energy (B S:Finset ℕ) (v g:ℕ → ℝ) (M Q:ℝ):ℝ :=
  ∑ q ∈ chenOuter Q,(q:ℝ)*∑ m ∈ dyadicCutoffNatSupport M,
    scaledDyadicCutoff M m*(row B S v g q m)^2
def bandEnergy (B S:Finset ℕ) (v g:ℕ → ℝ) (M Q:ℝ) (L C:ℕ):ℝ :=
  ∑ c ∈ range C,energy B S (chenBlock L c v) g M Q
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchPlainWave -/
section
noncomputable section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
def chenBaseMean (M:ℝ) (q n k:ℕ):ℝ :=
  if WCompatible q q n k then M/q*dyadicCutoffMass else 0
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchShift -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
def chenShiftWindow (M P:ℝ) (a:ℤ) (d e n k:ℕ):ℝ :=
  let H:=chenCut M P (d.lcm e)
  if WCompatible d e n k then
    (∑ h ∈ Icc (-(H:ℤ)) H,wPoissonFrequency M a d e n k h).re else 0
def chenShiftFour (M P:ℝ) (a:ℤ) (q r s n k:ℕ):ℝ :=
  chenShiftWindow M P a (q*r) (q*s) n k-
    1/(s:ℝ)*chenShiftWindow M P a (q*r) q n k-
    1/(r:ℝ)*chenShiftWindow M P a q (q*s) n k+
    1/(r:ℝ)*(1/(s:ℝ))*chenShiftWindow M P a q q n k
end H1Tail
end
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwitchFree -/
section
noncomputable section
open Finset Real H1AWu H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical
namespace H1Tail
def chenFreeGate (L r s n k:ℕ):Prop :=
  n/L = k/L ∧ n.Coprime k ∧ r.Coprime s ∧
    n.Coprime r ∧ k.Coprime s
def chenFreeSum (B S:Finset ℕ) (v g:ℕ → ℝ) (Q:ℝ) (L:ℕ)
    (F:ℕ → ℕ → ℕ → ℕ → ℕ → ℝ):ℝ :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S,
    ∑ k ∈ B, ∑ s ∈ S,
      if chenFreeGate L r s n k then (q:ℝ)*(v n*v k)*(g r*g s)*F q r s n k else 0
def chenFreeEnergy (B S:Finset ℕ) (v g:ℕ → ℝ) (M Q:ℝ) (L:ℕ)
    (P:ℝ) (a:ℤ):ℝ :=
  chenFreeSum B S v g Q L (chenShiftFour M P a)
theorem chenFreeSum_sub (B S:Finset ℕ) (v g:ℕ → ℝ) (Q:ℝ) (L:ℕ)
    (F G:ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    chenFreeSum B S v g Q L F - chenFreeSum B S v g Q L G =
      chenFreeSum B S v g Q L (fun q r s n k => F q r s n k - G q r s n k):=by
  simp only [chenFreeSum,← sum_sub_distrib]
  refine sum_congr rfl (fun q _ => sum_congr rfl (fun n _ => sum_congr rfl (fun r _ =>
    sum_congr rfl (fun k _ => sum_congr rfl (fun s _ => ?_)))))
  split_ifs <;> ring
end H1Tail
end
end
/- H1WuEqualWave -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem hit_int (q m n:ℕ) :
    hit q (m*n) = if Int.ModEq q ((m:ℤ)*n) (-2) then 1 else 0:=by
  simp only [hit,hit_iff]
def indicator (d e n k m:ℕ):ℝ :=
  if Int.ModEq d ((m:ℤ)*n) (-2) ∧ Int.ModEq e ((m:ℤ)*k) (-2) then 1 else 0
def modes (M:ℝ) (d e n k:ℕ):ℝ :=
  if WCompatible d e n k then (∑' h:ℤ,wPoissonFrequency M (-2) d e n k h).re else 0
theorem compatible_neg {d e n k m:ℕ} (hd:0 < d)
    (hdo:Nat.Coprime 2 d) (heo:Nat.Coprime 2 e)
    (h₁:Int.ModEq d ((m:ℤ)*n) (-2)) (h₂:Int.ModEq e ((m:ℤ)*k) (-2)) :
    WCompatible d e n k :=
  ⟨(coprime_of_product_congruent (a := -2) (q:=d) (by exact hdo) h₁).2,
    (coprime_of_product_congruent (a := -2) (q:=e) (by exact heo) h₂).2,
    product_congruences_compatible (a := -2) hd (by exact hdo) h₁ h₂⟩
theorem plain_zero {q r n:ℕ} (hqo:Nat.Coprime 2 q) (hro:Nat.Coprime 2 r)
    (hn : ¬ n.Coprime r) (m:ℕ):plain q r n (m*n) = 0:=by
  have he : ¬Int.ModEq (q*r:ℕ) ((m:ℤ)*n) (-2):=by
    intro h
    exact hn ((coprime_of_product_congruent (a := -2) (q:=q*r)
      (by exact (hqo.mul_right hro).gcd_eq_one) h).2.of_dvd_right (dvd_mul_left r q))
  rw [plain,hit_int,if_neg he,if_neg hn,zero_mul,sub_zero]
def hitPair (M:ℝ) (d e n k:ℕ):ℝ :=
  ∑ m ∈ dyadicCutoffNatSupport M,scaledDyadicCutoff M m*(hit d (m*n)*hit e (m*k))
theorem hitPair_eq {M:ℝ} (hM:0 < M) {d e:ℕ} (hd:0 < d) (he:0 < e)
    (hdo:Nat.Coprime 2 d) (heo:Nat.Coprime 2 e) (n k:ℕ) :
    hitPair M d e n k =
      (if WCompatible d e n k then M/(d.lcm e:ℝ)*dyadicCutoffMass else 0)+
        modes M d e n k:=by
  have hid (m:ℕ):hit d (m*n)*hit e (m*k) = indicator d e n k m:=by
    rw [hit_int,hit_int,indicator]
    split_ifs <;> first | ring1 | tauto
  unfold hitPair
  simp_rw [hid]
  by_cases hc:WCompatible d e n k
  · have hw:(∑ m ∈ dyadicCutoffNatSupport M,scaledDyadicCutoff M m*indicator d e n k m) =
        productProgressionWeight (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m) (-2) d e n k:=by
      simp only [productProgressionWeight,indicator,mul_ite,mul_one,mul_zero]
    rw [hw,productProgressionWeight_eq_main_add_fourier hM (-2) hd.ne' he.ne' hc,
      modes,if_pos hc,if_pos hc]
  · have hz (m:ℕ):indicator d e n k m = 0 :=
      if_neg (fun h => hc (compatible_neg hd hdo heo h.1 h.2))
    simp only [hz,mul_zero,sum_const_zero,modes,if_neg hc,add_zero]
theorem hitPair_common {M:ℝ} (hM:0 < M) {q r s n k:ℕ}
    (hq:0 < q) (hr:0 < r) (hs:0 < s)
    (hqo:Nat.Coprime 2 q) (hro:Nat.Coprime 2 r) (hso:Nat.Coprime 2 s)
    (hc:r.Coprime s) (hn:n.Coprime r) (hk:k.Coprime s) :
    hitPair M (q*r) (q*s) n k =
      1/(r:ℝ)*(1/(s:ℝ))*chenBaseMean M q n k+modes M (q*r) (q*s) n k:=by
  have he:WCompatible (q*r) (q*s) n k ↔ WCompatible q q n k:=by
    simp only [WCompatible,Nat.coprime_mul_iff_right,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one,
      Nat.gcd_self]
    tauto
  rw [hitPair_eq hM (Nat.mul_pos hq hr) (Nat.mul_pos hq hs)
    (hqo.mul_right hro) (hqo.mul_right hso),chenBaseMean,Nat.lcm_mul_left,hc.lcm_eq_mul]
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv]
  split_ifs <;> first | ring1 | tauto
def plainWave (M:ℝ) (q r s n k:ℕ):ℝ :=
  if n.Coprime r ∧ k.Coprime s then
    modes M (q*r) (q*s) n k-1/(s:ℝ)*modes M (q*r) q n k-
    1/(r:ℝ)*modes M q (q*s) n k+1/(r:ℝ)*(1/(s:ℝ))*modes M q q n k
  else 0
theorem plainWave_eq {M:ℝ} (hM:0 < M) {q r s:ℕ}
    (hq:0 < q) (hr:0 < r) (hs:0 < s)
    (hqo:Nat.Coprime 2 q) (hro:Nat.Coprime 2 r) (hso:Nat.Coprime 2 s)
    (hc:r.Coprime s) (n k:ℕ) :
    (∑ m ∈ dyadicCutoffNatSupport M,scaledDyadicCutoff M m*
      (plain q r n (m*n)*plain q s k (m*k))) = plainWave M q r s n k:=by
  by_cases hn:n.Coprime r
  swap
  · simp [plain_zero hqo hro hn,plainWave,hn]
  by_cases hk:k.Coprime s
  swap
  · simp [plain_zero hqo hso hk,plainWave,hk]
  have h₁:=hitPair_common hM hq hr hs hqo hro hso hc hn hk
  have h₂:=hitPair_common hM hq hr Nat.one_pos hqo hro (Nat.coprime_one_right 2)
    (Nat.coprime_one_right _) hn (Nat.coprime_one_right k)
  have h₃:=hitPair_common hM hq Nat.one_pos hs hqo (Nat.coprime_one_right 2) hso
    (Nat.coprime_one_left _) (Nat.coprime_one_right n) hk
  have h₄:=hitPair_common hM hq Nat.one_pos Nat.one_pos hqo
    (Nat.coprime_one_right 2) (Nat.coprime_one_right 2) (Nat.coprime_one_left _)
    (Nat.coprime_one_right n) (Nat.coprime_one_right k)
  simp only [mul_one,Nat.cast_one,div_one,one_mul] at h₂ h₃ h₄
  calc
    _ = hitPair M (q*r) (q*s) n k-1/(s:ℝ)*hitPair M (q*r) q n k-
        1/(r:ℝ)*hitPair M q (q*s) n k+1/(r:ℝ)*(1/(s:ℝ))*hitPair M q q n k:=by
      simp only [hitPair,plain,if_pos hn,if_pos hk,mul_sum,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [plainWave,if_pos ⟨hn,hk⟩,h₁,h₂,h₃,h₄]
      ring
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualWindow -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem window_error {M P E:ℝ} (hE:0 ≤ E)
    (h : ∀ {D:ℕ},0 < D → ∀ b, |chenRest M D b-chenFiniteRest M P D b| ≤ E)
    {d e:ℕ} (hd:0 < d) (he:0 < e) (n k:ℕ) :
    |modes M d e n k-chenShiftWindow M P (-2) d e n k| ≤ E:=by
  let D:=d.lcm e
  have hD:0 < D:=Nat.lcm_pos hd he
  let b:=productCRTResidue d e n k (-2)
  let u:=(b%D).toNat
  have hmod:Int.ModEq D b u:=by
    have hD':0 < (D:ℤ):=by exact_mod_cast hD
    unfold Int.ModEq u
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hD'.ne'),Int.emod_emod]
  have hcircle:=wPhase_circle_eq_of_modEq hD hmod
  rw [Int.cast_natCast] at hcircle
  have hp (j:ℤ):wPoissonFrequency M (-2) d e n k j =
      dyadicCutoffPoissonRemainder (M/D) ((u:ℝ)/D) j:=by
    unfold wPoissonFrequency dyadicCutoffPoissonRemainder
    rw [hcircle]
  by_cases hc:WCompatible d e n k
  · simp only [modes,chenShiftWindow,if_pos hc,hp]
    exact h hD u
  · simpa only [modes,chenShiftWindow,if_neg hc,sub_zero,abs_zero] using hE
theorem wave_error {M P E:ℝ} (hE:0 ≤ E)
    (h : ∀ {D:ℕ},0 < D → ∀ b, |chenRest M D b-chenFiniteRest M P D b| ≤ E)
    {q r s:ℕ} (hq:0 < q) (hr:0 < r) (hs:0 < s)
    {n k:ℕ} (hn:n.Coprime r) (hk:k.Coprime s) :
    |plainWave M q r s n k-chenShiftFour M P (-2) q r s n k| ≤ 4*E:=by
  have hqr:=Nat.mul_pos hq hr
  have hqs:=Nat.mul_pos hq hs
  have h₁:=window_error hE h hqr hqs n k
  have h₂:=window_error hE h hqr hq n k
  have h₃:=window_error hE h hq hqs n k
  have h₄:=window_error hE h hq hq n k
  have hr₁ : |1/(r:ℝ)| ≤ 1:=by
    rw [abs_of_nonneg (by positivity:0 ≤ 1/(r:ℝ))]
    exact div_le_self zero_le_one (by exact_mod_cast hr)
  have hs₁ : |1/(s:ℝ)| ≤ 1:=by
    rw [abs_of_nonneg (by positivity:0 ≤ 1/(s:ℝ))]
    exact div_le_self zero_le_one (by exact_mod_cast hs)
  have hprod : |1/(r:ℝ)*(1/(s:ℝ))| ≤ 1:=by
    rw [abs_mul]
    exact (mul_le_mul hr₁ hs₁ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  let F (d e:ℕ):=modes M d e n k-chenShiftWindow M P (-2) d e n k
  have he:plainWave M q r s n k-chenShiftFour M P (-2) q r s n k =
      F (q*r) (q*s)-1/(s:ℝ)*F (q*r) q-1/(r:ℝ)*F q (q*s)+1/(r:ℝ)*(1/(s:ℝ))*F q q:=by
    rw [plainWave,if_pos ⟨hn,hk⟩,chenShiftFour]
    unfold F
    ring
  have hm {a b:ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ E) : |a*b| ≤ E:=by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ (hm hs₁ h₂)))
      (hm hr₁ h₃))) (hm hprod h₄)).trans_eq ?_)
  ring
theorem wave_window (j:ℕ) :
    ∃ C > (0:ℝ), ∀ {M P:ℝ},0 < M → 0 < P →
      ∀ {q r s n k:ℕ},0 < q → 0 < r → 0 < s → n.Coprime r → k.Coprime s →
      |plainWave M q r s n k-chenShiftFour M P (-2) q r s n k| ≤ C/P^j:=by
  obtain ⟨C,hC,h⟩:=chenFiniteRest_error j
  refine ⟨4*C,by positivity,?_⟩
  intro M P hM hP q r s n k hq hr hs hn hk
  exact (wave_error (by positivity:0 ≤ C/P^j) (h hM hP) hq hr hs hn hk).trans_eq (by ring)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1WuEqualContinuation -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {m q r n L : ℕ} {X Z T : ℝ}
def missed (B S:Finset ℕ) (L m q n r:ℕ):ℝ :=
  ∑ k ∈ B, ∑ s ∈ S,if n/L = k/L ∧ ¬(n.Coprime k ∧ r.Coprime s) then
    |plain q s k (m*k)| else 0
theorem RowData.missed_bound (h:RowData B S m X Z T) (hL:0 < L)
    (hq:0 < q) (ho:Nat.Coprime 2 q) (hn:n ∈ B) (hr:r ∈ S) :
    (q:ℝ)*missed B S L m q n r ≤ 4*T^2*((L:ℝ)/Z+q):=by
  let K:=B.filter fun k => n/L = k/L
  let D:=2*T*((L:ℝ)/Z+q)
  have ht:=h.nonneg
  have hz:=h.zpos
  have hD:0 ≤ D:=by dsimp only [D]; positivity
  have hK:K ⊆ B:=filter_subset _ _
  have hI (k:ℕ) (hk:k ∈ K):=block_interval hL n k (mem_filter.mp hk).2
  obtain ⟨hn₀,hnc,hnz⟩:=h.short _ hn
  obtain ⟨hr₀,hrx,hro,hrough⟩:=h.inner _ hr
  have hrc:(r.primeFactors.card:ℝ) ≤ T :=
    (rough_n_card h.scale h.large hr₀ (hrx.trans (by linarith only [h.scale])) hrough).trans h.logs
  let F (k s:ℕ) := |plain q s k (m*k)|
  let G (p k s:ℕ):=if p ∣ k then F k s else 0
  let H (p k s:ℕ):=if p ∣ s then F k s else 0
  have hG (p k s:ℕ):0 ≤ G p k s:=by unfold G F; split_ifs <;> positivity
  have hH (p k s:ℕ):0 ≤ H p k s:=by unfold H F; split_ifs <;> positivity
  have hsmall (k s:ℕ) :
      (if ¬(n.Coprime k ∧ r.Coprime s) then F k s else 0) ≤
        (∑ p ∈ n.primeFactors,G p k s)+(∑ p ∈ r.primeFactors,H p k s):=by
    have hg:=sum_nonneg (s:=n.primeFactors) (fun p _ => hG p k s)
    have hh:=sum_nonneg (s:=r.primeFactors) (fun p _ => hH p k s)
    split
    next hb =>
      rcases not_and_or.mp hb with hb|hb
      · obtain ⟨p,hp,hpk⟩:=chenCommonPrime hn₀ hb
        refine le_trans ?_ (le_add_of_le_of_nonneg
          (single_le_sum (fun p _ => hG p k s) hp) hh)
        exact (if_pos hpk:G p k s = F k s).ge
      · obtain ⟨p,hp,hps⟩:=chenCommonPrime hr₀ hb
        refine le_trans ?_ (le_add_of_nonneg_of_le hg
          (single_le_sum (fun p _ => hH p k s) hp))
        exact (if_pos hps:H p k s = F k s).ge
    next => exact add_nonneg hg hh
  have hbase:missed B S L m q n r =
      ∑ k ∈ K, ∑ s ∈ S,if ¬(n.Coprime k ∧ r.Coprime s) then F k s else 0:=by
    unfold missed K
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    by_cases hc:n/L = k/L
    · simp only [hc,true_and,if_true,F]
    · simp only [hc,false_and,if_false,sum_const_zero]
  have htot (V:Finset ℕ) (f:ℕ → ℕ → ℕ → ℝ) (hc:(V.card:ℝ) ≤ T)
      (hh : ∀ p ∈ V,(q:ℝ)*(∑ k ∈ K, ∑ s ∈ S,f p k s) ≤ D) :
      (q:ℝ)*(∑ k ∈ K, ∑ s ∈ S, ∑ p ∈ V,f p k s) ≤ T*D:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hD)
    conv_rhs => rw [← nsmul_eq_mul,← sum_const]
    have he (k:ℕ):(∑ s ∈ S, ∑ p ∈ V,f p k s) = ∑ p ∈ V, ∑ s ∈ S,f p k s:=sum_comm
    simp_rw [he]
    rw [sum_comm,mul_sum]
    exact sum_le_sum hh
  rw [hbase]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun s _ => hsmall k s)
    (Nat.cast_nonneg q)).trans ?_
  simp only [sum_add_distrib]
  rw [mul_add]
  refine (add_le_add (htot _ G hnc ?_) (htot _ H hrc ?_)).trans_eq ?_
  · intro p hp
    exact h.short_pair hK hI hq ho (Nat.prime_of_mem_primeFactors hp).pos (hnz _ hp)
  · intro p hp
    exact h.inner_pair hK hI hq ho (Nat.prime_of_mem_primeFactors hp).pos
      (hro.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)) (h.rough r hr _ hp)
  · dsimp only [D]; ring
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def corr (m q r s n k:ℕ):=plain q r n (m*n)*plain q s k (m*k)
def failed (B S:Finset ℕ) (v g:ℕ → ℝ) (Q:ℝ) (L m:ℕ):ℝ :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S, ∑ k ∈ B, ∑ s ∈ S,
    if n/L = k/L ∧ ¬(n.Coprime k ∧ r.Coprime s) then
      (q:ℝ)*(v n*v k)*(g r*g s)*corr m q r s n k else 0
def retained (B S:Finset ℕ) (v g:ℕ → ℝ) (Q:ℝ) (L m:ℕ):ℝ :=
  ∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S, ∑ k ∈ B, ∑ s ∈ S,
    if n/L = k/L ∧ n.Coprime k ∧ r.Coprime s then
      (q:ℝ)*(v n*v k)*(g r*g s)*corr m q r s n k else 0
def smoothed (B S:Finset ℕ) (v g:ℕ → ℝ) (M Q:ℝ) (L:ℕ):ℝ :=
  ∑ m ∈ dyadicCutoffNatSupport M,scaledDyadicCutoff M m*failed B S v g Q L m
theorem same_block_sum (B S:Finset ℕ) (v g:ℕ → ℝ) (Q:ℝ) (L C m:ℕ)
    (hb : ∀ n ∈ B,n/L < C) :
    (∑ c ∈ range C, ∑ q ∈ chenOuter Q,(q:ℝ)*(row B S (chenBlock L c v) g q m)^2) =
      failed B S v g Q L m+retained B S v g Q L m:=by
  simp only [row,sq,sum_mul]
  simp only [failed,retained,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = (q:ℝ)*(∑ c ∈ range C,chenBlock L c v n*chenBlock L c v k)*
        (g r*g s)*corr m q r s n k:=by
      rw [mul_sum,sum_mul,sum_mul]
      exact sum_congr rfl fun _ _ => by unfold corr; ring
    _ = _ := by
      rw [chenBlock_pair (hb n hn)]
      by_cases h:n/L = k/L
      · by_cases hp:n.Coprime k ∧ r.Coprime s
        · rw [if_pos h,if_neg (fun h' => h'.2 hp),if_pos ⟨h,hp⟩,zero_add]
        · simp only [h,hp,true_and,if_true,not_false_eq_true,if_false,add_zero]
      · simp only [h,false_and,if_false,mul_zero,zero_mul,zero_add]
theorem retained_wave {M:ℝ} (hM:0 < M) (B S:Finset ℕ) (v g:ℕ → ℝ) (Q:ℝ)
    (L:ℕ) (hS : ∀ r ∈ S,0 < r ∧ Nat.Coprime 2 r) :
    (∑ m ∈ dyadicCutoffNatSupport M,scaledDyadicCutoff M m*retained B S v g Q L m) =
      chenFreeSum B S v g Q L (plainWave M):=by
  simp only [retained,chenFreeSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hgate:chenFreeGate L r s n k ↔
      (n/L = k/L ∧ n.Coprime k ∧ r.Coprime s) ∧ (n.Coprime r ∧ k.Coprime s):=by
    unfold chenFreeGate; tauto
  by_cases hc:n/L = k/L ∧ n.Coprime k ∧ r.Coprime s
  case neg =>
    have he : ¬chenFreeGate L r s n k:=fun h => hc (hgate.mp h).1
    simp only [if_neg hc,if_neg he,mul_zero,sum_const_zero]
  obtain ⟨hq',hqo⟩:=mem_filter.mp hq
  have hw:=plainWave_eq hM (mem_Icc.mp hq').1 (hS _ hr).1 (hS _ hs).1
    hqo (hS _ hr).2 (hS _ hs).2 hc.2.2 n k
  calc
    _ = (q:ℝ)*(v n*v k)*(g r*g s)*plainWave M q r s n k:=by
      simp only [if_pos hc,← hw,corr,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      by_cases hu:n.Coprime r ∧ k.Coprime s
      · rw [if_pos (hgate.mpr ⟨hc,hu⟩)]
      · rw [if_neg (fun h => hu (hgate.mp h).2),plainWave,if_neg hu,mul_zero]
theorem band_split {M:ℝ} (hM:0 < M) (B S:Finset ℕ) (v g:ℕ → ℝ)
    (Q:ℝ) (L C:ℕ) (hb : ∀ n ∈ B,n/L < C) (hS : ∀ r ∈ S,0 < r ∧ Nat.Coprime 2 r) :
    bandEnergy B S v g M Q L C =
      smoothed B S v g M Q L + chenFreeSum B S v g Q L (plainWave M):=by
  rw [← retained_wave hM B S v g Q L hS,smoothed,← sum_add_distrib]
  simp_rw [← mul_add,← same_block_sum B S v g Q L C _ hb]
  unfold bandEnergy energy
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun q _ => by ring
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {m q r n L : ℕ} {X Z T Q N M : ℝ} {v g : ℕ → ℝ}
theorem outer_card (Q:ℝ) (hQ:0 ≤ Q):((chenOuter Q).card:ℝ) ≤ Q :=
  card_scale hQ fun q hq => by
    obtain ⟨h₁,h₂⟩:=mem_Icc.mp (mem_filter.mp hq).1
    exact ⟨h₁,(Nat.cast_le.mpr h₂).trans (Nat.floor_le hQ)⟩
theorem outer_bound (hQ:1 ≤ Q) :
    (∑ q ∈ chenOuter Q,1/(q:ℝ)) ≤ 1+log Q:=by
  have hX:1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ)
  have hX':(1:ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hX
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
  exact (BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log ⌊Q⌋₊).trans
    (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hX') (Nat.floor_le (zero_le_one.trans hQ))))
theorem RowData.first_abs (h:RowData B S m X Z T) (hQ:1 ≤ Q) (hQN:Q ≤ N)
    (hQT:1+log Q ≤ T) (hB : ∀ n ∈ B,(n:ℝ) ≤ 2*N) :
    (∑ q ∈ chenOuter Q, ∑ n ∈ B, ∑ r ∈ S, |plain q r n (m*n)|) ≤ 6*T^2*N:=by
  have ht:=h.nonneg
  have ht':1 ≤ T:=(le_add_of_nonneg_right (log_nonneg hQ)).trans hQT
  have hq₀:=zero_le_one.trans hQ
  have hn₀:=hq₀.trans hQN
  let D:=⌊2*N⌋₊
  have hd:(D:ℝ) ≤ 2*N:=Nat.floor_le (by positivity)
  have hb (n:ℕ) (hn:n ∈ B):0 ≤ n ∧ n ≤ 0+D :=
    ⟨Nat.zero_le _,by rw [zero_add]; exact Nat.le_floor (hB n hn)⟩
  have hq:=(outer_bound hQ).trans hQT
  calc
    _ ≤ ∑ q ∈ chenOuter Q,2*T*((D:ℝ)/q+1):=by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq,ho⟩:=mem_filter.mp hq
      exact h.mass (Subset.refl _) hb (mem_Icc.mp hq).1 ho
    _ = 2*T*((D:ℝ)*(∑ q ∈ chenOuter Q,1/(q:ℝ))+(chenOuter Q).card):=by
      rw [← mul_sum,sum_add_distrib,mul_sum,sum_const,nsmul_eq_mul,mul_one]
      simp only [mul_one_div]
    _ ≤ 2*T*(2*N*T+N):=mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul hd hq (sum_nonneg (fun _ _ => by positivity)) (by positivity))
        ((outer_card Q hq₀).trans hQN)) (by positivity)
    _ ≤ 2*T*(2*N*T+N*T):=by gcongr; exact le_mul_of_one_le_right hn₀ ht'
    _ = _ := by ring
theorem RowData.failed_bound (h:RowData B S m X Z T) (hL:0 < L)
    (hQ:1 ≤ Q) (hQN:Q ≤ N) (hQT:1+log Q ≤ T)
    (hB : ∀ n ∈ B,(n:ℝ) ≤ 2*N) (hv : ∀ n ∈ B, |v n| ≤ 1)
    (hg : ∀ r ∈ S, |g r| ≤ 1) :
    |failed B S v g Q L m| ≤ 24*T^4*N*((L:ℝ)/Z+Q):=by
  have ht:=h.nonneg
  have hz:=h.zpos
  have hq₀:=zero_le_one.trans hQ
  let D:=4*T^2*((L:ℝ)/Z+Q)
  have hD:0 ≤ D:=by unfold D; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h.first_abs hQ hQN hQT hB) hD).trans_eq
    (by unfold D; ring))
  unfold failed
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  obtain ⟨hqi,ho⟩:=mem_filter.mp hq
  obtain ⟨hp,hub⟩:=mem_Icc.mp hqi
  have hqq:=(Nat.cast_le.mpr hub).trans (Nat.floor_le hq₀)
  have hmiss:(q:ℝ)*missed B S L m q n r ≤ D :=
    (h.missed_bound hL hp ho hn hr).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hqq) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmiss (abs_nonneg _))
  unfold missed
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  split_ifs
  · have h₁ : |v n| * |v k| ≤ 1 :=
      (mul_le_mul (hv _ hn) (hv _ hk) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₂ : |g r| * |g s| ≤ 1 :=
      (mul_le_mul (hg _ hr) (hg _ hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp only [corr,abs_mul,abs_of_nonneg (Nat.cast_nonneg q:(0:ℝ) ≤ q)]
    calc
      _ ≤ (q:ℝ)*1*1*(|plain q r n (m*n)| * |plain q s k (m*k)|):=by gcongr
      _ = _ := by ring
  · simp only [abs_zero,mul_zero,le_refl]
theorem smoothed_bound (hM:1 ≤ M) (hL:0 < L)
    (hQ:1 ≤ Q) (hQN:Q ≤ N) (hQT:1+log Q ≤ T)
    (hZ:0 < Z) (hB : ∀ n ∈ B,(n:ℝ) ≤ 2*N)
    (hv : ∀ n ∈ B, |v n| ≤ 1) (hg : ∀ r ∈ S, |g r| ≤ 1)
    (h : ∀ m ∈ dyadicCutoffNatSupport M,scaledDyadicCutoff M m ≠ 0 → RowData B S m X Z T) :
    |smoothed B S v g M Q L| ≤ 120*T^4*(M*N)*((L:ℝ)/Z+Q):=by
  have hq₀:=zero_le_one.trans hQ
  have hn₀:=hq₀.trans hQN
  have hm₀:=zero_le_one.trans hM
  have hs:((dyadicCutoffNatSupport M).card:ℝ) ≤ 5*M:=by
    rw [dyadicCutoffNatSupport,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (by positivity:0 ≤ 3*M),hM]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hs
    (by positivity:0 ≤ 24*T^4*N*((L:ℝ)/Z+Q))).trans_eq (by ring))
  rw [← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  by_cases hw:scaledDyadicCutoff M m = 0
  · rw [hw,zero_mul,abs_zero]; positivity
  rw [abs_mul,abs_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (scaledDyadicCutoff_le_one _ _)).trans
    ((h m hm hw).failed_bound hL hQ hQN hQT hB hv hg)
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {v g : ℕ → ℝ} {Q M P X E : ℝ}
theorem free_mass (hQ:0 ≤ Q) (hQX:Q ≤ X) (hB:(B.card:ℝ) ≤ X)
    (hS:(S.card:ℝ) ≤ X) (hv : ∀ n ∈ B, |v n| ≤ 1) (hg : ∀ r ∈ S, |g r| ≤ 1)
    (L:ℕ) (F:ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hE:0 ≤ E)
    (hF : ∀ q ∈ chenOuter Q, ∀ n ∈ B, ∀ r ∈ S, ∀ k ∈ B, ∀ s ∈ S,
      chenFreeGate L r s n k → |F q r s n k| ≤ E) :
    |chenFreeSum B S v g Q L F| ≤ X^6*E:=by
  have hx:=hQ.trans hQX
  have hq (q:ℕ) (hq:q ∈ chenOuter Q):0 < q ∧ (q:ℝ) ≤ X:=by
    obtain ⟨hl,hu⟩:=mem_Icc.mp (mem_filter.mp hq).1
    exact ⟨hl,(Nat.cast_le.mpr hu).trans ((Nat.floor_le hQ).trans hQX)⟩
  have hc:=card_scale hx hq
  calc
    _ ≤ ∑ _q ∈ chenOuter Q, ∑ _n ∈ B, ∑ _r ∈ S, ∑ _k ∈ B, ∑ _s ∈ S,X*E:=by
      unfold chenFreeSum
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq' => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
      split_ifs with h
      · simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg q:(0:ℝ) ≤ q)]
        have h₁:=(hq _ hq').2
        have h₂:=hv n hn
        have h₃:=hv k hk
        have h₄:=hg r hr
        have h₅:=hg s hs
        have h₆:=hF q hq' n hn r hr k hk s hs h
        calc
          _ ≤ X*(1*1)*(1*1)*E:=by gcongr
          _ = _ := by ring
      · rw [abs_zero]; positivity
    _ = ((chenOuter Q).card:ℝ)*(B.card*(S.card*(B.card*(S.card*(X*E))))):=by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ X*(X*(X*(X*(X*(X*E))))):=by gcongr
    _ = _ := by ring
theorem finite_total (j:ℕ) :
    ∃ C > (0:ℝ), ∀ {X M P Q:ℝ} {B S:Finset ℕ} {v g:ℕ → ℝ},
    0 < M → 0 < P → 0 ≤ Q → Q ≤ X → (B.card:ℝ) ≤ X → (S.card:ℝ) ≤ X →
    (∀ r ∈ S,0 < r) → (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) → ∀ L:ℕ,
    |chenFreeSum B S v g Q L (plainWave M) - chenFreeEnergy B S v g M Q L P (-2)| ≤
      X^6*(C/P^j):=by
  obtain ⟨C,hC,h⟩:=wave_window j
  refine ⟨C,hC,?_⟩
  intro X M P Q B S v g hM hP hQ hQX hB hS hs hv hg L
  rw [chenFreeEnergy,chenFreeSum_sub]
  refine free_mass hQ hQX hB hS hv hg L _ (by positivity) ?_
  intro q hq n _ r hr k _ s hss hg'
  exact h hM hP (mem_Icc.mp (mem_filter.mp hq).1).1 (hs _ hr) (hs _ hss)
    hg'.2.2.2.1 hg'.2.2.2.2
theorem eventually_finite_total {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ x:ℝ in atTop, ∀ {M Q:ℝ} {B S:Finset ℕ} {v g:ℕ → ℝ},
    0 < M → 0 ≤ Q → Q ≤ x → (B.card:ℝ) ≤ 2*x → (S.card:ℝ) ≤ x →
    (∀ r ∈ S,0 < r) → (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) → ∀ L:ℕ,
    |chenFreeSum B S v g Q L (plainWave M) -
      chenFreeEnergy B S v g M Q L (x^δ) (-2)| ≤ 1/x:=by
  let j := ⌈(8:ℝ)/δ⌉₊
  have hj:8 ≤ δ*(j:ℝ):=by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  obtain ⟨C,hC,h⟩:=finite_total j
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (64*C)] with x hx hcx
  intro M Q B S v g hM hQ hQx hB hS hs hv hg L
  have hx₀:=zero_lt_one.trans_le hx
  have hx':x ≤ 2*x:=by linarith only [hx]
  have hpow:x^8 ≤ (x^δ)^j:=by
    rw [← rpow_natCast _ j,← rpow_mul hx₀.le,← rpow_natCast _ 8]
    exact rpow_le_rpow_of_exponent_le hx (by exact_mod_cast hj)
  refine (h hM (by positivity) hQ (hQx.trans hx') hB (hS.trans hx') hs hv hg L).trans ?_
  calc
    _ ≤ (2*x)^6*(C/x^8):=by gcongr
    _ = (64*C)/x^2:=by field_simp; ring
    _ ≤ x/x^2:=by gcongr
    _ = _ := by field_simp
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem eventually_log_pow_le (A:ℕ) {η:ℝ} (hη:0 < η) :
    ∀ᶠ x:ℝ in atTop,(log x)^A ≤ x^η:=by
  have h:=(isLittleO_log_rpow_rpow_atTop (A:ℝ) hη).bound zero_lt_one
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hm hx
  simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (log_pos hx).le _),
    abs_of_nonneg (rpow_nonneg (zero_lt_one.trans hx).le _),one_mul] using hm
theorem eventually_inner_cutoff {η:ℝ} (hη:0 < η) :
    ∀ᶠ x:ℝ in atTop,roughSiftingThreshold (x^2) ≤ x^η:=by
  have ht:=tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually_ge_atTop (2/η)] with x hx h
  change 2/η ≤ log (log x) at h
  have hh:=h.trans (log_le_log (log_pos hx) (log_le_log (zero_lt_one.trans hx)
    (show x ≤ x^2 by nlinarith only [hx])))
  have hl:=(by positivity:0 < 2/η).trans_le hh
  have he:roughSiftingThreshold (x^2) = x^((2:ℝ)*(1/log (log (x^2)))):=by
    rw [roughSiftingThreshold,rpow_mul (zero_lt_one.trans hx).le,rpow_two]
  rw [he]
  apply rpow_le_rpow_of_exponent_le hx.le
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hl]
  exact (div_le_iff₀ hη).mp hh |>.trans_eq (mul_comm _ _)
theorem Profile.inner_le_one {t ν L:ℝ} (p:Profile t ν L):L ≤ 1:=by
  have h:=p.inner
  unfold gap slack at h
  linarith only [h,p.lo,p.short,κ_pos]
theorem short_size {x ν:ℝ} {B:Finset ℕ}
    (hB:B ⊆ (fullLevelShortSupport x ν).filter Squarefree) :
    ∀ n ∈ B,0 < n ∧ (n:ℝ) ≤ 2*x^ν:=by
  intro n hn
  obtain ⟨hi,_,hu,_⟩:=mem_filter.mp (mem_filter.mp (hB hn)).1
  exact ⟨(mem_Icc.mp hi).1,hu⟩
theorem Profile.scales {t ν L x:ℝ} (p:Profile t ν L) (hx:1 < x) :
    1 ≤ x^(ν-pad) ∧ x^(ν-pad) ≤ x^ν ∧ x^ν ≤ x ∧ 1 ≤ x^(1-ν) ∧ x^L ≤ x ∧
    x^(1-ν)*x^ν = x:=by
  refine ⟨one_le_rpow hx.le (by linarith only [p.lo,p.short,κ_pos,pad_range.2]),
    rpow_le_rpow_of_exponent_le hx.le (sub_le_self _ pad_range.1.le),?_,
    one_le_rpow hx.le (by linarith only [p.half]),?_,?_⟩
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le
      (show ν ≤ 1 by linarith only [p.half])
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le p.inner_le_one
  · rw [← rpow_add (zero_lt_one.trans hx),sub_add_cancel,rpow_one]
theorem eventually_rows {η:ℝ} (hη:0 < η) (A:ℕ) :
    ∀ᶠ x:ℝ in atTop, ∀ {t ν L:ℝ} {B S:Finset ℕ},Profile t ν L →
    B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors,x^η ≤ (p:ℝ)) →
    ∀ m ∈ dyadicCutoffNatSupport (x^(1-ν)),
      RowData B S m (x^2) ((log x)^A) (4*(log x)^2):=by
  filter_upwards [eventually_ge_atTop (6:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_roughOrdered_integerCutoff A,eventually_inner_cutoff hη,
    eventually_log_pow_le A hη] with x hx hl hcut hi hlog
  intro t ν L B S p hB hS m hm
  have hx₁:1 < x:=by linarith only [hx]
  have hx₀:=zero_lt_one.trans hx₁
  have hl₀:=log_pos hx₁
  have hx₂:x ≤ x^2:=by nlinarith only [hx]
  have he:log (x^2) = 2*log x:=by rw [log_pow]; norm_num
  obtain ⟨_,_,hnx,hM,hL,hprod⟩:=p.scales hx₁
  have hm':(m:ℝ) ≤ 4*x^(1-ν):=by
    have hu:=(mem_Icc.mp hm).2
    have hc:=Nat.ceil_lt_add_one (by positivity:0 ≤ 3*x^(1-ν))
    exact (Nat.cast_le.mpr hu).trans (hc.le.trans (by linarith only [hM]))
  refine ⟨by linarith only [hx,hx₂],by rw [he]; linarith only [hl],
    by rw [he]; exact le_of_eq (by ring),by rw [he]; nlinarith only [hl],
    ?_,?_,by positivity,?_,?_⟩
  · intro n hn
    rw [Nat.cast_mul]
    have hmn:=mul_le_mul hm' (short_size hB n hn).2 (Nat.cast_nonneg _) (by positivity)
    rw [mul_mul_mul_comm,hprod] at hmn
    nlinarith only [hx,hmn]
  · intro r hr
    obtain ⟨hr₀,hrx,hro,hrp⟩:=hS r hr
    exact ⟨hr₀,hrx.trans (hL.trans hx₂),hro,fun a ha => hi.trans (hrp a ha)⟩
  · intro n hn
    obtain ⟨hn₀,hnu⟩:=short_size hB n hn
    have hnc:=(mem_filter.mp (mem_filter.mp (hB hn)).1).2.2.2
    have hnr (a:ℕ) (ha:a ∈ n.primeFactors):roughSiftingThreshold x ≤ (a:ℝ) :=
      balancedSparse_roughSiftingThreshold_le_prime_of_coprime hnc (Nat.prime_of_mem_primeFactors ha)
        (Nat.dvd_of_mem_primeFactors ha)
    have hc:=rough_n_card (by linarith only [hx]:2 ≤ x) hl hn₀
      (hnu.trans (mul_le_mul_of_nonneg_left hnx (by norm_num))) hnr
    obtain ⟨_,hpow,_,hiff⟩:=hcut
    exact ⟨hn₀,hc.trans (by nlinarith only [sq_nonneg (log x)]),
      fun a ha => hpow.trans (Nat.cast_le.mpr ((hiff a).mpr (hnr a ha)).le)⟩
  · exact fun r hr a ha => hlog.trans ((hS r hr).2.2.2 a ha)
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def fullSpan (N:ℝ):=⌊2*N⌋₊+1
theorem fullSpan_mem {B:Finset ℕ} {N:ℝ} (hB : ∀ n ∈ B,(n:ℝ) ≤ 2*N) :
    ∀ n ∈ B,n / fullSpan N < 1:=by
  intro n hn
  rw [Nat.div_eq_of_lt (show n < fullSpan N from Nat.lt_succ_of_le (Nat.le_floor (hB n hn)))]
  exact Nat.one_pos
theorem log_outer {x Q:ℝ} (_hx:1 < x) (hl:1 ≤ log x)
    (hq:1 ≤ Q) (hqx:Q ≤ x):1+log Q ≤ 2*log x:=by
  linarith only [log_le_log (zero_lt_one.trans_le hq) hqx,hl]
theorem overlap_price {x ν:ℝ} (hx:1 < x) (hN:1 ≤ x^ν)
    (A:ℕ) (hpow:(log x)^(A+8) ≤ x^pad) :
    120*(4*(log x)^2)^4*x*((fullSpan (x^ν):ℝ)/(log x)^(A+8)+x^(ν-pad))
      ≤ 122880*(x*x^ν)/(log x)^A:=by
  have hx₀:=zero_lt_one.trans hx
  have hl:=log_pos hx
  have hL:(fullSpan (x^ν):ℝ) ≤ 3*x^ν:=by
    unfold fullSpan
    push_cast
    linarith only [Nat.floor_le (by positivity:0 ≤ 2*x^ν),hN]
  have hq:x^(ν-pad) ≤ x^ν/(log x)^(A+8):=by
    rw [rpow_sub hx₀]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  calc
    _ ≤ 120*(4*(log x)^2)^4*x*(3*x^ν/(log x)^(A+8)+x^ν/(log x)^(A+8)):=by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring
theorem eventually_energy_error {η δ:ℝ} (hη:0 < η) (hδ:0 < δ) (A:ℕ) :
    ∀ᶠ x:ℝ in atTop, ∀ {t ν L:ℝ} {B S:Finset ℕ} {v g:ℕ → ℝ},Profile t ν L →
    B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors,x^η ≤ (p:ℝ)) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) →
    |bandEnergy B S v g (x^(1-ν)) (x^(ν-pad)) (fullSpan (x^ν)) 1 -
      chenFreeEnergy B S v g (x^(1-ν)) (x^(ν-pad)) (fullSpan (x^ν)) (x^δ) (-2)| ≤
      122881*(x*x^ν)/(log x)^A:=by
  filter_upwards [eventually_rows hη (A+8),eventually_finite_total hδ,
    eventually_log_pow_le (A+8) pad_range.1,eventually_log_pow_le A zero_lt_one,
    eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 1]
    with x rows trunc hpow hlog hx hl
  intro t ν L B S v g p hB hS hv hg
  have hx₀:=zero_lt_one.trans hx
  have hl₀:=log_pos hx
  obtain ⟨hQ,hQN,hNx,hM,hL,hprod⟩:=p.scales hx
  have hN:=hQ.trans hQN
  have hBx:=short_size hB
  have hb (n:ℕ) (hn:n ∈ B):=(hBx n hn).2
  have hSx (r:ℕ) (hr:r ∈ S):0 < r ∧ (r:ℝ) ≤ x :=
    ⟨(hS r hr).1,(hS r hr).2.1.trans hL⟩
  have hQT:1+log (x^(ν-pad)) ≤ 4*(log x)^2 :=
    (log_outer hx hl.le hQ (hQN.trans hNx)).trans (by nlinarith only [hl])
  have ho:=smoothed_bound hM (Nat.succ_pos ⌊2*x^ν⌋₊) hQ hQN hQT
    (by positivity:0 < (log x)^(A+8)) hb hv hg (fun m hm _ => rows p hB hS m hm)
  rw [hprod] at ho
  have hf:=trunc (zero_lt_one.trans_le hM) (zero_le_one.trans hQ) (hQN.trans hNx)
    ((card_scale (by positivity) hBx).trans (mul_le_mul_of_nonneg_left hNx (by norm_num)))
    (card_scale hx₀.le hSx) (fun r hr => (hSx r hr).1) hv hg (fullSpan (x^ν))
  have he:1/x ≤ x*x^ν/(log x)^A:=by
    rw [rpow_one] at hlog
    exact (div_le_self zero_le_one hx.le).trans ((one_le_div (by positivity)).mpr
      (hlog.trans (le_mul_of_one_le_right hx₀.le hN)))
  rw [band_split (zero_lt_one.trans_le hM) B S v g _ _ _ (fullSpan_mem hb)
    (fun r hr => ⟨(hS r hr).1,(hS r hr).2.2.1⟩),add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add (ho.trans (overlap_price hx hN A hpow))
    (hf.trans he)).trans_eq (by ring))
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {M P Q : ℝ} {d e q r s n k : ℕ}
theorem shift_window_incompatible (hd:q ∣ d) (he:q ∣ e)
    (h : ¬WCompatible q q n k) (M P:ℝ) (a:ℤ) :
    chenShiftWindow M P a d e n k = 0:=by
  have hh : ¬WCompatible d e n k:=by
    intro hw
    apply h
    refine ⟨hw.1.of_dvd_right hd,hw.2.1.of_dvd_right he,?_⟩
    rw [Nat.gcd_self]
    exact hw.2.2.of_dvd (Nat.dvd_gcd hd he)
  simp only [chenShiftWindow,if_neg hh]
theorem shift_four_compatible (a:ℤ) (h:chenShiftFour M P a q r s n k ≠ 0) :
    WCompatible q q n k:=by
  by_contra hw
  have hd:=dvd_mul_right q r
  have he:=dvd_mul_right q s
  apply h
  rw [chenShiftFour,shift_window_incompatible hd he hw,shift_window_incompatible hd (dvd_refl q) hw,
    shift_window_incompatible (dvd_refl q) he hw,
    shift_window_incompatible (dvd_refl q) (dvd_refl q) hw]
  ring
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
def splitExponent (ν:ℝ):=(1-2*ν)/2+pad/4
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
variable {B S : Finset ℕ} {v g : ℕ → ℝ} {M N Q P C : ℝ} {q n : ℕ}
theorem uniform_window :
    ∃ C > (0:ℝ), ∀ {M P:ℝ},0 < M → 0 < P →
    ∀ {d e:ℕ},0 < d → 0 < e → ∀ n k:ℕ,
    |chenShiftWindow M P (-2) d e n k| ≤ C:=by
  obtain ⟨D,hD,hd⟩:=dyadicCutoffPoissonRemainder_uniform
  obtain ⟨A,hA,ha⟩:=chenFiniteRest_error 0
  refine ⟨D+A,by positivity,?_⟩
  intro M P hM hP d e hd₀ he₀ n k
  have herr:=window_error (by positivity:0 ≤ A/P^0) (ha hM hP) hd₀ he₀ n k
  rw [pow_zero,div_one,abs_sub_comm] at herr
  have hm : |modes M d e n k| ≤ D:=by
    unfold modes
    split_ifs
    · refine (Complex.abs_re_le_norm _).trans ?_
      have hl:0 < (d.lcm e:ℝ):=Nat.cast_pos.mpr (Nat.lcm_pos hd₀ he₀)
      exact (hd (M/(d.lcm e:ℝ)) (by positivity)
        ((productCRTResidue d e n k (-2):ℝ)/(d.lcm e:ℝ))).2
    · rw [abs_zero]; exact hD.le
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans herr)).trans
    ((add_le_add le_rfl hm).trans_eq (add_comm _ _))
theorem uniform_four :
    ∃ C > (0:ℝ), ∀ {M P:ℝ},0 < M → 0 < P →
    ∀ {q r s:ℕ},0 < q → 0 < r → 0 < s → ∀ n k:ℕ,
    |chenShiftFour M P (-2) q r s n k| ≤ C:=by
  obtain ⟨D,hD,h⟩:=uniform_window
  refine ⟨4*D,by positivity,?_⟩
  intro M P hM hP q r s hq hr hs n k
  have hw {a b:ℕ} (ha:0 < a) (hb:0 < b):=h hM hP ha hb
  have hqr:=Nat.mul_pos hq hr
  have hqs:=Nat.mul_pos hq hs
  have hd {a:ℕ} (ha:0 < a) {y:ℝ} (hy : |y| ≤ D) : |1/(a:ℝ)*y| ≤ D:=by
    rw [abs_mul,abs_of_nonneg (by positivity:0 ≤ 1/(a:ℝ))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (div_le_self zero_le_one
      (by exact_mod_cast ha))).trans hy
  rw [chenShiftFour,mul_assoc (1/(r:ℝ)) (1/(s:ℝ))]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add (hw hqr hqs n k) (hd hs (hw hqr hq n k)))) (hd hr (hw hq hqs n k))))
    (hd hr (hd hs (hw hq hq n k)))).trans_eq (by ring))
theorem compatible_count (hN:0 ≤ N) (hB : ∀ k ∈ B,(k:ℝ) ≤ 2*N)
    (hq:0 < q) (hqN:(q:ℝ) ≤ N) (n:ℕ) :
    ((B.filter fun k => WCompatible q q n k).card:ℝ)*q ≤ 3*N:=by
  let K:=B.filter fun k => WCompatible q q n k
  have hd (k:ℕ) (hk:k ∈ K):Nat.ModEq q n k:=by
    simpa only [Nat.gcd_self] using (mem_filter.mp hk).2.2.2
  have hb (k:ℕ) (hk:k ∈ K):0 ≤ k ∧ k ≤ 0+⌊2*N⌋₊ :=
    ⟨Nat.zero_le _,by rw [zero_add]; exact Nat.le_floor (hB k (mem_filter.mp hk).1)⟩
  have hi:=spaced_card hq hb (fun k hk j hj hkj =>
    (Nat.modEq_iff_dvd' hkj).mp ((hd k hk).symm.trans (hd j hj)))
  have hq₀:(0:ℝ) < q:=by exact_mod_cast hq
  refine (mul_le_mul_of_nonneg_right hi hq₀.le).trans ?_
  rw [add_mul,div_mul_cancel₀ _ hq₀.ne',one_mul]
  linarith only [Nat.floor_le (by positivity:0 ≤ 2*N),hqN]
theorem free_count (hQ:1 ≤ Q) (hQN:Q ≤ N)
    (hB : ∀ k ∈ B,0 < k ∧ (k:ℝ) ≤ 2*N)
    (hv : ∀ n ∈ B, |v n| ≤ 1) (hg : ∀ r ∈ S, |g r| ≤ 1) (l:ℕ)
    (F:ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hC:0 ≤ C)
    (hf : ∀ q ∈ chenOuter Q, ∀ r ∈ S, ∀ s ∈ S, ∀ n k, |F q r s n k| ≤ C)
    (hz : ∀ q r s n k,F q r s n k ≠ 0 → WCompatible q q n k) :
    |chenFreeSum B S v g Q l F| ≤ 6*C*Q*N^2*(S.card:ℝ)^2:=by
  have hQ₀:=zero_le_one.trans hQ
  have hN:=hQ₀.trans hQN
  have hb:=card_scale (by positivity) hB
  have hqcard:=outer_card Q hQ₀
  calc
    _ ≤ ∑ _q ∈ chenOuter Q, ∑ _n ∈ B, ∑ _r ∈ S,3*N*((S.card:ℝ)*C):=by
      unfold chenFreeSum
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
      obtain ⟨hq₁,hq₂⟩:=mem_Icc.mp (mem_filter.mp hq).1
      have hqn:=(Nat.cast_le.mpr hq₂).trans ((Nat.floor_le hQ₀).trans hQN)
      have hc:=compatible_count hN (fun k hk => (hB k hk).2) hq₁ hqn n
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
      conv_rhs => rw [mul_assoc,← nsmul_eq_mul,← sum_const,sum_filter]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      by_cases hw:WCompatible q q n k
      swap
      · have he (s:ℕ):F q r s n k = 0:=by_contra fun h => hw (hz _ _ _ _ _ h)
        simp only [he,mul_zero,ite_self,sum_const_zero,abs_zero,if_neg hw,le_refl]
      conv_rhs => rw [if_pos hw,mul_left_comm (q:ℝ),← nsmul_eq_mul,← sum_const]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
      split_ifs
      · simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg q:(0:ℝ) ≤ q)]
        have h₁:=hv n hn
        have h₂:=hv k hk
        have h₃:=hg r hr
        have h₄:=hg s hs
        have h₅:=hf q hq r hr s hs n k
        calc
          _ ≤ (q:ℝ)*(1*1)*(1*1)*C:=by gcongr
          _ = _ := by ring
      · rw [abs_zero]; positivity
    _ = ((chenOuter Q).card:ℝ)*(B.card*(S.card*(3*N*((S.card:ℝ)*C)))):=by
      simp only [sum_const,nsmul_eq_mul]
    _ ≤ Q*(2*N*(S.card*(3*N*((S.card:ℝ)*C)))):=by gcongr
    _ = _ := by ring
end H1Tail.Flow.PrimeBox.Two
end
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem sparse_price {x ν:ℝ} (hx:1 < x) (A:ℕ) (hpow:(log x)^A ≤ x^(pad/2))
    {Y:ℝ} (hY:0 ≤ Y) (hy:Y ≤ x^(splitExponent ν)) :
    x^(ν-pad)*(x^ν)^2*Y^2 ≤ (x*x^ν)/(log x)^A:=by
  have hx₀:=zero_lt_one.trans hx
  have hl:=log_pos hx
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ x^(ν-pad)*(x^ν)^2*(x^(splitExponent ν))^2*x^(pad/2):=by gcongr
    _ = x*x^ν:=by
      rw [← rpow_two (x^ν),← rpow_mul hx₀.le,← rpow_two (x^(splitExponent ν)),
        ← rpow_mul hx₀.le,← rpow_add hx₀,← rpow_add hx₀,← rpow_add hx₀]
      rw [show ν-pad+ν*2+splitExponent ν*2+pad/2 = 1+ν by unfold splitExponent; ring,
        rpow_add hx₀,rpow_one]
theorem eventually_sparse_energy {η:ℝ} (hη:0 < η) (A:ℕ) :
    ∃ K > (0:ℝ), ∀ᶠ x:ℝ in atTop, ∀ {t ν L:ℝ} {B S:Finset ℕ} {v g:ℕ → ℝ},
    Profile t ν L → B ⊆ (fullLevelShortSupport x ν).filter Squarefree →
    (∀ r ∈ S,0 < r ∧ (r:ℝ) ≤ x^L ∧ Nat.Coprime 2 r ∧
      ∀ p ∈ r.primeFactors,x^η ≤ (p:ℝ)) →
    (S.card:ℝ) ≤ x^(splitExponent ν) →
    (∀ n ∈ B, |v n| ≤ 1) → (∀ r ∈ S, |g r| ≤ 1) →
    bandEnergy B S v g (x^(1-ν)) (x^(ν-pad)) (fullSpan (x^ν)) 1 ≤ K*(x*x^ν)/(log x)^A:=by
  obtain ⟨C,hC,hf⟩:=uniform_four
  refine ⟨122881+6*C,by positivity,?_⟩
  filter_upwards [eventually_energy_error hη (div_pos pad_range.1 (by norm_num:(0:ℝ) < 4)) A,
    eventually_log_pow_le A (half_pos pad_range.1),eventually_gt_atTop (1:ℝ)]
    with x he hpow hx
  intro t ν L B S v g p hB hS hc hv hg
  have hx₀:=zero_lt_one.trans hx
  obtain ⟨hQ,hQN,_,hM,_⟩:=p.scales hx
  have hd:=(le_abs_self _).trans (he p hB hS hv hg)
  have hw:=free_count hQ hQN (short_size hB) hv hg (fullSpan (x^ν))
    (chenShiftFour (x^(1-ν)) (x^(pad/4)) (-2)) hC.le
    (fun q hq r hr s hs => hf (zero_lt_one.trans_le hM) (by positivity)
      (mem_Icc.mp (mem_filter.mp hq).1).1 (hS r hr).1 (hS s hs).1)
    (fun _ _ _ _ _ => shift_four_compatible (-2))
  have hh:=mul_le_mul_of_nonneg_left (sparse_price hx A hpow (Nat.cast_nonneg _) hc)
    (show 0 ≤ 6*C by positivity)
  refine (sub_le_iff_le_add.mp hd).trans ((add_le_add le_rfl ((le_abs_self _).trans hw)).trans ?_)
  rw [show (122881+6*C)*(x*x^ν)/(log x)^A =
    122881*(x*x^ν)/(log x)^A+6*C*((x*x^ν)/(log x)^A) by ring]
  exact add_le_add le_rfl (le_trans (le_of_eq (by ring)) hh)
end H1Tail.Flow.PrimeBox.Two
end
end
/- H1LocalEnergy -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII H1LowTail H1Transfer
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox.Two
theorem full_energy {B:Finset ℕ} {N:ℝ} (hb : ∀ n ∈ B,(n:ℝ) ≤ 2*N)
    (S:Finset ℕ) (v g:ℕ → ℝ) (M Q:ℝ) :
    bandEnergy B S v g M Q (fullSpan N) 1 = energy B S v g M Q:=by
  have hr (q m:ℕ):row B S (chenBlock (fullSpan N) 0 v) g q m = row B S v g q m:=by
    refine sum_congr rfl fun n hn => ?_
    have hh:=fullSpan_mem hb _ hn
    have hz:n / fullSpan N = 0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh)
    simp only [chenBlock,hz,if_true]
  simp only [bandEnergy,sum_range_one,energy,hr]
end H1Tail.Flow.PrimeBox.Two
end
end
open Filter Finset Real H1Tail.TypeIII H1LowTail H1Tail.Flow.PrimeBox H1Tail.Flow.PrimeBox.Two
open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators

namespace TailBalancedInnerSparse
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem printed_prime_product (z : ℝ) : roughSiftingPrimeProduct z =
    ((range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  refine prod_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter]
  tauto
private theorem copied_product (x:ℝ) :
    roughSiftingPrimeProduct (roughSiftingThreshold x) = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  P:=by
  rw [printed_prime_product]
  rfl

private theorem printed_short (x v:ℝ):fullLevelShortSupport x v = let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  J:=by
  ext n
  simp only [fullLevelShortSupport,copied_product,mem_filter]


private theorem printed_row (U B:Finset ℕ) (h g:ℕ → ℝ) (q m:ℕ) :
    row B (oddPart U) h g q m =
      ∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then plain q r n (m*n) else 0):=by
  unfold row oddPart
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  have hOdd:(2:ℕ).Coprime r ↔ r.Coprime 2:=Nat.coprime_comm
  by_cases hr:r.Coprime 2
  · simp only [if_pos hr,if_pos (hOdd.mpr hr)]
  · simp only [if_neg hr,if_neg (fun h => hr (hOdd.mp h)),mul_zero]

private theorem printed_outer (Q:ℝ) :
    H1Tail.chenOuter Q = (Icc 1 ⌊Q⌋₊).filter (fun q:ℕ => q.Coprime 2):=by
  unfold H1Tail.chenOuter
  exact filter_congr fun q _ => Nat.coprime_comm




theorem checked :
  ∀ η>(0:ℝ),∀ A:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (U:Finset ℕ)(g:ℕ→ℝ),
  (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,|g r|≤1)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,x^e<(r:ℝ))→
  (∀ r∈U,r.Coprime 2∧g r≠0)→
  (U.card:ℝ)≤x^e→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ));
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let E(B:Finset ℕ)(h:ℕ→ℝ):=∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
  ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*
  (∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0))^2;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  E B h≤C*x*x^v/(log x)^A := by
  intro η hη A
  obtain ⟨K,hK,hSparse⟩:=eventually_sparse_energy hη A
  refine ⟨K,hK,hSparse.mono ?_⟩
  intro x hSparse
  dsimp only
  intro t v L ht ht' htv hL hLex hv hLow hWidth U g hU hg hRough hLarge hOdd hCard B h hB hh
  have hGap:gap = (1:ℝ)/2000000/500:=by norm_num [gap,slack,κ]
  have hPad:pad = (1:ℝ)/2000000000:=by norm_num [pad,gap,slack,κ]
  have hProfile:Profile t v L:=⟨ht,ht',htv,hv,hL,by simpa only [hGap,κ] using hLex⟩
  have hB':B⊆(fullLevelShortSupport x v).filter Squarefree:=by
    intro n hn
    simpa only [printed_short,mem_filter,and_assoc] using hB hn
  have hSize (n:ℕ) (hn:n∈B):=(short_size hB' n hn).2
  have hU' (r:ℕ) (hr:r∈U) :
      0<r ∧ (r:ℝ)≤x^L ∧ (2:ℕ).Coprime r ∧ ∀ p∈r.primeFactors,x^η≤(p:ℝ) :=
    ⟨(hU r hr).1,(hU r hr).2,(Nat.coprime_comm.mp (hOdd r hr).1),hRough r (hOdd r hr).2⟩
  have hSplit:((U.card:ℝ)≤x^(splitExponent v)):=by
    simpa only [splitExponent,show pad/4=(1:ℝ)/8000000000 by norm_num [hPad]] using hCard
  have hb:=hSparse hProfile hB' hU' hSplit hh hg
  have hFull:bandEnergy B U h g (x^(1-v)) (x^(v-pad)) (fullSpan (x^v)) 1 =
      energy B U h g (x^(1-v)) (x^(v-pad)):=full_energy hSize U h g _ _
  rw [hFull] at hb
  have hFilter:oddPart U = U:=filter_eq_self.mpr fun r hr => Nat.coprime_comm.mp (hOdd r hr).1
  have hE:energy B (oddPart U) h g (x^(1-v)) (x^(v-pad))≤K*(x*x^v)/(log x)^A:=by
    simpa only [hFilter] using hb
  simpa only [energy,printed_outer,printed_row,dyadicCutoffNatSupport,scaledDyadicCutoff,
    dyadicCutoff,dyadicBump,plain,hit,one_div,hPad,mul_assoc] using hE

end TailBalancedInnerSparse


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

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := TailBalancedInnerSparse.checked
