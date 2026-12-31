import OMAStatements.S_oeis_a307121
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

-- Reduction oeis-a307121.R1 of A307121: Number of Lucasian primes less than 10^n.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a307121_R1

open Filter OMA.S_oeis_a307121
open scoped Topology

private def onesBelow (x : ℕ) : Finset ℕ :=
  (sophieGermainPrimesBelow x).filter fun p => p % 4 = 1

private noncomputable def twinCorrection (n : ℕ) : ℝ :=
  if 2 < n ∧ n.Prime then 1 / ((n : ℝ) - 1) ^ 2 else 0

/-- The twin-prime constant, shared by the two odd residue classes of Sophie Germain primes. -/
private noncomputable def twinPrimeConstant : ℝ :=
  ∏' n : ℕ, (if 2 < n ∧ n.Prime then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1)

private theorem twinPrimeConstant_pos : 0 < twinPrimeConstant := by
  have hseries : Summable fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2 := by
    apply (summable_nat_add_iff 1).mp
    simp
  have hsum : Summable twinCorrection := by
    refine hseries.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · unfold twinCorrection
      split <;> positivity
    · unfold twinCorrection
      split
      · rfl
      · positivity
  have hpos (n : ℕ) : 0 < 1 + -twinCorrection n := by
    unfold twinCorrection
    split_ifs with hn
    · have hn' : (2 : ℝ) < n := by exact_mod_cast hn.1
      have hsq : 1 < ((n : ℝ) - 1) ^ 2 := by nlinarith
      have hfrac : (1 : ℝ) / ((n : ℝ) - 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
      linarith
    · norm_num
  calc
    0 < Real.exp (∑' n, Real.log (1 + -twinCorrection n)) := Real.exp_pos _
    _ = ∏' n, (1 + -twinCorrection n) :=
      Real.rexp_tsum_eq_tprod hpos (Real.summable_log_one_add_of_summable hsum.neg)
    _ = twinPrimeConstant := by
      unfold twinPrimeConstant
      congr 1
      funext n
      unfold twinCorrection
      split <;> simp [sub_eq_add_neg]

private theorem prime_residue {p : ℕ} (hp : p.Prime) (h3 : p % 4 ≠ 3) :
    p = 2 ∨ p % 4 = 1 := by
  rcases hp.eq_two_or_odd with h2 | hodd
  · exact Or.inl h2
  · exact Or.inr (by omega)

private theorem count_split {x : ℕ} (hx : 2 < x) :
    (sophieGermainPrimesBelow x).card = (onesBelow x).card + (lucasianPrimesBelow x).card + 1 := by
  have hpart : sophieGermainPrimesBelow x = insert 2 (onesBelow x ∪ lucasianPrimesBelow x) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union, onesBelow, lucasianPrimesBelow, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h3 : p % 4 = 3
      · exact Or.inr (Or.inr ⟨hp, h3⟩)
      · rcases prime_residue (Finset.mem_filter.mp hp).2.1 h3 with h2 | h1
        · exact Or.inl h2
        · exact Or.inr (Or.inl ⟨hp, h1⟩)
    · rintro (rfl | ⟨hp, _⟩ | ⟨hp, _⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, by decide⟩
      · exact hp
      · exact hp
  have hdisj : Disjoint (onesBelow x) (lucasianPrimesBelow x) := by
    rw [Finset.disjoint_left]
    intro p h1 h3
    simp only [onesBelow, lucasianPrimesBelow, Finset.mem_filter] at h1 h3
    omega
  have hnot : 2 ∉ onesBelow x ∪ lucasianPrimesBelow x := by
    simp [onesBelow, lucasianPrimesBelow, Finset.mem_union]
  rw [hpart, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj]

private noncomputable def scale (x : ℕ) : ℝ := Real.log (x : ℝ) ^ 2 / (x : ℝ)

private theorem scale_tendsto_zero : Tendsto scale atTop (𝓝 0) := by
  change Tendsto (fun x : ℕ => Real.log (x : ℝ) ^ 2 / (x : ℝ)) atTop (𝓝 0)
  simpa [Function.comp_def] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_natCast_atTop_atTop

/-- The Hardy–Littlewood prime-pair asymptotic for Sophie Germain primes congruent to 1 modulo 4. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    (((sophieGermainPrimesBelow x).filter (fun p => p % 4 = 1)).card : ℝ) *
      (Real.log (x : ℝ) ^ 2 / (x : ℝ))) atTop
    (𝓝 (∏' n : ℕ, (if 2 < n ∧ n.Prime then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1)))

/-- The Hardy–Littlewood prime-pair asymptotic for Sophie Germain primes congruent to 3 modulo 4. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ => ((lucasianPrimesBelow x).card : ℝ) *
    (Real.log (x : ℝ) ^ 2 / (x : ℝ))) atTop
    (𝓝 (∏' n : ℕ, (if 2 < n ∧ n.Prime then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307121.main := by
  intro h1 h3
  change Tendsto (fun x : ℕ => ((onesBelow x).card : ℝ) * scale x) atTop (𝓝 twinPrimeConstant) at h1
  change Tendsto (fun x : ℕ => ((lucasianPrimesBelow x).card : ℝ) * scale x) atTop (𝓝 twinPrimeConstant) at h3
  refine ⟨?_, fun _ hp _ h => prime_residue hp h⟩
  have htotal : Tendsto (fun x : ℕ => ((sophieGermainPrimesBelow x).card : ℝ) * scale x)
      atTop (𝓝 (twinPrimeConstant + twinPrimeConstant)) := by
    have hadd := (h1.add h3).add scale_tendsto_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℕ)] with x hx
    have hcast : ((sophieGermainPrimesBelow x).card : ℝ) =
        ((onesBelow x).card : ℝ) + ((lucasianPrimesBelow x).card : ℝ) + 1 := by
      exact_mod_cast count_split hx
    rw [hcast, add_mul, add_mul, one_mul]
  have hC := twinPrimeConstant_pos
  have hsum : twinPrimeConstant + twinPrimeConstant ≠ 0 := (add_pos hC hC).ne'
  have hratio := h3.div htotal hsum
  rw [show twinPrimeConstant / (twinPrimeConstant + twinPrimeConstant) = 1 / 2 by
    field_simp
    norm_num] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with x hx
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hlog := Real.log_pos (show (1 : ℝ) < x by linarith)
  have hscale : scale x ≠ 0 := (div_pos (pow_pos hlog _) (by linarith : (0 : ℝ) < x)).ne'
  exact mul_div_mul_right _ _ hscale

end OMA.R_oeis_a307121_R1
