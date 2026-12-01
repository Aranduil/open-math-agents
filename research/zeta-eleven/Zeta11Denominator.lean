import Mathlib

/-! A certified finite denominator exclusion for ζ(11), directly from the
Dirichlet series. The floor computation below uses integer arithmetic. -/

namespace ZetaElevenDenominator

open Finset Filter

noncomputable def term (k : ℕ) : ℝ := 1 / (((k : ℝ) + 1)^11)
noncomputable def partialSum (n : ℕ) : ℝ := ∑ k ∈ range n, term k
noncomputable def value : ℝ := ∑' k : ℕ, term k

lemma summable_term : Summable term := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ)^11) := Real.summable_one_div_nat_pow.mpr (by decide)
  unfold term
  simpa using (summable_nat_add_iff 1).mpr h

lemma value_eq_zeta : (value : ℂ) = riemannZeta 11 := by
  have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := ((11 : ℕ) : ℂ)) (by norm_num)
  change riemannZeta ((11 : ℕ) : ℂ) = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ ((11 : ℕ) : ℂ) at h
  simp only [Complex.cpow_natCast] at h
  rw [value, Complex.ofReal_tsum]
  simpa only [Complex.cpow_natCast, term, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast, Nat.cast_ofNat] using h.symm

lemma increment_bound (k : ℕ) (hk : 0 < k) :
    term k ≤ 1/(k : ℝ)^10 - 1/((k : ℝ)+1)^10 := by
  have hx : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold term
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

lemma partial_bound (n : ℕ) (hn : 0 < n) (j : ℕ) :
    partialSum (n+j) ≤ partialSum n + 1/(n : ℝ)^10 - 1/((n+j : ℕ) : ℝ)^10 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := increment_bound (n+j) (by omega)
    rw [Nat.add_succ, partialSum, sum_range_succ]
    change partialSum (n+j) + term (n+j) ≤ _
    push_cast at h ⊢
    push_cast at ih
    linarith

theorem series_bounds (n : ℕ) (hn : 0 < n) :
    partialSum n < value ∧ value ≤ partialSum n + 1/(n : ℝ)^10 := by
  constructor
  · have h := Summable.sum_le_tsum (range (n+1)) (f := term) (fun i _ => by unfold term; positivity) summable_term
    rw [sum_range_succ] at h
    have hp : 0 < term n := by unfold term; positivity
    exact lt_of_lt_of_le (lt_add_of_pos_right _ hp) h
  · apply le_of_tendsto summable_term.tendsto_sum_tsum_nat
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact (partial_bound n hn j).trans (sub_le_self _ (by positivity))

/-- Sum of the integer parts of the individually scaled summands. -/
def scaledSum (scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scaledSum scale n + scale / (n+1)^11

lemma scaled_increment (scale n : ℕ) :
    ((scale / (n+1)^11 : ℕ) : ℝ) ≤ scale * term n ∧
    (scale : ℝ) * term n ≤ ((scale / (n+1)^11 : ℕ) : ℝ) + 1 := by
  let d := (n+1)^11
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl : ((scale / d : ℕ) : ℝ) * (d : ℝ) ≤ scale := by exact_mod_cast Nat.div_mul_le_self scale d
  have hu : (scale : ℝ) < (d : ℝ) * (((scale / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ scale hd
  have hterm : term n = 1/(d : ℝ) := by simp [term, d]
  rw [hterm, mul_one_div]
  exact ⟨(le_div_iff₀ hd').mpr hl, (div_le_iff₀ hd').mpr (by linarith)⟩

lemma scaled_enclosure (scale n : ℕ) :
    (scaledSum scale n : ℝ) ≤ scale * partialSum n ∧
    (scale : ℝ) * partialSum n ≤ (scaledSum scale n : ℝ) + n := by
  induction n with
  | zero => simp [scaledSum, partialSum]
  | succ n ih =>
    have h := scaled_increment scale n
    rw [scaledSum, partialSum, sum_range_succ]
    change _ ≤ (scale : ℝ) * (partialSum n + term n) ∧ (scale : ℝ) * (partialSum n + term n) ≤ _
    push_cast
    rw [mul_add]
    constructor <;> linarith [ih.1, ih.2, h.1, h.2]

end ZetaElevenDenominator


namespace ZetaElevenDenominator

/- Each contribution is rounded down at 50 decimal places. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_certificate :
    scaledSum (10^50) 4096 = 100049418860411946455870228252646993639346659167647 := by
  rfl

/-- These endpoints have cross determinant one. -/
theorem farey_bounds :
    354065950959225029 / 353891062029270429 < value ∧
    value < 653517764206612451 / 653194962699777982 := by
  have h := series_bounds 4096 (by decide)
  have f := scaled_enclosure (10^50) 4096
  rw [finite_certificate] at f
  norm_num at h f ⊢
  constructor <;> linarith [h.1, h.2, f.1, f.2]

/-- Every rational representation of ζ(11) must have at least this denominator
in lowest terms. This leaves the existence of a rational representation open. -/
theorem denominator_lower_bound (q : ℚ) (hq : riemannZeta 11 = (q : ℂ)) :
    1007086024729048411 ≤ q.den := by
  have hv : value = (q : ℝ) :=
    Complex.ofReal_injective (value_eq_zeta.trans (hq.trans (Complex.ofReal_ratCast q).symm))
  obtain ⟨hl, hu⟩ := farey_bounds
  rw [hv, Rat.cast_def] at hl hu
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hl' := (div_lt_div_iff₀ (by norm_num) hd).mp hl
  have hu' := (div_lt_div_iff₀ hd (by norm_num)).mp hu
  have hlz : 354065950959225029 * (q.den : ℤ) < q.num * 353891062029270429 := by exact_mod_cast hl'
  have huz : q.num * 653194962699777982 < 653517764206612451 * (q.den : ℤ) := by exact_mod_cast hu'
  have h₁ : 354065950959225029 * (q.den : ℤ) + 1 ≤ q.num * 353891062029270429 := by omega
  have h₂ : q.num * 653194962699777982 + 1 ≤ 653517764206612451 * (q.den : ℤ) := by omega
  have hz : (1007086024729048411 : ℤ) ≤ q.den := by linarith only [h₁, h₂]
  exact_mod_cast hz

end ZetaElevenDenominator

