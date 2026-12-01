import OMAReductions.R_RiemannZetaValues_irrational_eleven_R1
import Mathlib

/-!
# Even truncations of the Borwein–Bradley series for ζ(11)

The index of the first term is zero. At index k the original summation
index is k + 1. The tail bound and the identification with the Riemann zeta function are
proved separately, using a finite Wilf–Zeilberger telescoping identity.
-/

namespace ZetaElevenTail

open Filter Finset
open scoped Topology

noncomputable def fourth (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)^4

noncomputable def harmonicFour (k : ℕ) : ℝ := ∑ j ∈ range k, fourth j

noncomputable def harmonicEight (k : ℕ) : ℝ := ∑ j ∈ range k, (fourth j)^2

noncomputable def coefficient (k : ℕ) : ℝ :=
  (fourth k)^2 + 5 * fourth k * harmonicFour k +
    (25 * (harmonicFour k)^2 - 15 * harmonicEight k) / 2

noncomputable def denominator (k : ℕ) : ℝ := ((k : ℝ) + 1)^3 * (Nat.centralBinom (k + 1) : ℝ)

noncomputable def magnitude (k : ℕ) : ℝ := 5 * coefficient k / (2 * denominator k)

noncomputable def truncation (n : ℕ) : ℝ := ∑ k ∈ range n, (-1 : ℝ)^k * magnitude k

lemma fourth_pos (j : ℕ) : 0 < fourth j := by unfold fourth; positivity

lemma fourth_le_one (j : ℕ) : fourth j ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < ((j : ℝ) + 1)^4)).mpr
  simpa using (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j] : 1 ≤ (j : ℝ) + 1) : 1 ≤ ((j : ℝ) + 1)^4)

lemma fourth_le_quarter {j : ℕ} (hj : 1 ≤ j) : fourth j ≤ 1/4 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  apply (div_le_iff₀ (by positivity : 0 < ((j : ℝ)+1)^4)).mpr
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
    (show (2 : ℝ) ≤ j+1 by linarith) 4
  linarith

lemma harmonicFour_lower {k : ℕ} (hk : 1 ≤ k) : 1 ≤ harmonicFour k := by
  have bound := Finset.single_le_sum (f := fourth)
    (fun j (_ : j ∈ range k) => (fourth_pos j).le) (mem_range.mpr (show 0 < k by omega))
  simpa [harmonicFour, fourth] using bound

lemma harmonicEight_lower {k : ℕ} (hk : 1 ≤ k) : 1 ≤ harmonicEight k := by
  have bound := Finset.single_le_sum (f := fun j => (fourth j)^2)
    (fun j (_ : j ∈ range k) => sq_nonneg _) (mem_range.mpr (show 0 < k by omega))
  simpa [harmonicEight, fourth] using bound

lemma harmonicEight_le_four (k : ℕ) : harmonicEight k ≤ harmonicFour k := by
  apply Finset.sum_le_sum
  intro j _
  nlinarith [mul_nonneg (fourth_pos j).le (sub_nonneg.mpr (fourth_le_one j))]

/-- Summing the bound 1/(j+1)^4 ≤ (1/j - 1/(j+1))/4 from j = 1. -/
lemma harmonicFour_upper_aux (k : ℕ) (hk : 1 ≤ k) :
    harmonicFour k ≤ 5/4 - 1 / (4 * (k : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [harmonicFour, fourth]
  | succ k hk ih =>
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hstep : fourth k ≤ 1 / (4 * (k : ℝ)) - 1 / (4 * ((k : ℝ) + 1)) := by
      unfold fourth
      field_simp
      nlinarith [sq_nonneg ((k : ℝ) - 1), mul_nonneg (sq_nonneg (k : ℝ)) hk0.le]
    rw [harmonicFour, sum_range_succ]
    change harmonicFour k + fourth k ≤ _
    push_cast
    linarith

lemma coefficient_bounds {k : ℕ} (hk : 1 ≤ k) :
    5 ≤ coefficient k ∧ coefficient k ≤ 14 := by
  have ha := harmonicFour_lower hk
  have ha' : harmonicFour k ≤ 5/4 := (harmonicFour_upper_aux k hk).trans (sub_le_self _ (by positivity))
  have hb := harmonicEight_lower hk
  have hb' := harmonicEight_le_four k
  have hv := (fourth_pos k).le
  have hv' := fourth_le_quarter hk
  unfold coefficient
  constructor
  · nlinarith [mul_nonneg hv (by linarith : 0 ≤ harmonicFour k),
      mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ harmonicFour k)]
  · have hs := mul_self_le_mul_self (by linarith : 0 ≤ harmonicFour k) ha'
    have hvs := mul_self_le_mul_self hv hv'
    have hva := mul_le_mul hv' ha' (by linarith) (by norm_num)
    nlinarith

lemma three_central_le_succ (n : ℕ) (hn : 1 ≤ n) :
    3 * n.centralBinom ≤ (n+1).centralBinom := by
  apply Nat.le_of_mul_le_mul_left (c := n+1) _ (by omega)
  rw [Nat.succ_mul_centralBinom_succ]
  calc
    _ = (3*(n+1))*n.centralBinom := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

lemma denominator_pos (k : ℕ) : 0 < denominator k := by
  unfold denominator
  have := Nat.centralBinom_pos (k+1)
  positivity

lemma triple_denominator_le_succ (k : ℕ) : 3 * denominator k ≤ denominator (k+1) := by
  have hbin : (3 : ℝ) * ((k+1).centralBinom : ℝ) ≤ ((k+1+1).centralBinom : ℝ) := by
    exact_mod_cast three_central_le_succ (k+1) (by omega)
  unfold denominator
  rw [Nat.cast_add_one]
  calc
    _ = ((k : ℝ)+1)^3 * (3*((k+1).centralBinom : ℝ)) := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      hbin (by positivity) (by positivity)

lemma magnitude_pos (k : ℕ) : 0 < magnitude k := by
  have hd := denominator_pos k
  rcases k with _ | k
  · norm_num [magnitude, coefficient, harmonicFour, harmonicEight, fourth, denominator,
      show Nat.centralBinom 1 = 2 by decide]
  · have := (coefficient_bounds (k := k+1) (by omega)).1
    unfold magnitude
    positivity

lemma magnitude_succ_lt (k : ℕ) : magnitude (k+1) < magnitude k := by
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num [magnitude, coefficient, harmonicFour, harmonicEight, fourth, denominator,
      sum_range_succ, show Nat.centralBinom 1 = 2 by decide, show Nat.centralBinom 2 = 6 by decide]
  have low := (coefficient_bounds (k := k) (by omega)).1
  have high := (coefficient_bounds (k := k+1) (by omega)).2
  have hd := denominator_pos k
  have hs := denominator_pos (k+1)
  have compare : coefficient (k+1) * denominator k < coefficient k * denominator (k+1) := calc
    _ ≤ 14 * denominator k := mul_le_mul_of_nonneg_right high hd.le
    _ < 5 * (3 * denominator k) := by linarith
    _ ≤ _ := mul_le_mul low (triple_denominator_le_succ k) (by positivity) (by linarith)
  unfold magnitude
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [compare]

/-- From k = 5 on, a whole term is at most 4^(-(k+1)). -/
lemma magnitude_le_geometric {k : ℕ} (hk : 5 ≤ k) :
    magnitude k ≤ (1/4 : ℝ)^(k+1) := by
  have hK : (6 : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast (show 6 ≤ k+1 by omega)
  have cb : (4 : ℝ)^(k+1) ≤ ((k : ℝ)+1) * ((k+1).centralBinom : ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom (k+1) (by omega)).le
  have high := (coefficient_bounds (k := k) (by omega)).2
  have hs : (6 : ℝ)^2 ≤ ((k : ℝ)+1)^2 := by gcongr
  have coeff : 5 * coefficient k ≤ 2 * ((k : ℝ)+1)^2 := by linarith
  have hd := denominator_pos k
  rw [one_div, inv_pow, ← one_div]
  unfold magnitude
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (2 * ((k : ℝ)+1)^2) * (((k : ℝ)+1) * ((k+1).centralBinom : ℝ)) :=
      mul_le_mul coeff cb (by positivity) (by positivity)
    _ = _ := by unfold denominator; ring

lemma magnitude_summable : Summable magnitude := by
  apply (summable_nat_add_iff 5).mp
  have geometric : Summable (fun k : ℕ => (1/4 : ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Summable.of_nonneg_of_le (fun k => (magnitude_pos (k+5)).le) _ geometric
  intro k
  calc
    _ ≤ (1/4 : ℝ)^(k+5+1) := magnitude_le_geometric (by omega)
    _ ≤ (1/4 : ℝ)^k := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

noncomputable def seriesValue : ℝ := ∑' k : ℕ, (-1 : ℝ)^k * magnitude k

lemma truncation_tendsto : Tendsto truncation atTop (𝓝 seriesValue) :=
  magnitude_summable.tendsto_alternating_series_tsum

lemma next_even_difference (n : ℕ) :
    truncation (2*(n+1)) - truncation (2*n) = magnitude (2*n) - magnitude (2*n+1) := by
  unfold truncation
  rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ]
  simp [pow_succ]
  ring

lemma even_tail_positive (n : ℕ) : 0 < seriesValue - truncation (2*n) := by
  have decreasing := antitone_nat_of_succ_le (fun k => (magnitude_succ_lt k).le)
  have lower : truncation (2*(n+1)) ≤ seriesValue :=
    Antitone.alternating_series_le_tendsto truncation_tendsto decreasing (n+1)
  linarith [next_even_difference n, magnitude_succ_lt (2*n)]

lemma even_tail_le_next (n : ℕ) :
    seriesValue - truncation (2*n) ≤ magnitude (2*n) := by
  have decreasing := antitone_nat_of_succ_le (fun k => (magnitude_succ_lt k).le)
  have upper : seriesValue ≤ truncation (2*n+1) :=
    Antitone.tendsto_le_alternating_series truncation_tendsto decreasing n
  unfold truncation at upper ⊢
  rw [sum_range_succ] at upper
  simpa using (sub_le_iff_le_add'.mpr upper)

/-- For every n ≥ 3 the positive error in the first 2n terms is ≤ 16⁻ⁿ/4. -/
theorem even_tail_bound {n : ℕ} (hn : 3 ≤ n) :
    0 < seriesValue - truncation (2*n) ∧
    seriesValue - truncation (2*n) ≤ (1/16 : ℝ)^n / 4 := by
  refine ⟨even_tail_positive n, (even_tail_le_next n).trans ?_⟩
  calc
    _ ≤ (1/4 : ℝ)^(2*n+1) := magnitude_le_geometric (by omega)
    _ = _ := by rw [pow_succ, pow_mul]; norm_num; ring

/-- The rational expression in the proposed reduction, with its one-based indices. -/
def rationalTerm (k : ℕ) : ℚ :=
  let v : ℚ := 1 / (k : ℚ)^4
  let A := ∑ j ∈ Icc 1 (k-1), 1 / (j : ℚ)^4
  let B := ∑ j ∈ Icc 1 (k-1), 1 / (j : ℚ)^8
  5 * (-1 : ℚ)^(k+1) / (2 * (k : ℚ)^3 * ((2*k).choose k : ℚ)) *
    (v^2 + 5*v*A + (25*A^2 - 15*B)/2)

def rationalTruncation (n : ℕ) : ℚ := ∑ k ∈ Icc 1 (2*n), rationalTerm k

lemma oneBased_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ j ∈ Icc 1 n, f j = ∑ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

lemma rationalTerm_cast (k : ℕ) :
    (rationalTerm (k+1) : ℝ) = (-1 : ℝ)^k * magnitude k := by
  unfold rationalTerm magnitude coefficient denominator harmonicFour harmonicEight fourth
  push_cast
  simp only [oneBased_sum, Nat.cast_add_one,
    Nat.centralBinom_eq_two_mul_choose, pow_succ (-1 : ℝ)]
  have sum8 : (∑ j ∈ range k, 1 / ((j : ℝ)+1)^8) =
      ∑ j ∈ range k, (1 / ((j : ℝ)+1)^4)^2 := by
    apply sum_congr rfl
    intro j _
    rw [div_pow, one_pow, ← pow_mul]
  rw [sum8]
  ring

lemma rationalTruncation_cast (n : ℕ) : (rationalTruncation n : ℝ) = truncation (2*n) := by
  simp [rationalTruncation, truncation, oneBased_sum, rationalTerm_cast]

theorem rational_even_tail {n : ℕ} (hn : 3 ≤ n) :
    0 < seriesValue - (rationalTruncation n : ℝ) ∧
    seriesValue - (rationalTruncation n : ℝ) ≤ (1/16 : ℝ)^n / 4 := by
  rw [rationalTruncation_cast]
  exact even_tail_bound hn

/- Coefficient extraction for the published generating function.
The variable of these power series corresponds to a⁴ in Borwein–Bradley. -/

open PowerSeries

noncomputable def geometricSeries (v : ℝ) : PowerSeries ℝ := PowerSeries.mk (fun r => v^r)

noncomputable def factorSeries (v : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun r => if r = 0 then 1 else 5*v^r)

lemma geometricSeries_spec (v : ℝ) :
    (1 - C v * X) * geometricSeries v = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp [geometricSeries]
  | succ n =>
    simp [geometricSeries, PowerSeries.coeff_mk, pow_succ]
    ring

lemma factorSeries_spec (v : ℝ) :
    (1 - C v * X) * factorSeries v = 1 + C (4*v) * X := by
  ext n
  rw [sub_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp [factorSeries]
  | succ n =>
    cases n <;> simp [factorSeries, PowerSeries.coeff_mk, pow_succ] <;> ring

noncomputable def productSeries (k : ℕ) : PowerSeries ℝ :=
  ∏ j ∈ range k, factorSeries (fourth j)

lemma linear_product (p q : PowerSeries ℝ) :
    coeff 1 (p*q) = coeff 0 p * coeff 1 q + coeff 1 p * coeff 0 q := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i p * coeff j q)]
  norm_num [Finset.sum_range_succ]

lemma quadratic_product (p q : PowerSeries ℝ) :
    coeff 2 (p*q) = coeff 0 p * coeff 2 q + coeff 1 p * coeff 1 q + coeff 2 p * coeff 0 q := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i p * coeff j q)]
  norm_num [Finset.sum_range_succ]

lemma productSeries_coeffs (k : ℕ) :
    coeff 0 (productSeries k) = 1 ∧
    coeff 1 (productSeries k) = 5 * harmonicFour k ∧
    coeff 2 (productSeries k) = (25 * (harmonicFour k)^2 - 15 * harmonicEight k)/2 := by
  induction k with
  | zero => simp [productSeries, harmonicFour, harmonicEight]
  | succ k ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have step : productSeries (k+1) = productSeries k * factorSeries (fourth k) := prod_range_succ _ _
    have ha : harmonicFour (k+1) = harmonicFour k + fourth k := sum_range_succ _ _
    have hb : harmonicEight (k+1) = harmonicEight k + (fourth k)^2 := sum_range_succ _ _
    rw [step, ha, hb, linear_product, quadratic_product, h0, h1, h2]
    have hconst : constantCoeff (productSeries k) = 1 := by
      simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    simp [factorSeries, coeff_mk, hconst]
    constructor <;> ring

noncomputable def summandSeries (k : ℕ) : PowerSeries ℝ :=
  geometricSeries (fourth k) * productSeries k

theorem quadratic_coefficient (k : ℕ) : coeff 2 (summandSeries k) = coefficient k := by
  obtain ⟨h0,h1,h2⟩ := productSeries_coeffs k
  rw [summandSeries, quadratic_product, h0, h1, h2]
  simp [geometricSeries, coefficient, coeff_mk]
  ring

end ZetaElevenTail

/- Finite WZ telescoping for the coefficient of degree two.
The pair specializes Hessami Pilehrood & Hessami Pilehrood, Theorem 3,
Electronic Journal of Combinatorics 18(2), P35. -/
namespace ZetaElevenTail
open Finset PowerSeries Filter
open scoped Topology

noncomputable def denomP (j : ℕ) : PowerSeries ℝ := C (((j:ℝ)+1)^4) - X
noncomputable def numerP (j : ℕ) : PowerSeries ℝ := C (((j:ℝ)+1)^4) + 4*X
noncomputable def invD (j : ℕ) : PowerSeries ℝ := C (fourth j) * geometricSeries (fourth j)

lemma denom_inv (j : ℕ) : denomP j * invD j = 1 := by
  have he : (((j:ℝ)+1)^4) * fourth j = 1 := by unfold fourth; field_simp
  have h : denomP j * C (fourth j) = 1 - C (fourth j) * X := by
    unfold denomP
    rw [sub_mul, ← map_mul, he, map_one]
    ring
  simpa only [invD, ← mul_assoc, h] using geometricSeries_spec (fourth j)

noncomputable def topP (n : ℕ) : PowerSeries ℝ := ∏ j ∈ range n, numerP j
noncomputable def botP (n k : ℕ) : PowerSeries ℝ := ∏ j ∈ range (n+1), invD (k+j)
noncomputable def weight (n : ℕ) : ℝ := (-1:ℝ)^n / (n.centralBinom : ℝ)
noncomputable def core (n k : ℕ) : PowerSeries ℝ := C (weight n) * topP n * botP n k

noncomputable def ratio (n : ℕ) : ℝ := -((n:ℝ)+1) / (2*(2*(n:ℝ)+1))

lemma weight_succ (n : ℕ) : weight (n+1) = ratio n * weight n := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) = 2*(2*n+1)*(n.centralBinom:ℝ) := by exact_mod_cast h
  have h0 : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have h1 : (0:ℝ) < (n+1).centralBinom := by exact_mod_cast Nat.centralBinom_pos (n+1)
  unfold weight ratio
  rw [pow_succ]
  field_simp
  linear_combination h'

lemma core_down (n k : ℕ) :
    denomP (k+n+1) * core (n+1) k = C (ratio n) * numerP n * core n k := by
  have ht : topP (n+1) = topP n * numerP n := prod_range_succ _ _
  have hb : botP (n+1) k = botP n k * invD (k+n+1) := by
    unfold botP
    rw [prod_range_succ]
    rfl
  rw [core, ht, hb, weight_succ, map_mul, core]
  linear_combination (C (ratio n) * C (weight n) * topP n * numerP n * botP n k) * (denom_inv (k+n+1))

lemma core_across (n k : ℕ) :
    denomP (k+n+1) * core n (k+1) = denomP k * core n k := by
  let m := ∏ j ∈ range n, invD (k+1+j)
  have hl : botP n (k+1) = m * invD (k+n+1) := by
    unfold botP
    rw [prod_range_succ]
    simp [m, Nat.add_right_comm]
  have hr : botP n k = m * invD k := by
    unfold botP
    rw [prod_range_succ']
    simp [m, Nat.add_comm, Nat.add_left_comm]
  rw [core, hl, core, hr]
  linear_combination (C (weight n) * topP n * m) * (denom_inv (k+n+1)) -
    (C (weight n) * topP n * m) * (denom_inv k)

noncomputable def rowFactor (n k : ℕ) : ℝ := ((n:ℝ)+2*k+2)/2
noncomputable def colFactor (n k : ℕ) : ℝ :=
  (5*((n:ℝ)+1)^2 + (k:ℝ)*(2*k+6*(n+1))) / (4*(2*n+1))
noncomputable def row (n k : ℕ) : PowerSeries ℝ := C (rowFactor n k) * core n k
noncomputable def col (n k : ℕ) : PowerSeries ℝ := C (colFactor n k) * core n k

lemma linear_certificate (a b c d x y z : ℝ)
    (h₀ : a*x-b*y-c*z+d*y = 0) (h₁ : 4*a+b+c-d = 0) :
    C a*(C x+4*X) - C b*(C y-X) - C c*(C z-X) + C d*(C y-X) = 0 := by
  calc
    _ = C (a*x-b*y-c*z+d*y) + C (4*a+b+c-d)*X := by
      simp only [map_add, map_sub, map_mul, map_ofNat]
      ring
    _ = 0 := by rw [h₀, h₁]; simp

lemma local_certificate (n k : ℕ) :
    C (rowFactor (n+1) k * ratio n) * numerP n -
    C (rowFactor n k) * denomP (k+n+1) -
    C (colFactor n (k+1)) * denomP k + C (colFactor n k) * denomP (k+n+1) = 0 := by
  apply linear_certificate <;> unfold rowFactor colFactor ratio <;> push_cast <;> field_simp <;> ring

theorem wz_step (n k : ℕ) : row (n+1) k - row n k = col n (k+1) - col n k := by
  have h := local_certificate n k
  rw [map_mul] at h
  have hz : denomP (k+n+1) * (row (n+1) k - row n k - (col n (k+1) - col n k)) = 0 := by
    unfold row col
    linear_combination C (rowFactor (n+1) k) * core_down n k -
      C (colFactor n (k+1)) * core_across n k + core n k * h
  have hs := congrArg (fun p => invD (k+n+1) * p) hz
  rw [← mul_assoc, mul_comm (invD _), denom_inv, one_mul, mul_zero] at hs
  exact sub_eq_zero.mp hs


noncomputable def pairs (n k : ℕ) : PowerSeries ℝ := ∏ j ∈ range n, (numerP j * invD (k+j))

lemma core_pairs (n k : ℕ) :
    core n k = C (weight n) * pairs n k * invD (k+n) := by
  unfold core topP botP pairs
  rw [prod_range_succ, prod_mul_distrib]
  ring

lemma pair_on_axis (j : ℕ) : numerP j * invD j = factorSeries (fourth j) := by
  have he : (((j:ℝ)+1)^4) * fourth j = 1 := by unfold fourth; field_simp
  have hn : numerP j * C (fourth j) = 1 + C (4*fourth j)*X := by
    unfold numerP
    rw [add_mul, ← map_mul, he, map_one, map_mul, map_ofNat]
    ring
  rw [invD, ← mul_assoc, hn, ← factorSeries_spec (fourth j)]
  calc
    _ = ((1 - C (fourth j) * X) * geometricSeries (fourth j)) * factorSeries (fourth j) := by ring
    _ = _ := by rw [geometricSeries_spec, one_mul]

lemma pairs_on_axis (n : ℕ) : pairs n 0 = productSeries n := by
  simp [pairs, productSeries, pair_on_axis]

lemma row_zero (k : ℕ) : coeff 2 (row 0 k) = 1/((k:ℝ)+1)^11 := by
  simp [row, rowFactor, core_pairs, pairs, invD, weight, geometricSeries, fourth,
    coeff_mk, Nat.centralBinom]
  field_simp

lemma col_zero (n : ℕ) : coeff 2 (col n 0) = (-1:ℝ)^n * magnitude n := by
  rw [col, core_pairs, pairs_on_axis, Nat.zero_add, invD]
  have h : C (colFactor n 0) * (C (weight n) * productSeries n *
      (C (fourth n) * geometricSeries (fourth n))) =
      C (colFactor n 0 * weight n * fourth n) * summandSeries n := by
    unfold summandSeries
    simp only [map_mul]
    ring
  rw [h, coeff_C_mul, quadratic_coefficient]
  have hc : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) = 2*(2*n+1)*(n.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have h0 : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have h1 : (0:ℝ) < (n+1).centralBinom := by exact_mod_cast Nat.centralBinom_pos (n+1)
  unfold magnitude denominator weight colFactor fourth
  push_cast
  field_simp
  linear_combination 10 * coefficient n * ((n:ℝ)+1) * hc

lemma sum_differences {A : Type*} [AddCommGroup A] (f : ℕ → A) (m : ℕ) :
    (∑ i ∈ range m, (f (i+1)-f i)) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; abel

theorem finite_rectangle (N K : ℕ) :
    (∑ k ∈ range K, row N k) - (∑ k ∈ range K, row 0 k) =
    (∑ n ∈ range N, col n K) - (∑ n ∈ range N, col n 0) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  calc
    _ = ∑ k ∈ range K, ∑ n ∈ range N, (row (n+1) k - row n k) := by
      apply sum_congr rfl
      intro k _
      exact (sum_differences (fun n => row n k) N).symm
    _ = ∑ n ∈ range N, ∑ k ∈ range K, (col n (k+1) - col n k) := by
      simp only [wz_step]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro n _
      exact sum_differences (col n) K


lemma pair_coefficients (j k : ℕ) :
    let p := numerP j * invD (k+j)
    0 ≤ coeff 0 p ∧ coeff 0 p ≤ 1 ∧ 0 ≤ coeff 1 p ∧ coeff 1 p ≤ 5 ∧
    0 ≤ coeff 2 p ∧ coeff 2 p ≤ 5 := by
  let w := fourth (k+j)
  let a := ((j:ℝ)+1)^4 * w
  have hw : 0 ≤ w := (fourth_pos _).le
  have hw1 : w ≤ 1 := fourth_le_one _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a,w,fourth]
    rw [mul_one_div, div_le_one (by positivity)]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h : numerP j * invD (k+j) =
      C a * geometricSeries w + C (4*w) * (X * geometricSeries w) := by
    unfold numerP invD
    dsimp only [a,w]
    simp only [map_mul, map_ofNat]
    ring
  dsimp only
  rw [h]
  simp only [map_add, coeff_C_mul]
  simp [geometricSeries, coeff_mk, coeff_zero_eq_constantCoeff_apply]
  have hw2 : w^2 ≤ 1 := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hw1)]
  have h1 := mul_le_mul ha1 hw1 hw (by norm_num : (0:ℝ) ≤ 1)
  have h2 := mul_le_mul ha1 hw2 (sq_nonneg w) (by norm_num : (0:ℝ) ≤ 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | positivity | assumption | nlinarith

lemma pairs_bounds (n k : ℕ) :
    let p := pairs n k
    0 ≤ coeff 0 p ∧ coeff 0 p ≤ 1 ∧ 0 ≤ coeff 1 p ∧ coeff 1 p ≤ 5*n ∧
    0 ≤ coeff 2 p ∧ coeff 2 p ≤ (5*(n:ℝ))^2 := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := ih
    obtain ⟨hu, hu', hv, hv', hw, hw'⟩ := pair_coefficients n k
    have hs : pairs (n+1) k = pairs n k * (numerP n * invD (k+n)) := prod_range_succ _ _
    dsimp only
    rw [hs, linear_product, quadratic_product]
    have hconst : coeff 0 (pairs n k * (numerP n * invD (k+n))) =
        coeff 0 (pairs n k) * coeff 0 (numerP n * invD (k+n)) := by simp
    rw [hconst]
    push_cast
    have h₀ := mul_le_mul ha' hu' hu (by norm_num : (0:ℝ) ≤ 1)
    have h₁ := mul_le_mul ha' hv' hv (by norm_num : (0:ℝ) ≤ 1)
    have h₂ := mul_le_mul hb' hu' hu (by positivity)
    have h₃ := mul_le_mul ha' hw' hw (by norm_num : (0:ℝ) ≤ 1)
    have h₄ := mul_le_mul hb' hv' hv (by positivity)
    have h₅ := mul_le_mul hc' hu' hu (by positivity)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | positivity | nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma binomial_absorbs_polynomial (n : ℕ) :
    1+5*n+(5*(n:ℝ))^2 ≤ 100 * (n.centralBinom:ℝ) := by
  rcases n with _ | n
  · norm_num [Nat.centralBinom]
  rcases n with _ | n
  · norm_num [Nat.centralBinom]
  induction n with
  | zero => norm_num [Nat.centralBinom, Nat.choose]
  | succ n ih =>
    have h := three_central_le_succ (n+2) (by omega)
    have hr : 3 * ((n+2).centralBinom:ℝ) ≤ ((n+2+1).centralBinom:ℝ) := by exact_mod_cast h
    push_cast at ih ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]

lemma coeff_bound_core (n k : ℕ) : |coeff 2 (core n k)| ≤ 100 * fourth (k+n) := by
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := pairs_bounds n k
  let w := fourth (k+n)
  have hw : 0 ≤ w := (fourth_pos _).le
  have hw' : w ≤ 1 := fourth_le_one _
  have hw2 : w^2 ≤ 1 := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hw')]
  have hprod : core n k = C (weight n * w) * (pairs n k * geometricSeries w) := by
    rw [core_pairs, invD, map_mul]
    dsimp only [w]
    ring
  rw [hprod, coeff_C_mul, quadratic_product]
  simp only [geometricSeries, coeff_mk, pow_zero, pow_one, mul_one]
  have hp : 0 ≤ coeff 0 (pairs n k)*w^2 + coeff 1 (pairs n k)*w + coeff 2 (pairs n k) := by positivity
  rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hp]
  have hcb : (0:ℝ) < (n.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  have habs : |weight n| = 1/(n.centralBinom:ℝ) := by
    simp [weight, abs_div, abs_pow, abs_of_pos hcb]
  rw [habs]
  have ht : coeff 0 (pairs n k)*w^2 + coeff 1 (pairs n k)*w + coeff 2 (pairs n k)
      ≤ 100*(n.centralBinom:ℝ) := by
    apply le_trans _ (binomial_absorbs_polynomial n)
    nlinarith [mul_le_mul ha' hw2 (sq_nonneg w) (by norm_num : (0:ℝ) ≤ 1),
      mul_le_mul hb' hw' hw (by positivity)]
  change 1/(n.centralBinom:ℝ) * w * _ ≤ 100*w
  calc
    _ ≤ 1/(n.centralBinom:ℝ) * w * (100*(n.centralBinom:ℝ)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by field_simp


lemma boundary_estimates (n k : ℕ) :
    |coeff 2 (row n k)| ≤ 1300/((k:ℝ)+n+1)^2 ∧
    |coeff 2 (col n k)| ≤ 1300/((k:ℝ)+n+1)^2 := by
  let t : ℝ := (k:ℝ)+n+1
  have ht : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have ht0 : 0 < t := by linarith
  have hnk : (n:ℝ)+1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk : (k:ℝ) ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : colFactor n k ≤ 13*t^2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(2*(n:ℝ)+1))).mpr
    have h₁ := mul_self_le_mul_self (by positivity : 0 ≤ (n:ℝ)+1) hnk
    have h₂ : (k:ℝ)*(2*k+6*(n+1)) ≤ t*(2*t+6*t) :=
      mul_le_mul hk (by linarith) (by positivity) ht0.le
    have h₃ : 13*t^2 ≤ 13*t^2*(4*(2*(n:ℝ)+1)) := by
      exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    nlinarith
  have hr : rowFactor n k ≤ 13*t^2 := by
    unfold rowFactor
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht), Nat.cast_nonneg (α := ℝ) n]
  have corebound : |coeff 2 (core n k)| ≤ 100 * (1/t^4) := by
    simpa [t, fourth] using coeff_bound_core n k
  have finish (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 13*t^2) :
      |coeff 2 (C a * core n k)| ≤ 1300/t^2 := by
    rw [coeff_C_mul, abs_mul, abs_of_nonneg ha]
    calc
      _ ≤ (13*t^2)*(100*(1/t^4)) := mul_le_mul ha' corebound (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; norm_num
  exact ⟨finish _ (by unfold rowFactor; positivity) hr, finish _ (by unfold colFactor; positivity) hc⟩

lemma square_boundary_bound (f : ℕ → ℕ → ℝ)
    (hf : ∀ N k, |f N k| ≤ 1300/((k:ℝ)+N+1)^2) (N : ℕ) :
    |∑ k ∈ range N, f N k| ≤ 1300/((N:ℝ)+1) := by
  have hN : 0 < (N:ℝ)+1 := by positivity
  calc
    _ ≤ ∑ k ∈ range N, |f N k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range N, 1300/((N:ℝ)+1)^2 := by
      apply sum_le_sum
      intro k _
      apply (hf N k).trans
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      field_simp
      linarith

lemma square_boundary_tendsto (f : ℕ → ℕ → ℝ)
    (hf : ∀ N k, |f N k| ≤ 1300/((k:ℝ)+N+1)^2) :
    Tendsto (fun N => ∑ k ∈ range N, f N k) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 1300
  have hb : Tendsto (fun N : ℕ => 1300/((N:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h
  exact squeeze_zero_norm (fun N => by simpa [Real.norm_eq_abs] using square_boundary_bound f hf N) hb


/-- Summing the WZ identity over a square and taking the coefficient of degree
two identifies the series with the Dirichlet series, with no identity assumed. -/
theorem sum_equals_dirichlet : seriesValue = ∑' k : ℕ, 1/((k:ℝ)+1)^11 := by
  let f : ℕ → ℕ → ℝ := fun n k => coeff 2 (row n k)
  let g : ℕ → ℕ → ℝ := fun k n => coeff 2 (col n k)
  have hf : ∀ n k, |f n k| ≤ 1300/((k:ℝ)+n+1)^2 := fun n k => (boundary_estimates n k).1
  have hg : ∀ k n, |g k n| ≤ 1300/((n:ℝ)+k+1)^2 := by
    intro k n
    simpa only [add_comm (n:ℝ) (k:ℝ)] using (boundary_estimates n k).2
  have he (N : ℕ) :
      (∑ k ∈ range N, 1/((k:ℝ)+1)^11) - truncation N =
      (∑ k ∈ range N, f N k) - ∑ n ∈ range N, g N n := by
    have h := congrArg (coeff 2) (finite_rectangle N N)
    simp only [map_sub, map_sum, row_zero, col_zero] at h
    dsimp only [f,g,truncation]
    linarith
  have summable_dirichlet : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^11) := by
    have h : Summable (fun k : ℕ => 1/(k:ℝ)^11) := Real.summable_one_div_nat_pow.mpr (by decide)
    simpa using (summable_nat_add_iff 1).mpr h
  have h₁ := summable_dirichlet.tendsto_sum_tsum_nat.sub truncation_tendsto
  have h₂ := (square_boundary_tendsto f hf).sub (square_boundary_tendsto g hg)
  have h := tendsto_nhds_unique (h₁.congr (fun N => he N)) h₂
  have h' : (∑' k : ℕ, 1/((k:ℝ)+1)^11) - seriesValue = 0 := by simpa only [sub_self] using h
  exact (sub_eq_zero.mp h').symm

/-- Coefficient-of-degree-two Borwein–Bradley summation, proven in the kernel. -/
theorem zeta_eleven_equals_series : riemannZeta 11 = (seriesValue : ℂ) := by
  rw [sum_equals_dirichlet, Complex.ofReal_tsum]
  have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := ((11 : ℕ) : ℂ)) (by norm_num)
  change riemannZeta ((11 : ℕ) : ℂ) = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ ((11 : ℕ) : ℂ) at h
  simp only [Complex.cpow_natCast] at h
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_natCast, Nat.cast_ofNat] using h

/-- The full analytic hypothesis for the proposed reduction, unconditionally. -/
theorem analytic_tail :
    ∃ x : ℝ, riemannZeta 11 = (x : ℂ) ∧ ∀ᶠ n : ℕ in atTop,
      0 < x - (rationalTruncation n : ℝ) ∧ x - (rationalTruncation n : ℝ) ≤ (1/8 : ℝ)^n := by
  refine ⟨seriesValue, zeta_eleven_equals_series, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  obtain ⟨hp, hu⟩ := rational_even_tail hn
  refine ⟨hp, hu.trans ?_⟩
  calc
    (1/16 : ℝ)^n / 4 ≤ (1/16 : ℝ)^n := by
      have h : 0 ≤ (1/16 : ℝ)^n := by positivity
      linarith
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

end ZetaElevenTail

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_eleven_R1.H1 := by
  exact ZetaElevenTail.analytic_tail
