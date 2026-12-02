import Mathlib

/-! Best-block truncation bounds for the actual transposition distance's
near-hook character coefficients. The representation-theoretic input is the
published content formula of Renteln, Theorem 8, not an assumption of the
finite inequalities below. Row t corresponds to first-row deficit j=t+1;
the second part b is indexed by v=b-1. -/
open Finset
open scoped BigOperators
noncomputable section
namespace CayleyFourierTail

def coeff (n t v : ℕ) : ℝ := ((t:ℝ)+1)⁻¹ - ((n:ℝ)-(v:ℝ))⁻¹
def row (n t : ℕ) := range (min (t+1) (n-(t+1)))
def mass (n t : ℕ) (A : Finset ℕ) : ℝ := ∑ v ∈ A, (coeff n t v)^2
def harmonic (m : ℕ) : ℝ := ∑ t ∈ range m, ((t:ℝ)+1)⁻¹
def budget (m : ℕ) : ℕ := ∑ t ∈ range m, (t+1)
def lowEnergy (n m : ℕ) : ℝ := ∑ t ∈ range m, mass n t (row n t)
def energy (n : ℕ) (A : ℕ → Finset ℕ) : ℝ := ∑ t ∈ range n, mass n t (A t)
def count (n : ℕ) (A : ℕ → Finset ℕ) : ℕ := ∑ t ∈ range n, (A t).card

lemma coeff_bounds {n t v : ℕ} (hv : v ∈ row n t) :
    0 ≤ coeff n t v ∧ coeff n t v ≤ ((t:ℝ)+1)⁻¹ := by
  have hv' : v < n-(t+1) := lt_of_lt_of_le (mem_range.mp hv) (min_le_right ..)
  have hn : (t:ℝ)+1 ≤ (n:ℝ)-v := by exact_mod_cast (show (t:ℤ)+1 ≤ (n:ℤ)-v by omega)
  have ht : 0 < (t:ℝ)+1 := by positivity
  unfold coeff
  exact ⟨sub_nonneg.mpr (inv_anti₀ ht hn), sub_le_self _ (inv_nonneg.mpr (by linarith))⟩

lemma mass_upper {n t : ℕ} {A : Finset ℕ} (hA : A ⊆ row n t) :
    mass n t A ≤ (A.card:ℝ)*(((t:ℝ)+1)⁻¹)^2 := by
  unfold mass
  calc
    _ ≤ ∑ _v ∈ A, (((t:ℝ)+1)⁻¹)^2 := by
      apply sum_le_sum; intro v hv
      obtain ⟨h0, hu⟩ := coeff_bounds (hA hv)
      exact pow_le_pow_left₀ h0 hu _
    _ = _ := by simp

lemma mass_lower {n t : ℕ} (h : 2*(t+1) ≤ n) :
    ((t:ℝ)+1)⁻¹ - 4/(n:ℝ) ≤ mass n t (row n t) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj : (0:ℝ) < (t:ℝ)+1 := by positivity
  have hrow : row n t = range (t+1) := by unfold row; rw [min_eq_left (by omega)]
  have he (v : ℕ) (hv : v ∈ range (t+1)) :
      (((t:ℝ)+1)⁻¹)^2 - (4/(n:ℝ))*((t:ℝ)+1)⁻¹ ≤ coeff n t v ^ 2 := by
    have hv' := mem_range.mp hv
    have hy : 0 < (n:ℝ)-v := by exact_mod_cast (show (0:ℤ)<(n:ℤ)-v by omega)
    have hcomp : ((n:ℝ)-(v:ℝ))⁻¹ ≤ 2/(n:ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hy hn]
      exact_mod_cast (show (1:ℤ)*n ≤ 2*((n:ℤ)-v) by omega)
    unfold coeff
    simp only [div_eq_mul_inv] at hcomp ⊢
    nlinarith [mul_le_mul_of_nonneg_right hcomp (show 0 ≤ ((t:ℝ)+1)⁻¹ by positivity),
      sq_nonneg (((n:ℝ)-(v:ℝ))⁻¹)]
  unfold mass; rw [hrow]
  calc
    _ = ∑ _v ∈ range (t+1),
        ((((t:ℝ)+1)⁻¹)^2 - (4/(n:ℝ))*((t:ℝ)+1)⁻¹) := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    _ ≤ _ := sum_le_sum he

theorem lowEnergy_lower (n m : ℕ) (h : 2*m ≤ n) :
    harmonic m - 4*(m:ℝ)/n ≤ lowEnergy n m := by
  unfold lowEnergy harmonic
  calc
    _ = ∑ t ∈ range m, (((t:ℝ)+1)⁻¹ - 4/(n:ℝ)) := by
      rw [sum_sub_distrib]; simp; ring
    _ ≤ _ := sum_le_sum (fun t ht => mass_lower (by have := mem_range.mp ht; omega))

private lemma truncated_sum {α : Type*} [AddCommMonoid α] (n m : ℕ) (h : m ≤ n) (f : ℕ → α) :
    (∑ t ∈ range n, if t < m then f t else 0) = ∑ t ∈ range m, f t := by
  rw [← sum_filter]
  congr 1; ext t
  simp only [mem_filter, mem_range]; omega

/-- An arbitrary selection of at most the triangular budget cannot capture more than H_m
of the squared L² norm. This is a true oracle bound over all choices of irreducibles. -/
theorem oracle_upper (n m : ℕ) (hm : m ≤ n) (A : ℕ → Finset ℕ)
    (hA : ∀ t, A t ⊆ row n t) (hk : count n A ≤ budget m) :
    energy n A ≤ harmonic m := by
  let c : ℝ := (((m:ℝ)+1)⁻¹)^2
  have hrow (t : ℕ) : mass n t (A t) ≤
      (if t < m then ((t:ℝ)+1)⁻¹ else 0) +
      ((A t).card - (if t < m then (t:ℝ)+1 else 0))*c := by
    have hcard : (A t).card ≤ t+1 := by
      calc
        _ ≤ (row n t).card := card_le_card (hA t)
        _ ≤ _ := by simp [row]
    have hpos : (0:ℝ) < (t:ℝ)+1 := by positivity
    have hcu := mass_upper (hA t)
    by_cases h : t < m
    · simp only [if_pos h]
      have hgap : c ≤ (((t:ℝ)+1)⁻¹)^2 :=
        pow_le_pow_left₀ (by positivity)
          (inv_anti₀ hpos (by exact_mod_cast (show t+1 ≤ m+1 by omega))) _
      have hroom : 0 ≤ ((t:ℝ)+1) - (A t).card := by exact_mod_cast (show (0:ℤ) ≤ (t:ℤ)+1-(A t).card by omega)
      have norm : ((t:ℝ)+1)*(((t:ℝ)+1)⁻¹)^2 = ((t:ℝ)+1)⁻¹ := by field_simp
      nlinarith [mul_nonneg hroom (sub_nonneg.mpr hgap)]
    · simp only [if_neg h, sub_zero, zero_add]
      apply hcu.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact inv_anti₀ (by positivity : 0 < (m:ℝ)+1) (by exact_mod_cast (show m+1 ≤ t+1 by omega))
  unfold energy harmonic
  calc
    _ ≤ ∑ t ∈ range n, ((if t < m then ((t:ℝ)+1)⁻¹ else 0) +
        ((A t).card - (if t < m then (t:ℝ)+1 else 0))*c) := sum_le_sum (fun t _ => hrow t)
    _ = (∑ t ∈ range m, ((t:ℝ)+1)⁻¹) +
        ((count n A:ℝ) - (budget m:ℝ))*c := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, truncated_sum n m hm,
        truncated_sum n m hm]
      simp [count, budget]
    _ ≤ _ := by
      have hk' : (count n A:ℝ) ≤ budget m := by exact_mod_cast hk
      have hc : 0 ≤ c := sq_nonneg _
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk') hc]

theorem low_is_near_best (n m : ℕ) (hm : 2*m ≤ n) (A : ℕ → Finset ℕ)
    (hA : ∀ t, A t ⊆ row n t) (hk : count n A ≤ budget m) :
    energy n A - lowEnergy n m ≤ 4*(m:ℝ)/n := by
  linarith [oracle_upper n m (by omega) A hA hk, lowEnergy_lower n m hm]

def cutoff (n m t : ℕ) := if t < m then row n t else ∅

lemma cutoff_count (n m : ℕ) (hm : 2*m ≤ n) : count n (cutoff n m) = budget m := by
  unfold count budget
  calc
    _ = ∑ t ∈ range n, (if t < m then t+1 else 0) := by
      apply sum_congr rfl; intro t _
      by_cases ht : t < m
      · simp [cutoff, ht, row, min_eq_left (show t+1 ≤ n-(t+1) by omega)]
      · simp [cutoff, ht]
    _ = _ := truncated_sum n m (by omega) _

lemma cutoff_energy (n m : ℕ) (hm : m ≤ n) : energy n (cutoff n m) = lowEnergy n m := by
  unfold energy lowEnergy
  calc
    _ = ∑ t ∈ range n, (if t < m then mass n t (row n t) else 0) := by
      apply sum_congr rfl; intro t _
      by_cases ht : t < m <;> simp [cutoff, ht, mass]
    _ = _ := truncated_sum n m hm _

theorem lowEnergy_log (n m : ℕ) (hm : 2*m ≤ n) :
    Real.log ((m:ℝ)+1) - 4*m/n ≤ lowEnergy n m ∧ lowEnergy n m ≤ 1+Real.log m := by
  have hc : harmonic m = (_root_.harmonic m : ℝ) := by
    simp [harmonic, _root_.harmonic]
  have sub (t : ℕ) : cutoff n m t ⊆ row n t := by unfold cutoff; split <;> simp
  have hi := oracle_upper n m (by omega) (cutoff n m) sub (cutoff_count n m hm).le
  rw [cutoff_energy n m (by omega), hc] at hi
  have hl := lowEnergy_lower n m hm
  rw [hc] at hl
  have hlog := log_add_one_le_harmonic m
  push_cast at hlog
  constructor
  · linarith
  · exact hi.trans (harmonic_le_one_add_log m)

end CayleyFourierTail
#print axioms CayleyFourierTail.lowEnergy_log
#print axioms CayleyFourierTail.low_is_near_best
