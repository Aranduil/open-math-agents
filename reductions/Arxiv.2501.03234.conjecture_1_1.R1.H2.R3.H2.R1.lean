import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3
import Mathlib

-- Reduction Arxiv.2501.03234.conjecture_1_1.R1.H2.R3.H2.R1 of step Arxiv.2501.03234.conjecture_1_1.R1.H2.R3.H2
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/333128
-- Credit: @surjray for the parent, @sebastianbachmaier for the original row identities.

/-!
# Signed short rows and the remaining inverse pairs

The long rows with short folded inverse can have a negative total.
Subtracting the short rows from the complete orbit formula gives them
a sign determined by inverse parity. We bound these signed terms by
a harmonic sum with explicit integer rounding losses. Only the smaller
representative of each remaining odd inverse pair needs to be counted.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3_H2_R1

open Finset
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R1 (inner_eq S_eq)
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3 (gap row_int row_even split_rows)

/-- Short rows with odd inverse carry at least one seventh of the quotient mass. -/
def H1 : Prop := ∀ n : ℕ, (2*n+1).Prime → 100000 ≤ 2*n+1 →
  let L := Nat.sqrt n / 2 + 1
  let Q (k : ℕ) := (((2*n+1)/(2*k+1) : ℕ) : ℤ)
  let good (k : ℕ) := Odd (((2*k+1 : ℕ) : ZMod (2*n+1))⁻¹).val
  (∑ k ∈ Ico 1 L, Q k) ≤ 7 * ∑ k ∈ (Ico 1 L).filter good, Q k

/-- The long rows are tested only at smaller representatives of odd inverse pairs. -/
def H2 : Prop := ∀ n : ℕ, (2*n+1).Prime → 100000 ≤ 2*n+1 →
  let L := Nat.sqrt n / 2 + 1
  let D := (univ : Finset (ZMod (2*n+1))).filter (fun a =>
    (Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val) ∧ 2*L ≤ a.val)
  5 * (∑ k ∈ Ico 1 L, (((2*n+1)/(2*k+1) : ℕ) : ℤ)) + 7 * (∑ k ∈ Ico 1 L, (k:ℤ)) ≤
    14 * ∑ a ∈ D, ∑ j ∈ Ico 1 (2*n+1), (-1:ℤ)^(a.val*j/(2*n+1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bba0fb32a2c245d7bdaccaa82e888f1d7319e5df/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @connoranderson for the full inverse_rows expansion.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/146410 (via LTS Wiki)
-- Credit: @ordinarybob for the sign correlation, inverse pairing and orbit identity.
section Assembly

variable {p : ℕ} [Fact p.Prime]

private theorem nonzero_cast {a : ℕ} (ha : a ∈ Ico 1 p) : (a : ZMod p) ≠ 0 := by
  intro equal
  obtain ⟨pos, lt⟩ := mem_Ico.mp ha
  have value := congrArg ZMod.val equal
  rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at value
  omega

private theorem interval_sum (f : ZMod p → ℤ) (zero : f 0 = 0) :
    ∑ a ∈ Ico 1 p, f (a : ZMod p) = ∑ x : ZMod p, f x := by
  have covered : (Ico 1 p).image (fun a : ℕ => (a : ZMod p)) = univ.erase 0 := by
    ext x
    simp only [mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact nonzero_cast ha
    · intro hx; exact ⟨x.val, mem_Ico.mpr ⟨ZMod.val_pos.mpr hx, x.val_lt⟩, ZMod.natCast_zmod_val x⟩
  have injective : ∀ ⦃a : ℕ⦄, a ∈ Ico 1 p → ∀ ⦃b : ℕ⦄, b ∈ Ico 1 p →
      (a : ZMod p) = (b : ZMod p) → a = b := by
    intro a ha b hb equal
    simpa only [ZMod.val_natCast_of_lt (mem_Ico.mp ha).2, ZMod.val_natCast_of_lt (mem_Ico.mp hb).2] using congrArg ZMod.val equal
  rw [← sum_erase_add univ f (mem_univ 0), zero, add_zero, ← covered, sum_image injective]

private theorem odd_neg (odd : Odd p) {x : ZMod p} (hx : x ≠ 0) : Odd (-x).val ↔ ¬ Odd x.val := by
  have : NeZero x := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero]
  have bound := x.val_lt
  simp only [Nat.odd_iff] at odd ⊢
  omega

private theorem weight_neg (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val) (x : ZMod p) : w (-x) = - w x := by
  by_cases hx : x = 0
  · simp [hx, coeff]
  have : NeZero x := ⟨hx⟩
  rw [coeff, coeff, if_neg (neg_ne_zero.mpr hx), if_neg hx, ZMod.val_neg_of_ne_zero]
  have powers : (-1 : ℤ)^(p-x.val) * (-1)^x.val = -1 := by
    rw [← pow_add, Nat.sub_add_cancel x.val_lt.le, odd.neg_one_pow]
  rcases neg_one_pow_eq_or ℤ x.val with h | h <;> rw [h] at powers ⊢ <;> linarith

private theorem floor_sign {modulus : ℕ} (odd : Odd modulus) (a j : ℕ) :
    (-1 : ℤ)^(a*j/modulus) = (-1)^(a*j) * (-1)^(a*j%modulus) := by
  have product : (-1 : ℤ)^(a*j%modulus) * (-1)^(a*j/modulus) = (-1)^(a*j) := calc
    _ = (-1 : ℤ)^(a*j%modulus) * ((-1 : ℤ)^modulus)^(a*j/modulus) := by rw [odd.neg_one_pow]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [← product]
  rcases neg_one_pow_eq_or ℤ (a*j%modulus) with h | h <;> rw [h] <;> ring

private theorem summand (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    {a j : ℕ} (ha : a ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (-1 : ℤ)^(j+1+⌊(a*j : ℚ)/p⌋₊) =
      if Odd a then -w ((a : ZMod p)*j) else -(w j * w ((a : ZMod p)*j)) := by
  have nz := mul_ne_zero (nonzero_cast ha) (nonzero_cast hj)
  have floorEq : ⌊(a*j : ℚ)/p⌋₊ = a*j/p := by rw [← Nat.cast_mul, Nat.floor_div_eq_div]
  rw [floorEq, pow_add, pow_succ, floor_sign odd, pow_mul, coeff, coeff,
    if_neg nz, if_neg (nonzero_cast hj), ZMod.val_natCast_of_lt (mem_Ico.mp hj).2, ← Nat.cast_mul, ZMod.val_natCast]
  by_cases parity : Odd a
  · rw [if_pos parity, parity.neg_one_pow]
    rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] <;> ring
  · rw [if_neg parity, (Nat.not_odd_iff_even.mp parity).neg_one_pow, one_pow]; ring

private theorem corr_neg (w row : ZMod p → ℤ) (neg : ∀ x, w (-x) = -w x)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) (a : ZMod p) : row (-a) = -row a := by
  rw [corr, corr]
  simp_rw [neg_mul, neg, mul_neg, sum_neg_distrib]

private theorem corr_inv (w row : ZMod p → ℤ)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) (a : ZMod p) : row a⁻¹ = row a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [corr, corr]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ a ha)
  intro x
  change w x * w (a*x) = w (a*x) * w (a⁻¹*(a*x))
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_comm]

private theorem theta_bridge (odd : Odd p) (w row : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) :
    Arxiv.«2501.03234».S p = ∑ a : ZMod p, if Odd a.val then row a else 0 := by
  classical
  have zero : w 0 = 0 := by simp [coeff]
  have neg := weight_neg odd w coeff
  have total : ∑ x : ZMod p, w x = 0 := by
    have reindex := (neg_involutive : Function.Involutive (fun x : ZMod p => -x)).bijective.sum_comp w
    simp_rw [neg, sum_neg_distrib] at reindex
    omega
  let contribution (a : ZMod p) : ℤ := if Odd a.val ∨ a = 0 then 0 else -row a
  unfold Arxiv.«2501.03234».S
  calc
    _ = ∑ a ∈ Ico 1 p, contribution (a : ZMod p) := by
      apply sum_congr rfl
      intro a ha
      have nza := nonzero_cast ha
      have av := ZMod.val_natCast_of_lt (mem_Ico.mp ha).2
      unfold Arxiv.«2501.03234».S'
      by_cases parity : Odd a
      · calc
          _ = ∑ j ∈ Ico 1 p, -w ((a : ZMod p)*j) := sum_congr rfl fun j hj => by rw [summand odd w coeff ha hj, if_pos parity]
          _ = ∑ x : ZMod p, -w ((a : ZMod p)*x) := interval_sum (fun x => -w ((a : ZMod p)*x)) (by simp [zero])
          _ = contribution a := by
            have perm := Equiv.sum_comp (Equiv.mulLeft₀ (a : ZMod p) nza) w
            change ∑ x : ZMod p, w ((a : ZMod p)*x) = ∑ x : ZMod p, w x at perm
            simp [contribution, av, parity, sum_neg_distrib, perm, total]
      · calc
          _ = ∑ j ∈ Ico 1 p, -(w j * w ((a : ZMod p)*j)) := sum_congr rfl fun j hj => by rw [summand odd w coeff ha hj, if_neg parity]
          _ = ∑ x : ZMod p, -(w x * w ((a : ZMod p)*x)) := interval_sum (fun x => -(w x * w ((a : ZMod p)*x))) (by simp [zero])
          _ = contribution a := by simp [contribution, av, parity, nza, corr, sum_neg_distrib]
    _ = ∑ a : ZMod p, contribution a := interval_sum _ (by simp [contribution])
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.neg (ZMod p))
      intro a
      change contribution a = if Odd (-a).val then row (-a) else 0
      by_cases ha : a = 0
      · simp [ha, contribution]
      simp only [odd_neg odd ha, corr_neg w row neg corr]
      by_cases parity : Odd a.val <;> simp [contribution, parity, ha]

private theorem corr_one (w row : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) : row 1 = (p : ℤ)-1 := by
  rw [corr, ← interval_sum (fun x : ZMod p => w x * w (1*x)) (by simp [coeff])]
  calc
    _ = ∑ _a ∈ Ico 1 p, (1 : ℤ) := by
      apply sum_congr rfl
      intro a ha
      simp only [one_mul, coeff, if_neg (nonzero_cast ha)]
      rcases neg_one_pow_eq_or ℤ (a : ZMod p).val with h | h <;> rw [h] <;> norm_num
    _ = _ := by simp [Nat.cast_sub (show 1 ≤ p from (NeZero.pos p))]

private theorem orbit_identity (odd : Odd p) (row : ZMod p → ℤ)
    (neg : ∀ a, row (-a) = -row a) (inv : ∀ a, row a⁻¹ = row a) :
    (∑ a : ZMod p, if Odd a.val then row a else 0) = row 1 +
    2 * ∑ a : ZMod p, if Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val then row a else 0 := by
  classical
  let bad (a : ZMod p) := if Odd a.val ∧ ¬Odd (a⁻¹).val then row a else 0
  let rep (a : ZMod p) := if Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val then row a else 0
  have oneVal : (1 : ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  have badneg (a : ZMod p) : bad (-a⁻¹) = -bad a := by
    by_cases ha : a = 0
    · simp [ha, bad]
    simp only [bad, inv_neg, inv_inv, odd_neg odd (inv_ne_zero ha), odd_neg odd ha, not_not, neg, inv]
    by_cases oa : Odd a.val <;> by_cases oi : Odd (a⁻¹).val <;> simp [oa, oi]
  have badzero : ∑ a : ZMod p, bad a = 0 := by
    have bij : Function.Involutive (fun a : ZMod p => -a⁻¹) := by intro a; simp
    have replace := bij.bijective.sum_comp bad
    simp_rw [badneg, sum_neg_distrib] at replace
    omega
  have same : ∑ a : ZMod p, rep a⁻¹ = ∑ a : ZMod p, rep a :=
    (inv_involutive : Function.Involutive (fun a : ZMod p => a⁻¹)).bijective.sum_comp _
  have separate (a : ZMod p) : (if Odd a.val then row a else 0) =
      bad a + rep a + rep a⁻¹ + (if a = 1 then row 1 else 0) := by
    by_cases first : a = 1
    · simp [first, oneVal, bad, rep]
    by_cases oa : Odd a.val
    · by_cases oi : Odd (a⁻¹).val
      · have different : a.val ≠ (a⁻¹).val := by
          intro equal
          have hz : a ≠ 0 := fun h => by simp [h] at oa
          have eq := ZMod.val_injective p equal
          have square : a*a = 1 := by nth_rw 2 [eq]; exact mul_inv_cancel₀ hz
          rcases mul_self_eq_one_iff.mp square with h | h
          · exact first h
          · have contrary := (odd_neg odd (one_ne_zero : (1 : ZMod p) ≠ 0)).mp (h ▸ oa)
            exact contrary (by simp [oneVal])
        rcases lt_or_gt_of_ne different with lt | gt
        · simp [first, oa, oi, lt, not_lt_of_ge lt.le, bad, rep]
        · simp [first, oa, oi, gt, not_lt_of_ge gt.le, bad, rep, inv]
      · simp [first, oa, oi, bad, rep]
    · simp [first, oa, bad, rep]
  calc
    _ = ∑ a : ZMod p, (bad a + rep a + rep a⁻¹ + (if a = 1 then row 1 else 0)) := sum_congr rfl fun a _ => separate a
    _ = row 1 + 2 * ∑ a : ZMod p, rep a := by
      simp only [sum_add_distrib, badzero, same, sum_ite_eq', mem_univ, if_true]; ring

lemma floor_correlation (odd : Odd p) (a : ZMod p) (ha : Odd a.val)
    (w : ZMod p → ℤ) (hw : ∀ x, w x = if x = 0 then 0 else (-1)^x.val) :
    (∑ x : ZMod p, w x * w (a*x)) =
    ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a.val*j/p) := by
  have hn : a ≠ 0 := by intro he; simp [he] at ha
  rw [← interval_sum (fun x => w x * w (a*x)) (by simp [hw])]
  apply sum_congr rfl
  intro j hj
  have hz := nonzero_cast hj
  rw [hw,hw,if_neg hz,if_neg (mul_ne_zero hn hz),
    floor_sign odd, pow_mul, ha.neg_one_pow, ZMod.val_mul,
    ZMod.val_natCast_of_lt (mem_Ico.mp hj).2]

theorem inverse_rows (odd : Odd p) :
    Arxiv.«2501.03234».S p = (p : ℤ) - 1 +
      2 * ∑ a ∈ (univ : Finset (ZMod p)).filter
        (fun a => Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val),
          ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a.val*j/p) := by
  let w (x : ZMod p) : ℤ := if x = 0 then 0 else (-1)^x.val
  let row (a : ZMod p) := ∑ x : ZMod p, w x * w (a*x)
  have coeff (x : ZMod p) : w x = if x = 0 then 0 else (-1)^x.val := rfl
  have corr (a : ZMod p) : row a = ∑ x : ZMod p, w x * w (a*x) := rfl
  rw [theta_bridge odd w row coeff corr,
    orbit_identity odd row (corr_neg w row (weight_neg odd w coeff) corr) (corr_inv w row corr),
    corr_one w row coeff corr, ← sum_filter]
  congr 2
  exact sum_congr rfl fun a h => floor_correlation odd a (mem_filter.mp h).2.1 w coeff

end Assembly

/-- Each pair of consecutive floors contributes at least the integral quotient. -/
lemma alt_ge_pairs (p a k : ℕ) (hp : 0 < p) (ha : 0 < a) :
    (k:ℤ) * ((p/a : ℕ) : ℤ) ≤
    ∑ m ∈ Ico 1 (2*k+1), (-1:ℤ)^m * ((m*p-1)/a : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega)]
    have h := (gap p a (2*k+1) hp ha (by omega)).1
    have hc : (((2*k+1)*p-1)/a : ℕ) + ((p/a : ℕ) : ℤ) ≤
        (((2*k+1+1)*p-1)/a : ℕ) := by exact_mod_cast h
    rw [show (-1:ℤ)^(2*k+1) = -1 by rw [pow_succ,pow_mul]; norm_num,
      show (-1:ℤ)^(2*k+1+1) = 1 by rw [pow_succ,pow_succ,pow_mul]; norm_num,
      Nat.cast_add, Nat.cast_one]
    linarith only [ih, hc]

/-- The opposite pairing controls the complementary discrepancy. -/
lemma alt_ge_shift (p a k : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ((2*(k+1)*p-1)/a : ℕ) - (((1*p-1)/a : ℕ) : ℤ) ≤
      (∑ m ∈ Ico 1 (2*(k+1)+1), (-1:ℤ)^m * ((m*p-1)/a : ℕ)) +
        (k:ℤ) * (((p/a : ℕ) : ℤ) + 1) := by
  induction k with
  | zero =>
    rw [show 2*(0+1)+1=(1+1)+1 by norm_num, sum_Ico_succ_top (by norm_num),
      sum_Ico_succ_top (by norm_num)]
    simp
  | succ k ih =>
    rw [show 2*(k+1+1)+1=2*(k+1)+1+1+1 by omega, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega)]
    rw [show 2*(k+1)+1+1=2*(k+1+1) by omega,
      show (-1:ℤ)^(2*(k+1)+1) = -1 by rw [pow_succ,pow_mul]; norm_num,
      show (-1:ℤ)^(2*(k+1+1)) = 1 by rw [pow_mul]; norm_num]
    have h := (gap p a (2*(k+1)) hp ha (by omega)).2
    have hc : (((2*(k+1)+1)*p-1)/a : ℕ) ≤
        (((2*(k+1)*p-1)/a : ℕ) : ℤ) + ((p/a : ℕ) : ℤ) + 1 := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [ih, hc]

/-- The opposite sharp bound uses the exact last floor. -/
lemma row_upper (p k : ℕ) (hp : p.Prime) (ha : 2*(k+1)+1 < p) :
    (∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*(k+1)+1)*j/p)) ≤
    ((p/(2*(k+1)+1) : ℕ) : ℤ) + k := by
  have h := inner_eq p (2*(k+1)+1) hp.pos (by omega) ha
  rw [show 2*(k+1)+1-1=2*(k+1) by omega, pow_mul, show ((-1:ℤ)^2) = 1 by norm_num,
    one_pow, mul_one] at h
  rw [h]
  have h₁ := alt_ge_pairs p (2*(k+1)+1) (k+1) hp.pos (by omega)
  rw [Nat.cast_add, Nat.cast_one] at h₁
  have h₂ := alt_ge_shift p (2*(k+1)+1) k hp.pos (by omega)
  have e : (2*(k+1)*p-1)/(2*(k+1)+1) = p-(p/(2*(k+1)+1)+1) := by
    rw [← Nat.mul_sub_div p (2*(k+1)+1) p (by nlinarith [hp.pos]), add_mul, one_mul]
    congr 1
    omega
  have f : (1*p-1)/(2*(k+1)+1) ≤ p/(2*(k+1)+1) := Nat.div_le_div_right (by omega)
  have u : (p:ℤ) - ((p/(2*(k+1)+1) : ℕ) : ℤ) - 1 ≤
      (((2*(k+1)*p-1)/(2*(k+1)+1) : ℕ) : ℤ) := by omega
  have v : (((1*p-1)/(2*(k+1)+1) : ℕ) : ℤ) ≤ ((p/(2*(k+1)+1) : ℕ) : ℤ) := by
    exact_mod_cast f
  linarith only [h₁, h₂, u, v]

lemma small_index {n k : ℕ} (hn : 50000 ≤ n) (hk : k ∈ Ico 1 (Nat.sqrt n / 2 + 1)) :
    3 ≤ 2*k+1 ∧ (2*k+1)^2 < 2*n+1 ∧ 2*k+1 < 2*n+1 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have h := Nat.sqrt_le n
  have h' := Nat.sqrt_le_self n
  have ha : 2*k ≤ Nat.sqrt n := by omega
  refine ⟨by omega, ?_, by omega⟩
  nlinarith [Nat.mul_self_le_mul_self ha, sq_nonneg ((2:ℤ)*k - 2)]

/-- A short row cannot equal its inverse or have an even smaller inverse. -/
lemma ordered_inv {p a : ℕ} [Fact p.Prime] (ha : 3 ≤ a) (hl : a < p) (hs : a^2 < p) :
    a < ((a : ZMod p)⁻¹).val := by
  have hz : (a : ZMod p) ≠ 0 := by
    intro h
    have hx := ZMod.val_natCast_of_lt hl
    rw [h, ZMod.val_zero] at hx
    omega
  by_contra! hn
  have ht : a*((a : ZMod p)⁻¹).val < p :=
    lt_of_le_of_lt (Nat.mul_le_mul_left a hn) (by simpa [sq] using hs)
  have h : a * ((a : ZMod p)⁻¹).val = 1 := by
    have hv := ZMod.val_mul (a : ZMod p) (a : ZMod p)⁻¹
    rw [mul_inv_cancel₀ hz, ZMod.val_one'' (Fact.out : p.Prime).ne_one,
      ZMod.val_natCast_of_lt hl, Nat.mod_eq_of_lt ht] at hv
    exact hv.symm
  have := Nat.eq_one_of_mul_eq_one_right h
  have := Nat.eq_one_of_mul_eq_one_left h
  omega

theorem short_part {n : ℕ} [Fact (2*n+1).Prime] (hn : 50000 ≤ n) (f : ℕ → ℤ) :
    let L := Nat.sqrt n / 2 + 1
    let D := (univ : Finset (ZMod (2*n+1))).filter
      (fun a => Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val)
    (∑ k ∈ (Ico 1 L).filter (fun k => Odd (((2*k+1 : ℕ) : ZMod (2*n+1))⁻¹).val),
      f (2*k+1)) = ∑ a ∈ D.filter (fun a => a.val < 2*L), f a.val := by
  intro L D
  have hv (k : ℕ) (hk : k ∈ Ico 1 L) :
      ((2*k+1 : ℕ) : ZMod (2*n+1)).val = 2*k+1 :=
    ZMod.val_natCast_of_lt (small_index hn hk).2.2
  refine sum_bij (fun k _ => ((2*k+1 : ℕ) : ZMod (2*n+1))) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hu,ho⟩ := mem_filter.mp hk
    obtain ⟨ha,hs,hl⟩ := small_index hn hu
    simp only [D, mem_filter, mem_univ, true_and, hv k hu]
    exact ⟨⟨⟨k,rfl⟩, ho, ordered_inv ha hl hs⟩, by have := mem_Ico.mp hu; omega⟩
  · intro i hi j hj he
    have e := congrArg ZMod.val he
    rw [hv i (mem_filter.mp hi).1, hv j (mem_filter.mp hj).1] at e
    omega
  · intro a ha
    simp only [D, mem_filter, mem_univ, true_and] at ha
    obtain ⟨⟨⟨k,hk⟩,ho,hl⟩,hu⟩ := ha
    have hc : ((2*k+1 : ℕ) : ZMod (2*n+1)) = a := by
      rw [← hk, ZMod.natCast_zmod_val]
    have h1 : k ≠ 0 := by
      rintro rfl
      norm_num at hc
      rw [← hc, inv_one] at hl
      exact lt_irrefl _ hl
    exact ⟨k, mem_filter.mpr ⟨mem_Ico.mpr (by omega), by rw [hc]; exact ho⟩, hc⟩
  · intro k hk
    rw [hv k (mem_filter.mp hk).1]

lemma odd_rows {n : ℕ} (hp : (2*n+1).Prime) :
    Arxiv.«2501.03234».S (2*n+1) = ∑ k ∈ range n,
      ∑ j ∈ Ico 1 (2*n+1), (-1:ℤ)^((2*k+1)*j/(2*n+1)) := by
  rw [S_eq _ hp, split_rows, add_eq_left]
  apply sum_eq_zero
  intro k hk
  have := mem_range.mp hk
  exact row_even _ _ hp (by omega) (by omega) ⟨k+1, by omega⟩

lemma tails {n : ℕ} [Fact (2*n+1).Prime] (hn : 50000 ≤ n) :
    let L := Nat.sqrt n / 2 + 1
    let D := (univ : Finset (ZMod (2*n+1))).filter (fun a =>
      (Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val) ∧ 2*L ≤ a.val)
    let F (a : ℕ) := ∑ j ∈ Ico 1 (2*n+1), (-1:ℤ)^(a*j/(2*n+1))
    let good (k : ℕ) := Odd (((2*k+1 : ℕ) : ZMod (2*n+1))⁻¹).val
    (∑ k ∈ Ico L n, F (2*k+1)) = 2*(∑ a ∈ D, F a.val) +
      2*(∑ k ∈ (Ico 1 L).filter good, F (2*k+1)) - ∑ k ∈ Ico 1 L, F (2*k+1) := by
  intro L D F good
  have hL : L ≤ n := by have := Nat.sqrt_le_self n; unfold L; omega
  have h₁ : 1 ≤ L := by unfold L; omega
  have h0 : F 1 = (↑(2*n+1 : ℕ) : ℤ) - 1 := by
    unfold F
    rw [inner_eq _ _ (by omega) (by omega) (by omega)]
    simp
  let U := (univ : Finset (ZMod (2*n+1))).filter (fun a =>
    Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val)
  have hj : (∑ k ∈ (Ico 1 L).filter good, F (2*k+1)) + (∑ a ∈ D, F a.val) =
      ∑ a ∈ U, F a.val := by
    rw [short_part hn F]
    have he : D = U.filter (fun a => ¬a.val < 2*L) := by
      simp only [D, U, filter_filter, not_lt]
    rw [he]
    exact sum_filter_add_sum_filter_not U _ _
  have ht := inverse_rows (p := 2*n+1) ⟨n,rfl⟩
  rw [odd_rows Fact.out] at ht
  change (∑ k ∈ range n, F (2*k+1)) = (↑(2*n+1 : ℕ) : ℤ) - 1 +
    2*(∑ a ∈ U, F a.val) at ht
  rw [sum_Ico_eq_sub _ hL, sum_Ico_eq_sub (fun k => F (2*k+1)) h₁, sum_range_one]
  change (∑ k ∈ range n, F (2*k+1)) - _ = _ + _ - (_ - F 1)
  linarith only [ht, h0, hj]

/-- Signed short-row contributions are approximated by one sum of integer quotients.
The loss is paid once at each index, regardless of inverse parity. -/
lemma signed_error {n L : ℕ} (hp : (2*n+1).Prime) (hL : L ≤ n)
    (good : ℕ → Prop) [DecidablePred good] :
    let I := Ico 1 L
    let F (k : ℕ) := ∑ j ∈ Ico 1 (2*n+1), (-1:ℤ)^((2*k+1)*j/(2*n+1))
    let Q (k : ℕ) := (((2*n+1)/(2*k+1) : ℕ) : ℤ)
    |(2*(∑ k ∈ I.filter good, F k) - ∑ k ∈ I, F k) -
      (2*(∑ k ∈ I.filter good, Q k) - ∑ k ∈ I, Q k)| ≤ ∑ k ∈ I, (k:ℤ) := by
  intro I F Q
  rw [sum_filter, sum_filter, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  obtain ⟨k, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
  have lo := row_int _ k hp (by omega)
  have hi := row_upper _ k hp (by omega)
  unfold F Q
  rw [abs_le]
  by_cases hg : good (k+1) <;> simp only [hg, if_pos, if_neg, not_false_eq_true] <;> omega

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3.H2 := by
  intro hshort hlong n hp hl
  let : Fact (2*n+1).Prime := ⟨hp⟩
  have hn : 50000 ≤ n := by omega
  let L := Nat.sqrt n / 2 + 1
  let good (k : ℕ) := Odd (((2*k+1 : ℕ) : ZMod (2*n+1))⁻¹).val
  have hL : L ≤ n := by have := Nat.sqrt_le_self n; unfold L; omega
  have hs := hshort n hp hl
  have hb := hlong n hp hl
  have hr := signed_error hp hL good
  have he := tails hn
  dsimp only [good, L] at hs hb hr he
  linarith only [hs, hb, (abs_le.mp hr).1, he]

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R3_H2_R1
