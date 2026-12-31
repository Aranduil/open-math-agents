import OMAStatements.S_oeis_a395149_c2
import Mathlib

/-!
Proof of oeis-a395149-c2.

Let B be the d × d matrix C(i+j+2, j). The alternating sum of row d is det(-1 + B) (`alt_eq`).
* B = L U with L = (C(i, k)) and U = (C(j+2, k+2)), and the inverse of L is ((-1)^(k+j) C(k, j)), so
  -1 + B = L (U - L^(-1)) (`factor`). Multiplying row i of U - L^(-1) by (-1)^i (i+1)(i+2) gives the matrix
    kk i j = (-1)^i (j+1)(j+2) C(j, i) - (-1)^j (i+1)(i+2) C(i, j),
  which is skew-symmetric (`kk_mm`, `kk_skew`). So the odd rows have sum 0 (`skew_odd`).
* For m = n + 1 let b(l) be the numbers with b(0) = 1 and
    b(l+1) / b(l) = -2 (2l+1) (m^2 - (l+1)^2) / ((l+2) (4 m^2 - (l+1)^2))   (`beta`),
  and vv i = (-1)^i Sum b(l) C(l+1, 2l-i), pp j = Sum b(l) C(j+l+1, 2l). Two binomial sums give
    Sum_i vv(i) kk i j = (j+1)(j+2) (pp j - vv j)   (`row_sum`).
* pp and vv satisfy the same recurrence of order 2 in j, by telescoping (`pp_rec`, `vv_rec`), and agree at j = 0, 1,
  so they agree for j ≤ 2n (`agree`): vv is in the kernel of the matrix of size 2n + 1.
* Hence det(kk, 2n+2) b(n)^2 = h^2 det(kk, 2n) with h = (2n+2)(2n+3) pp(2n+1) (`skew_step`).
* pp(2n+1) is a balanced hypergeometric sum; its product formula is proved with a Wilf-Zeilberger pair (`wz_step`,
  `top_value`). With the product for b(n) (`beta_closed`) this gives the determinant by induction (`det_value`).
-/

namespace OMA.S_oeis_a395149_c2

open Finset Matrix
open scoped BigOperators

/-! ### Binomials with an integer lower index -/

private def chz (n : ℕ) (k : ℤ) : ℚ := if 0 ≤ k then (n.choose k.toNat : ℚ) else 0

private lemma chz_nat (n k : ℕ) : chz n (k : ℤ) = n.choose k := by simp [chz]

private lemma chz_neg {n : ℕ} {k : ℤ} (h : k < 0) : chz n k = 0 := by simp [chz, not_le.mpr h]

private lemma int_cases (k : ℤ) : (∃ t : ℕ, k = t) ∨ k = -1 ∨ k < -1 := by
  rcases lt_trichotomy k (-1) with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl ⟨k.toNat, by omega⟩

/-- `C(n, k+1) (k+1) = C(n, k) (n - k)`. -/
private lemma chz_right (n : ℕ) (k : ℤ) : chz n (k + 1) * (k + 1) = chz n k * (n - k) := by
  rcases int_cases k with ⟨t, rfl⟩ | rfl | h
  · rw [show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; ring, chz_nat, chz_nat]
    have h := Nat.choose_succ_right_eq n t
    by_cases ht : t ≤ n
    · have h' : ((n.choose (t + 1) * (t + 1) : ℕ) : ℚ) = ((n.choose t * (n - t) : ℕ) : ℚ) := by rw [h]
      push_cast [Nat.cast_sub ht] at h' ⊢
      exact h'
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < t), Nat.choose_eq_zero_of_lt (by omega : n < t + 1)]
      simp
  · rw [chz_neg (show (-1 : ℤ) < 0 by norm_num)]; push_cast; ring
  · rw [chz_neg (show k < 0 by omega), chz_neg (show k + 1 < 0 by omega)]; ring

/-- `C(n+1, k+1) (k+1) = (n+1) C(n, k)`. -/
private lemma chz_diag (n : ℕ) (k : ℤ) : chz (n + 1) (k + 1) * (k + 1) = (n + 1) * chz n k := by
  rcases int_cases k with ⟨t, rfl⟩ | rfl | h
  · rw [show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; ring, chz_nat, chz_nat]
    have h := Nat.add_one_mul_choose_eq n t
    have h' : (((n + 1) * n.choose t : ℕ) : ℚ) = (((n + 1).choose (t + 1) * (t + 1) : ℕ) : ℚ) := by rw [h]
    push_cast at h' ⊢
    exact h'.symm
  · rw [chz_neg (show (-1 : ℤ) < 0 by norm_num)]; push_cast; ring
  · rw [chz_neg (show k < 0 by omega), chz_neg (show k + 1 < 0 by omega)]; ring

/-- `C(n+1, k) (n+1-k) = (n+1) C(n, k)`. -/
private lemma chz_up (n : ℕ) (k : ℤ) : chz (n + 1) k * (n + 1 - k) = (n + 1) * chz n k := by
  have h1 := chz_right (n + 1) k
  have h2 := chz_diag n k
  push_cast at h1
  linarith

/-- `C(n+1, k+2) (k+1) (k+2) = (n+1) (n-k) C(n, k)`. -/
private lemma chz_two (n : ℕ) (k : ℤ) :
    chz (n + 1) (k + 2) * (k + 1) * (k + 2) = (n + 1) * (n - k) * chz n k := by
  have h1 := chz_diag n (k + 1)
  have h2 := chz_right n k
  rw [show k + 1 + 1 = k + 2 by ring] at h1
  push_cast at h1
  linear_combination (k + 1 : ℚ) * h1 + (n + 1 : ℚ) * h2

/-! ### The coefficients in powers of `x (x - 1)` -/

private def beta (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | l + 1 => beta m l * (-2 * (2 * l + 1) * ((m : ℚ) ^ 2 - (l + 1) ^ 2) /
      ((l + 2) * (4 * (m : ℚ) ^ 2 - (l + 1) ^ 2)))

private lemma den_ne {m l : ℕ} (h : l < m) : (4 * (m : ℚ) ^ 2 - (l + 1) ^ 2) ≠ 0 := by
  have h1 : ((l : ℚ) + 1) ≤ m := by exact_mod_cast h
  have h0 : (0 : ℚ) ≤ l := Nat.cast_nonneg l
  nlinarith

private lemma beta_succ {m l : ℕ} (h : l < m) :
    beta m (l + 1) * ((l + 2) * (4 * (m : ℚ) ^ 2 - (l + 1) ^ 2)) =
      beta m l * (-2 * (2 * l + 1) * ((m : ℚ) ^ 2 - (l + 1) ^ 2)) := by
  have := den_ne h
  have h2 : (l : ℚ) + 2 ≠ 0 := by positivity
  rw [beta, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero h2 this)]

private lemma beta_end {m : ℕ} (h : 0 < m) : beta m m = 0 := by
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  rw [beta]; push_cast; ring_nf

/-- `Σ b_l C(j + l + 1, 2 l)`. -/
private def pp (m j : ℕ) : ℚ := ∑ l ∈ range m, beta m l * ((j + l + 1).choose (2 * l) : ℚ)

/-- `(-1)^j Σ b_l C(l + 1, 2 l - j)`. -/
private def vv (m j : ℕ) : ℚ := (-1) ^ j * ∑ l ∈ range m, beta m l * chz (l + 1) (2 * l - j)

private def a0 (m j : ℚ) : ℚ := (j - (2 * m - 2)) * (j + 1) * (j + 2 * m + 2)
private def a1 (m j : ℚ) : ℚ := -(2 * j + 5) * (j ^ 2 + 5 * j - ((m - 1) * (2 * m + 2) - 4))
private def a2 (m j : ℚ) : ℚ := (j + 3 - 2 * m) * (j + 4) * (j + 2 * m + 3)

private def gg (j : ℚ) : ℕ → ℚ
  | 0 => 1 / ((j + 2) * (j + 3))
  | l + 1 => gg j l * ((j - l + 3) * (j + l + 2) / ((2 * l + 1) * (2 * l + 2)))

private lemma gg_succ (j : ℚ) (l : ℕ) :
    gg j (l + 1) * ((2 * l + 1) * (2 * l + 2)) = gg j l * ((j - l + 3) * (j + l + 2)) := by
  have : ((2 * l + 1) * (2 * l + 2) : ℚ) ≠ 0 := by positivity
  rw [gg]; field_simp

private lemma cc_succ (j l : ℕ) :
    ((j + (l + 1) + 1).choose (2 * (l + 1)) : ℚ) * ((2 * l + 1) * (2 * l + 2)) =
      (j + l + 2) * (j - l + 1) * ((j + l + 1).choose (2 * l) : ℚ) := by
  have h := chz_two (j + l + 1) ((2 * l : ℕ) : ℤ)
  rw [show ((2 * l : ℕ) : ℤ) + 2 = ((2 * (l + 1) : ℕ) : ℤ) by push_cast; ring, chz_nat, chz_nat] at h
  rw [show j + (l + 1) + 1 = j + l + 1 + 1 by ring]
  push_cast at h ⊢
  linear_combination h

private lemma cc0 (j l : ℕ) :
    ((j + l + 1).choose (2 * l) : ℚ) = gg j l * ((j - l + 2) * (j - l + 3)) := by
  induction l with
  | zero =>
    have h1 : (j : ℚ) + 2 ≠ 0 := by positivity
    have h2 : (j : ℚ) + 3 ≠ 0 := by positivity
    simp [gg]; field_simp
  | succ l ih =>
    have h0 : ((2 * l + 1) * (2 * l + 2) : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ h0
    rw [cc_succ, ih]
    push_cast
    linear_combination (-(j - l + 1) * (j - l + 2) : ℚ) * gg_succ j l

private lemma cc1 (j l : ℕ) :
    ((j + 1 + l + 1).choose (2 * l) : ℚ) = gg j l * ((j - l + 3) * (j + l + 2)) := by
  induction l with
  | zero =>
    have h1 : (j : ℚ) + 2 ≠ 0 := by positivity
    have h2 : (j : ℚ) + 3 ≠ 0 := by positivity
    simp [gg]; field_simp
  | succ l ih =>
    have h0 : ((2 * l + 1) * (2 * l + 2) : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ h0
    have := cc_succ (j + 1) l
    push_cast at this
    push_cast
    rw [this, ih]
    linear_combination (-(j - l + 2) * (j + l + 3) : ℚ) * gg_succ j l

private lemma cc2 (j l : ℕ) :
    ((j + 2 + l + 1).choose (2 * l) : ℚ) = gg j l * ((j + l + 2) * (j + l + 3)) := by
  induction l with
  | zero =>
    have h1 : (j : ℚ) + 2 ≠ 0 := by positivity
    have h2 : (j : ℚ) + 3 ≠ 0 := by positivity
    simp [gg]; field_simp
  | succ l ih =>
    have h0 : ((2 * l + 1) * (2 * l + 2) : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ h0
    have := cc_succ (j + 2) l
    push_cast at this
    push_cast
    rw [this, ih]
    linear_combination (-(j + l + 3) * (j + l + 4) : ℚ) * gg_succ j l

private lemma pp_rec {m : ℕ} (hm : 0 < m) (j : ℕ) :
    a0 m j * pp m j + a1 m j * pp m (j + 1) + a2 m j * pp m (j + 2) = 0 := by
  have key : ∀ L ≤ m, ∑ l ∈ range L, beta m l * (a0 m j * ((j + l + 1).choose (2 * l) : ℚ) +
      a1 m j * ((j + 1 + l + 1).choose (2 * l) : ℚ) + a2 m j * ((j + 2 + l + 1).choose (2 * l) : ℚ)) =
      beta m L * gg j L * (-2 * L * (2 * j + 5) * (L + 1) * ((L : ℚ) ^ 2 - 4 * (m : ℚ) ^ 2)) := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      rw [sum_range_succ, ih (by omega), cc0, cc1, cc2]
      have hb := beta_succ (show l < m by omega)
      have hg := gg_succ j l
      push_cast
      unfold a0 a1 a2
      linear_combination (-2 * (2 * j + 5) * (l + 1) * gg j (l + 1) : ℚ) * hb +
        (-2 * (2 * j + 5) * beta m l * (-1) * ((m : ℚ) ^ 2 - (l + 1) ^ 2) : ℚ) * hg
  have h := key m le_rfl
  rw [beta_end hm, zero_mul, zero_mul] at h
  rw [← h]
  unfold pp
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

private def ee (j l : ℕ) : ℚ := chz (l + 3) (2 * l - j) / ((l + 2) * (l + 3))

private lemma ee_succ (j l : ℕ) :
    ee j (l + 1) * ((2 * l - j + 1) * (2 * l - j + 2)) = ee j l * ((l + 2) * (j + 3 - l)) := by
  have h := chz_two (l + 3) (2 * l - j)
  unfold ee
  rw [show (2 * ((l + 1 : ℕ) : ℤ) - j) = 2 * l - j + 2 by push_cast; ring, show l + 1 + 3 = l + 3 + 1 by ring]
  push_cast at h ⊢
  have h2 : (l : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (l : ℚ) + 3 ≠ 0 := by positivity
  have h4 : (l : ℚ) + 4 ≠ 0 := by positivity
  rw [show ((l : ℚ) + 1 + 2) = l + 3 by ring, show ((l : ℚ) + 1 + 3) = l + 4 by ring]
  field_simp
  linear_combination h

private lemma dd0 (j l : ℕ) : chz (l + 1) (2 * l - j) = ee j l * ((j + 2 - l) * (j + 3 - l)) := by
  have h1 := chz_up (l + 1) (2 * l - j)
  have h2 := chz_up (l + 2) (2 * l - j)
  unfold ee
  push_cast at h1 h2
  have h2' : (l : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (l : ℚ) + 3 ≠ 0 := by positivity
  field_simp
  linear_combination (-(l + 3) : ℚ) * h1 - (j + 2 - l : ℚ) * h2

private lemma dd1 (j l : ℕ) :
    chz (l + 1) (2 * l - (j + 1 : ℕ)) = ee j l * ((2 * l - j) * (j + 3 - l)) := by
  have h1 := chz_diag (l + 1) (2 * l - (j + 1 : ℕ))
  have h2 := chz_up (l + 2) (2 * l - j)
  rw [show (2 * (l : ℤ) - (j + 1 : ℕ)) + 1 = 2 * l - j by push_cast; ring] at h1
  unfold ee
  push_cast at h1 h2 ⊢
  have h2' : (l : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (l : ℚ) + 3 ≠ 0 := by positivity
  field_simp
  linear_combination (-(l + 3) : ℚ) * h1 - (2 * l - j : ℚ) * h2

private lemma dd2 (j l : ℕ) :
    chz (l + 1) (2 * l - (j + 2 : ℕ)) = ee j l * ((2 * l - j) * (2 * l - j - 1)) := by
  have h1 := chz_diag (l + 1) (2 * l - (j + 2 : ℕ))
  have h2 := chz_diag (l + 2) (2 * l - (j + 1 : ℕ))
  rw [show (2 * (l : ℤ) - (j + 2 : ℕ)) + 1 = 2 * l - (j + 1 : ℕ) by push_cast; ring] at h1
  rw [show (2 * (l : ℤ) - (j + 1 : ℕ)) + 1 = 2 * l - j by push_cast; ring] at h2
  unfold ee
  push_cast at h1 h2 ⊢
  have h2' : (l : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (l : ℚ) + 3 ≠ 0 := by positivity
  field_simp
  linear_combination (-(l + 3) : ℚ) * h1 - (2 * l - j - 1 : ℚ) * h2

private lemma vv_rec {m : ℕ} (hm : 0 < m) (j : ℕ) :
    a0 m j * vv m j + a1 m j * vv m (j + 1) + a2 m j * vv m (j + 2) = 0 := by
  have key : ∀ L ≤ m, ∑ l ∈ range L, beta m l * (a0 m j * chz (l + 1) (2 * l - j) -
      a1 m j * chz (l + 1) (2 * l - (j + 1 : ℕ)) + a2 m j * chz (l + 1) (2 * l - (j + 2 : ℕ))) =
      beta m L * ee j L * (-(j + 4) * (2 * L - j) * (2 * L - j - 1) * ((L : ℚ) ^ 2 - 4 * (m : ℚ) ^ 2)) -
      beta m 0 * ee j 0 * (-(j + 4) * (2 * 0 - j) * (2 * 0 - j - 1) * ((0 : ℚ) ^ 2 - 4 * (m : ℚ) ^ 2)) := by
    intro L
    induction L with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      rw [sum_range_succ, ih (by omega), dd0, dd1, dd2]
      have hb := beta_succ (show l < m by omega)
      have hg := ee_succ j l
      push_cast
      unfold a0 a1 a2
      have h2' : (l : ℚ) + 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ h2'
      linear_combination (-(j + 4) * (2 * l - j + 1) * (2 * l - j + 2) * ee j (l + 1) : ℚ) * hb +
        ((j + 4) * beta m l * (2 * (2 * l + 1)) * ((m : ℚ) ^ 2 - (l + 1) ^ 2) : ℚ) * hg
  have h := key m le_rfl
  have he : ee j 0 * (2 * 0 - j : ℚ) = 0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · unfold ee; rw [chz_neg (by push_cast; omega)]; simp
  rw [beta_end hm, zero_mul, zero_mul, zero_sub] at h
  have h' : ∑ l ∈ range m, beta m l * (a0 m j * chz (l + 1) (2 * l - j) -
      a1 m j * chz (l + 1) (2 * l - (j + 1 : ℕ)) + a2 m j * chz (l + 1) (2 * l - (j + 2 : ℕ))) = 0 := by
    rw [h]
    linear_combination (beta m 0 * ((j + 4) * (2 * 0 - j - 1) * ((0 : ℚ) ^ 2 - 4 * (m : ℚ) ^ 2))) * he
  have h2 : a0 m j * vv m j + a1 m j * vv m (j + 1) + a2 m j * vv m (j + 2) = (-1) ^ j * 0 := by
    rw [← h']
    unfold vv
    rw [pow_succ, pow_succ, show ∑ l ∈ range m, beta m l * (a0 m j * chz (l + 1) (2 * l - j) -
      a1 m j * chz (l + 1) (2 * l - (j + 1 : ℕ)) + a2 m j * chz (l + 1) (2 * l - (j + 2 : ℕ))) =
      a0 m j * ∑ l ∈ range m, beta m l * chz (l + 1) (2 * l - j) -
      a1 m j * ∑ l ∈ range m, beta m l * chz (l + 1) (2 * l - (j + 1 : ℕ)) +
      a2 m j * ∑ l ∈ range m, beta m l * chz (l + 1) (2 * l - (j + 2 : ℕ)) by
        rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun l _ => by ring]
    ring
  rw [h2, mul_zero]
/-! ### The kernel vector: the two sums agree up to index `2 m - 2` -/

private lemma small_sum {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℚ) (hf : ∀ l, 3 ≤ l → f l = 0) :
    ∑ l ∈ range m, beta m l * f l = beta m 0 * f 0 + beta m 1 * f 1 + beta m 2 * f 2 := by
  rcases Nat.lt_or_ge m 3 with h | h
  · obtain rfl : m = 2 := by omega
    rw [beta_end (by norm_num : 0 < 2)]
    simp [sum_range_succ]
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 + k := ⟨m - 3, by omega⟩
    rw [sum_range_add, sum_eq_zero (s := range k), add_zero]
    · simp [sum_range_succ]
    · intro l _; rw [hf _ (by omega), mul_zero]

private lemma base0 (m : ℕ) : pp m 0 = vv m 0 := by
  unfold pp vv
  rw [pow_zero, one_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [show (2 * (l : ℤ) - (0 : ℕ)) = ((2 * l : ℕ) : ℤ) by push_cast; ring, chz_nat, zero_add]

private lemma base1 {m : ℕ} (hm : 2 ≤ m) : pp m 1 = vv m 1 := by
  unfold pp vv
  rw [small_sum hm (fun l => ((1 + l + 1).choose (2 * l) : ℚ))
      (fun l hl => by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp),
    small_sum hm (fun l => chz (l + 1) (2 * l - (1 : ℕ)))
      (fun l hl => by
        rw [show (2 * (l : ℤ) - (1 : ℕ)) = ((2 * l - 1 : ℕ) : ℤ) by omega, chz_nat,
          Nat.choose_eq_zero_of_lt (by omega)]; simp)]
  have h1 := beta_succ (show 0 < m by omega)
  have h2 := beta_succ (show 1 < m by omega)
  have e0 : chz (0 + 1) (2 * ((0 : ℕ) : ℤ) - (1 : ℕ)) = 0 := chz_neg (by norm_num)
  have e1 : chz (1 + 1) (2 * ((1 : ℕ) : ℤ) - (1 : ℕ)) = 2 := by
    rw [show (2 * ((1 : ℕ) : ℤ) - (1 : ℕ)) = ((1 : ℕ) : ℤ) by norm_num, chz_nat]; norm_num
  have e2 : chz (2 + 1) (2 * ((2 : ℕ) : ℤ) - (1 : ℕ)) = 1 := by
    rw [show (2 * ((2 : ℕ) : ℤ) - (1 : ℕ)) = ((3 : ℕ) : ℤ) by norm_num, chz_nat]; norm_num
  rw [e0, e1, e2]
  norm_num [Nat.choose] at h1 h2 ⊢
  have d1 := den_ne (show 0 < m by omega)
  have d2 := den_ne (show 1 < m by omega)
  norm_num at d1 d2
  have d : (4 * (m : ℚ) ^ 2 - 1) * (4 * (m : ℚ) ^ 2 - 4) ≠ 0 := by
    apply mul_ne_zero
    · exact d1
    · convert d2 using 2
  apply mul_left_cancel₀ d
  linear_combination ((4 * (m : ℚ) ^ 2 - 4) * (5 / 2) - 2 * ((m : ℚ) ^ 2 - 4)) * h1 +
    (2 / 3 * (4 * (m : ℚ) ^ 2 - 1)) * h2

private lemma agree {m : ℕ} (hm : 0 < m) (j : ℕ) (hj : j + 2 ≤ 2 * m) : pp m j = vv m j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih, hj with
    | 0, _, _ => exact base0 m
    | 1, _, hj => exact base1 (by omega)
    | j + 2, ih, hj =>
      have h1 := pp_rec hm j
      have h2 := vv_rec hm j
      rw [ih j (by omega) (by omega), ih (j + 1) (by omega) (by omega)] at h1
      have h3 : a2 m j ≠ 0 := by
        have : (j : ℚ) + 4 ≤ 2 * m := by exact_mod_cast hj
        have h0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
        have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
        unfold a2
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · linarith
        · positivity
        · positivity
      apply mul_left_cancel₀ h3
      linear_combination h1 - h2

/-! ### The value at `2 m - 1`: a balanced sum, by a Wilf-Zeilberger pair -/

private def hh (m : ℚ) : ℕ → ℚ
  | 0 => 1
  | l + 1 => -hh m l * ((m + l + 1) * (m - l)) / ((l + 1) * (l + 2))

private lemma hh_succ (m : ℚ) (l : ℕ) :
    hh m (l + 1) * ((l + 1) * (l + 2)) = -hh m l * ((m + l + 1) * (m - l)) := by
  have : ((l + 1) * (l + 2) : ℚ) ≠ 0 := by positivity
  rw [hh, div_mul_cancel₀ _ this]

private lemma hh_shift (m : ℚ) (l : ℕ) : hh (m + 1) l * (m + 1 - l) = hh m l * (m + 1 + l) := by
  induction l with
  | zero => simp [hh]
  | succ l ih =>
    have h0 : ((l + 1) * (l + 2) : ℚ) ≠ 0 := by positivity
    have h1 := hh_succ m l
    have h2 := hh_succ (m + 1) l
    apply mul_right_cancel₀ h0
    push_cast
    linear_combination (m - l) * h2 - (m + l + 2) * h1 - ((m + l + 2) * (m - l)) * ih

private def tt (m l : ℕ) : ℚ := beta m l * ((2 * m + l).choose (2 * l) : ℚ)

private lemma tt_eq {m : ℕ} (l : ℕ) (hl : l ≤ m) (hm : 0 < m) :
    tt m l * (2 * m - l) = 2 * hh m l * (m - l) := by
  induction l with
  | zero => simp [tt, hh, beta]
  | succ l ih =>
    have ih := ih (by omega)
    have hb := beta_succ (show l < m by omega)
    have hc := chz_two (2 * m + l) ((2 * l : ℕ) : ℤ)
    rw [show ((2 * l : ℕ) : ℤ) + 2 = ((2 * (l + 1) : ℕ) : ℤ) by push_cast; ring, chz_nat, chz_nat] at hc
    have hh := hh_succ m l
    unfold tt at ih ⊢
    rw [show 2 * m + (l + 1) = 2 * m + l + 1 by ring]
    have h0 : ((l + 1) * (l + 2) * (2 * l + 1) * (2 * m + l + 1) : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ h0
    push_cast at hc ⊢
    set c := ((2 * m + l).choose (2 * l) : ℚ)
    set c' := ((2 * m + l + 1).choose (2 * (l + 1)) : ℚ)
    linear_combination (c' * (2 * l + 1) * (l + 1)) * hb +
      (beta m l * (-(2 * l + 1)) * ((m : ℚ) ^ 2 - (l + 1) ^ 2)) * hc +
      (-(2 * m + l + 1) * (2 * l + 1) * ((m : ℚ) ^ 2 - (l + 1) ^ 2)) * ih -
      (2 * (m - l - 1) * (2 * l + 1) * (2 * m + l + 1)) * hh

private def rr (m l : ℚ) : ℚ :=
  2 * l * (l + 1) * (11 * l ^ 2 * m ^ 2 + 16 * l ^ 2 * m + 6 * l ^ 2 - 65 * l * m ^ 3 - 130 * l * m ^ 2 -
    84 * l * m - 18 * l + 86 * m ^ 4 + 226 * m ^ 3 + 214 * m ^ 2 + 86 * m + 12)

private lemma pp_tt (m : ℕ) (hm : 0 < m) : pp m (2 * m - 1) = ∑ l ∈ range m, tt m l := by
  unfold pp tt
  refine sum_congr rfl fun l _ => ?_
  rw [show 2 * m - 1 + l + 1 = 2 * m + l by omega]

/-- One step of the telescoping. -/
private lemma wz_step {m l : ℚ} {h h' t u : ℚ} (hm : 0 < m) (hl : 0 ≤ l) (hlm : l ≤ m)
    (e : h' * ((l + 1) * (l + 2)) = -h * ((m + l + 1) * (m - l)))
    (et : t * (2 * m - l) = 2 * h * (m - l)) (eu : u * (2 * m + 2 - l) = 2 * h * (m + 1 + l)) :
    h * rr m l / ((l - 2 * m - 2) * (l - 2 * m - 1)) +
      (-(3 * m * (m + 1) * (3 * m + 1) * (3 * m + 2)) * t -
        4 * m * (m + 1) * (2 * m + 1) * (2 * m + 3) * u) =
      h' * rr m (l + 1) / ((l + 1 - 2 * m - 2) * (l + 1 - 2 * m - 1)) := by
  have h1 : 2 * m - l ≠ 0 := by linarith
  have h2 : 2 * m + 2 - l ≠ 0 := by linarith
  have h3 : (l + 1) * (l + 2) ≠ 0 := by positivity
  have d1 : l - 2 * m - 2 ≠ 0 := by linarith
  have d2 : l - 2 * m - 1 ≠ 0 := by linarith
  have d3 : l + 1 - 2 * m - 2 ≠ 0 := by linarith
  have d4 : l + 1 - 2 * m - 1 ≠ 0 := by linarith
  rw [← eq_div_iff h1] at et
  rw [← eq_div_iff h2] at eu
  rw [← eq_div_iff h3] at e
  rw [et, eu, e]
  unfold rr
  rw [show l + 1 - 2 * m - 2 = l - 2 * m - 1 by ring]
  rw [show l + 1 - 2 * m - 1 = -(2 * m - l) by ring, show l - 2 * m - 2 = -(2 * m + 2 - l) by ring]
  rw [show l - 2 * m - 1 = -(2 * m + 1 - l) by ring]
  have d5 : 2 * m + 1 - l ≠ 0 := by linarith
  have h4 : l + 1 ≠ 0 := by positivity
  have h5 : l + 2 ≠ 0 := by positivity
  have h6 : 2 * (m + 1) - l ≠ 0 := by linarith
  field_simp
  ring

private lemma top_rec {m : ℕ} (hm : 0 < m) :
    4 * m * (m + 1) * (2 * m + 1) * (2 * m + 3) * pp (m + 1) (2 * (m + 1) - 1) =
      -(3 * m * (m + 1) * (3 * m + 1) * (3 * m + 2)) * pp m (2 * m - 1) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have key : ∀ L ≤ m + 1, ∑ l ∈ range L, (-(3 * m * (m + 1) * (3 * m + 1) * (3 * m + 2)) * tt m l -
        4 * m * (m + 1) * (2 * m + 1) * (2 * m + 3) * tt (m + 1) l) =
      hh m L * rr m L / ((L - 2 * m - 2) * (L - 2 * m - 1)) := by
    intro L
    induction L with
    | zero => intro _; simp [rr]
    | succ l ih =>
      intro hl
      rw [sum_range_succ, ih (by omega)]
      have eu := tt_eq (m := m + 1) l (by omega) (by omega)
      have es := hh_shift m l
      push_cast at eu ⊢
      apply wz_step hm' (Nat.cast_nonneg l) (by exact_mod_cast (show l ≤ m by omega)) (hh_succ m l)
        (tt_eq l (by omega) hm)
      linear_combination eu + 2 * es
  have h := key (m + 1) le_rfl
  have h0 : hh m (m + 1) = 0 := by rw [hh]; simp
  rw [h0, zero_mul, zero_div, sum_sub_distrib, ← mul_sum, ← mul_sum, ← pp_tt (m + 1) (by omega),
    sum_range_succ] at h
  have he : tt m m = 0 := by unfold tt; rw [beta_end hm, zero_mul]
  rw [he, add_zero, ← pp_tt m hm] at h
  linear_combination -h

private lemma top_value (n : ℕ) :
    pp (n + 1) (2 * n + 1) * ((2 * n + 3).factorial * (2 * n + 1).factorial) =
      (-1) ^ n * (n.factorial * (3 * n + 3).factorial) := by
  induction n with
  | zero => norm_num [pp, beta, Nat.factorial]
  | succ n ih =>
    have h := top_rec (m := n + 1) (by omega)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * (n + 1) + 1 by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at h
    have f1 : ((2 * (n + 1) + 3).factorial : ℚ) = (2 * n + 5) * (2 * n + 4) * (2 * n + 3).factorial := by
      rw [show 2 * (n + 1) + 3 = 2 * n + 3 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have f2 : ((2 * (n + 1) + 1).factorial : ℚ) = (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have f3 : ((3 * (n + 1) + 3).factorial : ℚ) =
        (3 * n + 6) * (3 * n + 5) * (3 * n + 4) * (3 * n + 3).factorial := by
      rw [show 3 * (n + 1) + 3 = 3 * n + 3 + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have f4 : ((n + 1).factorial : ℚ) = (n + 1) * n.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [f1, f2, f3, f4, pow_succ]
    push_cast at h
    linear_combination ((2 * n + 3).factorial * (2 * n + 1).factorial : ℚ) * h -
      (3 * (n + 1) * (n + 2) * (3 * n + 4) * (3 * n + 5) : ℚ) * ih

private lemma beta_closed (n : ℕ) (l : ℕ) (hl : l ≤ n) :
    beta (n + 1) l * (l.factorial * (l + 1).factorial * (n - l).factorial * (n + 1).factorial *
      (2 * n + 1).factorial * (2 * n + 2 + l).factorial) =
    (-1) ^ l * ((2 * l).factorial * n.factorial * (n + 1 + l).factorial * (2 * n + 1 - l).factorial *
      (2 * n + 2).factorial) := by
  induction l with
  | zero => simp [beta]
  | succ l ih =>
    have ih := ih (by omega)
    have hb := beta_succ (show l < n + 1 by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = l + 1 + r := ⟨n - (l + 1), by omega⟩
    rw [show l + 1 + r - l = r + 1 by omega, show 2 * (l + 1 + r) + 1 - l = (l + 2 * r + 2) + 1 by omega,
      Nat.factorial_succ r, Nat.factorial_succ (l + 2 * r + 2)] at ih
    rw [show l + 1 + r - (l + 1) = r by omega, show 2 * (l + 1 + r) + 1 - (l + 1) = l + 2 * r + 2 by omega,
      show 2 * (l + 1 + r) + 2 + (l + 1) = 2 * (l + 1 + r) + 2 + l + 1 by ring,
      show 2 * (l + 1) = 2 * l + 1 + 1 by ring, show l + 1 + r + 1 + (l + 1) = l + 1 + r + 1 + l + 1 by ring,
      Nat.factorial_succ (l + 1), Nat.factorial_succ (2 * (l + 1 + r) + 2 + l),
      Nat.factorial_succ (2 * l + 1), Nat.factorial_succ (2 * l), Nat.factorial_succ (l + 1 + r + 1 + l),
      Nat.factorial_succ l]
    rw [Nat.factorial_succ l] at ih
    push_cast at hb ih ⊢
    have h0 : ((l : ℚ) + 2 * r + 3) * (r + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ h0
    generalize (Nat.factorial l : ℚ) = f1 at *
    generalize (Nat.factorial r : ℚ) = f2 at *
    generalize (Nat.factorial (l + 1 + r + 1) : ℚ) = f3 at *
    generalize (Nat.factorial (2 * (l + 1 + r) + 1) : ℚ) = f4 at *
    generalize (Nat.factorial (2 * (l + 1 + r) + 2 + l) : ℚ) = f5 at *
    generalize (Nat.factorial (2 * l) : ℚ) = f6 at *
    generalize (Nat.factorial (l + 1 + r) : ℚ) = f7 at *
    generalize (Nat.factorial (l + 1 + r + 1 + l) : ℚ) = f8 at *
    generalize (Nat.factorial (l + 2 * r + 2) : ℚ) = f9 at *
    generalize (Nat.factorial (2 * (l + 1 + r) + 2) : ℚ) = f10 at *
    rw [pow_succ]
    linear_combination ((l + 1) * f1 * ((l + 1) * f1) * ((r + 1) * f2) * f3 * f4 * f5) * hb +
      (-2 * (2 * l + 1) * (l + 1) * (r + 1) * (2 * l + r + 3)) * ih
/-! ### Two binomial sums -/

private lemma vandermonde (j l M : ℕ) (h : 2 * l < M) :
    ∑ i ∈ range M, (j.choose i : ℚ) * chz (l + 1) (2 * l - i) = (j + l + 1).choose (2 * l) := by
  obtain ⟨r, rfl⟩ : ∃ r, M = 2 * l + 1 + r := ⟨M - (2 * l + 1), by omega⟩
  rw [sum_range_add, sum_eq_zero (s := range r), add_zero, add_assoc, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => j.choose a * (l + 1).choose b)]
  · push_cast
    refine sum_congr rfl fun i hi => ?_
    have : i ≤ 2 * l := by have := mem_range.mp hi; omega
    rw [show (2 * (l : ℤ) - i) = ((2 * l - i : ℕ) : ℤ) by omega, chz_nat]
  · intro i _
    rw [chz_neg (by push_cast; omega), mul_zero]

private lemma chz_pascal (n : ℕ) (k : ℤ) : chz (n + 1) k = chz n k + chz n (k - 1) := by
  rcases int_cases (k - 1) with ⟨t, ht⟩ | h | h
  · obtain rfl : k = ((t + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [show (((t + 1 : ℕ) : ℤ) - 1) = (t : ℤ) by push_cast; ring, chz_nat, chz_nat, chz_nat, Nat.choose_succ_succ]
    push_cast; ring
  · obtain rfl : k = ((0 : ℕ) : ℤ) := by push_cast; omega
    rw [chz_nat, chz_nat, chz_neg (by norm_num)]; simp
  · rw [chz_neg (by omega), chz_neg (by omega), chz_neg (by omega)]; simp

/-- The `n`-th difference of `x ↦ C(x, p)`. -/
private lemma diff_choose (n : ℕ) : ∀ (a : ℕ) (p : ℤ),
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n + k) * n.choose k * chz (a + k) p = chz a (p - n) := by
  induction n with
  | zero => intro a p; simp
  | succ n ih =>
    intro a p
    have h1 := ih (a + 1) p
    have h2 := ih a p
    have h3 := chz_pascal a (p - n)
    rw [sum_range_succ'] 
    have e : ∀ k ∈ range (n + 1), (-1 : ℚ) ^ (n + 1 + (k + 1)) * (n + 1).choose (k + 1) * chz (a + (k + 1)) p =
        (-1 : ℚ) ^ (n + k) * n.choose k * chz (a + 1 + k) p +
        (-1 : ℚ) ^ (n + (k + 1)) * n.choose (k + 1) * chz (a + (k + 1)) p * (-1) := by
      intro k _
      rw [Nat.choose_succ_succ, show a + (k + 1) = a + 1 + k by ring]
      push_cast; ring
    rw [sum_congr rfl e, sum_add_distrib, h1, ← sum_mul]
    have h4 : ∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n + (k + 1)) * n.choose (k + 1) * chz (a + (k + 1)) p =
        chz a (p - n) - (-1) ^ (n + 0) * n.choose 0 * chz (a + 0) p := by
      rw [← h2, eq_sub_iff_add_eq, ← sum_range_succ' (fun k => (-1 : ℚ) ^ (n + k) * n.choose k * chz (a + k) p),
        sum_range_succ]
      simp
    rw [h4, h3, show p - ((n + 1 : ℕ) : ℤ) = p - n - 1 by push_cast; ring]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
    ring

private lemma shifted (j l M : ℕ) (h : 2 * l < M) :
    ∑ i ∈ range M, ((i + 2).choose (j + 2) : ℚ) * ((-1) ^ i * chz (l + 1) (2 * l - i)) =
      chz (l + 1) (2 * l - j) := by
  have h1 : ∑ i ∈ range (M + 2), ((i).choose (j + 2) : ℚ) * ((-1) ^ i * chz (l + 1) (2 * l + 2 - i)) =
      ∑ i ∈ range M, ((i + 2).choose (j + 2) : ℚ) * ((-1) ^ i * chz (l + 1) (2 * l - i)) := by
    rw [sum_range_succ', sum_range_succ', Nat.choose_eq_zero_of_lt (show 0 < j + 2 by omega),
      Nat.choose_eq_zero_of_lt (show 0 + 1 < j + 2 by omega)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [show (2 * (l : ℤ) + 2 - ((i + 1 + 1 : ℕ) : ℤ)) = 2 * l - i by push_cast; ring]
    ring
  rw [← h1]
  obtain ⟨r, hr⟩ : ∃ r, M + 2 = (l + 1) + ((l + 2) + r) := ⟨M + 2 - (2 * l + 3), by omega⟩
  rw [hr, sum_range_add, sum_eq_zero (s := range (l + 1)), zero_add, sum_range_add,
    sum_eq_zero (s := range r), add_zero]
  · have := diff_choose (l + 1) (l + 1) ((j + 2 : ℕ) : ℤ)
    have hs : chz (l + 1) (2 * l - j) = chz (l + 1) (((j + 2 : ℕ) : ℤ) - (l + 1 : ℕ)) := by
      by_cases h1 : j ≤ 2 * l
      · rw [show (2 * (l : ℤ) - j) = ((2 * l - j : ℕ) : ℤ) by omega, chz_nat]
        by_cases h2 : l ≤ j + 1
        · rw [show (((j + 2 : ℕ) : ℤ) - (l + 1 : ℕ)) = ((j + 1 - l : ℕ) : ℤ) by omega, chz_nat]
          rw [← Nat.choose_symm (show j + 1 - l ≤ l + 1 by omega)]
          congr 2; omega
        · rw [chz_neg (show (((j + 2 : ℕ) : ℤ) - (l + 1 : ℕ)) < 0 by omega),
            Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rw [chz_neg (show 2 * (l : ℤ) - j < 0 by omega),
          show (((j + 2 : ℕ) : ℤ) - (l + 1 : ℕ)) = ((j + 1 - l : ℕ) : ℤ) by omega,
          chz_nat, Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [hs, ← this]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ l + 1 := by have := mem_range.mp hk; omega
    rw [show (2 * (l : ℤ) + 2 - ((l + 1 + k : ℕ) : ℤ)) = ((l + 1 - k : ℕ) : ℤ) by omega, chz_nat, chz_nat,
      Nat.choose_symm hk']
    ring
  · intro i _
    rw [chz_neg (by push_cast; omega)]; ring
  · intro i hi
    have : i < l + 1 := mem_range.mp hi
    rw [show (2 * (l : ℤ) + 2 - i) = ((2 * l + 2 - i : ℕ) : ℤ) by omega, chz_nat,
      Nat.choose_eq_zero_of_lt (show l + 1 < 2 * l + 2 - i by omega)]; simp

/-! ### The skew matrix and its kernel vector -/

private def kk (i j : ℕ) : ℚ :=
  (-1) ^ i * ((j + 1) * (j + 2)) * (j.choose i) - (-1) ^ j * ((i + 1) * (i + 2)) * (i.choose j)

private lemma kk_skew (i j : ℕ) : kk i j = -kk j i := by unfold kk; ring

private lemma vv_eq (m i : ℕ) :
    vv m i = ∑ l ∈ range m, beta m l * ((-1) ^ i * chz (l + 1) (2 * l - i)) := by
  unfold vv; rw [mul_sum]; exact sum_congr rfl fun l _ => by ring

private lemma choose_two (i j : ℕ) :
    ((i : ℚ) + 1) * (i + 2) * i.choose j = (j + 1) * (j + 2) * (i + 2).choose (j + 2) := by
  have h1 := chz_diag i j
  have h2 := chz_diag (i + 1) (j + 1)
  rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring] at h1 h2
  rw [show (((j + 1 : ℕ) : ℤ) + 1) = ((j + 2 : ℕ) : ℤ) by push_cast; ring] at h2
  rw [chz_nat, chz_nat] at h1 h2
  push_cast at h1 h2 ⊢
  linear_combination -(i + 2 : ℚ) * h1 - (j + 1 : ℚ) * h2

private lemma row_sum {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ∑ i ∈ range (2 * m - 1), vv m i * kk i j = (j + 1) * (j + 2) * (pp m j - vv m j) := by
  have h1 : ∑ i ∈ range (2 * m - 1), (j.choose i : ℚ) * ((-1) ^ i * vv m i) = pp m j := by
    simp_rw [vv_eq, mul_sum]
    rw [sum_comm]
    unfold pp
    refine sum_congr rfl fun l hl => ?_
    rw [← vandermonde j l (2 * m - 1) (by have := mem_range.mp hl; omega), mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    linear_combination (j.choose i * beta m l * chz (l + 1) (2 * l - i)) * this
  have h2 : ∑ i ∈ range (2 * m - 1), ((i + 2).choose (j + 2) : ℚ) * vv m i = (-1) ^ j * vv m j := by
    have : ((-1 : ℚ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
    unfold vv
    rw [← mul_assoc, this, one_mul]
    change ∑ i ∈ range (2 * m - 1), ((i + 2).choose (j + 2) : ℚ) * vv m i = _
    simp_rw [vv_eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    rw [← shifted j l (2 * m - 1) (by have := mem_range.mp hl; omega), mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h3 : ((-1 : ℚ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  have h4 : ∑ i ∈ range (2 * m - 1), vv m i * kk i j =
      (j + 1) * (j + 2) * ∑ i ∈ range (2 * m - 1), (j.choose i : ℚ) * ((-1) ^ i * vv m i) -
      (-1) ^ j * ((j + 1) * (j + 2)) * ∑ i ∈ range (2 * m - 1), ((i + 2).choose (j + 2) : ℚ) * vv m i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold kk
    linear_combination (-(-1) ^ j * vv m i) * choose_two i j
  rw [h4, h1, h2]
  linear_combination (-(j + 1) * (j + 2) * vv m j) * h3

private lemma vv_top (n : ℕ) : vv (n + 1) (2 * n) = beta (n + 1) n := by
  unfold vv
  rw [sum_range_succ, sum_eq_zero, show (2 * (n : ℤ) - (2 * n : ℕ)) = ((0 : ℕ) : ℤ) by push_cast; ring, chz_nat]
  · simp [pow_mul]
  · intro l hl
    have := mem_range.mp hl
    rw [chz_neg (by push_cast; omega), mul_zero]

private lemma vv_over (n : ℕ) : vv (n + 1) (2 * n + 1) = 0 := by
  unfold vv
  rw [sum_eq_zero, mul_zero]
  intro l hl
  have := mem_range.mp hl
  rw [chz_neg (by push_cast; omega), mul_zero]
/-! ### Determinants of skew matrices with a kernel vector -/

private def sq (k : ℕ → ℕ → ℚ) (d : ℕ) : Matrix (Fin d) (Fin d) ℚ := fun i j => k i j

private lemma last_col {N : ℕ} (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ) (c : ℚ)
    (h : ∀ i, B i (Fin.last N) = if i = Fin.last N then c else 0) :
    B.det = c * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_column B (Fin.last N), Finset.sum_eq_single (Fin.last N)]
  · rw [h, if_pos rfl]
    have : ((-1 : ℚ) ^ (((Fin.last N : Fin (N + 1)) : ℕ) + ((Fin.last N : Fin (N + 1)) : ℕ))) = 1 := by
      rw [← two_mul, pow_mul]; simp
    rw [this, one_mul]
    simp [Fin.succAbove_last]
  · intro i _ hi; rw [h, if_neg hi]; ring
  · simp

private lemma last_row {N : ℕ} (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ) (c : ℚ)
    (h : ∀ i, B (Fin.last N) i = if i = Fin.last N then c else 0) :
    B.det = c * (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [← Matrix.det_transpose, last_col Bᵀ c h, ← Matrix.det_transpose]
  rfl

/-- If `v` (with last entry `v N`) annihilates the rows `0, ..., N` in the columns `0, ..., N`, then
`det K_(N+2) (v N)^2 = h^2 det K_N` with `h` the entry in the column `N + 1`. -/
private lemma skew_step (k : ℕ → ℕ → ℚ) (hk : ∀ i j, k i j = -k j i) (N : ℕ) (v : ℕ → ℚ) (h : ℚ)
    (h0 : ∀ j ≤ N, ∑ i ∈ range (N + 1), v i * k i j = 0)
    (h1 : ∑ i ∈ range (N + 1), v i * k i (N + 1) = h) :
    (sq k (N + 2)).det * v N ^ 2 = h ^ 2 * (sq k N).det := by
  -- swap the last two rows, then combine the rows
  let e : Equiv.Perm (Fin (N + 2)) := Equiv.swap (Fin.last (N + 1)) (Fin.last N).castSucc
  let A : Matrix (Fin (N + 2)) (Fin (N + 2)) ℚ := (sq k (N + 2)).submatrix e id
  have hne : (Fin.last (N + 1)) ≠ (Fin.last N).castSucc := by
    intro h; have := congrArg Fin.val h; simp at this
  have hA : A.det = -(sq k (N + 2)).det := by
    rw [Matrix.det_permute]
    simp [e, Equiv.Perm.sign_swap hne]
  let c : Fin (N + 2) → ℚ := Fin.snoc (α := fun _ => ℚ) (fun i : Fin (N + 1) => if i = Fin.last N then 0 else v i) (v N)
  have hsum : ∀ j : Fin (N + 2), (∑ i, c i • A i) j = ∑ i ∈ range (N + 1), v i * k i j := by
    intro j
    rw [Finset.sum_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, sum_range_succ, ← Fin.sum_univ_eq_sum_range
      (fun i => v i * k i j)]
    have h2 : ∀ i : Fin N, (c i.castSucc.castSucc • A i.castSucc.castSucc) j = v i * k i j := by
      intro i
      have e1 : e i.castSucc.castSucc = i.castSucc.castSucc := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have := congrArg Fin.val h; simp at this; omega
      have e2 : (i.castSucc : Fin (N + 1)) ≠ Fin.last N := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.submatrix_apply, e1, c, Fin.snoc_castSucc, if_neg e2]
      rfl
    rw [sum_congr rfl fun i _ => h2 i]
    have e3 : e (Fin.last (N + 1)) = (Fin.last N).castSucc := Equiv.swap_apply_left _ _
    simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.submatrix_apply, e3, c, Fin.snoc_castSucc, Fin.snoc_last,
      if_true, zero_mul, add_zero]
    rfl
  have hc : c (Fin.last (N + 1)) = v N := by simp [c]
  have s1 := Matrix.det_updateRow_sum A (Fin.last (N + 1)) c
  rw [hc, last_row _ h] at s1
  swap
  · intro j
    rw [Matrix.updateRow_self, hsum]
    split_ifs with hj
    · rw [hj]; exact h1
    · apply h0
      have : (j : ℕ) ≠ N + 1 := fun h => hj (Fin.ext h)
      have := j.isLt
      omega
  set B := ((A.updateRow (Fin.last (N + 1)) (∑ i, c i • A i)).submatrix Fin.castSucc Fin.castSucc) with hB
  have hBe : ∀ (i : Fin (N + 1)) (j : Fin (N + 1)), B i j = if i = Fin.last N then k (N + 1) j else k i j := by
    intro i j
    have hi : i.castSucc ≠ Fin.last (N + 1) := (Fin.castSucc_lt_last i).ne
    simp only [hB, Matrix.submatrix_apply, Matrix.updateRow_ne hi, A]
    split_ifs with h
    · rw [h, show e (Fin.last N).castSucc = Fin.last (N + 1) from Equiv.swap_apply_right _ _]; rfl
    · rw [show e i.castSucc = i.castSucc from Equiv.swap_apply_of_ne_of_ne hi
        (fun h' => h (Fin.castSucc_injective _ h'))]; rfl
  have s2 := Matrix.det_updateCol_sum B (Fin.last N) (fun j => v j)
  rw [last_col _ (-h)] at s2
  swap
  · intro i
    rw [Matrix.updateCol_self]
    have : ∀ x : ℕ, ∑ j : Fin (N + 1), v j * k x j = -∑ j ∈ range (N + 1), v j * k j x := by
      intro x
      rw [← Fin.sum_univ_eq_sum_range (fun j => v j * k j x), ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [hk]; ring
    split_ifs with hi
    · rw [hi]
      simp only [smul_eq_mul, hBe, if_true]
      rw [this, h1]
    · simp only [smul_eq_mul, hBe, if_neg hi]
      rw [this, h0 _ (by have := i.isLt; omega), neg_zero]
  have hC : ((B.updateCol (Fin.last N) (fun i => ∑ j : Fin (N + 1), (v j) • B i j)).submatrix Fin.castSucc Fin.castSucc) =
      sq k N := by
    ext i j
    have hj : j.castSucc ≠ Fin.last N := (Fin.castSucc_lt_last j).ne
    have hi : i.castSucc ≠ Fin.last N := (Fin.castSucc_lt_last i).ne
    rw [Matrix.submatrix_apply, Matrix.updateCol_ne hj, hBe, if_neg hi]
    rfl
  rw [hC] at s2
  simp only [Fin.val_last, smul_eq_mul] at s1 s2
  rw [hA] at s1
  linear_combination (v N) * s1 + h * s2

private lemma skew_odd (k : ℕ → ℕ → ℚ) (hk : ∀ i j, k i j = -k j i) (n : ℕ) : (sq k (2 * n + 1)).det = 0 := by
  have h : (sq k (2 * n + 1))ᵀ = -sq k (2 * n + 1) := by ext i j; exact hk j i
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, pow_succ, pow_mul] at h1
  norm_num at h1
  linarith
/-! ### The determinant of `B - 1` -/

private def ww (i : ℕ) : ℚ := (-1) ^ i * ((i + 1) * (i + 2))

private def mm (i j : ℕ) : ℚ := (j + 2).choose (i + 2) - (-1) ^ (i + j) * i.choose j

private lemma kk_mm (i j : ℕ) : kk i j = ww i * mm i j := by
  unfold kk ww mm
  have h := choose_two j i
  have h3 : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  rw [pow_add]
  linear_combination ((-1) ^ i : ℚ) * h + ((i + 1) * (i + 2) * (-1) ^ j * i.choose j : ℚ) * h3

private lemma sum_one {i j d : ℕ} (hj : j < d) :
    ∑ k ∈ range d, ((i.choose k : ℚ)) * (j + 2).choose (k + 2) = (i + j + 2).choose j := by
  obtain ⟨r, hr⟩ : ∃ r, d = (j + 1) + r := ⟨d - (j + 1), by omega⟩
  rw [hr, sum_range_add, sum_eq_zero (s := range r), add_zero, add_assoc, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => i.choose a * (j + 2).choose b)]
  · push_cast
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ j := by have := mem_range.mp hk; omega
    rw [← Nat.choose_symm (show (k + 2) ≤ j + 2 by omega)]
    congr 3; omega
  · intro k _
    rw [Nat.choose_eq_zero_of_lt (show j + 2 < j + 1 + k + 2 by omega)]; simp

private lemma sum_two {i j d : ℕ} (hi : i < d) :
    ∑ k ∈ range d, ((i.choose k : ℚ)) * ((-1) ^ (k + j) * k.choose j) =
    if i = j then 1 else 0 := by
  have h := diff_choose i 0 (j : ℤ)
  obtain ⟨r, hr⟩ : ∃ r, d = (i + 1) + r := ⟨d - (i + 1), by omega⟩
  rw [hr, sum_range_add, sum_eq_zero (s := range r), add_zero]
  · have e : ∑ k ∈ range (i + 1), ((i.choose k : ℚ)) * ((-1) ^ (k + j) * k.choose j) =
        (-1) ^ (i + j) * ∑ k ∈ range (i + 1),
          (-1 : ℚ) ^ (i + k) * i.choose k * chz (0 + k) (j : ℤ) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have h3 : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      rw [zero_add, chz_nat, pow_add, pow_add, pow_add]
      linear_combination (-i.choose k * (-1) ^ k * (-1) ^ j * k.choose j : ℚ) * h3
    rw [e, h]
    split_ifs with hij
    · rw [hij, sub_self, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, chz_nat, ← two_mul, pow_mul]; simp
    · have hne : i ≠ j := hij
      rcases Nat.lt_or_ge j i with h | h
      · rw [chz_neg (by omega), mul_zero]
      · rw [show ((j : ℤ) - i) = ((j - i : ℕ) : ℤ) by omega, chz_nat,
          Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro k _
    rw [Nat.choose_eq_zero_of_lt (show i < i + 1 + k by omega)]; simp

private lemma factor (d : ℕ) :
    ((Matrix.scalar (Fin d) (-1 : ℚ)) - negativePascal d) = sq (fun i k => (i.choose k : ℚ)) d * sq mm d := by
  ext i j
  rw [Matrix.mul_apply]
  have hi := i.isLt
  have hj := j.isLt
  have h1 := sum_one (i := i) hj
  have h2 := sum_two (j := j) hi
  simp only [Fin.val_inj] at h2
  have h3 : ∑ k : Fin d, sq (fun i k => (i.choose k : ℚ)) d i k * sq mm d k j =
      ∑ k ∈ range d, (((i : ℕ).choose k : ℚ)) * ((j : ℕ) + 2).choose (k + 2) -
      ∑ k ∈ range d, (((i : ℕ).choose k : ℚ)) * ((-1) ^ (k + (j : ℕ)) * k.choose j) := by
    rw [← sum_sub_distrib, ← Fin.sum_univ_eq_sum_range (fun k => (((i : ℕ).choose k : ℚ)) * ((j : ℕ) + 2).choose (k + 2)
      - (((i : ℕ).choose k : ℚ)) * ((-1) ^ (k + (j : ℕ)) * k.choose j))]
    refine sum_congr rfl fun k _ => ?_
    simp only [sq, mm]; ring
  rw [h3, h1, h2]
  simp only [Matrix.sub_apply, negativePascal, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

private lemma det_low (d : ℕ) : (sq (fun i k => (i.choose k : ℚ)) d).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [sq]
  · intro i j hij
    have : (i : ℕ) < j := hij
    simp only [sq]
    rw [Nat.choose_eq_zero_of_lt this]; simp

private lemma alt_eq (d : ℕ) : alternatingRowSum d = (sq mm d).det := by
  have h1 : (negativePascal d).charpoly.eval (-1) = (sq mm d).det := by
    rw [Matrix.eval_charpoly, factor, Matrix.det_mul, det_low, one_mul]
  rw [← h1, Polynomial.eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  unfold alternatingRowSum triangle
  exact sum_congr rfl fun k _ => mul_comm _ _

private lemma det_kk (d : ℕ) : (sq kk d).det = (∏ i ∈ range d, ww i) * alternatingRowSum d := by
  rw [alt_eq, ← Fin.prod_univ_eq_prod_range, ← Matrix.det_mul_column]
  congr 1
  ext i j
  exact kk_mm i j

private lemma prod_ww (n : ℕ) :
    ∏ i ∈ range (2 * n), ww i = (-1) ^ n * ((2 * n).factorial * (2 * n + 1).factorial) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
      Nat.factorial_succ (2 * n + 1 + 1), Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n)]
    unfold ww
    have : ((-1 : ℚ) ^ (2 * n)) = 1 := by rw [pow_mul]; simp
    rw [pow_succ _ (2 * n), this, pow_succ]
    push_cast; ring

private lemma ww_ne (d : ℕ) : ∏ i ∈ range d, ww i ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro i _
  unfold ww
  positivity

/-! ### The product formula -/

private lemma a266_succ (n : ℕ) :
    a266091 (n + 1) * ((2 * n + 2).factorial * (2 * n + 1).factorial) =
      a266091 n * ((3 * n + 3).factorial * n.factorial) := by
  have h1 : (∏ k ∈ range (n + 1 + 1), ((n + 1 + k).factorial : ℚ)) * n.factorial =
      (∏ k ∈ range (n + 1), ((n + k).factorial : ℚ)) * ((2 * n + 1).factorial * (2 * n + 2).factorial) := by
    have h := prod_range_succ' (fun k => ((n + k).factorial : ℚ)) (n + 2)
    rw [prod_range_succ, prod_range_succ] at h
    rw [show n + (n + 2) = 2 * n + 2 by ring, show n + (n + 1) = 2 * n + 1 by ring, add_zero] at h
    have e : ∏ k ∈ range (n + 1 + 1), ((n + 1 + k).factorial : ℚ) =
        ∏ k ∈ range (n + 2), ((n + (k + 1)).factorial : ℚ) :=
      prod_congr rfl fun k _ => by rw [show n + 1 + k = n + (k + 1) by ring]
    rw [e, ← h]; ring
  have p1 : ∏ k ∈ range (n + 1 + 1), ((n + 1 + k).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => by positivity
  have p2 : ∏ k ∈ range (n + 1), ((n + k).factorial : ℚ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => by positivity
  unfold a266091
  rw [prod_div_distrib, prod_div_distrib, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff p1 p2,
    prod_range_succ _ (n + 1), show 3 * (n + 1) = 3 * n + 3 by ring]
  linear_combination (-(∏ x ∈ range (n + 1), ((3 * x).factorial : ℚ)) * (3 * n + 3).factorial) * h1

private lemma det_value (n : ℕ) :
    (sq kk (2 * n)).det * 9 ^ n = ((2 * n).factorial : ℚ) ^ 2 * a266091 n ^ 4 := by
  induction n with
  | zero => simp [a266091]
  | succ n ih =>
    have hs := skew_step kk kk_skew (2 * n) (vv (n + 1))
      (((2 * n + 1 : ℕ) + 1) * ((2 * n + 1 : ℕ) + 2) * pp (n + 1) (2 * n + 1))
      (fun j hj => by
        have := row_sum (m := n + 1) (by omega) j
        rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at this
        rw [this, agree (by omega) j (by omega), sub_self, mul_zero])
      (by
        have := row_sum (m := n + 1) (by omega) (2 * n + 1)
        rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at this
        rw [this, vv_over, sub_zero])
    rw [vv_top] at hs
    have ht := top_value n
    have hb := beta_closed n n le_rfl
    have ha := a266_succ n
    rw [show 2 * (n + 1) = 2 * n + 2 by ring]
    rw [Nat.sub_self, show 2 * n + 1 - n = n + 1 by omega, show 2 * n + 2 + n = 3 * n + 2 by ring,
      show n + 1 + n = 2 * n + 1 by ring] at hb
    have F1 : ((2 * n + 1).factorial : ℚ) = (2 * n + 1) * (2 * n).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have F2 : ((2 * n + 2).factorial : ℚ) = (2 * n + 2) * (2 * n + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have F3 : ((2 * n + 3).factorial : ℚ) = (2 * n + 3) * (2 * n + 2).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have F4 : ((3 * n + 3).factorial : ℚ) = (3 * n + 3) * (3 * n + 2).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have F5 : ((n + 1).factorial : ℚ) = (n + 1) * n.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have g1 : (n.factorial : ℚ) ≠ 0 := by positivity
    have g2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
    have g3 : ((3 * n + 2).factorial : ℚ) ≠ 0 := by positivity
    have hsg : ((-1 : ℚ) ^ n) ≠ 0 := by positivity
    have hsg2 : ((-1 : ℚ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [F3, F2, F1, F4] at ht
    rw [F2, F1, F5] at hb
    rw [F2, F1, F4] at ha
    rw [F2, F1]
    push_cast at hs
    generalize (n.factorial : ℚ) = a at *
    generalize ((2 * n).factorial : ℚ) = b at *
    generalize ((3 * n + 2).factorial : ℚ) = c at *
    generalize beta (n + 1) n = β at *
    generalize pp (n + 1) (2 * n + 1) = p at *
    generalize ((-1 : ℚ) ^ n) = s at *
    have n1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have n2 : (2 * n : ℚ) + 1 ≠ 0 := by positivity
    have n3 : (2 * n : ℚ) + 2 ≠ 0 := by positivity
    have n4 : (2 * n : ℚ) + 3 ≠ 0 := by positivity
    have n5 : (3 * n : ℚ) + 3 ≠ 0 := by positivity
    have hp : p = s * (a * ((3 * n + 3) * c)) /
        ((2 * n + 3) * ((2 * n + 2) * ((2 * n + 1) * b)) * ((2 * n + 1) * b)) := by
      rw [eq_div_iff (by positivity)]; linear_combination ht
    have hβ : β = s * (b * ((2 * n + 2) * ((2 * n + 1) * b))) / ((n + 1) * a * c) := by
      rw [eq_div_iff (by positivity)]
      have : a * ((n + 1) * a) * ((2 * n + 1) * b) ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      linear_combination hb
    have hA : a266091 (n + 1) = a266091 n * ((3 * n + 3) * c * a) /
        ((2 * n + 2) * ((2 * n + 1) * b) * ((2 * n + 1) * b)) := by
      rw [eq_div_iff (by positivity)]; linear_combination ha
    have hβ0 : β ^ 2 ≠ 0 := by
      rw [hβ]; positivity
    rw [← eq_div_iff hβ0] at hs
    have ih' : (sq kk (2 * n)).det = b ^ 2 * a266091 n ^ 4 / 9 ^ n := by
      rw [eq_div_iff (by positivity)]; exact ih
    rw [hs, ih', hA, hp, hβ, pow_succ (9 : ℚ)]
    field_simp
    ring

private lemma even_rows (n : ℕ) :
    alternatingRowSum (2 * n) = (-1) ^ n * (a266091 n ^ 4 / 3 ^ (2 * n) / (2 * n + 1)) := by
  have h1 := det_value n
  rw [det_kk, prod_ww, Nat.factorial_succ] at h1
  have hsg : ((-1 : ℚ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have g2 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  rw [show (3 : ℚ) ^ (2 * n) = 9 ^ n by rw [pow_mul]; norm_num]
  have n2 : (2 * n : ℚ) + 1 ≠ 0 := by positivity
  rw [div_div, ← mul_div_assoc, eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (pow_ne_zero 2 g2)
  push_cast at h1
  linear_combination (-1) ^ n * h1 - (alternatingRowSum (2 * n) * 9 ^ n * (2 * n + 1) *
    ((2 * n).factorial : ℚ) ^ 2) * hsg

private lemma odd_rows (n : ℕ) : alternatingRowSum (2 * n + 1) = 0 := by
  have h := skew_odd kk kk_skew n
  rw [det_kk] at h
  exact (mul_eq_zero.mp h).resolve_left (ww_ne _)

private lemma a266_pos (n : ℕ) : 0 < a266091 n := by
  unfold a266091; exact prod_pos fun k _ => by positivity

private lemma literal (n : ℕ) :
    alternatingRowSum (2 * n) = a266091 n ^ 4 / 3 ^ (2 * n) / (2 * n + 1) ↔ Even n := by
  have hp : 0 < a266091 n ^ 4 / 3 ^ (2 * n) / (2 * n + 1) := by
    have := a266_pos n
    positivity
  rw [even_rows]
  constructor
  · intro h
    by_contra hn
    rw [Nat.not_even_iff_odd] at hn
    rw [hn.neg_one_pow] at h
    linarith
  · intro h; rw [h.neg_one_pow, one_mul]

end OMA.S_oeis_a395149_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a395149_c2.main :=
  ⟨OMA.S_oeis_a395149_c2.even_rows, OMA.S_oeis_a395149_c2.odd_rows, OMA.S_oeis_a395149_c2.literal⟩
