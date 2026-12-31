import OMAReductions.R_arxiv_2611_24563_R1_H2_R2_H2_R1
import Mathlib

-- Reduction arxiv-2611.24563.R1.H2.R2.H2.R1.H2.R1 of step arxiv-2611.24563.R1.H2.R2.H2.R1.H2
-- Eliminates quantifier over P (uniqueness), reduces quadratic form to strict positivity
-- and strict log-convexity, proves n = 3 and n = 4 completely, proves the top-four
-- coefficient formulas and their strict positivity for all n >= 3 and all j, and proves
-- the two boundary Hankel inequalities r = n - 1 and r = n - 2 unconditionally for all
-- n >= 3 and all 1 <= j with 2 * (j + 1) <= n + 1.
-- Splits remaining interior work into H1 (positivity, implied by merged R1.H1),
-- H2 (balanced and near-balanced 2*(j+1) in {n, n+1}), and H3 (nonbalanced 2*(j+1) < n).

namespace OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1

open Polynomial
open OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1 (lift_pos triangle)

/-- Interior positivity of the upper child polynomial for n >= 5 and i <= n - 2.
Follows directly from merged R1.H1 via uniqueness of the Schur triangle. -/
def H1 : Prop :=
  ∀ P : ℕ → ℕ → Polynomial ℚ, P 0 0 = 1 →
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) →
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n)) →
    ∀ n j : ℕ, 5 ≤ n → 1 ≤ j → 2 * (j+1) ≤ n+1 →
      (∀ i : ℕ, i ≤ n → 0 < (P j n).coeff i) →
      ∀ i : ℕ, i + 3 ≤ n + 1 → 0 < (P (j+1) (n+1)).coeff i

/-- Balanced and near-balanced interior strict log-convexity of the quotient q_r
for n >= 5, 2*(j+1) in {n, n+1}, and r <= n - 3. -/
def H2 : Prop :=
  ∀ P : ℕ → ℕ → Polynomial ℚ, P 0 0 = 1 →
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) →
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n)) →
    ∀ n j : ℕ, 5 ≤ n → 1 ≤ j → (2 * (j+1) = n ∨ 2 * (j+1) = n+1) →
      (∀ i : ℕ, i ≤ n → 0 < (P j n).coeff i) →
      let q := fun i : ℕ =>
        (P (j+1) (n+1)).coeff i / ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff i
      ∀ r : ℕ, r + 4 ≤ n + 1 → (q (r+1))^2 < q r * q (r+2)

/-- Nonbalanced interior strict log-convexity of the quotient q_r
for n >= 5, 2*(j+1) < n, and r <= n - 3. -/
def H3 : Prop :=
  ∀ P : ℕ → ℕ → Polynomial ℚ, P 0 0 = 1 →
    (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) →
    (∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n)) →
    ∀ n j : ℕ, 5 ≤ n → 1 ≤ j → 2 * (j+1) < n →
      (∀ i : ℕ, i ≤ n → 0 < (P j n).coeff i) →
      let q := fun i : ℕ =>
        (P (j+1) (n+1)).coeff i / ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff i
      ∀ r : ℕ, r + 4 ≤ n + 1 → (q (r+1))^2 < q r * q (r+2)

/-! ### Part 1: Uniqueness of the triangle and quadratic-form criterion -/

lemma unique_base_step (n : ℕ) (D : Polynomial ℚ)
    (hD : (X + C ((n : ℚ) + 2)) * taylor 1 D = (X + 1) * D) : D = 0 := by
  have heval : ∀ d : ℕ, D.eval (d : ℚ) = 0 := by
    intro d
    induction d with
    | zero =>
      have h := congrArg (eval (-1 : ℚ)) hD
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, taylor_apply, eval_comp] at h
      have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
      have h' : ((n : ℚ) + 1) * D.eval 0 = 0 := by
        have h1 : (-1 : ℚ) + 1 = 0 := by norm_num
        rw [h1] at h; linarith
      exact (mul_eq_zero.mp h').resolve_left hne
    | succ d ih =>
      have h := congrArg (eval (d : ℚ)) hD
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, taylor_apply, eval_comp] at h
      rw [ih, mul_zero] at h
      have hne : (d : ℚ) + ((n : ℚ) + 2) ≠ 0 := by positivity
      have hval : D.eval ((d + 1 : ℕ) : ℚ) = D.eval ((d : ℚ) + 1) := by push_cast; rfl
      rw [hval]
      exact (mul_eq_zero.mp h).resolve_left hne
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨d, rfl⟩
  simpa using heval d

lemma unique_triangle (P Q : ℕ → ℕ → Polynomial ℚ)
    (hP0 : P 0 0 = 1) (hQ0 : Q 0 0 = 1)
    (hPb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n))
    (hQb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (Q 0 (n+1)) =
      (X + 1) * Q 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (Q 0 n))
    (hPl : ∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n))
    (hQl : ∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * Q j (n+1) + C ((j : ℚ) + 1) * Q (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (Q j n)) :
    ∀ j k : ℕ, 2 * j ≤ k → P j k = Q j k := by
  have hbase : ∀ k : ℕ, P 0 k = Q 0 k := by
    intro k
    induction k with
    | zero => rw [hP0, hQ0]
    | succ n ih =>
      have hdiff : (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1) - Q 0 (n+1)) =
          (X + 1) * (P 0 (n+1) - Q 0 (n+1)) := by
        have h1 := hPb n
        have h2 := hQb n
        rw [ih] at h1
        rw [map_sub]
        linear_combination h1 - h2
      exact sub_eq_zero.mp (unique_base_step n _ hdiff)
  intro j
  induction j with
  | zero => intro k _; exact hbase k
  | succ j ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ n =>
      have h1 := hPl n j hk
      have h2 := hQl n j hk
      rw [ih (n+1) (by omega), ih n (by omega)] at h1
      have heq : C ((j : ℚ) + 1) * (P (j+1) (n+1) - Q (j+1) (n+1)) = 0 := by
        linear_combination h1 - h2
      have hne : (C ((j : ℚ) + 1) : Polynomial ℚ) ≠ 0 := by
        simp only [ne_eq, C_eq_zero]
        positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hne)

lemma pos_form_of_log_convex (u v w a b : ℚ)
    (hu : 0 < u) (hdet : v^2 < u * w) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < u * a^2 + 2 * v * a * b + w * b^2 := by
  have hid : u * (u * a^2 + 2 * v * a * b + w * b^2) =
      (u * a + v * b)^2 + (u * w - v^2) * b^2 := by ring
  have hpos : 0 < (u * a + v * b)^2 + (u * w - v^2) * b^2 := by
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := hab.resolve_right (by simp)
      have h1 : 0 < (u * a)^2 := sq_pos_of_ne_zero (mul_ne_zero hu.ne' ha)
      simpa using h1
    · have h2 : 0 < (u * w - v^2) * b^2 :=
        mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hb)
      linarith [sq_nonneg (u * a + v * b)]
  rw [← hid] at hpos
  exact (mul_pos_iff_of_pos_left hu).mp hpos

/-! ### Part 2: Exact top-four coefficient formulas via ballot numbers -/

lemma ballot_mul_eq (k j : ℕ) (hjk : 2 * j ≤ k) :
    ((k + 1 : ℕ) : ℚ) *
      ((k.choose j : ℚ) - (if j = 0 then 0 else (k.choose (j - 1) : ℚ))) =
    ((k + 1 - 2 * j : ℕ) : ℚ) * ((k + 1).choose j : ℚ) := by
  cases j with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : ((k + 1).choose (j + 1)) * (j + 1) = (k + 1) * k.choose j := by
      have := Nat.add_one_mul_choose_eq k j
      linarith
    have h2 : (k + 1).choose (j + 1) = k.choose j + k.choose (j + 1) :=
      Nat.choose_succ_succ k j
    have h1q : ((k + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) = ((k : ℚ) + 1) * (k.choose j : ℚ) := by
      exact_mod_cast h1
    have h2q : ((k + 1).choose (j + 1) : ℚ) = (k.choose j : ℚ) + (k.choose (j + 1) : ℚ) := by
      exact_mod_cast h2
    have hsub : ((k + 1 - 2 * (j + 1) : ℕ) : ℚ) = (k : ℚ) + 1 - 2 * ((j : ℚ) + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub]
    push_cast
    linear_combination 2 * h1q - ((k : ℚ) + 1) * h2q

lemma ballot_pos (k j : ℕ) (hjk : 2 * j ≤ k) :
    0 < (k.choose j : ℚ) - (if j = 0 then 0 else (k.choose (j - 1) : ℚ)) := by
  have he := ballot_mul_eq k j hjk
  have hk1 : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
  have hd : (0 : ℚ) < ((k + 1 - 2 * j : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < k + 1 - 2 * j by omega)
  have hc : (0 : ℚ) < ((k + 1).choose j : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ k + 1)
  exact (mul_pos_iff_of_pos_left hk1).mp (by rw [he]; exact mul_pos hd hc)

lemma ballot_step_left (n j : ℕ) (h : 2 * (j + 1) ≤ n + 1) :
    ((n + 1 - 2 * j : ℕ) : ℚ) * (((n : ℚ) + 2 - j) *
      (((n + 1).choose j : ℚ) - (if j = 0 then 0 else ((n + 1).choose (j - 1) : ℚ)))) =
    ((n : ℚ) + 1) * ((n + 2 - 2 * j : ℕ) : ℚ) *
      ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ))) := by
  have hL := ballot_mul_eq (n + 1) j (by omega)
  have hR := ballot_mul_eq n j (by omega)
  have hc : ((n + 2).choose j : ℚ) * ((n + 2 - j : ℕ) : ℚ) =
      ((n + 2 : ℕ) : ℚ) * ((n + 1).choose j : ℚ) := by
    have hnat : (n + 2).choose j * (n + 2 - j) = (n + 2) * (n + 1).choose j := by
      have := Nat.choose_succ_right_eq (n + 1) j
      have hsub : n + 1 - j + 1 = n + 2 - j := by omega
      have hmul := Nat.add_one_mul_choose_eq (n + 1) j
      have h2 := Nat.choose_succ_right_eq (n + 2) j
      have hrec : (n + 2).choose j * (n + 2 - j) = (n + 2).choose (j + 1) * (j + 1) := by
        have := Nat.choose_succ_right_eq (n + 2) j
        linarith
      rw [hrec]
      have h3 := Nat.add_one_mul_choose_eq (n + 1) j
      linarith
    exact_mod_cast hnat
  have hsub1 : ((n + 2 - j : ℕ) : ℚ) = (n : ℚ) + 2 - j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub1] at hc
  have hsub2 : ((n + 1 + 1 - 2 * j : ℕ) : ℚ) = ((n + 2 - 2 * j : ℕ) : ℚ) := rfl
  rw [hsub2] at hL
  have hne : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hmul : ((n + 2 : ℕ) : ℚ) *
      (((n + 1 - 2 * j : ℕ) : ℚ) * (((n : ℚ) + 2 - j) *
        (((n + 1).choose j : ℚ) - (if j = 0 then 0 else ((n + 1).choose (j - 1) : ℚ))))) =
      ((n + 2 : ℕ) : ℚ) *
      (((n : ℚ) + 1) * ((n + 2 - 2 * j : ℕ) : ℚ) *
        ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ)))) := by
    calc ((n + 2 : ℕ) : ℚ) *
            (((n + 1 - 2 * j : ℕ) : ℚ) * (((n : ℚ) + 2 - j) *
              (((n + 1).choose j : ℚ) - (if j = 0 then 0 else ((n + 1).choose (j - 1) : ℚ)))))
        = ((n + 1 - 2 * j : ℕ) : ℚ) * ((n : ℚ) + 2 - j) *
            (((n + 1 + 1 : ℕ) : ℚ) *
              (((n + 1).choose j : ℚ) - (if j = 0 then 0 else ((n + 1).choose (j - 1) : ℚ)))) := by
          push_cast; ring
      _ = ((n + 1 - 2 * j : ℕ) : ℚ) * ((n + 2 - 2 * j : ℕ) : ℚ) *
            (((n + 2).choose j : ℚ) * ((n : ℚ) + 2 - j)) := by rw [hL]; ring
      _ = ((n + 1 - 2 * j : ℕ) : ℚ) * ((n + 2 - 2 * j : ℕ) : ℚ) *
            (((n + 2 : ℕ) : ℚ) * ((n + 1).choose j : ℚ)) := by rw [hc]
      _ = ((n + 2 : ℕ) : ℚ) * ((n + 2 - 2 * j : ℕ) : ℚ) *
            (((n + 1 - 2 * j : ℕ) : ℚ) * ((n + 1).choose j : ℚ)) := by ring
      _ = ((n + 2 : ℕ) : ℚ) * ((n + 2 - 2 * j : ℕ) : ℚ) *
            (((n + 1 : ℕ) : ℚ) *
              ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ)))) := by rw [← hR]
      _ = ((n + 2 : ℕ) : ℚ) *
            (((n : ℚ) + 1) * ((n + 2 - 2 * j : ℕ) : ℚ) *
              ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ)))) := by
          push_cast; ring
  exact mul_left_cancel₀ hne hmul

lemma ballot_step_right (n j : ℕ) (h : 2 * (j + 1) ≤ n + 1) :
    ((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) *
      (((n + 1).choose (j + 1) : ℚ) - ((n + 1).choose j : ℚ))) =
    ((n : ℚ) + 1) * ((n - 2 * j : ℕ) : ℚ) *
      ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ))) := by
  have hL := ballot_mul_eq (n + 1) (j + 1) h
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hL
  have hR := ballot_mul_eq n j (by omega)
  have hc : ((n + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
      ((n + 2 : ℕ) : ℚ) * ((n + 1).choose j : ℚ) := by
    have hnat : (n + 2).choose (j + 1) * (j + 1) = (n + 2) * (n + 1).choose j := by
      have := Nat.add_one_mul_choose_eq (n + 1) j
      linarith
    exact_mod_cast hnat
  have hsub2 : ((n + 1 + 1 - 2 * (j + 1) : ℕ) : ℚ) = ((n - 2 * j : ℕ) : ℚ) := by congr 1; omega
  rw [hsub2] at hL
  have hne : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hmul : ((n + 2 : ℕ) : ℚ) *
      (((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) *
        (((n + 1).choose (j + 1) : ℚ) - ((n + 1).choose j : ℚ)))) =
      ((n + 2 : ℕ) : ℚ) *
      (((n : ℚ) + 1) * ((n - 2 * j : ℕ) : ℚ) *
        ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ)))) := by
    calc ((n + 2 : ℕ) : ℚ) *
            (((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) *
              (((n + 1).choose (j + 1) : ℚ) - ((n + 1).choose j : ℚ))))
        = ((n + 1 - 2 * j : ℕ) : ℚ) * ((j : ℚ) + 1) *
            (((n + 1 + 1 : ℕ) : ℚ) *
              (((n + 1).choose (j + 1) : ℚ) - ((n + 1).choose j : ℚ))) := by
          push_cast; ring
      _ = ((n + 1 - 2 * j : ℕ) : ℚ) * ((n - 2 * j : ℕ) : ℚ) *
            (((n + 2).choose (j + 1) : ℚ) * ((j : ℚ) + 1)) := by rw [hL]; ring
      _ = ((n + 1 - 2 * j : ℕ) : ℚ) * ((n - 2 * j : ℕ) : ℚ) *
            (((n + 2 : ℕ) : ℚ) * ((n + 1).choose j : ℚ)) := by rw [hc]
      _ = ((n + 2 : ℕ) : ℚ) * ((n - 2 * j : ℕ) : ℚ) *
            (((n + 1 - 2 * j : ℕ) : ℚ) * ((n + 1).choose j : ℚ)) := by ring
      _ = ((n + 2 : ℕ) : ℚ) * ((n - 2 * j : ℕ) : ℚ) *
            (((n + 1 : ℕ) : ℚ) *
              ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ)))) := by rw [← hR]
      _ = ((n + 2 : ℕ) : ℚ) *
            (((n : ℚ) + 1) * ((n - 2 * j : ℕ) : ℚ) *
              ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ)))) := by
          push_cast; ring
  exact mul_left_cancel₀ hne hmul

lemma taylor1_coeff_top (Q : Polynomial ℚ) (n i : ℕ) (hd : Q.natDegree ≤ n) (hin : i ≤ n) :
    (taylor 1 Q).coeff i = ∑ t ∈ Finset.range (n - i + 1),
      ((n - t).choose (n - i - t) : ℚ) * Q.coeff (n - t) := by
  rw [taylor_coeff, eval_eq_sum_range' (n := n - i + 1)]
  · refine Finset.sum_bij (fun m _ => n - i - m) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
    · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_range] at hm₁ hm₂; omega
    · intro t ht; rw [Finset.mem_range] at ht; exact ⟨n - i - t, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_range] at hm
      simp only [hasseDeriv_coeff, one_pow, mul_one]
      have heq1 : n - (n - i - m) = m + i := by omega
      have heq2 : n - i - (n - i - m) = m := by omega
      rw [heq1, heq2, Nat.choose_symm_add, add_comm m i]
  · by_cases hz : hasseDeriv i Q = 0
    · simp [hz]
    · have hle := natDegree_hasseDeriv_le Q i
      omega

lemma taylor1_coeff_d0 (Q : Polynomial ℚ) (n : ℕ) (hd : Q.natDegree ≤ n) :
    (taylor 1 Q).coeff n = Q.coeff n := by
  have h := taylor1_coeff_top Q n n hd le_rfl
  simp at h
  exact h

lemma taylor1_coeff_d1 (Q : Polynomial ℚ) (n : ℕ) (hn : 1 ≤ n) (hd : Q.natDegree ≤ n) :
    (taylor 1 Q).coeff (n - 1) = (n : ℚ) * Q.coeff n + Q.coeff (n - 1) := by
  have h := taylor1_coeff_top Q n (n - 1) hd (by omega)
  rw [show n - (n - 1) + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [h]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
    show n - (n - 1) = 1 by omega, Nat.choose_one_right]

lemma taylor1_coeff_d2 (Q : Polynomial ℚ) (n : ℕ) (hn : 2 ≤ n) (hd : Q.natDegree ≤ n) :
    (taylor 1 Q).coeff (n - 2) =
      ((n : ℚ) * ((n : ℚ) - 1) / 2) * Q.coeff n + ((n : ℚ) - 1) * Q.coeff (n - 1) + Q.coeff (n - 2) := by
  have h := taylor1_coeff_top Q n (n - 2) hd (by omega)
  rw [show n - (n - 2) + 1 = 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  rw [h]
  have hc2 : (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    have := Nat.choose_two_right n
    have hmul : 2 * n.choose 2 = n * (n - 1) := by
      rw [this, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hq : (2 : ℚ) * (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
      have := congrArg (fun m : ℕ => (m : ℚ)) hmul
      push_cast at this
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
    linarith
  have hc1 : ((n - 1).choose 1 : ℚ) = (n : ℚ) - 1 := by
    simp [Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ n)]
  simp only [Nat.sub_zero, show n - (n - 2) = 2 by omega, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, one_mul, hc2, hc1]

lemma taylor1_coeff_d3 (Q : Polynomial ℚ) (n : ℕ) (hn : 3 ≤ n) (hd : Q.natDegree ≤ n) :
    (taylor 1 Q).coeff (n - 3) =
      ((n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6) * Q.coeff n +
      (((n : ℚ) - 1) * ((n : ℚ) - 2) / 2) * Q.coeff (n - 1) +
      ((n : ℚ) - 2) * Q.coeff (n - 2) + Q.coeff (n - 3) := by
  have h := taylor1_coeff_top Q n (n - 3) hd (by omega)
  rw [show n - (n - 3) + 1 = 4 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [h]
  have hc3 : (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
    have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.choose_succ_right_eq n 2
      have h2 := Nat.choose_two_right n
      have h3 : 2 * n.choose 2 = n * (n - 1) := by
        rw [h2, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
      calc 6 * n.choose 3 = 2 * (n.choose (2 + 1) * (2 + 1)) := by ring
        _ = 2 * (n.choose 2 * (n - 2)) := by rw [h1]
        _ = (2 * n.choose 2) * (n - 2) := by ring
        _ = n * (n - 1) * (n - 2) := by rw [h3]
    have hq : (6 : ℚ) * (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
      have := congrArg (fun m : ℕ => (m : ℚ)) hnat
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at this
      push_cast at this
      exact this
    linarith
  have hc2 : ((n - 1).choose 2 : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 := by
    have h2 := Nat.choose_two_right (n - 1)
    have hmul : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
      rw [h2, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd, Nat.sub_sub]
    have hq : (2 : ℚ) * ((n - 1).choose 2 : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
      have := congrArg (fun m : ℕ => (m : ℚ)) hmul
      push_cast at this
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at this
      push_cast at this
      exact this
    linarith
  have hc1 : ((n - 2).choose 1 : ℚ) = (n : ℚ) - 2 := by
    simp [Nat.choose_one_right, Nat.cast_sub (by omega : 2 ≤ n)]
  simp only [Nat.sub_zero, show n - (n - 3) = 3 by omega, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, one_mul, hc3, hc2, hc1]

lemma taylor1_coeff_succ (Q : Polynomial ℚ) (n : ℕ) (hd : Q.natDegree ≤ n) :
    (taylor 1 Q).coeff (n + 1) = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)

lemma lift_coeffs_top4 (Q : Polynomial ℚ) (n : ℕ) (hd : Q.natDegree ≤ n) :
    ((X + C (n : ℚ)) * taylor 1 Q).coeff (n + 1) = Q.coeff n ∧
    (1 ≤ n → ((X + C (n : ℚ)) * taylor 1 Q).coeff n = 2 * (n : ℚ) * Q.coeff n + Q.coeff (n - 1)) ∧
    (2 ≤ n → ((X + C (n : ℚ)) * taylor 1 Q).coeff (n - 1) =
      ((n : ℚ)^2 + (n : ℚ) * ((n : ℚ) - 1) / 2) * Q.coeff n +
      (2 * (n : ℚ) - 1) * Q.coeff (n - 1) + Q.coeff (n - 2)) ∧
    (3 ≤ n → ((X + C (n : ℚ)) * taylor 1 Q).coeff (n - 2) =
      ((n : ℚ)^2 * ((n : ℚ) - 1) / 2 + (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6) * Q.coeff n +
      ((n : ℚ) * ((n : ℚ) - 1) + ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2) * Q.coeff (n - 1) +
      (2 * (n : ℚ) - 2) * Q.coeff (n - 2) + Q.coeff (n - 3)) := by
  have hexp : ∀ i : ℕ, ((X + C (n : ℚ)) * taylor 1 Q).coeff i =
      (if i = 0 then 0 else (taylor 1 Q).coeff (i - 1)) + (n : ℚ) * (taylor 1 Q).coeff i := by
    intro i
    rw [add_mul, coeff_add, coeff_C_mul]
    cases i <;> simp [coeff_X_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hexp (n + 1)]; simp [taylor1_coeff_succ Q n hd, taylor1_coeff_d0 Q n hd]
  · intro hn
    rw [hexp n, if_neg (by omega), taylor1_coeff_d1 Q n hn hd, taylor1_coeff_d0 Q n hd]
    ring
  · intro hn
    rw [hexp (n - 1), if_neg (by omega), show n - 1 - 1 = n - 2 by omega,
      taylor1_coeff_d2 Q n hn hd, taylor1_coeff_d1 Q n (by omega) hd]
    ring
  · intro hn
    rw [hexp (n - 2), if_neg (by omega), show n - 2 - 1 = n - 3 by omega,
      taylor1_coeff_d3 Q n hn hd, taylor1_coeff_d2 Q n (by omega) hd]
    ring

lemma base_eval_zero (P : ℕ → ℕ → Polynomial ℚ)
    (hP0 : P 0 0 = 1)
    (hPb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n)) :
    ∀ k : ℕ, 1 ≤ k → (P 0 k).eval 0 = 0 := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have he := congrArg (eval (-1 : ℚ)) (hPb 0)
    simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, taylor_apply, eval_comp, hP0] at he
    have h1 : (-1 : ℚ) + 1 = 0 := by norm_num
    rw [h1] at he; norm_num at he; exact he
  | succ m ih =>
    have he := congrArg (eval (-1 : ℚ)) (hPb (m + 1))
    simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, taylor_apply, eval_comp] at he
    have h1 : (-1 : ℚ) + 1 = 0 := by norm_num
    rw [h1] at he
    have he' : ((m : ℚ) + 2) * (P 0 (m + 2)).eval 0 = ((m : ℚ) + 1) * (P 0 (m + 1)).eval 0 := by
      push_cast at he; linarith
    rw [ih (by omega), mul_zero] at he'
    exact (mul_eq_zero.mp he').resolve_left (by positivity)

lemma top4_base (P : ℕ → ℕ → Polynomial ℚ)
    (hP0 : P 0 0 = 1)
    (hPb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n))
    (hdegP : ∀ k : ℕ, (P 0 k).natDegree ≤ k) :
    ∀ k : ℕ,
      let sc := (1 : ℚ) / ((2 : ℚ)^k * (k.factorial : ℚ))
      let kv : ℚ := k
      (P 0 k).coeff k = sc ∧
      (1 ≤ k → (P 0 k).coeff (k - 1) = sc * (5 / 6 * kv * (kv - 1))) ∧
      (2 ≤ k → (P 0 k).coeff (k - 2) = sc * (1 / 72 * kv * (kv - 1) * (kv - 2) * (25 * kv - 3))) ∧
      (3 ≤ k → (P 0 k).coeff (k - 3) = sc *
        (1 / 6480 * kv * (kv - 1) * (kv - 2) * (kv - 3) * (625 * kv^2 - 225 * kv - 64))) := by
  have hzero := base_eval_zero P hP0 hPb
  intro k
  induction k with
  | zero =>
    simp [hP0]
  | succ n ih =>
    obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
    have hdn : (P 0 n).natDegree ≤ n := hdegP n
    have hd1 : (P 0 (n+1)).natDegree ≤ n+1 := hdegP (n+1)
    have hrec := hPb n
    have hcoeff : ∀ i : ℕ,
        (if i = 0 then 0 else (taylor 1 (P 0 (n+1))).coeff (i - 1)) +
          ((n : ℚ) + 2) * (taylor 1 (P 0 (n+1))).coeff i -
        (if i = 0 then 0 else (P 0 (n+1)).coeff (i - 1)) - (P 0 (n+1)).coeff i =
        (if i = 0 then 0 else (taylor 1 (P 0 n)).coeff (i - 1)) +
          ((n : ℚ) + 1) * (taylor 1 (P 0 n)).coeff i := by
      intro i
      have hi := congrArg (fun Q : Polynomial ℚ => Q.coeff i) hrec
      simp only [add_mul, coeff_add, coeff_C_mul, one_mul] at hi
      cases i <;> simp [coeff_X_mul] at hi ⊢ <;> linarith
    have hsc_rel : (1 : ℚ) / ((2 : ℚ)^n * (n.factorial : ℚ)) =
        2 * ((n : ℚ) + 1) * ((1 : ℚ) / ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ))) := by
      rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp
    have hc0 : (P 0 (n+1)).coeff (n+1) = 1 / ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ)) := by
      have hi := hcoeff (n + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        taylor1_coeff_succ (P 0 n) n hdn] at hi
      have ht1 := taylor1_coeff_d1 (P 0 (n+1)) (n+1) (by omega) hd1
      simp only [Nat.add_sub_cancel] at ht1
      rw [ht1, taylor1_coeff_d0 (P 0 (n+1)) (n+1) hd1, taylor1_coeff_d0 (P 0 n) n hdn] at hi
      have hpos : (0 : ℚ) < 2 * ((n : ℚ) + 1) := by positivity
      have heq : 2 * ((n : ℚ) + 1) * (P 0 (n+1)).coeff (n+1) = (P 0 n).coeff n := by
        push_cast at hi; linarith
      rw [ih0, hsc_rel] at heq
      exact mul_left_cancel₀ hpos.ne' heq
    refine ⟨hc0, ?_, ?_, ?_⟩
    · intro _
      simp only [Nat.add_sub_cancel]
      by_cases hn : n = 0
      · subst hn
        have hi := hcoeff 0
        simp only [↓reduceIte, sub_zero] at hi
        have ht0 : (taylor 1 (P 0 1)).coeff 0 = (P 0 1).coeff 1 + (P 0 1).coeff 0 := by
          have := taylor1_coeff_d1 (P 0 1) 1 le_rfl hd1
          simpa [add_comm] using this
        rw [ht0, taylor1_coeff_d0 (P 0 0) 0 hdn, hP0, coeff_one_zero] at hi
        push_cast at hi hc0 ⊢
        linarith
      · have hn1 : 1 ≤ n := by omega
        have hi := hcoeff n
        have ht1 := taylor1_coeff_d1 (P 0 (n+1)) (n+1) (by omega) hd1
        have ht2 := taylor1_coeff_d2 (P 0 (n+1)) (n+1) (by omega) hd1
        simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at ht1 ht2
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          ht1, ht2, taylor1_coeff_d0 (P 0 n) n hdn,
          taylor1_coeff_d1 (P 0 n) n hn1 hdn] at hi
        rw [hc0, ih0, ih1 hn1, hsc_rel] at hi
        have hpos : (0 : ℚ) < 2 * (n : ℚ) + 1 := by positivity
        have : (2 * (n : ℚ) + 1) * (P 0 (n+1)).coeff n =
            (2 * (n : ℚ) + 1) * ((1 : ℚ) / ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ)) *
              (5 / 6 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1))) := by
          push_cast at hi ⊢; linarith
        exact mul_left_cancel₀ hpos.ne' this
    · intro hn2
      rw [show n + 1 - 2 = n - 1 by omega]
      by_cases hn : n = 1
      · subst hn
        have hi := hcoeff 0
        simp only [↓reduceIte, sub_zero] at hi
        have hd2' := hdegP 2
        have ht0 : (taylor 1 (P 0 2)).coeff 0 = (P 0 2).coeff 2 + (P 0 2).coeff 1 + (P 0 2).coeff 0 := by
          have := taylor1_coeff_d2 (P 0 2) 2 (by omega) hd2'
          norm_num at this ⊢; linarith
        have ht1 : (taylor 1 (P 0 1)).coeff 0 = (P 0 1).coeff 1 + (P 0 1).coeff 0 := by
          have := taylor1_coeff_d1 (P 0 1) 1 le_rfl hdn
          norm_num at this ⊢; linarith
        have h10 : (P 0 1).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hzero 1 le_rfl
        have h11 : (P 0 1).coeff 1 = 1 / 2 := by rw [ih0]; norm_num
        have h22 : (P 0 2).coeff 2 = 1 / 8 := by rw [hc0]; norm_num
        have h21 : (P 0 2).coeff 1 = 5 / 24 := by
          have hi1 := hcoeff 1
          have h2d2 := taylor1_coeff_d2 (P 0 2) 2 (by omega) hd2'
          have h2d1 := taylor1_coeff_d1 (P 0 2) 2 (by omega) hd2'
          have h1d1 := taylor1_coeff_d1 (P 0 1) 1 le_rfl hdn
          rw [if_neg one_ne_zero, if_neg one_ne_zero, if_neg one_ne_zero,
            h2d2, h2d1, h1d1, taylor1_coeff_d0 (P 0 1) 1 hdn] at hi1
          norm_num [h10, h11, h22] at hi1; linarith
        rw [ht0, ht1] at hi
        norm_num [h10, h11, h22, h21] at hi ⊢; linarith
      · have hn2' : 2 ≤ n := by omega
        have hi := hcoeff (n - 1)
        have ht2 := taylor1_coeff_d2 (P 0 (n+1)) (n+1) (by omega) hd1
        have ht3 := taylor1_coeff_d3 (P 0 (n+1)) (n+1) (by omega) hd1
        simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega,
          show n + 1 - 3 = n - 2 by omega] at ht2 ht3
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show n - 1 - 1 = n - 2 by omega,
          ht2, ht3, taylor1_coeff_d1 (P 0 n) n (by omega) hdn,
          taylor1_coeff_d2 (P 0 n) n hn2' hdn] at hi
        have hc1 : (P 0 (n+1)).coeff n =
            (1 : ℚ) / ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ)) *
              (5 / 6 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1)) := by
          have hthis := hcoeff n
          have ht1' := taylor1_coeff_d1 (P 0 (n+1)) (n+1) (by omega) hd1
          simp only [Nat.add_sub_cancel] at ht1'
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            ht1', ht2, taylor1_coeff_d0 (P 0 n) n hdn,
            taylor1_coeff_d1 (P 0 n) n (by omega) hdn] at hthis
          rw [hc0, ih0, ih1 (by omega), hsc_rel] at hthis
          have hpos : (0 : ℚ) < 2 * (n : ℚ) + 1 := by positivity
          apply mul_left_cancel₀ hpos.ne'
          push_cast at hthis ⊢; linarith
        rw [hc0, hc1, ih0, ih1 (by omega), ih2 hn2', hsc_rel] at hi
        have hpos : (0 : ℚ) < 2 * (n : ℚ) := by positivity
        have : (2 * (n : ℚ)) * (P 0 (n+1)).coeff (n - 1) =
            (2 * (n : ℚ)) * ((1 : ℚ) / ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ)) *
              (1 / 72 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) *
                (((n + 1 : ℕ) : ℚ) - 2) * (25 * ((n + 1 : ℕ) : ℚ) - 3))) := by
          push_cast at hi ⊢; linarith
        exact mul_left_cancel₀ hpos.ne' this
    · intro hn3
      rw [show n + 1 - 3 = n - 2 by omega]
      by_cases hn : n = 2
      · subst hn
        have h30 : (P 0 3).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hzero 3 (by omega)
        norm_num [h30]
      · have hn3' : 3 ≤ n := by omega
        have hi := hcoeff (n - 2)
        have hpos : (0 : ℚ) < 2 * (n : ℚ) - 1 := by
          have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn3'
          linarith
        have htd4 : (taylor 1 (P 0 (n+1))).coeff (n - 3) =
            ((n + 1 : ℕ).choose 4 : ℚ) * (P 0 (n+1)).coeff (n+1) +
            (n.choose 3 : ℚ) * (P 0 (n+1)).coeff n +
            ((n - 1).choose 2 : ℚ) * (P 0 (n+1)).coeff (n - 1) +
            ((n - 2).choose 1 : ℚ) * (P 0 (n+1)).coeff (n - 2) +
            (P 0 (n+1)).coeff (n - 3) := by
          have h := taylor1_coeff_top (P 0 (n+1)) (n+1) (n - 3) hd1 (by omega)
          rw [show n + 1 - (n - 3) + 1 = 5 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
          rw [h]
          simp only [Nat.sub_zero, Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega,
            show n + 1 - 3 = n - 2 by omega, show n + 1 - 4 = n - 3 by omega,
            show n + 1 - (n - 3) = 4 by omega, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
        have hch4 : ((n + 1).choose 4 : ℚ) =
            ((n : ℚ) + 1) * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 24 := by
          have h1 := Nat.choose_succ_right_eq (n + 1) 3
          have h2 := Nat.choose_succ_right_eq (n + 1) 2
          have h3 := Nat.choose_two_right (n + 1)
          have h4 : 2 * (n + 1).choose 2 = (n + 1) * n := by
            rw [h3, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd, Nat.add_sub_cancel]
          have h5 : 6 * (n + 1).choose 3 = (n + 1) * n * (n - 1) := by
            calc 6 * (n + 1).choose 3 = 2 * ((n + 1).choose (2 + 1) * (2 + 1)) := by ring
              _ = 2 * ((n + 1).choose 2 * (n + 1 - 2)) := by rw [h2]
              _ = (2 * (n + 1).choose 2) * (n - 1) := by
                rw [show n + 1 - 2 = n - 1 by omega]; ring
              _ = (n + 1) * n * (n - 1) := by rw [h4]
          have hnat : 24 * (n + 1).choose 4 = (n + 1) * n * (n - 1) * (n - 2) := by
            calc 24 * (n + 1).choose 4 = 6 * ((n + 1).choose (3 + 1) * (3 + 1)) := by ring
              _ = 6 * ((n + 1).choose 3 * (n + 1 - 3)) := by rw [h1]
              _ = (6 * (n + 1).choose 3) * (n - 2) := by
                rw [show n + 1 - 3 = n - 2 by omega]; ring
              _ = (n + 1) * n * (n - 1) * (n - 2) := by rw [h5]
          have hq := congrArg (fun m : ℕ => (m : ℚ)) hnat
          push_cast at hq
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hq
          push_cast at hq; linarith
        have hch3 : (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
          have h1 := Nat.choose_succ_right_eq n 2
          have h2 := Nat.choose_two_right n
          have h3 : 2 * n.choose 2 = n * (n - 1) := by
            rw [h2, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
          have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
            calc 6 * n.choose 3 = 2 * (n.choose (2 + 1) * (2 + 1)) := by ring
              _ = 2 * (n.choose 2 * (n - 2)) := by rw [h1]
              _ = (2 * n.choose 2) * (n - 2) := by ring
              _ = n * (n - 1) * (n - 2) := by rw [h3]
          have hq := congrArg (fun m : ℕ => (m : ℚ)) hnat
          push_cast at hq
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hq
          push_cast at hq; linarith
        have hch2 : ((n - 1).choose 2 : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2 := by
          have h2 := Nat.choose_two_right (n - 1)
          have h3 : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
            rw [h2, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd, Nat.sub_sub]
          have hq := congrArg (fun m : ℕ => (m : ℚ)) h3
          push_cast at hq
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hq
          push_cast at hq; linarith
        have hch1 : ((n - 2).choose 1 : ℚ) = (n : ℚ) - 2 := by
          simp [Nat.choose_one_right, Nat.cast_sub (by omega : 2 ≤ n)]
        have ht3 := taylor1_coeff_d3 (P 0 (n+1)) (n+1) (by omega) hd1
        have ht2 := taylor1_coeff_d2 (P 0 (n+1)) (n+1) (by omega) hd1
        have ht1 := taylor1_coeff_d1 (P 0 (n+1)) (n+1) (by omega) hd1
        simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega,
          show n + 1 - 3 = n - 2 by omega] at ht1 ht2 ht3
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          show n - 2 - 1 = n - 3 by omega, htd4, hch4, hch3, hch2, hch1,
          ht3, taylor1_coeff_d2 (P 0 n) n (by omega) hdn,
          taylor1_coeff_d3 (P 0 n) n hn3' hdn] at hi
        have hc1 : (P 0 (n+1)).coeff n =
            (1 : ℚ) / ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ)) *
              (5 / 6 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1)) := by
          have hthis := hcoeff n
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            ht1, ht2, taylor1_coeff_d0 (P 0 n) n hdn,
            taylor1_coeff_d1 (P 0 n) n (by omega) hdn] at hthis
          rw [hc0, ih0, ih1 (by omega), hsc_rel] at hthis
          apply mul_left_cancel₀ (show (2 * (n : ℚ) + 1) ≠ 0 by positivity)
          push_cast at hthis ⊢; linarith
        have hc2 : (P 0 (n+1)).coeff (n - 1) =
            (1 : ℚ) / ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ)) *
              (1 / 72 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) *
                (((n + 1 : ℕ) : ℚ) - 2) * (25 * ((n + 1 : ℕ) : ℚ) - 3)) := by
          have hthis := hcoeff (n - 1)
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show n - 1 - 1 = n - 2 by omega,
            ht2, ht3, taylor1_coeff_d1 (P 0 n) n (by omega) hdn,
            taylor1_coeff_d2 (P 0 n) n (by omega) hdn] at hthis
          rw [hc0, hc1, ih0, ih1 (by omega), ih2 (by omega), hsc_rel] at hthis
          apply mul_left_cancel₀ (show (2 * (n : ℚ)) ≠ 0 by positivity)
          push_cast at hthis ⊢; linarith
        rw [hc0, hc1, hc2, ih0, ih1 (by omega), ih2 (by omega), ih3 hn3', hsc_rel] at hi
        apply mul_left_cancel₀ hpos.ne'
        push_cast at hi ⊢; linarith

lemma top4_formula (P : ℕ → ℕ → Polynomial ℚ)
    (hP0 : P 0 0 = 1)
    (hPb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n))
    (hPl : ∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n)) :
    ∀ j k : ℕ, 2 * j ≤ k →
      let sc := ((k.choose j : ℚ) - (if j = 0 then 0 else (k.choose (j - 1) : ℚ))) /
        ((2 : ℚ)^k * (k.factorial : ℚ))
      let kv : ℚ := k
      let jv : ℚ := j
      (P j k).natDegree ≤ k ∧
      (P j k).coeff k = sc ∧
      (1 ≤ k → (P j k).coeff (k - 1) = sc * (5 / 6 * kv * (kv - 1) + 2 / 3 * jv * (kv + 1 - jv))) ∧
      (2 ≤ k → (P j k).coeff (k - 2) = sc *
        (1 / 72 * kv * (kv - 1) * (kv - 2) * (25 * kv - 3) +
         1 / 9 * (5 * kv^2 - 7 * kv + 12) * jv * (kv + 1 - jv) +
         2 / 9 * jv * (jv - 1) * (kv + 1 - jv) * (kv - jv))) ∧
      (3 ≤ k → (P j k).coeff (k - 3) = sc *
        (1 / 6480 * kv * (kv - 1) * (kv - 2) * (kv - 3) * (625 * kv^2 - 225 * kv - 64) +
         1 / 540 * (kv - 2) * (125 * kv^3 - 240 * kv^2 + 571 * kv - 48) * jv * (kv + 1 - jv) +
         1 / 135 * (25 * kv^2 - 45 * kv + 92) * jv * (jv - 1) * (kv + 1 - jv) * (kv - jv) +
         4 / 81 * jv * (jv - 1) * (jv - 2) * (kv + 1 - jv) * (kv - jv) * (kv - 1 - jv))) := by
  obtain ⟨P₀, h0, h0b, h0l, hdeg, _⟩ := triangle
  have huniq : ∀ j k : ℕ, 2 * j ≤ k → P j k = P₀ j k :=
    unique_triangle P P₀ hP0 h0 hPb h0b hPl h0l
  have hdegP : ∀ j k : ℕ, 2 * j ≤ k → (P j k).natDegree ≤ k := fun j k hjk => by
    rw [huniq j k hjk]; exact hdeg j k hjk
  have hzero := base_eval_zero P hP0 hPb
  have hbase := top4_base P hP0 hPb (fun k => hdegP 0 k (by omega))
  -- Inductive step on j using the pure polynomial lowering identity
  intro j
  induction j with
  | zero =>
    intro k _
    refine ⟨hdegP 0 k (by omega), ?_⟩
    simpa using hbase k
  | succ j ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ n =>
      have hd_prev1 := hdegP j (n+1) (by omega)
      have hd_prev0 := hdegP j n (by omega)
      have hd_curr := hdegP (j+1) (n+1) hk
      obtain ⟨_, p00, p01, p02, p03⟩ := ih n (by omega)
      obtain ⟨_, p10, p11, p12, p13⟩ := ih (n+1) (by omega)
      have hlow := hPl n j hk
      have hlift := lift_coeffs_top4 (P j n) n hd_prev0
      have hcoeff : ∀ i : ℕ,
          ((n : ℚ) + 2 - j) * (P j (n+1)).coeff i + ((j : ℚ) + 1) * (P (j+1) (n+1)).coeff i =
          ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff i := fun i => by
        have hi := congrArg (fun Q : Polynomial ℚ => Q.coeff i) hlow
        rw [coeff_add, coeff_C_mul, coeff_C_mul] at hi
        exact hi
      set b0 : ℚ := (n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ))
      set b1 : ℚ := ((n + 1).choose j : ℚ) - (if j = 0 then 0 else ((n + 1).choose (j - 1) : ℚ))
      set b2 : ℚ := ((n + 1).choose (j + 1) : ℚ) - ((n + 1).choose j : ℚ)
      set den : ℚ := (2 : ℚ)^(n+1) * ((n+1).factorial : ℚ)
      have hden_pos : 0 < den := by positivity
      have hb0_pos : 0 < b0 := ballot_pos n j (by omega)
      have hnd_pos : 0 < ((n + 1 - 2 * j : ℕ) : ℚ) := by
        exact_mod_cast (show 0 < n + 1 - 2 * j by omega)
      have hnd_sub : ((n + 1 - 2 * j : ℕ) : ℚ) = (n : ℚ) + 1 - 2 * (j : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hnd_sub1 : ((n + 2 - 2 * j : ℕ) : ℚ) = (n : ℚ) + 2 - 2 * (j : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hnd_sub2 : ((n - 2 * j : ℕ) : ℚ) = (n : ℚ) - 2 * (j : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hBL : ((n + 1 - 2 * j : ℕ) : ℚ) * (((n : ℚ) + 2 - j) * b1) =
          ((n : ℚ) + 1) * ((n + 2 - 2 * j : ℕ) : ℚ) * b0 := ballot_step_left n j hk
      have hBR : ((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) * b2) =
          ((n : ℚ) + 1) * ((n - 2 * j : ℕ) : ℚ) * b0 := ballot_step_right n j hk
      have hsc_n : b0 / ((2 : ℚ)^n * (n.factorial : ℚ)) = 2 * ((n : ℚ) + 1) * (b0 / den) := by
        dsimp only [den]; rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp
      have hj1_pos : (0 : ℚ) < (j : ℚ) + 1 := by positivity
      -- Helper to close each d = 0, 1, 2, 3 from the pure polynomial identity
      have hstep_cancel : ∀ (lhs_val rhs_val : ℚ),
          ((n : ℚ) + 2 - j) * (b1 / den) * 0 = 0 →
          ∀ (pL pR target : ℚ),
          ((n : ℚ) + 2 - j) * (b1 / den * pL) + ((j : ℚ) + 1) * lhs_val =
            2 * ((n : ℚ) + 1) * (b0 / den) * pR →
          ((n : ℚ) + 2 - 2 * (j : ℚ)) * pL + ((n : ℚ) - 2 * (j : ℚ)) * target =
            2 * ((n : ℚ) + 1 - 2 * (j : ℚ)) * pR →
          lhs_val = b2 / den * target := by
        intro lv rv _ pL pR tgt heq hid
        have h1 : ((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) * lv) =
            ((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) * (b2 / den * tgt)) := by
          have hL' : ((n + 1 - 2 * j : ℕ) : ℚ) * (((n : ℚ) + 2 - j) * (b1 / den * pL)) =
              ((n : ℚ) + 1) * ((n + 2 - 2 * j : ℕ) : ℚ) * (b0 / den) * pL := by
            calc ((n + 1 - 2 * j : ℕ) : ℚ) * (((n : ℚ) + 2 - j) * (b1 / den * pL))
                = (((n + 1 - 2 * j : ℕ) : ℚ) * (((n : ℚ) + 2 - j) * b1)) * (pL / den) := by ring
              _ = (((n : ℚ) + 1) * ((n + 2 - 2 * j : ℕ) : ℚ) * b0) * (pL / den) := by rw [hBL]
              _ = ((n : ℚ) + 1) * ((n + 2 - 2 * j : ℕ) : ℚ) * (b0 / den) * pL := by ring
          have hR' : ((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) * (b2 / den * tgt)) =
              ((n : ℚ) + 1) * ((n - 2 * j : ℕ) : ℚ) * (b0 / den) * tgt := by
            calc ((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) * (b2 / den * tgt))
                = (((n + 1 - 2 * j : ℕ) : ℚ) * (((j : ℚ) + 1) * b2)) * (tgt / den) := by ring
              _ = (((n : ℚ) + 1) * ((n - 2 * j : ℕ) : ℚ) * b0) * (tgt / den) := by rw [hBR]
              _ = ((n : ℚ) + 1) * ((n - 2 * j : ℕ) : ℚ) * (b0 / den) * tgt := by ring
          rw [hR']
          have hm := congrArg (fun x => ((n + 1 - 2 * j : ℕ) : ℚ) * x) heq
          rw [mul_add, hL'] at hm
          rw [hnd_sub, hnd_sub1] at hm
          rw [hnd_sub, hnd_sub2]
          have hid' := congrArg (fun x => ((n : ℚ) + 1) * (b0 / den) * x) hid
          linarith
        exact mul_left_cancel₀ hj1_pos.ne' (mul_left_cancel₀ hnd_pos.ne' h1)
      refine ⟨hd_curr, ?_, ?_, ?_, ?_⟩
      · have hci := hcoeff (n + 1)
        rw [hlift.1, p10, p00, hsc_n] at hci
        have hs := hstep_cancel ((P (j+1) (n+1)).coeff (n+1)) 0 (by ring) 1 1 1 (by linarith) (by ring)
        simpa [b2, den] using hs
      · intro _
        simp only [Nat.add_sub_cancel]
        by_cases hn0 : n = 0
        · omega
        · have hn1 : 1 ≤ n := by omega
          have hci := hcoeff n
          have p11' := p11 (by omega); simp only [Nat.add_sub_cancel] at p11'
          rw [hlift.2.1 hn1, p11', p00, p01 hn1, hsc_n] at hci
          have hs := hstep_cancel ((P (j+1) (n+1)).coeff n) 0 (by ring)
            (5 / 6 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) + 2 / 3 * (j : ℚ) * (((n + 1 : ℕ) : ℚ) + 1 - (j : ℚ)))
            (2 * (n : ℚ) * 1 + (5 / 6 * (n : ℚ) * ((n : ℚ) - 1) + 2 / 3 * (j : ℚ) * ((n : ℚ) + 1 - (j : ℚ))))
            (5 / 6 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) + 2 / 3 * ((j + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) + 1 - ((j + 1 : ℕ) : ℚ)))
            (by push_cast at hci ⊢; linarith)
            (by push_cast; ring)
          simpa [b2, den] using hs
      · intro hn2
        rw [show n + 1 - 2 = n - 1 by omega]
        by_cases hn1 : n = 1
        · subst hn1
          have hj0 : j = 0 := by omega
          subst hj0
          have hc := hcoeff 0
          have h02z : (P 0 2).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hzero 2 (by omega)
          have h01z : (P 0 1).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hzero 1 le_rfl
          have ht1 : ((X + C ((1 : ℕ) : ℚ)) * taylor 1 (P 0 1)).coeff 0 = (P 0 1).coeff 1 + (P 0 1).coeff 0 := by
            rw [add_mul, coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul]
            have := taylor1_coeff_d1 (P 0 1) 1 le_rfl hd_prev0
            norm_num at this ⊢; linarith
          rw [h02z, ht1, h01z] at hc
          rw [show (1 : ℕ) - 1 = 0 from rfl]
          norm_num [b0, b2, den, p00] at hc ⊢
          linarith
        · have hn2' : 2 ≤ n := by omega
          have hci := hcoeff (n - 1)
          have p12' := p12 (by omega); rw [show n + 1 - 2 = n - 1 by omega] at p12'
          rw [hlift.2.2.1 hn2', p12', p00, p01 (by omega), p02 hn2', hsc_n] at hci
          have hs := hstep_cancel ((P (j+1) (n+1)).coeff (n - 1)) 0 (by ring)
            (1 / 72 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) * (((n + 1 : ℕ) : ℚ) - 2) * (25 * ((n + 1 : ℕ) : ℚ) - 3) +
             1 / 9 * (5 * ((n + 1 : ℕ) : ℚ)^2 - 7 * ((n + 1 : ℕ) : ℚ) + 12) * (j : ℚ) * (((n + 1 : ℕ) : ℚ) + 1 - (j : ℚ)) +
             2 / 9 * (j : ℚ) * ((j : ℚ) - 1) * (((n + 1 : ℕ) : ℚ) + 1 - (j : ℚ)) * (((n + 1 : ℕ) : ℚ) - (j : ℚ)))
            (((n : ℚ)^2 + (n : ℚ) * ((n : ℚ) - 1) / 2) * 1 +
             (2 * (n : ℚ) - 1) * (5 / 6 * (n : ℚ) * ((n : ℚ) - 1) + 2 / 3 * (j : ℚ) * ((n : ℚ) + 1 - (j : ℚ))) +
             (1 / 72 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (25 * (n : ℚ) - 3) +
              1 / 9 * (5 * (n : ℚ)^2 - 7 * (n : ℚ) + 12) * (j : ℚ) * ((n : ℚ) + 1 - (j : ℚ)) +
              2 / 9 * (j : ℚ) * ((j : ℚ) - 1) * ((n : ℚ) + 1 - (j : ℚ)) * ((n : ℚ) - (j : ℚ))))
            (1 / 72 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) * (((n + 1 : ℕ) : ℚ) - 2) * (25 * ((n + 1 : ℕ) : ℚ) - 3) +
             1 / 9 * (5 * ((n + 1 : ℕ) : ℚ)^2 - 7 * ((n + 1 : ℕ) : ℚ) + 12) * ((j + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) + 1 - ((j + 1 : ℕ) : ℚ)) +
             2 / 9 * ((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) - 1) * (((n + 1 : ℕ) : ℚ) + 1 - ((j + 1 : ℕ) : ℚ)) * (((n + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)))
            (by push_cast at hci ⊢; linarith)
            (by push_cast; ring)
          simpa [b2, den] using hs
      · intro hn3
        rw [show n + 1 - 3 = n - 2 by omega]
        by_cases hn2 : n = 2
        · subst hn2
          have hj0 : j = 0 := by omega
          subst hj0
          have hc := hcoeff 0
          have h03z : (P 0 3).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hzero 3 (by omega)
          have h02z : (P 0 2).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hzero 2 (by omega)
          have ht2 : ((X + C ((2 : ℕ) : ℚ)) * taylor 1 (P 0 2)).coeff 0 =
              2 * ((P 0 2).coeff 2 + (P 0 2).coeff 1 + (P 0 2).coeff 0) := by
            rw [add_mul, coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul]
            have := taylor1_coeff_d2 (P 0 2) 2 (by omega) hd_prev0
            norm_num at this ⊢; linarith
          rw [h03z, ht2, h02z] at hc
          rw [show (2 : ℕ) - 2 = 0 from rfl]
          norm_num [b0, b2, den, p00, p01 (by omega)] at hc ⊢
          linarith
        · have hn3' : 3 ≤ n := by omega
          have hci := hcoeff (n - 2)
          have p13' := p13 (by omega); rw [show n + 1 - 3 = n - 2 by omega] at p13'
          rw [hlift.2.2.2 hn3', p13',
            p00, p01 (by omega), p02 (by omega), p03 hn3', hsc_n] at hci
          have hs := hstep_cancel ((P (j+1) (n+1)).coeff (n - 2)) 0 (by ring)
            (1 / 6480 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) * (((n + 1 : ℕ) : ℚ) - 2) * (((n + 1 : ℕ) : ℚ) - 3) * (625 * ((n + 1 : ℕ) : ℚ)^2 - 225 * ((n + 1 : ℕ) : ℚ) - 64) +
             1 / 540 * (((n + 1 : ℕ) : ℚ) - 2) * (125 * ((n + 1 : ℕ) : ℚ)^3 - 240 * ((n + 1 : ℕ) : ℚ)^2 + 571 * ((n + 1 : ℕ) : ℚ) - 48) * (j : ℚ) * (((n + 1 : ℕ) : ℚ) + 1 - (j : ℚ)) +
             1 / 135 * (25 * ((n + 1 : ℕ) : ℚ)^2 - 45 * ((n + 1 : ℕ) : ℚ) + 92) * (j : ℚ) * ((j : ℚ) - 1) * (((n + 1 : ℕ) : ℚ) + 1 - (j : ℚ)) * (((n + 1 : ℕ) : ℚ) - (j : ℚ)) +
             4 / 81 * (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) * (((n + 1 : ℕ) : ℚ) + 1 - (j : ℚ)) * (((n + 1 : ℕ) : ℚ) - (j : ℚ)) * (((n + 1 : ℕ) : ℚ) - 1 - (j : ℚ)))
            (((n : ℚ)^2 * ((n : ℚ) - 1) / 2 + (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6) * 1 +
             ((n : ℚ) * ((n : ℚ) - 1) + ((n : ℚ) - 1) * ((n : ℚ) - 2) / 2) * (5 / 6 * (n : ℚ) * ((n : ℚ) - 1) + 2 / 3 * (j : ℚ) * ((n : ℚ) + 1 - (j : ℚ))) +
             (2 * (n : ℚ) - 2) * (1 / 72 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (25 * (n : ℚ) - 3) +
              1 / 9 * (5 * (n : ℚ)^2 - 7 * (n : ℚ) + 12) * (j : ℚ) * ((n : ℚ) + 1 - (j : ℚ)) +
              2 / 9 * (j : ℚ) * ((j : ℚ) - 1) * ((n : ℚ) + 1 - (j : ℚ)) * ((n : ℚ) - (j : ℚ))) +
             (1 / 6480 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) * (625 * (n : ℚ)^2 - 225 * (n : ℚ) - 64) +
              1 / 540 * ((n : ℚ) - 2) * (125 * (n : ℚ)^3 - 240 * (n : ℚ)^2 + 571 * (n : ℚ) - 48) * (j : ℚ) * ((n : ℚ) + 1 - (j : ℚ)) +
              1 / 135 * (25 * (n : ℚ)^2 - 45 * (n : ℚ) + 92) * (j : ℚ) * ((j : ℚ) - 1) * ((n : ℚ) + 1 - (j : ℚ)) * ((n : ℚ) - (j : ℚ)) +
              4 / 81 * (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) * ((n : ℚ) + 1 - (j : ℚ)) * ((n : ℚ) - (j : ℚ)) * ((n : ℚ) - 1 - (j : ℚ))))
            (1 / 6480 * ((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) * (((n + 1 : ℕ) : ℚ) - 2) * (((n + 1 : ℕ) : ℚ) - 3) * (625 * ((n + 1 : ℕ) : ℚ)^2 - 225 * ((n + 1 : ℕ) : ℚ) - 64) +
             1 / 540 * (((n + 1 : ℕ) : ℚ) - 2) * (125 * ((n + 1 : ℕ) : ℚ)^3 - 240 * ((n + 1 : ℕ) : ℚ)^2 + 571 * ((n + 1 : ℕ) : ℚ) - 48) * ((j + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) + 1 - ((j + 1 : ℕ) : ℚ)) +
             1 / 135 * (25 * ((n + 1 : ℕ) : ℚ)^2 - 45 * ((n + 1 : ℕ) : ℚ) + 92) * ((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) - 1) * (((n + 1 : ℕ) : ℚ) + 1 - ((j + 1 : ℕ) : ℚ)) * (((n + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)) +
             4 / 81 * ((j + 1 : ℕ) : ℚ) * (((j + 1 : ℕ) : ℚ) - 1) * (((j + 1 : ℕ) : ℚ) - 2) * (((n + 1 : ℕ) : ℚ) + 1 - ((j + 1 : ℕ) : ℚ)) * (((n + 1 : ℕ) : ℚ) - ((j + 1 : ℕ) : ℚ)) * (((n + 1 : ℕ) : ℚ) - 1 - ((j + 1 : ℕ) : ℚ)))
            (by push_cast at hci ⊢; linarith)
            (by push_cast; ring)
          simpa [b2, den] using hs

/-! ### Part 3: Unconditional positivity and boundary Hankel inequalities r = n-1, r = n-2 -/

lemma poly_d_pos (k j : ℕ) (hk : 4 ≤ k) (hj : 1 ≤ j) (hjk : 2 * j ≤ k) :
    let kv : ℚ := k
    let jv : ℚ := j
    0 < 5 / 6 * kv * (kv - 1) + 2 / 3 * jv * (kv + 1 - jv) ∧
    0 < 1 / 72 * kv * (kv - 1) * (kv - 2) * (25 * kv - 3) +
        1 / 9 * (5 * kv^2 - 7 * kv + 12) * jv * (kv + 1 - jv) +
        2 / 9 * jv * (jv - 1) * (kv + 1 - jv) * (kv - jv) ∧
    0 < 1 / 6480 * kv * (kv - 1) * (kv - 2) * (kv - 3) * (625 * kv^2 - 225 * kv - 64) +
        1 / 540 * (kv - 2) * (125 * kv^3 - 240 * kv^2 + 571 * kv - 48) * jv * (kv + 1 - jv) +
        1 / 135 * (25 * kv^2 - 45 * kv + 92) * jv * (jv - 1) * (kv + 1 - jv) * (kv - jv) +
        4 / 81 * jv * (jv - 1) * (jv - 2) * (kv + 1 - jv) * (kv - jv) * (kv - 1 - jv) := by
  have hk4 : (4 : ℚ) ≤ k := by exact_mod_cast hk
  have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have h2j : 2 * (j : ℚ) ≤ k := by exact_mod_cast hjk
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hk2 : (0 : ℚ) < (k : ℚ) - 2 := by linarith
  have hk3 : (0 : ℚ) < (k : ℚ) - 3 := by linarith
  have hkj0 : (0 : ℚ) < (k : ℚ) - j := by linarith
  have hkj1 : (0 : ℚ) < (k : ℚ) + 1 - j := by linarith
  have hkj2 : (0 : ℚ) ≤ (k : ℚ) - 1 - j := by linarith
  have hj1' : (0 : ℚ) ≤ (j : ℚ) - 1 := by linarith
  have hquad1 : (0 : ℚ) < 5 * (k : ℚ)^2 - 7 * k + 12 := by nlinarith
  have hquad2 : (0 : ℚ) < 625 * (k : ℚ)^2 - 225 * k - 64 := by nlinarith
  have hcub : (0 : ℚ) < 125 * (k : ℚ)^3 - 240 * k^2 + 571 * k - 48 := by nlinarith
  have hquad3 : (0 : ℚ) < 25 * (k : ℚ)^2 - 45 * k + 92 := by nlinarith
  have ht3 : (0 : ℚ) ≤ (j : ℚ) * ((j : ℚ) - 1) * ((j : ℚ) - 2) *
      ((k : ℚ) + 1 - j) * ((k : ℚ) - j) * ((k : ℚ) - 1 - j) := by
    by_cases hj2 : j = 1
    · subst hj2; simp
    · have : (2 : ℚ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      have : (0 : ℚ) ≤ (j : ℚ) - 2 := by linarith
      positivity
  refine ⟨by positivity, ?_, ?_⟩
  · have hpos1 : 0 < 1 / 72 * (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * (25 * k - 3) := by
      have : (0 : ℚ) < 25 * (k : ℚ) - 3 := by linarith
      have : (0 : ℚ) < (k : ℚ) - 1 := by linarith
      have : (0 : ℚ) < (k : ℚ) - 2 := by linarith
      positivity
    have hnn2 : 0 ≤ 1 / 9 * (5 * (k : ℚ)^2 - 7 * k + 12) * j * ((k : ℚ) + 1 - j) := by positivity
    have hnn3 : 0 ≤ 2 / 9 * (j : ℚ) * ((j : ℚ) - 1) * ((k : ℚ) + 1 - j) * ((k : ℚ) - j) := by positivity
    linarith
  · have hpos1 : 0 < 1 / 6480 * (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * ((k : ℚ) - 3) *
        (625 * k^2 - 225 * k - 64) := by
      have : (0 : ℚ) < (k : ℚ) - 1 := by linarith
      have : (0 : ℚ) < (k : ℚ) - 2 := by linarith
      have : (0 : ℚ) < (k : ℚ) - 3 := by linarith
      positivity
    have hnn2 : 0 ≤ 1 / 540 * ((k : ℚ) - 2) * (125 * k^3 - 240 * k^2 + 571 * k - 48) *
        j * ((k : ℚ) + 1 - j) := by positivity
    have hnn3 : 0 ≤ 1 / 135 * (25 * (k : ℚ)^2 - 45 * k + 92) * j * ((j : ℚ) - 1) *
        ((k : ℚ) + 1 - j) * ((k : ℚ) - j) := by positivity
    linarith

lemma top4_pos (P : ℕ → ℕ → Polynomial ℚ)
    (hP0 : P 0 0 = 1)
    (hPb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n))
    (hPl : ∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n))
    (n j : ℕ) (hj : 1 ≤ j) (hjk : 2 * (j + 1) ≤ n + 1) :
    0 < (P (j+1) (n+1)).coeff (n+1) ∧
    0 < (P (j+1) (n+1)).coeff n ∧
    0 < (P (j+1) (n+1)).coeff (n - 1) ∧
    0 < (P (j+1) (n+1)).coeff (n - 2) := by
  have ht := top4_formula P hP0 hPb hPl (j+1) (n+1) hjk
  obtain ⟨_, c0, c1, c2, c3⟩ := ht
  have hb : 0 < ((n + 1).choose (j + 1) : ℚ) -
      (if j + 1 = 0 then 0 else ((n + 1).choose (j + 1 - 1) : ℚ)) :=
    ballot_pos (n + 1) (j + 1) hjk
  have hsc : 0 < (((n + 1).choose (j + 1) : ℚ) -
      (if j + 1 = 0 then 0 else ((n + 1).choose (j + 1 - 1) : ℚ))) /
      ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ)) := div_pos hb (by positivity)
  have hp := poly_d_pos (n + 1) (j + 1) (by omega) (by omega) hjk
  refine ⟨by rw [c0]; exact hsc, ?_, ?_, ?_⟩
  · have := c1 (by omega)
    simp only [Nat.add_sub_cancel] at this
    rw [this]; exact mul_pos hsc hp.1
  · have := c2 (by omega)
    rw [show n + 1 - 2 = n - 1 by omega] at this
    rw [this]; exact mul_pos hsc hp.2.1
  · have := c3 (by omega)
    rw [show n + 1 - 3 = n - 2 by omega] at this
    rw [this]; exact mul_pos hsc hp.2.2

lemma top1_pos_poly (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < 60 * x^6 + 1088 * x^5 * y + 3104 * x^5 + 6528 * x^4 * y^2 + 34800 * x^4 * y +
        43632 * x^4 + 17280 * x^3 * y^3 + 138336 * x^3 * y^2 + 349168 * x^3 * y +
        278296 * x^3 + 20736 * x^2 * y^4 + 238464 * x^2 * y^3 + 948624 * x^2 * y^2 +
        1564128 * x^2 * y + 913716 * x^2 + 9216 * x * y^5 + 165888 * x * y^4 +
        999360 * x * y^3 + 2668608 * x * y^2 + 3274992 * x * y + 1510920 * x +
        27648 * y^5 + 311040 * y^4 + 1318464 * y^3 + 2674512 * y^2 + 2620944 * y + 999648 := by
  positivity

lemma top2_pos_poly_jge2 (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x^14 * (187500) +
      x^13 * (7000000 * y + 22335000) +
      x^12 * (115200000 * y^2 + 719306000 * y + 1101057200) +
      x^11 * (1115760000 * y^3 + 10310524000 * y^2 + 31281934000 * y + 31218485168) +
      x^10 * (7131744000 * y^4 + 87223896960 * y^3 + 395122544112 * y^2 + 786613689792 * y + 581216744568) +
      x^9 * (31873213440 * y^5 + 486018276864 * y^4 + 2932783946304 * y^3 + 8760723568608 * y^2 + 12963143228976 * y + 7605336252480) +
      x^8 * (102706790400 * y^6 + 1882316620800 * y^5 + 14232154431744 * y^4 + 56857268803392 * y^3 + 126643668726192 * y^2 + 149188474666848 * y + 72644323460352) +
      x^7 * (242030592000 * y^7 + 5204021243904 * y^6 + 47486453511168 * y^5 + 238505600126208 * y^4 + 712467353316480 * y^3 + 1266377839476960 * y^2 + 1240627203273488 * y + 516943430642928) +
      x^6 * (417699348480 * y^8 + 10367144902656 * y^7 + 111398495201280 * y^6 + 677327957314560 * y^5 + 2550354170654784 * y^4 + 6092823999052416 * y^3 + 9023169942936912 * y^2 + 7576730075142400 * y + 2762832452936764) +
      x^5 * (522082713600 * y^9 + 14805914517504 * y^8 + 184349269868544 * y^7 + 1324075665825792 * y^6 + 6051155734123008 * y^5 + 18261919910472576 * y^4 + 36418473771054912 * y^3 + 46303296272750240 * y^2 + 34074086656226768 * y + 11061956843962408) +
      x^4 * (459921162240 * y^10 + 14841561415680 * y^9 + 212136488828928 * y^8 + 1772056926314496 * y^7 + 9595108412411904 * y^6 + 35232681403217664 * y^5 + 88940402511179136 * y^4 + 152537766713428032 * y^3 + 170218351919259024 * y^2 + 111666403519124880 * y + 32718253199838384) +
      x^3 * (270729216000 * y^11 + 9988389863424 * y^10 + 163606049980416 * y^9 + 1577099935236096 * y^8 + 9971323093407744 * y^7 + 43516225012538880 * y^6 + 133992189582756096 * y^5 + 291491324112771840 * y^4 + 439526458937557632 * y^3 + 437873578361198016 * y^2 + 259580041798998144 * y + 69412340122227936) +
      x^2 * (95551488000 * y^12 + 4133557370880 * y^11 + 78479956574208 * y^10 + 874892446728192 * y^9 + 6424298018205696 * y^8 + 32890857536010240 * y^7 + 120792231610179840 * y^6 + 321403845484431360 * y^5 + 616065361049477952 * y^4 + 830793705928675200 * y^3 + 749040958349870976 * y^2 + 405762029326460736 * y + 99949403030060160) +
      x * (15288238080 * y^13 + 863785451520 * y^12 + 19971853516800 * y^11 + 263541503950848 * y^10 + 2266886304940032 * y^9 + 13593227233222656 * y^8 + 58909069284295680 * y^7 + 187746763800337920 * y^6 + 441565387010383104 * y^5 + 758827066398074496 * y^4 + 927897709558943232 * y^3 + 765662065591224960 * y^2 + 382569105081328128 * y + 87501579168724992) +
      (45864714240 * y^13 + 1731392962560 * y^12 + 30023233044480 * y^11 + 316737814855680 * y^10 + 2268689868472320 * y^9 + 11652976594759680 * y^8 + 44167147368053760 * y^7 + 125092719845118720 * y^6 + 264792594194622720 * y^5 + 413804202867152640 * y^4 + 464124211046588160 * y^3 + 353857999503536640 * y^2 + 164399627514654720 * y + 35156708191272960) := by
  positivity

lemma top2_pos_poly_j1 (x : ℚ) (hx : 0 ≤ x) :
    0 < 3125/3359232 * x^14 + 383375/5038848 * x^13 + 38345/15552 * x^12 +
        285353599/6298560 * x^11 + 1522686749/2799360 * x^10 + 6418595203/1399680 * x^9 +
        13182391939/466560 * x^8 + 409497668701/3149280 * x^7 + 7576965388849/16796160 * x^6 +
        29683386692711/25194240 * x^5 + 9603381857893/4199040 * x^4 + 149691143963/46656 * x^3 +
        179792617529/58320 * x^2 + 8848454363/4860 * x + 1499407/3 := by
  positivity

lemma hankel_top1 (P : ℕ → ℕ → Polynomial ℚ)
    (hP0 : P 0 0 = 1)
    (hPb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n))
    (hPl : ∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n))
    (n j : ℕ) (hj : 1 ≤ j) (hjk : 2 * (j + 1) ≤ n + 1)
    (hp : ∀ i : ℕ, i ≤ n → 0 < (P j n).coeff i) :
    let q := fun i : ℕ =>
      (P (j+1) (n+1)).coeff i / ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff i
    (q n)^2 < q (n - 1) * q (n + 1) := by
  have htN := top4_formula P hP0 hPb hPl (j+1) (n+1) hjk
  have htD := top4_formula P hP0 hPb hPl j n (by omega)
  have hlift := lift_coeffs_top4 (P j n) n htD.1
  set sN : ℚ := (((n + 1).choose (j + 1) : ℚ) - (if j + 1 = 0 then 0 else ((n + 1).choose (j + 1 - 1) : ℚ))) /
    ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ))
  set sD : ℚ := ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ))) /
    ((2 : ℚ)^n * (n.factorial : ℚ))
  have hsN : 0 < sN := div_pos (ballot_pos (n + 1) (j + 1) hjk) (by positivity)
  have hsD : 0 < sD := div_pos (ballot_pos n j (by omega)) (by positivity)
  set nv : ℚ := (n : ℚ)
  set jv : ℚ := (j : ℚ)
  set nr1 : ℚ := 5 / 6 * (nv + 1) * nv + 2 / 3 * (jv + 1) * (nv + 1 - jv)
  set nr2 : ℚ := 1 / 72 * (nv + 1) * nv * (nv - 1) * (25 * (nv + 1) - 3) +
      1 / 9 * (5 * (nv + 1)^2 - 7 * (nv + 1) + 12) * (jv + 1) * (nv + 1 - jv) +
      2 / 9 * (jv + 1) * jv * (nv + 1 - jv) * (nv - jv)
  set dr1 : ℚ := 2 * nv + (5 / 6 * nv * (nv - 1) + 2 / 3 * jv * (nv + 1 - jv))
  set dr2 : ℚ := (nv^2 + nv * (nv - 1) / 2) +
      (2 * nv - 1) * (5 / 6 * nv * (nv - 1) + 2 / 3 * jv * (nv + 1 - jv)) +
      (1 / 72 * nv * (nv - 1) * (nv - 2) * (25 * nv - 3) +
       1 / 9 * (5 * nv^2 - 7 * nv + 12) * jv * (nv + 1 - jv) +
       2 / 9 * jv * (jv - 1) * (nv + 1 - jv) * (nv - jv))
  have hN0 : (P (j+1) (n+1)).coeff (n+1) = sN := htN.2.1
  have hN1 : (P (j+1) (n+1)).coeff n = sN * nr1 := by
    have := htN.2.2.1 (by omega); simp only [Nat.add_sub_cancel] at this; rw [this]
    dsimp only [nr1, nv, jv]; push_cast; ring
  have hN2 : (P (j+1) (n+1)).coeff (n - 1) = sN * nr2 := by
    have := htN.2.2.2.1 (by omega); rw [show n + 1 - 2 = n - 1 by omega] at this; rw [this]
    dsimp only [nr2, nv, jv]; push_cast; ring
  have hD0 : ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff (n+1) = sD := by
    rw [hlift.1, htD.2.1]
  have hD1 : ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff n = sD * dr1 := by
    rw [hlift.2.1 (by omega), htD.2.1, htD.2.2.1 (by omega)]
    dsimp only [dr1, nv, jv]; ring
  have hD2 : ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff (n - 1) = sD * dr2 := by
    rw [hlift.2.2.1 (by omega), htD.2.1, htD.2.2.1 (by omega), htD.2.2.2.1 (by omega)]
    dsimp only [dr2, nv, jv]; ring
  have hd0p : 0 < ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff (n+1) :=
    lift_pos n (by omega) (P j n) htD.1 hp (n+1) le_rfl
  have hd1p : 0 < ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff n :=
    lift_pos n (by omega) (P j n) htD.1 hp n (by omega)
  have hd2p : 0 < ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff (n - 1) :=
    lift_pos n (by omega) (P j n) htD.1 hp (n - 1) (by omega)
  have hdr1 : 0 < dr1 := (mul_pos_iff_of_pos_left hsD).mp (by rwa [← hD1])
  have hdr2 : 0 < dr2 := (mul_pos_iff_of_pos_left hsD).mp (by rwa [← hD2])
  have hdiff : 0 < nr2 * dr1^2 - dr2 * nr1^2 := by
    set x : ℚ := (n : ℚ) - 2 * (j : ℚ) - 1
    set y : ℚ := (j : ℚ) - 1
    have hx : 0 ≤ x := by dsimp [x]; linarith [show 2 * (j : ℚ) + 2 ≤ (n : ℚ) + 1 by exact_mod_cast hjk]
    have hy : 0 ≤ y := by dsimp [y]; linarith [show (1 : ℚ) ≤ (j : ℚ) by exact_mod_cast hj]
    have hnv : nv = x + 2 * y + 3 := by dsimp [nv, x, y]; ring
    have hjv : jv = y + 1 := by dsimp [jv, y]; ring
    have hN1eq : 6 * nr1 = 5 * x^2 + 24 * x * y + 43 * x + 24 * y^2 + 90 * y + 84 := by
      dsimp only [nr1]; rw [hnv, hjv]; ring
    have hD1eq : 6 * dr1 = 5 * x^2 + 24 * x * y + 41 * x + 24 * y^2 + 90 * y + 78 := by
      dsimp only [dr1]; rw [hnv, hjv]; ring
    have hN2eq : 72 * nr2 = 25 * x^4 + 240 * x^3 * y + 402 * x^3 + 816 * x^2 * y^2 + 2764 * x^2 * y + 2323 * x^2 + 1152 * x * y^3 + 5952 * x * y^2 + 10244 * x * y + 5890 * x + 576 * y^4 + 4032 * y^3 + 10572 * y^2 + 12420 * y + 5592 := by
      dsimp only [nr2]; rw [hnv, hjv]; ring
    have hD2eq : 72 * dr2 = 25 * x^4 + 240 * x^3 * y + 382 * x^3 + 816 * x^2 * y^2 + 2668 * x^2 * y + 2115 * x^2 + 1152 * x * y^3 + 5856 * x * y^2 + 9628 * x * y + 5142 * x + 576 * y^4 + 4032 * y^3 + 10284 * y^2 + 11436 * y + 4680 := by
      dsimp only [dr2]; rw [hnv, hjv]; ring
    have hscale : 2592 * (nr2 * dr1^2 - dr2 * nr1^2) =
        (72 * nr2) * (6 * dr1)^2 - (72 * dr2) * (6 * nr1)^2 := by ring
    have hpoly : (72 * nr2) * (6 * dr1)^2 - (72 * dr2) * (6 * nr1)^2 =
        60 * x^6 + 1088 * x^5 * y + 3104 * x^5 + 6528 * x^4 * y^2 + 34800 * x^4 * y +
        43632 * x^4 + 17280 * x^3 * y^3 + 138336 * x^3 * y^2 + 349168 * x^3 * y +
        278296 * x^3 + 20736 * x^2 * y^4 + 238464 * x^2 * y^3 + 948624 * x^2 * y^2 +
        1564128 * x^2 * y + 913716 * x^2 + 9216 * x * y^5 + 165888 * x * y^4 +
        999360 * x * y^3 + 2668608 * x * y^2 + 3274992 * x * y + 1510920 * x +
        27648 * y^5 + 311040 * y^4 + 1318464 * y^3 + 2674512 * y^2 + 2620944 * y + 999648 := by
      rw [hN1eq, hD1eq, hN2eq, hD2eq]; ring
    have hpos := top1_pos_poly x y hx hy
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℚ) < 2592)).mp (by rw [hscale, hpoly]; exact hpos)
  dsimp only
  rw [hN0, hN1, hN2]
  dsimp only [nv]
  rw [hD0, hD1, hD2]
  rw [div_pow, div_mul_div_comm, div_lt_div_iff₀ (sq_pos_of_ne_zero (mul_pos hsD hdr1).ne')
    (mul_pos (mul_pos hsD hdr2) hsD)]
  have hpos' : 0 < sN^2 * sD^2 * (nr2 * dr1^2 - dr2 * nr1^2) := by positivity
  have hid' : sN * nr2 * sN * (sD * dr1)^2 - (sN * nr1)^2 * (sD * dr2 * sD) =
      sN^2 * sD^2 * (nr2 * dr1^2 - dr2 * nr1^2) := by ring
  exact sub_pos.mp (by rw [hid']; exact hpos')

lemma top2_abs_conv (x a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 c0 c1 c2 c3 c4 c5 c6 c7 c8 e0 e1 e2 e3 e4 e5 e6 e7 e8 : ℚ) :
    (a0 + a1 * x + a2 * x^2 + a3 * x^3 + a4 * x^4 + a5 * x^5 + a6 * x^6 + a7 * x^7 + a8 * x^8) * (b0 + b1 * x + b2 * x^2 + b3 * x^3 + b4 * x^4 + b5 * x^5 + b6 * x^6 + b7 * x^7 + b8 * x^8) - (c0 + c1 * x + c2 * x^2 + c3 * x^3 + c4 * x^4 + c5 * x^5 + c6 * x^6 + c7 * x^7 + c8 * x^8) * (e0 + e1 * x + e2 * x^2 + e3 * x^3 + e4 * x^4 + e5 * x^5 + e6 * x^6 + e7 * x^7 + e8 * x^8) =
    ((a8 * b8 - c8 * e8)) * x^16 +
    ((a7 * b8 - c7 * e8) + (a8 * b7 - c8 * e7)) * x^15 +
    ((a6 * b8 - c6 * e8) + (a7 * b7 - c7 * e7) + (a8 * b6 - c8 * e6)) * x^14 +
    ((a5 * b8 - c5 * e8) + (a6 * b7 - c6 * e7) + (a7 * b6 - c7 * e6) + (a8 * b5 - c8 * e5)) * x^13 +
    ((a4 * b8 - c4 * e8) + (a5 * b7 - c5 * e7) + (a6 * b6 - c6 * e6) + (a7 * b5 - c7 * e5) + (a8 * b4 - c8 * e4)) * x^12 +
    ((a3 * b8 - c3 * e8) + (a4 * b7 - c4 * e7) + (a5 * b6 - c5 * e6) + (a6 * b5 - c6 * e5) + (a7 * b4 - c7 * e4) + (a8 * b3 - c8 * e3)) * x^11 +
    ((a2 * b8 - c2 * e8) + (a3 * b7 - c3 * e7) + (a4 * b6 - c4 * e6) + (a5 * b5 - c5 * e5) + (a6 * b4 - c6 * e4) + (a7 * b3 - c7 * e3) + (a8 * b2 - c8 * e2)) * x^10 +
    ((a1 * b8 - c1 * e8) + (a2 * b7 - c2 * e7) + (a3 * b6 - c3 * e6) + (a4 * b5 - c4 * e5) + (a5 * b4 - c5 * e4) + (a6 * b3 - c6 * e3) + (a7 * b2 - c7 * e2) + (a8 * b1 - c8 * e1)) * x^9 +
    ((a0 * b8 - c0 * e8) + (a1 * b7 - c1 * e7) + (a2 * b6 - c2 * e6) + (a3 * b5 - c3 * e5) + (a4 * b4 - c4 * e4) + (a5 * b3 - c5 * e3) + (a6 * b2 - c6 * e2) + (a7 * b1 - c7 * e1) + (a8 * b0 - c8 * e0)) * x^8 +
    ((a0 * b7 - c0 * e7) + (a1 * b6 - c1 * e6) + (a2 * b5 - c2 * e5) + (a3 * b4 - c3 * e4) + (a4 * b3 - c4 * e3) + (a5 * b2 - c5 * e2) + (a6 * b1 - c6 * e1) + (a7 * b0 - c7 * e0)) * x^7 +
    ((a0 * b6 - c0 * e6) + (a1 * b5 - c1 * e5) + (a2 * b4 - c2 * e4) + (a3 * b3 - c3 * e3) + (a4 * b2 - c4 * e2) + (a5 * b1 - c5 * e1) + (a6 * b0 - c6 * e0)) * x^6 +
    ((a0 * b5 - c0 * e5) + (a1 * b4 - c1 * e4) + (a2 * b3 - c2 * e3) + (a3 * b2 - c3 * e2) + (a4 * b1 - c4 * e1) + (a5 * b0 - c5 * e0)) * x^5 +
    ((a0 * b4 - c0 * e4) + (a1 * b3 - c1 * e3) + (a2 * b2 - c2 * e2) + (a3 * b1 - c3 * e1) + (a4 * b0 - c4 * e0)) * x^4 +
    ((a0 * b3 - c0 * e3) + (a1 * b2 - c1 * e2) + (a2 * b1 - c2 * e1) + (a3 * b0 - c3 * e0)) * x^3 +
    ((a0 * b2 - c0 * e2) + (a1 * b1 - c1 * e1) + (a2 * b0 - c2 * e0)) * x^2 +
    ((a0 * b1 - c0 * e1) + (a1 * b0 - c1 * e0)) * x +
    ((a0 * b0 - c0 * e0)) := by
  ring

lemma top2_abs_conv_sub (x a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 c0 c1 c2 c3 c4 c5 c6 c7 c8 e0 e1 e2 e3 e4 e5 e6 e7 e8 d16 d15 d14 d13 d12 d11 d10 d9 d8 d7 d6 d5 d4 d3 d2 d1 d0 : ℚ)
    (hd16 : (a8 * b8 - c8 * e8) = d16)
    (hd15 : (a7 * b8 - c7 * e8) + (a8 * b7 - c8 * e7) = d15)
    (hd14 : (a6 * b8 - c6 * e8) + (a7 * b7 - c7 * e7) + (a8 * b6 - c8 * e6) = d14)
    (hd13 : (a5 * b8 - c5 * e8) + (a6 * b7 - c6 * e7) + (a7 * b6 - c7 * e6) + (a8 * b5 - c8 * e5) = d13)
    (hd12 : (a4 * b8 - c4 * e8) + (a5 * b7 - c5 * e7) + (a6 * b6 - c6 * e6) + (a7 * b5 - c7 * e5) + (a8 * b4 - c8 * e4) = d12)
    (hd11 : (a3 * b8 - c3 * e8) + (a4 * b7 - c4 * e7) + (a5 * b6 - c5 * e6) + (a6 * b5 - c6 * e5) + (a7 * b4 - c7 * e4) + (a8 * b3 - c8 * e3) = d11)
    (hd10 : (a2 * b8 - c2 * e8) + (a3 * b7 - c3 * e7) + (a4 * b6 - c4 * e6) + (a5 * b5 - c5 * e5) + (a6 * b4 - c6 * e4) + (a7 * b3 - c7 * e3) + (a8 * b2 - c8 * e2) = d10)
    (hd9 : (a1 * b8 - c1 * e8) + (a2 * b7 - c2 * e7) + (a3 * b6 - c3 * e6) + (a4 * b5 - c4 * e5) + (a5 * b4 - c5 * e4) + (a6 * b3 - c6 * e3) + (a7 * b2 - c7 * e2) + (a8 * b1 - c8 * e1) = d9)
    (hd8 : (a0 * b8 - c0 * e8) + (a1 * b7 - c1 * e7) + (a2 * b6 - c2 * e6) + (a3 * b5 - c3 * e5) + (a4 * b4 - c4 * e4) + (a5 * b3 - c5 * e3) + (a6 * b2 - c6 * e2) + (a7 * b1 - c7 * e1) + (a8 * b0 - c8 * e0) = d8)
    (hd7 : (a0 * b7 - c0 * e7) + (a1 * b6 - c1 * e6) + (a2 * b5 - c2 * e5) + (a3 * b4 - c3 * e4) + (a4 * b3 - c4 * e3) + (a5 * b2 - c5 * e2) + (a6 * b1 - c6 * e1) + (a7 * b0 - c7 * e0) = d7)
    (hd6 : (a0 * b6 - c0 * e6) + (a1 * b5 - c1 * e5) + (a2 * b4 - c2 * e4) + (a3 * b3 - c3 * e3) + (a4 * b2 - c4 * e2) + (a5 * b1 - c5 * e1) + (a6 * b0 - c6 * e0) = d6)
    (hd5 : (a0 * b5 - c0 * e5) + (a1 * b4 - c1 * e4) + (a2 * b3 - c2 * e3) + (a3 * b2 - c3 * e2) + (a4 * b1 - c4 * e1) + (a5 * b0 - c5 * e0) = d5)
    (hd4 : (a0 * b4 - c0 * e4) + (a1 * b3 - c1 * e3) + (a2 * b2 - c2 * e2) + (a3 * b1 - c3 * e1) + (a4 * b0 - c4 * e0) = d4)
    (hd3 : (a0 * b3 - c0 * e3) + (a1 * b2 - c1 * e2) + (a2 * b1 - c2 * e1) + (a3 * b0 - c3 * e0) = d3)
    (hd2 : (a0 * b2 - c0 * e2) + (a1 * b1 - c1 * e1) + (a2 * b0 - c2 * e0) = d2)
    (hd1 : (a0 * b1 - c0 * e1) + (a1 * b0 - c1 * e0) = d1)
    (hd0 : (a0 * b0 - c0 * e0) = d0) :
    (a0 + a1 * x + a2 * x^2 + a3 * x^3 + a4 * x^4 + a5 * x^5 + a6 * x^6 + a7 * x^7 + a8 * x^8) * (b0 + b1 * x + b2 * x^2 + b3 * x^3 + b4 * x^4 + b5 * x^5 + b6 * x^6 + b7 * x^7 + b8 * x^8) - (c0 + c1 * x + c2 * x^2 + c3 * x^3 + c4 * x^4 + c5 * x^5 + c6 * x^6 + c7 * x^7 + c8 * x^8) * (e0 + e1 * x + e2 * x^2 + e3 * x^3 + e4 * x^4 + e5 * x^5 + e6 * x^6 + e7 * x^7 + e8 * x^8) =
    x^16 * d16 + x^15 * d15 + x^14 * d14 + x^13 * d13 + x^12 * d12 + x^11 * d11 + x^10 * d10 + x^9 * d9 + x^8 * d8 + x^7 * d7 + x^6 * d6 + x^5 * d5 + x^4 * d4 + x^3 * d3 + x^2 * d2 + x * d1 + d0 := by
  rw [top2_abs_conv, hd16, hd15, hd14, hd13, hd12, hd11, hd10, hd9, hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1, hd0]; ring

lemma top2_ha (x y : ℚ) :
    (625 * x^6 + 9000 * x^5 * y + 23025 * x^5 + 52200 * x^4 * y^2 + 267870 * x^4 * y + 341971 * x^4 + 155520 * x^3 * y^3 + 1202400 * x^3 * y^2 + 3088980 * x^3 * y + 2638539 * x^3 + 250560 * x^2 * y^4 + 2597760 * x^2 * y^3 + 10080060 * x^2 * y^2 + 17362350 * x^2 * y + 11211316 * x^2 + 207360 * x * y^5 + 2704320 * x * y^4 + 14086080 * x * y^3 + 36669180 * x * y^2 + 47761080 * x * y + 24923724 * x + 69120 * y^6 + 1088640 * y^5 + 7132320 * y^4 + 24915480 * y^3 + 49016160 * y^2 + 51549240 * y + 22653360) * (5 * x^2 + 24 * x * y + 67 * x + 24 * y^2 + 138 * y + 198) =
    (1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) +
    (6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * x +
    (11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * x^2 +
    (10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * x^3 +
    (6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * x^4 +
    (2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * x^5 +
    (492000 * y^2 + 2581200 * y + 3376280) * x^6 +
    (60000 * y + 157000) * x^7 +
    (3125) * x^8 := by
  ring

lemma top2_hb (x y : ℚ) :
    (25 * x^4 + 240 * x^3 * y + 622 * x^3 + 816 * x^2 * y^2 + 4300 * x^2 * y + 5599 * x^2 + 1152 * x * y^3 + 9312 * x * y^2 + 24796 * x * y + 21778 * x + 576 * y^4 + 6336 * y^3 + 25836 * y^2 + 46404 * y + 31008) * (25 * x^4 + 240 * x^3 * y + 622 * x^3 + 816 * x^2 * y^2 + 4300 * x^2 * y + 5599 * x^2 + 1152 * x * y^3 + 9312 * x * y^2 + 24796 * x * y + 21778 * x + 576 * y^4 + 6336 * y^3 + 25836 * y^2 + 46404 * y + 31008) =
    (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) +
    (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) * x +
    (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) * x^2 +
    (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) * x^3 +
    (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) * x^4 +
    (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) * x^5 +
    (98400 * y^2 + 513560 * y + 666834) * x^6 +
    (12000 * y + 31100) * x^7 +
    (625) * x^8 := by
  ring

lemma top2_hc (x y : ℚ) :
    (25 * x^4 + 240 * x^3 * y + 642 * x^3 + 816 * x^2 * y^2 + 4396 * x^2 * y + 5903 * x^2 + 1152 * x * y^3 + 9408 * x * y^2 + 25604 * x * y + 23238 * x + 576 * y^4 + 6336 * y^3 + 26124 * y^2 + 47964 * y + 33192) * (25 * x^4 + 240 * x^3 * y + 642 * x^3 + 816 * x^2 * y^2 + 4396 * x^2 * y + 5903 * x^2 + 1152 * x * y^3 + 9408 * x * y^2 + 25604 * x * y + 23238 * x + 576 * y^4 + 6336 * y^3 + 26124 * y^2 + 47964 * y + 33192) =
    (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) +
    (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * x +
    (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * x^2 +
    (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * x^3 +
    (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * x^4 +
    (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * x^5 +
    (98400 * y^2 + 527960 * y + 707314) * x^6 +
    (12000 * y + 32100) * x^7 +
    (625) * x^8 := by
  ring

lemma top2_he (x y : ℚ) :
    (625 * x^6 + 9000 * x^5 * y + 22275 * x^5 + 52200 * x^4 * y^2 + 260670 * x^4 * y + 322261 * x^4 + 155520 * x^3 * y^3 + 1177920 * x^3 * y^2 + 2946540 * x^3 * y + 2435733 * x^3 + 250560 * x^2 * y^4 + 2563200 * x^2 * y^3 + 9744540 * x^2 * y^2 + 16330830 * x^2 * y + 10187074 * x^2 + 207360 * x * y^5 + 2687040 * x * y^4 + 13803840 * x * y^3 + 35184660 * x * y^2 + 44528280 * x * y + 22394352 * x + 69120 * y^6 + 1088640 * y^5 + 7080480 * y^4 + 24379800 * y^3 + 46921320 * y^2 + 47871840 * y + 20221920) * (5 * x^2 + 24 * x * y + 65 * x + 24 * y^2 + 138 * y + 192) =
    (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640) +
    (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384) * x +
    (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688) * x^2 +
    (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306) * x^3 +
    (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127) * x^4 +
    (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430) * x^5 +
    (492000 * y^2 + 2509200 * y + 3179180) * x^6 +
    (60000 * y + 152000) * x^7 +
    (3125) * x^8 := by
  ring

lemma top2_hd16 :
    ((3125 : ℚ) * (625 : ℚ) - (625 : ℚ) * (3125 : ℚ)) =
    0 := by
  ring

lemma top2_hd15 (y : ℚ) :
    ((60000 * y + 157000) * (625) - (12000 * y + 32100) * (3125)) + ((3125) * (12000 * y + 31100) - (625) * (60000 * y + 152000)) =
    0 := by
  ring

lemma top2_hd14 (y : ℚ) :
    ((492000 * y^2 + 2581200 * y + 3376280) * (625) - (98400 * y^2 + 527960 * y + 707314) * (3125)) + ((60000 * y + 157000) * (12000 * y + 31100) - (12000 * y + 32100) * (60000 * y + 152000)) + ((3125) * (98400 * y^2 + 513560 * y + 666834) - (625) * (492000 * y^2 + 2509200 * y + 3179180)) =
    187500 := by
  ring

lemma top2_hd13 (y : ℚ) :
    ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (625) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (3125)) + ((492000 * y^2 + 2581200 * y + 3376280) * (12000 * y + 31100) - (98400 * y^2 + 527960 * y + 707314) * (60000 * y + 152000)) + ((60000 * y + 157000) * (98400 * y^2 + 513560 * y + 666834) - (12000 * y + 32100) * (492000 * y^2 + 2509200 * y + 3179180)) + ((3125) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (625) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) =
    7000000 * y + 22335000 := by
  ring

lemma top2_hd12 (y : ℚ) :
    ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (625) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (3125)) + ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (12000 * y + 31100) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (60000 * y + 152000)) + ((492000 * y^2 + 2581200 * y + 3376280) * (98400 * y^2 + 513560 * y + 666834) - (98400 * y^2 + 527960 * y + 707314) * (492000 * y^2 + 2509200 * y + 3179180)) + ((60000 * y + 157000) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (12000 * y + 32100) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) + ((3125) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (625) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) =
    115200000 * y^2 + 719306000 * y + 1101057200 := by
  ring

lemma top2_hd11 (y : ℚ) :
    ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (625) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (3125)) + ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (12000 * y + 31100) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (60000 * y + 152000)) + ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (98400 * y^2 + 513560 * y + 666834) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (492000 * y^2 + 2509200 * y + 3179180)) + ((492000 * y^2 + 2581200 * y + 3376280) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (98400 * y^2 + 527960 * y + 707314) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) + ((60000 * y + 157000) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (12000 * y + 32100) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) + ((3125) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (625) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) =
    1115760000 * y^3 + 10310524000 * y^2 + 31281934000 * y + 31218485168 := by
  ring

lemma top2_hd10 (y : ℚ) :
    ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (625) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (3125)) + ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (12000 * y + 31100) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (60000 * y + 152000)) + ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (98400 * y^2 + 513560 * y + 666834) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (492000 * y^2 + 2509200 * y + 3179180)) + ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) + ((492000 * y^2 + 2581200 * y + 3376280) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (98400 * y^2 + 527960 * y + 707314) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) + ((60000 * y + 157000) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (12000 * y + 32100) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) + ((3125) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (625) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) =
    7131744000 * y^4 + 87223896960 * y^3 + 395122544112 * y^2 + 786613689792 * y + 581216744568 := by
  ring

lemma top2_hd9 (y : ℚ) :
    ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (625) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (3125)) + ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (12000 * y + 31100) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (60000 * y + 152000)) + ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (98400 * y^2 + 513560 * y + 666834) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (492000 * y^2 + 2509200 * y + 3179180)) + ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) + ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) + ((492000 * y^2 + 2581200 * y + 3376280) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (98400 * y^2 + 527960 * y + 707314) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) + ((60000 * y + 157000) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (12000 * y + 32100) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) + ((3125) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (625) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) =
    31873213440 * y^5 + 486018276864 * y^4 + 2932783946304 * y^3 + 8760723568608 * y^2 + 12963143228976 * y + 7605336252480 := by
  ring

lemma top2_hd8 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (625) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (3125)) + ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (12000 * y + 31100) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (60000 * y + 152000)) + ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (98400 * y^2 + 513560 * y + 666834) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (492000 * y^2 + 2509200 * y + 3179180)) + ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) + ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) + ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) + ((492000 * y^2 + 2581200 * y + 3376280) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (98400 * y^2 + 527960 * y + 707314) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) + ((60000 * y + 157000) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (12000 * y + 32100) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) + ((3125) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (625) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    102706790400 * y^6 + 1882316620800 * y^5 + 14232154431744 * y^4 + 56857268803392 * y^3 + 126643668726192 * y^2 + 149188474666848 * y + 72644323460352 := by
  ring

lemma top2_hd7 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (12000 * y + 31100) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (60000 * y + 152000)) + ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (98400 * y^2 + 513560 * y + 666834) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (492000 * y^2 + 2509200 * y + 3179180)) + ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) + ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) + ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) + ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) + ((492000 * y^2 + 2581200 * y + 3376280) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (98400 * y^2 + 527960 * y + 707314) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) + ((60000 * y + 157000) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (12000 * y + 32100) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    242030592000 * y^7 + 5204021243904 * y^6 + 47486453511168 * y^5 + 238505600126208 * y^4 + 712467353316480 * y^3 + 1266377839476960 * y^2 + 1240627203273488 * y + 516943430642928 := by
  ring

lemma top2_hd6 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (98400 * y^2 + 513560 * y + 666834) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (492000 * y^2 + 2509200 * y + 3179180)) + ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) + ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) + ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) + ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) + ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) + ((492000 * y^2 + 2581200 * y + 3376280) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (98400 * y^2 + 527960 * y + 707314) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    417699348480 * y^8 + 10367144902656 * y^7 + 111398495201280 * y^6 + 677327957314560 * y^5 + 2550354170654784 * y^4 + 6092823999052416 * y^3 + 9023169942936912 * y^2 + 7576730075142400 * y + 2762832452936764 := by
  ring

lemma top2_hd5 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (449280 * y^3 + 3544704 * y^2 + 9276520 * y + 8054056) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (2246400 * y^3 + 17315280 * y^2 + 44212464 * y + 37402430)) + ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) + ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) + ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) + ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) + ((2246400 * y^3 + 17732880 * y^2 + 46558944 * y + 40663702) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (449280 * y^3 + 3628224 * y^2 + 9758104 * y + 8741352) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    522082713600 * y^9 + 14805914517504 * y^8 + 184349269868544 * y^7 + 1324075665825792 * y^6 + 6051155734123008 * y^5 + 18261919910472576 * y^4 + 36418473771054912 * y^3 + 46303296272750240 * y^2 + 34074086656226768 * y + 11061956843962408 := by
  ring

lemma top2_hd4 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (1247616 * y^4 + 13237248 * y^3 + 52405576 * y^2 + 91771264 * y + 59991033) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (6238080 * y^4 + 64654560 * y^3 + 249733584 * y^2 + 426157500 * y + 271132127)) + ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) + ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) + ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) + ((6238080 * y^4 + 65898720 * y^3 + 260605584 * y^2 + 457328604 * y + 300548951) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (1247616 * y^4 + 13486080 * y^3 + 54634504 * y^2 + 98327152 * y + 66342601) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    459921162240 * y^10 + 14841561415680 * y^9 + 212136488828928 * y^8 + 1772056926314496 * y^7 + 9595108412411904 * y^6 + 35232681403217664 * y^5 + 88940402511179136 * y^4 + 152537766713428032 * y^3 + 170218351919259024 * y^2 + 111666403519124880 * y + 32718253199838384 := by
  ring

lemma top2_hd3 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (2156544 * y^5 + 28862208 * y^4 + 153733632 * y^3 + 407476976 * y^2 + 537566824 * y + 282443996) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (10782720 * y^5 + 140970240 * y^4 + 732625920 * y^3 + 1892499072 * y^2 + 2430501960 * y + 1241792306)) + ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) + ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) + ((10782720 * y^5 + 142974720 * y^4 + 757261440 * y^3 + 2003085696 * y^2 + 2646890856 * y + 1398207514) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (2156544 * y^5 + 29263104 * y^4 + 158776320 * y^3 + 430671568 * y^2 + 584107256 * y + 316966356) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    270729216000 * y^11 + 9988389863424 * y^10 + 163606049980416 * y^9 + 1577099935236096 * y^8 + 9971323093407744 * y^7 + 43516225012538880 * y^6 + 133992189582756096 * y^5 + 291491324112771840 * y^4 + 439526458937557632 * y^3 + 437873578361198016 * y^2 + 259580041798998144 * y + 69412340122227936 := by
  ring

lemma top2_hd2 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (2267136 * y^6 + 36748800 * y^5 + 246947328 * y^4 + 880848672 * y^3 + 1759426072 * y^2 + 1866315368 * y + 821508868) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (11335680 * y^6 + 179504640 * y^5 + 1177050240 * y^4 + 4092401280 * y^3 + 7959384216 * y^2 + 8212497420 * y + 3512660688)) + ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) + ((11335680 * y^6 + 181163520 * y^5 + 1204940160 * y^4 + 4270506240 * y^3 + 8509109544 * y^2 + 9040814844 * y + 4002996876) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (2267136 * y^6 + 37080576 * y^5 + 252642816 * y^4 + 918067488 * y^3 + 1877099800 * y^2 + 2048058552 * y + 931869396) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    95551488000 * y^12 + 4133557370880 * y^11 + 78479956574208 * y^10 + 874892446728192 * y^9 + 6424298018205696 * y^8 + 32890857536010240 * y^7 + 120792231610179840 * y^6 + 321403845484431360 * y^5 + 616065361049477952 * y^4 + 830793705928675200 * y^3 + 749040958349870976 * y^2 + 405762029326460736 * y + 99949403030060160 := by
  ring

lemma top2_hd1 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (1327104 * y^7 + 25325568 * y^6 + 206092800 * y^5 + 927387648 * y^4 + 2492900256 * y^3 + 4004072976 * y^2 + 3558921360 * y + 1350584448) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (6635520 * y^7 + 123724800 * y^6 + 982609920 * y^5 + 4310619840 * y^4 + 11285297760 * y^3 + 17636631768 * y^2 + 15236846016 * y + 5614140384)) + ((6635520 * y^7 + 124277760 * y^6 + 996433920 * y^5 + 4435231680 * y^4 + 11841381600 * y^3 + 18970960536 * y^2 + 16893647472 * y + 6452672472) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (1327104 * y^7 + 25436160 * y^6 + 208903680 * y^5 + 953282304 * y^4 + 2611194720 * y^3 + 4294820208 * y^2 + 3928870800 * y + 1542631392) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    15288238080 * y^13 + 863785451520 * y^12 + 19971853516800 * y^11 + 263541503950848 * y^10 + 2266886304940032 * y^9 + 13593227233222656 * y^8 + 58909069284295680 * y^7 + 187746763800337920 * y^6 + 441565387010383104 * y^5 + 758827066398074496 * y^4 + 927897709558943232 * y^3 + 765662065591224960 * y^2 + 382569105081328128 * y + 87501579168724992 := by
  ring

lemma top2_hd0 (y : ℚ) :
    ((1658880 * y^8 + 35665920 * y^7 + 335093760 * y^6 + 1797782400 * y^5 + 6026923440 * y^4 + 12934676880 * y^3 + 17362675440 * y^2 + 13332913200 * y + 4485365280) * (331776 * y^8 + 7299072 * y^7 + 69907968 * y^6 + 380851200 * y^5 + 1291251600 * y^4 + 2790720864 * y^3 + 3755576592 * y^2 + 2877790464 * y + 961496064) - (331776 * y^8 + 7299072 * y^7 + 70239744 * y^6 + 386297856 * y^5 + 1328500368 * y^4 + 2926632096 * y^3 + 4034760912 * y^2 + 3184042176 * y + 1101708864) * (1658880 * y^8 + 35665920 * y^7 + 333434880 * y^6 + 1771240320 * y^5 + 5849976240 * y^4 + 12304987920 * y^3 + 16100533440 * y^2 + 11982018240 * y + 3882608640)) =
    45864714240 * y^13 + 1731392962560 * y^12 + 30023233044480 * y^11 + 316737814855680 * y^10 + 2268689868472320 * y^9 + 11652976594759680 * y^8 + 44167147368053760 * y^7 + 125092719845118720 * y^6 + 264792594194622720 * y^5 + 413804202867152640 * y^4 + 464124211046588160 * y^3 + 353857999503536640 * y^2 + 164399627514654720 * y + 35156708191272960 := by
  ring

lemma top2_conv_pos (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < ((625 * x^6 + 9000 * x^5 * y + 23025 * x^5 + 52200 * x^4 * y^2 + 267870 * x^4 * y + 341971 * x^4 + 155520 * x^3 * y^3 + 1202400 * x^3 * y^2 + 3088980 * x^3 * y + 2638539 * x^3 + 250560 * x^2 * y^4 + 2597760 * x^2 * y^3 + 10080060 * x^2 * y^2 + 17362350 * x^2 * y + 11211316 * x^2 + 207360 * x * y^5 + 2704320 * x * y^4 + 14086080 * x * y^3 + 36669180 * x * y^2 + 47761080 * x * y + 24923724 * x + 69120 * y^6 + 1088640 * y^5 + 7132320 * y^4 + 24915480 * y^3 + 49016160 * y^2 + 51549240 * y + 22653360) * (5 * x^2 + 24 * x * y + 67 * x + 24 * y^2 + 138 * y + 198)) * ((25 * x^4 + 240 * x^3 * y + 622 * x^3 + 816 * x^2 * y^2 + 4300 * x^2 * y + 5599 * x^2 + 1152 * x * y^3 + 9312 * x * y^2 + 24796 * x * y + 21778 * x + 576 * y^4 + 6336 * y^3 + 25836 * y^2 + 46404 * y + 31008) * (25 * x^4 + 240 * x^3 * y + 622 * x^3 + 816 * x^2 * y^2 + 4300 * x^2 * y + 5599 * x^2 + 1152 * x * y^3 + 9312 * x * y^2 + 24796 * x * y + 21778 * x + 576 * y^4 + 6336 * y^3 + 25836 * y^2 + 46404 * y + 31008)) - ((25 * x^4 + 240 * x^3 * y + 642 * x^3 + 816 * x^2 * y^2 + 4396 * x^2 * y + 5903 * x^2 + 1152 * x * y^3 + 9408 * x * y^2 + 25604 * x * y + 23238 * x + 576 * y^4 + 6336 * y^3 + 26124 * y^2 + 47964 * y + 33192) * (25 * x^4 + 240 * x^3 * y + 642 * x^3 + 816 * x^2 * y^2 + 4396 * x^2 * y + 5903 * x^2 + 1152 * x * y^3 + 9408 * x * y^2 + 25604 * x * y + 23238 * x + 576 * y^4 + 6336 * y^3 + 26124 * y^2 + 47964 * y + 33192)) * ((625 * x^6 + 9000 * x^5 * y + 22275 * x^5 + 52200 * x^4 * y^2 + 260670 * x^4 * y + 322261 * x^4 + 155520 * x^3 * y^3 + 1177920 * x^3 * y^2 + 2946540 * x^3 * y + 2435733 * x^3 + 250560 * x^2 * y^4 + 2563200 * x^2 * y^3 + 9744540 * x^2 * y^2 + 16330830 * x^2 * y + 10187074 * x^2 + 207360 * x * y^5 + 2687040 * x * y^4 + 13803840 * x * y^3 + 35184660 * x * y^2 + 44528280 * x * y + 22394352 * x + 69120 * y^6 + 1088640 * y^5 + 7080480 * y^4 + 24379800 * y^3 + 46921320 * y^2 + 47871840 * y + 20221920) * (5 * x^2 + 24 * x * y + 65 * x + 24 * y^2 + 138 * y + 192)) := by
  have h1 := top2_ha x y
  have h2 := top2_hb x y
  have h3 := top2_hc x y
  have h4 := top2_he x y
  rw [h1, h2, h3, h4]
  rw [top2_abs_conv_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    top2_hd16 (top2_hd15 y) (top2_hd14 y) (top2_hd13 y) (top2_hd12 y) (top2_hd11 y) (top2_hd10 y) (top2_hd9 y) (top2_hd8 y) (top2_hd7 y) (top2_hd6 y) (top2_hd5 y) (top2_hd4 y) (top2_hd3 y) (top2_hd2 y) (top2_hd1 y) (top2_hd0 y)]
  simp only [mul_zero, zero_add]
  exact top2_pos_poly_jge2 x y hx hy

lemma hankel_top2_scale (sN sD a1 a2 a3 b1 b2 b3 : ℚ) :
    sN * a3 * (sN * a1) * (sD * b2)^2 - (sN * a2)^2 * (sD * b3 * (sD * b1)) =
    sN^2 * sD^2 * (a3 * a1 * b2^2 - a2^2 * b3 * b1) := by ring

lemma top2_p3_eq (x y : ℚ) :
    let nv := x + 2 * y + 5
    let jv := y + 2
    6480 * (1 / 6480 * nv * (nv - 1) * (nv - 2) * (nv - 3) * (625 * nv^2 - 225 * nv - 64) +
      1 / 540 * (nv - 2) * (125 * nv^3 - 240 * nv^2 + 571 * nv - 48) * jv * (nv + 1 - jv) +
      1 / 135 * (25 * nv^2 - 45 * nv + 92) * jv * (jv - 1) * (nv + 1 - jv) * (nv - jv) +
      4 / 81 * jv * (jv - 1) * (jv - 2) * (nv + 1 - jv) * (nv - jv) * (nv - 1 - jv)) =
    625 * x^6 + 9000 * x^5 * y + 17775 * x^5 + 52200 * x^4 * y^2 + 208470 * x^4 * y + 205801 * x^4 + 155520 * x^3 * y^3 + 944640 * x^3 * y^2 + 1894620 * x^3 * y + 1254393 * x^3 + 250560 * x^2 * y^4 + 2062080 * x^2 * y^3 + 6310860 * x^2 * y^2 + 8516310 * x^2 * y + 4278574 * x^2 + 207360 * x * y^5 + 2168640 * x * y^4 + 9000000 * x * y^3 + 18559860 * x * y^2 + 19038120 * x * y + 7774752 * x + 69120 * y^6 + 881280 * y^5 + 4644000 * y^4 + 12983640 * y^3 + 20355480 * y^2 + 16979520 * y + 5879520 := by
  dsimp only; ring

lemma top2_n3_eq (x y : ℚ) :
    let nv := x + 2 * y + 5
    let jv := y + 2
    6480 * (1 / 6480 * (nv + 1) * nv * (nv - 1) * (nv - 2) * (625 * (nv + 1)^2 - 225 * (nv + 1) - 64) +
      1 / 540 * (nv - 1) * (125 * (nv + 1)^3 - 240 * (nv + 1)^2 + 571 * (nv + 1) - 48) * (jv + 1) * (nv + 1 - jv) +
      1 / 135 * (25 * (nv + 1)^2 - 45 * (nv + 1) + 92) * (jv + 1) * jv * (nv + 1 - jv) * (nv - jv) +
      4 / 81 * (jv + 1) * jv * (jv - 1) * (nv + 1 - jv) * (nv - jv) * (nv - 1 - jv)) =
    625 * x^6 + 9000 * x^5 * y + 23025 * x^5 + 52200 * x^4 * y^2 + 267870 * x^4 * y + 341971 * x^4 + 155520 * x^3 * y^3 + 1202400 * x^3 * y^2 + 3088980 * x^3 * y + 2638539 * x^3 + 250560 * x^2 * y^4 + 2597760 * x^2 * y^3 + 10080060 * x^2 * y^2 + 17362350 * x^2 * y + 11211316 * x^2 + 207360 * x * y^5 + 2704320 * x * y^4 + 14086080 * x * y^3 + 36669180 * x * y^2 + 47761080 * x * y + 24923724 * x + 69120 * y^6 + 1088640 * y^5 + 7132320 * y^4 + 24915480 * y^3 + 49016160 * y^2 + 51549240 * y + 22653360 := by
  dsimp only; ring

lemma top2_d3_eq (x y : ℚ) :
    let nv := x + 2 * y + 5
    6480 * (nv^2 * (nv - 1) / 2 + nv * (nv - 1) * (nv - 2) / 6) +
      1080 * (nv * (nv - 1) + (nv - 1) * (nv - 2) / 2) * (5 * x^2 + 24 * x * y + 53 * x + 24 * y^2 + 114 * y + 132) +
      90 * (2 * nv - 2) * (25 * x^4 + 240 * x^3 * y + 502 * x^3 + 816 * x^2 * y^2 + 3484 * x^2 * y + 3679 * x^2 + 1152 * x * y^3 + 7584 * x * y^2 + 16492 * x * y + 11842 * x + 576 * y^4 + 5184 * y^3 + 17340 * y^2 + 25668 * y + 14232) +
      (625 * x^6 + 9000 * x^5 * y + 17775 * x^5 + 52200 * x^4 * y^2 + 208470 * x^4 * y + 205801 * x^4 + 155520 * x^3 * y^3 + 944640 * x^3 * y^2 + 1894620 * x^3 * y + 1254393 * x^3 + 250560 * x^2 * y^4 + 2062080 * x^2 * y^3 + 6310860 * x^2 * y^2 + 8516310 * x^2 * y + 4278574 * x^2 + 207360 * x * y^5 + 2168640 * x * y^4 + 9000000 * x * y^3 + 18559860 * x * y^2 + 19038120 * x * y + 7774752 * x + 69120 * y^6 + 881280 * y^5 + 4644000 * y^4 + 12983640 * y^3 + 20355480 * y^2 + 16979520 * y + 5879520) =
    625 * x^6 + 9000 * x^5 * y + 22275 * x^5 + 52200 * x^4 * y^2 + 260670 * x^4 * y + 322261 * x^4 + 155520 * x^3 * y^3 + 1177920 * x^3 * y^2 + 2946540 * x^3 * y + 2435733 * x^3 + 250560 * x^2 * y^4 + 2563200 * x^2 * y^3 + 9744540 * x^2 * y^2 + 16330830 * x^2 * y + 10187074 * x^2 + 207360 * x * y^5 + 2687040 * x * y^4 + 13803840 * x * y^3 + 35184660 * x * y^2 + 44528280 * x * y + 22394352 * x + 69120 * y^6 + 1088640 * y^5 + 7080480 * y^4 + 24379800 * y^3 + 46921320 * y^2 + 47871840 * y + 20221920 := by
  dsimp only; ring

lemma hankel_top2 (P : ℕ → ℕ → Polynomial ℚ)
    (hP0 : P 0 0 = 1)
    (hPb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n))
    (hPl : ∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n))
    (n j : ℕ) (hj : 1 ≤ j) (hjk : 2 * (j + 1) ≤ n + 1)
    (hp : ∀ i : ℕ, i ≤ n → 0 < (P j n).coeff i) :
    let q := fun i : ℕ =>
      (P (j+1) (n+1)).coeff i / ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff i
    (q (n - 1))^2 < q (n - 2) * q n := by
  have htN := top4_formula P hP0 hPb hPl (j+1) (n+1) hjk
  have htD := top4_formula P hP0 hPb hPl j n (by omega)
  have hlift := lift_coeffs_top4 (P j n) n htD.1
  set sN : ℚ := (((n + 1).choose (j + 1) : ℚ) - (if j + 1 = 0 then 0 else ((n + 1).choose (j + 1 - 1) : ℚ))) /
    ((2 : ℚ)^(n+1) * ((n+1).factorial : ℚ))
  set sD : ℚ := ((n.choose j : ℚ) - (if j = 0 then 0 else (n.choose (j - 1) : ℚ))) /
    ((2 : ℚ)^n * (n.factorial : ℚ))
  have hsN : 0 < sN := div_pos (ballot_pos (n + 1) (j + 1) hjk) (by positivity)
  have hsD : 0 < sD := div_pos (ballot_pos n j (by omega)) (by positivity)
  set nv : ℚ := (n : ℚ)
  set jv : ℚ := (j : ℚ)
  set nr1 : ℚ := 5 / 6 * (nv + 1) * nv + 2 / 3 * (jv + 1) * (nv + 1 - jv)
  set nr2 : ℚ := 1 / 72 * (nv + 1) * nv * (nv - 1) * (25 * (nv + 1) - 3) +
      1 / 9 * (5 * (nv + 1)^2 - 7 * (nv + 1) + 12) * (jv + 1) * (nv + 1 - jv) +
      2 / 9 * (jv + 1) * jv * (nv + 1 - jv) * (nv - jv)
  set nr3 : ℚ := 1 / 6480 * (nv + 1) * nv * (nv - 1) * (nv - 2) * (625 * (nv + 1)^2 - 225 * (nv + 1) - 64) +
      1 / 540 * (nv - 1) * (125 * (nv + 1)^3 - 240 * (nv + 1)^2 + 571 * (nv + 1) - 48) * (jv + 1) * (nv + 1 - jv) +
      1 / 135 * (25 * (nv + 1)^2 - 45 * (nv + 1) + 92) * (jv + 1) * jv * (nv + 1 - jv) * (nv - jv) +
      4 / 81 * (jv + 1) * jv * (jv - 1) * (nv + 1 - jv) * (nv - jv) * (nv - 1 - jv)
  set p1 : ℚ := 5 / 6 * nv * (nv - 1) + 2 / 3 * jv * (nv + 1 - jv)
  set p2 : ℚ := 1 / 72 * nv * (nv - 1) * (nv - 2) * (25 * nv - 3) +
      1 / 9 * (5 * nv^2 - 7 * nv + 12) * jv * (nv + 1 - jv) +
      2 / 9 * jv * (jv - 1) * (nv + 1 - jv) * (nv - jv)
  set p3 : ℚ := 1 / 6480 * nv * (nv - 1) * (nv - 2) * (nv - 3) * (625 * nv^2 - 225 * nv - 64) +
      1 / 540 * (nv - 2) * (125 * nv^3 - 240 * nv^2 + 571 * nv - 48) * jv * (nv + 1 - jv) +
      1 / 135 * (25 * nv^2 - 45 * nv + 92) * jv * (jv - 1) * (nv + 1 - jv) * (nv - jv) +
      4 / 81 * jv * (jv - 1) * (jv - 2) * (nv + 1 - jv) * (nv - jv) * (nv - 1 - jv)
  set dr1 : ℚ := 2 * nv + p1
  set dr2 : ℚ := (nv^2 + nv * (nv - 1) / 2) + (2 * nv - 1) * p1 + p2
  set dr3 : ℚ := (nv^2 * (nv - 1) / 2 + nv * (nv - 1) * (nv - 2) / 6) +
      (nv * (nv - 1) + (nv - 1) * (nv - 2) / 2) * p1 + (2 * nv - 2) * p2 + p3
  have hN1 : (P (j+1) (n+1)).coeff n = sN * nr1 := by
    have := htN.2.2.1 (by omega); simp only [Nat.add_sub_cancel] at this; rw [this]
    dsimp only [nr1, nv, jv]; push_cast; ring
  have hN2 : (P (j+1) (n+1)).coeff (n - 1) = sN * nr2 := by
    have := htN.2.2.2.1 (by omega); rw [show n + 1 - 2 = n - 1 by omega] at this; rw [this]
    dsimp only [nr2, nv, jv]; push_cast; ring
  have hN3 : (P (j+1) (n+1)).coeff (n - 2) = sN * nr3 := by
    have := htN.2.2.2.2 (by omega); rw [show n + 1 - 3 = n - 2 by omega] at this; rw [this]
    dsimp only [nr3, nv, jv]; push_cast; ring
  have hD1 : ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff n = sD * dr1 := by
    rw [hlift.2.1 (by omega), htD.2.1, htD.2.2.1 (by omega)]
    dsimp only [dr1, p1, nv, jv]; ring
  have hD2 : ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff (n - 1) = sD * dr2 := by
    rw [hlift.2.2.1 (by omega), htD.2.1, htD.2.2.1 (by omega), htD.2.2.2.1 (by omega)]
    dsimp only [dr2, p1, p2, nv, jv]; ring
  have hD3 : ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff (n - 2) = sD * dr3 := by
    rw [hlift.2.2.2 (by omega), htD.2.1, htD.2.2.1 (by omega), htD.2.2.2.1 (by omega),
      htD.2.2.2.2 (by omega)]
    dsimp only [dr3, p1, p2, p3, nv, jv]; ring
  have hd1p : 0 < ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff n :=
    lift_pos n (by omega) (P j n) htD.1 hp n (by omega)
  have hd2p : 0 < ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff (n - 1) :=
    lift_pos n (by omega) (P j n) htD.1 hp (n - 1) (by omega)
  have hd3p : 0 < ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff (n - 2) :=
    lift_pos n (by omega) (P j n) htD.1 hp (n - 2) (by omega)
  have hdr1 : 0 < dr1 := (mul_pos_iff_of_pos_left hsD).mp (by rwa [← hD1])
  have hdr2 : 0 < dr2 := (mul_pos_iff_of_pos_left hsD).mp (by rwa [← hD2])
  have hdr3 : 0 < dr3 := (mul_pos_iff_of_pos_left hsD).mp (by rwa [← hD3])
  have hdiff : 0 < nr3 * nr1 * dr2^2 - nr2^2 * dr3 * dr1 := by
    by_cases hj1 : j = 1
    · set x : ℚ := (n : ℚ) - 3
      have hx : 0 ≤ x := by dsimp [x]; linarith [show (3 : ℚ) ≤ (n : ℚ) by exact_mod_cast (show 3 ≤ n by omega)]
      have hnv : nv = x + 3 := by dsimp [nv, x]; ring
      have hjv : jv = 1 := by dsimp [jv]; rw [hj1]; norm_num
      have hid : nr3 * nr1 * dr2^2 - nr2^2 * dr3 * dr1 =
          3125/3359232 * x^14 + 383375/5038848 * x^13 + 38345/15552 * x^12 +
          285353599/6298560 * x^11 + 1522686749/2799360 * x^10 + 6418595203/1399680 * x^9 +
          13182391939/466560 * x^8 + 409497668701/3149280 * x^7 + 7576965388849/16796160 * x^6 +
          29683386692711/25194240 * x^5 + 9603381857893/4199040 * x^4 + 149691143963/46656 * x^3 +
          179792617529/58320 * x^2 + 8848454363/4860 * x + 1499407/3 := by
        dsimp only [nr1, nr2, nr3, dr1, dr2, dr3, p1, p2, p3]; rw [hnv, hjv]; ring
      rw [hid]
      exact top2_pos_poly_j1 x hx
    · set x : ℚ := (n : ℚ) - 2 * (j : ℚ) - 1
      set y : ℚ := (j : ℚ) - 2
      have hx : 0 ≤ x := by dsimp [x]; linarith [show 2 * (j : ℚ) + 2 ≤ (n : ℚ) + 1 by exact_mod_cast hjk]
      have hy : 0 ≤ y := by dsimp [y]; linarith [show (2 : ℚ) ≤ (j : ℚ) by exact_mod_cast (show 2 ≤ j by omega)]
      have hnv : nv = x + 2 * y + 5 := by dsimp [nv, x, y]; ring
      have hjv : jv = y + 2 := by dsimp [jv, y]; ring
      have hconv := top2_conv_pos x y hx hy
      have hP1eq : 6 * p1 = 5 * x^2 + 24 * x * y + 53 * x + 24 * y^2 + 114 * y + 132 := by dsimp only [p1]; rw [hnv, hjv]; ring
      have hP2eq : 72 * p2 = 25 * x^4 + 240 * x^3 * y + 502 * x^3 + 816 * x^2 * y^2 + 3484 * x^2 * y + 3679 * x^2 + 1152 * x * y^3 + 7584 * x * y^2 + 16492 * x * y + 11842 * x + 576 * y^4 + 5184 * y^3 + 17340 * y^2 + 25668 * y + 14232 := by dsimp only [p2]; rw [hnv, hjv]; ring
      have hP3eq : 6480 * p3 = 625 * x^6 + 9000 * x^5 * y + 17775 * x^5 + 52200 * x^4 * y^2 + 208470 * x^4 * y + 205801 * x^4 + 155520 * x^3 * y^3 + 944640 * x^3 * y^2 + 1894620 * x^3 * y + 1254393 * x^3 + 250560 * x^2 * y^4 + 2062080 * x^2 * y^3 + 6310860 * x^2 * y^2 + 8516310 * x^2 * y + 4278574 * x^2 + 207360 * x * y^5 + 2168640 * x * y^4 + 9000000 * x * y^3 + 18559860 * x * y^2 + 19038120 * x * y + 7774752 * x + 69120 * y^6 + 881280 * y^5 + 4644000 * y^4 + 12983640 * y^3 + 20355480 * y^2 + 16979520 * y + 5879520 := by
        dsimp only [p3]; rw [hnv, hjv]; exact top2_p3_eq x y
      have hN1eq : 6 * nr1 = 5 * x^2 + 24 * x * y + 67 * x + 24 * y^2 + 138 * y + 198 := by dsimp only [nr1]; rw [hnv, hjv]; ring
      have hN2eq : 72 * nr2 = 25 * x^4 + 240 * x^3 * y + 642 * x^3 + 816 * x^2 * y^2 + 4396 * x^2 * y + 5903 * x^2 + 1152 * x * y^3 + 9408 * x * y^2 + 25604 * x * y + 23238 * x + 576 * y^4 + 6336 * y^3 + 26124 * y^2 + 47964 * y + 33192 := by dsimp only [nr2]; rw [hnv, hjv]; ring
      have hN3eq : 6480 * nr3 = 625 * x^6 + 9000 * x^5 * y + 23025 * x^5 + 52200 * x^4 * y^2 + 267870 * x^4 * y + 341971 * x^4 + 155520 * x^3 * y^3 + 1202400 * x^3 * y^2 + 3088980 * x^3 * y + 2638539 * x^3 + 250560 * x^2 * y^4 + 2597760 * x^2 * y^3 + 10080060 * x^2 * y^2 + 17362350 * x^2 * y + 11211316 * x^2 + 207360 * x * y^5 + 2704320 * x * y^4 + 14086080 * x * y^3 + 36669180 * x * y^2 + 47761080 * x * y + 24923724 * x + 69120 * y^6 + 1088640 * y^5 + 7132320 * y^4 + 24915480 * y^3 + 49016160 * y^2 + 51549240 * y + 22653360 := by
        dsimp only [nr3]; rw [hnv, hjv]; exact top2_n3_eq x y
      have hD1eq : 6 * dr1 = 5 * x^2 + 24 * x * y + 65 * x + 24 * y^2 + 138 * y + 192 := by
        have : 6 * dr1 = 12 * nv + 6 * p1 := by dsimp only [dr1]; ring
        rw [this, hP1eq, hnv]; ring
      have hD2eq : 72 * dr2 = 25 * x^4 + 240 * x^3 * y + 622 * x^3 + 816 * x^2 * y^2 + 4300 * x^2 * y + 5599 * x^2 + 1152 * x * y^3 + 9312 * x * y^2 + 24796 * x * y + 21778 * x + 576 * y^4 + 6336 * y^3 + 25836 * y^2 + 46404 * y + 31008 := by
        have : 72 * dr2 = 72 * (nv^2 + nv * (nv - 1) / 2) + 12 * (2 * nv - 1) * (6 * p1) + 72 * p2 := by dsimp only [dr2]; ring
        rw [this, hP1eq, hP2eq, hnv]; ring
      have hD3eq : 6480 * dr3 = 625 * x^6 + 9000 * x^5 * y + 22275 * x^5 + 52200 * x^4 * y^2 + 260670 * x^4 * y + 322261 * x^4 + 155520 * x^3 * y^3 + 1177920 * x^3 * y^2 + 2946540 * x^3 * y + 2435733 * x^3 + 250560 * x^2 * y^4 + 2563200 * x^2 * y^3 + 9744540 * x^2 * y^2 + 16330830 * x^2 * y + 10187074 * x^2 + 207360 * x * y^5 + 2687040 * x * y^4 + 13803840 * x * y^3 + 35184660 * x * y^2 + 44528280 * x * y + 22394352 * x + 69120 * y^6 + 1088640 * y^5 + 7080480 * y^4 + 24379800 * y^3 + 46921320 * y^2 + 47871840 * y + 20221920 := by
        have : 6480 * dr3 = 6480 * (nv^2 * (nv - 1) / 2 + nv * (nv - 1) * (nv - 2) / 6) +
            1080 * (nv * (nv - 1) + (nv - 1) * (nv - 2) / 2) * (6 * p1) +
            90 * (2 * nv - 2) * (72 * p2) + 6480 * p3 := by dsimp only [dr3]; ring
        rw [this, hP1eq, hP2eq, hP3eq, hnv]; exact top2_d3_eq x y
      have hscale : 201553920 * (nr3 * nr1 * dr2^2 - nr2^2 * dr3 * dr1) =
          ((6480 * nr3) * (6 * nr1)) * ((72 * dr2) * (72 * dr2)) - ((72 * nr2) * (72 * nr2)) * ((6480 * dr3) * (6 * dr1)) := by ring
      exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℚ) < 201553920)).mp
        (by rw [hscale, hN1eq, hN2eq, hN3eq, hD1eq, hD2eq, hD3eq]; exact hconv)
  dsimp only
  rw [hN1, hN2, hN3]
  dsimp only [nv]
  rw [hD1, hD2, hD3]
  rw [div_pow, div_mul_div_comm, div_lt_div_iff₀ (sq_pos_of_ne_zero (mul_pos hsD hdr2).ne')
    (mul_pos (mul_pos hsD hdr3) (mul_pos hsD hdr1))]
  have hpos' : 0 < sN^2 * sD^2 * (nr3 * nr1 * dr2^2 - nr2^2 * dr3 * dr1) := by positivity
  have hid' := hankel_top2_scale sN sD nr1 nr2 nr3 dr1 dr2 dr3
  exact sub_pos.mp (by rw [hid']; exact hpos')

/-! ### Part 4: Explicit small cases n = 3 and n = 4 -/

lemma small_cases_n3_n4 (P : ℕ → ℕ → Polynomial ℚ)
    (hP0 : P 0 0 = 1)
    (hPb : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1)) =
      (X + 1) * P 0 (n+1) + (X + C ((n : ℚ) + 1)) * taylor 1 (P 0 n))
    (hPl : ∀ n j : ℕ, 2 * (j+1) ≤ n+1 →
      C ((n : ℚ) + 2 - j) * P j (n+1) + C ((j : ℚ) + 1) * P (j+1) (n+1) =
        (X + C (n : ℚ)) * taylor 1 (P j n)) :
    P 1 3 = C (2/3) + C (3/4) * X + C (7/24) * X^2 + C (1/24) * X^3 ∧
    P 2 4 = C (9/8) + C (305/288) * X + C (233/576) * X^2 + C (7/96) * X^3 + C (1/192) * X^4 ∧
    P 1 4 = C (3/4) + C (577/576) * X + C (547/1152) * X^2 + C (19/192) * X^3 + C (1/128) * X^4 ∧
    P 2 5 = C (8/3) + C (799/288) * X + C (1361/1152) * X^2 + C (593/2304) * X^3 +
      C (11/384) * X^4 + C (1/768) * X^5 := by
  have hbase_step : ∀ (n : ℕ) (A B : Polynomial ℚ),
      P 0 n = A →
      (X + C ((n : ℚ) + 2)) * taylor 1 B = (X + 1) * B + (X + C ((n : ℚ) + 1)) * taylor 1 A →
      P 0 (n + 1) = B := by
    intro n A B hA hB
    have hdiff : (X + C ((n : ℚ) + 2)) * taylor 1 (P 0 (n+1) - B) =
        (X + 1) * (P 0 (n+1) - B) := by
      have h1 := hPb n
      rw [hA] at h1
      rw [map_sub]
      linear_combination h1 - hB
    exact sub_eq_zero.mp (unique_base_step n _ hdiff)
  have hlow_step : ∀ (n j : ℕ) (A B D : Polynomial ℚ), 2 * (j+1) ≤ n+1 →
      P j n = A → P j (n+1) = B →
      C ((n : ℚ) + 2 - j) * B + C ((j : ℚ) + 1) * D = (X + C (n : ℚ)) * taylor 1 A →
      P (j+1) (n+1) = D := by
    intro n j A B D hjk hA hB hD
    have h1 := hPl n j hjk
    rw [hA, hB] at h1
    have heq : C ((j : ℚ) + 1) * (P (j+1) (n+1) - D) = 0 := by linear_combination h1 - hD
    have hne : (C ((j : ℚ) + 1) : Polynomial ℚ) ≠ 0 := by simp only [ne_eq, C_eq_zero]; positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hne)
  have h01 : P 0 1 = C (1/2) * X := hbase_step 0 1 _ hP0 (by
    apply Polynomial.funext; intro x
    simp only [taylor_apply, eval_mul, eval_add, eval_X, eval_C, eval_one, eval_comp]; ring)
  have h02 : P 0 2 = C (5/24) * X + C (1/8) * X^2 := hbase_step 1 _ _ h01 (by
    apply Polynomial.funext; intro x
    simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_comp]; ring)
  have h03 : P 0 3 = C (1/8) * X + C (5/48) * X^2 + C (1/48) * X^3 := hbase_step 2 _ _ h02 (by
    apply Polynomial.funext; intro x
    simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_comp]; ring)
  have h04 : P 0 4 = C (251/2880) * X + C (97/1152) * X^2 + C (5/192) * X^3 + C (1/384) * X^4 :=
    hbase_step 3 _ _ h03 (by
      apply Polynomial.funext; intro x
      simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_comp]; ring)
  have h05 : P 0 5 = C (19/288) * X + C (401/5760) * X^2 + C (61/2304) * X^3 +
      C (5/1152) * X^4 + C (1/3840) * X^5 := hbase_step 4 _ _ h04 (by
    apply Polynomial.funext; intro x
    simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_comp]; ring)
  have h12 : P 1 2 = C (1/2) + C (3/8) * X + C (1/8) * X^2 := hlow_step 1 0 _ _ _ (by omega) h01 h02 (by
    apply Polynomial.funext; intro x
    simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp]; ring)
  have h13 : P 1 3 = C (2/3) + C (3/4) * X + C (7/24) * X^2 + C (1/24) * X^3 :=
    hlow_step 2 0 _ _ _ (by omega) h02 h03 (by
      apply Polynomial.funext; intro x
      simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp]; ring)
  have h14 : P 1 4 = C (3/4) + C (577/576) * X + C (547/1152) * X^2 + C (19/192) * X^3 + C (1/128) * X^4 :=
    hlow_step 3 0 _ _ _ (by omega) h03 h04 (by
      apply Polynomial.funext; intro x
      simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp]; ring)
  have h15 : P 1 5 = C (4/5) + C (85/72) * X + C (919/1440) * X^2 + C (95/576) * X^3 +
      C (1/48) * X^4 + C (1/960) * X^5 := hlow_step 4 0 _ _ _ (by omega) h04 h05 (by
    apply Polynomial.funext; intro x
    simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp]; ring)
  have h24 : P 2 4 = C (9/8) + C (305/288) * X + C (233/576) * X^2 + C (7/96) * X^3 + C (1/192) * X^4 :=
    hlow_step 3 1 _ _ _ (by omega) h13 h14 (by
      apply Polynomial.funext; intro x
      simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp]; ring)
  have h25 : P 2 5 = C (8/3) + C (799/288) * X + C (1361/1152) * X^2 + C (593/2304) * X^3 +
      C (11/384) * X^4 + C (1/768) * X^5 := hlow_step 4 1 _ _ _ (by omega) h14 h15 (by
    apply Polynomial.funext; intro x
    simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp]; ring)
  exact ⟨h13, h24, h14, h25⟩

/-! ### Part 5: Main reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1.H2 := by
  intro hpos hbal hnonbal P hP0 hPb hPl n j hj hjk hp q r hr a b hab
  obtain ⟨P₀, h0, h0b, h0l, hdeg, _⟩ := triangle
  have huniq : ∀ j' k' : ℕ, 2 * j' ≤ k' → P j' k' = P₀ j' k' :=
    unique_triangle P P₀ hP0 h0 hPb h0b hPl h0l
  have hdn : (P j n).natDegree ≤ n := by rw [huniq j n (by omega)]; exact hdeg j n (by omega)
  have hlift_pos : ∀ i : ℕ, i ≤ n + 1 → 0 < ((X + C (n : ℚ)) * taylor 1 (P j n)).coeff i :=
    fun i hi => lift_pos n (by omega) (P j n) hdn hp i hi
  by_cases hn3 : n = 3
  · subst hn3
    have hj1 : j = 1 := by omega
    subst hj1
    obtain ⟨h13, h24, _, _⟩ := small_cases_n3_n4 P hP0 hPb hPl
    have hr2 : r ≤ 2 := by omega
    have hL : (X + C ((3 : ℕ) : ℚ)) * taylor 1 (P 1 3) =
        C (21/4) + C (49/8) * X + C (65/24) * X^2 + C (13/24) * X^3 + C (1/24) * X^4 := by
      rw [h13]
      apply Polynomial.funext; intro x
      simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp]; ring
    dsimp only [q]
    apply pos_form_of_log_convex
    · interval_cases r <;> rw [h24, hL] <;>
        norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    · interval_cases r <;> rw [h24, hL] <;>
        norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    · exact hab
  · by_cases hn4 : n = 4
    · subst hn4
      have hj1 : j = 1 := by omega
      subst hj1
      obtain ⟨_, _, h14, h25⟩ := small_cases_n3_n4 P hP0 hPb hPl
      have hr3 : r ≤ 3 := by omega
      have hL : (X + C ((4 : ℕ) : ℚ)) * taylor 1 (P 1 4) =
          C (28/3) + C (1649/144) * X + C (3199/576) * X^2 + C (1543/1152) * X^3 +
          C (31/192) * X^4 + C (1/128) * X^5 := by
        rw [h14]
        apply Polynomial.funext; intro x
        simp only [taylor_apply, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_comp]; ring
      dsimp only [q]
      apply pos_form_of_log_convex
      · interval_cases r <;> rw [h25, hL] <;>
          norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      · interval_cases r <;> rw [h25, hL] <;>
          norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      · exact hab
    · have hn5 : 5 ≤ n := by omega
      have htop_pos := top4_pos P hP0 hPb hPl n j hj hjk
      have hN_pos : ∀ i : ℕ, i ≤ n + 1 → 0 < (P (j+1) (n+1)).coeff i := by
        intro i hi
        by_cases hlow : i + 3 ≤ n + 1
        · exact hpos P hP0 hPb hPl n j hn5 hj hjk hp i hlow
        · rcases (show i = n - 2 ∨ i = n - 1 ∨ i = n ∨ i = n + 1 by omega) with rfl | rfl | rfl | rfl
          · exact htop_pos.2.2.2
          · exact htop_pos.2.2.1
          · exact htop_pos.2.1
          · exact htop_pos.1
      dsimp only [q]
      apply pos_form_of_log_convex
      · exact div_pos (hN_pos r (by omega)) (hlift_pos r (by omega))
      · by_cases hr1 : r = n - 1
        · subst hr1
          have h := hankel_top1 P hP0 hPb hPl n j hj hjk hp
          dsimp only at h
          rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
          exact h
        · by_cases hr2 : r = n - 2
          · subst hr2
            have h := hankel_top2 P hP0 hPb hPl n j hj hjk hp
            dsimp only at h
            rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega]
            exact h
          · have hr4 : r + 4 ≤ n + 1 := by omega
            by_cases hmid : 2 * (j + 1) = n ∨ 2 * (j + 1) = n + 1
            · exact hbal P hP0 hPb hPl n j hn5 hj hmid hp r hr4
            · exact hnonbal P hP0 hPb hPl n j hn5 hj (by omega) hp r hr4
      · exact hab

end OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1_H2_R1
