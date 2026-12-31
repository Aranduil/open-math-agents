import OMAStatements.S_mo_447826_c2

open OMA.S_mo_447826_c2
open Polynomial

private def weighted (a : ℕ → ℚ) (p : ℚ[X]) : ℚ :=
  p.sum fun j c => c * a j

private theorem weighted_add (a : ℕ → ℚ) (p q : ℚ[X]) :
    weighted a (p + q) = weighted a p + weighted a q := by
  unfold weighted
  apply Polynomial.sum_add_index <;> intros <;> first | apply zero_mul | apply add_mul

private theorem weighted_monomial (a : ℕ → ℚ) (j : ℕ) (c : ℚ) :
    weighted a (monomial j c) = c * a j := by
  unfold weighted
  rw [Polynomial.sum_monomial_index] <;> simp

private theorem weighted_X (a : ℕ → ℚ) (j : ℕ) : weighted a (X ^ j) = a j := by
  rw [show X ^ j = monomial j (1 : ℚ) by rw [← C_mul_X_pow_eq_monomial, map_one, one_mul],
    weighted_monomial, one_mul]

private theorem weighted_mul_C (a : ℕ → ℚ) (c : ℚ) (p : ℚ[X]) :
    weighted a (C c * p) = c * weighted a p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, weighted_add, weighted_add, hp, hq, mul_add]
  | monomial j d => rw [C_mul_monomial, weighted_monomial, weighted_monomial, mul_assoc]

private theorem weighted_sum {ι : Type*} (a : ℕ → ℚ) (s : Finset ι) (p : ι → ℚ[X]) :
    weighted a (∑ j ∈ s, p j) = ∑ j ∈ s, weighted a (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted]
  | insert j s hj ih => simp [Finset.sum_insert, hj, weighted_add, ih]

private def transformed (A : ℚ) (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), (-A) ^ (n - j) * (n.choose j : ℚ) * a j

private theorem weighted_shift (A : ℚ) (a : ℕ → ℚ) (n : ℕ) :
    weighted a ((X - C A) ^ n) = transformed A a n := by
  rw [sub_eq_add_neg, ← map_neg (C : ℚ →+* ℚ[X]), add_pow, weighted_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← map_pow (C : ℚ →+* ℚ[X]), ← map_natCast (C : ℚ →+* ℚ[X])]
  rw [show X ^ j * C ((-A) ^ (n - j)) * C (n.choose j : ℚ) =
      monomial j ((-A) ^ (n - j) * (n.choose j : ℚ)) by
    rw [mul_assoc, ← map_mul (C : ℚ →+* ℚ[X]), mul_comm (X ^ j), C_mul_X_pow_eq_monomial]]
  exact weighted_monomial _ _ _

private noncomputable def oper (A B : ℚ) (p : ℚ[X]) : ℚ[X] :=
  X ^ 2 * (X - C A) * derivative (derivative p) +
    (3 * X ^ 2 - 2 * C A * X) * derivative p + (X - C B) * p

private theorem oper_X (A B : ℚ) (n : ℕ) :
    oper A B (X ^ n) = C (((n : ℚ) + 1) ^ 2) * X ^ (n + 1) +
      C (-(A * n * (n + 1) + B)) * X ^ n := by
  rcases n with _ | _ | n
  · simp [oper]
    ring
  · simp [oper]
    ring
  · simp only [oper, derivative_X_pow, derivative_mul, derivative_natCast, derivative_C, zero_mul,
      zero_add, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      map_add, map_neg, map_sub, map_mul, map_pow, map_one, map_ofNat, derivative_one]
    push_cast
    ring

private theorem oper_annihilate (A B : ℚ) (a : ℕ → ℚ)
    (ha : ∀ j : ℕ, ((j : ℚ) + 1) ^ 2 * a (j + 1) =
        (A * j * (j + 1) + B) * a j) (p : ℚ[X]) :
    weighted a (oper A B p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : oper A B (p + q) = oper A B p + oper A B q := by
      simp only [oper, map_add, mul_add]
      ring
    rw [he, weighted_add, hp, hq, add_zero]
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial]
    have he : oper A B (C c * X ^ j) = C c * oper A B (X ^ j) := by
      simp only [oper, derivative_mul, derivative_C, zero_mul, zero_add]
      ring
    rw [he, weighted_mul_C, oper_X, weighted_add, weighted_mul_C, weighted_mul_C,
      weighted_X, weighted_X]
    rw [ha]
    ring

private theorem oper_shift (A B : ℚ) (n : ℕ) :
    oper A B ((X - C A) ^ (n + 1)) =
      C (((n : ℚ) + 2) ^ 2) * (X - C A) ^ (n + 2) +
      C (2 * A * (n + 1) * (n + 2) + A - B) * (X - C A) ^ (n + 1) +
      C (A ^ 2 * (n + 1) ^ 2) * (X - C A) ^ n := by
  have hd (k : ℕ) : derivative ((X - C A) ^ (k + 1)) =
      C ((k : ℚ) + 1) * (X - C A) ^ k := by
    simp only [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
      Nat.add_sub_cancel, mul_one, mul_comm, map_add, map_one, C_eq_natCast, Nat.cast_succ, one_mul]
  rcases n with _ | n
  · simp [oper, hd, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  · simp only [oper, hd, derivative_mul, derivative_C, zero_mul, zero_add,
      Nat.cast_succ, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, derivative_one, zero_mul, zero_add]
    repeat rw [pow_succ (X - C A) (n + 1)]
    repeat rw [pow_succ (X - C A) n]
    ring

private theorem transformed_rec (A B : ℚ) (a : ℕ → ℚ)
    (ha : ∀ j : ℕ, ((j : ℚ) + 1) ^ 2 * a (j + 1) =
        (A * j * (j + 1) + B) * a j) (n : ℕ) :
    ((n : ℚ) + 2) ^ 2 * transformed A a (n + 2) =
      -(2 * A * (n + 1) * (n + 2) + A - B) * transformed A a (n + 1) -
        A ^ 2 * (n + 1) ^ 2 * transformed A a n := by
  have h := oper_annihilate A B a ha ((X - C A) ^ (n + 1))
  rw [oper_shift, weighted_add, weighted_add, weighted_mul_C, weighted_mul_C,
    weighted_mul_C, weighted_shift, weighted_shift, weighted_shift] at h
  linarith only [h]

private def fact (n : ℕ) : ℚ := n.factorial

private theorem fact_succ (n : ℕ) : fact (n + 1) = ((n : ℚ) + 1) * fact n := by
  simp [fact, Nat.factorial_succ]

private theorem fact_ne (n : ℕ) : fact n ≠ 0 := by
  unfold fact
  exact_mod_cast (Nat.factorial_ne_zero n)

private theorem choose_fact (n k t : ℕ) (h : n = k + t) :
    (n.choose k : ℚ) = fact n / (fact k * fact t) := by
  have hk : k ≤ n := by omega
  have ht : n - k = t := by omega
  apply (eq_div_iff (mul_ne_zero (fact_ne _) (fact_ne _))).2
  have he := Nat.choose_mul_factorial_mul_factorial hk
  rw [ht] at he
  unfold fact
  push_cast
  exact_mod_cast (show n.choose k * (k.factorial * t.factorial) = n.factorial by
    simpa only [mul_assoc] using he)

private def a₁ (j : ℕ) : ℚ := ((3 * j).choose j : ℚ) * ((6 * j).choose (3 * j) : ℚ)
private def a₂ (j : ℕ) : ℚ := ((2 * j).choose j : ℚ) * ((4 * j).choose (2 * j) : ℚ)
private def a₃ (j : ℕ) : ℚ := ((2 * j).choose j : ℚ) * ((3 * j).choose j : ℚ)
private def a₄ (j : ℕ) : ℚ := ((2 * j).choose j : ℚ) * ((2 * j).choose j : ℚ)

private theorem choose_two (j : ℕ) : ((2 * j).choose j : ℚ) = fact (2 * j) / (fact j * fact j) :=
  choose_fact _ _ _ (by omega)

private theorem a₁_fact (j : ℕ) : a₁ j = fact (6 * j) / (fact j * fact (2 * j) * fact (3 * j)) := by
  rw [a₁, choose_fact (3 * j) j (2 * j) (by omega),
    choose_fact (6 * j) (3 * j) (3 * j) (by omega)]
  field_simp [fact_ne]

private theorem a₂_fact (j : ℕ) : a₂ j = fact (4 * j) / (fact j ^ 2 * fact (2 * j)) := by
  rw [a₂, choose_two, choose_fact (4 * j) (2 * j) (2 * j) (by omega)]
  field_simp [fact_ne]

private theorem a₃_fact (j : ℕ) : a₃ j = fact (3 * j) / fact j ^ 3 := by
  rw [a₃, choose_two, choose_fact (3 * j) j (2 * j) (by omega)]
  field_simp [fact_ne]

private theorem a₄_fact (j : ℕ) : a₄ j = fact (2 * j) ^ 2 / fact j ^ 4 := by
  rw [a₄, choose_two]
  field_simp [fact_ne]

private theorem fact_offsets (k : ℕ) :
    fact (k + 2) = ((k : ℚ) + 2) * ((k : ℚ) + 1) * fact k ∧
    fact (k + 3) = ((k : ℚ) + 3) * ((k : ℚ) + 2) * ((k : ℚ) + 1) * fact k ∧
    fact (k + 4) = ((k : ℚ) + 4) * ((k : ℚ) + 3) * ((k : ℚ) + 2) *
      ((k : ℚ) + 1) * fact k ∧
    fact (k + 6) = ((k : ℚ) + 6) * ((k : ℚ) + 5) * ((k : ℚ) + 4) *
      ((k : ℚ) + 3) * ((k : ℚ) + 2) * ((k : ℚ) + 1) * fact k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [show k + 6 = k + 5 + 1 by omega, show k + 5 = k + 4 + 1 by omega,
      show k + 4 = k + 3 + 1 by omega, show k + 3 = k + 2 + 1 by omega,
      show k + 2 = k + 1 + 1 by omega, fact_succ, Nat.cast_add, Nat.cast_one] <;>
    ring

private theorem a_rec (j : ℕ) :
    (((j : ℚ) + 1) ^ 2 * a₁ (j + 1) = (432 * j * (j + 1) + 60) * a₁ j) ∧
    (((j : ℚ) + 1) ^ 2 * a₂ (j + 1) = (64 * j * (j + 1) + 12) * a₂ j) ∧
    (((j : ℚ) + 1) ^ 2 * a₃ (j + 1) = (27 * j * (j + 1) + 6) * a₃ j) ∧
    (((j : ℚ) + 1) ^ 2 * a₄ (j + 1) = (16 * j * (j + 1) + 4) * a₄ j) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [a₁_fact, a₂_fact, a₃_fact, a₄_fact, Nat.mul_add, Nat.mul_one,
      (fact_offsets _).1, (fact_offsets _).2.1, (fact_offsets _).2.2.1,
      (fact_offsets _).2.2.2, fact_succ, Nat.cast_mul, Nat.cast_ofNat] <;>
    field_simp (disch := first | positivity | apply fact_ne) <;> push_cast <;> ring

private def u (n : ℕ) : ℚ := (-1) ^ n * ((2 * n).choose n : ℚ)

private theorem u_rec (n : ℕ) :
    ((n : ℚ) + 1) * u (n + 1) = -2 * (2 * n + 1) * u n := by
  rw [u, u, choose_two, choose_two]
  simp only [pow_succ (-1 : ℚ) n, Nat.mul_add, Nat.mul_one,
    (fact_offsets _).1, fact_succ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp (disch := first | positivity | apply fact_ne) <;> push_cast <;> ring

private theorem final_rec (A B : ℚ) (a : ℕ → ℚ)
    (ha : ∀ j : ℕ, ((j : ℚ) + 1) ^ 2 * a (j + 1) =
        (A * j * (j + 1) + B) * a j) (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * (u (n + 2) * transformed A a (n + 2)) =
      (2 * (n + 1) + 1) * (4 * A * (n + 1) ^ 2 + 4 * A * (n + 1) + 2 * (A - B)) *
        (u (n + 1) * transformed A a (n + 1)) -
      (2 * A) ^ 2 * (n + 1) * (4 * (n + 1) ^ 2 - 1) * (u n * transformed A a n) := by
  let b := transformed A a
  have h₁ := u_rec n
  have h₂ := u_rec (n + 1)
  have h₃ := transformed_rec A B a ha n
  change (n + 2 : ℚ) ^ 3 * (u (n + 2) * b (n + 2)) = _
  change _ * b (n + 2) = _ at h₃
  push_cast at h₂
  calc
    _ = ((n + 1 : ℚ) + 1) * u (n + 2) * (((n : ℚ) + 2) ^ 2 * b (n + 2)) := by ring
    _ = _ := by
      rw [h₂, h₃]
      change _ = _ - _ * (u n * b n)
      linear_combination
        (2 * (2 * ((n : ℚ) + 1) + 1) * A ^ 2 * ((n : ℚ) + 1) * b n) * h₁

private theorem cast_sequences (n : ℕ) :
    (alpha n : ℚ) = u n * transformed 432 a₁ n ∧ (beta n : ℚ) = u n * transformed 64 a₂ n ∧
    (gamma n : ℚ) = u n * transformed 27 a₃ n ∧ (delta n : ℚ) = u n * transformed 16 a₄ n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [alpha, beta, gamma, delta, u, transformed, a₁, a₂, a₃, a₄, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_447826_c2.main := by
  intro n
  cases n with
  | zero => norm_num [alpha, beta, gamma, delta, Finset.sum_range_succ, Nat.choose_succ_succ]
  | succ n =>
    have h₁ := final_rec 432 60 a₁ (fun j => (a_rec j).1) n
    have h₂ := final_rec 64 12 a₂ (fun j => (a_rec j).2.1) n
    have h₃ := final_rec 27 6 a₃ (fun j => (a_rec j).2.2.1) n
    have h₄ := final_rec 16 4 a₄ (fun j => (a_rec j).2.2.2) n
    simp only [← (cast_sequences _).1] at h₁
    simp only [← (cast_sequences _).2.1] at h₂
    simp only [← (cast_sequences _).2.2.1] at h₃
    simp only [← (cast_sequences _).2.2.2] at h₄
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Rat.intCast_injective <;>
      push_cast <;> first
      | linear_combination h₁
      | linear_combination h₂
      | linear_combination h₃
      | linear_combination h₄
