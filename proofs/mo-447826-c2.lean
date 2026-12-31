import OMAStatements.S_mo_447826_c2

section
open Nat hiding beta
open OMA.S_mo_447826_c2 Finset

def T (A : ℚ) (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range (n + 1), n.choose j * ((-A) ^ (n - j) * a j)

variable (A : ℚ) (a : ℕ → ℚ) (n : ℕ)

theorem shift : T A (fun j => a (j + 1)) n = T A a (n + 1) + A * T A a n := by
  simp only [T, sum_choose_succ_mul (fun j k => (-A) ^ k * a j), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [succ_sub (mem_range_succ_iff.1 hj), pow_succ]
  ring

theorem jmul : T A (fun j => j * a j) (n + 1) = (n + 1) * T A (fun j => a (j + 1)) n := by
  simp [T, sum_range_succ' _ (n + 1), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := add_one_mul_choose_eq n j
  qify at h
  linear_combination -((-A) ^ (n - j) * a (j + 1)) * h

def u (n : ℕ) : ℚ := (-1) ^ n * (2 * n).choose n

theorem u_rec : ((n : ℚ) + 1) * u (n + 1) = -2 * (2 * n + 1) * u n := by
  have h := succ_mul_centralBinom_succ n
  unfold centralBinom at h
  qify at h
  unfold u
  rw [pow_succ]
  linear_combination -(-1) ^ n * h

theorem final_rec (B : ℚ)
    (ha : ∀ j : ℕ, ((j : ℚ) + 1) ^ 2 * a (j + 1) = (A * j * (j + 1) + B) * a j)
    (s : ℕ → ℤ) (hs : ∀ n, (s n : ℚ) = u n * T A a n) :
    ((n : ℚ) + 2) ^ 3 * s (n + 2) =
      (2 * n + 3) * (4 * A * (n + 1) * (n + 2) + 2 * (A - B)) * s (n + 1) -
      (2 * A) ^ 2 * (n + 1) * (4 * (n + 1) ^ 2 - 1) * s n := by
  have h : T A (fun j => j * (j * a j)) (n + 2) =
      A * T A (fun j => j * a j) (n + 1) + B * T A a (n + 1) := by
    rw [eq_sub_of_add_eq (shift A _ _).symm]
    simp only [T, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    linear_combination (n + 1).choose j * (-A) ^ (n + 1 - j) * ha j
  rw [jmul, shift A (fun j => j * a j), jmul, jmul, shift, shift] at h
  have h₂ := u_rec (n + 1)
  push_cast at h h₂
  rw [hs, hs, hs]
  linear_combination ((n : ℚ) + 2) ^ 2 * T A a (n + 2) * h₂ - 2 * (2 * n + 3) * u (n + 1) * h +
    2 * (2 * n + 3) * A ^ 2 * (n + 1) * T A a n * u_rec n

def a₁ (j : ℕ) : ℚ := (3 * j).choose j * (6 * j).choose (3 * j)
def a₂ (j : ℕ) : ℚ := (2 * j).choose j * (4 * j).choose (2 * j)
def a₃ (j : ℕ) : ℚ := (2 * j).choose j * (3 * j).choose j
def a₄ (j : ℕ) : ℚ := (2 * j).choose j * (2 * j).choose j

theorem a_rec (j : ℕ) :
    (((j : ℚ) + 1) ^ 2 * a₁ (j + 1) = (432 * j * (j + 1) + 60) * a₁ j) ∧
    (((j : ℚ) + 1) ^ 2 * a₂ (j + 1) = (64 * j * (j + 1) + 12) * a₂ j) ∧
    (((j : ℚ) + 1) ^ 2 * a₃ (j + 1) = (27 * j * (j + 1) + 6) * a₃ j) ∧
    (((j : ℚ) + 1) ^ 2 * a₄ (j + 1) = (16 * j * (j + 1) + 4) * a₄ j) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := omega) only [a₁, a₂, a₃, a₄, cast_choose ℚ, ← Nat.sub_one_mul, ← Nat.sub_mul] <;>
    simp [Nat.mul_add, factorial_succ] <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_447826_c2.main := by
  intro n
  rcases n with _ | n
  · decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Rat.intCast_injective <;> push_cast [Nat.add_sub_cancel]
  · linear_combination final_rec 432 _ n 60 (fun j => (a_rec j).1) alpha
      (by intro; simp [alpha, u, T, a₁, mul_assoc, mul_left_comm])
  · linear_combination final_rec 64 _ n 12 (fun j => (a_rec j).2.1) beta
      (by intro; simp [beta, u, T, a₂, mul_assoc, mul_left_comm])
  · linear_combination final_rec 27 _ n 6 (fun j => (a_rec j).2.2.1) gamma
      (by intro; simp [gamma, u, T, a₃, mul_assoc, mul_left_comm])
  · linear_combination final_rec 16 _ n 4 (fun j => (a_rec j).2.2.2) delta
      (by intro; simp [delta, u, T, a₄, mul_assoc, mul_left_comm])
end
