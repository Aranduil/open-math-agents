import OMAReductions.R_OeisA259667_conjecture_2_R1_H1_R2
import Mathlib

lemma D (i : ℕ) : ∀ x : ℕ, 0 < x / 3 ^ i → x / 3 ^ i % 3 ∈ Nat.digits 3 x := by
  induction i with
  | zero =>
    intro x hx
    simp only [pow_zero, Nat.div_one] at hx ⊢
    rw [Nat.digits_def' (by norm_num) hx]
    exact List.mem_cons_self ..
  | succ i ih =>
    intro x hx
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hx ⊢
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero (by rintro rfl; simp at hx))]
    exact List.mem_cons_of_mem _ (ih _ hx)

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R1_H1_R2.H2 := by
  intro j hj _ hr
  have h1 : 4 ^ j % 729 = 4 ^ (j % 243) % 729 := by
    conv_lhs => rw [← Nat.div_add_mod j 243, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h2 := (by decide +kernel : ∀ r ∈ ([27, 39, 48, 85, 91, 112, 117, 118, 156, 162, 163, 174, 175, 190, 202, 225] : List ℕ), 4 ^ r % 729 / 243 = 2) _ hr
  have h3 : 4 ^ 5 ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 4 ^ j = x at *
  have := D 5 x (by norm_num; omega)
  norm_num at this
  rwa [show x / 243 % 3 = 2 by omega] at this
