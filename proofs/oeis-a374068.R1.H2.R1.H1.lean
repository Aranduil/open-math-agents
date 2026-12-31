import OMAReductions.R_oeis_a374068_R1_H2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex

-- Multiply the degree-two binomial bound by x^2 to keep natural numbers.
private lemma gain (x d k : ℕ) :
    x^k * (x^2 + d * (x*k + d*k.choose 2)) ≤ (x+d)^k * x^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, pow_succ x k, pow_succ (x+d) k]
    calc
      _ ≤ x^k * (x^2 + d * (x*k + d*k.choose 2)) * (x+d) := by
        nlinarith only [Nat.zero_le (x^k * d^3 * k.choose 2)]
      _ ≤ _ := by simpa only [mul_right_comm _ (x^2) (x+d)] using Nat.mul_le_mul_right (x+d) ih

-- For k ≥ 1 and t = x/(x+d) in [0,1], the geometric sum
-- 1+t+...+t^(k-1) is at most 1+(k-1)t.
private lemma loss (x d k : ℕ) :
    (x+d)^k * ((x+d)^2 + d^2 * (k-1)) ≤
      x^k * (x+d)^2 + (x+d)^k * d * (x+d) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_sub_cancel, pow_succ x k, pow_succ (x+d) k]
    nlinarith only [Nat.mul_le_mul_right x ih, Nat.zero_le ((x+d)^k * x * d^2 * (k-1))]

theorem OMA.solution : OMA.R_oeis_a374068_R1_H2_R1.H1 := by
  intro x y a b _ hxy
  let d := y - x
  have hd : x + d = y := Nat.add_sub_of_le hxy.le
  dsimp only
  rcases le_total b a with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right b k),
      Nat.zero_sub, mul_zero, add_zero, pow_add]
    have g := gain x d k
    rw [hd] at g
    unfold d at g
    convert Nat.mul_le_mul_left (x^b * y^b * y^2) g using 1 <;> ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right a k),
      Nat.choose_zero_succ, mul_zero, zero_add, add_zero, pow_add]
    have g := loss x d k
    rw [hd] at g
    unfold d at g
    convert Nat.mul_le_mul_left (x^a * y^a * x^2) g using 1 <;> ring
