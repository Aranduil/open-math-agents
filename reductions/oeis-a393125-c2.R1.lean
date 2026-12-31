import OMAStatements.S_oeis_a393125_c2

-- Reduction oeis-a393125-c2.R1 of A393125, the 5x+1 orbit from 7.
-- Credit: @thatoneguy006

namespace OMA.R_oeis_a393125_c2_R1

open OMA.S_oeis_a393125_c2

-- For odd inputs, the last decimal digit determines the number
-- of previous halvings modulo four, represented in {1,2,3,4}.
-- Use a bounded excess to allow for the initial segment.
def H1 : Prop :=
  let w : ℕ → ℕ := fun d =>
    if d = 1 then 4 else if d = 3 then 1 else if d = 7 then 3 else if d = 9 then 2 else 0
  ∃ C : ℕ, ∀ n : ℕ,
    5 * (∑ i ∈ Finset.range n, w (f^[i] 7 % 10)) ≤
      9 * (∑ i ∈ Finset.range n, if f^[i] 7 % 2 = 1 then 1 else 0) + C

-- An input 12 modulo 20 records a further group of four halvings.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ,
    8 * (∑ i ∈ Finset.range n, if f^[i] 7 % 20 = 12 then 1 else 0) ≤
      (∑ i ∈ Finset.range n, if f^[i] 7 % 2 = 1 then 1 else 0) + D

lemma avoids_five (n : ℕ) : f^[n] 7 % 5 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Function.iterate_succ_apply', f]
    split <;> omega

-- The local accounting identity depends only on the input modulo 20.
-- The endpoint potential keeps it valid even partway through a run.
lemma tally (w v : ℕ → ℕ) (start : v 7 = 3)
    (row : ∀ d : Fin 20, d.val % 5 ≠ 0 →
      1 + v (d.val % 10) =
        (if d.val % 2 = 1 then 1 else 0) + w (d.val % 10) +
        4 * (if d.val = 12 then 1 else 0) + v (f d.val % 10)) (n : ℕ) :
    n + 3 = (∑ i ∈ Finset.range n, if f^[i] 7 % 2 = 1 then 1 else 0) +
      (∑ i ∈ Finset.range n, w (f^[i] 7 % 10)) +
      4 * (∑ i ∈ Finset.range n, if f^[i] 7 % 20 = 12 then 1 else 0) +
      v (f^[n] 7 % 10) := by
  have localStep (x : ℕ) (hx : x % 5 ≠ 0) :
      1 + v (x % 10) =
        (if x % 2 = 1 then 1 else 0) + w (x % 10) +
        4 * (if x % 20 = 12 then 1 else 0) + v (f x % 10) := by
    have parity := Nat.mod_mod_of_dvd x (by decide : 2 ∣ 20)
    have modFive := Nat.mod_mod_of_dvd x (by decide : 5 ∣ 20)
    have modTen := Nat.mod_mod_of_dvd x (by decide : 10 ∣ 20)
    have nextDigit : f (x % 20) % 10 = f x % 10 := by
      unfold f
      rw [parity]
      split <;> omega
    have e := row ⟨x % 20, by omega⟩ (by change x % 20 % 5 ≠ 0; rwa [modFive])
    change 1 + v (x % 20 % 10) =
        (if x % 20 % 2 = 1 then 1 else 0) + w (x % 20 % 10) +
        4 * (if x % 20 = 12 then 1 else 0) + v (f (x % 20) % 10) at e
    rwa [modTen, parity, nextDigit] at e
  induction n with
  | zero => simpa using start.symm
  | succ n ih =>
    have e := localStep (f^[n] 7) (avoids_five n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Function.iterate_succ_apply']
    omega

-- Multiply through by two at every step. Each odd input contributes
-- a factor of at least ten to the resulting product.
lemma growth (n : ℕ) :
    7 * 10 ^ (∑ i ∈ Finset.range n, if f^[i] 7 % 2 = 1 then 1 else 0) ≤
      2 ^ n * f^[n] 7 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_add, ← mul_assoc, pow_succ, Function.iterate_succ_apply']
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    rw [mul_assoc, mul_assoc]
    apply Nat.mul_le_mul_left
    by_cases odd : f^[n] 7 % 2 = 1
    · rw [f, if_pos odd, if_pos odd, pow_one]
      omega
    · rw [f, if_neg odd, if_neg odd, pow_zero, mul_one]
      omega

-- 10^10 / 2^33 is greater than 8/7. A linear gain suffices.
lemma gain (m : ℕ) : (m + 7) * 2 ^ (33 * m) ≤ 7 * 10 ^ (10 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : (m + 1 + 7) * 2 ^ 33 ≤ (m + 7) * 10 ^ 10 := by
      norm_num <;> omega
    rw [Nat.mul_succ 33 m, Nat.mul_succ 10 m, pow_add, pow_add]
    calc
      _ = ((m + 1 + 7) * 2 ^ 33) * 2 ^ (33 * m) := by ac_rfl
      _ ≤ ((m + 7) * 10 ^ 10) * 2 ^ (33 * m) := Nat.mul_le_mul_right _ step
      _ = ((m + 7) * 2 ^ (33 * m)) * 10 ^ 10 := by ac_rfl
      _ ≤ (7 * 10 ^ (10 * m)) * 10 ^ 10 := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393125_c2.main := by
  rintro ⟨C, hw⟩ ⟨D, hr⟩ ⟨B, bound⟩
  let w : ℕ → ℕ := fun d =>
    if d = 1 then 4 else if d = 3 then 1 else if d = 7 then 3 else if d = 9 then 2 else 0
  let v : ℕ → ℕ := fun d =>
    if d % 5 = 1 then (if d % 2 = 1 then 4 else 0)
    else if d % 5 = 2 then 3 else if d % 5 = 3 then 1 else 2
  let K := 2 * C + 5 * D + 1
  let m := 2 ^ K * B
  let n := 33 * m + K
  have count : 10 * m ≤ (∑ i ∈ Finset.range n, if f^[i] 7 % 2 = 1 then 1 else 0) := by
    have h := tally w v (by rfl) (by unfold w v; decide) n
    have h₁ := hw n
    change 5 * (∑ i ∈ Finset.range n, w (f^[i] 7 % 10)) ≤
      9 * (∑ i ∈ Finset.range n, if f^[i] 7 % 2 = 1 then 1 else 0) + C at h₁
    have h₂ := hr n
    have last : v (f^[n] 7 % 10) ≤ 4 := by unfold v; split_ifs <;> decide
    have hn : n = 33 * m + (2 * C + 5 * D + 1) := rfl
    omega
  have capped : f^[n] 7 ≤ B := bound ⟨n, rfl⟩
  have impossible : (m + 7) * 2 ^ (33 * m) ≤ m * 2 ^ (33 * m) := by
    calc
      _ ≤ 7 * 10 ^ (10 * m) := gain m
      _ ≤ 7 * 10 ^ (∑ i ∈ Finset.range n, if f^[i] 7 % 2 = 1 then 1 else 0) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) count)
      _ ≤ 2 ^ n * f^[n] 7 := growth n
      _ ≤ 2 ^ n * B := Nat.mul_le_mul_left _ capped
      _ = m * 2 ^ (33 * m) := by
        change 2 ^ (33 * m + K) * B = (2 ^ K * B) * 2 ^ (33 * m)
        rw [pow_add]
        ac_rfl
  have := Nat.le_of_mul_le_mul_right impossible (by positivity)
  omega

end OMA.R_oeis_a393125_c2_R1
