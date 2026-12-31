import OMAReductions.R_mse_4946715_R1

-- Reduction of mse-4946715.R1.H3 for the orbit starting at 1.
-- Count the first n original steps. Write O for the odd inputs, D = n - O
-- for the halvings and R for the inputs congruent to 115 modulo 1024.
-- The last class is exactly where 1024 divides 837*x + 1, since
-- 837*115 + 1 = 94*1024 and 837 is odd. Such a step starts a run
-- of at least ten halvings. All counts include unfinished runs.

namespace OMA.R_mse_4946715_R1_H3_R1

open OMA.S_mse_4946715

-- Frequency. There are prefixes with arbitrarily large O - 256*R.
def H1 : Prop :=
  ∀ K : ℕ, ∃ n : ℕ,
    K + 256 * (∑ i ∈ Finset.range n, if f^[i] 1 % 1024 = 115 then 1 else 0) ≤
      (∑ i ∈ Finset.range n, f^[i] 1 % 2)

-- Cumulative cost. Allow nine halvings per odd input, a further 128
-- per long run and one fixed reserve for the entire prefix.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    n ≤ 10 * (∑ i ∈ Finset.range n, f^[i] 1 % 2) +
      128 * (∑ i ∈ Finset.range n, if f^[i] 1 % 1024 = 115 then 1 else 0) + C

-- Squaring gives a half-bit margin using only natural numbers.
lemma step_bound (x : ℕ) : x ^ 2 * 2 ^ (21 * (x % 2)) ≤ 2 ^ 2 * (f x) ^ 2 := by
  unfold f
  split
  · rename_i he
    have hx : x = 2 * (x / 2) := by omega
    rw [he, Nat.mul_zero, pow_zero, mul_one]
    apply le_of_eq
    calc
      x ^ 2 = (2 * (x / 2)) ^ 2 := congrArg (fun z : ℕ => z ^ 2) hx
      _ = 2 ^ 2 * (x / 2) ^ 2 := mul_pow _ _ _
  · have ho : x % 2 = 1 := by omega
    rw [ho]
    calc
      x ^ 2 * 2 ^ (21 * 1) ≤ x ^ 2 * (2 ^ 2 * 837 ^ 2) :=
        Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ 2 * (837 * x) ^ 2 := by ring
      _ ≤ 2 ^ 2 * (837 * x + 1) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 2)

lemma orbit_bound (n : ℕ) :
    (2 : ℕ) ^ (21 * (∑ i ∈ Finset.range n, f^[i] 1 % 2)) ≤
      2 ^ (2 * n) * (f^[n] 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add 21, pow_add, Function.iterate_succ_apply',
      Nat.mul_succ 2 n, pow_add (2 : ℕ) (2 * n) 2]
    apply le_trans (Nat.mul_le_mul_right _ ih)
    simpa only [mul_assoc] using
      Nat.mul_le_mul_left ((2 : ℕ) ^ (2 * n)) (step_bound (f^[n] 1))

theorem main : H1 → H2 → OMA.R_mse_4946715_R1.H3 := by
  intro hf hc
  obtain ⟨C, cost⟩ := hc
  refine ⟨1, by decide, ?_, ?_⟩
  · intro n
    have hp : 0 < (2 : ℕ) ^ (2 * n) * (f^[n] 1) ^ 2 :=
      lt_of_lt_of_le (by positivity) (orbit_bound n)
    by_contra h
    have hz : f^[n] 1 = 0 := by omega
    rw [hz] at hp
    norm_num at hp
  · intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    obtain ⟨n, hn⟩ := hf (M ^ 2 + 2 * C)
    have hc' := cost n
    have hexp : 2 * n + M ^ 2 ≤ 21 * (∑ i ∈ Finset.range n, f^[i] 1 % 2) := by
      omega
    have hb := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp).trans (orbit_bound n)
    rw [pow_add] at hb
    have hl : (2 : ℕ) ^ (M ^ 2) ≤ (f^[n] 1) ^ 2 :=
      Nat.le_of_mul_le_mul_left hb (by positivity)
    have hu : f^[n] 1 ≤ M := hM ⟨n, rfl⟩
    exact (not_lt_of_ge (hl.trans (Nat.pow_le_pow_left hu 2))) Nat.lt_two_pow_self

end OMA.R_mse_4946715_R1_H3_R1
