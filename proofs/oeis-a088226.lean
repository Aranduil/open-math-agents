import OMAStatements.S_oeis_a088226
import Mathlib

namespace OMA.A088226proof

open OMA.S_oeis_a088226 Nat

/-- The value at offset `e` past the square `k * k`. -/
def f (k e : ℕ) : ℕ := if e % 2 = 0 then e / 2 else (2 * k + 1 - e) / 2

def B (x : ℕ) : ℕ := f (sqrt x) (x - sqrt x * sqrt x)

lemma B_kd (k d : ℕ) (hd : d ≤ 2 * k) : B (k * k + d) = f k d := by
  unfold B; rw [sqrt_add_eq k (by omega)]; congr 1; omega

lemma B_step (k d j : ℕ) (hd : d ≤ 2 * k) (hj : j ≤ 3) : B (k * k + d + j) =
    if d + j ≤ 2 * k then f k (d + j) else f (k + 1) (d + j - (2 * k + 1)) := by
  split_ifs with h
  · rw [add_assoc, B_kd _ _ h]
  · have e : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
    rw [show k * k + d + j = (k + 1) * (k + 1) + (d + j - (2 * k + 1)) by omega,
      B_kd _ _ (by omega)]

lemma squares (x : ℕ) : ∃ k d, d ≤ 2*k ∧ x = k*k + d := by
  have := sqrt_le_add x
  exact ⟨sqrt x, x - sqrt x * sqrt x, by omega, (Nat.add_sub_of_le (sqrt_le x)).symm⟩

lemma key (x : ℕ) : (B (x + 3) : ℤ) = |(B (x + 2) : ℤ) - B (x + 1) - B x| := by
  obtain ⟨k, d, hd, rfl⟩ := squares x
  rw [B_step k d 3 hd (by decide), B_step k d 2 hd (by decide),
    B_step k d 1 hd (by decide), B_kd _ _ hd]
  unfold f
  rw [eq_comm, abs_eq (by positivity)]
  split_ifs <;> omega

lemma a_eq (x : ℕ) : a (x + 1) = B x ∧ a (x + 2) = B (x + 1) ∧ a (x + 3) = B (x + 2) := by
  induction x with
  | zero =>
    refine ⟨by decide, by decide, ?_⟩
    rw [show (0 : ℕ) + 2 = 1 * 1 + 1 by rfl, B_kd 1 1 (by norm_num)]; decide
  | succ x ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    change a (x + 4) = B (x + 3)
    rw [a, h1, h2, h3, key]

lemma m_kd (k d : ℕ) (hd : d ≤ 2 * k) : m (k * k + d) = 2 * f k d := by
  unfold m
  apply IsLeast.csInf_eq
  have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by ring
  constructor
  · unfold f
    split_ifs with h
    · refine ⟨⟨d / 2, by omega⟩, k, ?_⟩
      unfold Nat.dist; rw [sq]; omega
    · refine ⟨⟨(2 * k + 1 - d) / 2, by omega⟩, k + 1, ?_⟩
      unfold Nat.dist; rw [sq]; omega
  · rintro y ⟨⟨r, hr⟩, s, hs⟩
    unfold Nat.dist at hs; rw [sq] at hs
    unfold f
    rcases lt_or_ge s k with h | h
    · have bound : s * s + 2 * k ≤ k * k + 1 := by
        cases k with
        | zero => omega
        | succ k => nlinarith [Nat.mul_self_le_mul_self (show s ≤ k by omega)]
      split_ifs <;> omega
    · rcases lt_or_ge s (k + 2) with h' | h'
      · obtain rfl | rfl : s = k ∨ s = k + 1 := by omega
        all_goals split_ifs <;> omega
      · have bound : k*k + 4*k + 4 ≤ s*s := by
          nlinarith [Nat.mul_self_le_mul_self h']
        split_ifs <;> omega

lemma m_eq (x : ℕ) : m x = 2 * B x := by
  obtain ⟨k, d, hd, rfl⟩ := squares x
  rw [m_kd _ _ hd, B_kd _ _ hd]

theorem a088226 : type_of% @OMA.S_oeis_a088226.main := by
  rintro (_ | x) hn
  · omega
  rw [Nat.add_sub_cancel, m_eq, Nat.mul_div_cancel_left _ (by norm_num)]
  exact (a_eq x).1

end OMA.A088226proof

theorem OMA.solution : type_of% @OMA.S_oeis_a088226.main := OMA.A088226proof.a088226
