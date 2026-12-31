import OMAStatements.S_oeis_a001481
import Mathlib.Tactic

-- First proof: @anmolspace (#9224). Lean statement: @eliayousf (#1206).
open OMA.S_oeis_a001481 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001481.main := by
  have sq4 (x : ℕ) : x ^ 2 % 4 = x % 2 := by
    rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases x % 4 <;> omega
  have mod4 (n : ℕ) (hn : SumTwoSquares n) : n % 4 ≠ 3 := by
    obtain ⟨x, y, rfl⟩ := hn
    have := sq4 x
    have := sq4 y
    omega
  have half (a : ℕ) (ha : SumTwoSquares a) (he : a % 2 = 0) : SumTwoSquares (a / 2) := by
    obtain ⟨x, y, rfl⟩ := ha
    wlog h : y ≤ x generalizing x y
    · rw [add_comm]
      exact this y x (by simpa only [add_comm] using he) (by omega)
    have := sq4 x
    have := sq4 y
    obtain ⟨d, rfl⟩ : ∃ d, x = y + 2*d := ⟨(x-y)/2, by omega⟩
    refine ⟨y+d, d, ?_⟩
    symm
    apply Nat.div_eq_of_eq_mul_left <;> first | decide | ring
  intro a b k hk
  induction k, hk using Nat.le_induction generalizing a b with
  | base => norm_num; omega
  | succ k hk ih =>
    intro hab ha hb h
    have := mod4 a ha
    have := mod4 b hb
    have hd : 2 ∣ 2^k := dvd_pow_self 2 (by omega)
    rw [pow_succ] at h
    have := ih (a/2) (b/2) (by omega) (half a ha (by omega)) (half b hb (by omega)) (by omega)
    omega
