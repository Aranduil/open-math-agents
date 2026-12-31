import OMAReductions.R_oeis_a230140_R1
import Mathlib
-- Step oeis-a230140.R1.H1: hypothesis H1 of reduction oeis-a230140.R1
-- Credit: @walterreade

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩




def b (p : ℕ) : Prop := pr p = true ∧ pr (p + 2) = true ∧ pr (2 * p - 5) = true

instance : DecidablePred b := fun _ => instDecidableAnd

theorem B (p : ℕ) (h : b p) : OMA.S_oeis_a230140.InA230138 p :=
  ⟨pr_prime _ h.1, pr_prime _ h.2.1, pr_prime _ h.2.2⟩

theorem OMA.solution : OMA.R_oeis_a230140_R1.H1 := fun n h h1 => by
  obtain ⟨x, -, y, -, a, c, d, e, f, g, i⟩ := ((by decide +kernel : ∀ n ≤ 200, n ≤ 2 ∨ ∃ x < 6, ∃ y < 73,
    0 < x ∧ x ≤ y ∧ x + y ≤ n ∧ y ≤ n - x - y ∧ b (6 * x - 1) ∧ b (6 * y - 1) ∧
      b (6 * (n - x - y) - 1)) n h).resolve_left (by omega)
  exact ⟨x, y, _, a, c, e, by omega, B _ f, B _ g, B _ i⟩
