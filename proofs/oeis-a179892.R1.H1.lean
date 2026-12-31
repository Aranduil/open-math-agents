import OMAReductions.R_oeis_a179892_R1
import Mathlib
-- Step oeis-a179892.R1.H1: hypothesis H1 of reduction oeis-a179892.R1
-- Credit: @circular-reference-101
-- H1 := ∀ n : ℕ, n ≤ 300 →     (19 ≤ n → Odd n →     ∃ p q r : ℕ,     IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧     p < q ∧ q < r ∧ p + q + r = n)

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩




def b (x : ℕ) : Prop := pr x = true ∧ (pr (x + 2) = true ∨ (3 ≤ x ∧ pr (x - 2) = true))

instance : DecidablePred b := fun _ => instDecidableAnd

theorem B (x : ℕ) (h : b x) : OMA.S_oeis_a179892.IsTwinPrimeMember x :=
  ⟨pr_prime _ h.1, h.2.imp (pr_prime _) (And.imp_right (pr_prime _))⟩

theorem OMA.solution : OMA.R_oeis_a179892_R1.H1 := fun n h h1 e => by
  obtain ⟨p, -, q, -, a, c, d, f, g, i⟩ := (((by decide +kernel : ∀ n ≤ 300, n < 19 ∨ n % 2 = 0 ∨ ∃ p < 12,
    ∃ q < 74, p < q ∧ p + q ≤ n ∧ q < n - p - q ∧ b p ∧ b q ∧
      b (n - p - q)) n h).resolve_left (by omega)).resolve_left (by have := Nat.odd_iff.1 e; omega)
  exact ⟨p, q, _, B _ f, B _ g, B _ i, a, d, by omega⟩
