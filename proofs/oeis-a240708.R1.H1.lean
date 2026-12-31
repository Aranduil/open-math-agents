import OMAReductions.R_oeis_a240708_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩




def b (x : ℕ) : Prop :=
  pr x = true ∧ ∃ d ∈ ({2, 4, 6} : Finset ℕ), pr (x + d) = true ∨ (d < x ∧ pr (x - d) = true)

instance : DecidablePred b := fun _ => instDecidableAnd

theorem B (x : ℕ) (h : b x) : OMA.S_oeis_a240708.IsA240699 x :=
  ⟨pr_prime _ h.1, h.2.imp fun _ => And.imp_right (Or.imp (pr_prime _) (And.imp_right (pr_prime _)))⟩

theorem OMA.solution : OMA.R_oeis_a240708_R1.H1 := fun n h h1 => by
  obtain ⟨p, -, a, c, d⟩ := ((by decide +kernel : ∀ n ≤ 300, n < 3 ∨ ∃ p < 48, p ≤ 2 * n ∧ b p ∧
    b (2 * n - p)) n h).resolve_left (by omega)
  exact ⟨p, _, B _ c, B _ d, by omega⟩
