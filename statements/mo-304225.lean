import Mathlib
/-!
# N-th closed chain of six circles
Source: https://mathoverflow.net/questions/304225
Problem 1 as written, without unstated general-position assumptions.
There are n transitions and n+1 rows to allow the referenced row i+1.
Indices start at zero.
-/
namespace OMA.S_mo_304225
abbrev Pt := ℝ × ℝ
abbrev Circ := ℝ × ℝ × ℝ
def On (c : Circ) (p : Pt) : Prop := (p.1-c.1)^2 + (p.2-c.2.1)^2 = c.2.2^2
def Face {n : ℕ} (A : Fin (n+1) → Fin 6 → Pt) (i : Fin n) (j : Fin 5) : Prop :=
  ∃ c : Circ, On c (A i.castSucc j.castSucc) ∧ On c (A i.castSucc j.succ) ∧ On c (A i.succ j.castSucc) ∧ On c (A i.succ j.succ)
theorem main : ∀ (n : ℕ) (A : Fin (n+1) → Fin 6 → Pt) (C : Fin 3 → Circ),
  (∀ i j, On (C ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩) (A i j)) →
  (∃ c, ∀ j, On c (A 0 j)) → (∀ i j, Face A i j) →
  ∀ i : Fin n, Face A i 4 ∧ ∃ c, ∀ j, On c (A i.castSucc j) := by
  sorry
end OMA.S_mo_304225
