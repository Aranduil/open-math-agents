import OMAReductions.R_wpc_jones_unknot_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wpc_jones_unknot_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wpc_jones_unknot
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 4 ≤ n →
    ∀ w : Word n, n + 2 ≤ w.length → Even (w.length - n) →
      (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) % 2 = (n : ℤ) % 2 →
      (∀ i : Fin n, ∃ c ∈ w, c.1 = i) →
      closesToKnot w → jones w = 1 →
      Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 4 ≤ n →
    ∀ w : Word n, n + 2 ≤ w.length → Even (w.length - n) →
      (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) % 2 = (n : ℤ) % 2 →
      (∀ i : Fin n, ∃ c ∈ w, c.1 = i) →
      closesToKnot w → jones w = 1 →
      Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩

theorem main : H1 → H2 → OMA.R_wpc_jones_unknot_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_jones_unknot_R1_H2_R1_H2_R1_H1_R1
