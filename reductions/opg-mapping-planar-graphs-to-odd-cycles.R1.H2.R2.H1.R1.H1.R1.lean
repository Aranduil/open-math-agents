import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2_H1_R1_H1_R1

open Finset SimpleGraph OMA.S_opg_mapping_planar_graphs_to_odd_cycles

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth → ¬ G.Colorable 2 →
    ∃ (n m : ℕ) (D : SimpleGraph (Fin n)) (s t : Fin m → V) (l r : Fin m → Fin n),
      IsPlanar D ∧ (∀ e, l e = r e ∨ D.Adj (l e) (r e)) ∧
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 * k ≤ ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) ∧
      (∀ u v, G.Adj u v → ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u)) ∧
      ∃ (P : V → Fin m → ℤ) (C : Fin m → Fin n → ℤ), ∀ i j,
        (if i = j then (1 : ℤ) else 0) =
          (P (s i) j - P (t i) j) + (C i (l j) - C i (r j))

/- A cut discrepancy problem on planar supports. Only the parity and sums of
the vertex charges are prescribed. No orientation or primal graph is given. -/

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth → ¬ G.Colorable 2 →
    ∃ (n m : ℕ) (D : SimpleGraph (Fin n)) (s t : Fin m → V) (l r : Fin m → Fin n),
      IsPlanar D ∧ (∀ e, l e = r e ∨ D.Adj (l e) (r e)) ∧
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 * k ≤ ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) ∧
      (∀ u v, G.Adj u v → ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u)) ∧
      ∃ (P : V → Fin m → ℤ) (C : Fin m → Fin n → ℤ), ∀ i j,
        (if i = j then (1 : ℤ) else 0) =
          (P (s i) j - P (t i) j) + (C i (l j) - C i (r j))

/- A cut discrepancy problem on planar supports. Only the parity and sums of
the vertex charges are prescribed. No orientation or primal graph is given. -/

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2_H1_R1_H1_R1
