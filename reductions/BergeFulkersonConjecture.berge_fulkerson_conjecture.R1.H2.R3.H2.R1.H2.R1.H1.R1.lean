import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1_H2_R1_H1_R1

open SimpleGraph BergeFulkersonConjecture

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 6 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 (Fin n) → Fin 3,
      ∀ v : Fin n, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    (¬ ∃ φ : Sym2 (Fin n) → Sym2 PetersenVertex, ∀ v : Fin n, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 6 ≤ n → Even n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → IsCubic G → G.IsBridgeless →
    (¬ ∃ c : Sym2 (Fin n) → Fin 3,
      ∀ v : Fin n, Set.InjOn c (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    (¬ ∃ φ : Sym2 (Fin n) → Sym2 PetersenVertex, ∀ v : Fin n, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin n)))) →
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R3_H2_R1_H2_R1_H1_R1
