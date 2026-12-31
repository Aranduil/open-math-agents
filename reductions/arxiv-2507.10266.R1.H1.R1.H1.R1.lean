import OMAReductions.R_arxiv_2507_10266_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_arxiv_2507_10266_R1_H1_R1_H1_R1

open OMA.S_arxiv_2507_10266

def H1 : Prop :=
  ∀ n Δ : ℕ, n ≤ 150 → ∀ (D : Digraph n),
    (∀ v, ¬ D v v) →
    9 ≤ Δ →
    Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    ¬ ContainsObstruction D Δ →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ inDegree D v ∧ inDegree D v ≤ Δ + 1 ∧
      Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ + 1 ∧
      inDegree D v * outDegree D v ≤ Δ ^ 2) →
    (∀ u w, D u w →
      DiColorable (fun x y => D x y ∧ ¬ (x = u ∧ y = w)) (Δ - 1)) →
    (∀ u w, D u w → ¬ D w u →
      (∃ x, D w x ∧ ¬ D x w) ∧ (∃ y, D y u ∧ ¬ D u y)) →
    DiColorable D (Δ - 1)

def H2 : Prop :=
  ∀ n Δ : ℕ, 150 < n → n ≤ 300 → ∀ (D : Digraph n),
    (∀ v, ¬ D v v) →
    9 ≤ Δ →
    Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    ¬ ContainsObstruction D Δ →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ inDegree D v ∧ inDegree D v ≤ Δ + 1 ∧
      Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ + 1 ∧
      inDegree D v * outDegree D v ≤ Δ ^ 2) →
    (∀ u w, D u w →
      DiColorable (fun x y => D x y ∧ ¬ (x = u ∧ y = w)) (Δ - 1)) →
    (∀ u w, D u w → ¬ D w u →
      (∃ x, D w x ∧ ¬ D x w) ∧ (∃ y, D y u ∧ ¬ D u y)) →
    DiColorable D (Δ - 1)

theorem main : H1 → H2 → OMA.R_arxiv_2507_10266_R1_H1_R1.H1 := by
  intro h1 h2 n Δ hhi
  by_cases h : n ≤ 150
  · exact h1 n Δ h
  · exact h2 n Δ (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2507_10266_R1_H1_R1_H1_R1
