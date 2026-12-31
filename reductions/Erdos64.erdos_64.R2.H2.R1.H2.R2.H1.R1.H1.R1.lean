import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H2_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R2_H1_R1_H1_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    9 ≤ n →
    3 ≤ G.minDegree →
    2 * n < 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b, G.Adj a b → G.degree a = 3 → G.degree b = 3 →
      (∀ z, G.Adj a z → z ≠ b → G.degree z ≠ 3) →
      (∀ z, G.Adj b z → z ≠ a → G.degree z ≠ 3) →
      ∃ v, G.degree v = 4 ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∀ a, ∃ b z, G.Adj a b ∧ G.Adj b z ∧ z ≠ a ∧ ¬ G.Adj a z ∧ G.degree z = 3) →
    (∀ parts : Finset (Finset (Fin n)),
      (∀ C ∈ parts, ∀ D ∈ parts, C ≠ D → Disjoint C D) →
      (∀ C ∈ parts, C.Nonempty ∧ (∃ x, x ∉ C) ∧
        ∀ ⦃u w⦄, u ∈ C → G.Adj u w → G.degree w = 3 → w ∈ C) →
      parts.card ≤ 2 * (univ.filter (fun v => G.degree v = 4)).card +
        (univ.filter (fun v => 5 ≤ G.degree v)).card) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3 ∧
      ∃ x ∉ ({a, b, c} : Finset (Fin n)), G.degree x = 3 ∧
        (∃ u ∈ ({a, b, c} : Finset (Fin n)), G.Adj u x) ∧
        ∃ z ∉ insert x ({a, b, c} : Finset (Fin n)), G.degree z = 3 ∧
          ∃ w ∈ insert x ({a, b, c} : Finset (Fin n)), G.Adj w z) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    9 ≤ n →
    3 ≤ G.minDegree →
    2 * n < 3 * (univ.filter (fun x => G.degree x = 3)).card →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b, G.Adj a b → G.degree a = 3 → G.degree b = 3 →
      (∀ z, G.Adj a z → z ≠ b → G.degree z ≠ 3) →
      (∀ z, G.Adj b z → z ≠ a → G.degree z ≠ 3) →
      ∃ v, G.degree v = 4 ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
      (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
      ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
    (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2 * m) ↪ Fin n,
      (∀ i, G.Adj (e i) (e (i + 1))) →
      ¬ (∀ i : Fin m, G.Adj (e ⟨2 * i.val, by omega⟩)
        (e ⟨2 * (i + 1).val, by have := (i + 1).isLt; omega⟩))) →
    (∀ a, ∃ b z, G.Adj a b ∧ G.Adj b z ∧ z ≠ a ∧ ¬ G.Adj a z ∧ G.degree z = 3) →
    (∀ parts : Finset (Finset (Fin n)),
      (∀ C ∈ parts, ∀ D ∈ parts, C ≠ D → Disjoint C D) →
      (∀ C ∈ parts, C.Nonempty ∧ (∃ x, x ∉ C) ∧
        ∀ ⦃u w⦄, u ∈ C → G.Adj u w → G.degree w = 3 → w ∈ C) →
      parts.card ≤ 2 * (univ.filter (fun v => G.degree v = 4)).card +
        (univ.filter (fun v => 5 ≤ G.degree v)).card) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3 ∧
      ∃ x ∉ ({a, b, c} : Finset (Fin n)), G.degree x = 3 ∧
        (∃ u ∈ ({a, b, c} : Finset (Fin n)), G.Adj u x) ∧
        ∃ z ∉ insert x ({a, b, c} : Finset (Fin n)), G.degree z = 3 ∧
          ∃ w ∈ insert x ({a, b, c} : Finset (Fin n)), G.Adj w z) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H2_R2_H1_R1_H1_R1
