import OMAReductions.R_wp_hilbert_arnold_problem_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_hilbert_arnold_problem_R1_H2_R1_H2_R1_H1_R1

open Set TopologicalSpace OMA.S_wp_hilbert_arnold_problem

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → 3 ≤ n → ∀ (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∃ x ∈ (K : Set Point), F.field (a, x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → 3 ≤ n → ∀ (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (∃ x ∈ (K : Set Point), F.field (a, x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a, K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b, x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b, D) ∈ V}.encard ≤ N

theorem main : H1 → H2 → OMA.R_wp_hilbert_arnold_problem_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_hilbert_arnold_problem_R1_H2_R1_H2_R1_H1_R1
