import OMAReductions.R_hippchen_longest_paths_conjecture_R1_H2_R2_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2_H1_R1_H1_R1

open SimpleGraph OMA.S_hippchen_longest_paths_conjecture

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (G : SimpleGraph (Fin n)), IsKConnected G 7 →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q →
      a ∉ q.support.toFinset → b ∉ q.support.toFinset →
      c ∉ p.support.toFinset → d ∉ p.support.toFinset →
      (p.support.toFinset ∩ q.support.toFinset).card ≤ 6 → False

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (G : SimpleGraph (Fin n)), IsKConnected G 7 →
    ∀ (a b c d : Fin n) (p : G.Walk a b) (q : G.Walk c d),
      IsLongestPath G p → IsLongestPath G q →
      a ∉ q.support.toFinset → b ∉ q.support.toFinset →
      c ∉ p.support.toFinset → d ∉ p.support.toFinset →
      (p.support.toFinset ∩ q.support.toFinset).card ≤ 6 → False

theorem main : H1 → H2 → OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_hippchen_longest_paths_conjecture_R1_H2_R2_H1_R1_H1_R1
