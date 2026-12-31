import OMAReductions.R_smith_longest_cycles_conjecture_R1_H1_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_smith_longest_cycles_conjecture_R1_H1_R1_H2_R1_H1_R1

open Classical
open OMA.S_smith_longest_cycles_conjecture

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → 7 ≤ k → k ≤ 8 → ∀ (G : SimpleGraph (Fin n)),
    IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle G c →
      IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → 7 ≤ k → k ≤ 8 → ∀ (G : SimpleGraph (Fin n)),
    IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle G c →
      IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

theorem main : H1 → H2 → OMA.R_smith_longest_cycles_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_smith_longest_cycles_conjecture_R1_H1_R1_H2_R1_H1_R1
