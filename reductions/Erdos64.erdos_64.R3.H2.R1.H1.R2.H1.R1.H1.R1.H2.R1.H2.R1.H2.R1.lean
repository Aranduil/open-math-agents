import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Split Erdos64.erdos_64.R3.H2.R1.H1.R2.H1.R1.H1.R1.H2.R1.H2.R1.H2 at Fintype.card V = 13.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10 < Fintype.card V → Fintype.card V ≤ 13 → (∀ x, G.degree x = 3) →
    (∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    ∀ (a b : Fin 6 ↪ V) (z : V), (∀ i, G.Adj (a i) (a (i + 1))) →
    (∀ i, G.Adj (b i) (b (i + 1))) → G.Adj (a 0) z → G.Adj z (b 0) → a 0 ≠ b 0 →
    z ≠ a 1 → z ≠ a 5 → z ≠ b 1 → z ≠ b 5 →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    13 < Fintype.card V → (∀ x, G.degree x = 3) →
    (∃ c : V → Bool, ∀ x y, G.Adj x y → c x ≠ c y) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 16 ⊑ G) →
    ∀ (a b : Fin 6 ↪ V) (z : V), (∀ i, G.Adj (a i) (a (i + 1))) →
    (∀ i, G.Adj (b i) (b (i + 1))) → G.Adj (a 0) z → G.Adj z (b 0) → a 0 ≠ b 0 →
    z ≠ a 1 → z ≠ a 5 → z ≠ b 1 → z ≠ b 5 →
    ∃ k : ℕ, 5 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ h10
  by_cases h13 : Fintype.card V ≤ 13
  · exact h1 V G h10 h13
  · exact h2 V G (Nat.lt_of_not_ge h13)

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
