import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R1_H1_R1_H3_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R1_H1_R1_H3_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → 4 ≤ k → k + 2 ≤ n → n < 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → 4 ≤ k → k + 2 ≤ n → n < 2 * k →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected →
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → ¬ (T.diam ≤ 5) → Nonempty (T.Copy G)

theorem main : H1 → H2 → OMA.R_aist_loebl_komlos_sos_conjecture_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_aist_loebl_komlos_sos_conjecture_R1_H1_R1_H3_R1_H1_R1
