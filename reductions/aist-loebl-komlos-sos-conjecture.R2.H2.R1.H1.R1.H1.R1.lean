import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → k+4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj],
        T.IsTree → ¬ (T.diam ≤ 5) →
        ∀ A : Finset (Fin (k+1)),
          (∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) → A.card ≤ Aᶜ.card →
          (n = k+4 → A.card = Aᶜ.card) →
          ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card → J.card ≤ A.card-1 →
            2*J.card ≤ Aᶜ.card+1 →
            (J.card = 2 → Aᶜ.card ≤ n-(k+1) ∨ 3*(Aᶜ.card-1) ≤ (A.card-1)*(n-(k+1))) →
            J.card * (Aᶜ.card+1-J.card) < (A.card-1) * (n-(k+1)) →
            (∀ y ∈ J, Aᶜ.card+1-J.card ≤ (T.degree y-1)*(n-(k+1))) →
            Nonempty (T.Copy G)

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → k+4 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card →
      ∀ (T : SimpleGraph (Fin (k+1))) [DecidableRel T.Adj],
        T.IsTree → ¬ (T.diam ≤ 5) →
        ∀ A : Finset (Fin (k+1)),
          (∀ x y, T.Adj x y → (x ∈ A ↔ y ∉ A)) → A.card ≤ Aᶜ.card →
          (n = k+4 → A.card = Aᶜ.card) →
          ∀ J ⊆ Aᶜ, 2 ≤ J.card → J.card < Aᶜ.card → J.card ≤ A.card-1 →
            2*J.card ≤ Aᶜ.card+1 →
            (J.card = 2 → Aᶜ.card ≤ n-(k+1) ∨ 3*(Aᶜ.card-1) ≤ (A.card-1)*(n-(k+1))) →
            J.card * (Aᶜ.card+1-J.card) < (A.card-1) * (n-(k+1)) →
            (∀ y ∈ J, Aᶜ.card+1-J.card ≤ (T.degree y-1)*(n-(k+1))) →
            Nonempty (T.Copy G)

theorem main : H1 → H2 → OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1_H1_R1_H1_R1
