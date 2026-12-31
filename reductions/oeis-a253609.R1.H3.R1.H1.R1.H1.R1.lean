import OMAReductions.R_oeis_a253609_R1_H3_R1_H1_R1

/-!
Bisect H1 at p = 150.
-/

namespace OMA.R_oeis_a253609_R1_H3_R1_H1_R1_H1_R1

open OMA.S_oeis_a253609 Finset

def H1 : Prop :=
  ∀ p n : ℕ, p ≤ 150 → p.Prime → 7<p → p ∣ a (n+4) →
    (∀ i : ℕ,1 ≤ i → i < n+4 → ¬p ∣ a i) →
    ∀ r : ℕ,r.Prime → r < p → a (n+4)=r*p →
      r ∣ a (n+6) → (a (n+6)).Coprime (a (n+3))

def H2 : Prop :=
  ∀ p n : ℕ, 150 < p → p ≤ 300 → p.Prime → 7<p → p ∣ a (n+4) →
    (∀ i : ℕ,1 ≤ i → i < n+4 → ¬p ∣ a i) →
    ∀ r : ℕ,r.Prime → r < p → a (n+4)=r*p →
      r ∣ a (n+6) → (a (n+6)).Coprime (a (n+3))

theorem main : H1 → H2 → OMA.R_oeis_a253609_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 p n hhi
  by_cases h : p ≤ 150
  · exact h1 p n h
  · exact h2 p n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a253609_R1_H3_R1_H1_R1_H1_R1
