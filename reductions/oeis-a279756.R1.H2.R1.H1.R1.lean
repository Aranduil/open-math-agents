import OMAReductions.R_oeis_a279756_R1_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_oeis_a279756_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → 413216 < q →
    4 * q < 5 * Nat.log 2 q *
      (((Finset.Ico q (q^2)).filter fun n => n ≡ 2 [MOD q]).filter fun n =>
        q^2 ≤ n.minFac ^ 3).card

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → 413216 < q →
    4 * q < 5 * Nat.log 2 q *
      (((Finset.Ico q (q^2)).filter fun n => n ≡ 2 [MOD q]).filter fun n =>
        q^2 ≤ n.minFac ^ 3).card

theorem main : H1 → H2 → OMA.R_oeis_a279756_R1_H2_R1.H1 := by
  intro h1 h2 q
  by_cases h : q ≤ 300
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a279756_R1_H2_R1_H1_R1
