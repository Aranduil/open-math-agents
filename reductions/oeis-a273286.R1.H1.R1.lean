import OMAReductions.R_oeis_a273286_R1

/-!
The prime-counting identity bounds the larger prime in terms of the
smaller one. Infinitely many terms therefore require arbitrarily large
smaller primes.
-/

namespace OMA.R_oeis_a273286_R1_H1_R1

open OMA.S_oeis_a273286

/-- Quantitative control of the larger prime and the resulting equivalence of unboundedness conditions. -/
def H1 : Prop :=
  (∃ Q : ℕ, ∀ n p q : ℕ, Q ≤ q → D n p q →
    Real.log (q : ℝ) ≤ (Real.log 4 + 1) * (Nat.primeCounting p : ℝ)) ∧
  ((∀ B : ℕ, ∃ n p q : ℕ, B < n ∧ D n p q) ↔
    (∀ B : ℕ, ∃ n p q : ℕ, B < p ∧ D n p q))

/-- Witness pairs with unbounded smaller prime. -/
def H2 : Prop := ∀ B : ℕ, ∃ n p q : ℕ, B < p ∧ D n p q

theorem main : H1 → H2 → OMA.R_oeis_a273286_R1.H1 := by
  intro control witnesses
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,p,q,hn,h⟩ := control.2.mpr witnesses B
  exact ⟨n,⟨p,q,h⟩,hn⟩

end OMA.R_oeis_a273286_R1_H1_R1
