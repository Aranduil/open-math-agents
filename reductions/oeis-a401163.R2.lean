import OMAStatements.S_oeis_a401163

-- Reduction oeis-a401163.R2
-- Credit: @FEGkkd
namespace OMA.R_oeis_a401163_R2

open OMA.S_oeis_a401163

/-- Normalize each eligible starting prime to a prime or a pure run of at least five threes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (∃ m, Step p m) →
    ∃ x : ℕ, Relation.TransGen Step p x ∧
      (x.Prime ∨ ∃ n : ℕ, 5 ≤ n ∧ x = val (List.replicate n 3))

/-- A pure run can reach every sufficiently longer pure run. -/
def H2 : Prop :=
  ∀ n m : ℕ, 5 ≤ n → n + 30 ≤ m →
    Relation.TransGen Step (val (List.replicate n 3)) (val (List.replicate m 3))

/-- Arbitrarily long pure runs admit a positive-length path to a prime. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ k q : ℕ, N ≤ k ∧ q.Prime ∧
    Relation.TransGen Step (val (List.replicate k 3)) q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a401163.main := by
  intro normalize grow escape p hp hstep
  obtain ⟨x, hx, hnormal⟩ := normalize p hp hstep
  rcases hnormal with hprime | ⟨n, hn, rfl⟩
  · exact ⟨x, hprime, hx⟩
  · obtain ⟨k, q, hk, hq, hpath⟩ := escape (n + 30)
    exact ⟨q, hq, (hx.trans (grow n k hn hk)).trans hpath⟩

end OMA.R_oeis_a401163_R2
