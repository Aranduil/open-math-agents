import OMAReductions.R_Erdos940_erdos_940_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at r = 454.
-/

namespace OMA.R_Erdos940_erdos_940_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ r : ℕ, 303 < r → r ≤ 454 → ∀ d : ℕ, 1 < d → (∀ p, d.factorization p < r) →
    ∀ I : Finset (Fin r), I.Nonempty → Iᶜ.Nonempty → Iᶜ.card ≤ I.card →
    {n : ℕ | ∃ x : Fin r → ℕ, n = (∑ i ∈ I, (x i)^r) +
      d * ∑ i ∈ Iᶜ, (x i)^r}.HasDensity 0

def H2 : Prop :=
  ∀ r : ℕ, 454 < r → r ≤ 606 → ∀ d : ℕ, 1 < d → (∀ p, d.factorization p < r) →
    ∀ I : Finset (Fin r), I.Nonempty → Iᶜ.Nonempty → Iᶜ.card ≤ I.card →
    {n : ℕ | ∃ x : Fin r → ℕ, n = (∑ i ∈ I, (x i)^r) +
      d * ∑ i ∈ Iᶜ, (x i)^r}.HasDensity 0

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 r hlo hhi
  by_cases h : r ≤ 454
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos940_erdos_940_R1_H2_R1_H1_R1_H2_R1_H1_R1
