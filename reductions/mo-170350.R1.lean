import OMAStatements.S_mo_170350

namespace OMA.R_mo_170350_R1

open Finset OMA.S_mo_170350

def H1 : Prop :=
  ∃ ij : ℕ × ℕ, ij.1 < ij.2 ∧
    (∑ i ∈ Icc ij.1 ij.2, primeAt i) = primeAt ij.1 * primeAt ij.2

def H2 : Prop :=
  ∀ i j : ℕ, i < j →
    (∑ k ∈ Icc i j, primeAt k) = primeAt i * primeAt j → i + 2 ≤ j

def H3 : Prop :=
  ∀ a b : ℕ, a + 2 ≤ b →
    (∑ k ∈ Icc a b, primeAt k) = primeAt a * primeAt b →
    ∃ c d : ℕ, a + b < c + d ∧ c < d ∧
      (∑ k ∈ Icc c d, primeAt k) = primeAt c * primeAt d

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_170350.main := by
  intro h1 h2 h3
  have hrec : ∀ t : ℕ, ∃ p : ℕ × ℕ, t ≤ p.1 + p.2 ∧ p.1 < p.2 ∧
      (∑ k ∈ Icc p.1 p.2, primeAt k) = primeAt p.1 * primeAt p.2 := by
    intro t
    induction t with
    | zero =>
      obtain ⟨p, hlt, heq⟩ := h1
      exact ⟨p, Nat.zero_le _, hlt, heq⟩
    | succ t ih =>
      obtain ⟨⟨a, b⟩, hle, hlt, heq⟩ := ih
      have hgap : a + 2 ≤ b := h2 a b hlt heq
      obtain ⟨c, d, hsum, hcd, heq'⟩ := h3 a b hgap heq
      exact ⟨(c, d), by omega, hcd, heq'⟩
  refine Set.infinite_of_not_bddAbove ?_
  intro ⟨⟨M1, M2⟩, hM⟩
  obtain ⟨⟨a, b⟩, hge, hlt, heq⟩ := hrec (M1 + M2 + 1)
  have hle : (a, b) ≤ (M1, M2) := hM ⟨hlt, heq⟩
  have h1' : a ≤ M1 := hle.1
  have h2' : b ≤ M2 := hle.2
  omega

end OMA.R_mo_170350_R1
