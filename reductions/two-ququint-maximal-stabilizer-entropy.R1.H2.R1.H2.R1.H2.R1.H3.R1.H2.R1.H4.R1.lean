import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @doncan-orozco
-- The 40 supports of this step, each with 15 points, are split into three groups by how much a certificate needs:
-- H1: 19 supports, one sum-of-squares certificate for each;
-- H2: 20 supports; one of them, 0x31bbf6, needs two certificates, for the two orders of a pair of amplitudes;
-- H3: the support 0x31d5bf alone, which needs a certificate for each choice of its smallest amplitude.
-- Certificates for all 40 supports in one proof would be larger than one file may be.
-- `main` only sorts the supports into the three groups.

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy

def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x013adbf, 0x013b57f, 0x013b73f, 0x013b77b, 0x013b7b7, 0x013b7f3, 0x013b7f6, 0x013b7fa, 0x013bbf6, 0x013cddf, 0x013cfed, 0x013d57f, 0x013d5fd, 0x013df7a, 0x013eef9, 0x031a7f7, 0x031d57f, 0x031f5bd, 0x032e7ed] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x0139f7b, 0x0139f7d, 0x0139ffa, 0x013af3f, 0x013afed, 0x013aff3, 0x013b5fb, 0x013bf37, 0x013bf73, 0x013cd7f, 0x013d5fb, 0x013ddf9, 0x013df79, 0x031977f, 0x03197bf, 0x03197fb, 0x031b73f, 0x031bbf6, 0x031d5fd, 0x031dd3f] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x031d5bf] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 → OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 ψ hψ ⟨m, hm, hmask⟩
  have key : ∀ m ∈ ([0x0139f7b, 0x0139f7d, 0x0139ffa, 0x013adbf, 0x013af3f, 0x013afed, 0x013aff3, 0x013b57f, 0x013b5fb, 0x013b73f, 0x013b77b, 0x013b7b7, 0x013b7f3, 0x013b7f6, 0x013b7fa, 0x013bbf6, 0x013bf37, 0x013bf73, 0x013cd7f, 0x013cddf, 0x013cfed, 0x013d57f, 0x013d5fb, 0x013d5fd, 0x013ddf9, 0x013df79, 0x013df7a, 0x013eef9, 0x031977f, 0x03197bf, 0x03197fb, 0x031a7f7, 0x031b73f, 0x031bbf6, 0x031d57f, 0x031d5bf, 0x031d5fd, 0x031dd3f, 0x031f5bd, 0x032e7ed] : List Nat),
      m ∈ ([0x013adbf, 0x013b57f, 0x013b73f, 0x013b77b, 0x013b7b7, 0x013b7f3, 0x013b7f6, 0x013b7fa, 0x013bbf6, 0x013cddf, 0x013cfed, 0x013d57f, 0x013d5fd, 0x013df7a, 0x013eef9, 0x031a7f7, 0x031d57f, 0x031f5bd, 0x032e7ed] : List Nat) ∨
      m ∈ ([0x0139f7b, 0x0139f7d, 0x0139ffa, 0x013af3f, 0x013afed, 0x013aff3, 0x013b5fb, 0x013bf37, 0x013bf73, 0x013cd7f, 0x013d5fb, 0x013ddf9, 0x013df79, 0x031977f, 0x03197bf, 0x03197fb, 0x031b73f, 0x031bbf6, 0x031d5fd, 0x031dd3f] : List Nat) ∨ m ∈ ([0x031d5bf] : List Nat) := by decide
  rcases key m hm with h | h | h
  · exact h1 ψ hψ ⟨m, h, hmask⟩
  · exact h2 ψ hψ ⟨m, h, hmask⟩
  · exact h3 ψ hψ ⟨m, h, hmask⟩

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
