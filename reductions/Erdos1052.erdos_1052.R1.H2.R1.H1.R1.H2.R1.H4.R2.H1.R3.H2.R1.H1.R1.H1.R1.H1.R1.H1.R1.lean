import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.root_free from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 75 → Odd m → (∀ l : ℕ, l.Prime → l∣m → l%5=1) →
    m.Coprime (257^1024+1) →
    (∀ s ∈ ({3,17,23,59,97,109,113,121,127,227,229,277,281}:Finset ℕ), ¬s∣m) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
      padicValNat 2 n % 16=8 → n.factorization 257=1024*m → padicValNat 2 n≤A

def H2 : Prop :=
  ∀ m : ℕ, 75 < m → m ≤ 150 → Odd m → (∀ l : ℕ, l.Prime → l∣m → l%5=1) →
    m.Coprime (257^1024+1) →
    (∀ s ∈ ({3,17,23,59,97,109,113,121,127,227,229,277,281}:Finset ℕ), ¬s∣m) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
      padicValNat 2 n % 16=8 → n.factorization 257=1024*m → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 75
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
