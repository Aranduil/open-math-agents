import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at m = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.root_free from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

def H1 : Prop :=
  ∀ m l p q : ℕ, 300 < m → m ≤ 450 → Odd m → l.Prime → l∣m → l%5≠1 →
    m.Coprime (257^1024+1) →
    (∀ s ∈ ({3,17,23,59,97,109,113,121,127,227,229,277,281}:Finset ℕ), ¬s∣m) →
    p.Prime → q.Prime → p≠q → p∣(257^1024+1)/2 →
    q∣((257^1024)^l+1)/(257^1024+1) → ¬q∣257^1024+1 →
    p%11≠1 → q%11≠1 → 2048∣p-1 → 2048∣q-1 → l∣q-1 →
    (∀ r ∈ ({p,q}:Finset ℕ), ∃ h : Fin 10, 11∣(r-1)/2^h.val+1 ∧ (r-1)/2^h.val+1≠11) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ v, v.Prime ∧ v≠2 ∧ v^2∣n ↔ v=257) →
      padicValNat 2 n % 16=8 → n.factorization 257=1024*m → padicValNat 2 n≤A

def H2 : Prop :=
  ∀ m l p q : ℕ, 450 < m → m ≤ 600 → Odd m → l.Prime → l∣m → l%5≠1 →
    m.Coprime (257^1024+1) →
    (∀ s ∈ ({3,17,23,59,97,109,113,121,127,227,229,277,281}:Finset ℕ), ¬s∣m) →
    p.Prime → q.Prime → p≠q → p∣(257^1024+1)/2 →
    q∣((257^1024)^l+1)/(257^1024+1) → ¬q∣257^1024+1 →
    p%11≠1 → q%11≠1 → 2048∣p-1 → 2048∣q-1 → l∣q-1 →
    (∀ r ∈ ({p,q}:Finset ℕ), ∃ h : Fin 10, 11∣(r-1)/2^h.val+1 ∧ (r-1)/2^h.val+1≠11) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ v, v.Prime ∧ v≠2 ∧ v^2∣n ↔ v=257) →
      padicValNat 2 n % 16=8 → n.factorization 257=1024*m → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m l p q hlo hhi
  by_cases h : m ≤ 450
  · exact h1 m l p q hlo h
  · exact h2 m l p q (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
