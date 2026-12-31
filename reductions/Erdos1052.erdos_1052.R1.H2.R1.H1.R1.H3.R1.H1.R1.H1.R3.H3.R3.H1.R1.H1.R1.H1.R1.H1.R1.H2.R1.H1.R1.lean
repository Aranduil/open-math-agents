import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def H1 : Prop :=
  ∀ n r B W : ℕ, 300 < n → n ≤ 450 → Erdos1052.IsUnitaryPerfect n → r∈n.primeFactors →
    3<r → 2≤n.factorization r →
    (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)).card≤B →
    ((n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)).filter (fun z => ∀ c∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1), ¬c∣z+1)).card≤W →
    ∃ c∈n.primeFactors, 3<c ∧ 2≤n.factorization c ∧ Relation.ReflTransGen (fun x y : ℕ => y∈n.primeFactors ∧ 3<y ∧ 2≤n.factorization y ∧ y∣1+x^n.factorization x ∧ (∀ s∈n.primeFactors, s≠x → ¬y∣1+s^n.factorization s)) r c ∧
      ∃ t∈n.primeFactors, 3<t ∧ t∣1+c^n.factorization c ∧
        r^n.factorization r ≤ (fun y : ℕ => (4*y^(B+W+1))^2)^[B] (t^n.factorization t+5) ∧ (n.factorization t=1 ∨ ∃ s∈n.primeFactors, s≠c ∧ t∣1+s^n.factorization s)

def H2 : Prop :=
  ∀ n r B W : ℕ, 450 < n → n ≤ 600 → Erdos1052.IsUnitaryPerfect n → r∈n.primeFactors →
    3<r → 2≤n.factorization r →
    (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)).card≤B →
    ((n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)).filter (fun z => ∀ c∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1), ¬c∣z+1)).card≤W →
    ∃ c∈n.primeFactors, 3<c ∧ 2≤n.factorization c ∧ Relation.ReflTransGen (fun x y : ℕ => y∈n.primeFactors ∧ 3<y ∧ 2≤n.factorization y ∧ y∣1+x^n.factorization x ∧ (∀ s∈n.primeFactors, s≠x → ¬y∣1+s^n.factorization s)) r c ∧
      ∃ t∈n.primeFactors, 3<t ∧ t∣1+c^n.factorization c ∧
        r^n.factorization r ≤ (fun y : ℕ => (4*y^(B+W+1))^2)^[B] (t^n.factorization t+5) ∧ (n.factorization t=1 ∨ ∃ s∈n.primeFactors, s≠c ∧ t∣1+s^n.factorization s)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n r B W hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n r B W hlo h
  · exact h2 n r B W (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
