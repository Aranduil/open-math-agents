import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R2_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → Odd n → 3 ≤ n →
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (∀ v, F.degree v = 2) →
      IsEmpty (F ≃g SimpleGraph.cycleGraph n) →
      IsEmpty (F ≃g AlspachConjecture.oberwolfachException9) →
      IsEmpty (F ≃g AlspachConjecture.oberwolfachException11) →
      ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
        (∀ i, Nonempty (D i ≃g F)) ∧
        ∀ u v, (completeGraph (Fin n)).Adj u v ↔ ∃! i, (D i).Adj u v

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → Odd n → 3 ≤ n →
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (∀ v, F.degree v = 2) →
      IsEmpty (F ≃g SimpleGraph.cycleGraph n) →
      IsEmpty (F ≃g AlspachConjecture.oberwolfachException9) →
      IsEmpty (F ≃g AlspachConjecture.oberwolfachException11) →
      ∃ D : Fin ((n - 1) / 2) → SimpleGraph (Fin n),
        (∀ i, Nonempty (D i ≃g F)) ∧
        ∀ u v, (completeGraph (Fin n)).Adj u v ↔ ∃! i, (D i).Adj u v

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R2_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_AlspachConjecture_alspach_conjecture_variants_oberwolfach_R2_H2_R1_H1_R1
