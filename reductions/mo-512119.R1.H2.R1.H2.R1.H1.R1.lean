import OMAReductions.R_mo_512119_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at M = 456.
-/

namespace OMA.R_mo_512119_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, 304 < M → M ≤ 456 → M.Prime → M.primeCounting <
    (Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime).card

def H2 : Prop :=
  ∀ M : ℕ, 456 < M → M ≤ 608 → M.Prime → M.primeCounting <
    (Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime).card

theorem main : H1 → H2 → OMA.R_mo_512119_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 M hlo hhi
  by_cases h : M ≤ 456
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_512119_R1_H2_R1_H2_R1_H1_R1
