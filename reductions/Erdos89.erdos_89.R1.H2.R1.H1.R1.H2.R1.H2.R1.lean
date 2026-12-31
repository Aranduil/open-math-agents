import OMAReductions.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos89.erdos_89.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos89.erdos_89.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh

open Finset
open scoped Classical

namespace OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ ∀ (d k : ℕ) (F : Finset (Finset (ℤ × ℤ))), 0 < d → Squarefree d → 0 < k →
    (F : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id →
    (∀ T ∈ F, T.card = k ∧ ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ T, a*p.1+b*p.2=c) →
    ((F.biUnion id).card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    (∀ G : Finset (Finset (ℤ × ℤ)), G.card ≤ k →
      (∀ T ∈ G, T ⊆ F.biUnion id ∧ ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ T, a*p.1+b*p.2=c) →
      2*(G.biUnion id).card < (F.biUnion id).card) →
    (let S := F.biUnion id
     (∀ A : Finset (ℤ × ℤ), A ⊆ S → S.card ≤ 2*A.card → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      let R := A.image (fun p : ℤ × ℤ => (a*p.1-(d:ℤ)*b*p.2, b*p.1+a*p.2))
      ∀ (g : ℤ) (o : ℤ × ℤ) (B : Finset (ℤ × ℤ)), 0 < g →
        B.image (fun z : ℤ × ℤ => (g*z.1+o.1,g*z.2+o.2)) = R →
        ∀ p ∈ B, ∀ t ∈ B, p.2 < t.2 →
        ∃ z ∈ B, ∃ u ∈ B, (d:ℤ)*(t.2-p.2)*k < (z.1-u.1)^2)) →
    (∀ (G : Finset (Finset (ℤ × ℤ))) (m : Finset (ℤ × ℤ) → ℕ),
      (∑ T ∈ G, max 1 (m T)) ≤ 2*k →
      (∀ T ∈ G, T ⊆ F.biUnion id ∧ ∃ A B Q : Polynomial ℚ,
        A.natDegree ≤ m T ∧ B.natDegree ≤ m T ∧ Q.natDegree ≤ m T ∧
        ∀ x ∈ T, ∃ t : ℚ, Q.eval t ≠ 0 ∧ (x.1:ℚ)*Q.eval t = A.eval t ∧
          (x.2:ℚ)*Q.eval t = B.eval t) →
      2*(G.biUnion id).card < (F.biUnion id).card) →
    2 ≤ k →
    let q := fun z : ℤ × ℤ => z.1^2+(d:ℤ)*z.2^2
    let U := F.biUnion fun T => T.offDiag
    let f := fun xy : (ℤ × ℤ) × (ℤ × ℤ) => xy.1-xy.2
    let D := U.image (q ∘ f)
    (∀ L : ℤ → ℕ, (∀ v ∈ U.image f, (U.filter fun e => f e = v).card ≤ L (q v)) →
      k^2*(D.card+1) < ∑ r ∈ D, L r * r.natAbs.divisors.card) →
    F.card ≤ C * (((F.biUnion id).offDiag.image fun xy => q (xy.1-xy.2)).card+1)

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ ∀ (d k : ℕ) (F : Finset (Finset (ℤ × ℤ))), 0 < d → Squarefree d → 0 < k →
    (F : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id →
    (∀ T ∈ F, T.card = k ∧ ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ T, a*p.1+b*p.2=c) →
    ((F.biUnion id).card : ℝ) ≤ Real.exp ((k : ℝ)^2) →
    (∀ G : Finset (Finset (ℤ × ℤ)), G.card ≤ k →
      (∀ T ∈ G, T ⊆ F.biUnion id ∧ ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ T, a*p.1+b*p.2=c) →
      2*(G.biUnion id).card < (F.biUnion id).card) →
    (let S := F.biUnion id
     (∀ A : Finset (ℤ × ℤ), A ⊆ S → S.card ≤ 2*A.card → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
      let R := A.image (fun p : ℤ × ℤ => (a*p.1-(d:ℤ)*b*p.2, b*p.1+a*p.2))
      ∀ (g : ℤ) (o : ℤ × ℤ) (B : Finset (ℤ × ℤ)), 0 < g →
        B.image (fun z : ℤ × ℤ => (g*z.1+o.1,g*z.2+o.2)) = R →
        ∀ p ∈ B, ∀ t ∈ B, p.2 < t.2 →
        ∃ z ∈ B, ∃ u ∈ B, (d:ℤ)*(t.2-p.2)*k < (z.1-u.1)^2)) →
    (∀ (G : Finset (Finset (ℤ × ℤ))) (m : Finset (ℤ × ℤ) → ℕ),
      (∑ T ∈ G, max 1 (m T)) ≤ 2*k →
      (∀ T ∈ G, T ⊆ F.biUnion id ∧ ∃ A B Q : Polynomial ℚ,
        A.natDegree ≤ m T ∧ B.natDegree ≤ m T ∧ Q.natDegree ≤ m T ∧
        ∀ x ∈ T, ∃ t : ℚ, Q.eval t ≠ 0 ∧ (x.1:ℚ)*Q.eval t = A.eval t ∧
          (x.2:ℚ)*Q.eval t = B.eval t) →
      2*(G.biUnion id).card < (F.biUnion id).card) →
    2 ≤ k →
    let q := fun z : ℤ × ℤ => z.1^2+(d:ℤ)*z.2^2
    let U := F.biUnion fun T => T.offDiag
    let f := fun xy : (ℤ × ℤ) × (ℤ × ℤ) => xy.1-xy.2
    let D := U.image (q ∘ f)
    (∀ L : ℤ → ℕ, (∀ v ∈ U.image f, (U.filter fun e => f e = v).card ≤ L (q v)) →
      k^2*(D.card+1) < ∑ r ∈ D, L r * r.natAbs.divisors.card) →
    F.card ≤ C * (((F.biUnion id).offDiag.image fun xy => q (xy.1-xy.2)).card+1)

theorem main : H1 → H2 →
    OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Erdos89_erdos_89_R1_H2_R1_H1_R1_H2_R1_H2_R1
