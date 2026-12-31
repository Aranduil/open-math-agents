import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1_H2_R1

-- Reduction LatinSquare.latinSquareNearTransversal.R3.H2.R1.H2.R1.H2.R1 of step LatinSquare.latinSquareNearTransversal.R3.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical
variable {n : ℕ} {L : LatinSquare n} {C : Finset (Fin n)} {f : Fin n → Fin n}
open OMA.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k d : ℕ), n % 2 = 0 → n % 2 ≠ 0 → k + d = n → 2 ≤ d → d*d < k → ∀ L : LatinSquare n,
    let good := fun (C : Finset (Fin n)) (g : Fin n → Fin n) =>
      Set.InjOn g C ∧ Set.InjOn (fun j => L.mat (g j) j) C
    let exposed := fun (C W : Finset (Fin n)) =>
      {r : Fin n | ∃ g : Fin n → Fin n, good C g ∧
        (C.image fun j => L.mat (g j) j) ⊆ W ∧ r ∉ C.image g}
    let b := fun p : Fin n × Fin n => L.mat p.1 p.2
    ∀ F : Finset (Finset (Fin n)),
      (∀ C, C ∈ F ↔ C.card = k ∧ ∃ g, good C g) →
      Nat.choose (2*d) d ≤ F.card →
      (∀ C ∈ F, ∀ W : Finset (Fin n), (∃ g, good C g ∧
        (C.image fun j => L.mat (g j) j) ⊆ W) →
        d * (W.card - k + 1) ≤ (exposed C W).ncard) →
      (∀ C ∈ F, ∀ g, good C g →
        let P := (C.image g)ᶜ ×ˢ Cᶜ
        d*d ≤ (P.image b).card + (d - 1) * (k - d*d) ∧
        ∃ B : Finset (Fin n), B.card + d*d ≤ k ∧
          Set.InjOn b (↑(P.filter fun p => b p ∉ B) : Set (Fin n × Fin n))) →
      ∃ D : Finset (Fin n), k < D.card ∧ ∃ g, good D g

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k d : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → k + d = n → 2 ≤ d → d*d < k → ∀ L : LatinSquare n,
    let good := fun (C : Finset (Fin n)) (g : Fin n → Fin n) =>
      Set.InjOn g C ∧ Set.InjOn (fun j => L.mat (g j) j) C
    let exposed := fun (C W : Finset (Fin n)) =>
      {r : Fin n | ∃ g : Fin n → Fin n, good C g ∧
        (C.image fun j => L.mat (g j) j) ⊆ W ∧ r ∉ C.image g}
    let b := fun p : Fin n × Fin n => L.mat p.1 p.2
    ∀ F : Finset (Finset (Fin n)),
      (∀ C, C ∈ F ↔ C.card = k ∧ ∃ g, good C g) →
      Nat.choose (2*d) d ≤ F.card →
      (∀ C ∈ F, ∀ W : Finset (Fin n), (∃ g, good C g ∧
        (C.image fun j => L.mat (g j) j) ⊆ W) →
        d * (W.card - k + 1) ≤ (exposed C W).ncard) →
      (∀ C ∈ F, ∀ g, good C g →
        let P := (C.image g)ᶜ ×ˢ Cᶜ
        d*d ≤ (P.image b).card + (d - 1) * (k - d*d) ∧
        ∃ B : Finset (Fin n), B.card + d*d ≤ k ∧
          Set.InjOn b (↑(P.filter fun p => b p ∉ B) : Set (Fin n × Fin n))) →
      ∃ D : Finset (Fin n), k < D.card ∧ ∃ g, good D g

theorem main : H1 → H2 →
    OMA.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k d
  by_cases hc : n % 2 = 0
  · exact @h1 n k d hc
  · exact @h2 n k d hc

end OMA.R_LatinSquare_latinSquareNearTransversal_R3_H2_R1_H2_R1_H2_R1
