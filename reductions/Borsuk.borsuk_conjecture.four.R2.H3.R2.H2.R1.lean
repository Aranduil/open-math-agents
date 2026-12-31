import OMAReductions.R_Borsuk_borsuk_conjecture_four_R2_H3_R2

-- Reduction Borsuk.borsuk_conjecture.four.R2.H3.R2.H2.R1 of step Borsuk.borsuk_conjecture.four.R2.H3.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R2_H2_R1

open Metric Filter Topology
open scoped RealInnerProductSpace
open OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ 1000 ≤ N ∧
    ∀ m : ℕ, 5549*N < 10000*(m+1) → 1000*m^2 < 381*N^2 →
      N^2 < 3*(m+1)^2 →
      let G := Fin 4 → Fin (2*N+1)
      let L : G → G → ℤ := fun x y => ∑ j, (((x j).val : ℤ) - (y j).val)^2
      let P : G → ℤ := fun x => ∑ j, (((x j).val : ℤ) - N)^2
      let b := ((N : ℤ)-3)^2
      ∀ n : ℕ, n ≤ 5 → ∀ a : Fin n → G, ∀ u : Fin n → ℕ,
        (∑ i, u i) ≤ N → N ≤ (∑ i, u i) + n →
        (∀ i, 2*m^2 + N*u i ≤ N^2) →
        (∀ j : Fin 4, |∑ i, (u i : ℤ) * (((a i j).val : ℤ) - N)| ≤ 6*(N : ℤ)) →
        (∀ i, ((m : ℤ)-2)^2 ≤ P (a i)) →
        ∀ V : Finset G,
          let S := V ∪ Finset.univ.image a
          (∀ x ∈ S, P x ≤ ((m : ℤ)+3)^2) →
          (∀ x ∈ S, ∀ y ∈ S, L x y ≤ ((N : ℤ)+2)^2) →
          (∀ x ∈ V, ((N : ℤ)-m-6)^2 ≤ P x) →
          (∀ T ⊂ V, ∃ c : G → Fin 5, ∀ x ∈ T, ∀ y ∈ T, c x = c y → L x y ≤ b) →
          (∀ x ∈ V,
            (∃ g : Fin 5 → G, Function.Injective g ∧ ∀ i, g i ∈ V ∧ b < L x (g i)) ∧
            (∀ y ∈ V, x ≠ y → ∃ z ∈ V, b < L x z ∧ L y z ≤ b)) →
          ∃ c : G → Fin 5, ∀ x ∈ V, ∀ y ∈ V, c x = c y → L x y ≤ b

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ 1000 ≤ N ∧
    ∀ m : ℕ, 5549*N < 10000*(m+1) → 1000*m^2 < 381*N^2 →
      N^2 < 3*(m+1)^2 →
      let G := Fin 4 → Fin (2*N+1)
      let L : G → G → ℤ := fun x y => ∑ j, (((x j).val : ℤ) - (y j).val)^2
      let P : G → ℤ := fun x => ∑ j, (((x j).val : ℤ) - N)^2
      let b := ((N : ℤ)-3)^2
      ∀ n : ℕ, n ≤ 5 → ∀ a : Fin n → G, ∀ u : Fin n → ℕ,
        (∑ i, u i) ≤ N → N ≤ (∑ i, u i) + n →
        (∀ i, 2*m^2 + N*u i ≤ N^2) →
        (∀ j : Fin 4, |∑ i, (u i : ℤ) * (((a i j).val : ℤ) - N)| ≤ 6*(N : ℤ)) →
        (∀ i, ((m : ℤ)-2)^2 ≤ P (a i)) →
        ∀ V : Finset G,
          let S := V ∪ Finset.univ.image a
          (∀ x ∈ S, P x ≤ ((m : ℤ)+3)^2) →
          (∀ x ∈ S, ∀ y ∈ S, L x y ≤ ((N : ℤ)+2)^2) →
          (∀ x ∈ V, ((N : ℤ)-m-6)^2 ≤ P x) →
          (∀ T ⊂ V, ∃ c : G → Fin 5, ∀ x ∈ T, ∀ y ∈ T, c x = c y → L x y ≤ b) →
          (∀ x ∈ V,
            (∃ g : Fin 5 → G, Function.Injective g ∧ ∀ i, g i ∈ V ∧ b < L x (g i)) ∧
            (∀ y ∈ V, x ≠ y → ∃ z ∈ V, b < L x z ∧ L y z ≤ b)) →
          ∃ c : G → Fin 5, ∀ x ∈ V, ∀ y ∈ V, c x = c y → L x y ≤ b

theorem main : H1 → H2 →
    OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Borsuk_borsuk_conjecture_four_R2_H3_R2_H2_R1
