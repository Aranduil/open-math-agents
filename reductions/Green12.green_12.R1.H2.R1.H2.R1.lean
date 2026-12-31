import OMAReductions.R_Green12_green_12_R1_H2_R1

-- Reduction Green12.green_12.R1.H2.R1.H2.R1 of step Green12.green_12.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Green12_green_12_R1_H2_R1_H2_R1

open OMA.R_Green12_green_12_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (C : ℕ), C % 2 = 0 ∧ ∀ {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K),
    let N := Fintype.card K
    let E := ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2
    let V := Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
    64 * B.card ≤ N → N^6 < B.card^10 → 16 * B.card^4 ≤ N*E →
      N^6 * E^4 < B.card^20 → N * E^2 < B.card^7 →
      B.card^15 ≤ C * (N^5 * V.card)

/-- Second half. -/
def H2 : Prop :=
  ∃ (C : ℕ), C % 2 ≠ 0 ∧ ∀ {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K),
    let N := Fintype.card K
    let E := ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2
    let V := Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
    64 * B.card ≤ N → N^6 < B.card^10 → 16 * B.card^4 ≤ N*E →
      N^6 * E^4 < B.card^20 → N * E^2 < B.card^7 →
      B.card^15 ≤ C * (N^5 * V.card)

theorem main : H1 → H2 →
    OMA.R_Green12_green_12_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨C, _hc, hrest⟩
  exact ⟨C, hrest⟩

end OMA.R_Green12_green_12_R1_H2_R1_H2_R1
