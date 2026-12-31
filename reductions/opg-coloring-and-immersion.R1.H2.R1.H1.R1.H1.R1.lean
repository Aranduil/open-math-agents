import OMAReductions.R_opg_coloring_and_immersion_R1_H2_R1_H1_R1

/-!
Bisect H1 at t = 150.
-/

namespace OMA.R_opg_coloring_and_immersion_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph OMA.S_opg_coloring_and_immersion

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 150 → 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber → t + 2 ≤ Fintype.card V →
    G.CliqueFree t → ¬ G.CliqueFree (t - 1) → ImmersesComplete G t

def H2 : Prop :=
  ∀ t : ℕ, 150 < t → t ≤ 300 → 8 ≤ t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (t : ℕ∞) ≤ G.chromaticNumber → t + 2 ≤ Fintype.card V →
    G.CliqueFree t → ¬ G.CliqueFree (t - 1) → ImmersesComplete G t

theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 t hhi
  by_cases h : t ≤ 150
  · exact h1 t h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_coloring_and_immersion_R1_H2_R1_H1_R1_H1_R1
