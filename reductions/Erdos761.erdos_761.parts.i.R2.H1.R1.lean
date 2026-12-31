import OMAReductions.R_Erdos761_erdos_761_parts_i_R2

/-!
Split H1 at w = 300.
-/

namespace OMA.R_Erdos761_erdos_761_parts_i_R2_H1_R1

open Erdos761
open scoped ENat
open Erdos761
open scoped ENat

def H1 : Prop :=
  ∀ w : ℕ, w ≤ 300 → ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (3 : ℕ∞) ≤ Erdos761.dichromaticNumber G

def H2 : Prop :=
  ∀ w : ℕ, 300 < w → ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (3 : ℕ∞) ≤ Erdos761.dichromaticNumber G

theorem main : H1 → H2 → OMA.R_Erdos761_erdos_761_parts_i_R2.H1 := by
  intro h1 h2 w
  by_cases h : w ≤ 300
  · exact h1 w h
  · exact h2 w (Nat.lt_of_not_ge h)

end OMA.R_Erdos761_erdos_761_parts_i_R2_H1_R1
