import OMAReductions.R_OeisA81091_conjectureA81091_R2_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_OeisA81091_conjectureA81091_R2_H2_R1_H1_R1

open Filter Asymptotics OeisA81091

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → ∃ N : ℕ, m ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∃ N : ℕ, m ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_OeisA81091_conjectureA81091_R2_H2_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA81091_conjectureA81091_R2_H2_R1_H1_R1
