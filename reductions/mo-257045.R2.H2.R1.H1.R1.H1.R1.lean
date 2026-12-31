import OMAReductions.R_mo_257045_R2_H2_R1_H1_R1

/-!
Bisect H1 at ν = 75.
-/

namespace OMA.R_mo_257045_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ ν g n : ℕ, ν ≤ 75 → 3 ≤ ν → 5 ≤ g → ∀ G : SimpleGraph (Fin n),
    OMA.S_mo_257045.IsCage ν g n G → G.IsHamiltonian ∨ Nonempty (G ≃g OMA.S_mo_257045.petersen)

def H2 : Prop :=
  ∀ ν g n : ℕ, 75 < ν → ν ≤ 150 → 3 ≤ ν → 5 ≤ g → ∀ G : SimpleGraph (Fin n),
    OMA.S_mo_257045.IsCage ν g n G → G.IsHamiltonian ∨ Nonempty (G ≃g OMA.S_mo_257045.petersen)

theorem main : H1 → H2 → OMA.R_mo_257045_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 ν g n hhi
  by_cases h : ν ≤ 75
  · exact h1 ν g n h
  · exact h2 ν g n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_257045_R2_H2_R1_H1_R1_H1_R1
