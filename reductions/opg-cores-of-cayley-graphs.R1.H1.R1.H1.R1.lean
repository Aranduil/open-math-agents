import OMAReductions.R_opg_cores_of_cayley_graphs_R1_H1_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_opg_cores_of_cayley_graphs_R1_H1_R1_H1_R1

open OMA.S_opg_cores_of_cayley_graphs (cay)

def H1 : Prop :=
  ∀ r j : ℕ, r ≤ 150 → ∀ (S₀ : Set (Fin r → ZMod 2)),
    3 ≤ j → j ≤ 5 → j < r →
    (0 : Fin r → ZMod 2) ∉ S₀ →
    Submodule.span (ZMod 2) S₀ = ⊤ →
    ∀ (ρ : cay r S₀ →g cay r S₀) [Fintype (Set.range ρ)],
      (∀ x, ρ (ρ x) = ρ x) →
      ρ 0 = 0 →
      Fintype.card (Set.range ρ) = 2 ^ j →
      (∀ f : (cay r S₀).induce (Set.range ρ) →g (cay r S₀).induce (Set.range ρ),
        Function.Bijective f) →
      ∃ T : Set (Fin j → ZMod 2),
        Nonempty ((cay r S₀).induce (Set.range ρ) ≃g cay j T)

def H2 : Prop :=
  ∀ r j : ℕ, 150 < r → r ≤ 300 → ∀ (S₀ : Set (Fin r → ZMod 2)),
    3 ≤ j → j ≤ 5 → j < r →
    (0 : Fin r → ZMod 2) ∉ S₀ →
    Submodule.span (ZMod 2) S₀ = ⊤ →
    ∀ (ρ : cay r S₀ →g cay r S₀) [Fintype (Set.range ρ)],
      (∀ x, ρ (ρ x) = ρ x) →
      ρ 0 = 0 →
      Fintype.card (Set.range ρ) = 2 ^ j →
      (∀ f : (cay r S₀).induce (Set.range ρ) →g (cay r S₀).induce (Set.range ρ),
        Function.Bijective f) →
      ∃ T : Set (Fin j → ZMod 2),
        Nonempty ((cay r S₀).induce (Set.range ρ) ≃g cay j T)

theorem main : H1 → H2 → OMA.R_opg_cores_of_cayley_graphs_R1_H1_R1.H1 := by
  intro h1 h2 r j hhi
  by_cases h : r ≤ 150
  · exact h1 r j h
  · exact h2 r j (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_cores_of_cayley_graphs_R1_H1_R1_H1_R1
