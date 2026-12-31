import OMAReductions.R_Erdos78_erdos_78_R3

-- Reduction Erdos78.erdos_78.R3.H1.R1 of step Erdos78.erdos_78.R3.H1
-- Credit: @adavidzh


namespace OMA.R_Erdos78_erdos_78_R3_H1_R1

open Filter Real ComplexityTheory Erdos78 Module
open OMA.R_Erdos78_erdos_78_R3

/-- First half. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ f : List Bool × ℕ → List Bool, IsPolyTime f ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, (∀ x < N, (f (List.replicate N true, x)).length = m) ∧
      ∀ U : Submodule (ZMod 2) (Fin m → ZMod 2), finrank (ZMod 2) U ≤ (m + 1) / 2 →
        ((Set.ncard {x : ℕ | x < N ∧ (fun i : Fin m =>
          if (f (List.replicate N true, x)).getD i false then (1 : ZMod 2) else 0) ∈ U} : ℕ) : ℝ) <
          c * log N

/-- Second half. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ¬ c ≤ 1 ∧ ∃ f : List Bool × ℕ → List Bool, IsPolyTime f ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, (∀ x < N, (f (List.replicate N true, x)).length = m) ∧
      ∀ U : Submodule (ZMod 2) (Fin m → ZMod 2), finrank (ZMod 2) U ≤ (m + 1) / 2 →
        ((Set.ncard {x : ℕ | x < N ∧ (fun i : Fin m =>
          if (f (List.replicate N true, x)).getD i false then (1 : ZMod 2) else 0) ∈ U} : ℕ) : ℝ) <
          c * log N

theorem main : H1 → H2 →
    OMA.R_Erdos78_erdos_78_R3.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hpos, _hle, hrest⟩
  exact ⟨c, _hpos, hrest⟩

end OMA.R_Erdos78_erdos_78_R3_H1_R1
