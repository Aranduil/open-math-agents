import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H1_R1

-- Reduction Kourovka.1.40.kourovka_1_40.R2.H1.R1.H1.R1.H2.R1 of step Kourovka.1.40.kourovka_1_40.R2.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H1_R1_H2_R1

open Kourovka.«1.40» Subgroup OMA.R_Kourovka_1_40_kourovka_1_40_R2
open scoped commutatorElement
variable {G : Type*} [Group G]
open OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal] (h k z : G), Nonempty G → IsEngelGroup H → IsEngelGroup K → h ∈ H → k ∈ K → z ∈ H ⊓ K →
    closure ({h,k,z} : Set G) = ⊤ → H.FG → K.FG → (H ⊓ K : Subgroup G).FG →
    (∀ v : (H ⊓ K : Subgroup G), IsOfFinOrder v) → ¬ Group.IsNilpotent (H ⊓ K : Subgroup G) →
    center (H ⊓ K : Subgroup G) = ⊥ →
    (∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ → ∃ n, engelCommutator z (h*k) n ∈ D) →
    ∀ a p : ℕ, 0 < p → let w := engelCommutator z (h*k) a
    engelCommutator w (h*k) p = w →
    (∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ → w ∈ D) → w = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal] (h k z : G), ¬ Nonempty G → IsEngelGroup H → IsEngelGroup K → h ∈ H → k ∈ K → z ∈ H ⊓ K →
    closure ({h,k,z} : Set G) = ⊤ → H.FG → K.FG → (H ⊓ K : Subgroup G).FG →
    (∀ v : (H ⊓ K : Subgroup G), IsOfFinOrder v) → ¬ Group.IsNilpotent (H ⊓ K : Subgroup G) →
    center (H ⊓ K : Subgroup G) = ⊥ →
    (∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ → ∃ n, engelCommutator z (h*k) n ∈ D) →
    ∀ a p : ℕ, 0 < p → let w := engelCommutator z (h*k) a
    engelCommutator w (h*k) p = w →
    (∀ D : Subgroup G, D.Normal → D ≤ H ⊓ K → D ≠ ⊥ → w ∈ D) → w = 1

theorem main : H1 → H2 →
    OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 H K _inst3 _inst4 h k z
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 H K _inst3 _inst4 h k z hc
  · exact @h2 G _inst1 H K _inst3 _inst4 h k z hc

end OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H1_R1_H2_R1
