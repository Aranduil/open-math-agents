import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1

-- Reduction Kourovka.1.40.kourovka_1_40.R2.H1.R1.H2.R1 of step Kourovka.1.40.kourovka_1_40.R2.H1.R1.H2
-- Credit: @adavidzh

open Kourovka.«1.40» Subgroup OMA.R_Kourovka_1_40_kourovka_1_40_R2
open scoped commutatorElement

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H2_R1

variable {G : Type*} [Group G]
variable {M : Type*} [AddCommGroup M]
open OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal], Nonempty G → IsEngelGroup H → IsEngelGroup K → ∀ h ∈ H, ∀ k ∈ K, ∀ z ∈ H ⊓ K,
    closure ({h,k,z} : Set G) = ⊤ → H.FG → K.FG → (H ⊓ K : Subgroup G).FG →
    ¬ Group.IsNilpotent (H ⊓ K : Subgroup G) →
    (∃ v : (H ⊓ K : Subgroup G), ¬ IsOfFinOrder v) → ∃ n, engelCommutator z (h*k) n = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G) [H.Normal] [K.Normal], ¬ Nonempty G → IsEngelGroup H → IsEngelGroup K → ∀ h ∈ H, ∀ k ∈ K, ∀ z ∈ H ⊓ K,
    closure ({h,k,z} : Set G) = ⊤ → H.FG → K.FG → (H ⊓ K : Subgroup G).FG →
    ¬ Group.IsNilpotent (H ⊓ K : Subgroup G) →
    (∃ v : (H ⊓ K : Subgroup G), ¬ IsOfFinOrder v) → ∃ n, engelCommutator z (h*k) n = 1

theorem main : H1 → H2 →
    OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 H K _inst3 _inst4
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 H K _inst3 _inst4 hc
  · exact @h2 G _inst1 H K _inst3 _inst4 hc

end OMA.R_Kourovka_1_40_kourovka_1_40_R2_H1_R1_H2_R1
