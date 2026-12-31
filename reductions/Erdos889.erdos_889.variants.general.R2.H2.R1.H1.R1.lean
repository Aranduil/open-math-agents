import OMAReductions.R_Erdos889_erdos_889_variants_general_R2_H2_R1

/-!
Bisect H1 at l = 150.
-/

namespace OMA.R_Erdos889_erdos_889_variants_general_R2_H2_R1_H1_R1

open Filter Topology Erdos889

def H1 : Prop :=
  ∀ l : ℕ, l ≤ 150 → Tendsto (v_l l)
    (atTop ⊓ 𝓟 ((Set.range (fun m : ℕ => m.factorial - l))ᶜ)) (𝓝 ⊤)

def H2 : Prop :=
  ∀ l : ℕ, 150 < l → l ≤ 300 → Tendsto (v_l l)
    (atTop ⊓ 𝓟 ((Set.range (fun m : ℕ => m.factorial - l))ᶜ)) (𝓝 ⊤)

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R2_H2_R1.H1 := by
  intro h1 h2 l hhi
  by_cases h : l ≤ 150
  · exact h1 l h
  · exact h2 l (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos889_erdos_889_variants_general_R2_H2_R1_H1_R1
