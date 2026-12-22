import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ),
    G.ecliqueNum = ω → G.emaxDegree = d → ω < d → d ≤ 2 →
    G.Colorable ((ω + d + 2) / 2)

def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (ω d : ℕ),
    G.ecliqueNum = ω → G.emaxDegree = d → ω < d → 3 ≤ d →
    G.Colorable ((ω + d + 2) / 2)

theorem main :
    H1 → H2 →
      OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V G ω d hω hd hlt
  by_cases hd2 : d ≤ 2
  · exact h1 G ω d hω hd hlt hd2
  · exact h2 G ω d hω hd hlt (by omega)

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1_H2_R1
