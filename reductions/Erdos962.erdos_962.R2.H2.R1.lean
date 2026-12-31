import OMAReductions.R_Erdos962_erdos_962_R2

-- Reduction Erdos962.erdos_962.R2.H2.R1 of step Erdos962.erdos_962.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos962_erdos_962_R2_H2_R1

open Filter Real Finset
open scoped Classical Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ε ≤ 1/4 → ∃ J : ℕ, ∀ j ≥ J,
    let H : ℕ := 2^⌊((j:ℝ)+1)^(1/2+ε)⌋₊
    ∀ a : ℕ, 2^j ≤ a*H → a*H ≤ 2^(j+1)+H →
      let S := (Finset.Icc (a+1) (2*(a+1))).filter
        (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
      (∑ u ∈ S, (((((a*H+H)%u:ℕ):ℝ) - (((a*H)%u:ℕ):ℝ))/(u:ℝ))) < Real.sqrt (H:ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ε ≤ 1/4 → ∃ J : ℕ, ∀ j ≥ J,
    let H : ℕ := 2^⌊((j:ℝ)+1)^(1/2+ε)⌋₊
    ∀ a : ℕ, 2^j ≤ a*H → a*H ≤ 2^(j+1)+H →
      let S := (Finset.Icc (a+1) (2*(a+1))).filter
        (fun u => ∀ p : ℕ, p.Prime → p ∣ u → p ≤ H)
      (∑ u ∈ S, (((((a*H+H)%u:ℕ):ℝ) - (((a*H)%u:ℕ):ℝ))/(u:ℝ))) < Real.sqrt (H:ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos962_erdos_962_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos962_erdos_962_R2_H2_R1
