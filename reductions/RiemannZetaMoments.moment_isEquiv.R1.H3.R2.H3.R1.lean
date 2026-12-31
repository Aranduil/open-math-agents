import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2

-- Reduction RiemannZetaMoments.moment_isEquiv.R1.H3.R2.H3.R1 of step RiemannZetaMoments.moment_isEquiv.R1.H3.R2.H3
-- Credit: @adavidzh

open Set Filter Topology Real RiemannZetaMoments

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2_H3_R1

open OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 3 ≤ k →
    let A (T : ℝ) : ℝ × ℝ :=
      let L := log T
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*T⌉₊
      let V (a : Fin k → ℕ) := ∏ i, a i
      let P (a : Fin k → ℕ) := log (V a)
      let J := ⌈L * log L⌉₊
      let B (x : ℝ) := ∫ u in x..π/2, sin u ^ (2*J+1)
      let W (z : (Fin k → ℕ) × (Fin k → ℕ)) :=
        1 + B ((P z.1 + P z.2) * (π/(2*(k:ℝ)*L))) / B 0
      let D := ∑ z ∈ (S ×ˢ S).filter (fun z => V z.1 = V z.2), (V z.1:ℝ)⁻¹ * W z
      let r (U : ℝ) := ⌈(2*(k:ℝ)+1)*log (8*U)⌉₊
      let R := 1 + 2*exp 1*r (2*T)*log (2*T)
      let X := ⌊T*L/(1 + 4*log L)^2⌋₊
      let w (v t : ℝ) := Complex.exp (v * Complex.I * t)
      let E (U v : ℝ) :=
        (1 / (v*Complex.I) * w v U *
          (∫ u in (0:ℝ)..1, w (v*(U/(r U*log U))) u) ^ r U).re
      let C := (((S ×ˢ S).filter (fun z => V z.1 ≠ V z.2)).filter
        (fun z => T*|P z.2 - P z.1| ≤ R)).filter (fun z => ¬(V z.1 ≤ X ∧ V z.2 ≤ X))
      (D, ∑ z ∈ C.filter (fun z => ((8*T)^(2*k:ℕ))⁻¹ ≤ W z),
        let v := P z.2 - P z.1
        (√(V z.1:ℝ))⁻¹ * (√(V z.2:ℝ))⁻¹ * (E (2*T) v - E T v) * W z)
    ∃ b : ℝ, -1 < b ∧
      Tendsto (fun T => (A T).2 / (T*(A T).1)) atTop (𝓝 b)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 3 ≤ k →
    let A (T : ℝ) : ℝ × ℝ :=
      let L := log T
      let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*T⌉₊
      let V (a : Fin k → ℕ) := ∏ i, a i
      let P (a : Fin k → ℕ) := log (V a)
      let J := ⌈L * log L⌉₊
      let B (x : ℝ) := ∫ u in x..π/2, sin u ^ (2*J+1)
      let W (z : (Fin k → ℕ) × (Fin k → ℕ)) :=
        1 + B ((P z.1 + P z.2) * (π/(2*(k:ℝ)*L))) / B 0
      let D := ∑ z ∈ (S ×ˢ S).filter (fun z => V z.1 = V z.2), (V z.1:ℝ)⁻¹ * W z
      let r (U : ℝ) := ⌈(2*(k:ℝ)+1)*log (8*U)⌉₊
      let R := 1 + 2*exp 1*r (2*T)*log (2*T)
      let X := ⌊T*L/(1 + 4*log L)^2⌋₊
      let w (v t : ℝ) := Complex.exp (v * Complex.I * t)
      let E (U v : ℝ) :=
        (1 / (v*Complex.I) * w v U *
          (∫ u in (0:ℝ)..1, w (v*(U/(r U*log U))) u) ^ r U).re
      let C := (((S ×ˢ S).filter (fun z => V z.1 ≠ V z.2)).filter
        (fun z => T*|P z.2 - P z.1| ≤ R)).filter (fun z => ¬(V z.1 ≤ X ∧ V z.2 ≤ X))
      (D, ∑ z ∈ C.filter (fun z => ((8*T)^(2*k:ℕ))⁻¹ ≤ W z),
        let v := P z.2 - P z.1
        (√(V z.1:ℝ))⁻¹ * (√(V z.2:ℝ))⁻¹ * (E (2*T) v - E T v) * W z)
    ∃ b : ℝ, -1 < b ∧
      Tendsto (fun T => (A T).2 / (T*(A T).1)) atTop (𝓝 b)

theorem main : H1 → H2 →
    OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R2_H3_R1
