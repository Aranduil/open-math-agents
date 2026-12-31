import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H4_R1

-- Reduction RiemannZetaMoments.moment_isEquiv.R1.H3.R3.H4.R1.H2.R1 of step RiemannZetaMoments.moment_isEquiv.R1.H3.R3.H4.R1.H2
-- Credit: @adavidzh

open Real Set Filter Topology MeasureTheory RiemannZetaMoments

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H4_R1_H2_R1

open OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → 3 ≤ k →
    let E (T : ℝ) :=
      ∑ j ∈ Finset.Ico 2 (⌊T⌋₊+1),
        let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
        let b := min ((j:ℝ)+1) T
        ∑ z ∈ S ×ˢ S,
          let m := ∏ i, z.1 i
          let n := ∏ i, z.2 i
          let v := log n - log m
          (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ *
            (if v = 0 then 0 else (sin (v*b)-sin (v*j))/v)
    let Q (j : ℕ) := E j / ((j:ℝ)*log j^(k^2))
    ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 3 ≤ k →
    let E (T : ℝ) :=
      ∑ j ∈ Finset.Ico 2 (⌊T⌋₊+1),
        let S := Fintype.piFinset fun _ : Fin k => Finset.Icc 1 ⌈4*(j:ℝ)⌉₊
        let b := min ((j:ℝ)+1) T
        ∑ z ∈ S ×ˢ S,
          let m := ∏ i, z.1 i
          let n := ∏ i, z.2 i
          let v := log n - log m
          (√(m:ℝ))⁻¹ * (√(n:ℝ))⁻¹ *
            (if v = 0 then 0 else (sin (v*b)-sin (v*j))/v)
    let Q (j : ℕ) := E j / ((j:ℝ)*log j^(k^2))
    ∃ c : ℝ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico 16 n,
      (log ((j:ℝ)+1)-log j)*(2*Q j - Q (j/2) - Q (j/3))) atTop (𝓝 c)

theorem main : H1 → H2 →
    OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H3_R3_H4_R1_H2_R1
