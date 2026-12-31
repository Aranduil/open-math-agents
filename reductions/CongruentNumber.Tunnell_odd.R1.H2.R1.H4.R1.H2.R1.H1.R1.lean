import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H2_R1_H4_R1_H2_R1

/-!
Bisect H1 band (302, 604] at d = 453.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 302 < d → d ≤ 453 → Squarefree d → (d%8=1 ∨ d%8=2 ∨ d%8=3) →
    ¬((d.Prime ∧ d%8=3) ∨ ∃ p:ℕ, p.Prime ∧ p%8=5 ∧ d=2*p) →
    ∀ L:ℂ→ℂ, Differentiable ℂ L → (∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LSeries s) →
    (∃ P : (⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine.Point, ∀ m:ℕ, 0 < m → m • P≠0) → L 1=0

def H2 : Prop :=
  ∀ d : ℕ, 453 < d → d ≤ 604 → Squarefree d → (d%8=1 ∨ d%8=2 ∨ d%8=3) →
    ¬((d.Prime ∧ d%8=3) ∨ ∃ p:ℕ, p.Prime ∧ p%8=5 ∧ d=2*p) →
    ∀ L:ℂ→ℂ, Differentiable ℂ L → (∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LSeries s) →
    (∃ P : (⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine.Point, ∀ m:ℕ, 0 < m → m • P≠0) → L 1=0

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 453
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1_H4_R1_H2_R1_H1_R1
