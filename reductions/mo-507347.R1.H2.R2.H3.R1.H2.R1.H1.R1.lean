import OMAReductions.R_mo_507347_R1_H2_R2_H3_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_mo_507347_R1_H2_R2_H3_R1_H2_R1_H1_R1

open Real Filter Topology MeasureTheory ProbabilityTheory Set

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ∀ a:ℝ, 0<a → OMA.S_mo_507347.H (2*k) a=0 →
    (∃ u v:ℝ, a<u ∧ u<v ∧ ∀ x:ℝ, a<x → (OMA.S_mo_507347.H (2*k) x=0 ↔ x=u ∨ x=v)) →
    ∀ G:ℝ→ℝ, AnalyticOnNhd ℝ G (Ici 0) →
      (∀ᶠ t:ℝ in 𝓝[>] 0, G t=1+2*(k:ℝ)* ∑' n:ℕ, (-1:ℝ)^n/((n:ℝ)+1)*
        (∫ x:ℝ in {x:ℝ | a < |x|},(OMA.S_mo_507347.H (2*k) x)^(n+2) ∂(gaussianReal 0 1))*
        t^(n+2)/((k*n+2*k).factorial:ℝ)) →
      ∀ t:ℝ, (1/5:ℝ)^k*Real.sqrt ((2*k).factorial:ℝ)≤t → 0≤G t

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ∀ a:ℝ, 0<a → OMA.S_mo_507347.H (2*k) a=0 →
    (∃ u v:ℝ, a<u ∧ u<v ∧ ∀ x:ℝ, a<x → (OMA.S_mo_507347.H (2*k) x=0 ↔ x=u ∨ x=v)) →
    ∀ G:ℝ→ℝ, AnalyticOnNhd ℝ G (Ici 0) →
      (∀ᶠ t:ℝ in 𝓝[>] 0, G t=1+2*(k:ℝ)* ∑' n:ℕ, (-1:ℝ)^n/((n:ℝ)+1)*
        (∫ x:ℝ in {x:ℝ | a < |x|},(OMA.S_mo_507347.H (2*k) x)^(n+2) ∂(gaussianReal 0 1))*
        t^(n+2)/((k*n+2*k).factorial:ℝ)) →
      ∀ t:ℝ, (1/5:ℝ)^k*Real.sqrt ((2*k).factorial:ℝ)≤t → 0≤G t

theorem main : H1 → H2 → OMA.R_mo_507347_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_507347_R1_H2_R2_H3_R1_H2_R1_H1_R1
