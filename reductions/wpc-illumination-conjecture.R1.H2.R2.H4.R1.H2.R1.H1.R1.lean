import OMAReductions.R_wpc_illumination_conjecture_R1_H2_R2_H4_R1_H2_R1

/-!
Bisect H1 band (305, 610] at n = 457.
-/

namespace OMA.R_wpc_illumination_conjecture_R1_H2_R2_H4_R1_H2_R1_H1_R1

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 457 → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 457 < n → n ≤ 610 → ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K →
    (interior K).Nonempty → ¬ IsParallelepiped K → CoveredBy K (2 ^ n - 1)

theorem main : H1 → H2 → OMA.R_wpc_illumination_conjecture_R1_H2_R2_H4_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 457
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_illumination_conjecture_R1_H2_R2_H4_R1_H2_R1_H1_R1
