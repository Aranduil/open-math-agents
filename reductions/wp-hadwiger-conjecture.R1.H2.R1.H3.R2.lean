import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1

-- Reduction wp-hadwiger-conjecture.R1.H2.R1.H3.R2 of step wp-hadwiger-conjecture.R1.H2.R1.H3
-- Credit: @Gonhog-Creator

/-!
Case split at dimension 4 of the higher-dimensional case of the
Hadwiger covering conjecture (every compact convex body in R^n with
nonempty interior is covered by 2^n smaller homothetic copies, with
fewer than 2^n copies possible iff the body is not a parallelepiped;
open for every n >= 4). H1 isolates dimension 4 - the first unsolved
dimension, after the parent separated off the n = 3 cases. H2 keeps
all dimensions n >= 5.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R2

open OMA.S_wp_hadwiger_conjecture

/-- The four-dimensional case. -/
def H1 : Prop := ∀ K : Set (Fin 4 → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
      CoveredBy K (2 ^ 4) ∧ (¬ CoveredBy K (2 ^ 4 - 1) ↔ IsParallelepiped K)

/-- All dimensions 5 and above. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty →
      CoveredBy K (2 ^ n) ∧ (¬ CoveredBy K (2 ^ n - 1) ↔ IsParallelepiped K)

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 n hn K hK hco hint
  by_cases h4 : n = 4
  · subst h4
    exact h1 K hK hco hint
  · exact h2 n (by omega) K hK hco hint

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H3_R2
