import OMAReductions.R_Erdos1109_erdos_1109_R2_H2_R1_H1_R1

-- Reduction Erdos1109.erdos_1109.R2.H2.R1.H1.R1.H2.R1 of step Erdos1109.erdos_1109.R2.H2.R1.H1.R1.H2
-- Credit: @Gonhog-Creator

/-!
Exponent case split of the polynomial bound on Erdos1109.f: the
leaf asks f N ^ k <= C ^ k * N eventually for each 5 < k <= 10, i.e.
f N = O(N^(1/k)). The k = 10 case is the strongest and, via
f^j <= f^10 for 1 <= f, implies the smaller exponents (with the same
constant). H1 isolates k = 10; H2 keeps 5 < k <= 9.
-/

namespace OMA.R_Erdos1109_erdos_1109_R2_H2_R1_H1_R1_H2_R1

/-- The dominant exponent k = 10. -/
def H1 : Prop := ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ 10 ≤ C ^ 10 * N

/-- The remaining exponents 5 < k <= 9. -/
def H2 : Prop := ∀ k : ℕ, 5 < k → k ≤ 9 → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R2_H2_R1_H1_R1.H2 := by
  intro h10 h9 k hk5 hk10
  by_cases hk : k = 10
  · subst hk
    exact h10
  · exact h9 k hk5 (by omega)

end OMA.R_Erdos1109_erdos_1109_R2_H2_R1_H1_R1_H2_R1
