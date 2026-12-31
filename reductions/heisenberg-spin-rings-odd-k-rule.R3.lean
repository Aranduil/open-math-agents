import OMAStatements.S_heisenberg_spin_rings_odd_k_rule

/-!
A split of the k-rule for odd Heisenberg spin rings into two cases.
The first case is that N does not divide a and (aN)³ ≤ 4(d − 1), which is 8s for the spin s = (d − 1)/2.
The second case is everything else: N divides a, or 4(d − 1) < (aN)³.
The split proves nothing by itself.
-/

namespace OMA.R_heisenberg_spin_rings_odd_k_rule_R3

open OMA.S_heisenberg_spin_rings_odd_k_rule

/-- The k-rule for odd N ≥ 5 when N does not divide a and (aN)³ ≤ 4(d − 1). -/
def H1 : Prop :=
  ∀ N d a : ℕ, 5 ≤ N → Odd N → 2 ≤ d → ¬ N ∣ a → (a * N) ^ 3 ≤ 4 * (d - 1) →
    ∃ E : ℝ, IsLeast (sectorLevels N d a) E ∧
      Module.finrank ℂ (lowestSpace N d a E) = 2 ∧
      Module.finrank ℂ (↥(lowestSpace N d a E ⊓ shiftSpace N d (a * (N + 1) / 2 : ℕ))) = 1 ∧
      Module.finrank ℂ (↥(lowestSpace N d a E ⊓ shiftSpace N d (-((a * (N + 1) / 2 : ℕ) : ℤ)))) = 1

/-- The k-rule for odd N ≥ 5 when N divides a or 4(d − 1) < (aN)³. -/
def H2 : Prop :=
  ∀ N d a : ℕ, 5 ≤ N → Odd N → 2 ≤ d → 2 * a ≤ N * (d - 1) →
    (N ∣ a ∨ 4 * (d - 1) < (a * N) ^ 3) →
    ∃ E : ℝ, IsLeast (sectorLevels N d a) E ∧
      (N ∣ a → Module.finrank ℂ (lowestSpace N d a E) = 1 ∧
        ∀ v ∈ lowestSpace N d a E, (shift N d).mulVec v = v) ∧
      (¬ N ∣ a → Module.finrank ℂ (lowestSpace N d a E) = 2 ∧
        Module.finrank ℂ (↥(lowestSpace N d a E ⊓ shiftSpace N d (a * (N + 1) / 2 : ℕ))) = 1 ∧
        Module.finrank ℂ (↥(lowestSpace N d a E ⊓ shiftSpace N d (-((a * (N + 1) / 2 : ℕ) : ℤ)))) = 1)

theorem main : H1 → H2 → type_of% @OMA.S_heisenberg_spin_rings_odd_k_rule.main := by
  intro h₁ h₂ N d a hN ho hd ha
  by_cases h : N ∣ a ∨ 4 * (d - 1) < (a * N) ^ 3
  · exact h₂ N d a hN ho hd ha h
  · have hdiv : ¬ N ∣ a := fun h' => h (Or.inl h')
    have hbig : (a * N) ^ 3 ≤ 4 * (d - 1) := not_lt.mp fun h' => h (Or.inr h')
    obtain ⟨E, hE, hs⟩ := h₁ N d a hN ho hd hdiv hbig
    exact ⟨E, hE, fun h' => absurd h' hdiv, fun _ => hs⟩

end OMA.R_heisenberg_spin_rings_odd_k_rule_R3
