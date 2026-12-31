import OMAStatements.S_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016

/-!
A split of Saari's conjecture (n ≥ 4 bodies, dimension 2 or 3) into two cases. It proves nothing by itself.

A configuration is called central at a time if every acceleration is one common real multiple of the position
relative to the centre of mass. The mutual distances are called stationary at a time if all their derivatives
vanish at that time. The first case consists of the solutions with constant moment of inertia for which
  (a) at some time all mutual distances are stationary and the configuration is central, or
  (b) d = 2 and at some time all mutual distances are stationary and the bodies are not collinear, or
  (c) the configuration is central at every time, or
  (d) the bodies are collinear at every time.
The second case consists of the solutions with constant moment of inertia for which none of these holds.
-/

namespace OMA.R_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016_R1

open OMA.S_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016

/-- For n ≥ 4 positive masses in dimension d = 2 or 3, a solution with constant moment of inertia on J has constant mutual distances if at some time all distances are stationary with a central or (for d = 2) noncollinear configuration, or the configuration is central at every time, or collinear at every time. -/
def H1 : Prop :=
  ∀ (n d : ℕ), 4 ≤ n → (d = 2 ∨ d = 3) →
    ∀ m : Fin n → ℝ, (∀ i, 0 < m i) →
    ∀ J : Set ℝ, IsOpen J → J.OrdConnected → J.Nonempty →
    ∀ q : ℝ → Fin n → EuclideanSpace ℝ (Fin d), IsNewtonianSolution m J q →
    (∀ s ∈ J, ∀ t ∈ J, momentOfInertia m (q s) = momentOfInertia m (q t)) →
    ((∃ t ∈ J, (∀ i j : Fin n, deriv (fun s => dist (q s i) (q s j)) t = 0) ∧
        ((∃ l : ℝ, ∀ i, deriv (deriv q) t i = l • (q t i - centreOfMass m (q t))) ∨
          (d = 2 ∧ ¬ Collinear ℝ (Set.range (q t))))) ∨
      (∀ t ∈ J, ∃ l : ℝ, ∀ i, deriv (deriv q) t i = l • (q t i - centreOfMass m (q t))) ∨
      (∀ t ∈ J, Collinear ℝ (Set.range (q t)))) →
    ∀ i j : Fin n, ∀ s ∈ J, ∀ t ∈ J, dist (q s i) (q s j) = dist (q t i) (q t j)

/-- For n ≥ 4 positive masses in dimension d = 2 or 3, a solution with constant moment of inertia on J has constant mutual distances if at every time with all distances stationary the configuration is not central and (for d = 2) is collinear, at some time it is not central, and at some time it is not collinear. -/
def H2 : Prop :=
  ∀ (n d : ℕ), 4 ≤ n → (d = 2 ∨ d = 3) →
    ∀ m : Fin n → ℝ, (∀ i, 0 < m i) →
    ∀ J : Set ℝ, IsOpen J → J.OrdConnected → J.Nonempty →
    ∀ q : ℝ → Fin n → EuclideanSpace ℝ (Fin d), IsNewtonianSolution m J q →
    (∀ s ∈ J, ∀ t ∈ J, momentOfInertia m (q s) = momentOfInertia m (q t)) →
    (∀ t ∈ J, (∀ i j : Fin n, deriv (fun s => dist (q s i) (q s j)) t = 0) →
      (¬ ∃ l : ℝ, ∀ i, deriv (deriv q) t i = l • (q t i - centreOfMass m (q t))) ∧
        (d = 2 → Collinear ℝ (Set.range (q t)))) →
    (∃ t ∈ J, ¬ ∃ l : ℝ, ∀ i, deriv (deriv q) t i = l • (q t i - centreOfMass m (q t))) →
    (∃ t ∈ J, ¬ Collinear ℝ (Set.range (q t))) →
    ∀ i j : Fin n, ∀ s ∈ J, ∀ t ∈ J, dist (q s i) (q s j) = dist (q t i) (q t j)

theorem main : H1 → H2 →
    type_of% @OMA.S_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016.main := by
  intro h₁ h₂ n d hn hd m hm J hJ hc hne q hq hI
  by_cases ha : ∃ t ∈ J, (∀ i j : Fin n, deriv (fun s => dist (q s i) (q s j)) t = 0) ∧
      ((∃ l : ℝ, ∀ i, deriv (deriv q) t i = l • (q t i - centreOfMass m (q t))) ∨
        (d = 2 ∧ ¬ Collinear ℝ (Set.range (q t))))
  · exact h₁ n d hn hd m hm J hJ hc hne q hq hI (Or.inl ha)
  by_cases hb : ∀ t ∈ J, ∃ l : ℝ, ∀ i, deriv (deriv q) t i = l • (q t i - centreOfMass m (q t))
  · exact h₁ n d hn hd m hm J hJ hc hne q hq hI (Or.inr (Or.inl hb))
  by_cases hl : ∀ t ∈ J, Collinear ℝ (Set.range (q t))
  · exact h₁ n d hn hd m hm J hJ hc hne q hq hI (Or.inr (Or.inr hl))
  refine h₂ n d hn hd m hm J hJ hc hne q hq hI (fun t ht hs => ⟨fun h => ?_, fun h => ?_⟩) ?_ ?_
  · exact ha ⟨t, ht, hs, Or.inl h⟩
  · by_contra h'
    exact ha ⟨t, ht, hs, Or.inr ⟨h, h'⟩⟩
  · by_contra h
    exact hb fun t ht => by_contra fun h' => h ⟨t, ht, h'⟩
  · by_contra h
    exact hl fun t ht => by_contra fun h' => h ⟨t, ht, h'⟩

end OMA.R_saari_s_conjecture_constant_moment_of_inertia_forces_a_relat_p_0016_R1
