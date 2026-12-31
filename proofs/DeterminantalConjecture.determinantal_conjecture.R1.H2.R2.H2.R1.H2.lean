import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R2_H2_R1

-- Step DeterminantalConjecture.determinantal_conjecture.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction DeterminantalConjecture.determinantal_conjecture.R1.H2.R2.H2.R1
-- Credit: @doncan-orozco
-- H2 := ∀ (n : Type) [Fintype n] [DecidableEq n] (a b : n → ℂ) (U : unitary (Matrix n n ℂ)) (T : Finset n) (k : n), ¬ Nonempty n → 4 ≤ Fintype.card n → 3 ≤ T.card → k ∈ T →     let w (σ : Equiv.Perm n) :=       (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re     let v (σ : Equiv.Perm n) : ℂ × ℂ :=       let p := ∏ i ∈ T.erase k, (a i + b (σ i))       (p, b (σ k) * p)     let block (IJ : Finset n × Finset n) (σ : Equiv.Perm n) : ℝ :=       if ∀ i ∈ IJ.1, σ i ∈ IJ.2 then 1 else 0     ∀ (f : (ℂ × ℂ) →ₗ[ℝ] ℝ) (s : Equiv.Perm n), (∃ z : ℂ, f (0, z) ≠ 0) →       (∀ σ, f (v σ) ≤ f (v s)) →       (∀ g : (ℂ × ℂ) →ₗ[ℝ] ℝ,         (∀ σ, f (v σ) = f (v s) → g (v σ) = g (v s)) →         ∃ r : ℝ, ∀ σ, g (v σ) - g (v s) = r * (f (v σ) - f (v s))) →       (∃ σ, w σ < 0 ∧ f (v σ) < f (v s)) →       (fun σ => f (v s) - f (v σ)) ∉ Submodule.span ℝ≥0 (Set.range block) →       ∑ σ, w σ * f (v σ) ≤ f (v s)

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R2_H2_R1.H2 := by
  -- vacuous: k is an element of n, against the hypothesis that n is empty
  intro n _ _ a b U T k hne
  exact (hne ⟨k⟩).elim
