import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2_H3_R1

-- Step DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R2.H3.R1.H2: hypothesis H2 of reduction DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R2.H3.R1
-- Credit: @doncan-orozco
-- H2 := ∀ (n : Type) [Fintype n] [DecidableEq n], ¬ Nonempty n → Fintype.card n = 4 →     ∀ U : unitary (Matrix n n ℂ), (∀ i j, (U.val i j).im = 0) →     ∀ (s : Equiv.Perm n) (a b : n → ℂ),     let w (σ : Equiv.Perm n) :=       (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re     let p (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re     (∀ σ, p σ ≤ p s) → 7 ≤ (Finset.univ.filter (fun σ => p σ = p s)).card →       (∑ σ, w σ * p σ) ≤ p s

theorem OMA.solution : OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2_H3_R1.H2 := by
  intro n _ _ hn hc
  exact absurd (Fintype.card_pos_iff.mp (by omega)) hn

