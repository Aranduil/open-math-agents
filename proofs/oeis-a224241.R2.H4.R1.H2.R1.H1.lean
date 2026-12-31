import OMAReductions.R_oeis_a224241_R2_H4_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A224241 (value 136622606520).
-- Only a finite starting segment of the infinitude question is treated.

-- The ninth nonzero value in the displayed sequence has exactly three
-- factors of two. It supplies witnesses for all smaller cutoffs.
private theorem landmark (N : ℕ) (h : N < 136622606520) :
    ∃ k : ℕ, N < k ∧ ∃ x y : ℕ, k^2 ^^^ (k+1)^2 = x^2 ∧ k^2 ^^^ (k+2)^2 = y^2 ∧
    ∀ B q : ℕ, (∃ s : ℕ, B = 2^s) → 64 ≤ B → q % 2 = 1 → k=B*q →
      B^3 ≤ x^2 ∧ B^3 < 4*(k+1) ∧ ∃ a b : ℤ, (x:ℤ)^2 = (1+B*a)^2 ∧ (y:ℤ)^2 = (2+B*b)^2 ∧
      (∃ d : ℤ, 4*(b-a) = B*(2*d+1)) ∧ ∃ t : ℤ, a+b=2*(2*t+1) := by
  refine ⟨136622606520,h,526887,1962550,by decide +kernel,by decide +kernel,?_⟩
  rintro B q ⟨s,rfl⟩ hB _ e
  have large : 4 ≤ s := by
    by_contra! h
    interval_cases s <;> norm_num at hB
  have bad : 2^4 ∣ (136622606520 : ℕ) :=
    e.symm ▸ dvd_trans (pow_dvd_pow 2 large) (dvd_mul_right _ q)
  exact (by decide : ¬ 2^4 ∣ (136622606520 : ℕ)) bad |>.elim

theorem OMA.solution : OMA.R_oeis_a224241_R2_H4_R1_H2_R1.H1 := by
  intro N _ hi
  exact landmark N (by omega)
