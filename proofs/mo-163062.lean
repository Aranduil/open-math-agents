import OMAStatements.S_mo_163062
import Mathlib

open OMA.S_mo_163062 in
theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro ι _ _ p q a b q₁₁ q₁₂ q₂₂ Q hQ C
  have key : ∀ (t : ℝ) (v : ℝ × ℝ), 0 ≤ t →
      a + linearTerm b (t • v) + Q (t • v) - Real.sqrt (squaredLength (t • v)) =
        a - t * (Real.sqrt (squaredLength v) - linearTerm b v) + t ^ 2 * Q v := by
    intro t v ht
    have : squaredLength (t • v) = t ^ 2 * squaredLength v := by
      simp [squaredLength]; ring
    rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    simp [linearTerm,Q,quadraticTerm]; ring
  constructor
  · intro h
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have ha : 0 ≤ a := by
      have h0 := h ((0 : ℝ) • edgePoint (p i0) (q i0) 0)
        ⟨i0, 0, 0, ⟨le_refl _, zero_le_one⟩, ⟨le_refl _, zero_le_one⟩, rfl⟩
      rw [key 0 _ (le_refl _)] at h0
      simpa using h0
    refine ⟨ha, fun i u hu => ?_⟩
    intro v s d
    have hA : 0 ≤ Q v := hQ v
    have g : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a - t * d + t ^ 2 * Q v := by
      intro t ht
      have h1 := h (t • v) ⟨i, u, t, hu, ht, rfl⟩
      rw [key t v ht.1] at h1; exact h1
    constructor
    · have := g 1 ⟨zero_le_one, le_refl _⟩; linarith
    · intro hd1 hd2
      have hApos : 0 < Q v := by linarith
      have h2 := g (d / (2 * Q v)) ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
      field_simp at h2
      linarith
  · rintro ⟨ha, hcond⟩ x ⟨i, u, t, hu, ht, rfl⟩
    rw [key t _ ht.1]
    obtain ⟨c1,c2⟩ := hcond i u hu
    have hA : 0 ≤ Q (edgePoint (p i) (q i) u) := hQ _
    set v := edgePoint (p i) (q i) u
    set d := Real.sqrt (squaredLength v) - linearTerm b v
    set A := Q v
    rcases le_or_gt d 0 with hd | hd
    · nlinarith [mul_nonneg ht.1 (neg_nonneg.2 hd), mul_nonneg (sq_nonneg t) hA]
    rcases le_or_gt (2 * A) d with hd2 | hd2
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hd2),
        mul_nonneg (sq_nonneg (1-t)) hA]
    · have hApos : 0 < A := by linarith
      have h4 := c2 hd hd2
      nlinarith [sq_nonneg (2 * A * t - d)]
