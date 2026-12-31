import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1_H2_R1

open OMA.S_minimum_symmetric_qubit_code_three_errors

theorem OMA.solution :
    OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H3_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨y0, S, Q, hy0, hS, hQ, hineq⟩ ⟨v, hv_ortho, hv_kl⟩
  have hbound := hineq v hv_ortho hv_kl
  set Φ : Fin 37 × Fin 37 → ℂ := fun p => v 0 p.1 * v 1 p.2 - v 1 p.1 * v 0 p.2
  set ρ : (Fin 37 × Fin 37) → (Fin 37 × Fin 37) → ℂ := fun p q => Φ p * star (Φ q)
  have htr2 : (∑ p : Fin 37 × Fin 37, ρ p p) = 2 := by
    have h00 : (∑ k : Fin 37, star (v 0 k) * v 0 k) = 1 := by simpa using hv_ortho 0 0
    have h11 : (∑ k : Fin 37, star (v 1 k) * v 1 k) = 1 := by simpa using hv_ortho 1 1
    have h01 : (∑ k : Fin 37, star (v 0 k) * v 1 k) = 0 := by simpa using hv_ortho 0 1
    have h10 : (∑ k : Fin 37, star (v 1 k) * v 0 k) = 0 := by simpa using hv_ortho 1 0
    rw [Fintype.sum_prod_type]
    have hexpand : ∀ a b : Fin 37,
        ρ (a, b) (a, b) =
          (star (v 0 a) * v 0 a) * (star (v 1 b) * v 1 b) +
          (star (v 1 a) * v 1 a) * (star (v 0 b) * v 0 b) -
          (star (v 1 a) * v 0 a) * (star (v 0 b) * v 1 b) -
          (star (v 0 a) * v 1 a) * (star (v 1 b) * v 0 b) := by
      intro a b
      simp only [ρ, Φ, star_sub, star_mul']
      ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h00, h11, h01, h10]
    norm_num
  have htr4 :
      (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37,
        (ρ (i.1, i.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (i.2.2.1, i.2.2.2)).re) = 4 := by
    have hre :
        (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37,
          (ρ (i.1, i.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (i.2.2.1, i.2.2.2)).re) =
        (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37,
          ρ (i.1, i.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (i.2.2.1, i.2.2.2)).re := by
      rw [Complex.re_sum]
    rw [hre]
    have hprod :
        (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37,
          ρ (i.1, i.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (i.2.2.1, i.2.2.2)) =
        (∑ p : Fin 37 × Fin 37, ρ p p) * (∑ q : Fin 37 × Fin 37, ρ q q) := by
      simp_rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hprod, htr2]
    norm_num
  have hS_nonneg :
      0 ≤ (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37, ∑ j : Fin 37 × Fin 37 × Fin 37 × Fin 37,
        (S i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (j.2.2.1, j.2.2.2) (i.2.2.1, i.2.2.2))).re) := by
    have h := hS (fun i => Φ (i.1, i.2.1) * Φ (i.2.2.1, i.2.2.2))
    rw [Complex.re_sum] at h
    simp_rw [Complex.re_sum] at h
    refine le_trans h (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [ρ, star_mul']
    ring
  have hQ_nonneg :
      0 ≤ (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37, ∑ j : Fin 37 × Fin 37 × Fin 37 × Fin 37,
        (Q i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (j.2.2.1, j.2.2.2))).re) := by
    have h := hQ (fun i => Φ (i.1, i.2.1) * star (Φ (i.2.2.1, i.2.2.2)))
    rw [Complex.re_sum] at h
    simp_rw [Complex.re_sum] at h
    refine le_trans h (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [ρ, star_mul', star_star]
    ring
  have hsplit :
      (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37, ∑ j : Fin 37 × Fin 37 × Fin 37 × Fin 37,
        (S i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (j.2.2.1, j.2.2.2) (i.2.2.1, i.2.2.2)) +
         Q i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (j.2.2.1, j.2.2.2))).re) =
      (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37, ∑ j : Fin 37 × Fin 37 × Fin 37 × Fin 37,
        (S i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (j.2.2.1, j.2.2.2) (i.2.2.1, i.2.2.2))).re) +
      (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37, ∑ j : Fin 37 × Fin 37 × Fin 37 × Fin 37,
        (Q i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (j.2.2.1, j.2.2.2))).re) := by
    simp_rw [Complex.add_re, Finset.sum_add_distrib]
  have hy0R : (y0 : ℝ) < 0 := Rat.cast_lt_zero.mpr hy0
  change (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37, ∑ j : Fin 37 × Fin 37 × Fin 37 × Fin 37,
    (S i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (j.2.2.1, j.2.2.2) (i.2.2.1, i.2.2.2)) +
     Q i j * (ρ (j.1, j.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (j.2.2.1, j.2.2.2))).re) ≤
    (y0 : ℝ) * (∑ i : Fin 37 × Fin 37 × Fin 37 × Fin 37,
      (ρ (i.1, i.2.1) (i.1, i.2.1) * ρ (i.2.2.1, i.2.2.2) (i.2.2.1, i.2.2.2)).re) at hbound
  rw [hsplit, htr4] at hbound
  linarith
