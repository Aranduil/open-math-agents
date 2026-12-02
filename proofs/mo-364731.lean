import OMAStatements.S_mo_364731

-- Credit: @Aranduil
open Matrix OMA.S_mo_364731

private theorem rankOne {ι : Type} [Fintype ι] (v : ι → ℝ) :
    (vecMulVec v v).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star v

private theorem form_nonneg {ι : Type} [Fintype ι] (K : Matrix ι ι ℝ)
    (h : K.PosSemidef) (v : ι → ℝ) : 0 ≤ ∑ i, ∑ j, v i * v j * K i j := by
  simpa [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using
    h.dotProduct_mulVec_nonneg v

/-- Entrywise summation of the Schur powers of a positive semidefinite matrix. -/
private theorem geometric {ι : Type} [Fintype ι] (K : Matrix ι ι ℝ)
    (h : K.PosSemidef) (hlt : ∀ i j, |K i j| < 1) :
    Matrix.PosSemidef (fun i j => (1 - K i j)⁻¹) := by
  have hp (k : ℕ) : Matrix.PosSemidef (fun i j => (K i j) ^ k) := by
    induction k with
    | zero =>
      have he : (fun i j => K i j ^ 0) = vecMulVec (fun _ : ι => (1 : ℝ)) (fun _ => 1) := by
        ext i j
        simp [vecMulVec]
      rw [he]
      exact rankOne _
    | succ k ih =>
      have he : (fun i j => K i j ^ (k+1)) = hadamard (fun i j => K i j ^ k) K := by
        ext i j
        exact pow_succ _ _
      rw [he]
      exact ih.hadamard h
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply IsHermitian.ext
    intro i j
    have hs : K j i = K i j := by simpa using h.isHermitian.apply i j
    simp [hs]
  · intro v
    have hentry (i j : ι) : HasSum (fun k : ℕ => K i j ^ k) (1 - K i j)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (ξ := K i j) (by simpa only [Real.norm_eq_abs] using hlt i j)
    have hs : HasSum (fun k : ℕ => ∑ i, ∑ j, v i * v j * (K i j) ^ k)
        (∑ i, ∑ j, v i * v j * (1 - K i j)⁻¹) := by
      apply hasSum_sum
      intro i _
      apply hasSum_sum
      intro j _
      exact HasSum.mul_left (v i * v j) (hentry i j)
    have hn := hs.nonneg (fun k => form_nonneg _ (hp k) v)
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hn

private noncomputable def t (x : ℝ) := (x - 1) / (x + 1)
private noncomputable def u (x : ℝ) := 2 * x / (x + 1)^2
private noncomputable def q (x y : ℝ) := x*y/(x+y)^2
private noncomputable def r (x y : ℝ) := x*y/(x^2+x*y+y^2)

private theorem t_small {x : ℝ} (hx : 0 < x) : |t x| < 1 := by
  rw [abs_lt]
  unfold t
  constructor
  · apply (lt_div_iff₀ (by linarith)).mpr
    linarith
  · apply (div_lt_iff₀ (by linarith)).mpr
    linarith

private theorem q_transform {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    q x y = u x * u y * ((1 - t x * t y)⁻¹ * (1 - t x * t y)⁻¹) := by
  have ht : 1 - t x * t y = 2*(x+y)/((x+1)*(y+1)) := by
    unfold t
    field_simp [show x+1 ≠ 0 by linarith, show y+1 ≠ 0 by linarith]
    ring
  rw [ht, inv_div]
  unfold q u
  field_simp [show x+1 ≠ 0 by linarith, show y+1 ≠ 0 by linarith,
    show x+y ≠ 0 by positivity]

private theorem q_small {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : |q x y| < 1 := by
  unfold q
  rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
  nlinarith [sq_nonneg x, sq_nonneg y, mul_pos hx hy]

private theorem r_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    r x y = q x y * (1 - q x y)⁻¹ := by
  have h : 1 - q x y = (x^2+x*y+y^2)/(x+y)^2 := by
    unfold q
    field_simp [show x+y ≠ 0 by positivity]
    ring
  rw [h, inv_div]
  unfold q r
  field_simp [show x+y ≠ 0 by positivity, show x^2+x*y+y^2 ≠ 0 by positivity]

theorem OMA.solution : type_of% @OMA.S_mo_364731.main := by
  classical
  intro n a c ha
  let x (i : Fin n) : ℝ := a i
  have hx (i : Fin n) : 0 < x i := by dsimp [x]; exact_mod_cast ha i
  let T := vecMulVec (fun i => t (x i)) (fun i => t (x i))
  have hT : T.PosSemidef := rankOne _
  have hsmall (i j : Fin n) : |T i j| < 1 := by
    rw [show T i j = t (x i) * t (x j) from rfl, abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (t_small (hx i)) (t_small (hx j)).le
  have hG := geometric T hT hsmall
  let Q : Matrix (Fin n) (Fin n) ℝ := fun i j => q (x i) (x j)
  have hQ : Q.PosSemidef := by
    have he : Q = hadamard (vecMulVec (fun i => u (x i)) (fun i => u (x i)))
        (hadamard (fun i j => (1 - T i j)⁻¹) (fun i j => (1 - T i j)⁻¹)) := by
      ext i j
      exact q_transform (hx i) (hx j)
    rw [he]
    exact (rankOne _).hadamard (hG.hadamard hG)
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j => r (x i) (x j)
  have hR : R.PosSemidef := by
    have he : R = hadamard Q (fun i j => (1 - Q i j)⁻¹) := by
      ext i j
      exact r_eq (hx i) (hx j)
    rw [he]
    exact hQ.hadamard (geometric Q hQ (fun i j => q_small (hx i) (hx j)))
  have he : (fun i j => invJ (a i) (a j) : Matrix (Fin n) (Fin n) ℝ) =
      (1 / 256 : ℝ) • (hadamard R R + hadamard (hadamard R R) R) := by
    ext i j
    change invJ (a i) (a j) = 1/256 * (r (x i) (x j) * r (x i) (x j) +
      (r (x i) (x j) * r (x i) (x j)) * r (x i) (x j))
    unfold invJ r x
    have hi : 0 < (a i : ℝ) := hx i
    have hj : 0 < (a j : ℝ) := hx j
    field_simp [show (a i : ℝ)^2 + (a i : ℝ)*(a j : ℝ) + (a j : ℝ)^2 ≠ 0 by positivity]
    ring
  apply form_nonneg _ _ c
  rw [he]
  exact ((hR.hadamard hR).add ((hR.hadamard hR).hadamard hR)).smul (by norm_num)
