import OMAReductions.R_e_topp64_polycube_unfold_R1

-- Problem: e-topp64-polycube-unfold.R1.H1
-- Credit: @parton69
-- Uses: @thatoneguy006 for the reduction, @nlhoahiep for the cell model.
-- Source: https://lefttosolve.com/r/186811
-- Source: https://topp.openproblem.net/p64

open OMA.S_e_topp64_polycube_unfold
open scoped InnerProductSpace

/-- Two adjacent edge images determine a frame. Distances to their three
vertices suffice to read off the coordinates of every point of the face. -/
theorem OMA.solution : OMA.R_e_topp64_polycube_unfold_R1.H1 := by
  rintro ⟨p, i, s⟩ f hf
  let a : Fin 2 → Fin 3 := i.succAbove
  have ha (k : Fin 2) : a k ≠ i := Fin.succAbove_ne i k
  have hi : Function.Injective a := Fin.succAbove_right_injective
  let o : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j =>
    (p j : ℝ) + (if j = i then (if s then 1 else 0) else 0)
  have ho : o ∈ cell p i s := by
    refine ⟨?_, ?_⟩
    · intro j
      by_cases h : j = i <;> cases s <;> simp [o, h]
    · simp [o]
  have low (k : Fin 2) : o (a k) = (p (a k) : ℝ) := by
    simp [o, ha k]
  let q (k : Fin 2) := o + EuclideanSpace.single (a k) (1 : ℝ)
  have hq (k : Fin 2) : q k ∈ cell p i s := by
    refine ⟨?_, ?_⟩
    · intro j
      by_cases h : j = a k
      · subst j
        simp [q, EuclideanSpace.single, PiLp.single_apply, low]
      · simpa [q, EuclideanSpace.single, PiLp.single_apply, h] using ho.1 j
    · simpa [q, EuclideanSpace.single, PiLp.single_apply, (ha k).symm] using ho.2
  let v (k : Fin 2) := f (q k) - f o
  have proj (k : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ cell p i s) :
      ⟪v k, f x - f o⟫_ℝ = x (a k) - (p (a k) : ℝ) := by
    have e₁ := hf (q k) (hq k) o ho
    have e₂ := hf x hx o ho
    have e₃ := hf (q k) (hq k) x hx
    rw [dist_eq_norm, dist_eq_norm] at e₁ e₂ e₃
    have h := norm_sub_sq_real (f (q k) - f o) (f x - f o)
    rw [sub_sub_sub_cancel_right, e₁, e₂, e₃] at h
    have g := norm_sub_sq_real (q k - o) (x - o)
    rw [sub_sub_sub_cancel_right] at g
    have hq' : q k - o = EuclideanSpace.single (a k) (1 : ℝ) := by
      exact add_sub_cancel_left _ _
    have c : ⟪q k - o, x - o⟫_ℝ = x (a k) - (p (a k) : ℝ) := by
      rw [hq', EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.sub_apply, low]
    rw [c] at g
    dsimp only [v]
    linarith only [h, g]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j k
    change ⟪v j, f (q k) - f o⟫_ℝ = _
    rw [proj j (q k) (hq k)]
    simp [q, EuclideanSpace.single, PiLp.single_apply, low, hi.eq_iff]
  have hspan := hv.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  let b := OrthonormalBasis.mk hv hspan.ge
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => (1 : ℝ) / 2
  let F := ((IsometryEquiv.subRight (f o)).trans b.repr.toIsometryEquiv).trans
    (IsometryEquiv.subRight m)
  refine ⟨F, fun _ => 0, a, fun _ => 1, ⟨hi, fun k => ⟨ha k, Or.inl rfl⟩⟩, ?_⟩
  intro x hx k
  have hb : b k = v k := congrFun (OrthonormalBasis.coe_mk hv hspan.ge) k
  have he : F (f x) k = x (a k) - (p (a k) : ℝ) - 1 / 2 := by
    change (b.repr (f x - f o) - m) k = _
    rw [PiLp.sub_apply, b.repr_apply_apply, hb, proj k x hx] <;> rfl
  rw [he]
  simp only [Int.cast_zero, Int.cast_one]
  ring
