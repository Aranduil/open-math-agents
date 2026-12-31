import OMAReductions.R_oeis_a084827_R1

/-! Following the radial projection in the parent reduction by @Air-crypto,
we allow the other point to have norm greater than 2. The exact slack in
the squared distance then permits retaining all but one center. -/

namespace OMA.R_oeis_a084827_R1_H2_R1

open OMA.S_oeis_a084827

/-- Nine upper bounds on spherical codes, with one fewer center. -/
def H1 : Prop := ∀ n ∈ ([29,31,33,35,36,38,41,42,45] : List ℕ),
  ¬ ∃ c : Fin (data.getD (n-1) 0) → EuclideanSpace ℝ (Fin 3),
    (∀ i, ‖c i‖ = (n:ℝ)^((1:ℝ)/3) - 1) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)

/-- Container volumes outside the one-interior-center range. -/
def H2 : Prop := ∀ n ∈ ([47,50,52,55,56,58,60,61,63,64,66,68,69,71,75,77,79,82,84,85] : List ℕ),
  ¬ Packable ((n:ℝ)^((1:ℝ)/3)) (data.getD (n-1) 0 + 1)

private theorem push {r : ℝ} (x y : EuclideanSpace ℝ (Fin 3))
    (hx : 1 ≤ ‖x‖) (hxr : ‖x‖ ≤ r) (hyr : ‖y‖ ≤ r)
    (hr : r^2 ≤ r + 4) (hd : 2 ≤ dist x y) :
    2 ≤ dist ((r / ‖x‖) • x) y := by
  let t := r / ‖x‖
  have hp : 0 < ‖x‖ := by linarith
  have ht : 1 ≤ t := (one_le_div hp).mpr hxr
  have htx : t * ‖x‖ = r := div_mul_cancel₀ r hp.ne'
  have ny := pow_le_pow_left₀ (norm_nonneg y) hyr 2
  have d2 : 4 ≤ dist x y ^ 2 := by nlinarith
  have old := norm_sub_sq_real x y
  have new := norm_sub_sq_real (t • x) y
  rw [← dist_eq_norm] at old new
  rw [norm_smul_of_nonneg (by linarith : 0 ≤ t), real_inner_smul_left] at new
  have hrx : r ≤ r * ‖x‖ := by nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ ‖x‖-1 by linarith)]
  have core : 0 ≤ (t+1) * ‖x‖^2 - 2*inner ℝ x y := by
    nlinarith [congrArg (fun z : ℝ => z * ‖x‖) htx]
  change 2 ≤ dist (t • x) y
  nlinarith [mul_nonneg (show 0 ≤ t-1 by linarith) core, dist_nonneg (x:=t • x) (y:=y)]

/-- If r² ≤ r + 4, deleting at most one center suffices for projection:
two centers in the open unit ball would be less than two units apart. -/
theorem project_delete_one {r : ℝ} {k : ℕ} (hr : r^2 ≤ r+4)
    (pack : Packable (r+1) (k+1)) :
    ∃ c : Fin k → EuclideanSpace ℝ (Fin 3), (∀ i, ‖c i‖ = r) ∧
      ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j) := by
  obtain ⟨c,hc,hd⟩ := pack
  have bound i : ‖c i‖ ≤ r := by linarith [hc i]
  obtain ⟨p, away⟩ : ∃ p : Fin (k+1), ∀ j, j ≠ p → 1 ≤ ‖c j‖ := by
    by_cases h : ∃ i, ‖c i‖ < 1
    · obtain ⟨i,hi⟩ := h
      refine ⟨i, fun j hj => ?_⟩
      have := dist_triangle (c j) 0 (c i)
      rw [dist_zero_right, dist_zero_left] at this
      linarith [hd j i hj]
    · exact ⟨0, fun j _ => le_of_not_gt fun hj => h ⟨j,hj⟩⟩
  let u (i : Fin k) := c (p.succAbove i)
  let v (i : Fin k) := (r / ‖u i‖) • u i
  have hu i : 1 ≤ ‖u i‖ := away _ (Fin.succAbove_ne _ _)
  have hru i : ‖u i‖ ≤ r := bound _
  have hv i : ‖v i‖ = r := by
    have hp : 0 < ‖u i‖ := by linarith [hu i]
    have hpos : 0 ≤ r := by linarith [hru i]
    exact (norm_smul_of_nonneg (div_nonneg hpos hp.le) _).trans (div_mul_cancel₀ r hp.ne')
  refine ⟨v,hv,fun i j hij => ?_⟩
  have hs : 2 ≤ dist (u i) (u j) := hd _ _ (fun h => hij (p.succAbove_right_injective h))
  have hfirst : 2 ≤ dist (v i) (u j) := push _ _ (hu i) (hru i) (hru j) hr hs
  rw [dist_comm] at hfirst ⊢
  exact push _ _ (hu j) (hru j) (hv i).le hr hfirst

/-- Conversely an arrangement on the shell can always be augmented by the
origin when the shell radius is at least two. -/
theorem packing_iff_shell {r : ℝ} {k : ℕ} (hr : r^2 ≤ r+4) (hr2 : 2 ≤ r) :
    Packable (r+1) (k+1) ↔ ∃ c : Fin k → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖c i‖ = r) ∧ ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j) := by
  refine ⟨project_delete_one hr, ?_⟩
  rintro ⟨c,hc,hd⟩
  refine ⟨Fin.cases 0 c,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simp; linarith
    | succ i => simp [hc]
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all

theorem main : H1 → H2 → OMA.R_oeis_a084827_R1.H2 := by
  intro boundary larger n hn
  by_cases h : n ∈ ([29,31,33,35,36,38,41,42,45] : List ℕ)
  · intro pack
    apply boundary n h
    let R := (n:ℝ)^((1:ℝ)/3)
    have h45 : n ≤ 45 := by simp at h; omega
    have hpow : R^3 = n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hl : 0 ≤ R := Real.rpow_nonneg (by positivity) _
    have hh : R ≤ 89/25 := by
      apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
      rw [hpow]
      have : (n:ℝ) ≤ 45 := by exact_mod_cast h45
      linarith
    have hlow : 1 ≤ R := by
      by_contra! hh'
      have hc := pow_lt_pow_left₀ hh' hl (by decide : 3 ≠ 0)
      rw [hpow,one_pow] at hc
      have : 1 ≤ n := by simp at h; omega
      exact hc.not_ge (by exact_mod_cast this)
    apply project_delete_one (r := R-1)
    · nlinarith [mul_nonneg (show 0 ≤ 89/25-R by linarith) (show 0 ≤ R+14/25 by linarith)]
    · simpa [R] using pack
  · apply larger n
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h hn ⊢
    tauto

end OMA.R_oeis_a084827_R1_H2_R1
