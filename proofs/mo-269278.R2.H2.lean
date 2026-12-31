import OMAReductions.R_mo_269278_R2

-- Step mo-269278.R2.H2: hypothesis H2 of reduction mo-269278.R2
-- Credit: @PythonProgrammer77
-- H2 := ∀ t : ℚ, 0 < t → IsSquare (1+t) → IsSquare (1-t) →     ∃ x : ℚ, 1 < x ∧ 2 * area x = t

-- The formula called area in the question is the product of the
-- two legs. The common scaling factor cancels for equalities of areas.
-- Start with the reconstruction lemma of @Aranduil in the parent.

namespace OMA.UnitRight269278

open OMA.S_mo_269278

/-- Swapping the legs is the only possible ambiguity. -/
lemma area_fiber {x y : ℚ} (hx : 1 < x) (hy : 1 < y) :
    area x = area y ↔ x = y ∨ (x-1)*(y-1) = 2 := by
  have hp : 0 < x*y := mul_pos (by linarith) (by linarith)
  have hp' : 0 < x*y+1 := by linarith
  have hp'' : 0 < x*y+x+y-1 := by linarith
  unfold area
  rw [div_eq_div_iff (by positivity) (by positivity), ← sub_eq_zero,
    show 2*x*(x^2-1)*(y^2+1)^2-2*y*(y^2-1)*(x^2+1)^2 =
      (-2)*(x*y+1)*(x*y+x+y-1)*((x-y)*((x-1)*(y-1)-2)) by ring]
  have hn : (-2)*(x*y+1)*(x*y+x+y-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp'.ne') hp''.ne'
  rw [mul_eq_zero, or_iff_right hn, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The smaller parameter is characterized without an irrational cutoff. -/
theorem unique_parameter (t : ℚ) (ht : 0 < t)
    (hp : IsSquare (1+t)) (hm : IsSquare (1-t)) :
    ∃! x : ℚ, 1 < x ∧ (x-1)^2 ≤ 2 ∧ 2 * area x = t := by
  have he : ∃ x : ℚ, 1 < x ∧ (x-1)^2 ≤ 2 ∧ 2 * area x = t := by
    obtain ⟨x,hx,ha⟩ := OMA.R_mo_269278_R2.reconstruct t ht hp hm
    by_cases hle : (x-1)^2 ≤ 2
    · exact ⟨x,hx,hle,ha⟩
    let y := 1+2/(x-1)
    have hd : 0 < x-1 := by linarith
    have hy : 1 < y := lt_add_of_pos_right _ (div_pos (by norm_num) hd)
    have hprod : (x-1)*(y-1) = 2 := by
      unfold y
      field_simp
      ring
    have hl : y < x := by nlinarith
    have heq := (area_fiber hx hy).mpr (Or.inr hprod)
    exact ⟨y,hy,by nlinarith,by rw [← heq,ha]⟩
  obtain ⟨x,hx,hl,ha⟩ := he
  refine ⟨x,⟨hx,hl,ha⟩,?_⟩
  rintro y ⟨hy,hu,hb⟩
  rcases (area_fiber hy hx).mp (by linarith) with h|h
  · exact h
  · have hs : (y-x)^2 = 0 := by nlinarith [sq_nonneg (y-x)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

end OMA.UnitRight269278

theorem OMA.solution : OMA.R_mo_269278_R2.H2 := by
  intro t ht hp hm
  obtain ⟨x,⟨hx,_,ha⟩,_⟩ := OMA.UnitRight269278.unique_parameter t ht hp hm
  exact ⟨x,hx,ha⟩
