import OMAReductions.R_mo_460867_R1
import Mathlib.Tactic.Linarith

-- Credit: @sunidhiashtekar
open OMA.S_mo_460867 Set
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_mo_460867_R1.H1 := by
  intro n S a b support
  let F := convexHull ℝ (face S a b)
  let T := {x : Klein n | ⟪a,x⟫ ≤ b ∧ (⟪a,x⟫ = b → x ∈ F)}
  have contains : S ⊆ T := fun x hx =>
    ⟨support x hx, fun eq => subset_convexHull ℝ _ ⟨hx, eq⟩⟩
  have closed : Convex ℝ T := by
    apply convex_iff_forall_pos.2
    intro x hx y hy r s hr hs hrs
    change ⟪a,x⟫ ≤ b ∧ (⟪a,x⟫ = b → x ∈ F) at hx
    change ⟪a,y⟫ ≤ b ∧ (⟪a,y⟫ = b → y ∈ F) at hy
    change ⟪a,r • x + s • y⟫ ≤ b ∧ (⟪a,r • x + s • y⟫ = b → _)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have bound : r*b + s*b = b := by rw [← add_mul, hrs, one_mul]
    have posx := mul_nonneg hr.le (sub_nonneg.mpr hx.1)
    have posy := mul_nonneg hs.le (sub_nonneg.mpr hy.1)
    constructor
    · linarith
    · intro eq
      have ex : ⟪a,x⟫ = b := by
        by_contra ne
        have := mul_pos hr (sub_pos.mpr (lt_of_le_of_ne hx.1 ne))
        linarith
      have ey : ⟪a,y⟫ = b := by
        by_contra ne
        have := mul_pos hs (sub_pos.mpr (lt_of_le_of_ne hy.1 ne))
        linarith
      exact (convex_convexHull ℝ _) (hx.2 ex) (hy.2 ey) hr.le hs.le hrs
  apply Subset.antisymm
  · intro x hx
    exact (convexHull_min contains closed hx.1).2 hx.2
  · apply convexHull_min
    · intro x hx
      exact ⟨subset_convexHull ℝ S hx.1, hx.2⟩
    apply (convex_convexHull ℝ S).inter
    apply convex_hyperplane
    exact ⟨fun x y => inner_add_right _ _ _, fun r x => real_inner_smul_right _ _ _⟩
