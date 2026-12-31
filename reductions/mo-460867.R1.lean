import OMAStatements.S_mo_460867
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

-- Credit: @sunidhiashtekar
namespace OMA.R_mo_460867_R1
open OMA.S_mo_460867 Set
open scoped RealInnerProductSpace

/-- Taking an exposed face commutes with taking the hull of its generators. -/
def H1 : Prop := ∀ (n : ℕ) (S : Set (Klein n)) (a : Klein n) (b : ℝ),
  (∀ x ∈ S, ⟪a, x⟫ ≤ b) →
  face (convexHull ℝ S) a b = convexHull ℝ (face S a b)

def H2 : Prop := ∃ n : ℕ, 4 < n ∧ ∃ (V : Finset (Klein n)) (v : Klein n),
  affineSpan ℝ (V : Set (Klein n)) = ⊤ ∧ v ∈ V ∧ ‖v‖ = 1 ∧
  (∀ x ∈ V, x ≠ v → ‖x‖ < 1) ∧
  (let facet := fun (a : Klein n) (b : ℝ) => ‖a‖ ^ 2 - b ^ 2 = 1 ∧
      (∀ x ∈ V, ⟪a,x⟫ ≤ b) ∧ Module.finrank ℝ (vectorSpan ℝ (face V a b)) + 1 = n
   ∀ (a a' : Klein n) (b b' : ℝ), facet a b → facet a' b' →
    (a, b) ≠ (a', b') → (∃ x ∈ V, x ≠ v ∧ ⟪a, x⟫ = b ∧ ⟪a', x⟫ = b') →
    ∃ m : ℕ, 2 ≤ m ∧ ⟪a, a'⟫ - b*b' = -Real.cos (Real.pi/m) ∧
      (¬ (⟪a, v⟫ = b ↔ ⟪a', v⟫ = b') → Even m))

theorem vertexFacet_of_hull (cut : H1) {n : ℕ} {S : Set (Klein n)}
    {a : Klein n} {b : ℝ} (h : IsFacet (convexHull ℝ S) a b) :
    ‖a‖ ^ 2 - b ^ 2 = 1 ∧ (∀ x ∈ S, ⟪a,x⟫ ≤ b) ∧
    Module.finrank ℝ (vectorSpan ℝ (face S a b)) + 1 = n := by
  have hle : ∀ x ∈ S, ⟪a,x⟫ ≤ b := fun x hx => h.2.1 x (subset_convexHull ℝ S hx)
  refine ⟨h.1, hle, ?_⟩
  have hr := h.2.2
  rwa [cut n S a b hle, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan] at hr

theorem main : H1 → H2 → type_of% @OMA.S_mo_460867.main := by
  intro cut data
  obtain ⟨n, hn, V, v, full, hv, unit, inside, angles⟩ := data
  let S : Set (Klein n) := V
  let P := convexHull ℝ S
  have hvP : v ∈ P := subset_convexHull ℝ S hv
  have hball : P ⊆ Metric.closedBall 0 1 := by
    apply convexHull_min _ (convex_closedBall (0 : Klein n) 1)
    intro x hx
    by_cases h : x = v
    · simp [h, Metric.mem_closedBall, dist_zero_right, unit]
    · simpa [Metric.mem_closedBall, dist_zero_right] using (inside x hx h).le
  refine ⟨n, hn, V, v, (convex_convexHull ℝ S).interior_nonempty_iff_affineSpan_eq_top.2
    ((affineSpan_convexHull S).trans full), hball, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨hx, hs⟩
      have he := StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : Klein n)
        (one_ne_zero : (1 : ℝ) ≠ 0) hs
      have hxV := extremePoints_convexHull_subset
        (inter_extremePoints_subset_extremePoints_of_subset hball ⟨hx, he⟩)
      have hnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs
      exact show x = v from by_contra (fun ne => (inside x hxV ne).ne hnorm)
    · simpa only [singleton_subset_iff] using
        (show v ∈ P ∩ Metric.sphere 0 1 from ⟨hvP, by simpa [Metric.mem_sphere] using unit⟩)
  · intro a a' b b' h h' distinct meet
    have f := vertexFacet_of_hull cut h
    have g := vertexFacet_of_hull cut h'
    have common : ∃ x ∈ V, x ≠ v ∧ ⟪a,x⟫ = b ∧ ⟪a',x⟫ = b' := by
      by_contra! none
      obtain ⟨x, ⟨xa, xb⟩, xnorm⟩ := meet
      have pair : x ∈ face (face P a b) a' b' := ⟨xa, xb.2⟩
      rw [show face P a b = convexHull ℝ (face S a b) from cut n S a b f.2.1,
        cut n (face S a b) a' b' (fun y hy => g.2.1 y hy.1)] at pair
      have subset : face (face S a b) a' b' ⊆ ({v} : Set (Klein n)) := by
        intro y hy
        exact show y = v from by_contra fun ne => none y hy.1.1 ne hy.1.2 hy.2
      have eqv : x = v := convexHull_min subset (convex_singleton v) pair
      exact xnorm.ne (eqv ▸ unit)
    obtain ⟨m, hm, value, even⟩ := angles a a' b b' f g distinct common
    refine ⟨m, hm, value, ?_⟩
    change (¬ (v ∈ P ∧ _ ↔ v ∈ P ∧ _) → Even m)
    simpa only [hvP, true_and] using even

end OMA.R_mo_460867_R1
