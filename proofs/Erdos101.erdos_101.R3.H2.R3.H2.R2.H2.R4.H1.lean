import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4
-- Credit: @perturbedmuffin
-- Two shears (x, y) -> (x + t y, y) and then (x, y) -> (x, y + s x): each parameter only has to avoid the
-- finitely many values at which two points of the set get the same coordinate.

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H1 := by
  classical
  intro S
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)) ∪
      (S ×ˢ S).image fun pq => - -(pq.1 1 - pq.2 1) / (pq.1 0 - pq.2 0))
  have key : ∀ u v : ℝ, (v = 0 → u ≠ 0) → t ≠ -u / v → u + t * v ≠ 0 := fun u v h1 h2 h => by
    by_cases hv : v = 0
    · exact h1 hv (by simpa [hv] using h)
    · exact h2 (by field_simp; linarith)
  have hD : 1 + t ^ 2 ≠ 0 := by positivity
  refine ⟨{ toFun := fun p => !₂[p 0 + t * p 1, t * p 0 - p 1]
            invFun := fun q => !₂[(q 0 + t * q 1) / (1 + t ^ 2), (t * q 0 - q 1) / (1 + t ^ 2)]
            map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring
            left_inv := fun p => by ext i; fin_cases i <;> simp <;> field_simp <;> ring
            right_inv := fun q => by ext i; fin_cases i <;> simp <;> field_simp <;> ring },
    fun p hp q hq hpq => ?_⟩
  have hm : (p, q) ∈ S ×ˢ S := Finset.mem_product.2 ⟨hp, hq⟩
  have hne : ¬(p 0 = q 0 ∧ p 1 = q 1) := fun ⟨a, b⟩ => hpq (by ext i; fin_cases i <;> assumption)
  have h1 := key (p 0 - q 0) (p 1 - q 1) (fun hv hu => hne ⟨sub_eq_zero.1 hu, sub_eq_zero.1 hv⟩)
    fun e => ht (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(p, q), hm, e.symm⟩))
  have h2 := key (-(p 1 - q 1)) (p 0 - q 0)
    (fun hv hu => hne ⟨sub_eq_zero.1 hv, sub_eq_zero.1 (neg_eq_zero.1 hu)⟩)
    fun e => ht (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p, q), hm, e.symm⟩))
  constructor <;> simp <;> intro h
  exacts [h1 (by linarith), h2 (by linarith)]
