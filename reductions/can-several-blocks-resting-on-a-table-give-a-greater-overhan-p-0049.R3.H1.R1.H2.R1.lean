import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1

/-!
Split the parent comparison for a gap strictly between zero and one block length by whether layer 3
contains at most one block or at least two. This split proves nothing by itself.
The touching and gap submissions share the same proof and are one piece of work.
They do not settle whether several base blocks can beat one in general.
-/

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1_H2_R1

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049 Finset

/-- The parent comparison for a gap strictly between zero and one block length when at most one block lies in layer 3. -/
def H1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N) (l r : Fin N),
  IsValidPlacement s → (∀ i, s.layer i = 1 ↔ i = l ∨ i = r) →
  s.x l + 1 < s.x r → s.x r < s.x l + 2 → s.x r ∈ Set.Icc (-(1/2)) (1/2) →
  (Finset.univ.filter fun i => s.layer i = 3).card ≤ 1 →
  let lo := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (if i = r then 0 else s.x i - 1/2) (fun k => max (s.x i - 1/2) (s.x k - 1/2))
  let hi := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (min (s.x i + 1/2) 0) (fun k => min (s.x i + 1/2) (s.x k + 1/2))
  let col := fun (i : Fin N) (j : Option (Fin N)) (p : ℝ) (k : Fin N) =>
    let d : ℝ := (if i = k then 1 else 0) - (if j = some k then 1 else 0)
    (d, d * p)
  ∀ B : Finset (Fin N → ℝ × ℝ),
  (∀ v ∈ B, ∃ i j p, s.layer i = supportLayer s.layer j + 1 ∧ lo i j ≤ hi i j ∧
    (p = lo i j ∨ p = hi i j) ∧ v = col i j p) →
  LinearIndependent ℝ (fun v : B => v.val) → B.card ≤ 2 * N →
  (∑ i, (s.layer i : ℝ))⁻¹ • (fun k => ((1 : ℝ), s.x k)) ∈ convexHull ℝ (B : Set _) →
  ∀ ε : ℝ, 0 < ε → ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
    overhang hN s - ε ≤ overhang hN t

/-- The parent comparison for a gap strictly between zero and one block length when at least two blocks lie in layer 3. -/
def H2 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N) (l r : Fin N),
  IsValidPlacement s → (∀ i, s.layer i = 1 ↔ i = l ∨ i = r) →
  s.x l + 1 < s.x r → s.x r < s.x l + 2 → s.x r ∈ Set.Icc (-(1/2)) (1/2) →
  2 ≤ (Finset.univ.filter fun i => s.layer i = 3).card →
  let lo := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (if i = r then 0 else s.x i - 1/2) (fun k => max (s.x i - 1/2) (s.x k - 1/2))
  let hi := fun (i : Fin N) (j : Option (Fin N)) =>
    j.elim (min (s.x i + 1/2) 0) (fun k => min (s.x i + 1/2) (s.x k + 1/2))
  let col := fun (i : Fin N) (j : Option (Fin N)) (p : ℝ) (k : Fin N) =>
    let d : ℝ := (if i = k then 1 else 0) - (if j = some k then 1 else 0)
    (d, d * p)
  ∀ B : Finset (Fin N → ℝ × ℝ),
  (∀ v ∈ B, ∃ i j p, s.layer i = supportLayer s.layer j + 1 ∧ lo i j ≤ hi i j ∧
    (p = lo i j ∨ p = hi i j) ∧ v = col i j p) →
  LinearIndependent ℝ (fun v : B => v.val) → B.card ≤ 2 * N →
  (∑ i, (s.layer i : ℝ))⁻¹ • (fun k => ((1 : ℝ), s.x k)) ∈ convexHull ℝ (B : Set _) →
  ∀ ε : ℝ, 0 < ε → ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧
    overhang hN s - ε ≤ overhang hN t

theorem main : H1 → H2 → OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1.H2 := by
  intro a b N hN s l r valid only sep gap hr
  by_cases few : (Finset.univ.filter fun i => s.layer i = 3).card ≤ 1
  · exact a N hN s l r valid only sep gap hr few
  · exact b N hN s l r valid only sep gap hr (by omega)

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H1_R1_H2_R1
