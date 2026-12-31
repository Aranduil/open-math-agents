import OMAReductions.R_mo_161287_R1
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace UnitTriangle161287

open OMA.S_mo_161287 Set

noncomputable def height : ℝ := Real.sqrt 3 / 2

theorem height_pos : 0 < height := by
  unfold height
  positivity

theorem height_sq : height ^ 2 = 3 / 4 := by
  rw [height, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def point (i : Fin 3) : Plane :=
  WithLp.toLp 2 (![![0, 0], ![1, 0], ![1 / 2, height]] i : Fin 2 → ℝ)

noncomputable def bary (x : Plane) (i : Fin 3) : ℝ :=
  ![1 - x 0 - x 1 / (2 * height), x 0 - x 1 / (2 * height), x 1 / height] i

theorem bary_point (i j : Fin 3) : bary (point j) i = if i = j then 1 else 0 := by
  have hd : height / (2 * height) = 1 / 2 := by field_simp [height_pos.ne']
  fin_cases i <;> fin_cases j <;>
    norm_num [bary, point, WithLp.ofLp_toLp, hd, height_pos.ne', Fin.ext_iff]

theorem bary_comb (x y : Plane) (i : Fin 3) {a b : ℝ} (h : a + b = 1) :
    bary (a • x + b • y) i = a * bary x i + b * bary y i := by
  fin_cases i <;> simp [bary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring_nf
  linarith

theorem point_injective : Function.Injective point := by
  intro i j h
  by_contra hij
  have hb := congrArg (fun x => bary x i) h
  rw [bary_point, bary_point, if_pos rfl, if_neg hij] at hb
  norm_num at hb

theorem point_dist {i j : Fin 3} (hij : i ≠ j) : dist (point i) (point j) = 1 := by
  have hsq : dist (point i) (point j) ^ 2 = 1 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals norm_num [point, Fin.sum_univ_two, PiLp.sub_apply, WithLp.ofLp_toLp,
      Real.norm_eq_abs, sq_abs, height_sq, neg_pow, Even.neg_pow]
  nlinarith [dist_nonneg (x := point i) (y := point j)]

theorem bary_eq_zero_of_segment {x : Plane} {i j k : Fin 3} (hi : k ≠ i) (hj : k ≠ j)
    (hx : x ∈ segment ℝ (point i) (point j)) : bary x k = 0 := by
  obtain ⟨a, b, _, _, hab, rfl⟩ := hx
  simp [bary_comb _ _ _ hab, bary_point, hi, hj]

theorem bary_pos_of_openSegment {x : Plane} {i j k : Fin 3} (hi : i ≠ j)
    (hk : k ∈ s(i, j)) (hx : x ∈ openSegment ℝ (point i) (point j)) : 0 < bary x k := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  rw [bary_comb _ _ _ hab, bary_point, bary_point]
  rcases Sym2.mem_iff.mp hk with rfl | rfl
  · simpa [hi] using ha
  · simpa [Ne.symm hi] using hb

theorem drawing : PlaneDrawing (⊤ : SimpleGraph (Fin 3)) point := by
  refine ⟨point_injective, ?_, ?_⟩
  · intro a b v _ hvA hvB hseg
    have h := bary_eq_zero_of_segment hvA hvB hseg
    rw [bary_point, if_pos rfl] at h
    norm_num at h
  · intro a b c d hab hcd hedge
    apply disjoint_left.mpr
    intro x hxab hxcd
    have hab' : a ≠ b := by simpa using hab
    have hcd' : c ≠ d := by simpa using hcd
    have hmem {i j k l z : Fin 3} (hij : i ≠ j) (hx : x ∈ openSegment ℝ (point i) (point j))
        (hy : x ∈ openSegment ℝ (point k) (point l)) (hz : z ∈ s(i, j)) : z ∈ s(k, l) := by
      by_contra h
      have hn : z ≠ k ∧ z ≠ l := by simpa [Sym2.mem_iff] using h
      have h0 := bary_eq_zero_of_segment hn.1 hn.2 (openSegment_subset_segment ℝ _ _ hy)
      exact (bary_pos_of_openSegment hij hz hx).ne' h0
    apply hedge
    exact Sym2.ext (fun v => ⟨hmem hab' hxab hxcd, hmem hcd' hxcd hxab⟩)

theorem independent_number : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin 3)).exists_isNIndepSet_indepNum
    rw [← hs.2]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hn
    exact hs.1 hi hj hn (by simpa using hn)
  · have hs : (⊤ : SimpleGraph (Fin 3)).IsIndepSet (↑({0} : Finset (Fin 3))) := by simp
    simpa using hs.card_le_indepNum (t := {0})

end UnitTriangle161287

open OMA.S_mo_161287 UnitTriangle161287

theorem OMA.solution : OMA.R_mo_161287_R1.H3 := by
  refine ⟨3, ⊤, by decide, ⟨point, drawing, ?_⟩, ?_⟩
  · intro a b h
    exact point_dist (by simpa using h)
  · norm_num [ratio, independent_number]
