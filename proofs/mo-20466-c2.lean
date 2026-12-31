import OMAStatements.S_mo_20466_c2
import Mathlib

namespace OMA.P_mo_20466_c2

/-- The union of the segments [-1,0] x {1} and [0,1] x {0}. -/
def S : Set (Fin 2 → ℝ) :=
  (fun t : ℝ => ![t, 1]) '' Set.Icc (-1) 0 ∪ (fun t : ℝ => ![t, 0]) '' Set.Icc 0 1

/-- The first coordinate, as a 1 x 2 matrix. -/
def A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

lemma A_mulVec (v : Fin 2 → ℝ) : A.mulVec v = ![v 0] := by
  funext i
  fin_cases i
  simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma S_compact : IsCompact S := by
  refine IsCompact.union (isCompact_Icc.image ?_) (isCompact_Icc.image ?_)
  · exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  · exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

/-- On S the second coordinate is 1 when the first is negative and 0 when it is positive. -/
lemma S_snd {v : Fin 2 → ℝ} (hv : v ∈ S) : (v 0 < 0 → v 1 = 1) ∧ (0 < v 0 → v 1 = 0) ∧
    (v 1 = 0 ∨ v 1 = 1) := by
  rcases hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine ⟨fun _ => by simp, fun h => ?_, Or.inr (by simp)⟩
    have : 0 < t := by simpa using h
    exact absurd ht.2 (not_le.mpr this)
  · refine ⟨fun h => ?_, fun _ => by simp, Or.inl (by simp)⟩
    have : t < 0 := by simpa using h
    exact absurd ht.1 (not_le.mpr this)

/-- Every point of [-1,1] is in the image of S. -/
lemma mem_T (s : Set.Icc (-1 : ℝ) 1) : ![(s : ℝ)] ∈ A.mulVec '' S := by
  by_cases h : (s : ℝ) ≤ 0
  · refine ⟨![(s : ℝ), 1], Or.inl ⟨s, ⟨s.2.1, h⟩, rfl⟩, ?_⟩
    rw [A_mulVec]; simp
  · refine ⟨![(s : ℝ), 0], Or.inr ⟨s, ⟨le_of_lt (not_le.mp h), s.2.2⟩, rfl⟩, ?_⟩
    rw [A_mulVec]; simp

end OMA.P_mo_20466_c2

open OMA.P_mo_20466_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_20466_c2.main := by
  intro H
  obtain ⟨g, hg, hA⟩ := H 2 1 (by norm_num) S S_compact A
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  -- the path t -> (t) in T, for t clamped to [-1,1]
  let y : ℝ → (A.mulVec '' S) := fun t => ⟨![(Set.projIcc (-1 : ℝ) 1 hle t : ℝ)], mem_T _⟩
  have hy : Continuous y := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    exact continuous_subtype_val.comp continuous_projIcc
  -- the second coordinate of the section along the path
  let φ : ℝ → ℝ := fun t => (g (y t) : Fin 2 → ℝ) 1
  have hφ : Continuous φ :=
    (continuous_apply 1).comp (continuous_subtype_val.comp (hg.comp hy))
  -- the first coordinate of the section along the path
  have hfst : ∀ t : ℝ, (g (y t) : Fin 2 → ℝ) 0 = (Set.projIcc (-1 : ℝ) 1 hle t : ℝ) := by
    intro t
    have h1 := hA (y t)
    rw [A_mulVec] at h1
    have h2 := congrFun h1 0
    simpa [y] using h2
  have h1 : φ (-1) = 1 := by
    refine (S_snd (g (y (-1))).2).1 ?_
    rw [hfst, Set.projIcc_of_le_left hle le_rfl]
    norm_num
  have h2 : φ 1 = 0 := by
    refine (S_snd (g (y 1)).2).2.1 ?_
    rw [hfst, Set.projIcc_of_right_le hle le_rfl]
    norm_num
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hφ
    (c := (1 / 2 : ℝ)) ⟨1, by rw [h2]; norm_num⟩ ⟨-1, by rw [h1]; norm_num⟩
  rcases (S_snd (g (y t)).2).2.2 with h | h
  · have : φ t = 0 := h
    rw [this] at ht; norm_num at ht
  · have : φ t = 1 := h
    rw [this] at ht; norm_num at ht
