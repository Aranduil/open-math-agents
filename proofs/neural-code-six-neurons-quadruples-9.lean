import OMAStatements.S_neural_code_six_neurons_quadruples_9
import Mathlib
open Finset
open LinearMap
open ContinuousLinearMap
namespace OMA_H_nc
/-- An open half-space of `ℝ^3` is open and convex. -/
theorem hs (a0 a1 a2 c : ℝ) : IsOpen {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} ∧
    Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} := by
  have h : {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} =
      (a0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + a1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) + a2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Set.Iio c := by
    ext x; simp
  rw [h]
  exact ⟨(isOpen_Iio).preimage (ContinuousLinearMap.continuous _),
    (convex_Iio c).is_linear_preimage (isLinear (toLinearMap _))⟩
theorem fin6 (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide
/-- The set of neuron 1: the open convex hull of (-9, -6, -13), (-9, -6, 11), (-9, 6, -13), (-9, 6, 11), (9, -6, 11), (9, 6, 11). -/
abbrev S0 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (9)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (4) * x 0 + (0) * x 1 + (-3) * x 2 < (3)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (11)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (6)}))))
theorem open0 : IsOpen S0 :=
  IsOpen.inter (hs (-1) (0) (0) (9)).1 (IsOpen.inter (hs (0) (-1) (0) (6)).1 (IsOpen.inter (hs (4) (0) (-3) (3)).1 (IsOpen.inter (hs (0) (0) (1) (11)).1 ((hs (0) (1) (0) (6)).1))))
theorem convex0 : Convex ℝ S0 :=
  Convex.inter (hs (-1) (0) (0) (9)).2 (Convex.inter (hs (0) (-1) (0) (6)).2 (Convex.inter (hs (4) (0) (-3) (3)).2 (Convex.inter (hs (0) (0) (1) (11)).2 ((hs (0) (1) (0) (6)).2))))
/-- The set of neuron 2: the open convex hull of (-9, -6, 11), (-9, 6, 11), (9, -6, -13), (9, -6, 11), (9, 6, -13), (9, 6, 11). -/
abbrev S1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-4) * x 0 + (0) * x 1 + (-3) * x 2 < (3)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (11)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (9)}))))
theorem open1 : IsOpen S1 :=
  IsOpen.inter (hs (-4) (0) (-3) (3)).1 (IsOpen.inter (hs (0) (0) (1) (11)).1 (IsOpen.inter (hs (0) (-1) (0) (6)).1 (IsOpen.inter (hs (0) (1) (0) (6)).1 ((hs (1) (0) (0) (9)).1))))
theorem convex1 : Convex ℝ S1 :=
  Convex.inter (hs (-4) (0) (-3) (3)).2 (Convex.inter (hs (0) (0) (1) (11)).2 (Convex.inter (hs (0) (-1) (0) (6)).2 (Convex.inter (hs (0) (1) (0) (6)).2 ((hs (1) (0) (0) (9)).2))))
/-- The set of neuron 3: the open convex hull of (-9, -6, -13), (-9, -6, 11), (-9, 6, -13), (-9, 6, 11), (-5, -6, 11), (-5, 6, 11), (0, -6, -1), (0, 6, -1). -/
abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (9)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (4) * x 0 + (0) * x 1 + (-3) * x 2 < (3)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (11)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (12) * x 0 + (0) * x 1 + (5) * x 2 < (-5)})))))
theorem open2 : IsOpen S2 :=
  IsOpen.inter (hs (-1) (0) (0) (9)).1 (IsOpen.inter (hs (0) (-1) (0) (6)).1 (IsOpen.inter (hs (4) (0) (-3) (3)).1 (IsOpen.inter (hs (0) (0) (1) (11)).1 (IsOpen.inter (hs (0) (1) (0) (6)).1 ((hs (12) (0) (5) (-5)).1)))))
theorem convex2 : Convex ℝ S2 :=
  Convex.inter (hs (-1) (0) (0) (9)).2 (Convex.inter (hs (0) (-1) (0) (6)).2 (Convex.inter (hs (4) (0) (-3) (3)).2 (Convex.inter (hs (0) (0) (1) (11)).2 (Convex.inter (hs (0) (1) (0) (6)).2 ((hs (12) (0) (5) (-5)).2)))))
/-- The set of neuron 4: the open convex hull of (-8, -3, -12), (-8, -3, 10), (-8, 1, -12), (-8, 1, 10), (8, -3, -12), (8, -3, 10), (8, 1, -12), (8, 1, 10). -/
abbrev S3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (8)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (3)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (12)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (10)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (1)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (8)})))))
theorem open3 : IsOpen S3 :=
  IsOpen.inter (hs (-1) (0) (0) (8)).1 (IsOpen.inter (hs (0) (-1) (0) (3)).1 (IsOpen.inter (hs (0) (0) (-1) (12)).1 (IsOpen.inter (hs (0) (0) (1) (10)).1 (IsOpen.inter (hs (0) (1) (0) (1)).1 ((hs (1) (0) (0) (8)).1)))))
theorem convex3 : Convex ℝ S3 :=
  Convex.inter (hs (-1) (0) (0) (8)).2 (Convex.inter (hs (0) (-1) (0) (3)).2 (Convex.inter (hs (0) (0) (-1) (12)).2 (Convex.inter (hs (0) (0) (1) (10)).2 (Convex.inter (hs (0) (1) (0) (1)).2 ((hs (1) (0) (0) (8)).2)))))
/-- The set of neuron 5: the open convex hull of (-8, -5, -12), (-8, -5, -9), (-8, 4, -12), (-8, 4, 3), (8, -5, -12), (8, -5, -9), (8, 4, -12), (8, 4, 3). -/
abbrev S4 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (8)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (5)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (12)} ∩ ({x | (0) * x 0 + (-4) * x 1 + (3) * x 2 < (-7)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (4)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (8)})))))
theorem open4 : IsOpen S4 :=
  IsOpen.inter (hs (-1) (0) (0) (8)).1 (IsOpen.inter (hs (0) (-1) (0) (5)).1 (IsOpen.inter (hs (0) (0) (-1) (12)).1 (IsOpen.inter (hs (0) (-4) (3) (-7)).1 (IsOpen.inter (hs (0) (1) (0) (4)).1 ((hs (1) (0) (0) (8)).1)))))
theorem convex4 : Convex ℝ S4 :=
  Convex.inter (hs (-1) (0) (0) (8)).2 (Convex.inter (hs (0) (-1) (0) (5)).2 (Convex.inter (hs (0) (0) (-1) (12)).2 (Convex.inter (hs (0) (-4) (3) (-7)).2 (Convex.inter (hs (0) (1) (0) (4)).2 ((hs (1) (0) (0) (8)).2)))))
/-- The set of neuron 6: the open convex hull of (0, -6, -1), (0, 6, -1), (5, -6, 11), (5, 6, 11), (9, -6, -13), (9, -6, 11), (9, 6, -13), (9, 6, 11). -/
abbrev S5 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-12) * x 0 + (0) * x 1 + (5) * x 2 < (-5)} ∩ ({x | (-4) * x 0 + (0) * x 1 + (-3) * x 2 < (3)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (11)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (9)})))))
theorem open5 : IsOpen S5 :=
  IsOpen.inter (hs (-12) (0) (5) (-5)).1 (IsOpen.inter (hs (-4) (0) (-3) (3)).1 (IsOpen.inter (hs (0) (-1) (0) (6)).1 (IsOpen.inter (hs (0) (1) (0) (6)).1 (IsOpen.inter (hs (0) (0) (1) (11)).1 ((hs (1) (0) (0) (9)).1)))))
theorem convex5 : Convex ℝ S5 :=
  Convex.inter (hs (-12) (0) (5) (-5)).2 (Convex.inter (hs (-4) (0) (-3) (3)).2 (Convex.inter (hs (0) (-1) (0) (6)).2 (Convex.inter (hs (0) (1) (0) (6)).2 (Convex.inter (hs (0) (0) (1) (11)).2 ((hs (1) (0) (0) (9)).2)))))
/-- The six sets. -/
abbrev U : Fin 6 → Set (EuclideanSpace ℝ (Fin 3)) := ![S0, S1, S2, S3, S4, S5]
theorem ckm1 (ν0 ν1 ν2 ν3 : _) (h : ({ν0, ν1, ν2, ν3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := by
    simp [OMA.S_neural_code_six_neurons_quadruples_9.code]) :
    ({ν0, ν1, ν2, ν3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := h

def cw0 := ckm1 0 1 2 3
theorem wit0 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-1 / 2) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(-1 / 2), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_true (m2 : _ ∈ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw1 := ckm1 0 1 2 4
theorem wit1 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-1 / 2) ∧ x 1 = (2) ∧ x 2 = (0) :=
    ⟨!₂[(-1 / 2), (2), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_true (m2 : _ ∈ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw2 := ckm1 0 1 3 5
theorem wit2 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1 / 2) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(1 / 2), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_true (m5 : _ ∈ S5) (by decide)]
def cw3 := ckm1 0 1 4 5
theorem wit3 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1 / 2) ∧ x 1 = (2) ∧ x 2 = (0) :=
    ⟨!₂[(1 / 2), (2), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_true (m5 : _ ∈ S5) (by decide)]
def cw4 := ckm1 0 2 3 4
theorem wit4 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-1) ∧ x 1 = (1 / 2) ∧ x 2 = (-2) :=
    ⟨!₂[(-1), (1 / 2), (-2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_false (m1 : _ ∉ S1) (by decide), iff_of_true (m2 : _ ∈ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw5 := ckm1 1 3 4 5
theorem wit5 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (1 / 2) ∧ x 2 = (-2) :=
    ⟨!₂[(1), (1 / 2), (-2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false (m0 : _ ∉ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_true (m5 : _ ∈ S5) (by decide)]
theorem ckm2 (ν0 ν1 ν2 : _) (h : ({ν0, ν1, ν2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := by
    simp [OMA.S_neural_code_six_neurons_quadruples_9.code]) :
    ({ν0, ν1, ν2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := h

def cw6 := ckm2 0 1 2
theorem wit6 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-1 / 2) ∧ x 1 = (1) ∧ x 2 = (0) :=
    ⟨!₂[(-1 / 2), (1), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_true (m2 : _ ∈ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw7 := ckm2 0 1 3
theorem wit7 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(0), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw8 := ckm2 0 1 4
theorem wit8 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (2) ∧ x 2 = (0) :=
    ⟨!₂[(0), (2), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw9 := ckm2 0 1 5
theorem wit9 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (8) ∧ x 1 = (0) ∧ x 2 = (10) :=
    ⟨!₂[(8), (0), (10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_true (m5 : _ ∈ S5) (by decide)]
def cw10 := ckm2 0 2 3
theorem wit10 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-1) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(-1), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_false (m1 : _ ∉ S1) (by decide), iff_of_true (m2 : _ ∈ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw11 := ckm2 0 2 4
theorem wit11 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-1) ∧ x 1 = (2) ∧ x 2 = (0) :=
    ⟨!₂[(-1), (2), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_false (m1 : _ ∉ S1) (by decide), iff_of_true (m2 : _ ∈ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw12 := ckm2 1 3 5
theorem wit12 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(1), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false (m0 : _ ∉ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_true (m5 : _ ∈ S5) (by decide)]
def cw13 := ckm2 1 4 5
theorem wit13 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (2) ∧ x 2 = (0) :=
    ⟨!₂[(1), (2), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false (m0 : _ ∉ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_true (m5 : _ ∈ S5) (by decide)]
theorem ckm3 (ν0 ν1 : _) (h : ({ν0, ν1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := by
    simp [OMA.S_neural_code_six_neurons_quadruples_9.code]) :
    ({ν0, ν1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := h

def cw14 := ckm3 0 1
theorem wit14 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1) ∧ x 2 = (0) :=
    ⟨!₂[(0), (1), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw15 := ckm3 0 2
theorem wit15 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-1) ∧ x 1 = (1) ∧ x 2 = (0) :=
    ⟨!₂[(-1), (1), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_true (m0 : _ ∈ S0) (by decide), iff_of_false (m1 : _ ∉ S1) (by decide), iff_of_true (m2 : _ ∈ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
def cw16 := ckm3 1 5
theorem wit16 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (1) ∧ x 2 = (0) :=
    ⟨!₂[(1), (1), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false (m0 : _ ∉ S0) (by decide), iff_of_true (m1 : _ ∈ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_true (m5 : _ ∈ S5) (by decide)]
def cw17 := ckm3 3 4
theorem wit17 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1 / 2) ∧ x 2 = (-2) :=
    ⟨!₂[(0), (1 / 2), (-2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false (m0 : _ ∉ S0) (by decide), iff_of_false (m1 : _ ∉ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
theorem cw18 : ({3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_9.code]
theorem wit18 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (-1) :=
    ⟨!₂[(0), (0), (-1)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false (m0 : _ ∉ S0) (by decide), iff_of_false (m1 : _ ∉ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_true (m3 : _ ∈ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
theorem cw19 : ({4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_9.code]
theorem wit19 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (5 / 4) ∧ x 2 = (-1) :=
    ⟨!₂[(0), (5 / 4), (-1)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false (m0 : _ ∉ S0) (by decide), iff_of_false (m1 : _ ∉ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_true (m4 : _ ∈ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
theorem cw20 : (∅ : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_9.code]
theorem wit20 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (-3) ∧ x 2 = (-1) :=
    ⟨!₂[(0), (-3), (-1)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [iff_of_false (m0 : _ ∉ S0) (by decide), iff_of_false (m1 : _ ∉ S1) (by decide), iff_of_false (m2 : _ ∉ S2) (by decide), iff_of_false (m3 : _ ∉ S3) (by decide), iff_of_false (m4 : _ ∉ S4) (by decide), iff_of_false (m5 : _ ∉ S5) (by decide)]
set_option maxHeartbeats 4000000 in
/-- The neurons whose sets hold a given point always form a codeword. -/
theorem key (x : EuclideanSpace ℝ (Fin 3)) (σ : Finset (Fin 6))
    (h0 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (9) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6) ∧ (4) * x 0 + (0) * x 1 + (-3) * x 2 < (3) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (11) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (6)) ↔ (0 : Fin 6) ∈ σ)
    (h1 : ((-4) * x 0 + (0) * x 1 + (-3) * x 2 < (3) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (11) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (6) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (9)) ↔ (1 : Fin 6) ∈ σ)
    (h2 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (9) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6) ∧ (4) * x 0 + (0) * x 1 + (-3) * x 2 < (3) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (11) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (6) ∧ (12) * x 0 + (0) * x 1 + (5) * x 2 < (-5)) ↔ (2 : Fin 6) ∈ σ)
    (h3 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (8) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (3) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (12) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (10) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (1) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (8)) ↔ (3 : Fin 6) ∈ σ)
    (h4 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (8) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (5) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (12) ∧ (0) * x 0 + (-4) * x 1 + (3) * x 2 < (-7) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (4) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (8)) ↔ (4 : Fin 6) ∈ σ)
    (h5 : ((-12) * x 0 + (0) * x 1 + (5) * x 2 < (-5) ∧ (-4) * x 0 + (0) * x 1 + (-3) * x 2 < (3) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (6) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (11) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (9)) ↔ (5 : Fin 6) ∈ σ)
    : σ ∈ OMA.S_neural_code_six_neurons_quadruples_9.code := by
  by_cases m0 : (0 : Fin 6) ∈ σ
  · obtain ⟨p0_0, p0_1, p0_2, p0_3, p0_4⟩ := h0.2 m0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4⟩ := h1.2 m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.2 m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.2 m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            exfalso
            linarith only [p0_2, p1_0, p3_4, p4_3]
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              linarith only [p0_2, p2_5, p5_0]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw0
        · have n3 := (not_congr h3).2 m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              linarith only [p0_2, p2_5, p5_0]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw1
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              linarith only [p0_2, p2_5, p5_0]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw6
      · have n2 := (not_congr h2).2 m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.2 m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            exfalso
            linarith only [p0_2, p1_0, p3_4, p4_3]
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              have e : σ = {0, 1, 3, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw2
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw7
        · have n3 := (not_congr h3).2 m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              have e : σ = {0, 1, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw3
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw8
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              have e : σ = {0, 1, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw9
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw14
    · have n1 := (not_congr h1).2 m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.2 m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.2 m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              linarith only [p0_2, p3_4, p4_3, p5_0]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw4
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              linarith only [p0_2, p2_5, p5_0]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw10
        · have n3 := (not_congr h3).2 m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              linarith only [p0_2, p2_5, p5_0]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw11
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              linarith only [p0_2, p2_5, p5_0]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw15
      · have n2 := (not_congr h2).2 m2
        simp only [not_and_or, not_lt] at n2
        exfalso
        rcases n1 with n1 | n1 | n1 | n1 | n1
        · rcases n2 with n2 | n2 | n2 | n2 | n2 | n2
          · linarith only [n2, p0_0]
          · linarith only [n2, p0_1]
          · linarith only [n2, p0_2]
          · linarith only [n2, p0_3]
          · linarith only [n2, p0_4]
          · linarith only [n1, n2, p0_2]
        · linarith only [n1, p0_3]
        · linarith only [n1, p0_1]
        · linarith only [n1, p0_4]
        · linarith only [n1, p0_2, p0_3]
  · have n0 := (not_congr h0).2 m0
    simp only [not_and_or, not_lt] at n0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4⟩ := h1.2 m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.2 m2
        exfalso
        rcases n0 with n0 | n0 | n0 | n0 | n0
        · linarith only [n0, p2_0]
        · linarith only [n0, p1_2]
        · linarith only [n0, p2_2]
        · linarith only [n0, p1_1]
        · linarith only [n0, p1_3]
      · have n2 := (not_congr h2).2 m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.2 m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              have e : σ = {1, 3, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw5
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              exfalso
              rcases n5 with n5 | n5 | n5 | n5 | n5 | n5
              · linarith only [n5, p1_0, p3_4, p4_3]
              · linarith only [n5, p1_0]
              · linarith only [n5, p1_2]
              · linarith only [n5, p1_3]
              · linarith only [n5, p1_1]
              · linarith only [n5, p1_4]
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              have e : σ = {1, 3, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw12
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p3_0]
              · linarith only [n0, p1_2]
              · rcases n5 with n5 | n5 | n5 | n5 | n5 | n5
                · linarith only [n0, n5, p1_0]
                · linarith only [n5, p1_0]
                · linarith only [n5, p1_2]
                · linarith only [n5, p1_3]
                · linarith only [n5, p1_1]
                · linarith only [n5, p1_4]
              · linarith only [n0, p1_1]
              · linarith only [n0, p1_3]
        · have n3 := (not_congr h3).2 m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              have e : σ = {1, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw13
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p4_0]
              · linarith only [n0, p1_2]
              · rcases n5 with n5 | n5 | n5 | n5 | n5 | n5
                · linarith only [n0, n5, p1_0]
                · linarith only [n5, p1_0]
                · linarith only [n5, p1_2]
                · linarith only [n5, p1_3]
                · linarith only [n5, p1_1]
                · linarith only [n5, p1_4]
              · linarith only [n0, p1_1]
              · linarith only [n0, p1_3]
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              have e : σ = {1, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw16
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p1_0, p1_1]
              · linarith only [n0, p1_2]
              · rcases n5 with n5 | n5 | n5 | n5 | n5 | n5
                · linarith only [n0, n5, p1_0]
                · linarith only [n5, p1_0]
                · linarith only [n5, p1_2]
                · linarith only [n5, p1_3]
                · linarith only [n5, p1_1]
                · linarith only [n5, p1_4]
              · linarith only [n0, p1_1]
              · linarith only [n0, p1_3]
    · have n1 := (not_congr h1).2 m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.2 m2
        exfalso
        rcases n0 with n0 | n0 | n0 | n0 | n0
        · linarith only [n0, p2_0]
        · linarith only [n0, p2_1]
        · linarith only [n0, p2_2]
        · linarith only [n0, p2_3]
        · linarith only [n0, p2_4]
      · have n2 := (not_congr h2).2 m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.2 m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              rcases n1 with n1 | n1 | n1 | n1 | n1
              · linarith only [n1, p5_1]
              · linarith only [n1, p5_4]
              · linarith only [n1, p5_2]
              · linarith only [n1, p5_3]
              · linarith only [n1, p5_5]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw17
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              rcases n1 with n1 | n1 | n1 | n1 | n1
              · linarith only [n1, p5_1]
              · linarith only [n1, p5_4]
              · linarith only [n1, p5_2]
              · linarith only [n1, p5_3]
              · linarith only [n1, p5_5]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw18
        · have n3 := (not_congr h3).2 m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.2 m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              rcases n1 with n1 | n1 | n1 | n1 | n1
              · linarith only [n1, p5_1]
              · linarith only [n1, p5_4]
              · linarith only [n1, p5_2]
              · linarith only [n1, p5_3]
              · linarith only [n1, p5_5]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw19
          · have n4 := (not_congr h4).2 m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.2 m5
              exfalso
              rcases n1 with n1 | n1 | n1 | n1 | n1
              · linarith only [n1, p5_1]
              · linarith only [n1, p5_4]
              · linarith only [n1, p5_2]
              · linarith only [n1, p5_3]
              · linarith only [n1, p5_5]
            · have n5 := (not_congr h5).2 m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = ∅ := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw20
end OMA_H_nc
theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_quadruples_9.main := by
  refine ⟨3, OMA_H_nc.U, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [OMA_H_nc.open0, OMA_H_nc.open1, OMA_H_nc.open2, OMA_H_nc.open3, OMA_H_nc.open4, OMA_H_nc.open5]
  · intro σ
    constructor
    · intro hσ
      have hσ' : σ ∈ ({{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 1, 4, 5}, {0, 2, 3, 4}, {1, 3, 4, 5}, {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {1, 3, 5}, {1, 4, 5}, {0, 1}, {0, 2}, {1, 5}, {3, 4}, {3}, {4}, ∅} : Finset (Finset (Fin 6))) := by
        simpa [OMA.S_neural_code_six_neurons_quadruples_9.code] using hσ
      simp only [mem_insert, mem_singleton] at hσ'
      rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [OMA_H_nc.wit0, OMA_H_nc.wit1, OMA_H_nc.wit2, OMA_H_nc.wit3, OMA_H_nc.wit4, OMA_H_nc.wit5, OMA_H_nc.wit6, OMA_H_nc.wit7, OMA_H_nc.wit8, OMA_H_nc.wit9, OMA_H_nc.wit10, OMA_H_nc.wit11, OMA_H_nc.wit12, OMA_H_nc.wit13, OMA_H_nc.wit14, OMA_H_nc.wit15, OMA_H_nc.wit16, OMA_H_nc.wit17, OMA_H_nc.wit18, OMA_H_nc.wit19, OMA_H_nc.wit20]
    · rintro ⟨x, hx⟩
      exact OMA_H_nc.key x σ (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5)
  · intro i
    fin_cases i
    exacts [OMA_H_nc.convex0, OMA_H_nc.convex1, OMA_H_nc.convex2, OMA_H_nc.convex3, OMA_H_nc.convex4, OMA_H_nc.convex5]
