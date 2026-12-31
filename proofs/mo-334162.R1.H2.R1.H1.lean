import OMAReductions.R_mo_334162_R1_H2_R1
import Mathlib

-- Credit: @benfavre

-- Credit: @bigdegenenergy

namespace OMA.P_mo_334162_R1_H2_R1_H1

open MeasureTheory Metric Set OMA.S_mo_334162
open scoped ENNReal

theorem single_atom_bound {d : ℕ} (hd : 0 < d) (p : Space d) (w : ℝ≥0∞) (hw : w ≠ ⊤)
    (t : ℝ) (ht : 0 < t) :
    volume {x : Space d | t * (volume (ball (0 : Space d) (dist x p))).toReal <
      8 * w.toReal} ≤ ENNReal.ofReal (8 / t) * w := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let R := {r : ℝ | t * (volume (ball (0 : Space d) r)).toReal < 8 * w.toReal}
  have lower : IsLowerSet R := by
    intro a b h hb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball h))) ht.le) hb
  have : R.OrdConnected := lower.ordConnected
  let F : R → Set (Space d) := fun r => closedBall p r.val
  have mono : Monotone F := fun _ _ h => closedBall_subset_closedBall h
  have sub : {x : Space d | t * (volume (ball (0 : Space d) (dist x p))).toReal <
      8 * w.toReal} ⊆ ⋃ r, F r := fun x hx =>
    mem_iUnion.mpr ⟨⟨dist x p, hx⟩, mem_closedBall.mpr le_rfl⟩
  apply (measure_mono sub).trans
  rw [mono.measure_iUnion]
  apply iSup_le
  intro r
  have eq : volume (F r) = volume (ball (0 : Space d) r.val) := by
    rw [show F r = closedBall p r.val from rfl, EuclideanSpace.volume_closedBall,
      EuclideanSpace.volume_ball]
  rw [eq, ← ENNReal.ofReal_toReal hw, ← ENNReal.ofReal_mul (by positivity)]
  have h : (volume (ball (0 : Space d) r.val)).toReal ≤ 8 / t * w.toReal := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
    exact le_of_lt r.property
  exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm.trans_le (ENNReal.ofReal_le_ofReal h)

end OMA.P_mo_334162_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_334162_R1_H2_R1.H1 := by
  intro d hd p w hw t ht
  exact OMA.P_mo_334162_R1_H2_R1_H1.single_atom_bound hd p w hw t ht
