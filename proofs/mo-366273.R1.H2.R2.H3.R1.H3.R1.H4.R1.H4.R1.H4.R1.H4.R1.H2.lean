import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma odd_sum_is_rep {z u w m : ℤ}
    (h : 2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1)) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u + 1 + w, u - w, z, ?_⟩
  rw [h]
  unfold g
  ring

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  open OMA.S_mo_366273 OMA.R_mo_366273_R1_H2_R2 OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z u v m _ h
    exact ⟨z, u, v, h⟩
  · intro z u w m _ h
    exact odd_sum_is_rep h
  · intro z u v m _ h
    exact ⟨z, u, v, h⟩
  · intro z u w m _ h
    exact odd_sum_is_rep h
  · intro p q c x y m _ _ _ h
    exact (rep_iff_same_parity m).mp ⟨x, y, c - p * x - q * y, h⟩
  · intro p r z x m _ _ h
    exact (rep_iff_same_parity m).mp ⟨x, p * x + r, z, by linarith⟩
  · intro a b c z x m _ _ _ h
    exact (rep_iff_same_parity m).mp ⟨x, a * x ^ 2 + b * x + c, z, by linarith⟩
  · intro z u d k v m _ _ h
    exact ⟨z, u, v, h⟩
  · intro z u d k w m _ _ h
    exact odd_sum_is_rep h
  · intro z u d k v m _ _ h
    exact ⟨z, u, v, h⟩
  · intro z u d k w m _ _ h
    exact odd_sum_is_rep h
  · intro z u d k v m _ _ h
    exact ⟨z, u, v, h⟩
  · intro z u d k w m _ _ h
    exact odd_sum_is_rep h
