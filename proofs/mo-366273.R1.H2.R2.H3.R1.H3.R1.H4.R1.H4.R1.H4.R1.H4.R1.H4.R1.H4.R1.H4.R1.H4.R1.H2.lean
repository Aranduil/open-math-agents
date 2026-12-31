import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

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

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  open OMA.S_mo_366273 OMA.R_mo_366273_R1_H2_R2 OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m z u v _ h
    rcases h with h | h
    · exact ⟨z, u, v, h⟩
    · exact odd_sum_is_rep h
  · intro m p q c x y _ _ _ h
    exact (rep_iff_same_parity m).mp ⟨x, y, c - p * x - q * y, h⟩
  · intro m q40 q31 q22 q13 q04 p30 p21 p12 p03 a b c d e f x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact (rep_iff_same_parity m).mp ⟨x, y, q40*x^4+q31*x^3*y+q22*x^2*y^2+q13*x*y^3+q04*y^4+p30*x^3+p21*x^2*y+p12*x*y^2+p03*y^3+a*x^2+b*x*y+c*y^2+d*x+e*y+f, h⟩
  · intro m a6 a5 a4 a3 a2 a1 a0 z x _ _ _ _ _ _ _ h
    exact (rep_iff_same_parity m).mp ⟨x, a6*x^6+a5*x^5+a4*x^4+a3*x^3+a2*x^2+a1*x+a0, z, by linarith⟩
  · intro m z u d k v n _ _ h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨z, u, v, h⟩
    · exact odd_sum_is_rep h
