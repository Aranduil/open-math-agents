import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1

-- Credit: @huurou

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H2

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

lemma fam_small_z_even (z u v m : ℤ) (_hz : |z| ≤ 10)
    (h : 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 :=
  ⟨z, u, v, h⟩

lemma fam_small_z_odd (z u w m : ℤ) (_hz : |z| ≤ 10)
    (h : 2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1)) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u + 1 + w, u - w, z, ?_⟩
  rw [h]
  unfold g
  ring

lemma fam_small_u_even (z u v m : ℤ) (_hu : |u| ≤ 6)
    (h : 2 * m = g z + 2 * g u + 2 * (3 * u - 1) * v ^ 2) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 :=
  ⟨z, u, v, h⟩

lemma fam_small_u_odd (z u w m : ℤ) (_hu : |u| ≤ 6)
    (h : 2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1)) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u + 1 + w, u - w, z, ?_⟩
  rw [h]
  unfold g
  ring

lemma fam_small_total_sum (c x y m : ℤ) (_hc : |c| ≤ 6)
    (h : 2 * m = g x + g y + g (c - x - y)) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 :=
  (rep_iff_same_parity m).mp ⟨x, y, c - x - y, h⟩

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1.H2 :=
  ⟨OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H2.fam_small_z_even,
   OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H2.fam_small_z_odd,
   OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H2.fam_small_u_even,
   OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H2.fam_small_u_odd,
   OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H2.fam_small_total_sum⟩
