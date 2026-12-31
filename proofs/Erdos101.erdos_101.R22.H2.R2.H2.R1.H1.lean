import OMAReductions.R_Erdos101_erdos_101_R22_H2_R2_H2_R1
import Mathlib

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R2_H2_R1.H1 := by
  intro S
  constructor
  · intro h G hGS hG hd
    refine h G (by exact_mod_cast hGS) G.finite_toSet (by simpa using hG) ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < G.card)
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨a, b - a, fun c hc =>
      ⟨((c 0 - a 0) * (b 0 - a 0) + (c 1 - a 1) * (b 1 - a 1)) /
        ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩⟩
    have hd := hd a ha b hb c hc
    have hD : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := fun h0 => hab (by
      ext i
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)])
    ext i
    change c i = _ / _ * (b i - a i) + a i
    fin_cases i <;> dsimp <;> field_simp
    · linear_combination -(b 1 - a 1) * hd
    · linear_combination (b 0 - a 0) * hd
  · intro h A hAS hfin hcard hcol
    obtain ⟨G, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨p, v, hp⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hcol
    refine h G (by exact_mod_cast hAS) (by simpa using hcard) fun a ha b hb c hc => ?_
    obtain ⟨i, rfl⟩ := hp a ha
    obtain ⟨j, rfl⟩ := hp b hb
    obtain ⟨k, rfl⟩ := hp c hc
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
