import OMAReductions.R_oeis_a385881_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open LSeries Filter Topology

theorem OMA.solution : OMA.R_oeis_a385881_R1_H1_R1.H3 := by
  intro a L hL h m
  have h₂ : LSeries.abscissaOfAbsConv a < ((2:ℂ).re : EReal) := by
    refine lt_of_le_of_lt (h (7/4) (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le ?_
    norm_num
  have equal : L =ᶠ[𝓝 (2:ℂ)] LSeries a := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds (show (2:ℂ) ∈
        {s : ℂ | 3/2 < s.re} by norm_num)] with z hz
    exact (h z hz).LSeries_eq.symm
  have entire : Differentiable ℂ (iteratedDeriv m L) := by
    induction m with
    | zero => simpa using hL
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact fun z => ((ih.analyticAt z).deriv).differentiableAt
  have he := (Complex.hasSum_taylorSeries_of_entire entire 2 1).mul_left ((-1:ℂ)^m)
  refine he.congr_fun fun j => ?_
  have coeff : iteratedDeriv j (iteratedDeriv m L) 2 =
      (-1:ℂ)^(j+m) * LSeries (logMul^[j+m] a) 2 := by
    rw [← LSeries_iteratedDeriv _ h₂, ← equal.iteratedDeriv_eq (j+m)]
    simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]
  rw [coeff,smul_eq_mul,smul_eq_mul,show (1:ℂ)-2 = -1 by norm_num]
  rw [pow_add]
  field_simp
  ring_nf
  simp
