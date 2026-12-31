import OMAReductions.R_wpc_generalized_ramanujan_R3
import Mathlib

-- Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
open Finset Polynomial OMA.S_wpc_generalized_ramanujan
open scoped Classical

theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R3.H2 := by
  intro n q hq a c hn unit hc α hz
  have rt : (Real.sqrt q : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast Nat.zero_lt_of_lt hq)).ne'
  have v := congrArg (Polynomial.eval α) (Multiset.prod_X_sub_X_eq_sum_esymm a)
  rw [Polynomial.eval_multiset_prod,Polynomial.eval_finsetSum,hn] at v
  simp only [Multiset.map_map,Function.comp_def,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_neg,
    Polynomial.eval_one] at v
  have z : (a.map fun t => α - t).prod = 0 := by
    rw [v,← hz]
    refine sum_congr rfl fun i h => ?_
    rw [hc i (Nat.le_of_lt_succ (mem_range.mp h))]
    field_simp [rt]
  obtain ⟨t,ht,h⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp z)
  exact (sub_eq_zero.mp h).symm ▸ unit t ht
