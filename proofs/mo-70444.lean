import OMAStatements.S_mo_70444
import Mathlib
open Filter Topology
namespace Aux
lemma identity (lam α : ℝ) (hl : 0 < lam) (n : ℕ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i)
    (he : ∀ s : ℝ, 0 < s → (lam / (lam+s)) ^ α = ∏ i, c i / (c i+s))
    (s : ℝ) (hs : 0 < s) :
    α * (Real.log lam - Real.log (lam+s)) =
      ∑ i, (Real.log (c i) - Real.log (c i+s)) := by
  have h := congrArg Real.log (he s hs)
  rw [Real.log_rpow (div_pos hl (by linarith))] at h
  rw [Real.log_div (ne_of_gt hl) (ne_of_gt (by linarith : 0 < lam+s))] at h
  rw [Real.log_prod] at h
  · simpa only [Real.log_div (ne_of_gt (hc _)) (ne_of_gt (add_pos (hc _) hs))] using h
  · intro i hi
    exact ne_of_gt (div_pos (hc i) (add_pos (hc i) hs))
lemma derivative (lam α : ℝ) (hl : 0 < lam) (n : ℕ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i)
    (he : ∀ s : ℝ, 0 < s → (lam / (lam+s)) ^ α = ∏ i, c i / (c i+s))
    (s : ℝ) (hs : 0 < s) : α / (lam+s) = ∑ i, 1 / (c i+s) := by
  have dl : HasDerivAt (fun s : ℝ => α * (Real.log lam - Real.log (lam+s)))
      (α * (0 - 1 / (lam+s))) s := by
    exact ((hasDerivAt_const s (Real.log lam)).sub
      (((hasDerivAt_id s).const_add lam).log (ne_of_gt (add_pos hl hs)))).const_mul α
  have dr : HasDerivAt (fun s : ℝ => ∑ i, (Real.log (c i) - Real.log (c i+s)))
      (∑ i, (0 - 1 / (c i+s))) s := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact (hasDerivAt_const s (Real.log (c i))).sub
      (((hasDerivAt_id s).const_add (c i)).log (ne_of_gt (add_pos (hc i) hs)))
  have de := dl.congr_of_eventuallyEq (show
      (fun t : ℝ => ∑ i, (Real.log (c i) - Real.log (c i+t))) =ᶠ[𝓝 s]
      (fun t : ℝ => α * (Real.log lam - Real.log (lam+t))) from
      (eventually_gt_nhds hs).mono (fun t ht => (identity lam α hl n c hc he t ht).symm))
  have hh := de.unique dr
  simpa [Finset.sum_neg_distrib, div_eq_mul_inv] using congrArg Neg.neg hh
lemma ratio_limit (a : ℝ) :
    Tendsto (fun s : ℝ => s / (a+s)) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => (1 + a * s⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add
      (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).inv₀ (by norm_num : (1 : ℝ) + a * 0 ≠ 0)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp
  <;> ring
end Aux
 theorem OMA.solution : type_of% @OMA.S_mo_70444.main := by
  intro lam α hl ha hn n c hc he
  have hd := Aux.derivative lam α hl n c hc he
  have hlm : Tendsto (fun s : ℝ => α * (s / (lam+s))) atTop (𝓝 α) := by
    simpa using (Aux.ratio_limit lam).const_mul α
  have hrm : Tendsto (fun s : ℝ => ∑ i, s / (c i+s)) atTop (𝓝 (n : ℝ)) := by
    simpa using tendsto_finset_sum Finset.univ (fun i hi => Aux.ratio_limit (c i))
  have heq : (fun s : ℝ => α * (s / (lam+s))) =ᶠ[atTop]
      (fun s : ℝ => ∑ i, s / (c i+s)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h := congrArg (fun x : ℝ => s*x) (hd s hs)
    simpa [Finset.mul_sum, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  exact hn ⟨n, tendsto_nhds_unique (hlm.congr' heq) hrm⟩
