import OMAReductions.R_arxiv_2603_24915_R1_H4_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-- Sum the reciprocal-square main terms using vanishing outside a finite
-- set. The cubic cutoff makes the sum of the degree errors O(x/log² x).

open Filter Finset
open scoped Classical Topology

namespace CommonTail

theorem degree_sum {s : Finset ℕ} {x : ℝ} (hx : 0 < x) (hl : 0 < Real.log x)
    (hs : ∀ ℓ ∈ s, 0 < ℓ ∧ (ℓ : ℝ)^3 * Real.log x ^ 3 ≤ Real.sqrt x) :
    (∑ ℓ ∈ s, (ℓ : ℝ)^2) * (Real.sqrt x * Real.log x) ≤
      (1 / Real.log x) * (x / Real.log x) := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp only [sum_empty,zero_mul]
    positivity
  let m := s.max' h
  have hh : s ⊆ Icc 1 m := fun i hi => mem_Icc.mpr ⟨(hs _ hi).1,le_max' _ _ hi⟩
  have card : s.card ≤ m := by
    simpa [Nat.card_Icc] using card_le_card hh
  have total : (∑ ℓ ∈ s, (ℓ : ℝ)^2) ≤ (m : ℝ)^3 := by
    calc
      _ ≤ ∑ _ ∈ s, (m : ℝ)^2 := sum_le_sum fun i hi => by
        have hle : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp (hh hi)).2
        gcongr
      _ = (s.card : ℝ) * (m : ℝ)^2 := by simp
      _ ≤ (m : ℝ) * (m : ℝ)^2 := by gcongr
      _ = (m : ℝ)^3 := by ring
  have bound := (hs m (max'_mem s h)).2
  calc
    _ ≤ (m : ℝ)^3 * (Real.sqrt x * Real.log x) := by gcongr
    _ = ((m : ℝ)^3 * Real.log x ^ 3) * Real.sqrt x / Real.log x ^ 2 := by
      field_simp
    _ ≤ Real.sqrt x * Real.sqrt x / Real.log x ^ 2 := by gcongr
    _ = _ := by rw [Real.mul_self_sqrt hx.le]; field_simp

end CommonTail

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H4_R1.H4 := by
  intro P C L hc h ε he
  have ht : 0 < ε / (2*C) := by positivity
  obtain ⟨t,small⟩ := summable_iff_vanishing_norm.mp
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)) _ ht
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (t.sup id)] with n hn nt
  have lim : Tendsto (fun x : ℝ => 1 / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  filter_upwards [h,eventually_gt_atTop (1 : ℝ),lim.eventually (gt_mem_nhds ht)] with x hb hx hlog
  have xp : 0 < x := by linarith
  have hl := Real.log_pos hx
  have xlog : 0 < x / Real.log x := by positivity
  intro s hs
  have sj : Disjoint s t := by
    refine disjoint_left.mpr fun i a b => ?_
    have u : i ≤ t.sup id := le_sup (f := id) b
    exact (hs _ a).1.not_ge (u.trans nt)
  have sr : (∑ i ∈ s, 1 / (i : ℝ)^2) < ε / (2*C) :=
    lt_of_le_of_lt (Real.le_norm_self _) (small _ sj)
  have se := CommonTail.degree_sum xp hl (s := s)
    (fun i hi => ⟨(hs _ hi).2.1.pos,(hs _ hi).2.2⟩)
  calc
    ((s.biUnion (fun ℓ => P ℓ x)).card : ℝ)
        ≤ ∑ i ∈ s, ((P i x).card : ℝ) := by
          exact_mod_cast (card_biUnion_le (s := s) (t := fun i => P i x))
    _ ≤ ∑ i ∈ s, C * (1 / (i : ℝ)^2 * (x / Real.log x) +
        (i : ℝ)^2 * (Real.sqrt x * Real.log x)) :=
      sum_le_sum (fun i hi => hb i (hn.trans (hs _ hi).1.le) (hs _ hi).2.1)
    _ = C * ((∑ i ∈ s, 1 / (i : ℝ)^2) * (x / Real.log x) +
        (∑ i ∈ s, (i : ℝ)^2) * (Real.sqrt x * Real.log x)) := by
      rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul]
    _ < C * (ε / (2*C) * (x / Real.log x) + ε / (2*C) * (x / Real.log x)) := by
      exact mul_lt_mul_of_pos_left (add_lt_add (mul_lt_mul_of_pos_right sr xlog)
        (se.trans_lt (mul_lt_mul_of_pos_right hlog xlog))) hc
    _ = _ := by field_simp; ring
