import OMAStatements.S_oeis_a235453

-- Reduction oeis-a235453.R2 of the no-three-in-line conjecture.
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A235453 (statement by @Jakeybakeypants).
-- Motivated by Guy and Kelly, The no-three-in-line problem, and
-- the discussion of the first moment in arXiv:2609.25133.
-- Unlike independent triple sampling, this uses the actual weights on boards.

namespace OMA.R_oeis_a235453_R2
open OMA.S_oeis_a235453 Finset Real
open scoped Classical

-- First moment only. Each collinear triple contributes the same
-- number of completions, choose (n*n-3) (2*n-3).
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let I := Ico (0 : ℤ) (n : ℤ)
    let B := (I ×ˢ I).powersetCard (2*n)
    let T := fun s : Finset (ℤ × ℤ) =>
      (((s.powersetCard 3).filter (fun r => ¬ NoThreeInLine r)).card : ℝ)
    let μ := (∑ s ∈ B, T s) / (B.card : ℝ)
    100 * log (B.card : ℝ) < 87 * μ

-- As each triple is given a weight q = exp(-t), the weighted
-- average number of triples stays above 90% of q times its initial value.
-- This is a dependence estimate, not a consequence of the first moment.
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let I := Ico (0 : ℤ) (n : ℤ)
    let B := (I ×ˢ I).powersetCard (2*n)
    let T := fun s : Finset (ℤ × ℤ) =>
      (((s.powersetCard 3).filter (fun r => ¬ NoThreeInLine r)).card : ℝ)
    let μ := (∑ s ∈ B, T s) / (B.card : ℝ)
    ∀ t : ℝ, 0 ≤ t → t ≤ log 32 →
      9 * μ * exp (-t) * (∑ s ∈ B, exp (-t * T s)) ≤
        10 * ∑ s ∈ B, exp (-t * T s) * T s

-- A general exponential-moment bound on the contribution of a single
-- zero. The derivative of the normalized sum has a controlled sign.
lemma interpolate {α : Type} (B : Finset α) (T : α → ℝ) (μ : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ log 32 →
      9 * μ * exp (-t) * (∑ s ∈ B, exp (-t * T s)) ≤
        10 * ∑ s ∈ B, exp (-t * T s) * T s)
    (a : α) (ha : a ∈ B) (hz : T a = 0) :
    279 / 320 * μ ≤ log (B.card : ℝ) := by
  let g := fun t : ℝ => 9 / 10 * μ * (1 - exp (-t))
  let Z := fun t : ℝ => ∑ s ∈ B, exp (g t + -t * T s)
  let D := fun t : ℝ => ∑ s ∈ B, exp (g t + -t * T s) * (9 / 10 * μ * exp (-t) - T s)
  have hd (t : ℝ) : HasDerivAt Z (D t) t := by
    apply HasDerivAt.fun_sum
    intro s _
    have hn : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
    have h1 := ((hn.exp.const_sub 1).const_mul (9 / 10 * μ)).add (hn.mul_const (T s))
    simpa only [g, mul_neg_one, neg_neg, neg_one_mul, sub_eq_add_neg, Pi.add_apply] using! h1.exp
  have hm : AntitoneOn Z (Set.Icc 0 (log 32)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
      (show Differentiable ℝ Z from fun t => (hd t).differentiableAt).differentiableOn
    intro t ht
    obtain ⟨hl,hu⟩ := interior_subset ht
    rw [(hd t).deriv]
    have e : D t = exp (g t) * (9 / 10 * μ * exp (-t) * (∑ s ∈ B, exp (-t * T s)) -
        ∑ s ∈ B, exp (-t * T s) * T s) := by
      unfold D
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [exp_add]
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [h t hl hu])
  have ht : 0 ≤ log 32 := log_nonneg (by norm_num)
  have hZ := hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have low : exp (g (log 32) + -(log 32) * T a) ≤ Z (log 32) :=
    Finset.single_le_sum (f := fun s => exp (g (log 32) + -(log 32) * T s))
      (fun _ _ => (exp_pos _).le) ha
  have h0 : Z 0 = (B.card : ℝ) := by simp [Z, g]
  rw [h0] at hZ
  rw [hz, mul_zero, add_zero] at low
  have b := log_le_log (exp_pos _) (low.trans hZ)
  rw [log_exp] at b
  unfold g at b
  rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 32)] at b
  linarith

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235453.main := by
  rintro ⟨u,h1⟩ ⟨v,h2⟩
  refine ⟨max u v, ?_⟩
  rintro n hn ⟨S,hs,hnl,hc⟩
  let I := Ico (0 : ℤ) (n : ℤ)
  let B := (I ×ˢ I).powersetCard (2*n)
  let T := fun s : Finset (ℤ × ℤ) =>
    (((s.powersetCard 3).filter (fun r => ¬ NoThreeInLine r)).card : ℝ)
  let μ := (∑ s ∈ B, T s) / (B.card : ℝ)
  have hS : S ∈ B := by
    apply mem_powersetCard.mpr
    refine ⟨?_,hc⟩
    intro p hp
    obtain ⟨w,x,y,z⟩ := hs p hp
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨w,x⟩,mem_Ico.mpr ⟨y,z⟩⟩
  have zero : T S = 0 := by
    have he : ((S.powersetCard 3).filter (fun r => ¬ NoThreeInLine r)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hm,hno⟩ := mem_filter.mp hr
      have sub := (mem_powersetCard.mp hm).1
      exact hno fun p hp q hq t ht => hnl p (sub hp) q (sub hq) t (sub ht)
    simp [T, he]
  have up := interpolate B T μ (h2 n (max_le_iff.mp hn).2) S hS zero
  have lo : 100 * log (B.card : ℝ) < 87 * μ := h1 n (max_le_iff.mp hn).1
  have hμ : 0 ≤ μ := div_nonneg (sum_nonneg fun s _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  linarith only [up, lo, hμ]

end OMA.R_oeis_a235453_R2
