import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1

-- Step two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H3.R1.H2: hypothesis H2 of reduction two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H3.R1
-- Credit: @sashaMSU

/-!
Separate the eight nonzero axial shifts from the sixteen remaining shifts.
The purity fixes the sum on a rectangle of the correlation matrix after
subtracting the contributions on the axes. Use both the rectangle and its
transpose, then optimize together with the variance of the axial means.
-/

namespace QWindow

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy

noncomputable def corr (ψ : F2 → ℂ) (u w : F2) :=
  ∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))

lemma corr_symm (ψ : F2 → ℂ) (u w : F2) : corr ψ u w = corr ψ w u := by
  refine sum_congr rfl fun x _ => ?_
  rw [add_right_comm x w u]
  ring

lemma corr_zero (ψ : F2 → ℂ) (u : F2) :
    (corr ψ u 0).re = ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  have key (z w : ℂ) : (star z * w * (z * star w)).re = ‖z‖^2 * ‖w‖^2 := by
    rw [show star z * w * (z * star w) = z * star z * (w * star w) by ring]
    simp only [Complex.star_def, Complex.mul_conj, Complex.sq_norm, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [corr, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [add_zero]
  exact key _ _

end QWindow

namespace QWindow

open Finset
open OMA.S_two_ququint_maximal_stabilizer_entropy

-- Replace the second coordinate of an ordered pair by its difference from the first.
private theorem rect_shift (f : ZMod 5 → ZMod 5 → ℝ) :
    (∑ a, ∑ a', f a a') = ∑ u, ∑ a, f a (a + u) := by
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft a) (f a)).symm

private theorem rect_norm (z : ZMod 5 → ℂ) :
    ‖∑ b, z b‖ ^ 2 = ∑ w, ∑ b, (z (b + w) * star (z b)).re := by
  have sq (v : ℂ) : ‖v‖ ^ 2 = (v * star v).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [sq, star_sum, mul_sum]
  simp only [sum_mul, Complex.re_sum]
  exact rect_shift (fun b b' => (z b' * star (z b)).re)

private theorem rect_grid (f : F2 → ℂ) :
    (∑ x : F2, f x).re = ∑ a : ZMod 5, ∑ b : ZMod 5, (f ![a, b]).re := by
  rw [← (finTwoArrowEquiv (ZMod 5)).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Complex.re_sum]

private theorem rect_add (a b u w : ZMod 5) :
    (![a, b] : F2) + ![u, w] = ![a + u, b + w] := by
  apply (finTwoArrowEquiv (ZMod 5)).injective
  rfl

theorem rectangle (ψ : F2 → ℂ) :
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ ![a', b]) * ψ ![a, b]‖ ^ 2) =
    ∑ u : ZMod 5, ∑ w : ZMod 5, (corr ψ ![u, 0] ![0, w]).re := by
  rw [rect_shift]
  refine sum_congr rfl fun u _ => ?_
  simp only [rect_norm]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [corr, rect_grid]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [rect_add, add_zero, star_mul, star_star]
  rw [mul_comm (star (ψ ![a, b])) (ψ ![a + u, b])]

end QWindow

namespace QWindow

open Finset

/-- After completing two squares, the minimum over c and h is
(8125γ² − 6250γ + 1069)/90000. -/
private lemma scalar (c h γ : ℝ) (hw : γ ≤ 1 / 4 ∨ 13 / 25 ≤ γ) :
    13 / 12 * (c - 1 / 25) * (37 / 325 - c) ≤
      3 / 8 * (h - (1 - c) / 3) ^ 2 + (γ - c - h) ^ 2 / 8 := by
  have hp : 0 ≤ 8125 * γ ^ 2 - 6250 * γ + 1069 := by
    rcases hw with lo | hi
    · linarith only [lo, sq_nonneg (γ - 1 / 4)]
    · linarith only [hi, sq_nonneg (γ - 13 / 25)]
  let u := c - (γ + 1) / 18
  let v := h - 2 * (γ + 1) / 9
  have hq : 0 ≤ 9 * u ^ 2 / 8 + (u + 2 * v) ^ 2 / 8 := by positivity
  unfold u v at hq
  linarith only [hp, hq]

private lemma cauchy {α : Type} (S : Finset α) (f : α → ℝ) :
    (∑ i ∈ S, f i) ^ 2 ≤ S.card * ∑ i ∈ S, f i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f

/-- The sums of the centered entries on the two parts have opposite signs. -/
private lemma variance {α : Type} [DecidableEq α] (S U : Finset α) (hS : S.card = 24)
    (hU : U.card = 8)
    (hu : U ⊆ S) (C : α → ℝ) (c : ℝ) (hc : ∑ i ∈ S, C i = 1 - c) :
    3 / 8 * ((∑ i ∈ U, C i) - (1 - c) / 3) ^ 2 ≤
      2 * (∑ i ∈ S, (C i - (1 - c) / 24) ^ 2) := by
  let f (i : α) := C i - (1 - c) / 24
  have hR : (S \ U).card = 16 := by rw [card_sdiff_of_subset hu, hS, hU]
  have hzero : (∑ i ∈ S, f i) = 0 := by
    simp only [f, sum_sub_distrib, hc, sum_const, hS, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hfirst : (∑ i ∈ U, f i) = (∑ i ∈ U, C i) - (1 - c) / 3 := by
    simp only [f, sum_sub_distrib, sum_const, hU, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hsecond : (∑ i ∈ S \ U, f i) = -(∑ i ∈ U, f i) :=
    eq_neg_of_add_eq_zero_left ((sum_sdiff hu).trans hzero)
  have h1 := cauchy U f
  have h2 := cauchy (S \ U) f
  rw [hU, Nat.cast_ofNat] at h1
  rw [hR, Nat.cast_ofNat, hsecond, neg_sq] at h2
  change _ ≤ 2 * ∑ i ∈ S, f i ^ 2
  rw [← hfirst, ← sum_sdiff hu]
  linarith only [h1, h2]

private lemma block_bound {α : Type} (S A B : Finset α) (hA : A.card = 4) (hB : B.card = 4)
    (hb : B ⊆ S) (M E : α → α → ℝ) (hm : ∀ i j, M i j ^ 2 ≤ E i j) :
    (∑ i ∈ A, ∑ j ∈ B, M i j) ^ 2 ≤ 16 * ∑ i ∈ A, ∑ j ∈ S, E i j := by
  have h := cauchy (A ×ˢ B) (fun p => M p.1 p.2)
  rw [sum_product, sum_product, card_product, hA, hB] at h
  norm_num at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num))
  exact (sum_le_sum fun j _ => hm i j).trans
    (sum_le_sum_of_subset_of_nonneg hb fun j _ _ => (sq_nonneg _).trans (hm i j))

/-- The two rectangles contribute the same linear sum. Their row sets are disjoint. -/
theorem window {α : Type} [DecidableEq α] (S A B : Finset α) (hS : S.card = 24) (hA : A.card = 4)
    (hB : B.card = 4) (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (C : α → ℝ) (c γ : ℝ) (M E : α → α → ℝ) (hm : ∀ i j, M i j ^ 2 ≤ E i j)
    (hs : ∀ i j, M i j = M j i) (hc : ∑ i ∈ S, C i = 1 - c)
    (hg : γ = c + (∑ i ∈ A, C i) + (∑ i ∈ B, C i) + ∑ i ∈ A, ∑ j ∈ B, M i j)
    (hw : γ ≤ 1 / 4 ∨ 13 / 25 ≤ γ) :
    13 / 12 * (c - 1 / 25) * (37 / 325 - c) -
      2 * (∑ i ∈ S, (C i - (1 - c) / 24) ^ 2) ≤ ∑ i ∈ S, ∑ j ∈ S, E i j := by
  have hu : A ∪ B ⊆ S := union_subset ha hb
  have hU : (A ∪ B).card = 8 := by rw [card_union_of_disjoint hd, hA, hB]
  have hv := variance S (A ∪ B) hS hU hu C c hc
  have hswap : (∑ i ∈ B, ∑ j ∈ A, M i j) = ∑ i ∈ A, ∑ j ∈ B, M i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hs j i
  have h1 := block_bound S A B hA hB hb M E hm
  have h2 := block_bound S B A hB hA ha M E hm
  rw [hswap] at h2
  have hsub : (∑ i ∈ A ∪ B, ∑ j ∈ S, E i j) ≤ ∑ i ∈ S, ∑ j ∈ S, E i j :=
    sum_le_sum_of_subset_of_nonneg hu fun i _ _ =>
      sum_nonneg fun j _ => (sq_nonneg _).trans (hm i j)
  rw [sum_union hd] at hsub
  have hid : γ - c - (∑ i ∈ A ∪ B, C i) = ∑ i ∈ A, ∑ j ∈ B, M i j := by
    rw [sum_union hd]
    linarith only [hg]
  have hq := scalar c (∑ i ∈ A ∪ B, C i) γ hw
  rw [hid] at hq
  linarith only [hq, hv, h1, h2, hsub]

end QWindow

open Finset OMA.S_two_ququint_maximal_stabilizer_entropy QWindow

theorem OMA.solution : OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1.H2 := by
  intro ψ hn S C c V D E γ hw
  let L : ZMod 5 → F2 := fun i => ![i, 0]
  let R : ZMod 5 → F2 := fun i => ![0, i]
  let P := (univ : Finset (ZMod 5)).erase 0
  let A := P.image L
  let B := P.image R
  have hl : Function.Injective L := fun i j h => congrFun h 0
  have hr : Function.Injective R := fun i j h => congrFun h 1
  have hl0 : L 0 = 0 := by
    apply (finTwoArrowEquiv (ZMod 5)).injective
    rfl
  have hr0 : R 0 = 0 := hl0
  have hS : S.card = 24 := by simp [S, F2, ZMod.card]
  have hp : P.card = 4 := by simp [P, ZMod.card]
  have hA : A.card = 4 := (card_image_of_injective P hl).trans hp
  have hB : B.card = 4 := (card_image_of_injective P hr).trans hp
  have ha : A ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hi).1 (hl (h.trans hl0.symm)), mem_univ _⟩
  have hb : B ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hi).1 (hr (h.trans hr0.symm)), mem_univ _⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, he⟩ := mem_image.mp hy
    exact (mem_erase.mp hi).1 (congrFun he.symm 0)
  have splitL (f : F2 → ℝ) : (∑ i, f (L i)) = f 0 + ∑ x ∈ A, f x := by
    dsimp only [A, P]
    rw [sum_image hl.injOn, ← add_sum_erase univ (fun i => f (L i)) (mem_univ 0), hl0]
  have splitR (f : F2 → ℝ) : (∑ i, f (R i)) = f 0 + ∑ x ∈ B, f x := by
    dsimp only [B, P]
    rw [sum_image hr.injOn, ← add_sum_erase univ (fun i => f (R i)) (mem_univ 0), hr0]
  let M := fun i j => (corr ψ i j).re
  have ms (i j : F2) : M i j = M j i := congrArg Complex.re (corr_symm ψ i j)
  have mz (i : F2) : M i 0 = C i := corr_zero ψ i
  have zm (i : F2) : M 0 i = C i := (ms 0 i).trans (mz i)
  have sumR (i : F2) : (∑ j, M i (R j)) = C i + ∑ j ∈ B, M i j := by
    rw [splitR (M i), mz]
  have hg : γ = c + (∑ i ∈ A, C i) + (∑ i ∈ B, C i) + ∑ i ∈ A, ∑ j ∈ B, M i j := by
    calc
      γ = ∑ i : ZMod 5, ∑ j : ZMod 5, M (L i) (R j) := rectangle ψ
      _ = _ := by
        rw [splitL (fun i => ∑ j, M i (R j))]
        simp only [sumR]
        simp only [zm, sum_add_distrib, c]
        ring
  -- Normalization as in Liuning Peng (@Magicalliuning), diag_lower_c3
  -- Source: https://github.com/lefttosolve2/open-math-agents/pull/403612
  let p : F2 → ℝ := fun x => ‖ψ x‖ ^ 2
  have hp_sum : ∑ x : F2, p x = 1 := hn
  have hC_sum_all : ∑ u : F2, C u = 1 := by
    change (∑ u : F2, ∑ x : F2, p (x + u) * p x) = 1
    rw [sum_comm]
    have hinner (x : F2) : (∑ u : F2, p (x + u) * p x) = p x := by
      rw [← sum_mul]
      have hsh : ∑ u : F2, p (x + u) = 1 :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ p fun _ => rfl).trans hp_sum
      rw [hsh, one_mul]
    simp_rw [hinner]
    exact hp_sum
  have hC_sum_S : ∑ u ∈ S, C u = 1 - c := by
    have hsp := add_sum_erase (univ : Finset F2) C (mem_univ (0 : F2))
    linarith only [hsp, hC_sum_all]
  refine window S A B hS hA hB ha hb hd C c γ M
    (fun i j => ‖corr ψ i j‖ ^ 2) ?_ ms hC_sum_S hg hw
  intro i j
  change (corr ψ i j).re ^ 2 ≤ ‖corr ψ i j‖ ^ 2
  rw [← sub_nonneg, Complex.sq_norm_sub_sq_re]
  exact sq_nonneg _
