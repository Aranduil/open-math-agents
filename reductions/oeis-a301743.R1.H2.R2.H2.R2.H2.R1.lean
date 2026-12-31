import OMAReductions.R_oeis_a301743_R1_H2_R2_H2_R2
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Sparse failed left shifts from nonzero-ending minimal stuck sparsity and right-branching richness

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The failed-left-shift sparsity target `OMA.R_oeis_a301743_R1_H2_R2_H2_R2.H2` was
merged in PR #404081, building on PR #400065 and @bjquinn (PR #385781).

Reduces `OMA.R_oeis_a301743_R1_H2_R2_H2_R2.H2` (`∀ L, ∃ N, ∀ n ≥ N, L * (B n).card ≤ (A n).card`)
in one step by combining two exact decimal-shift transfer inequalities:

1. Every failed left shift `y ∈ B n` (`y ∈ A n`, `10^d ≤ y < 10^(d + 1)`, `¬ P (y % 10^d)`)
   shares its last `d` digits with a unique minimal stuck prefix `y0 ∈ S0 n ∪ S1 n`, giving
   `(B n).card ≤ 9 * ((S0 n).card + (S1 n).card)`.
2. Every zero-ending minimal stuck prefix `y ∈ S0 (t + 1)` either projects via `y ↦ y / 10`
   to `S0 t ∪ S1 t` or witnesses a right-branching failure `z' ∈ R t`, giving
   `(S0 (t + 1)).card ≤ (S0 t).card + (S1 t).card + 9 * t * (R t).card`,
   while `10 * ((A t).card - (R t).card) ≤ (A (t + 1)).card`.

This splits `OMA.R_oeis_a301743_R1_H2_R2_H2_R2.H2` into two orthogonal hypotheses:
- `H1`: vanishing relative density of nonzero-ending minimal stuck prefixes (`S1 n = o(A n)`).
- `H2`: super-linear right-branching richness (`(n + 1) * |R n| = o(|A n|)`).
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R2_H2_R1
open OMA.S_oeis_a301743
open scoped Classical

private theorem digits_div_ten_prefix (x : ℕ) :
    (Nat.digits 10 (x / 10)).reverse <+: (Nat.digits 10 x).reverse := by
  by_cases hx : x < 10
  · rw [Nat.div_eq_of_lt hx, Nat.digits_zero, List.reverse_nil]
    exact List.nil_prefix
  · have hpos : 0 < x := by omega
    have hdef := Nat.digits_def' (by decide : 1 < 10) hpos
    rw [hdef, List.reverse_cons]
    exact ⟨[x % 10], rfl⟩

private theorem B_le_nine_mul_S0_add_S1 (P : ℕ → Prop) (n : ℕ) :
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    let S0 := fun t => (A t).filter (fun y =>
      y % 10 = 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let S1 := fun t => (A t).filter (fun y =>
      y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    (B n).card ≤ 9 * ((S0 n).card + (S1 n).card) := by
  intro A B S0 S1
  let St := S0 n ∪ S1 n
  let StSlice := fun d => (Finset.Ico (10 ^ d) (10 ^ (d + 1))).filter
    (fun x => P x ∧ ∀ z < x, z % 10 ^ d = x % 10 ^ d → ¬ P z)
  let BSlice := fun d => (Finset.Ico (10 ^ d) (10 ^ (d + 1))).filter
    (fun x => P x ∧ ¬ P (x % 10 ^ d))
  have hB_sub : B n ⊆ (Finset.range n).biUnion BSlice := by
    intro y hy
    simp only [B, A, Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨⟨hy_lt, hyP⟩, d, hyd2, hnotmod⟩ := hy
    have hyd1 : 10 ^ d ≤ y := by
      by_contra! hlt
      rw [Nat.mod_eq_of_lt hlt] at hnotmod
      exact hnotmod hyP
    have hdn : d < n := by
      by_contra! hge
      have hpow : 10 ^ n ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) hge
      omega
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr hdn, ?_⟩
    simp only [BSlice, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hyd1, hyd2⟩, hyP, hnotmod⟩
  have hslice : ∀ d, (BSlice d).card ≤ 9 * (StSlice d).card := by
    intro d
    let Img := (StSlice d ×ˢ Finset.Ico 1 10).image (fun p => 10 ^ d * p.2 + p.1 % 10 ^ d)
    have hsub : BSlice d ⊆ Img := by
      intro x hx
      simp only [BSlice, Finset.mem_filter, Finset.mem_Ico] at hx
      obtain ⟨⟨hx1, hx2⟩, hxP, hnotmod⟩ := hx
      let Q := fun y => P y ∧ y % 10 ^ d = x % 10 ^ d
      have hex : ∃ y, Q y := ⟨x, hxP, rfl⟩
      let y0 := Nat.find hex
      have hy0 : Q y0 := Nat.find_spec hex
      have hy0_le : y0 ≤ x := Nat.find_min' hex ⟨hxP, rfl⟩
      have hy0_ge : 10 ^ d ≤ y0 := by
        by_contra! hlt
        dsimp only [Q] at hy0
        rw [Nat.mod_eq_of_lt hlt] at hy0
        rw [← hy0.2] at hnotmod
        exact hnotmod hy0.1
      have hy0_lt : y0 < 10 ^ (d + 1) := hy0_le.trans_lt hx2
      have hy0_mem : y0 ∈ StSlice d := by
        simp only [StSlice, Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨hy0_ge, hy0_lt⟩, hy0.1, fun z hzlt hzmod hzP => ?_⟩
        exact Nat.find_min hex hzlt ⟨hzP, hzmod.trans hy0.2⟩
      let c := x / 10 ^ d
      have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hc10 : c < 10 := by
        have hpow : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ']
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hx2)
      refine Finset.mem_image.mpr ⟨(y0, c), Finset.mem_product.mpr
        ⟨hy0_mem, Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩, ?_⟩
      dsimp only
      rw [hy0.2]
      exact Nat.div_add_mod x (10 ^ d)
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Nat.card_Ico, Nat.mul_comm]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) StSlice := by
    intro d1 _ d2 _ hne
    change Disjoint (StSlice d1) (StSlice d2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [StSlice, Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 10 ^ (d1 + 1) ≤ 10 ^ d2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 10 ^ (d2 + 1) ≤ 10 ^ d1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hSt_sub : (Finset.range n).biUnion StSlice ⊆ St := by
    intro x hx
    obtain ⟨d, hd, hxs⟩ := Finset.mem_biUnion.mp hx
    have hdn : d < n := Finset.mem_range.mp hd
    simp only [StSlice, Finset.mem_filter, Finset.mem_Ico] at hxs
    have hx_lt : x < 10 ^ n := hxs.1.2.trans_le (Nat.pow_le_pow_right (by decide) hdn)
    have hxA : x ∈ A n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx_lt, hxs.2.1⟩
    by_cases h0 : x % 10 = 0
    · refine Finset.mem_union_left _ ?_
      simp only [S0, Finset.mem_filter]
      exact ⟨hxA, h0, d, hxs.1.1, hxs.1.2, hxs.2.2⟩
    · refine Finset.mem_union_right _ ?_
      simp only [S1, Finset.mem_filter]
      exact ⟨hxA, h0, d, hxs.1.1, hxs.1.2, hxs.2.2⟩
  calc
    (B n).card ≤ ∑ d ∈ Finset.range n, (BSlice d).card :=
      (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range n, 9 * (StSlice d).card := Finset.sum_le_sum (fun d _ => hslice d)
    _ = 9 * ∑ d ∈ Finset.range n, (StSlice d).card := (Finset.mul_sum _ _ _).symm
    _ = 9 * ((Finset.range n).biUnion StSlice).card := by rw [Finset.card_biUnion hdisj]
    _ ≤ 9 * St.card := Nat.mul_le_mul_left 9 (Finset.card_le_card hSt_sub)
    _ ≤ 9 * ((S0 n).card + (S1 n).card) := Nat.mul_le_mul_left 9 (Finset.card_union_le _ _)

private theorem S0_step_bound (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    let A := fun n : ℕ => (Finset.range (10 ^ n)).filter P
    let S0 := fun n => (A n).filter (fun y =>
      y % 10 = 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let S1 := fun n => (A n).filter (fun y =>
      y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let R := fun n => (A n).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    (S0 (t + 1)).card ≤ (S0 t).card + (S1 t).card + 9 * t * (R t).card := by
  intro A S0 S1 R
  let Img0 := (S0 t).image (fun y' => 10 * y')
  let Img1 := (S1 t).image (fun y' => 10 * y')
  let ImgR := ((R t ×ˢ Finset.range t) ×ˢ Finset.Ico 1 10).image
    (fun w => 10 * (10 ^ w.1.2 * w.2 + w.1.1 % 10 ^ w.1.2))
  have hsub : S0 (t + 1) ⊆ Img0 ∪ Img1 ∪ ImgR := by
    intro y hy
    obtain ⟨hyA, hy0, d, hdy1, hdy2, hmin⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy_rng, hyP⟩ := Finset.mem_filter.mp hyA
    have hy_lt : y < 10 ^ (t + 1) := Finset.mem_range.mp hy_rng
    have hd_pos : 1 ≤ d := by
      by_contra! hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      simp at hdy1 hdy2
      omega
    have hd_le : d ≤ t := by
      by_contra! hgt
      have hpow : 10 ^ (t + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let y' := y / 10
    have hy_eq : y = 10 * y' := by dsimp only [y']; omega
    have hy'_lt : y' < 10 ^ t := by rw [pow_succ'] at hy_lt; omega
    have hy'P : P y' := hdiv y hyP
    have hy'A : y' ∈ A t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy'_lt, hy'P⟩
    have hpow_d : 10 ^ d = 10 * 10 ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hpow_d1 : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ']
    have hdy'1 : 10 ^ (d - 1) ≤ y' := by rw [hpow_d] at hdy1; omega
    have hdy'2 : y' < 10 ^ d := by rw [hpow_d1] at hdy2; omega
    by_cases hstuck : ∀ z' < y', z' % 10 ^ (d - 1) = y' % 10 ^ (d - 1) → ¬ P z'
    · by_cases hy'0 : y' % 10 = 0
      · have hmem : y' ∈ S0 t :=
          Finset.mem_filter.mpr ⟨hy'A, hy'0, d - 1, hdy'1,
            by rwa [Nat.sub_add_cancel hd_pos], hstuck⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨y', hmem, hy_eq.symm⟩))
      · have hmem : y' ∈ S1 t :=
          Finset.mem_filter.mpr ⟨hy'A, hy'0, d - 1, hdy'1,
            by rwa [Nat.sub_add_cancel hd_pos], hstuck⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y', hmem, hy_eq.symm⟩))
    · push Not at hstuck
      obtain ⟨z', hz'lt, hz'mod, hz'P⟩ := hstuck
      have hz'A : z' ∈ A t :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hz'lt.trans hy'_lt), hz'P⟩
      have hnotP : ¬ P (10 * z') := by
        have hlt : 10 * z' < y := by omega
        have hmod : (10 * z') % 10 ^ d = y % 10 ^ d := by
          rw [hy_eq, hpow_d, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hz'mod]
        exact hmin (10 * z') hlt hmod
      have hz'R : z' ∈ R t := by
        simp only [R, Finset.mem_filter]
        exact ⟨hz'A, 0, by decide, by simpa using hnotP⟩
      let c := y' / 10 ^ (d - 1)
      have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hc10 : c < 10 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
      have hy'_decomp : 10 ^ (d - 1) * c + z' % 10 ^ (d - 1) = y' := by
        rw [hz'mod]
        exact Nat.div_add_mod y' (10 ^ (d - 1))
      have hdm : d - 1 < t := by omega
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨((z', d - 1), c), ?_, ?_⟩)
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hz'R, Finset.mem_range.mpr hdm⟩,
           Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩
      · dsimp only
        rw [hy'_decomp, hy_eq]
  have hImg0 : Img0.card ≤ (S0 t).card := Finset.card_image_le
  have hImg1 : Img1.card ≤ (S1 t).card := Finset.card_image_le
  have hImgR : ImgR.card ≤ 9 * t * (R t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico]
    have h9 : 10 - 1 = 9 := by decide
    rw [h9]
    exact le_of_eq (by ring)
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

private theorem A_step_lower (P : ℕ → Prop) (t : ℕ) :
    let A := fun n : ℕ => (Finset.range (10 ^ n)).filter P
    let R := fun n => (A n).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    10 * ((A t).card - (R t).card) ≤ (A (t + 1)).card := by
  intro A R
  let Good := (A t).filter (fun z => ¬ ∃ c < 10, ¬ P (10 * z + c))
  have hGood_card : (A t).card - (R t).card ≤ Good.card := by
    have hsub : A t ⊆ R t ∪ Good := by
      intro z hz
      by_cases h : ∃ c < 10, ¬ P (10 * z + c)
      · refine Finset.mem_union_left _ ?_; simp only [R, Finset.mem_filter]; exact ⟨hz, h⟩
      · refine Finset.mem_union_right _ ?_; simp only [Good, Finset.mem_filter]; exact ⟨hz, h⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  let Img := (Good ×ˢ Finset.range 10).image (fun p => 10 * p.1 + p.2)
  have hsub_img : Img ⊆ A (t + 1) := by
    intro y hy
    obtain ⟨⟨z, c⟩, hzc, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzG, hc10⟩ := Finset.mem_product.mp hzc
    simp only [Good, Finset.mem_filter] at hzG
    obtain ⟨hzA, hgood⟩ := hzG
    have hz_lt : z < 10 ^ t := Finset.mem_range.mp (Finset.mem_filter.mp hzA).1
    have hc_lt : c < 10 := Finset.mem_range.mp hc10
    have hy_lt : 10 * z + c < 10 ^ (t + 1) := by rw [pow_succ']; omega
    have hyP : P (10 * z + c) := by by_contra hnot; exact hgood ⟨c, hc_lt, hnot⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hyP⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 10 * p.1 + p.2) ↑(Good ×ˢ Finset.range 10) := by
    intro p1 hp1 p2 hp2 heq
    have hc1 : p1.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
    have hc2 : p2.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
    dsimp only at heq
    exact Prod.ext (by omega) (by omega)
  have hcard_img : Img.card = 10 * Good.card := by
    dsimp only [Img]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Nat.mul_comm]
  have hle := Finset.card_le_card hsub_img
  rw [hcard_img] at hle
  exact (Nat.mul_le_mul_left 10 hGood_card).trans hle

/-- Vanishing relative density of nonzero-ending minimal stuck prefixes (`S1 n = o(A n)`)
for the finite queue stream. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    let P := fun x : ℕ => ∃ j ≥ 12, D x <+: D (a j)
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let S1 := fun t => (A t).filter (fun y =>
      y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S1 n).card ≤ (A n).card

/-- Super-linear right-branching richness (`(n + 1) * |R n| = o(|A n|)`) for the finite
queue stream. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    let P := fun x : ℕ => ∃ j ≥ 12, D x <+: D (a j)
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (n + 1) * (R n).card ≤ (A n).card

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2_H2_R2.H2 := by
  intro hS1 hR a seed law
  dsimp only
  intro L
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let P := fun x : ℕ => ∃ j ≥ 12, D x <+: D (a j)
  let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
  let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
  let S0 := fun t => (A t).filter (fun y =>
    y % 10 = 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  let S1 := fun t => (A t).filter (fun y =>
    y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
  have hdiv : ∀ x, P x → P (x / 10) := by
    intro x ⟨j, hj, hpre⟩
    exact ⟨j, hj, (digits_div_ten_prefix x).trans hpre⟩
  let L' := max (18 * L) 1
  have hL' : 1 ≤ L' := le_max_right _ _
  obtain ⟨N1, hN1⟩ := hS1 a seed law (8 * L')
  obtain ⟨N2, hN2⟩ := hR a seed law (72 * L')
  let N0 := max N1 N2
  have hN0_1 : N1 ≤ N0 := le_max_left _ _
  have hN0_2 : N2 ≤ N0 := le_max_right _ _
  have hAN0_pos : 1 ≤ (A N0).card := by
    have h0P : P 0 := ⟨12, le_rfl, by simp [D]⟩
    have h0mem : 0 ∈ A N0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pow_pos (by decide)), h0P⟩
    exact Finset.card_pos.mpr ⟨0, h0mem⟩
  have hA_grow : ∀ t ≥ N0, 5 * (A t).card ≤ (A (t + 1)).card := by
    intro t ht
    have hRt : 72 * L' * (t + 1) * (R t).card ≤ (A t).card := by
      convert hN2 t (hN0_2.trans ht) using 2
    have hcoef : 2 ≤ 72 * L' * (t + 1) := by nlinarith
    have h2R : 2 * (R t).card ≤ (A t).card := (Nat.mul_le_mul_right _ hcoef).trans hRt
    have hstep : 10 * ((A t).card - (R t).card) ≤ (A (t + 1)).card := by
      convert A_step_lower P t using 2
    omega
  have hA_pow : ∀ k, 5 ^ k ≤ (A (N0 + k)).card := by
    intro k
    induction k with
    | zero => simpa using hAN0_pos
    | succ k ih =>
      have hg := hA_grow (N0 + k) (by omega)
      calc
        5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ']
        _ ≤ 5 * (A (N0 + k)).card := Nat.mul_le_mul_left 5 ih
        _ ≤ (A (N0 + (k + 1))).card := by simpa [Nat.add_assoc] using hg
  have hS0_ind : ∀ k, 4 * L' * (S0 (N0 + k)).card ≤
      4 * L' * (S0 N0).card + (A (N0 + k)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let t := N0 + k
      have hstep : (S0 (t + 1)).card ≤ (S0 t).card + (S1 t).card + 9 * t * (R t).card := by
        convert S0_step_bound P hdiv t using 2
      have hS1t : 8 * L' * (S1 t).card ≤ (A t).card := by
        convert hN1 t (hN0_1.trans (by omega)) using 2
      have hRt : 72 * L' * (t + 1) * (R t).card ≤ (A t).card := by
        convert hN2 t (hN0_2.trans (by omega)) using 2
      have hg := hA_grow t (by omega)
      have h9R : 8 * L' * (9 * t * (R t).card) ≤ (A t).card := by
        have : 8 * L' * (9 * t * (R t).card) ≤ 72 * L' * (t + 1) * (R t).card := by nlinarith
        exact this.trans hRt
      have h4_inc : 4 * L' * ((S1 t).card + 9 * t * (R t).card) ≤ (A t).card := by nlinarith
      have h4_step : 4 * L' * (S0 (t + 1)).card ≤ 4 * L' * (S0 t).card + (A t).card := by
        have hmul := Nat.mul_le_mul_left (4 * L') hstep
        nlinarith
      change 4 * L' * (S0 t).card ≤ 4 * L' * (S0 N0).card + (A t).card at ih
      change 4 * L' * (S0 (t + 1)).card ≤ 4 * L' * (S0 N0).card + (A (t + 1)).card
      omega
  let K := 4 * L' * (S0 N0).card
  refine ⟨N0 + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N0 ≤ n by omega)
  have h5k : K ≤ 5 ^ k := (show K ≤ k by omega).trans (Nat.lt_pow_self (by decide : 1 < 5)).le
  have hAK : 4 * L' * (S0 N0).card ≤ (A (N0 + k)).card := h5k.trans (hA_pow k)
  have hind := hS0_ind k
  have hS1n : 8 * L' * (S1 (N0 + k)).card ≤ (A (N0 + k)).card := by
    convert hN1 (N0 + k) (hN0_1.trans (by omega)) using 2
  have hBn : (B (N0 + k)).card ≤ 9 * ((S0 (N0 + k)).card + (S1 (N0 + k)).card) := by
    convert B_le_nine_mul_S0_add_S1 P (N0 + k) using 2
  have h18L : 18 * L ≤ L' := le_max_left _ _
  have hgoal : L * (B (N0 + k)).card ≤ (A (N0 + k)).card := by
    have h1 : 2 * (L * (B (N0 + k)).card) ≤ L' * ((S0 (N0 + k)).card + (S1 (N0 + k)).card) := by
      have hm := Nat.mul_le_mul_left (2 * L) hBn
      have hmul : 2 * L * (9 * ((S0 (N0 + k)).card + (S1 (N0 + k)).card)) =
          18 * L * ((S0 (N0 + k)).card + (S1 (N0 + k)).card) := by ring
      have hmul2 : 2 * (L * (B (N0 + k)).card) = 2 * L * (B (N0 + k)).card := by ring
      have hle' := Nat.mul_le_mul_right ((S0 (N0 + k)).card + (S1 (N0 + k)).card) h18L
      omega
    have hS0_bound : 2 * (L' * (S0 (N0 + k)).card) ≤ (A (N0 + k)).card := by
      have : 4 * L' * (S0 (N0 + k)).card = 2 * (2 * (L' * (S0 (N0 + k)).card)) := by ring
      omega
    have hS1_bound : 2 * (L' * (S1 (N0 + k)).card) ≤ (A (N0 + k)).card := by
      have : 8 * L' * (S1 (N0 + k)).card = 4 * (2 * (L' * (S1 (N0 + k)).card)) := by ring
      omega
    have hdist : 2 * (L' * ((S0 (N0 + k)).card + (S1 (N0 + k)).card)) =
        2 * (L' * (S0 (N0 + k)).card) + 2 * (L' * (S1 (N0 + k)).card) := by ring
    omega
  convert hgoal using 2

end OMA.R_oeis_a301743_R1_H2_R2_H2_R2_H2_R1
