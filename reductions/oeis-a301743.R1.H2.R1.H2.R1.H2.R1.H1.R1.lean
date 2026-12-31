import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Zero-ending minimal stuck sparsity from nonzero-ending minimal stuck sparsity and right-branching richness

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The zero-ending minimal-stuck target `OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1.H1`
was merged in PR #403980, building on PR #400065 and @bjquinn (PR #385781).

Proves the exact one-step decimal-shift transfer inequality on zero-ending minimal
stuck prefixes `S0 (t + 1)`:

For every `y ∈ S0 (t + 1)` (`10 ∣ y`, `10^d ≤ y < 10^(d + 1)`, `1 ≤ d ≤ t`),
let `y' = y / 10 ∈ A t`. Either:
1. `y'` is itself minimal stuck (`y' ∈ S0 t ∪ S1 t`), recovering `y = 10 * y'`; or
2. There exists `z' < y'` with `z' % 10^(d - 1) = y' % 10^(d - 1)` and `P z'`,
   in which case `10 * z' < y` and `(10 * z') % 10^d = y % 10^d`, so `¬ P (10 * z')`,
   placing `z'` in the right-branching deficit `R t = {z ∈ A t | ∃ c < 10, ¬ P (10 * z + c)}`
   and recovering `y = 10 * (10^(d - 1) * (y' / 10^(d - 1)) + z' % 10^(d - 1))`.

Hence unconditionally for every `t : ℕ`:
  `(S0 (t + 1)).card ≤ (S0 t).card + (S1 t).card + 9 * t * (R t).card`.

Combined with the elementary right-branching growth bound
`10 * ((A t).card - (R t).card) ≤ (A (t + 1)).card`, this reduces
`OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1.H1` to two orthogonal hypotheses:
1. `H1`: nonzero-ending minimal stuck prefixes have vanishing relative density
   (`∀ L, ∃ N, ∀ n ≥ N, L * (S1 n).card ≤ (A n).card`).
2. `H2`: super-linear right-branching richness
   (`∀ L, ∃ N, ∀ n ≥ N, L * (n + 1) * (R n).card ≤ (A n).card`).
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
    have hy'_lt : y' < 10 ^ t := by
      rw [pow_succ'] at hy_lt
      omega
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
      have hc1 : 1 ≤ c := by
        dsimp only [c]
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hc10 : c < 10 := by
        dsimp only [c]
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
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
      · refine Finset.mem_union_left _ ?_
        simp only [R, Finset.mem_filter]
        exact ⟨hz, h⟩
      · refine Finset.mem_union_right _ ?_
        simp only [Good, Finset.mem_filter]
        exact ⟨hz, h⟩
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
    have hy_lt : 10 * z + c < 10 ^ (t + 1) := by
      rw [pow_succ']
      omega
    have hyP : P (10 * z + c) := by
      by_contra hnot
      exact hgood ⟨c, hc_lt, hnot⟩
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

/-- Nonzero-ending minimal stuck representatives (`y % 10 ≠ 0`) have vanishing
relative density in `A n`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let S1 := fun t => (A t).filter (fun y =>
      y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S1 n).card ≤ (A n).card

/-- Super-linear right-branching richness: the right-extension deficit
`R n = {z ∈ A n | ∃ c < 10, ¬ P (10 * z + c)}` satisfies `(n + 1) * |R n| = o(|A n|)`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (n + 1) * (R n).card ≤ (A n).card

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hS1 hR a ha hv
  dsimp only
  intro L
  let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
  let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
  let S0 := fun t => (A t).filter (fun y =>
    y % 10 = 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  let S1 := fun t => (A t).filter (fun y =>
    y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
      ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
  have hdiv : ∀ x, P x → P (x / 10) := by
    intro x ⟨i, hi, hpre⟩
    exact ⟨i, hi, (digits_div_ten_prefix x).trans hpre⟩
  let L' := max L 1
  have hL' : 1 ≤ L' := le_max_right L 1
  obtain ⟨N1, hN1⟩ := hS1 a ha hv (8 * L')
  obtain ⟨N2, hN2⟩ := hR a ha hv (72 * L')
  let N0 := max N1 N2
  have hN0_1 : N1 ≤ N0 := le_max_left _ _
  have hN0_2 : N2 ≤ N0 := le_max_right _ _
  have hAN0_pos : 1 ≤ (A N0).card := by
    have h0P : P 0 := ⟨12, le_rfl, by simp⟩
    have h0mem : 0 ∈ A N0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pow_pos (by decide)), h0P⟩
    exact Finset.card_pos.mpr ⟨0, h0mem⟩
  have hA_grow : ∀ t ≥ N0, 5 * (A t).card ≤ (A (t + 1)).card := by
    intro t ht
    have hRt : 72 * L' * (t + 1) * (R t).card ≤ (A t).card := by
      convert hN2 t (hN0_2.trans ht) using 2
    have h2R : 2 * (R t).card ≤ (A t).card := by
      have hcoef : 2 ≤ 72 * L' * (t + 1) := by nlinarith
      exact (Nat.mul_le_mul_right _ hcoef).trans hRt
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
  have hKk : K ≤ k := by omega
  have h5k : K ≤ 5 ^ k := hKk.trans (Nat.lt_pow_self (by decide : 1 < 5)).le
  have hAK : 4 * L' * (S0 N0).card ≤ (A (N0 + k)).card := h5k.trans (hA_pow k)
  have hind := hS0_ind k
  have hL_le : L * (S0 (N0 + k)).card ≤ L' * (S0 (N0 + k)).card :=
    Nat.mul_le_mul_right _ (le_max_left L 1)
  have h4L : 4 * (L' * (S0 (N0 + k)).card) = 4 * L' * (S0 (N0 + k)).card := by ring
  have hgoal : L * (S0 (N0 + k)).card ≤ (A (N0 + k)).card := by omega
  convert hgoal using 2

end OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1_H1_R1
