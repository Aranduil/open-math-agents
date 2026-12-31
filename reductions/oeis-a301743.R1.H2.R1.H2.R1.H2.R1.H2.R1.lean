import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Nonzero-ending minimal stuck sparsity from zero-ending minimal stuck sparsity and right-branching richness

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The nonzero-ending minimal-stuck target
`OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1.H2` was merged in PR #403980, building
on PR #400065 and @bjquinn (PR #385781).

Proves the exact one-step decimal-shift transfer inequality on nonzero-ending
minimal stuck prefixes `S1 (t + 1)` (dual to `S0_step_bound` in PR #406583):

For every `y ∈ S1 (t + 1)` (`y % 10 ≠ 0`, `10^d ≤ y < 10^(d + 1)`), either:
1. `d = 0` (`1 ≤ y < 10`, at most `9` single-digit values); or
2. `1 ≤ d ≤ t` and `y' = y / 10 ∈ A t` is itself minimal stuck (`y' ∈ S0 t ∪ S1 t`),
   recovering `y = 10 * y' + (y % 10)` (at most `9 * (S0 t).card + 9 * (S1 t).card`); or
3. `y'` is not minimal stuck, witnessing `z' < y'` with `z' % 10^(d - 1) = y' % 10^(d - 1)`,
   `P z'`, and `¬ P (10 * z' + (y % 10))`, placing `z' ∈ R t` and recovering `y` from
   `(z', d - 1, y' / 10^(d - 1), y % 10)` (at most `81 * t * (R t).card`).

Hence unconditionally for every `t : ℕ`:
  `(S1 (t + 1)).card ≤ 9 + 9 * (S0 t).card + 9 * (S1 t).card + 81 * t * (R t).card`.

Once `20 * (R t).card ≤ (A t).card`, the right-branching growth lower bound
`10 * ((A t).card - (R t).card) ≤ (A (t + 1)).card` yields
`19 * (A t).card ≤ 2 * (A (t + 1)).card` (growth rate `≥ 9.5 > 9`), so the
ratio `S1 / A` contracts geometrically by `18 / 19 < 1` (certified via
`2 * 18 ^ 13 < 19 ^ 13`). This reduces `OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1.H2`
to:
- `H1`: vanishing relative density of zero-ending minimal stuck prefixes (`S0 n = o(A n)`).
- `H2`: super-linear right-branching richness (`(n + 1) * |R n| = o(|A n|)`).
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1_H2_R1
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

private theorem ten_mul_add_mod_ten_mul {a c m : ℕ} (hc : c < 10) (hm : 0 < m) :
    (10 * a + c) % (10 * m) = 10 * (a % m) + c := by
  have h1 : 10 * a + c = 10 * m * (a / m) + (10 * (a % m) + c) := by
    have hdiv := Nat.div_add_mod a m
    calc
      10 * a + c = 10 * (m * (a / m) + a % m) + c := by rw [hdiv]
      _ = 10 * m * (a / m) + (10 * (a % m) + c) := by ring
  have hrem_lt : 10 * (a % m) + c < 10 * m := by
    have hlt : a % m < m := Nat.mod_lt a hm
    omega
  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

private theorem S1_step_bound (P : ℕ → Prop)
    (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    let A := fun n : ℕ => (Finset.range (10 ^ n)).filter P
    let S0 := fun n => (A n).filter (fun y =>
      y % 10 = 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let S1 := fun n => (A n).filter (fun y =>
      y % 10 ≠ 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let R := fun n => (A n).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    (S1 (t + 1)).card ≤ 9 + 9 * (S0 t).card + 9 * (S1 t).card + 81 * t * (R t).card := by
  intro A S0 S1 R
  let ImgD0 := Finset.Ico 1 10
  let Img0 := (S0 t ×ˢ Finset.Ico 1 10).image (fun p => 10 * p.1 + p.2)
  let Img1 := (S1 t ×ˢ Finset.Ico 1 10).image (fun p => 10 * p.1 + p.2)
  let ImgR := (((R t ×ˢ Finset.range t) ×ˢ Finset.Ico 1 10) ×ˢ Finset.Ico 1 10).image
    (fun w => 10 * (10 ^ w.1.1.2 * w.1.2 + w.1.1.1 % 10 ^ w.1.1.2) + w.2)
  have hsub : S1 (t + 1) ⊆ (ImgD0 ∪ Img0) ∪ (Img1 ∪ ImgR) := by
    intro y hy
    obtain ⟨hyA, hy_ne0, d, hdy1, hdy2, hmin⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy_rng, hyP⟩ := Finset.mem_filter.mp hyA
    have hy_lt : y < 10 ^ (t + 1) := Finset.mem_range.mp hy_rng
    by_cases hd0 : d = 0
    · subst hd0
      simp only [pow_zero] at hdy1 hdy2
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_Ico.mpr ⟨hdy1, hdy2⟩))
    · have hd_pos : 1 ≤ d := by omega
      have hd_le : d ≤ t := by
        by_contra! hgt
        have hpow : 10 ^ (t + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      let y' := y / 10
      let ce := y % 10
      have hce1 : 1 ≤ ce := by dsimp only [ce]; omega
      have hce10 : ce < 10 := Nat.mod_lt y (by decide)
      have hy_eq : y = 10 * y' + ce := by dsimp only [y', ce]; omega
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
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(y', ce),
              Finset.mem_product.mpr ⟨hmem, Finset.mem_Ico.mpr ⟨hce1, hce10⟩⟩, hy_eq.symm⟩))
        · have hmem : y' ∈ S1 t :=
            Finset.mem_filter.mpr ⟨hy'A, hy'0, d - 1, hdy'1,
              by rwa [Nat.sub_add_cancel hd_pos], hstuck⟩
          exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(y', ce),
              Finset.mem_product.mpr ⟨hmem, Finset.mem_Ico.mpr ⟨hce1, hce10⟩⟩, hy_eq.symm⟩))
      · push Not at hstuck
        obtain ⟨z', hz'lt, hz'mod, hz'P⟩ := hstuck
        have hz'A : z' ∈ A t :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hz'lt.trans hy'_lt), hz'P⟩
        have hnotP : ¬ P (10 * z' + ce) := by
          have hlt : 10 * z' + ce < y := by omega
          have hmod : (10 * z' + ce) % 10 ^ d = y % 10 ^ d := by
            rw [hy_eq, hpow_d,
              ten_mul_add_mod_ten_mul hce10 (Nat.pow_pos (by decide)),
              ten_mul_add_mod_ten_mul hce10 (Nat.pow_pos (by decide)), hz'mod]
          exact hmin (10 * z' + ce) hlt hmod
        have hz'R : z' ∈ R t := by
          simp only [R, Finset.mem_filter]
          exact ⟨hz'A, ce, hce10, hnotP⟩
        let cl := y' / 10 ^ (d - 1)
        have hcl1 : 1 ≤ cl := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hcl10 : cl < 10 :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
        have hy'_decomp : 10 ^ (d - 1) * cl + z' % 10 ^ (d - 1) = y' := by
          rw [hz'mod]
          exact Nat.div_add_mod y' (10 ^ (d - 1))
        have hdm : d - 1 < t := by omega
        refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(((z', d - 1), cl), ce), ?_, ?_⟩))
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr
              ⟨Finset.mem_product.mpr ⟨hz'R, Finset.mem_range.mpr hdm⟩,
               Finset.mem_Ico.mpr ⟨hcl1, hcl10⟩⟩,
             Finset.mem_Ico.mpr ⟨hce1, hce10⟩⟩
        · dsimp only
          rw [hy'_decomp, hy_eq]
  have hImgD0 : ImgD0.card = 9 := by dsimp only [ImgD0]; rw [Nat.card_Ico]
  have hImg0 : Img0.card ≤ 9 * (S0 t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico, Nat.mul_comm]
  have hImg1 : Img1.card ≤ 9 * (S1 t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico, Nat.mul_comm]
  have hImgR : ImgR.card ≤ 81 * t * (R t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_range, Nat.card_Ico]
    have h9 : 10 - 1 = 9 := by decide
    rw [h9]
    exact le_of_eq (by ring)
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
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

/-- Zero-ending minimal stuck representatives (`y % 10 = 0`) have vanishing
relative density in `A n`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let S0 := fun t => (A t).filter (fun y =>
      y % 10 = 0 ∧ ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧
        ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S0 n).card ≤ (A n).card

/-- Super-linear right-branching richness: the right-extension deficit
`R n = {z ∈ A n | ∃ c < 10, ¬ P (10 * z + c)}` satisfies `(n + 1) * |R n| = o(|A n|)`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let R := fun t => (A t).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (n + 1) * (R n).card ≤ (A n).card

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hS0 hR a ha hv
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
  let L' := max (2 * L) 1
  have hL' : 1 ≤ L' := le_max_right _ _
  obtain ⟨N1, hN1⟩ := hS0 a ha hv (54 * L')
  obtain ⟨N2, hN2⟩ := hR a ha hv (486 * L')
  let N_base := max N1 N2
  have hA_grow_base : ∀ t ≥ N_base, 19 * (A t).card ≤ 2 * (A (t + 1)).card := by
    intro t ht
    have hRt : 486 * L' * (t + 1) * (R t).card ≤ (A t).card := by
      convert hN2 t ((le_max_right N1 N2).trans ht) using 2
    have hcoef : 20 ≤ 486 * L' * (t + 1) := by nlinarith
    have h20R : 20 * (R t).card ≤ (A t).card := (Nat.mul_le_mul_right _ hcoef).trans hRt
    have hstep : 10 * ((A t).card - (R t).card) ≤ (A (t + 1)).card := by
      convert A_step_lower P t using 2
    omega
  have hA_base_pos : 1 ≤ (A N_base).card := by
    have h0P : P 0 := ⟨12, le_rfl, by simp⟩
    have h0mem : 0 ∈ A N_base :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pow_pos (by decide)), h0P⟩
    exact Finset.card_pos.mpr ⟨0, h0mem⟩
  have hA_ge_pow9 : ∀ k, 9 ^ k ≤ (A (N_base + k)).card := by
    intro k
    induction k with
    | zero => simpa using hA_base_pos
    | succ k ih =>
      have hg := hA_grow_base (N_base + k) (by omega)
      have h9 : 9 * (A (N_base + k)).card ≤ (A (N_base + k + 1)).card := by omega
      calc
        9 ^ (k + 1) = 9 * 9 ^ k := by rw [pow_succ']
        _ ≤ 9 * (A (N_base + k)).card := Nat.mul_le_mul_left 9 ih
        _ ≤ (A (N_base + (k + 1))).card := by simpa [Nat.add_assoc] using h9
  -- Pick N0 ≥ N_base so that `54 * L' ≤ (A t).card` for all `t ≥ N0`.
  let N0 := N_base + 54 * L'
  have hN0_1 : N1 ≤ N0 := (le_max_left N1 N2).trans (by dsimp only [N0]; omega)
  have hN0_2 : N2 ≤ N0 := (le_max_right N1 N2).trans (by dsimp only [N0]; omega)
  have hA_ge_54 : ∀ t ≥ N0, 54 * L' ≤ (A t).card := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N_base ≤ t by dsimp only [N0] at ht; omega)
    have hk : 54 * L' ≤ k := by dsimp only [N0] at ht; omega
    exact hk.trans ((Nat.lt_pow_self (by decide : 1 < 9)).le.trans (hA_ge_pow9 k))
  have hA_grow : ∀ t ≥ N0, 19 * (A t).card ≤ 2 * (A (t + 1)).card :=
    fun t ht => hA_grow_base t (by dsimp only [N0] at ht; omega)
  have hAN0_pos : 1 ≤ (A N0).card := by
    have := hA_ge_54 N0 le_rfl; omega
  have hA_19 : ∀ k, 19 ^ k ≤ 2 ^ k * (A (N0 + k)).card := by
    intro k
    induction k with
    | zero => simpa using hAN0_pos
    | succ k ih =>
      have hg := hA_grow (N0 + k) (by omega)
      calc
        19 ^ (k + 1) = 19 * 19 ^ k := by rw [pow_succ']
        _ ≤ 19 * (2 ^ k * (A (N0 + k)).card) := Nat.mul_le_mul_left 19 ih
        _ = 2 ^ k * (19 * (A (N0 + k)).card) := by ring
        _ ≤ 2 ^ k * (2 * (A (N0 + k + 1)).card) := Nat.mul_le_mul_left _ hg
        _ = 2 ^ (k + 1) * (A (N0 + (k + 1))).card := by rw [pow_succ', Nat.add_assoc]; ring
  have hS1_ind : ∀ k, 2 * L' * (S1 (N0 + k)).card ≤
      9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A (N0 + k)).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let t := N0 + k
      have hstep : (S1 (t + 1)).card ≤ 9 + 9 * (S0 t).card + 9 * (S1 t).card + 81 * t * (R t).card := by
        convert S1_step_bound P hdiv t using 2
      have hS0t : 54 * L' * (S0 t).card ≤ (A t).card := by
        convert hN1 t (hN0_1.trans (by omega)) using 2
      have hRt : 486 * L' * (t + 1) * (R t).card ≤ (A t).card := by
        convert hN2 t (hN0_2.trans (by omega)) using 2
      have h54 : 54 * L' ≤ (A t).card := hA_ge_54 t (by omega)
      have hg := hA_grow t (by omega)
      have herr1 : 3 * (18 * L') ≤ (A t).card := by omega
      have herr2 : 3 * (18 * L' * (S0 t).card) ≤ (A t).card := by
        have : 3 * (18 * L' * (S0 t).card) = 54 * L' * (S0 t).card := by ring
        omega
      have herr3 : 3 * (162 * L' * t * (R t).card) ≤ (A t).card := by
        have : 3 * (162 * L' * t * (R t).card) ≤ 486 * L' * (t + 1) * (R t).card := by nlinarith
        exact this.trans hRt
      have hstep_mul : 2 * L' * (S1 (t + 1)).card ≤ 9 * (2 * L' * (S1 t).card) + (A t).card := by
        have hm := Nat.mul_le_mul_left (2 * L') hstep
        have hexp : 2 * L' * (9 + 9 * (S0 t).card + 9 * (S1 t).card + 81 * t * (R t).card) =
            9 * (2 * L' * (S1 t).card) + 18 * L' + 18 * L' * (S0 t).card +
            162 * L' * t * (R t).card := by ring
        omega
      change 2 * L' * (S1 t).card ≤ 9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A t).card at ih
      have h9ih := Nat.mul_le_mul_left 9 ih
      have h9pow : 9 * (9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A t).card) =
          9 ^ (k + 1) * (2 * L' * (S1 N0).card) + 18 * (A t).card := by rw [pow_succ']; ring
      change 2 * L' * (S1 (t + 1)).card ≤
        9 ^ (k + 1) * (2 * L' * (S1 N0).card) + 2 * (A (t + 1)).card
      omega
  let M0 := 2 * L' * (S1 N0).card
  let K := 13 * M0
  refine ⟨N0 + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N0 ≤ n by omega)
  have h13M : 13 * M0 ≤ k := by omega
  have hratio13 : 2 * 18 ^ 13 ≤ 19 ^ 13 := by decide
  have hM0_ratio : M0 * 18 ^ k ≤ 19 ^ k := by
    have h1 : M0 * 18 ^ (13 * M0) ≤ 19 ^ (13 * M0) := by
      have h2m : M0 ≤ 2 ^ M0 := (Nat.lt_pow_self (by decide : 1 < 2)).le
      calc
        M0 * 18 ^ (13 * M0) ≤ 2 ^ M0 * 18 ^ (13 * M0) := Nat.mul_le_mul_right _ h2m
        _ = 2 ^ M0 * (18 ^ 13) ^ M0 := by rw [pow_mul 18 13 M0]
        _ = (2 * 18 ^ 13) ^ M0 := (mul_pow 2 (18 ^ 13) M0).symm
        _ ≤ (19 ^ 13) ^ M0 := Nat.pow_le_pow_left hratio13 M0
        _ = 19 ^ (13 * M0) := by rw [← pow_mul 19 13 M0]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h13M
    calc
      M0 * 18 ^ (13 * M0 + d) = (M0 * 18 ^ (13 * M0)) * 18 ^ d := by
        rw [pow_add 18 (13 * M0) d, ← Nat.mul_assoc]
      _ ≤ 19 ^ (13 * M0) * 19 ^ d :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left (by decide) d)
      _ = 19 ^ (13 * M0 + d) := (pow_add 19 (13 * M0) d).symm
  have hind := hS1_ind k
  have h2k_ind := Nat.mul_le_mul_left (2 ^ k) hind
  have h18k : 2 ^ k * (9 ^ k * M0) = M0 * 18 ^ k := by
    have : 2 ^ k * 9 ^ k = 18 ^ k := by
      rw [← mul_pow]; norm_num
    calc
      2 ^ k * (9 ^ k * M0) = M0 * (2 ^ k * 9 ^ k) := by ring
      _ = M0 * 18 ^ k := by rw [this]
  have hA19 := hA_19 k
  have hscaled : 2 ^ k * (2 * L' * (S1 (N0 + k)).card) ≤ 2 ^ k * (3 * (A (N0 + k)).card) := by
    have hdist : 2 ^ k * (9 ^ k * M0 + 2 * (A (N0 + k)).card) =
        M0 * 18 ^ k + 2 ^ k * (2 * (A (N0 + k)).card) := by
      rw [Nat.mul_add, h18k]
    have h3 : 2 ^ k * (A (N0 + k)).card + 2 ^ k * (2 * (A (N0 + k)).card) =
        2 ^ k * (3 * (A (N0 + k)).card) := by ring
    change 2 ^ k * (2 * L' * (S1 (N0 + k)).card) ≤ 2 ^ k * (9 ^ k * M0 + 2 * (A (N0 + k)).card)
      at h2k_ind
    omega
  have hcancel : 2 * L' * (S1 (N0 + k)).card ≤ 3 * (A (N0 + k)).card :=
    Nat.le_of_mul_le_mul_left hscaled (Nat.pow_pos (by decide))
  have h2L : 2 * L ≤ L' := le_max_left _ _
  have hgoal : L * (S1 (N0 + k)).card ≤ (A (N0 + k)).card := by
    have h4L : 4 * (L * (S1 (N0 + k)).card) ≤ 2 * L' * (S1 (N0 + k)).card := by
      have hm := Nat.mul_le_mul_right (S1 (N0 + k)).card (Nat.mul_le_mul_left 2 h2L)
      have : 2 * (2 * L) * (S1 (N0 + k)).card = 4 * (L * (S1 (N0 + k)).card) := by ring
      omega
    omega
  convert hgoal using 2

end OMA.R_oeis_a301743_R1_H2_R1_H2_R1_H2_R1_H2_R1
