import OMAReductions.R_oeis_a301743_R1_H2_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# A301743. Direct suffix exposure from zero-ending minimal stuck sparsity and weighted right-branching richness

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The queue law and suffix exposure target `oeis-a301743.R1.H2.R2.H2` are from
@bjquinn (PR #385781); the leading-block window argument follows PR #400065 and
PR #404081.

Directly reduces the open suffix-exposure leaf `oeis-a301743.R1.H2.R2.H2`
(`https://lefttosolve.com/p/oeis-a301743.R1.H2.R2.H2`) to just TWO purely
combinatorial post-seed prefix-tree hypotheses — eliminating growth windows,
`FullGrowth`, `S1`, and failed-shift density `B` simultaneously:

* `H1` (Zero-ending minimal stuck sparsity `S0 = o(A)`):
  `∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S0 n).card ≤ (A n).card`.
* `H2` (Weighted right-branching richness `(n + 1) * R = o(A)`):
  `∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (n + 1) * (R n).card ≤ (A n).card`.

Neither hypothesis implies the other (`P x` = "all digits nonzero" satisfies `S0 = ∅`
while `R = A`; `P x` = "`x = 0` or leading digit `9`" satisfies `|R n| = 1` while
`|S0 n| ≈ |A n| / 10`), and both hold trivially (`S0 = R = ∅`) if A301743 is a permutation.

Proof outline:
1. From `H2` alone (`R = o(A)`), the one-step right-branching lower sandwich
   `10 * |A t| ≤ |A (t + 1)| + 10 * |R t|` and Bernoulli's inequality yield growth windows
   `2 * (10 ^ k * |A n|) < 2 * |A (n + k)| + |A n|` for every `k > 0` and all large `n`.
2. From `H1` and `H2`, the exact dual decimal-shift inequality
   `|S1 (t + 1)| ≤ 9 + 9 * |S0 t| + 9 * |S1 t| + 81 * t * |R t|` contracts `|S1| / |A|`
   geometrically by `18 / 19 < 1` (`2 * 18 ^ 13 ≤ 19 ^ 13`), giving `S1 = o(A)`,
   whence `B ≤ 9 * (S0 + S1) = o(A)`.
3. Feeding both into `leading_block` realizes every finite decimal word `e :: u` (`e ≠ 0`)
   as a prefix of some post-seed term `D (a j)`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R3

open OMA.S_oeis_a301743
open scoped Classical

private theorem card_filter_add_not (S : Finset ℕ) (Q : ℕ → Prop) :
    (S.filter Q).card + (S.filter (fun x => ¬ Q x)).card = S.card := by
  have hdisj : Disjoint (S.filter Q) (S.filter (fun x => ¬ Q x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S.filter Q ∪ S.filter (fun x => ¬ Q x) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem binom_lower (A k : ℕ) (hA : 1 ≤ A) :
    A ^ k ≤ (A - 1) ^ k + k * A ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ m =>
      have h1 : A * A ^ (m + 1) ≤ A * ((A - 1) ^ (m + 1) + (m + 1) * A ^ m) :=
        Nat.mul_le_mul_left A (by simpa using ih)
      have hAeq : A = (A - 1) + 1 := by omega
      have h2 : A * (A - 1) ^ (m + 1) = (A - 1) ^ (m + 2) + (A - 1) ^ (m + 1) := by
        conv_lhs => arg 1; rw [hAeq]
        rw [Nat.add_mul, one_mul, ← pow_succ']
      have h3 : (A - 1) ^ (m + 1) ≤ A ^ (m + 1) := Nat.pow_le_pow_left (Nat.sub_le A 1) _
      have h4 : A * ((m + 1) * A ^ m) = (m + 1) * A ^ (m + 1) := by
        rw [pow_succ']; ring
      have h5 : A ^ (m + 2) = A * A ^ (m + 1) := pow_succ' A (m + 1)
      have h6 : (m + 2) * A ^ (m + 1) = A ^ (m + 1) + (m + 1) * A ^ (m + 1) := by ring
      rw [Nat.mul_add, h2, h4] at h1
      change A ^ (m + 2) ≤ (A - 1) ^ (m + 2) + (m + 2) * A ^ (m + 1)
      omega

private theorem A_succ_add_ten_R_ge (P : ℕ → Prop) (t : ℕ) :
    let A := fun s => (Finset.range (10 ^ s)).filter P
    let R := fun s => (A s).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    10 * (A t).card ≤ (A (t + 1)).card + 10 * (R t).card := by
  intro A R
  let Good := (A t).filter (fun z => ¬ ∃ c < 10, ¬ P (10 * z + c))
  have hsplit : (R t).card + Good.card = (A t).card := by
    have h := card_filter_add_not (A t) (fun z => ∃ c < 10, ¬ P (10 * z + c))
    dsimp only [R, Good]
    convert h using 2
  let Img := (Good ×ˢ Finset.range 10).image (fun p => 10 * p.1 + p.2)
  have hsub : Img ⊆ A (t + 1) := by
    intro y hy
    obtain ⟨⟨z, c⟩, hzc, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzG, hc10⟩ := Finset.mem_product.mp hzc
    simp only [Good, A, Finset.mem_filter, Finset.mem_range] at hzG
    have hc_lt : c < 10 := Finset.mem_range.mp hc10
    have hy_lt : 10 * z + c < 10 ^ (t + 1) := by rw [pow_succ']; omega
    have hyP : P (10 * z + c) := by
      by_contra hnot
      exact hzG.2 ⟨c, hc_lt, hnot⟩
    simp only [A, Finset.mem_filter, Finset.mem_range]
    exact ⟨hy_lt, hyP⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 10 * p.1 + p.2) ↑(Good ×ˢ Finset.range 10) := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    have hc1 : p1.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp1)).2
    have hc2 : p2.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp2)).2
    exact Prod.ext (by omega) (by omega)
  have hcard : 10 * Good.card ≤ (A (t + 1)).card := by
    have himg : Img.card = 10 * Good.card := by
      dsimp only [Img]
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Nat.mul_comm]
    rw [← himg]
    exact Finset.card_le_card hsub
  omega

private theorem R_vanishing_implies_growth_windows (P : ℕ → Prop) (h0 : P 0) :
    let A := fun s => (Finset.range (10 ^ s)).filter P
    let R := fun s => (A s).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    (∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (n + 1) * (R n).card ≤ (A n).card) →
    ∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10 ^ k * (A n).card) < 2 * (A (n + k)).card + (A n).card := by
  intro A R hR k hk N
  let L := 4 * k * 10 ^ k
  have h10k_ge : 10 ≤ 10 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hL_ge : 40 ≤ L := by dsimp only [L]; nlinarith
  obtain ⟨N0, hN0⟩ := hR L
  let n := max N N0
  refine ⟨n, le_max_left N N0, ?_⟩
  have hAn_pos : 1 ≤ (A n).card := by
    have hmem : 0 ∈ A n := by
      simp only [A, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.pow_pos (by decide), h0⟩
    exact Finset.card_pos.mpr ⟨0, hmem⟩
  have hstep : ∀ t ≥ n, 10 * (L - 1) * (A t).card ≤ L * (A (t + 1)).card := by
    intro t ht
    have hRt := hN0 t ((le_max_right N N0).trans ht)
    have hLR : L * (R t).card ≤ (A t).card := by
      have : L * (R t).card ≤ L * (t + 1) * (R t).card := by
        have h1 : L ≤ L * (t + 1) := Nat.le_mul_of_pos_right L (by omega)
        exact Nat.mul_le_mul_right _ h1
      exact this.trans hRt
    have hsand := A_succ_add_ten_R_ge P t
    change 10 * (A t).card ≤ (A (t + 1)).card + 10 * (R t).card at hsand
    have hmul := Nat.mul_le_mul_left L hsand
    have h10L : L * (10 * (A t).card) = 10 * (L - 1) * (A t).card + 10 * (A t).card := by
      have hLeq : (L - 1) + 1 = L := by omega
      calc
        L * (10 * (A t).card) = 10 * ((L - 1) + 1) * (A t).card := by rw [hLeq]; ring
        _ = 10 * (L - 1) * (A t).card + 10 * (A t).card := by ring
    have h10R : L * (10 * (R t).card) = 10 * (L * (R t).card) := by ring
    rw [Nat.mul_add, h10L, h10R] at hmul
    omega
  have hiter : ∀ j, 10 ^ j * (L - 1) ^ j * (A n).card ≤ L ^ j * (A (n + j)).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep (n + j) (by omega)
      calc
        10 ^ (j + 1) * (L - 1) ^ (j + 1) * (A n).card
            = (10 * (L - 1)) * (10 ^ j * (L - 1) ^ j * (A n).card) := by
              rw [pow_succ', pow_succ']; ring
        _ ≤ (10 * (L - 1)) * (L ^ j * (A (n + j)).card) := Nat.mul_le_mul_left _ ih
        _ = L ^ j * (10 * (L - 1) * (A (n + j)).card) := by ring
        _ ≤ L ^ j * (L * (A (n + j + 1)).card) := Nat.mul_le_mul_left _ hs
        _ = L ^ (j + 1) * (A (n + (j + 1))).card := by
              rw [pow_succ', Nat.add_assoc]; ring
  have hk_iter := hiter k
  have hbl := binom_lower L k (by omega)
  have hLk_pos : 1 ≤ L ^ k := Nat.one_le_pow k L (by omega)
  have hhalf : 2 * (2 * k * 10 ^ k * L ^ (k - 1)) = L ^ k := by
    calc
      2 * (2 * k * 10 ^ k * L ^ (k - 1)) = L * L ^ (k - 1) := by dsimp only [L]; ring
      _ = L ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hstrict : 2 * 10 ^ k * L ^ k < 2 * 10 ^ k * (L - 1) ^ k + L ^ k := by
    have hmul := Nat.mul_le_mul_left (2 * 10 ^ k) hbl
    have hdist : 2 * 10 ^ k * ((L - 1) ^ k + k * L ^ (k - 1)) =
        2 * 10 ^ k * (L - 1) ^ k + 2 * k * 10 ^ k * L ^ (k - 1) := by ring
    rw [hdist] at hmul
    omega
  have hscaled : L ^ k * (2 * (10 ^ k * (A n).card)) <
      L ^ k * (2 * (A (n + k)).card + (A n).card) := by
    have h1 : (2 * 10 ^ k * L ^ k) * (A n).card <
        (2 * 10 ^ k * (L - 1) ^ k + L ^ k) * (A n).card :=
      Nat.mul_lt_mul_of_pos_right hstrict hAn_pos
    have hLhs : (2 * 10 ^ k * L ^ k) * (A n).card = L ^ k * (2 * (10 ^ k * (A n).card)) := by ring
    have hRhs : (2 * 10 ^ k * (L - 1) ^ k + L ^ k) * (A n).card =
        2 * (10 ^ k * (L - 1) ^ k * (A n).card) + L ^ k * (A n).card := by ring
    have hEnd : L ^ k * (2 * (A (n + k)).card + (A n).card) =
        2 * (L ^ k * (A (n + k)).card) + L ^ k * (A n).card := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hscaled

private theorem S1_step_bound (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (t : ℕ) :
    let A := fun s => (Finset.range (10 ^ s)).filter P
    let S0 := fun s => (A s).filter (fun y => y % 10 = 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let S1 := fun s => (A s).filter (fun y => y % 10 ≠ 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let R := fun s => (A s).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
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
      let r := y % 10
      have hr1 : 1 ≤ r := by dsimp only [r]; omega
      have hr10 : r < 10 := Nat.mod_lt y (by decide)
      have hy_eq : y = 10 * y' + r := by dsimp only [y', r]; omega
      have hy'_lt : y' < 10 ^ t := by rw [pow_succ'] at hy_lt; omega
      have hy'P : P y' := hdiv y hyP
      have hpow_d : 10 ^ d = 10 * 10 ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd_pos]
      have hpow_d1 : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ']
      have hdy'1 : 10 ^ (d - 1) ≤ y' := by rw [hpow_d] at hdy1; omega
      have hdy'2 : y' < 10 ^ d := by rw [hpow_d1] at hdy2; omega
      by_cases hstuck : ∀ z' < y', z' % 10 ^ (d - 1) = y' % 10 ^ (d - 1) → ¬ P z'
      · have hy'A : y' ∈ A t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy'_lt, hy'P⟩
        have hy'St : ∃ d', 10 ^ d' ≤ y' ∧ y' < 10 ^ (d' + 1) ∧
            ∀ z' < y', z' % 10 ^ d' = y' % 10 ^ d' → ¬ P z' :=
          ⟨d - 1, hdy'1, by rwa [Nat.sub_add_cancel hd_pos], hstuck⟩
        by_cases hy'0 : y' % 10 = 0
        · have hmem : y' ∈ S0 t := Finset.mem_filter.mpr ⟨hy'A, hy'0, hy'St⟩
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(y', r), ?_, hy_eq.symm⟩))
          exact Finset.mem_product.mpr ⟨hmem, Finset.mem_Ico.mpr ⟨hr1, hr10⟩⟩
        · have hmem : y' ∈ S1 t := Finset.mem_filter.mpr ⟨hy'A, hy'0, hy'St⟩
          refine Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(y', r), ?_, hy_eq.symm⟩))
          exact Finset.mem_product.mpr ⟨hmem, Finset.mem_Ico.mpr ⟨hr1, hr10⟩⟩
      · push Not at hstuck
        obtain ⟨z', hz'lt, hz'mod, hz'P⟩ := hstuck
        have hnotP : ¬ P (10 * z' + r) := by
          have hlt : 10 * z' + r < y := by omega
          have hmod : (10 * z' + r) % 10 ^ d = y % 10 ^ d := by
            have hz_rem : 10 * (z' % 10 ^ (d - 1)) + r < 10 ^ d := by
              have := Nat.mod_lt z' (show 0 < 10 ^ (d - 1) by positivity)
              rw [hpow_d]; omega
            have hy_rem : 10 * (y' % 10 ^ (d - 1)) + r < 10 ^ d := by
              have := Nat.mod_lt y' (show 0 < 10 ^ (d - 1) by positivity)
              rw [hpow_d]; omega
            have h1 : (10 * z' + r) % 10 ^ d = 10 * (z' % 10 ^ (d - 1)) + r := by
              have heq : 10 * z' + r =
                  10 ^ d * (z' / 10 ^ (d - 1)) + (10 * (z' % 10 ^ (d - 1)) + r) := by
                have hdiv_z := Nat.div_add_mod z' (10 ^ (d - 1))
                rw [hpow_d]; linarith
              rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hz_rem]
            have h2 : y % 10 ^ d = 10 * (y' % 10 ^ (d - 1)) + r := by
              have heq : y =
                  10 ^ d * (y' / 10 ^ (d - 1)) + (10 * (y' % 10 ^ (d - 1)) + r) := by
                have hdiv_y := Nat.div_add_mod y' (10 ^ (d - 1))
                rw [hy_eq, hpow_d]; linarith
              rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hy_rem]
            rw [h1, h2, hz'mod]
          exact hmin (10 * z' + r) hlt hmod
        have hz'R : z' ∈ R t := by
          simp only [R, A, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨hz'lt.trans hy'_lt, hz'P⟩, ⟨r, hr10, hnotP⟩⟩
        let c := y' / 10 ^ (d - 1)
        have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hc10 : c < 10 :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow_d]; exact hdy'2)
        have hrec : 10 * (10 ^ (d - 1) * c + z' % 10 ^ (d - 1)) + r = y := by
          have hdm : 10 ^ (d - 1) * c + y' % 10 ^ (d - 1) = y' := Nat.div_add_mod y' (10 ^ (d - 1))
          rw [hz'mod, hdm, ← hy_eq]
        refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(((z', d - 1), c), r), ?_, hrec⟩))
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨hz'R, Finset.mem_range.mpr (show d - 1 < t by omega)⟩,
          Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩,
          Finset.mem_Ico.mpr ⟨hr1, hr10⟩⟩
  have hImgD0 : ImgD0.card = 9 := by simp [ImgD0]
  have hImg0 : Img0.card ≤ 9 * (S0 t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; omega
  have hImg1 : Img1.card ≤ 9 * (S1 t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; omega
  have hImgR : ImgR.card ≤ 81 * t * (R t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_range, Nat.card_Ico]
    have hmul : (R t).card * t * (10 - 1) * (10 - 1) = 81 * t * (R t).card := by ring
    omega
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hu1 := Finset.card_union_le ImgD0 Img0
  have hu2 := Finset.card_union_le Img1 ImgR
  omega

private theorem B_le_nine_mul_S0_add_S1 (P : ℕ → Prop) (n : ℕ) :
    let A := fun s => (Finset.range (10 ^ s)).filter P
    let B := fun s => (A s).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    let S0 := fun s => (A s).filter (fun y => y % 10 = 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let S1 := fun s => (A s).filter (fun y => y % 10 ≠ 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    (B n).card ≤ 9 * ((S0 n).card + (S1 n).card) := by
  intro A B S0 S1
  let St := S0 n ∪ S1 n
  let Img := (St ×ˢ Finset.Ico 1 10).image
    (fun p => 10 ^ (Nat.log 10 p.1) * p.2 + p.1 % 10 ^ (Nat.log 10 p.1))
  have hsub : B n ⊆ Img := by
    intro x hx
    obtain ⟨hxA, d, hxd, hnot⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx_rng, hxP⟩ := Finset.mem_filter.mp hxA
    have hx_lt : x < 10 ^ n := Finset.mem_range.mp hx_rng
    have hx_ge : 10 ^ d ≤ x := by
      by_contra! hlt
      rw [Nat.mod_eq_of_lt hlt] at hnot
      exact hnot hxP
    have hex : ∃ y, P y ∧ y % 10 ^ d = x % 10 ^ d := ⟨x, hxP, rfl⟩
    let y := Nat.find hex
    have hy_spec : P y ∧ y % 10 ^ d = x % 10 ^ d := Nat.find_spec hex
    have hy_le : y ≤ x := Nat.find_min' hex ⟨hxP, rfl⟩
    have hy_lt : y < 10 ^ n := hy_le.trans_lt hx_lt
    have hy_ge : 10 ^ d ≤ y := by
      by_contra! hlt
      have heq : y = x % 10 ^ d := by rw [← Nat.mod_eq_of_lt hlt, hy_spec.2]
      exact hnot (heq ▸ hy_spec.1)
    have hy_d1 : y < 10 ^ (d + 1) := hy_le.trans_lt hxd
    have hy_min : ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z := by
      intro z hz hmod hzP
      exact Nat.find_min hex hz ⟨hzP, hmod.trans hy_spec.2⟩
    have hy_log : Nat.log 10 y = d := by
      have h1 : d ≤ Nat.log 10 y := Nat.le_log_of_pow_le (by decide) hy_ge
      have h2 : Nat.log 10 y < d + 1 := Nat.log_lt_of_lt_pow (by omega) hy_d1
      omega
    have hySt : y ∈ St := by
      have hyA : y ∈ A n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hy_spec.1⟩
      have hyS : ∃ d', 10 ^ d' ≤ y ∧ y < 10 ^ (d' + 1) ∧
          ∀ z < y, z % 10 ^ d' = y % 10 ^ d' → ¬ P z := ⟨d, hy_ge, hy_d1, hy_min⟩
      by_cases hy0 : y % 10 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyA, hy0, hyS⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyA, hy0, hyS⟩)
    let c := x / 10 ^ d
    have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hc10 : c < 10 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← pow_succ']; exact hxd)
    refine Finset.mem_image.mpr ⟨(y, c), Finset.mem_product.mpr ⟨hySt, Finset.mem_Ico.mpr ⟨hc1, hc10⟩⟩, ?_⟩
    rw [hy_log, hy_spec.2]
    exact Nat.div_add_mod x (10 ^ d)
  have hImg : Img.card ≤ 9 * St.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Nat.card_Ico]; omega
  have hSt : St.card ≤ (S0 n).card + (S1 n).card := Finset.card_union_le _ _
  have hB := (Finset.card_le_card hsub).trans hImg
  omega

private theorem S0_and_R_vanishing_implies_B_vanishing (P : ℕ → Prop)
    (h0 : P 0) (hdiv : ∀ x, P x → P (x / 10)) :
    let A := fun s => (Finset.range (10 ^ s)).filter P
    let B := fun s => (A s).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    let S0 := fun s => (A s).filter (fun y => y % 10 = 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    let R := fun s => (A s).filter (fun z => ∃ c < 10, ¬ P (10 * z + c))
    (∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S0 n).card ≤ (A n).card) →
    (∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (n + 1) * (R n).card ≤ (A n).card) →
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (B n).card ≤ (A n).card := by
  intro A B S0 R hS0 hR
  let S1 := fun s => (A s).filter (fun y => y % 10 ≠ 0 ∧
    ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
  have hS1 : ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S1 n).card ≤ (A n).card := by
    intro L
    let L' := max (2 * L) 1
    have hL' : 1 ≤ L' := le_max_right (2 * L) 1
    obtain ⟨N1, hN1⟩ := hS0 (54 * L')
    obtain ⟨N2, hN2⟩ := hR (486 * L')
    let N_base := max N1 N2
    have hA_grow_base : ∀ t ≥ N_base, 19 * (A t).card ≤ 2 * (A (t + 1)).card := by
      intro t ht
      have hRt := hN2 t ((le_max_right N1 N2).trans ht)
      have hcoef : 20 ≤ 486 * L' * (t + 1) := by nlinarith
      have h20R : 20 * (R t).card ≤ (A t).card := (Nat.mul_le_mul_right _ hcoef).trans hRt
      have hsand := A_succ_add_ten_R_ge P t
      change 10 * (A t).card ≤ (A (t + 1)).card + 10 * (R t).card at hsand
      omega
    have hA_base_pos : 1 ≤ (A N_base).card := by
      have hmem : 0 ∈ A N_base := by
        simp only [A, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.pow_pos (by decide), h0⟩
      exact Finset.card_pos.mpr ⟨0, hmem⟩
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
    let N0 := N_base + 54 * L'
    have hA_ge_54 : ∀ t ≥ N0, 54 * L' ≤ (A t).card := by
      intro t ht
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N_base ≤ t by omega)
      have hm : 54 * L' ≤ m := by omega
      have hpow : 54 * L' ≤ 9 ^ m := hm.trans (Nat.lt_pow_self (by decide : 1 < 9)).le
      exact hpow.trans (hA_ge_pow9 m)
    have hA_grow : ∀ t ≥ N0, 19 * (A t).card ≤ 2 * (A (t + 1)).card :=
      fun t ht => hA_grow_base t (by omega)
    have hAN0_pos : 1 ≤ (A N0).card := by have := hA_ge_54 N0 le_rfl; omega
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
          _ ≤ 2 ^ k * (2 * (A (N0 + k + 1)).card) := Nat.mul_le_mul_left (2 ^ k) hg
          _ = 2 ^ (k + 1) * (A (N0 + (k + 1))).card := by rw [pow_succ', Nat.add_assoc]; ring
    have hS1_ind : ∀ k, 2 * L' * (S1 (N0 + k)).card ≤
        9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A (N0 + k)).card := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        let t := N0 + k
        have hstep := S1_step_bound P hdiv t
        change (S1 (t + 1)).card ≤ 9 + 9 * (S0 t).card + 9 * (S1 t).card + 81 * t * (R t).card at hstep
        have hS0t := hN1 t (by dsimp only [t, N0, N_base]; omega)
        have hRt := hN2 t (by dsimp only [t, N0, N_base]; omega)
        have hg := hA_grow t (by omega)
        have h54t := hA_ge_54 t (by omega)
        have h9_le : 3 * (2 * L' * 9) ≤ (A t).card := by omega
        have hS0_le : 3 * (2 * L' * (9 * (S0 t).card)) ≤ (A t).card := by
          have heq : 3 * (2 * L' * (9 * (S0 t).card)) = 54 * L' * (S0 t).card := by ring
          omega
        have hR_le : 3 * (2 * L' * (81 * t * (R t).card)) ≤ (A t).card := by
          have htm : 3 * (2 * L' * (81 * t * (R t).card)) ≤
              486 * L' * (t + 1) * (R t).card := by
            have heq : 3 * (2 * L' * (81 * t * (R t).card)) = 486 * L' * t * (R t).card := by ring
            rw [heq]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ t))
          exact htm.trans hRt
        have hcomb : 2 * L' * (9 + 9 * (S0 t).card + 81 * t * (R t).card) ≤ (A t).card := by
          have hcd : 2 * L' * (9 + 9 * (S0 t).card + 81 * t * (R t).card) =
              2 * L' * 9 + 2 * L' * (9 * (S0 t).card) + 2 * L' * (81 * t * (R t).card) := by ring
          omega
        have hmul := Nat.mul_le_mul_left (2 * L') hstep
        have h9ih := Nat.mul_le_mul_left 9 ih
        change 9 * (2 * L' * (S1 t).card) ≤
          9 * (9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A t).card) at h9ih
        have hpow9 : 9 * (9 ^ k * (2 * L' * (S1 N0).card)) =
            9 ^ (k + 1) * (2 * L' * (S1 N0).card) := by rw [pow_succ']; ring
        have h9ih_dist : 9 * (9 ^ k * (2 * L' * (S1 N0).card) + 2 * (A t).card) =
            9 ^ (k + 1) * (2 * L' * (S1 N0).card) + 18 * (A t).card := by
          rw [Nat.mul_add, hpow9]; ring
        have h19 : 19 * (A t).card ≤ 2 * (A (t + 1)).card := hg
        have heq_t : N0 + (k + 1) = t + 1 := by omega
        rw [heq_t]
        have hdist : 2 * L' * (9 + 9 * (S0 t).card + 9 * (S1 t).card + 81 * t * (R t).card) =
            9 * (2 * L' * (S1 t).card) +
            2 * L' * (9 + 9 * (S0 t).card + 81 * t * (R t).card) := by ring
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
      have : 2 ^ k * 9 ^ k = 18 ^ k := by rw [← mul_pow]; norm_num
      calc
        2 ^ k * (9 ^ k * M0) = M0 * (2 ^ k * 9 ^ k) := by ring
        _ = M0 * 18 ^ k := by rw [this]
    have hA19 := hA_19 k
    have hscaled : 2 ^ k * (2 * L' * (S1 (N0 + k)).card) ≤ 2 ^ k * (3 * (A (N0 + k)).card) := by
      have hdist : 2 ^ k * (9 ^ k * M0 + 2 * (A (N0 + k)).card) =
          M0 * 18 ^ k + 2 ^ k * (2 * (A (N0 + k)).card) := by rw [Nat.mul_add, h18k]
      have h3 : 2 ^ k * (A (N0 + k)).card + 2 ^ k * (2 * (A (N0 + k)).card) =
          2 ^ k * (3 * (A (N0 + k)).card) := by ring
      change 2 ^ k * (2 * L' * (S1 (N0 + k)).card) ≤
        2 ^ k * (9 ^ k * M0 + 2 * (A (N0 + k)).card) at h2k_ind
      omega
    have hcancel : 2 * L' * (S1 (N0 + k)).card ≤ 3 * (A (N0 + k)).card :=
      Nat.le_of_mul_le_mul_left hscaled (by positivity)
    have h2L : 2 * L ≤ L' := le_max_left (2 * L) 1
    have h4L : 4 * L * (S1 (N0 + k)).card ≤ 2 * L' * (S1 (N0 + k)).card := by
      have : 4 * L ≤ 2 * L' := by omega
      exact Nat.mul_le_mul_right _ this
    have h4L_eq : 4 * (L * (S1 (N0 + k)).card) = 4 * L * (S1 (N0 + k)).card := by ring
    omega
  intro L
  obtain ⟨N0, hN0⟩ := hS0 (18 * L)
  obtain ⟨N1, hN1⟩ := hS1 (18 * L)
  refine ⟨max N0 N1, fun n hn => ?_⟩
  have hB := B_le_nine_mul_S0_add_S1 P n
  change (B n).card ≤ 9 * ((S0 n).card + (S1 n).card) at hB
  have h0n := hN0 n ((le_max_left N0 N1).trans hn)
  have h1n := hN1 n ((le_max_right N0 N1).trans hn)
  have hmul : 2 * (L * (B n).card) ≤ 18 * L * (S0 n).card + 18 * L * (S1 n).card := by
    have h1 := Nat.mul_le_mul_left (2 * L) hB
    have h2 : 2 * L * (9 * ((S0 n).card + (S1 n).card)) =
        18 * L * (S0 n).card + 18 * L * (S1 n).card := by ring
    have h3 : 2 * L * (B n).card = 2 * (L * (B n).card) := by ring
    omega
  omega

private theorem first_loss (P : ℕ → Prop) {n k x : ℕ} (hx : x < 10 ^ (n + k))
    (hp : P x) (hno : ¬ P (x % 10 ^ n)) :
    ∃ j < k, ∃ q < 10 ^ k, ∃ y < 10 ^ (n + k), P y ∧
      (∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d)) ∧ y + 10 ^ (n + j + 1) * q = x := by
  have hex : ∃ i, P (x % 10 ^ (n + i)) := ⟨k, by rwa [Nat.mod_eq_of_lt hx]⟩
  have hs := Nat.find_spec hex
  have hk : Nat.find hex ≤ k := Nat.find_min' hex (by rwa [Nat.mod_eq_of_lt hx])
  cases he : Nat.find hex with
  | zero => rw [he, Nat.add_zero] at hs; exact (hno hs).elim
  | succ j =>
    rw [he] at hs hk
    have hq : x / 10 ^ (n + j + 1) < 10 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add]
      exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨j, by omega, _, hq, _, lt_of_le_of_lt (Nat.mod_le x _) hx, hs,
      ⟨n + j, Nat.mod_lt _ (by positivity), ?_⟩, Nat.mod_add_div _ _⟩
    rw [← Nat.add_assoc n j 1,
      Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (show n + j ≤ n + j + 1 by omega))]
    exact Nat.find_min hex (show j < Nat.find hex by omega)

private theorem missing_block (P : ℕ → Prop) (n k p : ℕ) (hp : p < 10 ^ k)
    (avoid : ∀ x, P x → x / 10 ^ n ≠ p) :
    let A := fun t => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    (A (n + k)).card ≤ (10 ^ k - 1) * (A n).card + k * 10 ^ k * (B (n + k)).card := by
  intro A B
  let R := (Finset.range (10 ^ k)).erase p
  let S := (R ×ˢ A n).image (fun z => z.2 + 10 ^ n * z.1)
  let T := ((Finset.range k ×ˢ Finset.range (10 ^ k)) ×ˢ B (n + k)).image
    (fun z => z.2 + 10 ^ (n + z.1.1 + 1) * z.1.2)
  have sub : A (n + k) ⊆ S ∪ T := by
    intro x hx
    obtain ⟨hx, hpx⟩ := Finset.mem_filter.mp hx
    have hlt := Finset.mem_range.mp hx
    by_cases hy : P (x % 10 ^ n)
    · apply Finset.mem_union_left
      have hq : x / 10 ^ n < 10 ^ k := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
        rw [← pow_add, Nat.add_comm k n]; exact hlt)
      exact Finset.mem_image.mpr ⟨(x / 10 ^ n, x % 10 ^ n), Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨avoid x hpx, Finset.mem_range.mpr hq⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), hy⟩⟩,
        Nat.mod_add_div x _⟩
    · apply Finset.mem_union_right
      obtain ⟨j, hj, q, hq, y, hy', hpy, hbad, he⟩ := first_loss P hlt hpx hy
      exact Finset.mem_image.mpr ⟨((j, q), y), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hq⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy', hpy⟩, hbad⟩⟩, he⟩
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, show R.card = 10 ^ k - 1 by
      unfold R; rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp), Finset.card_range]]
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]

private theorem leading_block (P : ℕ → Prop) :
    let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    (∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10 ^ k * (A n).card) < 2 * (A (n + k)).card + (A n).card) →
    (∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (B n).card ≤ (A n).card) →
    ∀ k p : ℕ, 0 < k → p < 10 ^ k → ∃ n, ∃ x, P x ∧ x / 10 ^ n = p := by
  intro A B hg hs k p hk hp
  let D := 10 ^ k
  let t := k * D
  obtain ⟨N, hN⟩ := hs ((2 * D + 1) * t)
  obtain ⟨n, hn, hg'⟩ := hg k hk N
  refine ⟨n, ?_⟩
  by_contra bad
  have bound : (A (n + k)).card ≤ (D - 1) * (A n).card + t * (B (n + k)).card :=
    missing_block P n k p hp (fun x hx eq => bad ⟨x, hx, eq⟩)
  have hpos : 0 < D := by unfold D; positivity
  have hmul : (D - 1) * (A n).card + (A n).card = D * (A n).card := by
    rw [← Nat.succ_mul, show (D - 1).succ = D by omega]
  change 2 * (D * (A n).card) < 2 * (A (n + k)).card + (A n).card at hg'
  have small : (A n).card < 2 * (t * (B (n + k)).card) := by omega
  have larger := Nat.mul_lt_mul_of_pos_left small hpos
  have final := hN (n + k) (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc 2 D, Nat.mul_assoc 2,
    Nat.mul_assoc D] at final
  rw [Nat.mul_left_comm D 2] at larger
  omega

/-- Vanishing relative density of zero-ending minimal stuck post-seed prefixes `S0 = o(A)`. -/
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
    let S0 := fun t => (A t).filter (fun y => y % 10 = 0 ∧
      ∃ d, 10 ^ d ≤ y ∧ y < 10 ^ (d + 1) ∧ ∀ z < y, z % 10 ^ d = y % 10 ^ d → ¬ P z)
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (S0 n).card ≤ (A n).card

/-- Weighted right-branching richness `(n + 1) * R = o(A)` among post-seed prefixes. -/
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

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2.H2 := by
  intro hS0 hR a seed law i d z e u he _ hn
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  change D (a i) = d :: (z ++ e :: u) at he
  let P := fun x : ℕ => ∃ j ≥ 12, D x <+: D (a j)
  have hP0 : P 0 := ⟨12, le_rfl, by simp [D]⟩
  have hdiv : ∀ x, P x → P (x / 10) := by
    intro x hx
    by_cases hx0 : x = 0
    · simpa [hx0] using hx
    obtain ⟨j, hj, hpre⟩ := hx
    have hcons : Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) := by
      have eq := Nat.digits_add 10 (by decide) (x % 10) (x / 10) (Nat.mod_lt x (by decide))
        (by
          by_cases hm : x % 10 = 0
          · right; omega
          · left; exact hm)
      rwa [Nat.mod_add_div] at eq
    refine ⟨j, hj, List.IsPrefix.trans ?_ hpre⟩
    dsimp only [D]
    rw [hcons, List.reverse_cons]
    exact ⟨_, rfl⟩
  have hS0' := hS0 a seed law
  have hR' := hR a seed law
  have hgrowth := R_vanishing_implies_growth_windows P hP0 hR'
  have hsparse := S0_and_R_vanishing_implies_B_vanishing P hP0 hdiv hS0' hR'
  have digit (v : ℕ) (hv : v ∈ e :: u) : v < 10 := by
    have hv' : v ∈ D (a i) := by rw [he]; exact List.mem_cons_of_mem _ (List.mem_append_right z hv)
    exact Nat.digits_lt_base (by decide : 1 < 10)
      (by simpa [D] using hv' : v ∈ Nat.digits 10 (a i))
  let p := Nat.ofDigits 10 (e :: u).reverse
  have hp : D p = e :: u := by
    dsimp [D, p]
    rw [Nat.digits_ofDigits 10 (by decide) _ (fun v hv => digit v (List.mem_reverse.mp hv)) ?_,
      List.reverse_reverse]
    intro h
    rw [List.getLast_eq_head_reverse h]
    simpa using hn
  have pp : 0 < p := by
    by_contra! h
    have h0 : p = 0 := by omega
    simp [D, h0] at hp
  let k := (Nat.digits 10 p).length
  have hk : 0 < k := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr pp.ne')
  have hpk : p < 10 ^ k := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp le_rfl
  obtain ⟨n, x, ⟨j, hj, hpre⟩, hq⟩ := leading_block P hgrowth hsparse k p hk hpk
  have hl : (Nat.digits 10 (x % 10 ^ n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have ht := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - (Nat.digits 10 (x % 10 ^ n)).length) (n := x % 10 ^ n) (by decide) pp
  rw [Nat.add_sub_of_le hl, ← hq, Nat.mod_add_div, hq] at ht
  refine ⟨j, hj, List.IsPrefix.trans ?_ hpre⟩
  rw [← hp]
  dsimp only [D]
  rw [← ht, List.reverse_append]
  exact ⟨_, rfl⟩

end OMA.R_oeis_a301743_R1_H2_R2_H2_R3
