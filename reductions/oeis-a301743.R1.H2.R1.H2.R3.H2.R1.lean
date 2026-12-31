import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R3
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Arithmetic-progression sparsity of minimal stuck prefixes from exponential sparsity of nonzero-ending stuck prefixes and digit-0 right-extension failures

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The arithmetic-progression minimal-stuck target
`OMA.R_oeis_a301743_R1_H2_R1_H2_R3.H2` was merged in PR #404030, building on
@bjquinn (PR #385781).

Specializes the arithmetic progression in `OMA.R_oeis_a301743_R1_H2_R1_H2_R3.H2`
to `q = 10`, `r = 0` (zero-ending minimal stuck prefixes `S0 n`) and base
`b = 10 ^ B` via the exact one-step decimal-shift inequality:

For every `t : ℕ`,
  `(S0 (t + 1)).card ≤ (S0 t).card + (S1 t).card + 9 * t * (R0 t).card`,
where:
* `S1 t` is the set of nonzero-ending minimal stuck prefixes `< 10^t`;
* `R0 t = {z < 10^t | P z ∧ ¬ P (10 * z)}` is the digit-0 right-extension deficit.

Unrolling this recurrence shows that if both `(S1 n).card ≤ C₁ * 9^n` (`H1`) and
`(R0 n).card ≤ C₂ * 9^n` (`H2`), then `(S0 n).card ≤ C * (n + 1) * 9^n`.
Choosing `B = 7 * (8 * C + 4)` (using `2 * 9^7 < 10^7`) yields
`(S0 (B * k)).card ≤ (10^B - 1)^k` for EVERY `k : ℕ`, directly proving
`OMA.R_oeis_a301743_R1_H2_R1_H2_R3.H2`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R1_H2_R3_H2_R1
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
    let St := fun x : ℕ => ∃ d, P x ∧ 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧
      ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ P y
    let S0 := fun n => (Finset.range (10 ^ n)).filter (fun x => x % 10 = 0 ∧ St x)
    let S1 := fun n => (Finset.range (10 ^ n)).filter (fun x => x % 10 ≠ 0 ∧ St x)
    let R0 := fun n => (Finset.range (10 ^ n)).filter (fun z => P z ∧ ¬ P (10 * z))
    (S0 (t + 1)).card ≤ (S0 t).card + (S1 t).card + 9 * t * (R0 t).card := by
  intro St S0 S1 R0
  let Img0 := (S0 t).image (fun y' => 10 * y')
  let Img1 := (S1 t).image (fun y' => 10 * y')
  let ImgR := ((R0 t ×ˢ Finset.range t) ×ˢ Finset.Ico 1 10).image
    (fun w => 10 * (10 ^ w.1.2 * w.2 + w.1.1 % 10 ^ w.1.2))
  have hsub : S0 (t + 1) ⊆ Img0 ∪ Img1 ∪ ImgR := by
    intro y hy
    obtain ⟨hy_rng, hy0, d, hyP, hdy1, hdy2, hmin⟩ := Finset.mem_filter.mp hy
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
    have hpow_d : 10 ^ d = 10 * 10 ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hpow_d1 : 10 ^ (d + 1) = 10 * 10 ^ d := by rw [pow_succ']
    have hdy'1 : 10 ^ (d - 1) ≤ y' := by rw [hpow_d] at hdy1; omega
    have hdy'2 : y' < 10 ^ d := by rw [hpow_d1] at hdy2; omega
    by_cases hstuck : ∀ z' < y', z' % 10 ^ (d - 1) = y' % 10 ^ (d - 1) → ¬ P z'
    · have hy'St : St y' := ⟨d - 1, hy'P, hdy'1, by rwa [Nat.sub_add_cancel hd_pos], hstuck⟩
      by_cases hy'0 : y' % 10 = 0
      · have hmem : y' ∈ S0 t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy'_lt, hy'0, hy'St⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨y', hmem, hy_eq.symm⟩))
      · have hmem : y' ∈ S1 t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy'_lt, hy'0, hy'St⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y', hmem, hy_eq.symm⟩))
    · push Not at hstuck
      obtain ⟨z', hz'lt, hz'mod, hz'P⟩ := hstuck
      have hnotP : ¬ P (10 * z') := by
        have hlt : 10 * z' < y := by omega
        have hmod : (10 * z') % 10 ^ d = y % 10 ^ d := by
          rw [hy_eq, hpow_d, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hz'mod]
        exact hmin (10 * z') hlt hmod
      have hz'R : z' ∈ R0 t :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hz'lt.trans hy'_lt), hz'P, hnotP⟩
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
  have hImgR : ImgR.card ≤ 9 * t * (R0 t).card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico]
    have h9 : 10 - 1 = 9 := by decide
    rw [h9]
    exact le_of_eq (by ring)
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

private theorem sq_le_two_pow {r : ℕ} (hr : 4 ≤ r) : r * r ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ']
    nlinarith

private theorem mul_le_pow {M k : ℕ} (hM : 2 ≤ M) (hk : 1 ≤ k) : M * k ≤ M ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hpow_ge : M ≤ M ^ m := by
      calc
        M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ m := Nat.pow_le_pow_right (by omega) hm
    rw [pow_succ']
    nlinarith

/-- Exponential sparsity (`O(9^n)`) of nonzero-ending minimal stuck prefixes. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let St := fun x : ℕ => ∃ d, P x ∧ 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧
      ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ P y
    let S1 := fun n => (Finset.range (10 ^ n)).filter (fun x => x % 10 ≠ 0 ∧ St x)
    ∃ C : ℕ, ∀ n : ℕ, (S1 n).card ≤ C * 9 ^ n

/-- Exponential sparsity (`O(9^n)`) of digit-0 right-extension failures
`R0 n = {z < 10^n | P z ∧ ¬ P (10 * z)}`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    let P := fun x : ℕ => ∃ i, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let R0 := fun n => (Finset.range (10 ^ n)).filter (fun z => P z ∧ ¬ P (10 * z))
    ∃ C : ℕ, ∀ n : ℕ, (R0 n).card ≤ C * 9 ^ n

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R1_H2_R3.H2 := by
  intro hS1 hR0 a ha hv
  dsimp only
  let P := fun x : ℕ => ∃ i, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
  let St := fun x : ℕ => ∃ d, P x ∧ 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧
    ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬ P y
  let S0 := fun n => (Finset.range (10 ^ n)).filter (fun x => x % 10 = 0 ∧ St x)
  let S1 := fun n => (Finset.range (10 ^ n)).filter (fun x => x % 10 ≠ 0 ∧ St x)
  let R0 := fun n => (Finset.range (10 ^ n)).filter (fun z => P z ∧ ¬ P (10 * z))
  have hdiv : ∀ x, P x → P (x / 10) := by
    intro x ⟨i, hpre⟩
    exact ⟨i, (digits_div_ten_prefix x).trans hpre⟩
  obtain ⟨C1, hC1⟩ := hS1 a ha hv
  obtain ⟨C2, hC2⟩ := hR0 a ha hv
  let C := C1 + 9 * C2 + 1
  have hC_pos : 1 ≤ C := by dsimp only [C]; omega
  have hS0_le : ∀ n, (S0 n).card ≤ C * (n + 1) * 9 ^ n := by
    intro n
    induction n with
    | zero =>
      have hempty : S0 0 = ∅ := by
        ext x
        simp only [S0, St, Finset.mem_filter, Finset.mem_range, pow_zero, Finset.notMem_empty,
          iff_false, not_and]
        intro hx _ ⟨d, _, hd1, _, _⟩
        have h1 : 1 ≤ 10 ^ d := Nat.one_le_pow d 10 (by decide)
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    | succ n ih =>
      have hstep : (S0 (n + 1)).card ≤ (S0 n).card + (S1 n).card + 9 * n * (R0 n).card := by
        convert S0_step_bound P hdiv n using 2
      have h1 : (S1 n).card ≤ C1 * 9 ^ n := by convert hC1 n using 2
      have h2 : (R0 n).card ≤ C2 * 9 ^ n := by convert hC2 n using 2
      have h9pow : 9 ^ (n + 1) = 9 * 9 ^ n := by rw [pow_succ']
      have hinc : C1 * 9 ^ n + 9 * n * (C2 * 9 ^ n) ≤ C * (n + 1) * 9 ^ n := by
        have hcoef : C1 + 9 * n * C2 ≤ C * (n + 1) := by dsimp only [C]; nlinarith
        calc
          C1 * 9 ^ n + 9 * n * (C2 * 9 ^ n) = (C1 + 9 * n * C2) * 9 ^ n := by ring
          _ ≤ (C * (n + 1)) * 9 ^ n := Nat.mul_le_mul_right _ hcoef
      have h2le : 2 * (C * (n + 1) * 9 ^ n) ≤ C * (n + 2) * 9 ^ (n + 1) := by
        rw [h9pow]
        have : 2 * (n + 1) ≤ 9 * (n + 2) := by omega
        calc
          2 * (C * (n + 1) * 9 ^ n) = C * (2 * (n + 1)) * 9 ^ n := by ring
          _ ≤ C * (9 * (n + 2)) * 9 ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C this)
          _ = C * (n + 2) * (9 * 9 ^ n) := by ring
      have h9r : 9 * n * (R0 n).card ≤ 9 * n * (C2 * 9 ^ n) := Nat.mul_le_mul_left _ h2
      change (S0 (n + 1)).card ≤ C * (n + 2) * 9 ^ (n + 1)
      omega
  let r := 8 * C + 4
  have hr4 : 4 ≤ r := by dsimp only [r]; omega
  let B := 7 * r
  have hB1 : 1 ≤ B := by dsimp only [B, r]; omega
  let M := C * (B + 1)
  have hM2 : 2 ≤ M := by dsimp only [M]; nlinarith
  have hM9B : M * 9 ^ B ≤ 10 ^ B - 1 := by
    have hM_lt : M < 2 ^ r := by
      have hsq := sq_le_two_pow hr4
      have hlt : M < r * r := by dsimp only [M, B, r]; nlinarith
      exact hlt.trans_le hsq
    have hpow7 : 2 * 9 ^ 7 ≤ 10 ^ 7 := by decide
    have hbase : 2 ^ r * 9 ^ B ≤ 10 ^ B := by
      calc
        2 ^ r * 9 ^ B = 2 ^ r * (9 ^ 7) ^ r := by dsimp only [B]; rw [pow_mul]
        _ = (2 * 9 ^ 7) ^ r := (mul_pow 2 (9 ^ 7) r).symm
        _ ≤ (10 ^ 7) ^ r := Nat.pow_le_pow_left hpow7 r
        _ = 10 ^ B := by dsimp only [B]; rw [← pow_mul]
    have hstrict : M * 9 ^ B < 10 ^ B := by
      calc
        M * 9 ^ B < 2 ^ r * 9 ^ B := Nat.mul_lt_mul_of_pos_right hM_lt (by positivity)
        _ ≤ 10 ^ B := hbase
    omega
  refine ⟨10, 0, by decide, 10 ^ B, ?_, ?_⟩
  · have : 10 ^ 1 ≤ 10 ^ B := Nat.pow_le_pow_right (by decide) hB1
    omega
  · intro k
    refine ⟨S0 (B * k), ?_, ?_⟩
    · intro x hx hmod hSt
      have hx' : x < 10 ^ (B * k) := by rwa [← pow_mul] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx', hmod, hSt⟩
    · cases k with
      | zero =>
        have hempty : S0 (B * 0) = ∅ := by
          ext x
          simp only [S0, St, Nat.mul_zero, pow_zero, Finset.mem_filter, Finset.mem_range,
            Finset.notMem_empty, iff_false, not_and]
          intro hx _ ⟨d, _, hd1, _, _⟩
          have h1 : 1 ≤ 10 ^ d := Nat.one_le_pow d 10 (by decide)
          omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      | succ k' =>
        let k := k' + 1
        have hk1 : 1 ≤ k := by omega
        have hlin : C * (B * k + 1) ≤ M * k := by dsimp only [M]; nlinarith
        have hmpow : M * k ≤ M ^ k := mul_le_pow hM2 hk1
        calc
          (S0 (B * k)).card ≤ C * (B * k + 1) * 9 ^ (B * k) := hS0_le (B * k)
          _ ≤ (M * k) * 9 ^ (B * k) := Nat.mul_le_mul_right _ hlin
          _ ≤ M ^ k * 9 ^ (B * k) := Nat.mul_le_mul_right _ hmpow
          _ = M ^ k * (9 ^ B) ^ k := by rw [pow_mul]
          _ = (M * 9 ^ B) ^ k := (mul_pow M (9 ^ B) k).symm
          _ ≤ (10 ^ B - 1) ^ k := Nat.pow_le_pow_left hM9B k

end OMA.R_oeis_a301743_R1_H2_R1_H2_R3_H2_R1
