import OMAReductions.R_oeis_a303462_R1
import Mathlib

-- Reduction oeis-a303462.R1.H2.R4 of step oeis-a303462.R1.H2
-- Credit: @Magicalliuning (Liuning Peng), with Gemini 4 Neon
-- Source: https://oeis.org/A303462

/-!
Zero-to-one decimal-shell density dichotomy via Benford prefix-cone exclusion for OEIS A303462.

* `H1` (prefix-cone exclusion, unconditionally provable): if a positive integer `m` never appears
  in OEIS A303462, then no positive integer `x` whose decimal expansion begins with the digits of
  `m` followed by a nonzero digit (`(10 * m + 1) * 10^(t - 1) ≤ x < (10 * m + 10) * 10^(t - 1)`,
  `t ≥ 1`) can ever appear in OEIS A303462.
* `H2` (upper decimal-shell density `1`): for every `d ≥ 1`, there exists a digit length
  `n ≥ d + 1` and a finite set `S` of attained `n`-digit integers with
  `|S| > (1 - 10^(-d)) * 9 * 10^(n - 1)`, i.e. `limsup_{n → ∞} |A(n)| / (9 * 10^(n - 1)) = 1`.

Combining `H1` and `H2` yields surjectivity (`OMA.R_oeis_a303462_R1.H2`): a single missing
`d`-digit integer `m` removes a Benford cone of `9 * 10^(n - d - 1)` integers from every decimal
shell `[10^(n - 1), 10^n)` (`n ≥ d + 1`), contradicting `H2`.
-/
namespace OMA.R_oeis_a303462_R1_H2_R4
open OMA.S_oeis_a303462

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → (∀ i : ℕ, 1 ≤ i → a i ≠ m) →
    ∀ t x : ℕ, 1 ≤ t →
      (10 * m + 1) * 10 ^ (t - 1) ≤ x → x < (10 * m + 10) * 10 ^ (t - 1) →
      ∀ i : ℕ, 1 ≤ i → a i ≠ x

def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ n : ℕ, d + 1 ≤ n ∧
    ∃ S : Finset ℕ,
      (∀ x ∈ S, 10 ^ (n - 1) ≤ x ∧ x < 10 ^ n ∧ ∃ i : ℕ, 1 ≤ i ∧ a i = x) ∧
      9 * 10 ^ (n - 1) - 9 * 10 ^ (n - d - 1) < S.card

theorem main : H1 → H2 → OMA.R_oeis_a303462_R1.H2 := by
  intro h1 h2 m hm
  by_contra hmiss
  push Not at hmiss
  let d := (Nat.digits 10 m).length
  have hm_ne : m ≠ 0 := by omega
  have hd : 1 ≤ d := by
    have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm_ne
    exact List.length_pos_iff.mpr hne
  have hm_lo : 10 ^ (d - 1) ≤ m := by
    have hlog := Nat.length_digits 10 m (by decide) hm_ne
    have hlg : Nat.log 10 m = d - 1 := by omega
    rw [← hlg]
    exact Nat.pow_log_le_self 10 hm_ne
  have hm_hi : m < 10 ^ d := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  obtain ⟨n, hn, S, hS, hcard⟩ := h2 d hd
  let r := n - d - 1
  let shell := Finset.Ico (10 ^ (n - 1)) (10 ^ n)
  let cone := Finset.Ico ((10 * m + 1) * 10 ^ r) ((10 * m + 10) * 10 ^ r)
  have hS_sub : S ⊆ shell := by
    intro x hx
    rw [Finset.mem_Ico]
    exact ⟨(hS x hx).1, (hS x hx).2.1⟩
  have hcone_sub : cone ⊆ shell := by
    intro x hx
    rw [Finset.mem_Ico] at hx ⊢
    have hpow_lo : 10 ^ (n - 1) = 10 ^ d * 10 ^ r := by
      rw [← pow_add]; congr 1; omega
    have hpow_hi : 10 ^ n = 10 ^ (d + 1) * 10 ^ r := by
      rw [← pow_add]; congr 1; omega
    have h10_lo : 10 ^ d ≤ 10 * m + 1 := by
      have : 10 ^ d = 10 * 10 ^ (d - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
    have h10_hi : 10 * m + 10 ≤ 10 ^ (d + 1) := by
      rw [pow_succ']; omega
    have hlo' : 10 ^ (n - 1) ≤ (10 * m + 1) * 10 ^ r := by
      rw [hpow_lo]; exact Nat.mul_le_mul_right _ h10_lo
    have hhi' : (10 * m + 10) * 10 ^ r ≤ 10 ^ n := by
      rw [hpow_hi]; exact Nat.mul_le_mul_right _ h10_hi
    omega
  have hdisj : Disjoint S cone := by
    rw [Finset.disjoint_left]
    intro x hxS hxC
    rw [Finset.mem_Ico] at hxC
    obtain ⟨i, hi, hai⟩ := (hS x hxS).2.2
    exact h1 m hm hmiss (r + 1) x (by omega) (by simpa using hxC.1) (by simpa using hxC.2) i hi hai
  have hsum_le : S.card + cone.card ≤ shell.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hS_sub hcone_sub)
  have hcone_card : cone.card = 9 * 10 ^ r := by
    rw [Nat.card_Ico]
    have : (10 * m + 10) * 10 ^ r - (10 * m + 1) * 10 ^ r =
        ((10 * m + 10) - (10 * m + 1)) * 10 ^ r := (Nat.sub_mul _ _ _).symm
    rw [this]; congr 1; omega
  have hshell_card : shell.card = 9 * 10 ^ (n - 1) := by
    rw [Nat.card_Ico]
    have : 10 ^ n = 10 * 10 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  rw [hcone_card, hshell_card] at hsum_le
  dsimp only [r] at hsum_le
  omega

end OMA.R_oeis_a303462_R1_H2_R4
