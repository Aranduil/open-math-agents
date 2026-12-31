import OMAReductions.R_oeis_a301743_R1_H2_R2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# A301743. Suffix exposure from growth windows and sparse failed shifts

Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini) and OpenAI Codex.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The queue law and suffix exposure target `oeis-a301743.R1.H2.R2.H2` are from
@bjquinn (PR 385781); the leading-block window estimate is adapted from
`Window.lean` (PR 400065) in
https://github.com/Magicalliuning/math-research-supplements/tree/170f59d/increments/sum301.

Directly reduces the open suffix-exposure leaf `oeis-a301743.R1.H2.R2.H2`
(`https://lefttosolve.com/p/oeis-a301743.R1.H2.R2.H2`) to two asymptotic
prefix-dictionary estimates on post-seed prefixes `P x ↔ ∃ j ≥ 12, D x <+: D (a j)`:
* `H1`: For every width `k > 0`, arbitrarily late cutoffs `n` satisfy
  `2 * (10^k * |A n|) < 2 * |A (n + k)| + |A n|`.
* `H2`: The proportion `|B n| / |A n|` of post-seed prefixes failing a one-digit
  left shift tends to zero as `n → ∞`.

Unlike `Shift.lean` (`R1.H2.R2.H2.R1`), no uniform finite-time comparison constant
between left and right deficits is required; both hypotheses are immediate
consequences of the permutation conjecture.
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R2

open OMA.S_oeis_a301743
open scoped Classical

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

/-- Arbitrarily late relative-growth windows for post-seed prefixes of the finite queue stream. -/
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
    ∀ k : ℕ, 0 < k → ∀ N, ∃ n ≥ N,
      2 * (10 ^ k * (A n).card) < 2 * (A (n + k)).card + (A n).card

/-- Vanishing relative density of failed one-digit left shifts among post-seed prefixes
of the finite queue stream. -/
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
    let B := fun t => (A t).filter (fun y => ∃ d, y < 10 ^ (d + 1) ∧ ¬ P (y % 10 ^ d))
    ∀ L : ℕ, ∃ N, ∀ n ≥ N, L * (B n).card ≤ (A n).card

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2.H2 := by
  intro growth sparse a seed law i d z e u he _ hn
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  change D (a i) = d :: (z ++ e :: u) at he
  let P := fun x : ℕ => ∃ j ≥ 12, D x <+: D (a j)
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
  obtain ⟨n, x, ⟨j, hj, hpre⟩, hq⟩ :=
    leading_block P (growth a seed law) (sparse a seed law) k p hk hpk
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

end OMA.R_oeis_a301743_R1_H2_R2_H2_R2
