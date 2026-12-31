import OMAReductions.R_oeis_a065714_R1_H1_R1
import Mathlib

-- Step oeis-a065714.R1.H1.R1.H1
-- Credit: @thehalvo

/-
Append two decimal digits to the left of a suffix of length d. Divisibility
by 2^(d+2) fixes the new number modulo four after the lower d digits are
removed. Thus the 100 choices fall into 25 groups of four, each containing
at most one admissible extension. Groups 8 and 9 cover 32 through 39, all
of which contain a three. They consume one unit of the digit budget, so
the two groups together cost at most as much as a single ordinary group
in the bound 2^x * 24^k.
-/

open Finset OMA.R_oeis_a065714_R1_H1_R1 OMA.S_oeis_a065714

namespace ThreeSuffix

def tails (x k : ℕ) : Finset ℕ :=
  (range (10 ^ (2 * k))).filter fun r =>
    2 ^ (2 * k) ∣ r ∧ (Nat.digits 10 r).count 3 ≤ x

lemma cancel_tens {d u v : ℕ} (h : 10 ^ d * u ≡ 10 ^ d * v [MOD 2 ^ (d + 2)]) :
    u ≡ v [MOD 4] := by
  rw [show (10 : ℕ) ^ d = 2 ^ d * 5 ^ d by rw [← mul_pow]; rfl,
    pow_add, mul_assoc, mul_assoc, Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  apply Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 4 5 by decide).pow_right d)
  exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ d) h

lemma slot_inj {d r s : ℕ} (hr : 2 ^ (d + 2) ∣ r) (hs : 2 ^ (d + 2) ∣ s)
    (hlow : r % 10 ^ d = s % 10 ^ d) (hslot : r / 10 ^ d / 4 = s / 10 ^ d / 4) :
    r = s := by
  have hhigh : r / 10 ^ d ≡ s / 10 ^ d [MOD 4] := by
    apply cancel_tens (d := d)
    have hlo : r % 10 ^ d ≡ s % 10 ^ d [MOD 2 ^ (d + 2)] := by rw [hlow]
    apply Nat.ModEq.add_left_cancel hlo
    rw [Nat.mod_add_div, Nat.mod_add_div]
    exact (Nat.mod_eq_zero_of_dvd hr).trans (Nat.mod_eq_zero_of_dvd hs).symm
  unfold Nat.ModEq at hhigh
  have he : r / 10 ^ d = s / 10 ^ d := by omega
  calc
    r = r % 10 ^ d + 10 ^ d * (r / 10 ^ d) := (Nat.mod_add_div _ _).symm
    _ = s := by rw [hlow, he, Nat.mod_add_div]

def marked : Finset ℕ := {8, 9}

lemma marked_three (q : ℕ) (hq : q / 4 ∈ marked) :
    1 ≤ (Nat.digits 10 q).count 3 := by
  simp [marked] at hq
  have h1 : 32 ≤ q := by omega
  have h2 : q ≤ 39 := by omega
  interval_cases q <;> decide

lemma one_step (x k : ℕ) :
    (tails x (k + 1)).card ≤ (tails x k).card * 23 +
      (if x = 0 then 0 else (tails (x - 1) k).card * 2) := by
  let d := 2 * k
  let reduced := if x = 0 then (∅ : Finset ℕ) else tails (x - 1) k
  let ordinary := tails x k ×ˢ (range 25 \ marked)
  let special := reduced ×ˢ marked
  have hcard : (ordinary ∪ special).card ≤ (tails x k).card * 23 +
      (if x = 0 then 0 else (tails (x - 1) k).card * 2) := by
    apply le_trans (card_union_le _ _)
    simp only [ordinary, special, card_product,
      show (range 25 \ marked).card = 23 by decide, show marked.card = 2 by decide]
    by_cases h : x = 0 <;> simp [reduced, h]
  have hd : 2 * (k + 1) = d + 2 := by dsimp [d]; omega
  refine le_trans (card_le_card_of_injOn (fun r => (r % 10 ^ d, r / 10 ^ d / 4)) ?_ ?_) hcard
  · intro r hr
    obtain ⟨hlt, hdiv, hc⟩ := mem_filter.mp hr
    rw [mem_range, hd, pow_add] at hlt
    rw [hd] at hdiv
    rw [split_threes d r] at hc
    have hh : r / 10 ^ d < 100 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm]
      exact hlt
    have hmem : ∀ y : ℕ, (Nat.digits 10 (r % 10 ^ d)).count 3 ≤ y →
        r % 10 ^ d ∈ tails y k := by
      intro y hy
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, hy⟩
      exact (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) d)).mpr
        ((pow_dvd_pow 2 (by omega : d ≤ d + 2)).trans hdiv)
    by_cases h : r / 10 ^ d / 4 ∈ marked
    · have := marked_three _ h
      apply mem_union_right
      apply mem_product.mpr
      refine ⟨?_, h⟩
      simp only [reduced, if_neg (by omega : x ≠ 0)]
      exact hmem _ (by omega)
    · exact mem_union_left _ (mem_product.mpr
        ⟨hmem _ (by omega), mem_sdiff.mpr
          ⟨mem_range.mpr (by change r / 10 ^ d / 4 < 25; omega), h⟩⟩)
  · intro r hr s hs he
    have hr' := (mem_filter.mp hr).2.1
    have hs' := (mem_filter.mp hs).2.1
    rw [hd] at hr' hs'
    exact slot_inj hr' hs' (congrArg Prod.fst he) (congrArg Prod.snd he)

lemma low_count (x k : ℕ) : (tails x k).card ≤ 2 ^ x * 24 ^ k := by
  induction k generalizing x with
  | zero =>
    apply le_trans (card_filter_le _ _)
    rw [card_range, mul_zero, pow_zero, pow_zero, mul_one]
    exact Nat.one_le_pow _ _ (by decide)
  | succ k ih =>
    apply le_trans (one_step x k)
    rw [pow_succ]
    cases x with
    | zero =>
      simp only [if_true, add_zero, pow_zero, one_mul]
      have h := ih 0
      simp only [pow_zero, one_mul] at h
      omega
    | succ x =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      have h := ih (x + 1)
      rw [pow_succ 2, mul_right_comm (2 ^ x) 2] at h ⊢
      have := ih x
      rw [← mul_assoc (2 ^ x) (24 ^ k) 24]
      omega

lemma cutoff_bound (k : ℕ) : 2 * (k + 2) ≤ 4 * 24 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Count the exceptional powers in any interval, allowing for small exponents
that are not divisible by the full power of two needed for the sieve. -/
theorem block_bound (x m n k : ℕ) (hn : n < 25 ^ (k + 1)) :
    ((Ico m (m + n)).filter fun j => a j ≤ x).card ≤ (4 + 2 ^ x * 24 ^ 2) * 24 ^ k := by
  let d := 2 * (k + 2)
  let s := (Ico m (m + n)).filter fun j => d ≤ j
  let low := s.filter fun j => (Nat.digits 10 (2 ^ j % 10 ^ d)).count 3 ≤ x
  have hwidth : 25 ^ (k + 1) ≤ 5 ^ (d - 1) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
  have hc : low.card ≤ 2 ^ x * 24 ^ (k + 2) := by
    apply sieve low_count x (k + 2) s (fun _ hj => (mem_filter.mp hj).2)
    intro i hi j hj _
    have hi' := (mem_Ico.mp (mem_filter.mp hi).1).1
    have hj' := (mem_Ico.mp (mem_filter.mp hj).1).2
    exact lt_of_lt_of_le (by omega) hwidth
  have hsub : ((Ico m (m + n)).filter fun j => a j ≤ x) ⊆ range d ∪ low := by
    intro j hj
    obtain ⟨hjs, hx⟩ := mem_filter.mp hj
    rcases lt_or_ge j d with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    · unfold a at hx
      rw [split_threes d (2 ^ j)] at hx
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hjs, h⟩, by omega⟩)
  apply le_trans ((card_le_card hsub).trans (card_union_le _ _))
  rw [card_range, add_mul]
  apply Nat.add_le_add (cutoff_bound k)
  rwa [mul_assoc, ← pow_add, add_comm 2]

/-- For any fixed digit budget, the exceptional exponents have zero upper
Banach density. The threshold for interval length is independent of its start. -/
theorem uniform_zero_density (x : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ n →
      (((Ico m (m + n)).filter fun j => a j ≤ x).card : ℝ) < ε * n := by
  let C := 4 + 2 ^ x * 24 ^ 2
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (24 : ℝ) / 25) (by norm_num)).const_mul (C : ℝ)
  rw [mul_zero] at hz
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hz.eventually (gt_mem_nhds hε))
  refine ⟨25 ^ K, fun m n hn => ?_⟩
  let k := Nat.log 25 n
  have h := hK k (Nat.le_log_of_pow_le (by decide) hn)
  change (C : ℝ) * (24 / 25) ^ k < ε at h
  rw [div_pow, ← mul_div_assoc] at h
  have hsmall := (div_lt_iff₀ (by positivity)).mp h
  have hcount := block_bound x m n k (Nat.lt_pow_succ_log_self (by decide) n)
  have hN : 25 ^ k ≤ n :=
    Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hn))
  refine lt_of_le_of_lt ?_ (hsmall.trans_le (mul_le_mul_of_nonneg_left ?_ hε.le))
  · exact_mod_cast hcount
  · exact_mod_cast hN

end ThreeSuffix

theorem OMA.solution : OMA.R_oeis_a065714_R1_H1_R1.H1 := ThreeSuffix.low_count
