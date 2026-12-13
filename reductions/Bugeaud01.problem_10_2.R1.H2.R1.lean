import OMAReductions.R_Bugeaud01_problem_10_2_R1
import Mathlib

/-!
# Counting logarithmic approximations on the two residue classes modulo two

Each estimate concerns a prefix of the integers and permits its own fixed window.
For a sufficiently small common window, a good exponent k gives an integer m
whose logarithm rounds back to k. This supplies an injection, even when the
window contains several possible integers for a given exponent.

At the cutoff M = floor(exp(2n+1)), the two prefix estimates together allow
at most (4n+2)/5 good exponents in [n,2n]. In particular the argument gives
a positive proportion of exceptions to close approximation in every large block.
-/

namespace OMA.R_Bugeaud01_problem_10_2_R1_H2_R1

open Filter Finset
open scoped Classical

/-- Recover the exponent from the logarithm of its nearest integer. -/
private theorem recover {k : ℕ} {r : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1 / 4)
    (h : distToNearestInt (Real.exp k) ≤ r) :
    let m := (round (Real.exp k)).toNat
    1 ≤ m ∧ round (Real.log m) = (k : ℤ) ∧
      (m : ℝ) * distToNearestInt (Real.log m) ≤ 2 * r ∧ Real.log m ≤ k + 1 := by
  intro m
  obtain ⟨hm, _, hu⟩ := OMA.R_Bugeaud01_problem_10_2_R1.mahler_log_bridge hk
  change 3 ≤ m at hm
  change (m : ℝ) * |Real.log m - k| ≤ _ at hu
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : |Real.log m - k| < 1 / 2 := by
    nlinarith [abs_nonneg (Real.log m - k)]
  obtain ⟨hl, hh⟩ := abs_lt.mp hsmall
  have hinv : round (Real.log m) = (k : ℤ) := by
    rw [round_eq_iff, Set.mem_Ico, Int.cast_natCast]
    constructor <;> linarith
  refine ⟨by omega, hinv, ?_, by linarith⟩
  unfold distToNearestInt
  rw [hinv, Int.cast_natCast]
  linarith

/-- Count the good exponents by injecting them into the union of two prefix sets. -/
private theorem count_block {n M : ℕ} {r c d : ℝ} (hn : 1 ≤ n)
    (hM : M = ⌊Real.exp (2 * (n : ℝ) + 1)⌋₊)
    (hr : r ≤ 1 / 4) (hc : 2 * r ≤ c) (hd : 2 * r ≤ d)
    (he : 5 * (((Icc 1 M).filter fun m : ℕ => Even m ∧
      (m : ℝ) * distToNearestInt (Real.log m) ≤ c).card : ℝ) ≤ Real.log M)
    (ho : 5 * (((Icc 1 M).filter fun m : ℕ => Odd m ∧
      (m : ℝ) * distToNearestInt (Real.log m) ≤ d).card : ℝ) ≤ Real.log M) :
    5 * ((Icc n (2 * n)).filter fun k : ℕ => distToNearestInt (Real.exp k) ≤ r).card ≤
      4 * n + 2 := by
  let E := (Icc 1 M).filter fun m : ℕ => Even m ∧
    (m : ℝ) * distToNearestInt (Real.log m) ≤ c
  let O := (Icc 1 M).filter fun m : ℕ => Odd m ∧
    (m : ℝ) * distToNearestInt (Real.log m) ≤ d
  let S := (Icc n (2 * n)).filter fun k : ℕ => distToNearestInt (Real.exp k) ≤ r
  let f (k : ℕ) := (round (Real.exp k)).toNat
  have data (k : ℕ) (hk : k ∈ S) : f k ∈ E ∪ O ∧ round (Real.log (f k)) = (k : ℤ) := by
    obtain ⟨hb, hg⟩ := mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hb
    obtain ⟨hm, hi, hdist, hlog⟩ := recover (hn.trans hlo) hr hg
    refine ⟨?_, hi⟩
    have hmem : f k ∈ Icc 1 M := by
      refine mem_Icc.mpr ⟨hm, ?_⟩
      rw [hM]
      apply Nat.le_floor
      have hp : (0 : ℝ) < f k := by exact_mod_cast (show 0 < f k from hm)
      apply (Real.log_le_iff_le_exp hp).mp
      exact hlog.trans (by gcongr; exact_mod_cast hhi)
    apply mem_union.mpr
    rcases Nat.even_or_odd (f k) with h | h
    · exact Or.inl (mem_filter.mpr ⟨hmem, h, hdist.trans hc⟩)
    · exact Or.inr (mem_filter.mpr ⟨hmem, h, hdist.trans hd⟩)
  have hcard : S.card ≤ E.card + O.card := by
    refine le_trans (card_le_card_of_injOn f (fun k hk => (data k hk).1) ?_)
      (card_union_le E O)
    intro i hi j hj hij
    have h := (data i hi).2
    rw [hij, (data j hj).2] at h
    exact_mod_cast h.symm
  have hlog : Real.log M ≤ 2 * (n : ℝ) + 1 := by
    have hm : 1 ≤ M := by
      rw [hM]
      apply Nat.le_floor
      push_cast
      linarith [Real.add_one_le_exp (2 * (n : ℝ) + 1)]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr
      (hM.symm ▸ Nat.floor_le (Real.exp_pos _).le)
  change 5 * (E.card : ℝ) ≤ _ at he
  change 5 * (O.card : ℝ) ≤ _ at ho
  have hc' : (S.card : ℝ) ≤ E.card + (O.card : ℝ) := by exact_mod_cast hcard
  have hreal : 5 * (S.card : ℝ) ≤ 4 * n + 2 := by linarith
  exact_mod_cast hreal

/-- An upper bound for close logarithmic approximations at even integers. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
    5 * (((Icc 1 M).filter fun m : ℕ => Even m ∧
      (m : ℝ) * distToNearestInt (Real.log m) ≤ c).card : ℝ) ≤ Real.log M

/-- The corresponding prefix bound at odd integers, with an independent radius. -/
def H2 : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ M : ℕ in atTop,
    5 * (((Icc 1 M).filter fun m : ℕ => Odd m ∧
      (m : ℝ) * distToNearestInt (Real.log m) ≤ d).card : ℝ) ≤ Real.log M

theorem main : H1 → H2 → OMA.R_Bugeaud01_problem_10_2_R1.H2 := by
  rintro ⟨c, hc, he⟩ ⟨d, hd, ho⟩
  let r := min (1 / 4 : ℝ) (min (c / 2) (d / 2))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.and ho)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  let M := ⌊Real.exp (2 * (n : ℝ) + 1)⌋₊
  have hM : N ≤ M := by
    apply hn.trans
    apply Nat.le_floor
    linarith [Real.add_one_le_exp (2 * (n : ℝ) + 1)]
  obtain ⟨he', ho'⟩ := hN M hM
  have hcd : r ≤ min (c / 2) (d / 2) := min_le_right _ _
  have hbound := count_block (r := r) hn1 rfl (min_le_left _ _)
    (by linarith [hcd.trans (min_le_left _ _)])
    (by linarith [hcd.trans (min_le_right _ _)]) he' ho'
  intro B
  have hle (k : ℕ) (hk : k ∈ Icc n (2 * n)) : distToNearestInt (Real.exp k) ≤ B :=
    le_sup' (fun j : ℕ => distToNearestInt (Real.exp j)) hk
  have hlarge : r ≤ B := by
    by_contra! h
    rw [filter_true_of_mem (fun k hk => (hle k hk).trans h.le), Nat.card_Icc] at hbound
    omega
  have hB : B ≤ 1 := by
    apply Finset.sup'_le
    intro j _
    exact (abs_sub_round (Real.exp j)).trans (by norm_num)
  exact hlarge.trans (le_add_of_nonneg_right
    (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hr.le.trans hlarge) hB)) (by positivity)))

end OMA.R_Bugeaud01_problem_10_2_R1_H2_R1
