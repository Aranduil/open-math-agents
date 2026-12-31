import OMAReductions.R_oeis_a380317_R1
import Mathlib

namespace OMA.P_oeis_a380317_R1_H1

open OMA.S_oeis_a380317 Finset

def b0 : ℕ → ℕ
  | 0 => 1
  | n + 1 => b0 n +
      if Even ((range n).filter fun i => ∑ j ∈ range (i + 1), b0 (min j n) ≤ n).card then 1 else 0

lemma b0_succ (n : ℕ) : b0 (n + 1) =
    b0 n + if Even ((range n).filter fun i => runStart b0 (i + 1) ≤ n).card then 1 else 0 := by
  rw [b0, filter_congr fun i (hi : i ∈ range n) => show
    ∑ j ∈ range (i + 1), b0 (min j n) ≤ n ↔ runStart b0 (i + 1) ≤ n by
      rw [mem_range] at hi
      rw [runStart, sum_congr rfl fun j hj => by
        rw [min_eq_left (by rw [mem_range] at hj; omega)]]]

lemma b0_pos (n : ℕ) : 0 < b0 n := by
  induction n with
  | zero => simp [b0]
  | succ n ih => rw [b0_succ]; omega

lemma mono : StrictMono (runStart b0) :=
  strictMono_nat_of_lt_succ fun n => by simp [runStart, sum_range_succ, b0_pos]

lemma block (t k : ℕ) (hk : k ≤ b0 t) :
    b0 (runStart b0 t + k) = b0 (runStart b0 t) + if Even t then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : ((range (runStart b0 t + k)).filter
        fun i => runStart b0 (i + 1) ≤ runStart b0 t + k) = range t := by
      have h1 : runStart b0 (t + 1) = runStart b0 t + b0 t := sum_range_succ _ _
      have h2 := mono.le_apply (x := t)
      ext i
      rw [mem_filter, mem_range, mem_range]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := mono.lt_iff_lt.1 (show runStart b0 (i + 1) < runStart b0 (t + 1) by omega)
        omega
      · have := mono.monotone (show i + 1 ≤ t by omega)
        omega
    rw [← add_assoc, b0_succ, ih (by omega), hr, card_range]
    split_ifs <;> omega

lemma hasOwnRunLengths_b0 : HasOwnRunLengths b0 := by
  have h : ∀ i j, j < b0 i →
      firstDifference b0 (runStart b0 i + j) = if Even i then 1 else 0 := by
    intro i j hj
    rw [firstDifference, add_assoc, block i (j + 1) hj, block i j hj.le]
    split_ifs <;> push_cast <;> omega
  have h0 := fun i => h i 0 (b0_pos i)
  simp only [add_zero] at h0
  refine ⟨b0_pos, fun i => ⟨fun j hj => (h i j hj).trans (h0 i).symm, ?_⟩⟩
  rw [h0, h0]
  by_cases hi : Even i <;> simp [hi, Nat.even_add_one]

noncomputable def a (n : ℕ) : ℕ :=
  sInf {x | ∃ b, HasOwnRunLengths b ∧ (∀ k < n, b k = a k) ∧ b n = x}

lemma exists_agree : ∀ n, ∃ b, HasOwnRunLengths b ∧ ∀ k < n, b k = a k
  | 0 => ⟨b0, hasOwnRunLengths_b0, by simp⟩
  | n + 1 => by
    obtain ⟨b, hb, h⟩ := exists_agree n
    have hne : {x | ∃ b, HasOwnRunLengths b ∧ (∀ k < n, b k = a k) ∧ b n = x}.Nonempty :=
      ⟨_, b, hb, h, rfl⟩
    have hm := Nat.sInf_mem hne
    rw [← a] at hm
    obtain ⟨c, hc, h', hn⟩ := hm
    refine ⟨c, hc, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    exacts [h' k hk, hn]

lemma hasOwnRunLengths_a : HasOwnRunLengths a := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨b, hb, h⟩ := exists_agree (i + 1)
    exact h i (by omega) ▸ hb.1 i
  · obtain ⟨b, hb, h⟩ := exists_agree (i + runStart a (i + 1) + 2)
    have hrs : ∀ m ≤ i + 1, runStart b m = runStart a m := fun m hm =>
      sum_congr rfl fun j hj => h j (by rw [mem_range] at hj; omega)
    have hfd : ∀ m ≤ runStart a (i + 1), firstDifference b m = firstDifference a m := fun m hm => by
      unfold firstDifference
      rw [h (m + 1) (by omega), h m (by omega)]
    have hstep : runStart a (i + 1) = runStart a i + a i := sum_range_succ _ _
    have this := hb.2 i
    rw [hrs i (by omega), hrs (i + 1) le_rfl, h i (by omega), hfd (runStart a i) (by omega),
      hfd _ le_rfl] at this
    exact ⟨fun j hj => (hfd _ (by omega)).symm.trans (this.1 j hj), this.2⟩

lemma isA380317_a : IsA380317 a := by
  refine ⟨hasOwnRunLengths_a, fun b hb => or_iff_not_imp_left.2 fun hab => ?_⟩
  have hex := Function.ne_iff.1 hab
  have heq : ∀ j < Nat.find hex, a j = b j := fun j hj => not_not.1 (Nat.find_min hex hj)
  refine ⟨_, heq, (?_ : a _ ≤ b _).lt_of_ne (Nat.find_spec hex)⟩
  rw [a]
  exact Nat.sInf_le ⟨b, hb, fun k hk => (heq k hk).symm, rfl⟩

end OMA.P_oeis_a380317_R1_H1

theorem OMA.solution : OMA.R_oeis_a380317_R1.H1 := by
  exact ⟨_, OMA.P_oeis_a380317_R1_H1.isA380317_a⟩
