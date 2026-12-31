import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1
import Mathlib

/-!
# Two position statistics for the zero-start difference deadline
Credit: @Zihanbubu. Source: https://oeis.org/A257902.
After Kimberling, Sudharsan Rajendiran, @perturbedmuffin's greedy
specification and the replay reduction in PR #391449. See also
@billylubanski's earlier team notes on counts of long jumps.
Here the two open bounds use positions only. At gap z count inversions
in the order of visits. Also sum the distances of the positions from
their own indices. Each descent costs its length plus one against
this latter budget, without overlap even for consecutive descents.
-/

namespace OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1
open OMA.S_oeis_a257902
open OMA.R_oeis_a257902_R1
open Finset
open scoped Classical

private theorem mass (s : Finset ℕ) (g : ℕ → ℤ) (inj : Function.Injective g)
    (pos : ∀ i ∈ s, 0 < g i) :
    (s.card : ℤ) * (s.card + 1 : ℤ) ≤ 2 * ∑ i ∈ s, g i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := s.exists_max_image g ne
      have sub : s.image g ⊆ Icc (1 : ℤ) (g i) := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
        exact mem_Icc.mpr ⟨pos j hj,hm j hj⟩
      have C := card_le_card sub
      rw [card_image_of_injective _ inj, Int.card_Icc] at C
      have L : (s.card : ℤ) ≤ g i := by have := pos i hi; omega
      have K := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => pos j (mem_of_mem_erase hj))
      have E : ((s.erase i).card : ℤ) = s.card - 1 := by
        have := card_erase_add_one hi
        omega
      rw [E] at K
      rw [← sum_erase_add _ _ hi]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp

private theorem spend (N : ℕ) :
    (∑ i ∈ range N, if y 0 0 (i+1) < 0 then 1 - y 0 0 (i+1) else 0) ≤
      (∑ i ∈ range N, |x 0 0 i - (i:ℤ)|) + max 0 ((N:ℤ) - x 0 0 N) := by
  induction N with
  | zero => simp [x,state]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have step := x_succ 0 0 n
    have cost :
        max 0 ((n:ℤ) - x 0 0 n) + (if y 0 0 (n+1) < 0 then 1 - y 0 0 (n+1) else 0) ≤
        |x 0 0 n - (n:ℤ)| + max 0 (((n+1:ℕ):ℤ) - x 0 0 (n+1)) := by
      rw [abs_eq_max_neg]
      split <;> omega
    linarith

private theorem energy (N : ℕ) :
    let D := ((range N).filter fun i => y 0 0 (i+1) < 0).card
    (D:ℤ) * (D+3:ℤ) ≤ 2 * ∑ i ∈ range (N+1), |x 0 0 i - (i:ℤ)| := by
  let V := (range N).filter fun i => y 0 0 (i+1) < 0
  have H := mass V (fun i => -y 0 0 (i+1))
    (fun i j h => Nat.succ.inj (y_inj 0 0 (neg_injective h)))
    (fun i hi => neg_pos.mpr (mem_filter.mp hi).2)
  have K : (∑ i ∈ V, (1 - y 0 0 (i+1))) ≤ ∑ i ∈ range (N+1), |x 0 0 i - (i:ℤ)| := by
    dsimp only [V]
    rw [sum_filter, sum_range_succ]
    refine (spend N).trans (add_le_add le_rfl ?_)
    rw [abs_eq_max_neg]
    omega
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at K
  rw [sum_neg_distrib] at H
  change (V.card:ℤ)*(V.card+3:ℤ) ≤ _
  linarith

private theorem count (z : ℤ) (hz : 0 < z) (N : ℕ)
    (miss : ∀ i ≤ N, y 0 0 i ≠ z) :
    N+1 ≤ z.toNat + ((range N).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + z).card +
      ((range N).filter fun i => y 0 0 (i+1) < 0).card := by
  let V := (range N).filter fun i => y 0 0 (i+1) < 0
  let B := (range N).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + z
  let R := (range N).filter fun i => 0 < y 0 0 (i+1) ∧ y 0 0 (i+1) < z
  have few : R.card ≤ (Ioo (0:ℤ) z).card := by
    apply card_le_card_of_injOn (fun i => y 0 0 (i+1))
    · exact fun i hi => mem_Ioo.mpr (mem_filter.mp hi).2
    · exact fun i _ j _ h => Nat.succ.inj (y_inj 0 0 h)
  rw [Int.card_Ioo] at few
  have sub : range N ⊆ R ∪ B ∪ V := by
    intro i hi
    by_cases hd : y 0 0 (i+1) < 0
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hd⟩)
    apply mem_union_left
    by_cases old : ∃ j < i, x 0 0 j = x 0 0 i + z
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,old⟩)
    apply mem_union_left
    have fresh : ∀ j ≤ i, x 0 0 j ≠ x 0 0 i + z := by
      intro j hj eq
      exact old ⟨j,lt_of_le_of_ne hj (by rintro rfl; omega),eq⟩
    have hx : 0 ≤ x 0 0 i := by
      cases i with
      | zero => exact le_rfl
      | succ i => exact (x_pos 0 0 i).le
    have hN := mem_range.mp hi
    have le := (spec 0 0 i).2 z (by omega) (fun j hj => miss j (by omega)) fresh
    exact mem_filter.mpr ⟨hi, lt_of_le_of_ne (not_lt.mp hd) (y_ne_zero 0 0 i).symm,
      lt_of_le_of_ne le (miss _ (by omega))⟩
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at c
  have b := card_union_le R B
  change N+1 ≤ z.toNat + B.card + V.card
  omega

def H1 : Prop :=
  ∀ z : ℤ, 0 < z → ∀ N : ℕ, (∀ i ≤ N, y 0 0 i ≠ z) →
    let B := ((range N).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + z).card
    let D := ((range N).filter fun i => y 0 0 (i+1) < 0).card
    N+1 ≤ z.toNat + B + D ∧
      (D:ℤ)*(D+3:ℤ) ≤ 2 * ∑ i ∈ range (N+1), |x 0 0 i - (i:ℤ)|

def H2 : Prop :=
  ∀ z : ℤ, 0 < z →
    3 * ((range (3*z.toNat)).filter fun i => ∃ j < i, x 0 0 j = x 0 0 i + z).card ≤ z.toNat

def H3 : Prop :=
  ∀ z : ℤ, 0 < z →
    3 * (∑ i ∈ range (3*z.toNat+1), |x 0 0 i - (i:ℤ)|) ≤ 4*z^2 + 6*z

theorem charge : H1 := by
  intro z hz N miss
  exact ⟨count z hz N miss,energy N⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257902_R1_H1_R1_H1_R1.H2 := by
  intro budget pairs cost z hz
  by_contra! miss
  obtain ⟨a,b⟩ := budget z hz (3*z.toNat) miss
  let D := ((range (3*z.toNat)).filter fun i => y 0 0 (i+1) < 0).card
  have h := pairs z hz
  have lower : 5*z + 3 ≤ 3*(D:ℤ) := by dsimp only [D]; omega
  change (D:ℤ)*(D+3:ℤ) ≤ 2 * ∑ i ∈ range (3*z.toNat+1), |x 0 0 i - (i:ℤ)| at b
  have sq := mul_self_le_mul_self (by omega : 0 ≤ 5*z+3) lower
  nlinarith [cost z hz, sq_nonneg z]

end OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H2_R1
