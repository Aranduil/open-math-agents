import OMAReductions.R_oeis_a055190_R1_H2_R1_H2_R1
import Mathlib

/-!
# A square-root mesh for the diagonal deficit of A055190
Credit: @Zihanbubu. Source: https://oeis.org/A055190.
The noun in every adjective-noun pair prevents a label above the
diagonal from ever falling back. Thus the deficit can increase by at most
one per step. A large peak would cost an entire preceding aligned block.
H1 is proved here. H2 asks for block totals only and remains open.
This concerns the count in @qtyan0721's reduction, not the jump estimate.
-/

namespace OMA.R_oeis_a055190_R1_H2_R1_H2_R1_H1_R1
open OMA.S_oeis_a055190
open Finset

def H1 : Prop :=
  let D (t : ℕ) := ((Ico 1 t).filter fun v => (written t).count v ≤ t).card
  ∀ t, D (t+1) ≤ D t + 1

def H2 : Prop :=
  let D (t : ℕ) := ((Ico 1 t).filter fun v => (written t).count v ≤ t).card
  ∀ r b e : ℕ, 12 ≤ r → b = r / 6 → b ∣ e →
    r^2 < e + b → e < (r+1)^2 →
      (∑ i ∈ range b, D (e-1-i)) ≤ b * (r+1-2*b)

theorem persistent : H1 := by
  intro t
  let S (j : ℕ) := (Ico 1 j).filter fun v => (written j).count v ≤ j
  change (S (t+1)).card ≤ (S t).card + 1
  suffices S (t+1) ⊆ insert t (S t) from
    (card_le_card this).trans (card_insert_le _ _)
  intro v hv
  by_cases he : v = t
  · exact mem_insert.mpr (.inl he)
  refine mem_insert.mpr (.inr ?_)
  obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
  obtain ⟨hpos,hlt⟩ := mem_Ico.mp hv1
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos,by omega⟩,?_⟩
  by_contra! h
  have hmem : v ∈ written t := List.count_pos_iff.mp (by omega)
  have hadd : v ∈ nextSeg (written t) := by
    unfold nextSeg
    exact List.mem_flatMap.mpr ⟨v, by simpa using hmem, by simp⟩
  have hinc := List.count_pos_iff.mpr hadd
  rw [written, List.count_append] at hv2
  omega

theorem main : H1 → H2 → OMA.R_oeis_a055190_R1_H2_R1_H2_R1.H1 := by
  intro step avg m hm
  let D (t : ℕ) := ((Ico 1 t).filter fun v => (written t).count v ≤ t).card
  change ∀ t, D (t+1) ≤ D t + 1 at step
  let r := m.sqrt
  let b := r / 6
  let e := m - m % b
  have lo : r^2 ≤ m := Nat.sqrt_le' m
  have hi : m < (r+1)^2 := Nat.lt_succ_sqrt' m
  have hr : 12 ≤ r := by
    by_contra! h
    have := Nat.pow_le_pow_left (show r+1 ≤ 12 by omega) 2
    omega
  have hb : 0 < b := by omega
  have rem := Nat.mod_lt m hb
  have hdiv : b ∣ e := by
    refine ⟨m / b, ?_⟩
    dsimp [e]
    have := Nat.mod_add_div m b
    omega
  have upper := avg r b e hr rfl hdiv (by omega) (by omega)
  have growth (t n : ℕ) (h : t ≤ n) : D n ≤ D t + (n - t) := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih => have := step n; omega
  suffices D m ≤ r from (Nat.pow_le_pow_left this 2).trans lo
  by_contra! peak
  have lower : b * (r+1-2*b+1) ≤ ∑ i ∈ range b, D (e-1-i) := by
    calc
      _ = ∑ _i ∈ range b, (r+1-2*b+1) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i h
        have := mem_range.mp h
        have := growth (e-1-i) m (by omega)
        omega
  exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hb).not_ge (lower.trans upper)

end OMA.R_oeis_a055190_R1_H2_R1_H2_R1_H1_R1
