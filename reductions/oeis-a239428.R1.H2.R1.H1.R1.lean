import OMAReductions.R_oeis_a239428_R1_H2_R1
import Mathlib

/-!
# Adjacent pairs in three consecutive sumsets
Credit: @Zihanbubu. Source: https://oeis.org/A239428.
Take disjoint pairs of possible small summands. Their reflected
partners also come in pairs. The four sums lie on three consecutive
diagonals. We prove the counting inequality and the two initial
blocks. The support and adjacent-pair tests remain open.
Parent: https://github.com/lefttosolve2/open-math-agents/pull/386638
-/

namespace OMA.R_oeis_a239428_R1_H2_R1_H1_R1
open OMA.S_oeis_a239428
open Finset

private lemma paired (m s : ℕ) (hs : 2*s ≤ m/2) :
    let P := fun k => if (intervalCount k).Prime then 1 else 0
    (∑ i ∈ range s, (P (2*i+1)*P (m-(2*i+1)) + P (2*i+2)*P (m-(2*i+2)))) ≤ a m := by
  let P := fun k => if (intervalCount k).Prime then 1 else 0
  let F := fun k => P k * P (m-k)
  have split (t : ℕ) :
      (∑ i ∈ range t, (F (2*i+1)+F (2*i+2))) =
        ∑ i ∈ range (2*t), F (i+1) := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_succ, sum_range_succ _ (2*t),
        add_assoc]
  have eq : (∑ i ∈ range (2*s), F (i+1)) = ∑ k ∈ Icc 1 (2*s), F k := by
    apply sum_bij' (fun i _ => i+1) (fun k _ => k-1)
    all_goals intro i hi
    all_goals first | rfl | (simp only [mem_Icc, mem_range] at hi ⊢; omega)
  change (∑ i ∈ range s, (F (2*i+1)+F (2*i+2))) ≤ _
  rw [split,eq]
  refine (sum_le_sum_of_subset (show Icc 1 (2*s) ⊆ Icc 1 (m/2) from
    fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans hs⟩)).trans ?_
  have h : (∑ k ∈ Icc 1 (m/2), if (intervalCount k).Prime ∧
      (intervalCount (m-k)).Prime then 1 else 0) = a m := by
    rw [sum_boole]
    simp [a]
  rw [← h]
  apply sum_le_sum
  intro k _
  by_cases x : (intervalCount k).Prime <;>
    by_cases y : (intervalCount (m-k)).Prime <;> simp [F,P,x,y]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private lemma seeds : 6 ≤ a 53 + a 54 + a 55 ∧ 6 ≤ a 56 + a 57 + a 58 := by
  decide +kernel

/-- Pairs of adjacent slots give a lower bound by a single convolution. -/
def H1 : Prop := ∀ n : ℕ,
  let P := fun k => if (intervalCount k).Prime then 1 else 0
  (∑ i ∈ range (n/4), (P (2*i+1)+P (2*i+2))*(P (n-(2*i+1))+P (n-2*i))) ≤
    a n + a (n+1) + a (n+2)

/-- At least five matches of the coarsened supports. -/
def H2 : Prop := ∀ j : ℕ,
  let n := 59+3*j
  let G := fun k => (intervalCount k).Prime
  5 ≤ #{i ∈ range (n/4) | (G (2*i+1) ∨ G (2*i+2)) ∧ (G (n-(2*i+1)) ∨ G (n-2*i))}

/-- A run of length two on one side meeting the support on the other. -/
def H3 : Prop := ∀ j : ℕ,
  let n := 59+3*j
  let G := fun k => (intervalCount k).Prime
  ∃ i ∈ range (n/4),
    (G (2*i+1) ∧ G (2*i+2) ∧ (G (n-(2*i+1)) ∨ G (n-2*i))) ∨
    ((G (2*i+1) ∨ G (2*i+2)) ∧ G (n-(2*i+1)) ∧ G (n-2*i))

theorem squares : H1 := by
  intro n
  let P := fun k => if (intervalCount k).Prime then 1 else 0
  let F := fun m i : ℕ => P (2*i+1)*P (m-(2*i+1)) + P (2*i+2)*P (m-(2*i+2))
  have single (m : ℕ) (h : n ≤ m) : (∑ i ∈ range (n/4), F m i) ≤ a m :=
    paired m (n/4) (by omega)
  have total := add_le_add (add_le_add (single n le_rfl) (single (n+1) (by omega)))
    (single (n+2) (by omega))
  rw [← sum_add_distrib, ← sum_add_distrib] at total
  refine le_trans (sum_le_sum ?_) total
  intro i hi
  rw [mem_range] at hi
  change (P (2*i+1)+P (2*i+2))*(P (n-(2*i+1))+P (n-2*i)) ≤ _
  unfold F
  rw [show n+1-(2*i+1) = n-2*i by omega, show n+1-(2*i+2) = n-(2*i+1) by omega,
      show n+2-(2*i+2) = n-2*i by omega]
  simp only [add_mul,mul_add]
  omega

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a239428_R1_H2_R1.H1 := by
  intro pack many adjacent j
  match j with
  | 0 => exact seeds.1
  | 1 => exact seeds.2
  | t+2 =>
    let n := 59+3*t
    let G := fun k => (intervalCount k).Prime
    let P := fun k => if (intervalCount k).Prime then 1 else 0
    let U := (range (n/4)).filter (fun i =>
      (G (2*i+1) ∨ G (2*i+2)) ∧ (G (n-(2*i+1)) ∨ G (n-2*i)))
    obtain ⟨b,hb,pair⟩ := adjacent t
    have size : 5 ≤ U.card := many t
    have lower (i : ℕ) (hi : i ∈ range (n/4)) :
        (if i ∈ U then 1 else 0) + (if i = b then 1 else 0) ≤
          (P (2*i+1)+P (2*i+2))*(P (n-(2*i+1))+P (n-2*i)) := by
      have gp (k : ℕ) (h : G k) : 1 ≤ P k := by simp [P,show (intervalCount k).Prime from h]
      have two (x y : ℕ) (h : G x ∨ G y) : 1 ≤ P x + P y := by
        rcases h with h|h <;> have := gp _ h <;> omega
      by_cases e : i = b
      · subst i
        have lr : 2 ≤ (P (2*b+1)+P (2*b+2))*(P (n-(2*b+1))+P (n-2*b)) := by
          rcases pair with ⟨x,y,z⟩|⟨z,x,y⟩
          · exact Nat.mul_le_mul (add_le_add (gp _ x) (gp _ y)) (two _ _ z)
          · exact Nat.mul_le_mul (two _ _ z) (add_le_add (gp _ x) (gp _ y))
        refine le_trans ?_ lr
        split_ifs <;> decide
      rw [if_neg e,add_zero]
      split
      · rename_i h
        have v := (mem_filter.mp h).2
        exact Nat.mul_le_mul (two _ _ v.1) (two _ _ v.2)
      · exact Nat.zero_le _
    have all := sum_le_sum lower
    rw [sum_add_distrib, sum_boole, sum_boole] at all
    simp only [Nat.cast_id] at all
    have sub : U ⊆ range (n/4) := filter_subset _ _
    have hs : (range (n/4)).filter (fun i => i ∈ U) = U := by
      ext i
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun h => sub h)
    have he : (range (n/4)).filter (fun i => i = b) = {b} := by
      ext i
      simp only [mem_filter,mem_singleton]
      exact and_iff_right_of_imp (fun h => h.symm ▸ hb)
    rw [hs,he,card_singleton] at all
    rw [show 53+3*(t+2) = n by unfold n; omega,
        show 54+3*(t+2) = n+1 by unfold n; omega,show 55+3*(t+2) = n+2 by unfold n; omega]
    exact (show 6 ≤ U.card+1 by omega).trans (all.trans (pack n))

end OMA.R_oeis_a239428_R1_H2_R1_H1_R1
