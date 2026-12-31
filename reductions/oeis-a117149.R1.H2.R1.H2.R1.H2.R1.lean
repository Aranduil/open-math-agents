import OMAReductions.R_oeis_a117149_R1_H2_R1_H2_R1
import Mathlib

/-!
# A finite two-point test for drift
Credit: @Zihanbubu. Source: https://oeis.org/A117149.
The signed cost is 17 on odd entries, -17 on large even entries
and -15 on the other even entries. The remaining test only concerns
pairs of different times within a block. It does not distinguish a
signal from its negative, and does not assume a limiting distribution.
Both the block estimate and the conversion back to the original
one-sided drift are proved here.
-/

namespace OMA.R_oeis_a117149_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a117149
open Finset

def H1 : Prop :=
  ∀ (f : ℕ → ℤ), (∀ i, -17 ≤ f i ∧ f i ≤ 17) → ∀ n : ℕ,
    2048 * (∑ i ∈ range (n*1024), f i) ≤
      (∑ b ∈ range n, ∑ i ∈ range 1024, ∑ j ∈ (range 1024).erase i,
        f (b*1024+i) * f (b*1024+j)) + (n : ℤ)*1024*(1024+289)

def H2 : Prop :=
  let s := fun i : ℕ =>
    if traj i % 2 = 0 then (if 10 ≤ traj i then (-17 : ℤ) else -15) else 17
  ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧
    (∑ b ∈ range n, ∑ i ∈ range 1024, ∑ j ∈ (range 1024).erase i,
        s (b*1024+i) * s (b*1024+j)) ≤ (n : ℤ)*1024*223

private theorem block (g : ℕ → ℤ) (hg : ∀ i, -17 ≤ g i ∧ g i ≤ 17) (m : ℕ) :
    2048 * (∑ i ∈ range m, g i) ≤
      (∑ i ∈ range m, ∑ j ∈ (range m).erase i, g i * g j) +
      (m : ℤ)*289 + 1024^2 := by
  have expand : (∑ i ∈ range m, g i)^2 =
      (∑ i ∈ range m, ∑ j ∈ (range m).erase i, g i * g j) +
      ∑ i ∈ range m, g i * g i := by
    rw [sq, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, sum_erase_add _ _ hi]
  have diag : (∑ i ∈ range m, g i * g i) ≤ (m : ℤ)*289 := by
    calc
      _ ≤ ∑ _i ∈ range m, (289 : ℤ) := by
        refine sum_le_sum fun i _ => ?_
        obtain ⟨hl,hu⟩ := hg i
        nlinarith
      _ = _ := by simp
  linarith [sq_nonneg ((∑ i ∈ range m, g i) - 1024)]

theorem tally : H1 := by
  intro f hf n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := block (fun i => f (n*1024+i)) (fun i => hf _) 1024
    conv_rhs => lhs; rw [sum_range_succ]
    rw [Nat.succ_mul, sum_range_add]
    push_cast at h ⊢
    linarith

theorem main : H1 → H2 → OMA.R_oeis_a117149_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  let s := fun i : ℕ =>
    if traj i % 2 = 0 then (if 10 ≤ traj i then (-17 : ℤ) else -15) else 17
  let w := fun x : ℕ =>
    if x % 2 = 0 then (if 10 ≤ x then 17 else 16 : ℕ) else 0
  have hs (i : ℕ) : -17 ≤ s i ∧ s i ≤ 17 := by
    dsimp only [s]
    split_ifs <;> omega
  have total (k : ℕ) : (∑ i ∈ range k, s i) =
      17*(k : ℤ) - 2*((∑ i ∈ range k, w (traj i) : ℕ) : ℤ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,sum_range_succ,ih]
      have one : s k = 17 - 2*(w (traj k) : ℤ) := by
        dsimp only [s,w]
        split_ifs <;> norm_num
      rw [one]
      push_cast
      ring
  intro B
  obtain ⟨n,hn,c⟩ := h2 B
  have h := h1 s hs n
  rw [total] at h
  change (∑ b ∈ range n, ∑ i ∈ range 1024, ∑ j ∈ (range 1024).erase i,
      s (b*1024+i) * s (b*1024+j)) ≤ (n : ℤ)*1024*223 at c
  refine ⟨n*1024, ?_⟩
  change 8*(n*1024) + B ≤ ∑ i ∈ range (n*1024), w (traj i)
  omega

end OMA.R_oeis_a117149_R1_H2_R1_H2_R1_H2_R1
