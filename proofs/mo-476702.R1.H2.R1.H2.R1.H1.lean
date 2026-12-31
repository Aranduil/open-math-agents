import OMAReductions.R_mo_476702_R1_H2_R1_H2_R1
import Mathlib

-- Source: https://mathoverflow.net/questions/476702
-- Credit: @retiredrats
-- For 300 < p ≤ 600 and n ≥ 2p, every factorial beyond the
-- common cutoff 600 is a multiple of 600!. The single gcd below
-- therefore rules out even divisibility, without maximality.

namespace Prefix600

open Finset

def A (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, k.factorial

lemma A_zero : A 0 = 0 := by simp [A]

lemma A_succ (n : ℕ) : A (n+1) = A n + (n+1).factorial := by
  have hi : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  unfold A
  rw [hi,sum_insert (by simp),Nat.add_comm]

lemma stable (k n : ℕ) (h : k ≤ n) : A n ≡ A k [MOD k.factorial] := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.ModEq.rfl
  | succ n hn ih =>
    rw [A_succ]
    have hz := Nat.modEq_zero_iff_dvd.mpr (Nat.factorial_dvd_factorial (show k ≤ n+1 by omega))
    exact (ih.add hz).trans (by rw [Nat.add_zero])

-- The accumulator records (j!, A(j)) after j steps.
def walk : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (1,0) fun j t =>
    let f := (j+1)*t.1
    (f, t.2+f)

theorem walk_spec (j : ℕ) : walk j = (j.factorial, A j) := by
  induction j with
  | zero => rw [Nat.factorial_zero, A_zero]; rfl
  | succ j h =>
    change ((j+1)*(walk j).1, (walk j).2+(j+1)*(walk j).1) = _
    rw [h,A_succ,Nat.factorial_succ]

set_option maxRecDepth 12000 in
theorem common (n : ℕ) (h : 600 ≤ n) :
    Nat.gcd (A n) (Nat.factorial 600) = 99 := by
  have hc : Nat.gcd (walk 600).2 (walk 600).1 = 99 := by decide +kernel
  rw [(stable 600 n h).gcd_eq]
  rw [walk_spec] at hc
  exact hc

theorem exclude (p n : ℕ) (hl : 300 < p) (hh : p ≤ 600) (hn : 2*p ≤ n) :
    ¬ p ∣ A n := by
  intro hd
  have hd' := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hh)
  rw [common n (by omega)] at hd'
  have := Nat.le_of_dvd (by decide : 0 < 99) hd'
  omega

end Prefix600

theorem OMA.solution : OMA.R_mo_476702_R1_H2_R1_H2_R1.H1 := by
  intro p hl hh _ n _ hn hd _
  exact False.elim (Prefix600.exclude p n hl hh hn hd)
