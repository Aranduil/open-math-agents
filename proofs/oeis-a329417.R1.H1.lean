import OMAReductions.R_oeis_a329417_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a329417_R1.H1 := by
  intro n he hn hnp hs
  have ho : Odd (n-1) := ⟨n/2-1, by omega⟩
  have hn1 : (1:ℕ) ≤ n := by omega
  have hr : ∀ i ∈ Finset.Ico 1 n, n-i ∈ Finset.Ico 1 n := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  have hi : ∀ i ∈ Finset.Ico 1 n, n-(n-i) = i := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    omega
  have hsum : (∑ i ∈ Finset.Ico 1 n, (i : ZMod n) ^ (n-1)) =
      -(∑ i ∈ Finset.Ico 1 n, (i : ZMod n) ^ (n-1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun i _ => n-i) (fun i _ => n-i) hr hr hi hi ?_
    intro i h
    have hi' := (Finset.mem_Ico.mp h).2.le
    rw [Nat.cast_sub hi', ZMod.natCast_self, zero_sub, ho.neg_pow, neg_neg]
  have hcast := congrArg (fun k : ℕ => (k : ZMod n)) hs
  rw [ZMod.natCast_mod, Nat.cast_sum, Nat.cast_sub hn1, ZMod.natCast_self,
    Nat.cast_one, zero_sub] at hcast
  simp only [Nat.cast_pow] at hcast
  rw [hcast, neg_neg] at hsum
  have hz : ((2:ℕ) : ZMod n) = 0 := by
    rw [show (2:ℕ) = 1+1 by decide, Nat.cast_add, Nat.cast_one]
    nth_rw 1 [← hsum]
    exact neg_add_cancel _
  have hd := (ZMod.natCast_eq_zero_iff 2 n).mp hz
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  apply hnp
  rw [show n = 2 by omega]
  exact Nat.prime_two
