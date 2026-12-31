import OMAReductions.R_oeis_a276522_R2
import Mathlib

open OMA.S_oeis_a276522

/-
# A uniform choice of two reflection bands
Credit: @retiredrats
Source: https://oeis.org/A276522

Take P the largest power of three at most n/2. In the even case
the three possible centers are 2P, 4P and 6P. The last one simply
uses 3P at the next scale. In the odd case use 3P and 5P.
-/

theorem OMA.solution : OMA.R_oeis_a276522_R2.H2 := by
  intro n c big hc
  let k := Nat.log 3 (n/2)
  have u : 3^k ≤ n/2 := Nat.pow_log_le_self 3 (by omega)
  have v : n/2 < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hk : 12 ≤ k := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0 < 3) (show k+1 ≤ 12 by omega)
    omega
  rw [pow_succ] at v
  rcases hc with rfl|rfl
  · by_cases low : 3*n ≤ 8*3^k
    · exact ⟨k,1,hk,.inl rfl,by omega,by omega⟩
    by_cases mid : 3*n ≤ 16*3^k
    · exact ⟨k,3,hk,.inr rfl,by omega,by omega⟩
    · exact ⟨k+1,1,by omega,.inl rfl,by rw [pow_succ 3 k];omega,by rw [pow_succ 3 k];omega⟩
  · by_cases low : n ≤ 4*3^k
    · exact ⟨k,1,hk,.inl rfl,by omega,by omega⟩
    · exact ⟨k,3,hk,.inr rfl,by omega,by omega⟩
