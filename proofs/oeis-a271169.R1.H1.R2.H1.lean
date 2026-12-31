import OMAReductions.R_oeis_a271169_R1_H1_R2

/-!
A271169, finite part of @kumagi's Fourier reduction.
We cover every integer in the range, without the fifth-power-free restriction.
The bit at position n records reachability of n using the coefficients processed so far.
-/

namespace FifthCover

def extend (bits c : ℕ) : ℕ → ℕ
  | 0 => bits
  | j+1 => extend bits c j ||| (bits <<< (c * (j+1)^5))

theorem extract {bits c j n : ℕ} (h : (extend bits c j).testBit n = true) :
    ∃ x m : ℕ, bits.testBit m = true ∧ m + c*x^5 = n := by
  induction j with
  | zero => exact ⟨0, n, h, by simp⟩
  | succ j ih =>
    rw [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨j+1, _, h.2, Nat.sub_add_cancel h.1⟩

def cover : ℕ :=
  extend (extend (extend (extend (extend (extend (extend (extend
    1 1 15) 1 15) 2 13) 3 12) 4 12) 5 11) 7 10) 14 9

theorem full : cover &&& ((1 <<< 1000001) - 1) = ((1 <<< 1000001) - 1 : ℕ) := by
  decide +kernel

theorem allBits (n : ℕ) (hn : n ≤ 1000000) : cover.testBit n = true := by
  have h := congrArg (fun b : ℕ => b.testBit n) full
  simpa only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true (show n < 1000001 by omega), Bool.and_true] using h

end FifthCover

open FifthCover

theorem OMA.solution : OMA.R_oeis_a271169_R1_H1_R2.H1 := by
  intro n hn _
  have h := allBits n hn
  unfold cover at h
  obtain ⟨z, m0, h0, rfl⟩ := extract h
  obtain ⟨y, m1, h1, rfl⟩ := extract h0
  obtain ⟨x, m2, h2, rfl⟩ := extract h1
  obtain ⟨w, m3, h3, rfl⟩ := extract h2
  obtain ⟨v, m4, h4, rfl⟩ := extract h3
  obtain ⟨u, m5, h5, rfl⟩ := extract h4
  obtain ⟨t, m6, h6, rfl⟩ := extract h5
  obtain ⟨s, m7, h7, rfl⟩ := extract h6
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h7
  exact ⟨s, t, u, v, w, x, y, z, by simp [h7]⟩
