import OMAStatements.S_oeis_a087734
import Mathlib

open OMA.S_oeis_a087734

private lemma fstep (m b : ℕ) (hm : 1 ≤ m) (hb : b ≤ 1) : f (2 * m + b) = 2 * f m + (1 - b) := by
  have sz : Nat.size (2 * m + b) = Nat.size m + 1 := by
    have h1 := Nat.lt_size_self m; have hs : 0 < Nat.size m := Nat.size_pos.mpr hm
    obtain ⟨s, hs'⟩ : ∃ s, Nat.size m = s + 1 := ⟨Nat.size m - 1, by omega⟩
    have h2 : 2 ^ s ≤ m := Nat.lt_size.mp (by omega)
    rw [hs'] at h1 ⊢
    have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    have : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by ring
    exact le_antisymm (Nat.size_le.mpr (by omega)) (Nat.succ_le_of_lt (Nat.lt_size.mpr (by omega)))
  unfold f; rw [sz, pow_succ]; have := Nat.lt_size_self m; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a087734.main := by
  refine ⟨by simp [a, f], by simp [a, f], fun n hn => ?_⟩
  have step (m b : ℕ) (hm : 1 ≤ m) (hb : b ≤ 1) : (a (2 * m + b) : ℤ) = 2 * a m + b - fr (2 * m + b) := by
    have hfn := fstep m b hm hb
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = 0 := by simp [f]
    unfold a; rw [hfn]
    rcases Nat.eq_zero_or_pos (f m) with hF | hF
    · have hm1 : m + 1 = 2 ^ Nat.size m := by have := Nat.lt_size_self m; unfold f at hF; omega
      rw [hF, hf0]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · rw [show fr (2 * m + 0) = 0 from if_neg fun ⟨k, _, hk⟩ => by rcases k with _ | k <;> simp [pow_succ] at hk <;> omega]
        simp [hf1]
      · have hlt : Nat.size m + 1 < 2 ^ (Nat.size m + 1) := Nat.lt_two_pow_self
        rw [show fr (2 * m + 1) = 1 from if_pos ⟨Nat.size m + 1, by rw [pow_succ] at hlt; omega, by rw [pow_succ]; omega⟩]
        simp [hf0]
    · rw [fstep (f m) (1 - b) hF (by omega), Nat.sub_sub_self hb,
        show fr (2 * m + b) = 0 from if_neg fun ⟨k, _, hk⟩ => by
          have := Nat.lt_size_self (2 * m + b)
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.size_le.mpr (show 2 * m + b < 2 ^ k by omega))
          have : f (2 * m + b) = 0 := by unfold f; omega
          omega]
      push_cast; ring
  have := step (n / 2) (n % 2) (by omega) (by omega)
  rwa [Nat.div_add_mod n 2] at this
