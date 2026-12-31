import OMAReductions.R_oeis_a230030_R1_H1_R1
import Mathlib

/-!
# Splitting the quinary 0/1-digit step of A230030 at k = 10000

For 1 ≤ k ≤ 10000 the number 25k^2 + 2k has a base-5 digit at least 2 (found by the kernel among
the lowest 16 digits), so only k = 0 satisfies the hypothesis, and it gives
25k + 1 = 1. This range is H1_holds. The tail k > 10000 is H2.
-/

namespace OMA.R_oeis_a230030_R1_H1_R1_H1_R1

/-- Some base-5 digit among the lowest `f` is at least 2. -/
private def anyBig : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => decide (1 < n % 5) || anyBig f (n / 5)

private theorem anyBig_sound : ∀ (f n : ℕ), anyBig f n = true → ∃ d ∈ Nat.digits 5 n, 1 < d
  | 0, _, h => by simp [anyBig] at h
  | f + 1, n, h => by
    simp only [anyBig, Bool.or_eq_true, decide_eq_true_eq] at h
    have hn : n ≠ 0 := by
      rintro rfl
      rcases h with h | h
      · simp at h
      · simp [anyBig_zero_zero f] at h
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]
    rcases h with h | h
    · exact ⟨n % 5, List.mem_cons_self .., h⟩
    · obtain ⟨d, hd, hlt⟩ := anyBig_sound f (n / 5) h
      exact ⟨d, List.mem_cons_of_mem _ hd, hlt⟩
where
  anyBig_zero_zero : ∀ f, anyBig f 0 = false
    | 0 => rfl
    | f + 1 => by simp [anyBig, anyBig_zero_zero f]

/-- Every k in 1..n has a big digit in 25k^2 + 2k. -/
private def allK : ℕ → Bool
  | 0 => true
  | k + 1 => allK k && anyBig 16 (25 * (k + 1) ^ 2 + 2 * (k + 1))

private theorem allK_sound : ∀ n, allK n = true → ∀ k, 1 ≤ k → k ≤ n →
    anyBig 16 (25 * k ^ 2 + 2 * k) = true
  | 0, _, k, h1, h2 => by omega
  | n + 1, h, k, h1, h2 => by
    simp only [allK, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · exact allK_sound n h.1 k h1 (by omega)
    · have : k = n + 1 := by omega
      subst this
      exact h.2

set_option maxHeartbeats 8000000 in
private theorem table : allK 10000 = true := by
  set_option maxRecDepth 200000 in decide +kernel

/-- The finite range k ≤ 10000. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 10000 → (∀ d ∈ Nat.digits 5 (25*k^2 + 2*k), d ≤ 1) →
  25*k+1 = 1 ∨ 25*k+1 = 6132750376 ∨ ∃ j : ℕ,
    25*k+1 = 25*(5^(j+4))^4+15*(5^(j+4))^3+3*5^(j+4)+1-4*(5^(j+4))^2

/-- The tail k > 10000. -/
def H2 : Prop := ∀ k : ℕ, 10000 < k → (∀ d ∈ Nat.digits 5 (25*k^2 + 2*k), d ≤ 1) →
  25*k+1 = 1 ∨ 25*k+1 = 6132750376 ∨ ∃ j : ℕ,
    25*k+1 = 25*(5^(j+4))^4+15*(5^(j+4))^3+3*5^(j+4)+1-4*(5^(j+4))^2

theorem H1_holds : H1 := by
  intro k hk hd
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · left
    omega
  · obtain ⟨d, hmem, hlt⟩ := anyBig_sound 16 _ (allK_sound 10000 table k hpos hk)
    exact absurd (hd d hmem) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a230030_R1_H1_R1.H1 := by
  intro h1 h2 k hd
  by_cases hb : k ≤ 10000
  · exact h1 k hb hd
  · exact h2 k (by omega) hd

end OMA.R_oeis_a230030_R1_H1_R1_H1_R1
