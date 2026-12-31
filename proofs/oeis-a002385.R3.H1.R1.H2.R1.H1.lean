import OMAReductions.R_oeis_a002385_R3_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
Check the prime index only for the four palindromic primes in (400, 800].
Their indices are 129, 134, 138 and 139. The first three are composite
and the last one is not a palindrome. No digit-gap hypothesis is needed.
-/

open OMA.S_oeis_a002385

private theorem count_eq (n : ℕ) :
    n.primeCounting = Nat.count (fun m => 2 ≤ m ∧ m.minFac = m) (n + 1) := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Nat.prime_def_minFac)

private theorem candidates (p : ℕ) (lo : 400 < p) (hi : p ≤ 800)
    (h : IsPalindromicPrime p) : p = 727 ∨ p = 757 ∨ p = 787 ∨ p = 797 := by
  have hrev := h.2.reverse_eq
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega),
      Nat.digits_eq_cons_digits_div (by decide) (by omega),
      Nat.digits_of_lt _ _ (by omega) (by omega)] at hrev
  have he : p % 10 = p / 10 / 10 := by
    simpa using (congrArg List.head? hrev.symm)
  have table : ∀ i < 400, (401 + i) % 10 = (401 + i) / 10 / 10 →
      (401 + i).minFac = 401 + i →
      401 + i = 727 ∨ 401 + i = 757 ∨ 401 + i = 787 ∨ 401 + i = 797 := by
    decide +kernel
  have hp := table (p - 401) (by omega)
  rw [show 401 + (p - 401) = p by omega] at hp
  exact hp he (Nat.prime_def_minFac.mp h.1).2

theorem OMA.solution : OMA.R_oeis_a002385_R3_H1_R1_H2_R1.H1 := by
  intro p lo hi _ _ h
  have hind := h.2
  rw [count_eq] at hind
  rcases candidates p lo hi h.1 with rfl | rfl | rfl | rfl <;>
    revert hind <;> unfold IsPalindromicPrime <;> decide +kernel
