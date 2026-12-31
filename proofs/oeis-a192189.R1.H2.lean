import OMAReductions.R_oeis_a192189_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a192189_R1.H2 := by
  intro N hN p₀ hp0N hp03 hp0P
  let I x := ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ N ≤ p ∧ (x = 2 * p ∨ x = p + 2)
  have key : ∀ x, I x → ∃ y, I y ∧ x < y ∧ S_oeis_a192189.SemiprimeDerivative y x := by
    rintro x ⟨p, hp, h3, hNp, rfl | rfl⟩
    · obtain ⟨r, t, hr, ht, h, hq⟩ := hN p hNp hp
      have := hr.eq_two_or_odd
      have := ht.eq_two_or_odd
      have := hr.two_le
      have := ht.two_le
      obtain ⟨_, _⟩ : 3 ≤ r ∧ 3 ≤ t := by omega
      have : 2 * p + 3 ≤ r * t := by nlinarith
      exact ⟨_, ⟨_, hq, by omega, by omega, .inr (by omega)⟩, by omega,
        r, t, hr, ht, rfl, h.symm⟩
    · exact ⟨_, ⟨p, hp, h3, hNp, .inl rfl⟩, by omega, 2, p, Nat.prime_two, hp, rfl, add_comm _ _⟩
  choose! g hg using key
  let s : ℕ → ℕ := Nat.rec (2 * p₀) fun _ => g
  have hs : ∀ i, I (s i) := Nat.rec ⟨p₀, hp0P, hp03, hp0N, .inl rfl⟩ fun _ h => (hg _ h).1
  exact ⟨s, strictMono_nat_of_lt_succ fun i => (hg _ (hs i)).2.1, rfl, fun i => (hg _ (hs i)).2.2⟩
