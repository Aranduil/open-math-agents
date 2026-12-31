import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Problem: oeis-a230668.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @JeremyDevs (statement), @DevinWatson, @josephabickel and
-- @lettucrisp (residue reductions), @walterreade (interval cutoffs).
-- Source: https://oeis.org/A230668
-- Source: https://lefttosolve.com/r/164723
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405822 (related argument for 83 mod 180)

open OMA.S_oeis_a230668

-- The two congruences fix the progression of starts modulo 360.
-- Its second number is divisible by 3. Check that this same number
-- fails the base two test in every block of the given range.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem badSecond :
    ∀ j : Fin 281, 2 ^ (101085 + 360 * j.val - 1) % (101085 + 360 * j.val) ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hm h8 _ allGood
  have r : m % 360 = 283 := by
    have r₁ : m % 360 % 180 = 103 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 180 ∣ 360), hm]
    have r₂ : m % 360 % 8 = 3 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 360), h8]
    have hlt := Nat.mod_lt m (by decide : 0 < 360)
    have hcases : m % 360 = 103 ∨ m % 360 = 283 := by omega
    rcases hcases with h | h
    · rw [h] at r₂
      contradiction
    · exact h
  have hd := Nat.mod_add_div m 360
  let j : Fin 281 := ⟨m / 360 - 280, by omega⟩
  have eq : 101085 + 360 * j.val = m + 2 := by
    change 101085 + 360 * (m / 360 - 280) = m + 2
    omega
  have hs : Good (m + 2) := allGood 1 (by decide)
  rcases hs with prime | ⟨_, test⟩
  · have dvd : 3 ∣ m + 2 := by omega
    exact Nat.not_prime_of_dvd_of_lt dvd (by decide) (by omega) prime
  · have hn := badSecond j
    rw [eq] at hn
    exact hn test
