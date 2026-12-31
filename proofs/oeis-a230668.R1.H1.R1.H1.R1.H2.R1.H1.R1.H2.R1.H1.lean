import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Problem: oeis-a230668.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @JeremyDevs (statement), @DevinWatson, @josephabickel,
-- @lettucrisp (residue reductions), @walterreade (interval cutoffs).
-- Source: https://oeis.org/A230668 and https://lefttosolve.com/r/159623

open OMA.S_oeis_a230668

/- For m = 83 mod 180, the middle term m + 4 is divisible by 3.
   It also fails the base two test in this band. We check the entire
   progression, independently of the preliminary small divisor filters. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem middle :
    ∀ j : Fin 283, 2 ^ (51207 + 180 * j.val - 1) % (51207 + 180 * j.val) ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi hm _ hall
  have hd := Nat.mod_add_div m 180
  let j : Fin 283 := ⟨m / 180 - 284, by omega⟩
  have eq : 51207 + 180 * j.val = m + 4 := by
    change 51207 + 180 * (m / 180 - 284) = m + 4
    omega
  have hmid : Good (m + 4) := hall 2 (by decide)
  rcases hmid with prime | ⟨_, test⟩
  · have dvd : 3 ∣ m + 4 := by omega
    exact Nat.not_prime_of_dvd_of_lt dvd (by decide) (by omega) prime
  · have nd := middle j
    rw [eq] at nd
    exact nd test
