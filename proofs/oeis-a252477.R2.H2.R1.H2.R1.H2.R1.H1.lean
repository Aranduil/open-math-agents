import OMAReductions.R_oeis_a252477_R2_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
On this interval every square has a prime at most 58 below it and
a prime at most 108 above it. We check coprimality with 1200! since
all the tested numbers lie strictly below 1201². Thus the conclusion
holds even without the assumption that q exceeds m(m+1).
-/

namespace OMA.SquareWindows

private theorem from_sieve {n : ℕ} (lo : 2 ≤ n) (hi : n < 1201 ^ 2)
    (h : Nat.gcd n (Nat.factorial 1200) = 1) : Nat.Prime n := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hs hdn
  have hbound : n.sqrt < 1201 := Nat.sqrt_lt.mpr hi
  have dvd := Nat.dvd_gcd hdn (Nat.dvd_factorial (by omega) (show d ≤ 1200 by omega))
  rw [h] at dvd
  have := Nat.eq_one_of_dvd_one dvd
  omega

set_option maxRecDepth 8192 in
private theorem sieve : ∀ i : Fin 600,
    let a := (601 + i.val) ^ 2
    (∃ j : Fin 58, Nat.gcd (a - (j.val + 1)) (Nat.factorial 1200) = 1) ∧
    (∃ j : Fin 108, Nat.gcd (a + (j.val + 1)) (Nat.factorial 1200) = 1) := by
  decide +kernel

end OMA.SquareWindows

open OMA.SquareWindows in
theorem OMA.solution : OMA.R_oeis_a252477_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m q lo hi _ _ _ _ gap
  have hsq : 601 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left lo 2
  have hu : m ^ 2 ≤ 1200 ^ 2 := Nat.pow_le_pow_left hi 2
  have h := sieve ⟨m - 601, by omega⟩
  dsimp only at h
  rw [show 601 + (m - 601) = m by omega] at h
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := h
  have hq : q ≤ m ^ 2 + (k.val + 1) := by
    by_contra! hgt
    exact gap _ (by omega) hgt (from_sieve (by omega) (by omega) hk)
  exact ⟨m ^ 2 - (j.val + 1), from_sieve (by omega) (by omega) hj, by omega, by omega⟩
