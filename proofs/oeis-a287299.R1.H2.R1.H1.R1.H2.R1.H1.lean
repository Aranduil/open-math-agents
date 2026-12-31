import OMAReductions.R_oeis_a287299_R1_H2_R1_H1_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex

/-!
A single gcd tests each candidate remainder b. With P the product of the primes
up to 109, gcd(b,P²) detects all repeated prime factors of b below 12100.
Requiring this gcd to be a nontrivial divisor of P also rules out primality
when b exceeds 109. Seven prime squares suffice on this interval.
-/

namespace SquarefreeRemainder

open OMA.S_oeis_a287299

private def P : ℕ := 279734996817854936178276161872067809674997230

private theorem product_eq : P = primorial 109 := by decide +kernel

private def test (b : ℕ) : Bool :=
  let g := b.gcd (P * P)
  109 < b && 1 < g && P % g == 0

private theorem valid {b : ℕ} (hi : b ≤ 12000) (h : test b = true) :
    IsNonprimeSquarefree b := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨lb, hg⟩, hm⟩ := h
  have hd : b.gcd (P * P) ∣ P := Nat.dvd_of_mod_eq_zero hm
  refine ⟨by omega, Nat.squarefree_iff_prime_squarefree.mpr ?_, ?_⟩
  · intro q hq hqb
    have le : q ≤ 109 := by
      have hb := Nat.le_of_dvd (by omega : 0 < b) hqb
      by_contra! hgt
      have := Nat.mul_le_mul (show 110 ≤ q by omega) (show 110 ≤ q by omega)
      omega
    have hqp : q ∣ P := by rw [product_eq]; exact hq.dvd_primorial_iff.mpr le
    have hsq : q * q ∣ P := (Nat.dvd_gcd hqb (mul_dvd_mul hqp hqp)).trans hd
    rw [product_eq] at hsq
    exact Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial 109) q hq hsq
  · intro hb
    have he : b = b.gcd (P * P) :=
      (hb.dvd_iff_eq (by omega)).mp (Nat.gcd_dvd_left _ _)
    have hd' : b ∣ P := he.dvd.trans hd
    rw [product_eq] at hd'
    exact (not_le_of_gt lb) (hb.dvd_primorial_iff.mp hd')

private def shifts : List ℕ := [11, 19, 5, 43, 53, 37, 41]

private def hit (n : ℕ) := shifts.any (fun p => test (n - p ^ 2))

private theorem cover : ∀ i : Fin 1500,
    hit (6002 + 4*i.val) && hit (6003 + 4*i.val) && hit (6004 + 4*i.val) := by
  decide +kernel

theorem decompose (n : ℕ) (lo : 6000 < n) (hi : n ≤ 12000) (hr : n % 4 ≠ 1) :
    ∃ p b : ℕ, p.Prime ∧ IsNonprimeSquarefree b ∧ n = p^2 + b := by
  let i : Fin 1500 := ⟨(n - 6001) / 4, by omega⟩
  have hv : i.val = (n - 6001) / 4 := rfl
  have h := cover i
  simp only [Bool.and_eq_true] at h
  have hh : hit n = true := by
    have hn : n = 6002 + 4*i.val ∨ n = 6003 + 4*i.val ∨ n = 6004 + 4*i.val := by omega
    rcases hn with e | e | e
    · exact e.symm ▸ h.1.1
    · exact e.symm ▸ h.1.2
    · exact e.symm ▸ h.2
  have hs : ∀ p ∈ shifts, Nat.Prime p ∧ p ^ 2 ≤ 6000 := by decide
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp hh
  obtain ⟨hprime, hle⟩ := hs p hp
  exact ⟨p, _, hprime, valid (by omega : n - p ^ 2 ≤ 12000) hb, by omega⟩

end SquarefreeRemainder

theorem OMA.solution : OMA.R_oeis_a287299_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact SquarefreeRemainder.decompose
