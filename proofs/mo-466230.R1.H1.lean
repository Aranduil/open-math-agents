import OMAReductions.R_mo_466230_R1
import Mathlib

-- Credit: @srtsuch

-- Credit: @bigdegenenergy

namespace OMA.P_mo_466230_R1_H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 4489) && smallPrimes.all (fun d => decide (n ≤ d ∨ n % d ≠ 0))

private def isTwinFast (p : ℕ) : Bool :=
  isPrimeFast p && isPrimeFast (p + 2)

private lemma mem_smallPrimes_of_prime {q : ℕ} (hq : q.Prime) (hlt : q < 67) :
    q ∈ smallPrimes := by
  have h : ∀ n : Fin 67, n.val.Prime → n.val ∈ smallPrimes := by decide +kernel
  exact h ⟨q, hlt⟩ hq

private lemma prime_of_isPrimeFast {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨h2, hlt⟩, hdiv⟩
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hqp : n.minFac.Prime := Nat.minFac_prime hne1
  have hqdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hqsq : n.minFac * n.minFac ≤ n := by
    have h1 := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [sq] using h1
  have hqlt67 : n.minFac < 67 := by nlinarith
  have hqlt : n.minFac < n := by
    have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact hlt'
    · exact False.elim (hnp (heq ▸ hqp))
  have hmem : n.minFac ∈ smallPrimes := mem_smallPrimes_of_prime hqp hqlt67
  have hstep := hdiv n.minFac hmem
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hqdvd
  omega

private lemma twin_of_isTwinFast {p : ℕ} (h : isTwinFast p = true) :
    p.Prime ∧ (p + 2).Prime := by
  simp only [isTwinFast, Bool.and_eq_true] at h
  exact ⟨prime_of_isPrimeFast h.1, prime_of_isPrimeFast h.2⟩

private def checkEntry (m code : ℕ) : Bool :=
  let p := code / 2
  if code % 2 == 0 then
    decide (p ≤ m) && isTwinFast p && isTwinFast (m - p)
  else
    decide (6 ≤ m ∧ p ≤ m - 6) && isTwinFast p && isTwinFast (m - 6 - p)

private lemma target_of_checkEntry {m code : ℕ} (h : checkEntry m code = true) :
    (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m) ∨
    (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m - 6) := by
  unfold checkEntry at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := twin_of_isTwinFast h.1.2
    have hq := twin_of_isTwinFast h.2
    exact Or.inl ⟨code / 2, m - code / 2, hp.1, hp.2, hq.1, hq.2, by omega⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := twin_of_isTwinFast h.1.2
    have hq := twin_of_isTwinFast h.2
    exact Or.inr ⟨code / 2, m - 6 - code / 2, hp.1, hp.2, hq.1, hq.2, by omega⟩

private def checkChunk (base : ℕ) (codes : List ℕ) : Bool :=
  (List.range 50).all (fun j =>
    checkEntry (6 * (base + j) + 4) (codes.getD j 0))

private lemma chunk_sound {base : ℕ} {codes : List ℕ} (h : checkChunk base codes = true)
    {k : ℕ} (hk1 : base ≤ k) (hk2 : k < base + 50) :
    checkEntry (6 * k + 4) (codes.getD (k - base) 0) = true := by
  simp only [checkChunk, List.all_eq_true, List.mem_range] at h
  have h1 := h (k - base) (by omega)
  have heq : base + (k - base) = k := by omega
  simpa [heq] using h1

private def chunk0 : List ℕ :=
  [10, 10, 10, 22, 10, 22, 10, 22, 34, 10,
   22, 10, 22, 34, 35, 58, 10, 10, 22, 34,
   58, 58, 10, 22, 10, 22, 34, 142, 58, 10,
   22, 10, 10, 22, 34, 58, 58, 10, 22, 10,
   22, 34, 142, 58, 10, 22, 10, 22, 34, 214]

private lemma chunk0_ok : checkChunk 1 chunk0 = true := by decide +kernel

private def chunk1 : List ℕ :=
  [58, 10, 22, 34, 214, 58, 214, 10, 22, 34,
   118, 58, 142, 82, 394, 395, 118, 202, 142, 10,
   22, 10, 22, 34, 214, 58, 10, 22, 34, 274,
   58, 298, 82, 394, 395, 118, 10, 22, 34, 394,
   58, 274, 82, 214, 10, 22, 34, 142, 58, 10]

private lemma chunk1_ok : checkChunk 51 chunk1 = true := by decide +kernel

private def chunk2 : List ℕ :=
  [22, 34, 10, 22, 34, 82, 10, 22, 34, 10,
   22, 34, 82, 58, 694, 82, 214, 142, 118, 214,
   142, 274, 202, 214, 274, 202, 214, 622, 274, 275,
   298, 274, 562, 298, 10, 22, 10, 10, 22, 34,
   58, 58, 10, 22, 34, 118, 10, 22, 34, 35]

private lemma chunk2_ok : checkChunk 101 chunk2 = true := by decide +kernel

private def chunk3 : List ℕ :=
  [58, 118, 82, 142, 214, 118, 274, 142, 202, 214,
   298, 298, 202, 214, 274, 358, 298, 382, 274, 10,
   22, 10, 22, 34, 10, 22, 10, 22, 34, 454,
   58, 10, 22, 34, 35, 58, 214, 82, 214, 215,
   118, 10, 22, 34, 694, 58, 274, 82, 214, 694]

private lemma chunk3_ok : checkChunk 151 chunk3 = true := by decide +kernel

private def chunk4 : List ℕ :=
  [118, 394, 142, 274, 10, 22, 34, 202, 58, 59,
   82, 454, 10, 22, 10, 22, 10, 22, 34, 10,
   22, 34, 82, 58, 59, 82, 274, 142, 118, 214,
   142, 214, 202, 214, 274, 202, 214, 10, 22, 34,
   298, 10, 22, 34, 394, 58, 10, 10, 22, 34]

private lemma chunk4_ok : checkChunk 201 chunk4 = true := by decide +kernel

private def chunk5 : List ℕ :=
  [58, 58, 82, 82, 214, 118, 118, 142, 142, 274,
   538, 298, 202, 202, 214, 298, 358, 10, 22, 10,
   22, 34, 382, 58, 454, 82, 118, 10, 22, 34,
   142, 58, 10, 22, 34, 202, 10, 22, 34, 274,
   58, 118, 82, 142, 214, 118, 358, 10, 22, 34]

private lemma chunk5_ok : checkChunk 251 chunk5 = true := by decide +kernel

private def chunk6 : List ℕ :=
  [382, 58, 202, 82, 274, 1042, 118, 1642, 142, 394,
   298, 10, 10, 22, 34, 58, 58, 82, 82, 274,
   118, 10, 22, 34, 10, 22, 34, 82, 58, 214,
   82, 1138, 10, 22, 34, 142, 58, 10, 22, 34,
   202, 58, 382, 82, 394, 298, 10, 10, 22, 34]

private lemma chunk6_ok : checkChunk 301 chunk6 = true := by decide +kernel

private def chunk7 : List ℕ :=
  [58, 10, 22, 34, 10, 22, 10, 22, 34, 274,
   58, 298, 82, 118, 214, 118, 358, 142, 214, 274,
   202, 214, 10, 22, 34, 298, 58, 10, 22, 34,
   298, 58, 382, 82, 10, 22, 34, 382, 58, 10,
   22, 34, 562, 58, 214, 82, 10, 22, 34, 274]

private lemma chunk7_ok : checkChunk 351 chunk7 = true := by decide +kernel

private def chunk8 : List ℕ :=
  [58, 214, 82, 382, 394, 118, 214, 142, 298, 394,
   1042, 274, 202, 214, 454, 382, 394, 862, 274, 1654,
   298, 394, 862, 478, 10, 22, 34, 382, 58, 694,
   82, 10, 22, 34, 694, 58, 1198, 82, 1282, 1234,
   118, 214, 10, 22, 34, 1138, 58, 10, 22, 34]

private lemma chunk8_ok : checkChunk 401 chunk8 = true := by decide +kernel

private def chunk9 : List ℕ :=
  [1138, 10, 22, 34, 10, 22, 34, 82, 58, 214,
   82, 454, 142, 118, 10, 22, 10, 22, 34, 274,
   58, 214, 82, 118, 394, 118, 274, 142, 298, 394,
   202, 214, 202, 214, 454, 382, 274, 1642, 274, 1714,
   298, 454, 1642, 358, 10, 22, 34, 382, 58, 10]

private lemma chunk9_ok : checkChunk 451 chunk9 = true := by decide +kernel

private def chunk10 : List ℕ :=
  [22, 34, 622, 58, 694, 82, 1618, 922, 118, 1654,
   142, 214, 562, 862, 1654, 202, 214, 622, 298, 10,
   22, 34, 862, 58, 2554, 82, 394, 10, 22, 34,
   142, 58, 1642, 82, 2854, 202, 118, 862, 142, 143,
   562, 10, 10, 22, 34, 58, 58, 82, 82, 10]

private lemma chunk10_ok : checkChunk 501 chunk10 = true := by decide +kernel

private def chunk11 : List ℕ :=
  [22, 34, 142, 58, 10, 22, 34, 202, 58, 10,
   22, 10, 22, 34, 10, 22, 34, 82, 58, 2854,
   82, 214, 142, 118, 394, 142, 10, 10, 22, 34,
   58, 58, 82, 82, 694, 118, 118, 10, 22, 10,
   22, 34, 10, 22, 34, 82, 10, 22, 34, 274]

private lemma chunk11_ok : checkChunk 551 chunk11 = true := by decide +kernel

private def chunk12 : List ℕ :=
  [58, 118, 82, 142, 214, 118, 214, 142, 202, 214,
   562, 10, 22, 34, 274, 58, 298, 82, 274, 394,
   118, 358, 142, 382, 394, 358, 454, 10, 22, 34,
   838, 58, 862, 82, 694, 298, 10, 22, 34, 3214,
   58, 10, 22, 34, 214, 58, 694, 82, 454, 274]

private lemma chunk12_ok : checkChunk 601 chunk12 = true := by decide +kernel

private def chunk13 : List ℕ :=
  [118, 298, 10, 22, 10, 22, 34, 202, 58, 394,
   82, 118, 622, 118, 454, 142, 10, 22, 34, 10,
   22, 34, 82, 58, 10, 22, 34, 142, 58, 1234,
   82, 10, 22, 34, 394, 58, 214, 10, 22, 34,
   118, 58, 10, 22, 34, 358, 58, 202, 82, 83]

private lemma chunk13_ok : checkChunk 651 chunk13 = true := by decide +kernel

end OMA.P_mo_466230_R1_H1

open OMA.P_mo_466230_R1_H1 in
theorem OMA.solution : OMA.R_mo_466230_R1.H1 := by
  intro m hm10 hm4204 hm6
  let k := m / 6
  have hmk : m = 6 * k + 4 := by omega
  have hk1 : 1 ≤ k := by omega
  have hk700 : k ≤ 700 := by omega
  rw [hmk]
  by_cases h0 : k < 51
  · exact target_of_checkEntry (chunk_sound chunk0_ok (by omega) h0)
  by_cases h1 : k < 101
  · exact target_of_checkEntry (chunk_sound chunk1_ok (by omega) h1)
  by_cases h2 : k < 151
  · exact target_of_checkEntry (chunk_sound chunk2_ok (by omega) h2)
  by_cases h3 : k < 201
  · exact target_of_checkEntry (chunk_sound chunk3_ok (by omega) h3)
  by_cases h4 : k < 251
  · exact target_of_checkEntry (chunk_sound chunk4_ok (by omega) h4)
  by_cases h5 : k < 301
  · exact target_of_checkEntry (chunk_sound chunk5_ok (by omega) h5)
  by_cases h6 : k < 351
  · exact target_of_checkEntry (chunk_sound chunk6_ok (by omega) h6)
  by_cases h7 : k < 401
  · exact target_of_checkEntry (chunk_sound chunk7_ok (by omega) h7)
  by_cases h8 : k < 451
  · exact target_of_checkEntry (chunk_sound chunk8_ok (by omega) h8)
  by_cases h9 : k < 501
  · exact target_of_checkEntry (chunk_sound chunk9_ok (by omega) h9)
  by_cases h10 : k < 551
  · exact target_of_checkEntry (chunk_sound chunk10_ok (by omega) h10)
  by_cases h11 : k < 601
  · exact target_of_checkEntry (chunk_sound chunk11_ok (by omega) h11)
  by_cases h12 : k < 651
  · exact target_of_checkEntry (chunk_sound chunk12_ok (by omega) h12)
  exact target_of_checkEntry (chunk_sound chunk13_ok (by omega) (by omega))
