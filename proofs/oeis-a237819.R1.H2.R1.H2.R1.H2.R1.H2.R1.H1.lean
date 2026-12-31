import OMAReductions.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a237819.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @oneski
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/70ea347f41b26c96efffb695162b58f1d69943df/proofs/oeis-a237819.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
A Sophie Germain prime above q bounds r by consecutiveness. The resulting
m ≤ 92569 is covered by 172 blocks. A prime at most 31 below the start
of a block works throughout it, since 539 + 31 ≤ 2q.
-/

set_option maxRecDepth 8000 in
private theorem nextSG (q : ℕ) (lo : 300 < q) (hi : q ≤ 600) :
    ∃ t : ℕ, q < t ∧ t.Prime ∧ (2*t+1).Prime ∧ t^2 ≤ q^2 + 92568 := by
  by_cases h419 : q < 419
  · have hs := Nat.pow_le_pow_left (show 301 ≤ q by omega) 2
    exact ⟨419, by omega, by decide +kernel, by decide +kernel, by omega⟩
  by_cases h509 : q < 509
  · have hs := Nat.pow_le_pow_left (show 419 ≤ q by omega) 2
    exact ⟨509, by omega, by decide +kernel, by decide +kernel, by omega⟩
  by_cases h593 : q < 593
  · have hs := Nat.pow_le_pow_left (show 509 ≤ q by omega) 2
    exact ⟨593, by omega, by decide +kernel, by decide +kernel, by omega⟩
  have hs := Nat.pow_le_pow_left (show 593 ≤ q by omega) 2
  exact ⟨641, by omega, by decide +kernel, by decide +kernel, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a261625.R1.H2.R1.lean#L21-L27 (via LTS Wiki)
private theorem prime_of_coprime_sqrt_factorial {q : ℕ} (hq : 1 < q)
    (h : q.Coprime q.sqrt.factorial) : q.Prime := by
  by_contra hn
  have hs : q.minFac ≤ q.sqrt :=
    Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (by omega) hn)
  have hc := (Nat.coprime_factorial_iff (show q ≠ 1 by omega)).1 h
  exact (Nat.not_lt_of_ge hs) hc

-- Five bits per block, starting with the low bits of the numeral.
private def offset (i : ℕ) : ℕ :=
  (0x4852d4a42f184634a6a30e469485af18c2148db3a85290a4336842308463485e9c8c63185f968fe10842d08c2148c637a4211a5a1c8521186a16d4631a46948d21ae46d18c21184219a4210a463486a168d21084611a5f90a4219a4630bda3184210846118c391b4610b420 >>> (5*i)) % 32

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem primeBlocks : ∀ i : Fin 172, ∃ k : ℕ, k ≤ 31 ∧
    Nat.Prime (540 * i.val + 2 - k) := by
  have w : ∀ i : Fin 172,
      let k := offset i.val
      let p := 540 * i.val + 2 - k
      k ≤ 31 ∧ 1 < p ∧ Nat.gcd p p.sqrt.factorial = 1 := by
    decide +kernel
  intro i
  exact ⟨offset i.val, (w i).1, prime_of_coprime_sqrt_factorial (w i).2.1 (w i).2.2⟩

theorem OMA.solution : OMA.R_oeis_a237819_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro q r lo hi _ _ _ _ _ _ gap m hm upper
  obtain ⟨t, hqt, ht, ht', hsq⟩ := nextSG q lo hi
  have hrt : r ≤ t := by
    by_contra! h
    exact gap t hqt h ht ht'
  have hrs : r^2 ≤ t^2 := Nat.pow_le_pow_left hrt 2
  have bound : m ≤ 92569 := by omega
  obtain ⟨k, hk₁, hk⟩ := primeBlocks ⟨(m-2)/540, by omega⟩
  exact ⟨540*((m-2)/540)+2-k, hk, by omega, by omega⟩
