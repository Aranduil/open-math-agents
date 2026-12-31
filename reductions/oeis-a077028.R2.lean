import OMAStatements.S_oeis_a077028

-- Reduction oeis-a077028.R2 of A077028: The rascal triangle, read by rows: T(n,k) (n >= 0, 0 <= k <= n) = k(n-k) + 1.
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a077028_R2

open Finset

/-- In the left half of a row, more than half of the columns surviving
trial division up to the square root of n survive up to n^(2/3). -/
def H1 : Prop :=
  ∀ n : ℕ, 205 ≤ n →
    let U := (Icc 1 (n/2)).filter fun k => n < (k*(n-k)+1).minFac^2
    let V := (Icc 1 (n/2)).filter fun k => n^2 < (k*(n-k)+1).minFac^3
    U.card < 2 * V.card

/-- Count square offsets d for which n²+4-d² is four times a product
of two primes, both exceeding n^(2/3). These account for at most half
of the columns surviving the first sieve. -/
def H2 : Prop :=
  ∀ n : ℕ, 205 ≤ n →
    let U := (Icc 1 (n/2)).filter fun k => n < (k*(n-k)+1).minFac^2
    let B := (range n).filter fun d =>
      ∃ p ∈ range (n^2), ∃ q ∈ range (n^2),
        p.Prime ∧ q.Prime ∧ p ≤ q ∧ n^2 < p^3 ∧ d^2+4*(p*q) = n^2+4
    2 * B.card ≤ U.card

/-- Only a product of exactly two primes can survive the second
sieve without being prime. -/
theorem two_factors {n m : ℕ} (hm : 1 < m) (hlt : m < n^2)
    (hrough : n^2 < m.minFac^3) (hc : ¬ m.Prime) :
    ∃ r ∈ range (n^2), ∃ s ∈ range (n^2),
      r.Prime ∧ s.Prime ∧ r ≤ s ∧ n^2 < r^3 ∧ r*s = m := by
  let r := m.minFac
  let s := m / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hc
  have he : r*s = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hs : s.Prime := by
    have hs2 : 2 ≤ s := hr.two_le.trans hrs
    by_contra h
    have hd : s.minFac ∣ m := dvd_trans (Nat.minFac_dvd s) (he ▸ dvd_mul_left s r)
    have hrm : r ≤ s.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le hd
    have hl := (Nat.pow_le_pow_left hrm 2).trans (Nat.minFac_sq_le_self (by omega) h)
    have bad : r^3 ≤ m := by
      rw [show r^3 = r*r^2 by ring, ← he]
      exact Nat.mul_le_mul_left r hl
    exact hlt.not_ge (hrough.le.trans bad)
  have sl : s < n^2 := (Nat.div_le_self m r).trans_lt hlt
  exact ⟨r,mem_range.mpr (hrs.trans_lt sl),s,mem_range.mpr sl,hr,hs,hrs,hrough,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem small (n : ℕ) (hlt : n < 205) (h0 : n ≠ 0) (h1 : n ≠ 1)
    (h6 : n ≠ 6) (h30 : n ≠ 30) (h54 : n ≠ 54) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * (n - k) + 1) := by
  interval_cases n
  · contradiction
  · contradiction
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 2)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 3)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 5)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 5)⟩
  · contradiction
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 7)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 13)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 19)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 17)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 11)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 37)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 13)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 41)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 37)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 29)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 17)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 73)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 19)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 37)⟩
  · exact ⟨9, by decide, (by norm_num : Nat.Prime 109)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 41)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 23)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 109)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 47)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 89)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 73)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 53)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 29)⟩
  · contradiction
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 31)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 61)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 163)⟩
  · exact ⟨10, by decide, (by norm_num : Nat.Prime 241)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 67)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 181)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 37)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 73)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 109)⟩
  · exact ⟨8, by decide, (by norm_num : Nat.Prime 257)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 41)⟩
  · exact ⟨18, by decide, (by norm_num : Nat.Prime 433)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 43)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 229)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 127)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 89)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 47)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 433)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 139)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 97)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 271)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 101)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 53)⟩
  · contradiction
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 107)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 109)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 163)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 113)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 59)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 577)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 61)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 233)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 181)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 241)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 127)⟩
  · exact ⟨24, by decide, (by norm_num : Nat.Prime 1009)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 67)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 257)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 199)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 137)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 71)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 397)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 73)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 281)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 757)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 149)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 151)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 433)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 79)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 157)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 829)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 313)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 83)⟩
  · exact ⟨30, by decide, (by norm_num : Nat.Prime 1621)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 167)⟩
  · exact ⟨10, by decide, (by norm_num : Nat.Prime 761)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 487)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 173)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 89)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 937)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 179)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 181)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 271)⟩
  · exact ⟨16, by decide, (by norm_num : Nat.Prime 1249)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 277)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 541)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 97)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 193)⟩
  · exact ⟨9, by decide, (by norm_num : Nat.Prime 811)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 197)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 101)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 577)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 103)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 401)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 307)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 409)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 107)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 613)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 109)⟩
  · exact ⟨18, by decide, (by norm_num : Nat.Prime 1657)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 631)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 433)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 113)⟩
  · exact ⟨24, by decide, (by norm_num : Nat.Prime 2161)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 227)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 229)⟩
  · exact ⟨15, by decide, (by norm_num : Nat.Prime 1531)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 233)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 349)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 1297)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 239)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 241)⟩
  · exact ⟨15, by decide, (by norm_num : Nat.Prime 1621)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 709)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 367)⟩
  · exact ⟨42, by decide, (by norm_num : Nat.Prime 3529)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 127)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 733)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 379)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 257)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 131)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 757)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 263)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 521)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 397)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 269)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 137)⟩
  · exact ⟨18, by decide, (by norm_num : Nat.Prime 2161)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 139)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 277)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 811)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 281)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 283)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 829)⟩
  · exact ⟨5, by decide, (by norm_num : Nat.Prime 701)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 569)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 433)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 293)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 149)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 1657)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 151)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 593)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 883)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 601)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 307)⟩
  · exact ⟨24, by decide, (by norm_num : Nat.Prime 3169)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 157)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 313)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 919)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 317)⟩
  · exact ⟨10, by decide, (by norm_num : Nat.Prime 1511)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 937)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 163)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 641)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 487)⟩
  · exact ⟨14, by decide, (by norm_num : Nat.Prime 2129)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 167)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 1873)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 499)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 337)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 991)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 673)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 173)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 1009)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 347)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 349)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 523)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 353)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 179)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 2017)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 181)⟩
  · exact ⟨10, by decide, (by norm_num : Nat.Prime 1721)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 541)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 1069)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 367)⟩
  · exact ⟨12, by decide, (by norm_num : Nat.Prime 2089)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 733)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 373)⟩
  · exact ⟨9, by decide, (by norm_num : Nat.Prime 1621)⟩
  · exact ⟨10, by decide, (by norm_num : Nat.Prime 1801)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 191)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 1117)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 193)⟩
  · exact ⟨4, by decide, (by norm_num : Nat.Prime 761)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 577)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 389)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 197)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 1153)⟩
  · exact ⟨1, by decide, (by norm_num : Nat.Prime 199)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 397)⟩
  · exact ⟨6, by decide, (by norm_num : Nat.Prime 1171)⟩
  · exact ⟨2, by decide, (by norm_num : Nat.Prime 401)⟩
  · exact ⟨3, by decide, (by norm_num : Nat.Prime 601)⟩
  · exact ⟨48, by decide, (by norm_num : Nat.Prime 7489)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077028.main := by
  intro survive balanced n h0 h1 h6 h30 h54
  by_cases large : 205 ≤ n
  case neg =>
    exact small n (by omega) h0 h1 h6 h30 h54
  let V := (Icc 1 (n/2)).filter fun k => n^2 < (k*(n-k)+1).minFac^3
  let B := (range n).filter fun d =>
    ∃ p ∈ range (n^2), ∃ q ∈ range (n^2),
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ n^2 < p^3 ∧ d^2+4*(p*q) = n^2+4
  have strict : 2 * B.card < 2 * V.card := lt_of_le_of_lt (balanced n large) (survive n large)
  by_contra fail
  have le : V.card ≤ B.card := by
    apply card_le_card_of_injOn (fun k => n-2*k)
    · intro k hk
      obtain ⟨hi,rough⟩ := mem_filter.mp hk
      obtain ⟨kl,ku⟩ := mem_Icc.mp hi
      have pos := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < n-k)
      have id : (n-2*k)^2+4*(k*(n-k)+1) = n^2+4 := by
        zify [show 2*k ≤ n by omega, show k ≤ n by omega]
        ring
      have lt : k*(n-k)+1 < n^2 := by nlinarith [Nat.zero_le ((n-2*k)^2)]
      have np : ¬ (k*(n-k)+1).Prime := fun p => fail ⟨k,by omega,p⟩
      obtain ⟨p,hp,q,hq,pp,pq,ord,big,prod⟩ :=
        two_factors (by omega) lt rough np
      exact mem_filter.mpr ⟨mem_range.mpr (show n-2*k < n by omega),p,hp,q,hq,pp,pq,ord,big,by rw [prod,id]⟩
    · intro i hi j hj he
      change n-2*i = n-2*j at he
      have := (mem_Icc.mp (mem_filter.mp hi).1).2
      have := (mem_Icc.mp (mem_filter.mp hj).1).2
      omega
  omega

end OMA.R_oeis_a077028_R2
