-- Credit: @GusEllerm

import OMAReductions.R_oeis_a087711_c2_R1

namespace OeisA087711H1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def primes157 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def thrVal : Array ℕ :=
  #[0, 0, 2, 1, 6, 1, 12, 1, 14, 16, 16, 1, 32, 1, 20, 81, 30, 1, 42, 1, 44, 121, 28, 1, 72, 36,
    32, 169, 56, 1, 84, 1, 62, 225, 40, 169, 110, 1, 44, 289, 100, 1, 108, 1, 80, 1089, 52, 1, 152,
    64, 86, 441, 92, 1, 132, 289, 128, 529, 64, 1, 216, 1, 68, 1681, 126, 361, 156, 1, 116, 729,
    148, 1, 246, 1, 80, 2401, 128, 361, 180, 1, 212, 1600, 88, 1, 280, 529, 92, 1089, 184, 1, 288,
    441, 152, 1225, 100, 625, 312, 1, 146, 3249, 234, 1, 228, 1, 212, 7569, 112, 1, 344, 1, 212,
    1681, 272, 1, 252, 841, 188, 4225, 124, 625, 480, 144, 128, 2025, 200, 961, 372, 1, 254, 2209,
    244, 1, 408, 729, 140, 11025, 268, 1, 300, 1, 392, 2601, 148, 625, 518, 1225, 152, 6561, 236,
    1, 444, 1, 296, 6561, 268, 1369, 472]

private def excPairs : List (ℕ × ℕ) :=
  [(866, 75), (2944, 105), (2944, 135), (2944, 147), (4987, 135), (5171, 135)]

private def fastPrime (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes.all (fun p => decide (m < p * p ∨ m % p ≠ 0))

private def propDivSum (x : ℕ) : ℕ :=
  ((List.range x).filter (fun d => decide (0 < d ∧ d ∣ x))).sum

private def checkX (n x : ℕ) : Bool :=
  decide (thrVal[x]! < x + 2 * n) || excPairs.contains (n, x)

private def checkQ (n q : ℕ) : Bool :=
  fastPrime q && fastPrime (q + 2 * n) &&
    (List.range q).all (fun x => decide (x = 0) || checkX n x)

private def checkN (n : ℕ) : Bool :=
  primes157.any (fun q => checkQ n q)

private def checkRange : ℕ → Bool
  | 0 => true
  | n + 1 => checkN (n + 1) && checkRange n

private lemma mem_smallPrimes_of_prime_le :
    ∀ p : Fin 103, p.val.Prime → p.val ∈ smallPrimes := by
  decide +kernel

private lemma primes157_le : ∀ q ∈ primes157, q ≤ 157 := by
  decide +kernel

private lemma fastPrime_sound {m : ℕ} (hm : m ≤ 10500) (h : fastPrime m = true) : m.Prime := by
  simp only [fastPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hlt : m.minFac < m := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) (by
    intro hp; exact hne (Nat.Prime.minFac_eq hp))
  have hle102 : m.minFac < 103 := by nlinarith
  have hmem : m.minFac ∈ smallPrimes :=
    mem_smallPrimes_of_prime_le ⟨m.minFac, hle102⟩ (Nat.minFac_prime (by omega))
  have hspec := hall m.minFac hmem
  have hdvd : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)
  rcases hspec with hbig | hmod
  · nlinarith
  · exact hmod hdvd

private lemma propDivSum_eq (x : ℕ) (hx : 0 < x) :
    propDivSum x = ∑ d ∈ x.properDivisors, d := by
  have hset : x.properDivisors =
      ((List.range x).filter (fun d => decide (0 < d ∧ d ∣ x))).toFinset := by
    ext d
    simp only [Nat.mem_properDivisors, List.mem_toFinset, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hd, hlt⟩
      exact ⟨hlt, Nat.pos_of_dvd_of_pos hd hx, hd⟩
    · rintro ⟨hlt, _, hd⟩
      exact ⟨hd, hlt⟩
  rw [hset, List.sum_toFinset _ ((List.nodup_range).filter _)]
  simp [propDivSum]

private lemma thrVal_eq :
    ∀ x : Fin 157, 1 ≤ x.val →
      (let b := propDivSum x.val; if 2 ∣ x.val then 2 * b else b ^ 2) = thrVal[x.val]! := by
  decide +kernel

private lemma checkRange_sound : ∀ m : ℕ, checkRange m = true →
    ∀ n : ℕ, 1 ≤ n → n ≤ m → checkN n = true
  | 0, _, n, h1, h2 => by omega
  | m + 1, h, n, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact h.1
    · exact checkRange_sound m h.2 n h1 (Nat.lt_succ_iff.mp hlt)

private lemma checkRange_5171 : checkRange 5171 = true := by
  decide +kernel

end OeisA087711H1

theorem OMA.solution : OMA.R_oeis_a087711_c2_R1.H1 := by
  intro n hn1 hn2
  have hcn := OeisA087711H1.checkRange_sound 5171 OeisA087711H1.checkRange_5171 n hn1 hn2
  simp only [OeisA087711H1.checkN, List.any_eq_true] at hcn
  obtain ⟨q, hqmem, hcq⟩ := hcn
  have hqle : q ≤ 157 := OeisA087711H1.primes157_le q hqmem
  simp only [OeisA087711H1.checkQ, Bool.and_eq_true, List.all_eq_true] at hcq
  obtain ⟨⟨hfp1, hfp2⟩, hxall⟩ := hcq
  refine ⟨q, OeisA087711H1.fastPrime_sound (by omega) hfp1,
    OeisA087711H1.fastPrime_sound (by omega) hfp2, ?_⟩
  intro x hx1 hxq
  have hxmem : x ∈ List.range q := List.mem_range.mpr hxq
  have hspec := hxall x hxmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hspec
  rcases hspec with hx0 | hcx
  · omega
  · simp only [OeisA087711H1.checkX, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_eq_mem] at hcx
    rcases hcx with hlt | hexc
    · left
      have heq := OeisA087711H1.thrVal_eq ⟨x, by omega⟩ hx1
      have hdiv := OeisA087711H1.propDivSum_eq x (by omega)
      dsimp only at heq ⊢
      rw [← hdiv, heq]
      exact hlt
    · right
      exact hexc
