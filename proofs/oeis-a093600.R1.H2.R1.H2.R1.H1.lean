import OMAReductions.R_oeis_a093600_R1_H2_R1_H2_R1

-- Step oeis-a093600.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a093600.R1.H2.R1.H2.R1
-- Credit: @huurou

/-!
Vacuous proof of `OMA.R_oeis_a093600_R1_H2_R1_H2_R1.H1`:
for every odd `n` with `300 < n ≤ 600`, `n^3` does not divide `OMA.S_oeis_a093600.b n`.
-/

namespace A093600Vacuous

private def gcdOpt : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | _ + 1, a, 0 => some a
  | fuel + 1, a, b => gcdOpt fuel b (a % b)

private theorem gcdOpt_eq_some : ∀ fuel a b g, gcdOpt fuel a b = some g → Nat.gcd a b = g
  | 0, _, _, _, h => by simp [gcdOpt] at h
  | _ + 1, a, 0, g, h => by
      simp [gcdOpt] at h
      simpa using h
  | fuel + 1, a, b + 1, g, h => by
      simp only [gcdOpt] at h
      have ih := gcdOpt_eq_some fuel (b + 1) (a % (b + 1)) g h
      rw [Nat.gcd_comm a (b + 1), Nat.gcd_rec, Nat.gcd_comm]
      exact ih

private def pairA (n j : ℕ) : ℕ := j ^ 2 + (n - j) ^ 2
private def pairB (n j : ℕ) : ℕ := (j * (n - j)) ^ 2
private def Hset (n k : ℕ) : Finset ℕ := (Finset.Icc 1 k).filter (fun j => Nat.Coprime j n)
private def DH (n k : ℕ) : ℕ := ∏ j ∈ Hset n k, pairB n j
private def NH (n k : ℕ) : ℕ := ∑ j ∈ Hset n k, pairA n j * ∏ i ∈ (Hset n k).erase j, pairB n i

private theorem Icc_one_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private theorem NH_insert (n j : ℕ) (S : Finset ℕ) (hj : j ∉ S) :
    (∑ r ∈ insert j S, pairA n r * ∏ i ∈ (insert j S).erase r, pairB n i) =
      pairA n j * (∏ i ∈ S, pairB n i) +
        pairB n j * (∑ r ∈ S, pairA n r * ∏ i ∈ S.erase r, pairB n i) := by
  rw [Finset.sum_insert hj, Finset.erase_insert hj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have herase : (insert j S).erase r = insert j (S.erase r) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxr, rfl | hxS⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxr, hxS⟩
    · rintro (rfl | ⟨hxr, hxS⟩)
      · exact ⟨fun h => hj (h ▸ hr), Or.inl rfl⟩
      · exact ⟨hxr, Or.inr hxS⟩
  have hj' : j ∉ S.erase r := fun h => hj (Finset.mem_of_mem_erase h)
  rw [herase, Finset.prod_insert hj']
  ring

private def pairLoop (n m : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, num, den => some (num, den)
  | k + 1, num, den =>
      match gcdOpt 15 (k + 1) n with
      | none => none
      | some g =>
          if g == 1 then
            let j := k + 1
            let nk := n - j
            let ak := (j * j + nk * nk) % m
            let p := (j * nk) % m
            let bk := (p * p) % m
            pairLoop n m k ((num * bk + den * ak) % m) ((den * bk) % m)
          else
            pairLoop n m k num den

private theorem pairLoop_spec (n m : ℕ) :
    ∀ k num den num_f den_f, pairLoop n m k num den = some (num_f, den_f) →
      (num_f : ZMod m) = (num : ZMod m) * (DH n k : ZMod m) + (den : ZMod m) * (NH n k : ZMod m) ∧
      (den_f : ZMod m) = (den : ZMod m) * (DH n k : ZMod m)
  | 0, num, den, num_f, den_f, h => by
      simp only [pairLoop, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [DH, NH, Hset]
  | k + 1, num, den, num_f, den_f, h => by
      simp only [pairLoop] at h
      cases hg : gcdOpt 15 (k + 1) n with
      | none =>
          simp only [hg] at h
          cases h
      | some g =>
          simp only [hg] at h
          have hgcd : Nat.gcd (k + 1) n = g := gcdOpt_eq_some 15 (k + 1) n g hg
          have hnotmem : k + 1 ∉ Hset n k := by
            simp only [Hset, Finset.mem_filter, Finset.mem_Icc]
            omega
          split at h
          · rename_i hg1
            have hg1' : g = 1 := by simp at hg1; exact hg1
            have hcop : Nat.Coprime (k + 1) n := by
              rw [Nat.Coprime, hgcd, hg1']
            have hH : Hset n (k + 1) = insert (k + 1) (Hset n k) := by
              simp only [Hset, Icc_one_succ, Finset.filter_insert, if_pos hcop]
            have hDH : DH n (k + 1) = pairB n (k + 1) * DH n k := by
              simp only [DH, hH, Finset.prod_insert hnotmem]
            have hNH : NH n (k + 1) = pairA n (k + 1) * DH n k + pairB n (k + 1) * NH n k := by
              simp only [NH, DH, hH]
              exact NH_insert n (k + 1) (Hset n k) hnotmem
            obtain ⟨hnum, hden⟩ := pairLoop_spec n m k _ _ num_f den_f h
            refine ⟨?_, ?_⟩
            · rw [hnum, hDH, hNH]
              simp only [pairA, pairB, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
              ring
            · rw [hden, hDH]
              simp only [pairB, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
              ring
          · rename_i hg1
            have hg1' : g ≠ 1 := by simp at hg1; exact hg1
            have hncop : ¬ Nat.Coprime (k + 1) n := by
              rw [Nat.Coprime, hgcd]
              exact hg1'
            have hH : Hset n (k + 1) = Hset n k := by
              simp only [Hset, Icc_one_succ, Finset.filter_insert, if_neg hncop]
            have hDH : DH n (k + 1) = DH n k := by simp only [DH, hH]
            have hNH : NH n (k + 1) = NH n k := by simp only [NH, hH]
            rw [hDH, hNH]
            exact pairLoop_spec n m k num den num_f den_f h

private def checkOne (n : ℕ) : Bool :=
  match pairLoop n (n ^ 3) (n / 2) 0 1 with
  | none => false
  | some (num, _) => num % (n ^ 3) != 0

private def checkOddRange : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, n => if checkOne n then checkOddRange count (n + 2) else false

private theorem checkOddRange_spec :
    ∀ count start, checkOddRange count start = true →
      ∀ j, j < count → checkOne (start + 2 * j) = true
  | 0, _, _, _, hj => by omega
  | count + 1, start, h, j, hj => by
      simp only [checkOddRange] at h
      split at h
      · rename_i h1
        cases j with
        | zero => simpa using h1
        | succ j' =>
            have ih := checkOddRange_spec count (start + 2) h j' (by omega)
            have heq : start + 2 + 2 * j' = start + 2 * (j' + 1) := by omega
            rw [heq] at ih
            exact ih
      · cases h

private theorem checkOne_of_chunk {start count n : ℕ}
    (hc : checkOddRange count start = true)
    (hlo : start ≤ n) (hhi : n < start + 2 * count)
    (hpar : (n - start) % 2 = 0) : checkOne n = true := by
  have h := checkOddRange_spec count start hc ((n - start) / 2) (by omega)
  have heq : start + 2 * ((n - start) / 2) = n := by omega
  rw [heq] at h
  exact h

private theorem chk00 : checkOddRange 5 301 = true := by decide +kernel
private theorem chk01 : checkOddRange 5 311 = true := by decide +kernel
private theorem chk02 : checkOddRange 5 321 = true := by decide +kernel
private theorem chk03 : checkOddRange 5 331 = true := by decide +kernel
private theorem chk04 : checkOddRange 5 341 = true := by decide +kernel
private theorem chk05 : checkOddRange 5 351 = true := by decide +kernel
private theorem chk06 : checkOddRange 5 361 = true := by decide +kernel
private theorem chk07 : checkOddRange 5 371 = true := by decide +kernel
private theorem chk08 : checkOddRange 5 381 = true := by decide +kernel
private theorem chk09 : checkOddRange 5 391 = true := by decide +kernel
private theorem chk10 : checkOddRange 5 401 = true := by decide +kernel
private theorem chk11 : checkOddRange 5 411 = true := by decide +kernel
private theorem chk12 : checkOddRange 5 421 = true := by decide +kernel
private theorem chk13 : checkOddRange 5 431 = true := by decide +kernel
private theorem chk14 : checkOddRange 5 441 = true := by decide +kernel
private theorem chk15 : checkOddRange 5 451 = true := by decide +kernel
private theorem chk16 : checkOddRange 5 461 = true := by decide +kernel
private theorem chk17 : checkOddRange 5 471 = true := by decide +kernel
private theorem chk18 : checkOddRange 5 481 = true := by decide +kernel
private theorem chk19 : checkOddRange 5 491 = true := by decide +kernel
private theorem chk20 : checkOddRange 5 501 = true := by decide +kernel
private theorem chk21 : checkOddRange 5 511 = true := by decide +kernel
private theorem chk22 : checkOddRange 5 521 = true := by decide +kernel
private theorem chk23 : checkOddRange 5 531 = true := by decide +kernel
private theorem chk24 : checkOddRange 5 541 = true := by decide +kernel
private theorem chk25 : checkOddRange 5 551 = true := by decide +kernel
private theorem chk26 : checkOddRange 5 561 = true := by decide +kernel
private theorem chk27 : checkOddRange 5 571 = true := by decide +kernel
private theorem chk28 : checkOddRange 5 581 = true := by decide +kernel
private theorem chk29 : checkOddRange 5 591 = true := by decide +kernel

private theorem checkOne_of_odd_301_400 {n : ℕ} (hlo : 300 < n) (hhi : n ≤ 400) (hodd : Odd n) :
    checkOne n = true := by
  rcases hodd with ⟨t, ht⟩
  if h : n < 311 then exact checkOne_of_chunk chk00 (by omega) h (by omega)
  else if h : n < 321 then exact checkOne_of_chunk chk01 (by omega) h (by omega)
  else if h : n < 331 then exact checkOne_of_chunk chk02 (by omega) h (by omega)
  else if h : n < 341 then exact checkOne_of_chunk chk03 (by omega) h (by omega)
  else if h : n < 351 then exact checkOne_of_chunk chk04 (by omega) h (by omega)
  else if h : n < 361 then exact checkOne_of_chunk chk05 (by omega) h (by omega)
  else if h : n < 371 then exact checkOne_of_chunk chk06 (by omega) h (by omega)
  else if h : n < 381 then exact checkOne_of_chunk chk07 (by omega) h (by omega)
  else if h : n < 391 then exact checkOne_of_chunk chk08 (by omega) h (by omega)
  else exact checkOne_of_chunk chk09 (by omega) (by omega) (by omega)

private theorem checkOne_of_odd_401_500 {n : ℕ} (hlo : 400 < n) (hhi : n ≤ 500) (hodd : Odd n) :
    checkOne n = true := by
  rcases hodd with ⟨t, ht⟩
  if h : n < 411 then exact checkOne_of_chunk chk10 (by omega) h (by omega)
  else if h : n < 421 then exact checkOne_of_chunk chk11 (by omega) h (by omega)
  else if h : n < 431 then exact checkOne_of_chunk chk12 (by omega) h (by omega)
  else if h : n < 441 then exact checkOne_of_chunk chk13 (by omega) h (by omega)
  else if h : n < 451 then exact checkOne_of_chunk chk14 (by omega) h (by omega)
  else if h : n < 461 then exact checkOne_of_chunk chk15 (by omega) h (by omega)
  else if h : n < 471 then exact checkOne_of_chunk chk16 (by omega) h (by omega)
  else if h : n < 481 then exact checkOne_of_chunk chk17 (by omega) h (by omega)
  else if h : n < 491 then exact checkOne_of_chunk chk18 (by omega) h (by omega)
  else exact checkOne_of_chunk chk19 (by omega) (by omega) (by omega)

private theorem checkOne_of_odd_501_600 {n : ℕ} (hlo : 500 < n) (hhi : n ≤ 600) (hodd : Odd n) :
    checkOne n = true := by
  rcases hodd with ⟨t, ht⟩
  if h : n < 511 then exact checkOne_of_chunk chk20 (by omega) h (by omega)
  else if h : n < 521 then exact checkOne_of_chunk chk21 (by omega) h (by omega)
  else if h : n < 531 then exact checkOne_of_chunk chk22 (by omega) h (by omega)
  else if h : n < 541 then exact checkOne_of_chunk chk23 (by omega) h (by omega)
  else if h : n < 551 then exact checkOne_of_chunk chk24 (by omega) h (by omega)
  else if h : n < 561 then exact checkOne_of_chunk chk25 (by omega) h (by omega)
  else if h : n < 571 then exact checkOne_of_chunk chk26 (by omega) h (by omega)
  else if h : n < 581 then exact checkOne_of_chunk chk27 (by omega) h (by omega)
  else if h : n < 591 then exact checkOne_of_chunk chk28 (by omega) h (by omega)
  else exact checkOne_of_chunk chk29 (by omega) (by omega) (by omega)

private theorem checkOne_of_odd_range {n : ℕ} (hlo : 300 < n) (hhi : n ≤ 600) (hodd : Odd n) :
    checkOne n = true := by
  if h1 : n ≤ 400 then exact checkOne_of_odd_301_400 hlo h1 hodd
  else if h2 : n ≤ 500 then exact checkOne_of_odd_401_500 (by omega) h2 hodd
  else exact checkOne_of_odd_501_600 (by omega) hhi hodd

private theorem not_cube_dvd_b {n : ℕ} (hlo : 300 < n) (hhi : n ≤ 600) (hodd : Odd n) :
    ¬ ((n : ℤ) ^ 3 ∣ OMA.S_oeis_a093600.b n) := by
  intro hdvd
  have hn3 : 3 ≤ n := by omega
  let q : ℚ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / (k : ℚ) ^ 2
  have hqnum : q.num = OMA.S_oeis_a093600.b n := rfl
  have hH_eq :
      (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n) = Hset n (n / 2) := by
    ext k
    simp only [Hset, Finset.mem_filter, Finset.mem_Icc]
    rcases hodd with ⟨t, ht⟩
    constructor
    · rintro ⟨⟨hk1, _⟩, hcop, h2k⟩
      exact ⟨⟨hk1, by omega⟩, hcop⟩
    · rintro ⟨⟨hk1, hkhalf⟩, hcop⟩
      exact ⟨⟨hk1, by omega⟩, hcop, by omega⟩
  have hD_cop : Nat.Coprime (DH n (n / 2)) (n ^ 3) := by
    have hD_cop_n : Nat.Coprime (DH n (n / 2)) n := by
      refine Nat.Coprime.prod_left fun k hk => ?_
      have hk_mem := Finset.mem_filter.mp hk
      have hk_le : k ≤ n := by
        have := (Finset.mem_Icc.mp hk_mem.1).2
        omega
      have hk_cop : Nat.Coprime k n := hk_mem.2
      have hnk_cop : Nat.Coprime (n - k) n := (Nat.coprime_self_sub_left hk_le).mpr hk_cop
      exact (hk_cop.mul_left hnk_cop).pow_left 2
    exact hD_cop_n.pow_right 3
  have hqD : q * (DH n (n / 2) : ℚ) = (NH n (n / 2) : ℚ) := by
    have hq_ref : q = ∑ k ∈ Hset n (n / 2),
        ((1 : ℚ) / (k : ℚ) ^ 2 + (1 : ℚ) / ((n - k : ℕ) : ℚ) ^ 2) := by
      simpa only [hH_eq] using
        OMA.R_oeis_a093600_R1.sum_reflect hn3 (fun k => (1 : ℚ) / (k : ℚ) ^ 2)
    rw [hq_ref]
    simp only [NH, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_mem : 1 ≤ k ∧ k ≤ n / 2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have hk_ne : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    have hnk_ne : ((n - k : ℕ) : ℚ) ≠ 0 := by
      have : n - k ≠ 0 := by omega
      exact_mod_cast this
    have hD_eq : DH n (n / 2) = pairB n k * ∏ j ∈ (Hset n (n / 2)).erase k, pairB n j :=
      (Finset.mul_prod_erase (Hset n (n / 2)) (pairB n) hk).symm
    rw [hD_eq]
    simp only [pairA, pairB, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    have hterm :
        ((1 : ℚ) / (k : ℚ) ^ 2 + (1 : ℚ) / ((n - k : ℕ) : ℚ) ^ 2) *
          ((k : ℚ) * ((n - k : ℕ) : ℚ)) ^ 2 =
        (k : ℚ) ^ 2 + ((n - k : ℕ) : ℚ) ^ 2 := by
      rw [add_mul, mul_pow]
      have h1 : (1 : ℚ) / (k : ℚ) ^ 2 * ((k : ℚ) ^ 2 * ((n - k : ℕ) : ℚ) ^ 2) =
          ((n - k : ℕ) : ℚ) ^ 2 := by
        rw [one_div, inv_mul_cancel_left₀ (pow_ne_zero 2 hk_ne)]
      have h2 : (1 : ℚ) / ((n - k : ℕ) : ℚ) ^ 2 * ((k : ℚ) ^ 2 * ((n - k : ℕ) : ℚ) ^ 2) =
          (k : ℚ) ^ 2 := by
        rw [mul_comm ((k : ℚ) ^ 2), one_div, inv_mul_cancel_left₀ (pow_ne_zero 2 hnk_ne)]
      rw [h1, h2, add_comm]
    calc
      ((1 : ℚ) / (k : ℚ) ^ 2 + (1 : ℚ) / ((n - k : ℕ) : ℚ) ^ 2) *
          (((k : ℚ) * ((n - k : ℕ) : ℚ)) ^ 2 *
            ((∏ j ∈ (Hset n (n / 2)).erase k, pairB n j : ℕ) : ℚ))
        = (((1 : ℚ) / (k : ℚ) ^ 2 + (1 : ℚ) / ((n - k : ℕ) : ℚ) ^ 2) *
            ((k : ℚ) * ((n - k : ℕ) : ℚ)) ^ 2) *
            ((∏ j ∈ (Hset n (n / 2)).erase k, pairB n j : ℕ) : ℚ) := by ring
      _ = ((k : ℚ) ^ 2 + ((n - k : ℕ) : ℚ) ^ 2) *
            ((∏ j ∈ (Hset n (n / 2)).erase k, pairB n j : ℕ) : ℚ) := by rw [hterm]
  have hND : q.num * (DH n (n / 2) : ℤ) = (NH n (n / 2) : ℤ) * (q.den : ℤ) := by
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hq_eq : (q.num : ℚ) * (DH n (n / 2) : ℚ) = (NH n (n / 2) : ℚ) * (q.den : ℚ) := by
      have h1 : (q.num : ℚ) / (q.den : ℚ) * (DH n (n / 2) : ℚ) = (NH n (n / 2) : ℚ) := by
        rw [Rat.num_div_den]
        exact hqD
      have h2 := congrArg (· * (q.den : ℚ)) h1
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hden_ne] at h2
    exact_mod_cast hq_eq
  have hden_dvd_D : q.den ∣ DH n (n / 2) := by
    have habs : q.num.natAbs * DH n (n / 2) = NH n (n / 2) * q.den := by
      have h1 := congrArg Int.natAbs hND
      simpa [Int.natAbs_mul] using h1
    have hdvd_mul : q.den ∣ q.num.natAbs * DH n (n / 2) := ⟨NH n (n / 2), by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_mul
  have hden_cop : Nat.Coprime q.den (n ^ 3) := hD_cop.coprime_dvd_left hden_dvd_D
  have hn3_dvd_N : n ^ 3 ∣ NH n (n / 2) := by
    have h1 : (n : ℤ) ^ 3 ∣ (NH n (n / 2) : ℤ) * (q.den : ℤ) := by
      rw [← hND, hqnum]
      exact dvd_mul_of_dvd_left hdvd (DH n (n / 2) : ℤ)
    have h2 : n ^ 3 ∣ NH n (n / 2) * q.den := by
      have h1' : (((n ^ 3 : ℕ) : ℤ)) ∣ (((NH n (n / 2) * q.den : ℕ) : ℤ)) := by
        simpa [Nat.cast_pow, Nat.cast_mul] using h1
      exact Int.ofNat_dvd.mp h1'
    exact hden_cop.symm.dvd_of_dvd_mul_right h2
  have hN_zero : (NH n (n / 2) : ZMod (n ^ 3)) = 0 :=
    (ZMod.natCast_eq_zero_iff (NH n (n / 2)) (n ^ 3)).mpr hn3_dvd_N
  have hchk := checkOne_of_odd_range hlo hhi hodd
  simp only [checkOne] at hchk
  cases hloop : pairLoop n (n ^ 3) (n / 2) 0 1 with
  | none =>
      simp only [hloop] at hchk
      cases hchk
  | some p =>
      rcases p with ⟨num, den⟩
      simp only [hloop] at hchk
      have hnum_mod : num % (n ^ 3) ≠ 0 := by simpa using hchk
      have hnum_ne : (num : ZMod (n ^ 3)) ≠ 0 := by
        intro h0
        exact hnum_mod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff num (n ^ 3)).mp h0))
      obtain ⟨hnum_eq, _⟩ := pairLoop_spec n (n ^ 3) (n / 2) 0 1 num den hloop
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at hnum_eq
      exact hnum_ne (hnum_eq.trans hN_zero)

end A093600Vacuous

theorem OMA.solution : OMA.R_oeis_a093600_R1_H2_R1_H2_R1.H1 := by
  intro n e hlo hhi _ hodd he hdvd
  have h3 : (n : ℤ) ^ 3 ∣ OMA.S_oeis_a093600.b n :=
    dvd_trans (pow_dvd_pow (n : ℤ) (by omega)) hdvd
  exact False.elim (A093600Vacuous.not_cube_dvd_b hlo hhi hodd h3)
