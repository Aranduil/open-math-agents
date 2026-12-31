import OMAReductions.R_mo_476702_R1_H2_R1_H2_R1_H2_R1

namespace MO476702_R1H2R1H2R1H2R1H1

open Finset

private def factRangeAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, len => if len == 0 then (1 % p, 0) else ((a + 1) % p, (a + 1) % p)
  | d + 1, a, len =>
    if len == 0 then (1 % p, 0)
    else if len == 1 then ((a + 1) % p, (a + 1) % p)
    else
      let half := len / 2
      let left := factRangeAux p d a half
      let right := factRangeAux p d (a + half) (len - half)
      ((left.1 * right.1) % p, (left.2 + left.1 * right.2) % p)

private lemma prod_Icc_split (a m r : ℕ) :
    ∏ j ∈ Finset.Icc (a + 1) (a + (m + r)), j =
      (∏ j ∈ Finset.Icc (a + 1) (a + m), j) *
      (∏ j ∈ Finset.Icc (a + m + 1) (a + m + r), j) := by
  rw [← Finset.prod_union]
  · congr 1
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega

private lemma sum_prod_Icc_split (a m r : ℕ) :
    ∑ k ∈ Finset.Icc (a + 1) (a + (m + r)), (∏ j ∈ Finset.Icc (a + 1) k, j) =
      (∑ k ∈ Finset.Icc (a + 1) (a + m), ∏ j ∈ Finset.Icc (a + 1) k, j) +
      (∏ j ∈ Finset.Icc (a + 1) (a + m), j) *
        (∑ k ∈ Finset.Icc (a + m + 1) (a + m + r), ∏ j ∈ Finset.Icc (a + m + 1) k, j) := by
  have hunion : Finset.Icc (a + 1) (a + (m + r)) =
      Finset.Icc (a + 1) (a + m) ∪ Finset.Icc (a + m + 1) (a + m + r) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc (a + 1) (a + m)) (Finset.Icc (a + m + 1) (a + m + r)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Icc] at hk
  have hkr : k = a + (m + (k - (a + m))) := by omega
  have hsplit := prod_Icc_split a m (k - (a + m))
  have hkm : a + m + (k - (a + m)) = k := by omega
  rw [← hkr, hkm] at hsplit
  exact hsplit

private lemma factRangeAux_spec (p : ℕ) : ∀ d a len, len ≤ 2 ^ d →
    (factRangeAux p d a len).1 = (∏ j ∈ Finset.Icc (a + 1) (a + len), j) % p ∧
    (factRangeAux p d a len).2 =
      (∑ k ∈ Finset.Icc (a + 1) (a + len), ∏ j ∈ Finset.Icc (a + 1) k, j) % p
  | 0, a, len, hlen => by
    have hle1 : len ≤ 1 := by simpa using hlen
    by_cases h0 : len = 0
    · subst h0
      simp [factRangeAux]
    · have h1 : len = 1 := by omega
      subst h1
      simp [factRangeAux]
  | d + 1, a, len, hlen => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    by_cases h0 : len = 0
    · subst h0
      simp [factRangeAux]
    · by_cases h1 : len = 1
      · subst h1
        simp [factRangeAux]
      · have hb0 : (len == 0) = false := by simp [h0]
        have hb1 : (len == 1) = false := by simp [h1]
        simp only [factRangeAux, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
        have hhalf : len / 2 ≤ 2 ^ d := by omega
        have hrem : len - len / 2 ≤ 2 ^ d := by omega
        have hL := factRangeAux_spec p d a (len / 2) hhalf
        have hR := factRangeAux_spec p d (a + len / 2) (len - len / 2) hrem
        have hlen_eq : len = len / 2 + (len - len / 2) := by omega
        have hprod := prod_Icc_split a (len / 2) (len - len / 2)
        have hsum := sum_prod_Icc_split a (len / 2) (len - len / 2)
        rw [← hlen_eq] at hprod hsum
        constructor
        · rw [hL.1, hR.1, hprod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
        · rw [hL.1, hL.2, hR.2, hsum]
          rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod,
            ← Nat.mul_mod, ← Nat.add_mod]

private lemma prod_Icc_one_eq_factorial : ∀ k, ∏ j ∈ Finset.Icc 1 k, j = k.factorial
  | 0 => by simp
  | k + 1 => by
    have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp), prod_Icc_one_eq_factorial k, Nat.factorial_succ]

private lemma factRange_eq_sum (p : ℕ) (hp : p ≤ 2048) :
    (factRangeAux p 11 0 (p - 1)).2 = (∑ k ∈ Finset.Icc 1 (p - 1), k.factorial) % p := by
  have h := (factRangeAux_spec p 11 0 (p - 1) (by omega)).2
  simp only [Nat.zero_add] at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact prod_Icc_one_eq_factorial k

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma smallPrimes_bounds : ∀ d ∈ smallPrimes, 2 ≤ d ∧ d ≤ 31 := by decide

private def checkRangeAux : ℕ → ℕ → ℕ → Bool
  | 0, a, len =>
    if len == 0 then true
    else !smallPrimes.all (fun d => a % d != 0) || (factRangeAux a 11 0 (a - 1)).2 != 0
  | d + 1, a, len =>
    if len == 0 then true
    else if len == 1 then
      !smallPrimes.all (fun d => a % d != 0) || (factRangeAux a 11 0 (a - 1)).2 != 0
    else
      let half := len / 2
      checkRangeAux d a half && checkRangeAux d (a + half) (len - half)

private lemma checkRange_1 : checkRangeAux 7 601 100 = true := by decide
private lemma checkRange_2 : checkRangeAux 7 701 100 = true := by decide
private lemma checkRange_3 : checkRangeAux 7 801 100 = true := by decide
private lemma checkRange_4 : checkRangeAux 7 901 100 = true := by decide
private lemma checkRange_5 : checkRangeAux 7 1001 100 = true := by decide
private lemma checkRange_6 : checkRangeAux 7 1101 100 = true := by decide

private lemma checkRangeAux_sound : ∀ d a len p, len ≤ 2 ^ d →
    checkRangeAux d a len = true → a ≤ p → p < a + len →
    smallPrimes.all (fun q => p % q != 0) = true →
    (factRangeAux p 11 0 (p - 1)).2 ≠ 0
  | 0, a, len, p, hlen, hchk, h1, h2, hsp => by
    have hle1 : len ≤ 1 := by simpa using hlen
    have hl1 : len = 1 := by omega
    have hpa : p = a := by omega
    subst hl1; subst hpa
    simp only [checkRangeAux, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      hsp, Bool.not_true, Bool.false_or, bne_iff_ne] at hchk
    exact hchk
  | d + 1, a, len, p, hlen, hchk, h1, h2, hsp => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hne0 : len ≠ 0 := by omega
    have hb0 : (len == 0) = false := by simp [hne0]
    by_cases hl1 : len = 1
    · subst hl1
      have hpa : p = a := by omega
      subst hpa
      simp only [checkRangeAux, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, hsp, Bool.not_true, Bool.false_or, bne_iff_ne] at hchk
      exact hchk
    · have hb1 : (len == 1) = false := by simp [hl1]
      simp only [checkRangeAux, hb0, hb1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      by_cases hlt : p < a + len / 2
      · exact checkRangeAux_sound d a (len / 2) p (by omega) hchk.1 h1 hlt hsp
      · exact checkRangeAux_sound d (a + len / 2) (len - len / 2) p (by omega) hchk.2
          (by omega) (by omega) hsp

end MO476702_R1H2R1H2R1H2R1H1

open MO476702_R1H2R1H2R1H2R1H1 in
theorem OMA.solution : OMA.R_mo_476702_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp n _ h2p hdvd _
  exfalso
  have hsp : smallPrimes.all (fun d => p % d != 0) = true := by
    rw [List.all_eq_true]
    intro d hd
    obtain ⟨hd2, hd31⟩ := smallPrimes_bounds d hd
    have hndvd : ¬ d ∣ p := by
      intro hdp
      rcases hp.eq_one_or_self_of_dvd d hdp with rfl | rfl <;> omega
    have hmod : p % d ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    simp [hmod]
  have hne : (factRangeAux p 11 0 (p - 1)).2 ≠ 0 := by
    by_cases h1 : p ≤ 700
    · exact checkRangeAux_sound 7 601 100 p (by decide) checkRange_1 (by omega) (by omega) hsp
    · by_cases h2 : p ≤ 800
      · exact checkRangeAux_sound 7 701 100 p (by decide) checkRange_2 (by omega) (by omega) hsp
      · by_cases h3 : p ≤ 900
        · exact checkRangeAux_sound 7 801 100 p (by decide) checkRange_3 (by omega) (by omega) hsp
        · by_cases h4 : p ≤ 1000
          · exact checkRangeAux_sound 7 901 100 p (by decide) checkRange_4 (by omega) (by omega) hsp
          · by_cases h5 : p ≤ 1100
            · exact checkRangeAux_sound 7 1001 100 p (by decide) checkRange_5 (by omega) (by omega) hsp
            · exact checkRangeAux_sound 7 1101 100 p (by decide) checkRange_6 (by omega) (by omega) hsp
  have hloop : (factRangeAux p 11 0 (p - 1)).2 =
      (∑ j ∈ Finset.Icc 1 (p - 1), j.factorial) % p :=
    factRange_eq_sum p (by omega)
  have hsplit : ∑ k ∈ Finset.Icc 1 n, k.factorial =
      (∑ k ∈ Finset.Icc 1 (p - 1), k.factorial) + (∑ k ∈ Finset.Icc p n, k.factorial) := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
  have htail : p ∣ ∑ k ∈ Finset.Icc p n, k.factorial := by
    apply Finset.dvd_sum
    intro k hk
    exact Nat.dvd_factorial hp.pos (Finset.mem_Icc.mp hk).1
  have hhead : p ∣ ∑ k ∈ Finset.Icc 1 (p - 1), k.factorial :=
    (Nat.dvd_add_left htail).mp (hsplit ▸ hdvd)
  exact hne (hloop.trans (Nat.mod_eq_zero_of_dvd hhead))
