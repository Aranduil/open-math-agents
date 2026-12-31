import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Proof of H1 for 5000 < n <= 10000 using 13 fixed (r, s) pairs and primorial(97) gcd primality test.

namespace OMA.OeisA234809_5000_10000

private def prim97 : ℕ := 2305567963945518424753102147331756070

private lemma prim97_dvd_all :
    ∀ x : Fin 101, 1 < x.val →
      (∀ y : Fin 101, 1 < y.val → y.val < x.val → x.val % y.val ≠ 0) →
      prim97 % x.val = 0 := by
  decide +kernel

private lemma prime_of_gcd97 {p : ℕ} (hlo : 97 < p) (hhi : p < 10201)
    (hg : Nat.gcd p prim97 = 1) : p.Prime := by
  by_contra hn
  have hd := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hp := Nat.minFac_prime (by omega : p ≠ 1)
  have hlt : p.minFac < 101 := by nlinarith
  have hmod : prim97 % p.minFac = 0 := by
    apply prim97_dvd_all ⟨p.minFac, hlt⟩ hp.one_lt
    intro y hy1 hylt hdiv
    dsimp only at hylt hdiv
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with h | h <;> omega
  have hdiv : p.minFac ∣ Nat.gcd p prim97 :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_of_mod_eq_zero hmod)
  rw [hg] at hdiv
  exact hp.ne_one (Nat.eq_one_of_dvd_one hdiv)

private def isPrimeSmall (m : ℕ) : Bool :=
  decide (2 ≤ m) && decide (m ≤ 500) &&
    (List.range 23).all fun d => decide (d < 2) || decide (m < d * d) || m % d != 0

private lemma prime_of_small {m : ℕ} (h : isPrimeSmall m = true) : m.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  by_contra hn
  have hd := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  have hp := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
  have hb : m.minFac < 23 := by nlinarith [h.1.2]
  have := h.2 m.minFac hb
  rw [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)] at this
  rw [sq] at hd
  omega

private def pairs : List (ℕ × ℕ) :=
  [(3, 7), (5, 11), (11, 23), (23, 41), (29, 41), (29, 53), (47, 53),
   (47, 59), (53, 59), (59, 83), (23, 197), (17, 227), (23, 227)]

private def pairOk (t : ℕ × ℕ) : Bool :=
  isPrimeSmall t.1 && isPrimeSmall t.2 && isPrimeSmall (2 * (t.1 + t.2) - 1) &&
    decide (2 < t.1) && decide (t.1 < t.2)

private lemma pairs_ok : pairs.all pairOk = true := by
  decide +kernel

private def valid (n : ℕ) (t : ℕ × ℕ) : Bool :=
  let r := t.1
  let s := t.2
  let p := n + 1 - (r + s)
  let q := 2 * (r + s) - 1
  decide (97 < p) && decide (p < 10201) && (Nat.gcd p prim97 == 1) &&
    decide (q < p ∧ 2 * n + 1 = 2 * p + q ∧ (r - 1) * (s - 1) < p)

private def checkRange (base : ℕ) : Bool :=
  (List.range 500).all fun i =>
    let n := base + 2 * i
    n % 3 == 0 || pairs.any (valid n)

private lemma cover0 : checkRange 5002 = true := by decide +kernel
private lemma cover1 : checkRange 6002 = true := by decide +kernel
private lemma cover2 : checkRange 7002 = true := by decide +kernel
private lemma cover3 : checkRange 8002 = true := by decide +kernel
private lemma cover4 : checkRange 9002 = true := by decide +kernel

private lemma cover_all (n : ℕ) (hlo : 5000 < n) (hhi : n ≤ 10000)
    (heven : n % 2 = 0) (h3 : n % 3 ≠ 0) :
    ∃ t ∈ pairs, valid n t = true := by
  have hcheck : ∀ base, base % 2 = 0 → checkRange base = true → base ≤ n → n < base + 1000 →
      ∃ t ∈ pairs, valid n t = true := by
    intro base hbeven hc h1 h2
    have hi : (n - base) / 2 < 500 := by omega
    have hn : base + 2 * ((n - base) / 2) = n := by omega
    have h := List.all_eq_true.mp hc ((n - base) / 2) (List.mem_range.mpr hi)
    simp only [hn, Bool.or_eq_true, beq_iff_eq, h3, false_or, List.any_eq_true] at h
    exact h
  by_cases h1 : n < 6002
  · exact hcheck 5002 (by decide) cover0 (by omega) h1
  · by_cases h2 : n < 7002
    · exact hcheck 6002 (by decide) cover1 (by omega) h2
    · by_cases h3' : n < 8002
      · exact hcheck 7002 (by decide) cover2 (by omega) h3'
      · by_cases h4 : n < 9002
        · exact hcheck 8002 (by decide) cover3 (by omega) h4
        · exact hcheck 9002 (by decide) cover4 (by omega) (by omega)

end OMA.OeisA234809_5000_10000

theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi heven h3 _ _
  rw [Nat.even_iff] at heven
  obtain ⟨t, htmem, htv⟩ := OMA.OeisA234809_5000_10000.cover_all n hlo hhi heven h3
  have htp := List.all_eq_true.mp OMA.OeisA234809_5000_10000.pairs_ok t htmem
  simp only [OMA.OeisA234809_5000_10000.pairOk, Bool.and_eq_true, decide_eq_true_eq] at htp
  rcases htp with ⟨⟨⟨⟨hrp, hsp⟩, hqp⟩, h2r⟩, hrs⟩
  simp only [OMA.OeisA234809_5000_10000.valid, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at htv
  rcases htv with ⟨⟨⟨hplo, hphi⟩, hgcd⟩, hqltp, heq, hprod⟩
  refine ⟨n + 1 - (t.1 + t.2), 2 * (t.1 + t.2) - 1, t.1, t.2,
    OMA.OeisA234809_5000_10000.prime_of_gcd97 hplo hphi hgcd,
    OMA.OeisA234809_5000_10000.prime_of_small hqp, hqltp, heq,
    OMA.OeisA234809_5000_10000.prime_of_small hrp,
    OMA.OeisA234809_5000_10000.prime_of_small hsp, h2r, hrs, ?_, hprod⟩
  omega
