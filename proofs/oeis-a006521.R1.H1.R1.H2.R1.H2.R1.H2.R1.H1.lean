import OMAReductions.R_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1

namespace OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

private def powMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e =>
    let h := powMod m k (e / 2)
    let sq := (h * h) % m
    if e % 2 = 0 then sq else (sq * 2) % m

private lemma powMod_eq (m : ℕ) (hm : 1 < m) :
    ∀ (k e : ℕ), e < 2 ^ k → powMod m k e = 2 ^ e % m
  | 0, e, he => by
    have : e = 0 := by omega
    subst this
    simp [powMod, Nat.mod_eq_of_lt hm]
  | k + 1, e, he => by
    have hdiv : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have ih := powMod_eq m hm k (e / 2) hdiv
    unfold powMod
    dsimp only
    rw [ih]
    have hsq : 2 ^ (e / 2) % m * (2 ^ (e / 2) % m) % m = 2 ^ (2 * (e / 2)) % m := by
      rw [← Nat.mul_mod, ← pow_add, two_mul]
    rw [hsq]
    split_ifs with hpar
    · congr 2; omega
    · rw [Nat.mod_mul_mod, ← pow_succ]
      congr 2; omega

private def okCand (p : ℕ) : Bool :=
  p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 || p % 13 == 0 ||
  p % 17 == 0 || p % 19 == 0 || powMod (p * p) 18 (p - 1) != 1

private def checkRange (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okCand p && checkRange (p + 8) k

private lemma checkRange_ok : ∀ (k p i : ℕ), checkRange p k = true → i < k →
    okCand (p + 8 * i) = true
  | 0, _, _, _, hi => by omega
  | k + 1, p, 0, hc, _ => by
    unfold checkRange at hc
    simp only [Bool.and_eq_true] at hc
    simpa using hc.1
  | k + 1, p, i + 1, hc, hi => by
    unfold checkRange at hc
    simp only [Bool.and_eq_true] at hc
    have := checkRange_ok k (p + 8) i hc.2 (by omega)
    rwa [show p + 8 + 8 * i = p + 8 * (i + 1) by omega] at this

private lemma c0 : checkRange 100601 1260 = true := by decide +kernel
private lemma c1 : checkRange 110681 1260 = true := by decide +kernel
private lemma c2 : checkRange 120761 1260 = true := by decide +kernel
private lemma c3 : checkRange 130841 1260 = true := by decide +kernel
private lemma c4 : checkRange 140921 1260 = true := by decide +kernel
private lemma c5 : checkRange 151001 1260 = true := by decide +kernel
private lemma c6 : checkRange 161081 1260 = true := by decide +kernel
private lemma c7 : checkRange 171161 1260 = true := by decide +kernel
private lemma c8 : checkRange 181241 1260 = true := by decide +kernel
private lemma c9 : checkRange 191321 1260 = true := by decide +kernel

private lemma all_ok (p : ℕ) (hlo : 100600 < p) (hhi : p ≤ 201200) (h8 : p % 8 = 1) :
    okCand p = true := by
  let k := (p - 100601) / 8
  have hk : k < 12600 := by dsimp [k]; omega
  have hp : 100601 + 8 * k = p := by dsimp [k]; omega
  have hdiv : k / 1260 < 10 := by omega
  have hrem : k % 1260 < 1260 := Nat.mod_lt _ (by omega)
  interval_cases hq : k / 1260
  · have h := checkRange_ok 1260 100601 (k % 1260) c0 hrem
    rwa [show 100601 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 110681 (k % 1260) c1 hrem
    rwa [show 110681 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 120761 (k % 1260) c2 hrem
    rwa [show 120761 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 130841 (k % 1260) c3 hrem
    rwa [show 130841 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 140921 (k % 1260) c4 hrem
    rwa [show 140921 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 151001 (k % 1260) c5 hrem
    rwa [show 151001 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 161081 (k % 1260) c6 hrem
    rwa [show 161081 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 171161 (k % 1260) c7 hrem
    rwa [show 171161 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 181241 (k % 1260) c8 hrem
    rwa [show 181241 + 8 * (k % 1260) = p by omega] at h
  · have h := checkRange_ok 1260 191321 (k % 1260) c9 hrem
    rwa [show 191321 + 8 * (k % 1260) = p by omega] at h

private lemma not_mod_zero_of_prime {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    p % q ≠ 0 := by
  intro h
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h) with rfl | rfl <;> omega

end OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hprime h8 hd
  exfalso
  have hok := OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.all_ok p hlo hhi h8
  unfold OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.okCand at hok
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  have h3 := OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.not_mod_zero_of_prime hprime (by omega : 1 < 3) (by omega)
  have h5 := OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.not_mod_zero_of_prime hprime (by omega : 1 < 5) (by omega)
  have h7 := OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.not_mod_zero_of_prime hprime (by omega : 1 < 7) (by omega)
  have h11 := OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.not_mod_zero_of_prime hprime (by omega : 1 < 11) (by omega)
  have h13 := OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.not_mod_zero_of_prime hprime (by omega : 1 < 13) (by omega)
  have h17 := OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.not_mod_zero_of_prime hprime (by omega : 1 < 17) (by omega)
  have h19 := OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.not_mod_zero_of_prime hprime (by omega : 1 < 19) (by omega)
  have hpm : OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.powMod (p * p) 18 (p - 1) ≠ 1 := by
    rcases hok with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact (h3 h).elim
    · exact (h5 h).elim
    · exact (h7 h).elim
    · exact (h11 h).elim
    · exact (h13 h).elim
    · exact (h17 h).elim
    · exact (h19 h).elim
    · exact h
  rw [OMA.P_oeis_a006521_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.powMod_eq (p * p) (by nlinarith) 18 (p - 1) (by omega)] at hpm
  have hmod0 : (2 ^ (p - 1) - 1) % (p * p) = 0 := by
    rw [← sq]
    exact Nat.mod_eq_zero_of_dvd hd
  have hge1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow (p - 1) 2 (by omega)
  have hmod1 : 2 ^ (p - 1) % (p * p) = 1 := by
    rw [← Nat.sub_add_cancel hge1, Nat.add_mod, hmod0, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by nlinarith)]
  exact hpm hmod1
