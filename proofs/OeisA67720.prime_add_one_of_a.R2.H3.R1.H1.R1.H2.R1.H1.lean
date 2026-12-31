import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H1_R1_H2_R1
import Mathlib

private def primes4mod1 : List ℕ :=
  [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197,
   229, 233, 241, 257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397, 401, 409, 421,
   433, 449, 457, 461, 509, 521, 541, 557, 569, 577, 593, 601]

private lemma prime_mem_list :
    ∀ j : Fin 150, (4 * (j.val + 1) + 1).Prime → 4 * (j.val + 1) + 1 ∈ primes4mod1 := by
  decide +kernel

private lemma check_even_candidates : ∀ kf : Fin 150,
    let kk := 2 * kf.val + 302
    ∀ p ∈ primes4mod1,
      ((kk ^ 2 + 1) % p ^ 2 == 0 && !decide (kk + 1).Prime &&
        ((kk + 1).totient % p == 0) && ((kk * (kk + 1).totient) % 64 == 0)) = true →
      (kk = 368 ∧ p = 5) ∨ (kk = 532 ∧ p = 5) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro k p hlo hhi _ hEven htot hnp _ hp hp4 hp2dvd hpdvd _ _ _ _ h64 _
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hp_le : p ≤ 600 := by
    have hd : p ^ 2 ≤ k ^ 2 + 1 := Nat.le_of_dvd (by positivity) hp2dvd
    nlinarith
  have hk_even : k % 2 = 0 := Nat.even_iff.mp hEven
  let kf : Fin 150 := ⟨(k - 302) / 2, by omega⟩
  let jf : Fin 150 := ⟨p / 4 - 1, by omega⟩
  have hkf : 2 * kf.val + 302 = k := by dsimp [kf]; omega
  have hjf : 4 * (jf.val + 1) + 1 = p := by dsimp [jf]; omega
  have hp_mem : p ∈ primes4mod1 := by
    rw [← hjf]
    exact prime_mem_list jf (by rw [hjf]; exact hp)
  have hbool : ((k ^ 2 + 1) % p ^ 2 == 0 && !decide (k + 1).Prime &&
      ((k + 1).totient % p == 0) && ((k * (k + 1).totient) % 64 == 0)) = true := by
    have h1 : (k ^ 2 + 1) % p ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hp2dvd
    have h2 : (k + 1).totient % p = 0 := Nat.mod_eq_zero_of_dvd hpdvd
    have h3 : (k * (k + 1).totient) % 64 = 0 := Nat.mod_eq_zero_of_dvd h64
    simp [h1, h2, h3, hnp]
  have hcand := check_even_candidates kf p hp_mem (by simpa [hkf] using hbool)
  rw [hkf] at hcand
  rcases hcand with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h5417 : Nat.Prime 5417 := by norm_num
    have hfac : 368 ^ 2 + 1 = 5 ^ 2 * 5417 := by norm_num
    have hphi : (368 ^ 2 + 1).totient = 20 * 5416 := by
      rw [hfac, Nat.totient_mul (by decide), Nat.totient_prime_pow (by decide) (by decide),
        Nat.totient_prime h5417]
      norm_num
    have hphi2 : (369).totient = 240 := by
      rw [show 369 = 3 ^ 2 * 41 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime_pow (by decide) (by decide), Nat.totient_prime (by decide)]
      norm_num
    rw [hphi, show 368 + 1 = 369 by rfl, hphi2] at htot
    omega
  · have h11321 : Nat.Prime 11321 := by norm_num
    have hfac : 532 ^ 2 + 1 = 5 ^ 2 * 11321 := by norm_num
    have hphi : (532 ^ 2 + 1).totient = 20 * 11320 := by
      rw [hfac, Nat.totient_mul (by decide), Nat.totient_prime_pow (by decide) (by decide),
        Nat.totient_prime h11321]
      norm_num
    have hphi2 : (533).totient = (13 - 1) * (41 - 1) := by
      rw [show 533 = 13 * 41 by norm_num, Nat.totient_mul (by decide),
        Nat.totient_prime (by decide), Nat.totient_prime (by decide)]
    rw [hphi, show 532 + 1 = 533 by rfl, hphi2] at htot
    omega
