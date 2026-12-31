import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H3_R1_H2_R1
import Mathlib

private def primes4mod1 : List ℕ :=
  [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197,
   229, 233, 241, 257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397, 401, 409, 421,
   433, 449, 457, 461, 509, 521, 541, 557, 569, 577, 593, 601]

private lemma prime_mem_list :
    ∀ j : Fin 150, (4 * (j.val + 1) + 1).Prime → 4 * (j.val + 1) + 1 ∈ primes4mod1 := by
  decide +kernel

private lemma check_odd_pair : ∀ kf : Fin 150,
    let kk := 2 * kf.val + 301
    ∀ p ∈ primes4mod1,
      ((kk ^ 2 + 1) % p ^ 2 == 0 && !decide (kk + 1).Prime &&
        ((kk + 1).totient % p == 0) && ((kk + 1).totient % 64 == 0)) = false := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H3_R1_H2_R1.H1 := by
  intro k p hlo hhi _ hOdd _ hnp _ _ hp hp4 hp2dvd hpdvd _ _ _ _ h64 _
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hp_le : p ≤ 600 := by
    have hd : p ^ 2 ≤ k ^ 2 + 1 := Nat.le_of_dvd (by positivity) hp2dvd
    nlinarith
  have hk_odd : k % 2 = 1 := Nat.odd_iff.mp hOdd
  let kf : Fin 150 := ⟨(k - 301) / 2, by omega⟩
  let jf : Fin 150 := ⟨p / 4 - 1, by omega⟩
  have hkf : 2 * kf.val + 301 = k := by dsimp [kf]; omega
  have hjf : 4 * (jf.val + 1) + 1 = p := by dsimp [jf]; omega
  have hp_mem : p ∈ primes4mod1 := by
    rw [← hjf]
    exact prime_mem_list jf (by rw [hjf]; exact hp)
  have hbool := check_odd_pair kf p hp_mem
  rw [hkf] at hbool
  have h1 : (k ^ 2 + 1) % p ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hp2dvd
  have h2 : (k + 1).totient % p = 0 := Nat.mod_eq_zero_of_dvd hpdvd
  have h3 : (k + 1).totient % 64 = 0 := Nat.mod_eq_zero_of_dvd h64
  simp [h1, h2, h3, hnp] at hbool
