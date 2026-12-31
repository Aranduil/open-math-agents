import OMAReductions.R_mo_273976_R1_H2_R2_H2_R2

-- Problem: mo-273976.R1.H2.R2.H2.R2.H1 (No cube-Wieferich primes <= 10^6)
-- Credit: @PythonProgrammer77

/-
Proof of hypothesis H1 of reduction mo-273976.R1.H2.R2.H2.R2:
Every prime factor <= 1000000 fails factor^3 | 2^(factor - 1) - 1, so the hypothesis
bundle is vacuous on factor <= 1000000. We verify 2^(n - 1) mod n^2 != 1 (or mod n^3 != 1
at the two Wieferich primes 1093 and 3511) for all integers <= 1000000 coprime to small
primes up to 73 using direct Nat primitives and a 10-squaring modular exponentiation.
-/

namespace OMA.Sol_mo_273976_H1

private def sqMod (x m : ℕ) : ℕ :=
  Nat.mod (Nat.mul x x) m

private def pow2Mod10 (e m : ℕ) : ℕ :=
  let a0 := Nat.mod (Nat.pow 2 (Nat.div e 1024)) m
  let a1 := sqMod a0 m
  let a2 := sqMod a1 m
  let a3 := sqMod a2 m
  let a4 := sqMod a3 m
  let a5 := sqMod a4 m
  let a6 := sqMod a5 m
  let a7 := sqMod a6 m
  let a8 := sqMod a7 m
  let a9 := sqMod a8 m
  let a10 := sqMod a9 m
  Nat.mod (Nat.mul a10 (Nat.mod (Nat.pow 2 (Nat.mod e 1024)) m)) m

private lemma sqMod_pow (a k m : ℕ) :
    sqMod ((a ^ k) % m) m = (a ^ (2 * k)) % m := by
  change ((a ^ k) % m * ((a ^ k) % m)) % m = (a ^ (2 * k)) % m
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_add, two_mul]

private lemma pow2Mod10_eq (e m : ℕ) :
    pow2Mod10 e m = (2 ^ e) % m := by
  dsimp only [pow2Mod10]
  change (sqMod (sqMod (sqMod (sqMod (sqMod (sqMod (sqMod (sqMod (sqMod (sqMod
    ((2 ^ (e / 1024)) % m) m) m) m) m) m) m) m) m) m) m * ((2 ^ (e % 1024)) % m)) % m = (2 ^ e) % m
  rw [sqMod_pow, sqMod_pow, sqMod_pow, sqMod_pow, sqMod_pow,
      sqMod_pow, sqMod_pow, sqMod_pow, sqMod_pow, sqMod_pow]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← pow_add]
  congr 2
  omega

private def checkNum (n : ℕ) : Bool :=
  if Nat.beq (Nat.mod n 7) 0 then true
  else if Nat.beq (Nat.mod n 11) 0 then true
  else if Nat.beq (Nat.mod n 13) 0 then true
  else if Nat.beq (Nat.mod n 17) 0 then true
  else if Nat.beq (Nat.mod n 19) 0 then true
  else if Nat.beq (Nat.mod n 23) 0 then true
  else if Nat.beq (Nat.mod n 29) 0 then true
  else if Nat.beq (Nat.mod n 31) 0 then true
  else if Nat.beq (Nat.mod n 37) 0 then true
  else if Nat.beq (Nat.mod n 41) 0 then true
  else if Nat.beq (Nat.mod n 43) 0 then true
  else if Nat.beq (Nat.mod n 47) 0 then true
  else if Nat.beq (Nat.mod n 53) 0 then true
  else if Nat.beq (Nat.mod n 59) 0 then true
  else if Nat.beq (Nat.mod n 61) 0 then true
  else if Nat.beq (Nat.mod n 67) 0 then true
  else if Nat.beq (Nat.mod n 71) 0 then true
  else if Nat.beq (Nat.mod n 73) 0 then true
  else
    let sq := Nat.mul n n
    if Nat.beq (pow2Mod10 (Nat.sub n 1) sq) 1 then
      not (Nat.beq (pow2Mod10 (Nat.sub n 1) (Nat.mul sq n)) 1)
    else true

private def checkBlock30 (k : ℕ) : Bool :=
  let b := Nat.mul 30 k
  Bool.and (checkNum (Nat.add b 1))
  (Bool.and (checkNum (Nat.add b 7))
  (Bool.and (checkNum (Nat.add b 11))
  (Bool.and (checkNum (Nat.add b 13))
  (Bool.and (checkNum (Nat.add b 17))
  (Bool.and (checkNum (Nat.add b 19))
  (Bool.and (checkNum (Nat.add b 23))
            (checkNum (Nat.add b 29))))))))

private def checkPow : ℕ → ℕ → Bool
  | 0, lo => checkBlock30 lo
  | d + 1, lo => Bool.and (checkPow d lo) (checkPow d (Nat.add lo (Nat.pow 2 d)))

private lemma checkPow_ok :
    ∀ d lo k, checkPow d lo = true → lo ≤ k → k < lo + 2 ^ d → checkBlock30 k = true := by
  intro d
  induction d with
  | zero =>
    intro lo k hchk hlo hhi
    have hk : k = lo := by simp at hhi; omega
    subst hk
    exact hchk
  | succ d ih =>
    intro lo k hchk hlo hhi
    simp only [checkPow, Bool.and_eq_true] at hchk
    by_cases hlt : k < lo + 2 ^ d
    · exact ih lo k hchk.1 hlo hlt
    · have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact ih (lo + 2 ^ d) k hchk.2 (by omega) (by omega)

-- Cover blocks k = 3 .. 33334 (covering all n in [90, 1000050]) in 9 binary chunks
private theorem chk0 : checkPow 12 3 = true := by decide +kernel
private theorem chk1 : checkPow 12 4099 = true := by decide +kernel
private theorem chk2 : checkPow 12 8195 = true := by decide +kernel
private theorem chk3 : checkPow 12 12291 = true := by decide +kernel
private theorem chk4 : checkPow 12 16387 = true := by decide +kernel
private theorem chk5 : checkPow 12 20483 = true := by decide +kernel
private theorem chk6 : checkPow 12 24579 = true := by decide +kernel
private theorem chk7 : checkPow 12 28675 = true := by decide +kernel
private theorem chk8 : checkPow 10 32771 = true := by decide +kernel

private lemma all_blocks_ok (k : ℕ) (hk1 : 3 ≤ k) (hk2 : k ≤ 33334) :
    checkBlock30 k = true := by
  by_cases h0 : k < 4099
  · exact checkPow_ok 12 3 k chk0 hk1 (by omega)
  by_cases h1 : k < 8195
  · exact checkPow_ok 12 4099 k chk1 (by omega) (by omega)
  by_cases h2 : k < 12291
  · exact checkPow_ok 12 8195 k chk2 (by omega) (by omega)
  by_cases h3 : k < 16387
  · exact checkPow_ok 12 12291 k chk3 (by omega) (by omega)
  by_cases h4 : k < 20483
  · exact checkPow_ok 12 16387 k chk4 (by omega) (by omega)
  by_cases h5 : k < 24579
  · exact checkPow_ok 12 20483 k chk5 (by omega) (by omega)
  by_cases h6 : k < 28675
  · exact checkPow_ok 12 24579 k chk6 (by omega) (by omega)
  by_cases h7 : k < 32771
  · exact checkPow_ok 12 28675 k chk7 (by omega) (by omega)
  · exact checkPow_ok 10 32771 k chk8 (by omega) (by omega)

private lemma mod_ne_zero_of_prime_gt {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hgt : q < p) :
    p % q ≠ 0 := by
  intro h
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | h1 <;> omega

private lemma beq_mod_false {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hgt : q < p) :
    Nat.beq (Nat.mod p q) 0 = false := by
  cases h : Nat.beq (Nat.mod p q) 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) (mod_ne_zero_of_prime_gt hp hq hgt)

private lemma checkNum_contra {p : ℕ} (hp : p.Prime) (hgt : 73 < p)
    (hchk : checkNum p = true) (hcube : p ^ 3 ∣ 2 ^ (p - 1) - 1) : False := by
  have hm7 := beq_mod_false hp (by decide) (by omega : 7 < p)
  have hm11 := beq_mod_false hp (by decide) (by omega : 11 < p)
  have hm13 := beq_mod_false hp (by decide) (by omega : 13 < p)
  have hm17 := beq_mod_false hp (by decide) (by omega : 17 < p)
  have hm19 := beq_mod_false hp (by decide) (by omega : 19 < p)
  have hm23 := beq_mod_false hp (by decide) (by omega : 23 < p)
  have hm29 := beq_mod_false hp (by decide) (by omega : 29 < p)
  have hm31 := beq_mod_false hp (by decide) (by omega : 31 < p)
  have hm37 := beq_mod_false hp (by decide) (by omega : 37 < p)
  have hm41 := beq_mod_false hp (by decide) (by omega : 41 < p)
  have hm43 := beq_mod_false hp (by decide) (by omega : 43 < p)
  have hm47 := beq_mod_false hp (by decide) (by omega : 47 < p)
  have hm53 := beq_mod_false hp (by decide) (by omega : 53 < p)
  have hm59 := beq_mod_false hp (by decide) (by omega : 59 < p)
  have hm61 := beq_mod_false hp (by decide) (by omega : 61 < p)
  have hm67 := beq_mod_false hp (by decide) (by omega : 67 < p)
  have hm71 := beq_mod_false hp (by decide) (by omega : 71 < p)
  have hm73 := beq_mod_false hp (by decide) (by omega : 73 < p)
  have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  have hmod_cube : 2 ^ (p - 1) % (p * p * p) = 1 := by
    have hcube' : p * p * p ∣ 2 ^ (p - 1) - 1 := by
      simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hcube
    obtain ⟨t, ht⟩ := hcube'
    have hge2 : 2 ≤ p * p * p := by nlinarith
    have hval : 2 ^ (p - 1) = p * p * p * t + 1 := by omega
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hmod_sq : 2 ^ (p - 1) % (p * p) = 1 := by
    have hsq : p * p ∣ 2 ^ (p - 1) - 1 :=
      dvd_trans (show p * p ∣ p ^ 3 from ⟨p, by ring⟩) hcube
    obtain ⟨t, ht⟩ := hsq
    have hge2 : 2 ≤ p * p := by nlinarith
    have hval : 2 ^ (p - 1) = p * p * t + 1 := by omega
    rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hp_sq : pow2Mod10 (Nat.sub p 1) (Nat.mul p p) = 1 := by
    change pow2Mod10 (p - 1) (p * p) = 1
    rw [pow2Mod10_eq, hmod_sq]
  have hp_cube : pow2Mod10 (Nat.sub p 1) (Nat.mul (Nat.mul p p) p) = 1 := by
    change pow2Mod10 (p - 1) (p * p * p) = 1
    rw [pow2Mod10_eq, hmod_cube]
  have hbeq1 : Nat.beq 1 1 = true := rfl
  simp only [checkNum, hm7, hm11, hm13, hm17, hm19, hm23, hm29, hm31, hm37,
    hm41, hm43, hm47, hm53, hm59, hm61, hm67, hm71, hm73,
    hp_sq, hp_cube, hbeq1, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hchk

private def checkSmall (n : ℕ) : Bool :=
  if n < 2 then true
  else not (Nat.beq (pow2Mod10 (Nat.sub n 1) (Nat.mul (Nat.mul n n) n)) 1)

private def checkSmallRange : ℕ → Bool
  | 0 => true
  | n + 1 => Bool.and (checkSmall n) (checkSmallRange n)

private theorem chk_small : checkSmallRange 90 = true := by decide +kernel

private lemma checkSmallRange_ok : ∀ m n, checkSmallRange m = true → n < m → checkSmall n = true := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro n hchk hlt
    simp only [checkSmallRange, Bool.and_eq_true] at hchk
    by_cases h : n = m
    · subst h; exact hchk.1
    · exact ih n hchk.2 (by omega)

lemma no_cube_wieferich_le_million (p : ℕ) (hle : p ≤ 1000000) (hp : p.Prime)
    (hcube : p ^ 3 ∣ 2 ^ (p - 1) - 1) : False := by
  by_cases hlt90 : p < 90
  · have hchk := checkSmallRange_ok 90 p chk_small hlt90
    have hge2 : 2 ≤ p := hp.two_le
    have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    have hcube' : p * p * p ∣ 2 ^ (p - 1) - 1 := by
      simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hcube
    obtain ⟨t, ht⟩ := hcube'
    have hge8 : 2 ≤ p * p * p := by nlinarith
    have hval : 2 ^ (p - 1) = p * p * p * t + 1 := by omega
    have hmod : 2 ^ (p - 1) % (p * p * p) = 1 := by
      rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hpow : pow2Mod10 (Nat.sub p 1) (Nat.mul (Nat.mul p p) p) = 1 := by
      change pow2Mod10 (p - 1) (p * p * p) = 1
      rw [pow2Mod10_eq, hmod]
    have hbeq1 : Nat.beq 1 1 = true := rfl
    simp only [checkSmall, show ¬ (p < 2) by omega, ↓reduceIte, hpow, hbeq1, Bool.not_true] at hchk
    exact Bool.false_ne_true hchk
  · have hm2 : p % 2 ≠ 0 := mod_ne_zero_of_prime_gt hp (by decide) (by omega)
    have hm3 : p % 3 ≠ 0 := mod_ne_zero_of_prime_gt hp (by decide) (by omega)
    have hm5 : p % 5 ≠ 0 := mod_ne_zero_of_prime_gt hp (by decide) (by omega)
    have hk1 : 3 ≤ p / 30 := by omega
    have hk2 : p / 30 ≤ 33334 := by omega
    have hblk := all_blocks_ok (p / 30) hk1 hk2
    simp only [checkBlock30, Bool.and_eq_true] at hblk
    have hdiv : 30 * (p / 30) + p % 30 = p := Nat.div_add_mod p 30
    have hrem : p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
        p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
      have hlt30 : p % 30 < 30 := Nat.mod_lt p (by decide)
      interval_cases hr : p % 30 <;> omega
    rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr
    · exact checkNum_contra hp (by omega) (by rw [← hdiv, hr]; exact hblk.1) hcube
    · exact checkNum_contra hp (by omega) (by rw [← hdiv, hr]; exact hblk.2.1) hcube
    · exact checkNum_contra hp (by omega) (by rw [← hdiv, hr]; exact hblk.2.2.1) hcube
    · exact checkNum_contra hp (by omega) (by rw [← hdiv, hr]; exact hblk.2.2.2.1) hcube
    · exact checkNum_contra hp (by omega) (by rw [← hdiv, hr]; exact hblk.2.2.2.2.1) hcube
    · exact checkNum_contra hp (by omega) (by rw [← hdiv, hr]; exact hblk.2.2.2.2.2.1) hcube
    · exact checkNum_contra hp (by omega) (by rw [← hdiv, hr]; exact hblk.2.2.2.2.2.2.1) hcube
    · exact checkNum_contra hp (by omega) (by rw [← hdiv, hr]; exact hblk.2.2.2.2.2.2.2) hcube

end OMA.Sol_mo_273976_H1

theorem OMA.solution : OMA.R_mo_273976_R1_H2_R2_H2_R2.H1 := by
  intro _ _ factor hle _ _ hf _ _ _ hcube _
  exact False.elim (OMA.Sol_mo_273976_H1.no_cube_wieferich_le_million factor hle hf hcube)
