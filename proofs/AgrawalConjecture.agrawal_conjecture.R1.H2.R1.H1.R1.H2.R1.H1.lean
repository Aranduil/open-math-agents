import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Step AgrawalConjecture.agrawal_conjecture.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction AgrawalConjecture.agrawal_conjecture.R1.H2.R1.H1.R1.H2.R1
-- Credit: @huurou

namespace AgrawalH1Proof

open Polynomial Matrix

private def powModAux (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | fuel + 1, e, m =>
    if e == 0 then 1 % m
    else
      let h := powModAux a fuel (e / 2) m
      let sq := (h * h) % m
      if e % 2 == 0 then sq else (a * sq) % m

private lemma powModAux_eq (a fuel e m : ℕ) (he : e < 2 ^ fuel) :
    powModAux a fuel e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    rw [powModAux]
    by_cases he0 : e = 0
    · subst he0
      simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      have hih := ih (e / 2) hlt
      simp only [beq_iff_eq, he0, ↓reduceIte, hih]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        have h2 : e / 2 + e / 2 = e := by omega
        rw [← Nat.mul_mod, ← pow_add, h2]
      · simp only [hev, ↓reduceIte]
        have h2 : e / 2 + e / 2 + 1 = e := by omega
        rw [← Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m, ← pow_add,
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', h2]

private def hasSmallFactor (n : ℕ) : Bool :=
  n % 3 == 0 || n % 5 == 0 || n % 7 == 0 || n % 11 == 0 ||
  n % 13 == 0 || n % 17 == 0 || n % 19 == 0 || n % 23 == 0

private lemma prime_le_24_odd {p : ℕ} (hp : p.Prime) (hle : p ≤ 24) (hne2 : p ≠ 2) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
  have hge : 3 ≤ p := by have := hp.two_le; omega
  interval_cases p <;> first | decide | (exfalso; exact (by norm_num : ¬ Nat.Prime _) hp)

private lemma hasSmallFactor_of_not_prime {n : ℕ} (hn1 : 1 < n) (hn600 : n ≤ 600)
    (ho : Odd n) (hcomp : ¬ n.Prime) : hasSmallFactor n = true := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
  have hle : n.minFac ≤ 24 := by nlinarith
  have hne2 : n.minFac ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have := Nat.odd_iff.mp ho
    omega
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases prime_le_24_odd hp hle hne2 with h | h | h | h | h | h | h | h <;>
    simp [hasSmallFactor, ← h, hmod]

private def checkOdd (n : ℕ) : Bool :=
  !(hasSmallFactor n && (powModAux 2 10 n n == 2)) || (n == 341 || n == 561)

private def checkTree (lo : ℕ) : ℕ → Bool
  | 0 => checkOdd (2 * lo + 301)
  | d + 1 => checkTree lo d && checkTree (lo + 2 ^ d) d

private lemma checkTree_0_7 : checkTree 0 7 = true := by decide
private lemma checkTree_128_4 : checkTree 128 4 = true := by decide
private lemma checkTree_144_2 : checkTree 144 2 = true := by decide
private lemma checkTree_148_1 : checkTree 148 1 = true := by decide

private lemma checkTree_spec (lo d : ℕ) (h : checkTree lo d = true) :
    ∀ m, lo ≤ m → m < lo + 2 ^ d → checkOdd (2 * m + 301) = true := by
  induction d generalizing lo with
  | zero =>
    intro m h1 h2
    have hm : m = lo := by omega
    subst hm
    exact h
  | succ d ih =>
    intro m h1 h2
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : m < lo + 2 ^ d
    · exact ih lo h.1 m h1 hlt
    · exact ih (lo + 2 ^ d) h.2 m (by omega) (by rw [pow_succ] at h2; omega)

private lemma candidate_eq_341_or_561 {n : ℕ} (hlo : 300 < n) (hhi : n ≤ 600)
    (hodd : n % 2 = 1) (hcomp : hasSmallFactor n = true) (hpow : powModAux 2 10 n n = 2) :
    n = 341 ∨ n = 561 := by
  set m := (n - 301) / 2
  have hm_eq : 2 * m + 301 = n := by omega
  have hchk : checkOdd n = true := by
    rw [← hm_eq]
    by_cases h1 : m < 128
    · exact checkTree_spec 0 7 checkTree_0_7 m (by omega) (by omega)
    · by_cases h2 : m < 144
      · exact checkTree_spec 128 4 checkTree_128_4 m (by omega) (by omega)
      · by_cases h3 : m < 148
        · exact checkTree_spec 144 2 checkTree_144_2 m (by omega) (by omega)
        · exact checkTree_spec 148 1 checkTree_148_1 m (by omega) (by omega)
  simp [checkOdd, hcomp, hpow] at hchk
  exact hchk

private lemma two_pow_mod_eq_two {n k : ℕ} (hn : 300 < n) (ho : Odd n)
    (hdiv : ((X : Polynomial (ZMod n)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣
      ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1)) :
    2 ^ n % n = 2 := by
  obtain ⟨u, hu⟩ := hdiv
  have hev := congrArg (Polynomial.eval (-1 : ZMod n)) hu
  have hpow_even : (-1 : ZMod n) ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ', pow_mul]
    simp
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, hpow_even, sub_self,
    zero_pow (by norm_num : 2 ≠ 0), zero_mul] at hev
  have hneg1 : (-1 : ZMod n) ^ n = -1 := ho.neg_one_pow
  have hneg2 : ((-1 : ZMod n) - 1) ^ n = -((2 : ZMod n) ^ n) := by
    have hsub : (-1 : ZMod n) - 1 = -(2 : ZMod n) := by ring
    rw [hsub, ho.neg_pow]
  rw [hneg1, hneg2] at hev
  have hz : ((2 ^ n : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by
    push_cast
    linear_combination -hev
  have hmod : 2 ^ n ≡ 2 [MOD n] := (ZMod.natCast_eq_natCast_iff (2 ^ n) 2 n).mp hz
  change 2 ^ n % n = 2 % n at hmod
  rw [Nat.mod_eq_of_lt (by omega : 2 < n)] at hmod
  exact hmod

private lemma mat2_mul {q : ℕ} (a b c d e f g h : ZMod q) :
    !![a, b; c, d] * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_one {q : ℕ} :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod q)) = !![1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma mat2_sub {q : ℕ} (a b c d e f g h : ZMod q) :
    !![a, b; c, d] - !![e, f; g, h] = !![a - e, b - f; c - g, d - h] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma mat2_eq {q : ℕ} {a b c d e f g h : ZMod q}
    (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    !![a, b; c, d] = !![e, f; g, h] := by
  subst h1 h2 h3 h4
  rfl

private lemma aeval_eq_zero_of_dvd {q M n : ℕ} {A : Matrix (Fin 2) (Fin 2) (ZMod q)}
    (hdiv : ((X : Polynomial (ZMod q)) ^ M - 1) ^ 2 ∣
      ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1))
    (hAM : A ^ M = 1) :
    (A - 1) ^ n - (A ^ n - 1) = 0 := by
  obtain ⟨u, hu⟩ := hdiv
  have h := congrArg (Polynomial.aeval A) hu
  simp only [map_sub, map_pow, map_mul, map_one, Polynomial.aeval_X, hAM, sub_self,
    zero_pow (by norm_num : 2 ≠ 0), zero_mul] at h
  exact h

private lemma refute_341
    (hdiv : ((X : Polynomial (ZMod 11)) ^ 16 - 1) ^ 2 ∣
      ((X : Polynomial (ZMod 11)) - 1) ^ 341 - ((X : Polynomial (ZMod 11)) ^ 341 - 1)) :
    False := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 11) := !![0, 10; 1, 0]
  have hA2 : A ^ 2 = !![10, 0; 0, 10] := by
    rw [sq, mat2_mul]; exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hA4 : A ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2, sq, mat2_mul, mat2_one]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hA16 : A ^ 16 = 1 := by
    rw [show (16 : ℕ) = 4 * 4 by rfl, pow_mul, hA4, one_pow]
  have hA341 : A ^ 341 = A := by
    rw [show (341 : ℕ) = 4 * 85 + 1 by rfl, pow_add, pow_mul, hA4, one_pow, one_mul, pow_one]
  let B : Matrix (Fin 2) (Fin 2) (ZMod 11) := A - 1
  have hB : B = !![10, 10; 1, 10] := by
    change A - 1 = _
    rw [mat2_one, mat2_sub]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB2 : B ^ 2 = !![0, 2; 9, 0] := by
    rw [sq, hB, mat2_mul]; exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB4 : B ^ 4 = !![7, 0; 0, 7] := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hB2, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB8 : B ^ 8 = !![5, 0; 0, 5] := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hB4, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB16 : B ^ 16 = !![3, 0; 0, 3] := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, hB8, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB20 : B ^ 20 = !![10, 0; 0, 10] := by
    rw [show (20 : ℕ) = 16 + 4 by rfl, pow_add, hB16, hB4, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB40 : B ^ 40 = 1 := by
    rw [show (40 : ℕ) = 20 * 2 by rfl, pow_mul, hB20, sq, mat2_mul, mat2_one]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB341 : B ^ 341 = !![1, 1; 10, 1] := by
    rw [show (341 : ℕ) = 40 * 8 + 20 + 1 by rfl, pow_add, pow_add, pow_mul,
      hB40, one_pow, one_mul, hB20, pow_one, hB, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hz : B ^ 341 - (A ^ 341 - 1) = 0 := aeval_eq_zero_of_dvd hdiv hA16
  have hdiff : B ^ 341 - (A ^ 341 - 1) = !![2, 2; 9, 2] := by
    rw [hB341, hA341, mat2_one, mat2_sub, mat2_sub]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  rw [hdiff] at hz
  have h00 : (!![(2 : ZMod 11), 2; 9, 2] : Matrix (Fin 2) (Fin 2) (ZMod 11)) 0 0 = 0 := by
    rw [hz]; rfl
  exact (by decide : (2 : ZMod 11) ≠ 0) h00

private lemma refute_561
    (hdiv : ((X : Polynomial (ZMod 17)) ^ 64 - 1) ^ 2 ∣
      ((X : Polynomial (ZMod 17)) - 1) ^ 561 - ((X : Polynomial (ZMod 17)) ^ 561 - 1)) :
    False := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod 17) := !![0, 3; 1, 0]
  have hA2 : A ^ 2 = !![3, 0; 0, 3] := by
    rw [sq, mat2_mul]; exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hA4 : A ^ 4 = !![9, 0; 0, 9] := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hA8 : A ^ 8 = !![13, 0; 0, 13] := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hA4, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hA16 : A ^ 16 = !![16, 0; 0, 16] := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, hA8, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hA32 : A ^ 32 = 1 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, hA16, sq, mat2_mul, mat2_one]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hA64 : A ^ 64 = 1 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, hA32, one_pow]
  have hA561 : A ^ 561 = !![0, 14; 16, 0] := by
    rw [show (561 : ℕ) = 32 * 17 + 16 + 1 by rfl, pow_add, pow_add, pow_mul,
      hA32, one_pow, one_mul, hA16, pow_one, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  let B : Matrix (Fin 2) (Fin 2) (ZMod 17) := A - 1
  have hB : B = !![16, 3; 1, 16] := by
    change A - 1 = _
    rw [mat2_one, mat2_sub]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB2 : B ^ 2 = !![4, 11; 15, 4] := by
    rw [sq, hB, mat2_mul]; exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB4 : B ^ 4 = !![11, 3; 1, 11] := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hB2, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB8 : B ^ 8 = !![5, 15; 5, 5] := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hB4, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB16 : B ^ 16 = !![15, 14; 16, 15] := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul, hB8, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB32 : B ^ 32 = !![7, 12; 4, 7] := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, hB16, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB64 : B ^ 64 = !![12, 15; 5, 12] := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul, hB32, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB128 : B ^ 128 = !![15, 3; 1, 15] := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul, hB64, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB256 : B ^ 256 = !![7, 5; 13, 7] := by
    rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul, hB128, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB512 : B ^ 512 = !![12, 2; 12, 12] := by
    rw [show (512 : ℕ) = 256 * 2 by rfl, pow_mul, hB256, sq, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB544 : B ^ 544 = !![7, 5; 13, 7] := by
    rw [show (544 : ℕ) = 512 + 32 by rfl, pow_add, hB512, hB32, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB560 : B ^ 560 = !![15, 3; 1, 15] := by
    rw [show (560 : ℕ) = 544 + 16 by rfl, pow_add, hB544, hB16, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hB561 : B ^ 561 = !![5, 8; 14, 5] := by
    rw [show (561 : ℕ) = 560 + 1 by rfl, pow_add, hB560, pow_one, hB, mat2_mul]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  have hz : B ^ 561 - (A ^ 561 - 1) = 0 := aeval_eq_zero_of_dvd hdiv hA64
  have hdiff : B ^ 561 - (A ^ 561 - 1) = !![6, 11; 15, 6] := by
    rw [hB561, hA561, mat2_one, mat2_sub, mat2_sub]
    exact mat2_eq (by decide) (by decide) (by decide) (by decide)
  rw [hdiff] at hz
  have h00 : (!![(6 : ZMod 17), 11; 15, 6] : Matrix (Fin 2) (Fin 2) (ZMod 17)) 0 0 = 0 := by
    rw [hz]; rfl
  exact (by decide : (6 : ZMod 17) ≠ 0) h00

end AgrawalH1Proof

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n k hlo hhi hn1 hcomp ho hk hpk _ hdiv hq
  have hpow : AgrawalH1Proof.powModAux 2 10 n n = 2 := by
    rw [AgrawalH1Proof.powModAux_eq 2 10 n n (by omega)]
    exact AgrawalH1Proof.two_pow_mod_eq_two hlo ho hdiv
  have hodd : n % 2 = 1 := Nat.odd_iff.mp ho
  have hfac : AgrawalH1Proof.hasSmallFactor n = true :=
    AgrawalH1Proof.hasSmallFactor_of_not_prime hn1 hhi ho hcomp
  rcases AgrawalH1Proof.candidate_eq_341_or_561 hlo hhi hodd hfac hpow with rfl | rfl
  · exfalso
    have hk3 : k = 3 := by
      by_contra hne
      have hk4 : 4 ≤ k := by omega
      have h16 : 2 ^ 4 ∣ 341 ^ 2 - 1 := dvd_trans (Nat.pow_dvd_pow 2 hk4) hpk
      exact (by decide : ¬ (2 ^ 4 ∣ 341 ^ 2 - 1)) h16
    subst hk3
    have hq11 := hq 11 (by norm_num) (by norm_num)
    exact AgrawalH1Proof.refute_341 hq11
  · by_contra hnot
    have hk5 : k = 5 := by
      by_cases h6 : 6 ≤ k
      · have h64 : 2 ^ 6 ∣ 561 ^ 2 - 1 := dvd_trans (Nat.pow_dvd_pow 2 h6) hpk
        exact False.elim ((by decide : ¬ (2 ^ 6 ∣ 561 ^ 2 - 1)) h64)
      · by_cases h4 : k ≤ 4
        · have h32 : 2 ^ (k + 1) ∣ 561 ^ 2 - 1 :=
            dvd_trans (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ 5)) (by decide : 2 ^ 5 ∣ 561 ^ 2 - 1)
          exact False.elim (hnot h32)
        · omega
    subst hk5
    have hq17 := hq 17 (by norm_num) (by norm_num)
    exact AgrawalH1Proof.refute_561 hq17
