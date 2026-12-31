import OMAReductions.R_OeisA228552_conjecture_R3_H2_R1

/-!
Proof of `OeisA228552.conjecture.R3.H2.R1.H1` (for all `8 < m ≤ 308`).

For each `m ∈ {9, ..., 308}`, we prove the `m × m` Hankel matrix
`H_m[t, j] = [2(t+j)+5 prime]` is nonsingular modulo a small prime
`p ∈ {2, 3, 5, 7, 11}` via a Bézout–Padé polynomial identity in `(ZMod p)[X]`:
there exist `U₁, U₂` (degree `≤ m`), `R₁, R₂` (degree `≤ m - 1`), and `c ∈ (ZMod p)ˣ`
such that `X^(2m-1) ∣ Uᵢ S - Rᵢ` and `U₁ R₂ - U₂ R₁ = c X^(2m-1)`.
Any nonzero rational kernel vector clears denominators and divides out `p`
to give a nonzero `Q` (degree `< m`) and `R` (degree `< m - 1`) with
`X^(2m-1) ∣ Q S - R`, forcing `Q Rᵢ = Uᵢ R` and hence `Q c X^(2m-1) = 0`.
Polynomial identities are certified via Kronecker base-`2^w` integer packing
with bitwise lane-bound masks and checked purely by kernel reduction.
-/

namespace OMA.OeisA228552_R3_H2_R1_H1

open scoped BigOperators
open Polynomial

/-! ### Part 1: Fast primality check for odd numbers ≤ 1233 -/

private def pMask : ℕ := 0x325044908860049125a0130c261941224a0494422802d02d021b0c10814522922110894192c20d26484c90900c128a20b44a6184512922584816810d324865a0836192930ca05b44a6992d32db

private def isPrimeTrial (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (n ≤ 2 || n % 2 != 0) &&
    (n ≤ 3 || n % 3 != 0) &&
    (n ≤ 5 || n % 5 != 0) &&
    (n ≤ 7 || n % 7 != 0) &&
    (n ≤ 11 || n % 11 != 0) &&
    (n ≤ 13 || n % 13 != 0) &&
    (n ≤ 17 || n % 17 != 0) &&
    (n ≤ 19 || n % 19 != 0) &&
    (n ≤ 23 || n % 23 != 0) &&
    (n ≤ 29 || n % 29 != 0) &&
    (n ≤ 31 || n % 31 != 0)

private lemma natPrime_iff_trial {n : ℕ} (hhi : n < 1369) :
    Nat.Prime n ↔ isPrimeTrial n = true := by
  constructor
  · intro hp
    have h2 : 2 ≤ n := hp.two_le
    have hdiv : ∀ d : ℕ, 2 ≤ d → (n ≤ d ∨ n % d ≠ 0) := by
      intro d hd
      by_cases hle : n ≤ d
      · exact Or.inl hle
      · right
        intro hmod
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
    have h2d := hdiv 2 (by decide)
    have h3d := hdiv 3 (by decide)
    have h5d := hdiv 5 (by decide)
    have h7d := hdiv 7 (by decide)
    have h11d := hdiv 11 (by decide)
    have h13d := hdiv 13 (by decide)
    have h17d := hdiv 17 (by decide)
    have h19d := hdiv 19 (by decide)
    have h23d := hdiv 23 (by decide)
    have h29d := hdiv 29 (by decide)
    have h31d := hdiv 31 (by decide)
    simp only [isPrimeTrial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases h2d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h3d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h5d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h7d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h11d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h13d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h17d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h19d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h23d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h29d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h31d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
  · intro ht
    simp only [isPrimeTrial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h2d⟩, h3d⟩, h5d⟩, h7d⟩, h11d⟩, h13d⟩, h17d⟩, h19d⟩, h23d⟩, h29d⟩, h31d⟩
    by_contra hnp
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hlt : Nat.minFac n < n := by
      have := hmin.two_le
      nlinarith
    have hle36 : Nat.minFac n ≤ 36 := by nlinarith
    have hge2 : 2 ≤ Nat.minFac n := hmin.two_le
    have hmod : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hcheck (d : ℕ) (hd : n ≤ d ∨ n % d ≠ 0) (heq : Nat.minFac n = d) : False := by
      rw [heq] at hlt hmod
      rcases hd with h | h
      · omega
      · exact h hmod
    interval_cases q : Nat.minFac n
    · exact hcheck 2 (by rcases h2d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact hcheck 3 (by rcases h3d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact hcheck 5 (by rcases h5d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact hcheck 7 (by rcases h7d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact hcheck 11 (by rcases h11d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact hcheck 13 (by rcases h13d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact hcheck 17 (by rcases h17d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact hcheck 19 (by rcases h19d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact hcheck 23 (by rcases h23d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact hcheck 29 (by rcases h29d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact hcheck 31 (by rcases h31d with a | a <;> [exact Or.inl (by omega); exact Or.inr a]) rfl
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)
    · exact absurd hmin (by decide)

private def checkPrimeRange (lo : ℕ) : ℕ → ℕ → Bool
  | 0, mask => if lo < 615 then isPrimeTrial (2 * lo + 5) == mask.testBit 0 else true
  | d + 1, mask =>
    checkPrimeRange lo d mask &&
    checkPrimeRange (lo + (1 <<< d)) d (mask >>> (1 <<< d))

private lemma checkPrimeRange_1024 : checkPrimeRange 0 10 pMask = true := by rfl

private lemma checkPrimeRange_sound (d lo mask k : ℕ)
    (h : checkPrimeRange lo d mask = true) (hk : k < 2 ^ d) (hlo : lo + k < 615) :
    isPrimeTrial (2 * (lo + k) + 5) = mask.testBit k := by
  induction d generalizing lo mask k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [checkPrimeRange, show lo < 615 by omega, ↓reduceIte, beq_iff_eq] at h
    exact h
  | succ d ih =>
    simp only [checkPrimeRange, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    by_cases hlt : k < 2 ^ d
    · exact ih lo mask k h.1 hlt hlo
    · have hk' : k - 2 ^ d < 2 ^ d := by
        rw [pow_succ'] at hk; omega
      have hsum : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
      have res := ih (lo + 2 ^ d) (mask >>> 2 ^ d) (k - 2 ^ d) h.2 hk' (by omega)
      rw [hsum, Nat.testBit_shiftRight] at res
      simpa [show 2 ^ d + (k - 2 ^ d) = k by omega] using res

private lemma natPrime_iff_pMask {k : ℕ} (hk : k < 615) :
    Nat.Prime (2 * k + 5) ↔ pMask.testBit k = true := by
  have heq : isPrimeTrial (2 * k + 5) = pMask.testBit k := by
    simpa using checkPrimeRange_sound 10 0 pMask k checkPrimeRange_1024 (by omega) (by omega)
  rw [natPrime_iff_trial (by omega), heq]

/-! ### Part 2: Kronecker base-`B` polynomial decoding -/

private noncomputable def decode (B : ℕ) : ℕ → Polynomial ℕ
  | 0 => 0
  | n + 1 =>
    if hB : B ≤ 1 then 0
    else C ((n + 1) % B) + X * decode B ((n + 1) / B)
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

private lemma decode_zero (_B : ℕ) : decode _B 0 = 0 := by
  rw [decode]

private lemma decode_eq {B : ℕ} (hB : 1 < B) (n : ℕ) :
    decode B n = C (n % B) + X * decode B (n / B) := by
  cases n with
  | zero => simp [decode_zero]
  | succ n =>
    rw [decode]
    simp [show ¬ B ≤ 1 by omega]

private lemma decode_eval {B : ℕ} (hB : 1 < B) (n : ℕ) :
    (decode B n).eval B = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [decode_zero]
    | succ n =>
      rw [decode_eq hB (n + 1)]
      simp only [eval_add, eval_C, eval_mul, eval_X]
      rw [ih ((n + 1) / B) (Nat.div_lt_self (Nat.succ_pos n) hB)]
      exact Nat.mod_add_div (n + 1) B

private lemma decode_coeff {B : ℕ} (hB : 1 < B) (n i : ℕ) :
    (decode B n).coeff i = (n / B ^ i) % B := by
  induction i generalizing n with
  | zero =>
    rw [decode_eq hB n]
    simp
  | succ i ih =>
    rw [decode_eq hB n]
    simp only [coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
    rw [ih (n / B), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma decode_coeff_lt {B : ℕ} (hB : 1 < B) (n i : ℕ) :
    (decode B n).coeff i < B := by
  rw [decode_coeff hB]
  exact Nat.mod_lt _ (by omega)

private lemma decode_coeff_eq_zero_of_lt {B : ℕ} (hB : 1 < B) {n L i : ℕ}
    (hn : n < B ^ L) (hi : L ≤ i) : (decode B n).coeff i = 0 := by
  rw [decode_coeff hB]
  have hle : B ^ L ≤ B ^ i := Nat.pow_le_pow_right (by omega) hi
  simp [Nat.div_eq_of_lt (lt_of_lt_of_le hn hle)]

private lemma eval_lt_pow_of_bound {B L : ℕ} (hB : 1 < B) {P : Polynomial ℕ}
    (hc : ∀ i, P.coeff i < B) (hd : ∀ i, L ≤ i → P.coeff i = 0) :
    P.eval B < B ^ L := by
  induction L generalizing P with
  | zero =>
    have hP0 : P = 0 := by ext i; exact hd i (Nat.zero_le _)
    simp [hP0]
  | succ L ih =>
    have hsplit : P = C (P.coeff 0) + X * P.divX := by
      simpa [add_comm] using (Polynomial.X_mul_divX_add P).symm
    rw [hsplit]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    have hdiv : P.divX.eval B < B ^ L := ih
      (fun i => by simpa [coeff_divX] using hc (i + 1))
      (fun i hi => by simpa [coeff_divX] using hd (i + 1) (by omega))
    have hc0 := hc 0
    rw [pow_succ']
    nlinarith

private lemma poly_eval_injective {B : ℕ} (hB : 1 < B) {P Q : Polynomial ℕ}
    (hP : ∀ i, P.coeff i < B) (hQ : ∀ i, Q.coeff i < B)
    (heq : P.eval B = Q.eval B) : P = Q := by
  ext i
  induction i generalizing P Q with
  | zero =>
    have hmod (R : Polynomial ℕ) (hR : ∀ j, R.coeff j < B) : R.eval B % B = R.coeff 0 := by
      have hsp : R = C (R.coeff 0) + X * R.divX := by
        simpa [add_comm] using (Polynomial.X_mul_divX_add R).symm
      conv_lhs => rw [hsp]
      simp only [eval_add, eval_C, eval_mul, eval_X]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hR 0)]
    rw [← hmod P hP, ← hmod Q hQ, heq]
  | succ i ih =>
    have hdiv (R : Polynomial ℕ) (hR : ∀ j, R.coeff j < B) : R.eval B / B = R.divX.eval B := by
      have hsp : R = C (R.coeff 0) + X * R.divX := by
        simpa [add_comm] using (Polynomial.X_mul_divX_add R).symm
      conv_lhs => rw [hsp]
      simp only [eval_add, eval_C, eval_mul, eval_X]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (hR 0), zero_add]
    have hsub : P.divX.eval B = Q.divX.eval B := by
      rw [← hdiv P hP, ← hdiv Q hQ, heq]
    have := ih (fun j => by simpa [coeff_divX] using hP (j + 1))
               (fun j => by simpa [coeff_divX] using hQ (j + 1)) hsub
    simpa [coeff_divX] using this

private lemma decode_add {B : ℕ} (hB : 1 < B) {a b : ℕ}
    (hb : ∀ i, (decode B a).coeff i + (decode B b).coeff i < B) :
    decode B (a + b) = decode B a + decode B b := by
  apply poly_eval_injective hB (decode_coeff_lt hB _)
  · intro i; simpa [coeff_add] using hb i
  · simp [decode_eval hB]

private lemma decode_mul {B : ℕ} (hB : 1 < B) {a b : ℕ}
    (hb : ∀ i, (decode B a * decode B b).coeff i < B) :
    decode B (a * b) = decode B a * decode B b := by
  apply poly_eval_injective hB (decode_coeff_lt hB _) hb
  simp [decode_eval hB]

private lemma decode_C_mul {B : ℕ} (hB : 1 < B) {c a : ℕ}
    (hb : ∀ i, c * (decode B a).coeff i < B) :
    decode B (c * a) = C c * decode B a := by
  apply poly_eval_injective hB (decode_coeff_lt hB _)
  · intro i; simpa [coeff_C_mul] using hb i
  · simp [decode_eval hB]

private lemma decode_shift {B : ℕ} (hB : 1 < B) (a k : ℕ) :
    decode B (a * B ^ k) = decode B a * X ^ k := by
  apply poly_eval_injective hB (decode_coeff_lt hB _)
  · intro i
    rw [coeff_mul_X_pow']
    split_ifs
    · exact decode_coeff_lt hB a _
    · omega
  · simp [decode_eval hB]

private lemma decode_C_shift {B : ℕ} (hB : 1 < B) {c : ℕ} (hc : c < B) (k : ℕ) :
    decode B (c * B ^ k) = C c * X ^ k := by
  apply poly_eval_injective hB (decode_coeff_lt hB _)
  · intro i
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp [hc, show 0 < B by omega]
  · simp [decode_eval hB]

/-! ### Part 3: Geometric lane masks -/

private def laneOnes (w L : ℕ) : ℕ :=
  ((1 <<< (w * L)) - 1) / ((1 <<< w) - 1)

private def hiMask (w r L : ℕ) : ℕ :=
  ((1 <<< w) - (1 <<< r)) * laneOnes w L

private def loMask (w v L : ℕ) : ℕ :=
  v * laneOnes w L

private lemma geom_sum_mul (B n : ℕ) (hB : 1 ≤ B) :
    (B - 1) * ∑ j ∈ Finset.range n, B ^ j = B ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, pow_succ]
    have hpos : 1 ≤ B ^ n := Nat.one_le_pow _ _ (by omega)
    zify [hpos, hB, show 1 ≤ B ^ n * B by nlinarith]
    ring

private lemma laneOnes_eq_sum {w L : ℕ} (hw : 0 < w) :
    laneOnes w L = ∑ j ∈ Finset.range L, (2 ^ w) ^ j := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  simp only [laneOnes, Nat.shiftLeft_eq, one_mul]
  rw [pow_mul, ← geom_sum_mul (2 ^ w) L (by omega), Nat.mul_div_cancel_left _ (by omega)]

private lemma laneOnes_lt {w L : ℕ} (hw : 0 < w) :
    laneOnes w L < (2 ^ w) ^ L := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  rw [laneOnes_eq_sum hw]
  have hg := geom_sum_mul (2 ^ w) L (by omega)
  have hpos : 1 ≤ (2 ^ w) ^ L := Nat.one_le_pow _ _ (by omega)
  calc ∑ j ∈ Finset.range L, (2 ^ w) ^ j
      ≤ (2 ^ w - 1) * ∑ j ∈ Finset.range L, (2 ^ w) ^ j := Nat.le_mul_of_pos_left _ (by omega)
    _ = (2 ^ w) ^ L - 1 := hg
    _ < (2 ^ w) ^ L := by omega

private lemma laneOnes_coeff {w L i : ℕ} (hw : 0 < w) (hi : i < L) :
    (laneOnes w L / (2 ^ w) ^ i) % (2 ^ w) = 1 := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  have hval : decode (2 ^ w) (laneOnes w L) = ∑ j ∈ Finset.range L, X ^ j := by
    apply poly_eval_injective hB (decode_coeff_lt hB _)
    · intro j
      simp only [finsetSum_coeff, coeff_X_pow]
      rw [Finset.sum_ite_eq]
      split_ifs <;> omega
    · simp [decode_eval hB, laneOnes_eq_sum hw]
  rw [← decode_coeff hB, hval]
  simp only [finsetSum_coeff, coeff_X_pow]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hi)]

private lemma loMask_lt {w v L : ℕ} (hw : 0 < w) (hv : v < 2 ^ w) :
    loMask w v L < (2 ^ w) ^ L := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  rw [loMask, laneOnes_eq_sum hw]
  have hg := geom_sum_mul (2 ^ w) L (by omega)
  have hpos : 1 ≤ (2 ^ w) ^ L := Nat.one_le_pow _ _ (by omega)
  calc v * ∑ j ∈ Finset.range L, (2 ^ w) ^ j
      ≤ (2 ^ w - 1) * ∑ j ∈ Finset.range L, (2 ^ w) ^ j := Nat.mul_le_mul_right _ (by omega)
    _ = (2 ^ w) ^ L - 1 := hg
    _ < (2 ^ w) ^ L := by omega

private lemma loMask_coeff {w v L i : ℕ} (hw : 0 < w) (hv : v < 2 ^ w) (hi : i < L) :
    (decode (2 ^ w) (loMask w v L)).coeff i = v := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  have hmul : decode (2 ^ w) (v * laneOnes w L) = C v * decode (2 ^ w) (laneOnes w L) := by
    apply decode_C_mul hB
    intro j
    rw [decode_coeff hB]
    by_cases hj : j < L
    · rw [laneOnes_coeff hw hj]; simpa using hv
    · rw [Nat.div_eq_of_lt (lt_of_lt_of_le (laneOnes_lt hw)
        (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp [show 0 < 2 ^ w by omega]
  change (decode (2 ^ w) (v * laneOnes w L)).coeff i = v
  rw [hmul, coeff_C_mul, decode_coeff hB, laneOnes_coeff hw hi, mul_one]

private lemma testBit_lane {w i b n : ℕ} (hb : b < w) :
    ((n / (2 ^ w) ^ i) % 2 ^ w).testBit b = n.testBit (w * i + b) := by
  have hmod : ∀ x : ℕ, (x % 2 ^ w) / 2 ^ b % 2 = x / 2 ^ b % 2 := by
    intro x
    have hwb : 2 ^ w = 2 ^ (w - b) * 2 ^ b := by rw [← pow_add]; congr 1; omega
    have h2dvd : 2 ∣ 2 ^ (w - b) := dvd_pow_self 2 (by omega)
    rw [hwb, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ h2dvd]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hmod]
  congr 2
  rw [← pow_mul, Nat.div_div_eq_div_mul, Nat.pow_add]

private lemma hiMask_testBit {w r L i b : ℕ} (hr : r ≤ w) (hi : i < L) (hb : b < w) :
    (hiMask w r L).testBit (w * i + b) = decide (r ≤ b) := by
  have hw : 0 < w := by omega
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  have hlt : 2 ^ w - 2 ^ r < 2 ^ w := by
    have : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega); omega
  have hcoeff : (decode (2 ^ w) (hiMask w r L)).coeff i = 2 ^ w - 2 ^ r := by
    simpa [hiMask, loMask, Nat.shiftLeft_eq] using loMask_coeff hw hlt hi
  rw [← testBit_lane hb, ← decode_coeff hB, hcoeff]
  have hfac : 2 ^ w - 2 ^ r = 2 ^ r * (2 ^ (w - r) - 1) := by
    have hle : 2 ^ r ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hr
    have hsum : 2 ^ r * 2 ^ (w - r) = 2 ^ w := by rw [← pow_add]; congr 1; omega
    rw [Nat.mul_sub_left_distrib, mul_one, hsum]
  rw [hfac, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hrb : r ≤ b
  · have hdiv_eq : 2 ^ r * (2 ^ (w - r) - 1) / 2 ^ b = 2 ^ (w - b) - 1 := by
      have hpb : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by rw [← pow_add]; congr 1; omega
      rw [hpb, Nat.mul_div_mul_left _ _ (by positivity)]
      have hsplit : 2 ^ (w - r) = 2 ^ (b - r) * 2 ^ (w - b) := by rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have h1 : 1 ≤ 2 ^ (b - r) * 2 ^ (w - b) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h2 : 1 ≤ 2 ^ (w - b) := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ 2 ^ (b - r) := Nat.one_le_pow _ _ (by omega)
      have : 2 ^ (b - r) * 2 ^ (w - b) - 1 =
          2 ^ (b - r) * (2 ^ (w - b) - 1) + (2 ^ (b - r) - 1) := by
        zify [h1, h2, h3]; ring
      rw [this, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv_eq]
    have hodd : (2 ^ (w - b) - 1) % 2 = 1 := by
      have : 2 ^ (w - b) = 2 * 2 ^ (w - b - 1) := by rw [← pow_succ']; congr 1; omega
      have h1 : 1 ≤ 2 ^ (w - b - 1) := Nat.one_le_pow _ _ (by omega)
      rw [this]; omega
    simp [hrb, hodd]
  · have hdiv_eq : 2 ^ r * (2 ^ (w - r) - 1) / 2 ^ b % 2 = 0 := by
      have hpr : 2 ^ r = 2 ^ b * 2 ^ (r - b) := by rw [← pow_add]; congr 1; omega
      rw [hpr, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
    simp [hrb, hdiv_eq]

private lemma lt_of_sr_eq_zero {w L n : ℕ} (hsz : n >>> (w * L) = 0) :
    n < (2 ^ w) ^ L := by
  rw [← pow_mul]
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hsz
  exact hsz.resolve_left (by positivity)

private lemma allDigits_lt_pow2 {w r L n : ℕ} (hw : 0 < w) (hr : r ≤ w)
    (hsz : n >>> (w * L) = 0) (hm : n &&& hiMask w r L = 0) :
    ∀ i, (decode (2 ^ w) n).coeff i < 2 ^ r := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  have hlt : n < (2 ^ w) ^ L := lt_of_sr_eq_zero hsz
  intro i
  by_cases hi : i < L
  · rw [decode_coeff hB]
    set d := (n / (2 ^ w) ^ i) % 2 ^ w
    have hd_lt : d < 2 ^ w := Nat.mod_lt _ (by omega)
    have hno_hi : ∀ b, r ≤ b → b < w → d.testBit b = false := by
      intro b hrb hbw
      have h0 : (n &&& hiMask w r L).testBit (w * i + b) = false := by simp [hm]
      rw [Nat.testBit_and, hiMask_testBit hr hi hbw, decide_eq_true hrb, Bool.and_true] at h0
      rw [show d = (n / (2 ^ w) ^ i) % 2 ^ w from rfl, testBit_lane hbw, h0]
    have hlt_all : ∀ k, k ≤ w - r → d < 2 ^ (r + k) → d < 2 ^ r := by
      intro k
      induction k with
      | zero => intro _ h; simpa using h
      | succ k ih =>
        intro hk h
        apply ih (by omega)
        by_contra hge
        push Not at hge
        have hbit : d.testBit (r + k) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have : d / 2 ^ (r + k) = 1 := by
            rw [show r + (k + 1) = r + k + 1 by omega, pow_succ'] at h
            exact Nat.le_antisymm (by
              have := Nat.div_lt_of_lt_mul (show d < 2 ^ (r + k) * 2 by linarith)
              omega) (Nat.div_pos hge (by positivity))
          simp [this]
        have hf := hno_hi (r + k) (by omega) (by omega)
        simp [hf] at hbit
    exact hlt_all (w - r) (le_refl _) (by rwa [show r + (w - r) = w by omega])
  · rw [decode_coeff_eq_zero_of_lt hB hlt (by omega)]
    positivity

private lemma allDigits_lt_p {w r p L n : ℕ} (hw : 0 < w) (hr : r < w) (hp : p ≤ 2 ^ r)
    (hpos : 0 < p) (hsz : n >>> (w * L) = 0)
    (hm1 : n &&& hiMask w r L = 0)
    (hm2 : (n + loMask w (2 ^ r - p) L) &&& hiMask w r L = 0) :
    ∀ i, (decode (2 ^ w) n).coeff i < p := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  have h2r_le : 2 ^ r * 2 ≤ 2 ^ w := by
    have : 2 ^ (r + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [pow_succ] using this
  have hd_lt : ∀ i, (decode (2 ^ w) n).coeff i < 2 ^ r := allDigits_lt_pow2 hw (by omega) hsz hm1
  have hlt_n : n < (2 ^ w) ^ L := lt_of_sr_eq_zero hsz
  have hv_lt : 2 ^ r - p < 2 ^ w := by omega
  have hsum_bound : ∀ i, (decode (2 ^ w) n).coeff i +
      (decode (2 ^ w) (loMask w (2 ^ r - p) L)).coeff i < 2 ^ w := by
    intro i
    by_cases hi : i < L
    · rw [loMask_coeff hw hv_lt hi]; have := hd_lt i; omega
    · rw [decode_coeff_eq_zero_of_lt hB hlt_n (by omega),
          decode_coeff_eq_zero_of_lt hB (loMask_lt hw hv_lt) (by omega)]
      omega
  have hadd : decode (2 ^ w) (n + loMask w (2 ^ r - p) L) =
      decode (2 ^ w) n + decode (2 ^ w) (loMask w (2 ^ r - p) L) :=
    decode_add hB hsum_bound
  have hsz2 : (n + loMask w (2 ^ r - p) L) >>> (w * L) = 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    apply Nat.div_eq_of_lt
    rw [← decode_eval hB (n + loMask w (2 ^ r - p) L)]
    apply eval_lt_pow_of_bound hB (decode_coeff_lt hB _)
    intro i hi
    rw [hadd, coeff_add,
        decode_coeff_eq_zero_of_lt hB hlt_n hi,
        decode_coeff_eq_zero_of_lt hB (loMask_lt hw hv_lt) hi, add_zero]
  intro i
  by_cases hi : i < L
  · have := allDigits_lt_pow2 hw (by omega) hsz2 hm2 i
    rw [hadd, coeff_add, loMask_coeff hw hv_lt hi] at this
    omega
  · rw [decode_coeff_eq_zero_of_lt hB hlt_n (by omega)]
    exact hpos

/-! ### Part 4: Encoding the prime-indicator polynomial `S_m` -/

private def encodeBitsPow (w : ℕ) : ℕ → ℕ → ℕ
  | 0, mask => if mask.testBit 0 then 1 else 0
  | d + 1, mask =>
    let half := 1 <<< d
    encodeBitsPow w d mask + (encodeBitsPow w d (mask >>> half) <<< (w * half))

private lemma encodeBitsPow_lt {w : ℕ} (hw : 0 < w) (d mask : ℕ) :
    encodeBitsPow w d mask < (2 ^ w) ^ (2 ^ d) := by
  induction d generalizing mask with
  | zero =>
    have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
    simp only [encodeBitsPow, pow_zero, pow_one]
    split_ifs <;> omega
  | succ d ih =>
    simp only [encodeBitsPow, Nat.shiftLeft_eq, one_mul]
    have h1 := ih mask
    have h2 := ih (mask >>> 2 ^ d)
    have hpow : (2 ^ w) ^ (2 ^ (d + 1)) = (2 ^ w) ^ (2 ^ d) * (2 ^ w) ^ (2 ^ d) := by
      rw [← pow_add, show 2 ^ d + 2 ^ d = 2 ^ (d + 1) by ring]
    rw [hpow, pow_mul]
    nlinarith

private lemma encodeBitsPow_decode {w : ℕ} (hw : 0 < w) (d mask : ℕ) :
    decode (2 ^ w) (encodeBitsPow w d mask) =
      ∑ j ∈ Finset.range (2 ^ d), if mask.testBit j then X ^ j else 0 := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  induction d generalizing mask with
  | zero =>
    simp only [encodeBitsPow, pow_zero, Finset.range_one, Finset.sum_singleton]
    split_ifs
    · rw [decode_eq hB 1, Nat.mod_eq_of_lt hB, Nat.div_eq_of_lt hB, decode_zero]; simp
    · simp [decode_zero]
  | succ d ih =>
    simp only [encodeBitsPow, Nat.shiftLeft_eq, one_mul]
    have hlt1 : encodeBitsPow w d mask < (2 ^ w) ^ (2 ^ d) := encodeBitsPow_lt hw d mask
    have hsh : encodeBitsPow w d (mask >>> 2 ^ d) * 2 ^ (w * 2 ^ d) =
        encodeBitsPow w d (mask >>> 2 ^ d) * (2 ^ w) ^ (2 ^ d) := by rw [pow_mul]
    rw [hsh]
    have hadd : decode (2 ^ w) (encodeBitsPow w d mask +
        encodeBitsPow w d (mask >>> 2 ^ d) * (2 ^ w) ^ (2 ^ d)) =
        decode (2 ^ w) (encodeBitsPow w d mask) +
        decode (2 ^ w) (encodeBitsPow w d (mask >>> 2 ^ d)) * X ^ (2 ^ d) := by
      rw [← decode_shift hB _ (2 ^ d)]
      apply decode_add hB
      intro i
      rw [decode_shift hB, coeff_mul_X_pow']
      by_cases hi : 2 ^ d ≤ i
      · rw [if_pos hi, decode_coeff_eq_zero_of_lt hB hlt1 hi, zero_add]
        exact decode_coeff_lt hB _ _
      · rw [if_neg hi, add_zero]
        exact decode_coeff_lt hB _ _
    rw [hadd, ih mask, ih (mask >>> 2 ^ d)]
    have hsplit : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hsplit, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.testBit_shiftRight]
    split_ifs <;> simp [pow_add, mul_comm]

private def SFull (w : ℕ) : ℕ := encodeBitsPow w 10 pMask

private lemma decode_SMask {w m : ℕ} (hw : 0 < w) (hm : m ≤ 308) :
    decode (2 ^ w) (SFull w &&& ((1 <<< (w * (2 * m - 1))) - 1)) =
      ∑ j ∈ Finset.range (2 * m - 1), if Nat.Prime (2 * j + 5) then X ^ j else 0 := by
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  have hand : ∀ n k : ℕ, n &&& ((1 <<< k) - 1) = n % 2 ^ k := by
    intro n k; rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  rw [hand, pow_mul]
  ext i
  rw [decode_coeff hB]
  have hmod_coeff : ((SFull w % (2 ^ w) ^ (2 * m - 1)) / (2 ^ w) ^ i) % 2 ^ w =
      if i < 2 * m - 1 then (decode (2 ^ w) (SFull w)).coeff i else 0 := by
    rw [decode_coeff hB]
    split_ifs with hi
    · have hpow : (2 ^ w) ^ (2 * m - 1) = (2 ^ w) ^ (2 * m - 1 - i) * (2 ^ w) ^ i := by
        rw [← pow_add]; congr 1; omega
      have hdvd : 2 ^ w ∣ (2 ^ w) ^ (2 * m - 1 - i) := dvd_pow_self _ (by omega)
      rw [hpow, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ hdvd]
    · have hlt : SFull w % (2 ^ w) ^ (2 * m - 1) < (2 ^ w) ^ (2 * m - 1) :=
        Nat.mod_lt _ (by positivity)
      have hle : (2 ^ w) ^ (2 * m - 1) ≤ (2 ^ w) ^ i :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simp [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle)]
  have hcoeff_ite : ∀ (P : Prop) [Decidable P] (j i : ℕ),
      (if P then (X : Polynomial ℕ) ^ j else 0).coeff i = if P ∧ i = j then 1 else 0 := by
    intro P _ j i; by_cases hP : P <;> simp [hP, coeff_X_pow]
  rw [hmod_coeff, SFull, encodeBitsPow_decode hw]
  simp only [finsetSum_coeff, hcoeff_ite]
  split_ifs with hi
  · rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp only [and_true]
      by_cases hp : Nat.Prime (2 * i + 5)
      · rw [if_pos hp, if_pos ((natPrime_iff_pMask (by omega)).mp hp)]
      · rw [if_neg hp]
        have hbf : pMask.testBit i = false := by
          cases h : pMask.testBit i
          · rfl
          · exact absurd ((natPrime_iff_pMask (by omega)).mpr h) hp
        simp [hbf]
    · intro b _ hbi; simp [Ne.symm hbi]
    · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    · intro b _ hbi; simp [Ne.symm hbi]
    · intro hni; exact absurd (Finset.mem_range.mpr (by omega)) hni
  · symm
    apply Finset.sum_eq_zero
    intro j hj
    have := Finset.mem_range.mp hj
    have : i ≠ j := by omega
    simp [this]

/-! ### Part 5: Bézout–Padé nonsingularity & `ℚ → ZMod p` reduction -/

private lemma exists_int_prim_kernel {m p : ℕ} [Fact p.Prime] (c : Fin m → ℚ) (hc : c ≠ 0)
    (hsum : ∀ t < m, ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0) :
    ∃ d : Fin m → ZMod p, d ≠ 0 ∧
      ∀ t < m, ∑ j : Fin m, d j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ZMod p) else 0) = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  let D : ℕ := ∏ i : Fin m, (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).den_pos
  let a0 : Fin m → ℤ := fun j => (c j).num * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℤ)
  have ha0_cast : ∀ j : Fin m, (a0 j : ℚ) = (D : ℚ) * c j := by
    intro j
    have hD_split : (D : ℚ) = ((c j).den : ℚ) * ∏ i ∈ Finset.univ.erase j, ((c i).den : ℚ) := by
      simp only [D, Nat.cast_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun i => ((c i).den : ℚ)) (Finset.mem_univ j)).symm
    rw [hD_split]
    have hden_ne : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).den_ne_zero
    have hnum_eq : ((c j).num : ℚ) = c j * ((c j).den : ℚ) :=
      ((eq_div_iff hden_ne).mp (Rat.num_div_den (c j)).symm).symm
    simp only [a0, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hnum_eq]
    ring
  have ha0_ne : a0 ≠ 0 := by
    intro h0
    apply hc; ext j
    have := ha0_cast j
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have ha0_sum : ∀ t < m,
      ∑ j : Fin m, a0 j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℤ) else 0) = 0 := by
    intro t ht
    apply Int.cast_injective (α := ℚ)
    push_cast
    calc ∑ j : Fin m, (a0 j : ℚ) * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0)
        = ∑ j : Fin m, (D : ℚ) * (c j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0)) := by
          apply Finset.sum_congr rfl; intro j _; rw [ha0_cast j]; ring
      _ = (D : ℚ) * ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hsum t ht, mul_zero]
  have hred : ∀ (n : ℕ) (a : Fin m → ℤ), ∑ j : Fin m, (a j).natAbs = n → a ≠ 0 →
      (∀ t < m, ∑ j : Fin m, a j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℤ) else 0) = 0) →
      ∃ d : Fin m → ZMod p, d ≠ 0 ∧
        ∀ t < m, ∑ j : Fin m, d j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ZMod p) else 0) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn hane hasum
      by_cases hall : ∀ j : Fin m, (p : ℤ) ∣ a j
      · let a' : Fin m → ℤ := fun j => a j / (p : ℤ)
        have ha_eq : ∀ j : Fin m, a j = (p : ℤ) * a' j := fun j =>
          (Int.mul_ediv_cancel' (hall j)).symm
        have ha'_ne : a' ≠ 0 := by
          intro h0; apply hane; ext j; rw [ha_eq j, h0]; simp
        have ha'_sum : ∀ t < m,
            ∑ j : Fin m, a' j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℤ) else 0) = 0 := by
          intro t ht
          have h := hasum t ht
          have hmul : (p : ℤ) * ∑ j : Fin m, a' j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℤ) else 0) = 0 := by
            rw [Finset.mul_sum]
            convert h using 2 with j
            rw [ha_eq j]; ring
          exact (mul_eq_zero.mp hmul).resolve_left (by omega)
        have hlt : ∑ j : Fin m, (a' j).natAbs < n := by
          rw [← hn]
          have hex : ∃ j0 : Fin m, a j0 ≠ 0 := by
            by_contra hall0; push Not at hall0; exact hane (funext hall0)
          rcases hex with ⟨j0, hj0⟩
          apply Finset.sum_lt_sum
          · intro j _
            rw [ha_eq j, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_left _ hp_pos
          · refine ⟨j0, Finset.mem_univ j0, ?_⟩
            rw [ha_eq j0, Int.natAbs_mul, Int.natAbs_natCast]
            have ha'pos : 0 < (a' j0).natAbs := by
              rw [Int.natAbs_pos]; intro h0; rw [ha_eq j0, h0, mul_zero] at hj0; exact hj0 rfl
            nlinarith
        exact ih _ hlt a' rfl ha'_ne ha'_sum
      · push Not at hall
        rcases hall with ⟨j0, hj0⟩
        refine ⟨fun j => (a j : ZMod p), ?_, ?_⟩
        · intro h0
          have := congrFun h0 j0
          simp only [Pi.zero_apply] at this
          exact hj0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (a j0) p).mp this)
        · intro t ht
          have h := congrArg (Int.cast (R := ZMod p)) (hasum t ht)
          push_cast at h
          simpa using h
  exact hred _ a0 rfl ha0_ne ha0_sum

private lemma bezout_pade_no_short_fit {m p : ℕ} [Fact p.Prime] (hm : 0 < m)
    (U1 R1 U2 R2 : Polynomial (ZMod p)) (c : ZMod p) (hc : c ≠ 0)
    (hU1 : ∀ i, m + 1 ≤ i → U1.coeff i = 0)
    (hU2 : ∀ i, m + 1 ≤ i → U2.coeff i = 0)
    (hR1 : ∀ i, m ≤ i → R1.coeff i = 0)
    (hR2 : ∀ i, m ≤ i → R2.coeff i = 0)
    (hdvd1 : X ^ (2 * m - 1) ∣
      U1 * (∑ k ∈ Finset.range (2 * m - 1), if Nat.Prime (2 * k + 5) then (X : Polynomial (ZMod p)) ^ k else 0) - R1)
    (hdvd2 : X ^ (2 * m - 1) ∣
      U2 * (∑ k ∈ Finset.range (2 * m - 1), if Nat.Prime (2 * k + 5) then (X : Polynomial (ZMod p)) ^ k else 0) - R2)
    (hdet : U1 * R2 - U2 * R1 = C c * X ^ (2 * m - 1)) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 := by
  rintro ⟨cv, hcv_ne, hcv_sum⟩
  set S : Polynomial (ZMod p) :=
    ∑ k ∈ Finset.range (2 * m - 1), if Nat.Prime (2 * k + 5) then X ^ k else 0
  have hred : ∀ t < m,
      ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 := by
    intro t ht
    exact hcv_sum t (fun j _ => by have := j.isLt; omega)
  obtain ⟨d, hd_ne, hd_sum⟩ := exists_int_prim_kernel (p := p) cv hcv_ne hred
  let Q : Polynomial (ZMod p) := ∑ j : Fin m, C (d j) * X ^ (m - 1 - j.val)
  have hQ_coeff : ∀ i, i < m → Q.coeff i = d ⟨m - 1 - i, by omega⟩ := by
    intro i hi
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    have heq_idx : ∀ j : Fin m, (i = m - 1 - j.val) ↔ j = ⟨m - 1 - i, by omega⟩ := by
      intro j; constructor
      · intro h; ext; have := j.isLt; dsimp; omega
      · intro h; subst h; dsimp; omega
    calc ∑ j : Fin m, d j * (if i = m - 1 - j.val then 1 else 0)
        = ∑ j : Fin m, if j = ⟨m - 1 - i, by omega⟩ then d j else 0 := by
          apply Finset.sum_congr rfl; intro j _
          by_cases hj : j = ⟨m - 1 - i, by omega⟩
          · rw [if_pos ((heq_idx j).mpr hj), if_pos hj, mul_one]
          · rw [if_neg (mt (heq_idx j).mp hj), if_neg hj, mul_zero]
      _ = d ⟨m - 1 - i, by omega⟩ := by simp
  have hQ_deg : ∀ i, m ≤ i → Q.coeff i = 0 := by
    intro i hi
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    apply Finset.sum_eq_zero; intro j _
    have := j.isLt
    rw [if_neg (by omega), mul_zero]
  have hQ_ne : Q ≠ 0 := by
    have hex : ∃ j0 : Fin m, d j0 ≠ 0 := by
      by_contra h0; push Not at h0; exact hd_ne (funext h0)
    rcases hex with ⟨j0, hj0⟩
    intro hQ0
    have := hQ_coeff (m - 1 - j0.val) (by omega)
    rw [hQ0, coeff_zero] at this
    have hj_eq : (⟨m - 1 - (m - 1 - j0.val), by omega⟩ : Fin m) = j0 := by
      ext; have := j0.isLt; dsimp; omega
    rw [hj_eq] at this
    exact hj0 this.symm
  have hQS_zero : ∀ k, m - 1 ≤ k → k < 2 * m - 1 → (Q * S).coeff k = 0 := by
    intro k hk1 hk2
    set t := k - (m - 1)
    have ht : t < m := by omega
    rw [show Q * S = ∑ j : Fin m, (C (d j) * X ^ (m - 1 - j.val)) * S by simp [Q, Finset.sum_mul]]
    rw [finsetSum_coeff]
    have hterm : ∀ j : Fin m,
        ((C (d j) * X ^ (m - 1 - j.val)) * S).coeff k =
          d j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ZMod p) else 0) := by
      intro j
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      have hle : m - 1 - j.val ≤ k := by omega
      rw [if_pos hle]
      congr 1
      have hidx : k - (m - 1 - j.val) = t + j.val := by have := j.isLt; omega
      rw [hidx]
      simp only [S, finsetSum_coeff]
      rw [Finset.sum_eq_single (t + j.val)]
      · by_cases hp : Nat.Prime (2 * (t + j.val) + 5) <;> simp [hp, coeff_X_pow]
      · intro b _ hbi
        by_cases hp : Nat.Prime (2 * b + 5) <;> simp [hp, coeff_X_pow, Ne.symm hbi]
      · intro hni; exact absurd (Finset.mem_range.mpr (by have := j.isLt; omega)) hni
    simp_rw [hterm]
    exact hd_sum t ht
  let R : Polynomial (ZMod p) := ∑ k ∈ Finset.range (m - 1), C ((Q * S).coeff k) * X ^ k
  have hR_deg : ∀ i, m - 1 ≤ i → R.coeff i = 0 := by
    intro i hi
    simp only [R, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    apply Finset.sum_eq_zero; intro k hk
    have := Finset.mem_range.mp hk
    rw [if_neg (by omega), mul_zero]
  have hdvdQ : X ^ (2 * m - 1) ∣ Q * S - R := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub]
    by_cases hkm : k < m - 1
    · have hRc : R.coeff k = (Q * S).coeff k := by
        simp only [R, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        calc ∑ j ∈ Finset.range (m - 1), (Q * S).coeff j * (if k = j then 1 else 0)
            = ∑ j ∈ Finset.range (m - 1), if k = j then (Q * S).coeff j else 0 := by
              apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
          _ = (Q * S).coeff k := by simp [hkm]
      rw [hRc, sub_self]
    · rw [hQS_zero k (by omega) hk, hR_deg k (by omega), sub_self]
  have mul_deg_zero : ∀ {A B : Polynomial (ZMod p)} {a b : ℕ},
      (∀ i, a ≤ i → A.coeff i = 0) → (∀ i, b ≤ i → B.coeff i = 0) →
      ∀ k, a + b - 1 ≤ k → (A * B).coeff k = 0 := by
    intro A B a b hA hB k hk
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum_x : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : a ≤ x.1
    · rw [hA x.1 h1, zero_mul]
    · rw [hB x.2 (by omega), mul_zero]
  have hQR : ∀ (Ui Ri : Polynomial (ZMod p)),
      (∀ i, m + 1 ≤ i → Ui.coeff i = 0) → (∀ i, m ≤ i → Ri.coeff i = 0) →
      X ^ (2 * m - 1) ∣ Ui * S - Ri → Q * Ri = Ui * R := by
    intro Ui Ri hUi hRi hdvdUi
    have hdvd_diff : X ^ (2 * m - 1) ∣ Q * Ri - Ui * R := by
      have : Q * Ri - Ui * R = Ui * (Q * S - R) - Q * (Ui * S - Ri) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hdvdQ _) (dvd_mul_of_dvd_right hdvdUi _)
    apply sub_eq_zero.mp
    ext k
    rw [coeff_zero]
    by_cases hk : k < 2 * m - 1
    · exact (Polynomial.X_pow_dvd_iff.mp hdvd_diff) k hk
    · rw [coeff_sub,
          mul_deg_zero hQ_deg hRi k (by omega),
          mul_deg_zero hUi hR_deg k (by omega), sub_self]
  have h1 := hQR U1 R1 hU1 hR1 hdvd1
  have h2 := hQR U2 R2 hU2 hR2 hdvd2
  have hkill : Q * (C c * X ^ (2 * m - 1)) = 0 := by
    calc Q * (C c * X ^ (2 * m - 1))
        = Q * (U1 * R2 - U2 * R1) := by rw [hdet]
      _ = U1 * (Q * R2) - U2 * (Q * R1) := by ring
      _ = U1 * (U2 * R) - U2 * (U1 * R) := by rw [h1, h2]
      _ = 0 := by ring
  have hne : C c * X ^ (2 * m - 1) ≠ (0 : Polynomial (ZMod p)) :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero _ Polynomial.X_ne_zero)
  exact hQ_ne ((mul_eq_zero.mp hkill).resolve_right hne)

/-! ### Part 6: Verified Kronecker certificate checker -/

private def checkMaskP (w r p L n : ℕ) : Bool :=
  (n >>> (w * L) == 0) &&
  (n &&& hiMask w r L == 0) &&
  ((n + loMask w ((1 <<< r) - p) L) &&& hiMask w r L == 0)

private def checkMaskR (w r L n : ℕ) : Bool :=
  (n >>> (w * L) == 0) &&
  (n &&& hiMask w r L == 0)

private def sfull_11 : ℕ := 0x801000000008000000040000100000000000000004000000000040000000200000001000000000000020000000000200000000000004008000000000000000000000000000004000000020000000100000000001000000008000000040000100200000800000000000000000000000100000000801000000000000020040000000000000800000004008000000000000100200000001000004000000000000000100000000800000000008000000040000000200000800000000000000000040000000200000001000004000000000040000000000000800000000008000020000000000000000000000000008000020040000100000000000000000008000020040000100000000000000000008000000000000100200000801000000000000020040000000000000001000000000000020000000000000000001000004000000000040000100000000800000000008000020000000100000000800000000008000000000000100000000001000000000000020000000000200000001000004000000000000000100200000001000000008000020040000000000000800000000000000020040000100000000800000004008000000040000000200000000000004000000020040000000200000001000000000000020000000100000000000000000000000020040000000000000001000000008000020000000000200000800000000008000000000000000200000801000004000000000040000000200000800000004008000000000000100200000000000004000000000040000100000000001000000008000020000000100000000800000000008000000040000100200000000000004000000020000000000000000001000004008000020000000000000000001000000000000020040000100000000801000000008000000040000000200000000000004008000000040000100200000800000000000000020000000000000000801000004008000000000000100200000001000000008000020000000100000000801000000000000020040000000200000800000000000000000040000100200000801000004000000000040000000200000800000004008000020000000100200000001000000008000020040000100000000801000000008000020040000100200000801
private def sfull_13 : ℕ := 0x2001000000000200000000040000010000000000000000000400000000000040000000008000000001000000000000000080000000000008000000000000000400200000000000000000000000000000000000400000000080000000010000000000001000000000200000000040000010008000002000000000000000000000000000010000000002001000000000000000080040000000000000002000000000400200000000000000010008000000001000000400000000000000000010000000002000000000000200000000040000000008000002000000000000000000000040000000008000000001000000400000000000040000000000000002000000000000200000080000000000000000000000000000000200000080040000010000000000000000000000200000080040000010000000000000000000000200000000000000010008000002001000000000000000080040000000000000000001000000000000000080000000000000000000001000000400000000000040000010000000002000000000000200000080000000010000000002000000000000200000000000000010000000000001000000000000000080000000000008000000001000000400000000000000000010008000000001000000000200000080040000000000000002000000000000000000080040000010000000002000000000400200000000040000000008000000000000000400000000080040000000008000000001000000000000000080000000010000000000000000000000000000080040000000000000000001000000000200000080000000000008000002000000000000200000000000000000008000002001000000400000000000040000000008000002000000000400200000000000000010008000000000000000400000000000040000010000000000001000000000200000080000000010000000002000000000000200000000040000010008000000000000000400000000080000000000000000000001000000400200000080000000000000000000001000000000000000080040000010000000002001000000000200000000040000000008000000000000000400200000000040000010008000002000000000000000000080000000000000000002001000000400200000000000000010008000000001000000000200000080000000010000000002001000000000000000080040000000008000002000000000000000000000040000010008000002001000000400000000000040000000008000002000000000400200000080000000010008000000001000000000200000080040000010000000002001000000000200000080040000010008000002001
private def sfull_14 : ℕ := 0x4001000000000040000000001000000100000000000000000000100000000000001000000000040000000001000000000000000004000000000000040000000000000000100040000000000000000000000000000000000000100000000004000000000100000000000001000000000040000000001000000100040000004000000000000000000000000000000100000000004001000000000000000004001000000000000000004000000000100040000000000000000100040000000001000000100000000000000000000100000000004000000000000040000000001000000000040000004000000000000000000000001000000000040000000001000000100000000000001000000000000000004000000000000040000004000000000000000000000000000000000040000004001000000100000000000000000000000040000004001000000100000000000000000000000040000000000000000100040000004001000000000000000004001000000000000000000001000000000000000004000000000000000000000001000000100000000000001000000100000000004000000000000040000004000000000100000000004000000000000040000000000000000100000000000001000000000000000004000000000000040000000001000000100000000000000000000100040000000001000000000040000004001000000000000000004000000000000000000004001000000100000000004000000000100040000000001000000000040000000000000000100000000004001000000000040000000001000000000000000004000000000100000000000000000000000000000004001000000000000000000001000000000040000004000000000000040000004000000000000040000000000000000000040000004001000000100000000000001000000000040000004000000000100040000000000000000100040000000000000000100000000000001000000100000000000001000000000040000004000000000100000000004000000000000040000000001000000100040000000000000000100000000004000000000000000000000001000000100040000004000000000000000000000001000000000000000004001000000100000000004001000000000040000000001000000000040000000000000000100040000000001000000100040000004000000000000000000004000000000000000000004001000000100040000000000000000100040000000001000000000040000004000000000100000000004001000000000000000004001000000000040000004000000000000000000000001000000100040000004001000000100000000000001000000000040000004000000000100040000004000000000100040000000001000000000040000004001000000100000000004001000000000040000004001000000100040000004001
private def sfull_16 : ℕ := 0x10001000000000001000000000001000000010000000000000000000000010000000000000001000000000001000000000001000000000000000000010000000000000001000000000000000000010001000000000000000000000000000000000000000000010000000000010000000000010000000000000001000000000001000000000001000000010001000000010000000000000000000000000000000000010000000000010001000000000000000000010001000000000000000000010000000000010001000000000000000000010001000000000001000000010000000000000000000000010000000000010000000000000001000000000001000000000001000000010000000000000000000000000001000000000001000000000001000000010000000000000001000000000000000000010000000000000001000000010000000000000000000000000000000000000001000000010001000000010000000000000000000000000001000000010001000000010000000000000000000000000001000000000000000000010001000000010001000000000000000000010001000000000000000000000001000000000000000000010000000000000000000000000001000000010000000000000001000000010000000000010000000000000001000000010000000000010000000000010000000000000001000000000000000000010000000000000001000000000000000000010000000000000001000000000001000000010000000000000000000000010001000000000001000000000001000000010001000000000000000000010000000000000000000000010001000000010000000000010000000000010001000000000001000000000001000000000000000000010000000000010001000000000001000000000001000000000000000000010000000000010000000000000000000000000000000000010001000000000000000000000001000000000001000000010000000000000001000000010000000000000001000000000000000000000001000000010001000000010000000000000001000000000001000000010000000000010001000000000000000000010001000000000000000000010000000000000001000000010000000000000001000000000001000000010000000000010000000000010000000000000001000000000001000000010001000000000000000000010000000000010000000000000000000000000001000000010001000000010000000000000000000000000001000000000000000000010001000000010000000000010001000000000001000000000001000000000001000000000000000000010001000000000001000000010001000000010000000000000000000000010000000000000000000000010001000000010001000000000000000000010001000000000001000000000001000000010000000000010000000000010001000000000000000000010001000000000001000000010000000000000000000000000001000000010001000000010001000000010000000000000001000000000001000000010000000000010001000000010000000000010001000000000001000000000001000000010001000000010000000000010001000000000001000000010001000000010001000000010001
private def sfull_17 : ℕ := 0x20001000000000000200000000000040000000100000000000000000000000004000000000000000040000000000008000000000001000000000000000000000800000000000000008000000000000000000004000200000000000000000000000000000000000000000000004000000000000800000000000100000000000000001000000000000200000000000040000000100008000000020000000000000000000000000000000000000100000000000020001000000000000000000000800040000000000000000000020000000000004000200000000000000000000100008000000000001000000004000000000000000000000000100000000000020000000000000000200000000000040000000000008000000020000000000000000000000000000040000000000008000000000001000000004000000000000000040000000000000000000020000000000000000200000000800000000000000000000000000000000000000000200000000800040000000100000000000000000000000000000200000000800040000000100000000000000000000000000000200000000000000000000100008000000020001000000000000000000000800040000000000000000000000001000000000000000000000800000000000000000000000000001000000004000000000000000040000000100000000000020000000000000000200000000800000000000100000000000020000000000000000200000000000000000000100000000000000001000000000000000000000800000000000000008000000000001000000004000000000000000000000000100008000000000001000000000000200000000800040000000000000000000020000000000000000000000000800040000000100000000000020000000000004000200000000000040000000000008000000000000000000004000000000000800040000000000008000000000001000000000000000000000800000000000100000000000000000000000000000000000000800040000000000000000000000001000000000000200000000800000000000000008000000020000000000000000200000000000000000000000008000000020001000000004000000000000000040000000000008000000020000000000004000200000000000000000000100008000000000000000000004000000000000000040000000100000000000000001000000000000200000000800000000000100000000000020000000000000000200000000000040000000100008000000000000000000004000000000000800000000000000000000000000001000000004000200000000800000000000000000000000000001000000000000000000000800040000000100000000000020001000000000000200000000000040000000000008000000000000000000004000200000000000040000000100008000000020000000000000000000000000800000000000000000000000020001000000004000200000000000000000000100008000000000001000000000000200000000800000000000100000000000020001000000000000000000000800040000000000008000000020000000000000000000000000000040000000100008000000020001000000004000000000000000040000000000008000000020000000000004000200000000800000000000100008000000000001000000000000200000000800040000000100000000000020001000000000000200000000800040000000100008000000020001

private lemma SFull_11_eq : SFull 11 = sfull_11 := by rfl
private lemma SFull_13_eq : SFull 13 = sfull_13 := by rfl
private lemma SFull_14_eq : SFull 14 = sfull_14 := by rfl
private lemma SFull_16_eq : SFull 16 = sfull_16 := by rfl
private lemma SFull_17_eq : SFull 17 = sfull_17 := by rfl

private def checkCert (sf m p w rp rk rh rkd K c u1 r1 u2 r2 : ℕ) : Bool :=
  let N := 2 * m - 1
  let maskN := (1 <<< (w * N)) - 1
  let s := sf &&& maskN
  let p1 := u1 * s
  let lo1 := p1 &&& maskN
  let h1 := p1 >>> (w * N)
  let k1 := (lo1 - r1) / p
  let p2 := u2 * s
  let lo2 := p2 &&& maskN
  let h2 := p2 >>> (w * N)
  let k2 := (lo2 - r2) / p
  let k2d := loMask w K (2 * m)
  let d1 := u1 * r2
  let d2 := u2 * r1 + (c <<< (w * N))
  let k1d := (d2 + p * k2d - d1) / p
  (0 < c) && (c < p) &&
  checkMaskP w rp p (m + 1) u1 &&
  checkMaskP w rp p (m + 1) u2 &&
  checkMaskP w rp p m r1 &&
  checkMaskP w rp p m r2 &&
  checkMaskR w rk N k1 &&
  checkMaskR w rk N k2 &&
  checkMaskR w rh m h1 &&
  checkMaskR w rh m h2 &&
  checkMaskR w rkd (2 * m) k1d &&
  checkMaskR w rkd (2 * m) k2d &&
  (p1 == r1 + p * k1 + (h1 <<< (w * N))) &&
  (p2 == r2 + p * k2 + (h2 <<< (w * N))) &&
  (d1 + p * k1d == d2 + p * k2d)

private lemma coeff_mul_bound {A B : Polynomial ℕ} {La Ma Mb : ℕ}
    (hAdeg : ∀ i, La ≤ i → A.coeff i = 0)
    (hA : ∀ i, A.coeff i ≤ Ma)
    (hB : ∀ i, B.coeff i ≤ Mb) :
    ∀ k, (A * B).coeff k ≤ La * (Ma * Mb) := by
  intro k
  rw [coeff_mul]
  let S := Finset.HasAntidiagonal.antidiagonal k
  calc ∑ x ∈ S, A.coeff x.1 * B.coeff x.2
      = ∑ x ∈ S.filter (fun x => x.1 < La), A.coeff x.1 * B.coeff x.2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hnf
        have : La ≤ x.1 := by
          simp only [Finset.mem_filter, not_and, not_lt] at hnf
          exact hnf hx
        rw [hAdeg x.1 this, zero_mul]
    _ ≤ ∑ _x ∈ S.filter (fun x => x.1 < La), (Ma * Mb) := by
        apply Finset.sum_le_sum
        intro x _
        exact Nat.mul_le_mul (hA x.1) (hB x.2)
    _ = (S.filter (fun x => x.1 < La)).card * (Ma * Mb) := by
        simp
    _ ≤ La * (Ma * Mb) := by
        apply Nat.mul_le_mul_right
        have hsub : (S.filter (fun x => x.1 < La)).image Prod.fst ⊆ Finset.range La := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        have hinj : Set.InjOn Prod.fst ((S.filter (fun x => x.1 < La) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro x hx y hy hxy
          have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
          have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
          exact Prod.ext hxy (by omega)
        calc (S.filter (fun x => x.1 < La)).card
            = ((S.filter (fun x => x.1 < La)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range La).card := Finset.card_le_card hsub
          _ = La := Finset.card_range La

private lemma no_short_fit_of_cert
    {sf m p w rp rk rh rkd K c u1 r1 u2 r2 : ℕ} [Fact p.Prime]
    (hm_lo : 0 < m) (hm_hi : m ≤ 308)
    (hw : 0 < w) (hrp : rp < w) (hrk : rk ≤ w) (hrh : rh ≤ w) (hrkd : rkd ≤ w)
    (hp_le : p ≤ 2 ^ rp)
    (hb_k : (p - 1) + p * (2 ^ rk - 1) < 2 ^ w)
    (hb_us : (m + 1) * (p - 1) < 2 ^ w)
    (hb_h : 2 ^ rh ≤ 2 ^ w)
    (hb_det : (p - 1) + m * ((p - 1) * (p - 1)) + p * (2 ^ rkd - 1) < 2 ^ w)
    (hsf : SFull w = sf)
    (hcheck : checkCert sf m p w rp rk rh rkd K c u1 r1 u2 r2 = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  set N := 2 * m - 1
  set maskN := (1 <<< (w * N)) - 1
  set s := sf &&& maskN
  set p1 := u1 * s
  set lo1 := p1 &&& maskN
  set h1 := p1 >>> (w * N)
  set k1 := (lo1 - r1) / p
  set p2 := u2 * s
  set lo2 := p2 &&& maskN
  set h2 := p2 >>> (w * N)
  set k2 := (lo2 - r2) / p
  set k2d := loMask w K (2 * m)
  set d1 := u1 * r2
  set d2 := u2 * r1 + (c <<< (w * N))
  set k1d := (d2 + p * k2d - d1) / p
  simp only [checkCert, checkMaskP, checkMaskR, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, and_assoc] at hcheck
  rcases hcheck with
    ⟨hc0, hcp,
     hu1s, hu1m1, hu1m2,
     hu2s, hu2m1, hu2m2,
     hr1s, hr1m1, hr1m2,
     hr2s, hr2m1, hr2m2,
     hk1s, hk1m,
     hk2s, hk2m,
     hh1s, hh1m,
     hh2s, hh2m,
     hk1ds, hk1dm,
     hk2ds, hk2dm,
     heq1, heq2, heqdet⟩
  -- Unpack lane bounds (avoiding duplicate tactic noise)
  have hu1_lt : ∀ i, (decode (2 ^ w) u1).coeff i < p :=
    allDigits_lt_p hw hrp hp_le hp_pos hu1s hu1m1 (by simpa [Nat.shiftLeft_eq] using hu1m2)
  have hu2_lt : ∀ i, (decode (2 ^ w) u2).coeff i < p :=
    allDigits_lt_p hw hrp hp_le hp_pos hu2s hu2m1 (by simpa [Nat.shiftLeft_eq] using hu2m2)
  have hr1_lt : ∀ i, (decode (2 ^ w) r1).coeff i < p :=
    allDigits_lt_p hw hrp hp_le hp_pos hr1s hr1m1 (by simpa [Nat.shiftLeft_eq] using hr1m2)
  have hr2_lt : ∀ i, (decode (2 ^ w) r2).coeff i < p :=
    allDigits_lt_p hw hrp hp_le hp_pos hr2s hr2m1 (by simpa [Nat.shiftLeft_eq] using hr2m2)
  have hk1_lt : ∀ i, (decode (2 ^ w) k1).coeff i < 2 ^ rk := allDigits_lt_pow2 hw hrk hk1s hk1m
  have hk2_lt : ∀ i, (decode (2 ^ w) k2).coeff i < 2 ^ rk := allDigits_lt_pow2 hw hrk hk2s hk2m
  have hh1_lt : ∀ i, (decode (2 ^ w) h1).coeff i < 2 ^ rh := allDigits_lt_pow2 hw hrh hh1s hh1m
  have hh2_lt : ∀ i, (decode (2 ^ w) h2).coeff i < 2 ^ rh := allDigits_lt_pow2 hw hrh hh2s hh2m
  have hk1d_lt : ∀ i, (decode (2 ^ w) k1d).coeff i < 2 ^ rkd := allDigits_lt_pow2 hw hrkd hk1ds hk1dm
  have hk2d_lt : ∀ i, (decode (2 ^ w) k2d).coeff i < 2 ^ rkd := allDigits_lt_pow2 hw hrkd hk2ds hk2dm
  have hlt_of_sr : ∀ {n L : ℕ}, n >>> (w * L) = 0 → n < (2 ^ w) ^ L :=
    fun h => lt_of_sr_eq_zero h
  have hu1_deg : ∀ i, m + 1 ≤ i → (decode (2 ^ w) u1).coeff i = 0 :=
    fun i hi => decode_coeff_eq_zero_of_lt hB (hlt_of_sr hu1s) hi
  have hu2_deg : ∀ i, m + 1 ≤ i → (decode (2 ^ w) u2).coeff i = 0 :=
    fun i hi => decode_coeff_eq_zero_of_lt hB (hlt_of_sr hu2s) hi
  have hr1_deg : ∀ i, m ≤ i → (decode (2 ^ w) r1).coeff i = 0 :=
    fun i hi => decode_coeff_eq_zero_of_lt hB (hlt_of_sr hr1s) hi
  have hr2_deg : ∀ i, m ≤ i → (decode (2 ^ w) r2).coeff i = 0 :=
    fun i hi => decode_coeff_eq_zero_of_lt hB (hlt_of_sr hr2s) hi
  have hk1_deg : ∀ i, N ≤ i → (decode (2 ^ w) k1).coeff i = 0 :=
    fun i hi => decode_coeff_eq_zero_of_lt hB (hlt_of_sr hk1s) hi
  have hk2_deg : ∀ i, N ≤ i → (decode (2 ^ w) k2).coeff i = 0 :=
    fun i hi => decode_coeff_eq_zero_of_lt hB (hlt_of_sr hk2s) hi
  have hS_eq : decode (2 ^ w) s = ∑ j ∈ Finset.range N, if Nat.Prime (2 * j + 5) then X ^ j else 0 := by
    simpa [s, maskN, hsf] using decode_SMask hw hm_hi
  have hS_le1 : ∀ i, (decode (2 ^ w) s).coeff i ≤ 1 := by
    have hcoeff_ite : ∀ (P : Prop) [Decidable P] (j i : ℕ),
        (if P then (X : Polynomial ℕ) ^ j else 0).coeff i = if P ∧ i = j then 1 else 0 := by
      intro P _ j i; by_cases hP : P <;> simp [hP, coeff_X_pow]
    intro i; rw [hS_eq, finsetSum_coeff]
    simp_rw [hcoeff_ite]
    by_cases hi : i ∈ Finset.range N
    · rw [Finset.sum_eq_single i]
      · split_ifs <;> omega
      · intro b _ hbi; simp [Ne.symm hbi]
      · intro hni; exact absurd hi hni
    · rw [Finset.sum_eq_zero]
      · omega
      · intro b hb; have hne : i ≠ b := fun h => hi (h ▸ hb); simp [hne]
  let φ : Polynomial ℕ →+* Polynomial (ZMod p) := Polynomial.mapRingHom (Nat.castRingHom (ZMod p))
  have hφ_S : φ (decode (2 ^ w) s) =
      ∑ k ∈ Finset.range N, if Nat.Prime (2 * k + 5) then (X : Polynomial (ZMod p)) ^ k else 0 := by
    rw [hS_eq, map_sum]
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> simp [φ]
  have hφ_deg : ∀ (n L : ℕ), (∀ i, L ≤ i → (decode (2 ^ w) n).coeff i = 0) →
      ∀ i, L ≤ i → (φ (decode (2 ^ w) n)).coeff i = 0 := by
    intro n L h i hi; simp [φ, coeff_map, h i hi]
  -- Decode helper for u * s = r + p * k + X^N * h
  have h_congr : ∀ {u r k h : ℕ},
      (∀ i, (decode (2 ^ w) u).coeff i < p) →
      (∀ i, m + 1 ≤ i → (decode (2 ^ w) u).coeff i = 0) →
      (∀ i, (decode (2 ^ w) r).coeff i < p) →
      (∀ i, m ≤ i → (decode (2 ^ w) r).coeff i = 0) →
      (∀ i, (decode (2 ^ w) k).coeff i < 2 ^ rk) →
      (∀ i, N ≤ i → (decode (2 ^ w) k).coeff i = 0) →
      (∀ i, (decode (2 ^ w) h).coeff i < 2 ^ rh) →
      u * s = r + p * k + (h <<< (w * N)) →
      X ^ N ∣ φ (decode (2 ^ w) u) * φ (decode (2 ^ w) s) - φ (decode (2 ^ w) r) := by
    intro u r k h hu hu_deg hr hr_deg hk hk_deg hh heq
    have hlhs : decode (2 ^ w) (u * s) = decode (2 ^ w) u * decode (2 ^ w) s := by
      apply decode_mul hB; intro i
      have hle := coeff_mul_bound hu_deg (fun j => Nat.le_sub_one_of_lt (hu j)) hS_le1 i
      exact lt_of_le_of_lt (by simpa [mul_one] using hle) hb_us
    have hpk_bound : ∀ i, p * (decode (2 ^ w) k).coeff i < 2 ^ w := by
      intro i
      have hk_le : (decode (2 ^ w) k).coeff i ≤ 2 ^ rk - 1 := Nat.le_sub_one_of_lt (hk i)
      have hmul : p * (decode (2 ^ w) k).coeff i ≤ p * (2 ^ rk - 1) := Nat.mul_le_mul_left p hk_le
      omega
    have hpk : decode (2 ^ w) (p * k) = C p * decode (2 ^ w) k :=
      decode_C_mul hB hpk_bound
    have hrpk_bound : ∀ i, (decode (2 ^ w) r).coeff i + p * (decode (2 ^ w) k).coeff i < 2 ^ w := by
      intro i
      have hr_le : (decode (2 ^ w) r).coeff i ≤ p - 1 := Nat.le_sub_one_of_lt (hr i)
      have hk_le : (decode (2 ^ w) k).coeff i ≤ 2 ^ rk - 1 := Nat.le_sub_one_of_lt (hk i)
      have hmul : p * (decode (2 ^ w) k).coeff i ≤ p * (2 ^ rk - 1) := Nat.mul_le_mul_left p hk_le
      omega
    have hrpk : decode (2 ^ w) (r + p * k) = decode (2 ^ w) r + C p * decode (2 ^ w) k := by
      rw [← hpk]; apply decode_add hB; intro i
      rw [hpk, coeff_C_mul]; exact hrpk_bound i
    have hshift : h <<< (w * N) = h * (2 ^ w) ^ N := by
      rw [Nat.shiftLeft_eq, pow_mul]
    have hrhs : decode (2 ^ w) (r + p * k + (h <<< (w * N))) =
        decode (2 ^ w) r + C p * decode (2 ^ w) k + decode (2 ^ w) h * X ^ N := by
      rw [hshift, ← hrpk, ← decode_shift hB h N]
      apply decode_add hB; intro i
      rw [hrpk, decode_shift hB h N, coeff_mul_X_pow', coeff_add, coeff_C_mul]
      by_cases hi : N ≤ i
      · rw [if_pos hi, hr_deg i (by omega), hk_deg i hi, mul_zero, add_zero]
        have := hh (i - N); omega
      · rw [if_neg hi, add_zero]; exact hrpk_bound i
    have hpoly : decode (2 ^ w) u * decode (2 ^ w) s =
        decode (2 ^ w) r + C p * decode (2 ^ w) k + decode (2 ^ w) h * X ^ N := by
      rw [← hlhs, heq, hrhs]
    have hmap := congrArg φ hpoly
    simp only [map_mul, map_add, map_pow, φ, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.map_X, Nat.coe_castRingHom, CharP.cast_eq_zero, map_zero, zero_mul, add_zero] at hmap
    refine ⟨φ (decode (2 ^ w) h), ?_⟩
    simp only [φ, Polynomial.coe_mapRingHom]
    rw [hmap]
    ring
  have hdvd1 : X ^ N ∣ φ (decode (2 ^ w) u1) * φ (decode (2 ^ w) s) - φ (decode (2 ^ w) r1) :=
    h_congr hu1_lt hu1_deg hr1_lt hr1_deg hk1_lt hk1_deg hh1_lt heq1
  have hdvd2 : X ^ N ∣ φ (decode (2 ^ w) u2) * φ (decode (2 ^ w) s) - φ (decode (2 ^ w) r2) :=
    h_congr hu2_lt hu2_deg hr2_lt hr2_deg hk2_lt hk2_deg hh2_lt heq2
  -- Decode determinant equation
  have hdet_poly : φ (decode (2 ^ w) u1) * φ (decode (2 ^ w) r2) -
      φ (decode (2 ^ w) u2) * φ (decode (2 ^ w) r1) = C (c : ZMod p) * X ^ N := by
    have hmul_b : ∀ {u r : ℕ}, (∀ i, (decode (2 ^ w) u).coeff i < p) →
        (∀ i, (decode (2 ^ w) r).coeff i < p) →
        (∀ i, m ≤ i → (decode (2 ^ w) r).coeff i = 0) →
        ∀ i, (decode (2 ^ w) u * decode (2 ^ w) r).coeff i ≤ m * ((p - 1) * (p - 1)) := by
      intro u r hu hr hr_d i
      rw [mul_comm]
      exact coeff_mul_bound hr_d (fun j => Nat.le_sub_one_of_lt (hr j))
        (fun j => Nat.le_sub_one_of_lt (hu j)) i
    have hpkd_b : ∀ {kd : ℕ}, (∀ i, (decode (2 ^ w) kd).coeff i < 2 ^ rkd) →
        ∀ i, p * (decode (2 ^ w) kd).coeff i ≤ p * (2 ^ rkd - 1) :=
      fun hkd i => Nat.mul_le_mul_left p (Nat.le_sub_one_of_lt (hkd i))
    have hlhs_m1 : decode (2 ^ w) (u1 * r2) = decode (2 ^ w) u1 * decode (2 ^ w) r2 := by
      apply decode_mul hB; intro i; have := hmul_b hu1_lt hr2_lt hr2_deg i; omega
    have hlhs_m2 : decode (2 ^ w) (p * k1d) = C p * decode (2 ^ w) k1d := by
      apply decode_C_mul hB; intro i; have := hpkd_b hk1d_lt i; omega
    have hlhs : decode (2 ^ w) (u1 * r2 + p * k1d) =
        decode (2 ^ w) u1 * decode (2 ^ w) r2 + C p * decode (2 ^ w) k1d := by
      rw [← hlhs_m1, ← hlhs_m2]; apply decode_add hB; intro i
      rw [hlhs_m1, hlhs_m2, coeff_C_mul]
      have := hmul_b hu1_lt hr2_lt hr2_deg i; have := hpkd_b hk1d_lt i; omega
    have hrhs_m1 : decode (2 ^ w) (u2 * r1) = decode (2 ^ w) u2 * decode (2 ^ w) r1 := by
      apply decode_mul hB; intro i; have := hmul_b hu2_lt hr1_lt hr1_deg i; omega
    have hrhs_m2 : decode (2 ^ w) (p * k2d) = C p * decode (2 ^ w) k2d := by
      apply decode_C_mul hB; intro i; have := hpkd_b hk2d_lt i; omega
    have hrhs_12 : decode (2 ^ w) (u2 * r1 + p * k2d) =
        decode (2 ^ w) u2 * decode (2 ^ w) r1 + C p * decode (2 ^ w) k2d := by
      rw [← hrhs_m1, ← hrhs_m2]; apply decode_add hB; intro i
      rw [hrhs_m1, hrhs_m2, coeff_C_mul]
      have := hmul_b hu2_lt hr1_lt hr1_deg i; have := hpkd_b hk2d_lt i; omega
    have hc_lt_B : c < 2 ^ w := by omega
    have hrhs_sh : c <<< (w * N) = c * (2 ^ w) ^ N := by rw [Nat.shiftLeft_eq, pow_mul]
    have hrhs : decode (2 ^ w) (u2 * r1 + p * k2d + (c <<< (w * N))) =
        decode (2 ^ w) u2 * decode (2 ^ w) r1 + C p * decode (2 ^ w) k2d + C c * X ^ N := by
      rw [hrhs_sh, ← hrhs_12, ← decode_C_shift hB hc_lt_B N]
      apply decode_add hB; intro i
      rw [hrhs_12, decode_C_shift hB hc_lt_B N, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow]
      have h1 := hmul_b hu2_lt hr1_lt hr1_deg i
      have h2 := hpkd_b hk2d_lt i
      split_ifs <;> omega
    have hpoly : decode (2 ^ w) u1 * decode (2 ^ w) r2 + C p * decode (2 ^ w) k1d =
        decode (2 ^ w) u2 * decode (2 ^ w) r1 + C p * decode (2 ^ w) k2d + C c * X ^ N := by
      rw [← hlhs, show u1 * r2 + p * k1d = u2 * r1 + p * k2d + (c <<< (w * N)) by change d1 + p * k1d = d2 + p * k2d at heqdet; simpa only [d1, d2, add_right_comm, add_assoc] using heqdet, hrhs]
    have hmap := congrArg φ hpoly
    simp only [map_mul, map_add, map_pow, φ, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Polynomial.map_X, Nat.coe_castRingHom, CharP.cast_eq_zero, map_zero, zero_mul, add_zero] at hmap
    simp only [φ, Polynomial.coe_mapRingHom]
    exact sub_eq_of_eq_add' (by simpa [add_comm] using hmap)
  have hc_ne : (c : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff c p).mp h0
    have := Nat.le_of_dvd hc0 this
    omega
  rw [hφ_S] at hdvd1 hdvd2
  exact bezout_pade_no_short_fit hm_lo
    (φ (decode (2 ^ w) u1)) (φ (decode (2 ^ w) r1))
    (φ (decode (2 ^ w) u2)) (φ (decode (2 ^ w) r2))
    (c : ZMod p) hc_ne
    (hφ_deg u1 (m + 1) hu1_deg) (hφ_deg u2 (m + 1) hu2_deg)
    (hφ_deg r1 m hr1_deg) (hφ_deg r2 m hr2_deg)
    hdvd1 hdvd2 hdet_poly

/-! ### Part 7: Instantiations for `p ∈ {2, 3, 5, 7, 11}` -/

private lemma cert_p2 (m c u1 r1 u2 r2 : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 308)
    (hcheck : checkCert sfull_11 m 2 11 1 8 9 9 154 c u1 r1 u2 r2 = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert sfull_11 m 2 11 1 8 9 9 154 c u1 r1 u2 r2 ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_11_eq hcheck

private lemma cert_p3 (m c u1 r1 u2 r2 : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 308)
    (hcheck : checkCert sfull_13 m 3 13 2 8 10 10 411 c u1 r1 u2 r2 = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert sfull_13 m 3 13 2 8 10 10 411 c u1 r1 u2 r2 ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_13_eq hcheck

private lemma cert_p5 (m c u1 r1 u2 r2 : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 308)
    (hcheck : checkCert sfull_14 m 5 14 3 8 11 11 986 c u1 r1 u2 r2 = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert sfull_14 m 5 14 3 8 11 11 986 c u1 r1 u2 r2 ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_14_eq hcheck

private lemma cert_p7 (m c u1 r1 u2 r2 : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 308)
    (hcheck : checkCert sfull_16 m 7 16 3 9 11 12 1584 c u1 r1 u2 r2 = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert sfull_16 m 7 16 3 9 11 12 1584 c u1 r1 u2 r2 ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_16_eq hcheck

private lemma cert_p11 (m c u1 r1 u2 r2 : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 308)
    (hcheck : checkCert sfull_17 m 11 17 4 9 12 13 2800 c u1 r1 u2 r2 = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert sfull_17 m 11 17 4 9 12 13 2800 c u1 r1 u2 r2 ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_17_eq hcheck

private lemma h_9 : ¬ ∃ cv : Fin 9 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 9, cv j ≠ 0 → t + j.val < 2 * 9 - 1) →
      ∑ j : Fin 9, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 9 1
    0x10020000080100200000801 0x10020040080000000400001
    0x8010020000000000000000000 0x20000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_10 : ¬ ∃ cv : Fin 10 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 10, cv j ≠ 0 → t + j.val < 2 * 10 - 1) →
      ∑ j : Fin 10, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 10 1
    0x200100080040010000008002000 0x400100000000000020010000002000
    0x400200100000080020000010000000002 0x200000040020010008000004002
    (by decide) (by decide) (by rfl)

private lemma h_11 : ¬ ∃ cv : Fin 11 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 11, cv j ≠ 0 → t + j.val < 2 * 11 - 1) →
      ∑ j : Fin 11, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 11 4
    0x4000c001000400300100030004002000c003 0x300080040010003000800000040000004003
    0x8002000c0030010003000c000000c0010000003 0x10001000c00300100010008001000c003
    (by decide) (by decide) (by rfl)

private lemma h_12 : ¬ ∃ cv : Fin 12 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 12, cv j ≠ 0 → t + j.val < 2 * 12 - 1) →
      ∑ j : Fin 12, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 12 1
    0x100100040000000000004004001 0x800800200000000000000000010000000001
    0x2001000000200100080040020010010000002002 0x400400200100000000000008004000002
    (by decide) (by decide) (by rfl)

private lemma h_13 : ¬ ∃ cv : Fin 13 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 13, cv j ≠ 0 → t + j.val < 2 * 13 - 1) →
      ∑ j : Fin 13, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 13 1
    0x1000000400080010010003000400000080010010002 0x2000400400080010000004000400300000000004002
    0x80040004004000000400040010010003000c0020008003 0x100040008001000c0030004001000c0040000003
    (by decide) (by decide) (by rfl)

private lemma h_14 : ¬ ∃ cv : Fin 14 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 14, cv j ≠ 0 → t + j.val < 2 * 14 - 1) →
      ∑ j : Fin 14, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 14 1
    0x801000004008010000040080000000000000 0x801002004000000020000080000000000000
    0x400800002004000000020040080000000400801 0x2000000000000000080000000000001
    (by decide) (by decide) (by rfl)

private lemma h_15 : ¬ ∃ cv : Fin 15 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 15, cv j ≠ 0 → t + j.val < 2 * 15 - 1) →
      ∑ j : Fin 15, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 15 1
    0x20008000000000300100030000000000400000080040010004 0x400080040004003000c002000000100100000000003000c004
    0x40020010003000c000000400400040040000000000c0040008002 0x80000008001000c0010008003000400200100010010002
    (by decide) (by decide) (by rfl)

private lemma h_16 : ¬ ∃ cv : Fin 16 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 16, cv j ≠ 0 → t + j.val < 2 * 16 - 1) →
      ∑ j : Fin 16, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 16 2
    0x8004001000000400000100000040020000000008004002 0x8008000000001000400200000100000040010008004002002
    0x10008004000002000000400000200080000040010008008002001 0x4002002000000800400000100000000010008000004001
    (by decide) (by decide) (by rfl)

private lemma h_17 : ¬ ∃ cv : Fin 17 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 17, cv j ≠ 0 → t + j.val < 2 * 17 - 1) →
      ∑ j : Fin 17, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 17 1
    0x8004004000001000000400000100080000000008004002000 0x20008000000001001000800000100000040040020010008002000
    0x20010008004000002000800800400000000040000010010008004001 0x8004000000000400400200080000040000010004000001
    (by decide) (by decide) (by rfl)

private lemma h_18 : ¬ ∃ cv : Fin 18 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 18, cv j ≠ 0 → t + j.val < 2 * 18 - 1) →
      ∑ j : Fin 18, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 18 1
    0x40000010000002000000000000400200000000000000008004000002 0x40020010004004001000000000400000000040020000008004004002
    0x40040020000008002000001000400200000000000020000010008002001 0x20000004004001000000800200100080000020010010000004001
    (by decide) (by decide) (by rfl)

private lemma h_19 : ¬ ∃ cv : Fin 19 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 19, cv j ≠ 0 → t + j.val < 2 * 19 - 1) →
      ∑ j : Fin 19, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 19 1
    0x400000002004008000020000000100000400801 0x40080100000000001002004008000000000080100000000001
    0x20040000100200000001002004000000020040080000000000000 0x100000000000000004000000000000080000000000000
    (by decide) (by decide) (by rfl)

private lemma h_20 : ¬ ∃ cv : Fin 20 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 20, cv j ≠ 0 → t + j.val < 2 * 20 - 1) →
      ∑ j : Fin 20, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 20 1
    0x80080020000000004000000000000000000100000000000010000008004002 0x80080000000008000004000000800000400000100040040020008004002002
    0x200100040040020008000002001000000800200000100040020020000000004000 0x80000000008008000001000800400000100080080040010000008004000
    (by decide) (by decide) (by rfl)

private lemma h_21 : ¬ ∃ cv : Fin 21 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 21, cv j ≠ 0 → t + j.val < 2 * 21 - 1) →
      ∑ j : Fin 21, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 21 1
    0x100000000801002000008000000040000100200400000 0x10020040000000000400801002000000000020040000000000400000
    0x8010000040080000000000801002004000010000000000100000400801 0x80100000000000002004008000020000080100000000001
    (by decide) (by decide) (by rfl)

private lemma h_22 : ¬ ∃ cv : Fin 22 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 22, cv j ≠ 0 → t + j.val < 2 * 22 - 1) →
      ∑ j : Fin 22, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 22 1
    0x200080000000010000000004001001000400000100000000040000000000002001 0x200100100000020000008000000001000000800200100100000000020008004004001
    0x800200100100080020000008004004000000000000400200080040040010000004002001 0x100100000020020010004000002000800000000200100080040000010008004001
    (by decide) (by decide) (by rfl)

private lemma h_23 : ¬ ∃ cv : Fin 23 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 23, cv j ≠ 0 → t + j.val < 2 * 23 - 1) →
      ∑ j : Fin 23, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 23 1
    0x4000010020040000100200400800000000000000020000080000200400001 0x4000010000000000000000400801002000000010020000000000200400801
    0x2000000000000000000100200400801002004000010020000000000000000001 0x8000020040000100200000800000000000000000040000100200000801
    (by decide) (by decide) (by rfl)

private lemma h_24 : ¬ ∃ cv : Fin 24 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 24, cv j ≠ 0 → t + j.val < 2 * 24 - 1) →
      ∑ j : Fin 24, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 24 1
    0x8010020000080000000000801002004000000020040000100200000801 0x2000000000020040000100000400001000000008010000040000000000400001
    0x1000000000000000000080100200400801002000008010000000000000000000800 0x4000010020000080100000400000000000000000020000080100000400800
    (by decide) (by decide) (by rfl)

private lemma h_25 : ¬ ∃ cv : Fin 25 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 25, cv j ≠ 0 → t + j.val < 2 * 25 - 1) →
      ∑ j : Fin 25, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 25 2
    0x2001000400200200080040000020008008004001000000000000100000000040000008008002002 0x1001000800200100000080020000010004000001001000800400000080040040010010000000002
    0x2001001000400400100000000040010000000002002000000800400000100000020010010008002002 0x400200200080080000000010000002000001000400000100100040040000000000000002
    (by decide) (by decide) (by rfl)

private lemma h_26 : ¬ ∃ cv : Fin 26 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 26, cv j ≠ 0 → t + j.val < 2 * 26 - 1) →
      ∑ j : Fin 26, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 26 1
    0x1002004000010000000000100000000801000004000000020000080100000400001 0x800002004008000000000080100000400001002004008000020040080000000400801
    0x400001000000008010000040080000000000800002000008010020040000100000000001 0x1002000008010020000080100000000001000000000010000000080000200000801
    (by decide) (by decide) (by rfl)

private lemma h_27 : ¬ ∃ cv : Fin 27 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 27, cv j ≠ 0 → t + j.val < 2 * 27 - 1) →
      ∑ j : Fin 27, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 27 1
    0x400800002000000010000040000000000400000000000008000020000080100200000801 0x400000000004008010020040000100200000800002004000000020040080000000400001
    0x200000800000004008000020040000000000400001000004008010020000080000000000800 0x801000004008010000040080000000000800000000008000000040000100000400800
    (by decide) (by decide) (by rfl)

private lemma h_28 : ¬ ∃ cv : Fin 28 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 28, cv j ≠ 0 → t + j.val < 2 * 28 - 1) →
      ∑ j : Fin 28, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 28 2
    0x4000002000000400200100080040020020010004004002000000400000000080000000010000000000001 0x8004004002000800000200100080080040000010008004000000000000200200000040020020008000002001
    0x10010008004001000800000200000000000020000010000004001001000000400100080000040020008004000000 0x4000001000800400000100080080020020008000004000000000000200100080040040000010004000000
    (by decide) (by decide) (by rfl)

private lemma h_29 : ¬ ∃ cv : Fin 29 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 29, cv j ≠ 0 → t + j.val < 2 * 29 - 1) →
      ∑ j : Fin 29, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 29 2
    0x20000000004000000800400000100080040040020008000000000000000800200100080000000000010008004002 0x20008008004002000800400200000100000000020008008004000000000800400000080000020000000004002002
    0x40020000004002002000800000400100080000040000008008000001001000800200000100040000020000004000001 0x8002002000800400000100000000020010000000002000000000800200200000000000000010004002001
    (by decide) (by decide) (by rfl)

private lemma h_30 : ¬ ∃ cv : Fin 30 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 30, cv j ≠ 0 → t + j.val < 2 * 30 - 1) →
      ∑ j : Fin 30, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 30 1
    0x400000006000000020003000600000005000000000006000600040004000300010004000500050006000500050004000100050005000000060003 0x300020005000600020001000500020006000500050000000600000001000300040005000500010003000100000006000500050001000600020003
    0x2000100040006000500010004000300020006000300050006000200020004000300040001000100020004000400040005000200000005000200040006 0x60002000000060003000300000006000600060001000300040001000500020000000100030000000200030006000100010006000600030006
    (by decide) (by decide) (by rfl)

private lemma h_31 : ¬ ∃ cv : Fin 31 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 31, cv j ≠ 0 → t + j.val < 2 * 31 - 1) →
      ∑ j : Fin 31, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 31 1
    0x40080000200000001000004000000000040000000000000800002000008010020000080100000000000 0x40000000000400801002004000010020000080000200400000002004008000000040000100000000000
    0x20000080000200400001000004008010020000000100200000801002004000010020040080000200400001 0x80100200000801002004008000000040000000200400001000000000000000040000000200400801
    (by decide) (by decide) (by rfl)

private lemma h_32 : ¬ ∃ cv : Fin 32 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 32, cv j ≠ 0 → t + j.val < 2 * 32 - 1) →
      ∑ j : Fin 32, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 32 1
    0x40010000000004001001000800200000000000040020010008002001001000800200100080000020010000008002000 0x100040040000000000004001000800400200000080040000020010004004000000800000400100000000040020010000002000
    0x100080000040010010008000000000000400400200000080020020008000000000000800000200100100040040010000000004001 0x80040010008008004002000000400200000100040020020010008004001000800400000200080040040010008008000001
    (by decide) (by decide) (by rfl)

private lemma h_33 : ¬ ∃ cv : Fin 33 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 33, cv j ≠ 0 → t + j.val < 2 * 33 - 1) →
      ∑ j : Fin 33, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 33 1
    0x40000100000000800002000000010020000080000000400800002000000000020040080100000400801 0x10000040000100000000801000004000000000040080000000400000002000000010020000000100000000001
    0x8000020000080100000400001002004008000000040080000200400801000004008010020000080100000400000 0x20040080000200400801002000000010000000080100000400000000000000010000000080100200400000
    (by decide) (by decide) (by rfl)

private lemma h_34 : ¬ ∃ cv : Fin 34 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 34, cv j ≠ 0 → t + j.val < 2 * 34 - 1) →
      ∑ j : Fin 34, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 34 2
    0x100000000000010008008000001000000800400200100000040000008008000001000800800000200000000000000000004004001 0x400000000040040010000008002001001000800400200000000040020010004000002000000400200200000080000000010000000001
    0x800000000000080040020000008004000000000400000200080040020000000008002002001000800000200000080020020010000004002 0x200100000020010010008004002001000800000000000040000020000000002001000000400000100080040040020008008002002
    (by decide) (by decide) (by rfl)

private lemma h_35 : ¬ ∃ cv : Fin 35 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 35, cv j ≠ 0 → t + j.val < 2 * 35 - 1) →
      ∑ j : Fin 35, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 35 1
    0x60004000600020005000600030000000600030003000000060003000000050006000300040003000300050000000000020001000100060006000600030002000300000000 0x30002000400050005000600000006000000020005000600040003000500040003000600050005000500020002000000060005000500030003000500050005000300000000
    0x200010006000600010002000100040006000400030006000000060006000100040003000400060004000300030004000600040000000300010001000100040004000300040005 0x500010004000400040003000500020006000100000006000000010006000300000000000000050003000100040003000200050000000500030005000000020005
    (by decide) (by decide) (by rfl)

private lemma h_36 : ¬ ∃ cv : Fin 36 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 36, cv j ≠ 0 → t + j.val < 2 * 36 - 1) →
      ∑ j : Fin 36, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 36 1
    0x2000008010020040080000200400800000004000010020040000100200000800000004000010020040080100000400801 0x2004000010020040000100000400001002000008010000000080100000400800000004008000020000000100000000001
    0x1002004000000020040000100000400001002000008010020000000100000400001002004008010020040080000200400801 0x80100000000801000000000010020000080100000000800000000008010020040080100200000001
    (by decide) (by decide) (by rfl)

private lemma h_37 : ¬ ∃ cv : Fin 37 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 37, cv j ≠ 0 → t + j.val < 2 * 37 - 1) →
      ∑ j : Fin 37, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 37 1
    0x1000004008010020040000100200400000002000008010020000080100000400000002000008010020040080000200400800 0x1002000008010020000080000200000801000004008000000040080000200400000002004000010000000080000000000800
    0x801000000008000000040000000000400001000000008000020040080100000000001002000008000000000080000200000001 0x2004000010020000080100000000801002000000000000040000100000000800000000000010000040080000000000801
    (by decide) (by decide) (by rfl)

private lemma h_38 : ¬ ∃ cv : Fin 38 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 38, cv j ≠ 0 → t + j.val < 2 * 38 - 1) →
      ∑ j : Fin 38, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 38 1
    0x1002004000010020040080100200400000000004000010020000000100200000000002004000010020040080100000400001 0x801002000008000020040080000000400001000004000000020000000000200000801002000008010000000080000000400801
    0x400800000004000000020000000000200000800000004000010020040080000000000801000004000000000040000100000000800 0x1002000008010000040080000000400801000000000000020000080000000400000000000008000020040000000000400800
    (by decide) (by decide) (by rfl)

private lemma h_39 : ¬ ∃ cv : Fin 39 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 39, cv j ≠ 0 → t + j.val < 2 * 39 - 1) →
      ∑ j : Fin 39, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 39 1
    0x801002000008010020040080100200000000002000008010000000080100000000001002000008010020040080000200000800 0x400801000004000010020040000000200000800002000000010000000000100000400801000004008000000040000000200400800
    0x200400001000004000000020040080000200000000002004008000000040000100200400800000004000010000040000100000000001 0x2004000000000000080000200000801000004000010020040000000000000801002004008000020000080000200000801
    (by decide) (by decide) (by rfl)

private lemma h_40 : ¬ ∃ cv : Fin 40 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 40, cv j ≠ 0 → t + j.val < 2 * 40 - 1) →
      ∑ j : Fin 40, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 40 1
    0x200000800000000008010000000000100200000001002000000000000000080100200400001000000008000020000000000000400001 0x200400800000004008010020000080100200400800000004008010020040080000200400001000000008000000000080100000400801
    0x100200000800002000000010020040000100000000001002004000000020000080100200400000002000008000020000080000000000800 0x1002000000000000040000100000400800002000008010020000000000000400801002004000010000040000100000400800
    (by decide) (by decide) (by rfl)

private lemma h_41 : ¬ ∃ cv : Fin 41 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 41, cv j ≠ 0 → t + j.val < 2 * 41 - 1) →
      ∑ j : Fin 41, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 41 1
    0x100000400000000004008000000000080100000000801000000000000000040080100200000800000004000010000000000000200000800 0x100200400000002004008010000040080100200400000002004008010020040000100200000800000004000000000040080000200400800
    0x80100200400801000000000000020000080100200000800000000000010000040000000000400000000004008010020040000000000000001 0x200400001000004008010000000000100000000801000000000000020040080000000000800002000000000020000000100200000801
    (by decide) (by decide) (by rfl)

private lemma h_42 : ¬ ∃ cv : Fin 42 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 42, cv j ≠ 0 → t + j.val < 2 * 42 - 1) →
      ∑ j : Fin 42, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 42 1
    0xc00200040000010000000c00300100040004003000000100000020010002000c00000000020000000000000300080040008004000c00300100020000001000c0000000002000c001 0x8000000000400040030010001000c002000c003000c0020004002000c003000c00300100010010004000c0040008002000c003000c001000c0000000002000c004000c0000010001
    0x200000000008003000c0010010000000c002000c0040010001000c00400000020010004000c0030008000000c00000040000004003000c0010008003000c0010008001000c0000000000 0x100000004002000400100000030008004000c001000800000080010004004000c0040000000001000000040030008002000c0010004004000c001000c004000c0000000000
    (by decide) (by decide) (by rfl)

private lemma h_43 : ¬ ∃ cv : Fin 43 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 43, cv j ≠ 0 → t + j.val < 2 * 43 - 1) →
      ∑ j : Fin 43, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 43 1
    0x40040020010000000000001000800200000100080020000000000002002000800800200100080080040000010000000001000000000200100100040020000008008004002 0x40000020008004002002001000800400200100080040020000008002000000000400400200100080000000000008000002000000400000200100040040020010004002002
    0x100000040010010008002001000800400200100000080040000000000002000001000800400200000040040000000000004002001000800400000000040040010000008000000 0x10004000002000800000000000080080000000000008004001001000400000200100080040000000004002000000000000200200100080040010010008000000
    (by decide) (by decide) (by rfl)

private lemma h_44 : ¬ ∃ cv : Fin 44 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 44, cv j ≠ 0 → t + j.val < 2 * 44 - 1) →
      ∑ j : Fin 44, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 44 1
    0x80000000400001002004000010000000080100000400001000004008000000000000100000400000000000000010020000080100000400801 0x20000080100000000000000000008000000000080100000400801002004000010000000000000200000001002004000000000040000100000000001
    0x10000040080100200400800002000000010000040080100200400001002004008010020040080000000400001000004008010020040080000200400801 0x80100200400000000000000010000040000000200000000000004000000020040000000200400801002000008010020040080100200000001
    (by decide) (by decide) (by rfl)

private lemma h_45 : ¬ ∃ cv : Fin 45 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 45, cv j ≠ 0 → t + j.val < 2 * 45 - 1) →
      ∑ j : Fin 45, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 45 1
    0x40000000200000801002000008000000040080000200000800002004000000000000080000200000000000000008010000040080000200400800 0x10000040080000000000000000004000000000040080000200400801002000008000000000000100000000801002000000000020000080000000000800
    0x8000020040000100200000000002004008010020040000000200400800002000000010020040000100200400800002004008000000040080000200000001 0x20040000000200000000000000000000020000080000000400801000004000000020000000100000400800002000008010020000080000000000801
    (by decide) (by decide) (by rfl)

private lemma h_46 : ¬ ∃ cv : Fin 46 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 46, cv j ≠ 0 → t + j.val < 2 * 46 - 1) →
      ∑ j : Fin 46, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 46 1
    0x8000000000000000000400000000000000010000040080100000000001002004000010020000080000000400800002000008010020040000100200000801 0x8010000040080000200000000002004000000000000000100000400801002000008000020000080000000000800000000008000000040000000000400001
    0x4008010000000080000000000800002000008000000000080100200000001000004008000000040000000200000801000000000010020040000100000400001 0x80100200000000000004000010020000000000000400800000004008010020000080000200000000000004000000000040000000000400801
    (by decide) (by decide) (by rfl)

private lemma h_47 : ¬ ∃ cv : Fin 47 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 47, cv j ≠ 0 → t + j.val < 2 * 47 - 1) →
      ∑ j : Fin 47, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 47 1
    0x300000020000001000c0000008004000c004000400200040010004000000c00200100010008000000000200080040010003000400200000010000001000c0040008000000c00100000030008004000c001 0x400000010004004000c0010008001001000100080000008000000800300040000010001000c00300040030004003001000200080030010003000c00000080030000003000c003000000400080020010001
    0x4000000800000040010000000000400000100030000002001000400000020008004000c00000000020004000000400100080000008000000c00200080000008000001000000100010010001000c003000c000 0xc002000c0000008003000c00300000010008002000c00300040030010002000c00100000000008000000c002000c0010004002000c000000000400100010000000000800100040020004001000c000
    (by decide) (by decide) (by rfl)

private lemma h_48 : ¬ ∃ cv : Fin 48 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 48, cv j ≠ 0 → t + j.val < 2 * 48 - 1) →
      ∑ j : Fin 48, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 48 1
    0x2000000000000000000100000000000000004000010020040000000000400801000004008000020000000100200000800002004008010000040080000200400000 0x2004000010020000080000000000801000000000000000040000100200400800002000008000020000000000200000000002000000010000000000100000400000
    0x1002000008000020000000000000400800002000008010000040080100000400801002004008010020040000000000400801002000008010000000080100200000001 0x4000010000040000100200000000000000008000000000080000000000001000000000010000040000000000400801000004008010020040000100000000801
    (by decide) (by decide) (by rfl)

private lemma h_49 : ¬ ∃ cv : Fin 49 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 49, cv j ≠ 0 → t + j.val < 2 * 49 - 1) →
      ∑ j : Fin 49, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 49 1
    0x8000020000080100000400800000004000010000000080100200400800000004000000000040080000200000000002000008000020000000000200400001 0x1000000008010020000080100200400001000000008000020040000000000000800002004008000020040000100200400800002004000000020040080000200400801
    0x800000004008010020000000100200000801002000000000000040000100200400801000004008000020040000100000000800000000008000000000080000000400801 0x8000000040000000200000801000004008000000000080100200400001002000000010000040000000000000001000000000010000040080000000000001
    (by decide) (by decide) (by rfl)

private lemma h_50 : ¬ ∃ cv : Fin 50 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 50, cv j ≠ 0 → t + j.val < 2 * 50 - 1) →
      ∑ j : Fin 50, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 50 2
    0x2001000000400400100000000000020008008000002000000400400000100080020000008004002002001000000400000100000040000000004000002000000800400200100000020020000000002000 0x2002000800800000000080080040000010000002000000800400200100000000020010008004002001001000800000000000080040010008000004001000000000400200100040020000000004002000
    0x4002001000000400400000000000000000008004002000001000800400100000080020020008000002000000000000400200080080020010010004000000001000800000000000040040020010004002002 0x1000800000400100000000040020010008002000000000400000200080040020020010008004000000000400400000100080000020000000004000000000800400000100080000010010008000002
    (by decide) (by decide) (by rfl)

private lemma h_51 : ¬ ∃ cv : Fin 51 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 51, cv j ≠ 0 → t + j.val < 2 * 51 - 1) →
      ∑ j : Fin 51, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 51 1
    0x8000002000800400400100000000040000008000000002000000800200000080080040000000008002001001000800200100000040000010000008004002000800000200100100080040010010008004002 0x4000001000800800400200000040020010008000004001001000000400000080080000010008004002000000800000400000080000000010008008004001000000400000100100040020010000004002002
    0x10000002002001000000200100000000000010008008002000000000400000100000000000010010000004002001000400400100080040040020008008000000000000400400200080080020020008000000002 0x2001000000200100080000040000010004004000000000800400200000000000010008004000001000800400400100000040000000008004002001000800000200000100000000020000000004002
    (by decide) (by decide) (by rfl)

private lemma h_52 : ¬ ∃ cv : Fin 52 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 52, cv j ≠ 0 → t + j.val < 2 * 52 - 1) →
      ∑ j : Fin 52, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 52 6
    0x4000000060000000600040001000100000003000500000001000300030001000100010006000300030002000400050001000100030003000400030006000200030001000100020001000600060001000300030003000500000005000600050001000600030005 0x1000400000000000400020006000500010001000600010001000100040003000300010006000100040006000100050005000000020002000200000002000000030003000500060003000300030001000000060003000400050002000600000005000200010005
    0x10003000000010000000400030004000300000004000100000001000400030001000600010004000200030003000600010005000300060004000600020002000000030005000300030002000400030005000500060005000200010006000000040002000200060005 0x300020001000500000006000500030005000000050006000500000000000000030005000100040003000500040000000600060005000400000002000100050000000100010005000100060002000600020001000100030001000500030002000100040005
    (by decide) (by decide) (by rfl)

private lemma h_53 : ¬ ∃ cv : Fin 53 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 53, cv j ≠ 0 → t + j.val < 2 * 53 - 1) →
      ∑ j : Fin 53, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 53 1
    0x800002000008010000040080000000400001000000008010020040080000000400000000004008000020000000000200000800002000000000020040000100000000000 0x100000000801002000008010020040000100000000800002004000000000000080000200400800002004000010020040080000200400000002004008000020040080100000000000
    0x80000000400800000004000000000040080000000400001002004000010020040000000000000801002000008010020000080000200400001000004008000020000080000000000001 0x200400800000004000000000000000100000400800002004000000000000000000000400801000004008010000040000000000000800002004008000000000080100200000801
    (by decide) (by decide) (by rfl)

private lemma h_54 : ¬ ∃ cv : Fin 54 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 54, cv j ≠ 0 → t + j.val < 2 * 54 - 1) →
      ∑ j : Fin 54, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 54 1
    0x80000000000001002000000010020040000000200000800002000000010020040080000200400801000000000000000000080100000000800002004008010020040000100000000001 0x80100200000800002000000000000040080000000000001002000000000000040080100000400000000000000010000040080100000400801002004000010000000080000200000801
    0x40080000200000000000004008010020040000000200000801000004000010020000080000000000000002000008000000040080100200400001000000008010000000080100000000801 0x1000004008010020040080000200000001002000000000000000080000000400801000004000000000000080000200000801002004000000020000080100200400001
    (by decide) (by decide) (by rfl)

private lemma h_55 : ¬ ∃ cv : Fin 55 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 55, cv j ≠ 0 → t + j.val < 2 * 55 - 1) →
      ∑ j : Fin 55, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 55 1
    0x80000200000801000004000000000040000100200400800000004008000000040080100200400800002000008000000000000100200000000002004000000020000000100000000001 0x40080100000400000000004008010000000080000200000800002000000000020040000000200400801000004008000020040000000000400000000004008000020040080000200000801
    0x20040000100000000000002004008010020000000100000400800002000008010000040000000000000001000004000000020040080100200000800000004008000000040080000000400800 0x800002004008010020040000100000000801000000000000000040000000200400800002000000000000040000100000400801002000000010000040080100200000800
    (by decide) (by decide) (by rfl)

private lemma h_56 : ¬ ∃ cv : Fin 56 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 56, cv j ≠ 0 → t + j.val < 2 * 56 - 1) →
      ∑ j : Fin 56, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 56 1
    0x40000100000400800002000000000020000080100200400000002004000000020040080100200400001000004000000000000080100000000001002000000010000000080000000000800 0x20040080000200000000002004008000000040000100000400001000000000010020000000100200400800002004000010020000000000200000000002004000010020040000100000400800
    0x10020000000000200000800002000008010000040080100000000801000000000000020040080100200400000000000008010020040080000200400000000000000000000040000100200400001 0x40080100000000001002000000000020000000000200400000002000000000000040000100000000800000004008000000040080000200000801000004000000000000000100200400801
    (by decide) (by decide) (by rfl)

private lemma h_57 : ¬ ∃ cv : Fin 57 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 57, cv j ≠ 0 → t + j.val < 2 * 57 - 1) →
      ∑ j : Fin 57, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 57 2
    0x200080080000020000000002000000000400200200100040020000010008000002000000000000100100040020020008000004000001000400400000080040040020000004004000000800400200000000040040020000004004001 0x100000040000000008008002002001000400200000000000000000010000004000000000000000200100000000000010000004000000800400400200100080000000010004002000000800400000100000080020020010000000001
    0x200000100000020000008004004000000800800200100000080000010008000004001000800400400100100080020010008008004001001000400000100100040020020008004002002000800400400000000080020010000000002001 0x20008004000000000800000200200080080020020010008000000000000400200100100040000010008000000002001000000400200100040020020000000004000000800400000000100040000000008004004001
    (by decide) (by decide) (by rfl)

private lemma h_58 : ¬ ∃ cv : Fin 58 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 58, cv j ≠ 0 → t + j.val < 2 * 58 - 1) →
      ∑ j : Fin 58, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 58 1
    0x20040000100000000000002000000010020000000000000000000000000008010000000000000200000001000000008010000000080000200000800000004000000020040000100000400001 0x8010020040000100000000800000000000010020040000100200000000002004008000000000080000200000001000000000000000040000000200000000000000008010000040000000000400801
    0x4008000000000080000200000800002004000010020040000000200400000000000008010020040080100000000000002004008010020000080100000000000000000000010000040080100000400000 0x10020040000000000400800000000008000000000080100000000800000000000010000040000000200000001002000000010020000080000200400001000000000000000040080100200400000
    (by decide) (by decide) (by rfl)

private lemma h_59 : ¬ ∃ cv : Fin 59 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 59, cv j ≠ 0 → t + j.val < 2 * 59 - 1) →
      ∑ j : Fin 59, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 59 1
    0x4008010000040000100200000801000004008010000040000000200400000000004008000020040080000200000801002000008000020040000000200400800002004000000000000000000200000801 0x4000010020000080100000000000000000000000000040000100200000801000000008010000000080100000000800002000000010000040080100000400001000004000010020000080100000400001
    0x2000008000020000080000200400801002004008010020040000100000400000000004008010000000000100200000000000000008010020040080100200000800000004008010000040000000200000001 0x10020000000100200000000000004008010020000000000200400800002004000010020040080100000000801002000008000020000080100200400801000000008010020040000000000000801
    (by decide) (by decide) (by rfl)

private lemma h_60 : ¬ ∃ cv : Fin 60 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 60, cv j ≠ 0 → t + j.val < 2 * 60 - 1) →
      ∑ j : Fin 60, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 60 1
    0x800400400000000000020020008004004001001000400200100000080040000000008004002000000400000000100080040010010008000000001000800400200080080040020010004000000000800000400100000040000010000000000001 0x1000000000200080040040000000008000001000800800400000000040000020000000002000000000800000000080000040010000004002001001000000000200000000040020010000004000000000400400200000080020020008000002001
    0x1000000800000000100040000000010004004000001000400200000100080000010000008002000001000800000000100080000010010000002002001000400000200000000040000000004002002000000000400200000080000020008004004000 0x400200100000040020010008004002002000800000200200080000000010008008002001001000800000100100040000000008004000000001000800200100100040020020010004004000001000000400100080040040020010000004000
    (by decide) (by decide) (by rfl)

private lemma h_61 : ¬ ∃ cv : Fin 61 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 61, cv j ≠ 0 → t + j.val < 2 * 61 - 1) →
      ∑ j : Fin 61, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 61 1
    0x200080010004000000400200000030000001001000300080040004002000c001000000400080010008003000400300000000000002000000000040000000000000c00000100000008002000c00200040000010002001000300080000008004000c00100100020004000 0x200080040004003000c004000c001000c004000c003000c0040010004001000300100020000001000c0040010003001000000100030000001000000200040000000000000c0010008003000400100100040010004000000200000040008003000800100040030004000
    0x8003000c000000c00300100000008001000c001000000300100020010004000400400040000008000000c004000800000100040010000000c00200000030004001000800400100040008001001000300080000010002000c0000008004000c004000400300080010000001 0x400400100010000000000400000100010004002000c00000080010000000000c00400000030008004000000300080020010000000c00300100000000001000c001001000100080020000001001000400000040000002000c004000000100100010004001
    (by decide) (by decide) (by rfl)

private lemma h_62 : ¬ ∃ cv : Fin 62 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 62, cv j ≠ 0 → t + j.val < 2 * 62 - 1) →
      ∑ j : Fin 62, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 62 1
    0x4001001000800400000000000000010000008002000001000800000200100000040000008004002001000800800200100080080000010000008000002000800800200100100000020010010000002001001000800000100000040000020010004002001 0x2000001000000200000100000020000010000002000000800800200000100080000010008004000000000800000400200000040040000008008004001000000800400100100000040000008008000002001000800000200080080020000008008004001
    0x8000000000800800000200080080040010000000002000001000000200200080080040000010000004000000800800200100000080000000010000000000000000800400000100080000010008004004001001000400000000000000040010000008002001 0x2000800400400000000080000010008008002002001000000000100100000040020008000002000000800800200100100080020000010000004002001000000000000000000040020008008002000001000000400000000080000000000000004001
    (by decide) (by decide) (by rfl)

private lemma h_63 : ¬ ∃ cv : Fin 63 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 63, cv j ≠ 0 → t + j.val < 2 * 63 - 1) →
      ∑ j : Fin 63, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 63 1
    0x4001001000000000200080080020010008008002001000000000400000080000040020008008002002001000400000000080080040000000000002002000800400200100100040040020008000002002000000400400000100000000020010004000001 0x8000000000800000400100000040000020008004002001000000800000200000000020010000000002002000800000400100080000020020000004002002000000400400100000040040010010008004001000000000000200080040000020008004002001
    0x8000000002000800000200200080040040000000008000001000000800200200080040000010000004000002000800800400000080000000010000000000000000800400000100080000040020010004004001001000000000000000040040000008008004000 0x2002001000400000000080000040020008008002001000000000400100000040020020000008000002000800800400100080080000010000004002001000000000000000000040020020008008000001000000400000000080000000000000004004000
    (by decide) (by decide) (by rfl)

private lemma h_64 : ¬ ∃ cv : Fin 64 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 64, cv j ≠ 0 → t + j.val < 2 * 64 - 1) →
      ∑ j : Fin 64, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 64 1
    0x2000008010000000000100200400800002000008000000000000100000400001002004000010000000000100200400801002004000010020000080000000000800000004008000000040080000000000801 0x200000800000000000010020040080000200400000000004008010000040080000200400800000000000000020040080000000000001002004008010000040080000000000000000000000000020040000000200400001
    0x100000400001000004000010020040080100200400801002000008000020000000000200400800000000008010000000000000000400801002004008010000040000000200400800002000000010000000080000000000000 0x801000000008010000000000000200400801000000000010020040000100200000801002004008000000040080100000400001000004008010020040080000000400801002000000000000040080000000000000
    (by decide) (by decide) (by rfl)

private lemma h_65 : ¬ ∃ cv : Fin 65 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 65, cv j ≠ 0 → t + j.val < 2 * 65 - 1) →
      ∑ j : Fin 65, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 65 1
    0x1000004008000000000080100200400001000004000000000000080000200000801002000008000000000080100200400801002000008010000040000000000400000002004000000020040000000000400800 0x100000400000000000008010020040000100200000000002004008000020040000100200400000000000000010020040000000000000801002004008000020040000000000000000000000000010020000000100200000800
    0x80000200000800000000000000020040080000000000001002004008010000000000000200000001002000008010000000000100000000000000000008010000000080100200400801000004000000000000080000000000801 0x200400000000004008010020040080100000000800000004000000020040000100200000001002004000000000000000000200000801000000000000020000080000200400801000000000000000000000000200400001
    (by decide) (by decide) (by rfl)

private lemma h_66 : ¬ ∃ cv : Fin 66 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 66, cv j ≠ 0 → t + j.val < 2 * 66 - 1) →
      ∑ j : Fin 66, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 66 2
    0x10008004004002001000800000200100000000000000000002001000000000200200080040000000010008000000000800400400100000080040010008008000001001000400000100100000000020000008002002000800800400000000000000020000008002001 0x20000000004004002000800800200100000000000020010008002000000800800200000100080000010008000002001001000000000200080040000000008000004002001000400200200100040040000000000004000000800400400200080000040010000000004001
    0x40000000000004002002000800400400200000080000020000000002001001000000000200080040040020008000002002001000800400000080040020010000004000001000800400400200080040020020010000002002001000800400200080080020000010004004002 0x10010000004002000800800200100000000020010008004000002000800400000000100040040010010000002002000800000400000080080000000008000000002000000800400000100040020010000000004000000000800000100000080020000010000002002
    (by decide) (by decide) (by rfl)

private lemma h_67 : ¬ ∃ cv : Fin 67 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 67, cv j ≠ 0 → t + j.val < 2 * 67 - 1) →
      ∑ j : Fin 67, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 67 2
    0x40020010004002001000800000200100000000000000000008004000000000800200200100000000010008000000002001000400400000080040040020008000004001001000000400100000000020000008008002002000800400000000000000020000008008004000 0x80000000010004002002000800800400000000000020010008008000002000800800000100080000040020000008004001000000000200200100000000020000004002001001000800200100100040000000000004000002001000400200200000040040000000004004000
    0x100000000010000000000001000800000200200000000020000000008000002000000000400100000080020020010004002001001000800400000100040020010000008004000000800800200000080080020000000004004000001000000000200080080000000010000004001 0x10000008000001001000400000100000080040010008008004002000000800200100080000040020008008004000001000400000100100040000020008000000002000000800200000080000020000000004004000001000400200200100080040020000008000001
    (by decide) (by decide) (by rfl)

private lemma h_68 : ¬ ∃ cv : Fin 68 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 68, cv j ≠ 0 → t + j.val < 2 * 68 - 1) →
      ∑ j : Fin 68, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 68 1
    0x20000000000200400001002004000000000040000000000400000000004008000020040080100000400801000004000000000040080000200400000000000008010020000080100000000801002004000010000040000000000000001 0x20040000100200000000002000008000000040000000000400801000004000000020040080100000000800000004000000020040080100000400000000000000010020040000100000000801002000008010000000000100200000801
    0x10020040000100000400800002000008000020000080000000000001002004008010020040080000000400801002004000010000000000100000000000000000000000000040080000200400801002000008000000040080000200000001 0x100200000800002000008010000000000100000000800000004000000020040000100200400000002000008000020000080100000000801000000008000020000080000200000801000004008010020000080000000000801
    (by decide) (by decide) (by rfl)

private lemma h_69 : ¬ ∃ cv : Fin 69 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 69, cv j ≠ 0 → t + j.val < 2 * 69 - 1) →
      ∑ j : Fin 69, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 69 2
    0x200100040040010010008000000000800000200100000040040010000004004002001000000000200100040000000010004002000000800000000100000040040020000008004001001000400400100000080020010000008000001000800000400200000040040000010008004002 0x100000000040010008008000002000000800200200080080020010008004004002001000400400000000000000000010008002002000800000400100100000040010008008000002000800400000000100040040020008008004001000800400200200080000000000000004002002
    0x200000000080000000000008004000001000400000000100000000010000004000000000800800000100100040020020010008002001000800000200200100080000010008000004001001000000400100100000000020008000002000000000400400100000000020000008008000000 0x80000010000008002002000000800000100080080040010008004000001001000800400000080040040010008000002002000000800200200000040040000000004000001001000000400000100000000020008000002002001000400200100080040000010000008000000
    (by decide) (by decide) (by rfl)

private lemma h_70 : ¬ ∃ cv : Fin 70 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 70, cv j ≠ 0 → t + j.val < 2 * 70 - 1) →
      ∑ j : Fin 70, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 70 1
    0x8000000000080100000400801000000000010000000000100000000001002000008010020040000100200400001000000000010020000080100000000000002004008000020040000000200400801000004000010000000000000000400000 0x8010000040080000000000800002000000010000000000100200400001000000008010020040000000200000001000000008010020040000100000000000000004008010000040000000200400800002004000000000040080000200400000
    0x4008000020040000000200400000002004008000000040000000200000801000004000000020000000000000400800002000000000020040080100000400000000004000010000040080000200000800002004008000000040080000000400801 0x10000000000000000000801000000008000020000000000000000000002004008000000040080000000400000000004008010020040000100000000000002000000000020040000100200000001000000008010020000080000000000001
    (by decide) (by decide) (by rfl)

private lemma h_71 : ¬ ∃ cv : Fin 71 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 71, cv j ≠ 0 → t + j.val < 2 * 71 - 1) →
      ∑ j : Fin 71, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 71 1
    0x20000000100000400001002004000010000040080100200000001002000000000020040080000000000001002000008000000000080000000400001000004008000000000080100200000801000000000010000040080000200000801 0x4000000020000080000000400000002000000010020000080000000400801002000008000000000080100200400801000000008010020000080000000000000000000000010000000000000200000800000004008010000000000100000400001
    0x2000000010000040080000000000800000000008010020040000000200400000000004008000000040000100000400800002000000000020000080000200400000000000000010000040080100000000000000004008010020000080000200400001 0x40080000000400801002004008000020000000100200400000000000000010000040080000000400001002000008010020000080000000000001002004008000000000080000000400001002000000000020000000000200400801
    (by decide) (by decide) (by rfl)

private lemma h_72 : ¬ ∃ cv : Fin 72 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 72, cv j ≠ 0 → t + j.val < 2 * 72 - 1) →
      ∑ j : Fin 72, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 72 1
    0x2000000000000040000000200000001002000000010000000080100200400801000004008010020000000100000400001002004000000020040080000000400800002004000010000000000000000400800000004000010000040080100200000801 0x2000000010000000080000200400800002004000010020040000100000000801000004000010000000000100200000801002004000000020040080000000000001002004000000000000080100000000001000004008000020000080000000400001
    0x1000000008000020040000000000400000000004008010020000000100200000000002004000000020000080000200400001000000000010000040000100200000000000000008000020040080000000000000002004008010000040000100200000800 0x20040000000200400801002004000010000000080100200000000000000008000020040000000200000801000004008010000040000000000000801002004000000000040000000200000801000000000010000000000100200400800
    (by decide) (by decide) (by rfl)

private lemma h_73 : ¬ ∃ cv : Fin 73 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 73, cv j ≠ 0 → t + j.val < 2 * 73 - 1) →
      ∑ j : Fin 73, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 73 1
    0x800000400000000040020020008000004002000800000000000100040020010008000004002001000800400100080080020020010008000002000000000400100000000020020008008000002001000400000200000000040020010004000000000000400000000100080000010010000000000 0x1000800000200000000000020000008008004000000800400400100000000020010010008004001000000400200200000080000010010004002001001000800000200100000000020008004002002001000800000100100040020010008004000001000800800200000080040020000010000000000
    0x4001001000400200200000080000010010000002001000000400200200100040040000008004002002001000000200200100000000020010004004000001000800400000100040020010000008002000000800000200200100000000000010000002000000800000200100000000040000010000000002 0x1000000200000000000000000010000002002000000000200000100040000020000000000001000800000200000080000040020008008004002000000800200200100040020010000000000002001000000200100000080040020008008002000000800000400000080000040010008000004002
    (by decide) (by decide) (by rfl)

private lemma h_74 : ¬ ∃ cv : Fin 74 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 74, cv j ≠ 0 → t + j.val < 2 * 74 - 1) →
      ∑ j : Fin 74, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 74 1
    0x2000000000400000100080040020010000008004001001000800400000000080020000008004004001000800000200100100080020010008000000001000800000000200080000000010008008002000000800800200200080080000000000008004000000000800400100000040040010010000000001 0x2000000000400200000000040040010010000000002000000400200200080000000020000000004001000000000000100080040040020008004002002000000800200100100080020010000000002001000800400000000100040020010010000000000000000800000100100000000010000000002001
    0x8000000000800800400200100000040020000004002000001000800000100100040000020000008004000000800000400200000080000000010008004001000800400200000000080000000000008002000000000800000000100000040010008008002001000800800400100100040040000008000004002 0x400400000000000020020000000004002000800800000000000040000000010008000000000800800400000080040020010010008004000000800800000000100080040000008004000000000800000400200080080040010008004002002001000400000100100000020020000008002002
    (by decide) (by decide) (by rfl)

private lemma h_75 : ¬ ∃ cv : Fin 75 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 75, cv j ≠ 0 → t + j.val < 2 * 75 - 1) →
      ∑ j : Fin 75, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 75 1
    0x801000000008000020040080100000400800002004000010020040000000000000800002000008010000040080100000400001002004000000000040080100000000801002000000000000040000000200400800002000000010000040080100200400001 0x400800000004008010000000000100000000801002004000010020040000100200400000000000000000000040000000200400000000000008000000000080000000400000000000000000000000000100200000000002004000000000040080100200400801
    0x200400800000004008000020000000100200000001002000000000020040080100200400801000000008000020000080100000000801000000000010020000000000000400000000004008010000040080100200000801002000000000000040080100000400001 0x800002000000000000000000100200000801002000008000020000000000000400801002004008000020040000000200000001002004008010000000080100000400000000000008010020040000000200000801000000000010020000080000000400801
    (by decide) (by decide) (by rfl)

private lemma h_76 : ¬ ∃ cv : Fin 76 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 76, cv j ≠ 0 → t + j.val < 2 * 76 - 1) →
      ∑ j : Fin 76, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 76 1
    0x10000000000000000400400200080000020010000000002002000800400400100080080040010008000002000001000000000000080040040020000004000001000000800200100080000040000008008004000000800800000100080040020020000000000002000000000400000080080040010008008002002 0x8004000001000800000400100000080040010000000004002000800800000100100000040010010008002002001000400200100000040000010010000002001001000400000200000080000020008000004001001000400400100080080020020000000004002000000800400100100000000020010000000002
    0x20008000002001000800400000100100080020020008008000001000000000200100080000020020010000002001000800800200100100000020020008000000001001000400000100080040040010000008004001001000000000000080080020000010008004000000000400200100080040020000008000002001 0x8000001000000800200000000080040020010000002002001000000200000100080000000010008000001001000800200200080000020010000004000001000800000200100100040020000008004000001000000000000000080080000000010000004000000800000000100100040040000010004004001
    (by decide) (by decide) (by rfl)

private lemma h_77 : ¬ ∃ cv : Fin 77 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 77, cv j ≠ 0 → t + j.val < 2 * 77 - 1) →
      ∑ j : Fin 77, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 77 2
    0x20010000004002000800000200100080000020010010000002001001000400200100000040020000008008004000001000400400100000040000010008000004002001000400400100100000020010008008002001001000000400200080000000000008004004000000000000400100000000020020000008000002 0x20010004004001000000800200000080080000010008004000000001000000200100080080040010010000002000000000000200100080000020000000004004000000800000000200100080000020010000004000001000400400200000000020000008004004000000000400400000080080040010008008004002
    0x40010000004002001000800000200200100040040010010000002000000000400200100000040040020000004002001001000400200200000040040010000000002002000800000200100080080020000010008002002000000000000100100040000020010008000000000800400200100080040000010000004002000 0x10000002000001000400000000100080040020000004004002000000400000200100000000020010000002002001000400400100000040020000008000002001000000400200200080040000010008000002000000000000000100100000000020000008000001000000000200200080080000020008008002000
    (by decide) (by decide) (by rfl)

private lemma h_78 : ¬ ∃ cv : Fin 78 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 78, cv j ≠ 0 → t + j.val < 2 * 78 - 1) →
      ∑ j : Fin 78, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 78 2
    0x40020010000004000000000800400100100040020010000008004002000800800400000100080040000010008002000001000400000200100000000020008004004001000000800000100080000040000000008004000001000400000000100080000000008000004000001000000000000100040040010008004000002 0x20000010008000001001000000200200000000000010000000002002001000400000100000000020000000008000001000800400200200080040000000008008002001000800800000100100040020020008004002001000800800000100080080020000000000004002001000800200000080040020010008004004002
    0x40000010008004000000000000800200000080000020010000008000001000800800400000100040000010000000000000001000800400200100040000000008008004002000800000000200100000000020000008002002001000000200200080080020020000008004002000800400000200080080000010010000004002 0x2002000000400200100000040040020000004004001000800800400000100080000000000008002002000000000200000000040000020010000000002000000400000200000040040000008008002000001000400200200080000040010010008002002000000000400000080000000010008008002002
    (by decide) (by decide) (by rfl)

private lemma h_79 : ¬ ∃ cv : Fin 79 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 79, cv j ≠ 0 → t + j.val < 2 * 79 - 1) →
      ∑ j : Fin 79, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 79 1
    0x80100200400000002000000010020040080100000400000000004000000020040000100000400000000004000010020040080000200400801000004008000020000080100200400000000000008010020000000100000000800002004008010020000080000000400001 0x40080000000400001002000000010000000080000000400800000004008010000040000000000400801002000008000000000000000200000801002004000010000040080100000400000000000008000000040000000000400801000004008000000040000100000400801
    0x20040080000000400800002000000010020000000100200000000002004008010020040080100000000800002000008010000000080100000000001002000000000000040000000000400801000004008010020000080100200000000000004008010000040000100000000000 0x80000200000000000000000010020000080100200000800002000000000000040080100200400800002004000000020000000100200400801000000008010000040000000000000801002004000000020000080100000000001002000008000000040080100000000000
    (by decide) (by decide) (by rfl)

private lemma h_80 : ¬ ∃ cv : Fin 80 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 80, cv j ≠ 0 → t + j.val < 2 * 80 - 1) →
      ∑ j : Fin 80, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 80 1
    0x40080100200000001000000008010020040080000200000000002000000010020000080000200000000002000008010020040000100200400800002004000010000040080100200000000000004008010000000080000000400001002004008010000040000000200000800 0x20040000000200000801000000008000000040000000200400000002004008000020000000000200400801000004000000000000000100000400801002000008000020040080000200000000000004000000020000000000200400800002004000000020000080000200400800
    0x10020040080100000000001002000008000020040000000000400001002000008010000000080100000000001000000008010020000000000200400000000004008000000000080100000000800002004000000020040080000000000800000000000010000000000000000400001 0x80100000400001002000008000000040000100000000801000004008010020000080100200000800000000008010000000080100000400001002000008010020040080100000000801002000008010000000080000000400000000000008000020000080100000400801
    (by decide) (by decide) (by rfl)

private lemma h_81 : ¬ ∃ cv : Fin 81 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 81, cv j ≠ 0 → t + j.val < 2 * 81 - 1) →
      ∑ j : Fin 81, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 81 1
    0x10000000000000000000801002004000010000000000100000400000002000000000000040080000000000000000004000000000000080100000000001002004000000020040000000000000800000000008000020000080000200000001002004008010020000000100000000001 0x10020000080000000000801002004008000020040000000200000800002000008000020000080000000400000002000008010000000000100200000800002004008000000000080000000000801000000008000000000080100200000001002000008010020040080000200000801
    0x8010020040080000000000801000004000010020000000000200000801000004008000000040080000000000800000004008010000000000100200000000002004000000000040080000000400001002000000010020040000000000400000000000008000000000000000200000800 0x40080000200000801000004000000020000080000000400800002004008010000040080100000400000000004008000000040080000200000801000004008010020040080000000400801000004008000000040000000200000000000004000010000040080000200400800
    (by decide) (by decide) (by rfl)

private lemma h_82 : ¬ ∃ cv : Fin 82 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 82, cv j ≠ 0 → t + j.val < 2 * 82 - 1) →
      ∑ j : Fin 82, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 82 2
    0x400100100080000010010004002000001000400200200080000040010008004000000001000000400000080040040000000008000002000800400400200080000000000010004004001000000400000000000080000010010004000002001000800400100100040020010008008000000000800800200100100040000010008004004000 0x400200000080040010008008000000000800400400000000080040010008000004002001000000400200080040000020008008004000000800000400100100000040010010000000002000000000400000080080020000008008004002000000800000000080000040000000008000002001000400400100080000020010010000004000
    0x800200000100040020020008000000002001000400000000000000000010010000000002000000400200000080000040010008004000002001000800200000100080000000010008000000000000000000200100000020020010004002002000800400400000080040020010008004002002000800000200000100040000000000000002002 0x100100040040010000000004000000000400000000000040020000008008000000000800800200000100080000010008008000002001000800000100080080000020010008004002000000800200100100080000000008004004002000000800400000080080000010008000002001000000800200000000000020000010004000002
    (by decide) (by decide) (by rfl)

private lemma h_83 : ¬ ∃ cv : Fin 83 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 83, cv j ≠ 0 → t + j.val < 2 * 83 - 1) →
      ∑ j : Fin 83, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 83 2
    0x200000080000000000004000000001000000400100000080020000010000000000000000400400100000080020020008008004002001000000200100080040000020010000002000000800000000100000000000000010008002000000800400400200000000000000008008004002000800400000200100080020010008008004001 0x800400200000040040000010000002001000800400000000100040000010010000004002001000000200100100040040000008000000002000800000200100100000020000008004000001000000000400000000080000010008004000001001000400200100100000000020008000002001000800000000100000040000020008004000001
    0x1000400000200080040040010000000004002000800000000000000000020020000000004000000800400000100000080020010008000004002001000400000200100000000020010000000000000000000400200000040040020008004004001000800800000100080040020010008004004001000000400000200080000000000000004004000 0x200200080080020000000008000000000800000000000080040000010010000000001001000400000200100000020010010000004002001000000200100100000040020010008004000001000400200200100000000010008008004000001000800000100100000020010000004002000001000400000000000040000020008000004000
    (by decide) (by decide) (by rfl)

private lemma h_84 : ¬ ∃ cv : Fin 84 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 84, cv j ≠ 0 → t + j.val < 2 * 84 - 1) →
      ∑ j : Fin 84, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 84 1
    0x2000000000000000000100200400800002000000000020000080000000400000000000008010000000000000000000800000000000010020000000000200400800000004008000000000000100000000001000004000010000040000000200400801002004000000020000000000200000000 0x2004000010000000000100200400801000004008000000040000100000400001000004000010000000080000000400001002000000000020040000100000400801000000000010000000000100200000001000000000010020040000000200400001002004008010000040000100200000000
    0x1002004000000000000000100200400800002000008010000040080000000400800002000008010020000080100000000801000004000000020000000100000400000000004008000000040080000200000800002000000010020040000100200000801000000000000020040080000000000801 0x10020000080100200400800000004008000000040080000200000000000004000000000040000000200400800002004008000000040080100000400000002004000010000040000100200400800000004000000000000000000200000000000004008010000040000000200400001
    (by decide) (by decide) (by rfl)

private lemma h_85 : ¬ ∃ cv : Fin 85 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 85, cv j ≠ 0 → t + j.val < 2 * 85 - 1) →
      ∑ j : Fin 85, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 85 2
    0x1001000400400200000000040020010008004000000000000200200000000000010010004000001001000400000200080040000010000008004001000000400000000000080000010008008000002000800000000100100040040010008008004000001000000400100100080020020010008002000001000800000000100000040010010000002001 0x1001000000200000080040000010010004004001000000400200200000000040000000008000001000000400400200100040000000008008002002000000000000000080000020020008004004002000000000000200080040000010008004000002000800800000000100000040010010000004001000000800400000080080020020000004004001
    0x2001000800400400100000080020000000008002002000800400000200000080020010010008004000000000800200000100000000010008008004000001000000200000080000020010008008004002000000000200100100000020010008004004001000000800400100000000000020010000000002001000000400000100000020000010004000002 0x400000000000040020020000008000002000800800400100080040020020008000002000001000000200200100000000010000000002002000800800000200100080040020008004000000000000000200200080000040000008004000000001000000000200000000040020010000004002000000000400100000000040010010004004002
    (by decide) (by decide) (by rfl)

private lemma h_86 : ¬ ∃ cv : Fin 86 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 86, cv j ≠ 0 → t + j.val < 2 * 86 - 1) →
      ∑ j : Fin 86, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 86 1
    0x2000000800000400200000080000010008008004001001000400200100000040020000000004000001001000400000200000000040020000008000000000000000400000000000020010000004004000000000000200000000040020010000000002000000000800000000080080020020010008000002001000000200100080040020010008004004001 0x4001000000400000200100080020020010008004001000800000400200100000040010000000002000000000400000200000000000010008008000001001000400000000080000040000008000002000000000000000000080000000020008008002002001000000000200000040000020008004000001000800400200100080080040020000000000001
    0x4002001000800800200000100040000000010004004001000800000400000100040020020010008000000001000400000200000000020010010008000002000000400000100000040020010010008004000000000400200200000040020010008008002000001000800200000000000040020000000004002000000800000200000040000020008000004000 0x800000000000080040040000010000004001001000800200100080040040010000004000002000000400400200000000020000000004004001001000000400200100080040010008000000000000000400400100000080000010008000000002000000000400000000080040020000008004000000000800200000000080020020008008004000
    (by decide) (by decide) (by rfl)

private lemma h_87 : ¬ ∃ cv : Fin 87 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 87, cv j ≠ 0 → t + j.val < 2 * 87 - 1) →
      ∑ j : Fin 87, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 87 1
    0x400001000004000000020040080100000400000000004008000020040080000000000801000000000000020000080000000000001002000000010000040080000200000001000000000000020040080100000000001000004008000020040080000200000800002000000000000000080000200000801 0x400800000004000000000040000100200000800000000008000020000000100000400801002000000000000040000000000400801000000000000000000000100200000801000004000000020000000000200400801002000008010020000080000200000800000000008000020040000100000400001
    0x200400801000004000000020040080100000400001002000000000020040080100000400801000004000010000000080000200000801000000000010020000080100200000001000000008010000000080000200400801000000008000000040000000200400000002000008010000040080100000000801 0x10000040000100000000800000000008010000040080100200400801000000008010000000000100200400000000004000010000000000000000400001000004008000020000080100000400001000004000010020000000000000400800000000008000000040080100200400001
    (by decide) (by decide) (by rfl)

private lemma h_88 : ¬ ∃ cv : Fin 88 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 88, cv j ≠ 0 → t + j.val < 2 * 88 - 1) →
      ∑ j : Fin 88, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 88 4
    0xc00000000030010001000c00400100020010001001000000040030010002000c002001000300080030000002000c00000000030008001000000400040000008004000c000000c00000000010008004000c000000c00300080010008002000c00100100000000000000400000080000000002000800200100000008001000c003001000100040010000004000c002000c000000c0030008003 0xc0010008004000c0020010002000000200100010000000000c0030004001000c00100100030000000000c0040000003000400100040000008004000c001000800100080000010004000c00000080010010000000c004001000400100030010001000400300080000010003000c0010000004001000400080010004004000000400040020000001000c000000c004000c00300100000000003
    0x200040020000003000c001000c0030004002000c002000c0000004001000800400040000004004000c004001000400100010004001000800300040010004003000c0020008003000c001000c0030008000000400300040030004004000c0030004003000000300080020004002000c000000000200000040008000000c00400080030008001000c00400000030004004000800200080040008003 0x200100010008001000c000001000300080000000002000c00400000040010001000c0010004002000800200100000008000000c00100080020000002001000000100010010004000c00300100030008001000800300000030010004000c004000000300080040008000000c002001000100080030008000000c001000800400100030010000000c0040010000000000400100010000003
    (by decide) (by decide) (by rfl)

private lemma h_89 : ¬ ∃ cv : Fin 89 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 89, cv j ≠ 0 → t + j.val < 2 * 89 - 1) →
      ∑ j : Fin 89, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 89 1
    0x10000004000000800800000000100000020010000000004000001000400200100100080020000010008000002000800400000100080000000010000008000002001000400000000080080020010008000000000001000800400100080080020010010000000001000800800400100080080000020000008004001000000800000100000080020020000004000000 0x10008004000001000800000200200080000040000000004000000000800400000200000080000000008008004002000000400000000000000040000008000000001001000400000000080000040020008000000001001000000200200080080000010010008004000000000800400000000000000000008000000002000800000400200080040020020008004000000
    0x40010000004002000001000800200200000000020010010004000000001000000400100000000020020008000000000000800400200000100080000020008008004001000000400200200000080000000000004000001001000400200200100040020020010008002001001000400000100000000040010010004004000001000400200000000000020020000004000001 0x8008000000000000400000100080040000020000008002001001000800000100080000040010000004000001000800400000000100080020010010008000000001000000000000080040040000008008000000000000000400100000040040000000000000000000000400200000080080000010008008002002000800400200100000000020000010004002001
    (by decide) (by decide) (by rfl)

private lemma h_90 : ¬ ∃ cv : Fin 90 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 90, cv j ≠ 0 → t + j.val < 2 * 90 - 1) →
      ∑ j : Fin 90, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 90 1
    0x100200000000000000000000020000000000000000000002004000000000000080100000000800000004000000020000000000200000801002004000000000000000100000400001002000000000000000000100200000000002004000000000000080000200000800000004008010020040080000000400801 0x80100000000800000004008000020040000000200000801002000008000000000080100200400801002004000010000040000100000400001000000000010020040000000200000800002000000000000000000100200400001002004008000020040000000200400801002004000010000000080000000000001
    0x40080100200000800000004008010020000080000200400000000004008010020000080100200000800002000000010000040000100200000000002004000010020040000000200000001002000000010000040080100200000001000000008000000040080000000400001002000008010020000000100200000000 0x2000008000020000000100000000001002000008010020040080100200000001002000000000020040080000000000800002000000000000000080000200000801000004000010020000080000200000800002004000000000000080100000000001000000008010020040080000200000000
    (by decide) (by decide) (by rfl)

private lemma h_91 : ¬ ∃ cv : Fin 91 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 91, cv j ≠ 0 → t + j.val < 2 * 91 - 1) →
      ∑ j : Fin 91, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 91 1
    0x80100000000000000000000010000000000000000000001002000000000000040080000000400000002000000010000000000100000400801002000000000000000080000200000801000000000000000000080100000000001002000000000000040000100000400000002004008010020040000000200400800 0x40080000000400000002004000010020000000100000400801000004000000000040080100200400801002000008000020000080000200000800000000008010020000000100000400001000000000000000000080100200000801002004000010020000000100200400801002000008000000040000000000000800
    0x20040080000200400000002004008010020040000100200000000000000008010000040000000000400801000004008000000000080100200000800000004008010020000000000000400800002000008000020040080000200000800002000000000020040080000000000001000000000000020040000100000400801 0x80100000000801000000008010020040080000200000000002004000010020040000000200400000002004000000020000000100000000000000000000010020000000100200400000000000008010000040000000200000000000004008000020000080000200400001002000008000020040080100000000001
    (by decide) (by decide) (by rfl)

private lemma h_92 : ¬ ∃ cv : Fin 92 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 92, cv j ≠ 0 → t + j.val < 2 * 92 - 1) →
      ∑ j : Fin 92, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 92 2
    0x80040040000000004000001000000400000000080040020010010004004001000000000000200080000040010010004004002000800000400200080080040020000008000002000000800400100000080040020008004004002000000800400200100000020020010004004000001000400200200000080040010008004000000000800000000200080000040010000008004001 0x100040020020008008000001000800400200200000040020020008004004000000800400200200080000020000010004000002000800000200000000040020010008008004001000800400200000100040000020000008004000001000400400000000000040000008000004001000800000200000100000000020008008004000000000400200100100080020010000004000001
    0x200100040040020010008002001001000800200100000000040010008004000001000000400400000100000040020000000000000001000800400100100000040000000008000002001000800200000080040020000008008002002000800000200000000040040000010000004001001000400000200100080000000000000002002000000800000100080000020010008008002001 0x40020008000004000000000400000100080000040000008000002002000000800200000080080000000000004000001000800800000100100080040000000000002001001000000400100000000020020010004000002001000400000000100000040010000008004001001000800000200080080020000000000000000001000000000100100080040010008000004001
    (by decide) (by decide) (by rfl)

private lemma h_93 : ¬ ∃ cv : Fin 93 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 93, cv j ≠ 0 → t + j.val < 2 * 93 - 1) →
      ∑ j : Fin 93, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 93 1
    0x80000200400000002000008010020040000100200400800000000008000020040000100000400001000000008000000040080000000400000000004008010000000080000200000800002000008000000000080000200400000002000000010020000080100000000800002004008010020040080000200400801 0x10020000080000000000000000004000010020000080100000400001002004000000000000080100000000800000004008000000000080100200000000002004008010020040000000200000000000000008010020000080000000400801000000000000020040000100000000801000000008010020040080100200000001
    0x8010020000080100000000801002004008010000040080000000000000002004000010000000000100200400001002000000000020040080000200000001002004008000000000000100200000800002000008010020000080000200000800000000008010020000000000000400000000000008010000040000100200400000 0x20040000000200400000002004008010020000080000000000801000004008010000000080100000000801000000008000000040000000000000000000004008000000040080100000000000002004000010000000080000000000001002000008000020000080100000400800002000008010020040000000000400000
    (by decide) (by decide) (by rfl)

private lemma h_94 : ¬ ∃ cv : Fin 94 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 94, cv j ≠ 0 → t + j.val < 2 * 94 - 1) →
      ∑ j : Fin 94, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 94 1
    0xc001000c004001000000080030000004000c000000c0000004000001000200040000008002000400000000020010003000c002000c00400100040004003000c0020004004000000300100010010003000c0000010001000c00100040040010004000800200040010004002001000200040000004004000c00300040010000003000c0000008003000c003000000100040010008004000400000000030000000 0x4002000000400080000004002000c0010008002001000300100000008000000c001000400100000040008000000c004000400100100000004000000c004000c000000c004000000000100030008004000c003000000000000010008003000c003001000000000040000001000c00000040010010000000000100000030008001000c003000800200080040010000000c003000000200040030010000000c0030000000
    0x4000800100080020010004000800100100010000003000c00400000000004003000000000040020000002000c00000000010008003000400300040020000001000000200040000010000001000400080040010002000c004000800200100000004002000c0000000004000400200100030000004000c0000008001000c00300100000010000000c00100000020000003000c0040010000000000000000010010001000c003 0x40010000000c004000000400000010010003000c0000004002000c0020008002001000100040040010003000000000100030010002000c001000400200040020008004000c0020004004000800100080030008002000c002000c00200100000008003000c0030000004001000400080000008002000400400000030010003000800400080000008003000c0020010001000800000040030000001000c0040004003
    (by decide) (by decide) (by rfl)

private lemma h_95 : ¬ ∃ cv : Fin 95 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 95, cv j ≠ 0 → t + j.val < 2 * 95 - 1) →
      ∑ j : Fin 95, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 95 1
    0x4000000000000000100000000801000000008000020000080100200000801002000008010000000000000200400001000004008000000000000000000400801000004008010020040080100200000800002000008000000000080100200000001002000000000020000000100000000000002000008000000040080000200000001 0x4000010000000080100000400000002000000000020040080000200400000002004000010020040000000200000800000004000000000040080000200000800000004000010020040080000200000001002004000010000000000100000400801002004000010020040080000000000800000004008010020000080000000000801
    0x2000008000000040080000200400800000000000000000040000000000000000000004000000000000080000200400801002004000000000000080100000000001000000008010000000080100200000800002004000000000000080000000000801000000000000000040000000200000801002000000000020000080000000400001 0x20000000000000400800000000000000020000080100000400800000000000010020040000000200400801000004000010020000000000200000000000000008010000000000000200000800000004008010000000000000200400001000004000000000040080100000400000000004008010000040000100000400801
    (by decide) (by decide) (by rfl)

private lemma h_96 : ¬ ∃ cv : Fin 96 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 96, cv j ≠ 0 → t + j.val < 2 * 96 - 1) →
      ∑ j : Fin 96, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 96 1
    0x1000000400000080000000000008000002002000800400000200080080040010000008002000001000400200200100000040000008000004000000800000400100000040000000008004000001000000800000000000040000010010004004000001000800200100100000020000010008002000000800400000200080040000010010000002002000000400000100080080020020010004004000 0x1000000000000000040040020010008000002001000400200200100000040020000004000001000000000200000100000020010008004000000001000800400000100000000000010004000002000000400200000000000020010000004002002000000400400100080080020010000008000002000000400000000080000000000008008004002000800400200200000000000000000000004000
    0x1000000000000000000000000000008000002002000000800400100080040000000008004004001001000000400200100000000020008004004002000000400200100100000000020000000000002000800400000000080000000020008008002001000000800200200000040000020000008000001000000000200100080080020010008008004001000800000400100080080000010010008002001 0x100040040000010004004002000800000000000080080040000008004002001000000000200200000080000000000000004002001000400200100080080000000008008004002000800000400000100040020010010000000001001000800000200080080040020008004002000001000400400000000000020000010004004001000000000200000100040020020010000004001
    (by decide) (by decide) (by rfl)

private lemma h_97 : ¬ ∃ cv : Fin 97 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 97, cv j ≠ 0 → t + j.val < 2 * 97 - 1) →
      ∑ j : Fin 97, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 97 1
    0x1000000000000000040000000200400000002000008000020040080000200400800002004000000000000080100000400001002000000000000000000100200400001002004008010020040080000200000800002000000000020040080000000400800000000008000000040000000000000800002000000010020000080000000400000 0x1000004000000020040000100000000800000000008010020000080100000000801000004008010000000080000200000001000000000010020000080000200000001000004008010020000080000000400801000004000000000040000100200400801000004008010020000000000200000001002004008000020000000000200400000
    0x800000004000010020000000000200400001000004008000020040000000200400001002004000010020000080000200000000002000008000020040000000200400001000004000000020040080000000400000002004008000020040000000000400800002000000000020000000100200400801002004000000000000080000200400801 0x2004000010000040000000000400001002000008010020040080000200400001000000000010000040080000000000801002000008000020000000100200400800000000008000000000000100000000801002000008010000000000000200400001000004008010020040080100000400801000004000010020000080100200000001
    (by decide) (by decide) (by rfl)

private lemma h_98 : ¬ ∃ cv : Fin 98 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 98, cv j ≠ 0 → t + j.val < 2 * 98 - 1) →
      ∑ j : Fin 98, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 98 1
    0x2001000000000000100000040020000000002001000000800400000080080020020000004000002000800400400000000000020000008000004001001000000400100080080000000010004002000000800000000100100040040010010008000000000800000000000100080020020008008000001001000800000100100040040000000000004001001000800400100080000040000008008004002 0x2000000800000000000080000000000008008000000001000000000000100000040020008008002001001000800000100080000020010010000000000001000800000100080040020010008008004000000800000000100100000000010000000002000000000800200000080080020000008000004001000000800000000100080020020000008000002000800800200200000040000020010004002002
    0x8000001000800800200100100000040010000008000001000800800400000000080020010010000002001000800400000100100000000010010008004001000800000400100100000000020000000000002000800000400000000000000000000004000002001000400400100080040040010000008004000001000400000200080080040010008004002000000800400200000000080040000010004000002 0x2000800000200200000000040020010004004001000800000000100080000000000010000000001001000800200100080080000000008000004002000000400400200000040040000010004004002000800000200200000080000010010008004001001000000200200080040000020000000004000000000400200100080000000000000004002001001000000200000000000000010010004004002
    (by decide) (by decide) (by rfl)

private lemma h_99 : ¬ ∃ cv : Fin 99 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 99, cv j ≠ 0 → t + j.val < 2 * 99 - 1) →
      ∑ j : Fin 99, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 99 1
    0x1002004008010000040080100000000000002004008010020040000100200400800000000008000000040080100000000001000004008010000000000000000400800000000008000020000080100200000000002000000010020040080100200000001000004008000000040080000200400001002000000000000000000000200400001 0x400801002000000010020040080100000000000000004008000000000080000200400801000004008000000040080100200000801002000008010020040080100200400000000000000000000040000000000000000000000000000020000000000200000801002004008000020000080000000400000000004008010000040080000200400801
    0x200400000002000000000000040080100000400801002004008010000040000100000000800000004000000000000000000000400001002004000000000040000000000400000002004008000020000000000000000001000000000010000040080100200000801002004000010000000000100200000000002004008000000000080000000000001 0x1002004008010020000080000200400800000004008010000040000100000400800002004008010000040000100000000001000004008010000000080000000000001000004008000020000000100000000801002004000010020040000000000000801002004008010000040000100200400800002000008010020000080100200000801
    (by decide) (by decide) (by rfl)

private lemma h_100 : ¬ ∃ cv : Fin 100 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 100, cv j ≠ 0 → t + j.val < 2 * 100 - 1) →
      ∑ j : Fin 100, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 100 1
    0x8008002000001000800200100000000000010010004002000000000800400200080080020000000000000001000000800000100080000040010010008004001000000800200200100040000010010008002002001000800400000000000000010000004004001000800400200100080040040000000000004002000000800000200080000000020008000000000001000400400200100040040000000000004001 0x8000002002001000800400000100040040000008008002002000800000200200000080040010000008000002001000400000100080040020010008004000002000000000400000100040000020000008000002001000000000200100040040000010004002000000800000200100100040020000008008002001001000000200100100000040000010008000001000000800400200000040020000008008000001
    0x20000004000001000800400400200100000040020000008004002000800800000000000080020000010004000002000800000400000000080040000010000004002001000000000100100080000020008000002001001000000200200080080020000010008004002001000400200000080080040000008000000000001000800400100000000020010008008004000000000800200000100080040020010004004000 0x2001000800800000100100080040020008004002002000000400200200000080020010010008000001000000400400000000040040020010008000000000800800200200000040000020008004002001000800800200100000040000020010008004000000000000200200100000000010010008002001000000400200200100040040010000004002001000000400400000080040020000000000004000
    (by decide) (by decide) (by rfl)

private lemma h_101 : ¬ ∃ cv : Fin 101 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 101, cv j ≠ 0 → t + j.val < 2 * 101 - 1) →
      ∑ j : Fin 101, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 101 2
    0x10010004000002001000400200000000000020020008004000000001000800400100100040000000000000002000001000000200100000080020020010008002000001000400400200080000020020010004004002001000800000000000000020000008008002001000800400200100080080000000000008004000001000000400100000000040010000000000002000800800400200080080000000000008002000 0x10000004004002001000800000200080080000010010004004001000000400400000100080020000010000004002000800000200100080040020010008000004000000000800000200080000040000010000004002000000000400200080080000020008004000001000000400200200080040000010010004002002000000400200200000080000020010000002000001000800400000080040000010010000002000
    0x20000000008000002000800000400200000040020010000008004002000800800400200100040020010010000002000000000000000100100040040020010000000002000000800000000000040020000010004000000001000400000200080080000020008008000002000000000200000100080040020000000004000000800000400200080080040010010004000000000000000400000000080000010010004004001 0x8008000001000000800200100000080000020000004004002000000800400200080040020020008008004002000800800000100000080040020010004000001000800800000000080040020010010004004001000000800400200080040000010000008002000000800800400200100040000010010004000001000800800400200080040020000008004004001001000000400100100000020000008000000001
    (by decide) (by decide) (by rfl)

private lemma h_102 : ¬ ∃ cv : Fin 102 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 102, cv j ≠ 0 → t + j.val < 2 * 102 - 1) →
      ∑ j : Fin 102, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 102 4
    0x2000400000100010004004001000300000040010002000c0000004002000c002000c001000000000040040010003000c00300040010008004000800100100020008000000c00400000030000000000c003000c00000100010000000001000400040010010002000c00200040030008003001000100100030000001000800300080000000004000c003000c0000004004000c00200000030000001000c001000000400080010000003000c0010004000 0x800000100000010003000c002000800000040010010000000000000000000004001001000100040000008004000c0020000002001000100100040000002000c0040010000000000100040020008004000c0020010003000c00200040000004001001000000000000004004000400000040020008001000c003000c004000400100000010000004000000200080030004001000000200040000010002001000100100010000000000000200100020004000
    0x30000004000c004000c003000800100080000004004000c001000800000080000004003000800300080030000004000400100100020010001000800300040040004001000c003000c001000c0040004000000c0030010004000800300000030000000000800100080000004003000c0030010003000c003000000300000020000000000c00000100020008003000c0020008003000400000100030010000000000400100000004000000c004000c0020004003 0x30010004000c0020004000000c000000800100040030004000000c0020000004000c00300080040010004000000000000020010001000000300080000004000000c001000c001000c0010010002000400000100020004004000c00300080040010003000400000000020008004000c000000c001000000300080030004003000800100040010008000000400000000030000002000400300040030010002000000100080010000001000c0030010003
    (by decide) (by decide) (by rfl)

private lemma h_103 : ¬ ∃ cv : Fin 103 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 103, cv j ≠ 0 → t + j.val < 2 * 103 - 1) →
      ∑ j : Fin 103, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 103 2
    0x20020010008002001000000000000200000080020000000000004002000000800400000000040040000008000002001000000400400000000040040010000000004002000000000200000100080040000008008000002001000800400000100040000000010004004002000000400200100080080020000010004002002000000800200200080040000020000008000001000800800000100100000020010000000004001 0x80040020000000002001000800800400200100080040010010008002000001000400000200000080000010010000004000000800000200100100040020020000008004000000800400000100100000020010010008004002000000000400100100000020000000004000002000800000000000080080020020010000002002000800000200200000040000000010008000002001000400000100000080020010008008000001
    0x100040000010010008004002001000400000100000000040020008004000002000000400400000100000000000008000000001000800400000100100040040000008004002001001000800400200100040040000000004000000001000000200100000080000000000000000000000000800000100100000020020010004004002000000400000000080040020010000004002000000800400200100100080040020010008004001 0x20010010004000001000000000000200100040020010010004002002001000800200000000000020020010000004001001000000400000080000000010010004002000000800000000000000080020000010000004000000000000400200100040040020010008004001000000000400000080080020020000004000001000000000000000100000020020008004000001001000000400200100000040010010004000001
    (by decide) (by decide) (by rfl)

private lemma h_104 : ¬ ∃ cv : Fin 104 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 104, cv j ≠ 0 → t + j.val < 2 * 104 - 1) →
      ∑ j : Fin 104, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 104 1
    0x80100200400800002004008000000000000100200400801002000008010020040000000000400000002004008000000000080000200400800000000000000020040000000000400001000004008010000000000100000000801002004008010000000080000200400000002004000010020000080100000000000000000000010020000080000000000000 0x20040080100000000801002004008000000000000000200400000000004000010020040080000200400000002004008010000040080100000400801002004008010020000000000000000000002000000000000000000000000000001000000000010000040080100200400001000004000000020000000000200400800002004000010020040080000000000000
    0x10020000000000000000001002004000010000000000000000400800000004008000020000000000000400001000004008000000040000100000400001000004008010020040000000200000000002004000000020040000100000400801000004008000020040000100200400800000000000000020040000000000400001002004000000020000000100000400001 0x40080100200400001002004000000020000080100200000801002004008010000040080100200400000002000000000000000080100000000801002004008010020040080100000000001000004000000000000080100200000801000004000000000000000100000400000002000008000000000000100000400801002004000010020000000000000400801
    (by decide) (by decide) (by rfl)

private lemma h_105 : ¬ ∃ cv : Fin 105 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 105, cv j ≠ 0 → t + j.val < 2 * 105 - 1) →
      ∑ j : Fin 105, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 105 1
    0x100000040020020008008004000001000800000000100040000020008000000000001000000200200080000040010000000000002000000000000200000080000010008008002002001000000400100000000040010010000000002000800400400200080080040020010008004002000800800200100080080040000000004002000000800800200000000000000000000004000002001000400000100000040040000000000004002 0x200000000020020000000002000001000400400200000080020000010008004000000800000200000080040040010000008002000000000400000000080000040010010004004002000800000200000000080000000008008004001001000000000100080000000020000008002000001000400200000100040000020008004000000000000400000000100040000020008000004001000000400000200100080020010010008002002
    0x200000100000020020010004004002001000800200100000040040010010000002000001000400400100080040000000010000002000000000000200000080080020000008000000000001000000200200000040020000000004000001001000400000000000080000020010004000002001000800000100000080020020010008004000000800800000000080000020000000000000001001000800200000000000040010010008002002 0x80040000010010000004000000800400400000080040040010008008002001001000400400100080040000020010008002002000000800400000100080020010000008000000000000800200200080000020020008004000001000800400200100080000020020000008002002000000400400100080080040020000000000002001000400400200000080000000010000004001000000400000000000080000000000000000002
    (by decide) (by decide) (by rfl)

private lemma h_106 : ¬ ∃ cv : Fin 106 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 106, cv j ≠ 0 → t + j.val < 2 * 106 - 1) →
      ∑ j : Fin 106, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 106 1
    0x200000000080000000010000002002001000400400000100080040010008000004001000800400400100100000040000008000000000000000000000000000040020020000008002001000800400200100000000020010000008002001000000000200200080080020020010000002000001000000400100080080040010000000002002000000000000000100000040000010000002000000000400200000100040020020008008000001 0x200000100040020020008008002001000800000400000000040020000000008004001000800400200100080000040010010000004001001000400200200080080020000010008002002000000000400100000000040000000000004000001000800200100100000000010008000004002001000400200000080040040000010000000001000000800200200100040020020008004000002001000800200100080000040010008008002001
    0x800000100000080020010010004002001000800800400000100040040010000008000001001000400400200100000000010000008000000000000800000200080080000020000000000001000000800200000100080000000010000004001001000000000000080000020010010000002001000800000400000080080020010008004000002000800000000200000080000000000000004001000800800000000000040040010008008002000 0x200100000040010000004000002001000400000200100040040020008008004001001000400400200100000020010008008002000000800400000100080080040000008000000000000800800200200000080020020010000004002001000800400200000080020000008008002000001000400400200080040020000000000002001001000400200000080000000010000004004000001000000000000080000000000000000002000
    (by decide) (by decide) (by rfl)

private lemma h_107 : ¬ ∃ cv : Fin 107 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 107, cv j ≠ 0 → t + j.val < 2 * 107 - 1) →
      ∑ j : Fin 107, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 107 4
    0x10003000c0040010000000400100000010004003000c00300040010010004000c00000000010010003000c000000800400100000000003000c003000400400000040010003000c0020004001000c0040000000000400000100030000002000c0010004003000400400100000004000000c002000c0040004002000c00300040030004004000c00200040010000004000000100040020008003000000400040020008000000800300040010000003000000400040000004000 0x300080040008004000000000040000010000000400300100030008000000000200040000000000000400400080030004004000400300080010008002000800300000000010001000400000100010010000000c00400100010010003000400200100040004001000000000080040008000001000100000010008000000c002000800000100010008000000c0040004003000000200080000000002001000100040010010003000000300040010010004000000100040010004000
    0x8002000400000040040008000000c0010000003000400100080030010003000000400100010004002000c003000c000000c004000c003000c004000c002000c00100080030004002000c0020004003000400300000010000001001000300080000010002000c0000010003001000000000030004004000c004001000100040010000001000c00000000020004003000c002000400200100030008001000c000001000300100030000004000000300080040008004000c0000010003 0x4004000400200000000000003000c0020008003000400400100020010001000800000040000010001000c002000c00200040010008002000c0000000000000c000000800200100040010002000000400080040004001000000100100000004002000000000080030008000000800200000040008004000000400000000004003000c00300100000000000000000100040010008003001000300080020000002000c003000000100000000000002000000400040040008003
    (by decide) (by decide) (by rfl)

private lemma h_108 : ¬ ∃ cv : Fin 108 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 108, cv j ≠ 0 → t + j.val < 2 * 108 - 1) →
      ∑ j : Fin 108, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 108 1
    0x1000800400200000000040010010008002001000000400200100080040040000000004000002001000800200100080000000010010008000000000000800000100000080040010010000002002000800000000200080040040000008000002000000800400200200100080020020010000002001000000800400000080080040000000008004000000800000200200100080040000000000002000000000400000200000040000000000008002002 0x1000000000100100000000000008004002001001000400200100080000020000010008004002000000800000100100080000000000004000001000800400200000100000040010008008004001001000400400100080080040020000000002000001000800400100080040000020008000000000001000000000100080000000000008008002001000800000200000080000020010010004000002001000000200200080080000000008000000002
    0x1000000400400200100080040000010000004000000000400200200080040000010010004004002001000400200100000080020020010008000001000000000400000080080040000000000004001000800400200000100080000020000000004000001000000200100100000020020010008004001000000000400000100080020020008008002000000800400000000080080020000010008000002000800400400200100080000000010000002002 0x400000200080040020010010000000000000800800400100000040000000010008002002001000400400100000080020010008008002001001000800200000080000000000010004002002000000000400200100000000020000004002000000800400200200000080000000010008000000000800400000100100000040000000008004002000800800400100100040040010000000000001000000400200200000000020020008004000002
    (by decide) (by decide) (by rfl)

private lemma h_109 : ¬ ∃ cv : Fin 109 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 109, cv j ≠ 0 → t + j.val < 2 * 109 - 1) →
      ∑ j : Fin 109, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 109 1
    0x2004008010000040000100000400801002000000000020040000100000400801002004000010000000080000200400001000004000000020040000000000000000000000000010020000000100000000800000000008000020040080000000000001000000008010000040080100000000001000000008000000040080100000400000000004008010000040000000000000801 0x1002004000000020040080000000000801000000008010000040080100000400801002000008000000000000000200400001000004008010020040080100200000801000000000000000040000000200400000002004000010000040000100200000000000000008010000040080000000000801000004008010000000000000000000800000000000000020000080000200400001
    0x801000000000000000000080100200000800000000000000020040000000200400001000000000000020000080000200400000002000008000020000080000200400801002000000010000000000100200000001002000008000020040080000200400001002000008010020040000000000000001002000000000020000080100200000001000000008000020000080000000000000 0x2004008010020000080100200000001000004008010000040080100200400800002004008010020000000100000000000000004008000000040080100200400801002004008000000000080000200000000000004008010000040080000200000000000000008000020000000100000400000000000008000020040080100200000801000000000000020040080000000000000
    (by decide) (by decide) (by rfl)

private lemma h_110 : ¬ ∃ cv : Fin 110 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 110, cv j ≠ 0 → t + j.val < 2 * 110 - 1) →
      ∑ j : Fin 110, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 110 1
    0x8003000400000000010010000001000000000020010000000800100040010004003000800000000010004003001000300080000008002001000400040040004004000800100040000000000000c00200100030004000000c004000000100000000008002000c00300040020010000000400400080000008001000800200040010000001000000300000020004003000c000000c00000040000000001000c0000004000000c0000000001000000000000040004004000c001000c003000c002 0x1000400040030008002000c0000004002001000100080020000003000c003000800200000020000000000400100040010000003000400100000040008002001000400040010004003000c00000040020000000001000100000040000000000c001000c00100100000000004000000000080010004001001000200000040010000000000300080010000004000c003000400000040030010002000400200000020008001000c00400080020008002001000000100000000004000c0010000002
    0x10010002000800400100020000000000c002000c0040000001000800100000030004000000400400040020004000000000300080000008000000000000040010000002000400300040040008000000c002001000200040010000004000400000080010000002000000100000030000004000c0000010000000800400000020004001001000400040040010002001000300080020000001000c00100080040000001000c0020004002000000200100000004001000c00000100010000004000c004 0x100040008002000c004000c001000000200100040010003000c0000004001000800100080000004001000c0040004003000c0040000001000400000040000004001001000000080030010001001000000080030008001000c00300040020000001000400400100010004002000800200100020000000000c000000c0030008003000c0010000003000c001000c00200080000004002001000200040010000004000000100100010008003001000100040020008003000c0020008004
    (by decide) (by decide) (by rfl)

private lemma h_111 : ¬ ∃ cv : Fin 111 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 111, cv j ≠ 0 → t + j.val < 2 * 111 - 1) →
      ∑ j : Fin 111, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 111 1
    0x801002004000010000040000100200400800000000008010000040000100200400801000004000000020000080100000400001000000008010000000000000000000000000004008000000040000000200000000002000008010020000000000000400000002004000010020040000000000400000002000000010020040000100000000001002004000010000000000000200400000 0x400801000000008010020000000000200400000002004000010020040000100200400800002000000000000000080100000400001002004008010020040080000200400000000000000010000000080100000000801000004000010000040080000000000000002004000010020000000000200400001002004000000000000000000200000000000000008000020000080100000400000
    0x200400001000000000010000000000100000000000002000008000000040000000200400000000004000010020040000000000400001000004008010020040080100200400800000004008000020040000100000000000002004000000020000000100000400001002000008000020000000100000400001000004000000000040080100200000000000000008010000040000000000400001 0x1002000008010020040000000000000000002000000000000040080000000000801000000000000000040000100000400800000000000010020040080100000000800002000000000000040080100000400000002000008000000040000000200000000002004008010020040080100000400001000000008000020040080000200000800000000008000000040080100000400801
    (by decide) (by decide) (by rfl)

private lemma h_112 : ¬ ∃ cv : Fin 112 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 112, cv j ≠ 0 → t + j.val < 2 * 112 - 1) →
      ∑ j : Fin 112, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 112 1
    0x1000300040000000400020004000600060005000400060001000500030004000100030000000500020004000600040002000400000003000400040001000400050001000200040002000500050001000400030000000500060000000600060003000600000000000600040003000000010001000400050004000400030001000400030000000500060001000300000000000000050000000500020002000200010001000400060003000300000002000300050005000500040005000300060001000000040006000300040002000000010004000400020005000400050000 0x5000400000005000100000003000000020003000100020004000000050001000600050001000100040006000500020001000100000002000100040006000400000006000200050002000100030003000600010002000500010002000500050001000200030004000200030006000000040006000000040001000000020002000000030000000300040000000200050000000200040001000300040002000300010004000300030006000500020004000200030005000200030004000300030004000400000003000400020005000200030003000100050002000200050000
    0x40001000100060001000300010002000400020001000000020003000600010000000100040003000400060004000600000005000600040003000600050006000400010003000200000003000200020000000100010001000100060001000100010005000200060002000300060004000100050004000100020001000400060002000100060005000100040006000100050002000400010002000500020002000100060005000100060003000200000006000500040004000000040001000300060001000100020002000400000000000600050005000100020005000500010003 0x200060005000000040002000000050000000300040004000600020000000500010005000600000001000100000003000400050002000100030001000100010001000000050004000500000003000200040002000200030005000100040002000400050005000400050006000000010004000200010004000500040004000000010004000400040004000300030000000500060005000600050003000600060003000400050004000300000004000500000004000400000005000500050001000400060005000200040004000600000005000200040006000600040003
    (by decide) (by decide) (by rfl)

private lemma h_113 : ¬ ∃ cv : Fin 113 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 113, cv j ≠ 0 → t + j.val < 2 * 113 - 1) →
      ∑ j : Fin 113, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 113 1
    0x10004004001001000000000200100000040010000008000002000000800400000100080040000010000000000000000800000000100080020000008008002001000000800400100080000020020008000000000000800800000000000040020020010004000000000800000400000000000040000010000002000001000000000200080000040010010000004001000000400200200000080040020000004002000000000400000000100040020020000004000002 0x10010000004000000800400200200100080020020008004002002001000000400000000080020020008000004000000800800400100000040000000010000000002000800400200000080000040000008004002000000800000400200080000020020010004000002001000800400200080040020010000004000002000800400000200000040020020000008000000000000800000100100040020010000004000001000800000400000080080020010000004004002
    0x40020010008004002000800000400200100000020010000004002000001000400200100000000000020010008004002001000800200100000040020010008000000001000000400000000100000020010010004004000001000400200000080000000020000004000001001000000000100080000020010010000000002001000000000100100040040010010004000001001000800200000000080040010010000000000000000000400200080040040000010008000002 0x10004004002001000000000100100080020010000004000001000800800400100080040000010008008004002000000800200200100080000000010008002001000800800400200000000040020000008000001000800800400100000040020020000008002000000000400400000100080020000000000000002000000800200200000000040000010008004001000000400200200100000020010010004000002000800000200100000000020010000008004002
    (by decide) (by decide) (by rfl)

private lemma h_114 : ¬ ∃ cv : Fin 114 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 114, cv j ≠ 0 → t + j.val < 2 * 114 - 1) →
      ∑ j : Fin 114, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 114 1
    0x80100200400001002004000010020000000000000000800002004000010000000000100200400801002004000000020040080100000000801002004008010020040080100200000000000000008000000040080100000400801002000008010020040000000200400800002000008010020040000000200400800000000008010020040080000000400800000000000000020000080100200000801 0x80100200400001002004008010000000080000000400001000004008010020040000100200400001000000000000000000000000200400001002000008000020000080100200400001000000000000020040000100000400001002004000000020040080100200400000000000008010020000080000000400001002004000000020040000100000400801002000008000020040080000000400001
    0x40080000200000000002000000000020000000000000400001000000008000000040080000000000800002004008000000000080000200000801002004008010020040080100000000801000004008000020000000000000400800000004000000020000080000200400001000004000000020000080000200000800000000008010020040000000000000001002000008000000000080000200000000 0x200400001002004008000000000000000000400000000000008010000000000100200000000000000008000020000080100000000000002004008010020000000100000400000000000008010020000080000000400001000000008000000040000000000400801002004008010020000080000200000001000004008010000040000100000000001000000008010020000080100200000000
    (by decide) (by decide) (by rfl)

private lemma h_115 : ¬ ∃ cv : Fin 115 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 115, cv j ≠ 0 → t + j.val < 2 * 115 - 1) →
      ∑ j : Fin 115, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 115 2
    0x40020010008008002001000000800000100100000000000008000000001000800400000100100040020020010000000001001000000200100100000000020000008002000001000400400000100040040020010008002000000800800200100080000040020010008002000000800800200000100040000010000004000002000800400000200000000040020008008004002000000400200000080080040000010008002002000800800200200100080040020008004000001 0x80040010008004002000000000000000100000080040000000004000001001000800000100080080020000008008002001001000400400000080000020000010008002002000000800000000100000020020010004004001000800000200100100080000020008000002002000800400400000080080000000008008004001000000000200000000040040010010008002002000800400200200080000040020010004002000000000400200000100040040010000004002001
    0x100040020000010000002000001000400000100080040040010008004002000000800400200200100040020000008004002001001000800200000080000040020010008004001000000800000000080000040010000008004001000800400200100080000020000010004000000000000000400100080040000010000000002001000000400400100000080020020008000002001000800800400200000080040020008004000000000000400000100080000020010000008002000 0x20000000002000000800800400000100000000020010008002002000800800400200000080020010008000004000001000800400100000000040000000008002001001000800400100100000040000000008004001000800800000200100040020010008004004000001000400200200080080020000008008002000000800000200000000000020010000000002001000800000400100100000020000010008002002000800400200100000000040020010000002000
    (by decide) (by decide) (by rfl)

private lemma h_116 : ¬ ∃ cv : Fin 116 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 116, cv j ≠ 0 → t + j.val < 2 * 116 - 1) →
      ∑ j : Fin 116, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 116 1
    0x20040080100000400801000004008000000000000000200000801000004000000000040080100200400801000000008010020040000000200400801002004008010020040080000000000000002000000010020040000100200400800002004008010000000080100200000800002004008010000000080100200000000002004008010020000000100200000000000000008000020040080000200400000 0x20040080100000400801002004000000020000000100000400001002004008010000040080100000400000000000000000000000080100000400800002000008000020040080100000400000000000008010000040000100000400801000000008010020040080100000000000002004008000020000000100000400801000000008010000040000100200400800002000008010020000000100000400000
    0x10020040080000000400000000004000000020000000100000000801002004008000020000080000200000801002004000010020000080100200000801002004008010020040000000000400001002004000000020000000000000000001002004008000020040080000000400800002004008000020040080100200000800002000008010000000080000200400000002000000010000040080000200400001 0x40080100000000001002000000010000040080100200400801000004000000000000000000000400801002000008000020040000100000400001000000000010020000000100000400801002004008010020040080000200000800002004000000000000000100200000801002000008000000040000000200000801002000000000000000080100200400000000000000010020040000000200400801
    (by decide) (by decide) (by rfl)

private lemma h_117 : ¬ ∃ cv : Fin 117 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 117, cv j ≠ 0 → t + j.val < 2 * 117 - 1) →
      ∑ j : Fin 117, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 117 4
    0x100000010004000000c00100040020010001000c001000000200100010000000000000400100000004004001000200040010010004000800100080010008002000c0020004003000c004000c002000000100080010008001000c0030004001000c00300000030004002000c00300000040004002000c00200100020004001000400200100030010004000c0020008003000c002000c00200000040004000000c0010000000000400100100010010003000400000080010004002000000300080030000004000c0000004001 0x10008004000c001000c00000000000010004000c0030000004001000400100040008004000000300100000010002000c004000400400080020008003000c002000c0010004002001000100100010000001000800000040030000002001000200080000004001000400000080010008003000c00400000000008003000800000080000004002000c004000c002000400400040010000003001000400080010004001000400000040000010002000000400080010004002000800000000000010002000000400100010008001
    0x4003000400400040030010001000c00200040020004000001000300100040004002000400000040020004003001000100000030004001000000000100040008000000c0040004002000800400100030004000001000400000000004002000800000100010010001001000300000010008000000c0000000001000000400100000008003000800200100020010004000400400080030000000001000200100040010004000c00100100040000000000c003001000200080020004002000800400080010010002000c0030008002 0x40010008003000c003000c0000010000000000400040010008003000400100100000004000001000100100000010001000c00000080020008000000800300100040008004000c0040004004000c0020008003000c001000400200080020000003001000400000000008000000c00200100030008000000c0010000003001000400040020004004000000400100020008004001000000040000008003001000400000010008003000c004000000400080020008004000c004001000200080030004004000c0000010002
    (by decide) (by decide) (by rfl)

private lemma h_118 : ¬ ∃ cv : Fin 118 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 118, cv j ≠ 0 → t + j.val < 2 * 118 - 1) →
      ∑ j : Fin 118, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 118 1
    0x8000020040000000200400800002000008000020000080100000400001002000008010000000080000200000000000000000010000040000000200000801002004008010020000080000000400801000000008000000000080000000400000002004000010000000080100000400801002004000010000000080000000000001002000008000020040000100000400000000000000000000000080100000000001 0x8010000040000100200000001000004008010020000080100200400001000004008000020000080000000000801002000008000000000080100200000001000000000000020000080100000000801000000000010020040080000000000001000000000000000000080000200000000002004008000020000000000000000000000004008000000000000100200000000000004000000000000000000200000801
    0x4008000020000000000000000800000000000000020040000100000400801000000000000000040080100200000801002000000000020000000100200000801002004008010000000080100000000800000004008010000040000100200000000002000008000000040000000000400801002000008000000000080000200000000002000000000000000000000000400800002004008000000000080100000400001 0x10000040000000000000000000000000000000000000100000400801002000008010000040080000200400001000000000010020000080100000400801002004000010000000080100200400000000000008010000000000100000400800002004008010020000000000000400001002004000010020040080100000000800002000008010020000000100000000800002004000010000040080000000400801
    (by decide) (by decide) (by rfl)

private lemma h_119 : ¬ ∃ cv : Fin 119 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 119, cv j ≠ 0 → t + j.val < 2 * 119 - 1) →
      ∑ j : Fin 119, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 119 1
    0x8010000000000100200400801000004000010020000080100200400000000004008000000000080000200000801002000008000000000000000200400000000000000000000040080100200400000000000008010000000000100000000001000000000000000000080000200000000000000000000000040080000200000801002004000010020000080000200400800002004008000000040000100000400801 0x4008010020040080100000000800002004008010000040080000200400001000004008000000000080000200000800000004000010020040000000000400001002004000000000040000100200000800000000000000020040000100000400000002004008010020040000100000400000000000000000020040080100000000800000004008010020000080000000000800000004000010000040080100000000001
    0x2004000010000000000000000400000000000000010020000080000200400800000000000000020040080100000400801000000000010000000080100000400801002004008000000040080000000400000002004008000020000080100000000001000004000000020000000000200400801000004000000000040000100000000001000000000000000000000000200400001002004000000000040080000200000800 0x8000020000000000000000000000000000000000000080000200400801000004008000020040000100200000800000000008010000040080000200400801002000008000000040080100200000000000004008000000000080000200400001002004008010000000000000200000801002000008010020040080000000400001000004008010000000080000000400001002000008000020040000000200400800
    (by decide) (by decide) (by rfl)

private lemma h_120 : ¬ ∃ cv : Fin 120 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 120, cv j ≠ 0 → t + j.val < 2 * 120 - 1) →
      ∑ j : Fin 120, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 120 1
    0x4000000c0020004001000400300080010008004000800200080020004000000c0010010004000c00200040010008003000800200040010008003000c00400040020000004000c000000c004000c002000000200100040008001000400000000030010004000c0000010004000c000001000300040000004004000c001000c0010004000000800300040010000003000c0040004002000000100080010004003000c0030000001000c00200000000004001000000400040040010003001000200100000010000000000000100020000002 0xc002000000100040030000004000c004000000000040000004002000c0020000003000c000000c001001000400100020000002000800300080010010004000000100100000010004001000100040000000003000c0000000001001000100040020008004001000100100040000003001000300040020004004000c00300040020008003001000100080000008003000c000000800000040000010004000c00000000000010004000400300040030004001000c003000800000100020008004000800100000030008001000c0020008002
    0x3000c000001000400040030010000000000000000040010003000800300000030000003000c002000000100000000000001000c000000800100040040004002001000300080020000002001000000000000010002000400100040000004001000400100000040008003000400300080000004000000c00400040010000002000400400080000004001001000300100040010002000000300100040004000000c00300000020000002000c00400080000000002000800400100020010004000c000000400300000020008000000c0020004000 0x100000030004004000c003000c003000c003001000400040040010004000c003000800200080030008002000000400080040000001000c003000800300080000008004000c002000c001000c003000c00300100040010004000c0020010001000c0030008004000c00300100000004004001000400080030004003000c00300000010004001000c001000800000080010000002000400000080030004000001000400040020008002000800100100040004000001000200080030000002000c0030004004000000400000030004000
    (by decide) (by decide) (by rfl)

private lemma h_121 : ¬ ∃ cv : Fin 121 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 121, cv j ≠ 0 → t + j.val < 2 * 121 - 1) →
      ∑ j : Fin 121, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 121 1
    0x4000c00400000000008001001000200080030004002000c001001000300080000010000000400100080040000003000c0040004002001000000000030000000000400000040010004003000400200080040010000000800100100000010002000400000000000000003000800300000020010004000c00100040040010000000400300040010000001000c00300080030004000000c0000004001001000000080010000000000c000000c0020010003000000100040040008004000000100000010000003000c00400100020000003000c004 0x40008001000c001000c004000c0030010004000400400000010000001000000200000010000003000c000001000400100020000003000c004000c00000100040008004000800000040040008002000c00100000010010003000400200080040004002000800100000020004004000800300100020004000000c00300080000010001000c000000c000000000300080000000003001000200100020010003000c000000c000000800000000030000001000c00400080020008001000c0010004003000c0030004000000800400080010008004
    0x4002000c00300080040000001000000100100020008004000c0040010000000c0010008004000c002000c001000800200040040000003000c001001000100080000004004000c002000000200100030004002000800000080020004004000400400100030004000000400300040030000002000000200040000004000000000300040040004002000c00100040010004002000c002000c003000400200040030010002000000000100020000001001000000040000008004001000000100000010001000400100080030010001000c0000008004 0xc001000400000080000008000000c0000008004000c0000008000000800300080010010003000400200040020004001000800200040040004002000c00300100010000004000c00300040000010002000800000080010004001000c0040008002000400300000010000002000c003000c002000c001000800100100030010000000400000080000008001000c0000008002000c0010010004000c001000c003000400000100010000004000c001000c002000c0040004003000c000000c00300040000000004000800000080020004004
    (by decide) (by decide) (by rfl)

private lemma h_122 : ¬ ∃ cv : Fin 122 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 122, cv j ≠ 0 → t + j.val < 2 * 122 - 1) →
      ∑ j : Fin 122, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 122 4
    0x100010010002000800000100010010001000c004000c001001000400040000010000000c00300100020000000000000000100040004002001000200100020008000000c0010004001000800000000020010004000400200080010004000000c0010008000000c000000c0010010002000c000001000200000030000003000c0000010004000c003000c001000c001000400000040030010002000800000000040000001000c0000010000001000000100020008002000400000000000000002000c0030008004000800200080010008003 0xc004000c00300100010008001000000300100020008003000c0000004000000c001000400200100020008002000000200040020000000000000400080020010000000400100000000010000000400100000040004003000000400040010010000000c00300100010010004000c0030008004000000100040030000001000c00400000010008001001000000000010004000000000200000000008001000800300040020008004000c0020004003000c003001000300000020010002000c0020008002000c0020000002000800400040030000003
    0x200100010004004000c000000800000080030010004000c001000c00300000010008004000c001001000100080040010002000c0000004001000800300080040000002000c001001000000100030004002001000400000040010002000c002000c003000400200000020004002000400000100000010002000000200000000004002000c00200100010008002000800200100010010001000400200100020004003001000000000030010000000800300000020000004000c0030000003000000300080020008004000400300080010000004000c000 0x100080020000004000000400000010000004000c001000000400000040004004000800300040020010002001000200080040010002000c002001000100040030008000000c001000400200000030010004000000400080020008001000c0040010002000400000080000010001000400100100010008004000800300040030000002000000400000040008001000000400100010008003000c0010008001000400200000030008000000c00100080010010001000c0020004001000000100040020000000000c00400000040010002000c000
    (by decide) (by decide) (by rfl)

private lemma h_123 : ¬ ∃ cv : Fin 123 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 123, cv j ≠ 0 → t + j.val < 2 * 123 - 1) →
      ∑ j : Fin 123, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 123 1
    0x8000001000800000400100080080040020000000000001001000800000100100080020020010004002002000000400000000100040000010008000004001001000000400100000000020000000000000000000000800000200080040040010010000004000000800400400100000000000010010004000000001000800400100100000040000008004004000000000800000100100080040020010000002001000000000200200080080040010008000004001001000000200100000040040010000000000000 0x4000000000800800200000000080040020010004000002000000000000200100040000000010004004001000000400200100080080040000000000002000000000400000000080080000020010000000002001000400000000100040040000010004000002000800000000000080040040000010000000002000000000400100080040000020010000002002001000400200200000080040010010008002001001000800200000000000040010008004000002000000000400100100000000010000000000000
    0x10000000001001000400400200100040020010000004004002000800800400200000080040000000000002002000000400400100000040040020008004000000000800800000200100080040010010004004000000000000400200100000020000008008004002000800800200000080080020000008004004001000000400400200080080000000000008000001000800400400000000000020010008000000002000800400200100000080020000000008004000000000400200000080000020010000008002002 0x40000010008008000002000800800200100100040040020000008004001001000800000200000080040000000008004001001000400000100080000020010000000000001000000800400200100080000020008000000001001000800200000000080040010000008002002000800000000200080000020000010000004002001000400400200100080020010008004000002000000400200200000080000020010004000001000000800000000100080040010008000000002
    (by decide) (by decide) (by rfl)

private lemma h_124 : ¬ ∃ cv : Fin 124 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 124, cv j ≠ 0 → t + j.val < 2 * 124 - 1) →
      ∑ j : Fin 124, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 124 1
    0x400800000000008010020040080000200000801000004008010020000000000200400000000004000010000040080100000400000000000000010020000000000000000000002004008010020000000000000400800000000008000000000080000000000000000004000010000000000000000000000002004000010000040080100200000801000004000010020040000100200400000002000008000020040080000000000000 0x200400801002004008000000040000100200400800002004000010020000080000200400000000004000010000040000000200000801002000000000020000080100200000000002000008010000040000000000000001002000008000020000000100200400801002000008000020000000000000000001002004008000000040000000200400801000004000000000040000000200000800002004008000000000080000000000000
    0x100200000000002004000000020000080000200400001002004000010000000080000000000000000004008010000040080100200000001002000000000000040000000200000000002000000000000000080100200000801002000008000020000000000000000800000000008000000040000100000000000002004008010000040080100200400801000000000000020040000100000000800002000000000000040080100000000001 0x1002000000000020000080000200400801002000000010020040080000000400801000000008000020040000000200400801000000000010020040000000200000000002004000000020000000100000000800002004008010000000080000200000801000000008000020040080000200000801000004000010000000000000200400000002000008010000040080000000400000002000008000020040000000200000801
    (by decide) (by decide) (by rfl)

private lemma h_125 : ¬ ∃ cv : Fin 125 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 125, cv j ≠ 0 → t + j.val < 2 * 125 - 1) →
      ∑ j : Fin 125, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 125 1
    0x10000008002001000800800400100100000020020008004004002001000000400100100000020000008004000001000000800400000080000020010000000004001000000400400000100000040000000000004002000800800000200100080000010000008000000000000400200000000040040020010008004001001000000000000000000040000010008004001000000800000200080080000010000000000002000000000000000080000040010000000002000000000800400100100080040000010000000002 0x10010008002001000800000400200080080040020000000000001000000800400000000080000010008008000000000800400200200080000000000000000004001001000000400000080040040000008008002001001000000000000000080040020008004000000000000000400000100040000020000008002001000000800000200100080020010008000000001000800000200100080000020010010008004001000800800400200080040000000008008004002000800400400200100080040010008000004002
    0x40020000008004002000800000000000080080020000000008002002000800400000100000040040020008004000001001000000000000000040020020008008002000000800800200200000040020010010000004000000000800200100080040040000000004000001001000000400200080000020020008000000000001000400400200080000020010000000000000001000400200000000040040010010004002000000000800400000000080020000000008004001000000400000000080080040020000008000002 0x10008000002000000000400100100040020000000000002000000800400400000100040020020008008004001000000800000200080000000020008004002001001000400400100100000000000008004004002000800800000100080040020010008000002002000800000200100100080020010008008004001000800000000100000000020010010000000001001000000000100000000000000008000000000000800400400100100080020000008004004001001000000400100080080000010008008004002
    (by decide) (by decide) (by rfl)

private lemma h_126 : ¬ ∃ cv : Fin 126 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 126, cv j ≠ 0 → t + j.val < 2 * 126 - 1) →
      ∑ j : Fin 126, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 126 1
    0x8010000000000000000000000000000008010000000000100000000001000000008000020000080000200000001002004008000000040000000200000801000004008000000000080000000000801000000008000000000000000000000801000004008000000040000100000000801002000008000020000000100000000800000004008010020000080000000000000000000008010020040080100000000001 0x80100200400800000000000010020040000100000400000002004008010000040000100000400800000004008010020040080000000000001000000008010000000080000200000800000000000010020000000100000400000000004000010000040000100000400001002000000000020040080000200400000002004000000000000080100000000001002000008000000040000000200400801000000008000000040000000200000801
    0x40080000000000801000000008000020000080100000400801000004000000020000000000000000001002004000010020040080000000400800000000000010000000080000000000800000000000000020040080000200400800002000008000000000000000200000000002000000010000040000000000000801002004000010020040080100200400000000000008010000040000000200000800000000000010020040000000000400000 0x400800000000008000020000080100200400800000004008010020000000100200400000002000008010000000080100200400000000004008010000000080000000000801000000008000000040000000200000801002004000000020000080000200400000002000008010020000080000200400001000004000000000000080100000000800002004000010020000000100000000800002000008010000000080000200400000
    (by decide) (by decide) (by rfl)

private lemma h_127 : ¬ ∃ cv : Fin 127 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 127, cv j ≠ 0 → t + j.val < 2 * 127 - 1) →
      ∑ j : Fin 127, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 127 1
    0x40080000000000801000004008010020000080100000400801000000000010020000080100000000800002000008000000000000100200400000000000008010020040080100200400801002000008000020000000000200000801002004000000000000000000200400001000000008010020000080100000400801000000008000000040000000200000800002000008010020000080000200000800000004000010020040000100000400801 0x40000000000400000000000000000020040000000000000801000004008000000040080000000400800000000008010000000000100200400801000000008000000040000100200400001000000000000020040080100000400801000000008010000040000100000000800000000008000020000000100200000000000000000000000040080000000000000000000008010000040000000000000801002004000010020040080100000000001
    0x20000080000000400001000004000000020040000100200000001002004008000020000000100000000801000004000000020000000000000000801002004000010000000080000200400001000004008010000000000100000000000002004000000000000000100200000800002004000010020000000100000400801002004000000020000000100000400800000000008000000040080100200400800000000000010020000080100200400001 0x80100000400000000004008000000000000100000400800000004008010020040080100000000801002000008000020000080000000400001002000008000000040000000200400801000004008010000040000000200000000000000000000020000080000000000000000004000000000000000100200000801000000000000000040080000000400800002004000000020040080100200000000002004008010000000080100200400801
    (by decide) (by decide) (by rfl)

private lemma h_128 : ¬ ∃ cv : Fin 128 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 128, cv j ≠ 0 → t + j.val < 2 * 128 - 1) →
      ∑ j : Fin 128, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 128 4
    0xc00300040020008002000000000000040010004000c0000010000000c0040008000000c000000400400080040008000000c00000080020000004000800000080000000000000400400100000004003000c001000800000000040004001000c0030010004000c00100040040000001000400400100000000003000c00000080040010004000c003000c00200000020008000000c003000c0000004003000c0040004000000c002000c00100000010010003000c00000100000010004001000300100010008004000800000080030004000000c001000c0040004001000c002 0x100000010001000800400080020008002000800200080030000003000400300000010004002001000300080030000000000400200040010010001000400400000000008004000c0000004004001000200100010010001000c004000800400040000004002000000300080020010001000000000080030004000000000200000040000003000000300000030008002000800200100030000004000c0020010003000000000100030004003001000000000030010000000800400100020000003000400400080010010000000400100100040010003000400000100040000002
    0x40000003000c000000400400040030004003000c0030010003001000000080010008003001000200080030008003000c00400100020000001000800300080020008002000000100080000010004001000200080020004000000400000000030010003000c004000c00000080020000000000c0040000004000c0020010002000c0030000002000c001000c0020004002000c002001000400000030010002000400400040020010003000c00000040010000000001000200100030008003000c0040008003000800300100030010001000c004000c004000800300080040008002 0x100040020008002000400000080020008001001000300000020008000000c0040000001000c00300000040004003000000300000000004001000c002001000400040030010000000c0040004003000800300000030004004000c0040004002000800100040020010004000c00000080030004000000c0030010001000400200100000010001000000100040020008004000c00400080010004001000800300100010000002000000300080020010000000c000000c0010004003000c003000c001001000200000040004003000400300040040004004000c0010010002
    (by decide) (by decide) (by rfl)

private lemma h_129 : ¬ ∃ cv : Fin 129 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 129, cv j ≠ 0 → t + j.val < 2 * 129 - 1) →
      ∑ j : Fin 129, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 129 1
    0x10020000000000200400001002004008000020040000100200400000000004008000020040000000200000800002000000000000040080100000000000002004008010020040080100200400800002000008000000000080000200400801000000000000000000080100000400000002004008000020040000100200400000002000000010000000080000200000800002004008000020000080000200000001000004008010000040000100200400000 0x10000000000100000000000000000008010000000000000200400001002000000010020000000100200000000002004000000000040080100200400000002000000010000040080100000400000000000008010020040000100200400000002004000010000040000000200000000002000008000000040080000000000000000000000010020000000000000000000002004000010000000000000200400801000004008010020040000000000400000
    0x8000020040080100000400800000004000000020040000100000000000002000008010020040080100200400801002000000000000000000100000000801000004008010000040000000200000800000004008000020040000000200000000002004000000000040080000000400800000004000010020040080000200000000000000000000000000000100000000800000000008000000040000100000000800000000008010000000080000000000801 0x20000000100000400001002000000000020000000100200000800002000000010020000080000200000000002000000010020000000000200000001002000008010000040080000000000000002004000010020040000100000400801000000000010020040000100000000801000000008000020040080100000400000000000000010020040080100200000801000000000000020000080000000000000000000000010000000000000200400001
    (by decide) (by decide) (by rfl)

private lemma h_130 : ¬ ∃ cv : Fin 130 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 130, cv j ≠ 0 → t + j.val < 2 * 130 - 1) →
      ∑ j : Fin 130, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 130 1
    0x10020040080000200400001002000000010000040080000200000000000004008000000040080000200000800002000000000020040080100000000800002000000000020000080100000400801000000008000020000000100000400800002004000000000000000000200400801002000000000000040000100000000001000000008000000040000000000400801002004008010000000000000000000000002004000010020000000100200000801 0x8000020000080100000400001002004008000020000000000000000001002000008000020000000100200000001000000000010000040080100000000000002000000010020000000000200000000002000008000000040080000200400800002000008010000040000000000000800000004008000000000080100000400000000000008000020040080100200000800002000008000020000080100200400800002004008000020000000000000400001
    0x4000010020040080000200400000002000000010020000080000000000001000004008010020040080100200400801000000000000000000080000000400800002004008000020000000100000400000002004000010020000000100000000001002000000000020040000000200400000002000008010020040000100000000000000000000000000000080000000400000000004000000020000080000000400000000004008000000040000000000400800 0x10000000080000200000801000000000010000000080100000400001000000008010000040000100000000001000000008010000000000100000000801000004008000020040000000000000001002000008010020000080000200400800000000008010020000080000000400800000004000010020040080000200000000000000008010020040080100000400800000000000010000040000000000000000000000008000000000000100200000800
    (by decide) (by decide) (by rfl)

private lemma h_131 : ¬ ∃ cv : Fin 131 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 131, cv j ≠ 0 → t + j.val < 2 * 131 - 1) →
      ∑ j : Fin 131, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 131 1
    0x200000000000020008000000000000000800200200080040020020000004000000000800400200000100000040010008000002001001000800000000000080020010008008000000000000800400100100000020000008004000002000800000400000080000020020000008004001001000800200100000000020000000004002002000800400400200000080040020008004004002001000400400100000000040010000008004001000000400200200100040040000010008000001000000800000100080000040020008008002002 0x800400200080080040000010000000000000000000200100000000020000000004000002000000800200200000000040010010008002002000000000000100100000000000000004004002001000400200200000080020010008004002000001000800000200080080040020010004000001000000000400100080000040020000004004000001000400400100000080020020008000002000001000000000200080000040010000000002001000000400200000080080000020000008000001000800400400000080040020000010000000002
    0x800800000200000000040000010000002001000000400200100000080000010010004004001000800000200000100040040010010008000002000800800400100000080040020000004004001001000400000000000000040000000004002001000000400400000100080040020010004002000000800800000000000000020020000004002000000800400200100080080000020010000000000000000400000100000040040000008000002001000000400000200080000040000010004002001000800000200100100040000010008008002002 0x200200100080020020008008004000001000000400200100040020000000008000000000800400400100000040020010008004002000000800400400100100000040010010000000001000000400400200080000020000008004000000000000400200200000080000000010004000000000000400200100000040000020000000004000000800400200100000080040020010008000000001000000400100080000040000010008000002000800400000000000040040020010000002002000800400400100100000020020010000000002
    (by decide) (by decide) (by rfl)

private lemma h_132 : ¬ ∃ cv : Fin 132 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 132, cv j ≠ 0 → t + j.val < 2 * 132 - 1) →
      ∑ j : Fin 132, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 132 4
    0x8003000c003000800000100030000004001000100080000010004000c0010000003000c004000400300100020008003000800300080020000000000000400000010008001000c000000c0040000001000800300040010008003000c00400080040008003000400200000040010003000c003000400000000020008003000000200040040004000000400400080030004000001000000100030010004000c001000c0040010000000c00300040000008001000000300000040010004000c00200080040010001000c003000400200080040000001000400200080010004001000c0040000003 0x4002000000100040030004004000000300080040008003000000100080010004004000c003000000300100000004003000c004001000300000020008003000800100000040008002001000200100030000003000c0010010004000c00200000000010004000c00400080000000001000000300100030000002000c00400100000000004000c0000004000000000400040000004003000c003000c00100040000008004001000100040000004000000c0030004000000400300040020000002000400200000010000001000c004000000000040040000000000000200040020000004000c003
    0x1000c004000000200000000010001000c003000c0010008002000c00400080010000002000800200040000000001000c001000c000000c00000080020010003000400000080010000004000c0040000002000c002000c002000c002001000400080020010000000c003000000100100010000001001000000080000000003001000300040040008001000400300080000010003000800000000030008000000000000100010010002000000300000030004002000000200000020004000000c00100000030010003001000400040040008002000400400100030000004000000200100020008001 0x800000100030000003000c003000c000000400300040030000004000000000040030010000000c004000000200080000008002000000100000030004000001000100040020008001001000300100030008004000c002000000000040000008002000000400080040004001000000200000040010002000800400100000008004001000300100040000003000c0030000003000000200080000008003000800000080010004000000800200000000010003000c00300100040008000000400100040010004004000000300040040008000000c004000c00100040040008004000c001
    (by decide) (by decide) (by rfl)

private lemma h_133 : ¬ ∃ cv : Fin 133 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 133, cv j ≠ 0 → t + j.val < 2 * 133 - 1) →
      ∑ j : Fin 133, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 133 2
    0x2000000800200100000080000010008008002000000800800000100000080040020000000004000000800800000100080080040000008000004001000000800000000000040020020010000000001000800400200000100040000020010008000002000000000000100080000040000008000000000001000000000000100080000000008008002001001000800200200080080000010010004002002000000400400200000080020000000004002001000800000400200000040040020000000002002001000400000000080000020020010004000001 0x1000800000400000000000020000000008002001000000000400200100040040020008008000000000000400000200000000040020000008004002000800800200000080040000020010004000001000800400400100080040020010000008002001001000800400200100080020000000004000000000000000000200000000020000008004004001001000000200000000000020020008004002001000800800400100000000020010008000002002000000800400100100040040000008004004002001000000400200000080020020008004002001
    0x2002000000800000000100000040000008004000001000800400000200000040040010010004002000000800000400100100040040020000008002002001000400000200100080000010010004004001000000000000000100000000010008004000001001000000400200100080040010008000002002000000000000000080080000010008000002001000800400200200000080040000000000000001000000400000100100000020000008004000001000000800200000100000040010008004002000000800400400100000040020020008008000000 0x800800400200080080020020010000004000001000800400100080000000020000000002001001000400000100080040020010008000002001001000400400000100040040000000004000001001000800200000080000020010000000000001000800800000200000000040010000000000001000800400000100000080000000010000002001000800400000200100080040020000000004000001000400200000100000040020000008002001000000000000100100080040000008008002001001000400400000080080040000000008000000
    (by decide) (by decide) (by rfl)

private lemma h_134 : ¬ ∃ cv : Fin 134 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 134, cv j ≠ 0 → t + j.val < 2 * 134 - 1) →
      ∑ j : Fin 134, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 134 2
    0x2000001000400400100000080040020010008002000001000400200200100000040010008004002001001000800400100080000000020008000004002000000400000100100000000000000008004001001000800200200080040040000000004004001000800000400000100000000000000000004000001000000000200000000000000010000002002000000800400100000000040000000008000001000800800200100000000000000000004004001000800000000200100000040010010000004001001000000200000080000040020010008002001 0x2002000000000000100100080000010000000000001000800000400000100000020010000008004002001000000400100100040000010008004000002000800800400100000000000010000000002001000000400400200080080020000010000004002000000800200200080000040020008004000002001000800400100000080020010000000004002000800000200100080080020010010008000002000800000400100080040000000008008004001001000400000200080040000010008004000000000000400400200080040020000010000004001
    0x4002000001000000200000080040020020008004004000000800400400200080000020000010000002001000000400400200000000040010000008000001001000400400000000080040000008004004000000800400200200000040020020010004002000000800800000100080000020000000004002001001000000000100000000020000000000002001001000800400000000080020010010004004001000800000000000080000000010000000004000000000800200100080000020020000000000000001000800400200100000040010000008000001 0x2001000000400200080080040000008004004000000000000200200080040020000008000000001001000000200200000000040020010000004000000000000400200000080020020000000002002000800000200200000080020000000008004001000000000200000100040000020000004002000000000800200100100040020020010008004001001000800000000000000020000008000004000000000800200000080080020020000008002001000000800000200100040000010010000004000000800400000000080080040020000008002001
    (by decide) (by decide) (by rfl)

private lemma h_135 : ¬ ∃ cv : Fin 135 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 135, cv j ≠ 0 → t + j.val < 2 * 135 - 1) →
      ∑ j : Fin 135, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 135 2
    0x4001000000800400100100040020020008008000001001000400200200000040040000010000002000000000400000200080000000020008000000000000800800200200100080040000010004000002000800800000000000000000020008000004000001000000400200000000020000000008000002000800000200000000000020010010008000000000000800000100000000000010000000002001000000400000100080000000010010008000000000800800400100000040040010010004002002000800400000100000040040010000000000002 0x8004001001000000200100080040020010008004002000000800400000000000000020010010000000001000800400400100080040020020010004000001001000000000000000080000000000008002000000000800200000100000040010010000004000000800400000100000080000000000008004000000000800400200000080020000010000004002000000400000000100040020020008008000001000800000400000080000020010010008004000000800000200000100080040010010004004000000000000000100080080000000010000004002
    0x10004002001001000400000100080080020010010004000002001000800200100000080000000000004000001000000400000000100040000000000004000001000000800200200100080020020008004004001001000800400200080000020020000000000001001000400000100000080040000010004004000001000000400000000080040000008008000001001000000400200080000040000000004000000000800400400100100000040020000000004002000000000200200000080020000008000002000000000800200200000040020000010008002001 0x800400400200080000020010008000002002001000800200000100040020010010004000001001000800200000080000040010000000002001001000800000000080000000000000008004002001000400200200000040020000010008002000000000000200200100080040020008000004001001000400400200000080040010010008002001000800400400200100000020010000008002001000000000000100100080000010000004004001001000000200000100040040020000000002002000800400200000100040020010010000004001
    (by decide) (by decide) (by rfl)

private lemma h_136 : ¬ ∃ cv : Fin 136 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 136, cv j ≠ 0 → t + j.val < 2 * 136 - 1) →
      ∑ j : Fin 136, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 136 6
    0x3000500050003000600060002000500030004000100050004000000000000000600030003000300020002000500010000000600030005000200050002000400020002000400010000000300050002000500060002000200030003000400010006000600050000000400000003000200020003000600030000000300060002000000040002000200020004000500040000000100000001000200000005000400050000000000050004000600010000000000050005000000040005000300050004000300060004000500010004000600010003000100060006000400030002000500050002000500040002000200060000000400050003000100040003000200010005000000000004000400030004 0x2000000020004000400010001000200050005000300000003000200010000000600010006000000040006000000020001000100060000000600020004000100000003000400050006000200040002000100060000000500020001000100040004000300060006000300000001000000010006000100050004000400010002000100010000000600000005000400040001000200020003000100030002000000040004000000030005000100020004000600000002000200000002000600030002000300060005000500020002000000040002000000030000000600020002000600010000000200060000000600020005000300000001000500060001000300030003000000040005000000000004
    0x40000000400020001000400030006000300050005000300050006000500000003000300060006000200010005000000020003000600030006000500010002000600040001000600020004000100040005000500060005000600000003000400010004000500000005000300050000000200020001000300040005000200040003000500030003000200020004000200010003000300060001000500060003000300030000000000060002000300000001000200010004000500010003000400040002000100040004000100000004000500040006000400040003000500040002000100020006000000010002000600060005000300030004000300060000000600050004000400030005000100050001 0x300040004000600040001000100060000000000030005000200030005000200010001000100010006000200050000000500050004000100000002000300010004000100040002000600040006000000040004000600040006000600030005000300060006000500030003000100010006000200010002000000060005000200000006000400040002000300040004000000040001000600010006000400040002000400000001000600000005000100030001000000030002000400020005000300060000000200050000000500040006000400010004000500050000000600060001000000050005000300030003000100030006000000000000000300020001000600000000000600060001
    (by decide) (by decide) (by rfl)

private lemma h_137 : ¬ ∃ cv : Fin 137 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 137, cv j ≠ 0 → t + j.val < 2 * 137 - 1) →
      ∑ j : Fin 137, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 137 2
    0x10010008002002001000000200200080080040020000000000000000000800200000000040040000000008004000001000400200100000040020000010008000001001000800400100080000040010008008002002001000800400000100040020010010000002000001000400400200100080020000000008004001001000400200000100000000010000004004002000800800400000100080020000000000000000000800400200000080080020000000004000000001000000000200000040020000000004000001000800400000200080080040010010008002002 0x20010004004002001000400000100000000040020000008002000001000000400100080080000000000000000001000800400000000000000040000000000000000001000400000100100000000020010008004001000800400400100080080020010008000000001000000000000100100080040020008004000002001000800400000100080040000008008002002000800000200000100040040010008004004002001000000000000000080020010008000002000001000800200000100040020020010008000000000800800000000000040000000000000000002
    0x40010008004004001000000400200200080040040010000008004002000800400000200000000000010000004000001000000000400100000000000010000004000002000800800400200080080020010010004004002001000800200000080080000000000004004001000000400000200100000040010010000004000001000000000200100000020020000004004000001000800200000100000000010000000002001001000400400000100080000000010008000000000800800000200080000020000008000000002000800800000100080000040020008004000000 0x2001001000800200000080040020000008008004002000800000400100080040040010000004004002000800000200000100040000000008004004002000000000200000000000000020010008004001000800800000100080000040020008000000000000800800400200100080020000010004004001001000800000200100040040020008004002001001000800400000080040000020008004000000000000400400200000040000010010004004000000800000400100100080000000008008002001000800000400100080040040000010004000000
    (by decide) (by decide) (by rfl)

private lemma h_138 : ¬ ∃ cv : Fin 138 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 138, cv j ≠ 0 → t + j.val < 2 * 138 - 1) →
      ∑ j : Fin 138, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 138 1
    0x80000200400800002000000010000040000100000000800002004008000000040080000000400001000004000000020000080100200400801000004000010000040080100000400800002000000000000000000000200400800002000008010020000080100000000800002000008000000000000100000400000000000008000000040080100200400801002004000000020000080000000000000000000000000000000000000200400000002000000010000000000100200400001 0x80100200000001002004008000020000080100000400001002000000010000040080100000400000000004008000020040000000000400001002000008010020040080100200400000000000000010000000080000000400800002004008010000000000100000000000000000000010020000000100000400800002004008000020040080100200400801002004008000020040000100000400801000004000010020040000000000000000000000000010020040000100200400801
    0x40080000200400800002000000000000040000100200400800000004008010000040080100200400000000000000010000000080100000000800000000000010000000000100000400000002000008010020040080100200400800002004000000020040080100200400800002000000010000000080000200400000000000008010000040000100200000001002004008010000000000100200000800000004000000020000080100000000001000004000000000000000100200400001 0x40000000200400800002004000010020040080000200000000002004008000020040080000000000801002000000000000000000000200000000002000000000000000080100200000800002004008010020000000100200400800000004000010020000080000200000801000000008000020040080000200400801000000008000000040080000200000000002000008010000000000000200000001002004008000020040000100200400801
    (by decide) (by decide) (by rfl)

private lemma h_139 : ¬ ∃ cv : Fin 139 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 139, cv j ≠ 0 → t + j.val < 2 * 139 - 1) →
      ∑ j : Fin 139, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 139 2
    0x80020010010004002000001000400400100080040000000000000000001001000000000200080000000010008000002002001000800000200100000020010000008002001000800800400000080080040010010004002001000800000200200100080020000010000002002000800400200100100000000010008008002002001000000200000000080000020008004004001000800000200100100000000000000000004002001000000400100100000000020000000002000000000400000200100000000020000008004002000000400400100080080020010010004000000 0x40020020008004002002000000800000000080040000010010000002000000800800400100000000000000000008004002000000000000000080000000000000000002002000000800200000000040020010008008004002000800800400100100080040000000008000000000000800200100080040040020000004002001000800000200100080000040010010004004000001000000200200080080040020008004002000000000000000100100080040000010000002001001000000200200100040020010000000004001000000000000200000000000000000004000000
    0x80080000020010008000000000800800400200080000020000008004004002001000400200000080080040020010000004002000800400400100080040020010008000000001001000800400000000040020010008004002002000000400200000000080040020000000002001000000400400100100080040000000004002000000000000400200080040020000010000004001001000400000200080080020000010008002000000000800400200000000040010008004004000001000400200200000080000000008008000000001000000200000080080040020008000000002 0x40010010008004002001000400000000100080000000000004000002000000400400100080040000020008004000002000800400200200000080020020008004000002001000400200000100040000020010000004000001000800400200080040020020008000000002000800400400100000040040020000000000002000800800000100100080020000010008002001001000400000100000040040010010000002000000000400000200100080000010010004000002001000800400000000080040020000004004001000800400400200100040020020000000004002
    (by decide) (by decide) (by rfl)

private lemma h_140 : ¬ ∃ cv : Fin 140 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 140, cv j ≠ 0 → t + j.val < 2 * 140 - 1) →
      ∑ j : Fin 140, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 140 1
    0x20040000100000400000002004000010000000000100000400001002004008000020040080000200000001000000008010020040000000200400801000004000000020040000000200400800002000008010020040000000000400000000000008000000000080100000400000000000000010000040080100200400000002000008000020000080000000400800002004000010020000000100200000800000004000000020000000000000000801000000000000000040080000200000001 0x20040080000000400801002000008000020000000100200000000002000000000000000080100200000001000004000010020040080100000400001000004008010020040080100200000000002004000000020000080000000000001000000008010020040000100200400800000000008010020040080100000000000002000000010000000000100000000000002000000010000000080100000400001002004000000000000000000200000001002000000010020000080000000000801
    0x10020000080100200000800000000000010000040080100200000001002004000010020040080100000000000000004000000020040000000200000000000004000000000040000100000000800002004008010020040080100200000801000000008010020040080100200000800000004000000020000080100000000000002004000010000040080000000400801002004000000000040080000200000001000000008000020040000000000400001000000000000000040080100000400000 0x10000000080100200000801000004008010020000080000000000801002000008010020000000000200400800000000000000000000080000000000800000000000000020040080000200000801002004008000000040080100200000001000004008000020000080000200400000002000008010020000080100200400000002000000010020000080000000000800002004000000000000080000000400801002000008010000040080100200400000
    (by decide) (by decide) (by rfl)

private lemma h_141 : ¬ ∃ cv : Fin 141 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 141, cv j ≠ 0 → t + j.val < 2 * 141 - 1) →
      ∑ j : Fin 141, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 141 1
    0x10020000080000200000001002000008000000000080000200000801002004000010020040000100000000800000004008010020000000100200400800002000000010020000000100200400001000004008010020000000000200000000000004000000000040080000200000000000000008000020040080100200000001000004000010000040000000200400001002000008010000000080100000400000002000000010000000000000000400800000000000000020040000100000000800 0x10020040000000200400801000004000010000000080100000000001000000000000000040080100000000800002000008010020040080000200000800002004008010020040080100000000001002000000010000040000000000000800000004008010020000080100200400000000004008010020040080000000000001000000008000000000080000000000001000000008000000040080000200000801002000000000000000000100000000801000000008010000040000000000400800
    0x8010020000080000000000000002004008010020040080000000400800000004000010000000000000200000001002000008000000040000100200400801002004000000000040080000200000801000004000000000000080100000000800000004000010020040000000000000000002000000000000000000100200400001000000000000000040080000200000001000004000010000040000000200000000000000000010000000000000200000001000000000000020000000000000000001 0x20040080000000400801002000000000020040080000200400800000004008010000040080100200400800000000008000020040080000200000001000004008010020000080100200400000002004000010000040080100000400800002004008010000000080000200400000002004008000020000080000200000001002004008000000040080000200000001002000008000000040080100000000000000004000000000040000000000400800002004008010000040000100200000801
    (by decide) (by decide) (by rfl)

private lemma h_142 : ¬ ∃ cv : Fin 142 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 142, cv j ≠ 0 → t + j.val < 2 * 142 - 1) →
      ∑ j : Fin 142, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 142 1
    0x80040000000000008004001000000000400000080000020010000004004001000000400200200000000040010008004000001000800000200200100040000010008008002001001000400400000100000040020010000000002000000800400000100040000010000008002002000000000400200000040040020000008000001001000800000100000040000020000008004002000800400200200080000040010000008000001000000400000000080040020020010000000001000000400000200100000000010010000000002001000400000000000040040000000008000000 0x200100080080000000008008002001000000400000200080080000020000000004000000000400200100000080000000010008002001000800000000200080080020020010008002002000800000000200080000020020008004002001000000400000000080080000000000008000002000000800200000080080020010008000002000000800800400100100080000010008000004002001000800400000080080000010008000000001000800400200100000000040020008004004000000800800200000000080000000000004002001000800800400100080080020000010008000000
    0x800200000080080000010000008000002000800000000100100000000020000008000002000000000400000080000000000008004002002000000400000000100000000010000000002001001000000400200080040020010010004002002001000800000200000080000000000004002001001000000200000080080000020008008004000001000800000100080080020020008000002001001000800000100000040040010000004000000001000400200200100000020000000008002002001000400400100100000000000008004004002001000000200200080080020000000000004002 0x200080000020000008008004000001000800400100100000040020000008004000000800800000200000000020020008004000002000000800400200000080040000008008000002000000400000000000040020020000004000000000000000000000080000000020008008002000000800800200100100040000000000004004001000000800200000000040040010000000000002000000400000200080080000010008008000000001000000000200080080040020010004000001001000400200100100000020000010008000000000000000400000080080000010010008002002
    (by decide) (by decide) (by rfl)

private lemma h_143 : ¬ ∃ cv : Fin 143 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 143, cv j ≠ 0 → t + j.val < 2 * 143 - 1) →
      ∑ j : Fin 143, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 143 4
    0x20008002000800300080030004000000c001001000100080010000000000400200040020000002000800300100030004000001000100040040000000000c000000c0040008004000400400000010008001000c002000c002000c002000c0010000003001000000100040008001000c0040004004000c000000c002001000400100000000001000c001000400000000030000001000c0010008000000c0020004003000000100000010004000000800300000010008002000400300080010004001000800000000000010000000c00100100040008000000c0000010001000000200080040008002000c00100080010004001000c0020010000 0x1000c00300040010010000000c0000004004001000400000030004002001000300040020000000000800000100010010000000000100040020004000000800300040020010004000800000080000000003000c004000c000000c001000400100040020004004000c00400040010000003000c002000400100100010010003000800200100040000004001000100080000010003000800400100010000000000000100040040004004000800400040020000000000800200000040004002000400200040020000004000c0000004003000c001000800400080040000003000c0030010000000400100040010004002000c00300000010010000
    0x4002000c00200100030008003000c00200000030010000000c0040004000000000300080040010000000c000000000400080030010003000400300100020004002001000100000030010000000c000000400400100040008000000c003000800000040020010004000000200040010004004000c00400100040000002000400200080000008001000c0010010001000800100000020000002000c004000c0020000001000400200080040008003000c0040004000000800000040000000002000c0010000001000400000000020010000000000200040020008004001000300100010008001000000300080030004003000400000100000008004 0x40030008004000000300000020004004000c00200040000008003000c00000080010010004000c000000c0040008000000c004001000100080020008004000000200040030000003000c000000000100000030000003000c00100040030010001000c0000008000000c00400080040004002000000100000010000004001000300080000000000000c0040010001000c00300000040008002000800400100000010000000800300000010010003000c0010008004001000100100030004004000800400100040000002000800100100020004000000c0040010004000c003000c003000c00000080020010002000c000000c0020004004
    (by decide) (by decide) (by rfl)

private lemma h_144 : ¬ ∃ cv : Fin 144 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 144, cv j ≠ 0 → t + j.val < 2 * 144 - 1) →
      ∑ j : Fin 144, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 144 1
    0x2004008000020040080000200400001002004008000020000080100200000000002000008010020000000100200000800000004008000020000080000200000801000000000000020000000000000000000002000000000000040080100000000000000004008000020000000000000000001002004008010020040000100000400801002000008000000000000000000400000002004000000020040080000200400000002000000010000000080100200000001000004008000000000000100000000001 0x2004008000020000000100200400001000000000010000040080000000400800000004000000020040080000200000801002004000010020000080100200400800002000000000000000080100000000000000004008010000040080000000400001000000008000020040000000200400801000000000010020000080000000000000002004008010000040080000000000000002000000010000000080000200400000000004000000020040000100200400801000004000010000040080000200000801
    0x1002004000010000000000000000400801002004008010000000080100000000800002000000000000040000000200400001000000008000020040080100200400800000000008010000040000100200000800000000000010020000000100000000800002004008000000000000000000400000000000000000020040080000200000000000000008010000040000000200000800002000008000000040000000000000000002000000000000040000000200000000000004000000000000000000200000000 0x4008010000000080100200400000000004008010000040080100000000801002000008010020040080100000000001000004008010000040000000200000801002004000010020040080000000400800002000008010020000080100000400801002000000010000040080000000400801000004000010000040000000200400801000000008010000040000000200400001000000008010020000000000000000800000000008000000000080100000400801002000008000020040000100200000000
    (by decide) (by decide) (by rfl)

private lemma h_145 : ¬ ∃ cv : Fin 145 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 145, cv j ≠ 0 → t + j.val < 2 * 145 - 1) →
      ∑ j : Fin 145, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 145 1
    0x2004008000000000080100000000001002004000000020040080100200000801000004000000020040080000000000801002000000010000000000000000000801000000008000020040000100200000801002000000010000000000000000000800000004000010020000000000000400800000000000000020000000100000000000002004000010000040000000000400801002004008010000040080100000400001000000008010000000000000000000801002004008000000000080100200000801 0x1000004000000020000000100200000801000004000000020040000100200000001000004008000020040000000200400001000000000010020000000000200000000000004000010020000080100000400800000000008000000000000100200000000002004008000000000080100000400800000004008010020000080000200400800000000008000020040080000200400000002000000000020040080100000400800002004008010000040000100000400800000004000010000040080000000400001
    0x800002000000010020040080000000400001002004008010020040080000200400801000000008010000040000000200400001000000000010020000080000200000001000004000010000040080000200400800002000008000020040000000000400801000004000000020000000000200400001002004008000020040080000200400801002004008010020040000100200000801000000008000000000080000200400001000000000010020040080000000000001002000008000000000000000200000001 0x4008010020040000100200000001002000000000020040080100000000800002000000000020040080100200000000000004000000000040080000000000800002004008000000000000100200000801002000008010020000080100200400001002000000010000040080000000400800002004008000000040080100000000001002000008000020000080100000400801002004000010020000080000200000800000000008000020000000000000400801002000008000000000000000000000801
    (by decide) (by decide) (by rfl)

private lemma h_146 : ¬ ∃ cv : Fin 146 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 146, cv j ≠ 0 → t + j.val < 2 * 146 - 1) →
      ∑ j : Fin 146, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 146 1
    0x2001000800000200100000080000020000004000002000000400400200000040000000008008004002001000800000000100040020010008000004002001000000000200000040040010008000000002001000400400100080000040000010000000001001000000200100080000020020000004000000001000000200200080040000000008000000002000000000000000080040020020008000002000000800400000200100040020000000008002002000800000200000100040000020008008004001000000400000200000000000010000008004001000800400000100100000000020008000000001 0x2002001000800200200000080000000010008004001000000400000000100040020020010004002001000800400200200100080040010010008004000000000000200000000080000010008000004002001000400000100000040000010008008002000000000000400100100080000000010000004000001000800200100100000040000000004002000000000800400000080040040000008008000002000800000200200080000020000008000004000001000000000100100040000000000000000002000000800400100000080020020000000000002000800000000200000080040010010000002001
    0x8004001000800400200200000080020000008004002000000800400200000000080020010008004000000000000800200200100040040020000004002000001000800000200100080040010008008000001000800800200000080040000000008000002000000000400200000080080020010010004004001000000400400200100040040020008000000002000800400200000100080000010010004000002000000800000200100000020020010008004001001000800200100000000020000000008002000000000400000100100040040010000004000000001000800400100100040040010008000000001 0x1000000400200000080020020008000002000000800800400000100000020020000008000002000800800400100080040020020008004002000001000000400100100080040010000004004000000800800000100100040040000008004002000000000400400000000080020010000000004001000000400000000080040000010010004000002000800400200000000040000000010004002001000800000200200080080020020010008002001000000800000100000040020010008008000000001000000000100100000000010010004000001000800000400000000080000000010000002001
    (by decide) (by decide) (by rfl)

private lemma h_147 : ¬ ∃ cv : Fin 147 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 147, cv j ≠ 0 → t + j.val < 2 * 147 - 1) →
      ∑ j : Fin 147, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 147 1
    0x801002000000000020040000000000400801000000008010020040080000200400001000000008010020000000000200400800000004000000000000000000200400000002000008010000040080000200400800000004000000000000000000200000001000004008000000000000100200000000000000008000000040000000000000801000004000010000000000100200400801002004000010020040000100000400000002004000000000000000000200400801002000000000020040080000200400000 0x400001000000008000000040080000200400001000000008010000040080000000400001002000008010000000080100000400000000004008000000000080000000000001000004008000020040000100200000000002000000000000040080000000000801002000000000020040000100200000001002004008000020000080100200000000002000008010020000080100000000800000000008010020040000100200000801002004000010000040000100200000001000004000010020000000100000400000
    0x200000801000004000010020040000000000400001002000008000020000080100000000001000000000000000000000100000000000002004000010020000080000000000000000000008000020040000100000400800000000000000000000000100200000801002004000000020000080100200400001002000008000000000000000200400800002000000000020000080000000400000002000000010000000080000200000801000000008000020000000000000000800002000008000000040080000200000001 0x800000000008000020040000000200000801002004008000020000080000000000001002000000000020000080100000400800000000008010000000000100000000801000004008000020000080100000400000002000000000020040000100200400801000004008010020040000000000000001000000000010000000080100000400000002004000010020040080000200000800002004008010020000080100000000801002000008010020040080000000400000000004008010020000080000000000801
    (by decide) (by decide) (by rfl)

private lemma h_148 : ¬ ∃ cv : Fin 148 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 148, cv j ≠ 0 → t + j.val < 2 * 148 - 1) →
      ∑ j : Fin 148, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 148 1
    0x200400000000004000000000040000000200000801002004000010000040080000200000801000004008010000000000000200400000000004000010020000080100200000001000004000000000000000000200000800002000000000000000000000200000001000000000000020000000000200400001002004008000020000000000200000000000000008000020000000100200000801000000008000020000000000000000800002000008000020000000100200400001002000008010020000080100000000001 0x200000000000004008000000000000100000000001002000000000000040080000200000800002004008000020040000100200400800002004008010000040000100000000001002000008010000000000000000400001002000000000000000000100200000000000004008000000040080100000000800002004000000000040000000000400001002000008000020000000000200400800002000000000000000000000000400000000000000010000040000100000400800002004000000020000000000200000801
    0x100000400800002000008010020000000000200000801000004000010000040080000000000800000000000000000000080000000000001002000008010000040000000000000000000004000010020000080000200400000000000000000000000080100000400801002000000010000040080100200000801000004000000000000000100200400001000000000010000040000000200000001000000008000000040000100000400800000004000010000000000000000400001000004000000020040000100000000800 0x400000000004000010020000000100000400801002004000010000040000000000000801000000000010000040080000200400000000004008000000000080000000400800002004000010000040080000200000001000000000010020000080100200400800002004008010020000000000000000800000000008000000040080000200000001002000008010020040000100000400001002004008010000040080000000400801000004008010020040000000200000000002004008010000040000000000400800
    (by decide) (by decide) (by rfl)

private lemma h_149 : ¬ ∃ cv : Fin 149 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 149, cv j ≠ 0 → t + j.val < 2 * 149 - 1) →
      ∑ j : Fin 149, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 149 1
    0x100200000000002000000000020000000100000400801002000008000020040000100000400800002004008000000000000100200000000002000008010000040080100000000800002000000000000000000100000400001000000000000000000000100000000800000000000010000000000100200000801002004000010000000000100000000000000004000010000000080100000400800000004000010000000000000000400001000004000010000000080100200000801000004008010000040080000000000800 0x100000000000002004000000000000080000000000801000000000000020040000100000400001002004000010020000080100200400001002004008000020000080000000000801000004008000000000000000200000801000000000000000000080100000000000002004000000020040080000000400001002000000000020000000000200000801000004000010000000000100200400001000000000000000000000000200000000000000008000020000080000200400001002000000010000000000100000400800
    0x80000000000001000000008010000040000100200400001000004008010020000080000200400801000004008010000040000000200400801000000008010000000080100200000001002004008010000040000100000000800002000000000000040080000000400800000000008000000040080100200000801000004008000020000080100000000800000000000000000000000000200000001000004008000000000080000200400800000000000000020000000100000400801000000008000000000000100000400001 0x2004000010000000080100200400800000000008000020040080000200400000002004000000000000000000000400800000000008010000000000100200400000000000000010020040000100000400801002000008010000040080000000400001002000000010000040080100000400800002000000000020000000100000400800002004000010000000080000000400001000004008000020040000000200000800002004008000020040000000000400801000000008000000000000000000400801
    (by decide) (by decide) (by rfl)

private lemma h_150 : ¬ ∃ cv : Fin 150 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 150, cv j ≠ 0 → t + j.val < 2 * 150 - 1) →
      ∑ j : Fin 150, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 150 1
    0x100000000000000000008000000040080100000000800000000008000000000000000000000800002000008010000040080100200400800000004000010020040000100200400000002004008010000040080100200000000002000000000000040000000000000800000000000000000040000000200400000002004000000020000000100000000800002000008000000040080000000400001002004000000000000080000000400000002000008000020040080000000000001002004000000020040000100000000001 0x80000000000001000004000010000040080100200000000000000008010000040000000000400801000004008010000040080100200400001002004008000000040000100200000800002004000010020040000000000000001002000008010000000000000000400000000000000000020000080100200400001002000000010020000000000000000000000004008010000000000100200400801000004008000020040000100200000800002000008010020000000100200400000000000000000000000080000200000801
    0x40000000000000800000004008000020000080100200000800002004008010000040000100200400800002004008000020000000100200400800000004008000000040080100000000801002004008000020000080000000400001000000000000020040000000200400000000004000000020040080100000400800002004000010000040080000000400000000000000000000000000100000000800002004000000000040000100200400000000000000010000000080000200400800000004000000000000080000200000800 0x1002000008000000040080100200400000000004000010020040000100200000001002000000000000000000000200400000000004008000000000080100200000000000000008010020000080000200400801000004008000020040000000200000801000000008000020040080000200400001000000000010000000080000200400001002000008000000040000000200000800002004000010020000000100000400001002004000010020000000000200400800000004000000000000000000200400800
    (by decide) (by decide) (by rfl)

private lemma h_151 : ¬ ∃ cv : Fin 151 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 151, cv j ≠ 0 → t + j.val < 2 * 151 - 1) →
      ∑ j : Fin 151, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 151 2
    0x40020000000004000000000000000400200000080040010010008002002001000000200200100080020000008008004000001000000200200080040000020000000002000000800000400100080000000000000004002000000000800400000080000020010000008000000001000800400000000080040000010008000001001000000400200100000020020010004002000001000400400000000080040010000000002001000800800000000000080020010000000004002000800800400200080000040010000004004000000800400200100100080020020000008002000000800000200100000000040020008004000001 0x80040020010000004001001000000200200100040000000008008000001001000400400100100040000020008000002002000000800400100000040020000000008002000001000400200200000080000010000008002001000000800400200080000020020000008004001000000000400000000080000000008008002002000000400000100100000040020008008002001000000000200200080040040020008004002000000800000000100100000020020008004002002000000800400000100080000010008004004000000800400400200000080000020008008004001000800400200000080080040010000004002001
    0x100040040020008004002001001000000400200000080040010000000002000001000400400200100040040020008000002001000000400400200080040020000010008004002000000800000100000000020020000000002002001000000400200080000020020010000004000000000800200100080000020020000004004000000000400200000100080020020010004002001001000800000200100040020020010000004002000800000000100080040040020008004004002000800400400200100080040000010000002000000000400400200000040020000000000000000000000400400200000040040000008000002002 0x20010010008004002001000800000000100040040010000000000000000800000000000080080020000000004002002001000800200000100040020010010008004001000800400400100000040020000000004000001000000800000200080000020020010004004001000800000200000080080040020008004000000000000800400200080080040010008004004002000000400400000100000040020010004002002000800000000000100080000010008008002000000800800200200080080020000000004000002000800400000000080000020000000000002001001000000200200100000000010000004000002
    (by decide) (by decide) (by rfl)

private lemma h_152 : ¬ ∃ cv : Fin 152 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 152, cv j ≠ 0 → t + j.val < 2 * 152 - 1) →
      ∑ j : Fin 152, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 152 1
    0x100000000800002004000010000000000000000000000000004000010000040000100000400800002000000000000000000100200000001000004000000020040000100200400000002004000000000000080100200400801002000000010020000000000000400800000004000010020000000000200000001000000008010020000080100200400000000000008010020040080000000000000000000000000020040080000200000800000000000000000040000000200000000002000008010020000080100200400801 0x20000080000000400001002000008000020040080000000400000002000008010020000000000000000801000000008000020000000000000400800000000000010000000000000200000001002000000010000040080000200000000000000000010020040000100200400801000000000000020000080000000400800002004008000020000080000200400000000000000010000000080000200000000000000000000000000080000000400001002000000000000040080000000000800000004000000020000000000200000001
    0x10000040000100200000801002004008000000000080000000000801000000000000000000080000000400801002004008010020000000100200000001002000008000000040080000000000000002000008010000040000000200000001002000008010020000080100200400801000004008010000040080000000000001000004000000000040080000000400800002000008000000000080100200400000000000000010000000000000200000000002004008010000040080100000400800002000000000000040000100000000801 0x80000000400800000004008000020040080100000400001000000000010020040080100200000000002004008010000040000000000000000000000000000020000000000000000800000000000000020040000100000000801000004008000020040080000000000801002000000010020040080000000400000002004000000000000000100200000801000004000000000040080100200400800002004000010000000000100200000000000000000000000000080000200000801000004000000000000000100200400001
    (by decide) (by decide) (by rfl)

private lemma h_153 : ¬ ∃ cv : Fin 153 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 153, cv j ≠ 0 → t + j.val < 2 * 153 - 1) →
      ∑ j : Fin 153, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 153 1
    0x10000040080100200400800000004000000000000080000000000801002000008000020000000000200000800002004008010020000080000200000801000000008010020040000100200000001000000008010000000080100000400800002000000000020000080100000000801002004000000000040080100000000801000000008010000000000100200400800002004000010020040080100200400000000000000000020040000100200400000002004008010020040080000000400801002004008010000000080000200400001 0x10000040080000200400001000000008010000000080100200400000000004008000020040080100200400800002000008000000040000000200400000000000008000020000000100000000001000000008000000000000000000000801000004000010000040000100200400001002000000000020000080000200000001000000000010000040000000000000801000004008000000000080000200400800002004000010000040000100000000801000000000000020040080000200400801002004000010000000000000200400801
    0x8000020000080100000400801002004000000000040000000000400800000000000000000040000000200400801002004008010000000080100000000801000004000000020040000000000000001000004008000020000000100000000801000004008010000040080100200400800002004008000020040000000000000800002000000000020040000000200400001000004000000000040080100200000000000000008000000000000100000000001002004008000020040080000200400001000000000000020000080000000400800 0x40000000200400000002004000010020040080000200000800000000008010020040080100000000001002004008000020000000000000000000000000000010000000000000000400000000000000010020000080000000400800002004000010020040000000000400801000000008010020040000000200000001002000000000000000080100000400800002000000000020040080100200400001002000008000000000080100000000000000000000000000040000100000400800002000000000000000080100200000800
    (by decide) (by decide) (by rfl)

private lemma h_154 : ¬ ∃ cv : Fin 154 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 154, cv j ≠ 0 → t + j.val < 2 * 154 - 1) →
      ∑ j : Fin 154, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 154 2
    0x100100080040010000008002000000000800200100000000020020010004000001001000400000000000080020000010000004002001000000000200080000040020008004002001000000000200200000040040020010000002002000800800200000100080020020010004002000001000400000000000040000000000008004002001000000400200000080040020010004000000000800400000000000000020010008008002000001000800400000000080020010010000000002000800400400000100080020000000008000000001000800200000080080020010008008000002001000400000200100040020010008004002002 0x400100100080020000008000000000001000400200100100080040020000004002001000800800400100100040020000010000002002001000400200000080080040000008008004002001000000000100080040040000008000000002001000000200100000000020010008004002000000000800200000000080040000008000000001000800800200200100080020010010008000001000800400000200100080000020000004004002000000000200000100040020010008000004000000800400200000080080040000000008004000001000400200200000000000020000000002002000800400400200100000020020008008000002
    0x800400000080080000010008000004001000000000000200080000000020008008000002000000800400200000000040020008008002001000000400000000080040000010010000004001000800800000200100080040010008008002001000000000000200100040020020008004004002000800000400200080040040010008004002001001000000400000100040040010000000004000000000400000200100000040020000004004002001000800200200080000000000008004002001001000400200100080040000010010008000001001000400200100100000020020000008004001001000000200200100000020010010000004001 0x100000040000010008008002001000800800000200100080020000008000004002001000800000100000080020020000004000000000800800200000080000040020008004004002001000800000200000000020000010004002002000800400000100100040040020000004004000001000800000100100000040000010008000002001000800000200000080000010010008002002001000400400000080000000010000004004001000800800000100100000000020010000004002000000800400000000000020000008000002000001000800200100100000000000008004002001001000800200200100040020000000008000001
    (by decide) (by decide) (by rfl)

private lemma h_155 : ¬ ∃ cv : Fin 155 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 155, cv j ≠ 0 → t + j.val < 2 * 155 - 1) →
      ∑ j : Fin 155, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 155 1
    0x4008000000000080100000000000002000000000020040080000200000801000000000000020040080000200400800002004008000000000080100000400000002000000000000040080100200400000002000000010000040080100200400801002004000010000000000000000000800000000008010000040080100200400001000004008010020000080000200000000002004008000000040080100000400000000000000010020000080100200400800002004008000020000000100000400001000000008010000000080100200400801 0x4000000020000000100000400001000000008000000000080000000400801002004008000020040080100000400001002004000010020040080100200400000002000000010020040000100000000001002000008010020000080000200000000002004000010020040080000200400000002000000010020040000000000400000002004000000000040080100200000000000004008000000040080000200000000000000008000000000080000200400801000000008010000000000000000400800000000000010000000000000200000001
    0x2000000010000000000100000400800002000000010000040080100200400001002000008010020040080100200000800002004000000000040000100000400001000004000000000000000100200400001002004008010020040080000200000000000000008000000000080100000400800002000000010020000080100200000801002000000000020040080000000400800002000000000000040080000000400000002000008000020000000000200000800002000008000020000080100200400800002004000010000000000100000000801 0x100000000800002000000010000040080100200400800002000008000020040000000200000000002004008000020040000000200400000000004008010020000000000000400001000004000010000000080100200400800002004008010020000000000000400800000004000000000040000000000400800002000000010020000080000200400801002004000010000000080000000400001002004008010020000080000000000801000000000010020040080000000000801000004000010020040000100200400001
    (by decide) (by decide) (by rfl)

private lemma h_156 : ¬ ∃ cv : Fin 156 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 156, cv j ≠ 0 → t + j.val < 2 * 156 - 1) →
      ∑ j : Fin 156, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 156 1
    0x4000010000040080100000400801002000000000020000080000200000801002000008000000000080000000400801000000000000000000080100200400000000004000000020040080000000400000002004000010000000000100000400801002000000000000000080100000000800002004008010000040000000000000001000004008010020000080100000400801000004000000020000000000200400000002000000010020040080100000400801000004008010020000000100000400000002000008010000040080000200400001 0x2000000010000000080100200000000002004000010000000080100000000001000004008010000000080000000000801000004000010000000080100000400001000004000000000000080000000400800000000008000000040080000200400801000004000000000040000100200400801000004008010020040000000200400801000000000010000040000100200400801000000000010020040080100000400001002000008010020040080100200400001000004008010020040080000200400801000004008010020040000000200400801
    0x1000000008000000000080000200400001000000008000020040080100200000801000004008010020040080100000400001002000000000020000080000200000800002000000000000000080100200000801002004008010020040000100000000000000004000000000040080000200400001000000008010000040080100000400801000000000010020040000000200400001000000000000020040000000200000001000004000010000000000100000400001000004000010000040080100200400001002000008000000000080000000400800 0x80000000400001000000008000020040080100200400001000004000010020000000100000000001002004000010020000000100200000000002004008010000000000000200000800002000008000000040080100200400001002004008010000000000000200400000002000000000020000000000200400001000000008010000040000100200400801002000008000000040000000200000801002004008010000040000000000400800000000008010020040000000000400800002000008010020000080100200000800
    (by decide) (by decide) (by rfl)

private lemma h_157 : ¬ ∃ cv : Fin 157 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 157, cv j ≠ 0 → t + j.val < 2 * 157 - 1) →
      ∑ j : Fin 157, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 157 1
    0x40010004001000400040000004001000000400100030004003000c0040010000000c0020010002000400200040040004003000c0030004004000c003000400200100000010003000c003000c004000c00200100030010003000400100100000004001001000200080020010001000000000100030008001000c000000c002000c00200080010010000000c002000800100040010010001000c003000400100100040008002000000300080010010003000c0030000000000800300080020000003000800300100040000003000c003000c0040004002001000100000000008002000c000001000400040020004002000400100000040008002001000300000020008001000c001000c00300000020000002 0x3000c004000000100040010000002000800400100010004003000c00400000040008004001000300100000010003000c00100100000000000000c00300040000008002000c00400000010008001000800400100030004003000c000000c00400040030008003000c004000000400000010004000000800400000020008004000c00100080040008001001000000100030010001000c002000400000080030008004000800100000000000001000000200000040010003000c0040008003000c00000080000010000000c004000c004001000100080020010000000400200100030008002000c00100000030004002000c0030010000000c0020000002001000100040020010003000c00000100020008002
    0xc00200040040000004000c0020008003000400100100020004000000c001000400200100000010002000400000040010010001000c00400040010004000000800100040030008004000c0000010001000c0020004004000800000100010004001000c004000400400100030000004001000200040030010004000c001000400400000010010002000800400000020004002000800100040020008001000c002000c00000040000000002000c00200040020010001000800400040010008001000c00400040040010001000c001001000000100020008000000800300000030000000001000000100030000003000c001000c003000000400040040000003000c0000010004000c002000400100080030008002 0x1000300100010004002000000300080040000004000c0040004002000000000100030008004001000300000030008004000c004000c0000004001000000000080010000003001000300100020008004000400100100000004001000400300040000008003000c0040004000000c00200040040004001001000300080010008003000c002000800300100010000002000400400080010008004001000200080030004000001000000080020008002000400400000020004001000000200000000004000000c00200040040004004000800100000030010000000000200000000004001000c0030004003000400300000010010000000400000080010000004000c0040008000000800200080000010002
    (by decide) (by decide) (by rfl)

private lemma h_158 : ¬ ∃ cv : Fin 158 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 158, cv j ≠ 0 → t + j.val < 2 * 158 - 1) →
      ∑ j : Fin 158, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 158 1
    0x8000020000000000000400000002000000000020040080100200400800000004000010000040000000200400800002000000000000040080000000400801002004008010000040000000200400000000004008000020000000100200000001002004000000020000000100000400000000000000010000000080100000000801002000000000020000080000000400801000004008000000040080100000400801002000008010000000080100200400801002004000000020000080100200000801002004000000020040080100200400801 0x800002004000010020040080100200400800002000008010000000000000200000001002004008000000000080100200400801002004000000000040080100200000000002000008010020000080100000400000000000000010020000080000200400801002000008000000000080000200400800000000000000000040080100200400800000004008010000040080100200400000002004000000000040080000200000000002000008010000040000000200400800002000008010020000000100000400000000000008010000040000000200000001
    0x400001002004008010020040080000200400800000000000010020000080100200400001000000008000000000000000000400000002000008000000000080100200400000002004000000000000080100000000000002004000010020000000000000400800002004000010020040080000200000801000000000010020040080000200000800000000000010000040000000200400800000004008010000040080000000000000002000000000020000080100000400801000004008010000000000100200400801002000000010020040000100000000801 0x2000000010020000000000200000001000004000000000000080100200000001000004000000020040080100000400001002004008000020040000000200400800000004008010000000000000000400800000000000010020040080000000400001000004008010000040080000000000001002004000010000040080100000400800002004008010000040080100200400800000000008000020000000100000000001002000000010020000080000000000801002000008010000000080100000000801000000008000020000000100200400001
    (by decide) (by decide) (by rfl)

private lemma h_159 : ¬ ∃ cv : Fin 159 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 159, cv j ≠ 0 → t + j.val < 2 * 159 - 1) →
      ∑ j : Fin 159, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 159 2
    0x4002001000000200000100040040000008000002000000000400000200100040000000010000002002000800400200100000000000000000008000000000800400400100000080040010008008004002000800000400200000040040010000004002001001000800200000080080020020010000000000000000800400100100040000020010004002000000800000000100000040000020000008004002001000800400200080000000010008000000002000000000000200000000000020010004004002000800400400100100080000000008004000001000800000000000100040020020008000002000000000400000200000080000020010004002001 0x4004000000800800400100080000000020010004004000001000000000100000040020000000004000000000800000200100100040020020008008004002000000400200000080040000010000000000001000000400000000100080020010008008000000000800400400000000000040020010008004000001000000000200080080040010000008000002000000400400100080080000010000008004001000000800400200000000020000010008004002001000800000100100080040010008004004001000000800400000100040040000008004000000000800000000000100040020010010000004001000000800400000100000020000008008004001
    0x8004002000000800800400100080000020000008000000000001000000200000080040040020000000004001001000800200200100080020000000000004001001000400400200000080020000000004000000000800400200000100040020020008004002002000000400200100100000040010010008002000000000800200200080000000010000004004000000800000400000100040000010008004002001000800400400100080080040010010008004002001000800200200080040000000000008000001000000800400100100000020020000008004002001000400400100100080000010000000000002000000800400000000040000020010000000002 0x2000800400000100080080000010010008002001000800400200100080080020000000000004001001000000200200080040040020008008004001001000400000100000080020000000004004000000000000000200000000020020000004004000000000800000100000000020000000004002002000800400400200000040000020000004002000000000000000200100000040010008004004000001000400000100000000020000010008004000001000800000200000080000000010008002000000000800000000100000040010000000002001001000800200000100000040010008008004000000800000200200080080040000008000004002
    (by decide) (by decide) (by rfl)

private lemma h_160 : ¬ ∃ cv : Fin 160 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 160, cv j ≠ 0 → t + j.val < 2 * 160 - 1) →
      ∑ j : Fin 160, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 160 2
    0x8008000002001000400200200080000040020000008004000000800800400200080000040000008008004001000000000400100100080020000008004004000000000400400100080040020010000000004000000000800000100080040020010000008004002001000400000000100000040000000008002000000800400200200080080020000000008002002000000000200200080000020020010000000000000000000200100000080020020008008000000001000800400000080040020020000008004001000800800400100080040020010008004002000000800400400200100000000010010008004002001000400000100080080020010010004002001 0x10000002001000800000000200000080020000010008004002001000400000000000000000000010008004000000800800400200080080040020008004002002000800800400000080040000020000004002002001000800000000100000040000000008004002000800800200100000040000020010000004000001000400000200000000000010008008004001001000000000000100040020000010000004002000000000400200000080000010008004002002000800000400200100040000010000008002002000800400200100100000000000008008002000000800800200100100040000010010000004002001000800400000100040020020008008004001
    0x20000000004000000000000000000100040040020000000004001001000400200000080040000020008004000000001000000200200000040020000000008002002000000400200100080080040020008008002000001000000400200080080000000000008002001000000400400200080080000000008004002000000800800000000100080040020000004002002000000400400000080000040010000004002001000800000400100080000020010010000000001000000400400200000040000010010004000002000000800400100000000040020000008000002000000800200200080040020020010000000002000800800400100100080020010000008000001 0x8004001001000800000200080080040000008000002000000800000000200100000000000000000002002000800800200000080040040020008004004000000800000200100000000020020010008004002000000800200200080000020010008000004000000000400000100000080040010000004000001000800800000000080080040010010004002001000000800400200080080020020000000000000000800800000200000080000010008004000002000800000200100100000020000010000004002000800000200100000000040010010004000002001000400200100000000000020000000000001000800000000100000000020020000008002001
    (by decide) (by decide) (by rfl)

private lemma h_161 : ¬ ∃ cv : Fin 161 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 161, cv j ≠ 0 → t + j.val < 2 * 161 - 1) →
      ∑ j : Fin 161, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 161 1
    0x200400801000004000000000000000100000400800000004000010000000080100000400001002004000000000040080100200000001002004000010000040080100200000800002004008000000000080100000000800000000008000000040000000000400001000000008000020000000100200400001002000008010020000080000000000800000004008000020040080000200000001002000008000000000000100200400000000000000000000000080000000400801002004000000020040080100200400800002004000010020000000000200400001 0x100000400801000004000010000040080000200400800000004000000000000000000000400000002004000000020040080000000000000000000000000020000000100000400801000004000000020000080000200000800002004008010000040000100000000800002000000000020040000100000000800000004000000000040080000200000000002000008000000040080000000400000000004000000020040080100000400801000000000000020000000100000000001000000000010020040080100000400000002004000010020040080000200400801
    0x80000200400801002004008010000040080100000000000002004000010020040080000200000001000000000000000000080000000400001000000000010020040080000000400800000000000010020000000000000400800002004000000000000080100000400800002004008010000040000100200000000002004008010000040000100000000000002000008000000040080100000000801002000008010000000000000000400000000004000010020000080100200000801002000000000020040080100200400000002004008000020000000100200000000 0x400000002004000000000040000000200000800000000000010020040000000200000800000004008010020000080000200400801000004008000000040080100000000801002000000000000000080100000000000002004008010000000080000200000801002000008010000000000000200400800002000008010020000080100000400801002000008010020040080100000000001000004000000020000000000200400000002004000010000000000100200400001002000000010020000000100200000001000004000000020040080000200000000
    (by decide) (by decide) (by rfl)

private lemma h_162 : ¬ ∃ cv : Fin 162 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 162, cv j ≠ 0 → t + j.val < 2 * 162 - 1) →
      ∑ j : Fin 162, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 162 2
    0x40010000004000000000800000200100000040000000000000002002000800000000200000040000000008000000000001000400000200100080000000008008004001000000000000100000000040010000000002000000800000200100000080020010008000000000001000000000000080040020010008008000002000000000200000100040000020008004002001000000800200200000080020020000008004002000800400000000100040000000000004002000000000000000000080000040010010000004000000000400000200100000000020000004002000000800400400100000000040000008004004002000800400400100100000040010010008000002 0x40010000004002002000000800400200000040020020008000002002000000800200100000000040000008004000000000000000000100080080020000008004002001001000400200000080000040000008004000001000000000000000000000000010000008000002000000400000000000080040020010004004001000800400200000080080040010008008002000001000400000100100000040010000000004000000000000000000100080040010008000004002000800800000100000080040020010000004000001000400400000080040000020000000002002000000000400100000000040000000000000000000800800400200080080040020000008004002
    0x80040020008004002000000800000200100080080040020000000004002000800400200000100000040010000000000000000800400000000100080020010000008002001000800400000000080040000010000008002002000000000400000100000000000008008002001000800800000100080040000020000008004002001000000200200000080000010000004002000000000400000200000080000010008008004001001000800400200100000040000010000002002000000400200000080040040020010008000002000000000400000100040040020010008000001000000800000200080000000010000008000000001000400400100100000020010000004002001 0x8000001000000800200200100000040020008004002001000800000200200000000000010008000004002001000400200000100040000000000008000002000000800000200080040040000000004002002000000800000200000000020010000008000002000000800200000000040040010000008002001000000400400200080000040000008008004001000000400000100080000000010010004002002001000000400100000000020020008008004002001000000000200100080020000000008004002000800800200200080000000020000000004002000800000200200080000020020010008004001000000400000100100000020000010008004001
    (by decide) (by decide) (by rfl)

private lemma h_163 : ¬ ∃ cv : Fin 163 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 163, cv j ≠ 0 → t + j.val < 2 * 163 - 1) →
      ∑ j : Fin 163, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 163 1
    0x80100200400001000000000000000040000100200000001000004000000020040000100000400801000000000010020040080000000400801000004000010020040080000200000801002000000000020040000000200000000002000000010000000000100000400000002000008000000040080100000400800002004008000020000000000200000001002000008010020000080000000400800002000000000000040080100000000000000000000000020000000100200400801000000008010020040080100200000801000004008000000000080100000400000 0x40000100200400001000004000010020000080100200000001000000000000000000000100000000801000000008010020000000000000000000000000008000000040000100200400001000000008000020000080000200000801002004000010000040000000200000800000000008010000040000000200000001000000000010020000080000000000800002000000010020000000100000000001000000008010020040000100200400000000000008000000040000000000400000000004008010020040000100000000801000004008010020000080100200400000
    0x20000080000200400800000000000010020040080100200000001002000000000020040080100200000800000004000000000000000100200400800000000000000000000000100000400801000004000000000040000000200400001000004008000000000000100000400000002000008000020040000000000400001000000000010020000080000000400000000000008000020040080100000400000000000008000000000080100000400001000004008000020000000000000400800000004008000020040080100000000000002004000000020040080100000400801 0x80000200000800002004008000020000000100200000800002000008010000000080000000400000002000008010020000000100200400001002000000000000040080100000400801002004000010000000080100200400000002004000010000040000100200000001000004000010000040000000200400000000000008000000040080000000400801000000000010000040080000200000001002004008010000000080000200000800000004000010020040000000000400001000004000000000040080100200000000000004000010020000000100000000001
    (by decide) (by decide) (by rfl)

private lemma h_164 : ¬ ∃ cv : Fin 164 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 164, cv j ≠ 0 → t + j.val < 2 * 164 - 1) →
      ∑ j : Fin 164, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 164 1
    0x80040020000000004000000800800400200080040040000010008002001000000800200200100040000020010000002001000800000400200080080000000000008002000000800800400000100000020020008000000002000800000200200000080000020008004004002000000000000200080000040020010004000000001000000400000100000020020008004002000000800400400200100040020000008008004001000000400000200000040000010008008002000000800400400000080080000020008004000002001000800400100100000000020000004004001000800800400000080040020010008004002001000000400400200100040040010000000004001 0x80000000010000008002002000800400200200080040020010010004002000000000000000200080040020020008004004002000800000200100000000020010010000002002000800400000000080000000010010008002002001000000400000000000000000000008000000000800000000100000080020010000000000000000800000000100080000040000008008002000000800400200100100000020010010008000002000000800400200000080020020010004000000000000000200200080040000020008000002001000000400400200080000000010010008004002000800400400000080080000020010008000000001000000400000080040040010008008000001
    0x200000000020010000000002002001000000200200000040020000010000000002000800800400000100000040000008000002000000800400400200080080040020000008004001001000000200100100040020000010004004000000000400000200000080040020000000000001000000400000000000000040000008008000000000800400400200000080040000008000002002001000400400100080000020000000004000002000800400000100080080040010008008004001000000800200000100000040010000008000000001000800400100000000000020008008000002001000000200000000040020020010004002001001000000000200000000020020010008004002 0x40000008008000001001000000400000100040000020008000002001000800000400100000040040020000004000002000000800400000000080020020010000004000000000000000000100040040010008008002000000800800200000080000040000008004002001001000000000100080040020010008004002002001000400000200000000000020008004000001000800800000000100040000000000004004001001000800400000000000020020008000004000000800400000100100040040010010000002001000800800200200080000020020010000000001000800400200000080040040000000008004001000000000000000100040020020000004002002
    (by decide) (by decide) (by rfl)

private lemma h_165 : ¬ ∃ cv : Fin 165 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 165, cv j ≠ 0 → t + j.val < 2 * 165 - 1) →
      ∑ j : Fin 165, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 165 1
    0x10000000000000000400800000000008010000040080000200400801002000008000000040000100000000800002000008010020000080100200400801000004008010020000000100000400801002004008010020040080100000400001002004008000000040080000200400801000004008000020000000100000400000002000000000020040000000200000800002000000010020000000000000400800000004008010020000000100200400801002000000010020040080100000400800000004000000020040080100200400000002004000010020040000000200000001 0x10000000000000200000800000004000010000040000000200000801002004000010000000080000000000001000000008000020000080000000400800000000000010020040080000200400000002004000010020040080000200000800000000008000020040000000000000801000000008000020040080100000000000000000000000000000080000000000801000004000010020040080100200400800002004008000000000000000200400800000004008010000040000100200400800000000008010020040000000000400001000000000000000040000000000000801
    0x8000020000080100200000000000004008010020040080000000400800000000008010020040080000200000001000000000000000040080100200000000000000000000000040000100200400001000000000010000000080100000400001002000000000000040000100000000800002000008010000000000100000400000000004008000020000000100000000000002000008010020040000100000000000002000000000020040000100000400001002000008000000000000100200000001002000008010020040000000000000801000000008010020040000100200400000 0x20000080000200000801002000008000000040080000200000800002004000000020000000100000000800002004008000000040080100000400800000000000010020040000100200400801000004000000020040080100000000801000004000010000040080000000400001000004000010000000080100000000000002000000010020000000100200400000000004000010020000080000000400801002004000000020000080000200000001000004008010000000000100000400001000000000010020040080000000000001000004008000000040000000000400000
    (by decide) (by decide) (by rfl)

private lemma h_166 : ¬ ∃ cv : Fin 166 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 166, cv j ≠ 0 → t + j.val < 2 * 166 - 1) →
      ∑ j : Fin 166, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 166 1
    0x8000000000000000200400000000004008000020040000100200400801000004000000020000080000000400001000004008010000040080100200400800002004008010000000080000200400801002004008010020040080000200000801002004000000020040000100200400800002004000010000000080000200000001000000000010020000000100000400001000000008010000000000000200400000002004008010000000080100200400801000000008010020040080000200400000002000000010020040080100200000001002000008010020000000100000000800 0x8000000000000100000400000002000008000020000000100000400801002000008000000040000000000000800000004000010000040000000200400000000000008010020040000100200000001002000008010020040000100000400000000004000010020000000000000400800000004000010020040080000000000000000000000000000040000000000400800002000008010020040080100200400001002004000000000000000100200400000002004008000020000080100200400000000004008010020000000000200000800000000000000020000000000000400800
    0x4000000000040080100000400800002004000000020000080000000000801002004000010020000000000000000000002000008010000040000000200400801000004008010000000080000200400001002004000010020000000100200400800002004008000020040000000200000800000000000000020000080100200400000000004000010020040080000200000801002004008000000000080000000400801000004008000000000080100000400000002004000010020040000000000400001000000008010000040080100200000800002000008000000040080100000000001 0x40000100200400001000000000010020000000100200400800000004000000000000000000000400000002004008000000040000000200000800000000008000000040000100000000800000004000000000000000000200400000002000000000000000000000200000001002000000000020000000100000000001000000008010000000000100200000801002004008000020000080100000000001000004008010000040000100200400000002000000010000040080100000400000000000000000000000000000000400801002004000000020040000000200000801
    (by decide) (by decide) (by rfl)

private lemma h_167 : ¬ ∃ cv : Fin 167 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 167, cv j ≠ 0 → t + j.val < 2 * 167 - 1) →
      ∑ j : Fin 167, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 167 1
    0x8000000040080000000000800000004008010020040000000000000800000000000000000040080000200400801000000008000020040000000200400000000004008000000040000100200400001002004000010020000080000000000800002000008010020000080000200000001000004008010020040000000000400801000004008010000040000100000400000002000008010000000080100000000800000004008010000040080100000400001002000000010020040080100000000000002000000010000040080100000000000000004008000020040000000000400801 0x4008000000040080000000000000002004008000000000080000000400800002000008000020040000000000000800000000000010020000000100200400800000004008000000000080100200000000002000000000000040080100000000000000004008000020000000000000000801000004008000020000080100000000001000000008010020040000100000000000000000008000020000080100000400801000000008010000040080100200000001002000008000020000080100000000000002000000000020000000100200000001002004000010000040000000000000001
    0x2004008000020000000100000400801000000008010000000080100200000801000000008000000000080000000400000002000008000020000080000200400801000004008000000040000100200000001002000000010000040000000200000000002004008010020000000000000000000002004000000020040080000200400001002004008010020000080000200000001000000000010000040080000000400001000004000010000040080000000000800000004000010020000080000000000801002004000000000040080100000400800000004000010000000000000000000001 0x8000020040080100000000801002000000000000000080100000400001000004008000000040000000200400801000004008010020000000100000000800000004000010000000080000200400801000004008010020040000000000000001002004000010020000000100200400000002004000000000040000100000000801000004000010000040080000200000800002000000000000000080000200400800000004000010020040080100200000001000004000010000000080000000000000000004008010020000000000000000800000004000010020040000100200000801
    (by decide) (by decide) (by rfl)

private lemma h_168 : ¬ ∃ cv : Fin 168 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 168, cv j ≠ 0 → t + j.val < 2 * 168 - 1) →
      ∑ j : Fin 168, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 168 2
    0x1000800000100080040000000000004002002000800000400000080040040020010004000002000000400200200100000000000010000004002000800000400100100080000010000004002001000000800200100000040020000010004004002000800000000100000040020010008004000000000800400000000080040020000010000002002000800800200100100080020000008004002002000000000200100100000020010010000004000000800800200200000080000020000000002002001000000000100100080040000008008004000000000000200000080040040020000004004001000000800200100100040000010010004002000000000400200100000080040010008000002000 0x1000400000200100080000000008008000002000000000200000100040000010008004004000000000800000100100080040000008004000001001000400400200000000020000010004000001000000000400100080000000000008004002000001000000400200080080040000008008002000001000400400000000040020000000004004002001000800400000080000020010010004002002000000800400100100040020010000008004000001000000000000000040040010010004004001001000800400000080080040020008000002002000000800200100000000040020008008002000001000800400000000000000020010004002001001000400200200100080020000008004002000
    0x2001000400200200000000000020010000002002000000800400000000000040020008000004001000800800000000080080040020008000004001000800400400000080000020020008000002001000000800200100100080020010010004004001000800800000200000080040010000004000000001000400000100080080000010008008002002000800000000200080040040020000000004000000000400000000080000040010008008004001000800000000100080000000020008000000001000800400000100100080000000008000004001000000400200100100000040010008008002002000000800000200000040020020010008000002001000000400000100000040010000004000002 0x800000200000000040000008000000002000800800200100000000040020000000002001000000000200100100040040010010000004000001000800400200100000000020008000004002000800400400100100000000000010008000002001000800400000100040040010000008000000000000800000200100040020020008004004000000800400000200080080040020000008002002000000400000200100000040000008008002000000000800000200080040000020000000000000000000000200000100000020010000004002000000800000200200080000000020000000000001001000400400100100080020010010000000001001000800200000100080020000000004004002
    (by decide) (by decide) (by rfl)

private lemma h_169 : ¬ ∃ cv : Fin 169 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 169, cv j ≠ 0 → t + j.val < 2 * 169 - 1) →
      ∑ j : Fin 169, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 169 1
    0x1000000000200000040000020008000000000000800000200200000080040020010004000000000000800400000000080040000000004004002001000800000200080080000000000000002002000800000200200080080040020000000004002001000800400000100080040010000008000002001000800000000080080020020000004000000000000400000100080080000010000000002002000000000000200000080040000000000002000000000400400000100080020010008008004001000000400400000100080040020000000002001000000000400000100080040000000004004000000800000000100080080000010000008002002000800000400100000000000010008000002002 0x1000800000200200000080040020000008002001000800400400200080040020020000008000001000800800000000100040020000010004002002000000400400100100080020000010004002000000800800000100000000000020010008002000000800000400100080040020000010000002001000800400400200080040040020000000004000000800400400100100040040010008008000001000800400200100000000040010010008000001001000800000200000000020010008008002002000000000000200080000020020008000000002001000400200000080040000000010004002002001000400200100100080040010000000000000000000800000000100000040020000004000002
    0x4001001000400000000080040040010010008002001000000400200000080000000020000000000001000000000200000100040020000000008004001000000000200200000000000010008008000002001000800000100080040000000010004004001000800800400000100080020020010008000002000800800200200080000040020010000002002001000800000100080080040020008000000002000800400200200000080020000010004004002001000800400100080080040020008000004001000800400200100000040040010010004004001000800800000000000000040010000004004000001000400000000000000000020000000000001001000000000000100040040020010004000002 0x800000400100100040040010010008004002000000000000100100000020000008008002001000000000400100100080040000000000004000000000800000000100000000000000000002001001000000400100000000000020010000000001000000400200100080080040010000004002000000800000200100000000020000010004002000000800000200000080040040000008004002001000800000200200080000000020000008000000000800800400000100080020000010004004001001000000000200000000020000010008004000000800000200100080000020010008008004000001000800400000080000040020008004004001000000400400100000080040000010004004002
    (by decide) (by decide) (by rfl)

private lemma h_170 : ¬ ∃ cv : Fin 170 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 170, cv j ≠ 0 → t + j.val < 2 * 170 - 1) →
      ∑ j : Fin 170, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 170 1
    0x1000000008010000000000100000000801002004008000000000000100000000000000000008010000040080100200000001000004008000000040080000000000801000000008000020040080000200400800002004000010000000000100000400001002004000010000040000000200000801002004008000000000080100200000801002000008000020000080000000400001002000000010020000000100000000801002000008010020000080000200400000002004008010020000000000000400000002000008010020000000000000000801000004008000000000080100200000000 0x801000000008010000000000000000400801000000000010000000080100000400001000004008000000000000100000000000002004000000020040080100000000801000000000010020040000000000400000000000008010020000000000000000801000004000000000000000100200000801000004000010020000000000200000001002004008000020000000000000000001000004000010020000080100200000001002000008010020040000000200400001000004000010020000000000000400000000004000000020040000000200400800002000008000000000000000200000000
    0x400801000004008000020040000100200000801002004008000000000000100200000801000000000010000040000000200000800000004008010020000080100000400801000004000000020000000100000000001000004008010020040080000000400001000004008010020000080000200400801000000000000020000080000200000000002000008000000000000100200400000000000000000000000000100200000000002004000000000040080000000400801000004000000020040080000200400800002000008000020040000000000000800002004008000020040000000200400801 0x1000000000010020040080100200400000002004008010020000000000200400001002000000000020000080100200000001002004000010000000000000200400000002004008010000040000000000000801000004008000000040080100200400800002000008000000040080000000400001000004000000000000080000200000801002000000000020000000000000400000000000008010020040000000000400001002004000000020000080100000000801000000008010020000080100000000801000004000000020000000000200000801000000008010020000000100200000001
    (by decide) (by decide) (by rfl)

private lemma h_171 : ¬ ∃ cv : Fin 171 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 171, cv j ≠ 0 → t + j.val < 2 * 171 - 1) →
      ∑ j : Fin 171, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 171 1
    0x400000000000008010020040080000200400801002004000000000000080000200000801000004000000020040000000000000001002004000010000000000100000000800000000008010020000080000000000800000000000000020040000100200000801000000000000000040080100000000801000000008000020040080000000400000000004000010020040080100000000800002000008000020000080000200400000000000000000020000000100000000800000004000000000040080000000000801000004008000000040000000000400801000004000000020000000000000400801 0x400000000004000000020040080100000400001002004000000020040000100000000800000000008000020000000000200000000002000000000000000000100200000001002004000010000000000000200400801000000008000020040080100200000801000004008000000040000000200000000002000008000020000080100000000001002000008010000000000000000400801002004000010000000000000200400801000000000000020040080000000400000002004000010000000080100200400801002000000010020040000100200000000002004000010020000000000000000001
    0x200000000002000000000000040080100200400801002004000000000000080100200400001000000000000020000080000000400801002004008000020000080100200000800002004008010000040000100200400001000004000010000000080100200000800000004000010020000080100200000800002004008010020040000000000000800000004000000020000000000000000001002000000010020000080100200000800002004008010000000000000000400001000000008000020000080100000400801000004000000020040000000000400000000004000010000040080000200000001 0x10000000000000000000800000000000010020000080000000000801002004008010020040000100200000800002000008010020040080000000400800000000000000000000000000000000001002000000010000000000000000000000002000008000020000080100000400000002000000010020040080100000400001000004008010000000000000200400001000000000010020040080100000400801002004008000000000000100200000000000000000010000040000100000000001002000000010000040000100000000801002004008000020000080000000000801
    (by decide) (by decide) (by rfl)

private lemma h_172 : ¬ ∃ cv : Fin 172 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 172, cv j ≠ 0 → t + j.val < 2 * 172 - 1) →
      ∑ j : Fin 172, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 172 1
    0x2004008010020000080000000000000000004000000000040080000200000801002000000010000000080000000400000000004000000020000000100200400800002000000000000000000100200000001000004000000020000000000200400000000004000010000040000100200400000002000008000000000000000200000800002004008010000040080000000400000002004000000020040080000000000800002004008000000000080000000000001002000008000000040080100000000001002000000000000040000000200000800002004000000000040080000000400801 0x200000000002000000000020040080000200000001002000000000000000000000000400801002000008000020040000000200000801002000008010020040000100000400001002000008000000000000100200400801002004000000020040080100000400800000004008000000000080000000400001002004000000020000000100000400800000000000010000000000000000000800002000008010020040080000200000001002004008010020040000100000000001002000008010000000080000200400800002000008000020040080000000000800000004000010020000080000000000001
    0x100000000001000000000000020040080100200400801002000000000000040080100200000800000000000010000040000000200400801002004000010000040080100000400001002004008000020000080100200000800002000008000000040080100000400000002000008010000040080100000400001002004008010020000000000000400000002000000010000000000000000000801000000008010000040080100000400001002004008000000000000000200000800000004000010000040080000200400800002000000010020000000000200000000002000008000020040000100000000800 0x8000000000000000000400000000000008010000040000000000400801002004008010020000080100000400001000004008010020040000000200400000000000000000000000000000000000801000000008000000000000000000000001000004000010000040080000200000001000000008010020040080000200000800002004008000000000000100200000800000000008010020040080000200400801002004000000000000080100000000000000000008000020000080000000000801000000008000020000080000000400801002004000010000040000000000400800
    (by decide) (by decide) (by rfl)

private lemma h_173 : ¬ ∃ cv : Fin 173 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 173, cv j ≠ 0 → t + j.val < 2 * 173 - 1) →
      ∑ j : Fin 173, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 173 1
    0x100000000000000000000000000000000100200400801000004000000020040000000000400800002000008000000000080000000000801000000000000020040000100000400800000004008000020000000100000000001000004008010020040080000000000000000004000000020000000100000000000000000000010020000000100200000801002000000000020000080000200400800000004008000000040000100000000800002004000000000040080000200000000002000008010020040080100200400000000000000010000040000100000400801002004008000000040080100200000801 0x100200000001002000008010000000080100200400800002000008010000040000000200400801000000000000020040080000200000001002000008010020000080100000000800002004008000000000080000000000801000004008010000000000100200000801002004008010000000000000000400801000004008000000040000100000000000002004000010000000000100200400001002004008010020040000100000400001002004000000000040000000000000800002004008010020040000100000000000002004000010020000000000000000001000000008010020000080000000400001
    0x80100000000801002004008000020000080000000000000002004000000020040080000000400001002000008000020040080100000400000000000008010000000000000000000000002000008010020040000100000400800002000008000000000000100000000001002000000000020040000000000000800002000008000020000000000000400801000004000000000040080000000000001002000000010000040080100200400000002004000000000000080100200400801000004000010020040000000000000800000000008000020040000100000000801000000008010000000000100000000001 0x200000000002004008000020040080000000400001002004000010020040000000200400801002000008000000000000100000400000000000008010020000000000000000001002000008000000000000100200000800002000008000020040080100000400001002000000010020000000100200400800002000000000020000080000200000001000000008010000000080000200400000002004008010020040000100200000001002000008010020000000000000000001002004000000020040000000200000801002004000010000000000000200000800000000008000000040080000200000801
    (by decide) (by decide) (by rfl)

private lemma h_174 : ¬ ∃ cv : Fin 174 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 174, cv j ≠ 0 → t + j.val < 2 * 174 - 1) →
      ∑ j : Fin 174, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 174 4
    0x4004000400200000030004001000c0000004003000c0030004000001000400080030004000000c000000c0040004003000400400000030000001000800300040000000002000400000000020008004001000200080030008004000c00300080030010004000800100000020008003000800200100040004002000400100040000000004000c002000c0020000002001000000000000000003000400100000040004001000800000100020008001000c0020010000000400400080010004003000c0040004003000c001001000400000000010003000c0000000003000c0020004002000800300100000004002000800300080010008002000c00200040030010003000c0000004002000c001000c004000c0000000000000c0000000003000000300080000010004000c0020008004 0x1000300100000008004000000000080030008000000c004000c00000100010008003000800300040030000001000400300040030004000000c00400000040004004000800100100030010004000c00100080010004001000000100100020010002000000300080020008001000c001000c0030000002000400300100000010002000400000080030010002000800000100040010003000400200080020010001000c00100080030008003000c001000c0020004004000c0000008001000800000100000008003000000300000000004003000800400080000008004000c0030010002000c0000010002000c003000400200080040004001000c0010010003000400300040010000002000800300100020008004000c004000c004000c00400040020000003000800300100040004004
    0x40008001001000000040010004000000000000080000010001000800400000020010000000c0010004000000c002001000200100040000001000c001000c002000c0010000000000c001000c002001000000080040000001000c00400040020008004000c0010008002000000000000030000003000c004001000100080000008001000c0020008002000c00100080040010003000800400000040000002000c0040000002000c00400000040010000000000300080040008000000400300100000010000000c0030000003000c0040010002000c0030008001000000000100000000000000c000000c004001000100040000000004000800100080000000000000c00200000000004003000c0030008003000400400000000004004000c004000c0010004003000000000040040008001 0x1000c0010004001000c0010004001000c00100040000008003000c0030008002000c00100000030008001000000200000020008004000c00200000010000000000c002001000100000010000002001000000000000000003000400200080040000001000c003000400300080000000001001000100000030000001001000100000020008000000c00300040040004004000000000000040010003000c0030010003000c000001000100040010004004000c00200080000004001001000200100000008002000000400000010008000000c0040010004000c001000400400000040004003000c00200100000010002000400200000020000001001000000080030010004000400400100020004002000400400100010010001000c004000c003000c00400040040004001000c001
    (by decide) (by decide) (by rfl)

private lemma h_175 : ¬ ∃ cv : Fin 175 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 175, cv j ≠ 0 → t + j.val < 2 * 175 - 1) →
      ∑ j : Fin 175, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 175 1
    0x40080100000000801002004008000020040000100200400001002004008010020040080100200400801000000008000000040080100200000000000000000000000040000100200000001000000000010020000000100000000801000004000010020000000100000000000002000008000020000000000000000800002004000000020040080000200000001000004008000020040000100200000000000000000000000000080100000400801002004000010020000000100200400001002000008000000000080100000000800000004008010020000000000200400000002000008000020040080100200400001 0x40080000200400800000000008000000000000100200400801000000000000020040080100000000801002000000010020000080100000000800002004000010000040000000200000800000000008000020000000100000400801000004008000020000000100200000800000004000010020000000000000000801000000000010020040080000200000800000004008010000040000100200000801000000000000020000000000200400800002000008000020000000000200000800000000008010020000000000200000000002000008010000000000000200400800002004000000020040080100200400801
    0x20040000000200400801002000008000020000000000000000801000000008010020000000100000400800002000008010020040000100000000000002004000000000000000000000000800002004008010000040000100200000800002000000000000040000000000400800000000008010000000000000200000800002000008000000000000100200400001000000000010020000000000000400800000004000010020040080100000000801000000000000020040080100200400001000004008010000000000000200000000002000008010000040000000200400000002004000000000040000000000400000 0x80000000000801002000008010020000000100000400801000004008010000000080100200400800002000000000000040000100000000000002004008000000000000000000400800002000000000000040080000200000800002000008010020040000100000400800000004008000000040080100200000800000000008000020000080000000400000002004000000020000080100000000801002004008010000040080000000400800002004008000000000000000000400801000000008010000000080000200400801000004000000000000080000200000000002000000010020000080000200400000
    (by decide) (by decide) (by rfl)

private lemma h_176 : ¬ ∃ cv : Fin 176 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 176, cv j ≠ 0 → t + j.val < 2 * 176 - 1) →
      ∑ j : Fin 176, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 176 4
    0x1000400000040000002001000200000040010001000c00300000030000003000c001001000200000010000001000c0020000003001000200040010010001000800200040010004000000400300080000008003000c001000400300000030008001001000100100020004003001000100100000004004000c004000800400100040004004000c0040004004000c00300040010000003000400400040030010001000000000000020008002000c0010008000000c00300080040010003000c001000c0010000003000000100100020000004000000200040010000004000400000080040004003000c00400080010000000000800200000040000000000800200040030008003001000400040010004004000c004000800000100010008001000c0020008003000c003000c00000040020010003 0x80000004004000c00400100000000001000400100080030004003000000100000020000000000c004000400200040000000004000000300080010000000000c0040010001000c00300040040008003001000400040040004000000c00300040040008003000800200000040010000001000300080030000002000c0020010003000c0030004000000c000001000100080020008003000c00100080040004000000c003000c00100080040010000000c004000c00200000030008000000c001001000200100000010000000c0010008001000000300080020004002000c003000400300040000000004000c001000400200100030004000000c0020004003000c00200100040008002000000200040020000003000000300000030000004000400000080000010002001000300040010008003
    0x300000000010004001000000040000008002000000300000040010002000c00400100040000000000c00400080010008003000c000000c00000000000000003000c0000004000000400300080010004000000c004001000100100010008001000c002000400000040000008002000000000040020008004000800100000020004002000800100080000000003001000000100010010001000400300040000004002000400200040020000003000800000100030008000000c0030010003001000300000020008001001000200100020008003001000300100010000000000c0020004004000c00100000010008003000c0030010004001000200080020004004000c0020004001000c00000000020008001000000000080000008002000c00000080000004001000400000000000004004000c003 0x2000c00000100010010002000400100100000000004000000200100030010004000c000000c002000c001001000100000000010002001000100100000010003000c0040000000000800300080020008003001000200080030010000000000000100010000004000c00400000000004004000c004001000000100030000003000800300100030000004000800100080020010003000c00400040010008002000c0040010004000800400000020008004000c0000010001000c00100040020000001000800200080040004003000c003000c001000c0020004004000000000080040004004001000100100000010001000800200080020000004000c00300080000008000000000400100040010004000c001000c001000c0010004003000c0010000004000c0030008002000c0020004003
    (by decide) (by decide) (by rfl)

private lemma h_177 : ¬ ∃ cv : Fin 177 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 177, cv j ≠ 0 → t + j.val < 2 * 177 - 1) →
      ∑ j : Fin 177, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 177 1
    0x10000040080100000000801002004008010000000080000200000001000000008010020000000100000400001000000000000000040000000200000000002004000010000000080100200400801002000000000020000000000000400000002000008010020000000100000400000000000008010020000000000000000801000004000010000040000100000000001002004000000000000080100200400800000004000010000000000100200000801002000008010000000000100000400800000004000010020040080100000000801000000008000020040080100000000800002004000010000040000000200400001 0x10020040080100000400001000000000010020040080100000400000000004000000000000000000000000801000004008010000000080000200000001000004008000000040080000000400000000000000000020000080000000000000000004008010000000080000000400001000004000010020040080100000400001000004000000020040080000000400801000004008000020000000000000400000002004000010020040000100000000800002004008000020000080000000400001002004008000020000000000000400001000000008010000000000100200400001000004008000020000080000200400801
    0x8010020000000000000000800002004008000000040000100000000800000000008000000000080100000000801000004008000020040080000200000801002004000000000040000100000000000000000008010020000080000000000801002004000000020040000000200400800000004000010020000080000000000800002004008000020000000000000000000000000000010000040000000000400801000000008000000000000000200000000002004008000020000000100000400001000000000010000000000100200000000000000000010020040080100000000801000004008010020000080000200000001 0x20040000000000000801000004008010020040000100000400001002000008010000000080100000400801000000000000020000080000000000001002000008010000040000100000400800002000008010000040000100000400801000000008000000000000100000400001002000008000000000000100000000001002000000010020040000100200400001002000000010000000080000000400801000000008000000040080100000000801002004000000020000000100000000001002004000000000000000100200000800002004008010020000000000000400000000000008010020040080000000000801
    (by decide) (by decide) (by rfl)

private lemma h_178 : ¬ ∃ cv : Fin 178 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 178, cv j ≠ 0 → t + j.val < 2 * 178 - 1) →
      ∑ j : Fin 178, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 178 2
    0x400000080000020020008008002002001000800000200100040020020010000004000001000000400200080080000000008008000002000800400200100080080000000008004002000000800400000200080000000000010008002002000800800400200080000000000000004000001001000000200000080040020020008008002000000000800200100000040040020000008002000000800000400200100000040020000008004001000000400200200100040040020008008000000000000000200100000080040000000004004000000000800200000100080000000010004002000000000000400200080000040000008000000001000800400200100080080000000008004002000001000800000000000000020000010004004002 0x400200080080040010010004000000000000800200200100080020000008004000000000800000200200000040020000010004004000001000000400200000080020020010000000001000800800400200080080020010010000000000001000800400100100040020020010004002001001000800400000100000000020008008002000000000000000000080040040000008004002002000000000200100100080040010010000002000001000000000200080000020010010008004000001000800400100080040020000000008004002000000000200100100080040010010000002002001000000200000000080040000000004000002001000400000000080040000020008004002001000000000000100000000020000010000002002
    0x800200000100080040020000008000001000800800200000100040000010008008002001000800400200000080080000000010004004000000800400000100080080000000008004000001000000400400100000040020000000004002001000800000400100100000040010008000000000000800000000000000080040020010000004002001000800400000100000000020000008004001001000800000100080080020020010008004002000000800400100000080040000000000004002000000400000000000080020010000008002001000000800400200080040000010008008002000000000000200000080000040010010008000001000800400200100100080020020000008000001001000400200100000080000000008008002001 0x200000000020010010004002002001000800400100080040020000010000004002001000400000100000080000020008004000001000800400000200000080020010010008002002000800000400100100080040000008008004001000000400200100100040000020010000002002000800400200100080000040020000004004001000000000200000080040000020000000002002000800000000000080080000000008008000001000000000400000100000020000008008002000000800000000200000040020010008008000001000800000400000100040040000008004000002000000800400000100080000000010008004000000000800400200080080020010000000002000000000000400100100000000000008000004001
    (by decide) (by decide) (by rfl)

private lemma h_179 : ¬ ∃ cv : Fin 179 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 179, cv j ≠ 0 → t + j.val < 2 * 179 - 1) →
      ∑ j : Fin 179, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 179 1
    0x400400100080000000010008004002001000800000000000080040020010010004004000001000000200200100000000010000008002002000800400000100100000000010008004004002000000000200000100040020020000000004000001000000400000080000040010010008002001001000400400100000080000010000008002002000800400400200000040000000010004002002000800400000100100040020000008008002001000800800000100100000040020008004004002000000800000200100080040010008000004001001000400200100080080000000000008000000000000800200200000080000020008008002001000800400200100000000020000000008004000001000800200100000000040020000000002002 0x800000100080000000020008000002002000800400000100080000000010010008004000000800800200200080080040010000008002000001000000000000100040040010000008004002001000000400000000040040010010008004000000000400000200080040020020008000002000000800400400000100000020010008000002001000000000200100080080020000000000004000000800400000100080080040010010000004000000800000200200080040020010008008004002000800000400200000040000010000008000002000800400400100100040020010010008002002000800000200000080080020000000004002000001000400400000080040000000000000002002000000000000000100040040020010004000002
    0x800000200100000080000000010000000000001000800400000100000000000010000000001000000400200100080000000010008008002001001000000000200080000000020010000000002000000400000100000040040000008000004000000000000400200100040000010010004000000000800000200000100000000010010000000002001000400400200080040000000008004002000000000400200000100000040010010004002002000800000200100000000000020008000004001001000800200100080080000020008004000002000800400000000000040040010010004000000000000800200100000040040000000004004002001000800400100000080000010010008000000001000000200200080040020020010004000001 0x80040000010010008000002001000400200000000000000010010008004002000800800000100080080040000000000002001000000800000000080080040020008000000001000000000400200000040040000010008000002000800000000100100000040010000000002001000000000000100080040040000000008002002000000800400200100000000010008000002002001000000200000100000040000010004000002001000400200000100080000000010008002002000800800000200000080040010000000002000001000400400200100080000000000008004000000000800400100100000040010010000002002000000000400000080040020010008000000001000000400000100080000020020008004002001
    (by decide) (by decide) (by rfl)

private lemma h_180 : ¬ ∃ cv : Fin 180 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 180, cv j ≠ 0 → t + j.val < 2 * 180 - 1) →
      ∑ j : Fin 180, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 180 1
    0x1000400400200000000040020010008004002000000000000200100080040010010004000001000000800200100000000040000008008002002001000000400100000000040020010004002000000000800000100100080020000000004000001000000400000200000040040010008008004001001000400400000080000040000008008002002001000400200000100000000010010008002002001000000400100100080000020008008004002000800000400100000040020020010004002000000800000200100080040040020000004004001001000800400200080000000000008000000000000800800200000080000020020008008004002001000800400000000080000000008004000001000800800400000000040020000000008002000 0x800000400200000000020020000008002002001000000400200000000040010008004000002000800800200200080040040000008008000001000000000000100100040040000008004002001000000400000000100040040010008004000000001000000200200100080020020000008000002001000400000100000080040020000008004000000000800400200080080000000000004000002001000000400200080040040010000004000002000000800200200100080040020008004002002000000400200000100000040000008000002002001000400400100100080040010008008002002000000800000200080080000000010008000001001000400000200100000000000000008002000000000000000100100040020010010000002000
    0x2000000400000200000000000000010008004000000000400000100100080040000008008000000000000800200000080000040010008000002002001000800200100080000020000010008004001001000000200000000000040000000004002000000800400400100080000000000000004004001000800400200000000040040000000004000002000800000400000100080000020000004004001000800400000000080000020010008000000001001000000400200080000040000010000000002000800000400000100040040010008000004001000000800400200080080040010010004000000000800000200100100080000010008008000000000000000200200080000020010008004002001000800000000100100080040020010000002001 0x400000100080000040020000000000002000800400000200100000040000010008004002000000400200000000080020020000000002000001000000000200100000040010000004000001000800400400000100000020000010004004002000000800400200100000020010010008002000001000800000200000040040020000008000002000800400000000100040020020000008004001001000400000000100080020000000000004001000800800400200000080040000000000004000000000000400100080000040020000000000002000800000400000100080040020010008004001000000400200100100080020010000004000000000800000200200080040040020000000002001001000000400200080040040000000004004001
    (by decide) (by decide) (by rfl)

private lemma h_181 : ¬ ∃ cv : Fin 181 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 181, cv j ≠ 0 → t + j.val < 2 * 181 - 1) →
      ∑ j : Fin 181, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 181 1
    0x1002000008000020000080100000400800000004000010020000000000200000001000000008010020000080000200400800002000000010020040000000200000001002004008000020040080000200000000000004000010000040080000000400801000004008000020000080100000400000002000008010000000000100200400000000000000010020000000100200400000000004008010020000080100200400800002000008010020000000100000000000000004000010020000080000000400000002000008000000040000000200000800002000000010000000000100000000801002004000010020040000100200400001 0x1002004000000020000000100200400801000004008010020040000000000400801000004008010020040000100200400000000000000000020000080100000000001000000000000000040000000200400000002004000000000000000000200400000002000000000000000000100000400800002004000010000000000000000000801000000000000020040000100200400001000004000010020040080100000400800000004008000020000000100000000800000004000000020000000000200000000000004000000000000080000000000800000000000000000040000000000000800000004008000020000000100200400801
    0x801002000000000000000080000200400800000004000010000000080000000000800000000008010000000080100000400800002004008000020000080100200400000000004000010000000000000000000801002000008000000000080100200400000002004000000020040080000000400001002000008000000000080000200400800002000000000000000000000000000001000004000000000040080100000000800000000000000020000000000200400800002000000010000040000100000000001000000000010020000000000000000001002004008010000000080100000400801002000008000020000000100000000000 0x2004000000000000080100000400801002004000010000040000100200000801000000008010000040080100000000000002000008000000000000100200000801000004000010000040080000200000801000004000010000040080100000000800000000000010000040000100200000800000000000010000000000100200000001002004000010020040000100200000001000000008000000040080100000000800000004008010000000080100200400000002000000010000000000100200400000000000000010020000080000200400801002000000000000040000000000000801002004008000000000080100000000000
    (by decide) (by decide) (by rfl)

private lemma h_182 : ¬ ∃ cv : Fin 182 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 182, cv j ≠ 0 → t + j.val < 2 * 182 - 1) →
      ∑ j : Fin 182, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 182 1
    0x801000004000010000040080000200400000002000008010000000000100000000800000004008010000040000100200400001000000008010020000000100000000801002004000010020040000100000000000002000008000020040000000200400800002004000010000040080000200000001000004008000000000080100200000000000000008010000000080100200000000002004008010000040080100200400001000004008010000000080000000000000002000008010000040000000200000001000004000000020000000100000400001000000008000000000080000000400801002000008010020000080100200000800 0x801002000000010000000080100200400800002004008010020000000000200400800002004008010020000080100200000000000000000010000040080000000000800000000000000020000000100200000001002000000000000000000100200000001000000000000000000080000200400001002000008000000000000000000400800000000000010020000080100200000800002000008010020040080000200400000002004000010000000080000000400000002000000010000000000100000000000002000000000000040000000000400000000000000000020000000000000400000002004000010000000080100200400800
    0x400800002000008000020040080000200000800002004008010020040000000200400001000004000010020040000000000000801000004000000020000080100000000001000004000000020040080000200400801000000000010000000000100200400800002004008010000040080100200400801002004008010000040000000000000001000000000010020000000100200400800002004008010000040000100200000800002000008000020000000000200400001000004008010000000000000000400800002000000010000040000000200000001000004008010000040080100200400000002000000000020040080100200400001 0x4000000020040080100000000000002004000010000040080100000000001000000000010000000080100200400001000004000000020000000000000400801002000008000020000000100200000800000004008000020040080000200000000002000008000020000080000000000800002004008010000000080100000000000002000008010000040080000200400801000000000010000000000100000000800002000000000020040080000200000801000004008000020000080100000000000000004008010000040080100200400001000000000000020040000000000400001002000008000020040080100200400801
    (by decide) (by decide) (by rfl)

private lemma h_183 : ¬ ∃ cv : Fin 183 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 183, cv j ≠ 0 → t + j.val < 2 * 183 - 1) →
      ∑ j : Fin 183, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 183 2
    0x8000001001000000200100080040040020000004004001001000000200100100080040000008004004002001000000200100080040040020008008000001001000800000000000040000000000000004001001000400000200100040020010008008000000000800000400000100040020000010000004001001000800200200080000040000010004004001000800400400000000040020000008004004002000000800400100100040040010010004004002000000400000200100000000000000000000002000000800400200080000000000010008000002001000800000200080080040020000000000000001000800400000000040040010010000004002000000400400000100080020000010000004002000000400400100100000040010010004002002 0x4002002000000400200100100080040020000008002001000800400200100080080020000010000002002001000000000100080040000000000008004002001000000000000080000020010008008000002001000000200000100040040000000000000002000800800200200100000000020000000004002000000400400100080080020000010008000002000000000200000000000000020010004000002000000800000100000040020000010004000000001000000200000100080020000010004002000000800400400100100040000020010004004002000000800000000100040040000000004004002001000000400200000040000010010000000000001000000200200000080000010008004002002001000000200200100040040000010008000002
    0x8008004000000800800400000100040000010000004000001000800400400100000080000000000004000000000800400000000000080020020008000002000000000400400100000000000000010008002002001000000200100080000040010010008004002001000000200000080080040000000000000001000800000000100000080000020010008004002001000400400100100000020020010008004001000800400400100080040040000010008000001001000400200100100000040000008000000002000000800200000080040020010010004002000000800800400100100000020010010008004002001000000000200080040000020008000000002001000400400000080080000020008000000000001000000400200080000000020010008004000 0x200000080040040020000008002001001000000200200080040000010000008004001001000000000100080080040000010004002001000800400200100100000040010008000002002000000800200200100080020000008000002001001000800000000100080000010000008000002000800000400100100000000010010008002002001000400000200100040040010008008000000000800400400200000040040020000000004001000000400400000000040040010010008002002000800000400100100040040020010008004002000000400200100080000020020008000004002000000000200000100000000010000000004000000800800200200100000020010010000002002000000000400000080040000000008004004000
    (by decide) (by decide) (by rfl)

private lemma h_184 : ¬ ∃ cv : Fin 184 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 184, cv j ≠ 0 → t + j.val < 2 * 184 - 1) →
      ∑ j : Fin 184, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 184 1
    0x801000004000010000000080100200000000000000000010000000080000200000000002000008000020040000100000400800000004008010000000080000200000000002004000000000000000000000000800000004008010000040000000200000801000000008010020000000100200400800000000008010000040080000200000801002000008010000000000000200000001002004000010020000000100200400001002000008000000040080100000400000002000000010020040080100000400001000004000000000000080100000000000000004008010000040080100000000801002000008010000000080000000000001 0x200000800000000008000020000080000200000001002000000010000000080100200000801002004000010000040080000200400801002000008010020000080000000400800002004000000000040080000000000800000000008010000040080100000400800002004008010000000080000000400801000004008010000040000000000000801002000000010020000000100000400000000000000000020000080100000000001002000008000020040000000000000800000004000000020000080000000000801000000000000000040000100200000801000000008000020040000100000000000002004000000020000080100200000801
    0x100000400000002000008010000000080000000000001000000008000000040000100000400000000000000000020000080000200400801002000008010020000080000000000800002000000000020040080100200400000002000000000000000000000200000801002000008010020040000000000400000000004008000020000000000200400801000000000010020000000100000000001002004000010000000000000000000800002004000000020040000000000000801002000000000020040000000200000800000000008010000040000000000000001000000008000000000000100200400801000004008000000000080100200400001 0x400001000004000010020000000100000000001000000008000020040000000000400000000004008010000040080100200000800002004000000000000080100000000000000004000000000040080000200400001002000000000020000080100000000000000004000010000000000100200000800000000008010020000000100200000001000000008000020040000000000000800002000008010000040000000200000000002004000010020040080100200400001002000008000000000080000000000000002004000000020000080100200400801000000008010020040000100000400001000000008010020000080100200400801
    (by decide) (by decide) (by rfl)

private lemma h_185 : ¬ ∃ cv : Fin 185 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 185, cv j ≠ 0 → t + j.val < 2 * 185 - 1) →
      ∑ j : Fin 185, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 185 2
    0x10008004002001000000400100080000000000000008004002000800000200000000080000010008000002000000800400400200100040040020008004004000000000400200100000040000020008008000001001000400000100000040000020000004000002000000400200200100000000000008004004001000000400000200100000000000000004004001000800000000000080080020000010008000002000000800400000100040020010000000000002000800400000100100080000010000008004001000800800000000100040000010000008004002000800000400000000080000010010008002001000800800200200000080000020008008002002000000000200000100080040010008008004002001000400000200080040000010010008002002 0x10008000002000000800000000100100000020010000004000001001000000200100000080020000010004002001001000400400000000000000010000008004000000000400400200100000000010008008002002001000400400000000080040010000000004000000800400000100080080020020008008002001001000400200200100080020010008008004001001000000000200080040000010008000000002000800800400200100000040010010000000000000800800000200080040020000010008002002000000400400100000080020020000008002001000800000000200080080020020010008000002000800000400200000080000010010008004001001000000000000000040040010010004004002000000400000100100040020000000000000002
    0x20020008000004001001000400000200080000040010008000004000001000800200100100080000020008008000000000000400200000100040000010000000002000000800400000000080000040020008004000002001000400000200000080000000008008004001000800800200100000040000020000000004002001000800400000000040040010000004000002000000000400000100000040000000000000001000800000400000000080000010008000002001001000400200200100000020000000008004002000000800000200080040040000000000000001000800400200100000000020020010008004002001000400200100080040040020000004002001000000800200100100000020020000008002000000000400400200000040000010000004004000 0x8004004000001000400400000080040040020000008000001001000000400200100080000010010008002002000000400400000000000040010000000000000000800400400100100080040010000008004001000800000400100100080020000008004002000001000400200100000040040020000004000000000000000000100100080040010000008002001000000000400100100040000010008000000001000800800200100000000000020000004000000001000400000000080080040010010000002001000000000000000000080020010000004004001000000400200200100040020000000004004002000800800200000080040020020010000002001000800000200000000040000010010000004002001000400000000080080020000008000004000
    (by decide) (by decide) (by rfl)

private lemma h_186 : ¬ ∃ cv : Fin 186 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 186, cv j ≠ 0 → t + j.val < 2 * 186 - 1) →
      ∑ j : Fin 186, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 186 1
    0x100200000001002004008010020040000000000000001000004008000020040080100000400800002000008010020040080100000400800000004008010000000000000000000001002000000000020040080100000400001000004000010000000080000000400801000004000010020000080100200400000002000008010000000080000000000001002004000010020000080100000400800002000008010000040080100000400000000004000010000000000100000000001002004008010000000000100200400801000000008010020000000000000000000002004008010020040000100000000001002000008000020000080100200000001 0x80000200400001002004008010000000080100000400801000004008000000000080000200000801000000008000020040000000000400000000000008000020000080000200000801000004000010020040080000000400001000004000010000040080000200000801002000000010020000000000000400801002004008000020000000100000400801000004000000020000000100000000800002000000010020000000000200400800000004008000020040080100000400000002000000000020000080000200400000002004000010020040000100000000801002000000000020000000100000400800000000000010000040000100000000801
    0x40000100000000800002004000000020000000000000400000002000000010000040000100000000000000000008000020000080100200400800002004008000020000000000200000800000000008010020040080100000000800000000000000000000080000200400800002004008010000000000100000000001002000008000000000080100200400000000004008000000040000000000400801000004000000000000000000200000801000000008010000000000000200400800000000008010000000080000200000000002004000010000000000000000400000002000000000000040080100200400001002000000000020040080100000400000 0x100000400001000004008000000040000000000400000002000008010000000000100000000001002004000010020040080000200000801000000000000020040000000000000001000000000010020000080100000400800000000008000020040000000000000001000004000000000040080000200000000002004008000000040080000000400000002000008010000000000000200000800002004000010000000080000000000801000004008010020040080100000400800002000000000020000000000000000801000000008000020040080100200400000002004008010000040000100000400000002004008000020040080100200400000
    (by decide) (by decide) (by rfl)

private lemma h_187 : ¬ ∃ cv : Fin 187 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 187, cv j ≠ 0 → t + j.val < 2 * 187 - 1) →
      ∑ j : Fin 187, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 187 1
    0x40040010000000000001001000800400200000080040010008000000000000000400200200080080000020008000000001001000000000100080080000020008000002000000800400000100080040000010010000004001000000800200100080000020020000008000001001000000000200000080020020008000002000001000800000000000040040010008000004001000800800000200100000000020000000004000000800800200000100000020010010008000001001000000200000080080020020008008000002000800000000200080040000020010004000001001000400400000080080020000010000004001000000800400000080040000000010008004001000800400400000100000020020010000000002001000000000100080080020020000000000002 0x80020010000000002001000000000200000080080000010008004002000001000000000200000080000010000004004002000000000000000000040020010010000004000000000400000100100080000000000008004002000800400200200100040000020008004000000001000000200000100000020000010008002001000000400200200100000020000010004004001001000000400100100080040000000004002002000800000200200000000020000000008004002000800800000100000000020000000000004000000000400200200100040040020008004002002001000400200200000080040010008004000000000000400400100080040020000010000004002000800400400200080000000020000008000001000800800000200080080000010010000004002
    0x80040000000000008000000001000800200100100080040000010004002002000000000200100100080000000008000004002000000400000200000000040000008000000000000800400200100080080000010008004002002000000800400000100040000020010000002000000800800200200000000020000010004002001000000800200100100000020020000004000002000800400200200100000020020000008004001001000400000100000000000020010000002002001000400400100000000040010010008004001001000800400100080040000020010004000000000000000200100000080040000010004004001000000000400200080080040020008000002001001000000200100000040020010000004002001000000000400200100040000000008004000001 0x40000008000000000001000800200100000080000000010008004000001000400400100100080000000000000004001000000000000000100080040000010000004000000000400000100000040040000008000000000001000000200100000040020020008008002000001000000200200100000020020000000000001001000400400100100000020000000008004002000000800400200080040020000000004004001000800800000100080040000010000004004000001000800000000080040040010000008002002000800400400100080040020000000008002002001000800000000000080040010008008000002001000000400100000000040010000000000001000000800200100000000000000000004004002001000000400200100040020020000004002001
    (by decide) (by decide) (by rfl)

private lemma h_188 : ¬ ∃ cv : Fin 188 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 188, cv j ≠ 0 → t + j.val < 2 * 188 - 1) →
      ∑ j : Fin 188, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 188 1
    0x20000080100200000800002000008000020040000000200000801002000008010000000080100000000001000004000000000000000000000000000000004008000020000000100200000800002004008000020040000100200400000002000008010020000000000000400801002000000010000000000000000400001002004008010020000080000000000001002000008000020040000000200000000002004000000000040000100000000000002004008000000040080000000400801002000000000000000080000000400000002004000010020000000000200400801000004008010020000080100000000800002004000000000000080100000000801 0x20040080100200400800000004008010000040000000200000001002004008010020040080000000000801002000008000000040080000000000001002004000000000000000100000000801002000008010000040080000000000000002004000010000040000100000000001000000000000000000080000200400800002000008010000040000000200000001000000008000020040080000000000800002000008010020040000000200400800002000000000020040000100000400000000000008000020040000000000000801000004008000000000080100200400801002000008000000000000100200400801000004000010020000080100200400001
    0x10020000000100000400800000004008010020040000100200400000000004000010020000080000200000801000000000010000000080000000000800000000000000020000080100000400000000000008000020040000000000000001002004008010020000080000000000001000000008010020000080100000000001002000008010020040000100000400801000004000010000000000000200400801000000000010020000080000200400001000004008000000000000100200000000002000000000020040080100200000801000004008010020000000100200400800002000000010000000000000000000800000004000010000000000000000400801 0x100200400000000000008000020000000000000400800002000008010000000000000200000000000004008000020040000100200400001000004000010020000080100200000800002000008000000000080000200400001000000008010020040080100200000800000004008010020000000100000000800002000000000020000000000000400800002004000000020000000000000000801002000000010000040080100200000800002004000000020040000100200400000000000008000000040080100200400000002000008000020000000000000000800000004000010000000000100000400000002000008010000000000000000000001
    (by decide) (by decide) (by rfl)

private lemma h_189 : ¬ ∃ cv : Fin 189 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 189, cv j ≠ 0 → t + j.val < 2 * 189 - 1) →
      ∑ j : Fin 189, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 189 1
    0x200080080040020010004000002000800000200200000000000020000004004001001000000000000000000000000010000004001001000400200200080080000000000004000000000800400000200100000020020008004002001001000800200200080000000020010000000002000000000200000000080040010008008004001001000800200000000000040000010000004000001000400000200080000020010008004000002000000800400200100080020020000000004000000000000200000100000000000000008002001000800400200100080040000000000000000002000800800000000080040020010008008000001000800800200000100040020020010008002000001000800200200000040020000010000004000000800000200100000040020020008008000001 0x200000080000000008008000001000000800200000000080040000000008002001001000400000200080080020000000008002001000000000000000080000040000000004002001001000000200000080000000000008008002002000800000200100000080040010010000004001001000800000100100080000010008000002002000000400200200100080020000000004000001001000800000100000040020010000004000000001000000400200100040000020010004002000000000800200000100000000000008000000002000000400200200100040020000000000004000001000800200000000000020020010008004000000000400200100080080040020000004004000000800400400200100080040000000004002001000800800400000100000040010008008002001
    0x200000000000000000008000000000000000400400200100080040010008004002000001000800200000080080000020000000004001000800800400200100000000020008004004001001000400200000000080020000010000002000001000400200100000000000000000004004001000800400000200000080040020008004000001000000800200100100040020000000004004002000000000400200000040000010000004000000001000400000200100000040010010000002002000000000000100100080020000000004000000000800800400000080000040000010004002000000800000200000000040000010000004004001000800400200200100040040010010004002000000000000200000100040040020010000002001000800000200100100000020020010004002002 0x80040000000000004002001001000400000000080080000020010000000001000000800000200000080020010000008000002000000000400000080000020010008000004001000000800000100100000020020010004000001000000800400200000080020010008000004000000000800200000000080040020008004000000001000400200200000000020010000000002002001000800400000080000040010010004000001001000800000200100080000010000008000000000800800400100080000000020010000002000001000400000100000080020020008000000001000800800000100100000000000000000000001000000800400200080040000020010000000002000800000000000080000040000000008002000001000800400200000000040010010008000002
    (by decide) (by decide) (by rfl)

private lemma h_190 : ¬ ∃ cv : Fin 190 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 190, cv j ≠ 0 → t + j.val < 2 * 190 - 1) →
      ∑ j : Fin 190, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 190 1
    0x8010000040080100200400000002004000000020040080100000000800002000000010000040080000200400800000000000010000000080000000000801002000008000020040000100200400801002000000010020000080100000000801000000000010020000080100200400801000004008010020000080000000400800000004000010000040000100000000001002004008000000000080000200400000000000000000020040080000200400800002004008010020000000000000400800002000000000000040080000200000000000000000010020000080000000000801000004008010020040000000200000001000004000010020040000000200000801 0x8010020040080000000400001002004008010020000080000000000001000004000000020000000000000400800002004008010000040000100200000800000004000010020040080100000400000000004008010020000080000200400800000004008000020000080100200400800000004008010000000080000200000000000004000010020000080000000000800000004008010000000000000200000001000004008000000040000000000000000002004008010020000000000200400000002000000010000040080100000000001000000008000000040080100200400000002004000010000040080000200000001002004000010020040080100000400001
    0x4008000000040000100200000001002004008010000040080100000000001000004008000020000080000200400000000004000000020000000000200000000000000008000020040000100000000000002000008010000000000000000400801002004008000020000000000000400000002004008000020040000000000400800002004008010000040000100200400001000004000000000000080100200400000000004008000020000080100000400001002000000000000040080000000000800000000008010020040080000200400001002004008000000040080100200000800000004000000000000000000200000001000004000000000000000100200400000 0x40080100000000000002000008000000000000100200000800002004000000000000080000000000001002000008010000040080100000400001000004008000020040080000200000800002000000000020000080100000400000002004008010020040080000200000001002004008000000040000000200000800000000008000000000000100200000801000000008000000000000000200400800000004000010020040080000200000801000000008010000040080100000000000002000000010020040080100000000800002000008000000000000000200000001000004000000000040000100000000800002004000000000000000000000400000
    (by decide) (by decide) (by rfl)

private lemma h_191 : ¬ ∃ cv : Fin 191 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 191, cv j ≠ 0 → t + j.val < 2 * 191 - 1) →
      ∑ j : Fin 191, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 191 1
    0x8010020040000100200400000002000008000000040080000000400800002004000010000000000100200400800000004008010020040080000200400000002004000010020000080100000000000000000000010020040000100000000800002004000000000040000000000400001000004008000000000080000200400000000000000000020000080000200400801000004008000000040000000200000000000004008010020000000000000400800002000000000020040080000200000001002000008010000040000100000400001002004000000020000000100200400801002004000000000040000100000000800002000008000000040000000000000001 0x4000000000040000100200400800002000008000020040080100200000001000000000010020000080000200000800002000008000020000000100200000801002000000000020040080100000400800000000000000000040000000000400800000004000000000000080000200000801000004008010000000080100000000800002004000000020040080100200400001002000008010000000000100000400001002004008010000000080000200000800000000008010020040080000000400001000000008000000040080000000000001002004000000020000000000200400000000000008010020040080000200000000002000008000000000000100200000801
    0x2000000010020000000100000400800002004000010000040080000000000001000000008000020000000100200000800002004000000020000080100200000801002004000010020000080000200400800000004000000020000080100200000801000000008000000000080100000000800000004000000020040080000200400001000004000000020000080100000400800000000008000000040080000200000000002000008010000000080100000000000000004008010000000080000000000000002004000000000040000100200400800000000008010000000080000200400001002000008010020040000100000000800002000000010020040080000200400801 0x8010000040080100000400000000000000010020000000000200400800000000000000020040080000000400000000000008000020040000000000400001002004008000020040000000200000801002004008000000040080100000000801000004008000020000000000000400000000004000010020040080100000400800000000008010020000000000200400801000000000010000000000100200000801002000000000000040080100200400001002000008000000000000100200400001000000008010000040080000000400800002004000000000040080000000400801000000000010020000000100200400800002000000010020040080100200000001
    (by decide) (by decide) (by rfl)

private lemma h_192 : ¬ ∃ cv : Fin 192 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 192, cv j ≠ 0 → t + j.val < 2 * 192 - 1) →
      ∑ j : Fin 192, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 192 1
    0x4008010020000080100200000001000004000000020040000000200400001002000008000000000080100200400000002004008010020040000100200000001002000008010000040080000000000000000000008010020000080000000400001002000000000020000000000200000800002004000000000040000100200000000000000000010000040000100200400800002004000000020000000100000000000002004008010000000000000200400001000000000010020040000100000000801000004008000020000080000200000801002000000010000000080100200400801002000000000020000080000000400001000004000000020000000000000000800 0x2000000000020000080100200400001000004000010020040080100000000800000000008010000040000100000400001000004000010000000080100000400801000000000010020040080000200400000000000000000020000000000200400000002000000000000040000100000400800002004008000000040080000000400001002000000010020040080100200000801000004008000000000080000200000801002004008000000040000100000400000000004008010020040000000200000800000004000000020040000000000000801002000000010000000000100200000000000004008010020040000100000000001000004000000000000080100000400800
    0x1000000000000020040080100000000001000000000000020000080000000400000002000000000000000080000200000801002004008000020000000100200000801000004008000020040080000200400000002000000000020000080000000400000002000000000000000080000000000001002004008010020040080100000400800002000000010020040000000000000801000000008000020000000100200000001000000000010020040080000000400800000004008000020000080000200000000000000008010020040080000200000001002000008000020040000000000400000002000008010020040080100000400801002000000010020000000100200400801 0x8000020000080100000400800002000000010020040080000000400001000000000000000040080000000000800002004008010000000000100000000000000004000010000040080000000000001002004000000020000080000000000000002000000010000000080000000000801002004000000020040000100200400800002000008010020040080000000000801002000000010000000080000000000800002004008010020040000100000000001000004008010020040000100200400801000004000000020000080000200400000000004000000000040000000000000800000000000000020040000100000400001002000000010020040080000200000001
    (by decide) (by decide) (by rfl)

private lemma h_193 : ¬ ∃ cv : Fin 193 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 193, cv j ≠ 0 → t + j.val < 2 * 193 - 1) →
      ∑ j : Fin 193, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 193 6
    0x1000600060003000400030005000600000005000100010001000200010001000200020003000200000001000300010004000200020001000500060001000200060003000200030002000100020002000300010001000100040004000600010002000400020000000100020004000200020006000500060006000100030003000300020003000400030005000100010001000300030004000000030001000200020003000200000000000400050003000500050006000400050004000100020006000400020004000000000001000200050006000000050001000500060004000000000002000400050002000400010002000400060003000300050001000000010005000200050000000200030001000400050003000300030000000600040000000300040002000600010004000000030003000000060003000100020000000300030003000200010004000500000006000100020002000000050001000300010006000100060002000100000004000000010003000500060000000200020002 0x3000400010004000500040002000500030002000400000006000300010006000600030002000300010002000600000002000200020004000100060002000500030006000000040005000500050004000100040003000100040002000300000002000100060005000200060000000500020001000500030001000400020000000500000000000100020004000600040006000600060005000500030002000100040005000000040006000000020002000300060002000000040004000200020006000400020002000200000002000400000002000100050006000400060003000000000000000000060004000200020005000000020003000200020001000200020003000300000005000500060005000000030000000000050006000400040001000300050002000000060001000500030005000600050004000000040004000000060005000300020001000300060004000000030000000000010002000400000005000400050003000100020002000200000005000100030004000400040002
    0x50005000100000004000600010006000600050002000000030004000100050004000300020006000600000003000300060000000000040003000100060003000200000003000300050004000000040004000400060006000200050002000400040002000500020002000600030005000500030005000200030001000300030004000000010005000000050000000600000000000200060003000400060002000000010004000500020001000000060002000400050006000100000006000100010006000600050002000400010006000600060006000600060006000500020005000500010003000400010003000100030003000100010004000500060006000000040006000200060003000200030005000000040005000200020005000300060002000500030002000100000004000400050005000000050004000600010004000200050006000000030001000200000002000500000004000000010001000200020002000400010004000200060005000300060002000200000004000300050000 0x10003000300060002000100000004000400030001000000020003000400030002000600040003000200030000000400060003000400060006000200060005000400050004000100050004000200030004000200060006000200020006000200020006000200050006000000020003000300060000000100010003000600020005000200050001000100040000000600040002000300000006000200060005000300000000000200000006000000000006000500060006000100000003000000040006000100030002000400040003000000000004000000050003000000040003000200050004000600060006000300050000000100000002000100020005000200030002000300010001000600030002000200050001000500060005000100030001000600020006000000060002000000000000000300040003000200000005000100060002000000050005000500050006000100060006000600020001000400010001000100000005000500030004000300020000000100050000
    (by decide) (by decide) (by rfl)

private lemma h_194 : ¬ ∃ cv : Fin 194 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 194, cv j ≠ 0 → t + j.val < 2 * 194 - 1) →
      ∑ j : Fin 194, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 194 2
    0x1000400200200100040020020008004002000000800400400000080080000020008000000000001000800400000000040020010010004000001000800800000200100040040010008000000002001000800000200100080000020008000002002001000000400000100040020010000000002000000000400200000000040000020008000002001000800800400000080040000000010000004001000800800200100080040020020008004004000000800800200100100040040010000004000002000800800000200000000020010010000004002001000000400100080080020010008008000002001000800200100080000040020008004000001000800000200200080000020020010004000000001000800400100000000000020000000000002001000000200000000080000010010004002001 0x4000000000000000100000000020020010004002001001000400000100100000000000000008000001000800400200200100040020000000008002000000800800000100080000020010010008000000000000800400000000080000010000004000001000000000200000100040000000008004004001001000400200100100080000020010000004002000000800000100100080020010008004004001000800400200000100040020010008008004001001000000000200000040020000008008004000000000800000100100040020010008008000002000000800200100000000020010000000002002001000400000100080040000000010008002002000800000400100080000000010008004002002001000400200200080000000000008004004001000800400200000080000000020008008004001
    0x8000000000000400200000080000000020010000000002000000400000000000000040020000004000000000000800400100000000000000008000000002000800400000000000000020010010000004001000800000000100080080040020000000002002000000400400000080000040000000008000001001000800000200000080000000008008000002000000000200200080000020020008008004000001000800200000000000040020000008004002001000000200100080040000020000008000002000000800000000080000020010000008000002000800800400200000040040010008008000001001000000000200100040000000008004002001000000400200200100000020000010008000002001000400400100100040000020008000002001000000000200000080080000010000008002001 0x1000000400200200080080000010010008002001001000400000100000040040010010008000001000000400200200000040020010010004004002000000000000200000040020010008000004000000000800000000080040040020008000004002000000400400000000000020010008000000002000000800400200000080020020008000002001001000000200200000000040000008008002002000000000200000000080000020008004002000001000400000200100080000020008004000002000800000000200100080040000010000002000000800800000000000080000010000000004001000800800200000080000000010010008000000001000400000200080000020000010000000001000000000200200080000040000008008000002000800000000200000080020000000000004001
    (by decide) (by decide) (by rfl)

private lemma h_195 : ¬ ∃ cv : Fin 195 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 195, cv j ≠ 0 → t + j.val < 2 * 195 - 1) →
      ∑ j : Fin 195, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 195 1
    0x4000000000000000100000000800002000008000020040000100000400800000004008010020040000100200400800002004000010000000000000200000800002004000010020000000100000400000000000000000000000080000200400801000004000010020000080000200000801000004008000000000080100000000801000000008010000040000100000000000000004008000020000000100200400001002000008010000040000100000400001000004008010000000000100000400800002000008000020000000100200000800002004000010020040080100000000001000000000000020040000100200400001000000008010000000080100000400801 0x400001002000008010020040080100000400800002000008010020000080000200000000002004008010020040080100000000800000004008010020040000100000000001000000008000020040080100000400800000000000000000000000100000000000000000000010000000080000200000000000004000000020040080000000000001002000000010020040080100000000800000000000000000040000000000400000000000000000000000080000200400000002004008000000040080000200400001000004008000020000080000200400000002004008010000000080000200400001000004008010020000000000000400801000004008010020040000100000000001
    0x200000801002004008000000040000100000000000002000000010020000000100200400801000004008010000040080000000400800000004008010000000000100200400000000000000010020040080100000000001002000000000000000080000000400801000000000000020040080100000000800002000008010000040000000000400801000004008010020000080100200400801000004008000020040000100000000800002004000000000000000000200400800002004000000020040000000200400000000000000000020000000000200000801000000008000000000080000200000000002000008000000040000000200000801002000008010020040000100200400801 0x2000008010020000080000200000000002000008010000000000100000000001000004008000000040000000200400801000004008000020040080000200000801000004008000020000000100200000000000000000010000040080100000000000002000008000020000000000000000001000000000010000000080100200000000002000000010000000080100000400001002000000000000000000000200400000002004000000000000000000000400000002004008000020040000000000400001000004000010020040000100000000800000004000010020040080100200400800002004008010020000080000000000001002000000010000000080000200000001
    (by decide) (by decide) (by rfl)

private lemma h_196 : ¬ ∃ cv : Fin 196 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 196, cv j ≠ 0 → t + j.val < 2 * 196 - 1) →
      ∑ j : Fin 196, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 196 4
    0x8002000c00400000020008004000800300000040000003000c003000c002000000100100030000000000400200100010004003000c003000c003001000100100020008004001000300080000004001000c003001000000040010004003001000300080040008002000c003000800300100000004002000c00400000020010004000000000000030008000000c00000080030008000001000300080040008000000c00100000000008004000800000000000004002000c0040010000000c002000c00300000040008004000c00300000040008002000c0030004000000c001000800300080030008004000c0020004002000c00100080000000003000400400000020000000000c003000000100000010000002001000200000040004003000c0020004003000000300080040004000000400300080010000003000c004000c000001000200000040004004001000000040010000003 0x8004000c0030004000000c004000c003001000200040040004000000400300040020008000000000300000040004002001000300000040004002001000200080000010000000c000000000300000020000002000000300100020010000000000100000040010002001000100080000008002000c004000000200080040004002000c0010008001000400400000010008004000c002000c0020004000000400100040040000000000400300000020000004000c0020004001000c001000c00300040000008002000c0030004001000c001000c000000c00100040020000003000800200080040004004001000300040030008003000c00100000040010000001000400040040008001000800200100020008002000000100080020008003000000200100040004000000400300000000000000000c00400100010004003000c00000040030008000001000300000040000001000c003
    0x300100010008002000c0010010004000c00300080010000004000800100100040000000000800000100040008000001000200040020008003000800300100020010000000c00400040040008001000000100100010010000001000000000010004000001000200080000010004000c00400100000008001000c0000004003000800300100010008003001000300000000008000000c002000400000080030008003000000200000010004002000000000000020010000000c00000100010004004000c0000008004001000300080040004004000000400100000008000001000400080000008004000c00400040040000003000000100040010010004000000400040030004001000c00000100030000001000c002000800100080040000003000c003001000100100000004003000c00200100040004004000c00200000040000001000c0000004003000c004000c00300080030004004 0x100040000000001000800000000000004004000c003000000100080010010002000c00400080020004002000000000000010008003001000400040030000001000400100080020004002000c0000010000000400400100010000004000800000000020008002000c003000c004001000300000000000003000800200040040004000000c002000400200000030004001000800100040010000001000400100040020000001000c004000c0020000004001000400080020010003001000400000010008003000c001000800200080000000004000c004000c00100100010000003000c0030004001000c004000800000100040000000000400100040030000003001000400100030008002000c0030010003000c002000c002000c0040000001000c001000c0000000001001000400040000008000000800100040000008001000c00400000010008001000000000100040000004
    (by decide) (by decide) (by rfl)

private lemma h_197 : ¬ ∃ cv : Fin 197 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 197, cv j ≠ 0 → t + j.val < 2 * 197 - 1) →
      ∑ j : Fin 197, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 197 1
    0x200000800002004008000000000000100200000800000000008000020040000000000400800002000000000000000000100200400001000000008010000000080100000400801000004008010020000080000000000001002000000000020000000100200000800000004008000000040000100200400801000000008010020000000000200000801002000008000020040080100200400800002004000000020000080000000400000000000000010000040000100200000801000000000000020000000100000400800002000008000020040080000000000000000004000010020040080000200400000002000000010000000080100200400801000004008010000000000000000000801 0x100000400800000004000000000040080100000000800000004000010020000080100000000800002000000010020000000000000400800002000000010020000080000200400801002004000010000040000000000000000000000000010000000080100000000000002004008000000000080000000000000000000008000020000080100200400800002004008000020040080100200400001002000000010000000000100200400000002004000000020000080100000400801000004008010000040080100000000000002004008010000040080000000000001002000000010000040000000200000801000000000010020000080100200400000000004008000000040080000200400001
    0x80000200400801002000000010000040000000000000800000004008000000040080100200400001002004000010020000000100200000001002004000000000040080100000000000000004008010020040000000000400800000000000000020000000100200400000000000008010020040000000200000800002004000010000000000100200400001002004008000020040080100200400001002000008010000040000000200000801000000000000000000080100200000801000000008010000000080100000000000000000008000000000080000200400000002000000000020000080000000000800002000000010000000080000200400800002004008010000040080100200400000 0x800002004008000020000080000000000800002004000000000040000000000400001002000000010000000080100200400001002000008010020000080000200400001002000008000000040080000000000000000004000010020040000000000000800002000008000000000000000000400000000004000000020040080000000000800000004000000020040000100000400800000000000000000000080100000000801000000000000000000000100000000801002000008010000000000100000400001000004008010000040000000200000001000004008010020040080100200000801002004008000020000000000000400800000004000000020000080000000400000
    (by decide) (by decide) (by rfl)

private lemma h_198 : ¬ ∃ cv : Fin 198 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 198, cv j ≠ 0 → t + j.val < 2 * 198 - 1) →
      ∑ j : Fin 198, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 198 1
    0x400050004000400060005000600010005000200030005000000040005000400040003000100010003000400060006000300060004000500040004000200020005000600020001000400050004000100020001000100010002000500010004000300060002000400050003000400020000000200000003000400010005000500040001000100000005000000060004000300050005000300030001000200060001000400020001000400020004000600030002000600060002000000030003000200050001000000030004000000030006000200000006000600040005000400020004000200050003000200020003000100040000000400050001000100020001000400020001000200020004000500020004000100050003000600060004000200030003000400020005000100060006000400010000000600050002000400050000000300010005000100000006000200020006000600030005000500030005000000020005000100040005000600020002000100000003000300050006000500000001000300020001 0x400060004000000000003000100040006000400060002000200000006000300050003000600040005000000010004000100020005000100060002000000060006000300000002000100010003000000040001000400000005000500040004000000020006000400060001000200000003000000020003000300050000000400010002000300050006000600030006000000010001000400020005000600020003000500010006000100060001000300000000000400010006000100030002000600060002000100020005000000030005000100040005000300000003000400050000000300010001000100030001000100030005000100000005000100040005000500050005000600060006000400010006000100000002000300030000000100010003000600020001000000060000000300050002000400030004000100000005000100060005000200060000000000060002000200050003000000030005000100000003000300020002000600000001000300030001000400010002000300040005000500030001
    0x5000300020006000500020001000400000006000200020000000600060002000500010002000500020000000400010002000000030005000000010004000000050002000200000003000100040000000500050002000200040006000200060006000400050003000600000005000500060000000300050000000500060001000100010001000500050006000600020004000000060004000200000005000100060000000100040006000000030000000300020001000100000003000000040005000400030000000500020002000100030003000300030004000100040002000100060001000100030004000600040003000200050002000400040006000400050001000200000005000000060004000500040004000000020005000000040004000100050003000200050002000500050006000400010005000600000003000000040004000300010003000200030000000400040004000600040002000300040005000200000002000000040002000200000003000500010002000000000005000500010004000500050006 0x10002000200050006000300060004000100010006000100040004000200030006000400020001000100000005000400050004000500030003000400050000000200060001000300010004000000000000000200040003000600020002000300020005000200060004000000010002000300060000000300020004000200040006000600030001000600040006000000000000000200060001000300010000000300040000000300050002000600000006000600040002000000010001000300060002000600050002000500050006000500050000000300000005000300020004000300010004000400050002000100020002000300050006000000000001000500000004000400000003000300060001000000020001000600000003000600050001000500050000000100040005000600020002000400040005000300060001000300010002000100050003000300050001000400020002000400000003000300040002000200020000000200020002000300040006000200000004000200020001000300040006
    (by decide) (by decide) (by rfl)

private lemma h_199 : ¬ ∃ cv : Fin 199 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 199, cv j ≠ 0 → t + j.val < 2 * 199 - 1) →
      ∑ j : Fin 199, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 199 1
    0x200400800002004008010000000080100000000000002004008010020000080000000000001000004000010020040080100000000000000000008010020000000100200000800002004008000020040080000000000001002000008000000040080000200400801002004000000020040080000200000001000000000000020000080100200000000002004008010020040080100200000000000004000010000040080100200400801000004000000000000000000200400000000000000010020040080100200400000000000008010000040000000200400001002000008000020040080100200400000000004000000020040080000200400000000004000000000040080100000000801 0x40000000200400001002000008010000000000100200000001002004008010000000080100200400001000004008000020000080000000000001000004000000020000080100200400001000000008000000000080000000000000000000000000000000080100000000001002004000000020000080000000400000002004000000020000080000000400801000000000010020040000100200400001002004000010000040000100200400000002004008000000040080100200000001000000000010020000080000000400800000004000010020000080000200400800002000008010020000000100200400000002000000010020040000000200000801002000008010000040080100200400001
    0x20000000100200000801000000008000000040000100000000001002004000010000040000000200400000000000008010020040080000000000801002004008000020000000000000400800002004008010000040080100200400801002000008000000040080100000400800002000008000020000080100200400800002000008000020040080000000000001002004008010020040080100000400001002000008000020040000000000000801000000000010020000000000200400000002004008010000040080000000400800000000000000000040080100200400800002004008010020040000000000400000000004000000020000080000200000800000004000010020000000000200400801 0x100200400801000000000000000040000100200000801002000000000020040080000000000001000004000000000040000000200400001002004000000020000080100000400000002004008000020000080000000000001000000008010020040080100200000000002004000000000000080100000400001000004000010020040000100000400001002000000010000040080100000000801002000000010020040080000000000801002004000000020040080000200000800000000000000000000080100000000000000004000010000000000000200400001000000000010000040000100200400801000004000010000000080000000000801000000000000000040000100200000001
    (by decide) (by decide) (by rfl)

private lemma h_200 : ¬ ∃ cv : Fin 200 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 200, cv j ≠ 0 → t + j.val < 2 * 200 - 1) →
      ∑ j : Fin 200, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 200 1
    0x20000000000000400800002004000000000000080100000000000000000008000000000000000200400800002000000000000000000000000000801002000000010020000080100000000801000000008000020000080100200400000002004008000020000080000200000001000000008010000040080000200400000002000008010020000000100000000000000000000000000000000000000400001000000000000000000080100200400001002000000010020000000100000400000002004000000020000000100200400800000004008000020040080000000400001002000008000000000080100200400000002004000010000040080100000000800002004000010000040080000200000001 0x20000000000000400000000004008000000040080000200000000000004008000020000000100200000801002000000010000000000000200400801000004000010020040000000200400800002000008000020040080000000000001000000008010020000000100200000801000004000010000040080100200400000002004000000020000000100200000801002000008000020040000000200000000000000008010000040000100200000800000000000000000000000100200000000000000008010000040080100200400000002004008000000040000100000000000000004008000000040080000000400800000004008000020000080100000400000000004008000020000080000000000801
    0x10000000080100000400800000004000000020000080000000000801002000008000020000000100200000000000004008010020040000000000400801002004000010000000000000200400001002004008000020040080100200400801000004000000020040080000200400001000004000010000040080100200400001000004000010020040000000000000801002004008010020040080000200000801000004000010020000000000000400800000000008010000000000100200000001002004008000020040000000200400000000000000000020040080100200400001002004008010020000000000200000000002000000010000040000100000400000002000008010000000000100200400800 0x80100200400800000000000000020000080100000400801000000000010020040000000000000800002000000000020000000100200000801002000000010000040080000200000001002004000010000040000000000000800000004008010020040080100000000001002000000000000040080000200000800002000008010020000080000200000801000000008000020040080000000400801000000008010020040000000000400801002000000010020040000100000400000000000000000000040080000000000000002000008000000000000100200000800000000008000020000080100200400800002000008000000040000000000400800000000000000020000080100000000800
    (by decide) (by decide) (by rfl)

private lemma h_201 : ¬ ∃ cv : Fin 201 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 201, cv j ≠ 0 → t + j.val < 2 * 201 - 1) →
      ∑ j : Fin 201, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 201 1
    0x200080040000010008004002001001000800200000000000020020008004004001000000800400100000000020010010004002000000800000200200000080020010008004002000001000400200200080000020020000004004001000000400400100100040000020010008004002000000800400100100080000000000004000002001000000000000100080020000010008002001001000400400000000000040000010004000002001000000200200100080020020008004002000000800000000000100080040010010000004002000800800400100080000020020000008002000001000000400100000000000020008008002000000000800000200100040000000008004002002000800800400100080040020000000004002001000000800000000080040000020008004004000000800800200100100000000020000000000000 0x200100080020020008000004002001000000000000080080040000000000000001000000000400000100040000010000000002002001000400400000100000020000000000002001000000000400100000000020000008008004002000800400200000000080040020010000000002001000800000200080040040020000008002002000800000000000100000020000010000004001000800400400100000040040010010004004002000800000400000000000000010010008004000000000800000200080000000000000004004000001000800200000080000040000010004000001000000000400000100080020000010004000000000800400400200000000040020010000002001000800400200000100080020000010004000002000800800400000100080040000010000000000001000400400200080000040020000000000000
    0x200200000040040010008000004001001000400200100100080020010010004000000001000000000000000080000000008004000002001000800200200000000000010000008002001000000400400100100000020000000004004001000000800000200100000020000008004004001000800800200100080000000000000008002001000800000000100000000040000008008004000001000800000000000000040000010000004002000000400000100100040040010010000004001000800800200200000000020020008008000002000000000000200100080020000000004000000000000000200100000080020000000004004000000000000400200000040040020000004002002000800400000100080080020000008000000001000800400000200100040000010008004004001000800400000000000040040020000004002001 0x80020020008004004000000800000000000000080020020010000000002000000000000100080000020020000008002000001000400200000080040020020000004004000000800400200000100000000010000004004002000800400400100000000040020000000004000000800000000000100080000000008004002001001000800400000080000000010010008000001000000000400000000080040020000000002002000800000000200100000000010010004002002000800800000100100080020000010000000001000800400000200000000040000008004002000001000400200100000080040020010004000000000000000200100100040000000010008002000000800000200000100000040010010004002000000000400200100000040040000000000000000000800800400000100080000010010008004001
    (by decide) (by decide) (by rfl)

private lemma h_202 : ¬ ∃ cv : Fin 202 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 202, cv j ≠ 0 → t + j.val < 2 * 202 - 1) →
      ∑ j : Fin 202, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 202 1
    0x8000000000000100200000801000000000000020040000000000000000002000000000000000080100200000800000000000000000000000000200400800000004008000020040000000200400000002000008000020040080100000000801002000008000020000080000000400000002004000010020000080100000000800002004008000000040000000000000000000000000000000000000100000400000000000000000020040080100000400800000004008000000040000100000000801000000008000000040080100200000001002000008010020000000100000400800002000000000020040080100000000801000004000010020040000000200000801000004000010020000080000000400000 0x8000000000000100000000001002000000010020000080000000000001002000008000000040080000200400800000004000000000000080100200400001000004008010000000080100200000800002000008010020000000000000400000002004008000000040080000200400001000004000010020040080100000000801000000008000000040080000200400800002000008010000000080000000000000002004000010000040080000200000000000000000000000040080000000000000002004000010020040080100000000801002000000010000040000000000000001002000000010020000000100200000001002000008000020040000100000000001002000008000020000000000200400000
    0x4000010000040000100000000800000004008000020040000100200400800002004000000000040080100000000800000004008010000000000100200000801002004008000020040080000000000800002004000000000000080100200000000000000000000000040000000200400800000000000000000040000000000000000002000008010020000080100200400801002004008010020000080000000000800000004008000000040000100200400800000004008000020040000100200000800002004008000020000000100000000800002000000000020040000100200000001000000000000000040080000000400801000000008000020040000000000400001002000008010020040000000000000801 0x10000040080100000400000002000000000000040080000000400000002004000000020000080000000400800002000000010000040080100200400801002000008010020040080100000400000002000008000000000080000200000800002000008010000040080000200000801002004008000000000080000200400801002000008010000000000000000000000000004000000020040000000000400000002000008000020040080100000000000000004008010000040080100200000000000004000000000000000000000400801002000008000020000000100200000000000000000000000040000100000000000000000008000020040000000000400000002000000010000000080000200400001
    (by decide) (by decide) (by rfl)

private lemma h_203 : ¬ ∃ cv : Fin 203 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 203, cv j ≠ 0 → t + j.val < 2 * 203 - 1) →
      ∑ j : Fin 203, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 203 1
    0x8010000040080100200400801000004008010020000000100200400801000004000000000000080100200400000000004008010000000000000200000001000004000010020000080100000400801000000008010000000080000200400000002004008010020000080000000000801000004008000020000000100000400801002000000010000040080100200400801002004008010020000000100200400800000004008010000040000000000400000002004000000000000080000200400801002000000000000000000100200000000000004000000000040080000000000800002000000010000040080100000000800002004000000020000000100200000000000004000010000000080000200400801 0x4008010000040000000000400800000000008000020000000000000400800000000008000000000000100000400000000004000010000000080100200000000000000008000020000080100200000801000004008000020000080000000400801002000000010020040000100200400000000000000000000000080100200000800002004000010020000080100000000801002000000010020000080000000400001002004000010000040000000200000000000004008010020040000100200000001000000008000000000000100000000801000000000010000040000100200000800002000008000020040080100200000800002004000010020000080100000400800000004008000020000080100200000001
    0x2004000010020040080000200400001002000008010020000080000000000801002004000000020000080000200400000002000000010000000080000000000800000004000010020040080000200000801002004008000020000080100200000801002000008000000040080100000400800002004000010000040080100000000801000000008000020000000000000000000000000000000020040080100000000800002000008000000000000100000400000002004000010000000080100200400000000000000010020040000000200400800000000008000020040080100200400001002000000000000040000100200000800000000008000020000000000000400001002000000010020040080000000000001 0x10020000000000200400000000000000010000000000000200400000002004008010020000000000000400001002004008010020000080100200400001002000008010000000080000000400801000004000010020040080100200000801000000008010020040000100000000001000004008010020000000000000000801002004008010000040080000200400800000004008000000040080000200400001000000008000000040080100200000000002000000010020040080000200000000000000000010020040080100200000801000004008000020040080000200000001002000000010000040080000200000001002004000010020000000100200400000000000000010020040080100200000801
    (by decide) (by decide) (by rfl)

private lemma h_204 : ¬ ∃ cv : Fin 204 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 204, cv j ≠ 0 → t + j.val < 2 * 204 - 1) →
      ∑ j : Fin 204, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 204 1
    0x4008000020040080100200400800002004008010000000080100200400800002000000000000040080100200000000002004008000000000000100000000800002000008010000040080000200400800000004008000000040000100200000001002004008010000040000000000400800002004000010000000080000200400801000000008000020040080100200400801002004008010000000080100200400000002004008000020000000000200000001002000000000000040000100200400801000000000000000000080100000000000002000000000020040000000000400001000000008000020040080000000400001002000000010000000080100000000000002000008000000040000100200400800 0x2004008000020000000000200400000000004000010000000000000200400000000004000000000000080000200000000002000008000000040080100000000000000004000010000040080100000400800002004000010000040000000200400801000000008010020000080100200000000000000000000000040080100000400001002000008010000040080000000400801000000008010000040000000200000801002000008000020000000100000000000002004008010020000080100000000800000004000000000000080000000400800000000008000020000080100000400001000004000010020040080100000400001002000008010000040080000200400000002004000010000040080100000000800
    0x1002000000000020000080000000400000000000000000020040000100200000000002004000010000040080000000400001000004000010000040000000200400001002004008000000040080000000000000002004008000000040000100200000801002000008010000040000000200400800002004000000000040080100000000001002004000000000040080100200400801002004008000000040080100200000801000000008010000040080000200400001000004008000000040000100000400801002000008010020000000000000400000000000000010020000000100200000001002000000010020040000000000400800002000000010020000000100000000801000004008000020040080000200400001 0x4000000000040000100200400800000000000000020000000100200400801002004000010000000000100200400801002000008000000040000000000000801000004000000020040080100000400001002004000010000040000100000000001002004008000000040080100200400800002004008010000000080100200400001000000008010000040080000200400801000004000010000040080100200400801002000000010020000080100200000001000004000000000000000000200000001000000000010020040080000000400001002004000000020000000000200000001002000000000000000080000200000001000004008000020000000000200400800000004000010000040000000200400801
    (by decide) (by decide) (by rfl)

private lemma h_205 : ¬ ∃ cv : Fin 205 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 205, cv j ≠ 0 → t + j.val < 2 * 205 - 1) →
      ∑ j : Fin 205, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 205 1
    0x1000004000010000040000100200000001002004008000020000080000000400001002004000010020000000100000400000002000000010000040080000200000000002000000000020000080100200400000000000008000020040080000200000000000004000010020040000000000000801000004008000000000080000200400801002000000010020000000000000000000000000000000000000000000000000800002004008000000040080100200400800000004008000020040080000200000001002000008010020040080000000400001000000000000000000000100000000801002004000000000000000000200400001002000008010020040080100000000800000000008000000040000100000000001 0x1002000000010000040000000000400800002000008000020000000000000400801000004000010000040000000200400800002004008000020000080000000000801002004008000000000000100200000000000004008010020040000000200400801002000000010000000000000200400800002004008010020040000100000400800000004000010020000080000000000001000000008010020040080000200000000002004000000020000000100200000000002000008010000040080000200400001002000000010020000080000200000001002000000010020040080000000000801000000008010020040000000000000800000000000000000040000100000400801002004008010020000080000200000801
    0x801000000000010000040000000200000000000000000010020000080100000000001002000008000020040000000200000800002000008000020000000100200000801002004000000020040000000000000001002004000000020000080100000400801000004008000020000000100200400001002000000000020040080000000000801002000000000020040080100200400801002004000000020040080100000400800000004008000020040000100200000800002004000000020000080000200400801000004008010000000000000200000000000000008010000000080100000000801000000008010020000000000200400001000000008010000000080000000400800002004000010020040000100200000800 0x2000000000020000080100200400000000000000010000000080100200400801002000008000000000080100200400801000004000000020000000000000400800002000000010020040080000200000801002000008000020000080000000000801002004000000020040080100200400001002004008000000040080100200000800000004008000020040000100200400800002000008000020040080100200400801000000008010000040080100000000800002000000000000000000100000000800000000008010020040000000200000801002000000010000000000100000000801000000000000000040000100000000800002004000010000000000100200400000002000008000020000000100200400800
    (by decide) (by decide) (by rfl)

private lemma h_206 : ¬ ∃ cv : Fin 206 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 206, cv j ≠ 0 → t + j.val < 2 * 206 - 1) →
      ∑ j : Fin 206, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 206 1
    0x800002000008000020000080100000000801002004000010000040000000200000801002000008010000000080000200000001000000008000020040000100000000001000000000010000040080100200000000000004000010020040000100000000000002000008010020000000000000400800002004000000000040000100200400801000000008010000000000000000000000000000000000000000000000000400001002004000000020040080100200400000002004000010020040000100000000801000004008010020040000000200000800000000000000000000080000000400801002000000000000000000100200000801000004008010020040080000000400000000004000000020000080000000000800 0x801000000008000020000000000200400001000004000010000000000000200400800002000008000020000000100200400001002004000010000040000000000400801002004000000000000080100000000000002004008010020000000100200400801000000008000000000000100200400001002004008010020000080000200400000002000008010000040000000000000800000004008010020040000100000000001002000000010000000080100000000001000004008000020040000100200000801000000008010000040000100000000801000000008010020040000000000400800000004008010020000000000000400000000000000000020000080000200400801002004008010000040000100000400800
    0x400801000004008010020040000000200000001002004000010020040000000000400800002000000000000000000000000000001002004000000000040000100200400801000000000010000000080100200400801002000008010020000000000000400800002000000000020040080100200000000000004008010020040080000200000000002000000000000040080100200400801002000000010020040080000200400800000000008010020040000000200000801002004008010020000080100000400801000004000010020040080100000400001000004008000000040080100000400001002000008010000000000100000400801002004000010020000080100200400801002000000010020040080000000400001 0x2000000000000000080100200400800002000000000020040080100200000000000000000010000000080100000000000000004008010020000080000200400800002004000010020040000000200400801000000008000020000000000200000000000000000000020040080100000400001000000008010000000080000000000800002000000000000000000100200400000000004008000000000000100000400800002000008000000040080100200400001002000008010000040000000200000001002004008000000000080100200400800002000008010020040000000000400001000000008010000040080000000400801002000008000000040080000200400800002000008000020000000100000400801
    (by decide) (by decide) (by rfl)

private lemma h_207 : ¬ ∃ cv : Fin 207 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 207, cv j ≠ 0 → t + j.val < 2 * 207 - 1) →
      ∑ j : Fin 207, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 207 1
    0x2000000000000000000100200400001002000008000000000000100200000800000004000010000040080100200000800002000008010000000080000200400000000000008000020000080100000400801000004000010020040080100000400801000004000000000040080100000000801000000008010000000000000200000001002004000010000040080100200400801002000000010020040080000000000000000004008000020040000000200400800002000000010020040000000000000800002004000010020000080000200000801000004008000000000000100200400001000000008010000000080100200000800000004000010020000000100000000801000004000000000000000000000000801 0x400001002004008010020000080000200000001000004008010020040080000200000801002004008000020000000100000400800000000000000000040080000000400800002000000010020000000100200400800000000008000000000080000200000001000004008000020040000100000000801000000008010020040000100000400801000004000010020040000100200000800002004008000000040080000000400000000000000010000000080000200400800000000000000000000080000000400000002000008010020040000000200000801002004008010020000000000200400801002000008010020040080000200000801002000008010020000000100200400800002000008010000040080000200400001
    0x200000801000000008000020040080000200000001002000008010000000000000000000000000000008010000000080000200000801000004008000000000080100000000000000000008000000000080100200000000002000000010000040000100200000801000000008000020000000000200400800000004000000000040080000000400800002000008010020000000000000000000002000008000000000080100000400801002000000000020000080000000000000002004000010000000000000200000800002000000010020040000100000400001002000008000020000080100200000001000004000010000000080000000000801000000000010000000080000000400000002004008000020000000000200400001 0x800002000008000020040000000200400800002004000000000000000000000400800002000000010020040000000200400001000004000010020000080100000400000002000008000000040080000000000001002000000000000000000000000400801000000008010000000000000000000800002000008000020040000000200000801000000008010000040080000000400800002004000010020040080000200000800000004008010020000080100000400801002000008010000000000000000000001000000000010000000000100000000000002004008010020000000000200000001000000008000000000080000200400000002004008000000000000100200400000000000000000020040080000200400801
    (by decide) (by decide) (by rfl)

private lemma h_208 : ¬ ∃ cv : Fin 208 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 208, cv j ≠ 0 → t + j.val < 2 * 208 - 1) →
      ∑ j : Fin 208, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 208 1
    0x200000800000000008000020040000100000000800002004008010000000080100000400000002000000010020040000100200400800000000000000000040080000200000000000004008010000040000100000400800000000008000020000080100000400001002000008000000040080000200000000000000008000000040080100000400001000000000010000040080100200400801002000000010020040080100000400801000004000010000000080100200400001002004008000020000000000200400801000000008000020000000000000000801000004008000020000000000000000801000000008010000040000100000400801002000008000000000000000000000800000004008000020000000000200000801 0x200000001000004000010020000000100200400000000000008010020040000100000000001000004000000020040080000000000001000004000010000040080100200000001002000000010000040000100200400001002004000000000040000100000400001002004008000020000080000000400000002004000010000040080000000400001002000000000020040000100000000801000000000010000000080000000000800000004000010020040080000200000801002000008010000040000000200000000000004008000020000000000000400801000000000000020000000100000400800000004000010020040080100200000801002000000010000000080000000000001000004008000000000080100000400001
    0x100000400800000004000010020040000100000000801000004008000000000000000000000000000004008000000040000100000400800002004000000000040080000000000000000004000000000040080100000000001000000008000020000080100000400800000004000010000000000100200400000002000000000020040000000200400001000004008010000000000000000000001000004000000000040080000200400801000000000010000040000000000000001002000008000000000000100000400001000000008010020000080000200000801000004000010000040080100000000800002000008000000040000000000400800000000008000000040000000200000001002004000010000000000100200000800 0x400001000004000010020000000100200400001002000000000000000000000200400001000000008010020000000100200000800002000008010000040080000200000001000004000000020040000000000000801000000000000000000000000200400800000004008000000000000000000400001000004000010020000000100000400800000004008000020040000000200400001002000008010020040000100000400000002004008010000040080000200400801000004008000000000000000000000800000000008000000000080000000000001002004008010000000000100000000800000004000000000040000100200000001002004000000000000080100200000000000000000010020040000100200400800
    (by decide) (by decide) (by rfl)

private lemma h_209 : ¬ ∃ cv : Fin 209 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 209, cv j ≠ 0 → t + j.val < 2 * 209 - 1) →
      ∑ j : Fin 209, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 209 2
    0x20000008000001001000800400200080080040020000000000002001000800200200000080000010008004002001001000400200100100080020020000008002000000800400000000000080000010008000004000001000000000200080000020000000008004000001000800400100100040000000010000004000000000400000000100080020000008008002001001000000400100080040040010010004004001001000400400200100040040020010000002000000000000200000000040020010000000004001000000000000000100040040000000008000000000000400000200000040000020008000004000000800400200000100040000000000000002000000000000000100080080000010000008000001001000800400100100040040010008008004001000000800000100100080020010000004004001000800000400200100000040000000008000002 0x20008008000000000000800200000080040020000010004004002000000000000000080080000020000004000000000800400200100080040020020000008000002000800400400100100080020010000008004000000000800400100080040020010008004004000000000000200000100000020020008008002002001000000000200000080000000008000002001001000400200000080000000000008000004000001000800000200000000040020000008004002000800400400000100040040020000000002001000000400000100000080040010008008004000000800800400000080040020010000000000000000800800000000100040020010000000000001000000400400000080000040020008000004000001000400200100000080000020000000004001000000800200000000080020010000000000001000000400200200080000020020008008004002
    0x40020008008000000001000800400000100040040010000004000002001000800400100100040000000008004002000000000000200100100040000010008004002000000800800200000080080020000010008000001000800800200000000080020020008008000000000800800400000100040020010008008002000000000000200100100080040000000008000001000000800000200000040020020010000000002001000400000100080080020020008000000000001000000200200080080040000010008000001001000000000200100000020020010000002002000000000000200100080020010010004000002000000800200200100040020000008008004000000800800400100100040000010000004004001000800400000200000080040020000008000002001000800200100100040000010008004002002000000000400000100080000000008000002002 0x8000002002000800000000200080040000000000004000001000800400200200000080040020000000004000000000400000100000040000020008004004001000800400200100080080000020010004002000000000000000100000080000020000000000000000800000200000080080040010000008002001000000800000100100040020000000004004001000800800400200000040020010000008004001000000400400100100080040000008008002000001000000000100080080020000008000004001000000000400200080000000020000004002002000800800000000080040020000010004000002001000400200000000040000010008008002001000800000200000080080000020000008004002000000800200200100080040020000004002000001000000000000080080020000000008000000001000800200000100080020010000004000002
    (by decide) (by decide) (by rfl)

private lemma h_210 : ¬ ∃ cv : Fin 210 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 210, cv j ≠ 0 → t + j.val < 2 * 210 - 1) →
      ∑ j : Fin 210, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 210 1
    0x80100000400000002004000000000040000000200000800000004000010020040080000000400800002000000000020040080100000000000002004000010020000080000200000001002004008000000040080100200400801002000008000020040000100000400001000004008000020040000100000400000000000008010000040080000200400000000000008010020000000000000000000002000008000000040000000000400001000000000000020000000000200000801002004008000020000080000000400800002000008010000000080000000400001002000000010020040080100200400001000004000000000040000000200400801000000000000000040000000000000800000000000010020000080100200400001 0x80000200000001000004008000000040080100000000001000004000000020000000100200000001000004000000020040080100200400800002000008010020040080100000400800002000000000020040080000200000001002004000010000000000000200400000000000008000000000080100000000800002004000010000040080000000400001002004000010000040000100000000800002004008000000040080100200400801002004000010000000080000200000800000000000000000040080000200000801002004008000020000080100200000800002004000010020040000100200400001000004008000000040000000200400000000000000010020000000100200400000002004008010000000080100200400801
    0x40000000000400001000000000000000040000000200400000000000000010000000080100000400001000004008000020040000100000000801002004000010020000000000200000001000000008000020040080000000000801002000008000020040000100200000800002000008010000000000000000400800002000000010020000000000200400001002000008000000040080100200000801002004000000000000080000000400000000000000010000040080100200000800002004000000020040000000200400800002004008010020000000000000400001000004008000000000080100200000801000000000000000000000000200000001000000000010000040080000200400000002004008010020040080100200000001 0x100200000001000004008000000040080100000400801002000008010020040080000200000000002000000010000000000100000000001000000008010020000080100000400001002004008000020000000100000000800002004000000000040080000000000800000000000000020000080100000400000002004008000020000080000200000800000004000010000000080000200000000000004000010020000080000000400001000004008010000000080100200000001000004000010000040000000000000800002004000000000000080000000000001000000008010020040000000200400001000000000000020040000000000400001000004000010020040080100200000001000000000000020000000100000000801
    (by decide) (by decide) (by rfl)

private lemma h_211 : ¬ ∃ cv : Fin 211 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 211, cv j ≠ 0 → t + j.val < 2 * 211 - 1) →
      ∑ j : Fin 211, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 211 1
    0x40080000200000001002000000000020000000100000400000002000008010020040000000200400001000000000010020040080000000000001002000008010000040000100000000801002004000000020040080100200400801000004000010020000080000200000800002004000010020000080000200000000000004008000020040000100200000000000004008010000000000000000000001000004000000020000000000200000800000000000010000000000100000400801002004000010000040000000200400001000004008000000040000000200000801000000008010020040080100200000800002000000000020000000100200400800000000000000020000000000000400000000000008010000040080100200000800 0x40000100000000800002004000000020040080000000000800002000000010000000080100000000800002000000010020040080100200400001000004008010020040080000200400001000000000010020040000100000000801002000008000000000000100200000000000004000000000040080000000400001002000008000020040000000200000801002000008000020000080000000400001002004000000020040080100200400801002000008000000040000100000400000000000000000020040000100000400801002004000010000040080100000400001002000008010020000080100200000800002004000000020000000100200000000000000008010000000080100200000001002004008000000040080100200400800
    0x20000080100200400800002004000000020040000100000000800000004008010020000000000200400000000004000010000040000100000400801000004008000020000080100200000801002000008010020000080100200000000002004008010000040080000000000000000000000000020040000100200000001000000000000000040080100000400801000004008010000040080100000400801000000008000000000000000200400001000000008000000040080100200400800000004008010000000080100200000801000004000000000000080000200400801000004000010020000000000200000801000004000000000040000100200400001000000008000020000000100200000801002004008000000040000000200400801 0x100200000801002000008000020000000100200400800000000008010000040000000200000000000004008000020040000100200400000002004000000020000000100200400001000004000010020040000000200400000000004000010020040000000200000000000000008010000040000100200000801000000000000000000080100000000001000004008010000000000000000000800000004000010000000080100000400001000000008010000040000100200000000002000008000020040080000200400800000004008000020040080100200000000002000008000000040000000000400801000004008010020040000000000400800002000008000000040080000200400800002004008000000000000100200000001
    (by decide) (by decide) (by rfl)

private lemma h_212 : ¬ ∃ cv : Fin 212 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 212, cv j ≠ 0 → t + j.val < 2 * 212 - 1) →
      ∑ j : Fin 212, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 212 1
    0x40080000200400001002004000010020040080100200000801000000000000000000000100000400800000004008000020000000100000400000000000000000000000000100200400000000000008000000040000000000400800000004000000000000080100000400001002000008010020000000000200000001002004000010020040000000000400801002000000010000040080100000400001002000008010000000000100200000001000000000000000040000100000000001002004000010020000080000000000001002000000000020000080100200000001000000008000000040080100200400800000004000010000040080000000000001000000008010020000000100000000801002000000000020000080100200000801 0x20000080100200400800000000008010000040000100200000801000000000010000000080000200400001000004000010000000080000000400800000000008010000040000000000400801000004008000000040080000200000801000000000010020040080100200000000002000008010020000000100000000000000004000010020000080000000400800000000008000000040000000200000001002004000000020040000000200000800000004008010020040080100000000000002000008010000040000000000000001002004000000000000000100000000801002004000010000000080100000000800002004008000020040080100000400800002004000000000000000100200400001000000008000020040080000000400001
    0x10000040080100200400001002000000010020000080000000400000002004008010000000000100200000000002000008000020000080000200400800002004000010000040080100000400801000004008010000040080100000000001002004008000020040000000000000000000000000010020000080100000000800000000000000020040080000200400800002004008000020040080000200400800000004000000000000000100200000800000004000000020040080100200400000002004008000000040080100000400800002000000000000040000100200400800002000008010000000000100000400800002000000000020000080100200000800000004000010000000080100000400801002004000000020000000100200400800 0x80100000400801000004000010000000080100200400000000004008000020000000100000000000002004000010020000080100200000001002000000010000000080100200000800002000008010020000000100200000000002000008010020000000100000000000000004008000020000080100000400800000000000000000040080000000000800002004008000000000000000000400000002000008000000040080000200000800000004008000020000080100000000001000004000010020040000100200400000002004000010020040080100000000001000004000000020000000000200400800002004008010020000000000200400001000004000000020040000100200400001002004000000000000080100000000800
    (by decide) (by decide) (by rfl)

private lemma h_213 : ¬ ∃ cv : Fin 213 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 213, cv j ≠ 0 → t + j.val < 2 * 213 - 1) →
      ∑ j : Fin 213, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 213 2
    0x40040000008004000000000800000000000000000000020008004002000001000400200200000040000000010008002000001000800200000100080020000008000000002000800400200200100040040010000004002000000800000000000000040040020008008000001000000800200200080000000000000004000002001000400400100100080040000010004004001001000400400100080040000000000000000002000800400200200080000040010010008004000001000000200000080080040000008008000001001000800400200000000040020008008000001000000000200200000080020020010008002000000800400000100100080040010010000002001000000800400200100000040010008008002000001000800200200100000020010000000000001000000400200100000080020000000004000000000800800200100080040020010008008002002 0x100000000040000000008002000000000800000200000040000000008004002002001000400400100000000020020010004004002000000000000200080080040010010008002000000800800400100000000000000008008000002000800800200000080040020010010004004000000000800200200000040040010008008004002001000400400100080000040000010000002000000000400200000000000040010008004000000001000800400200100000000020000004004002000000400200200080080000000010000002000000800000200100000040020000000008000002001000400000000080040040000000000000002000000400400200080000040010008000002001001000000400200100000020020010008002002001000000200100100040020000008008002001000000800400100080000000020010004000002000000800000100080040040020010000000002
    0x200000000040000000008004004002000800400200200100080000000000008000002001000400400000000080020010000000002002000000000400100000080040010000000004001001000400200100000040000020008008004001000800800200200080080000010000000000000001000000000000080040040020000008002000000800800200000100040000020008004002000001000800000200000000020000010000004000000000800200000100080000010008008000002000000800400100100040000020010004000002000000400000100100080040000008000000001000800400400200000040020020008004002002000000800200100000040040010008000004001000000000400200100040040000010004000000000000000000200000080020000000004002002000800000400100080080000010010008004000000000800000000000040040010010000002000 0x40010000004002002000800000000000100000000020000008002000000000000400100100080020020008008000000001000000400200080040000020008008000002000000400200000000080000020008008002000000000800000100100000000010010004002002000800800400000080000020000010000002000000800000200100080000040020010000000002000800000200200100040040000000000004000000000000000200100000020020010000000001000000800200200000000000020008000004000000800000200100080080040020010004000001000000800200100080000040010010004000001000800800000000080040040000010008004001000800000200200080040020020008004002002001000000000200100040020010008004004000001000800200000100000040010008000002002001000400400100100080020010010004002000
    (by decide) (by decide) (by rfl)

private lemma h_214 : ¬ ∃ cv : Fin 214 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 214, cv j ≠ 0 → t + j.val < 2 * 214 - 1) →
      ∑ j : Fin 214, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 214 2
    0x400000100080020020000004002000000800800400100080040020000008008004002000800000200100100000040000010000002002001000000000000100040000010010000004002001000000400100000080000000008008000001000800400400100080040040020000004004002001000000000000080080020010010000000002001000400400000000040020020010008004000000800400000200080080040000008000004000000800800400000000080000020008000002002000800000000100080040020000008000004001001000400400000080080000000010004004001001000400200200080080040000008008002000000800000200200100040020020000008004001000800800000000100000020010008008004001001000000000000080000000020000008002000000800400400100000040040020000000002002000000400200100080000040000008000004001 0x400200000040040020008008002001000000400200100000080000000008008004002000000000200100080000040000010004004001000800000400100100040000010008004004000000000400400200000040000000010008000000000000400400100100040020020008008000001000000400200100080000040010008008002002001000000400000080040040020010008004001000800400200100080000020010008008002001001000800400000100000000020000000004000001000800400100000040000020000008000002000800800000100080080000010010000002001000000000400100000000040020008008002000000800400400000080000020010000000004002000000400200000000040040000008008004000001000800200100080000020010010008004002001000000400100000000040010010008000002001000000000000100040020010010008000001
    0x800200000100080040020008000000001000800000400000000080000020010000004000000000000000200080080000010010004000002001000000400100000080040010008004002001001000400200000080080000020010004004000000000400400100100000020000008008000002001000800200100080080000020008008002001000800800000200000000000010010004000002001000000000000080000020010010004004002001000800400000080080020010008004000002000000000400200100000000000010000002000000800000200100000000020010010008004001000000800200100100080000000010008000002001000800000200080040000010000004004002000000000400200000080020020010000002000001000800400100000040040010010000004002000800800400100100040000020000004004000001000400200100000000040000000004004002 0x100000040000010010008000001000800800000000100040020020010008004002001000800000000000040000000008000004000001000400000000080000000020008004004002000000800000100080080020010000000002002001000400000200000040000000000004002001001000800000100080000000020000004000001000000000400100100040040000008000004001000800000000000080080020010008008004000001000800000200080080040020010004002000000800800000100080080020010000004000002001000800200100100040020000008000004000000000800000000100080000020008004004002001000000400100080080020020008000004001000000800200000100000000000010008000002000800000400100000040020000008004000002000000000000200000040020020000000004002000800400200000080080040010000000002002
    (by decide) (by decide) (by rfl)

private lemma h_215 : ¬ ∃ cv : Fin 215 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 215, cv j ≠ 0 → t + j.val < 2 * 215 - 1) →
      ∑ j : Fin 215, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 215 2
    0x800200100080080000000008000002001000800000400000000040020000000000002001000800800000000080080040000000004004001000000000200000080080000010008000004002000000000000100000000000000000004000000000000400400200080080040020008000000001000000400400100080080000000008004000002000000000400100100000040020008008004000000800400200100080000020010010000000000000000400000000000000000000000004004002000800000000100080000020020010004000002000000800200100100080040000010000004001000800400200000000040040020000008002000001000000400100000080040010008008004001001000800200200100000040010000000000002000000400200100080080040010010004004000001000000400000000040000000000004000002000000800400200080040000020008000004002 0x400000100100040000000000008000000000800400000100100040040000000004002000000800000000000080000040010000008004000001000000200200000040040010010004000001001000000000100080080040000000008004001000000400200000080080040010010004002000000000400000200000040020010010000004002001000400000100080040020000010000004002001000000000000000000040020008008002002000800400400200080040040000008000002001001000400200000080080000010008004002002000000000200200000040020020008008002001000000800200100080080000020008000004000000800800000100000000040020010004002001001000400000000000080040020000004004002001000400200200080040040020010008000001001000400200200000000000000000008004001000800800400100000040020010000008002002
    0x800000200100080040000020010004000001000000000000100100080040020010000000002000800000400100100040020000010008004001000000400000200000000000020000004000002001000400200000000000020020008008002001000000400400100100000020010000008000001000800000200100080000040010010000002000001000800000100000040000020010004000002001000400000100000040000000008000002002000000400000200000080020000010008004000000800400400000100040020010010008002000000800000000200080040020000008000004000000000400400200000000040010000000004002000000400400200000000000010010008002002000800000400100000000020000010004002002000800800000200000000000020008000000000000800000400100000000000000010000004000000000800400000080040000000000000002002 0x200100100000020020000000000002000000800200200000000000020000004002001001000400200100000080040020008008000002000800800400000080040020010010004002001000800800200000000040020020010004000002000000000000200080000020020000000002001001000800000200000000000020000004000001001000400400000080040000010008000004002000000400200000080000040020008004004002000800000000000100080040010000004002002001000000200200000040020010010004002001000000800200100080000040000008004004001000800400400200100040000020010008000002001000800400100080000020010010004004001000800400000100080040040010000000000000000800000200000000040000000000004000000001000000000200100040040020010000004002000000400400200100000020000010004000002
    (by decide) (by decide) (by rfl)

private lemma h_216 : ¬ ∃ cv : Fin 216 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 216, cv j ≠ 0 → t + j.val < 2 * 216 - 1) →
      ∑ j : Fin 216, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 216 1
    0x800400000000080080000020008000002000000000800000200100080020010008004002002000800000200000000040040000010000004002000000000000200100000020020000004004001000800800000000000000040010000004004002000800400000000000080020000000004002002000000800000000080000020000010000002000000800000200100000040040020000004000002001000000200000000000020020010000004001000800800000100000040040000010000000001001000800400100080000020010010004002000000800400200000080040040020010008004001000800000200100080080000020010004002000000000400400100100080020000000000000000000800400000100000080000000008008002001000000800200200100080020000000008000002001000800200200080000000000010000000000001000000000100000080040010000008002001 0x800000000100100000040010010000000002000800400000000080080000010008000004000000800800400000000000040010008000000000001000800000000000040000010010008000001001000400000100100040040010000004002001000800400000200080080000000008004004002001000400400100080040020000000004004001001000800400100000000000010010008000000000000800400000100080000020008000000002000000800400100100000020000000000000000001000400400200100080000000010000002002000000800200200000040000010008000004002000800000400200000080040020008000000002000000400400200100080020010010000004001000000800000200080040000020008008004002000000400200100080040040020010008002002001000400400100080080020010000008004002001000400400100100040000000000000004001
    0x2000000800400200100000020010010000004000000000000400100080040020010000000002002000000400400100100080000010008004004000001000000200000000000020000010000002001001000800000000000080020020008008004000001000400400100000080040000008000004002000000800400200000040040010000008000001000800000400000100000020010010000002001001000000400000100000000020000008002000001000000200000080080000010008004000002001000400000100100080040010008008000002000000000200200100080000020000004000000001000400200000000040040000000004002000001000400200000000000040010008008002002000000400400000000080000010010008002002000800000200000000000020020000000000002000000400400000000000000010000004000000000800400000200100000000000000008002000 0x800400100000080020000000000002000000800800200000000000020000010008004001001000800400000080040020020008000002002000800400000200100080040010010008004002000800800000000100080020010010000002000000000000200200000080020000000008004001000800000200000000000020000010000004001001000400000200100000040020000004002000001000800000200000040020020010004002002000000000000100080040040000010008002001000000800200000100080040010010008004000000800800400200000040000020010004004002001000400200100100000020010008000002001000800400400200000080040010010004004002001000000400200100040040000000000000002000000800000000100000000000010000000001000000000200100100040020010000004002000001000400200100000080000010010000002000
    (by decide) (by decide) (by rfl)

private lemma h_217 : ¬ ∃ cv : Fin 217 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 217, cv j ≠ 0 → t + j.val < 2 * 217 - 1) →
      ∑ j : Fin 217, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 217 2
    0x800000200000080040000020000008000000000800400400100080080000000008004004001001000400000200000040020000000000000001000800000000200080080040010000000004000000800800000000000080040000008004000000001000400200200080040000000008004002002000800800200000100040000000008000004001000800800400200000000020000000008000001001000800000000080080000000008008004001000800400200200080040020000000008004001000000400000000000000040020010008004000000800400200000100040040000010004000001000000400000100000000040020000000002000000000800400000100000000020010004004000000800400000200080080000010008004000000000000000400200100000020010008004002000001000800200000100000000000008008000001000000800400000100080000020008004000002 0x2001000400000200080080040000008000000000000000000400200000040020010000008004001000800000400000100000040020008000004002000800000000100000000000020000008000001001000000400000080040040010000004000001000800800000100000080040020008004000001001000000400100080040020000000000002002000000400000000080000000010010000004000001000000200200100000000010000008000002000800800000200000040000000008004004000000000400200200000080020000010000002001000000400200200100040040020000000000001000000000200000100080020020008000000000000800800000000100040040020010000002000001000400400100100040040000000008004002001000800200100100000040020000000000001000000000400000080080000010008004002002000800800400200000000000020008004004002
    0x4001000800800000000000080000020000008000000000000000400100080040040010010000000002000000400200100000000040000008004004000000800400400100080040020000008000002000001000800000000100080040010008008004000000800000400200100040000010010004004002001000400000100000040020020000004000000000800800000100080000020020008000000002001000800000200080000020020000008000001000000800400000080000040000008008004002000000000400000100000020020010000002001001000000000000100000000020010000002001000800000200200000080020010010008002002001000800000200080000020000008008002001000000000200200100080020010010000000001001000800200100080080000010000004004002001000800000100100000020020010008000001000800800400200080040020020010000002002 0x800000400100000080000020008004004002000000400400000100080040010010000000001001000400400100000000040010008004002002000800000400000000080040000008004000001001000000000100080040020000008000002002001000000200200080000040000008008000001000000000000200100000020020008004000000000000000000200080080000000010004004002000000800000100100040020010008000002002000000400400200080040000020000008000002000000400000000080040040010008000000002000800400400200080040040020008004002001000800000200200080080020010008004000001000000000200200000040020000000004002002000800000000100080000020010010004000002001000000400100000080020000010004000000000800000200000080040040010008004000000000000800200100000000020010008004000002
    (by decide) (by decide) (by rfl)

private lemma h_218 : ¬ ∃ cv : Fin 218 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 218, cv j ≠ 0 → t + j.val < 2 * 218 - 1) →
      ∑ j : Fin 218, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 218 4
    0x800200080010004003001000000080040008004001000100080000004002000c003000c0020000000001000300080020004001000400400080040008001001000300000010004004000800100000020000002000c003000800100040020010003000c004000000400000040008002000000300000010004002000c003001000200040020000002000800400100040000001000800300100020008001000c0030010001000c003000800100000020010004000400100100030004001000c00400000000004002001000300100000000001001000000040000008004000c000001000200080020008003000400200080020000000000c004001000100000040010002000c004000c0040010004000c004000c0000008001001000100080020008002001000100000040008003000c0020010001000c00100000020008001000c00000100000010001001000300080020004001000800200100020004004000400100000040000001000800300000020004003000000200000010004002 0x8000000800300000020004002000000000000020000001000000000040030010000000c001000c001000000100100010008001000c000000000000080030004000000800200080020010004000c00000040020010002000000000080000008002000c0040000003000000200000030010002000c000000800000080030000002000c0000004001000800200000030010003000800000040000008001000800100080010000000000c002000c0020000003000c003000000000040040010002001000300100040004003000800000040010010003000400000000030008000000000200000010010000000c0030004003000800300000020004004000c001000c003000c002000400100000000004002000000200080000004001000c0000000000000800400040010010003000400000080020010002000c002000800400040010008001000c0020008000000000200080040008001000400300080030004000000c004000c0000004000000c00200100010010000000c002000c002
    0x3000000200040000000002000c0040008002001000200000000010001000400400100010010003001000300080040000004000c000000c003000c0040004003000c003000c0020004003000c00000080020000002000c0030004001000c001000000100080010008001000c00300080020000001000400300100040004003000400000000040010000000000200100040000000000c00000000010008001000c003000c002000c0000008001000800300040030008002000c0010008001000c003000800300080030008003000000100100040000002000c0030008003000c0020010002000000100080000000002000000000080020000000000400200100010000001000c00400100010010004000c002000400000100030004002000c002000c004001000000000010008000000000200000030010004001000200080020000000001000000040040000002000c004001000100100020008001001000400100010008003000c004000400400080020000001000800100000020000001 0xc00400000020000002000c0000008000000c004000c00000040010000004000c001000400000040000004003000c00000040010010003000000200040030000004001000100040020008002000c0020010000000800000040020004001000c004000c003000400200080000004000000c000000800300080030004001000c001000800400100000004001001000300080030000002000000200080020004001001000200000020004000000000400100040010002000000000000040008003000c00100100010004004000c0010008002000800300100000004003000c000000c00400040020010000000000300040040008001000800000100000004001000c000001000100100030004002000000300040020010003000c00300040030008001000800000000030000002001000100100020010000000c00100040030000003000000400040030004004001000400100010010002001000100040030008002000400300080030000002000c0010000002000c0020004001
    (by decide) (by decide) (by rfl)

private lemma h_219 : ¬ ∃ cv : Fin 219 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 219, cv j ≠ 0 → t + j.val < 2 * 219 - 1) →
      ∑ j : Fin 219, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 219 1
    0x801000004008000020040080000200400801002004000010020000000000000000000002000008010000000080100000400000002000008000000000000000000000000002004008000000000000100000000800000000008010000000080000000000001002000008000020040000100200400000000004000000020040080000200400800000000008010020040000000200000801002000008000020040000100200000000002004000000020000000000000000800002000000000020040080000200400001000000000000020040000000000400001002004000000020000000100000000801002004008010000000080000200000801000000000000020000000100200400000002000000010020040000000000400001002004000010020000000000000000000 0x400001002004008010000000000100200000800002004000010020000000000200000001000004008000020000080000200000001000000008010000000000100200000800000000008010020000080100000000801000004000010020000000000200400801002004000000000040000100200400000002000000000000000080000200400001000000008010000000000100000000800000004000000020040080000000400800000004000010000000080100200400801002000000000000040000100200000800000000000000020040080000000000000002000000010020040080000200000001002000000010000040080100000400801002000008010000040080000000000000002004008000020000000100000400801000000008000020000000000000000000
    0x200000800000000000010000000000000200000000002004000010000000080100000000001002000000000000040080100200000001002004008000000040080000000400801002004000010020040000000000400001000000000000020040080000000000801000000008010000000000100200400001002004000010000000000100200400800000004000010020000000000000000001002000000000020040080100000000800000000008010000040080100000000001002004000000000000080000000000801000004000000000040000100000000000000004000000000040080000000400001002004008010020000080100200400000000000008000000040000100200000800000000000000000040000100200000000000004000000020000000000200000001 0x801002000000010000000000000200400000002004008010000000000100200000000002004008010000040000000000400000000004000010020040080000000400000002000008000000000000100200400000000000000000000040080000000000801000000008010020000080100200400800002000000000000040080000000000801000004008010020040000100200000000002000000010000000000000200400801002000008010000000080000200000001000000008010020040000100200400800000000000000020040000000200000000002000000010020000000000200000000000000008000020040080000000000800002000008010000000000000200400000002004000000020040000000000000800000004000010020000000000000000801
    (by decide) (by decide) (by rfl)

private lemma h_220 : ¬ ∃ cv : Fin 220 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 220, cv j ≠ 0 → t + j.val < 2 * 220 - 1) →
      ∑ j : Fin 220, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 220 1
    0x8000002000000800400000080000020000000008004001001000800200000000080040010010004004000000800000400200000000000000010008000000000800800200100100000000010000008002000000000000200100000080040000000004004002000800800400000000080040020008008002002000000400400000000080000010010008002001000800000000200000000020000010004002000000000800200000000080020010010008004002000800800400200000000020010010000004000000000000000100080040020010000008004002000000400400100000040040000010000004000001000000000100080000000020000000002001000000400000000080040040010000008004000000800800200000100080040000000000000001000800400000200100080040020000004002002000000400000000000080020000010000002001000000400200000080080040000008000000000 0x8004004000000800800200100000080000000000000000001000800000400200100000020010010008000001000000400000100080080000010008008000000001000000000000080000020000010004000001000000800400100100000040000010008002000001000000200100080080040000010004000001001000800400200000000000020008000004000000000800000000100040000010000004000002000800400000000100000020000008008002000000800000400000000080040010000000004002000800000200200000040000020010000004002000800400400100080000000000010000000002000000400200200080080000000000008002000000000400400100080040000020000004004001001000400400100000000020010008004002002001000400000100080000000000010000000001000000800200000100080040020008008002001000800000000000080080040010008000000000
    0x20008004004002001000800200200000080000010008004000001001000400200000080000000020000000002001000800800200000100080000020000004000000000000400400100000000000000000000000002000000000400200100000000010008000000000001000000200000100040020010000000002000000800000000200100080020020010008004001000800000400200100000040000000000002000000800800000000100040040020008008004000000800800000200080080020020000008000001001000400000100100000040000000004002002000800000400100100080020020008000004000000800800200000080000020020010004002000000000000200200080040000000008000002000000000400000100080000040010010004004001000800800200200100080040000000000002001000000800400200000080040020008008002001000000000400200080000020010000008002001 0x4002001000800800000000100000040010008000002002000000000200000000000020020010004002000000000400200000100080000010008008004002001000000200100000040040010010000004000001000800400000080040000000008004004002001000800400100080000020000010008004000000000000000200000080000000000008000001000800000400200100080000020000004000001001000400200000100040040000000004004002001000800400100080080040020000000004000001000800200000100040040010000000004001000800800200100100040000020008004004000001000000200200000040020000000000000000001000400200200000000000000000000004001000800400000100080080040000000004004001000000000000100080000000010000004004000000000800400100080080000010008004004001000800800400200080040040000000000004001
    (by decide) (by decide) (by rfl)

private lemma h_221 : ¬ ∃ cv : Fin 221 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 221, cv j ≠ 0 → t + j.val < 2 * 221 - 1) →
      ∑ j : Fin 221, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 221 1
    0xc00100080000004004000c0020010004000c0000000002000000200040000000002000c004000400200100000004000000c00400100010000001001000300100000010004000800300080020004000000400400000000010003000c0040004004000c00000000020010000000c0040000004000c00100080000008003000800100040040010003000c001000c00300000030010003000800000000030008001001000300040030010000000000200100010004002000800000040040008001000800200040000008004000c001000c0020008003000000400100030004000000c00200040020000003001000200100030004003001000000040040008004000400300100010008003000c000001000200100040000001000c00200080000008000000c0030010000000c000000c0020004003000c00300040010008003000000000100040010000000800200100040008001000400000000000008002000000100080040008001000c00400000020004001000800000080040008001000c003 0x10010000000c000000c0000010002000c003000c0010000003000400200000040000000001000100000040010003000c0040000002000c003001000100100000010001000c0020004001000800000040030008001000400100000040004002000c000000000200000030010001000c0000008001000c00100000010008002000c0020008003000800100000030000003000c004001000300000000008002000c0020010002000c0040008004000000100100030008000001000000100010000003000c0010010000000000000000010004000000000000080010004002000400300040030008000000c000000c0030010002000c0030000004001000400040030008003001000200040020004001000800400080040010001000800000040020004002000800100000020004004000c004000800100000040000000000400200100040008003000c00200100030000004000c0030000001000000400100030004002000800200080000008003000800400000030010003000000200040040004003
    0x10004001000100000010008004000400300040020000001000c002000c004000800200100030000004000800400000000000000000800200040010004004000c00400040020010003001000400040030008000000400300080020008003000c0020010001000c00000100010000004000400200000030000002000c002000c000001000200040000000001000800300040040010003000c0000004004000c00400040030010003000c00000000030004000000c004000c001000c004000800400000040010001000800100080040010004000c00000100010004004000400300040020010001000c004000c000000c00300040010004003000000000080000010003001000200100040004004000c00400040030010002000400300100010008004000000400100010010001000c002000400000000040004004000c002000c002000c004000400200040000004003000400000000030010002000000200080020000004000c004000c000000400400040030008002000c0030004001000c001000c001 0xc0010004001000c00300080040008001000c0020004002000800000080010004002000c00400040000004003000c0020004002000c004000c0030000000000400100000010008004000000300040000000000000c003000c00000000010000000000400100080040010000000800000000040004001000c002000c003001000000000030008003000000000040040010003000400100000040000001000c00400000000000001001000300000010004003001000300000000000000000c0040008002000c0000010002000c0000008000000800300100030004002001000300000040000001000c004000800300000030008002000c00100000000008004000c0030004000000400200100020010002000400000100040004001000c0030008002000400400100030000001000800400100030010001000400000040010010002000c003000800400000020004004000c00000000010004001000c00100080030010000001000000040020008003000c0010010004000400300000040010001
    (by decide) (by decide) (by rfl)

private lemma h_222 : ¬ ∃ cv : Fin 222 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 222, cv j ≠ 0 → t + j.val < 2 * 222 - 1) →
      ∑ j : Fin 222, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 222 1
    0x80000200400001000000000000000040000000000400000002004008010020000000100000000001000000000000020040000000200000000002000008010000000080100000000000000000000010020040000000200000800002000008010020000080000000400000002004008010020000080100000000801000004000000000000080000200000800000004008000020040000100200000001002004000000000000000100200000000002004000000000040000000000000001000000008010020000000000000000000002000008010020000000100200400801002000000010020000080000000400800000004008010000040080000200400000002000008010000040080000000000800002004008010020000080000000400801000000008010020000080100200400801 0x80000000400001000004008010020040080100000000000000000000010000000000000000000001002000000010020000000100000400000000000000010000040080000200400800002000008010020040000000200400800002004000010000040000100000400801002000000000020040000100200400001002000000000000040000000000000001002004008010020000000100200000001002000000000000000000100200400000002000000000000000080000000000801002000000010020040000000200000800000004000010000040080100200400801000000008010020040080100000400000000004008010000000000100000000000002000008000000000080000000000001000000008000020040080100000400800002004000000020000000000200000001
    0x40000100000000000002000000000000040000000000400800002000000010020000000000200400000000000008010020040000000200400801000000008010000000080100200400800002004008000000000080000200000000000004008010000000000100200000001002000000000020040080000200400800002000000000020040080100000000800002004000000000000000000200400000000004008010020000000100000000001002000008010020000000000200400800000000000010000000000100200000800000000008000020000000000000000800000000008010000000080000200400801002004000010020040080000000000001000000008000020040000100000000000000000008000020040000000000000800000004000000000040000000200000000 0x100200400000002000000000000040080000000400801002000000000020040000000000400801002000008000000000080000000000800002004008010000000080000000400001000000000000020040080000000000000000000008010000000000100200000001002004000010020040080100000400000000000008010000000000100200000801002004008000020040000000000400000002000000000000040080100200400001002000000010000040000000200000001002004008000020040080100000000000000004008000000040000000000400000002004000000000040000000000000001000004008010000000000100000400001002000000000000040080000000400800000004008000000000000100000000800002004000000000000000100200000000
    (by decide) (by decide) (by rfl)

private lemma h_223 : ¬ ∃ cv : Fin 223 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 223, cv j ≠ 0 → t + j.val < 2 * 223 - 1) →
      ∑ j : Fin 223, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 223 1
    0x80000000400801002000000000020000000000200000801002000000010000000080100200400801000000008000020000000100000400800002004008000000040080000200400800002004000000000040080100000400801002000008010020040080100000400000002000000000000000080100200000801000004000000020000000000200400000000004008010000040080000000400800000000008010020000080100200000000002004008010000040000000200400001000004000010020000000100200000801002004008000000000080000000000800002000000010020040000000000400001000004000000000040000100000400000002004008010000040080100000400801000000008000000000080000200000801000000000000020000000000200000001 0x40080100000000801000000000000000040080100000400801002000008010020040000000000400001000000000000020000000100200400800002004000000020000000100000400800002004000000020000080100000000801000004000000020040080000000000001000004000000020000000100000000800002000008010020040000100200000001002004008000000040080000200400800000000000000000040000100200000000000000000010000000080000200400001000004000000020000080000200400800002000000010020040000000000400001002000000000000040000100200400001002004008000000000080000000400000000004008000000000000000000400001000000000010000000000000200000001002000000010020000000000000000801
    0x20040000100200400000002000000000020000000000200400801000004000010000000000000000400001000004000000020000000100200000001002004008000000040080100000000801000000008010020000080100000000800000000008000020000000000200400800000004008000020000000000000000000002004000010000000080100200400001000000008000020040000000200400001000004000000020000080000200000800000000000000020040000100000000801000000000000020000080000200400800002004000000000000000100200000001002004000000020040000100000400800000000000010000040000000200400801002004000000000000000100000000800002000000000020040080000000000001002004008010000040080000000400801 0x2004008010000040000100200000000002000000000000040000000200000001000004008010020040080100000000801000000000000000000000000000000001002000008000020040080000200400800002000000000000040080100200400001002004008000020040000000000000001002004000010000040080000200400001002004000000020040000100000400000000000000000020000000100200000800000000008010020040080100200000001002000008000020040000100200000800002004008010020000080100000000800000004008010000000080100000400801002004008000000000080000200400800000000008000020000000000200000801002000000000020040000000000000001002000000000020000080000000000001
    (by decide) (by decide) (by rfl)

private lemma h_224 : ¬ ∃ cv : Fin 224 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 224, cv j ≠ 0 → t + j.val < 2 * 224 - 1) →
      ∑ j : Fin 224, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 224 4
    0x400200000020008003000c001000400000080020000004000c0030000004000c000000400100000010000002000c004000c00400000040008004000c004000c000000400300000020008002000800200100030004003000c003000000200100010010003000c0020000002001000000000020008004000c0030010001000000000080020000001000c00000040030010000000400200040040000001000c000001000400080030004000000c0040000000000000300100000010003000c004000800300040000010001000000100100030004001000800000000030000003000c0030000002000c004000c003000800400080000004002000c001000c000000000100080000000002000c0010000002000c004000c002000800100100010000003000c003000400200080040000003000000400000040000003000c00000040010008003000800400040040008001000c00100000030000000000c00300100020004001000000100000040004001000400100100010000000000c002000800200100000004004 0xc00400000010000003000000000100010000001000000300080030010001000c001000400100040010000000000c001000800300100040000000000c00000100020004003000c002000c00000100020008001000c0020000002000c0000010003000c00000080010008000000c003000c001000c002000c001000800100100020004001000c00200080030000001000c001000c0040000000000400100080000000001001000400100010008000000c00000100030008004000c0030008002000800400000030008002000c000001000300040000004004000400000080030010000000800100000030010001000c0040010003000c004000400400100040000000000000400040030000001000c0000000002000800300080020010002000c0000000003000000300100030004000000c0040004000000c0040000004001000300000040000001000c0010000000000c00200040040004003001000300100000004002000c0010004001000c00300000020008003000800300040020000001000c0010000004
    0x20010004000000200000030000002000c0010008002001000400080000000003000000300100010000000000000300080020000000000c00200100010008001000c000001000400000020008002000c001000c0010010000001000400000000010004000c0020010002000c001001000100080020010000001000300100010004001000800300080030004003000000200080030008000000000400080010004000000c003000400100100040008000001000300080040008001000800100040000010000000000200080030010000001000100000040010004000c0000004004000c000000c001000c003000800200080030008003000400400100000004002000c0010010001001000100040030000002000400300000000008000000c004001000000080000000002000c0020004003000c004000c004000c0000000003000800300080010004004000c004000c003000800100040040010000000c00100000010008002000c0020008004000000200080020004002000c003000c002000400200080030000004 0x300080010000001001000400080030010002000000400040020010004000000000100030010004001000100040020008000000c003000c00200100040008004000c003000800000080000010002000000200040030010000000c00100100010010000000c002000c0010010001000400100040020000000000c000000400000040040000003000c004000400000080030008000000c00300080010004001001000200080000010001000800100000020008000001000000080020008004000400400080010000001000000000080040000004000c001000c000000c00000100020000001000800000040020000001000c002000c0030000000000c001001000300040020000000001000300040030008001000c001000400100080020008004001000000100030000004000c00300000000004002000000200080010008002000c002000400000040000004003000c0030010003000c00200000040004000000c00200040020010004000c00200000030000004000c002000c002000400300100030010004
    (by decide) (by decide) (by rfl)

private lemma h_225 : ¬ ∃ cv : Fin 225 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 225, cv j ≠ 0 → t + j.val < 2 * 225 - 1) →
      ∑ j : Fin 225, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 225 1
    0x200000040000020000008004002000000000000000100040040000008008002001001000000200100100080040000008004002000001000000400100080080020020010004004000000000400000000080080020000008004002000001000000400000080080020010008004004000000800400200100100040040010000008002000000800000200100100000040010000004000001001000400000100100000040020000004004002000800800000100000000040000008008000000000800400000000000080040010010004004001000000800400000100080000020010008002002001000800400100080040020010008004004001001000400000000000000040020008004000001000000400200000100080000020000004002002000800800200000100040000010000004002000000000400400000100000020010010008002001001000800400000000080040010000008002000001000400400100000040020010010000000001 0x100100080000000000000000002000800800400200000040040010010008002002000000800400000000080040020010008004002001000000400000000000040000010004000001000000400400200000080000010008008004001001000400000000080000000000008004004001000000400200200080040040000010004002002000000400000100080080000000008008000002000000800200200080000040000000000000001000800000000100100080040020000004000002000800400400100080080040000008008000001001000800400200080080020010010000002001000000800400200000080040010008008002001000000800400100080040020020008000004002001000000000000000000040000010000002000001000000200000100040020010008008004000001000400200000100080000000008000004002001000000000100000040000000008008002001000000400400000100080040010000000002001
    0x400200000080040010008008004001000000800400100080040000020008000004002001000000200000100000040010010004004000000800000000200080000040010008004000000001000000400000000040040000008000000000000000800400200080080040000000000002001000000000200000080080000000010008002001001000000400000100080040000008008000000001000800400000100040020020008004004002000000400200000000080040010008000004002000000800000200100000000020008004004000000800800000100000040020000000008002002000000800400100000000040010008008000002000800800200000080000000020000008002000001000000000100080080020020010008004001000000400000000100000000020010008002002001000000200000000000000000010004000000000000400000200000000020000000008000000000800800000100000040020000010008000000 0x80000020000010000000002001000000000200000000000010010000000000000800000000000100080040010000004004002001000800000000080000000000010008000002000000000000000000040020000008004004001000000000200000100040020010010004004001000800400400100080000020020008004002000000800400000100100000040010008004004002000800800400000080040020010010004002002000800400200200000040020010010004002001000800800400100000040020020000004002000001000000000200080000020000008000000000000000800200100000080040010010000004002000800000000100100000000010000000004001000800800200100000040040010000008004000000000000000100000080000020010004000001001000000200200080000000020000004004000000000000400000100080040010000000000000000800800200100000000000020008008000000
    (by decide) (by decide) (by rfl)

private lemma h_226 : ¬ ∃ cv : Fin 226 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 226, cv j ≠ 0 → t + j.val < 2 * 226 - 1) →
      ∑ j : Fin 226, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 226 1
    0x10020040080000000000000002004000000020040000100000000801002004000000020040080100200400000000000000000000000080000200400800002004000010000000000000000400001000000000000000000000000200400801002004000010000000080000200000800000004008010000040000100200000800002000000010000040000100200400800002000000010020040080100200400000002000000010000040080000200400001002000008000020000080100200000001002004000000000040080100000000001002004000010000000000000200400001000000008000020040080100200400000000000008010020040080000200000000000004008010020000080000200000801002000000010020000080100200000001002000008010000000080000200400801 0x8010020000000100200000000002004000000020040080000000400001000004008000000040080000000000001000000008010000000000000000400001000004000000020000080100000400801002004008010000040080100000400000002004008010000040080100000400801002000008000000040000100000400000000000008010020000080000000000800002004008010020000080000000400000000000008000000040000100200000800002000008000020000000100000000801002004008010020000080000200400800000000000010020000000100200400800000004000010020040000100200000000002004008010000000000000200400001000000008000020000080000000000801000000000000020000000000200400001000004000000020000080100200000001
    0x4008000020040080000000400000000004000000000040080100200000800002000000000000000080000200000800000004000000020040000000200400801000000008010020000000100200000001002004000010020000000100000000001000004000000000040080100000000801000004000000000000000000000400800002000000010020040080000200000001000004008000000040080000200000800000004000010000040000100000000000000004008000020000000100200000000000004000010000040080100000400800000000000000020040000000200400800000004008000020000080100000000000002000008000000040080100200400800000000000000020000000100000400000000004008010000000000000200400801002000008010000000080100200000000 0x400801002000008000020040000000000400000000000008000000040000000200000801002004008010020000000100200000000000000000000000000000000200400001000004008010000040080100000400000000000008010020040080000200400801000004008000000000000000200400800002000008010000040080000200400800000004008000020000080000000000000000004000000020040000100000000001002004008010020040000000200400001000004008000020040000100000400801002004000010020000000100000000801002000000010020000080100200400801000000000010000040080100000000001000004000000000040000100200400000000004008000000000000000200400000000004000010000000000000200000000
    (by decide) (by decide) (by rfl)

private lemma h_227 : ¬ ∃ cv : Fin 227 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 227, cv j ≠ 0 → t + j.val < 2 * 227 - 1) →
      ∑ j : Fin 227, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 227 1
    0x4000000020040000000000400001000000000010000000000000200400800002004000010000000080000200400800000004000000020000080100200400000000004000000020000000100000400800002004000010020000000000000000001000000008010000000000000200400001002004000010020040080000200000001000000008000000000000000200000800002004000000000040080000200400801002004008000020040080000000400800002000000010000040000100000000800000000000010020040080000000400000000004008010020040000100200000001000000000010020000080100000400000002004008000000040000000000400800002000000000000040080000200000000002004000010020040000000000400001000004008000000040000000200000001 0x4000000020000080000200400800002004008010020040080000200000801002000000000020040080000200000000002000008000020000000100000400801002004000010020040000100000400001000004008000020040080000200000001000000008000000040080100000400801002000000000020040080100000000800002004008010020000000000200000001000004008000000040000000200400000000000008000000000080100200400800000000000000000040080100200000001000004008000000000080000000400001002004008010000000080100000000001000004008010020040000100000400800000000000000000040080000000400800000000008010020000080100200000001000004008010020000000100200000801002000000000020040000000000000801
    0x2000008000020040000000200400000000000000000000040000100200400000000004000000020000000000000000800002004000010000040080100200400801002000000010020000080000200400801000004008000020000080100200400000000000000010020000080100200400801002000008010000040000100000000001000000008010000040080000000400001000000008010000040000000000000800000004008000020000000100200400001000000000010000000000100000000001000000008010020040080000200000801002004000000000040000100200400801002000000010000000080000200400001002004000010000040080000200000800000004008000000000000100000400801000000000000020000080000200000001000004008000000040080000000400801 0x8010020000000100000000000000000008010020000080000200000001000000000000020000080100200400001000000008010020000080000200400001000004000000020000080000000000000000004008000020040080000200000000002000008010000040000000000400800000000000000000040000000000400801002004008000000000000100000000000000004000000000040000000000400000002004008010000000080000200000000002000008000020040000000000400000000004000000020040000100000400800000004008010000000080000200000800002004008010000000000100200000001002004000000020000000100200400800002004008000000040000000000400801002000008000020000000100200000001002000008010020000080000000000001
    (by decide) (by decide) (by rfl)

private lemma h_228 : ¬ ∃ cv : Fin 228 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 228, cv j ≠ 0 → t + j.val < 2 * 228 - 1) →
      ∑ j : Fin 228, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 228 1
    0x8010000040000000000400800000000008000000040000000000000001002004008000020040000100200400800000004000000000000000000000400801000000000000020000000000000000800002004000010020000080100200400800000004008010020000080000000400000000000000000020000000000000000801000004008010000040080100000000000002000008010020000000100200400001002000008010000040000100000000000000000008010020000080100000400001000000000000000000080000000000801000000008010020040080000200400001002000008000000040000000000400000000000000010020040080000000400801000004008000020040000000000400800002000008010000000080000000000801002000008000020040080100000400001 0x2000008000020040000000200400001002004000000000040080100200400800000000000010000040080000200400000000004008000020000000000000000800002004008010000000000000200000800002000008010000000080100200000800002004008010020000080000200000001000000000010020000080000000000800000000000010000000000000000000800002000000000020040000100200400000002000008010000040000100000400000002000008000000000080100000400800002000000000020000000100200400001002000000010000040000000200000000000000000000020000080100000400001002004000000000040000100000000800002000000010000000080100000400001000004000010020000080000200400800002000008000000000080000000400801
    0x1000004000010020000000100200000000000000000000020000080100200000000002000000010000000000000000400001002000008000020040080100200400801000000008010000040000100200400800002004000010000040080100200000000000000008010000040080100200400801000004008000020000080000000000800000004008000020040000000200000800000004008000020000000000000400000002004000010000000080100200000800000000008000000000080000000000800000004008010020040000100000400801002000000000020000080100200400801000000008000000040000100200000801002000008000020040000100000400000002004000000000000080000200400800000000000010000040000100000000800002004000000020040000000200400800 0x4008010000000080000000000000000004008010000040000100000000800000000000010000040080100200000800000004008010000040000100200000800002000000010000040000000000000000002004000010020040000100000000001000004008000020000000000200400000000000000000020000000000200400801002004000000000000080000000000000002000000000020000000000200000001002004008000000040000100000000001000004000010020000000000200000000002000000010020000080000200400000002004008000000040000100000400001002004008000000000080100000000801002000000010000000080100200400001002004000000020000000000200400801000004000010000000080100000000801000004008010000040000000000000800
    (by decide) (by decide) (by rfl)

private lemma h_229 : ¬ ∃ cv : Fin 229 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 229, cv j ≠ 0 → t + j.val < 2 * 229 - 1) →
      ∑ j : Fin 229, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 229 1
    0x1000000000000000040000100000000800000004008000000040080100200000800002000008000000040080000000400801000004008000020040080100000400800000000008000020040000100200000001002000008010020000080100200000800002000008010020000000100000000801000004008010000000080000000400801002004008010000040000100200000801002000008000000000080000000000800000000000000020040000000200000800000004008000020040080100200400001000004008010020000080100000000800002004000000020000000000200000001002004000000020000000100000400801002000000000020040080100200400001000004008010000040080000000400001002004000000000000080100000400800000000008010020040000100000000001 0x1002000000000000040080100000400800000000008010020040000100000000000000000008000020040000000200400800002004000000020040000100200400001002000000000000040000100200400801000000000000020000000100200400800000004008000000040080100000400801000000008000000040080000200000001002004008010000000080000000400801000000000010020040080000200400000000000008010020000080000200400000002000008010020040000100000000801000000000000000000000000200000800000004000010020000000000200400001002004008010020040080000200400001002004000010020040000000200000800000004008010020040000100000000000002000008010020040000000000000000002000000010000000080000200000801
    0x801002004000010020040080000200400800000000008010020000000000200000000000004000010020040000100000000000002000008010000000000000000400800000004000010000040080000000000001002000008000000000080100000400800000000008000000000080000000400001002000008010000040080000000400001002004000000000000080000200400800000000000000000000000100000000000002004000000000000000100200400800000004000010020040000100000000801002000000000000040000100200000801002000008000000000080000200400000002004000000020000080000200000000002004008000020000000100200000800000000008000020000080100000400000002000000000020040000100000400000002004008010020000080000000400801 0x8010020000080000200400001000004000010020000000000200000000000000008000020040080000000000800002004008010000040080000200400001000004000000020040000000200000801002004000010000040000000200000001000004000000000000080100200400001000000000000000000080100000000800000004000010000040080000000000801000000000010000040000000000400800002000000010020000080000000400801000004000000020000080000200400801000000008000000040080000200000000002000008010020000080100000400800000000008000020040080000000000001000004008010000000000100000400000002004000000020000080000000400000002000008000020040080100200000801000000008010020040080000000000001
    (by decide) (by decide) (by rfl)

private lemma h_230 : ¬ ∃ cv : Fin 230 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 230, cv j ≠ 0 → t + j.val < 2 * 230 - 1) →
      ∑ j : Fin 230, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 230 1
    0x800000000000000020000080000000400000002004000000020040080100000400001000004000000020040000000200400800002004000010020040080000200400000000004000010020000080100000000801000004008010000040080100000400001000004008010000000080000000400800002004008000000040000000200400801002004008000020000080100000400801000004000000000040000000000400000000000000010020000000100000400000002004000010020040080100200000800002004008010000040080000000400001002000000010000000000100000000801002000000010000000080000200400801000000000010020040080100200000800002004008000020040000000200000801002000000000000040080000200400000000004008010020000080000000000800 0x801000000000000020040080000200400000000004008010020000080000000000000000004000010020000000100200400001002000000010020000080100200000801000000000000020000080100200400800000000000010000000080100200400000002004000000020040080000200400800000004000000020040000100000000801002004008000000040000000200400800000000008010020040000100200000000000004008010000040000100200000001000004008010020000080000000400800000000000000000000000100000400000002000008010000000000100200000801002004008010020040000100200000801002000008010020000000100000400000002004008010020000080000000000001000004008010020000000000000000001000000008000000040000100000400800
    0x400800002000008010020000000000200400800000000000010000040080000200000800000000000010020040000000000400800000000000000020040080100200000800002000000000000000000100200000800002004008010020040000100000400800002004008010020040000100200000000000000000010020040080000200400000000004008010000000000000000400801002000008000000000000000000000801002000000000020040080100000400800002004000010000040000100200000800000004008010000000000000000400001002000000000020040000100000000000000004000010020040000000000400800000004000010020040000000200000001000000008000000000000000200400000002004000010020000000100200400801002004000000020000000100200400801 0x1002004008010000000080000200400000002000000000020040000000000000000000004008010000000000000200000801000000008000000000000000000400801000000000010020040000000200000000002000008000000000000000200400000002004008000000000000000200400001000000008000000000000000200400001000004000010020040080000000000001000000008010000040080000000000001000000000000020040080000000000800000000008000020000000000200400001000004000000020040000100200000801000000008000020040080000000000001002000008000000000080000200400801000000008010020040080000000000801002004008000020000000100200000001002004008000000000080100000400800002004008000020040080000200000001
    (by decide) (by decide) (by rfl)

private lemma h_231 : ¬ ∃ cv : Fin 231 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 231, cv j ≠ 0 → t + j.val < 2 * 231 - 1) →
      ∑ j : Fin 231, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 231 2
    0x4004000000000000000200000040000020008004000001000800000400000080080020010000000002001001000400200100100040000010008000000001000000800400000000000040000000004004001000800000000200000040020000010000004001001000800200100100000020020010008004001001000000400200000040020010010000004001000800400000100100080020020000008000002000000400200000080040020010010004002000000000400000100080080000000010000000000000800400000100100040000010008000004000000000400000200000040020020008004000000000800800000200080000020000010000004001000800400000000000080000020010004000000000000400200000000080000020010000002000000800800200000000000000010010000000002000000800400000000000040000010008002001000000000000100080080000020000004002000001000800000100080040020020008000002001 0x4000002001000000200100000000000020008008004001000800000400000080040020000000000004002000000000400100100080040000000000004002000000800200200080040000010000008000002001000000000100100000000010010008000001001000400400200100080000000000004004002000800400400000100080040020000008002002000000400400200000040020010000000002002000800800400000000000000020010004004000000800000000100100080000010000008004002000000800200100080080000010008000004002000800000400200000080000010010008002002000800000200000080000020010010008004002001000400200100100080040000010000002001000800000400200100080040010000008004002000000000200200100080000020008004000000001000400400000000080020020000000002002000800400400100080080020010000004000001000000800400000080040020020010004004001
    0x8000004002000800400200200000000000000000008002001000000800200200000040040020008008002000000800800000200100000020010010000000002001000800000200000000040020000008004001001000000400100000000000000010008004000001000000200200000040020000008000002000000800800200000080040020010000004002000001000400200000000080020000008000000000001000400000200000000040010008004000001000000000000000100000000020008004000000001000400200100100000020010010008004000000800000400100100080020000010008000000000000800400000100080000000000008004002000800800000100100040040020008008004002000000400000000100000040020000000004002000800800400100000080000000010008004000001000800000000080040040020010008004000001000000200200080040000000008008004000000000800000200100080000020008000004000 0x2002000800800200000000080020010010004004002001000400000100000080020000000004004002000800400000100000040020000000004000000001000000200000000000000010008004002002000000000200000080000040020010000000002000800800200200000040020000008004004002000800400400200080080000010010008000001000000000000200000000020010008008000000000000000400100100080020000010000000001001000400400100100000000010010004002002001000000400000000080000000000000002001000800800200100100040020010010008002000000800400400100080000000020010004002001000000400000000080040000020000008002001000800800000200000080000010008004002001001000400000000000080000010008004002001000000000000000100040040020000004000000000800000200000100000000010010000000002001000800400200000000020020008008004000
    (by decide) (by decide) (by rfl)

private lemma h_232 : ¬ ∃ cv : Fin 232 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 232, cv j ≠ 0 → t + j.val < 2 * 232 - 1) →
      ∑ j : Fin 232, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 232 1
    0x400001002004008010020040080000200400000000004000010000040080100000400000002004000000000000080000000000800000000000000020000000000200000800000000000000000000080100000400801000004000000000000080100000000001000004000010020000000100200000000002000000010020040000100200000801000000000000000000000000200400000000000008010020040000100200000000002004000010020040080100000400001000004008000000000000000200000800000004000010000000080100000400800000004008000000000000000200000800000000000010020000000000000400801002000008010020000080100200400801002004008000000040080000000400801002004008010020000080000000400001000000008010020040000000200400801 0x200000801000000008010020040080100000000000002004008010000000080000000000001000000000010020040000000200400001002000008000000000080000200000000000000000010000040080000000000801002000000010020000080000000000801000004000000020000000100200400000002000000000000000080000200400000000004000010020040000000200000001002004008000020000080000200000800000004000010020000080000200000000000000000010020040080000000400001002004000010000000000000000000800000004008000000040080000000000001000000000010000040080100000000801000004008000020040000000200000800002004000010020040000000200400000000004000000020040000100200400000002004000000020000000100200000001
    0x100000400801000000008010000040000000000400801000000008010000000000000200000001002000000000000000000000000000001000004000000020040000100000000001000004008000020000000100000000001000004008000020000080100200400801000004008000000040080000000000801000004008010000040000100000400001000004008000020040000000200400801002000008000020040000000000400800002000000000000040080100200400001000004000000020000000000200000000000004000000020000080100000400800000000000010000000000000000400001000000008000000000080000000000800002000008010000040080100000000000002004000010000040080100200000800002000000000000040080000200000801002004008010000000080100200000801 0x2004000000020040080100000000801000000008000020000080000000000001002000008010020000000100000400801000004000000020040000100200000000000004000000020000080100200000001000004000010000040080000000000801002004008010000000000100000000001000000008010000040000100000400800002000008010000040080100000400001002004000000000040000000200400801002000008010000040000000000400001000004000010000040000000200000000002004008000000000080100200400000000000000010020000000000200000000000004008000020000080000000000001000004008010000000000100000400800002000000010000000080000200400800000000008000000000000000000000801002004008000000040080000000400001
    (by decide) (by decide) (by rfl)

private lemma h_233 : ¬ ∃ cv : Fin 233 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 233, cv j ≠ 0 → t + j.val < 2 * 233 - 1) →
      ∑ j : Fin 233, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 233 4
    0x1001000300100010004000000c004001000200000040010002000c00400000010010002000800200000020008000000c000001000000040000004000000c00000080040000004000000300040000004000000c002000000100100040000002000c00100100020004002000c004000c002001000300000020004003000800200080020000004000c00200000000010003000c00300000000000002000400200000000008004000000000000030000000000800200040030004000000400200040000000004000c0010000003000000200040000008000000c001001000300000000004004000400000040030004004000c0020008001000800300080020008002000800000000010004000000000400040020010004001000100080000000001000400100080010000004000400100080020000001000c0010004001000c0010008004000800400040010010003000400300100040008002001000200100000004004000c0000008002000000300100000010001000000300080000010001000c0040008002000800400040030010002000c002 0x4000400000000020004003000400000100030004002000400100080010004003001000100000010004003000c003000400300040020010002000400400080010004002000c00100100030010003000000400100010000004000c0040000000000c0010008004000c00100080000010001000000200000040000003000c0040008001000c0030008001001000300000030010002000c0010008003000c002000c0010010001000c0030010002000c0040008000000c003000000300080010000003000400100100040000002001000200040000000003000c00100100040004003000800100000040000002000c004000400300100000010001000800300080020010004000c003000c003000c004000c002000c002001000100040010004000000000200040040008002000c00300100040000004000000400080040008002000400300000000000002000400300080000004003000400300000000000001000000200080040010004000c001000000100040010010003000c0020000001000000400080020008003000c0030010002000c0000000002
    0x10004001000400040030010001000800300040020004003000400400040030000002000c004000c00400000030000002000000000100010004002000c000001000000100020008004000c0030008000001000300040020004000000400300040030000001000c00400040000010004000c0030008003000c002000800400040020004001000000300100030010003000c002000c0020000000000c00200100030010002000c0000008003001000100000000004004000400100040000010002000c0010004001001000300080030000002000400400040030008000000800300040040004003001000400100040000000000c000001000200000040004004000c00000000040010003000800000040010010003000400100000000008002000800300080010010003000c0020008002000c000000c0030004001000c004000400100000020010000001000000100020010004000800200100000004002000000200100030000000000c003001000000100010000001000800000100010010001000800100000020010000000c002000c003000c0010008004 0x40010004000000c0000008003000c002000c003000400300080040010004000c003000c00200000020004004000800100040040004000000400100080000004004000c004000c003000800300040010008003001000100000010008002000c0040004003000c002000c001000400400040010008001000800100100020008001000c003000c003000400400040020010001000c000000c000000c001000000000080010010004000c00300100010008003000c003000c000000c00400040040010000000000300000020004000000800400100000000002000c00100040020010003000c003000c00100080000008003000800000040010010004000c004000c004000400000000030000004000800400000000000002000400200000030008001000800200100040010000000c000000c00100040010010000000c00000080030004001000c0030010000000000000040040000004001000000040020010004000c00400100010000001000400100040000004004000c0020004004000c0020008004000800200080030010002000c0030004004
    (by decide) (by decide) (by rfl)

private lemma h_234 : ¬ ∃ cv : Fin 234 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 234, cv j ≠ 0 → t + j.val < 2 * 234 - 1) →
      ∑ j : Fin 234, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 234 1
    0x100000400801002004008010020000080100000000001000004000010020040000100000000801000000000000020000000000200000000000000008000000000080000200000000000000000000020040000100200400001000000000000020040000000000400001000004008000000040080000000000800000004008010000040080000200400000000000000000000000080100000000000002004008010000040080000000000801000004008010020040000100000400001002000000000000000080000200000001000004000000020040000100200000001002000000000000000080000200000000000004008000000000000100200400800002004008000020040080100200400801002000000010020000000100200400801002004008000020000000100000400000002004008010000000080100200400000 0x80000200400000002004008010020040000000000000801002004000000020000000000000400000000004008010000000080100000400800002000000000020000080000000000000000004000010020000000000200400800000004008000020000000000200400001000000008000000040080100000000800000000000000020000080100000000001000004008010000000080000000400801002000008000020000080000200000001000004008000020000080000000000000000004008010020000000100000400801000004000000000000000000200000001002000000010020000000000000400000000004000010020040000000200400001002000008010000000080000200000801000004008010000000080100000000001000000008010000040080100000000801000000008000000040080000000400000
    0x40000100000000800002004000010000000080000200000000000000008010020000080100200000801000004000000000040080000000000801000000008000020040000100200000801002000008000000000000100200400000000004008000020000080000200400800000004008010000000080000000400000000004008010000000080100200000000002000008010000000080000200000800002004008010000040080100000000801000004008010020040080000200000800002000000000000000080100200400801002004000010020000000000000000800002004008000000000000000200000800002000008000000000000000000000800000000000010000000000000000000801000004008010000040000000000000800000000000010000040000000000000000002000000000020000080100200400001 0x100200400800000004008010020040000100200400001002000008010020040080000000400001002004000000000000000000200000801002004000010000000000100200000001000000000010000040000000000000001002004008010000040080000200000800000000000010020040080000000000001000004000010000000080000200400800000000008010020000000000200400001000000008000020040000000000000000000000008010020040080000200400001000004008010000000000000200400001002004008010020040080100000400800002004000000020000000000000000800002000000010000000000100000000000000004008010000000000000000400001000000008000020040080000200400000000004000010000040080000200000800002004000000000000080100200400801
    (by decide) (by decide) (by rfl)

private lemma h_235 : ¬ ∃ cv : Fin 235 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 235, cv j ≠ 0 → t + j.val < 2 * 235 - 1) →
      ∑ j : Fin 235, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 235 2
    0x20000008000000000000000800200200100000000000010004002002000800400000100000040020020000008000000000800400000000080040000000008008000000000000000200100000040020010010000002002001000800200200080000000010010004002000000000800400000080040000020000004002001000800800200100080080000010010000004001001000400400000000000020010010004002001001000000000000080000000000010004004000000800800000000000080000000010008004000000800800200100080040000010008008004000000800400200200080040040000010008000001000800800000100080080020010008008004000000800000000000000080040010000008004000001000800400000000000000000000000002001001000000000200000040040010008004000000001000000200100080040000010008000000001001000400000100000040040000010008004001000000800200000100000020020000008002001 0x40020010010004000001000000000000100000000040020010000004001001000000400000080040020000010004000001000800800200000080080040020010000004001000000000400200000000020020000008000001000000400400100080040020010010000002002000000000000100080040040000008004002000000800000000200000080000000000004004002001000800400100000000040020010000000001000000800000200000080040020010008000001000000800200200080000020010000004002000000000400200000080040020000008008000002001000000400200100040020020010008004001001000800200000080000040010010000000002000800800200200100000020020008004000002001000800400000000000040010010004002002001000800400100100080040000008004004002000800800000200080080000010000008000000001000000400200000040000010010000000001000000800400200000040000010000000004001
    0x80080000010008008002001000800400200000100040000020010004000000000000800400200000000040010010000004000000000800200000100080020000000000002001000000000400000080000040020000008002000000000400200200100000020010008008000001001000400200200080080000020000004000001001000000400200080080040010008004004001001000000000100000040040010000004000000000800400400100100040020010010000002002000000000400100080040000000010008002001000000800000100100040020010008004000001001000800000200000080040000000008004001000000800400100000080020020000004000002001000400400000080080000020000004004002000800400400100080080020010008000004000000000000400200080000000000010008002002000000000000100080080000010008008000000000800000200100100080020000000004004002000800400000000080080020010008004004001 0x40010008000004002000000800400100080000020010010008000000000000800200200100080020020000000000002000800800000100080040000020000000004000000000800200000100040020000008008002002000800000200000100040020020000008002001001000400200200100000020010010008000001000800400200000100000020010000000002002000000400400100080040000000010008004000001000000200200000000000000008004004002000000000400200100040020010010004000000001000000400100000040020000000004004002000800800400200100080040010008000002001001000000200100080040020020000000000002000000800400100080080040020008008000000000800800000000080000000010008008004000001000000200000100040000000008004004001000800000400200000000040010010008000002000000800000100080000020000010004000002000000800000000100000040020000000000001
    (by decide) (by decide) (by rfl)

private lemma h_236 : ¬ ∃ cv : Fin 236 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 236, cv j ≠ 0 → t + j.val < 2 * 236 - 1) →
      ∑ j : Fin 236, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 236 1
    0x100200000800002004000000000040000100200400000000000000010000000080000000400000000004008000020040000000200000801002000000000000040000100000000801002000000010020000080100000400001000004000010000040080100200400800002000000000020040000000200400801002004000010020040080000000400000002000008010020040000100200000001002004000010020000000100200400001002004008010000040080000200000001000000000000020000080100000000801002000008000000000080100200400001000004008000020000000000000000801000004000000000040080000000400801000004000000000000000000000000800002000000000020000080000000000800000004000010020000000000000400801002000008010000040080100000000001 0x20000000000000000001000004008010000000000100000000001000004000010000040080100000000000000004008010020040080000000400801000004008010000000080100200000000000000008000020040080100000400800000000008010020040000100000000801002000008000000040000100200000801000004008010000040000100200000800002000000000000000080100000400000000000008000020040000000200400000002004008010020040000000200400000002004008000020040000000000400801002000008010020040000100200000001000000008010000000000100000400801002000008010020040080000200000801000000000000020000000000000000801002000000010000000000100200000001002000008010020040000100000400001000004008010020040000000200000801
    0x10000000000000200400800000004008000000000080100200000001002000000000020000000000000400001000004000010000040080000000400801002000008010020000000100200400001000000008000020000080100000000000002004000000020040000100000000800002004000010020040000100000400801002004000000020000080100000400800000004008010020000080100000000001002004000010020040000100200400001002004008010020000000100000400001000000000000020040080000200000001002004008010000040000100000000000002004008000000000000000200000000000004000000000000000100000400000002000008010020040080100000000001000000008010020040000100000400001002000008000020040000100000400800000004000010000040080100000400001 0x40000000200000801000004008010000040080000200000000002000000000020040080100000400800002000008010000000000100000000800000000000010020040000100200400001000000000010020040000000200000000000004000000000040000000200400801000004000000000000000100000400800000000000010000000080000000400801002000008000020000000100200400800000000008010000040080000200000001002000008000020040080100200000000002004000000020000080000200400001000004000000000000080000000400000000004008010000000000000200400000002000000000020000000100200400000000000000000000000080100200000800002004008000000040080000200400000000000008010020000080100000000800002004008000020000080000000400801
    (by decide) (by decide) (by rfl)

private lemma h_237 : ¬ ∃ cv : Fin 237 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 237, cv j ≠ 0 → t + j.val < 2 * 237 - 1) →
      ∑ j : Fin 237, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 237 1
    0x10000000080100200000801002004008000020000000000000000001002000008000020040000000200400001002000000000020040080100000000000002000008010000000080100200000800000000000010020040000100200000800000004008000000000080000200400801002004000000000040000000200000000000004008010000040080100200400801000000000000000000000000000000800000004008000020040080000000400800000000000010000040000000000400801000000000010020000000000200400800002000008010000000080000200000800000000008010000000000000200400800002004000000020040000100200000800000000008010020040080100000400000000000008000020000000100000000001000000000010020040000100200000001000000008010020000000100000400801 0x10000040000000200000001002000000010000040000000200000800000000008000000000000100000400800000004000000020040000100200400000002004008010020000080000200400001000004000000000000080000000400000000000008010020040080000200000000000000000000020000080000000000000002004008010020000000100000000800002000008000020040080100000400800000004008000020040080100000000000000004000010000040080000000000001000000000010000000080000000000800000000008010020000000100000400800000000000010000000080000000000801002004008010000040000000200000800000000000010000000080100200400001002004000000000040000100200400801000004000000000000000100200000000000000000010000000080100000000001
    0x8000000000000100200400000002004000000000040080100000000801000000000010000000000000200000800002000008000020040000000200400801000004008010000000080100200000800000004000010000040080000000000001002000000010020000080000000400001002000008010020000080000200400801002000000010000040080000200400000002004008010000040080000000000801002000008010020000080100200000801002004008010000000080000200000800000000000010020040000100000000801002004008000020000080000000000001002004000000000000000100000000000002000000000000000080000200000001000004008010020040080000000000800000004008010020000080000200000801000004000010020000080000200400000002000008000020040080000200000800 0x20000000100000400800002004008000020040000100000000001000000000010020040080000200400001000004008000000000080000000400000000000008010020000080100200000800000000008010020000000100000000000002000000000020000000100200400800002000000000000000080000200400000000000008000000040000000200400801000004000010000000080100200400000000004008000020040000100000000801000004000010020040080100000000001002000000010000040000100200000800002000000000000040000000200000000002004008000000000000100200000001000000000010000000080100200000000000000000000000040080100000400001002004000000020040000100200000000000004008010000040080000000400001002004000010000040000000200400800
    (by decide) (by decide) (by rfl)

private lemma h_238 : ¬ ∃ cv : Fin 238 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 238, cv j ≠ 0 → t + j.val < 2 * 238 - 1) →
      ∑ j : Fin 238, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 238 1
    0x1000000040000010004001000200080040004004000c0040000000000000200100020000000000400200040000008003000c002000c0040010001000400400080000010004000400100100010010000000c003000c001001000300080030008000000c0040000004000000200000030004001000800200100040000000000000400100010004004000800300000030010001000400200040000010000001000100000030004001000000100100010004002000400000000010000003000c0020008000000c00100100000000000000400000000010010000000c003000c003000800100080040000004000000400000010008002000c0020000003000000400040020004004001000100100020000002001000400080010000003000c004000800200000030000004000c0020008004000c000000800200040040008003000800400040020000003000c00200100030004004000c0010000002000c00100000020000000000000000000040010002000000300080010008000000000000040020004000000c0020010004000800100000040010004000400300040020000000 0x800300040030000004001000400000040000003000400300100030004003000800200080040008000000c0020000001000000100080030008004000c000000c001000000400040000000002000800300080040004001000000400100010008004000c00100040010010004000c001000c000000c000000000000100030010002000800000100000000004000800100040020000001000400400100030010003001000300040000010001001000300080030000000000800100040000008002000400100000020008000000400300000000008001000000300040000010002000c002001000400100030008001001000200040010000002000400100080000008002000400200000040008003000000000000020008004001000400000000008004000800300080020010001000400000100030010001000c00100080020004003000400000100020000000000400200000040010001001000300080000008001000000200100000008002000c00100100020000000001000400000030010001000c000000800000000010008003000800400080030004004000c0020000000
    0x20008003001000400100030004000000800000000010010000000c0030010002000c00400080030004003000c0000008001000c000000c000000c0010004003000000000040030000002000c0000000003000000400080010008002000c0030010001001000200080000008003000400300000020010001000400300100030010000000c000000c001000c002001000300080010000000000c002000c0010008000000c002001000200100000010002000c004000c00400100010010000001000300000040008002000400200000010010003000c002001000400080000004003000c00300080040010000000800400080030010004000c004001000000000010010003000c0020008000000800200100030000000000000400100040010003000c0020000004000000300100020010003000c00300040040010001000c0040008002000c000000c000000400200080030008000000000100100040000001000c00300000030008000000000400040030000003000400100000000008003000c000001000200100030004003001000100040010008004000c00300100000000002 0x100000020010001000c004000c00400100000004003000800200080010000004000c0000010000000000400080040000003000c0040010002000c00400000030000001000000300100030010004000c004000c001001000300100030008003001000100040020004001000c003000c00100040010008004000c00200080000000004000c00200080040008004001000000080040004000000c0040008000001000400100000000004000c00200040010010000000c00300040010004003000c001000c00200100030008002001000100080020008002000400100100040000002000c00200100010008001000c004000400400100010004002000400400000000010000001000300040020000004000400200100040010004000000400040020010000000400400080010004004000400000040040010000000800000040020004002000400400100020004000000c0040004004000c0010010003000c00400080000000001000800400080030008000000c000000c00000000010004003000800300100000008002001000000000040000003000400400040000008002
    (by decide) (by decide) (by rfl)

private lemma h_239 : ¬ ∃ cv : Fin 239 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 239, cv j ≠ 0 → t + j.val < 2 * 239 - 1) →
      ∑ j : Fin 239, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 239 1
    0x10020000000000000400800002004000010000000000100000000001000004008010000040080100200400801000004000010020000000000000000800002000000000020040080000200000000002000008000020000080000000400001002000000000000000080000000000001002000000010000000000000200000001002004008010020040000000200000000000000000010020000080000200000801002004000000000040080100200400800000004008010020000080000200000801000004008000020040000100200400001000000008000000000080100000400000002004000010000000000100200000001002004008000000040080100200400001000000008010020040080000200000800000004000010000000000000200000800002000008010020040080100200000800000004000010020040000100200000801 0x4008010000040000000000400801002004000010020000000000000400001002004000000000040000100000400000000004000000000040080100200000800002000008000020000000000200400000002000000000000040000000200400001000000008000000000080100200000801002000008010000000000100000400800002000000000000000080000200400000002000008010020000000000000400801002000008010020000080000000400000000004000000000000080100000400001002004000000000000000000000000001000000008000000000080100200000801000004000010020040000000000000000002004008010020000080100200400800000004008010000000080000200400801000000000000020040080100000400000000004000010020040080000000400800000000000000000040000000000400001
    0x2004000010000000000100200000800000004008000020040000100200000801002000000000000040080000000000801002004000010000040080100200400001002000000000020040080000200000001002000000000000040000000200000800000004008000000000000000200000000000004008000020000000100000400800000004008010020000000000000400801002004000000000000080000200400000002000000010000000000000200000001002004008000000000000100200400801000004008010020000080000200000000000004000000000000000100200000801000000000010000040080000000000000002004000010020000080100000000000000000008010020000080100000000801000000000010020040080000000000801002000008000000000080000200400000000000000000000000080000200400801 0x80100200000800000000008010020040080000200000001000000008010020000080100200000000002004008010020000000100200000001002000008000020040000100000000001000004008000020000000100200400801002004008010020040080000000000001002000000010000000080000000400001002004008010000040000100200000801000004000000020000080000200400801002000008010000000080000200000000000004008000000040080100000400801002004000010020040080000000000801002004000010000040000000000000000002000000010000000080000200000801000004008000000040080100000400800000000008000000000000000200400801000000008000020040080000200000000002000000000000000000100000000001000000000010020000080100200000001
    (by decide) (by decide) (by rfl)

private lemma h_240 : ¬ ∃ cv : Fin 240 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 240, cv j ≠ 0 → t + j.val < 2 * 240 - 1) →
      ∑ j : Fin 240, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 240 1
    0x800000200000000080040020008004004001001000800400200100000000000000000002000000800400400100000080040000010008004000000800800400100080080040010008008000002000000400200200080080020000008008000000000800000400000100000040020000008000001000800800200000100000000010008008000001001000000000200080040000000010004004002000800800000100000080020000008000002002000800400200200080000040020008008004000000000800000100100040040000000008002002000000000000100000080040010010004004002000800400000100100040000020000004004001000800000200100100080000000010004004002000000000400100100080040000000008000001000800000400200080000000020000008000002000800800200000000080000010008008002001000000400200000080000020020008000004000001000400400100000080020000010000000001001000000000000080080000010008004002002 0x1000800400000100000020000000004000001001000000200100080000020020008004002001001000800200000100000020000010008000000000000000400200100080020010000000002000000000400400200100040040020000008004000000000800000200100000020000008008000002001000400400000000040020010010000002001000000400000000080040040000010000004000001000800000100080000020000000004002002000800800200200100040020010000000000000000800800200000080080020000010008004002000000400200100080000040020010004000000000800000400200080000020010010004002001000000800400000080000020000010000000000000800800000000080040040000008004002000000800400000000080040000000000008004002000000400000200080000000010010004002000000000400000100100040040010010000002000000800000200200000040040020000008004002001000000000100100000000020008008000002
    0x1001000000400100000040020010008000002001000000000400200000040020020000000004001000000000400100000040000000000008000002000000800000000080000020000000008002002000000000000100080040020020000000000001000800400200200080040040020008000002001000000400400200080040040000008004000002000000400200200000080000000010004000000000800800400100000040020020000008002002001000400200200100080020000008004002001000800800000200080000000000000008004000001000800200200100080000020000004000002000000000400000080040020010000004002001000000000000100100080020020010008000001001000800200100080040020010000004000001001000400200100000080020010010008004000000000400400000000080040000010000004002000000400200200000000000020010008002000001000800400000000040020020008008002001000800400400000080040040010000000000000 0x400200100000040010010008002002000000400000100080000040010008004002002000000800000000100040040020000008004001001000800200200100080040010010004004001000800400200000100000040020000008004000001000800000100080040040010008004004000000800800000200000040040010010004000001000000000200000000080020020000004000002000800000400100080080000000000000004002000000800400000000040040010000004000001001000400400000080040020020000000004000001000800200000100040040000008008002001000800000400000100000000000010000004001001000400200100100000040020000004004000000800800000000000040000000008008004001000000000000200080000020010010000004000000000800400100100000000000008004004002000800400200000100080040000008000000000000000800000000000000040010010008004001000000000400100000000000010000000000000
    (by decide) (by decide) (by rfl)

private lemma h_241 : ¬ ∃ cv : Fin 241 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 241, cv j ≠ 0 → t + j.val < 2 * 241 - 1) →
      ∑ j : Fin 241, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 241 1
    0x1000000000010000000080100000400001002004008010000000080000200000001000004000010000040000100200000001000000000010020000000000200400000002000008000020000000100200000000000000008000000040000000200000000002000008000020000000100200400800002004008010020000000100200400001000004008010020000080000200000000000000008000020040000100200000800002000008000020040080000000000801002004000000020000000000200400000000000008010020000000000200400000000004000000020040080100200400800000004008010020040000000000400800002004008010000000080000000400000002000008010000040080100200400000000004008000000000000000200400800000000000010020000000100200400001000004008010000000000100200400001 0x1002004000010000040000100000000001000000008000000000080000200400000000004000010020000000100200000000000000000010000040000000000000000000004000010000040000000000000001002000008000020000000100000400000002000000000020040000000200400000000004008010000000080100000400000000000000010000040000100200400801000000008010020040080000200400800000000008010020040080000200000001002000008000000040000000200400801000004008000000000080000000000000002004008010000000080000200400000002004000000000040080100200400800000004000000000040080000000000801002000008000020000080000200400001000004000000020040080000200000000002004008010020000080000200000801000000008010020040000100200400801
    0x801000004000000000040080000200000001002000008010000040080000200400800000000000010020000000000200400801000004000010020040080100000400800000000008010020000080000000400800000000000010000000080000200000001002000000000000000080000000000001002000008000000040000100200000001002004008000000000000100200400801000000000000020000080100000000800000004000000000000080000000400801002000000000000040080100200400001002004008000020000080000000000001000000000000000040080000200400000000004000010020000000000000000801000004008000020040000000000000000002004008000020040000000200400000000004008010020000000000200400800002000000000020000080100000000000000000000000020000080100200400000 0x20040080000200000000002004008010020000080000000400000002004008000020040080000000000801002004008000000040080000000400800002000008010000040000000000400001002000008000000040080100200400801002004008010020000000000000400800000004000000020000000100000400801002004000010000040080000200400001000000008000020000080100200400800002004000000020000080000000000001002000000010020040000100200400801000004008010020000000000200400801000004000010000000000000000000800000004000000020000080000200400001002000000010020040000100200000000002000000000000000080100200400000002000008010020000080000000000800000000000000000040000000000400000000004008000020040080000000400000
    (by decide) (by decide) (by rfl)

private lemma h_242 : ¬ ∃ cv : Fin 242 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 242, cv j ≠ 0 → t + j.val < 2 * 242 - 1) →
      ∑ j : Fin 242, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 242 1
    0x4008010000000080100000400801002000008000000000000100000400001002004008000000040080000000400000000004008010000040080000000000801002004000000000000000000200400800000004008010020040080100000000000000004008010020000000000000000800002000008000020040080100200400800000004008000020040080000000400801000004008010020040000100200400001002000008010000000000000000000801002004000010020040080000200000001002000008000000000080100000400001002004000010000040080000200400800002004000010020040000000200000000000004008010020000080000200400001000000008010000040000000200000000002004000010020000000100200400000002000008000000000000100000400801002000000010020000000100200000801 0x800000004008010000000000100200000801002000000010020040000100000000000000000000000000040000000200000801002004000010020000080000000400800000004000000020000000000000400801000004000010020040000000000000800000004008000020040000100000000800002004000010020040000000200000801002004008000020000000000200400000000004008000020000000000200400000002000000000020000000100200000801000004008010000000000000200400800002004000010020040080000200400800000004000000000040080100000400801000000000000000000080000200400801000004000010000040080100200400000000004008010020040000000200000801000004008000020000000100200000801000000000000020000080100200000001000000008000020000000000000400001
    0x400000002004000010020000000000200400801000000008000020000000100200000801000004008010020040000000200000000002004008010020000000100000400800002004008000000040080100000000800000000000010000000080100000000800000000008000020040080100200400000000000000010000040080100000400801000004000010020000000000200000001000000008010000000000000200400000000004008000020000000000200000801000004000000000000000000200000800000000000000000040080000200400801000004000000000040000000200000800002000000010000040000000000000801000004000000000040080000000400001002000000000000000080000200000000002004008000020000000100200400001002000000000000040000000200400001000004008000020040000100200000001 0x1002004000000000040080000200000000000000008000020040000000000000001000004008000020000080100200400000000000008010020040080000200000801002000000000020000000000200400801000004000000000000000100000400000002000000000000040000000000400800002000008000020000000000200400000000004008000020040080000200000000000004000000000000080000200400001000004008000000000000000200000801000000000000000000080000200400800002004008000020000080100000000001000000000000000000080000200000800000000000010020000000000200000000002004008000000000000000200000800000000008000020040080000200000000002000000000000000000000200400800002004008010000040080000000400801002000000000020040080100000000801
    (by decide) (by decide) (by rfl)

private lemma h_243 : ¬ ∃ cv : Fin 243 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 243, cv j ≠ 0 → t + j.val < 2 * 243 - 1) →
      ∑ j : Fin 243, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 243 1
    0x2000000800800200000100000020010010000000001000000000000000080080000020008004002001000000800400000000000040000000000000002001000000400000000000020010008000002001000800800000200100080000020010000000000001000800400100080080020010010008002002000000400400000080040040000008008004000001000800000200080040040000000008000001000000000400100100080040020008000004000001000000000100000080000010008000004000000800800400200100080020020008008002002000000400200100100040020000000004000000001000000400200000080020010010004000000000800800400200000000040010000004002000000800000200200080000020020008008004000000000000200000100080040000010000004002000000400200000000040000010010008000002000800800400000000000000010010000004001000000400400100100040040010000004000000001000800200000000080040020008008004000 0x4004001001000800000100080080020010008008004002000800000200000100080020000000000000001000800800000200080040040020008004004000000000000000100100040000000008008000001000800400200200100080000010010008000000000000000200200080040020000010008000001001000400400200080080020020008004000002001000800200000000080020010008008000000000000800200200100040040010000000004000000800000400100080040020010000000004002000000000200200100040040010000000000000000000800400000080040000000010000000002000800800000000080040000000008004002000000800800200000080040020000010008002001001000800200200100040040010010004002000000800400400000100040000020000000002001000800400000100100000040010010000000000000800000000100000080000010010000004002000000800200000100040040010000008000002000800400400200080040040020000004004000
    0x10008000001001000400000100080080020000010008000002000000000000200100040020010000004000002000000400200100080080000010010004004002001000000000000100000000000000000004000000000800200000000040040000010004002001000800400000200080040020000008000004001000800800200200100080020020000008000000001000800400100100000040020000000000000001000800000000080040000000008008002000000800400000200100000020000000004004002000000400400100080000040010000000000000000000400000000080000020000008000004000000000400000100100000040000010008002001000000000200000100000040000008000002000001000800000000100080040020010008002002001000800200100000080000000008000004000000000400000100080080000010010008002001001000800400200100000000020010004004001000800000400000080000000010010004004001001000000400100000080000000000008000001 0x2000000000000400000080080020010010008000001000800400000100100040020010008004002000001000400200100100080040020008004004002000800400200100000080020020010000002001000000400400000080040020020010004002001000800800200000000000000010008008002002000000800200100080000040020008008000000000000400000200100040040020010008002002000000400400200100080040000008008002001001000800000000100080040000008008004000000000000200200000040020000010008004002000000000200100080080040010008004004002001000400000100080080020010000000002001000800000200100080080000000010000002001000800400200200080080040000010000000001001000000200200080000020000008004000000000800000200100100040000000008000000001001000400000000080080040020000008004001001000000000100080040020000008008004000001000400400000000080040010000008002001
    (by decide) (by decide) (by rfl)

private lemma h_244 : ¬ ∃ cv : Fin 244 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 244, cv j ≠ 0 → t + j.val < 2 * 244 - 1) →
      ∑ j : Fin 244, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 244 1
    0x200400000002000008000000040000000200400801002004008010020040080100200000800000000000010020040000000200000000002004000010000000080100000400000000000008000020000080000200400801002004000000020000000100000400801002000000010000000000000200400800002000000000000040080000000000000000004000010000000000000000400800002000008000000040080000000000800000004008010020000000100000000800002000008010020000080100200000000002000000000000040080000000400800002000000010000040080000000400000002004000000020040080000000400000000000008000000000000100200000800000004000010000040000100200000800000004000010020040000100000400000000000000000020000000000200000001002004000010000000000000000400801 0x200000801002000000000020040000100000400800000000000000000000000000000000801002000008000020040080000200000801000000008000020000080000000400001002000008010020000000000200400000002000008010000000080100000400000000000008010020000000000000000000002000000000020000080100200000801000000000010000000000000200000001000004008000000040000000000400001002000000000000040080100000000000002004000000000040000000200000000000004000000000040080000200000800000000000010020000080000000000800000000008000000000080000000400000000004008010020040080000200400801002000000000000000000100000400000000000008000000040080100200400801000000008010000040000000200400000000000008010000000000000000000001
    0x100000000801000004008000000000080100200400000002000008000000040080000200400001002004008010000000080000000000801002004008000000040000100200000801002000000010020040000000200000000000004000000020040000000200000000002000008010020040080100000000000000004000010020040000100200400001000004008000000000080000000400000002004000000000000080100000000001002000008000000000080000200400001000000000000000000080000200000000000000000010020000080100200400001000000000010000000080000200000800000004000010000000000000200400001000000000010020000000100000400800000000000000020000080000000000801002000008000000040080100000400800000000000010000000080100000400001002000008010000040080000000400000 0x400801000000000010020000080000000000000002000008010000000000000000400001002000008000020040080100000000000002004008010020000080000200400800000000008000000000080100200400001000000000000000040000100000000800000000000010000000000100200000800002000008000000000080100000000001002000008010020000080000000000001000000000000020000080100000400001002000000000000000080000200400000000000000000020000080100200000801002000008000020040000000000400000000000000000020000080000200000000000004008000000000080000000000801002000000000000000080000200000000002000008010020000080000000000800000000000000000000080100200000801002004000010020000000100200400800000000008010020040000000200400000
    (by decide) (by decide) (by rfl)

private lemma h_245 : ¬ ∃ cv : Fin 245 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 245, cv j ≠ 0 → t + j.val < 2 * 245 - 1) →
      ∑ j : Fin 245, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 245 1
    0x400800002000000000020040080000200400000002000008000000040080000000000801002004000010000040080100200000800002000000010000000000000000400801002004008000000000080100200000000000000000010000040080100000000000000000000000020040080000000000801002004000010000040080100200400001002000000010000000080000200400801000000008000020000000100000400801000000008000020000000100200000800002004000000020040080000000000001002000000010000000000100000400800002000008000020000000000000400801000000000000000000080000000000001000004008010020000080100200000000002004008010000040000000200400001000004000000000000000000200000800000000000000020000080000200400801002004000000000040080000200400001 0x100200000801002000000000020040000100200000800002000008010000000000000000000001000004000010020040000000200400001002000000000000040000000000000000002004008000020000080000200000000002004000010000000000000200400800000004000010020000000100200000801000000008010020040080100200400000002000000000020000080100200000800002000008000000040080100200000801000000000000020000080100200400001000004000000000040080000000000801000004008000000040080100200000800000000008000000040000000200400800000000000000000040000000200400801000000000000000000000100200000000000000008010020000000100200400800000004008000020000080100200000800002000000000000040000000200000800000004008000020040000000200400801
    0x80100200000001000000000000000000000000200000800000000000010000040000000200400000000000000000020000080000200400000002004008010020040000100200000000002000000000020040080100000400801000000000010020040000000200400800000004000010000000000100200400800000004008000000000000000000400801002004008010000040080000200000801002004008000000000080100000000000002000000010020040080000000400001002000008010020040000000000000000002000008000020000080000000000001002000008000000000000100200000800000000008010020040080100000000801000000000000020000080000000000000000004000000020000080100200400800002000008010000040000000200400800000000008010020040000100000400801000000000000020000080000200000801 0x800002000008000000000080100000400801002004000010000000000000200400001000004000010020040080100200000800000000008000000040000100000400801002004000010020040000000200000801002000008010020040000000000000800000000000000020000080000200400801000004008000020040080000200000001002004000010020040080000200000800000004008010020000000100200000801000000000000000000000000000400000002004000010020000000000000400000002000008010000000080000000400800000000000000000040000100200000800002000000000000040000000000000000002004008010020000000100000400800000004000000020040080100000000800000000008000000000080100000000801000004000010020040080000200400800000004008010000040000100000400001
    (by decide) (by decide) (by rfl)

private lemma h_246 : ¬ ∃ cv : Fin 246 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 246, cv j ≠ 0 → t + j.val < 2 * 246 - 1) →
      ∑ j : Fin 246, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 246 4
    0x4002000000000040030008003000800000040030004004000c00100080000010001000400300100030010004000c000000c00300040040008000001000000040000000002001000400080030010003000c001000c002000800200000000008000000400000080030008002000c004000c004000400200000020004000000c003000c0030008003000c00300080030008001000400000080040008001000800400000010004004000800000080020000000000c000001000200100000004002000800200000000008001000400300040000004003000800300000020010004000c004000000000000030010001000400100080010008002000c004000400100080000008004000c00100040020010000000c00400080030008001000000400040020008004000c0010010004000c00400080020004004001000400000000000000000400100000040000001001000100100040010000000400100100010004001000800000080010000004000c00300080020010002000400400100000010002001000200040010008001000c0000010004000400000040040004004000c0000000002000000000080040004002 0x8000001000200080020008004000400100080030000000000c0020000003000c0020008000000800400100010008001001000400080040000003000c0000008004000c002000800200100040010004000c0000010001000800100080030000002000c001000c000001000200100010010000000400000080030010001000c0040010002000000000000000000000000c0010004000000000400000020010002000800100000000004001000c00000100030008002000400400100040004004000c00000040030000000001000100100010008004000c0030000000000800300100010010002000c0040010002000c001000c00000000000004000000400100080030004004000c00000000010008004000800000040020010004000400200000040000002000c0000004001000c0010010002001000400080020000000000c00100100010010003001000300100030008004001000400080000004001001000400100040000003000c004000400000080040000000000c0040008000000c0000008002000c004000c00400100010000001000800100080040010002000c00000080000000000000c000000c002
    0x3000000300080000004004001000000100040000001001000000000040010003000c0030000004000c0010008000000c0030000002000800000080000008002001000200080000010000000800400100040008002000000200000000004002000c00100100030000004000800300100000000001000000100000000000001000000000040020008004000800400100010004001000c0030008001000800300080000004000001000000000020010004000000100040020010002000800400000040000004001000300100030008004001000100040040010000000800200040030000000000c0030004000000c0040010003000c00300000030000000000c002000400100100000004003000400300080040010000000c003000000300000000000003000c003000c003000c00300040040004000000400000100040000001000c002000800400100010004002000c0020000002000800300100030010000000c0000010004000c0000010002000800300100020004004000400300040000010001000800400100010008002000c00100000040000001000c0000004004000000000040030010002000c0000004004 0x30010000000800200080040004000000c00000080010010000001000100040040000001000c00300080010008000000000000000040000000000c000000c00100040030000004000c003001000300000020010003000000000000030008000000000400080030010000001000100000040000002000c002000c0020010003000400400080030004000000c0010000003000c000000c002001000100040010010001000400400100030010000001000000080040004004000800000080020004000000c00100000020008001000c0030004000001000300040020004003000800400040020008000000c004000c00300100020008000000c000000c0010000001001000100100010010003000c001001000400100030000001000c00100100010010002001000200080040010001000800200000020000001000000200040000000004000400300040020000004000800100100000004002000c00400000010004000000c00200080040008003000400000100040004003000c002000000100080030008002000800300080040000001000c000000c000000800400100030010004000800000080010000004
    (by decide) (by decide) (by rfl)

private lemma h_247 : ¬ ∃ cv : Fin 247 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 247, cv j ≠ 0 → t + j.val < 2 * 247 - 1) →
      ∑ j : Fin 247, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 247 1
    0x30000003000c0010000002000000100080020004004000c0000000001000800100000010004004000800200100000004000000800300000040010004000000400100030000000000800400080040004003000c0040004001000c0010010000000c0000010004001000200040010010000000c00200000000008002000c0020008002000400400080030000002000000000040030000004000c0030000002000c0020000004000c004000400000100020000002000c002000000300000020000004000c0020004004000c001001000100100000000002000000400000030000002000c00200080020008003000000000000020010002000c001000c0030004003000000100040000010001001000200000040010004000400300080000010003000000000080020008004000c00200080000008002000400100080030000004000800400080040000001000000000000000004004000000300000040010004000400000080030010003000000300000030010003000c00300040030004004000000400080030000004000000400040030004004000c0000010003000400100100000004003000400000080030010002 0x2000400100000030004001000c004000c0000004004000c002000800100100010000004000400100080030004004000000200040040000003000c002000400200080040000000000c001000c00300080020010002001000200080000010001000000400000020008001000000000100010008002000c000000400100000040010003000c002000c00200100000008002000000100000000004000000c004000c002000c00200100020000003000000400040010004003000400200100030000003000c001000c0030000002000400100000020010000000c0010010000000c0000004003000c0020004001000400000080030000003000c001000000100040040010004000c00400000040008002000800300080020004002000400200080000000001000c00200000040008002000400100080030004002000c00000000010010002000c003001000000100010000002000c00000080040000004000400300040000000002000000000040040004004001000200040040008001000c00100100010004001000400300040030004004000400400100000008001000800000000040008001000c00300080020004002
    0x8004000c00400040040000001001000400000020000002000c004001000400040010000000000800200080040000001001000400040020008002000c003000c00200040040004003000400200100010008003000800200040030008001000400300000040000004000c003000000200000040008002000000000000020000003000c002001000200100030000001000c0000010001000800200080000000003000c003000c002000c0040000002000000400100020010002001000100040020008004000c00000100000004003000c00100080020000001001000100100020010003000c0010004003000c00000100040000002000c0000010001000c001000c00100100040010003000c004000400400040030000001000c00200100000000004000c003000c00000100020000002000800000000010010000000800100100000008004000c0040004001000400400040020008003000800000000010004003000000200000040004002000000300040030008002000c00300040020008001000000300040000008002000400400040030000001000000000000030000001000c0040000002000000300040030000004 0x100000004000000400100100000010003000400100000040000003000400000080040004000000c0010010002000c0010010004000c001000000000080020000001000c001000c0010000004000c0030004002000c000000800100100000004002001000100040000004003000000400000020010003001000100040030008002000c002000c003000c002000c00300000020000002000800100040040004001000c0030010003000000100000010004001001000300000040000002000000400040020010001000c00400100010000004000000000080010004000000800000040020000001001000100100010010001000c0040004002000000200100040004002000800300100040010002000000300000030000001000c004001000100040030000004000c004000c0040010002000c00300080000004000000c0000004001000000200100010000004000000300080030004003000c0030004003000c00100080010008002000000400100030000000000c001000c0000010001000800100000040008003000400100040030010001000400300040020004000000800000000000004003000c0030010004
    (by decide) (by decide) (by rfl)

private lemma h_248 : ¬ ∃ cv : Fin 248 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 248, cv j ≠ 0 → t + j.val < 2 * 248 - 1) →
      ∑ j : Fin 248, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 248 4
    0x800200000030000002001000300100010010003000c0020010002001000100000030008002001000000000000000000000800100100010010004000800400080040010002000c00300040000000000000800000100030000000000c001000c0000000000000c000000c001000800400000030000001000000400100020010003000c0030000000000c00400100030010002000c003001000200080000010000000c004000800200080040000004001000200040020004001000c00300080010010003000c002000000100000020004001000400100100030000003000c0010004000000c0020008003000000000080020010004000c00100100040000000000000300100040008002000400000080020004002000c0000000000000800300040020010003000c0040000002001000000040040010000001000400080030000004001000100080020000003000c002000c00300100040008000000c0010004001000000000040000010001000400400100020008002000000100100030010003000c0030010000001000100040040010001000c00400000030004001000800100100040004003000000300100020010002 0x100020010000001000200000040000001000800100040040010001000800200000000010004000000400000000000001000c0000000002000000400100020000000000c003001000400040040004001000c0020008004000c00400040010010000000400100040020000000000c002000800100100020008001001000300040020008002000c002000c0020010000000c00400080010000003000400400040030008004000c00200040040004003000c0000000000000c0010010000000400100040030000002000c003000c004001000300100000000001000c001000c00100040020010002001000000100000008002000c00300000030000001000800300000000004002001000400000010004000000400300100010010000000c0010008003000000000100020008001000c004001000000000010000001000c0000004003000800400040040008001000800200100000004003000400400080010010001001000300000030004003000c00400000020010002000800200040010010001000c00000080040008001001000000040010000001000c0030000000000c000001000400080010010003000c0010004002
    0x4000c001000c002000c0000008003000c00000100000010001000c003000c002000800000000040010004000c0000008003000c0020010004001000100040010010002000c00200040020010003000800400040040010002000400400080020004000000c000000c00100040000010000000c004001000000000000010000000400100100030010003000400000080010000003000800400100040000000000400100040010010001000c0000010000000c0030010003001000300080020010004000c001000000300000020004001000800400100000008003000800300100030004001000800200040010000003000c00000100010000003000800100080010008003000c0030004001000c002000c0020004000000800100100030000000000c001000400100000030010000001000400000000008003000000400080030000004000c001000c0020008002000c002001000400040040000000000800200040000010000000c0020010000000400200040040010001000400200100040008000000400200000040010002000c00200040000008000000000000040000008001000c000001000000040020004000000c000 0x3000000200000020008003000000300040020008000000c00000040020000004000c0020000001000800300100010008003000c001000800000000040010000000800100080010008000000c001000400200100010000004000800300000020010003000800200000020004000000c000001000300040030008002000400400100010010001000400100100010004000001000000100040008002000c0020008001000400300040000008000000800200080030004000000c0000010000000c00200100030008001000c0030008000000c000000000400080020000004000000200100000008003000800300080030008001000c00200100000010003000c00200100040004003000c0030010000000400000040000008001000c00300080020004000000c001000c001000c00300100010004004000000200000010000002000800000100030008000000c00000040040004002000400100040020004001000800400080040010000000c003000400000000010008001000000300080040008000000c00400040020008002000400300080020004002001000200000040000000000000200040010004003000c000
    (by decide) (by decide) (by rfl)

private lemma h_249 : ¬ ∃ cv : Fin 249 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 249, cv j ≠ 0 → t + j.val < 2 * 249 - 1) →
      ∑ j : Fin 249, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 249 1
    0x10000040080100200400001002004008000020000080100200000000002000000000000000080000000000001000000000000020040000100000000001002004008000000000000000000000000002004008010000000000100000000800002004008010020000000000000400001000004008010020000080000200000001002000000010020040080100200400800002000008010000040080000200000001002004008000000000000000000400000002000000000020040080100000000800000004000000020040000100200400800000004000000000040000000000000000002000008000020040000100000000801000000000010020000080100000000000002004000000020000080000200400000000004008010000040080000000400001002004000000020000080000000400801002000000000020040000000200400801000000000010020000000000200400801 0x10020000080000000400001002004008000020040080100200400001000000000010000040000000000400801000000000010000000000100200000801002004000010020000080100200000000002004008000000000080100000400001002000008000000000080100200400801002004008000020040000100200000800000004000010020040000000200000000002004008000020000080100200000800000000008000020000000100200400801002000008010020040080000000400001000000000010020000000000000400001002000000010000000080000200400000000004008010000000000000000400000002004008010020000080100000400000002004000000020040080100200400800002000000010000040000000200400001000000000000020040000000200400000002000000010020000000000000000800002004000000000040000100200000001
    0x8010020000000100000000000000000000000020000080000000000001000004000000020040000000000000000002000008000020040000000200400801002004000010020000000000200000000002004008010000040080100000000001002004000000020040080000000400001000000000010020040080000000400800000000000000000040080100200400801000004008000020000080100200400800000000008010000000000000200000001002004008000000040000100200000801002004000000000000000000200000800002000008000000000000100200000800000000000010020000080000000000801002004008010000000080100000000000002000008000000000000000000400000002000008010020040080000200000801000004000000020040080000000000801002004000010000040080100000000000002000008000020000080100000000000 0x80000200000800000000008010000040080100200400001000000000000020040000100000400001002004008010020000080000000000800000004000010000040080100200400001002004000000020000080100200000801002004000000000000080000000000000002000008000020040080100000400800002004008000020000000100200400001002004008000020000080000000400801002000000010020000080100000000000000000000000000040000000200400001002000000000000040000000200000801000000008000000040080000000000000000004000010020000080000200000000000004000000000000000000200400801002000000010000040080000000400000002004008010000000080000000000800000000008010000000080100000400001002004008000020040080000000400801000004000010000040000100000000000
    (by decide) (by decide) (by rfl)

private lemma h_250 : ¬ ∃ cv : Fin 250 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 250, cv j ≠ 0 → t + j.val < 2 * 250 - 1) →
      ∑ j : Fin 250, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 250 1
    0x100000400800000000008010000040080000200000000002004000000020000080000000000801002000008010020000080100200400001002004008010020000000000200000001002004008000000040000000000400800002004000000000040080000200000800002000000010000000000100200400000002000008000000040080100200400000002000008010000000000000000400000000000000010000000000000000400000000004008010000040000000200400001000000000010000040080000200000000000004008000020040000100200000801002004008000020040000100000400800002004000010020040080000000000001002004008010020040080100000000000000000008000000040000000000400001000000000010000000000000200000801000004000000000000080000000000001002000000000000000080000000000001 0x8000020040000000000400000000000000000000040080100200000800000000008010000000000100200400000002004000000020000000000200400800000000008010020000080100000400000002004008000020040080000000400001000000008000000040080000000000000002000000010020000000100200000000000000000000020040000000000400000002004000010000040080000200000001002004008000000000000100000000000002004000000000040080000000000800002000008000020040000000000400001002000000010000000000100000400000002004000000020000080000000400001000004000000020040000100000000800002004000000000040080000000400801000004000000020040080100000400001000000008000000040080000000000000000004000000000040080000000000000000000000010020000080100200000801
    0x4000010020040000000200400001002004008010000040000100200000801000004000010000040080000000000000002004008010020000000000000000001002000000000020000000100200000001002004008000020000000000000000000002000008000020000080000200000800000004000010020000000000000000801002000000010000040080100200400801000000000000020000080000200000801002000008010000000000100200400800002000008000000000000100200400800000000000000020040000000000000001002000008000000040080000200400800002000000000000000080100000400801000000000000020040080000000000001000000008000020000080000000000001002000008010000040000100200000000000000000010020000000000000000801002004008010000040000100200400800002004008000000040000100200400801 0x10020040000100200000801002000008010000040080100200000800000000000000000000080100200000001000000000010020040080100200400001000000008000000000080100200400800002000008010020040080100200000001002004008000000040000100200400800000000000010020040000000000000001000004008000000040080000200400800002004000010000040000100000000800002000000000000040000000200400801002000008010000000080100000000801002000000010000040000100200000000002004008010020000000000200400000002000000010020040080100200400000000000008010020000080000000400000000004008010000040000100000000801002000000000000000080000200000801000004000010020000000100000000800002000008000020000080000200000801000000008010020000080000200000001
    (by decide) (by decide) (by rfl)

private lemma h_251 : ¬ ∃ cv : Fin 251 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 251, cv j ≠ 0 → t + j.val < 2 * 251 - 1) →
      ∑ j : Fin 251, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 251 2
    0x400000080040000000008004004000000000800200000100000020000010008004001000800000400200100080000000008008004000000000400200100080080000020000004002000000800400000200100080040000010004002002001000000200100100080000010010008002001000800000200000080080040000008008000000000000800000100000080000020010000004002000800000000100100040000010008008004001000000400200100080000040020010000000000000000800200200100080020020000000004002000000800200200100000000000010000000002001000800000100080040020000008004002000000800400200100080000020000008004000001000000800000200100080020000010008000002000000800400100000040020000000000000000000800400400000000000020000000004004000000800000000100100000000000000004002001000000400200000100000020000008000004000000800800400100100080040010010004002002000000800200100100080020000010000000002 0x800000100000040040000000004002000001000400200200000000040020000000004001000800400400200100080020020010004002001000000800000200080040040020010008000002001000800000100080080000010000008002001000000800400100080040000020000008002002000800800200000100000020010010004000001001000800400100080080020020000008004000000800400000100080080040020010008004002000800800000200080080020000008004000001000000000000000080040000010010004004000000800400000100080040020000000008002000001000000400000080000000010008008004002000800800200200000040040020008004004000001000400400200000040020020000008002000000000400000100080000000000010000000001000000800200000080040000010000008000000001000000400200000040020000010000002001000800000200200000080000000000000002002000000400200200100000000000010008000002000000000000100100040020010008000004002
    0x1000000400100000000040010010000004002000000800000000100040040010008008000002000000400000200000040000010000000004002000800400000000000040000020010000004000000000400400200100080020010010000004002001000000400100100000020020000008004002000800000400000100080040020000000000002000800000200100000080040020010004002000000000000400100000040020010010000004000000800400400100000000020000008008002000000800000200200000000020000000000000000000800000000200080000040000000000002000000000400000200080040040000010004004000000000800000200100080000000008008000001000000400400100000080040010010000004001001000800200200100040020010008004002000000000400400200080000020000000000000001000000000000100100040000000008008002002000800000000000080080020020008000004001000800400400100080040040020000008002002001000400000100080080020020008008004001 0x200200100000000010008000002001000800800200200000040020020008004000002000000800000200000080000000010008004001000000400000200000080020010000004000002001000400000200000000040020000000004002001000000200200100040020010010008000002001000000000200080000000020008008000000000800400000000100080000010010008000001001000000000000100080000010000008000000000800000000100100000020010008004002001000000800400000080040000010000000000001001000800200200080080040000010000004001001000800000200080000000000010000000002000800800400100100000040010010004002000000000400200200000080020020000008000002000800400400100080000000000010008000002001000000400100100000000020008004002002001000400200200000080000000008000002002000000800400100000040020000008008004000000800400200100000000020020000004000001000800000400000000040020000008004000001
    (by decide) (by decide) (by rfl)

private lemma h_252 : ¬ ∃ cv : Fin 252 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 252, cv j ≠ 0 → t + j.val < 2 * 252 - 1) →
      ∑ j : Fin 252, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 252 1
    0x800000100080000000010008008000000001000400000200000040000020010008002001000000800400200100000000010010008000000000800400200100100000040000008004000001000800000400200100080000020008004004002000000400200200100000020020010004002001000000400000100100080000010010000000000001000000200000100000040020000008004001000000000200200080000020010010008002000000800400200100000080040020000000000000001000400400200100040040000000008004000001000400400200000000000020000000004002001000000200100080040000010008004000001000800400200100000040000010008000002000001000000400200100040000020010000004000001000800200000080040000000000000000001000800800000000000040000000008008000001000000000200200000000000000008004002000000800400000200000040000010000008000001001000800200200100080020020008004004000001000400200200100040000020000000004000 0x1000000200000080080000000008004000002000800400400000000080040000000008002001000800800400200100040040020008004002000001000000400100080080040020010000004002001000000200100100000020000010004002000001000800200100080000040000010004004001001000400000200000040020020008000002002001000800200100100040040000010008000001000800000200100100080040020010008004001001000000400100100040000010008000002000000000000000100080000020020008008000001000800000200100080040000000010004000002000000800000100000000020010010008004001001000400400000080080040010008008000002000800800400000080040040000010004000000000800000200100000000000020000000002000001000400000100080000020000010000000002000000800400000080040000020000004002001000000400400000100000000000000004004000000800400400200000000000020010000004000000000000200200080040020010000008004000
    0x1000000400200000080080040010008008000000000800800200100080040000020000008000001000000000000200080080040000008000000002001000400200100000080020000000008002000000000800200000000040020010010008004000001000400000200100040020010000000004000000800400200100100000000000008008002002000000400400100080000020000008008004002000800400400100080000040020008000004000001000800000100080080040010000008000002000000400400200100040020020000000004001000000800400100100040000000010008000002000800800200000000080020010000008002000001000400400200100000020020010004004001001000000400200000000000010010000004000000800400000200100000000020010008000000000000800000200000080020000000004002000000800000400200080000000020008000004000000000400200200000080040020008004002002000000000200000080000000010000000004000001000800000000000040040020000004004002 0x400200200000040020020000000000002000000000400200100080000010010000000001001000400000200000080020000000008000001001000800200200100000020020008008002000000800800200100080000020010000000004002000000400000200000000040000008008004000000800800400200100000040000000004000000000800800400200100080000000008008002001000800400000200100080020020000008004001000800800400000080040000020000000004001000800400000200000040040010010004002001001000000200000100080020010000000000001000000000000200080000000020008008000001001000000000000000080020000000000004000000800000000200080000040020008008004002001000800400000080000000010000000002002000000000000100080040020000010004002001000800800000200080040020020010008004001001000400000200100040000020008004002001001000000000200100080020000008008004001000000400000100080000020000000000002002
    (by decide) (by decide) (by rfl)

private lemma h_253 : ¬ ∃ cv : Fin 253 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 253, cv j ≠ 0 → t + j.val < 2 * 253 - 1) →
      ∑ j : Fin 253, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 253 1
    0x20000080100000000001002000008010000040000000000400800000004000010000000000100200400001002004000010020040080000200400801002004000000000040000000200400801000000008000000000080100000400800000000008010000040000100000400000002000000000020040080000000400001000000008010020040080000000400001002000000000000000080000000000000002000000000000000080000000000801002000008000000040080000200000000002000008010000040000000000000801000004008000020040000100200400801000004008000020000080100000400800002004008010000000000000200400801002004008010020000000000000000001000000008000000000080000200000000002000000000000040000100200000800000000000010000000000000200400000000000000010000000000000200000000 0x1000004008000000000080000000000000000000008010020040000100000000001002000000000020040080000000400800000004000000000040080100000000001002004000010020000080000000400801000004008010000000080000200000001000000008010000000000000000400000002004000000020040000000000000000000004008000000000080000000400800002000008010000040000000200400801000000000000020000000000000400800000000008010000000000100000400001000004008000000000080000200400000002000000000020000080000000400800000004000010000000080000200000800000004008000020000000100000400800000000008010000000080100200000800000004008010020000080000200000001000000008010000000000000000000800000000008010000000000000000000000002004000010020040000100200000000
    0x800002004008000000000000000200400001000000008000020040000000000000000002004000000000040080000200400001002004008000000000080100200400001002000008000000040080100000000800002004008010020040000100000400001000000000000000040000000000400801000000008010000040000000200000801002004000000020000000000200400801000004000000000040000000000000001002004008010020040080000200000000000004000000000000000100000000801000000000000000000000100000400000000000008010000040080100000400801002000000010020000000100200000000000004008000020000080000200400000002000008000020040000100200400001000004000010000000000100200000801002000008010000000080000200400801000004008000000000000100000000801002000008000000000000100200400801 0x8000020000000000000000001002000008000020000080100000400800002000000000020000000100200400800002000000000000040000000000000801002000008010020040080100200000801000004008010000040080100000400000002004000010020040000100000000801000000008000020040000000000000801000000000010000000080000200000000002000000000020000000000200000001002000000000000000000000200400801002004000000020000080100000000001002004008000020000000100200400801000000008010000000000000200000800002000000000020000000100200000801000000008010000000000100200400801002004008010020000080000200000000002004008010020000000100000000001000000008010020000080100000400000002000000000000040080100200000001002000000010000040080000200000001
    (by decide) (by decide) (by rfl)

private lemma h_254 : ¬ ∃ cv : Fin 254 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 254, cv j ≠ 0 → t + j.val < 2 * 254 - 1) →
      ∑ j : Fin 254, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 254 2
    0x2002001000800000000100000020020000000004000000800000400200000080040000008000000002000000000400200100000020010008000000002000800400400100080080020000008008000002000800400000000100000000020000008002000000800400400000100080020020000008004002000000800400200080040020020010004002001001000400000200100040020000010004002001001000000000000080080000010010004002002001000000000000100080040000010000002002001000800400100100080040020000000000002000000800400200080080020020008000004002000000400000000080080020000008008000002000800800200000100080040010010004000000001000800400200100080020000010000004001000000800000200100000040020010004000001000000000400100080040020010010008004001000800000000100000000000010000004002000000000000000100080000020000010008000000001000800000100100040000000008000004001001000400000200000040000000000000004000 0x4001001000000000100100040000000010008002000000800000400100100040020010010000002000000800000400200000040040000010008000000000800000400000000040040020008004000002000000400400200080000000020000004002000000000000400200100000040000000004002000000800400000000000000040020010004000001000800800000100000040040010000008002000001000000000200100040040000010004004002000800400200000000040040020008004002001000800400400200100000000000010008002001000800400000200080040000020010008004002000800400200100080000000010010008004001000800400200100100000000010008004004002000000400000100080000020000008008000001000000800400100000080040000008000002002001000400200000100000040000008000004000001000400000100000000000000010008000000001000400200000080000040020010008004002000800000000200100000000020008000002000001000400000100000040040020000008004000
    0x8004000001000400400100100080040020010000004001000800800000000100040040020000004000000000800000400100080000000020000008004001000800000200200080080040000008000000002001000800000100000000040000010000004001000000000400100080040000000008008004000000800400000200080040020000010008004002000800000400100080000040010008000004002000800000000000080040000010008004004001000800800400000080040000000008000002002000000000000100000040000020010008004000001000800200200080040040000000004004001001000000400200080080040000008000002001000000400400200000080040000008000002000000800000400100000040020010008008004002001000800200200000000040010000008004002000800400200000100000020010008004004001001000400400200080040000000000008002001001000000000100080000020020000008002002000800800000100000080040010010004002000000000000000100000080020020000004002002 0x1000000200000080080040010008000004002001000800400100080000020020000008002002000800400000200000040000010010008004001000000000000100080080000010010008004002001000800000000080000040020008000004002000800800400000000080040010000000002000000000000400100100080040020008000004002001000400400100000080000010000004002000001000400000100080040020020008004000001000800400200100000040000000000008004002000000800000200100000040010000000000000000000400000000000080000020000004000002000800800400000080000020020008000000002001000000200000000000020010008008004002000800000200000000080000000000000002000000000800400100080080000020010008002000000000400000000080080020010008008000002000000800200200000000020020000000000000000000800000000100080000000008008004001000000400200200100040020020008000004000001000800200000080000040020000008000002
    (by decide) (by decide) (by rfl)

private lemma h_255 : ¬ ∃ cv : Fin 255 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 255, cv j ≠ 0 → t + j.val < 2 * 255 - 1) →
      ∑ j : Fin 255, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 255 1
    0x100080020000003000c003001000300040030004003000800400080000004003001000200080030010001001000000040040010003000c001000800000000010004004000c0040010003000c0020004003000400300080040008002000800000040020010000000400400000040008003000c0040010000000c0020000000000400200000030004003000400400100020004002000400000100010008000001000000040020008002000c003000c000000800200000010010000000c0030008003001000300080040008004000c0000004000000400300080000010000000800200080030004001001000100040040004003000800100040020004003000c003000800200100040004001000c000000c001000400100100040008001000c000000800200080020000002001000100080030004002001000400040030008004000000300080030004002000c0020000000000000400000040004001000000200080030000004000000400040040000000000c000000c002000800300080030000004000c000000000100040020008003000c00400040010000002000c000000c00100000040000002000000100100040008000000800200040030008004 0x4000000300080030010002000c00100100010010003001000200040000010004000c0040010003000c00100040010004003000c0010010004000c0030010004000c003000000100040020010002000c001001000400040020004004000000400100020000001000c00100040020008003000000000000000000001000000000100040008004001000100000000008000000c001000c000000c0000010002000800000080030000003000c00400080020008001000000200080000008002000c003000400400000000004002000400200040040010004000400100080000004002000c0040004003000c003000c0010000004000c00300100040008004000c00100100040004002001000100100010004001001000000080040000001000000300080040004002000c000000400200080030010002001000100000040000004000c0020008001000c00100100040008004000c002000c0040004003000c0030010000000000300040010004001000c0010008003000c0000000003000c0010004002000c000000c0040010003001000200100030000000001000100040020010002000c00300080020010002000c00000040000010004000c0000004004
    0x4000001000000000020000003001000000000010008002000000400100030000004000c0010010002000800200000010004004000c004000c001000000200080000008001000c001000000300000010008003000c000000000300100010008000001000200100040008004000400000000020008001000000400000030008003001000000080020004000000800200000030010001000800300000010004003000c00400100020004001000800000100020010000000c0000000001000000100080000000001001000200100000004002000c00400080040010000000c0010004003000c004000c0040008000001000400100010008003000c00400040020010000000400400100040008000000c002001000300040010010002000400200100030008000000800200000010000003000c00200040010010002000c004000c0040010000000c003000c00100080020010001000c0020010002000c00300040040008002001000000040000010000000400100080000000001000400200040040010001000c00300100020004002000800400000010010003000800200000010008002000c0010004004000c00400080030004000000c000000c0030008002 0x100040010004000400300000030000003000c0040008002000c0000008002000000200040010008004000800100040040010002000800400040020008000000000300100020010004000c0010010004000000000100020000001000000300040030004003001000000100040010004000c002000c00400000010004000000c00100100000004001000c00400000040000003000000300080010004000000800400040040000000000000300040000008001000400100040020000003000800300080030000002000c0010008001000000000000020004001001000000040000008003000c004000c002001000400040010004000000c001000800300040000008003000c00000040010000000000400000080040000000000c0040000001000400100080010000001001000400040020004001001000100100040000003000c004001000000040010000001000c001001000000080010000004000800200000000000002000c004000c00300080040010004001000000000010000000000c0030000000000c0000010000000c0010010003000c0030004000000c00400040020008001000400000080020004002000c001000c002000c0000010002
    (by decide) (by decide) (by rfl)

private lemma h_256 : ¬ ∃ cv : Fin 256 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 256, cv j ≠ 0 → t + j.val < 2 * 256 - 1) →
      ∑ j : Fin 256, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 256 1
    0x8004001000000040010004003000400200040020004004000c004000000200040030010004000400300080030000002000c0030004001000800400000000008002000c001000c0030004001001000200040020004004000c0040010004000000200100030000002000c000000c0040004001000c003000000100100000000002001000000040020004002000c0030010002001000200000030008004000000300000020010004001000100040010000004001000000080030000001000400400040030004004000c004000c001000000200000020004004000000300000040010004000400200080030008002000c002000400400080020010002000400100040040010003000c0020008001000000100080020008003000c00400080010000004001000400100000010003000800400040020010003000c0020004004000c00000040040004002001000100100000000000000c000000c002000800000100040004000000c000000c002000c00000000010000001001000400040040004000000c0010000000000800200100040004001000c0020008000001000100000010008000000c00000100000008003000c004000000400100020004004000c000 0xc00000040040004003001000100080030008003000400300100020000003000c001000c00300040010008002000800200040010008003000c0010004003000c00100040000008002001000300100010008003000c0020010002000c000000c003001000000080010008002001000400040000000000000000000080000000003000c004000c0030008000000000400000010008001000000100000030010004000000400040000004001000c004001000400080000010004000000400100010004002000c000000000200100020010002000c003000c002000800400000020010001000c002000400100040010008000000c0010004003000c004000c0010008003000c00200100030008003000800200080030000004000c00000080000004004000c002001000100000020010004000400300100030008000000c000000c001001000400080010008003000c004000c0010010001000c0020004001000400300000000004002000800200080010008004000400100000000004001000800200100010000001000c003000400300100030004000000000300080020010003001000100040040010003001000100000020000003000c0010000002000c000
    0x30000001000c0030004002000400400040020008003000000200000030008000000400100100000010003000800400100030004000000c0010000004001000100000000008000000000100000020000004000c001001000200080030004004000c0020000000000c0010004004000000100100030000001000c00000040040010002001000400040000010003000000100000000008004000c00000100020008004000c002000000100040040008004000c002000c002000000400100000000003000c00200100040010003000c004000c00400040010004004000c004001000300080020000001000400000040010004003000800300080030004001000000400080000000000000c0020010003000c00200040020008001000800400100010004001000c0040010003000c003000000300100000008000000800000040010000003000000100080010008004000c000000c00400040030004000000c00200080040010004000000400000030010004000c0010008000000000100100000000004000c00000040020004002000000400000020000003000c00000040030000001000c003000c004000800200080000000004000c004000c002000c0030010001 0x300080040000000000000300040040000003000c003000800200100010008001000c0040010003001000000080020004004000c000000c004000c00300040010004004000400100040020010000001000400040030000003000800100100040000001001000100080010004000000000100040040008000000c00200000040010003000c00400100030008000000000000040040004001000000300040040000003000000200000020004004000c0040004002000c001001000000080040004003000c001000400400080040008003001000100080040008001000c003001000400040000004001000c0040010002000c004000800100100020008004000800000000000010001001000400040020010000000c000000c0000008004000c0000004002000800300000020004001001000000100000010001000800100100000010000000c002000000400100000004003000800400000010004003000c002000400000040010004003000c000001000100000040008000000c0020008003000c0030008004000800300040010010000000000100100030004003000400100080040000000000c0040008001000c0040008004000800000080020000001
    (by decide) (by decide) (by rfl)

private lemma h_257 : ¬ ∃ cv : Fin 257 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 257, cv j ≠ 0 → t + j.val < 2 * 257 - 1) →
      ∑ j : Fin 257, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 257 1
    0x100200400800002000008000020000080100000000001000004008010020040000000200400001000004008000020040080000200400000002004000000020040080100000400000002000008010020040000100000400800000004008000000000000100000400001000000008000020000000000200000000000004008000000000080100000000001000004008010020040000000200400801002004000000020040080000000400801000004000000020000000000000000001000000008000020040000000000000801002000000000020000000000000400800000000008010020000080100200000800000000000010020000000000200400801000000008000020040000000200000801000000008000020040000100200400000000000000000020040080000200400800000000000000020000080000200000800000000008010000040000100200400001002004008010000040080100000000801 0x100200000000000000000010000000080000200000000002000008000020040000100200000801002004000000000000080100200000001002000008000000040080100000400001000004008010020000080100200000801000000000010000040000100000400800000000008010000040080100200000801002000008000000000000100000000801000000000010000000080000200400000000004008000000000000100200000000000004008000020000000000000000800002004000010000040000000000400000002004000010000000080000200000000000000008000000000000100200400000000004000000000040000100200000000000004008000020000000000000000801002000000010020040080000200000801000000008010020000000000200000801000004008010020040080100200000800002004000010000040000100200000801002004008000000040080100200400001
    0x80100000000000000000000010000040080100200000000002004008010020000080000000400000000000000010020040080000200400801000000000010020040000100000000800002000000000000000000000200000801002000000000000000080000000400800000000008010020000080100000000801002004000000020040000100200400800000000000010000040080000000000801002000008000020040080100000000000002000000000000000080100200400801000004000010000040080100200000000002004000010020040080100000000801002000000010000000080100000400001000000008010000040080000000400800002000000000020040080100200400800000004008010000000000100200000801000000008010020040000100200400001000004008010020040080100200400001000000008000020000080000000400800002004008000000000000000000000801 0x200400000002000008010000000080100000000001002004000000020000080000200000801002000008010020000080100000400001002000000010000040000100000000801000000008000000040080100200000801000004000000020000000000200000000002004008000000000000000000400001002000008000000000080000000400000000000000010020040000000200400801002000008000000040080100000000000002004008000000000000100200400001000004008010000000000000200400000000004008000000000000100000000801002000000000020040000100000000001002004008010000040000000200400001002004008000000000000100200400801000000000000020040000000000000801000000000000000000000000200000801002004000000020000000100000000001002000008000020040000000200400801000004000010000040080000200400001
    (by decide) (by decide) (by rfl)

private lemma h_258 : ¬ ∃ cv : Fin 258 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 258, cv j ≠ 0 → t + j.val < 2 * 258 - 1) →
      ∑ j : Fin 258, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 258 1
    0x80100200400001000004000010000040080000000000800002004008010020000000100200000800002004000010020040000100200000001002000000010020040080000200000001000004008010020000080000200400000002004000000000000080000200000800000004000010000000000100000000000002004000000000040080000000000800002004008010020000000100200400801002000000010020040000000200400800002000000010000000000000000000800000004000010020000000000000400801000000000010000000000000200400000000004008010000040080100000400000000000008010000000000100200400800000004000010020000000100000400800000004000010020000080100200000000000000000010020040000100200400000000000000010000040000100000400000000004008000020000080100200000801002004008000020040080000000400800 0x80100000000000000000008000000040000100000000001000004000010020000080100000400801002000000000000040080100000000801000004000000020040080000200000800002004008010000040080100000400800000000008000020000080000200400000000004008000020040080100000400801000004000000000000080000000400800000000008000000040000100200000000002004000000000000080100000000000002004000010000000000000000400001002000008000020000000000200000001002000008000000040000100000000000000004000000000000080100200000000002000000000020000080100000000000002004000010000000000000000400801000000008010020040000100000400800000004008010000000000100000400800002004008010020040080100000400001002000008000020000080100000400801002004000000020040080100200000800
    0x40080100200400800002000000000000040000000000000000002000000000020000000000000400001000004000010000000080100000000800002004008010000040000100000000001002000008010020040000000000000001000004008000000040000100200000001000004000010020040080000200400801002004008010020000000000200400001000004000010000000000000200000000002000000010000000000000000400800000004000000020040080100200400801002000000000000000080100000000800000000008010000040080000000000001000000000010020040000100000000000000004008010000040000000000000800000000008010000000080100000400801002004000000020040080000200000800000004008010000040000100000400000002004008010000040000100000000000000004008000000000000100000000000000000008010000040080100000400001 0x1000004008010000040000000200000801000000008010020000000000200400000002000008010000040000100000000800002000000000020040000100000000801000000008010000040000000200400001002000000000000040000000000400801002004008010000040080100000000000002004008000000040000100200000801000000008000020000080100000000801000000008000020040080100200000001002000008000020000080100200000000000000008010000040000100200400000000000000010000000000000200400801000000008010020000080100200400801002000008000020040000000000000801002000008000020000080100200400001002000000000000040080000200400001000000008010020000000100200400000002004008000020040000100200000001002000000000020040000000000400001000004000000020000080000000400801
    (by decide) (by decide) (by rfl)

private lemma h_259 : ¬ ∃ cv : Fin 259 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 259, cv j ≠ 0 → t + j.val < 2 * 259 - 1) →
      ∑ j : Fin 259, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 259 1
    0x5000000060004000400010006000300060005000100060003000600030000000000020005000400050003000000020001000100000006000600020003000100020005000200050006000400040002000300000005000000030006000000030004000500050006000400040000000300060004000300010001000000050004000600040000000200060003000100060004000400050004000200020004000200000006000400060000000400010003000200060001000100050005000500030005000100030004000600030005000400060001000300030004000000040003000600020003000400050000000400030004000000050000000600040004000100060001000300010002000600010001000100050003000600020001000200040006000100050003000000030000000500010002000300040000000400010006000000020002000400000005000000060006000200000002000600050005000500020000000300040005000400050002000400040003000600030005000500000004000300030002000000010005000000030003000500030001000600020002000100030002000500020002000200040004000600000006000600050002000100000006000300050001000200050000000000050002000000060004000000060005000200020001000400000005000200060004000500010001000500000004000000040002 0x2000500010001000400050004000300040004000200060000000000050006000600050000000400040006000100040001000100030000000600020001000000020001000300050002000500020004000600030002000600020001000000060005000100030002000500000000000200060002000100010002000300050005000400040006000500030000000000020005000100060002000000060000000600030004000200050003000200000006000100010001000100000002000600030005000200040000000000060004000200010004000300010004000000040000000300030001000400010002000300000003000400010001000500050002000200020004000200030005000300060003000200030002000100050003000100020005000500050002000100050005000300060005000200000006000100020000000600050006000000060004000100050003000400050002000200030000000300060005000300000004000600000000000000050006000600000006000500010001000400000003000600060006000500010005000200020004000300040004000100020002000000000003000400060002000100050006000000020006000600020000000600050001000200040006000500030003000600010006000500020003000200040005000600020000000500060000000100050005000200030006000400060002
    0x30003000100030000000500060000000500010002000000040006000500060001000300040001000300020006000100060003000400030001000500020001000000000004000200050002000400040005000200020001000500050006000100040004000300040004000100000002000100000004000100010001000300030005000000010000000100050000000400020001000400060002000200020005000400060000000100020000000600040006000000000001000000030006000000020001000100060006000400060004000300020006000500030000000400030005000300040005000400010001000300030003000000060006000000020000000500020005000500030003000400030001000500040005000000000004000300010005000500010006000300050000000000020001000500000000000300060003000200040001000400050001000100040002000000060006000400030001000600050002000100000005000300030000000000020003000500040003000100020001000300060001000400040005000100000006000400000003000100030004000600010003000400010000000100050000000100040002000600030001000500060006000600030004000300040002000400030002000000010003000600060000000400050006000100030002000300000005000100020004000300040000000000000005 0x400020000000400010006000400010003000200010004000000050004000400000000000200040001000100000004000300040001000600000000000000010002000300050002000200040005000000020001000200020005000100020002000600050001000200050004000500040000000400040001000300010004000000060002000100040000000000040001000300000001000000040000000500030001000300000001000200050004000400010005000000060002000300020005000600010005000200000002000200000003000000010004000200050000000300010005000000060003000400060004000300050002000600020004000000000005000600050001000500040000000200050005000200030006000000040004000000000004000100010001000400050004000100010004000000060000000100050000000000030004000000030002000100030003000500010006000600040005000000000006000100060004000100060000000400000000000600040006000100040004000100000006000000010001000400000000000600020000000000060001000200040003000100050005000000010006000600040000000200010003000600050002000500010000000600050004000000020001000000050005000300040001000600040002000600010004000300010005000000020005000000050005
    (by decide) (by decide) (by rfl)

private lemma h_260 : ¬ ∃ cv : Fin 260 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 260, cv j ≠ 0 → t + j.val < 2 * 260 - 1) →
      ∑ j : Fin 260, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 260 2
    0x80040000010000000002001000000800000000080040000020010008004000000000800200000080080000020000000000002000800800000000000080040010000000000002001000000200000080080040000008008000000000000800000200000040020020010000000000001000000200100100080000010000000002002001000000000000000080040010008004002002000000400200000000080000010010004004001000000800400100000000040010000008000002001000800400200000040000020000008002000000800400000100080000040010010000002001000000000000000000040000010010004000001000000000400200080000020020008004004001000800000400100080080000000008004002001000800800400100080000000010010008002000000800000200100100000000000000008004000001000800400100100040020020010000004002001000800400100100000000020000008004002000800400400200000080000020010000004000000800400200200000040020020010004000002000000400400000080000000000010004000001 0x80040000000008008000001000800400200200000040040020010004000001000800000000200000000040010000000000001001000400200200080080020010010004002001000800800200000080000000020010004002002000800800200100080000040000010000000000001000800200000000080040010010008002002001000000000200000000040000000000000002000800000400000100000020000008000000000000800000400100000000040020000004000002001000800400000080080040010000008002000000800000200100080000020020008004000001000000000200200100000000000000008004002000000800400000100080000020010004002000001000400000100080040040020000000000000000800000000200080040040010008004004000000800800000100000080020000000004000000000000400000000080040020000008004004000000800400000100080080040000000008004001001000800000000080040020010000008000001001000000200200000080040010008004002001000000000000200080040020000008004002001
    0x100100000000000008004004001000800400200000100000020000000000000001001000000400100080000000010010004000002001000000000200100080040020008000000001000000800200200100000000000008000002001001000000200100000040000020010004004002000800000000000100080020000010000004001001000000000000100080040020010008004000000800000200200100080020020000004004002000800000000000100080040020008000002001001000400400000000080000020008008002000000000000200100000000040020010000000000001000000400100000080020020008004004000001000800200200080000040000008008002000000800800000200100040040000008008000002000000800400100100000020010010004004001000000400200100000000020010010008004001000000800000000000040040010010000002001000000400000200100040040000000000004000001000400200100100080040020010000000000001000400000100100080020010008008004002001000800400200100040020020008000000000 0x80020000000008004002001000000200100000000000000010008000001000800000000200080040020000000008002001000000400400200000000000010000008000001000000800000000000000020000000008004001000000800000000080000000000010000000002000000800000200100040020010000008004002001000000000100000040040010000000004002001000000200100000040040020010004004001000800000200200100080040020000008004001001000800200000000000000000010000004002000800000000200000080020020010004004001001000400400100000000040000000004002000000000000000200100000020000008000004000001000000200000000000020020010008002002000000000400200100080040010010008004000001000800200000000000000000008000000000000800800000100000040020000008004000001000800000000200100040040000008008002001000000800200000080000020010000000004001000800800000200080080000000008004002002001000400200100000000000000008000000000
    (by decide) (by decide) (by rfl)

private lemma h_261 : ¬ ∃ cv : Fin 261 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 261, cv j ≠ 0 → t + j.val < 2 * 261 - 1) →
      ∑ j : Fin 261, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 261 1
    0x40080000200400800000000008000000040000100000400001000004008000000040000000000400800002004008010000000080100000400001002004000010000040000100200400000002000000010020000080000000000800002004008000000040080000200400800002000008000020040000100000400800000000008000020000080000200400801002004000010020040000100000400800000000008010000040080000200000801002004008010000000000100000000801000004000000020040000000000000800000004008000020000000000000400800002004000010000000080100000000000000000008000020000080100200000000000000008010000040000100200000800000000008000020000000000000000801000004000000020040080000000400801002000000000020000080100000000800002000008010020000000000200400801002000000010020000000100000000001 0x10020000000000000400001002000000000020040080000200400001000000000000000000000000000000800000004000010020000000000000000800002004000000020040000000200000000000004000010020040000000200000800002004000000000000080100200000801000004000010000000000000200000001000004008000000000000000000400800002000008000020000080100200000001002000000000020000000100200000001002000000000000040080100000400001002000008000000040080000000000001000004008010020000080100000000001002004000000020000000000000400001000004000000000040000000200000801002000000000000040080100000000800000004008010000040080000200000800000004000010000040000100200000000002000008000000000000100000000800002004008000000040080000200400800000000000010020040080000200000801
    0x8010020040080100000400000000000008000000000000000000400000000004000000000000080000200000800002000000010020000000100000400801002000008000020000000000200400001002004008000000000000000200000801000000008000020040000000200000800002004008010000040080100200400801002004000000000040080000200000800002000000000000040000000000400000002000000000000000080100000000800000004008010020040080100200400000000000000010020000000100000000001002000008010000000000000200000000002004008000020000000000000000801002000008000000000000100000000001002000000010020000080100200400800000004008010000040000100000000801002000008000020000080000000400801002000008000020000000000000000801000000000000020000000000000000001002000008010020000080000200000000 0x200000801002000008000000040000100200000001002004000000000040080000000400001002000008000020000000100000400000000004008000020000000100200000001002000008000000040080000200400000000000008000000000080100200400801002000008010020000000000000400801000000008000020040000100200000001000004000010020000000100200000001000004008010020040000000200400001000004000010020040000000000000001002000008000020040080000000000000002000000000000040080100200000001002004000010020040080100200400001000004008000000000000100200400001000004000010020040080000200400000000000008010000040080000200000001002004000000020040080000000400801000004008000020040000000200400000000004008000000000080000200000800000004000010000000080100200000000
    (by decide) (by decide) (by rfl)

private lemma h_262 : ¬ ∃ cv : Fin 262 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 262, cv j ≠ 0 → t + j.val < 2 * 262 - 1) →
      ∑ j : Fin 262, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 262 1
    0x8010000040000000000400800000004000000020040080100200000801002004008000020040080000000000001002000000000020040000000200000001002004000010000040080000200000000000004000000020040080000200400000000000000000000040080100200000001000000000000000000000000000400001002000008010020000000100200000800002004008000000000080100200400800002004000010020000000000200400800000004008000020040000000200000001002004000000020040000100000400801000000000000020000000000000000801002000000010020040000100000000801002004000010020040000100200000001002004000000000040000100000000000000000000000020040000100000400800000004008010020000000000200400801000000008010000040000100000400000002004000000000000000100000000001000000000010000000000100200000801 0x8000020000000000000400001000000008010000040080000200400800002004000000000040080000000000801000004000000000000000100000000801000000008010020040000000000000001000004000000000000080100000000801000004008000000040080100000000800000004000000020000000100200400000002000000000020040000100000000800002000008000000040000100000000801002004008000000040080000000400801002004000010000040000100200400801000004000000000040000000000000801000000000000020000080000200000801002000000000000040080100000000800002000008000020040000000000000001002004000010000040080100200000800002000008000020040000100000400801000000008010000000000000200400800002000000000020040080100200000801000004000000020000000100200000000000004008010000000000000000400001
    0x4000000000040080100000000800000004000000000040000100200000001002000008000000000080100200000001000004000010020000000000200400001000000008000020040000000200000800002000008010020000080100200400801002000000010000000080100000000001002000008010000040000100000400800000004008000000000000100000000000000004000010000000000100200000801002000008010000000080100200400001000004008010000000000100000400801000004008000000040080100000000000002000008010020000000100200400801002004008000020000080100000400000002004000000020000000000200000800002000000010020000000100200000000002000008010000040080100000400801002000008010000000000000200400801000004008010000000080100000400801002000008000000000000000200400001000004000010000040080000200000001 0x10020000000100200000001000004008000000000000000000400801000004000000020000080000200400000002000008000000000080100200400800000004008010000040080000000000800002000008010000040080100200400800002000008000000040080100200000801002000000010020000000000000000000000000000010000040080000200400001000004000000000000000100000000800000000000000020040000000200400800000004008000000000080100000400801000004000010000040000000000000000002004008010000000080100200000801002000008000020000000000000000800002004008000000040080000200400000000004008000000040000000000400800000000008000020040000100000000000000000000000000040080100000000001000000000010000040000000000400800000004000000000000000100000000000002004008000020000080000000000801
    (by decide) (by decide) (by rfl)

private lemma h_263 : ¬ ∃ cv : Fin 263 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 263, cv j ≠ 0 → t + j.val < 2 * 263 - 1) →
      ∑ j : Fin 263, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 263 6
    0x40001000100020004000200040002000100040005000500020006000500050002000200040002000300050000000100020001000400010004000000040001000600000006000500050000000300040006000600020001000500010004000000050006000100050005000600030001000500060006000100020002000000040000000000040003000100050002000200000001000400040005000400040004000100010003000500040005000300030006000100040000000000060006000100010006000100030001000400040002000300030004000600040004000000010000000600020000000500030006000000010001000400050006000000000003000300040005000400010005000100050001000100000001000600010003000600010006000000040003000300010000000500030002000300030005000000060000000000030005000000010006000100010003000500040000000200000003000400020005000600050006000000050002000600040006000500000001000400020004000300010004000300000004000400060002000200040000000100020000000500030001000000020006000300000000000500010005000000020005000200050004000000040005000000060006000300010006000300030005000300020004000500000000000000010002000600020005000200020005000300010003000100040004000600020002 0x20003000600040003000200050002000100000004000100000005000400010001000500010003000600040004000600010001000100040000000500040001000300050006000000030002000100050001000600050006000600020002000600020006000000030004000600060000000600030003000200020006000200030003000500010003000600030000000400000000000200030003000300020005000400030003000500060006000400000002000500060000000400050006000000020001000000010002000200020006000000030000000000050005000300030000000500010000000300030002000400020004000600040004000500030000000600020003000100010000000000020003000500040000000400010003000300000001000300030002000300000000000500000006000100000000000300050006000500020001000300060006000200000005000400040006000200000001000200050003000300030006000100050005000300000003000000040005000400050006000500060005000600020001000000020003000000000002000300000000000500030002000300010006000600030000000200010000000500020004000200030000000500000004000300020005000400030004000200020004000500030001000400030004000200000001000400050004000500000003000300020002000600050005000100040002
    0x400010002000100050004000500060001000100000005000400030000000300000004000300040001000200050003000300020000000500000004000500030005000200030001000300000000000500030005000200010004000300050006000400030002000100060006000600010000000500010002000600030006000200040005000000060004000600030002000500000003000500010000000200050004000100040004000100060005000200030002000100060000000300050006000100020004000600060001000100020000000000040001000300010003000200040004000100020001000500010005000300010002000300040002000300010003000100040004000000030005000300030003000600020002000000040005000200020003000200050000000300050001000100010005000400030004000100040006000600030002000200030003000200000003000600050001000300060004000200020001000300060003000500020000000500040000000600050001000400030004000500000002000400000003000200050004000300020005000400030003000000060000000000060003000300000004000500050001000200030000000100000004000500010004000500040004000300060001000000040001000400050006000200040003000100010000000400040003000600060006000100050006000400040004000600010006 0x6000600020000000100020006000200060004000200000000000300020000000600020004000300000002000300030004000300030001000000040004000600030005000400030003000200010001000200010004000200050003000400020002000100010002000200040002000200000003000600020000000500000002000500040006000300020002000500000006000200050006000100050003000300060003000100060005000500050003000100000002000400050001000600010005000400040003000600030000000400030000000300000001000300060001000600030001000400020006000000020000000400030005000000050000000500050006000600010001000300010001000300060005000500020001000200020005000000010006000500050002000400030005000100030006000600010003000000020000000400030006000500030003000200030005000400010003000300040006000100040004000400010003000300060006000500000004000200040005000600060000000200000006000600010005000600050002000500050001000100040003000200040000000600030002000200010006000200060001000200010005000300010006000100010002000500030001000100040005000300010004000400010003000400040001000200060001000400040005000000050005000100010002000000000006
    (by decide) (by decide) (by rfl)

private lemma h_264 : ¬ ∃ cv : Fin 264 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 264, cv j ≠ 0 → t + j.val < 2 * 264 - 1) →
      ∑ j : Fin 264, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 264 1
    0x2004000010000000000100200000001000000008010020040080000200400801002000008010020000000000000400800000000008010000000080000000400801000004000010020000080000000000001000000008010020000080100000000000000000000010020040080000000400000000000000000000000000100000400800002004008000000040080000200000801002000000000020040080100200000801000004008000000000080100200000001002000008010000000080000000400801000000008010000040000100200400000000000008000000000000000200400800000004008010000040000000200400801000004008010000040080000000400801000000000010000040000000000000000000000008010000040000100200000001002004008000000000080100200400000002004000010000040000100000000801000000000000000040000000000400000000004000000000040080000200400000 0x2000008000000000000100000400000002004000010020000080100200000801000000000010020000000000200400001000000000000000040000000200400000002004008010000000000000000400001000000000000020040000000200400001002000000010020040000000200000001000000008000000040080100000000800000000008010000040000000200000800002000000010000040000000200400801002000000010020000000100200400801000004000010000040080100200400001000000000010000000000000200400000000000008000020000080000200400800000000000010020040000000200000800002000008010000000000000000400801000004000010020040080000200000800002000008010000040000100200400000002004000000000000080100200000800000000008010020040080000200400001000000008000000040080000000000001002004000000000000000100000400000
    0x1000000008000020000000000200400801000004000010020000000100200400001000004008000000000000000000400000002004008000020040080100200400001000004008000000040000000000000800002000008000000000000100000000800000004000000020000080100200400801002004000010000040000100200400000000000008010020040000100200000801002000008000000040000100000000000000000000010000040080100200000801002000008000020000000100000400000000004000010000000000100000400001002004008000020040080100200400000000000008010000000000000000000000002004008010020040080100000000801002000008000000000080100000000800002004000010000000000000200000000002000008010020000080100000000800002004008010020000000000200000800000004000000000000080000000400000000004000000020000080100200400801 0x4000000020040080000000000000002000008010000040080100000000801002004008000020040000100000000001002004000000020040080000200000800002004008000000040000000200000801002000000010020040000000200000001002004008010020000000100200400000000000008000020000000100200400000002004000010000040080000000400801002000008000000000000100200000801002004000010000040000100200400800000004000010020000000000000000800000000000010000040000000000000000002004000000000040000000000400001000000008000000040080100200000001000000008010000040080100000000000000004000000000040080000000000800000000000010020000000100000400801000000008000020040000000200000800002004000010020040080000000000800000004000000020040000100200000801002004000010020000000000200000001
    (by decide) (by decide) (by rfl)

private lemma h_265 : ¬ ∃ cv : Fin 265 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 265, cv j ≠ 0 → t + j.val < 2 * 265 - 1) →
      ∑ j : Fin 265, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 265 1
    0x2000000000020000080100200400001000000008000000040000000000000800000000000010000000000000200000000002000000000020000080100000000801002004000010000000000000000000000002004000010000040080100000000800000004008010000040080100000400801002004000010000040080100000000001002004008010000000000000200400000002000008010020000080000000400800002004000010000000000000200000000002004000000020040000100200000800000000008010020000080000200400001002000008000020040080000000000000002004000010020000000100200400800000000000010000000080100200400001002000000000020000080100000000800002000008010020000080100200000801000004008010020040000000200000801000004000010000000080000200400000000004000000020000080000200400000002004000000000040080000000400801 0x1000000000000020040000000200000001000000000000000000000000000400001002004000010020040000000200000801002004000000000040080100000000801000000000000000040000000000000001002000000000000040000100000000800002004000000000000000000200400800000004008000000040080100200000000002000008010020040080100000000800002000000000020000000000000400000002004008000000040080000000000000002004008010000040080100200000000000000008010000040000100200000000002000000010000000000100200000001000000000010020040080000200400000000004000010000040080100200400800002004008010020000080100000400801000004008010000000080000200400800002000008000020000080100200400800002000008000000000080100200000000000000000000000000000100200000000000004000010020000080000000000001
    0x800000004000010000000000100200400800002000008010000000080100200000800002004000000000000000000200000001002004000010020040080100200000800002004000000020000000000000400001000004000000000000080000000400000002000000010000040080100200400801002000008000020000080100200000000000004008010020000080100000400801000004000000020000080000000000000000000008000020040080100000400801000004000010000000080000200000000002000008000000000080000200000801002004000010020040080100200000000000004008000000000000000000000001002004008010020040080000000400801000004000000000040080000000400001002000008000000000000100000000001000004008010000040080000000400001002004008010000000000100000400000002000000000000040000000200000000002000000010000040080100200400800 0x2000000010020040000000000000001000004008000020040080000000400801002004000010020000080000000000801002000000010020040000100000400001002004000000020000000100000400801000000008010020000000100000000801002004008010000000080100200000000000004000010000000080100200000001002000008000020040000000200400801000004000000000000080100000400801002000008000020000080100200400000002000008010000000000000000400000000000008000020000000000000000001002000000000020000000000200000800000004000000020040080100000000800000004008000020040080000000000000002000000000020040000000000400000000000008010000000080000200400800000004000010020000000100000400001002000008010020040000000000400000002000000010020000080100000400801002000008010000000000100000000800
    (by decide) (by decide) (by rfl)

private lemma h_266 : ¬ ∃ cv : Fin 266 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 266, cv j ≠ 0 → t + j.val < 2 * 266 - 1) →
      ∑ j : Fin 266, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 266 4
    0x100040000004000800000100000000000000c003001000100040020010004000800200040000000000000c003000800000000040010000000c00000040040010003000c00100000040010001000400200100040010002001000000100010008000000c002001000200040030004003000000000100000004003000c0020000004000c0000000002000000000100030004003000c00100080020000002000400200000030008002000c0030008002001000100040030008002000800300000020010002000c00100000030000003001000200080020004002000800400100000004001000c00100040040008000000800300100010004000000800000080040008002000c0000004003000c00000080000004002001000200100010000001001000300040020000002000c0030008000000400200100040008001001000400000020010004000800100080030008001000c001000c00100100020008003000c004000c003000c00400100040004002000000100040020000003000c0020000002000c0020000001000000000040000004004000c00100080020010003000c004000c000000c0020008000000400400000000004002000c0020008003000800000000010008000001000400000010000000 0x80010010001000800400040030004004000400400080030004001000400300000020000000000c003000000400040010008001000c0020000004000c001001000000100010010003000c0010004002000400300080010008000000c000000400000040010008003000800300040010010004000c00100100010004003001000400000010000000001000100100020008004001000200000010004002000c00200000040008004000000400100030000000000c004000800100080030010002001000000080000008003000000100100000008001000c004001000300100020000001000c0020000003000c00100100020000000000c001000c000000c002000c00200100030000001000400200000000008002000800200100020000004000c004000000000100040010001000c002000c002001000200100030004000000c002000800200040030010000001000000080020000001000c00100040000004003000c000000000400000020004001000800100080030010001000c0030004003000c004000000400040020010001000c00100100000010004000c003001000200000020010003001000200000010008001000c00100080040004000001000100040020004000001000400040010000000
    0x30004000000000300040000004001000800300100020000001000800400000010008000000c000000400400000000008002000800000040000000000000800300040000000003000c0040000000000c002000c00400040010010001000800300080030010001000c00400000010008002000c002000800100100030010000000000200040010008003001000100040040008003000c0020004000000400100080030008002000c004000c004000400400080030008001000c00300080030000000000c0010004001000800400040010004000000c0020008003000000000100020010000001000000080010010001000400400100030000000000c00000000040010000000c00100080040000001000c00000100000004001000800300000030010003000c0020010003000000000080020004003000c001000000400000010004000000c001000c00300100020004004000c001000c0010004001001000400000010010003000c00100100020010004000c003000400300080010000003000c00200000040008001000c0040010001000c0040000004000000000080020010001000400000100040010001000c0000008001001000300080000000002001000100040020004000000400000040000008002 0x20004001000c00000080040000000000800300000030004004000c000000c0020010003000c00200100010000001000c000000400400000000004002000c00200080040000000000c0030010003000c0020010003000400400080030010004000400400000010008003000c003000800300080020004002000c0010004001000c0020000000000000000040000008002000400200080010000001000400000080030008003000c0030010001000c002000c00000080010008004000c00100040010004004000c0040004000000400000100040008001001000000080040008001000800200080030004004000c0010008001000c00200000030008002000800300000010010003000400000040010010000000800000080020008000001000000040000010000001000000080020000001000c004000c0040000000000c0010008002000c001000c003000000400040010004003000c00300080040004003000000400040030010001000000400000010000003000800100080040000000000c00200100040008003000c004000c003001000100040040008001000400000000000010000000400200100030008002000800300080010010003001000100080010004004000c000000c0020010002
    (by decide) (by decide) (by rfl)

private lemma h_267 : ¬ ∃ cv : Fin 267 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 267, cv j ≠ 0 → t + j.val < 2 * 267 - 1) →
      ∑ j : Fin 267, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 267 1
    0x2004008010000040000100000400801000000000000000040080100000000000002000000010000000080000000000801000004008010020000000000000400800000004000010020000000000000400800002004000000020000000100200400801000000008010020040000100000400801000000008000000000000000200400800000004000000020000000000200000001000000000010020000000100200400001002000008010020040000100200400000002000008000020000000100200000800000004008010000000080100000000000002004000000020000000100200000801002004000010020040080000000400801002000008000000000080000200400000002004008000000000000100200400001002004008010000040000000000400801002004008010020000000000000000801002004008000020000000000200000001002004008000000040000100000400801000004000000020000000000000400001 0x400001002000008000000000080000200400000000004008000020040080100000400001000004008010000040000000000400801000004000000000040080000200000800002004000010020040000100000000000002000008000020000000000200000800000000008010000000000000200400801002000008000020000080000000000801002004008000020040080100000400801002004008000020000080000000000000002004000010000040000100200400801002000000010020000000100200400000002004000000020000080100200000801000004000010020040080100000400801000000008000020000080000200400801000004008000000040080000000400001002000000010020000080000200400800002000000000020000080100200000800000004000010020040000100000000001002000000010000000000100200400000002000000010020040000000200400800002000000000000000080100000400801
    0x200000801002000000010020040000100200000001000004000010020000000100000000801002004000010000000080000000400800000000008000020000080000000000800000000008010020000000100000000000002000000010020040000000000400000002000008010020040080100000400800002004000010000000080000200000000000004008000000040080000000400800002004000010020000000000000400800000004000000000000080000000000800002004000010000040000100000000000000000000010000000080000200000001000000000000020040080100200000001000000008010020000000100200000000000000000010000040000000000400801002004000010000040000000000000001002000000010020040080000200400801002004000010000000080100200000001000004008000000040080000200000800002004000010020040000000000400800000000000000020040080000000000001 0x801002004008000000000000000200400001002004000010000040080100200400001000004008000020040080000000400800000000008000020040080100000000001002004008000020000000000200000800000004000010020000000000200400800002004008010020040000100000400801000004008010020000080000000400801002000008000000000000000000000000002004000000000040080000200400001002004008000000000080000200400800002000000000000040080000200400000002000008010020040000100200400801000000008010020000080100200000800000004008000020040000100000400801002000000000000000000100200400000000004000000000040080000000000801002000000000020000080100200000001002000000010000040080100200400001002004008000020040080000200400800002004008010000040080100000000001000000008000020040080100200000801
    (by decide) (by decide) (by rfl)

private lemma h_268 : ¬ ∃ cv : Fin 268 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 268, cv j ≠ 0 → t + j.val < 2 * 268 - 1) →
      ∑ j : Fin 268, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 268 1
    0x1002004008000020000080000200400800000000000000020040080000000000001000000008000000040000000000400800002004008010000000000000200400000002000008010000000000000200400001002000000010000000080100200400800000004008010020000080000200400800000004000000000000000100200400000002000000010000000000100000000800000000008010000000080100200000801000004008010020000080100200000001000004000010000000080100000400000002004008000000040080000000000001002000000010000000080100000400801002000008010020040000000200400801000004000000000040000100200000001002004000000000000080100200000801002004008000020000000000200400801002004008010000000000000000400801002004000010000000000100000000801002004000000020000080000200400800002000000010000000000000200000800 0x200000801000004000000000040000100200000000002004000010020040080000200000800002004008000020000000000200400800002000000000020040000100000400001002000008010020000080000000000001000004000010000000000100000400000000004008000000000000100200400801000004000010000040000000000400801002004000010020040080000200400801002004000010000040000000000000001002000008000020000080100200400801000000008010000000080100200000001002000000010000040080100000400800002000008010020040080000200400800000004000010000040000100200400800002004000000020040000000200000801000000008010000040000100200400001000000000010000040080100000400000002000008010020000080000000000801000000008000000000080100200000001000000008010020000000100200400001000000000000000040080000200400800
    0x100000400801002004000000020040080000000400001002000008010000040000100000400801000000008010000040080000200400801000000008000020040000000000000800000000008000020000080000000400801002004008010000000000100000400800000004000000000000080100200000800002000000000000040000100200400800002000000000000040000000000400000002000008000020000000100000000001000000008010020000000100200000001000000000000000000080100200000800000004000010000040080000000000800002004000010000040080000200000001002000008000020040000100000400801002000000000020000080000000000801000004000000020000000100200400800002004000000020000000100200000000000004000010020040080100000000001000000008000000040000100200400000000004000010020040000100200000801000004000010000040000000000400801 0x800000004008000000000080100000400801002004000000000000000000200400801002000008000020000000000200000801000000000010020000000000200000001000000000000020040000000000400000000000000010020000000100000400801002004000000020000080000000000001000004000010020040080000200400000002000008000020040080100000400800000004008000000040080100200000801000000000010000000000000000000800002000000010000040000000000400001002000008010000000000000000400001000000008000020000000000000000801002004008010000000000000000000000000004008000000040000100200400001000000000010000040080000200000001002000000010020040000000200000001000004008010000000080000200000800000004000000020040000000000000001000004008010000000080000200400000002004000010020040000000000000001
    (by decide) (by decide) (by rfl)

private lemma h_269 : ¬ ∃ cv : Fin 269 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 269, cv j ≠ 0 → t + j.val < 2 * 269 - 1) →
      ∑ j : Fin 269, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 269 1
    0x10008002001000000400200100100040000020008004000002000000000000100080040000000000004000001000800800200000000040040000008008004002001000400200000000000000020010008000001000000000200000100080040010008000002000000000400200200100080040010010000004002001000800000000100080040020008004002000000000000400200000000000010000008000001000000800400200100000000020008004004000000800000200100080080040000010004000001000800400200200100080000020000008004001000000400000200000080040000008004002001000800800400000100040040020010004000001000800800400200000040020010010000004000001000400000200100040020010010000000002000000000400000080000000010008004004001000800800400100080000040000010008004002000800800400100000080040010008004000001000000000200200080000020000000004004001000000000200100000000020020008008002002000000800400200100000040020008004000001001000400400200080080020010010000000002 0x20000004002000000800000200100100080020020008004004001001000800200100080000020000010008000002001000800200100080080040010000004000001001000400000000100040020010008004004001000800000400200100080020020008004002001001000400400100080000040000010008000000000800000400000080080020000008000002002000800800200000000000040000010000004001000800000400200080000040020010000000000000000000400200000080040010008008004002000800800000100000080020000008008000000000000000200200100000040000000008000001000800800200200100080020000000004002001000000800400100000000000010010008000001001000400200200000000000020008000002001001000800400200100040020020010000000000001000400400000080040020000008000002001000000800000200080080020010008004000000000000000200000080000000010008008002002000000800000200080080040020010008000000001000800000000100080000010008008002002001000000400200100040040020008000004002
    0x20000008008002002000800000200000080000040000000008000002001000400000200000040020000000008000002000800800000000100040000010000004000001000800800200000100000000010000000002001000800000400200000080000010000008000001000800000200100000080020020000004002002000000400400000080040040010000000004002000800400200000000080020020008000000000001000000000100080000000000010000002002001000800000200080040040020010004000001000000000000000080040000010008008000002001000000000200100040000000010004002000001000000200000000040000010000008004000000000800000100080080040010010008004001000800400000000080080020000000008002001000800800000200080040020000008000002000000800000000100000000000020010008004000000800800200200080000000010010004002000000000800000200080080000020010004004000001000800400100000000000010000000002000000000000000100100000020000010004002002001000800200200100040000020000008000002 0x8008000001001000400000200100040040000000008000000000800400200000000040000000008000004000000000400200000000040020020008008002001001000400400100100040000020010000000001001000000000000100040040000010000004001001000000200200080080020020010008000001001000800400100100000000020010000004000000800400400200080080000010000008002002000000800400200000040040010010000004000000000800400200000000000010000000004001001000000000100080040020000010008000002001000000200000100080040020000008002001000800400400100100000000010008004002001000000000200100100000040020008008000002001000400000100080080040000008008002001000000400200100080080020000008008002001000800800400000100080040000000000002000000000000200000000080040020008004000001000800400200000000040040020008004002001001000400200200100040020020000000000001000000800400100100080040020008000002001000000800400200080080020010008008004002
    (by decide) (by decide) (by rfl)

private lemma h_270 : ¬ ∃ cv : Fin 270 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 270, cv j ≠ 0 → t + j.val < 2 * 270 - 1) →
      ∑ j : Fin 270, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 270 1
    0x100000000000000004008000000040000100200400001002000000000020040000100000000801002000008000000040080100000400000002004008000020040080100000000000002004008000020000000100000000001002000008010020040080000200400801002000008000020000000000000000801002000000000000000080000200400000002004000000000000000000200400000000004008000000040080100200400000002004000010000040080100200400000000004000000020040080000200000001002004000000020040080000000400000002000000010020000080100000400801000004000010020040080000200000800002000000010020040000000000400000000004000000000040080100000000001000004008000020000080000000400801002000000010020040080000200400800000004008000000000000100000000801000004008010000040080000000000001000000000010000040080000200400801 0x80000200400801000004008010000040000100000400000002000008010020000080000000400000000000000000020000080100000000001000000008000020040000100200400801002004008000000040000000000000001000004000010020040000000000400800000004000000020040000100200400000000000000000020040080100000000801002004000010000040000000200000001000000008010000040080100200400001002000008010020040080100200400800000004000010020000080000000000801002004008000020040000100200400801002004000010000000080100200000800002000008000000040080100200000801000004000010000040080100000000001002004000000000000000100200400001002004000000000000000100200000801002000000010020000080000000400800002004000000000000080000000400001002000000010000040000100200000000002004000000000040080100200000001
    0x40000100200400801000000008010020000000100000400800002004000010000040000100200400000002004000010020000080100200400000002000008010000000000000200000000002000008000020000000100200400801002004000000000040000100200000001000000000000020040080000200000800000000000010000040080100200000800000000000010000000000100000000800002000008000000040000000000400000002004008000000040080000000400000000000000000020040080000200000001000004000010020000000000200000801000004000010020000080000000400800002000008010000040000100200400800000000008000020000000000200400001000000008000000040080100200000801000000008000000040080000000000001000004008010020040000000000400000002000000010000040080100000000001000004008010000040080000200400001000004000010000000000100200400000 0x200000001002000000000020040000100200400801000000000000000000080100200400800002000008000000000080000200400000000004008000000000080000000400000000000008010000000000100000000000000004008000000040000100200400801000000008000020000000000000400001000004008010020000080100000000800002000008010020040000100200000001002000000010020040080000200400000000004000000000000000000200000800000004000010000000000100000400800002004000000000000000100000400000002000008000000000000000200400801002004000000000000000000000000001002000000010000040080100000400000000004000010020000080000000400800000004008010000000080000000400001002004000000020000080000200000001000000008010000000000000000400001002004000000020000080100000000801000004008010000000000000000400000
    (by decide) (by decide) (by rfl)

private lemma h_271 : ¬ ∃ cv : Fin 271 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 271, cv j ≠ 0 → t + j.val < 2 * 271 - 1) →
      ∑ j : Fin 271, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 271 1
    0x80000000000000002004000000020000080100200000801000000000010020000080000000400801000004000000020040080000200000001002004000010020040080000000000001002004000010000000080000000000801000004008010020040000100200400801000004000010000000000000000400801000000000000000040000100200000001002000000000000000000100200000000002004000000020040080100200000001002000008000020040080100200000000002000000010020040000100000000801002000000010020040000000200000001000000008010000040080000200400800002000008010020040000100000400001000000008010020000000000200000000002000000000020040080000000000800002004000010000040000000200400801000000008010020040000100200400000002004000000000000080000000400800002004008000020040000000000000800000000008000020040000100200400800 0x40000100200400800002004008000020000080000200000001000004008010000040000000200000000000000000010000040080000000000800000004000010020000080100200400801002004000000020000000000000000800002000008010020000000000200400000002000000010020000080100200000000000000000010020040080000000400801002000008000020000000100000000800000004008000020040080100200000801000004008010020040080100200400000002000008010000040000000000400801002004000010020000080100200400801002000008000000040080100000400001000004000000020040080100000400800002000008000020040080000000000801002000000000000000080100200000801002000000000000000080100000400801000000008010000040000000200400001002000000000000040000000200000801000000008000020000080100000000001002000000000020040080100000000800
    0x20000080000200400800000000000010000040080100000000000000000008000000040080000200000800000000000010000000000000200400001002000000000020040080000000000001002000008010020000080000200400800000000008010000040000100200400001002000008010000040000100000400801002000008000020040000100200000000002004008000000000080000200000001000000008000020040080100000400001000000000010020000080100000400000000004000010000000080100200000801000004008010020040080100000000800000000008000020040080100200000800000000008010000040000100000400800002004000000020040000100200400800000000000000020000000000000400801000000008000000040080000000400001000004008000000040080000000400801000004000000020040080100000000001002000000010020000080100200000801002000008010000040000100000400801 0x80100200400000000004008000020040080000200000800002000008010020040000100200000001000004000000020040080000200000001002004008000020000000100000400801002000000000000040080000000000001002000000010000040080100200000000000000000010020040000100000400800002004008010020000000100000400800002000008000020040080100200000800000000000000020000080000000400001000000008010020040080000200000800002004008010020000000000200400800000004008000020040080100000400800002000000010000000080000000400001000000008000000040080100200000000000004008010020000000100200000001000004008010000040000100000000001000000008000000040000100000000000000000000000020040080100000400000002000008000000000080000200400800000000000000000000080100200400800000000008000000040080100000000001
    (by decide) (by decide) (by rfl)

private lemma h_272 : ¬ ∃ cv : Fin 272 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 272, cv j ≠ 0 → t + j.val < 2 * 272 - 1) →
      ∑ j : Fin 272, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 272 1
    0x100080000020000008000001000800800000200000040020020010000004002001000800000100100000000020010004002001000800800200000000080040010008004004001000000800000200000080000010010000004002000000800400200080080040000008008000002000000800400000000040040020010008002001000000000200200080040020010008008002000000800000400000000080020000010000000000000800000000000080040000010010004002002001000400400100100000040000010004004000000800800400000080040000020000008004000000800400000200080040000020008004000001000000000200000080000000010010008004000001000400000200100040040020000000004001000000800400000100040040010008004000000001000400200000080080020020000004004000001000000400100000040040010000000002002000000000000100080000040020000004004001000800800400000100040000020000004000000001000800400100100040000020008000004002001000000400200000040000020000000000001000000800200100000040000000010008002001 0x80080000010010008002002000800800400100080040040000010004004001001000800200000000000000020008004002001000800800400100080080020000010008004000000800400400100000040040020010008000000000000800400000080040000020010008002002001000800000100100040000000010008000000001000400400200000000040010000004000001000800400200200100040040020008000002000000800800000200000040020010010008004002000000000000100000000000000008000002002000800800400000080040040000008008000000000000800200200000040020020010004002001001000800200200080080000010010004004002001000800000100100080020000000004004000001000400000200100080020010000008002000000800800000100080080040000008000004001000000000400100100080020000000000002000001000400400200000080040020008004000000001000800000000100040000020000000002000001000000400000100040020020008008002000000800000200200100040000000010000002001001000400400100100000000010010000004001
    0x200100040000020000000002002000000800400000000040040000010004004001001000000000100080040040020008004002001001000400200100080080020010010004002001000000800000100080040040020008000002002000800400200000100080040020010008004000001000000400000000000020020000004000001000000000400200100000040010000004004002000800000400200080080000010010004000001000800000000000000000000020008000002000000000800000000000040020010008008004002000800400400000100000000020000008000002001000800400000080080000020008008000002001000800200100080040040010000008000000000800800400200100040040000008008000001000800000000000000080020020008004002000001000000400100000000000020010004004001000800000200100080000020020000004000002000000800400100000040020010000008002002000000000200000100000040010000000004001000800800200200000000040000010008000001001000800400100100000040010008004004000000000400000200100040020020008008004001 0x40020000008008002000000800000000100000080000000000004002001000000800200200080080040000010008002000001000800200000000040000000010000002002001000000000000080040000010000000004002001000400400000000000000010000008002001001000800200100100040040010010004004000000000400400000000000020000010004000002001000000200200000080020020010004004001000000400000000100080020000010004000002001000400000000100000020010008000000002000000400400100080080040000000000004002001000400200000000080000010000008002002000000800000100100080020020008000000000000800000400100080080020000000004004002001000400200100000040020000010000002000001000000400100000080040020010008004001000000000200000100000020010008008002002000000000200200000080040010010000000001000000800400200100000020010008000004001001000000200100100000020010010004004000000800800400100100000040020010004004000000800000400200000000020000008004000001
    (by decide) (by decide) (by rfl)

private lemma h_273 : ¬ ∃ cv : Fin 273 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 273, cv j ≠ 0 → t + j.val < 2 * 273 - 1) →
      ∑ j : Fin 273, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 273 1
    0x10000040080100000000001000000000010000040080100200400000000000000000000000080000000000801000000000000020000080100000000001002004008000020000080000000400001002000000000000040080100200400801002000008000020000000100200000801002000000010020040080000000400000002004008000000000000000200400801000000008000000000000100200000000000004000000020040080100200000001002000000010000000080100200400800002000000000000000000000000000801002004008010000000080100000000800002000008000020000080100000400000002000008000020000080000200400801002000008010000040000000000000000000000008000000000000000000000800000000008010020000000100000000801000004000010020040000100200000800002004000010020000000000200000001000000000010020040000000000400000000004008000020000000000000000001 0x10000000080100200400801000000000010020000000100200000800000000000010000040000000200000801002000000000020000080100000000801000004000010000040000000000400801002000008000020000080000200000000000004000010020000080100200000800000004000000020000000100200000801000004008010000000080000000400001000004000010000040000000000400801002000008000000000000000000000800002000008010020040000000200400001002004000010020000000000200400001002004000010020040080000000400001000000008000020000080100200000800000004000010000040000100000000800000000008010000000080000000400001002000000010000000000100200400001000004008000000000080000200400000002004000000000000080000200000801002004008010000040000100200400800002000008000020000000000000400000000004000010000040000100200000801
    0x8000020000080100200000000000004000010020040000000000000000002000000010020000080000200000000000004000000000000080100000400800000000008010020000000000000400800002004008000020000080100200000000002004000010000040080100000400800002004000010000040000100200400800002000008010000040080000000000801002000000000020000080000000400000002000008010020040000100000400000000004008000020040000100000000001000004000000020040080000200400001002004008010020040000000200000000002000008010020040080000200000000002004000010000040000100200000801000000008010000040080100200000000000000008000000000000100200400000002000000010020000000100000400001002000000010020000000100200400001000000008010020040000000000400800000004008000020040080000200400800002004000010000040000100200400000 0x20040080100000000001002000008010020000080000200000800002004008010000040080000000400001000000008010020000080000000400801002000008000000040000100200400800000000000010020000000000000400800000004000010020040080000000000000000004008010000040000100200000801002004008000000040000100200000800002000008010020040080000200000000000000008000020000000100000400000002004008010020000080000200000801002004008000000000080100200000001002000008010020040000100200000800000004000000020000000100000400000002000000010020040080000000000001002004008000000040080000000400001002004000010000040000000000400000002000000010000040000000000000000000000008010020040000100000000800002000000000020000080100200000000000000000000020040080100200000000002000000010020040000000000400000
    (by decide) (by decide) (by rfl)

private lemma h_274 : ¬ ∃ cv : Fin 274 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 274, cv j ≠ 0 → t + j.val < 2 * 274 - 1) →
      ∑ j : Fin 274, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 274 1
    0x20000000004004001000000400000200000080020020010000004001000800800200100000000000010008008004002001000000200100000040020010000008000001000800000400200100000000010000004004002000800800400100100080000000000004000001001000800200100100000020000008008002002000800000200000000040040010010008002002000800400400100100040000010000000000002001000000200100100000000020010000002002000800000000200100080040000008000000001000000800400200100040020000000004000002000000800200100000040040010000000002000001000800400200080080020010008004000000001000800000000100080020000000004000000001000400000100080080000020008004004002001000000400200000000000000008000004002000000000000200100080040020000008000001000800800000200000040000020000008000001000800000000200080080040020000000002001000800400200000080080020020010008004002000800000000000000080040000010008000001000000800000100100040000010000000002002 0x200200080040040000000008000002000800800200000100080000010010008004001000000000000200080000020000008008000002001000400400100100040020000000000000002000800000200200080040040000008008002000000800800400100100040020000000008000001001000400200100000000020000000008004001001000800200100100000020010010000004001000000000400200080000000020010004004002000800000000000100080020020010000004002001000400000000000080000020000008002000000000800200000100000040020010008002000000000800400200100040000020000008004001000000000400100000040000020000004000002000800000200000000000040010008000002002000000000200000080040040020008000000000001000000000100100080000010010008000002001000000000200100000020020010008004001000000000400000000040020000010008002002001000800000200080000040000008004000001000000800400200100000040010010008000002000800000000000080000000010008008002002000000400200200080000040010010004000002
    0x800400000100080040000000008002000000800000400100000040020000010000002002001000400400000100080000000010008000002000000800200200000000000020010000002002001000400000100080080040020008004000001000000800200000080040040000008000002000000800800000000100040040000010008002000001000000200100000080020020008000002001001000400200200100080040000000004002001000000000000100080080040020010004004001000800800200000080000020010000004002002000800800400100080080040020010004004000000000000000000080080000000008008000002000800800200200100040020010010008002001000000800200000000080000020000000004000001000800000100100040040020010000004002000000800000100100000020010000000002002000800000400000100040020010000000004002001000400200200080000040020010004002001000000800400200000040040000000004002001000000400200200000000020000000000002001001000000200000000040000010010000002001001000000000100100080020010008008002000 0x200000000040010000004000001001000000200000080080000000010000002001000000000200200100000020000010004000000000000800200200100040040020000004004001000800800400100080000040020008008004001000800800000100080040040010000008002001000000400000000000040040000008000000000000000800400000080080000010008008000001001000000400100100040020020010008000002001000000200200100040000000010004002001000000000000000080040020010000000004002000800000200000000080000010008008004001000000400400200080080040010010000002001001000800200000000080040020008008000002000800400400100000040000010000004004000001000400400000000040000000000004004001000800400200000080040040000010000002000000800800000200000080020020008000000002001000400400200080000020010008004000001000800800400200100040000000010008004002000800000400200100080020020008004002000001000800200200000080040000010004004002000000400200200080000040000000000002000
    (by decide) (by decide) (by rfl)

private lemma h_275 : ¬ ∃ cv : Fin 275 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 275, cv j ≠ 0 → t + j.val < 2 * 275 - 1) →
      ∑ j : Fin 275, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 275 2
    0x400200000080000040000010000000001000800400400100080000020000000004000001000000000200100080040040000000004000001001000000400200100000000020010008002001001000000000200080040000020008004000000001000400000200100040020000008004002002001000800000200000040040020000008002001001000800000200100000000000010004002000000800400000000100080000010000008000002001000800000100080040040010000004000000000000400000000100000020010008008002002000000400200200000040040010000000004002000800400000100080000020010010000002002001000400400200000000040020008008004000000000000400100000080020010010004002001001000800400200000040040020008008002001001000800000100080000040010008004004000001000000400000080080040010008008000001000000400000000080040040000010004002002000800400400200100080020020000004004002000000800000000100040020000000000004000001000000400000080080040000008008002000001000800400100100080020000010000002002 0x800400200000080000020008004002000000000400000100100000040020008000000000000000000000200100080000020000004002000000800000000000100080040010000008004000000000000000000100080000000008008004001000800400200100000080040020008000002001000800800000100000040040000000000002002000000800200200080000000010008008002000000800400200000100080000010010000000002001000000400200080000040000000000004002000800400000000000040000010008004004001000000400000100100080000020010008004002000800800200100000080040010010000000000000800800000100100080040000008008002002000000400400200000000020020008004000002000800400400200000040000010008008002000000800800200200100040000020008008000000000800400200100100000020010010000002002000800000000100080000000000010000004002001000000400200100000040020008008000002000000000200100000080000000010004000001001000400400000080040000000000000000000001000800200200000040040020008004000002
    0x1000400400200080040020000010008004000000800400000200080000000000000004002000001000400200100080080000010000000000000000000000400100000080020000010008000000001000400400000080040020020010000004002000800400400000000040040010008000002000000800000400100080000020020000004000000000800400200100100080020020010008002001001000400200000100000040020008008004002000800000000100080040020020008000004000001000000200200100080000010000008000002000000800200000080000000010000008004001000000400400000000040020000000008002000000800400200200100000020020000008004001000000400200000000000020020000004004002001000400200200100040020020008004004000000000800400100100040040010010004002001000800800400000080000000020000000002000001000000000100080040020020000000004000000800400200000000040000010008008002000000000400400200100080000010008008000001000800400200000080080040000000008004002001000400200200100080040010000000000001 0x200000100040020010008008002001000800800000100080000000010000008000000000000400000200080040000020010008000001000000800200000080080000020008000000000001000400400000000040040000010008004002001000000400100000080040010010004004000001000000400200080000020010008004002002000000800200000080080000010008008004002001000800200100100080000020010004000002000800400000100080080040000008008000002000800800000100100000040020000000000000000800800000000000080040000008008004001000800400400100080000000010010008000002000800000400200100000020010000004004001000800000400100080040040000000000002000000000000200000000000020010000000000002000000800200000000040040010000008002002000800800400000000000040010010004000000000000000400000080000020020000008000000000800800200200100040020020000000002002000800000400200100000020020000000002000000000000000200080040040010010004000000000800400400100000080000020008000002001
    (by decide) (by decide) (by rfl)

private lemma h_276 : ¬ ∃ cv : Fin 276 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 276, cv j ≠ 0 → t + j.val < 2 * 276 - 1) →
      ∑ j : Fin 276, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p11 276 1
    0x2000240006000100040000800020001000300008000800090004800000006000700008000c000c0007000280000000e000800020000c00060000000380018000a00010000000040000000300040001000000000000280020000a0001000500014000c0001000380024000200050001000180004000300028000000120008000000014000c000a00000001c000e000600048001800140001000100004000000010000000040000000100038002400140001000480010000c00030001000080006000700010000c0010000a00050002000120006000100018000800060002000280004000600040000c0002000400000002800100003000100010000e000700020001400080000000480010000200070005000240006000000020001800080007000300020001000000002000100004000a000300018000e000a000280004000e0003000180014001000000004000180008000a00018000c001000070002000040008000000040000c00100006000100020000c00080001000100006000a0002800000008000600008002400060004000300014000a00070002000080012000900008001c0012000900050000c000e00020004800180010000a0003800040012000a000080008000c000300050001000140006000380024000400070002000100014000600038000800060008000200000000a00020001000080004000a00050000c000c00080000000000004000500010001c0000000000038000800080003000400000000c0002000400008000a0005000180010000a00010004000080000000900050000800080001 0x8000c00140006000300004000c00050000000100008000300050001800020005000080004000e00040003000080014000400000001c000200000001800180010000000018001c001000070005000100008000100000000c000c000400038001800040005000280010000a000000018002400080007000500018000c00040003000040004000000028001800080005000200008000c00040003000100010000400010001400040008000400008000a0007000480000000a0008000000008001400000002800180010000a0005000080012000500048000000000000000380000000200030000000000006000a000100000000a0000000200024000c0003000200024000c000400030002000040001000280004000e000400010002800000005000300014000800040003000180002000200038001800040009000080004000a00040005000240012000700030001c0012000500028001c00000007000380008000e0001000000020001000000005000040000000400030001000080002000180008000c0004000000010000c000800050000800060001000280028000800070000000100000000700000001000020005000000020000c0006000100008000a000800050000800060004000180010000800030001800140002000900020000c00140000000280014000000050004000200000000a00030001800140008000080000001000000000800080012000100000000000140006000080020000600090001000040006000200028001c001400050002800240014000200008001000080002000100018000a0001
    0xa00018000c000200020002000040000000100020002000100008000380004000000010003000280014000300048001c001400060002000280014000700020001c000c0006000300020000a000100020001000100002000300028001200040002000000008000700000001000000001000480000000200040001800180002000100020001c000800040000000180010000700048001c0014000100018001c0004000a000480028000e000200028000400100007000100014000a0001000100014000e000800010000c000e000800028000c0008000700028001000040000000400024000600020002000040004000900028000c001200010005000100000000200030002800040003000000018000800060000000280004000900050000c000800090002800200002000700020002400040002000300010001400000004000180002000a000400014000a000a00020001c0002000a000380004000a00050004800000010000200050001c0000000500050000c0008000000048002400120009000100014000a000a0002000000010000800040001c00080002000280024001400010000800180010000300018000000000003000480020000e000a00020001c000e0001000480018000000010003800000000000a0000800280004000900000001c000600060005000180006000600008002400060006000300000001400080001800140014000400018001800060002000400028000a000000050000c000a000300030000c000c000300018001000080004000100014001400050002000180014000900018001400080006 0x18000c000200030001c00000005000380028001200020004000240012000500028002800000003000480014000a000100040001400040003000080028000c00010002800280004000100028000c000000020000000200002000a000200014000e0006000500004000c000200050001c0008000a0001800200014000800020000800000000000180008000e0005000480004000c00090001000280014000800030000000040007000380004000c00040002800140000000a000200008000e0007000500008001000050000800240014000900020000c00100002000200024000e00050004000040014000600018000c00120008000000020000800060003800280008000700030000c000e000000000001c0014000a000400024000c0006000300014000600010002800080004000200018000800040001000380000000c000500028001c000c0006000080010000800070000000040006000300028000400060002000080008000a0002000200008000400000001000000000000200018000c0010000400010000c0000000200048001400080009000300020000200090004000200004000200010002800040003000100014000000070001800180014000400048000c000600080005000280004000600048001c0004000600050001c000000040001000200012000600050002400000000000380000001400050001800000008000a0004000200006000000008000c0000000000020002400020000000380010001000070004800280010000200038002000020004000500020000c000000018002400140006
    (by decide) (by decide) (by rfl)

private lemma h_277 : ¬ ∃ cv : Fin 277 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 277, cv j ≠ 0 → t + j.val < 2 * 277 - 1) →
      ∑ j : Fin 277, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 277 1
    0x2001000800200100080000000000008000000002001000000400200080040020010000000000002000800000200100080040020000008008000000000800800000000000080000010008008002001001000800200000000040000000000008002000000800000400200000080040000010000002002000000800400100100040020020010000002001001000800400100080000040020000008000002001000800200200100040000000010000000000000000000200100100080000020000008002002001000000400100100000040000010000002001000000400400200100040040000000000004000000800800000200080000000000008000002001000000000200100000000040000000000004002000800400400000000000020020000000000001000000400200200000000040020010004004002001000800400200000000020000008004004000000800400200200080080040020000008000000001000400000000100040020010008008004000001000000400000080040040010000008000001000800800200200000000000010010000000000001000000400200100000020000010008004000000000000400100080080000010000000004001 0x2000800800000200100080020020000008004002000800000400100000040020020010004000000001000400400000100000000020008000002000001000000200000000000020000000004004001000000000000100000080040010008004000002000800400400200100080040000010008002002000800400000200100080000010010004000002000800800000200080080020020008008002001001000800200100000040020020010004004001001000000200100000040000020010008000001001000800400100100000020010008004000001000800000000200100000040020000008004000001000400400100000080020000008004004000001000400400100080000020020000008000001001000000200000100000040010010008004001000800400000000080040000000008000000001001000800200200100000000010008008002002000000800400000000000020000000008002000000800800000100000080040000010008000000000800400000000080080040000000000004002000000000200200000040040010000004004001001000000200200000040000000000008004000000000800000200080000000010008008000001
    0x2001000000800400100000000000010000004000001000000800200100000080040020010004002000001000000400100080040040010010008004000001000800400100100000000020000008004001001000000400000100080040010008008000000000000800000100100000020010008008000000000800800000000100080040020010004000000000000800200000080040020000000000004001000000400400000100040040000010000002002000000000400200100000040020008004000002000000400200000100000040000010000004001000000400000200000080020010000004004000000000800200000100040040010010008000002000800000000200080000040000000008002000000000000200200000080020010010008000000000800800000100080000020020000000000001001000400000000000000020000000004004001001000800400000080000040000010008002001000800400000000100000020000008000002000001000800000100000000000010008000000000000000800400000080080040000000008002002001000000200100080000000000000008002001000800800200200080000040020008004002002 0x200200000080040000000000000000001000000400200100000000020008008000002000800800400100080000020000000008000001000000000000000100080020020010008004001000800000400000080040000020010004004002000800800200100080080000020000008002000000000400400200100000040010008008000001001000000000200100040040010008008002001000800000400200000040040000008008004001000000400400000000080040020000004000001000800000400000100080000000008000004001001000400400100100080040010000008002001000000800000100100040040010010000002002001000400200100000080000020010008004000000800400200200000080040000000000004000000000400000100080080020020000004002002000800000200100100040020020008008004000001000800000000100000040020008000000000000000800000200100080000010000000002001000000800000200000040040020010000000001001000800000000100000000000010000000000000000400400100080040020020000004004001001000800000000080000000000008008000002
    (by decide) (by decide) (by rfl)

private lemma h_278 : ¬ ∃ cv : Fin 278 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 278, cv j ≠ 0 → t + j.val < 2 * 278 - 1) →
      ∑ j : Fin 278, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p7 278 6
    0x50004000200050004000200060000000400060002000500030004000000060006000500060006000100010003000100000004000100040001000100040003000500050006000100010004000200060002000400010001000000000000000000020005000400050000000300030002000000030003000300010000000100000006000400000006000100040005000600000001000500060005000000010003000000000000000100010005000400050002000000060006000300000002000200060001000400020001000100040005000300020001000100040003000500010006000500060005000600000001000300060002000600000004000000040004000100010005000000060001000600060001000300030000000600060001000100040003000600040002000600060004000600050004000500000004000300040001000200020006000300020001000400010006000600050003000200060002000300050002000600050005000400050000000100060002000100020004000400040002000300060004000500030002000200000006000100050001000400010006000600030005000000040001000000060002000300060003000400050003000200050006000200010005000300030006000100030001000300060003000200050004000100060001000000010006000100010001000000050003000400060002000000030004000000030004000500050003000600010004000500040005000500060000000000020000 0x40000000300000002000400000006000200040006000100030005000500020004000400020003000200010002000400030005000300020001000600040006000600020004000500000005000100050001000400020006000300040005000300000005000100050004000000020000000400030001000500050003000100050004000400040003000100020006000100040005000300010002000100020002000600030005000200000006000300010004000100040005000100020004000200030000000600060003000000010000000100000005000300020000000300030003000300050000000000000006000300030005000000000000000100050005000500010000000000000003000500060004000400020002000500050005000000010006000300040005000500000001000500040000000200040000000000050005000600010002000400060000000500060006000300000006000000050004000400020006000600040005000000050005000500030000000000000005000200060001000100000005000200030002000500010006000200030006000500020006000300000006000400000000000300000000000300010001000200060004000000000003000100000001000100020000000000040001000300050000000300020004000500010005000300040002000200060001000100060006000100030004000400060001000300020004000500020000000600010005000100030003000600010000000200020000
    0x200000003000000010000000500020000000200000004000600030006000500010006000000040006000200000001000300040005000600000005000000010002000300000001000100000002000500020001000400040006000200040005000000000000000200010006000400020005000300010000000600050000000100060003000300020000000200050006000600050003000300000004000400030002000000010004000600040002000100060006000100060002000300060003000600060002000200000002000300010006000600000001000600030004000000000000000500020005000100000005000100010004000500060005000000050006000500000004000600030004000500030001000000040002000500020001000600000003000300010001000100030003000300000005000200000000000200010005000600020001000500060002000200010002000000010005000100010002000400050002000600010002000600010000000500050002000300010000000600060001000200040002000400030005000400010001000100000004000600050002000600040002000100060002000100040004000500030002000600020006000100060002000200010005000200000001000000060003000000000001000100050000000000060000000500000000000200000002000000040006000200010001000000040003000000050006000200040000000100000003000400020000000300010001000000040002 0x5000300060006000000020000000000040004000400010004000200040004000000000005000500040006000600010002000100020004000600010000000100010004000500040002000600040003000000050006000000050006000100010001000100050005000300060000000200040001000000010002000600030006000500050004000600050000000100030004000200030005000500010001000200030005000400030003000600060003000200000001000400030001000100030003000600040003000200000005000200060000000600050001000600030004000100060003000000000005000400010002000600040004000200050000000100060005000600030005000100040006000300030004000100020000000200020002000400010003000100030002000300000006000400060005000500030001000200020000000600020003000500000003000600030002000100060003000500020001000000060005000000010003000300020000000500020004000000000002000100020000000400010000000600020003000500010006000300030002000300040001000200010002000300000006000200030002000600060002000100010004000000010000000300050005000300010006000400030003000600030002000400060004000600010002000200060005000500030001000000050004000600030006000300030003000600020000000400040006000000030006000100010003000400060002
    (by decide) (by decide) (by rfl)

private lemma h_279 : ¬ ∃ cv : Fin 279 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 279, cv j ≠ 0 → t + j.val < 2 * 279 - 1) →
      ∑ j : Fin 279, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 279 1
    0x4000000000040080100200000801000000008000000000000000000000800000004000000020040000000200400800000004000000000040000000000400000002000008010000000000000000000800002000008010020000000000200400800002004000010000000000100200400001000004000000020000080100200400801000004008000020000000100200400800000004000010000000000100200000001002004008010000040000000000400800002004000000000000080100000400000002000000000000040000000000000801002000008010000040080000000000801002000000000020040000100200400001000000008000000040080000000400001002004000010000040080100000000000000000008000000040000100200000801002004008000000040000100000000801000004000000000040000000200400000000000008010000040080000200000800002000000000020000000100200000001000000008010000000000000000400001 0x400800000004000010000040000000000000801002000000000000000080000000000000002000008000020000000000000400000002004000000020000080100000400801000004000000020000000100000000801002004008010000040080000200000000000000008000020040080100200400001002004008010000000000000000000801000000008010020040000100000400800000004000010000000080100000000800000004008010000000080000000400801002004008000020000000000000400001000000000000020000080000200000800002000008000020000000100000400000002004008000020040080100200000000000000000000020040080000000400800000000008000000000080000200000800002004008010000040080000200400801000004000000000040080000200000801002000008000000040080100000400801002004000010020040000000000400801000000000000020040000100200000800000004000000020000080100000400801
    0x200400801000004008000000000080000200000001002004000010000000080000000400000000004008000000000000100200400000000004000010020000080100000000000000000008010020040000100200000001002000008000000040000100000000001000004008000000040000000200400801002000008000000000080000200000800002004000010020000080100000400000002000008000000000080000000400001000004000000000000080100200000001000004008010020040000000000400801000000008010020040000000000000000000004000010020040080000000400800002004008010020040000000000000800002004008010000040000000000400001000000008010000040080100000000000000004000010020040080100000000801002004008010020040080000000000800000004000010020000080100000400001000000000000020000080100000400800000000008000000000080100000400800000004000000000040000000000400001 0x1000004008000020040080000200000801000004000000000000000100200000000000000000010000000080000200000000002000000010020000000000200000801000000008000020040080100200400801000004000000020040080000200000001000004000000000040080100000000800002004008010000000080000000400800002004000000000000080000200400000002004008000020040000100000000000000000008000020000080100000400800000004008010000000000000200000801002004000010020000080100000000800000004000010000040000000200400000000004000010000040000000200000800002004000000000000000100000000801000000008000000000080100200000801002000000010000000000100000000800002004008010000040000100000400000000004000000000000080000200000000000004000000000040080000200400800002004008010020040080000200000000000000008010000040080100000400801
    (by decide) (by decide) (by rfl)

private lemma h_280 : ¬ ∃ cv : Fin 280 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 280, cv j ≠ 0 → t + j.val < 2 * 280 - 1) →
      ∑ j : Fin 280, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 280 4
    0x80030008001000c004000400300100040008000000000100100010010003000c000000800200000020010004000000400080020000004000000400040040000003000c001000c00300000030000004000c003001000200000010010004000c00100040030000001000c002000c002000800300080040008001001000100080020008004000000100040030010004000c00400000020010004000c000000c000000c00300040010010000000000000040040000004000c00000000010010000000c0020000000000c0000008003001000300100030004002000400100080010010000000400400080040004001000c004000c0000000004000400300100030010001000000100040000004004000c0040004004000c004000c0030000000001000100000010004003000400200080030000003000c00000040030000001000c001000c00200000010010003001000100040020000002000c0040008003000400300040040004003000c004000800100000040000004000000000080040008003001000300000000000001001000000100020010004000400100100020010001000c000000c00300100020000002001000000040000008003000800300040030008002000c0040008003000c0030010004000400200040010008002000400200080040010000 0x40020010004001000400100010000004000800200080010010001000000000080020010002000c001000c0020010003001000200100010008003000000200000030008001000000400000010008001000000200000010000001000800300100030008004000000000080010010002000c001000c0040000002000000100000030010000000c000000400400080000008003000400200000030004002000c0000010001000400400000010004004000c00200000010010003000c004000c001000c003000c0030010004000c00400080000010000000c0000000004001000200100030010003000000400040020004000000c0030000004001000300040030000003001000100100010004001000c00100100030008001000800300000000010002000c0010000002000c000001000400040040004001000800200100030008004000c0010004001000c004000000300000020010004000c0010000004000800400040000010004000800100000000000001000c00400100020010001000000300100040000004000000300100010008004001000200040000004000000400200000010008001000800000000010000002000000000100010000003001000300100000010001000c000000c00300040020004002000c00000040040008004000400300040030010000
    0x1000c000001000100100000008002000c0020008001001000400080020000000001000000080030000002000400100040010000004000c0040004002000c0000000002000c003000000400100010004003000c0020004003000400400040010004001000c00400000040008000000c00300000040010000000400400080020004002000400100040010000001000000000040040010003000c003000c002000c001001000400080000008000000c00300040030004000000400300000030008002000400000040020004002000c00000000040004004000c004000000200040010008004000c00300040040004001000c00200000030010001001000000080040000003000c00300080010004003000c003000c00200080020000000000800000000020000002000c0040010003000c002000000100080010008003000c00300040010010004000400000040020010000000c00100000030008004000c004000400400080040008004000c002000c000000c003000400300080020008004000c0000010004001000000040010004001000c0040000000000c0020000002000c0000008002001000200000000010002001000000000030010002000000000000020008002000c0000010004000800200100020010000000000000040000000002000000100040020000001 0x100010000002000c000001000000000020004002000c0030010000000c001000c001000800200040030008001000c002000800000100010000003000400400100040000003000c0000010001000c00100100030008003001000000040040000002000c004000c0040004001000000100000030000001000400000040030004001000c0000000002000c00000040040008003000c000000c00200000000000000000c0000004001001000400080030004004000400200000010000003000c00200100040004002000c001000c0030004001000c00300100010004002000c0030008002000c002000c000000000000000020010004000c0030008004000c00100040000004004000800400000000004000000c001001000100040040008002000800000100010008001000000400080040004002000400100040020000001000400400040040000004000400400040010010001000c001000c00300040000008004000c001000c00300100020000003000800200000010010004000c001000c0020000004000400400000040004003000c001000800300100040008003000c0000000003000400300100040000001000c003000000200080030000001000800300000020008003000400400080030010000000c00000080030000001000c00300100020004001
    (by decide) (by decide) (by rfl)

private lemma h_281 : ¬ ∃ cv : Fin 281 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 281, cv j ≠ 0 → t + j.val < 2 * 281 - 1) →
      ∑ j : Fin 281, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 281 1
    0x20004002000c0020004004000400400000010008003000000300000040000000000000100080030010001001000300000010010004000000000040030000000000000300100020010002001000000000040000001000c003000c000000c002000000400000000010001000000400040010000002000c000000c004000800400080020004001000c0010004004001000200000000000000000c002001000100100000004001000000400040000000001000800200080040004003000c0010000004000400300080010008002001000200000000010000000c002000c0020010000000800300000020008004000c002000c003000800300040020008000000c000000800300040020000004000c0020004003000c004001000100080020000003000000300000000008000000800000100030000000000800300080020000004000c00100080020008002000c00400000020004004000c0030004003000c0040008002000c00200100030000000000c00100100020004000000c00300100000008001000c00000000030008002000c00200000020004001001000400080040008001001000300040020004002001000100000010010002001000100000000000003000c00400000000000004001000000100010004000000c00300100030010002000c001000c0020010002 0x1000c0010004000000c00200040010008001001000300000040004002000c00200000030008002000c0030008002000400400080000010003000c000000800300000030004004001000000080030004003000c00400100020000004000c0020010003000400300040000010003000c002001000100080000008004000c0010000003000400000100010000000000c0020008002000800300100040010004000c00400000020004004000c004000c0000010003000c003001000000080040010000000800000100000000001000c003000c000000400000100010008000000c000000c003000400200000040010003000400300040020008001000c000000c0010010004000800000080000004002001000000100000010000000c00000080020000004000c00100000020008001000c0030010003001000200040030010004000400400040000010002000800200000010010003000400400000030000002000c000000000200100030010002000c004000400000040020004003000c00400100040010003001000200000000000001000c00400080000000002001000400080030008003000c0040010001001000400080040004000000000000080030008004000c00000000030008004000c00200080040004000001000100100020004002000000000080010004002
    0x10003000c0010010001000000100100010010004000c0040004002000000000080040004002000c003001000200000010008003000400300000040010001000c0020004001000000200000030008004000c00400040030008001001000400000030008000000c00200100010008000001000400000010000003000c00400040040004004000400100040030010004000c003001000200000020000001000c00100040020010002000400200000000008002000c0020010001000c00000040010000004000c004000c002001000400080000008002001000000040030004002000c0020010004000800200000000004000001000000040010008002001000000040030010004000800400040030004000000c0020000002000c00400100000004004000c002000000200100030010004001000300000030004003000c000000c0010000000001000100000000010001000400100100040000002000c002000c000000c00100040010004003001000300080040004000000c0030000002000c0010010003000400400040030000000000000100040040008003000c00400040020000004000800100040020010000001000400100010010004000000200040040010004000c00300100020010004000400200040020004002000c00000100030010003000800100000040004001 0xc00200000030000001000000400100020010002000000200080020010002000c004001000000100040008002000c002000c001001000400100000008003000800400040020008002000c0040010001000800300040040010002000000300100030010001001000100000010008002000c004000400000100010004002000c0010008003000800000040010010004000c0010008001000c00100100030010000000800000040010000000000c004000c00300080010004001000c00300040030000002001000200040010004000000400200080030010004000c00200040000008000000800300040010004001000c00000080020000003000800000040000008004000c002001000000040020010002000c001000c0000010004000800200080010004004000c0000000001000c00400040000008004000400100040010000002000400100000020000000000800200000030000000000400100000040008000000400100100000004002000800200080040010004000400300080040008002000c00400040000008003000c001001000200100000008004000c0020008001000c003000c000001000400000020010004000000300000030010002000400300040030000003000c002000400100080000008003000800300080000000000000c00300000000008001
    (by decide) (by decide) (by rfl)

private lemma h_282 : ¬ ∃ cv : Fin 282 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 282, cv j ≠ 0 → t + j.val < 2 * 282 - 1) →
      ∑ j : Fin 282, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 282 1
    0x40010008004004002001000000200000000080020020000000000001000000800000100000080000000000008004002000000000000000100040020000008008000002000000400200000000000040010008000000002000800400000200100080040000010004002002001000000000200080040020000010000000001000800000000000080080020020008000000001000800800200000100000000010000008004002000800800200100100080040020008004002001000800000200100100080040020000004000001000800400200100100040020000000000000000000800000200000000080000010010000000001001000000400000080000000000008000000000000000800000200080040040000010004004000000800800400200000080020010000004004002000000000400100000000000000010008002000001000400200000080040000020008008000002001000800200100000080020010008000004001001000400200000100040000020008004002000001000000400100000000020020010004002002000000400400000100000000000000004000002001000800000100080080040020000000002002000000000200200000000040000008004002001 0x20020008008002002001000400200200080040000000010004002001000800400200200080080000000010008000001001000800200200000000000020008008000001001000400400000080080040020000000000002000800800200200100080000010000004000002000800400200100080000020000008004004001000000000000200080080020020000008004001000000400000200000040040000010004002001000000400400200100040020000008004000001000800800200200000000020020008004000000000000000400000000080000020000008002001000800400000100000040040010010004002002001000800200200080040040020010004004002000000800200100000000000020008008004002001000400400200080000020010000008002002001000000200200100040000020010004002002000000000400100000000040020010004004000001000000000000000080040010000000004002000000000400100000040040020010008004000001000800400200000040040010000000002001001000000000000100080040000008000004002000800800000200100080020020008004000000001000000400000000080020000000008004001
    0x80040000010008000002001000800400000100080040000010000004001001000000000000080080000010008000004001000800000200000080000020010008000000001000000000400000000000000000010008002000000800400200200080000020020008008004002000800800000000080040000010010000002002000000800000000000040000020000000002000000800400000100080040000000000008002000000000800400100000000020000000004002000001000800400200000000040020000000000002001000800000200000080040020008000000001001000000200100100040000010008004002001000000000400100080080020010010000002001001000400000100080080000010008004000001000800800400000100000000020000000002001000800800200100080040020020000004002001000800800000200100000020020008000004001000800000200200100080000020010004004001000000000400100100040020020008004004001000000800200000100000020000000000002001001000400000000000000020010000000004000000800400000200080000000000008008002000001000000400200080080020010010000000000 0x8004004000001000800200200080000020020008000002002001000000000100100040000020008008002000000000000000000100080040020000004000000000800800200000080040020000010004000002000800000400200080000000020010004002000001000400400100080000020020000000000001000800800000200000040020010008008004001000000000000100100040000010010008004002000800400400100100080020010008008000002000000400000000000040000020010008002002000000400000100100000020010008000004001001000800400100100080000010008004002002000800400000000000040000020010000002001000000800200000100040020020008000002002000800800000100100080020010008008002002000800400000000100040020020010000000000000000000200200000000020000010000002002000000400200100000000020020008008004001000000000000100000000000000008008000000001000000400200000000040020010000000000000800000400200100000040010008008004001000000800000000100040000020008000002002000800800000200000080040000010000000000
    (by decide) (by decide) (by rfl)

private lemma h_283 : ¬ ∃ cv : Fin 283 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 283, cv j ≠ 0 → t + j.val < 2 * 283 - 1) →
      ∑ j : Fin 283, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 283 1
    0x40080000200400800002004000000020000000000000400800002004008000000040080000200000801000004008000000000080000000000800000004008010000000000100200000800002000008000020000000000200400000000004000000020000000100000400001002000000010000040080100200000001000004000000020040000100200400801000000008000020000000100200400001002004008000020040000100200000800002000000010020040080000200400000000004000010000000080100200000000002004008000000040080100200000001000004008010000000080000000400000000000008010020000000000000000800002004000010020000080100200000801002000000010000000000100000000000000004000000000000080100000400001002000008000000000000000000000000000004008010020000080100000400000000000008000020040000000000000801002004008000000040080100200000801002004008000020000080100000400801 0x40080000200400001002000000000000040000100200400801002004008000020040080000000000800000000008000000040080100000000001002004000010020000080100000000000002000000010020040000000000400000002004000000020040080100000000801000000000000020040000100200400801002000000000000040080000200400800002000000000000040080100000400801000004008000020040000100000400800000000000000000000000100000400801002000000010000000000100000000800000000000010020040080000200400800002004000000020040080100200000000002000008000000000000000200000001002000008000020040000000200400800000004000010000000080100200400801000004000010000040000100000400000002004000010020040080000000400000002000008000000040000000000400801000000008010020000080100000400000000000008000020040000100200400001000004000010000040000100000000001
    0x20040080100000400800000000008000020000000100200400001000000008000000040000000000400800000000000010020040000000000400001002000008010000000000000000000801002004000010020000000100200000800000004000010000000000100000400800000004000000020040080100200000800000000008000020000080000200400001002000008010000040000000200000800000000008000000040000100000400000000000008010020000000100000400801002004000000000040080100000000801002004000000000000000000000400001002004008000000040080000200400801002004000000000000080000200400801000004000000000040000100000000801000004008010000000000000000400001002004008010000000080100200400801002004008000000000080000000400001002000008010000040000100000000000002000008010000040080000000000800000000008010000040080000000400000000004000000000040000100000000000 0x100000400800002004008000020000080100000400000000000000010020000000000000000001000000008000020000000000200000001002000000000020000080100000000800002004008010020040080100000400000002004008000020000000100000400000000004008010000000080000200400801000000008000000040080000200400000000000008000020040000000200400800002004000010000000000000000000800002000008010000040080000000400801000000000000020000080100200400001002000008010000000080000000400001000004000000020040000000000400001000004000000020000080000200400000000000000010000000080100000000800000000008010020000080100200000001000000000010000000080000200400801000004000010000040000000000400000000000008000020000000000000400000000004008000020040080000200400801002004008000020000000000000000801000004008010000040080100000000000
    (by decide) (by decide) (by rfl)

private lemma h_284 : ¬ ∃ cv : Fin 284 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 284, cv j ≠ 0 → t + j.val < 2 * 284 - 1) →
      ∑ j : Fin 284, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 284 1
    0x20040000100200400001002000000010000000000000200400001002004000000020040000100000400800002004000000000040000000000400000002004008000000000080100000400001000004000010000000000100200000000002000000010000000080000200000801000000008000020040080100000000800002000000010020000080100200400800000004000010000000080100200000801002004000010020000080100000400001000000008010020040000100200000000002000008000000040080100000000001002004000000020040080100000000800002004008000000040000000200000000000004008010000000000000000400001002000008010000040080100000400801000000008000000000080000000000000002000000000000040080000200000801000004000000000000000000000000000002004008010000040080000200000000000004000010020000000000000400801002004000000020040080100000400801002004000010000040080000200400800 0x20040000100200000801000000000000020000080100200400801002004000010020040000000000400000000004000000020040080000000000801002000008010000040080000000000001000000008010020000000000200000001002000000010020040080000000400800000000000010020000080100200400801000000000000020040000100200400001000000000000020040080000200400800002004000010020000080000200400000000000000000000000080000200400801000000008000000000080000000400000000000008010020040000100200400001002000000010020040080100000000001000004000000000000000100000000801000004000010020000000100200400000002000008000000040080100200400800002000008000020000080000200000001002000008010020040000000200000001000004000000020000000000200400800000004008010000040080000200000000000004000010020000080100200000800002000008000020000080000000000800
    0x10020000000000000000800002000000010020000080100200400000002000008000020040080000000400801000004000010020000080000200000001000000000010000000000100200400001000000000010020000080100200000000002004008000020000080100200000001000000000000020000000000200400001000000000010020000000000000400000000004000000000000000000200000001002000008000000040080100000000800002004008000020040000000000000801002004000010020040000100200400801000004008000000040080100000000800002000008010020040080100200000801002000008010020040000100200400000000004000010000000000100200400001000004008010000000000100200000801002000008000000040000000200000800000004008000000040000000200000801000000000010000000000100000400001000004000000000000000000000400801002000000000020000080100000000801000004008000000000000100000400801 0x40000000000000000000004000010000000080100000400801002004000010020040080000000000000000004008010000040080000000000800002004000000020040000100000400001000004008000000000080000200400001000000000010020040000100200000801002004008000020000000000000000001002004000000020000080100000400800002004000010020040080000200000800002004000000020040000100000000801000004008000020040000100200000001002000000000000040080000200000001000004008010020000080000000400000000004000010000040080100000000800000000008010000040000100000000001002000000000020000080000200000800000000008000000040000000200400001000004008010000000000000200000800000004008010000040080000200400000002004008010000040000000200400801002004008000000040080000200000801002004008010020040000100200000801002000008010020000080100000000001
    (by decide) (by decide) (by rfl)

private lemma h_285 : ¬ ∃ cv : Fin 285 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 285, cv j ≠ 0 → t + j.val < 2 * 285 - 1) →
      ∑ j : Fin 285, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 285 1
    0x20040080000000400000000000008000020000080000200000800002004008010020000000100200400000000000000010000040080000000400000000000008010000040000000000000800002004008000020000000100000000001000004000010020040000000000400000000004008010020000000100200000800002000008010000040000000000400800002000008010000040000000000400001002004000000020000080000200400001002000008000020000080000200000800000000008010000040000000200400001000000008010000040080000000400001002000000010000000080000000000801000000008000020040000100000000800002000000000020000000000000400000000000000010000040080100200000800000000008000020040080100000400801002000008000000040000000200000800000000000000020000080000200400001002000008000020000000000200400801002004000010020000080000200000801000000000010020000080000000400001 0x10000000080000200400001000004000000020040080100000400801002000008010020000080000200400000002000008000000040000000000400800000000000010000040080100000400800000000008000020000080100000400801002000008010020040080100000000001002004000000000040000000000000000002004000010020040000100000000001002004000000020040000100200000001002000008000000000080000000400801000004008000020000080000200000000002004008000000000000000000400001000000008010020040000000000000800002004008010000040080000000000001002004008010000040080000000400000000004008000000000000000200400801002004000000020040000000200400800002000000000020040080100000000000002000008010000000080100000400801000000008000020040000100200400001000004008010020040000100000000801000000000010000000000100000400000000004000000000040000100000400801
    0x8000000040000100200000800000000008010020040000000200000000000000008010020040080100200400801000000008000020000080100200400801002004000010000000000100000000800000004008010020040000100000000001002000008000020040080000000000000000000008010000040080000000400001002000008010000000080100000000800002000000010000000080000000000001000000008010000000080000000000800000000000000020000000100200400000002004000000000000000100000000000000004008000000040080000000400001000000008000000040000000000400000002000008010000040080000000000001000004000000000040000100000000000002000008010000000000000200400000000004008000020000080100000400001002004008000020040000100200400001002004000000000040000100000400801002000000010020000000000200400801000004000010000000080000000000800000004008010000040000100000400801 0x100200000801002004008010020040080000000400801002000008010020040080000000400000002004000010000040000000000400000002004008000000000000100200400800002000000010020040080100200400800002000008010020000000000200000800000000008000000000080100200400001000004000010000000000000000400800000004008000020040000100000000001002000000000020040000100200000001002000008010000040000000000400001002000008000020000000100200400801002000008010000000080100000000001000004008000000040080000000400801000000000010020040080000000000001002004000000000040080000000000800002004000000020000080000200000001000000008010020000080100000400801000000008000000040080100200400000000004000010000040000100200400800000004000010020040000100000400000000004000010020040000100000400800000004008000000040080100000000001
    (by decide) (by decide) (by rfl)

private lemma h_286 : ¬ ∃ cv : Fin 286 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 286, cv j ≠ 0 → t + j.val < 2 * 286 - 1) →
      ∑ j : Fin 286, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 286 1
    0x8010020000000100000000800000004008000020000000100200400001002004000000020040000000000400801000000000000000040080100000400801002000008010020000000100000400801002000008000020040080100000000801000000000010000040080000200000000002004000000000040000100000000000002004000010020000080100200400801002004008010020000080000200000800002000008000000040080100200000001000004000010020040000000200000000002000008000020000000000200000800000000000000020000080000200400800000000000000000000000000000000800002004008000020040000000000400000000004000010000040000100200000000002000000010020040080100200000000000000008010000040000100200000800002000008000000040000000200000001002004000010000000000000200400000002004000000020000000100000000000002004008000000040080100000400000000004000000000000000100200400001 0x8000000040000000000000001000004008000000000000000200000000002004000000020000080100200400001002000000010020040000000200000000002004000000020040080100000000800002004000000020000000100000000001002004000000000040080000200000001002000008000020000080100200400000002004008000020000080000000400001002004008010000040080000000000800002004000000020000000100000400801000004008000000000000100000400000000004008000020000000100000400001002004000000020000080100000400000002000000000020000080000000400000002004008010000000080000200000001000000000000000040080100200400001000004000010000000080100000400000000000008000000040000100000400800000004000000000000000100000000800000000000000020040080000000400000002000008000000040080100000000800000004008010020040080100200400800002004008000020040000100200400801
    0x4000000020000080100000400000000004008010020000000100000000000000004008010020040080100200400800000004000010000040080100200400801002000008000000000080000000400000002004008010020000080000000000801000004000010020040000000000000000000004008000020040000000200000801000004008000000040080000000400001000000008000000040000000000000800000004008000000040000000000400000000000000010000000080100200000001002000000000000000080000000000000002004000000020040000000200000800000004000000020000000000200000001000004008000020040000000000000800002000000000020000080000000000001000004008000000000000100200000000002004000010000040080000200000801002004000010020000080100200000801002000000000020000080000200400801000000008010000000000100200400800002000008000000040000000000400000002004008000020000080000200400800 0x80100000400801002004008010020040000000200400801000004008010020040000000200000001002000008000020000000000200000001002004000000000000080100200400001000000008010020040080100200400001000004008010000000000100000400000000004000000000040080100200000800002000008000000000000000200400000002004000010020000080000000000801000000000010020000080100000000801000004008000020000000000200000801000004000010000000080100200400801000004008000000040080000000000800002004000000020040000000200400800000000008010020040000000000000801002000000000020040000000000400001002000000010000040000100000000800000004008010000040080000200400800000004000000020040080100200000000002000008000020000080100200400000002000008010020000080000200000000002000008010020000080000200400000002004000000020040080000000000800
    (by decide) (by decide) (by rfl)

private lemma h_287 : ¬ ∃ cv : Fin 287 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 287, cv j ≠ 0 → t + j.val < 2 * 287 - 1) →
      ∑ j : Fin 287, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 287 1
    0x800002004000000000000080100000400800000000008000020000080100000400801000004000010020040080000000400801000004008000020000000100200400000000000000000020000080100000400800000004008000000040080100200000001000000008000000000080100200000800000000000000020000080000000400001000000008000020000080100200400001002000000000020040000000200400801002004008010000040080000000000000000004008010020000080100200400800002004000010000000080100200000000000004000000020000000000200400800000004000010020000000000200400800000004008010000040000000200000000002004000000000000000100000000000002000000000020000000000000400000000000008010000040080000000000001002004008010020000080100200000800000004008000020000080000200400801002000000000020040000100200000000000000008000020000000000200000001 0x4008000020040080100000400000000004000010020040000100000400800000000008000000000000000200400801000000000000020040000100000000000002000000010000000080000200000800000004008000000040000000200400801000000008010020000080000200400800002000008010020000080100200400801002000000010020040080000000000800002004000000000000000000000400000000004000000000000000000200000800002004000000020000080100000400801002004008000020000000000000000001000000008010020000080100200400801000004000010000000080000000000801000000008000020000080100200000000002000000000000040000000000000800000004008000000000000000200400800000000000010020000000100000400000002000000000020040000000200400800002000008010020000000100000000001000004000010000000080100200400800000000008010020000080000200400801002004008010020000000000000000801
    0x2004008000000040000000200400800002004008000000000080000200400001000004000000020040000000000400001002004008010020040080100000400801000004000010020040080100200000800002000008000000000000100000400800002004008010000000080000200000000000004008010000000000000200400001000004008010000000000100000000000002000000010000040080000200400000000000000000020000080100000400001000004008000020000000000000000800000000008000020040080000200000801000004000010020040080100000000000002004000010020000000100200000001000004000010020000000000000000801002004000000020000080100200000801000000008010020040000100000000001000004000000020040080000000400800002004000000020000000000000400001000004000000020040080100200400001002000000010020000080100000000801000000000000020000080100200000001000004008010020040080000200400801 0x8000000000000100200000001000004008000000040000100200000001000004000000020040080000000400801000004008000000040000100000000800002000000000020000080100000400001002000000000020000000100000400800000004000010000040000100000400001000004008000000000080100000000801000000000000020000080100000000000002000000010020000000000000400801002004008000000040000000000000800002004000010020000000000200000001002000000010020040000100000400000000004008000000000000100000000801002004000010020040080100000400800002000008010000040080000200400001002000000010000000080100000000801002004008000020040000000000000800002000008010020040080000000400000002000000010000000000100200000801002004008010000000080000000000001000004008000020000000000200000801002000008010000000000000200000801002000008010020040080100200000001
    (by decide) (by decide) (by rfl)

private lemma h_288 : ¬ ∃ cv : Fin 288 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 288, cv j ≠ 0 → t + j.val < 2 * 288 - 1) →
      ∑ j : Fin 288, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 288 1
    0x400001002000000000000040080000200400000000004000010000040080000200400800002000008010020040000000200400800002004000010000000080100200000000000000000010000040080000200400000002004000000020040080100000000800000004000000000040080100000400000000000000010000040000000200000800000004000010000040080100200000801000000000010020000000100200400801002004008000020040000000000000000002004008010000040080100200400001002000008000000040080100000000000002000000010000000000100200400000002000008010000000000100200400000002004008000020000000100000000001002000000000000000080000000000001000000000010000000000000200000000000004008000020040000000000000801002004008010000040080100000400000002004000010000040000100200400801000000000010020000080100000000000000004000010000000000100000000800 0x2004000010020040080000200000000002000008010020000080000200400000000004000000000000000100200400800000000000010020000080000000000001000000008000000040000100000400000002004000000020000000100200400800000004008010000040000100200400001000004008010000040080100200400801000000008010020040000000000400001002000000000000000000000200000000002000000000000000000100000400001002000000010000040080000200400801002004000010000000000000000000800000004008010000040080100200400800002000008000000040000000000400800000004000010000040080100000000001000000000000020000000000000400000002004000000000000000100200400000000000008010000000080000200000001000000000010020000000100200400001000004008010000000080000000000800002000008000000040080100200400000000004008010000040000100200400801002004008010000000000000000400800
    0x1002004000000020000000100200400801000000000000000040080000200400000002000008010000000080100200400000002000008000000000000000200000001002004000010000040080000200000001000004000000020000000100200000801002000000000000000080000200000001002004000000000000080000000000000002004008000020000000000000400000000000000000000040080000000400001002000000010020000080000000400001000000008000000040080000000400000000000008000000040080000200000000000004008000020040000100200000001002004008010020000080100200400000002004008000020000000000200000001002004008000000000080100200400800002000008010020000080100000000800000000000010000040000000200000001002000008000000040080000200000801000004008000000040000000000000001000004000010020040000000200000001002000000010020000080000200000800002004000010000040000100000400801 0x8000020040000000000400800002000000010000040080000000400000002000008010020040000000000000001002004000000000040080100000400001002000000000000040000000000000001000004008010000040080000000000801002000000010000000000000000400000000004008010020040000100200000001002000000000020000000000000000801002004008010000000000000200000801002000000000020000000000200400801000004008010020000080000000400000002004000010000000080000200000001002004008010020000000100200000000002004008000020040000000200400800000004000000000040080000000000801002000008000000000080000000400001002000008010020000000000200000801000004008000000040000100200400001002000008000020040080100200000001000004000010020040000100000000801002000000000000000080000200000001000004000010020000080100200000000002000000000000040080100000000001
    (by decide) (by decide) (by rfl)

private lemma h_289 : ¬ ∃ cv : Fin 289 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 289, cv j ≠ 0 → t + j.val < 2 * 289 - 1) →
      ∑ j : Fin 289, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 289 1
    0x4000000100080030000003000c0000008002001000100000040000001000c00400100000000003000800400080020004004000c0020010001000800200040040008003000000400000040010004000400100000030000004000c0000000000000c00200040010000003000400100040020010003000c0040008003000c004001000300000040000001000400300040000000004000c004001000100000030000004000000400080040004001000c0040008000000400300000020004001000800300080010000002000c001000c0030000001000000400000040000002000c002000c00100100020004003000c00300080030008004001000400100010004000000c001000c0010010002000800000080020008001000000400040020008003000400300100020008002000c0040008000000400000100010008000000800100100020008003000000300100010010003001000000100000000004001000000100000010002001000100040000000003000c00100040020008003000800400080010008001001000400000020010003000c0040000003000c00400000000010002000400300040020004000000800100100010004002000c0040008001000c00000080030008001000000300000010000004001000100100040008000000c0040008002000c000000c0040004002000800100000020008003 0x30000002000c002000000400100000008000001000400040000000004000c0000008003000400000080040004001000c00200100030004002000400200040040000000000c00000080000004001000c0010000002000000200080020008001000400100000030008001000400000100010008002000400100040040008004000c0000008001000400300080010010003001000100000030004003000c0010000000000000100080010000003001000100040020010002000400200100040008001000c00400040000008003000c0030008002000c0020010002001000200080000000000000c001000c0000010000000c0030008003001000100040000004004000400100000040000003000c001001000000040040008001000c0020008002000800100040040000004000800200000000010000000000000040030000000000c003000400300000000004004000800400100030004004000000000000040004001000c0030004004000c00000100000010003000400300100000004001001000000040020008003000400100040000010004000800200040020004002000800400000000008001000800300000010008001000c0040004003000c00000000010004000000c0040000004000000100100040010001000c0000000000000c0000004004000c00400040020010004000800100000040000003
    0xc000000c003000400200000040008001001000300100020010004000000200100010000004000400300040020004002000400100100010008001000c001000c00100100030004002000c0020010004000c0010000001000c00000080040004003000000200080030004001001000100040000000001001000100100010010003000c00000040030010000000c003000c0000010002000c0020008000000c0010004004000400100100020008001000000000080010000000001000200040020004004000000400080030000004001000300080000000002000c004000c003000c001000c002000c003000c0020000001000c0010008004000c002000c004000c0010004001000400100040030008001000000400100010000003001000100080040008003000400400100010008000000c0020008002000400400080030008000000000200100000004003000800200040010004003000800300040040010000000c0000010002000c0010010002000c002000000200040000010002000c00400000020004002000400200100020010001000800300000020008004000400300000000010004000c002000c0020004004001000100080030008001000800300000040000000000800400000000010003000000300080000010002000000200080000008003000000200000000004002001000400080010000002 0x2000000100000000004004000c004000c002001000400000000010003000800200080000000004000c001000c0040010000000800000080040008002000800200000000000000000c0010010003001000000040000000003000c0000000001001000300040040008000000c0020000004000c0020008004000c0020000004000800400100020000001000c0010008001000c0000004002000400000100030008003000000000000040008004000000400080020000003000c0040004001000c00000040020004001000c000000c00300100010008004000c003000000300080000004000000c004000c0040008004000c0040000003000c00000080000000000000000300100020000000000c00200080040008003000800000000010000002001000100080000000002000c001000c00200000000004003000c002000c00200040040004001000c003001000300040040004001000800200000020000000000400200040040000004000c0010008000000c0030000004000c00000040040004002001000000040030000000000c000000c004001000200040040010001000400300040040010004000c00000080020000003000400100000030000000000c0020010001000000100080020004002000c0040010001001000000000000004003000800100040000004001001000300000010008002
    (by decide) (by decide) (by rfl)

private lemma h_290 : ¬ ∃ cv : Fin 290 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 290, cv j ≠ 0 → t + j.val < 2 * 290 - 1) →
      ∑ j : Fin 290, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 290 1
    0x1001000000400200080000040010010000004000000800000200100100040000010000008004000001000000400200100080000020008000002001001000400200200080040020020008008002002000000000200200100040020010008000002001000800400200000000000040000000004002000000800800000000080080040000008008000002001000000200000100080000020010000004000001000400400000000000000020010000000001001000000200200080040040010008004002000000800000200000100080000020010004000001000800800000100100000040010008008000002000800800400200000040000020000008000001001000800200200000040000000008000002000001000400400100000040000020000004002001000800800000000100000000000000008000000001000000200200100080040000008008004000000000800200200000040000010010008004002000000000200100000040000010010004004002001000800400200000040040010008008000000000000400200200100040040020010004004001001000400000200100000040010008008002000000000400000000100040020000008008004001000800000000200080080000000010004004001 0x2002001000000200100000000000020008000002002000000800200100080080040010010008000002000000800000000080040020010008004000001000800800200100100000000000000008002000000800800200000000080040010010008004002000800800400000000080040010010000002000001000400400000000080020010008004000000001000400400200100040040000010004004002000000800000100100080000010010004004000000800000200100100040040010008004000002000000000400200100000000020008004000001000800400400000100080040020010008000000000800800400000080000000010000000004000000800800400200100080020010000008004002000000400200000100080000020008008002002000800000200100080080040020008000000001000000400400200100040040010008000000001000800000400200100000000010008004004001000000000400000080000040000010000000000000800000400100080040020020000000000001000000400400000000080040010000004000002000800400200000100040020000000000002000000000400000200000080020020000008000000001000400400000100000000020008000000001
    0x8004001000800400200100000080040010000008004002000000000400000000000020010000000002000000800000400000080040000000010000002002000800400400200100000040010000000002000000800800400100100080020020000008004002000800000200200000040020000000008002000000800400000200080040040010010000000001000800000400100100040000010000004002001000800400400000100000040010008008004001001000000400200080040020010010000004000000800400400100100000040020000008000002001000800200100080000000000000004000000000800400400000080000020010000000002001000800400200000080000020020008004000000000000400200000100000000010010008004002000800400400100000080040020010008004002001000400400100080080040010000004000001000000400400000100000040010008004002000000000800400000000080040020010004004001000000800400100100040000020010004002000000800400400000100000020010010008000002000000000400000100040000000000000000001001000800000200080000020020000004004001000800400200100000040040000010008002002 0x1001000800400200100040000020000008000001000800800000100080000020020010008004001000800400400100100040020010000004000002000800800000000080000020010000004004001000800400400000000080000010010000004001001000400400000080040000020000000000001000800000200000000080040010008000000002000800400200100100040020020000000004002001000400000000100080020010008004002002000800800000100100000040020010004002001000800800400200000080020020000008000001000000000200000080080040000000000004000001000400000100000000040020008004002000001000400000100080000000000010008000000000800800200000000040040000008008000001000000800200200000080020010010008002002000800800000000000000040020010004002002000000400400200100000000000008004002002001000000400000080000040020010004004002000000800400200100040020000000008002000000800800400200000080000020010004004002000800000400200000080020000010008000001001000400000200080000000020008008000002000800000400000000000040020000000000002
    (by decide) (by decide) (by rfl)

private lemma h_291 : ¬ ∃ cv : Fin 291 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 291, cv j ≠ 0 → t + j.val < 2 * 291 - 1) →
      ∑ j : Fin 291, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 291 2
    0x4004001001000400200000000000040010000000002002000000400400200080000000020010008004002001000800000200080080040010008004000000000000000000200100040000000010004002000001000800000100100080000020000008004002000000400400100000040040000008008004001000800800000200080040020000000000004001001000400200100000080040010000004004001000000400200000080000000010010004004001000800400000200000040000000010004002001001000000200100000000000000008004002002000000400000100100080020010010008004001000800400000000000000020020010000000001000800000200000000000040020010000000002000800400000000100000040020010008004002000800800200100000040020010000004002000000800000000100080000020000010004000002001000000000000100000040010008004002000000000800400000080040040000010004000001001000000000200100040020020000008004000000000000000200100080020010010000002000000800000000200080040020010010004000002001000400000000000040040020010004004000001000800200000100080020020010000000001 0x4004001000800800400100080080040020000008004002000800800200000080080000000000004000002000800800200000100000000000008008002002000800800200200100000040020010000002000000800000200000100000020010000008000000000000400200000080040020000000004000001000000800400000100080040000000000000000000000400200100100040040000008008000001000000800200200000040000010000004004002001000800200100100080040020010008002002001000000000000000040020020008004002000000800800400200080000000020010000002001000000400000000000000040010010004004001000000400400100080040020000000000004000000000800400200100080000010008008004000000000800000200100000020000008004000001000000000400200080080040020008008000002000000400000000080000020010000004000001000800800200100100080020000008008002002000000000400200100000020000000004000000000000000200100100000020010010008000002000000400200000080080040000008008000002001000800400100080040040010008004000000000000800200200000000000020000000002001
    0x8004004002001000800400000080040040000008004002000000000400000000000080040000000008000002000000400000200100000000010000008002002001000400200100000040040000000008000002000800400400100080080020000008004002002000000800200000100080000000008008000002001000000200200100040040010000000004002000000400400100100000040000010008004002001000400000100000040040020008004004001000000400200200100080040010000004000002001000400400100000040020000008000002001000800800400200000000000000010000000002001000400000200000080040000000008004002001000800000200000080020020010000000000001000800000100000000040010008004002002001000400400000080040020010008004002001001000400400200080040040000010000004000001000400000100000040040020010008000000000800400000000080040020010010004004000000800400400100100000020010010008000002001000400000100000080040010008000002000000000400000100100000000000000000004001000800000200200000080020000010004004002001000800400000100040000010008008002000 0x4001000800400200100100000020000008000004002000800000400200000080020010008004004002001000400400100100080040000010000002002000800000000200000080040000010004004002001000400000000080000040010000004004001001000400000200100000020000000000004002000000800000000080040040020000000002002001000800400100100080020000000004002001001000000000100080080040020010008002002000800000400100000040020010010008004002000800400200000080080020000008000004000000000800000200080040000000000004000001001000000400000000040020020010008000001001000000400200000000000010008000000002000800800000000100040000020008000004000000800800200000080080040010008008002002000800000000000000040020010010008002000001000400200100000000000020010008002001000000400000200000040020010010004002000000800400200100100080000000008008000002000800400200000080000020010010004002002000000400200000080080000010008000004001001000000200200000000020020008000002002000000400000000000040020000000000002000
    (by decide) (by decide) (by rfl)

private lemma h_292 : ¬ ∃ cv : Fin 292 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 292, cv j ≠ 0 → t + j.val < 2 * 292 - 1) →
      ∑ j : Fin 292, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 292 1
    0x800000004000010020040080100000400801002004008000020040000000000400000000004000000000000000100200400001002004008000020000080000000400000000000008010000040080100000000800002000000000020040000100000400001000000008000000040000000200000000002004008010020000080100200400000000004000000020040080100000400801002000000000020000000100000000800000000000010020000080100000000001002000000010020040080000000000800000000000000020040080000000400000000000008000020040080100000000800002000008000000000080000200000801002004008010000040080100000000001002000000000020040080000200000001000004008000020000080000000400000000000000000000040000000000400000002000000010020040000000000400800002004000000000000000100000000801002004000000000040000000200000800000000008010000000080000200000800002000000010020040080000200400801 0x200400000002004008010020040080100200000001002004000010020000000100200400001000000000010020000000000000000001002004000000000040080000200400801002000008010000040080100000000800000004000010020040080000000000001000004008010000000080100200400000000004008000000000000100200000000000000000010020000000100000000800002000000010020000000000200400001000000000000020040080100000400800000004000010020000080000000000000000000000000000040000100200000801002004008000020040000000000000000002000000010020040080100200400001000004000000000000080000000400801000004008010020000080000200400801002000000010000040080100200000800002004000010000000000000200400000000004000000000040080100200000801000004000010000000080100200000001000000000010000000080100200000000000000008000020040000100000400800002000000010020040080100200000001
    0x100200400800002004000000000040000100200400801002004008000020040000000200000800000000000010000000080100200400000000000008000020040000100000400000000004008000000040080000000400801000004008010020000080000000000001002004008010020040080100000000000002000008000020040080100000000801002000000000000000000100000000800002000000010000040080100200000800000000008000000000000100200400001000000008010020000080000200400801000000000010020000080100200000000002000000000000040080000000400000000000000000000000080000200400800000004008000000000080000000000001000000008000000000000100200000800002004008010020000000100000400000000004000000000040000100200000000000000008010000040000000200400801002004008010000040000000200000801000004000010000000080000000000800000000008000020000000000000000800002004000010020000080100200400801 0x801002004000010000000000100200000801000000000010000000000100000000800002004000000000040080100200400000000000000010000000080000000400001002000008000000000080000200000001002000008000000000080100200400801000000008000020000080000200400000002004000000000040080100000000801000004000010020040080100000400001002000000010020000080100200400001002000000010000040000100200000000002000000010000000000100000000000000000008000020040080000000000801000000000000020000080000000400000000000000010000040080100200400000000004000010000000000000200400001002004000010020000080100200000000000000000000000000000000200400801002000008000000040000000000400801000000008000000000080100200000001002000008000000000080000200000801000004000000000040080000200000800002004000000020000080000000000001002004008000020000000000200000001
    (by decide) (by decide) (by rfl)

private lemma h_293 : ¬ ∃ cv : Fin 293 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 293, cv j ≠ 0 → t + j.val < 2 * 293 - 1) →
      ∑ j : Fin 293, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 293 1
    0x100200000800000004008010020000080100000000000000000008010000040000000000000800002000000010000000000000000400801002004008010020000000100200400000000000000000020000000000000000800000004008000000000000000200000801002000008010000040080000000000001000004000010020000000000200000801000000000010020040080100200400001002000000000000040000100200400800000000000010000040080100200400800000000000000000040080000200000801000000000000000040080100000000000002004000010020000000000000000001000004000000000040080100200000001002000000000020040000000000000800000000008010020040000000200000000000000008000020040000100200400000000004000000020040000100000000001000000000000020040000000000000800000004008010000040080000200400000002004000010020000080100000400800000004000000020040000100000400801002004008000000040080000000000001 0x100200000800000000008000020040080000200000000002000008000000000080000200000000002004008010000040080100200400801002000000010020040080100200000800002004000000020040000000200400001000000000010020040080100200400001002004000000020040000100000400000000000000000000040000000000000801000004008000020040000100000000000002000008000020000080000000400801002000000000020000080100000400000000000008000000040000100000000000000000008000000040000100000400000002004000010000000080000000400001000000008000020000000000000400800002004000010000040000000000000801000000008000020040080000000400801000000008000020040080100200000800000000000000000040000100200400801002000008000020040000000200400801000000000000000040000100200000001000004008000000000000100200000800002000000010000000000000200400000002004000010000040080100200000801
    0x80100200400001002000000000020000080100200400801002004000010020000000100000400000000000008000000040080100200000000000004000010020000080000200000000002004000000020040000000200400800002004008010000040000000000000801002004008010020040080000000000001000004000010020040080000000400801000000000000000000080000000400001000000008000020040080100000400000000004000000000000080100200000800000004008010000040000100200400800000000008010000040080100000000001000000000000020040000000200000000000000000000000040000100200400000002004000000000040000000000000800000004000000000000080100000400001002004008010000000080000200000000002000000000020000080100000000000000004008000020000000100200400801002004008000020000000100000400800002000008000000040000000000400000000004000010000000000000000400001002000008010000040080100200400800 0x400801002000008000000000080100000400800000000008000000000080000000400001002000000000020040080100200000000000000008000000040000000200000801000004000000000040000100000000801000004000000000040080100200400800000004000010000040000100200000001002000000000020040080000000400800002000008010020040080000200000801000000008010000040080100200000801000000008000020000080100000000001000000008000000000080000000000000000004000010020040000000000400800000000000010000040000000200000000000000008000020040080100200000000002000008000000000000100200000801002000008010000040080100000000000000000000000000000000100200400801000004000000020000000000200400800000004000000000040080100000000801000004000000000040000100000400800002000000000020040000100000400001002000000010000040000000000000801002004000010000000000100000000800
    (by decide) (by decide) (by rfl)

private lemma h_294 : ¬ ∃ cv : Fin 294 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 294, cv j ≠ 0 → t + j.val < 2 * 294 - 1) →
      ∑ j : Fin 294, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 294 1
    0x100000000801000000000000000040080000200400801002000000000000040000100000000801002000000010000040080100000000000000004000010000000000000200400000002004000010000040000000200000000000004000010000040000100200400801000000008000000040000000000000800002000008010000040080100200000800000000008000000000080000000000801002000008000000000000100000400800000004008010020000080100200000000000004008010020040080000000000801000000008010020040080000000000000000004008000000040000000200000801002004000000020040000100000400800000004000010000000000000000400000000000000000000040080000200400001002000000000000040000000200400000000004000010020040000000000000801000004008010020040000100200000001000004008010000000080000000000801002004000000020000000100200400800002000000000000040080100200400001002000000010020040000100200400001 0x80000200000001002004000010000000000000200400801002004000000000040000100200400000002000000010000040080100200000000002000000000000040000000000400000000000000010000000000000000400000000004008000000040080100200000000000000000000000000080000000400001002000000000000000080000000000801000000000000020000000100200000800002004000000020000000100000000801002000008010000040080000200400001000004000000020040000100000000000000000008010000000080100200000801000004008000000000080000000400801000004000010000040080100000000801002004000010020040000100200400800002004000000000040000100200000001000004008010000000000100000000001000004000000000040080000200400800002000008010000000080000000000800000004000000020000080100200400001000000008000020040080100200000800000000008000000040000100000400800002000008000020000000100200400801
    0x40000100200400000002004008000000040080100000000000000004000010020040080100200400800002004008010020000000000200400801000000000010000040080000000400001000004000010020040000100000000001000004008010020040000000200400801002000008010000040000000000000800002000008010020000080000000000800000000000010020000000100000000800002004008010000040000000000000800002004000010000000080100000000000002000000010020000000000200000001000004000010020040080000000000801002004000000020040000100200000001000004000000020000000100200400000002004000000000000000000000400000002004008010020000000100000400800000000008010020000080000000400001002004000010000000000000000000001002000008010000040080000000000800000004000000020040000100000400801000000008010000040080100200000800002000008010020040000100200000001000000008010020040080000000000801 0x100000000800002004000000020000080100000000800002004000000000040000000000400800000004008000000040080100000400801002004008010000000080000000400801000000000000000000080100200000000002004000010000040080100200400801000000008010000000080100200400800002000000010000040080000200000000002000008000020040080000200400001002004008010000000080000200000800002004008010000040080000000400801000004000000000000080100000000000002004000000000000000100200400800002004008000020040080100200400001000004000010020000000000200400801000000008010000040080000200400801002004008010000040080100000400801000000008000020040000100200000801002004000010020040000000200400001000004008000000040000100200000800002004000000020000080000000000800002004008010000040080000000400000000000008000020040000000200000000002000008000000040000000200400001
    (by decide) (by decide) (by rfl)

private lemma h_295 : ¬ ∃ cv : Fin 295 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 295, cv j ≠ 0 → t + j.val < 2 * 295 - 1) →
      ∑ j : Fin 295, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 295 4
    0x30000004000c00000000020000002000c003000000400040030010002000c000000400400080010004004000400300000030008003000800400040020004002000c001000800000080010000004000c000001000200080040000000001000200000000010004000c00300000010000000000800300040020000000000c0000004001000000300100030000001001000200000040004001000400100040040004002000400200000020000004001000000080040008002000c003000c0030010003000c003000c00100000010010004000c001000c002000c004000c00200040020010000000800200000040010000000c000000800400000020010001000c0030000001001000000040020000004000c0020010003000c004000c001000800100080030010003000800000080030010002000000400100020008004000800200040030000004000c003000000300000010004002000c0020008004001000300000020000002000c00200080040008002000c00000080010004000000400400000030004000000c0010010001000c00300040000004002000c00100040010000004000c004000000000040030004004000400400100000010000000400200100020008004000c0010000001000c00400100010008003001000300000040010002001000100100000010000000400000000000000004000c00400080040010001000c004 0x2001000100040020004003000c000000c00200080000008004001000000080030004003000800300080010010003000000200040020004003000400200040020010000000c00200000000008003001000300080020004003000c001001000300100040008003000c001000c00300080040000001000000300040030004001000c00100080030000003000800000100000004000000800000000040010003001000400040040008002000c003000c003000c003000000200040030000003000c001000c0000010003000c00400040020008002000c0000000001000000100100030000002000400400080010000000000800100040010008003000c002001000200000000004002000c00200000040008004001000100040020000003000c002000000400040020004003000c00200080040004000001000200080010000003000c00000100030008004000800400040030010004000c00100080020010000000c0010008004000400000040040004004000800000000020000003000800400100030004004001000100100000008000000400400000000000003000400200040010010004000c0030000000001000300000020010004000400100100040010004000c003000c00200080010004004000c0000000002000000100100030000001000c000000c00000080040010003001000300100020008000000000000100040008004
    0xc004000800100100040004000000000100080000008002000c00000000020010002000c00100080030010001000000000040000004003000000300040000004000000c00300080010004002000c00300000010010000000800300080010000003000c003001000400040010000004000400100080030010004000c0000008003000000400100040004004000c0000004000000400200100010010003000800200080020000000000c0020000002001000000000020010003000000300080020000000000000100040030008002000800000000040004003000400100040000008003000800200000040000002000c00300000010000002000c001000c00400100030004001000000400080010000001000800400100000004002000400200100010010001000c002000c004000c000000800100000040010000000c0000004004000800200000010008002000c00400100020004001001000000080010000001000c00100040000000004000c000000000400040010010001000000400040030000001000c00200080040004002000c0030000003001000200000000010000000c00000100020000003000c000000c0030010003000c00200100040010000000800100080010010004000800300100030010001000000000100010010003000c0020010000000c001000400200080020010000001000300100040000004000c0030000000 0x4004000000300040000010004000c0030008003000400400100030008000000400400040020000003000c001000c003000c00400040030010001000c00400000040010003000c003000000200000000000001000c0040010002000400300000020000004000c0030008001000c002000800400080010000002000800300100030000003000c003000c0010010002000000200080030000002000000000080030000002000400200080020004001000c00200080030008003000c000001000200000020004001000c00000100040004002000400000100040008001000000300000040010002000c0040010000000000000100020010001000400300080000000000000c0040010004000c0040008001001000200000030004004000c004000c0020008001000c000001000300000040000004000000400040020010000000c00400100020008003000800400100010004004001000000080040004002000000100100010000004001000300040010000002000c0000004002000c00400100000000004000c002000000400040020000001000400100080020010004001000400080020008002000c0040010004000c00100040020008000000800200080020008003000000400080020004000001000200040040004000001000400040020004003001000100040030000000000c00400080040000000000800200040030000000
    (by decide) (by decide) (by rfl)

private lemma h_296 : ¬ ∃ cv : Fin 296 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 296, cv j ≠ 0 → t + j.val < 2 * 296 - 1) →
      ∑ j : Fin 296, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 296 2
    0x80000040020000000000000000000400000200100080020000010008004001001000400400100000040000010010004004000000800000200200100000040010008004002002000800000000000100040040010000004004001000000000200100080040040010000004000001000800400000200100000020000010004002000000000000000100000040020020010000002000000000800400000000080000010000004000002000800800400100000080020020008000000002000000800400100000040020020008004002002000800800000200000080000000010000000000001000800200100100040000000008000002002000800800400200100000000000008008004000001000000200000100000000010010000004001000800400200000100040000000010000002000000800400200000080080040020008008000002000800000200100000000000020008008000001001000800400200100080020000010004000000000000800200000100080040010010004000000000000000000200080040040000000008002002000800400400200000040020000010008000000000800000200100080080040020008008000001000000400000000080000000010008008000001000000000400100100040000000008004000001 0x100040000020000004000000000800000200000100080000010000004000001000800400200200080000020000000008000000000800800400000100080040020008004004000001000400400100000000000010010008000000000800800400200100080040010008008002000000800400400100000040020020010008000002001000800200200100000020010010004002002001000000000200080000020000010004004002001000400000200080080020020008000000001001000800000200100000020010000004002001001000000400100080080040020008000000000001000400000200080000020000000000000002000800400200100080040020020008008000002001000800000100080040000010010000004001000800000200000100080020000008000002001000800400400100100000040000010004000000000000800000100080040020020000000000000001000800000100100000000010000008000001000000800400000080080000010000004000001001000400400000080040000000010000000000001000000000100080080020000000000004001000000000200100000040020020008004002001001000800200200000000020000008000002001000800000200100100040020020000004002001
    0x200100040040000010000002000001000400000100000080000010008000002002000000800000000000080000020008008000001001000400200200100000040010010008004000000800000200000080080040000010000002002001000400400200080080000020000008002000001000000200100080040000000008000000001000800800000100000040020020000000000002000800400400000100040040000000000000001001000800200200000000000020000000004001000000400000000100080040020000000004001000000800000200000000000000000004004000000800800400200080080000000000004004000000800400000100000000020010010004002001000800800200000100080000010000004000000000000000400100080040000000008008004000000000800000000000080000020010008002002000000800000200000000020010008008004000001000000200000100040020000010000004001001000000000000100000020020000000004001001000400000200000000000000010000004000000000000200000080040000010010004004001001000400200100080000000020010004004000000800800200000080000040000008000004002001000800200000000040000000008000000000 0x40000010000000002000000800000400100100040000010010008000001000800000200200100040040010008008002002000800000000100000000000000010004000001000000000000000080000020020010004000000000000000400100000040020010010000004002000000000200100000040040000010000004001001000000000200000080020010008004000002001000400200200100000020010008000002000000000400400100100080040010010000002001000000400200000000000000000008004000002000800800200000100080020010008004000001000800400000000080080040020008004002000001000800200000100080000000008004004002000800400000000000000020010008000004000000800800000200080080040010008008004002000000000400000080000040020008000000002000800000200000000000040010008008000000000000400200200100080000000000004000001000000400200200100000040000008008004000000000800000000080000040020010008000000000800400400200000040000000008008002000000800400200100000080020010010004000002000800000400100080000040000010000004001000800800000000100080000010008000000000
    (by decide) (by decide) (by rfl)

private lemma h_297 : ¬ ∃ cv : Fin 297 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 297, cv j ≠ 0 → t + j.val < 2 * 297 - 1) →
      ∑ j : Fin 297, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 297 1
    0x20000000100200000000000000008010000040080100200400000000000008000020000000100200400000002000008010020000000000000000800002000000000000040080000000400800002000008000000040000000000000800002000008000020040080100200000001000000008000000000000100000400001002000008010020040000100000000001000000000010000000000100200400001000000000000020000080100000000801002004000010020040000000000000801002004008010000000000100200000001002004008010000000000000000000801000000008000000040000100200400800000004008000020000080100000000800002000000000000000080000000000000000000008010000040080000200400000000000008000000040080000000000800002004008000000000000100200000801002004008000020040000000200000801002000000010000000000100200400800000004000000020040080100000400000000000008010020040080000200400000002004008000020040080000200000000 0x10000040000000200400800002000000000000040080100200400800000000008000020040080000000400000002000008010020040000000000400000000000008000000000080000000000000002000000000000000080000000000801000000008010020040000000000000000000000000010000000080000200400000000000000010000000000100200000000000004000000020040000100000400800000004000000020000000100200400001002000008010000040080000200000800000004008000020000000000000000001002000000010020040000100200000801000000000010000000080100200000800002000008010020000000100200400800002004008000020040080100000400800000000008000020040000000200000801002000000000020000000000200000800000000008010000040080100000400001002000000010000000000100000000800000004000010020040080000200000001000004008010020040000100000000001000000008000020000080100000400001000004000000020040080100200000000
    0x8000020000080100200000000000000008000000040000100000000801000004008000020040080000200000800000000000000020040000000200000001002000008000000000000100000400001000004008000020040080000000000800002004008000000040000100200400800000000000010000040000100200400001002000008010020000000000000000800000004008000000000080100200000800002000000000000040000100200000001000000000000020040000100200400001000004000000000000080000000400001000000008010000040080100200400801002000000010020000080000200400800002000008010000040080000200000001000000000010000000080100000000801002004000010000040080000200000800000004000000000040000100000000801002000008000020040000000000000801000000008010020000080000200400800002004000010000000000100000400001000004000010000000080100000000001000004008010000040000000000000800000000000010020000080100000000001 0x100200000000002004000000020000080000000400800002004008010000000000100200400001002004008010000000080000000400001000000000000000040080000200400000000004000000020040000100000000801000004000000000040080000000000001002000000010000040000000000400801000000008010020040080000200000800000004000010020000000100200400800000004008010020000000000200000800002004000010020040080000000000800000004008000000000000100000400800002004008010000000080000000000001002000000010000040000100000000000002004000000020040000000000400001000000000010020040000100200000800000004008000020000000000000400001002004000010020000000000200000800002000008010020000080100200400801000004000010000040080100200400001000000008010000040000100200400800000000008000000000080100000000801002004000010000040000000200000001000000008000020000000000200000801
    (by decide) (by decide) (by rfl)

private lemma h_298 : ¬ ∃ cv : Fin 298 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 298, cv j ≠ 0 → t + j.val < 2 * 298 - 1) →
      ∑ j : Fin 298, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 298 1
    0x200000040000000008004004000000800000200000100040040000000004000002000800800000000080040000000000004000000001000400000200080040000000010000004001000800400200000000040020020010008002002000000400400100080080040010008008004001001000800000200100040020000000004000000000800800000200080000000000010008002001000000000400100000000000000010004000000001000800200200100080000010010004000002000800800000200000000020020010008000001001000400000100080040040010010004000001000800400000000080000020020008008004000001000000400100080040020020008008000001000000400000000080080040020008004002002001000000000200000040040020000008002000000800800000100080080040020000008000001001000400000000000000040020008008004001001000800000000100000000010008004004000000000000200200100040000020000004004001001000400200200000000020010000004004001000000000200000000000040010008008000000001000000400000080040040020010000000001000000400000000080000020010010004004002001000400200100080040020010000000004002 0x400200080000040010010000000000001000400000100080040000010010004002002000800400400000100000020020010000004000000800800200200080040000000010008002001001000400000000100080040020008000002001001000000000000100000020010010008000001000000800000200080040000000000008004002000800800200000080080000010008008002002000000800000000080000020020008000000000000800800200000080080000010000008002001000000000400200100000020010000004004002000800400000200100000000000010008000002000000000400100080080040020000008002000001000400200100100040020000000004000000001000400000200080040020000010004004002000800000000200080000040020008000004000000000000000100100000000010010008004001000000000400200100080040010008004004000000000800400000080080040010010004000000000800800000100080040000010000000004001000800400400100000040040010008004004002000800800000100100080040010000004004000000800000200200100080020020008004004001001000400400100000040020010008008002001000800400000000080040020020010008002002
    0x400400200000080040010010008002000000800800000200100040020000000004000002000000400400100000040040010000000000002000800800000200080040040010008000000001001000800400100080080000010008004002000000000400400200000080000010010008000000000800400400200100080040000010004002000000800800200200000080040010000000000001000800800200000080040040000010008002001000800400000000080000040020008000000002000000400000200080040040020000008000000001000400400000080000000000000004004001000000400400100000000000010000000000000000000000000100100040000020010008002001000000400200000080080020000010004004002000000800200200080000040010010000000000000000800000000100080000010008000004000000800000000000100040040020000004000002000000000400100100040020020000000000001000800800200200000040000010000000000000001000400400200100040020010010000002002000800000000100080040000010008000000002000800000000100080080000020008004002000001000800400100080040020010010008002002000000000400000080000040010010000004000 0x80080000000008008004001000800800000100000080040020000008000001000800800000200000080020000008000000001000800000400100080040040020008000004001001000400200200100000020010000000000002001000400000000100080040000010004002002000800800200200100000040020010000002002000800000400200000000000020008000000001000800000000000100000020000008000002000001000000200100000080020000010004002000001000800200100000080020010008000004001000000000000100080080040000010008002002000800000000200100040000010008008004001001000400000100000080000000008008002002000000000400200080040000000008008002002000800000000100000080020020010004000002000000800200000080000000000010004000002000000800400200000080040000008000000000001000000200000080000040020000008002002001000400400000100040020000008004004002000000400400100000080040000008000004002000000800000100000080040000000000002001000800000200100100000020020008000004000001000800400200080000020000008008000002000800800000000000040040020010008004000
    (by decide) (by decide) (by rfl)

private lemma h_299 : ¬ ∃ cv : Fin 299 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 299, cv j ≠ 0 → t + j.val < 2 * 299 - 1) →
      ∑ j : Fin 299, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 299 1
    0x20040000100200000000002004008010020000080000000000801002004000000020000000100200000000002004008000020040000000000000801002000008010020000000000200400801002004008010020040080000200000000000004000010020000080100200000800002000000010000000000000200000801000004000000020040000000000400800000000008000000040000000200400800002000008000020000000100000400800000004008010020040000100000000800002000000000000040000000000000800002004008010000040080100000000801000000000000020040000100000400801000000000010020000080000000000801000000000010020000080100000000801000000000000020040000100200000800002004000010020040000100200000000000000008000020000080000200400000002000000000020000000000000000000002000000010000040080000200400000000004008000020040080000000000001002000000000020040080100000000001002000008000000000000100000000001 0x4000010000000080000000000800002004000010000040000100200400800000004000000020000000000200400801000000000000000000080100000400001002000000000020040080000200400800000004000000000040000100200400801002000008010000040080000000000001002004000010020040080100000400801000004008010020000000000200000801000004008000020040000000000400801000004000010020040080100200400000000000000000000040000000200000801002004000000000000000100000000000002000000000000040000000200400001002004000010020000080100200000800000000008000020000080100200400800002000008000000000000000000000800002004000010020000080000200000801002004008010020000080000000000800000004008000000040080000200000001000000000010000000080100000400000000004000000020040080100200000801002004000010000040080100000400801000004008010020000000100200400000000000000010000040080000200000801
    0x2000008000020040080000000000000002000000010000040000000200400001002000008010020000080000200000000000000008010000000080000000400800002000000000000040000100000400001002000008010020000000000200000801002000000010000040080100200000000000004000010000040080100000400800002004008000000000000000200000001002000000000020040080000200000800000000000010000040080000000400000000000008010000040080100000400001000000000000020000000100000400000002004000010020040080100200400800000004008000020000080100200000800002004000010020000080000000400000000004000000020040000000200400801000004000010020000080000200000001000000000010000040000000200400800002000008010000000000000200400000002004008000020000080100200000801000004000000000040000100000400001000004000000020040000000000400001002004000010000000000000200000000000004008000020040000000000400000 0x40080000000000801000000008000020000000100200000801002004000000000040080100000400801002004000000020000000100000400000000000000010020000080100000000001000000008010000040000000200400001000000000010020000000000000400800000004000010000000000100200400000002004008010020000080000200000001000004008000000040080100200000001002004008000000000080000200000801000004008010020000000000200000001002000000000000040000100200000801002004000000020000000000000400800000004000010000040000000000000801000000008010000000000100000400000000004008010000040080000200000001002000008000000000000100000400801000004008000000000080000200000800002004008000020040080100200400001000004000010020040080100000400000002004000010000040080100200000000002000000000020040000000200400801000004000010000000080000000400000002000008000000000080000200400000
    (by decide) (by decide) (by rfl)

private lemma h_300 : ¬ ∃ cv : Fin 300 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 300, cv j ≠ 0 → t + j.val < 2 * 300 - 1) →
      ∑ j : Fin 300, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 300 2
    0x1000800000100100080020010008008002000000800400000200000080040020000008004001001000000200000080080040020008004004000000800800400100080080000010000004002002001000000000100080000000010010000000001000800000000000100000020010010000002000000000400200100000000020000000000004001000800800400000100040000000000008002000001000000000000100040020020008000000002001000400200100080080000010000008004001001000000000100080000040020010004004000001000400000000000080020020010004004001000800800200100000080020010008004000002000000400200200000000000020008000000000000000000400100100040000000000004004001000000000000000100080000010008000000002000800400000100100080000020010008004001000000400000100000040020010000000004001000800000000000080040020010000000002002000000400400000100080020010010008002000000800400200000080080020010010004002000001000400000200000040020020000008004001000000800000200080040000000008004002001001000800200000100080040000010000000000001000800200000080080020020008004002002 0x800000000200000040020020000004000000000800000400100000040000020000000002001000800000200200100040020000000008000001001000800200100080080040020000000004000001000000400100100040040000000000002001000800000200000100040000020000000004001000000800400000100080020020000004002000001000400200200000040020020010004004002001000800400200000040040020008008004000001000800400200080000020000000004004002001000800200100100080020020010008004002001000800400000000040020010010008000001000800400000100000080000020010004002002000800400400200000080020010010000004001000000000400100000080040000010000002002000800400000000000080020010008008000000000800400400200100080040020008000002001001000400000200000040040000000000004002000000000200100080040040020008000000000001000800000200080080020000000008000001001000000400000000000040000000008002001000800400200100000040000000010008000000000000400000000000000000010000000002000001000000200200000000020020000008004000000000400400000000040040000008008000002
    0x1000000400200000100080000020000008004001000800000000200080080020010010004002000000800400200200000080020000008004000002000800400400100000080040000008000004001000800000200000000040000020010000002002000800800200200000040040010000000000000000000800000100000080020000000000002001000800400200100000000020020000000004002000000000000100000080040000010004004001000800800400100100080020020010004002000001000000400000000080000020010004000001001000400400100000040040020010008004001000000800200100100080040020008000002002000800000400000080080040000008000004000000000000200100080040040020000004000002000800000400200000040000000010008004000000000400000100000040040020008000004002001000800400000000000040000010008002001001000400000200000000000000000008000000000000400000100000000000010008004002001001000400400100100000000010010004004000000000800200200080000020010008000000000000800000000100100000000020000004000000001000800400000080000000020010004004000000800800200100100000000010010004000001 0x800200200080080000010010000004002000800000400200080000000000008004000002001000000000100080080040010008000000002000000800000100000000000000010008000001000800800200100080080020020010000002001001000000400000100000040010010004002002001000400000100100000020020000000000000000000000200100080000020010008000000002001000400400000000080040000000004004000001000400000000080080000020008000004000000000400200200080000040000000004002002000000000200000100080040000000004004002000000400000000100040040010000008004002000000400200000080000000000008008004002000800000400100080000000020010004000000001000400000100100080020020000004000002000000400400200080000000010008008002001000800000400200080080000010000004000002000000400400200000040020000010008002001000800000000000100000040010000000002001000000400000100100000000010010008004001000000800400000080080040020010000000002000000000200200080080020000010000002002000000800400000100040020000000004000000001000800000200000040040010008004002001
    (by decide) (by decide) (by rfl)

private lemma h_301 : ¬ ∃ cv : Fin 301 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 301, cv j ≠ 0 → t + j.val < 2 * 301 - 1) →
      ∑ j : Fin 301, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 301 1
    0x8010000040080000000000801002004008000020000000000200400801000000008000000040080000000000801002000008010000000000000200400800002004008000000000080100200400801002004008010020000080000000000001000004008000020040080000200000800000004000000000000080000200400001000000008010000000000100200000000002000000010000000080100200000800002000008000000040000100200000001002004008010000040000000200000800000000000010000000000000200000801002004000010020040000000200400000000000008010000040000100200400000000004008000020000000000200400000000004008000020040000000200400000000000008010000040080000200000801000004008010000040080000000000000002000008000020000080100000000800000000008000000000000000000000800000004000010020000080100000000001002000008010020000000000000400800000000008010020040000000000400800002000000000000040000000000400000 0x1000004000000020000000000200000801000004000010000040080100200000001000000008000000000080100200400000000000000000020040000100000400800000000008010020000080100200000001000000000010000040080100200400800002004000010020000000000000400801000004008010020040000100200400001002004008000000000080000200400001002000008010000000000100200400001000004008010020040080100000000000000000000010000000080000200400801000000000000000040000000000000800000000000010000000080100000400801000004008000020040080000200000000002000008000020040080100200000800002000000000000000000000200000801000004008000020000080000200400801002004008000020000000000200000001002000000010020000080000000400000000004000000020040000100000000001000000008010020040080000200400801000004000010020040000100200400001002004008000000040080100000000000000004000010020000080000200400000
    0x800002000008000020040080000200000801000004000010020040000100000000800002000008010000000000000200000001002004008010020040000100200400800002004000010020040000000000400800002004008000000000000100000400800002000008010000000080000200400800002004008000020040000000000400800000004000010000040080000200400000000004000010000040080100200000801002000008000000000080000200000800000004000010020000080000000000801002000008000020000000100000400000000004008000000040080000200400000002000008010020000000100000000800000004000000000040080100000400000000000000010020040080000200000000000004008010020040000000200000801000000008010000040000100000000800002000008010020040000000000400800000000008010000040080000200400000002000008000020040080000000000001002000000000000000080100000400001002004000010000000080100000000801000004000010000000080000000000801 0x2004008000020040080000200000801002004000010020000000000200400001002004000000000040000000200400800000000008000000000000000200400800002004008010020040080100000400800000000000010020040000100000400000002000008010020000080100200000801000000008000000040080000200000800000004008000000000080100200000000000000008000020000080000200400800000004008000020000080000200000001002004008000020040080100200000800000004000010000040000100200400800002000008000020040000000200400801000000008010020040000000000000800002000008010020000000100000000800000000008010020000080000000000001002004008000020000080000000000001002000000000000040000000200400001000000000010000040000000200400800000004000000020000000000200400801002000000000020040080000200400800000004000000020000080000000400000002004000000000000080100000400800002000008010000000000000200400001
    (by decide) (by decide) (by rfl)

private lemma h_302 : ¬ ∃ cv : Fin 302 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 302, cv j ≠ 0 → t + j.val < 2 * 302 - 1) →
      ∑ j : Fin 302, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 302 2
    0x4002000000400400200080040020020008000002001000000800000200100080000020010004004000000800000200200100080020010010000002002001000400200200000040000010008008004000000000400200000000040040000000004002000000000000400000080040040000008000000001000800400000000080000000000010004002002001000000400100000000000020008000004000000000000400100080080020000000008004001000800400200200000040000020010004004000000000400200000100080040010010000004001000000000000200080080040010010004002002000800400000200080040020010000008000001000800800000000000080020000000000000000001000400400100000000000010010004000000000000000400200000040020000000008002001000000400400200000080040020010004000001000000400000100080040000000010004002000000000000200100080040000000008008000001001000000400200080040040020008000002001000800000200200080040040010008000004001000000800000100080080000020010004000002000000800200100000000020010008004004002000800000400200100000040000000000004002000800000200200080080020010008008000000 0x2000000000800000100080080000010000000002000001000400000100000080000000008004002000000800800400100080000000020000004004002000800400200200100080000000010000004000001000400400100100000000000008004002000000800000400100000080000000010004000002001000000400200080080000010008000004001000800800000100080080040010010008004002001000800000100100080020020010000004002001000800200000080000000010010008004002000800400400200080080040020010008004002001000000000100080040040020000004002001000000400000200000080040010008008002001001000800000200080040040000010004000000001000400000200100000040000008008002001000000000000200080040020020000000002001001000800400200100080020000008004004001000000800000100100000000000010008000000000800400200100100080020000000000004002000000800200200080000000020000004004000001000000000000100000000020008004002001000800400000100000000040020000000000001000000000000000000040000000008000004000000800800000000080080000020010000000001001000000000100100000020020000008000000
    0x4000000001000800000200080080040010010004004001001000000000100000080000000000004002001000000000200000080040040010010008000002001000800000100100080040010000000002001000000000200000080080000000000008004001001000800000000080080040000010004002002000800000400000080040020000008000002000000800800400200080000000000008008002002001000400000100100080040010000004000000001000000200100080040000020000004004000000800000200100080040000020000004002000001000800000100080080040000010004000001000800400200000080080000020000000000002000000800200100100000000000000000000000000800000200100100000000010008008002001001000800000000080080000010000000004001001000800200100000040000010000000004000000000400200100000080020000008000004000000800800000100100080040000000004000000000800400400200080040000010010004000002000800000000100000040020010010008002001000800000000200100000020020010004002001001000000200000100000000020010008002002000000000400200080000020000008000002001001000400000100000040040010010000000002 0x1000800000100080000040020000000002001000000400200100080040000000000000002002000800800200000100000040000010004002002000800400400200000040000010000000000001000000000200200080080020000008008002002000000400000200100080020000008004004002001000800200200100080000020008008002002000800000200200100000020010000008000002000000400200100000000020010010004002000000800400400200080000040000000000002002001000800000000000000000020010000002001001000400200200000080040010000004002000001000400000200080000040000010004000001000000000400200100000000020008004002001001000000200100100000020000010004004001001000800400200000080040000000004000002000800800400100080080040020010008000000001000000000100080040040010000004002000001000000400000000000000020010004002002000800800200000100040020000000000002001001000000200000000000020020008004004001000800800000000000000040020008004000000001000000200200080000000010008000002001000800400400000080040000000010004002002000800800400100000040000020008000004002
    (by decide) (by decide) (by rfl)

private lemma h_303 : ¬ ∃ cv : Fin 303 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 303, cv j ≠ 0 → t + j.val < 2 * 303 - 1) →
      ∑ j : Fin 303, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 303 1
    0x800000004000000000000000000000400801000000000010000040080000000000001000000000000020040080000000400000002000000000020040080000200000801002000008010000000000000000400800002004008010000000080100000000800000004008000000040080000200400001002000008000000040000100200400801002000008000000000000100000400800002000000000020000080000200000801002000000010000000000100000400000000004008010020040000000000000001002004008010020000080100000000000002004000000020000000100000000000000004000010020000080100200400801002000000000020040000000200000001002004000000000000000100000400000002000000010000000000000200400001002000000010020000080100000000000002000008010020000080100200400000002000000010000040080000000400801002000000010020000000100000400800002004000010020000080000200000801000000000010020040080000200400801002004000000000040080100000400801 0x400000002000000000000040000000200400001002004000010000000000100000000000000004008000020000000000000000800000000000010020000000000000000000000000008000020000080000200000801000004000010000040000100000000001000000000000000000080000000000001002000008000020040000000000000000000000000000020000080000000000801000004000010020040000000000400800002004008000020000000100200000001002000008010000040080000200000001000004000000000000000100000400000002004008010000000080000000400001002004008000020000000000200000000002000008000020000000000000000800002000008010020000000000000400801000000008000020000080100000000001002004000000020040080000000000800002004008000000040080100200000801000000008010000000000100200000800000004000000020000080100200400000000004008000000000000000200400800002000008010020000000000000400801002000000000000000000100000000001
    0x200000000000000008000000000080000000400001002004000000000000000100000400801000004000010000040000000200400001002000008010020000080000200000801000004000000020040080000000000800002000000010020040080000200400001000000000010000040080100200400801000000000010020040080100000000800000000008010020040000000000400001002000000010020000080000200400801002000000000020040000100200000800002004000000000040080000000400801000000000010020040000000200400800000000008000000000000100000000800000004008000020000000000000400801000000008010000000080000200000000000000000000020000000000000400001002000008010020000000000200400000002000000010000040080100200000000002004008000000040080000200400000002004000000020040000100200400000000004000000020040000100000400800000000008010000040080000000400000002000008000000000080100200000000002000000010020040080000200000801 0x800000000000010020040000000200400801002004008000020040000000000000801002004008010000040000000200000800002000008000020040080000000000801000000008010020000000100000400801000004008010020040080100200000000002000000000020040000100000000000002004000000000000000100200400800000000000000020040080100000400001000000008010000000000000200000800002000008010020040080100200400800000004000000000000080100200400000000000000000000040080000000400800000000000000020040000000000400000002000008000000000080000000000000002004008010000000080000000000000000004000010000000080000200400001000000008000020000000000200000000000004008010020040080100000000000002004000010020040000100000000801000000008000000040080000000000000002000000000020000080100200000000000000008010020040080000200000800000000008000020000000100200400000000000008000020000000100000400001
    (by decide) (by decide) (by rfl)

private lemma h_304 : ¬ ∃ cv : Fin 304 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 304, cv j ≠ 0 → t + j.val < 2 * 304 - 1) →
      ∑ j : Fin 304, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 304 1
    0x10008000001001000000200200100080040000010008000001001000400400200100000020020010008002001001000800400200080080020000000000000000000000000200200080000040020008004004000001000400200000080080000020008004000000001000800400000080040020020000004004002000800800200100100080040000000008004001000800000200000080040040010008000000001000800000000100000040000020010000004001000800800400100100080000010010000004000000000400000000000000000020010004002002000800000000000080000000010010008000001001000000000000100040040000000008002000001000000400100080000000000000000002000001000000400000100080040010000000004000001000000000000100080020020010004000002001000400400200100080040000000004004002000800400200000100000040000000008004001001000400000200080040020010008000002001000000400000200000080000000010000002000000000400000000100040020000010008004000000800800200200100080020000000000004001000800000200200080080020000010004004002000800000400000100040020010010008002000001000800000200000080040010010000004002 0x10000000000000800400000000080040020020010004000000000800400400000100040040020010004004001000800800000200100000040010008000004002000800400400000080040040010008000004000000800000200000000000000000010000004002001000000400200080000040000010004004001001000400400200080040020000008008004001000800000400200000000000020000000000000000800400000200100080000000008000004002000800000000000080040000010008008004000001000000400100080040000020000008000000000000400400100000080000000000004002001000000800400100100040020000010000004002000000000000000000000000020010008000002001000800000000000040000000010008000000000800800000100080080040000000000000001000800800200000100040000000010004000000001000800400200100000020020008008000001000800400000100100000040010008000000001001000400000200000000020020008004000000001000400400000000080040020008008004001000000400000000080000020000010000000002001000400000200080000000020010004002000001000000200200100080020020000004002000000000000200100000080040010008008002002
    0x10000000004002000000800200200100040040010010004004000000000400000200000000000010008004000000000800000200100100040040020000008004002000000400400200100040000000008004000000000800000200200000000000020010004004002000000000200200100000040010008008002000001000000200100080000020000008000002002001000800200000000000020020008008004001000000400400200100040000010000000004000000800400200100000080000010010000002000000800400200100000080000010008000004002000000400200200100000040010000004002001000800000200200000080000000000008000002000800400400000000000000000000000002000000800400400000000040020020008004004002000000000200200000040000000010004004002000800400000100000040000000010000000001000800400000200080000020000010000002002000000400400200100000000010000000002001001000800200100000040040010000008002000000000400000100080040040020008004002000000000800400000080080040010008004004000000800000400000000080040020008008000000001000800200000080000020000008004004001000000400000100100040040000000008000000 0x4002000000400200000100080000000008004000001000800400200100000000000000008008002002000800000400000100000040010008008002001001000800000100000040000000000004000000000800800200200080000020020008008000001000000800400200080000020010010008004002000800800400200000080020020008008002000000800800400000080040000020000008000001000800400000000080040040010008000002001001000800200000100000000000008008004002000000000000000000080040000008004004001000800800000200100040000010008000004001000000800200000100000040010000004000000001000800400000000080020010008004004000000800400400000080000040010010004004002001000800000200100000000010000008002002001000400200200100080040020000000004000000000400200100100040000010008000004000001000000000000000080040010008008002002000800000400100080000000000008004004000000800000000000080080020010010004002002000000000000000100080020010000000004000000800800200000000040020000008004002001001000000200100000000040010008008002002001000400000100000080020000010008000000
    (by decide) (by decide) (by rfl)

private lemma h_305 : ¬ ∃ cv : Fin 305 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 305, cv j ≠ 0 → t + j.val < 2 * 305 - 1) →
      ∑ j : Fin 305, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 305 1
    0x1000000008000000000080100200000001002000000010020000000100000000801000004008000020040000100200400801002000000000000000000000000400001002000000000020040080100200000001000004000010000000080000000400000002000000000020040000000200000001002000000000020000000000200400000002000008010020000000100200400801002000008010000000000000000000001002004000000020000000000200000801000000008010000040080000000000000002004008010000000000000200400001000000000000000040000100000000801000000000000000040080100200000001000000000000000000000000200400801000000000000020040000100000400801002004008010020000080100200000800002004008010020000080100200000800000000000000020000000100200400800002000000010000040000000000000800000000008000020000000000200400001000004000010020040000000200000000002004000010020000000000000400801002000000000000000080100000400801 0x100000000000000000000000020040080100200000000002000008000020000000000000000800000004000010000040000000000000800002004000000020040080000000000801002000000010000000080100200000800000000008000020000080100200400000002000000000000040000100000400800000004008010000000000100200400800000000008000000040080100200000000000004000000000000000100000000001000000000010020000000100200000000002000000010020000000100200000001000000000000000000080100000400001002004000000000040000100000000801000000000000000000000000000000800000004000010000000080000200000800002000008010000000080100000000001002000000000000040000000200400801000004000000000040080100200000801000004000000000000080100200400801002004008000000000000000200000001002000008000000040000000200000001002000008010020040000100000000000002004000000020000000000000000800000000008000020040000100000000001
    0x80000000000000002000000000020000000100000400801000000000000000040000100200400001000004000010000000080100000400800002004008000020000080000200400001000000008010020000000000200000800000004008010020000080100000400000000004000010020040080100200400000000004008010020040000000200000000002004008010000000000100000400800000004008000020000080100200400800000000008010000040080000200000801000000000010020000000100200400000000004008010000000080100200000000002000000000000040000000200000001002000008000000000000100200400000002004000000020000080000000000000000000008000000000000100000400800002004008000000000080100000000800000004000010020040080000000000801002000000010020000080100000000801000000008010000040080100000000001000000008010000040000100200000000002004000010020000000100000000800002000000000020040080000000000800000004008010020000080000200400000 0x200000000000004008010000000080100200400801002000008010000000000000200400801002004000010000000080000200000800002000008010020000000000200400000002004008000000040000100200400001002004008010020040080000000000800000000008010000040000000000000801000000000000000040080100200000000000000008010020040000100000400000002004000000000000080000200000800002004008010020040080100200000001000000000000020040080100000000000000000000010020000000100200000000000000008010000000000100000000800002000000000020000000000000000801002004000000020000000000000000001000004000000020000080100000400000002000008000000000080000000000001002004008010020040000000000000801000004008010000040000000200400000002000000010020000000000000000800000000008000020040080000000000000002004008010020000080000200000000002000008000000040080100000000000002000008000000040000100000400000
    (by decide) (by decide) (by rfl)

private lemma h_306 : ¬ ∃ cv : Fin 306 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 306, cv j ≠ 0 → t + j.val < 2 * 306 - 1) →
      ∑ j : Fin 306, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p5 306 4
    0x1000200100030004001001000300080010010001000c0010008001000c002000c000000c003000000400100020000001000800400100030008003001000000000030008003000c00200040000008001000800400040030004002000000200000010010000001000400040000010000000c0040000002000c00000000040004004001000300080020000000000c00100080010004001000400000000010000004000000100040000004003000c00400000010010003000c004000c001000c0040008004000800000000000010001000000000100030000001001000200100040000001000c0030008001000c00100080040010004000800100000010004004001000200080020008004000000400100020004002000c00100000000008001001000100040010000000000000100100000000002000c001001000100000030000002000c00200080010000002000400000100040008002000c00100100040008004000c0010000003000c000000c0010008002000c00100000010004000000c0010010004000c000000800000000010004003000800000080010010001000000100080020000001000800400000020000004000c00100040000010003000000300100000008004001000100000040004004000000000040040008001000c00200100040000001000400200100010010002001000400100000000004000800200100040004004000c002000800400000010004002 0x10000000c000000c000000800200080030004002000c001000c002000000200100020008002000000300000030010003000c0010010000001000100100010000004001000300000020004003000000200000030000004000c004000c0030010001000c0000000001000c004000c002000c004000c001000c000000c001000800200080010010000000c002000400400040040008002000c003000c0040004003001000100080030000004001000200040000000003000000300000000010002000400200100020010001000c00000100000004003000c00000000020008003000000200040040008000000400200000040008000000000200040010000001000800300080020004001000c001000400300000030000001001000400080000000002000000200000000000000000000400080020008001000c00400000010010003000c004000c000000000000100000008002000800000000000008002000c00200000010008001000800200080020000000001000100040030004002000800300080030008002000800100000020010003000800400040010008000001000000080030004002000800000100040004004000400200080010010001000000100080040010003000000300040020004000000c002000000100080040004000000c0040010003001000200040010008002000000300100010010003000c0000004002000800000080000008002000c002000c002000c002
    0x40000002000000400040000010002001000200080000010002000c001000400400000000000000000400000040000008002000c00100000010010001000c000001000100040030004004000400100040000004004001000000000000010004000400400080010004001000800100000040004000000c0040004004000c004000c0020010004000c003000c002000c000000c00100080020004002000400400080020010003000400000080010004002000c0000004002000c000000c003000000100040030004003000c0000010000000c0010004004000c00300080020010000001000400040040004000001000100080000008003000c0010000001000c0020004004000c0030008003000800000000020010004000800000080030008004001000000000040008001001000300040020000003000400100100000004004000400300100010004004000c003000c00400080000004000000c001000c0010008001000c002000800300100040004002000c0030004002000c00100080020008002001000300000010004004000c00000080000000001000400300080030010000001000200000030000003000c000000400200080010000004000c00100080000008001000c00200080020004001000c00100000020010000000c0040008002000800000080030004000000800100080000004004000c0030008000000c002000400100100010000004000c003001000400000030008001 0x1000c00400040010000003000c001000c00300000040004001000800000080010008003000c00300040020004002000000200040020008002000c00100000000008003000400300000020010001000c002000c00000080010000003000c000000c001001000200000000010003000c0040008002000c0010000001000c00300080000000000000800300000040000000000400200040020010001000c003000c0040000003000c001000000000040020010001000400300000030000004000400300000020010002000800300080040004000000c0010000003001000100100010004000000000000040020004001000c00300080010000004001000400080010004000000400000080000008000000800100100020010001000c003000000200000020004001000000000100030008000000400100040020008003000400200080000004000000800100100000000000001000100100040000004000c002000c0000010001000c00000040010008003000c00400080040008001000400300080020004000000c0040008002000c0000004000000c00000100020008000001000000080020004001000c000000000400100000004000000c0030010004000c0040004002000c00400100030008002000c00000000020000002000800100100000010001001000100100030008001000c0020004001001000400000040004002000c0030000000000c001000c0020010000000c001
    (by decide) (by decide) (by rfl)

private lemma h_307 : ¬ ∃ cv : Fin 307 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 307, cv j ≠ 0 → t + j.val < 2 * 307 - 1) →
      ∑ j : Fin 307, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p3 307 2
    0x40000000010000002002000000000200100080000000010000004004002001000000200100100080020020010004002001001000400200000100040040020008000000001000000800200000080080040020000000000000000000400400000100000040020008008002002000000400400000000040020020008004004002001000800200200080080000000010004002002001000400400200100080020010000008004001000000800000200000040020020000008004000000000400000200000040000010000004002002000800800000100100000000020008000002001000800800400100000080000020008008002001001000000200200000000040020000008000001000000000200000100000000020000004000002000800800200000080000020010000008002001000800000000000000040000010008008002002000000000000200100040000020008000002001000000800000100100040000020000000000000001000000200100080080040000008000004001001000000000200080040020020010008004000000000400200100100000000010000008000000000000000200100100080000010010000002001000800400200100100000020010010008000001001000400200000100000040020000008002000000000800400100100000020020000004000001 0x40000020008000004000001000400000100080000000020010008002002000000800000100000080040000000004004001000000000200200100080000010010008004002000000800400000080040040010008008002002000800800200100080000040010008008004002000000400000100000080000020008008002000001000000400000080000040000010000000000001000800400000080040000000008004002001000800400000200000080020020008000000001001000000000200080040040000000004002002000000400200000100080040000010000000001001000000200200000080020020008004004001001000800400100080080000010008000000002000000000400000100080000000008004004002000000000200200100040040010008008002001000000800000100000000000010000000002002001000000000200100000040010010004000000000000400000100000040020020008004004001000800000200200080040000000000008004002000800000000000100000000010000008002002000000400400000100000020020008000000001000800400000100100000040000010008000002001000800000200100040040010010004004000000800400400000080000020000000004002002000000800000100100000020000010004002001
    0x80000020020010004002001000000000200200000000040010010000002002000800400400100000000020000000004000001000000000200100000080000000008000002000000000800000100000040020020000008004000001000400400000080040020000008008000000001000000000100100000000000000000004001000800000000000100080020020010000002001000800400000000100040020010000000004001000800000000100100000040010010004000002000000000000100000080000010000000004002000000400400200000080040020010008000000000800800200100000080040020010000004000000000400000200000000020000010000002002001000800400000080000000010000004002001001000800200200000040000020010008004000000800400400200080080000010010000004002001000400400200080040040020008000004001001000000000100080040020000008004000002000800400200100100000020000010008004000000000000400000000000020010008004002000000800400400000000080040010000000000001000800800400000100080020020000000004000000000400400000000080000000010008004001000800400200000000080000020008008002000001000000000200000040020020008008000002 0x8008002001000800000200100000080000010010004004000000800800400000080000040020008008004001000800000400100080040040010000008004002000800000200100080040040000010004002001000800800400000080080000000008008000001000000800000100080040020010000000000000000800800400000080000020020000000004000001000800400000100080040000000008004002000000400400000080040040000008004004000000800400400100080080020000010000004002001000400000200100080000020010004002000001000800200100080080020020010008002001000000400000000000080020000000008004000000000000000100000000040020000004000000000000400200000100080000010008008004002000800800200000080000040000008004002001000000000200000000040000010008000004002001000800200100100080000000008000000002000800400200100100080040010008000000000000800400000200100000000010000000002002000000000200200000040020000000000004002001000000400200100040020020010000002002001000000200200100040020020010008002000000800000400100080040000000010004000000000000400000100000040040020010008004002
    (by decide) (by decide) (by rfl)

private lemma h_308 : ¬ ∃ cv : Fin 308 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 308, cv j ≠ 0 → t + j.val < 2 * 308 - 1) →
      ∑ j : Fin 308, cv j * (if Nat.Prime (2 * (t + j.val) + 5) then (1 : ℚ) else 0) = 0 :=
  cert_p2 308 1
    0x20040080000200400001000004000000020000000000000400001000000000010020040080100000000001002004000010000040080000000000800000000000010000040080100000400801000004008010020000000100000000801000004000000020040000100000400800000004000010020040000000000400001002000000000020000080100200000000000000008010000040000000000000000002000000000000000080100000000001002000008010020040080100200000001000004008010020040080100000000000000000000000020040080000000000000002000008000020040000100200400001000004000000020040080100000000001000004008010000000080100000400001002000008000020040080100200000000002000000010000040080000200400000002000008000000040000100200400000002000008010000000080100000400000002004000000020000000000200000000000000000010000040000000000000800000004008010020040000000000000001000004008000000000000000000400001002004008010000040080100200000001 0x20040000000200000001000000000000020000000100000000000000000000000020000080100000000800000000008010000000000000200400801000000008010000000000100000000000002004000010020040080000000400800000004008010000040080100200400001000000008010020040000100200000001002004000000020040000000000000801000004008010020000000000000400001002000000000000000080000200000801000004008010020040080000000000000000000008000020040000100000400801000004000010020040080000200400801002004008000000040000100200400000002000008010020000000100000400800000004000010000000000000000400800000004008010000000000100000400801002004000010000040080100000000801000000000010020040080100000000800002000000010020000080000000400801000004008000020040080100200400801002000000010000000000100000000801000000008010020040080000200400801000004000000020040000000200400000002004000010000000000100000000801
    0x10020040080000000000000000000000010020040080100000000001002004008010020000000000000000000000000008000000000080000200000001000004000000000000080100000000800002004000000000000000000200000800000000000000000040000100000000000002004000000000040080000200000800000000008000020000000100200000800000004008010000000000000200400800000004000010020040000000200400800000004000000020040080100200000000000000000000000000000100000400000000000000010000040000000200400000002000008000000000000000200000000000004008010020040000100200400801000000008000000040000000200400000002004000000020040080100000000000000004000010000000080000200000001002000000000020000000100000000000000000008000000040000100200000001002004000010000000000100000000000002004008010020040080000200400800000004000010000000000100000000801002004000010000000080000200000800000000008010020000080000000000001 0x200000800002004008000020000080000200000000002004000000020040000100200400800000000000000000040000000200400000002000000000000040080000200000801000004008000020040000100200000000002004000010020000000000200000000002000008010000040080100000000800000004008010020040080100000000801002000008000020040080000000000001002000000010020040080100000400000000004000000020040080000200400000002000000010020000000100200400801002000000000020000000000000000000000004000000000040000100000000000002004008010020000000100200000800002000000000000040000100200000001002000008010000000080100200400800002004008000000000000000000400800002004000000000000080100000000801000000008000000000080100200400000002000008000020000080000000000801002004000000000040000100200000001000000000000000000080000200400000000000008010000040000100200000000002000000010000000080100200000801
    (by decide) (by decide) (by rfl)

end OMA.OeisA228552_R3_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA228552_conjecture_R3_H2_R1.H1 := by
  intro m hlo hhi
  by_cases h_158 : m ≤ 158
  ·
    by_cases h_83 : m ≤ 83
    ·
      by_cases h_45 : m ≤ 45
      ·
        by_cases h_26 : m ≤ 26
        ·
          by_cases h_17 : m ≤ 17
          ·
            by_cases h_12 : m ≤ 12
            ·
              by_cases h_10 : m ≤ 10
              ·
                by_cases h_9 : m ≤ 9
                ·
                  have hm_eq : m = 9 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_9
                ·
                  have hm_eq : m = 10 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_10
              ·
                by_cases h_11 : m ≤ 11
                ·
                  have hm_eq : m = 11 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_11
                ·
                  have hm_eq : m = 12 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_12
            ·
              by_cases h_14 : m ≤ 14
              ·
                by_cases h_13 : m ≤ 13
                ·
                  have hm_eq : m = 13 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_13
                ·
                  have hm_eq : m = 14 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_14
              ·
                by_cases h_15 : m ≤ 15
                ·
                  have hm_eq : m = 15 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_15
                ·
                  by_cases h_16 : m ≤ 16
                  ·
                    have hm_eq : m = 16 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_16
                  ·
                    have hm_eq : m = 17 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_17
          ·
            by_cases h_21 : m ≤ 21
            ·
              by_cases h_19 : m ≤ 19
              ·
                by_cases h_18 : m ≤ 18
                ·
                  have hm_eq : m = 18 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_18
                ·
                  have hm_eq : m = 19 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_19
              ·
                by_cases h_20 : m ≤ 20
                ·
                  have hm_eq : m = 20 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_20
                ·
                  have hm_eq : m = 21 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_21
            ·
              by_cases h_23 : m ≤ 23
              ·
                by_cases h_22 : m ≤ 22
                ·
                  have hm_eq : m = 22 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_22
                ·
                  have hm_eq : m = 23 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_23
              ·
                by_cases h_24 : m ≤ 24
                ·
                  have hm_eq : m = 24 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_24
                ·
                  by_cases h_25 : m ≤ 25
                  ·
                    have hm_eq : m = 25 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_25
                  ·
                    have hm_eq : m = 26 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_26
        ·
          by_cases h_35 : m ≤ 35
          ·
            by_cases h_30 : m ≤ 30
            ·
              by_cases h_28 : m ≤ 28
              ·
                by_cases h_27 : m ≤ 27
                ·
                  have hm_eq : m = 27 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_27
                ·
                  have hm_eq : m = 28 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_28
              ·
                by_cases h_29 : m ≤ 29
                ·
                  have hm_eq : m = 29 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_29
                ·
                  have hm_eq : m = 30 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_30
            ·
              by_cases h_32 : m ≤ 32
              ·
                by_cases h_31 : m ≤ 31
                ·
                  have hm_eq : m = 31 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_31
                ·
                  have hm_eq : m = 32 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_32
              ·
                by_cases h_33 : m ≤ 33
                ·
                  have hm_eq : m = 33 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_33
                ·
                  by_cases h_34 : m ≤ 34
                  ·
                    have hm_eq : m = 34 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_34
                  ·
                    have hm_eq : m = 35 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_35
          ·
            by_cases h_40 : m ≤ 40
            ·
              by_cases h_37 : m ≤ 37
              ·
                by_cases h_36 : m ≤ 36
                ·
                  have hm_eq : m = 36 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_36
                ·
                  have hm_eq : m = 37 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_37
              ·
                by_cases h_38 : m ≤ 38
                ·
                  have hm_eq : m = 38 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_38
                ·
                  by_cases h_39 : m ≤ 39
                  ·
                    have hm_eq : m = 39 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_39
                  ·
                    have hm_eq : m = 40 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_40
            ·
              by_cases h_42 : m ≤ 42
              ·
                by_cases h_41 : m ≤ 41
                ·
                  have hm_eq : m = 41 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_41
                ·
                  have hm_eq : m = 42 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_42
              ·
                by_cases h_43 : m ≤ 43
                ·
                  have hm_eq : m = 43 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_43
                ·
                  by_cases h_44 : m ≤ 44
                  ·
                    have hm_eq : m = 44 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_44
                  ·
                    have hm_eq : m = 45 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_45
      ·
        by_cases h_64 : m ≤ 64
        ·
          by_cases h_54 : m ≤ 54
          ·
            by_cases h_49 : m ≤ 49
            ·
              by_cases h_47 : m ≤ 47
              ·
                by_cases h_46 : m ≤ 46
                ·
                  have hm_eq : m = 46 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_46
                ·
                  have hm_eq : m = 47 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_47
              ·
                by_cases h_48 : m ≤ 48
                ·
                  have hm_eq : m = 48 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_48
                ·
                  have hm_eq : m = 49 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_49
            ·
              by_cases h_51 : m ≤ 51
              ·
                by_cases h_50 : m ≤ 50
                ·
                  have hm_eq : m = 50 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_50
                ·
                  have hm_eq : m = 51 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_51
              ·
                by_cases h_52 : m ≤ 52
                ·
                  have hm_eq : m = 52 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_52
                ·
                  by_cases h_53 : m ≤ 53
                  ·
                    have hm_eq : m = 53 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_53
                  ·
                    have hm_eq : m = 54 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_54
          ·
            by_cases h_59 : m ≤ 59
            ·
              by_cases h_56 : m ≤ 56
              ·
                by_cases h_55 : m ≤ 55
                ·
                  have hm_eq : m = 55 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_55
                ·
                  have hm_eq : m = 56 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_56
              ·
                by_cases h_57 : m ≤ 57
                ·
                  have hm_eq : m = 57 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_57
                ·
                  by_cases h_58 : m ≤ 58
                  ·
                    have hm_eq : m = 58 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_58
                  ·
                    have hm_eq : m = 59 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_59
            ·
              by_cases h_61 : m ≤ 61
              ·
                by_cases h_60 : m ≤ 60
                ·
                  have hm_eq : m = 60 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_60
                ·
                  have hm_eq : m = 61 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_61
              ·
                by_cases h_62 : m ≤ 62
                ·
                  have hm_eq : m = 62 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_62
                ·
                  by_cases h_63 : m ≤ 63
                  ·
                    have hm_eq : m = 63 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_63
                  ·
                    have hm_eq : m = 64 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_64
        ·
          by_cases h_73 : m ≤ 73
          ·
            by_cases h_68 : m ≤ 68
            ·
              by_cases h_66 : m ≤ 66
              ·
                by_cases h_65 : m ≤ 65
                ·
                  have hm_eq : m = 65 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_65
                ·
                  have hm_eq : m = 66 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_66
              ·
                by_cases h_67 : m ≤ 67
                ·
                  have hm_eq : m = 67 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_67
                ·
                  have hm_eq : m = 68 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_68
            ·
              by_cases h_70 : m ≤ 70
              ·
                by_cases h_69 : m ≤ 69
                ·
                  have hm_eq : m = 69 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_69
                ·
                  have hm_eq : m = 70 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_70
              ·
                by_cases h_71 : m ≤ 71
                ·
                  have hm_eq : m = 71 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_71
                ·
                  by_cases h_72 : m ≤ 72
                  ·
                    have hm_eq : m = 72 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_72
                  ·
                    have hm_eq : m = 73 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_73
          ·
            by_cases h_78 : m ≤ 78
            ·
              by_cases h_75 : m ≤ 75
              ·
                by_cases h_74 : m ≤ 74
                ·
                  have hm_eq : m = 74 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_74
                ·
                  have hm_eq : m = 75 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_75
              ·
                by_cases h_76 : m ≤ 76
                ·
                  have hm_eq : m = 76 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_76
                ·
                  by_cases h_77 : m ≤ 77
                  ·
                    have hm_eq : m = 77 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_77
                  ·
                    have hm_eq : m = 78 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_78
            ·
              by_cases h_80 : m ≤ 80
              ·
                by_cases h_79 : m ≤ 79
                ·
                  have hm_eq : m = 79 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_79
                ·
                  have hm_eq : m = 80 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_80
              ·
                by_cases h_81 : m ≤ 81
                ·
                  have hm_eq : m = 81 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_81
                ·
                  by_cases h_82 : m ≤ 82
                  ·
                    have hm_eq : m = 82 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_82
                  ·
                    have hm_eq : m = 83 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_83
    ·
      by_cases h_120 : m ≤ 120
      ·
        by_cases h_101 : m ≤ 101
        ·
          by_cases h_92 : m ≤ 92
          ·
            by_cases h_87 : m ≤ 87
            ·
              by_cases h_85 : m ≤ 85
              ·
                by_cases h_84 : m ≤ 84
                ·
                  have hm_eq : m = 84 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_84
                ·
                  have hm_eq : m = 85 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_85
              ·
                by_cases h_86 : m ≤ 86
                ·
                  have hm_eq : m = 86 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_86
                ·
                  have hm_eq : m = 87 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_87
            ·
              by_cases h_89 : m ≤ 89
              ·
                by_cases h_88 : m ≤ 88
                ·
                  have hm_eq : m = 88 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_88
                ·
                  have hm_eq : m = 89 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_89
              ·
                by_cases h_90 : m ≤ 90
                ·
                  have hm_eq : m = 90 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_90
                ·
                  by_cases h_91 : m ≤ 91
                  ·
                    have hm_eq : m = 91 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_91
                  ·
                    have hm_eq : m = 92 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_92
          ·
            by_cases h_96 : m ≤ 96
            ·
              by_cases h_94 : m ≤ 94
              ·
                by_cases h_93 : m ≤ 93
                ·
                  have hm_eq : m = 93 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_93
                ·
                  have hm_eq : m = 94 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_94
              ·
                by_cases h_95 : m ≤ 95
                ·
                  have hm_eq : m = 95 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_95
                ·
                  have hm_eq : m = 96 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_96
            ·
              by_cases h_98 : m ≤ 98
              ·
                by_cases h_97 : m ≤ 97
                ·
                  have hm_eq : m = 97 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_97
                ·
                  have hm_eq : m = 98 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_98
              ·
                by_cases h_99 : m ≤ 99
                ·
                  have hm_eq : m = 99 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_99
                ·
                  by_cases h_100 : m ≤ 100
                  ·
                    have hm_eq : m = 100 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_100
                  ·
                    have hm_eq : m = 101 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_101
        ·
          by_cases h_110 : m ≤ 110
          ·
            by_cases h_105 : m ≤ 105
            ·
              by_cases h_103 : m ≤ 103
              ·
                by_cases h_102 : m ≤ 102
                ·
                  have hm_eq : m = 102 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_102
                ·
                  have hm_eq : m = 103 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_103
              ·
                by_cases h_104 : m ≤ 104
                ·
                  have hm_eq : m = 104 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_104
                ·
                  have hm_eq : m = 105 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_105
            ·
              by_cases h_107 : m ≤ 107
              ·
                by_cases h_106 : m ≤ 106
                ·
                  have hm_eq : m = 106 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_106
                ·
                  have hm_eq : m = 107 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_107
              ·
                by_cases h_108 : m ≤ 108
                ·
                  have hm_eq : m = 108 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_108
                ·
                  by_cases h_109 : m ≤ 109
                  ·
                    have hm_eq : m = 109 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_109
                  ·
                    have hm_eq : m = 110 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_110
          ·
            by_cases h_115 : m ≤ 115
            ·
              by_cases h_112 : m ≤ 112
              ·
                by_cases h_111 : m ≤ 111
                ·
                  have hm_eq : m = 111 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_111
                ·
                  have hm_eq : m = 112 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_112
              ·
                by_cases h_113 : m ≤ 113
                ·
                  have hm_eq : m = 113 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_113
                ·
                  by_cases h_114 : m ≤ 114
                  ·
                    have hm_eq : m = 114 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_114
                  ·
                    have hm_eq : m = 115 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_115
            ·
              by_cases h_117 : m ≤ 117
              ·
                by_cases h_116 : m ≤ 116
                ·
                  have hm_eq : m = 116 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_116
                ·
                  have hm_eq : m = 117 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_117
              ·
                by_cases h_118 : m ≤ 118
                ·
                  have hm_eq : m = 118 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_118
                ·
                  by_cases h_119 : m ≤ 119
                  ·
                    have hm_eq : m = 119 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_119
                  ·
                    have hm_eq : m = 120 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_120
      ·
        by_cases h_139 : m ≤ 139
        ·
          by_cases h_129 : m ≤ 129
          ·
            by_cases h_124 : m ≤ 124
            ·
              by_cases h_122 : m ≤ 122
              ·
                by_cases h_121 : m ≤ 121
                ·
                  have hm_eq : m = 121 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_121
                ·
                  have hm_eq : m = 122 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_122
              ·
                by_cases h_123 : m ≤ 123
                ·
                  have hm_eq : m = 123 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_123
                ·
                  have hm_eq : m = 124 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_124
            ·
              by_cases h_126 : m ≤ 126
              ·
                by_cases h_125 : m ≤ 125
                ·
                  have hm_eq : m = 125 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_125
                ·
                  have hm_eq : m = 126 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_126
              ·
                by_cases h_127 : m ≤ 127
                ·
                  have hm_eq : m = 127 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_127
                ·
                  by_cases h_128 : m ≤ 128
                  ·
                    have hm_eq : m = 128 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_128
                  ·
                    have hm_eq : m = 129 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_129
          ·
            by_cases h_134 : m ≤ 134
            ·
              by_cases h_131 : m ≤ 131
              ·
                by_cases h_130 : m ≤ 130
                ·
                  have hm_eq : m = 130 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_130
                ·
                  have hm_eq : m = 131 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_131
              ·
                by_cases h_132 : m ≤ 132
                ·
                  have hm_eq : m = 132 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_132
                ·
                  by_cases h_133 : m ≤ 133
                  ·
                    have hm_eq : m = 133 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_133
                  ·
                    have hm_eq : m = 134 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_134
            ·
              by_cases h_136 : m ≤ 136
              ·
                by_cases h_135 : m ≤ 135
                ·
                  have hm_eq : m = 135 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_135
                ·
                  have hm_eq : m = 136 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_136
              ·
                by_cases h_137 : m ≤ 137
                ·
                  have hm_eq : m = 137 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_137
                ·
                  by_cases h_138 : m ≤ 138
                  ·
                    have hm_eq : m = 138 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_138
                  ·
                    have hm_eq : m = 139 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_139
        ·
          by_cases h_148 : m ≤ 148
          ·
            by_cases h_143 : m ≤ 143
            ·
              by_cases h_141 : m ≤ 141
              ·
                by_cases h_140 : m ≤ 140
                ·
                  have hm_eq : m = 140 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_140
                ·
                  have hm_eq : m = 141 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_141
              ·
                by_cases h_142 : m ≤ 142
                ·
                  have hm_eq : m = 142 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_142
                ·
                  have hm_eq : m = 143 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_143
            ·
              by_cases h_145 : m ≤ 145
              ·
                by_cases h_144 : m ≤ 144
                ·
                  have hm_eq : m = 144 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_144
                ·
                  have hm_eq : m = 145 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_145
              ·
                by_cases h_146 : m ≤ 146
                ·
                  have hm_eq : m = 146 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_146
                ·
                  by_cases h_147 : m ≤ 147
                  ·
                    have hm_eq : m = 147 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_147
                  ·
                    have hm_eq : m = 148 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_148
          ·
            by_cases h_153 : m ≤ 153
            ·
              by_cases h_150 : m ≤ 150
              ·
                by_cases h_149 : m ≤ 149
                ·
                  have hm_eq : m = 149 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_149
                ·
                  have hm_eq : m = 150 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_150
              ·
                by_cases h_151 : m ≤ 151
                ·
                  have hm_eq : m = 151 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_151
                ·
                  by_cases h_152 : m ≤ 152
                  ·
                    have hm_eq : m = 152 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_152
                  ·
                    have hm_eq : m = 153 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_153
            ·
              by_cases h_155 : m ≤ 155
              ·
                by_cases h_154 : m ≤ 154
                ·
                  have hm_eq : m = 154 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_154
                ·
                  have hm_eq : m = 155 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_155
              ·
                by_cases h_156 : m ≤ 156
                ·
                  have hm_eq : m = 156 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_156
                ·
                  by_cases h_157 : m ≤ 157
                  ·
                    have hm_eq : m = 157 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_157
                  ·
                    have hm_eq : m = 158 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_158
  ·
    by_cases h_233 : m ≤ 233
    ·
      by_cases h_195 : m ≤ 195
      ·
        by_cases h_176 : m ≤ 176
        ·
          by_cases h_167 : m ≤ 167
          ·
            by_cases h_162 : m ≤ 162
            ·
              by_cases h_160 : m ≤ 160
              ·
                by_cases h_159 : m ≤ 159
                ·
                  have hm_eq : m = 159 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_159
                ·
                  have hm_eq : m = 160 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_160
              ·
                by_cases h_161 : m ≤ 161
                ·
                  have hm_eq : m = 161 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_161
                ·
                  have hm_eq : m = 162 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_162
            ·
              by_cases h_164 : m ≤ 164
              ·
                by_cases h_163 : m ≤ 163
                ·
                  have hm_eq : m = 163 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_163
                ·
                  have hm_eq : m = 164 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_164
              ·
                by_cases h_165 : m ≤ 165
                ·
                  have hm_eq : m = 165 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_165
                ·
                  by_cases h_166 : m ≤ 166
                  ·
                    have hm_eq : m = 166 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_166
                  ·
                    have hm_eq : m = 167 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_167
          ·
            by_cases h_171 : m ≤ 171
            ·
              by_cases h_169 : m ≤ 169
              ·
                by_cases h_168 : m ≤ 168
                ·
                  have hm_eq : m = 168 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_168
                ·
                  have hm_eq : m = 169 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_169
              ·
                by_cases h_170 : m ≤ 170
                ·
                  have hm_eq : m = 170 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_170
                ·
                  have hm_eq : m = 171 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_171
            ·
              by_cases h_173 : m ≤ 173
              ·
                by_cases h_172 : m ≤ 172
                ·
                  have hm_eq : m = 172 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_172
                ·
                  have hm_eq : m = 173 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_173
              ·
                by_cases h_174 : m ≤ 174
                ·
                  have hm_eq : m = 174 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_174
                ·
                  by_cases h_175 : m ≤ 175
                  ·
                    have hm_eq : m = 175 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_175
                  ·
                    have hm_eq : m = 176 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_176
        ·
          by_cases h_185 : m ≤ 185
          ·
            by_cases h_180 : m ≤ 180
            ·
              by_cases h_178 : m ≤ 178
              ·
                by_cases h_177 : m ≤ 177
                ·
                  have hm_eq : m = 177 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_177
                ·
                  have hm_eq : m = 178 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_178
              ·
                by_cases h_179 : m ≤ 179
                ·
                  have hm_eq : m = 179 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_179
                ·
                  have hm_eq : m = 180 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_180
            ·
              by_cases h_182 : m ≤ 182
              ·
                by_cases h_181 : m ≤ 181
                ·
                  have hm_eq : m = 181 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_181
                ·
                  have hm_eq : m = 182 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_182
              ·
                by_cases h_183 : m ≤ 183
                ·
                  have hm_eq : m = 183 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_183
                ·
                  by_cases h_184 : m ≤ 184
                  ·
                    have hm_eq : m = 184 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_184
                  ·
                    have hm_eq : m = 185 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_185
          ·
            by_cases h_190 : m ≤ 190
            ·
              by_cases h_187 : m ≤ 187
              ·
                by_cases h_186 : m ≤ 186
                ·
                  have hm_eq : m = 186 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_186
                ·
                  have hm_eq : m = 187 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_187
              ·
                by_cases h_188 : m ≤ 188
                ·
                  have hm_eq : m = 188 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_188
                ·
                  by_cases h_189 : m ≤ 189
                  ·
                    have hm_eq : m = 189 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_189
                  ·
                    have hm_eq : m = 190 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_190
            ·
              by_cases h_192 : m ≤ 192
              ·
                by_cases h_191 : m ≤ 191
                ·
                  have hm_eq : m = 191 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_191
                ·
                  have hm_eq : m = 192 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_192
              ·
                by_cases h_193 : m ≤ 193
                ·
                  have hm_eq : m = 193 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_193
                ·
                  by_cases h_194 : m ≤ 194
                  ·
                    have hm_eq : m = 194 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_194
                  ·
                    have hm_eq : m = 195 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_195
      ·
        by_cases h_214 : m ≤ 214
        ·
          by_cases h_204 : m ≤ 204
          ·
            by_cases h_199 : m ≤ 199
            ·
              by_cases h_197 : m ≤ 197
              ·
                by_cases h_196 : m ≤ 196
                ·
                  have hm_eq : m = 196 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_196
                ·
                  have hm_eq : m = 197 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_197
              ·
                by_cases h_198 : m ≤ 198
                ·
                  have hm_eq : m = 198 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_198
                ·
                  have hm_eq : m = 199 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_199
            ·
              by_cases h_201 : m ≤ 201
              ·
                by_cases h_200 : m ≤ 200
                ·
                  have hm_eq : m = 200 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_200
                ·
                  have hm_eq : m = 201 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_201
              ·
                by_cases h_202 : m ≤ 202
                ·
                  have hm_eq : m = 202 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_202
                ·
                  by_cases h_203 : m ≤ 203
                  ·
                    have hm_eq : m = 203 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_203
                  ·
                    have hm_eq : m = 204 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_204
          ·
            by_cases h_209 : m ≤ 209
            ·
              by_cases h_206 : m ≤ 206
              ·
                by_cases h_205 : m ≤ 205
                ·
                  have hm_eq : m = 205 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_205
                ·
                  have hm_eq : m = 206 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_206
              ·
                by_cases h_207 : m ≤ 207
                ·
                  have hm_eq : m = 207 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_207
                ·
                  by_cases h_208 : m ≤ 208
                  ·
                    have hm_eq : m = 208 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_208
                  ·
                    have hm_eq : m = 209 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_209
            ·
              by_cases h_211 : m ≤ 211
              ·
                by_cases h_210 : m ≤ 210
                ·
                  have hm_eq : m = 210 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_210
                ·
                  have hm_eq : m = 211 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_211
              ·
                by_cases h_212 : m ≤ 212
                ·
                  have hm_eq : m = 212 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_212
                ·
                  by_cases h_213 : m ≤ 213
                  ·
                    have hm_eq : m = 213 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_213
                  ·
                    have hm_eq : m = 214 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_214
        ·
          by_cases h_223 : m ≤ 223
          ·
            by_cases h_218 : m ≤ 218
            ·
              by_cases h_216 : m ≤ 216
              ·
                by_cases h_215 : m ≤ 215
                ·
                  have hm_eq : m = 215 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_215
                ·
                  have hm_eq : m = 216 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_216
              ·
                by_cases h_217 : m ≤ 217
                ·
                  have hm_eq : m = 217 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_217
                ·
                  have hm_eq : m = 218 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_218
            ·
              by_cases h_220 : m ≤ 220
              ·
                by_cases h_219 : m ≤ 219
                ·
                  have hm_eq : m = 219 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_219
                ·
                  have hm_eq : m = 220 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_220
              ·
                by_cases h_221 : m ≤ 221
                ·
                  have hm_eq : m = 221 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_221
                ·
                  by_cases h_222 : m ≤ 222
                  ·
                    have hm_eq : m = 222 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_222
                  ·
                    have hm_eq : m = 223 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_223
          ·
            by_cases h_228 : m ≤ 228
            ·
              by_cases h_225 : m ≤ 225
              ·
                by_cases h_224 : m ≤ 224
                ·
                  have hm_eq : m = 224 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_224
                ·
                  have hm_eq : m = 225 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_225
              ·
                by_cases h_226 : m ≤ 226
                ·
                  have hm_eq : m = 226 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_226
                ·
                  by_cases h_227 : m ≤ 227
                  ·
                    have hm_eq : m = 227 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_227
                  ·
                    have hm_eq : m = 228 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_228
            ·
              by_cases h_230 : m ≤ 230
              ·
                by_cases h_229 : m ≤ 229
                ·
                  have hm_eq : m = 229 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_229
                ·
                  have hm_eq : m = 230 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_230
              ·
                by_cases h_231 : m ≤ 231
                ·
                  have hm_eq : m = 231 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_231
                ·
                  by_cases h_232 : m ≤ 232
                  ·
                    have hm_eq : m = 232 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_232
                  ·
                    have hm_eq : m = 233 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_233
    ·
      by_cases h_270 : m ≤ 270
      ·
        by_cases h_251 : m ≤ 251
        ·
          by_cases h_242 : m ≤ 242
          ·
            by_cases h_237 : m ≤ 237
            ·
              by_cases h_235 : m ≤ 235
              ·
                by_cases h_234 : m ≤ 234
                ·
                  have hm_eq : m = 234 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_234
                ·
                  have hm_eq : m = 235 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_235
              ·
                by_cases h_236 : m ≤ 236
                ·
                  have hm_eq : m = 236 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_236
                ·
                  have hm_eq : m = 237 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_237
            ·
              by_cases h_239 : m ≤ 239
              ·
                by_cases h_238 : m ≤ 238
                ·
                  have hm_eq : m = 238 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_238
                ·
                  have hm_eq : m = 239 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_239
              ·
                by_cases h_240 : m ≤ 240
                ·
                  have hm_eq : m = 240 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_240
                ·
                  by_cases h_241 : m ≤ 241
                  ·
                    have hm_eq : m = 241 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_241
                  ·
                    have hm_eq : m = 242 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_242
          ·
            by_cases h_246 : m ≤ 246
            ·
              by_cases h_244 : m ≤ 244
              ·
                by_cases h_243 : m ≤ 243
                ·
                  have hm_eq : m = 243 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_243
                ·
                  have hm_eq : m = 244 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_244
              ·
                by_cases h_245 : m ≤ 245
                ·
                  have hm_eq : m = 245 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_245
                ·
                  have hm_eq : m = 246 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_246
            ·
              by_cases h_248 : m ≤ 248
              ·
                by_cases h_247 : m ≤ 247
                ·
                  have hm_eq : m = 247 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_247
                ·
                  have hm_eq : m = 248 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_248
              ·
                by_cases h_249 : m ≤ 249
                ·
                  have hm_eq : m = 249 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_249
                ·
                  by_cases h_250 : m ≤ 250
                  ·
                    have hm_eq : m = 250 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_250
                  ·
                    have hm_eq : m = 251 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_251
        ·
          by_cases h_260 : m ≤ 260
          ·
            by_cases h_255 : m ≤ 255
            ·
              by_cases h_253 : m ≤ 253
              ·
                by_cases h_252 : m ≤ 252
                ·
                  have hm_eq : m = 252 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_252
                ·
                  have hm_eq : m = 253 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_253
              ·
                by_cases h_254 : m ≤ 254
                ·
                  have hm_eq : m = 254 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_254
                ·
                  have hm_eq : m = 255 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_255
            ·
              by_cases h_257 : m ≤ 257
              ·
                by_cases h_256 : m ≤ 256
                ·
                  have hm_eq : m = 256 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_256
                ·
                  have hm_eq : m = 257 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_257
              ·
                by_cases h_258 : m ≤ 258
                ·
                  have hm_eq : m = 258 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_258
                ·
                  by_cases h_259 : m ≤ 259
                  ·
                    have hm_eq : m = 259 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_259
                  ·
                    have hm_eq : m = 260 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_260
          ·
            by_cases h_265 : m ≤ 265
            ·
              by_cases h_262 : m ≤ 262
              ·
                by_cases h_261 : m ≤ 261
                ·
                  have hm_eq : m = 261 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_261
                ·
                  have hm_eq : m = 262 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_262
              ·
                by_cases h_263 : m ≤ 263
                ·
                  have hm_eq : m = 263 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_263
                ·
                  by_cases h_264 : m ≤ 264
                  ·
                    have hm_eq : m = 264 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_264
                  ·
                    have hm_eq : m = 265 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_265
            ·
              by_cases h_267 : m ≤ 267
              ·
                by_cases h_266 : m ≤ 266
                ·
                  have hm_eq : m = 266 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_266
                ·
                  have hm_eq : m = 267 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_267
              ·
                by_cases h_268 : m ≤ 268
                ·
                  have hm_eq : m = 268 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_268
                ·
                  by_cases h_269 : m ≤ 269
                  ·
                    have hm_eq : m = 269 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_269
                  ·
                    have hm_eq : m = 270 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_270
      ·
        by_cases h_289 : m ≤ 289
        ·
          by_cases h_279 : m ≤ 279
          ·
            by_cases h_274 : m ≤ 274
            ·
              by_cases h_272 : m ≤ 272
              ·
                by_cases h_271 : m ≤ 271
                ·
                  have hm_eq : m = 271 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_271
                ·
                  have hm_eq : m = 272 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_272
              ·
                by_cases h_273 : m ≤ 273
                ·
                  have hm_eq : m = 273 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_273
                ·
                  have hm_eq : m = 274 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_274
            ·
              by_cases h_276 : m ≤ 276
              ·
                by_cases h_275 : m ≤ 275
                ·
                  have hm_eq : m = 275 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_275
                ·
                  have hm_eq : m = 276 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_276
              ·
                by_cases h_277 : m ≤ 277
                ·
                  have hm_eq : m = 277 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_277
                ·
                  by_cases h_278 : m ≤ 278
                  ·
                    have hm_eq : m = 278 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_278
                  ·
                    have hm_eq : m = 279 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_279
          ·
            by_cases h_284 : m ≤ 284
            ·
              by_cases h_281 : m ≤ 281
              ·
                by_cases h_280 : m ≤ 280
                ·
                  have hm_eq : m = 280 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_280
                ·
                  have hm_eq : m = 281 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_281
              ·
                by_cases h_282 : m ≤ 282
                ·
                  have hm_eq : m = 282 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_282
                ·
                  by_cases h_283 : m ≤ 283
                  ·
                    have hm_eq : m = 283 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_283
                  ·
                    have hm_eq : m = 284 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_284
            ·
              by_cases h_286 : m ≤ 286
              ·
                by_cases h_285 : m ≤ 285
                ·
                  have hm_eq : m = 285 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_285
                ·
                  have hm_eq : m = 286 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_286
              ·
                by_cases h_287 : m ≤ 287
                ·
                  have hm_eq : m = 287 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_287
                ·
                  by_cases h_288 : m ≤ 288
                  ·
                    have hm_eq : m = 288 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_288
                  ·
                    have hm_eq : m = 289 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_289
        ·
          by_cases h_298 : m ≤ 298
          ·
            by_cases h_293 : m ≤ 293
            ·
              by_cases h_291 : m ≤ 291
              ·
                by_cases h_290 : m ≤ 290
                ·
                  have hm_eq : m = 290 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_290
                ·
                  have hm_eq : m = 291 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_291
              ·
                by_cases h_292 : m ≤ 292
                ·
                  have hm_eq : m = 292 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_292
                ·
                  have hm_eq : m = 293 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_293
            ·
              by_cases h_295 : m ≤ 295
              ·
                by_cases h_294 : m ≤ 294
                ·
                  have hm_eq : m = 294 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_294
                ·
                  have hm_eq : m = 295 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_295
              ·
                by_cases h_296 : m ≤ 296
                ·
                  have hm_eq : m = 296 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_296
                ·
                  by_cases h_297 : m ≤ 297
                  ·
                    have hm_eq : m = 297 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_297
                  ·
                    have hm_eq : m = 298 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_298
          ·
            by_cases h_303 : m ≤ 303
            ·
              by_cases h_300 : m ≤ 300
              ·
                by_cases h_299 : m ≤ 299
                ·
                  have hm_eq : m = 299 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_299
                ·
                  have hm_eq : m = 300 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_300
              ·
                by_cases h_301 : m ≤ 301
                ·
                  have hm_eq : m = 301 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_301
                ·
                  by_cases h_302 : m ≤ 302
                  ·
                    have hm_eq : m = 302 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_302
                  ·
                    have hm_eq : m = 303 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_303
            ·
              by_cases h_305 : m ≤ 305
              ·
                by_cases h_304 : m ≤ 304
                ·
                  have hm_eq : m = 304 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_304
                ·
                  have hm_eq : m = 305 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_305
              ·
                by_cases h_306 : m ≤ 306
                ·
                  have hm_eq : m = 306 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_R3_H2_R1_H1.h_306
                ·
                  by_cases h_307 : m ≤ 307
                  ·
                    have hm_eq : m = 307 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_307
                  ·
                    have hm_eq : m = 308 := by omega
                    subst hm_eq
                    exact OMA.OeisA228552_R3_H2_R1_H1.h_308
