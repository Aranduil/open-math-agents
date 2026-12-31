import OMAReductions.R_OeisA228552_conjecture_R3_H1_R1_H1_R1

/-!
Proof of `OeisA228552.conjecture.R3.H1.R1.H1.R1.H1` (for all `8 < m ≤ 158`).

For each `m ∈ {9, ..., 158}`, we prove the `m × m` Hankel matrix
`H_m[t, j] = [2(t+j)+3 prime]` is nonsingular modulo a small prime
`p ∈ {2, 3, 5, 7, 11}` via a Bézout–Padé polynomial identity in `(ZMod p)[X]`:
there exist `U₁, U₂` (degree `≤ m`), `R₁, R₂` (degree `≤ m - 1`), and `c ∈ (ZMod p)ˣ`
such that `X^(2m-1) ∣ Uᵢ S - Rᵢ` and `U₁ R₂ - U₂ R₁ = c X^(2m-1)`.
Any nonzero rational kernel vector clears denominators and divides out `p`
to give a nonzero `Q` (degree `< m`) and `R` (degree `< m - 1`) with
`X^(2m-1) ∣ Q S - R`, forcing `Q Rᵢ = Uᵢ R` and hence `Q c X^(2m-1) = 0`.
Polynomial identities are certified via Kronecker base-`2^w` integer packing
with bitwise lane-bound masks and checked purely by kernel reduction.
-/

namespace OMA.OeisA228552_H1

open scoped BigOperators
open Polynomial

/-! ### Part 1: Fast primality check for odd numbers ≤ 631 -/

private def pMask : ℕ := 0x41a4c90992120182514416894c308a25244b0902d021a6490cb4106c325261940b6894d325a65b7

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
    (n ≤ 23 || n % 23 != 0)

private lemma natPrime_iff_trial {n : ℕ} (hhi : n < 676) :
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
    simp only [isPrimeTrial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rcases h2d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h3d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h5d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h7d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h11d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h13d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h17d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h19d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
    · rcases h23d with h | h <;> [exact Or.inl (by omega); exact Or.inr h]
  · intro ht
    simp only [isPrimeTrial, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h2d⟩, h3d⟩, h5d⟩, h7d⟩, h11d⟩, h13d⟩, h17d⟩, h19d⟩, h23d⟩
    by_contra hnp
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hdvd := Nat.minFac_dvd n
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hlt : Nat.minFac n < n := by
      have := hmin.two_le
      nlinarith
    have hle25 : Nat.minFac n ≤ 25 := by nlinarith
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

private def checkPrimeRange (lo : ℕ) : ℕ → ℕ → Bool
  | 0, mask => if lo < 315 then isPrimeTrial (2 * lo + 3) == mask.testBit 0 else true
  | d + 1, mask =>
    checkPrimeRange lo d mask &&
    checkPrimeRange (lo + (1 <<< d)) d (mask >>> (1 <<< d))

private lemma checkPrimeRange_512 : checkPrimeRange 0 9 pMask = true := by rfl

private lemma checkPrimeRange_sound (d lo mask k : ℕ)
    (h : checkPrimeRange lo d mask = true) (hk : k < 2 ^ d) (hlo : lo + k < 315) :
    isPrimeTrial (2 * (lo + k) + 3) = mask.testBit k := by
  induction d generalizing lo mask k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [checkPrimeRange, show lo < 315 by omega, ↓reduceIte, beq_iff_eq] at h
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

private lemma natPrime_iff_pMask {k : ℕ} (hk : k < 315) :
    Nat.Prime (2 * k + 3) ↔ pMask.testBit k = true := by
  have heq : isPrimeTrial (2 * k + 3) = pMask.testBit k := by
    simpa using checkPrimeRange_sound 9 0 pMask k checkPrimeRange_512 (by omega) (by omega)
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

private def SFull (w : ℕ) : ℕ := encodeBitsPow w 9 pMask

private lemma decode_SMask {w m : ℕ} (hw : 0 < w) (hm : m ≤ 158) :
    decode (2 ^ w) (SFull w &&& ((1 <<< (w * (2 * m - 1))) - 1)) =
      ∑ j ∈ Finset.range (2 * m - 1), if Nat.Prime (2 * j + 3) then X ^ j else 0 := by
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
      by_cases hp : Nat.Prime (2 * i + 3)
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
    (hsum : ∀ t < m, ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0) :
    ∃ d : Fin m → ZMod p, d ≠ 0 ∧
      ∀ t < m, ∑ j : Fin m, d j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ZMod p) else 0) = 0 := by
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
      ∑ j : Fin m, a0 j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℤ) else 0) = 0 := by
    intro t ht
    apply Int.cast_injective (α := ℚ)
    push_cast
    calc ∑ j : Fin m, (a0 j : ℚ) * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0)
        = ∑ j : Fin m, (D : ℚ) * (c j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0)) := by
          apply Finset.sum_congr rfl; intro j _; rw [ha0_cast j]; ring
      _ = (D : ℚ) * ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hsum t ht, mul_zero]
  have hred : ∀ (n : ℕ) (a : Fin m → ℤ), ∑ j : Fin m, (a j).natAbs = n → a ≠ 0 →
      (∀ t < m, ∑ j : Fin m, a j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℤ) else 0) = 0) →
      ∃ d : Fin m → ZMod p, d ≠ 0 ∧
        ∀ t < m, ∑ j : Fin m, d j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ZMod p) else 0) = 0 := by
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
            ∑ j : Fin m, a' j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℤ) else 0) = 0 := by
          intro t ht
          have h := hasum t ht
          have hmul : (p : ℤ) * ∑ j : Fin m, a' j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℤ) else 0) = 0 := by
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
      U1 * (∑ k ∈ Finset.range (2 * m - 1), if Nat.Prime (2 * k + 3) then (X : Polynomial (ZMod p)) ^ k else 0) - R1)
    (hdvd2 : X ^ (2 * m - 1) ∣
      U2 * (∑ k ∈ Finset.range (2 * m - 1), if Nat.Prime (2 * k + 3) then (X : Polynomial (ZMod p)) ^ k else 0) - R2)
    (hdet : U1 * R2 - U2 * R1 = C c * X ^ (2 * m - 1)) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 := by
  rintro ⟨cv, hcv_ne, hcv_sum⟩
  set S : Polynomial (ZMod p) :=
    ∑ k ∈ Finset.range (2 * m - 1), if Nat.Prime (2 * k + 3) then X ^ k else 0
  have hred : ∀ t < m,
      ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 := by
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
          d j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ZMod p) else 0) := by
      intro j
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      have hle : m - 1 - j.val ≤ k := by omega
      rw [if_pos hle]
      congr 1
      have hidx : k - (m - 1 - j.val) = t + j.val := by have := j.isLt; omega
      rw [hidx]
      simp only [S, finsetSum_coeff]
      rw [Finset.sum_eq_single (t + j.val)]
      · by_cases hp : Nat.Prime (2 * (t + j.val) + 3) <;> simp [hp, coeff_X_pow]
      · intro b _ hbi
        by_cases hp : Nat.Prime (2 * b + 3) <;> simp [hp, coeff_X_pow, Ne.symm hbi]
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

private def sfull_9 : ℕ := 0x40000000000001008000200000040000008040000008000001000000000008000001008000001000000200000000001000000200000000000000000001008000000000000200000040001000000001000040000000040000000000001000040200008000000008000001000040000008040000000000201000000000008000000008000200000000200000040001000000200000040000000040000008000201000000000008000001000000000000000200008040001000000000000000200000000001008000200000040200000040000008000001000000000008040000008000201000040000000000001000000000000040200008040000000000201000000200000040001000000200000040200000000001008000001000040000000000000008000201000040200008000000008000001000040000008040001000000201000000200000040001008000200000040200000040001008000201000040201
private def sfull_11 : ℕ := 0x400000000000000010020000080000000400000002004000000020000000100000000000002000000010020000000100000000800000000000010000000080000000000000000000000010020000000000000000800000004000010000000000100000400000000004000000000000000100000400800002000000000020000000100000400000002004000000000000080100000000000002000000000020000080000000000800000004000010000000080000000400000000004000000020000080100000000000002000000010000000000000000000800002004000010000000000000000000800000000000010020000080000000400800000004000000020000000100000000000002004000000020000080100000400000000000000010000000000000000400800002004000000000000080100000000800000004000010000000080000000400800000000000010020000000100000400000000000000000020000080100000400800002000000000020000000100000400000002004000010000000080100000000800000004000010020000080000000400800000004000010020000080100000400801
private def sfull_13 : ℕ := 0x4000000000000000000100080000020000000004000000000800400000000080000000010000000000000000800000000100080000000010000000002000000000000000100000000020000000000000000000000000000100080000000000000000002000000000400000100000000000010000004000000000000400000000000000000010000004002000000800000000000080000000010000004000000000800400000000000000020010000000000000000800000000000080000020000000000002000000000400000100000000020000000004000000000000400000000080000020010000000000000000800000000100000000000000000000002000000800400000100000000000000000000002000000000000000100080000020000000004002000000000400000000080000000010000000000000000800400000000080000020010000004000000000000000000100000000000000000004002000000800400000000000000020010000000002000000000400000100000000020000000004002000000000000000100080000000010000004000000000000000000000080000020010000004002000000800000000000080000000010000004000000000800400000100000000020010000000002000000000400000100080000020000000004002000000000400000100080000020010000004002001
private def sfull_15 : ℕ := 0x40000000000000000000001000200000008000000000040000000000200040000000000200000000001000000000000000000200000000001000200000000001000000000008000000000000000001000000000008000000000000000000000000000000001000200000000000000000000008000000000040000001000000000000001000000040000000000000040000000000000000000001000000040008000000200000000000000200000000001000000040000000000200040000000000000000008001000000000000000000200000000000000200000008000000000000008000000000040000001000000000008000000000040000000000000040000000000200000008001000000000000000000200000000001000000000000000000000000008000000200040000001000000000000000000000000008000000000000000001000200000008000000000040008000000000040000000000200000000001000000000000000000200040000000000200000008001000000040000000000000000000001000000000000000000000040008000000200040000000000000000008001000000000008000000000040000001000000000008000000000040008000000000000000001000200000000001000000040000000000000000000000000200000008001000000040008000000200000000000000200000000001000000040000000000200040000001000000000008001000000000008000000000040000001000200000008000000000040008000000000040000001000200000008001000000040008001
private def sfull_16 : ℕ := 0x100000000000000000000000100010000000100000000000100000000000100010000000000010000000000010000000000000000000100000000000100010000000000010000000000010000000000000000000100000000000100000000000000000000000000000000000100010000000000000000000000010000000000010000000100000000000000010000000100000000000000010000000000000000000000010000000100010000000100000000000000010000000000010000000100000000000100010000000000000000000100010000000000000000000100000000000000010000000100000000000000010000000000010000000100000000000100000000000100000000000000010000000000010000000100010000000000000000000100000000000100000000000000000000000000010000000100010000000100000000000000000000000000010000000000000000000100010000000100000000000100010000000000010000000000010000000000010000000000000000000100010000000000010000000100010000000100000000000000000000000100000000000000000000000100010000000100010000000000000000000100010000000000010000000000010000000100000000000100000000000100010000000000000000000100010000000000010000000100000000000000000000000000010000000100010000000100010000000100000000000000010000000000010000000100000000000100010000000100000000000100010000000000010000000000010000000100010000000100000000000100010000000000010000000100010000000100010000000100010001

private lemma SFull_9_eq : SFull 9 = sfull_9 := by rfl
private lemma SFull_11_eq : SFull 11 = sfull_11 := by rfl
private lemma SFull_13_eq : SFull 13 = sfull_13 := by rfl
private lemma SFull_15_eq : SFull 15 = sfull_15 := by rfl
private lemma SFull_16_eq : SFull 16 = sfull_16 := by rfl

private def checkCert (sf m p w rp rk rh rkd c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d : ℕ) : Bool :=
  let N := 2 * m - 1
  let s := sf &&& ((1 <<< (w * N)) - 1)
  (0 < c) && (c < p) &&
  checkMaskP w rp (p) (m + 1) u1 &&
  checkMaskP w rp (p) (m + 1) u2 &&
  checkMaskP w rp (p) m r1 &&
  checkMaskP w rp (p) m r2 &&
  checkMaskR w rk N k1 &&
  checkMaskR w rk N k2 &&
  checkMaskR w rh m h1 &&
  checkMaskR w rh m h2 &&
  checkMaskR w rkd (2 * m) k1d &&
  checkMaskR w rkd (2 * m) k2d &&
  (u1 * s == r1 + p * k1 + (h1 <<< (w * N))) &&
  (u2 * s == r2 + p * k2 + (h2 <<< (w * N))) &&
  (u1 * r2 + p * k1d == u2 * r1 + p * k2d + (c <<< (w * N)))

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
    {sf m p w rp rk rh rkd c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d : ℕ} [Fact p.Prime]
    (hm_lo : 0 < m) (hm_hi : m ≤ 158)
    (hw : 0 < w) (hrp : rp < w) (hrk : rk ≤ w) (hrh : rh ≤ w) (hrkd : rkd ≤ w)
    (hp_le : p ≤ 2 ^ rp)
    (hb_k : (p - 1) + p * (2 ^ rk - 1) < 2 ^ w)
    (hb_us : (m + 1) * (p - 1) < 2 ^ w)
    (hb_h : 2 ^ rh ≤ 2 ^ w)
    (hb_det : (p - 1) + m * ((p - 1) * (p - 1)) + p * (2 ^ rkd - 1) < 2 ^ w)
    (hsf : SFull w = sf)
    (hcheck : checkCert sf m p w rp rk rh rkd c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hB : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by omega)
  set N := 2 * m - 1
  set s := sf &&& ((1 <<< (w * N)) - 1)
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
  have hS_eq : decode (2 ^ w) s = ∑ j ∈ Finset.range N, if Nat.Prime (2 * j + 3) then X ^ j else 0 := by
    simpa [s, hsf] using decode_SMask hw hm_hi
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
      ∑ k ∈ Finset.range N, if Nat.Prime (2 * k + 3) then (X : Polynomial (ZMod p)) ^ k else 0 := by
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
      rw [← hlhs, heqdet, hrhs]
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

private lemma cert_p2 (m c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 158)
    (hcheck : checkCert sfull_9 m 2 9 1 7 8 7 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert _ m 2 9 1 7 8 7 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_9_eq hcheck

private lemma cert_p3 (m c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 158)
    (hcheck : checkCert sfull_11 m 3 11 2 7 9 8 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert _ m 3 11 2 7 9 8 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_11_eq hcheck

private lemma cert_p5 (m c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 158)
    (hcheck : checkCert sfull_13 m 5 13 3 7 10 9 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert _ m 5 13 3 7 10 9 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_13_eq hcheck

private lemma cert_p7 (m c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 158)
    (hcheck : checkCert sfull_15 m 7 15 3 8 10 10 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert _ m 7 15 3 8 10 10 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_15_eq hcheck

private lemma cert_p11 (m c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d : ℕ)
    (hm_lo : 0 < m) (hm_hi : m ≤ 158)
    (hcheck : checkCert sfull_16 m 11 16 4 8 11 11 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d = true) :
    ¬ ∃ cv : Fin m → ℚ, cv ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, cv j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  @no_short_fit_of_cert _ m 11 16 4 8 11 11 c u1 r1 k1 h1 u2 r2 k2 h2 k1d k2d ⟨by decide⟩
    hm_lo hm_hi (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by decide) (by omega) SFull_16_eq hcheck

private lemma h_9 : ¬ ∃ cv : Fin 9 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 9, cv j ≠ 0 → t + j.val < 2 * 9 - 1) →
      ∑ j : Fin 9, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 9 1
    0x1008040000000000000 0x1000040000000000000
    0x1008040201008040201008000000000000000 0x202010040201
    0x200000000201008000201 0x8040201000000001
    0x1008080401010080402008040401008040200 0x40200000080403
    0x200000000000000000200000000000000000000 0x40201000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_10 : ¬ ∃ cv : Fin 10 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 10, cv j ≠ 0 → t + j.val < 2 * 10 - 1) →
      ∑ j : Fin 10, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 10 1
    0x1008000201008000201 0x200000040201000000001
    0x80401010080402010080403010040401008040200 0x402000100c0401
    0x40000000040201000040200 0x1008040200000000200
    0x80201010080202010080401008080201008040000 0x1000000202008040403
    0x8000000000000000000040000000000000000000000 0x201000000201000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_11 : ¬ ∃ cv : Fin 11 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 11, cv j ≠ 0 → t + j.val < 2 * 11 - 1) →
      ∑ j : Fin 11, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 11 4
    0x400800000080100000020008004004001 0x800000100180100020000020010006001
    0x20010004004002000800c004001001800800400200080040020010000000000000 0x20050020008012004002003000c006
    0x18000006001000800c006004001000c008000 0x800000100080060040020008008000
    0x2001800c004003001800c006003002000c006003001000c0040010008004000000 0xc006003003800800e00a0058030018010
    0x40000008000006001000000c000004002000000600500200100040040018004000000 0x40000000008000002000000000400000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_12 : ¬ ∃ cv : Fin 12 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 12, cv j ≠ 0 → t + j.val < 2 * 12 - 1) →
      ∑ j : Fin 12, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p7 12 6
    0x800000020001000400100018003000000040018005 0xc00100018004000200000000002000800080008005
    0x800100020006000800100020004000c0018002000400080010002000400080010001000000040008000 0x100000008000a00180068006001a0030006800e
    0x60006000400300000002000000180040006000c0018000 0x80030004000600180030003000400180018000
    0xc00100020006000800180030004000c0018003000600080010001000200040008001000200000000000 0xc000c003800f0008003800480050022003c0078011
    0xc00180020007000600000000000000000000000005000000000000000000000000000002000000000000000 0x40018003000200080010000000800240030008000c001c00080000002000c0000000
    (by decide) (by decide) (by rfl)

private lemma h_13 : ¬ ∃ cv : Fin 13 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 13, cv j ≠ 0 → t + j.val < 2 * 13 - 1) →
      ∑ j : Fin 13, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 13 2
    0x10040040000000000401001 0x1004004000010040040000200000400001
    0x1002004010020020040080100400800801002004010020020040080000200400800 0x80200400c01802
    0x801000008008020040040100100400800802 0x2008010020040040100100400800002
    0x30060100180400600c0200300801002004006010018030060080100200200400800 0x4008010080080280600802403808
    0x801002004010030060080100200401001803002000000000020000000000000000000 0x200000800
    (by decide) (by decide) (by rfl)

private lemma h_14 : ¬ ∃ cv : Fin 14 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 14, cv j ≠ 0 → t + j.val < 2 * 14 - 1) →
      ∑ j : Fin 14, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 14 1
    0x1008000201008000201000000000 0x200000040201000000001000000000
    0x80402008080401010080402010080403010040401008040200000000000 0x40200010080403018100603
    0x40000000000000000000201000040201 0x1000040001008000001000040001
    0x40202008080401010080201010080201008040401008080401008040200 0x1000000200008040001008040203
    0x8000000000000000000000000000000000000040000000000000000000000 0x201010000202008000001008000000008000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_15 : ¬ ∃ cv : Fin 15 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 15, cv j ≠ 0 → t + j.val < 2 * 15 - 1) →
      ∑ j : Fin 15, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 15 1
    0x40200008040000008040200000040201 0x40201008040000008000200000040001
    0x20180804030100806030180c04020200c0402010080402010080201008040200 0x2010000804000100c04040180c0a03
    0x8040001008000201008040200008000001 0x1008000001008000200008040201
    0x40100808020101004030200806040180c08020100c0402010040201000000000 0x40200010080003018080a04018180604
    0x201008040201008040202010000201000000000000000000000000000000000000 0x201000000201008040001008040200
    (by decide) (by decide) (by rfl)

private lemma h_16 : ¬ ∃ cv : Fin 16 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 16, cv j ≠ 0 → t + j.val < 2 * 16 - 1) →
      ∑ j : Fin 16, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 16 2
    0x200400002000000010000000040080000200400800 0x400400801004000010000020040000200000800800
    0x4010020020080100100400c008020060040100300200801001002008008010020040080000200000000 0x802002008018010040140080201000802008
    0x200400401002000000000020040040100200400000801 0x1004008000020040000100200000801001
    0xc0200300601002003008010020050060100280400801002003004008018030040080100100200000000 0x802003006018020010080180380901002c06006
    0x40080100300800801002004008018020060180180200800800002000000010010020000080000000000000 0x1000000000000000000000000000200000000
    (by decide) (by decide) (by rfl)

private lemma h_17 : ¬ ∃ cv : Fin 17 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 17, cv j ≠ 0 → t + j.val < 2 * 17 - 1) →
      ∑ j : Fin 17, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 17 1
    0x400802000008000020000080100000000400801 0x200200400800004004000000000000080200400001001
    0x200400c010020060080180200400c0100300600c0100200600c0180300200c010020040080080000000400000 0x8010040040200300800c0280600601404007
    0x80100400400800000000008010040040080100000801000 0x1001002000008010000040080000200401000
    0x200400c0180200600c0100300600c0200300600c0180300800c00802004008018020040080080100200400000 0x10020080100300600c018030060100200600e01c04808
    0x80100400801002002004000010000040000300200c0180200000000002000004000010000040180100000400000 0x801000002000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_18 : ¬ ∃ cv : Fin 18 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 18, cv j ≠ 0 → t + j.val < 2 * 18 - 1) →
      ∑ j : Fin 18, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 18 4
    0x80000020004002004000000400800300180000040040010000008001 0x6003002000c004002001800c00000200180000060020008000000001
    0x10006004001800c00a00300180100080030020014008004002001000a0030018010006003001800800800300080080040010008004002000 0x400000200020050048014012009005003001600b005005c01e00f
    0x80060000010010000000001800000800100180100000030008010008004 0x30008004004004001000c00800000080000040020020008006004
    0x14006003002800c0080050018010008004002001400a00400300100080040020014006002002000c006004001800c0040020008008002000 0x40030010014008004004801800400f004001c01800d006803402a010
    0x1000c002004001800c004002000000400600000200140060000010004000002000000c000000001000000000000000000000000000000000000 0x8000000000000000000000300000000020000008000008003000001400400300080040040050018008006000
    (by decide) (by decide) (by rfl)

private lemma h_19 : ¬ ∃ cv : Fin 19 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 19, cv j ≠ 0 → t + j.val < 2 * 19 - 1) →
      ∑ j : Fin 19, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 19 1
    0x40200008040000008040200000040201000000000 0x40201008040000008000200000040001000000000
    0x20100c04020180804030100806030180c04020200c0402010080402010080201008040200000000000 0x1010040403008080803018140602028180a05
    0x8040001008040001000000200000040201000040201 0x1008040200000040200000040001000040001
    0x30181006030180808030101006030201006040280c06030100c0402010080402010080401008040200 0x202008080602018100601028100205028100c06
    0x201008040201000040200000000000008040000000040001000000000000000000000000000000000000 0x1000000000008000000000040000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_20 : ¬ ∃ cv : Fin 20 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 20, cv j ≠ 0 → t + j.val < 2 * 20 - 1) →
      ∑ j : Fin 20, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 20 1
    0x40000008040200008000001000040201 0x8040200000040201000000200008040201000040001
    0x802030100804020100806020100802030100806020100804020180c0202018080402008040201008040200 0x2000000804010100c0403020080406
    0x1008000201008000200000040000008040200008040200 0x201008040000008040000008000200008000200
    0xc06030200c06030101006020200c06040200c08050180c0602018080402010080402010080201008040000 0x80400020180804040100c0a03008180a02028180a07
    0x80402010080804020080404010080402020100c0203018000000008000200000040201008040000000000000 0x0
    (by decide) (by decide) (by rfl)

private lemma h_21 : ¬ ∃ cv : Fin 21 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 21, cv j ≠ 0 → t + j.val < 2 * 21 - 1) →
      ∑ j : Fin 21, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 21 1
    0x8000001008040001000000200008040200 0x1008040000008040200000040001008040200008000200
    0x30100406020100804020100c04020100406020100c0402010080403018040403010080401008040201008040000 0x40001008040602010080603018140603
    0x201000040201000000000000040201000040000008000201 0x8000001008040200008000201008000200000000001
    0x30101006020200c04020180c06040100c08020201006040100c06020080804010100c0202008040201008040200 0x10080404010180c0402018080804020080a04020140806
    0x201008040202010040201008040202008040201010040200000000000000040200008000200008040001000000000 0x200000000001000040000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_22 : ¬ ∃ cv : Fin 22 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 22, cv j ≠ 0 → t + j.val < 2 * 22 - 1) →
      ∑ j : Fin 22, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 22 1
    0x8020020080080200200801000002008008010040080100000400001000 0x10020020080080000000401002000004010000040000000200200801000
    0x100280400a0140200400c010028040080140200500a0140280500c014028060080140200400a0100180200800c010030040080100000200000000 0x4010020080080280500e01c03807010024060090140380480d
    0x4010000000040100200400801002002008008000040080100200000800801 0x20000080000200200801001004004008020000000000200000401001
    0x140280500a0140200500c0180200500a0140300400a0180280600c0180300500c0140300400a0140180400600c0180200600c0100100200400000 0x20080080200200c0300600a01c038080180280400b0180340700b
    0x20080080000200000800006004008000000040000000000401802004008000010020040000200000801801002000008030000080000100200000000 0x10000000100000000000000000000020000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_23 : ¬ ∃ cv : Fin 23 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 23, cv j ≠ 0 → t + j.val < 2 * 23 - 1) →
      ∑ j : Fin 23, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 23 4
    0x600200100080040030010004000002001000800200000200040060000010010004004 0xc00000300080080040030000008000002002000800800300180000020000018000002004
    0x3002000c00800500200100080040028014006004002001000a004002001000a005002001400a005002800c008003002000c006003001000c00400200180080040020008008002000 0x18008004005002002000c005004002c01400b005002402400e006803401e016
    0x1000000600300180040000040000008006003001801000200200100080000030020010000002 0x400100080080020000000008000001002001000400000200100080030018004004002
    0x4002001400a0050020018008005002801000a005002801400a005002801400a006003001400c006002001000a0050020010008004001800c00400300100040020020008004000000 0x40000018014006006001802800c007005802c01e00e006004402200e00b8040028019
    0x40000018004006002001000c004004001801400a008002002400c0060018004000005001800c00000500300040000000008004004000000000000000000000000000000000000000000 0x400000000000000040000008006006003001800a0020000000004000
    (by decide) (by decide) (by rfl)

private lemma h_24 : ¬ ∃ cv : Fin 24 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 24, cv j ≠ 0 → t + j.val < 2 * 24 - 1) →
      ∑ j : Fin 24, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 24 1
    0x8000000000000001008040201008040001008000000000000001 0x8040001008000200008000201008040001000000201000040201
    0x806020180c04030100804030180806030100c06030180806030100806030100c06030180c0402008040201008000000000000000 0x80000010000400010100804030180c06050280c0c04
    0x1008000201008000000000000201008000200000040001008000000 0x40000008040201000040001008040001000000000008000000
    0xc04030180808030101006020100c0603020080604010100803020080603010040402008080601010040201008040201000000000 0x1008000402010080203018080604018100a04010180805
    0x8040001010040201008040002008040001008000001000000201010000401000000201008080401008000201008040201000000000 0x40000008000000000000000000040000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_25 : ¬ ∃ cv : Fin 25 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 25, cv j ≠ 0 → t + j.val < 2 * 25 - 1) →
      ∑ j : Fin 25, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 25 4
    0x1000000c008004001800c0020000008008008004000000400200200080100060010020004002004 0x10000008008004001000c004004000800c002003001800000000200100000060000008004000004
    0x40028014006004002801000c006002001800a0030030018008006002801000a006002801800e004003001c008006002800c008003001801000a002001001000400300180080040020008004002000 0x400000300200140060060030010010009006003001200a008004001a015009803802a013
    0x2000002001000800300000080000010020010008002001800400200100000100040020000004000000 0x800c0060010018000000001000000c004002000800000400200100100080030008004000000
    0x4002001000800400280140080060020010008004002801400a0040028014008006002801400c00500300140080040020010006004002000c006002001000800200100080040000000000000000000 0x8000008004002800c008007002002401000e006002002000e0080048020014009004c026018
    0x2000000800400400300180100060020030018010008003801c00c007003002000a0020000000000000001800400000200000000000000000000000000000000000000000000000000000000000000000 0x80080040050000000000000003800400a0020010010002007002001800c00600280080060010008000000000
    (by decide) (by decide) (by rfl)

private lemma h_26 : ¬ ∃ cv : Fin 26 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 26, cv j ≠ 0 → t + j.val < 2 * 26 - 1) →
      ∑ j : Fin 26, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 26 2
    0x800002008000000020040100000200800000000008010010040000000100000401001 0x1002002004000010040080100100400000801000004000010020040080000000400001
    0x1001803008008018040060140180200a00c0180500800c018040060100280300a010010040080100200300600c0180200601000802006008018020020040080100200400800 0x10020040200200200c01803008014028040080100380600c0380380501201c0480b
    0x800800000008008010020040080100400401000002004008010000040100200000000000 0x1000004000010040040080200200801001000000000010000080080200000000000
    0xc0180400800c020040080100180400a01001804008010028040060140200400a0140200400a010020030060100180200600801002004008010010020040080000000000000 0x1003002008018030040180200300a01c0380600e018058060120200480b01c0300380d
    0x400800801002008018030060080100400600c0180100600c0180400200c0100300200000801000000000000000000000000000000000002004000000000000000000000000000 0x2000000010000040000100400c01000000000000010020040080000000000000
    (by decide) (by decide) (by rfl)

private lemma h_27 : ¬ ∃ cv : Fin 27 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 27, cv j ≠ 0 → t + j.val < 2 * 27 - 1) →
      ∑ j : Fin 27, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 27 1
    0x40001000000201000040200000000200008000201008040001000000001 0x40200000040000000000000000000000008000001008000000000040201
    0x30180808020181006020200c06040181006030181006030200c06050181008030180c08030180c06020100c0602010080402008040201000000000 0x2000100402030080806030101004020200c0405030101003040180a06
    0x8040000008040201008000000000000001000040001000000001008000001 0x200008040200008040201000000000008000000000040201008040201
    0x30180c04030180c04030180c06040180c06030180c06040180c08040200c06030180c0403008040401008080402008080202008000201000000000 0x402010100804030180c0804010080602018080a05028140805020200a05
    0x201000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x10080202010040202008000002010040401010080603010080201008080401008040401008040401008040000000000000
    (by decide) (by decide) (by rfl)

private lemma h_28 : ¬ ∃ cv : Fin 28 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 28, cv j ≠ 0 → t + j.val < 2 * 28 - 1) →
      ∑ j : Fin 28, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 28 1
    0x40200008000001000040000000040000000000200008000201008000201 0x8040200000040200008040201000000001008000201000040201000000001
    0x1006040100c04030180806020200c04030200c06030180c08030180c06040180c06030180c04030100804010100c0401010080402010040401008040200 0x10100404030080c0601018080403018080404008140803030180a05
    0x1008000001008040201000000000000000200008000200000000201000000200 0x40001008040001008040200000000001000000000008040201008040200
    0xc06030180806030180806030180c08030180c06030180c08030181008040180c0603018080601008080201010080401010040401000040200000000000 0x404010080c06030201006040200804030180c0605030140a04030141005
    0x8040200000040201008040200000000201018040002008080202008040001000000000000000000000000200000000200000000000000000000000000000 0x8040202008000200008000000000000001008040002010080201008040000
    (by decide) (by decide) (by rfl)

private lemma h_29 : ¬ ∃ cv : Fin 29 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 29, cv j ≠ 0 → t + j.val < 2 * 29 - 1) →
      ∑ j : Fin 29, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 29 2
    0x200200000800004008008020040080080100400801000002008008020020000080000400800002 0x100400400801002004010000020080100100000401000002000008010040000100000200401002
    0x500c0140300600a0180280600c0100300400c01c0280600a0180300600e0140300700a01c0300700e0100300600c01c0280600a0100200400a00c01803004010010020040040080200200400000 0x80080200800402806008024038070140280580a01a0280680d0100440780c02202807814
    0x80100400800001002008000010020080100100200800802000004010020020080100100000801002 0x200800000004004008020040040100200400400802000004000010000000080200200000802
    0x600e0180280700c0140300600c0180280600c0180300700c0140380700c0200300600e01c0380700e0180300600a01c0280500c01402004008014020030060100200300600c0100100200800800 0x2004018040060180280600e01c030070100200480c00e0380580c01a02c0781201e03808813
    0x8010020040100200200800800002000008010000000000000000000000000000000000020000100000800000801000000008000040040100100200801801004008028020060080100000000801000 0x80080100200c01801000004000010000000000000000000000000000000010000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_30 : ¬ ∃ cv : Fin 30 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 30, cv j ≠ 0 → t + j.val < 2 * 30 - 1) →
      ∑ j : Fin 30, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 30 1
    0x80100000801001004000008020040000080000400400002002004010000020080000100000800002 0x80100200400000002000000020040080000000400000002004000000000020080000200400401002
    0x140280300c014028050080100300400a0100280500a0140200600a0140280500801c0280500c0140300600a014030050080140200400a004020040040100180200400c010020040040080100000400000 0x801002010018040100100380900c020050050100240400a01401c0700b0180380580f
    0x80080100200400801002008008020020000100000200400801002004008010040080100200400001002 0x100200001000004000008020040040000100000000801002008008010020080080000200400802
    0x180300600e0180300600a0180300500c0140280600c0180300600e0180300600e01c0300700c01c0380600c0180300600a01802805008010028030080140200300800c018040060080180200200400800 0x80080300800c0280600a0200300800e020050060140280400a0120280680b01e03008810
    0x2004008010020000000000000400800000000000000000000180100000000000000000010020000040000200000c000050080040100100400c00802004004010010060080100300a00c0180400400001000 0x200000000000004000020000000000000200400000002000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_31 : ¬ ∃ cv : Fin 31 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 31, cv j ≠ 0 → t + j.val < 2 * 31 - 1) →
      ∑ j : Fin 31, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 31 1
    0x201000040000008000200000000200000000001000040001008040001008000000 0x40201000000201000040201008000000008040001008000201008000000008000000
    0x30180c08030200806020180c04030101006020181006030180c06040180c06030200c06030180c0602018080402008080602008080402010080202008040201000000000 0x80402030080808010200c02030180806030100c0802028140807
    0x8040000000040000000000201008040001008000001000040200000040001008040001 0x201008040000000040000000000001008000200008000200000040200000000201
    0x20281004040280c0a040181408030200c06050200808050181808030281406050280c08040101008030281006050200808030080c04020100c0202010040202008040000 0x201008080202010080401010080605010140a05030100807030100c06
    0x201008000000000000000008040201008080401008080404008080200008040400018080402018040404008040201000040000008040000008000000000000000000000000 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000001000000000
    (by decide) (by decide) (by rfl)

private lemma h_32 : ¬ ∃ cv : Fin 32 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 32, cv j ≠ 0 → t + j.val < 2 * 32 - 1) →
      ∑ j : Fin 32, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 32 1
    0x8000200008040001000040201008000001008000201008040001008040200008040001 0x8040001008000200008000201000000000000000001008040001000040201000000201
    0x140805028140805030140a04028140a05020140a05028100c06028140a05030180a06028140c05028140a050201408050200c08040200c08030100c0402018040201008040000 0x40001000040200010000602018100404020100a04038140a06028200c07030241008
    0x1008000000008000000000040201008000201000000200008040000008000201008000200 0x40201008000000008000000000000201000040001000040000008040000000040200
    0xc04050200808050181408030281006040180c0a04010100a030301006050280c0a050181008020201006050200c0a04010100601018080402018040402008040401008000000 0x80400000000400010080406020180c04030100804040280c0c050281c08050401c0807
    0x8040000000000000000000001000000000008000001000040000000000000000000001008000000000000001000000200000000000008000000010000000000000200000000000 0x1000040000000000200000000200008000000008040002008040200000040400000000000008040001008040200000040001000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_33 : ¬ ∃ cv : Fin 33 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 33, cv j ≠ 0 → t + j.val < 2 * 33 - 1) →
      ∑ j : Fin 33, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 33 1
    0x1000040001008000200008040201000000201000040201008000201008040001008000200 0x1008000201000040001000040200000000000000000201008000200008040200000040200
    0x4028100a05028100a06028140805028140a04028140a05020180c05028140a06030140c05028180a05028140a04028100a04018100804018100602018080403008040201008000000 0x80004000100402020000c02040180c0803028100a06028200a060381812060401c1209
    0x201008000201008040001008000000008040201008040200000040000008000001008000001 0x200008000201008000201000040200008000201000040000008040201008040201
    0x4020140804020100a05020100c05028140805028140a04028140a04028180a06030140c07028100a050201006040200c06040180c08020100c0201010040202008000201000000000 0x1008080202008080401018080603018100a070301c0e05038140a05030200c08040281609
    0x201008040202008080201010040200000000000000000001000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x80000010000004000080806030100c04020200c02030180806010100c04020080c0601010080202010040001008000000
    (by decide) (by decide) (by rfl)

private lemma h_34 : ¬ ∃ cv : Fin 34 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 34, cv j ≠ 0 → t + j.val < 2 * 34 - 1) →
      ∑ j : Fin 34, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 34 2
    0x8000040000080100000801001004000000010040000100000000801002000000010000040000080200200401002 0x10010000080080200200401001002008008020040080000200200400802000004008000020000100000200800802
    0x180200500a0140200500a0100300500a0180300600c0140200600c0100300500a0180300400e0180280700a0180380600c0140300400c018020050080100280400800c0280200601401802006008018030040080100200200400800 0x40000300000c008010060080200400800c02006006028030060180180580a0120240500b00a03c0500c
    0x8010020020080080000400400001002008008020000040000000400401002002000008000020080000000200400802 0x40080080100200000801004004008010020000100200000001002002004008010020040080100000400002
    0x100300600801c0300400a0180180600e0140300700a0180380400e0180200600c0140380800a018038050100240280700c0100280600801402803008014018050080080180300601001801004008008020040040080100200400800 0x40080200300800801003002010020050100200500801801c0400b00a0340600b0160340500a01e02c07011
    0x40080100200600c0100400800c0200200800c0200700a010020040060180300200600c0180300a0080080200401801803000000000010080000000000000c000000000040000000400000000000000000000000000000000200400000 0x40000000000800001002000008000040000200000000401001002004010000020000000100000000000
    (by decide) (by decide) (by rfl)

private lemma h_35 : ¬ ∃ cv : Fin 35 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 35, cv j ≠ 0 → t + j.val < 2 * 35 - 1) →
      ∑ j : Fin 35, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 35 2
    0x20000000000200400400002000004008010020000080000400400002004004000010000000000000000800802 0x4000020040040100200000001000002008010010020040100100200400802002000008010020000000100000800002
    0x300a010018060060140200400600c0200300a0100200500801003003008014020040080100200600800c02805008018020050080100280500800c02004004010018030080080100300600801002002008008010020040080100200400800 0x400800000008010028010080100200400a0100200400a0180400800c0380380a0140280500701001c06009
    0x2000008010020040100200200000801002004010000020040100100200401000002008000020020080080100200400801 0x10020000000080200400001000004008008020000000000100200800800000004008000020000100100000001001
    0x600a0140280500c0140280600a0140380600c0140380500c0180300600a0180300500c01c0300600c01c030070100180300600c01c0300500a0140280500a010028040080140200300800c0180300600c010030040080080100200400000 0x40080100400c0100500a0140180400a0140280500a0140300a0120280500c0160280680c0160340680c01e0380880e
    0x8000020040000100600c01001002010010020000040180200601401802004014030030060100200400c01c0180700c0100180500c01c020030060100180200a0080200200a010020000020080100100000c000030000040000100000000000 0x100000000000000000000000000000000000000000800
    (by decide) (by decide) (by rfl)

private lemma h_36 : ¬ ∃ cv : Fin 36 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 36, cv j ≠ 0 → t + j.val < 2 * 36 - 1) →
      ∑ j : Fin 36, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 36 1
    0x60030000004008001000800000000400200000000040018004004001001001000000000200080060030000000002000000800c006000 0x8000006004001000c0080020010000002002000001000400200180040020010010008004003001800c00600200000080000040010004006000
    0x1400a0030030014006006003001000c004001801c00c0030028018008007003000c00e006001801800a00400380180080060030010010007001801c00e0030030018008006002800c00a006002001000a00300200100040040020008004002001000800400100080040020000008004000000 0xc00c0030008020010005002801000c00d002800401600e005803801c00b00b804401001500a00380340130050064034011
    0x4000000c0080000020008004003001000400400300180080020000020000002001002000c000003001000000400100000080080010008010002003 0x100020040008010008001001000c00000300100100080040010010002003002000000600000200080060040020008000004000800c008003
    0x1400c007003001800c007002801c00c004003001c00c0060040018010007003001c00e006003801800a00800400140100080030020010008003802000e006003801400c006002801000c00500200140060030030008006004001800c006003000800c00400100100080040010008004000000 0x8004001801c010004006802001000d002802401400e004803801a00c00c003c01a01e008805402a01800a805c03a00e00f006002e01e
    0x8000006004000801400a0040028008006008000801400800400380000000020000000000000001800c00200200000000000000000000006000000000c00000000000000000000000000000000000000000000000000000000000000004004000000000000000000080100000010000000000000 0x400000000080060000000000000000000800400600700180080000020018000006004004002400a0040020010008007002001400e00400280140080010000000000003001800c0060000000000002000000800c000000
    (by decide) (by decide) (by rfl)

private lemma h_37 : ¬ ∃ cv : Fin 37 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 37, cv j ≠ 0 → t + j.val < 2 * 37 - 1) →
      ∑ j : Fin 37, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 37 1
    0x8000201008040200008040200000040001008040001008000200000040001008040201000040201 0x1000000000000040000000040001000000201008000201000040200008000000008040001000040001
    0x5020140c06028100c04028140806028140c050301c0c05030180a06030100c06028180a07038180c06040180e07020180c040301408040281008050181006020200c04030100c0603010080401008040200 0x402010100c04040100c0804010080603020140a05038181206040180e07028241008
    0x200000040001008000001008000001008000001000040000000040001000000001008040000000040201 0x8000001008000200008000000000040001000000201008000000008000001000040000000040001
    0x30181008030201006030201008030200c0805020100805020100804020100804018140a05020100a050201408040200c06050180c08030100c06030180802020100c0402008080402010040201008040200 0x10080002020080c04000180c04010180c0603010140a030280c0a050301008050301c0e05
    0x200000000000000000000000000000000000000000000000000000001000000002000000000000040000000040000000000000000000200000000001000000000000080000000000000000000000000000000 0x40201000080201008000200008000001008000400010080200000080201008000401020000601000040200000000001000040200000000201008000000000040000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_38 : ¬ ∃ cv : Fin 38 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 38, cv j ≠ 0 → t + j.val < 2 * 38 - 1) →
      ∑ j : Fin 38, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 38 1
    0x201000000200000040000000040001000000200008040201000000001008000200000000200008000001 0x200008000001000000200000000200000000200000040001000040001008000000008040200008040201
    0xc0a020280c06040200c08050081008020201404040280c0805018140802020140604030040a05018180a030181406030280c0604010100803018100403020080602008040601008080201008000201000000000 0x10100400010080406020000806020180c0002018080a04020100a020382008070200c0c08020141003
    0x40000008000201000000201000000201000000200008000000008000200000000201008000000008040200 0x1000000201000040001000000000008000200000040201000000001000000200008000000008000200
    0xc06030201006040200c0604020100604018100a04020100a04020100804020100803028140a04020140a040281008040180c0a030181006020180c0603010040402018080401010080402008040201008040000 0x2010000402010180800020200806030101006030101008030180c0c06020140606038200a040281c1209
    0x8000000000040000008000001000000200000000001000000000000080000000040001008000002000080001008040001010040200008040201000040001008000001010080400008040402008000201008040000 0x200000040000000000000000000000008040001008000201008000000000040000000000000000000200000000001000000000000000000000000000000000001000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_39 : ¬ ∃ cv : Fin 39 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 39, cv j ≠ 0 → t + j.val < 2 * 39 - 1) →
      ∑ j : Fin 39, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 39 1
    0x1008040001008040201008040000000040001008000001008000000008040001008040201000040001 0x40200008000000000000201000040200008040000008000000008040201008000201008000201008000201
    0x3028140805020140c05020140805028140806028140c050301c0a04030140c06028100c06028180a07038140a08030180c06020180a040280c06050180c08040180c06030180804030100c0402010080201000040000 0x202010040202018100803020100803028100a050180c0a06028140a05050241009038281408
    0x8040200008040201000000001000000000000040001000040200008040201008040200008000201008000201 0x1008040000008040001000000201008040000008040000000040200008040201000040201000000001
    0x3028100a05028100a05038140a05028180806020140c06028180c07028180a05038140c050301c0c06040180c05030140a06018100a04020100804020140805020100a03020100603018080402010040401008040200 0x10100802010100c08030080808050180c02020200c0602020100c050382010080481812080381c100b
    0x2010080402010000000000000000000000000000000000000000000000000000020100400000080400000000002000000000000000002000080802000180c02010080c0401008080202000000201008000201008000200 0x40201000040000008040001008080200000040000000000201000000201000040001008080000000080000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_40 : ¬ ∃ cv : Fin 40 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 40, cv j ≠ 0 → t + j.val < 2 * 40 - 1) →
      ∑ j : Fin 40, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 40 1
    0x8040001000040000008040200008000000008040200000040001008040200000040001000040001000000001 0x8040000008040000008000201008040200000040001008040001008000001008000000000000000000040201
    0x100a04010140804020140606020100a04028100a030281408060280c0c04028140a05028140606030140a060201808050301008050201008040180c06030280c06030100c06020100c0401008080202008040201000000000 0x2010000804020080404030180808040180c08020280c0805020100808028200c060381c0c09040200e07
    0x1008040001008040200000000200000000000008000200008040001008040201008040001000040201000040200 0x201008000001008000200000040201008000001008000000008040001008040200008040200000000200
    0x180605020140a05020140a07028140a05030100c04028180c05030180e05030140a07028180a06038180c08030180a06028140c03020140804020100804028100a040201406040200c0603010080402008080201008040000 0x402010080c06020100806040200404040280c0801018100804010140a07030201209040280c0a048200e09
    0x8040200000040201000000201008000001000000201000000201008040001008000200000000000000000002008040001008080200010080000000040000000000200000000201000000201000000001000040001008040000 0x8000000000000200000000000000040200000040000000000000000000000000000001000000200000000000008000000008000000008000200000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_41 : ¬ ∃ cv : Fin 41 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 41, cv j ≠ 0 → t + j.val < 2 * 41 - 1) →
      ∑ j : Fin 41, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 41 1
    0x8000200000000201000000001008000001008000000000000201008040001000000200008000000000040001 0x1000040200008040000000040200000040001000040201008040200000040201000040200008040200008000201
    0x40200808040180c06020200c06030281006050101408020200c08040200c0606018100a02028100804020100a040180c0a040181406040200808040180806030100c0402018040603010080201008040201008000001000040000 0x400010080002020100404010080c0603018080206020080204020100a01030180a07028140c05028141005
    0x200008000201000040200008000000008000001000000001000000201008040200000000200008040000008000201 0x8000000000040200000040001000040200008040201000040000008040201008000201000000200000000001
    0x5020080a04018140802028100a05028100a04020140803028140407028100c05020140c04028140806028101004020180a040301406040200808040180c06030180c06040180808030100c0400010080202010040201008040200 0x10000402010100406030080c06020181004030280c0206020080804018100c050201c0a08040181403040240e08
    0x2000080002010080802000100402020000002010080002010080402010100804010100402000080800030180004020080802020000c0400010040200010080201008040402018080202008040401000080201008080001008000200 0x1000000001000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_42 : ¬ ∃ cv : Fin 42 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 42, cv j ≠ 0 → t + j.val < 2 * 42 - 1) →
      ∑ j : Fin 42, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 42 2
    0x80000200800801004008010020040080000100200000000004000008010020040000200200000000002004008010020000000200200800001 0x80000200000001000004010020040040080100200000801002004000010040080080000200001002002004008000040040080000000000801
    0x18028050080140280500a0100300500c01c0280600a01c0280500c0140280500c0180300600e0180300700e0180300600c0140380600e01c0300800c0200380700e014028050080100200400600c0180400800c020030040080180300400800802004008010020020040080200200400000 0x10000080100200800c0200700c0180480700e01c0400800e02c0380a01002806008016028058090120280480b01a0300700f01c0480a012
    0x40000100200000002000000000010040040000100000800001000004000000000080100100400000001002004008000040000080200200000002 0x200200800002002008010020040080000100000400800004004010000000040000100200000802004000000010000000000200200801002
    0x100200500a010028030060140200300c0100200500a010028060040140200500a0140200600a0100300500801c0280300c0140280600c0100280500a0140280500a0100180600800c02804006010020040060100100400800c0280200400c01002004008010020040040100100000000000 0x80000400400802004004020010040180180200a0100300300c0100480600600c0380801201c0200a01201c0600b0120340480601a0340680d
    0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018020020040000200000c000000000040100100000000000000000000000000000000000000000000 0x2004010020040100200400c0180300700a0200280500a0100280300600801805006010028040040080080000400c008030020180180300801400002006018010040020000000000000000000000000008020000000000000200000000002000000020000080080300400800000
    (by decide) (by decide) (by rfl)

private lemma h_43 : ¬ ∃ cv : Fin 43 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 43, cv j ≠ 0 → t + j.val < 2 * 43 - 1) →
      ∑ j : Fin 43, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 43 2
    0x40000100400400802004008010020040000080100000000002000004008010020000100100000000001002004008010000000100100400000800 0x40000100000000800002008010020020040080100000400801002000008020040040000100000801001002004000020020040000000000400800
    0x600c0140280400a014028050080180280600e0140300500e0140280600a0140280600c0180300700c0180380700c0180300600a01c0300700e0180400601001c0380700a014028040080100200300600c020040060100180200400c0180200400401002004008010010020040100100200000000 0x2000010020040100180400e0180300900e01c0380801001c058070140200500c01002c0500b012024050090160340600e01e03809014
    0x20000100100200800001004008000010000080080100000000800000000008010000000080100200000801004008008000020040100000200801001 0x100000001002004000008010020040100100400400800004000000010000080100100200400801002004010000040040000100400800001
    0x600c0140280400c0180280400c014030050060180300600a0140280600e0140200700a0180300500e01c0300600c0180380700a0140400600e01c0300700e0180280500c018020040080180200300600c020040060100200400800c0180300800c0180300600c010020040080100100200400800 0x100000c008030080040280400a0180300301001802807010020028080080280580500a014048080120180500d01602c0700c01c04004810
    0x800002000008010000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000001801002004008000000040080100200001000000000008000000000000000000400000 0x2000000000000000000000400401003002008018020020040100200400401804000000008030060040100100600c018010000080180400801401800002008008010000000000200000400000000000000000000000000000000000001000004000000020040100000000000000
    (by decide) (by decide) (by rfl)

private lemma h_44 : ¬ ∃ cv : Fin 44 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 44, cv j ≠ 0 → t + j.val < 2 * 44 - 1) →
      ∑ j : Fin 44, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 44 2
    0x40080000200000800801004008000010020000080000000000001002000008010040080000000200001001004008008020020000080100400000801 0x20080080000000400800000000008000020040100000000400800002004008010040040000000000400001002000008020040000000100000801001
    0x180380500c014030050060180300500c0180280700c0180280600c0140300500e01c0280700c0180380700c0180400600e01c0280800e0180380701001c0300700e01c0300600c01002806008010020050080100280400a010020050060100200300800c0200300600c010020020040100100200000000 0x10020000100100400a004040050060200400600e0100280900c020040060100240500801401c048070180280580f00e0440880d02203807814
    0x10020040000100200400001004000010020000000080000000400801000000008000040040000100200401002000008000000040000000000200401001 0x80080000000800001002008000000020080100200000400001002000000020000000000100400000001002008010000040000080000200400001
    0x140280400a014028050080140200500a0180200400a0100280600c0100300600a0180280500a0100300500a0180380600a01c0280600c0180300600c0140300600c0140280500c0100280600600c028020080140180300800c0200500600c0200200601001002004004008020020040080100200400800 0x4008010020080180200400c0280200a01c020060080140380500c020028060180140300800c0200480a01202c0480c0140300800901603006812
    0x200400000000000000000000000000000200000000000000000000000000000000000000800000000000020000000000000000000000000000000000000000000100000000000000000008020000000000000000800000000000010000000000000000000800000000000010010000000000100200800800 0x100000000001002008008030000040100400600c0100200200c0100100400000003002004008000000000200300200c0380300c0100200000200c02000008010000000020080000000400401003000000008010040000000100000c0080100200001001000008000000000040000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_45 : ¬ ∃ cv : Fin 45 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 45, cv j ≠ 0 → t + j.val < 2 * 45 - 1) →
      ∑ j : Fin 45, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 45 1
    0x200000040001008040001000000201000040001000040200000000001000040000000000001008000201000040201 0x1000040000000040001008000001000040001008000200008040000000000000000040201008000001000000001000040001
    0x50200c0805018100c02020140605028100804020100c040201404050280c0805018100c050281c0804030100a06018140a03030180a05030100807020140a03018100a030181004040100c08020100c0402018080202008080602010080401008040200 0x10000004000080c02020180406030180c0a02020100607028080c04020180e05020140a03048100a07020181408
    0x200008000201000040200008000000008000001000000001000000201008040200000000200008040000008000201000000000 0x8000000000040200000040001000040200008040201000040000008040201008000201000000200000000001000000000
    0x4028100805020080a04018140802028100a05028100a04020140803028140407028100c05020140c04028140806028101004020180a040301406040200808040180c06030180c06040180808030100c0400010080202010040201008040200000000000 0x10000402010100404040001006010200c06040180c0604020100605030100808028100c06020181005028280a0a058181605
    0x200008000200008040201008000201008000400000040001000000000008000000000000000008000000000000800000000000008040000000000000008000001000000000000000000000000200000000000008000000000000000008000000000000000 0x10000002010080800000000402000080c00010000000020000002000080c0201000080200008040200008080200008000002000000201000040000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_46 : ¬ ∃ cv : Fin 46 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 46, cv j ≠ 0 → t + j.val < 2 * 46 - 1) →
      ∑ j : Fin 46, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 46 2
    0x8000040080080200200800000000008000010040080080000000001000004004008020000040100000400401001000008000020020040000100000800801 0x10000000040080200200400001000004010010020000100100200001002004004000020040000000000200800800000008008010040080000100000401001
    0x1c0300500e0140300600c0180380600a0180380500e01c028080080200300700c0180380601001c0280800e0180400601001804007010020038080100180400800e0280280700e0180300600e0180280600a01c0200400c01002804008014028040060100200300800c01003004008010020020040080100200400000 0x20040100400800c028060060140180700e00c0480a00e018048070120200480c0140240580e0160400580c02201c0600b0220440701402004c0a010
    0x8000010040040100200400800000002000008020040080100200000800800004008008000020040000000200400801002008000000020040000200200400002 0x20000000100100000400001002008010000000000000000400800001000008000000020080100100400800802004004008010000040100000400001002
    0x1c0300600c0180300700c0180400700c0240380601001c0380700e0180300800c0200380701001c0380900e01c0480700e0200480701202403809012020048070120240300801001c0280700e0140300800c018030050080100200400a00c018040060080180200400c01002004008008020040040080200000400000 0x2004004018050060140400500e01002809008020068090140300480b01a0300600f01c0240880e01e03c0581101c02c0681201c0300a81602005c0b012
    0x4000000020000040100100200400803004000018000020080200300e018018070060140180301001c01804006000000000080080180400401000800004004020000000040000000001000002000000018000000000100000000000000000000000000000000000000000000000000004000000000040000100000000000 0x400803000000000000000000000000000000000004000008000000000080000401000000002008000040000140180200600c020030040180100300800001800002000008000020000080000200400000
    (by decide) (by decide) (by rfl)

private lemma h_47 : ¬ ∃ cv : Fin 47 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 47, cv j ≠ 0 → t + j.val < 2 * 47 - 1) →
      ∑ j : Fin 47, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 47 1
    0x200000000000000040000000000001000040201000000001008040001008000200000040200008000201008040001008000201 0x40000008040001000040001008000001000040001008040200008000000008040200000000200008040201000040001000000001
    0x4028100605020100a04020100c04020100a04028100a05020140804028140605028140805020180c05028140a06030100c05028140a04028180a04030140a06020140c05028140a05020100805020100a040180c0603018100602018080403010040401008040200 0x201000000200000080201000040201010080803008080403030100605020100a06020101004030180a09050181008
    0x8000000000040000008000001000040201008040200000000000008000200000040201008040001008040201008040000000040201 0x201008040001008000200008000001008000000008000000008000201000000001000000000000000201000040000000040001
    0x4030100c05020140e050301c0a05030100806020180a04028180a06030140a08028141004030180a06038140c070301c10050301c0806038140c07028180c070301c0a04030140a05018100a040201408040281008040201006030180c0402010040201008040200 0x80400000080402010080c0001020040605018140802028100804020140a06018141005030240a060481c120b050241605
    0x2000000000000000002000000400000100402010080800010080402000000400010000002020080c06020100004020000804020180400020101806020180406030100c0601008000401018080601008000402010100201008040001008040000000000000000000000 0x200000000000008000000
    (by decide) (by decide) (by rfl)

private lemma h_48 : ¬ ∃ cv : Fin 48 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 48, cv j ≠ 0 → t + j.val < 2 * 48 - 1) →
      ∑ j : Fin 48, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 48 1
    0x40000000000000008000000000000200008040200000000201008000201000040000008040001000040201008000201000040200 0x8000001008000200008000201000000200008000201008040001000000001008040000000040001008040200008000200000000200
    0x1008050200c0a04020140804020180804020140805020140a040281008050280c0a05028100a04030180a05028140c06020180a05028140805030140806028140c04028180a05028140a04020100a040201408030180c06030200c0403010080602008080201008040000 0x200000000001008040001000000402008040402008080405020080403020180a03028140a05038100a090281c0c06050280e09
    0x1000000200008000001000040200008040200008000201000000000008000001000040001008040001000040000000040001000040001 0x201000040200000000000008000200000040000008040201008040200008040000000000200008000001008040001008000201
    0xc0805020140805028140805030140806018180a04020100a05020140a06030140c04030180804028140c05030140e060281c0a07030100c05028180806028180a050281408040200c08040100806030180c04040180806030100c0202008080201008040201000040000 0x8000001000080200010080402010080803010180205038080a040201c0a04028140c07030141006028200c070401c140504824100b
    0x80000010000002000080402020000804010100804030080802020100802010180400020080c0601018040600010000200008000400010000200010000400000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x80000000040000000040000000000602008080402028000402018080400010040201000080001010040202000080203000040201000040000
    (by decide) (by decide) (by rfl)

private lemma h_49 : ¬ ∃ cv : Fin 49 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 49, cv j ≠ 0 → t + j.val < 2 * 49 - 1) →
      ∑ j : Fin 49, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p7 49 1
    0x1000400000010003000c00080020003000400080020006000a00180018004000c00180000004000a00100010006000a00180018000000600040010000000c000000080040006000c0010004000000140010006000600100010004 0x3000600140030003000400100008004000c001800100000002000c0000000000600180000006000c000c00080050008001800000040002000c00180030008001800000050006001800300030008001400180030004000c0030004
    0x8001200200038009001000240048009000e0028004800800140020004000800140020005800900120028004800900120028004000a00100024005000a0010002c004800900140028005000b00180024006000a0016002c005800900160024004800d00160024005800b00100028005000a00140024003800a001000180040007000a00180038005000c00140020004000a000c00200040006000c00200030006000c0010003000400080010002000200040000000 0x4001800200040014004800900120024003800a0022004800a0017002a004400b80220034006c00f0022004400900128028005e00940100026005800b8018802d005800c8013802d007400c4012802f006e00dc01e003c
    0x10005000800140020003000a000800200030004001400180060008000400200050008001400280020004001800280020006001800200010008000800280020008000c00280050002000000100050004001000000000008000c0028002 0x4001000280050006000800300060008000c00000020008000000200030008000c0018005000200140028004000600100028005000000000018005000000000000002000800180018001000200140020002000a000c0000002
    0xa00140024004800800120028004800a00100028005000800140024005800a00140024004800b0016002800480090012002c005000b00140028006000b00140028005800b0012002c005800b001a002c006000b001a0034006000c00160030005000a00160028005000a00120024005000a001200240040008001000200038006000e001c0030004000c00180028005000a00100020004000800100020002000400080010003000400040008001000200040008000 0x4001c00480090012001c005000e001e004000800130028005c00c80150032006800f8023003e008400e0029005c00840148029005200b8017002d005e00d801d0032006000d4019802d005e00f001d0036007a00f001f8046
    0x8003000a0020005000a0016002400380070010002c0050007000e00100010001000200100020002000a00180020002000c00240008002000000000008004000c00100050013001a0038007000c001c0038009801000140028009800c0014002c0070005000a0038006800e00200028005000d00120014002800600200034006000800140024004000b002c00340040009001a003400600080010000c0038003000000040018002000400000000001000600100020000 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000c0010000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_50 : ¬ ∃ cv : Fin 50 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 50, cv j ≠ 0 → t + j.val < 2 * 50 - 1) →
      ∑ j : Fin 50, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 50 1
    0x200008000201000040200000040001000000201008040200000040000000040200008000000008000200008000000008040001 0x200000040001008040000008040000000000000008000201008000201008000001008040001000040001000000201000040001000000201
    0x100805028100805028140a040200c0805020100a05028100c04030100805020140a04028140a05020180806020140c05028180a05030180a04038140e04028180a05028100a050281406050201008040180c0602010100402018040602010040401010080201010000201008040000 0x1008040402018080404018080803018100604030180608038100e050201c0c06048180e080301c0c09040280e06048181408
    0x40000008000200000040001008000201008000200008040000000000200000040001000040201000040001000000001000040001000040000 0x8040001008000000000000200008000001000000201008040201008000201000000000008000200000040201000040200008040000
    0x100c03020140805020140a05020140c05020180606028100804028140805028180c05030100c06020100a05030140c05038180a070281c0c04030140a06020180a06028140a050201008030201004020180c06030101006020180c0403008080202008040201008040001000000000 0x2010000804010100404030100c0604028100804030100a07010180e03030100c08030180c08040241007048200a090382012090581c140b
    0x8000001000040200008000201000040200008040200018040201000080000000000001008000001008040002018040003000000000010000001000000600000000400008000001000000200000000000000080000000080001000080001000040000000000000000000000000000000 0x8000000000000000000000000000000002000000200000000000000000000000000000000000202000040000008080000000040000000080000010000001000040001010000000008000000008000200008000200008000200000000200000000000
    (by decide) (by decide) (by rfl)

private lemma h_51 : ¬ ∃ cv : Fin 51 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 51, cv j ≠ 0 → t + j.val < 2 * 51 - 1) →
      ∑ j : Fin 51, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 51 2
    0x800801000004010020000000000100200001001002000010020020080080100200800801002000010010000040000200200400001002008008010020080000200200800801 0x400802002008008010020080080000400401000004008010010000000080100200800002002004010020040080000100200001001004004010000020040100000200401001
    0x80100200400600e01c0300700c0180380800c01803808010020028080100200380700e01c0400600e0200380800e01c0400900e01c0400601202404008012024048090100280480600e0200400800e0180380900c0200380700e01c0300600e018030060080140280400a0100200400600c020040060100100300600c010030040080080200200400000 0x400c0100300801402803006018030040040180480800e01c058080120300580c01a0280680e0140340880f014034078110260340881001e03c0901202605407016
    0x200800801000004008020000000080100000400000004000000000020080000100000801002002000008000040000080100200400800002000010020040000000100400800001 0x800000000010020020040100200200801002004000008000000040080200200401002000004000010040080000000200800002004000000020020000080000200000801
    0x500e01c040060080140380600c0180280700c0100300600c0180300600c01c0300700e0140380500c01c0380600a01c0280800e0180280700e020040060100200380801001c0380700c0180380500e0180280500a0180280600a0140280600c0140280500a0140200400801002803006008020040060080180200400c018020040040080200200400000 0x100600c018040080100200300601c038030080180200800e00c0380800e018040080160340480901602c0700c00e0300680f0220300580a02202c0781002004c09011
    0x80100200801003002004008030020000000000200000000006000000000020000000000000000000000000000000020000000000200000000002000000000000040080000000c00000000004000000000000080000000001802006000000000040040080100600c01002002008000030020040000100000401001000004010020000000080100200000000 0x80000000400800000004010020000000080100800801000002008008020000080080100000000801000000000010040000000000400000001006000018040020000000400401000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_52 : ¬ ∃ cv : Fin 52 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 52, cv j ≠ 0 → t + j.val < 2 * 52 - 1) →
      ∑ j : Fin 52, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 52 1
    0x800002002004010010000000100000200000002000008008000020080100000000800801004008008010000040000100000801002002000008010040080100100400801002 0x200800800000000008010020040000100200800801000004008010000080000100200000802004004008020000040080200400400002004000010000000000000100000000802
    0x1c0380900e0240480800e0200380501001c0380900c0200400700e0200380801201c038090100200480600c0200480801001c0400901001c0480700e02c038090160280480a012024048090100240380701201c0480800e01c038080100200380601001c0300600c01c0300500a0180280500a01002004008014028030060100180400800c0180200400800800 0x10020040140200500c00c0180700a00c0300600c0200300601601c0500b00e0240680c01203c0500e0260280600d01e030080120220440881101e0380701b
    0x200400000802004004008010000080000200000401002000000010010000040000200400800802004008000020040000000200200400800004000008010000080100100200400002 0x1002002000008020020040080100200401000002004000010040000000200200400001000008008010040040000000000800001002004000010040000000200400001002
    0x1c0480a01001c040070100200380701002004008010020040060100200300a01001c0480901002004808012020040090100240480800c028048080120280480a0160280500b012024048080120200400801001c0400900c0200380700c01c0400600a01c0300700c0140300600a0100200400800c018040060080200200400c010020040080100100000400000 0x40100100300e0180200500c01804006008024048080160240400c0140240500a0160480700802604808010020044088120260540781102a048090110220480e013
    0x20080100100000400801000000000000040040000000400c0000100000400802000000010030080080000300200c010020020140200500c00c0100500800c008050000000000100000000000004000000000020040000000600c00002000000000000000000000100000000000000000000020000000000000000000000000000000000000000000000000000000 0x400800000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000004000000000040100080300000001802000000008020000000080000000c0200200000c0100000200c010020020080200000600400802004010028040040140180500a00c0180300600801000
    (by decide) (by decide) (by rfl)

private lemma h_53 : ¬ ∃ cv : Fin 53 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 53, cv j ≠ 0 → t + j.val < 2 * 53 - 1) →
      ∑ j : Fin 53, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 53 1
    0x1000040001008000201000000200008000001008040201000000200000000201000040000000040001000040000000040200008000000 0x1000000200008040200000040200000000000000040001008040001008040000008040200008000200008000001008000200008000001008000000
    0x3028100804028140804028140a05020100604028100805028140806020180804028100a05020140a05028100c04030100a06028140c05028180c050201c0a07020140c05028140805028140a030281008040200c06030100808020100c0203010080202008080401008080001008040200000000000 0x80002000080402020100804040100c08030181408040280c08070300c10080281c0c04038180e090381c1206038181409050200c09
    0x200000040001008000200008000201000000200000040201008040001000040001008040200000040200000000200008000200000000001008000001 0x8040001008040200008040200008000000008000201008000200008000000000040200008040001000000200000040001000040201008040201
    0x4028140a060281c0c05030140a05028180806020180e05030140c06028140e05038100e06030180a060301c0c060281c0c070281c0c070381810070381c0c05038140c05030140c050201c0a050281408050281006050101008030200c0402010080601008080401010040201008000201000000000 0x10000002000080802010100c02040180808040100c0c040201c0803030101006040200e0902018120a04820100a0402c12080482812070582c140b
    0x2000000400010080002000080000010000000000000000010000000000000000000080402000080004010080004010080400020000c0001018080003000000200000000201008000001000000000008000000000040000000040000000000000000000000000000000000000000000000000000000000 0x10000001008000200008000000000000001000000000000000000000000000000000400000000000000000400008000001010040000000040000000040001000000200008000000000000001008040000008040001000040200008040201000040200000000000
    (by decide) (by decide) (by rfl)

private lemma h_54 : ¬ ∃ cv : Fin 54 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 54, cv j ≠ 0 → t + j.val < 2 * 54 - 1) →
      ∑ j : Fin 54, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 54 1
    0x80200200800801000000000010040040100200000801000000008010000040000000200200801001000000008010040000000100200001002000000000000040000080200000400802 0x100000200801002004000000010040080000000000400002000008010000020040100200400001002002000008020000040000200400800802004004008010000080000200400400002
    0x14040070080200480600e01c0280601001404808008020040060100200280700e0140480900a02004006010020030080100140480900c02404005010028028090120180480901002805007012024020080120140480800a01c0480600e0200200500e01403007006010030030080180180300600c020040060080200100400c01002002004010020040040100100000400800 0x4010010040040080100600c0280800c0180280200a0200300701a02c0380d00e0180780c0160380680801e0400481302202c0800f01a0480980f0280440481302602c0a813
    0x40000200000000801002000008000040080000100200000001004004000010020000080000400800800002004008010040000000200200000002002008010010040000000000000000801 0x200200000001004004010010020080100100400800002000000000010020080000100000400800002004010020000040000000400400802004000000020000040100100200801001
    0x140300800a0140300500c0180300600e018028070080180400500c0180280600e0180300600a0180380600c0240280600e0140380600c0140380700c024038070120140380800e0200380600c0200380700e0140300800c0140300600c0100280600c014028050080100380400a0140180400800c018040060080200300400c01002004008010010020000000000000000000 0x200001000000004010020040100080500c008018050080140400600a0280380301001c0400a01402c0400900e0300680c01602c0880c00e0340a80d0220380580f01c04807015
    0x200000800000004008000000000000100000000000000000000000000000000000000000000000000008010000000000000000001803000000000000040080000500800800801000000000000000140000000400000000002000000010000040200200a00800001006004018000000040100100800c008000040000000100000000000004004000000000000000000000000000 0x1000000000000000000080000200801001004004020030020080080200400c01005006008000000000000200200800000000002008000050000000080000000000000000000010030040000100200000c0180000000c00000002000000000000000080000000000000002000000000000000000000000001000002000000000000000080300200c0180100200800800
    (by decide) (by decide) (by rfl)

private lemma h_55 : ¬ ∃ cv : Fin 55 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 55, cv j ≠ 0 → t + j.val < 2 * 55 - 1) →
      ∑ j : Fin 55, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 55 1
    0x40200008000000000040201008040000008000201000040001008000200000000000008000200000040201008040001000000201000000201000000201 0x40200008000200008000000000000001008000000000040001008040200008040200000000200000000200008000200008000200000040000008000001
    0x40201c0a05038100a050281c0c060281c0a050301010050201c0e050301c0c05030180a06020180c06038180a07038180c080301410040381c0c08038180e070381c0c060301c0a07038140a05028140c06020140a030200c08040100c08030201406030201006030100c0402008080402008040401000040200 0x201000040000008080403020080401008100805030140803028100c07020200a04038200e07030100c08038281207050180e0a05028120b
    0x8040201008000201008000201008040000008000000008040001000000201008040201008040200008040200000000200008000200008040201000040201 0x1000040200008000200000000201008000201008040000000000201008040000000000201008040000000040001000040001008040001000040001
    0x6038200c07038201007040200e08040200c070401c1006040200e070382010070401c12070402412080401c1009040200c0903824120804820140b0482814090481812070401c0e070381c0c06038180a07030180c06030180c05028180a050281008030200c06020180c0602018080602010080401008040200 0x402010080400020180c0605020100a03018180c05030180a070380c0a080401c0e0904024100804828180c0502c100d07030120a05830140c
    0x2010080402010000802010080402010000000000000000000000002000080400000080804030180c00000000004010000400010000400030080800020080802000000000010080000000000000010000800000000c0004008080001000040000000000000000000200000000200000000000000000000000000000 0x8040200000000000000000000000000000000000000008000000000000200010000000000000200000000000000080200000080002008040400000000200000000000000000200000000200010000201008040001000040001000000001000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_56 : ¬ ∃ cv : Fin 56 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 56, cv j ≠ 0 → t + j.val < 2 * 56 - 1) →
      ∑ j : Fin 56, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 56 1
    0x200008000201000040000000040001008040200000040200000040201008040200008000200000000001008000000008040000008000001000000001 0x8040000000000201008000200000000000008000201000040201008040200000000000000040201008000001000000000000000001000040000000040201
    0x180605020140a06028140e05020180805030100a06028101005028100a05030140a070201c0e05028180c05030140808028180c050301c0c05040180c07030181005030200a05038140a06030180a06028180604030100804018100a040180c0603018040402008080601010080202010040201008000201000000000 0x10000400010080402010000404010180806030200808050180c08030281c0c060301c0809028101008040240e0805020120a03820100b050280e09
    0x1008040201000040201000040201008000001000000001008000200000040201008040201008040001008040000000040001000040001008040200008040200 0x200008040001000040000000040201000040201008000000000040201008000000000040201008000000008000200008000201008000200008000200
    0x180c07040180e07040200e080401c1008040180e08038200c080401c0e07040200e08038240e08048241008038201208040181207048241009040281609050281209030240e080381c0e07038180c07030140e06030180c06030180a05030140a050201006040180c04030180c04030100c0402010080201008040000 0x8040201008000402010040401018100603030100805020100c07028180e0604020080604824100705024140804024160c0682818080703c1a0a050301a0b
    0x80402010080002010100402020000802000080402010080002000080006020100c0200000000400008080403000000000000000400000040001010000203018080001008040200000040002000000200010000000008000200000000001010040401008040201000000000000040000000040201008040001008040000 0x1000000000000000000000000000000000200000000000008000200000000000000000000000000000000000000000000000000000000008000200008000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_57 : ¬ ∃ cv : Fin 57 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 57, cv j ≠ 0 → t + j.val < 2 * 57 - 1) →
      ∑ j : Fin 57, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 57 1
    0x1008000000008000200008000201000040201000000201000000000008040201008040000000000201008040200008040000000000000000040001008040001 0x1000040200008000001008000200000040200008000200000000000000040001008000000008040201000000201008000200008000000000040200000000201
    0x5028140c06020140807030140a06030180c05030200a06038140c06028100c06038180c07038140c07028180c050302010070301c0c08028180e050381c0e07048180e070301c12050301c0a06030140a06020180a050281808050300c08050180c0803018100603020080402008080201008080202010040202008040000 0x80402010000400020080c00020080806040180c06040180808040281008060381c0e05030180c0703020100a0301c100b06020120702824180905830160b
    0x200000000201000000200008040000008040200008040000008000000008040201008040200008040000000040001000040201000000200008000200000000201 0x8000201000040000000040200008000001000000201008040201000040200008000000008040201000000000008040201008040001008000201008000001
    0x5038180a05030140c060301c0a05030180a07038180c060301c0e04030180c050201c1007028200e060381c0c05038140e060381c0e060401c0e08038181008030200c070381c0c08040140c06038180c05030140805030100a05028140a040201406030180c04030180c06020100c0401008040401008040200000040200 0x1000040001008040202000080202010080403010140802010140804018100a07030180c08030200e06038180e070382018080582c0e090682c0c0b0582c100a
    0x200000000000000000200008000001000040000000080000000000000000000000000000001000000000000000000000000202000000000000000000000000000000000000000000000000080000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000200 0x2000000000000000000010000400000080002000000404000000402010000402010180000000080400020080404020100002030100400020180c0801010000200000000603008080402008080402008040000000080401000000200008000200008040000008040201008000001008000000
    (by decide) (by decide) (by rfl)

private lemma h_58 : ¬ ∃ cv : Fin 58 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 58, cv j ≠ 0 → t + j.val < 2 * 58 - 1) →
      ∑ j : Fin 58, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 58 1
    0x201000000001000040001000040200008040200000040200000000001008040201008000000000040201008040001008000000000000000008000201008000200 0x200008040001000000201000040000008040001000040000000000000008000201000000001008040200000040201000040001000000000008040000000040200
    0x180a05028180c04028100e06028140c06030180a06040140c07028180c05020180c07030180e07028180e05030180a06040200e060381810050301c0a070381c0e090301c0e06038240a06038140c06028140c04030140a05030100a06018100a030181006030200c0604010080401010040201010040402008040401008000000 0x80802010080402010100806010180406040280c06040280c0404020180a05038201007028180c070401c12090501c100805830100903814140c050301a0b
    0x40001008040200008040201000000200008000200008000200000000001000000000000000001008000201000040000000000200000040001000000001008000201 0x1000040201000040000008040001008040200008000000008000001000000001000000200000040001000000201000000001000000001
    0x100a05020100805028140e04030100c05020200a05028140a06028180a07028180c05030140a05020140e05038140e060301c0807030140c05038180c06030200c08038141006030180a040201008030281008040181008020180806040100c06040100c08020200c06030080c0401010080401010080202008040401008040200 0x10080406020180804030180c0602018080404018180a05020180806020180a07028100a05038181207038240c08048141007038200a080502410070582c1208
    0x8000201008080202010080402010080202010080602008040400008000200000000000000000000008080000008000003008080000010000000000000200008000001008000000000000000000000002000000000000000000000000000000000000000080401000080001000000200000040000000040000000040000000040000 0x800010000000010080000000000000020000000000000000000000402020000000000000000000000c0001008040400008040400008040002008040202008000000000000001000000000000000000000000000000000200000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_59 : ¬ ∃ cv : Fin 59 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 59, cv j ≠ 0 → t + j.val < 2 * 59 - 1) →
      ∑ j : Fin 59, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 59 4
    0xc006000001000c0000020020010008001002000000400400000100060020020010000001001800c00200000200100080030010004002001002000000400100180100020030020008008002001000c0060000008008004003002000c008000 0xc0040030018008002000000800c00200200200000020020010010004003000800c008000001000c00400300000000080000018010000004001800c008000001800c0060000000010008001001000800200400100100060000008008008000
    0xb005002401600a005002001200a005802801200b005802801600b005003001800a005002801400c006002c016009005802c01600a006803001400b006003001800c004802c01600a006003001800d006003001800d006803001800a007003801800d006803001a00e006802c01800c005002801400b00580240140090048028010009005001c010008004802000e007002801800c005004001400a007002801400a0050028010006003002000c00600200100080040020010004000000 0x3001800c010006002802800e008006802402200c005803800c00e006004802c01200b005801a01500c004c03c01b00d807c03e01600e009804001b011808003e02601280a004202901600bc05402e01a00b005a02801280c406802f
    0x100080000020008010008000002000c00200000200080080010018008004000002000400000300000080040040008008002000001800000000300100100040000018004000000001800800200000100080060000018004004004002000c006002 0x1001801000800100080080040020010010002002000800c008002001800800200200080000040000000008002003000000c0040000018004006003001000800400300080040000010010008006002000000c000003000000c000002
    0x9004001c0120080038018012007004802400e009004801c01200a004802801200a004002800e009005001c01400a00400280140080050028012007005802001400a0048028014009005802801000a005802401200c0040028016009005803001400c005802801600b0050024014006005002000c0090048018010007003801c00e007003801c00a008003001000e00500280140080060030014008004002000c0080030020010006003002000c00600300180080060020010004002000 0x40020010018006008004801401c0080048034014007006802401a011006003c02000e006806001401600c005402201700b805c03801400d007402c017012006804001f00d008803c01701080b003c01e012007004202c01200b405a028
    0x4002001000c002001000800400a0030008004000000000000000a00100000000000000000000000000000000000000000100000000000000000000002002000000000300000040000000008000000000000000000200100000080060010000000000000000000000200000000000000020008004008001000000000600300000080060040008000008001000000400000a000800c0040030010000000001000000000600600200100000030018014008006000800c0020020000008000000 0x400500080040000000018008004003002000400800100100080000000000004002008002000000400000000080000000030000002001000002400600300400080000000018000000000000001000a002003001c000000001800c00c000000000000000000000000000000030000000000000000c00000000200000020000000000000000000000400200000180040000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_60 : ¬ ∃ cv : Fin 60 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 60, cv j ≠ 0 → t + j.val < 2 * 60 - 1) →
      ∑ j : Fin 60, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 60 1
    0x8000200008000200008040201008040201008040001000040000000040201000000001008000000000000201008040201008000200000040201000040000008000001 0x8000001008000001008040201000000000008040000008000001008040000008040201008040201000040200008000000000040000000000000008040000008040201
    0x180c06038180e070281c0a060381c0c070281c0e080282010060481c0e06038180e07038181006048200e080301810070301c0e08038240c090481c1007040241008040201008048181408038200e070401c0c06028140c060181c0a030301408050180c08050180c08020281006050180c08030100806010100c0202008000201000000000 0x400010080404020100c0603018100606020180a05028180a06028180c05030100e070402012070481c10090482812090402c180e060281a0c05830140d06838140b
    0x1000000001000040000000040200008040200008040200000040000000040000008040201008040201000000001008000001000000201000000001008040000008040001 0x200008040001000040201008040200008000200008040200000040000000000001008040000008000201008040000000040000008040201008000001000000201
    0x1c0a06030180c05030180c05030140c06028180e060281c0e070301c0e07028180c07028140c06030181008038180e07038200c050301c0e070381c0c07040200c080401c0c080401c0e060401c0c07038180c06028180c05020180805030140a06028140a040201008030100c0604010040603010080602008080202010040201008040000 0x80000010080404010080804020100808020180c0a04028100804028140605018140a050281c120804820120905020100804818100a04024140a05024180f06024180a
    0x8000000008000000000000000000000000000000000000000000000000000000000000000000001000000202008040201008000000000000000000000000000000000000000000000000000000080201000000200000000000000000000000040402010080000000000000000000000000000000000000000000000201000040200008040000 0x400000000000000100002010100402030080802030100c02030100402020180000000080000000000000000000002000080802000101008020080004030080c04000000c0400000000000010040000000000001008000001000000000000000201000000002010000202008080601000000000008040000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_61 : ¬ ∃ cv : Fin 61 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 61, cv j ≠ 0 → t + j.val < 2 * 61 - 1) →
      ∑ j : Fin 61, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 61 2
    0x1004004008000040040100100200000002000000000020040000080100000001001004004000000000000080000000400802000008008000040040000100200000802004000000010000040000100200401002 0x2000008000020040000000200000400802002008010000020000000200400000000004004008010020040000100000000002004000000020000000000100400000801002000010020040080000200200800802
    0x600e0140380700c0180300600c0200300700e01c0300700c0180380600e0200380700e0140400700e01c0400800e0240300700e0180300700e01c040070100200400800e0180400900e01c048080100240400701001c0400800e0240480501001c0300600c0140280800c0140380500a0180280600a0100200500801003004006018028030080100200400800c0180300400c01802004008008020020040100100200400800 0x4018030040080200500e0180380500a01c0300500802403006006018038070160280500c0160180500a01a038040090120240600f01a03c07012018034088110280480801002202c0981201e05009815
    0x1000004008008010020000000100400801001002004010000020040000100400000002004004000020040040100200200001001000000000020000000080200400801001004008000010000040000000000800802 0x4000010010020040000200000000802004004000000000040080000400801000004000008020020040000100000400002002004000000020040000100400800002000008008020040040000100000800002
    0x801001c0380700c024050090100240480900e01c0480900e024040080140280480901202004808010024048090120200400a0140240480a01402c05007014028038080100240500b0140280580c01a0280480b01402404809012024058090120280580800e01c0480800e0200300800e0180300800e01c0380600a01c0300500a00c02804006010028050080100200400800c01802004008008010020040080100200400800 0x40080100400a00803005006020038080100180280801002404809010020050080120380680d0140240681001a04c0a00e0280540600f0260480900f01c04c0a01602c04c0b01b0300580c81d0340700a014
    0x100000400001001002000010000020040100200401001805006004018000040100200100800c008000080080180500a00c02807000010010080080040180100a0100180200a018020040000180300700a020010060080180080600c0100080500c0000180400a01002802002008010070040080100400a00801803006004010010000000080100400c010030020040300200400800800000000008000000040000100000400000 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200400000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_62 : ¬ ∃ cv : Fin 62 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 62, cv j ≠ 0 → t + j.val < 2 * 62 - 1) →
      ∑ j : Fin 62, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 62 2
    0x802002004000020020080080100000001000000000010020000040080000000800802002000000000000040000000200401000004004000020020000080100000401002000000008000020000080100200801000 0x1000004000010020000000100000200401001004008000010000000100200000000002002004008010020000080000000001002000000010000000000080200000400801000008010020040000100100400401000
    0x1c0300700a01c0380600c018030060100180380700e0180380600c01c0300701001c0380700a0200380700e020040070120180380700c0180380700e020038080100200400700c0200480700e024040080120200380800e020040070120240280800e0180300600a0140400600a01c0280500c01403005008010028040080180200300c014018040080100200400600c0180200600c01002004004010010020080080100200400000 0x8030060080100400a01c0300700a0140380600a0100480600c00c0300700e02c0500a01802c0300a014034070080120240480c01e0340780e02403006811022050090100200440581302403c0a013
    0x800000002008010010040040000000000800800002008000000000000100000000000800000004010020020080000100000001002000008000000040080100000000801001002000008010020040000100000800802 0x1000004008000000000100200000800001004008010000040040000100200800002004008000020040040080100200001000000000000000020000080000200000001000004008010000080080200000800002
    0x1c038060100180380500c0200380800e0200300701001c0400700a020038060120200400900e01c0380700e020038060100240380900c02004808010018040070140200300801001c04809010028040090120280380901201c0480800e0240380701201c038050100180280600a01c0380500c01c0300600c0180300700a0140280400a018020050080140280400a0100180300601001802004008010020040040080100200400800 0x8010000020140200500c0140300400c01c0400600a01c0200300c0140400a006010050050100280580d0160200400d014038090120180280680c01c0440801501e0180a8130260580901203003808016
    0x40000080000400800802008008000000060040080200200000800006000000000000040000000000001000000000000000000080000000000c02000006014000000060140000000e0080000300a0140300300c0080000100601402000000000020000000000200000000c00000006010010020020140080200c018030020060080100200a0140280300a00c0280300400c0100400600c0000200200c010010000000080000200000000 0x200000400000802006008000040020040080600200002004002000000010000000080200000000800000000008000000000000000000000000000000000010020040000400200000001004000018030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_63 : ¬ ∃ cv : Fin 63 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 63, cv j ≠ 0 → t + j.val < 2 * 63 - 1) →
      ∑ j : Fin 63, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 63 1
    0x800000002008000020020080100100000000800004000008020020080100000400001000002008008010000080000000400000000000008010000040080000100200401001004004000000000000100100000800801 0x801001004004000020000080000200400400002004000010010020040080100400401001000000010000040000000200400801002000008010000040040100200000801000004000000000040000100100000401001
    0x800e01c0380700e0180400801201c0280701001c048080120200380700e01c0400701201c0380a00e02803808010024040070140200400900e0280400701201c04808012020048090100200500901202c0400a01202804808012020048090120280400801001c0480601201c0300800e0180380700c0180280500e01802006008014028030080100180400a010020040080100100200800801003002008010010020080080100200400000 0x100000000401002008004018070060100300600e028020060140180600800a0200480601602c0400f01c0200700d01c0480600d0160400680f0180380900f0220480881302a0480a01102c0640a01a02604c0d013
    0x200801000002008008000000080100200200401002004008008010000000080000000000001002008000010040040100100400000802004004000020040000080200200801001002008010000040040080000000800002 0x1000000010010000040080200000400001002004010000020040000100400800801004004000020000000100000200400001000000008020020080000000200800800004004008020040040000100400401002
    0x90100200480901002004808010028048090140200480a01001c0480b010028058090140280580c01202404808014024048080180280380b01402c0580a0140280500a01402c0480a0140240600a0160340500b01a0340500a0180280500a0140300500a0140200580a0100180400800c0200400600e01c0380800e0200380700e01c0380600e0140280700a0140280500a00c028040080100180300400c010010040040080100000400000 0x40100200000401804008008020070100140300901402c040070100280580c014024050090160340600a01c0280400b01603c0700f0200540a80e02805c0b8150240540b8120260680c01502e0640a81e03205c1081c
    0x8020060080180400400802002006010030040080140380700a01c0380400c018010060060100180400a0040200400401803007006024058060140100480801202c0480801e0340380c01802c0400c0160200400901401c0400900801c0100300a0140300800c0100380300a01c0100400600803002006020018070100100380500c0140180600e01400805004000010000000040100100000400000000000000000040000000000000000000 0x10000000040000000000200000802000000000020000040100100200400000
    (by decide) (by decide) (by rfl)

private lemma h_64 : ¬ ∃ cv : Fin 64 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 64, cv j ≠ 0 → t + j.val < 2 * 64 - 1) →
      ∑ j : Fin 64, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 64 1
    0x8000200008000200008040201008040201008040001000040000000040201000000001008000000000000201008040201008000200000040201000040000008000001000000000 0x8000001008000001008040201000000000008040000008000001008040000008040201008040201000040200008000000000040000000000000008040000008040201000000000
    0x1c0e05030180c06038180e070281c0a060381c0c070281c0e080282010060481c0e06038180e07038181006048200e080301810070301c0e08038240c090481c1007040241008040201008048181408038200e070401c0c06028140c060181c0a030301408050180c08050180c08020281006050180c08030100806010100c0202008000201000000000000000000 0x1000040001008080202018080803020140a05028140a070301c0a06030200c060281c1007030100e0804824140805020140b05030140a050301c0e0682c1c0e05834160d
    0x1000040001008040200008040200000000001000000000008000001008000201008040200000000001008000000000000200008040200008040000008040201000040000000000201 0x40201008000201000000200000040201008040001008040201000000000000000201000000201000000001000000201008040200000000201008040200000000001008000001
    0x140e060281c0e04030100a07030140e070281c0c06040180c07038180c060281c0c06040180a07038181008030200c05048200c06030181006030200e070381c0c0a0401810080382410060381c0c07038141005020180c05030140806030100c06028180a050301406030200c08050180c08020201006030200c04030180c0401010080202008040200000040200 0x200008000202010080203018140603020100e030200c0805020080604018140605040180a07030201808030200e090481c0c080401c1008048301008058301a0d060281c0b
    0x8000000000000000000040200000000000000000000000000000000000000000000000000000000000040402010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000010080203010000002018040000000000000000000000000000000000000000008040000008000001008000000000040200000000000 0x10080804020100806030180406010100804010080400000000000000000004030000406020200c02030100402040080c0200010080201018000202008000603018080201010040000000000000000040000000000002008040201010080001008000201010040000000000200000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_65 : ¬ ∃ cv : Fin 65 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 65, cv j ≠ 0 → t + j.val < 2 * 65 - 1) →
      ∑ j : Fin 65, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 65 1
    0x8000201000000001008040200008000200000000001000040001008040001000000001008040201008040001008000200000000200000040200000040200000000201 0x1000040000008000000008040000000040200000040000008040000008000001008040000008040001008040000000000201000040200000000200000040201008040201008000001
    0x4028100c07038140c07030180c050281c0c06030100c06030140c07028200a07040180c050301c0a05030200c06040180e06030140e050381c0e06038200e080281c10060381c0c070381c0c090381c12070381c1008038140c07030100e06020180c06030180a05028140a05018140a040281008040200c04030180804010100c0401010080201008040200000040200 0x2000080800010080404020180c0801018100606018100604028140c04028140604020180e0802820100703828140906018100904828160b05824140b07020160d
    0x200008000201008040001008040000000000200000000001000000201000040201008040000000000201000000000000040001008040001008000001008040200008000000000040200 0x8040201000040200000040000008040201008000201008040200000000000000040200000040200000000200000040201008040000000040201008040000000000201000000200
    0x60281c0c050381c0806020140e060281c0e05038180c08030180e07030180c05038180c08030140e07030201006040180a09040180c06030200c060401c0e07038181408030201007048200c07038180e07028200a04030180a06028100c06020180c05030140a060280c0604018100a030181004040200c0604018080603018080202010040401008040000008040000 0x80002010080802020100c06020180c0a03020100807018140604030140404028100c04028200c050401c100c040181008048281007040241008040281a090482c1a0d06830140f
    0x200008000201008040001000040000008000000000000000000000001000000000000000000000000000010040000000000000000000000000000000000000000000000000000040602000040000000000000000000000000000000000040201008000401000000401000000001000000202000000200000080001010040202010000001000000201008000000000000000 0x10000400000100400000000004010000402010000400010000002010000406000000806010100404010000002000000c0401018000000008000003000000401000040402008040001000000000000000000010000000008080000010080000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_66 : ¬ ∃ cv : Fin 66 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 66, cv j ≠ 0 → t + j.val < 2 * 66 - 1) →
      ∑ j : Fin 66, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 66 2
    0x80000200401000002000000020020080100000400000002004008000010020080100200400001001004000000010020040000000400400000004000010020000000080100200801002002000008010040040100100400800000 0x100100000800001000004010010020080000000400000801002008008010040080080100400000801004000010000000040000000200401001002000010010020080080200200800002004000000010000000100200200800000
    0x24048080120200480a00e01c0500900e02404808016020030080100200500a00c024040080160200500a01201c05009010030048070160280500a0140200500901002c0480a0140240380c018020058080120300580901602c0480b0140200680a0140280480b01a0280400b01002005009010020048070100200400900c0140400600a01c0280500e0140200600c010028050080180280400800c0200400800c0200300400c018020060080080100200000000 0x10000040100200200c0100100800c018060040180400301201c028090140240500c0100300400b0240340500c0100340781101e03c0700d02203c070140300380781001a0580981102805c0901902c0440f01b02a0740b819
    0x80100100000801000000004008010020080080100200000001004004008020040040100200400800000000008000000020000080000400000000004000010000020080080200000000801002000010000000000000100400801002 0x100400400802002000010020020040080200400400002002008000020040080000200400800001000000000010020000080000000800801004008008010000040000100000000002004008008010000080080100000000802
    0x1c0480a01001c0380700c01c048080100200380a01402404808012018038080120240400800e0180480900e0280480a012028048070160280500701002804808014024048090120240400b012028050090140280500b01403005009012024050060120240380a0120200480901201c0400801001c0380700e014040060080180280500c0140200400c010028050060100200300a0100200400800c0200300400c01801004008010020040040100200400800800 0x100200200802003004010020010060180380500802004007010024048090160240480c01802c0580a01a0300600c01a0340701202203c0800e01e04c0701502403c0780f0260400781203004c0901802c0480d0170280680a81a
    0x4008008010040080000000400400802004000000000000000000200000000802000000000000000000000000000000000000000000000000000100000000000000000004020030000080000100000000000000000000000000000000000000000000000004000000000000000000000000000000000000020000080000000400000000000004000000000000000000000000000000000010020000000000000000000000000000000000000080180200000000000 0x800000000000000000000080000200800800002004000000040000000100400800001008004010000040100200300200c000000040040000200200000000008000010000060040080200c004010020040080280200c0100280000800000800002008040040080080180000c004008000000000100200000400000000000008020080000080100200800802000000000000000000080000200401802002008010010000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_67 : ¬ ∃ cv : Fin 67 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 67, cv j ≠ 0 → t + j.val < 2 * 67 - 1) →
      ∑ j : Fin 67, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 67 2
    0x100200401002004008000020040000000000000000801000000008020020040000000400800000002004010010000080100100200800001004004000010040000000200000800802002008010000000000000200000800801 0x40000100400000800002000008020040000100200400400802004004008010000040080100400000802002004008020020080100200200401000000008010000000080000200000400800004004008010000080080200000401001
    0x800e01804009012020030090120200380700c01c0400700e020040090140200380a0120240380700e01c040070120240480a00e0240480801202404008012020038090120240480801002c0500a0100200500901001c0500a01202c0480b01602c050080120240480700e020030090100180400800e01c0380801001c0300700e01c0300700a01c0380500c0180300400a0140100600a00c0200400800c0200300601001003004008010010020040080100200400000 0x80100200c0180300a00c028060040140300200a0200300600e0200600b010028038080180180380700a02805807016034068130220280801501e034080100220400900f02405c0a01502804c0b81602c0400a018
    0x20000100100400400800000000000020000000100000000001001000008010010040040100200400801001000008000000040000080100200400001002004008010040040000000200401002004004000010040040080000400800002 0x80000200801002002008010020020080100000000401002000004010010040040100100400800002004000008000020000080000400801000002004010020000000000000200800802004004000020020040100000200401002
    0x80120240480701002804807012020038090100240500a012020048080120200380a01002004808010020050090120240400b0140200500a0140240480a0140240480a0120200580a0100280500901602c050090140280580a01403005009016028040090120240480a0120240580801402804009014024048080100200480800e01c0300600c0180280700c0140280600a010028050080140200500a00c0200400800c0200300400c010020060040080200200400000 0x10000080100200600c010030040080200200401c02003012014028070100280300900e0240300901802c0500a01a02c0581201c03c0a00e02003c068140200440a8110180480800e026050098180240480e81802a0600c019
    0x800002004008020020040000000000000000000000000000000000000100000000000000000000000000000000000000001001008008028050000140100000000001000000000000000020100080100400c0000000200000000008010000000040000000000400001003002010020040080080100400c0080000300201c01001002000000000000000080500000000803000000000000000000080000200c0000100000001000004000000030020080000100000000000 0x80100600802803004010020030040080100000000400000002004010010040000000000600400000000000000000000000000100600400003006008008030000000000000000000004000000018010000000180200000000801000000000000000000000000000000000000000000000000000000000000000000000008000000040040000000400800002000008000000000000080000400400001000008000000000000080000000400000
    (by decide) (by decide) (by rfl)

private lemma h_68 : ¬ ∃ cv : Fin 68 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 68, cv j ≠ 0 → t + j.val < 2 * 68 - 1) →
      ∑ j : Fin 68, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 68 2
    0x20000000200000000002004000010010000000100000000400001000000008020000040100100200801002002004008000020080100200000400800004004010000040040100000000800800002000000010040040000000200000802 0x20000100200200001000002000008010020040080200200800801002008000010000080000000400001000000004000010000080000100000401000000000010020040000100000400000801000008008020000080080000400000002
    0x200500800e020030050120240380800e018040060100240400701001c038090120200380800e020040070120240300701001c040090100200400801401c0400a01001c0500800e020050080100240400901002405009010028050090120280380a0120200500900e02805007012020040070100200400800e020040060120200400700e0200280800e0140300500c0140280500a010020040080100200300600c0100200400c01001004004008020040000080100000400800 0x40080000400c0000000a0100100500a00c0100600c0040280800800c028060100280280a0160100700e012030070080120280581101a0340680c01a0480881302a04c0a01201e04c0c0150220480980d028074098120300500a015
    0x10000080080200200400000000000010000000080000000000800800004008008020020080100200400800800004000000020000040080100200000801002004008020020000000100200801002002000008020020040000200400001000 0x40000100400801001004008010010040080000000200801000002008008020020080080200400001002000004000010000040000200400800001002008010000000000000100400401002002000010010020080000100200801000
    0x2404009012024038080140240380901001c04808012028050090100240400901001c0500801002404008010028048090120200580a0100280500a0120240500a0120240500901002c050080140280480b0160280480a01402c0500a0180280480b014020048090120240500901202c0400a0140200480a012024040080100240400700e0180300600c0140380600a014030050080140280400a010028050060100200400601001802006008010030020040100100200000000 0x20040100300800c0200300400c0180400a008020060040080480700802c0480801402c0680a01a02c068090140380680a01803c0600d028040080150200480880f02e04c090150240380a8140240580a8140360540a01e0340640d01a
    0x2000008010040040180100400000000000000000000000000000000000000002002004008010000000180000000000000000000000010000000000000000000000000000000000000000000000000000000000004000000000000000000200000000000000000010000000000000200400002000000000000000000000000000000000000004000000000000180000000000001000000008020020040100100200c0100200000800801006000000000020040000100000000000 0x40000000400800801004000008010000040000000000000000000000000010020040100300a00c0200000a004008030020140000200a010028030080140280b0080140180300a000030040020100000700000c0280100c00803000002008010020000000000000a0000100000200c0100500a0100100100a0000200400200c0000100000c0000000200000000000000000000000000000000400000000000000000010000000080000000800000
    (by decide) (by decide) (by rfl)

private lemma h_69 : ¬ ∃ cv : Fin 69 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 69, cv j ≠ 0 → t + j.val < 2 * 69 - 1) →
      ∑ j : Fin 69, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 69 1
    0x8000000008040001008040000000040000000040000000040200008040201000040201000040000000040200008040000000000201008000201000000201008040001000040000000000001 0x1000000201008040000008000000008040000008000200008040201000000001000000201008040001008000000000040000000000000000000001000040000008000201000040201000040201
    0x60381c0a060401c0a05038180e07038180a050281c0a06038200a06030200e06038180e06030180e060281c0e060382010070301c0e08030180e07038180e08040180e07038200e08030200e080401c0e08040200e080401c0a06040180c050381c0c070301c0c06030180c060281808040201408030201408040200c08030180c08040180c0602010080602008080001008000000000000000 0x10080000020100404030180804020100c0602018080603020100a06028180a07038180e06028180805048180c0805018100905828140b04824120a05030120a06828140a080381609
    0x200000000201008000201000000001008000000008040201000040000008040001000040200000040200008000001000040000000040000000000000008000201000000201000000001000000001 0x8000000000000200000000000000040001000040001008040001008000000008000001000040200000040200000000000008000200000040000008040201000040201008040000000040201
    0x5028140a06038140808030140c050381c0605038140c07028140e05030200606030140a07030180e05030200c05040140e060201c1206020200c06040180e080201c12060381c0c06040180e090281c1206038240a07030140c08030100e040381c06050380c0805020140a040181406030200c06040100806030100c04010100c0202010040602008080401008040201000000201000000000 0x402000000804020100806030080806030200c0203028140c040281c0a040381c0c09020100e05038280c06048180e0c040201806038280c0a05814140b038201c0b05030120b050201a0e
    0x2000000002010080002020080402020100400020100c00020100c0201010080401008000801008080604018040403020040001010000000010040400008040000000040400000040000000000000000000000000040000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000201000000000 0x200000000000000000000000000000000000000000000000000000000000000000000000002000000002000000200008000001008000600000040000010000001010000404008080003018040203008100200010080201010080401008040202008080401010080802018080601010080602010080000000000001000000000008000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_70 : ¬ ∃ cv : Fin 70 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 70, cv j ≠ 0 → t + j.val < 2 * 70 - 1) →
      ∑ j : Fin 70, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 70 1
    0x1000000001008000201008000000008000000008000000008040001008040200008040200008000000008040001008000000000040201000040200000040201008000200008000000000000200 0x200000040201008000001000000001008000001000040001008040200000000200000040201008000201000000000008000000000000000000000200008000001000040200008040200008040200
    0x140c07038140c08038140a070301c0e07030140a05038140c07040140c060401c0c070301c0c060301c0c050381c0c07040200e060381c10060301c0e070301c10080301c0e070401c10060401c10080381c10080401c1008038140c08030180a07038180e06038180c06030180c050301008040281006040281008040181006030181008030180c04020100c0401010000201000000000000000000 0x400000080802000180c04020180c06020100808030100c0604018140a06038140e060401c0e07030140e05028280e06040280c0905030140b06024120a0582c1a0905834160a050401c0b
    0x40000008040201008000201008040201000040001008000200008040201000040001008000201008000001000040000000040000008000201008000200000040001008000201000040200000000201 0x201008000000008000000000040200000000001000040000000000000000000001000000001000040000000040001000040000008000000008000200000040000008040201008000001
    0x240c0803828120804020100604818100a030181008048240e08040201208038201208038240e090481c1008058201208040300e090402014090482416080482410090502410090482c160905028140a05028100c038201608048241007048200c090381812060301c0c06038140a08030100c05018180a020281006050200c0a030181008030200c04030100c0602010080402008040200000040200 0x1000000402008080802018140603030140606028140c040281c0e070401c0e0a048201608048281009050300e09040201a0a05028160c0582c180e07830180c070381a0e0683c1e0e070401c11
    0x80000010080402010080c04010080804010100806030100806030200808040280c0604018100805020180a03030100a040200c06050100c0604018100404010140405010100803020080806028080e030200c02050101008010201006050200806040100404010180802000000402000000c0001000000001000000400000040000008000200000040000010000201008080201008040000008040000 0x8000000000000200008040200010040000008000200000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_71 : ¬ ∃ cv : Fin 71 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 71, cv j ≠ 0 → t + j.val < 2 * 71 - 1) →
      ∑ j : Fin 71, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 71 2
    0x20000040000000400800802000004008020000000000100400801002000004008010020040100200200800801002000008000000040100000000800802002000008010040000080000000400801004000000000040000000100200001001 0x8010020040040000000200800000002004000010020080000100200400000002000008000000080100000200401000000008010010000080000000000000001000004010020040080100200400000000004008010010020000100000000000001
    0x801002404809010024040060100280380700e01c0400901201c0380700e028040070140200480801201c0400800c024040070120200480901002404809010020048090140240400b01002005008010020050090120280400b014024058080120280500a0120240480b0140240480901002804808010024048080120200400800c020038060100180300600e014020060080100280400a0100280400801402004006008020030040080100100400c01002004000008020020040080100200400800 0x40080080300000c0300500c014020060100200200700c0180600901002c0500a01402c0581001e0340900c01e0540700f02002c0800f01e0380900f0220580881102e0500981502e0440b01902205c0b80f0340500a01a0300580a818
    0x4004000000040080080100000401002000000000020020040080000000001001002004000020000000080100000001001004004008000040080100100200800800004008010000040040100100000000001004000000010000000080000200000800 0x8000000040000200400001002000000008000020080100000400000001000000008020000000000200200001000002000008020040080100100400401000000008010010000000100000400800002002000000000040080000100400400800
    0x700e028030060140240400700e01c0500700c0200300801201c0400900e02004809012024040060140200400900e02004808012020040080180200380b01002004807010028048080100200500b01201c0500901202c038090160280500a0140240600a01002c048080120200480800e02004808010024030060120200380800c01c0380600e0180380600e0180300800c0140300400c018020040080100200400800c0180200600c0080200200001001002004008010000000080000000000000 0x80180100400c0200500e010010080120180300600a024050080080180480a0120180600a0160340400b01c0380500c0160340900d0120400780d02a03c0801402a0440981402c0700a01003405c0a0170280580d0180300540a81a0380580b01f
    0x100200400801003006010028010020100180300200001002004008000000000100000200200000000000000000020020000000100600000000004010010010000000000000800000001004018020010000080200000200000004000000000000040000000000000000000000000000000040000000000000000800000000010000000040100000000c0000100400c02000006004000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000 0x1000000000000000040100000200400800000000008000000080080000000000000002000020010000040080000000000000008000000030000000180000400c0100200000c018040040100200400801402001000010020020080100000400a004000010020000000200200000800000000000000000000080200200000801000004018010020000000000000c0080000800c01000000004008010060040080200200400000
    (by decide) (by decide) (by rfl)

private lemma h_72 : ¬ ∃ cv : Fin 72 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 72, cv j ≠ 0 → t + j.val < 2 * 72 - 1) →
      ∑ j : Fin 72, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 72 1
    0x8000001000040200000000200000000201008040000008040000000040200000040001000040200008000000008000200008040000000000001000040201000000000000040201008000200008040001 0x8000001008000200008040001008040200008040201000040000000040000008000001008040001008040201008040200008040201008040001000000201008000201000040200008000201000000201
    0x1c0c06048140a06040180e060281c0c06030140a07038180c08030200c040401c0c06030100c06028200e08038180a080381810050381c1005038240e07030141208030200c08038200a080401c1007038241205040180e07030180c070381c0e07040180807030180a06028140e04028180805028100c040201006030201006040200806030101006030180c06020100804020100c0402010040201008040000 0x10080004010081004010100c04020200406060200c06040301408040201810060181c0e07038140c09038140e050402c100604828120803020140a03820140b050300e0908028180a050341c0b
    0x1000000201008040200008040201008040001000040200008000201008040001000040200008040200000040001000000001000000200008040200008000001000040200008040001008000000008040000 0x8040200000000200000000001008000000000040001000000000000000000000040000000040001000000001000040001000000200000000200008000001000000201008040200000040000
    0x201209030200e0a048201008040181206040280c06040201209038201008048200e08048200e0903824120704020160804820100c03824100805024120905820120904024140904024120b05824140a05028140a040300e080582012090401c1208030240e06048180c07030180e05028200c04030140606028080a040181408030280c06040200c08030100c0403018080402010080201008000001008000000 0x201000080402020100403030100a07028100e06020200c06038140e0904820120804030140906828140a04828160d0382412090682c160b06838180c06838200d068381e0f0783c1c11080381c11
    0x80000010080002010080802010100c06030180c0a040180c0604028140603028140a04020100a07020180a06028181006048181008030200c080482010070481c100a0282414090482c10090481c14070502010090381c0e070281c0e07028100a06018200a030300c0e05028140c020201008030201406030100804030080c0402010080200018000202008040000000000000000000000000000000008000000 0x40200000000200000000000
    (by decide) (by decide) (by rfl)

private lemma h_73 : ¬ ∃ cv : Fin 73 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 73, cv j ≠ 0 → t + j.val < 2 * 73 - 1) →
      ∑ j : Fin 73, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 73 2
    0x8000010000000100200200800001002008000000000040100200400800001002004008010040080080200200400800002000000010040000000200200800800002004010000020000000100200401000000000010000000040080000400400000 0x2004008010010000000080200000000801000004008020000040080100000000800002000000020040000080100400000002004004000020000000000000000400001004008010020040080100000000001002004004008000040000000000000400000
    0x701002004009012024040090100180400a00e01c038070100240480700e01c0380a01001c05008012020048070100200300901001c0480801202404009012024040080120240500901002c04008014020040080140240480a01002c050090160200480a0140280480901202c050090120240400a01202004009012020048080100200300800e0180400600c018038050080180200400a0100280400a010020050080100180200800c010020040040100300400801000002008008010020040080100200000000 0x100200200c0000300c014030050080180400800801c030060180240400b0140280500b0160400780d0240300781501c03c0800b02003c0780e02403c088160220440b8140260540b81102c0640881702e03c0d0140280680c016
    0x1001000000000000000000000200200800001004000008020020000100000200000002004000008010040040100000400400002000008008020020040100200400001002002008000010000000100000400800000002004000010040000000100000400002 0x4008010000000040100200400000002004008000000040040080100200000002000004010000020040100200000001000004004010010000080100100400001001002004010020020080080100200800801004008010000040080000100200001002
    0xa00c024058090100200500901001c0480800c024040080140280400901002005008012020040080120200400b014020050080100240500801002c038090100240500b012028040090180200480a0120200480a01002c060080160240600b0140280500b00e028048090180280400c0140280580a00e02405809012020048090100200580701202003808010024030060100180300800c01c0280700a0140300500a00c02005004010018020060080180200600800802002004008020020000080100000400000 0x2006004010010000080180100401402004008018020070120140280801201c04807010028060080100340580d018020070100180440800c02404c070120280480c00f01a0500a81802c04c0b01b0260500d81602c0740981602e0700c017
    0x1002004008000000000000080000000000001002000000000000080000000000000001000000000000000000000000000000000000000000000000000000000000000002000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000008000000000000000000000001000004000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000 0x10040000000000400400800000004010020000000000200c01802000002010010020040080180100802401001006014028020020100180000000c018000060000280200c0180200300a010020040060040180600801002005002020040090060100380600c0080300200a020040030080100280400800c02803006004008040000080000300001000001000010010000020000180400600c0100300400401000008008000020020000000400600801002000008010010000080080100400000000
    (by decide) (by decide) (by rfl)

private lemma h_74 : ¬ ∃ cv : Fin 74 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 74, cv j ≠ 0 → t + j.val < 2 * 74 - 1) →
      ∑ j : Fin 74, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 74 1
    0x20020000008004000000c008002000800c00000200000100020040000004008002001800c0040000000008004002001000000000300180080060040018010006003000000c00600200000000000000008004006002001800800800000200100040010010004000001001800c0040040010010002002 0x200300200100000020020000000002000001000000400080040040030010004006003001001000600000200040060020008000002001001800c00000200200000060030010010006003001800c0080010010008006001000800c0060010020004000003000800000000100080100020020010008006002
    0x2801800b004802c01600a005803001200a005002c01c00c0058030014009005802c01400c005002401600b005803801a00a006002c01400c005802401600b005003001600a007003001800e006002c01800d004803001600b006803001600e006803001e00d006003801a00a007003401600c006802c01c00e006003c01c00e006003801600d005802801400a005003001a00a005803001800a00500240140080048024010008004802801000a0048020012009003802400c006003001400a005002801000a006002801800c00500300100080040020010006003001800c00600300180080040020008004000000 0x80080000020010004009004002001a007004804c01400e009804400c01300b003002a01a004004c02a01100e806002401600c805404402300c007804001d00f008c03e02400f009403e01c01280ac050022018007c04a030016007c05c02901300b405a02801b80d805a03b01980c407e040
    0x10006000000800000800400000080080040008010002001001001000800000000040040000010000008002000800000600200200080060020008004006004001800800800400100100000000008008008000002000800000300080080060040010008000001000000c006003001000c0060020010010008000 0x2000800400000400080080080000010000004004000001000600200180000000020010000008001000800c008001002000800800100100100060030020004004002001800c008002001000000000300100000060020020004004004001800000000300200040020010020004002003000000c008000
    0x3401600a005803801800b005803401600c006802801600b006003001800b005803001600b005002c01c00e005803001a00b006003401800d006802801600b006002c01a00c006803001400e006803801c00e005003401a00c006803801800c007803401a00d007803c01a00b007003c01a00e007803401c00e006804001e00d006003401c00c006003001600a006003001800a006003001600b005803001400a004802001600b004802801000a00480200140090040020010006003002000a005003801800c006003001800a005002001400800400200100060030018010008003001000c0040010010004000000 0x40018000002000004002c006007004002001c00f005003001e01200a804801001200d0044026012007804c038013008005403a01a00e004c03c01f00f809403801a01280a004802700d8084056024015809c04e029013807c04803401b80a805e03301300c806a03601b00f005803501b80d8068043
    0x800c00a005000800800c0040010010000006004800000a003001801000a003001000000a007000000c00a00500500140000020050000010006000000000800000080000000070038000000000000001000c007001002001200b001803c00a005004801c0020040028008000007001000000200800000140000000008008004006000001400e00200280080160000018014000000003800c002000000000000000300000000000000000008000001000000800c001001800c00800700300000080060030008000001000000000000200000000000000000000000000000000c00200100100000020000008008000000 0x2000000000000000000000000000000000000000000002000000000000000000000000000004000000000800800000000000040000000000000006000001000000000000000000000000000000000000000000000000000000000080000000000000000000800000c00000000000000000030000000000000000000000200000000000030000000000002000800c004000000800800600300000000040000000000000000000000000000000000040000000000000004000000800c00a000002000c0000010028008002001000800000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_75 : ¬ ∃ cv : Fin 75 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 75, cv j ≠ 0 → t + j.val < 2 * 75 - 1) →
      ∑ j : Fin 75, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 75 2
    0x800000002008010020040000100200000400800004008000010040040000200000801000002000010020000080000000400801001002004008000000080000000000800800000008000000040000100100200800801002008010010040040100000200001002 0x800000004004010020040040080200000000001002008000010000040000100400801001000008010000020000080200200401002000004008020040040000100200800801000004010010020080000200400000000004008000000040080080000000400802
    0x90160280400b0140240580a01202c0500901402c0480d012020058070160280400b0160280480b0180280580901002c0480a0180240400a0160240580c0140340480801e0280580b0120300580b0120340600b01c0280500d01602c0600a0160340680a0180340580e0160240780a01402c0500b0140300400a016024058090140280400a0100240400701201c0380901001c0380601201c0280600e018028050080180300400c0140200500a0140200500a010028030080140200300600c018030040040100100200400800 0x8000000020080200400400c0280600e0240280501a0200380c00e0200700a00c038060080200280301501c0300800d0220500b00d01e0500901402003c0a00f0240580681502c04c0881502a0600e80e0260700881803e0540e01d03a0580e822
    0x400000001002004010020000000100200000401001000004008000040080100000000000002002000010010020000080000200400800004008000010040080080100200400801002000010000020080000200400801002004000008000020080000000200801002 0x4000010000000040000200400401002000000010010000040080100200400802004000008010040040100200000801002004000008010020080100000000800000000004008010000000080100200800001000008000020040000100200400000802
    0xa01002805807016034048090160240480a012024058090120280480b0140240580a010028050090160280480a0160200500b01402c0500a0160240480b0180200500c0120300600b01602c0500a0140280600c01402c0580901a0340500c01802c0600b018030068090120300580d01602c0600b01402c050070140280380a0160240500901002405008010020040080100180400800e0200300701202003007010014030070080180300400c0140280600c0100200500801002002006008010020040080080100200800800 0x40000000100200c020020060080200800e0100280900c0180580800c02c0600600a02c0680b016024050080220400400d01e0340780e01e0400780e0180400881102a0400781302a04c0a81502a0600901302c05c0f01a02a0600b81b03c0700d821
    0x10000000080000200400c00801008004008020060000080200000001800000004000010020040000200000000000000004000000000000000000000000000000000008000000040000000400401803000004028000020100180400a004020070020000000200600000000004004000000000000100200000002802000004000000020000080000600400000000008008000000000100100800002802006018020080080040000700400001001002000010000000080000100000000000000000000000020000000000000800000 0x400c00000002000008000000000100000000c000040040000080100401001004008010010000000080000300600000801000000000000000000000000000000000000000000000000140000000001402001000000000010000040000000000c00000006000020000000040000200000000002002000000010040040000000000000000000000000000000000000000000000000000000000010020000180000a01000800002014010020000000180200000000000
    (by decide) (by decide) (by rfl)

private lemma h_76 : ¬ ∃ cv : Fin 76 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 76, cv j ≠ 0 → t + j.val < 2 * 76 - 1) →
      ∑ j : Fin 76, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 76 1
    0x8040200000040200008000001008000001008000000008040201008040201000000200008000201000000201000000001008000000000040000000040201000040201008000201008000000000040201000040001 0x8000201000040200008000200008040200008040001008040201000000000008040201000000200000000000008040201008040200008040000000000000008040200008040001008000201000000201008000201
    0x2012070401c10080381c10080401c1208040200e07040240e08038201207038200e070401c12090402010070302410070401c1009048241009048280e0605024120903820140a04024100a05020100a05020140704828120804824120a0402012090301c0e090381c0e08048201006040200e05028140e05028140a07028140a05020140804020100604018100a040201408040200c0603010080602008080201010080201000040000 0x201008000002018080601010100804018080a050180c0c050201c0802040240c060381c1609040280e080601c0e0a04828100704028120b05824140d0482c1a0c05834160b0782c1a11058301e0e
    0x1000040000008040200000040000000040201000000200008000000000040000000000001000000201008040200008000200000040200008000201008000001000000001000000001008000200000040200000040001 0x200000000200000040001000000001008000200008040200000040000000040200008000201008000200000000000000040000000000201000000001008040000008000000008040200000040000008000201
    0x1c0c07028140e060382008050481c0c06040180e05020180e06030180a0a038181005038200e040381c0c080281c10060301c0e08038180c08030181006030201005048201008038180e08030240808050200e09040201207030200e06040140c070381c0e05030200c04038180608028100e05028140c06030140a07020140c030201808030281008040180c08030100c0402018040403008080602008080201010040201000040000 0x400010000004020100800030180c06030200c0604018100c040180c0806030100603028200a050281412050201c1007040180a080602012070502416090382c160b0401c140d048341a090782c120f
    0x80002000000402010080004000080402010100400020100802000080004000000800000000000010080000000100000010080400000101404010080404040080002030080002030180406010180406000100400010001000020100404010180002020000000000000800000000006000000004010100000040080802010181400000100c0400000000202000000000000000001000000200000040000000040200000000000000000000 0x80400000000800010000404000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000400000080004020080000000000000000100000000000000000000000000000000000000000000000000000000400000000c0200000040000008000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_77 : ¬ ∃ cv : Fin 77 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 77, cv j ≠ 0 → t + j.val < 2 * 77 - 1) →
      ∑ j : Fin 77, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 77 1
    0x200200000801002004000010040080080200200800001000000008010020000080200400000801002008008010040000080200200000001004004000010020040100100000801001004000000000020080080000400801000000004008010020040080000200000801 0x200000001001000008000010020040000100200001000000004008000000000080100200001000000000000020040040100200400000802004008008000040080100200200800001004000000010000080080200400401001000004010000040000080200400801001
    0x900e028048090140200480b0120240500b01202805008010024050080100240500b010024050090140200400b01602405009012028058090140240400a0140200500a01602c0480a0140300480b0180240500b01402c0500901602c0500a0160280680c0140300600a01802c0500b0140280580c0140280580a0140240400a01002405009010024058080100200380a01001c0400601001c0280600c0180300600c0140300600a0140200500a010028030080100180400800c0180200600c01001004008008020020040080000000000000 0x400400001002004008020040080180200a0140180400c0100300800a0200400901202c0400a0180240400c01602c060090180400680d01e02c0981301c0400801102c04c0781202404c0981101a0480d81302804c0a01a03405c0d01902e0740e81403206c0a820
    0x80000000801002002004000000020040000200200800002004000008010020000000000000401000002008010000040000100200400000801000008008010040080100200400801000002000010010000040080100200400800004000010010000000100100200400000 0x800002000000020000040080200200400000002008000020040080100200400400800004008008020020040000100200400800004008010010020000000100000000002004008000000040080100100000800001000004008000020040080000400400000
    0x8012024048090140200500d0120240580a01402c04809014024040080100200500a01402c0480b018028050090140200500901402c0580a0140240580a016028050080140300480a0160300480b0140300600b0160280580a0140240500c01602c0680b01a0340680b0180300580b0140280580b01402c0500b0160240500b0140240480901002404807012024048090120200480701201c0400800e01c0380700c01c0380500e01c0280600a010028030060100200200600c0100300600401802004008010010020040080100000000000 0x1000000010020040040100000000c018030080080280400e0240280600a0280300601401c0380c0120280480c0160240500b01a0300680f01602c0a00f0200480880d022054088130260440a8160260500c8150320640b0160300580b81e0380700f01a0340700f81d
    0x80000000800801004008010010040080000200000400802002000008010000000000000000000000000000000000000000000000000001800000000000000020040000100800802003000000000000000000080200000401001000000000000000000000200000402804012010020060020040080000601801005006014028060040040200800e0180100500a01c0300500a0200480e014014040070120180180500c0200300400a01c0280400600c01001004008018020020140080200400c01003004004010010040080100100000000000 0x40080100400400c008040020100180700c018018010040100000000800c01802000000010000000000000000600000000004008000000000000000000000400800000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_78 : ¬ ∃ cv : Fin 78 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 78, cv j ≠ 0 → t + j.val < 2 * 78 - 1) →
      ∑ j : Fin 78, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 78 1
    0x4001002000c00200100080000060030000008002002002000000600300180080080020020004008000001801000400200080000080010008010006000000000400000000180080000000020008008000000000c006003000001000600200000000000030000000002003000800000400200000100020030018000006004 0x20000020000002000001000400200000080100080040010004002002002000c008004000800c008003000801000000200200100020020000008006004002000c000002002000c00000000100100000020008000008002000801000600300000100080030018000002000000800400200400100040080000008008004004
    0x2c014009004802001600c003802c018009006002c01400c007002801600b0050024016008004803401000a006002401400d0058028014009006803401200b006002401600a005003001800a005003001200c006802c01400b005003801c00a006003401a00a006002801a00f004002c01c00b006803401600d006803401c00e005803801c00a005803401800c006002001600c006002801600a005802c01000a00600240120080048024012007003001c00c008004001800e005003001c00a006003801800c006003001400e005001801c00a003002801000600400180080060030008010008002001800c00400300100080040020008004002000 0x2000801800800500200080020040028010012004002802000c00c0078038016010005004c02a011006005802001400d004c02801700b805403a01b00e0088032012013806c03e02e00d007804402200f809803a024014006004802a014808405602401300bc05c02001400b005003401400c006202b01800d0050036
    0x1000000400200100060020008004006000000000c0060030000000004000001000c00600000100080000030008004002001002000c000004001801000600400080100060030018004008003001000c002003001000c006002002000000600000100100020030010010000003001800c00200200180040060040020000002003 0x1000400000000180080000040010010002003000800c006004001800c002001000800000400200100080060010000008006000001000c00800300180040060010018000000001000800c008001000000c0060020010000002004001000c004003000800c000001000000800800300200100000010000010008003
    0x3001800d006803001800d005803401a00c006803801a00e006003801c00c005803001800b007003001a00e007003401c00d006803801c00d006803801600e006803401c00d006003801a00e007003401a00f006803001c00e007003c01c00d007803801e010007003801e00e007003c02000d008003c01c011007804801e011007003c01c00e007803001a00d006803801c00c006003001a00c006803001c00c006803401800d005803401400c006003001600b006802801200b004802c0120090048020012009004001800e008003001800e006003001800a005002801400a0040020010008004002000c00400300100040060020008000000000 0x800000400100100070030010006008000801c00e007006802401000f005803c020013007805802400a00b004802401600a803c02601700c805c03401600f006c04002500d0080052023010009804c020013808c04a02701280bc05a02801300d005a03301f80b806603201880c006a03b01d80d807203c01d80e807e045
    0x800000800000200080080020018004000004000000c00a00700280100040010010008008008003002000c00500000000000010018028000000000000c0040010018014010007006001c00400d006802001a00d006802001400f009804401e018005005802400d009803802e00f0088044028009008806802c01300b0064028013007804802201200500180220110050038018011008804c00c014006005c02a013007804802c0100040038018015007804c018010008002c01600d008003400c008004803c0160040018000006009003000c014004002800400e00300380080040040010000000001001800000000000000000040000000000000000 0x800000000000000000000000000000000000000000000000000100000000000000000002000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004004000000000c004000002000c0000000000010006000
    (by decide) (by decide) (by rfl)

private lemma h_79 : ¬ ∃ cv : Fin 79 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 79, cv j ≠ 0 → t + j.val < 2 * 79 - 1) →
      ∑ j : Fin 79, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 79 1
    0x40201000000201000040000008040000008040000000040201008040201008000001000040001008000001008000000008040000000000200000000201008000201008040001008040000000000201008000200008000000 0x40001008000201000040001000040201000040200008040201008000000000040201008000001000000000000040201008040201000040200000000000000040201000040200008040001008000001008040001008000000
    0x60401c1009038200e080401c0e08040200e090402010070382012070401c10090381c1007038200e09048201008038181208038200e080482412080482414070302812090481c100a05020120805028100805028100a038241409040241209050201009048180e070481c0e07040241008030201007028140a07028140a05038140a05028100a040201008030200c0805020100a04020100603018080403010040401008080401008000200000000000 0x1010080401010080202010040603008040805018100403030180e06028201005020200c05048140a0905020100804030140a05820120c04020140a05828120a060301a0e05830200b068381a0b070341a110683c240d
    0x8000200008000001000040000008000200000000000008040000008040001008040201008000201000040000000040200000000200008040001008000000008040201008040201000040200008000201000040001008040001 0x1008000200000040000000000200000000201008000200008040001000000201008000200008040201000000000008040001008040201000040000008040200008000200008000200008000001000040200000000201
    0x8040200e090301c10080482410070502012090481c100804020100b0401c10070502410080302810070482412080501c1009040240c0804820120a03824140905024160804828100904824120805024140a05028100c04820160904020120a05024120904828100804024100704824100a0501c100a0482010060381c0c06030180c06028200c06030140c05030140806028100a05028140a040201006040100c06020100c0402010040202008040000 0x2010080802020000802010180006010100c02030100806030280c0a06010140c05040180c04028200a07030141005050200e0b048240c0d048281c0803020140c0502c180b06834180c0703c180d0783c1e10080341a12
    0x2000080000000000400000080004010080002020000000010080800000000002000000402010100400030000002010080802000000004010000c00000100400000000002000000000040000402010280c04010000c06020180402030080000020100802000100c06010000802020100c00010100006020100402010000002000080406000100c02020080c0402008040002008040401018040401008040600008040002008040000008040000000000000 0x40000000000000000000000000000001000000000000000000000000200008080000000000000000000000000000201000000002000080000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_80 : ¬ ∃ cv : Fin 80 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 80, cv j ≠ 0 → t + j.val < 2 * 80 - 1) →
      ∑ j : Fin 80, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 80 1
    0x201008040000008000001008040201000040000000040000008040001000040000000040001008040200008040201000040200008000201008040000000000201008000001000000200008040201008000200000040001 0x8040201000040201008000201008000201008000000008000200000040001008000201000000001008040201008000000008040000000040001000040000000040201000000001008040000000000201000000000008000201
    0x180e0a038201208038241008048200e090401c1209050240e060481c0c0a0481c12080382c0e090501c1009040241408048280e0604820100904024160904024120804820100b0482418070402c120905024100c04828160904828120a05824100a0501c1409038280e07048240e09040200e09040200e060401c0c080381c1006038180e060301c0a06028140c04020140a040280c06040180c08030180c06020180806030100c0401010040201000040000 0x80404030100c06010100802030201008050100c0a03020100805030180a08028181005028240c07050180e0c04820140b04030160806028140d05034160b0602c1a0a0683c180f07028200b0784c1e0f090402011
    0x1008000000008000000008000001000000200008040001000000200008000001008000001008000000000040001000000200008000201000040000008000200008000201008040000000040201008040200000040000008040201 0x40201000040001008000001000000001000000200000000000008040201000000201000040200000000001000040200008000001000040201008040001000040000008000001000000200000000200000040201008040001
    0x1812060381c0e080381c0c080381c1406038240a08040141208038181007038241007040141009028200e07038200e06058200e080282010070481c0e08040180e0b040201406048240c080402010080501c16070402c0c0b0401410090481c1207030280e08048181408030241006040180e07040180e090281c0e05038140a06030180c07028180c04030180a05030100805020100a030281008050200c06030181006020180c0202010040201008040200 0x402010100404010080402010080c0202010000a040101406030280c0a02020140a050181c0a040401008070281c0a07040141605048240a0c0302014040482810080502c1010050281a0606830120e078341c0c0502c220e
    0x80402010000000000000000000080000010000000000080002010000c0400010000001010000402000000000010000000000040000008000400000040000000000400010000002000040000010000401000080200008000000000040400010000001000000000000000000008040001000000000000000201010000200000000000000000400000000000000000000000000002008000000008040201000000200000000000000000000000000000008000200 0x200000000000000000000000000000000000000000040000000000000000040200008000401000040000010000201010040000000080000008000401000040000008000001000000402000000000000080200010000002000080202000000200018080403008000000000080002010080400008080001010080800008000002008000400000000001000000000000000001000000400008000001008000200000000000
    (by decide) (by decide) (by rfl)

private lemma h_81 : ¬ ∃ cv : Fin 81 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 81, cv j ≠ 0 → t + j.val < 2 * 81 - 1) →
      ∑ j : Fin 81, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 81 1
    0x1008040201000000001008000200008040000000040001008000201000000201000000001000000201008000000008040000000040200000000201000000200008040000008040200000000200000000001000000000000040001 0x1008000001008000200008040200000040200000000201000040000000040000000040001000040001008040200000040201000000001008040001000040001008000200008000200008000200000040000000040200008000201
    0x60281c12080301c0e08038140c060401c0c06030201007030180e060301812080301c0e06040200a060381810070381c0e070381c0c0a0401c0c06048241005030200e080381c12090401c0e07050200c080402412080302414080401c12080301c10090301c0c070401c0a060381c0c06020181005028100e06030100805030100a030201406040201006040200c08030101006020200806020100c0402010080201008040201000040201008000001000040000 0x10080806030180c04020100406020201004040101006060300c0e05030200c06028180e07030140e06038240e08058200c0b040241a0a03820140805828140904828160c050341a0c07030160a06034180c058381c0b
    0x201000000001000000001000000200000040001008000200000040001000000201000000201000000000008000200000040001000040200008000001000040001000040201008000000008040201008040000008000001008040200 0x8040200008000201000000200000000200000040000000000001008040200000040200008040000000000200008040001000000200008040201008000200008000001000000200000040000000040000008040201008000200
    0x7030240c070381c1007038181007038280c07048141008028241007030200e07048200e080282012050401c0e070401c0c0b0401c1005040200e090381c10080301c1608040280c0904818100804020100a0382c0e08058181608028201209038240e060501c1009030281006048200c080301c0e080301c12050381c0a07028140c06030180e05030180806030140a06020100a04020140605020100a040180c06030200c0403018040402008040201008040000 0x201008080202008040201008040601010080005020080a03018140605010100a050280c0e05020200804038140e05038200a0b02824120506018100a02024140804028160808028140d0303418090703c1a0e060281611
    0x2010000000000000000000000000000000000000000400000000002000000000000000000000000000010080000000080000000000800000000000000000000030000400000100000000080004000100404000080802020000c02030100402020000800010100406020080404030000c0401010040602008080403018080201010040603020040801018080602008140202010040201010080402000040402008040402010040401008040001008000001000040000 0x402000080402000000402010000000020000000000000000000080402010100000000000406000000004010000002020180000000000400020080406000080000010000c0000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_82 : ¬ ∃ cv : Fin 82 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 82, cv j ≠ 0 → t + j.val < 2 * 82 - 1) →
      ∑ j : Fin 82, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 82 1
    0x1000000000000000201008040001000000001000040000008000000000040200000000000000040000000000201000000001008040000008040000000000200000000200008000200008000001008040201008000001000000001 0x200000040000000040000000000000008000000000000001008040001000000200008000001000000200000000000000040000000000000008000000000040000000040200008040001008000200008000000000040000000040201
    0x140a05030180a05028180c06028180e07030140c08028140c05030180a050381c0a05028180c06030180c05040180c07038140a050301c0c05028140c08030180e07030200a050381c0e06028181007028181007038180e080381810060301c0c06038200e08030180c07020180a07030180a06038100a04030180c03020180a04030100806028140a050281408050281006050180c0a030180c08030180c06030180808020100c0403010080402008000201000000000 0x400010080002000080404030101404020100404030100c0801018100404028100806018100a04018140605040100806020181007030180e060501c0a09028181205030200e080581c10080482c160a058341a08
    0x40000008040000000000200008040000000000200008000201000040000000040200000040000000000200000040200000000201008040001008000000008040001000040000000040201000000200000040000008000200000040201 0x8000200000040201008000000000000000008040201000040200000040200008040200000000001008000001000000000000040200008040001008000200000000001008040000000040200008000001000040200000040001
    0x180c060381c0c07048180c07030200c05040200e06030180c08038180e05040200a070401c0e070301c1005030200c09030180e070382010070401c0c07038181008038180e07048240c07048180e08030281007040201009040200e09040200e05048200e060382010060401c10070301c0a07030140a070381c0a06030180a05028140e05020180c04030140a060301006050181008020201004040180c06030100c0601018080202008080401010040201008040200 0x10000404010100802010100004030080c0402018040403028100807008100c03030100a040281808050280c0e050382808070401c100904824120804018100904024120904028180b0502c160d0502c1a0d048301a09
    0x8000001000000001000000000000000000000000000000000000008040200000000000000000000000000000000000000000040001000000000000000400000000000000000400000000000000000000000000000000000000000000000000000002000000000000000000000000000010000000000040002000000200000000000008000000000000000000000000000000201000000001000040001000000000000040001000000000000000000008000000008040200 0x400000080002010100402000000000010000406000080400000000406010000800010000002000100804010080000010200400020100c00000080804010000004010000804020100802020080406000080c02000080806010081400040080406030000804000200000000000800000080004000000400020000404020080000010080400000000c0000008000400000000200000000200008040001000040200000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_83 : ¬ ∃ cv : Fin 83 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 83, cv j ≠ 0 → t + j.val < 2 * 83 - 1) →
      ∑ j : Fin 83, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 83 2
    0x8008000040040080200200000002004004000000000000000100400000002000004008000020000100100200400002004008008000040080000000400800000000000000020040000080200400400802002004010000020040080100200400802002000008000040040000000000000802 0x8010020000000100200200800002000004000000020040000200200000000004008008020000000000200000401001002008010010020080100200200401000004004008010020000080000000000002000000010010000040100200200801002000004008000040080000200200000002
    0xa00e0200600801002c050090140200380b0140200480800e02c058090140240480c01201c0580a010028048080160240380a0160280600a00e0280480a01801c0400b0140200580a0140340480701402c0500b0120200600b0120300480b01c0280480c0160240680a0100300600901602c0580d0160280600a01202c050080160240300a0160200500a0100280500a01201c0400a01201c05009010024040070120200300700e0140380600c0180200600c0180280700c0100380600801802803008010018040080080180200400c01001004004008020020000080000000400800 0x10010000080080100400c0080200e010030060060140200400a0200280300e00c028070080180380a0160380380501e0280600f0140240600f0120400780a02402c0601301e0400901002004c0a00e022054098140260580b81402805c0a01504005c0781a0300600d81802e0680f81c
    0x4004000000020080100100000801002004000008020000040000200200001000002000008000000000000200000400000000004010010020080000000000001000004000010010000040100200400800801000004008020020040080100000800002004000000000040040100200400800002 0x10040040100200400400802002000008010000040000200200400800004008010000040080080000000000001000004010010020000100100200800802000008008000020040100200000400001002000008020020080000000200801000000000010000040040100200200401002
    0x80120280500a0180240600c012028040090140280400901402c0600a0100240680b018028050090120240480b014030048070140300500c0160280580901402c0600b01802c0480b0160280580a0140300480a0120300600c01a0240680c01602c0600c01802c0500c01602c0680d0140340600d0180340580b01402c05809016024058080160240480a00e0240400801001c048080120280380b00e0240480601202404006010020030080100180400700e0200380700e0180300600c014030060060180280400a00c0200400600c0180400600c010030060080100200200400000 0x80080000000401002006004020050080180200500c018030060160180380800802c0380700c0180580902001c0400d0120340500d0160380780a01802807013018030088130220380680c0260500a01301c0580901202a0540c01702604c0a0130360540b0120360700a81b0340700f81b
    0x10020040000000200600400000002008018010000040180200000c01802002008020000000080000000000000000002000000020020000000200400000003002004000010000080280000200004001000000000000000000000000000400000002010008040000000000200600002002000004008010000180200000401c00000000014008030000040000100a00001000008004000010000040000000200404001000008008040040140180300600801801006004010000000000000000000400004006000010030040100280200200400002006008010010020080000100200000000 0x800000000000010000000000000200000000000000000000000000000000400000802000008000000000040080000000000000000000010000000000000000200000000000000000000000040280200000000806002000020040000000000000600400000000008000000000000000000000000002000000008020040000000000200002000000008000040000000180000a00000802000000000000020000000000000000000000000000000000000000000200c0080000000000800000000000000000000000000000000800000000000000000000000000000001000
    (by decide) (by decide) (by rfl)

private lemma h_84 : ¬ ∃ cv : Fin 84 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 84, cv j ≠ 0 → t + j.val < 2 * 84 - 1) →
      ∑ j : Fin 84, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 84 1
    0x40000000000000008040201000040000000040001000000200000000001008000000000000001000000000008040000000040201000000201000000000008000000008000200008000200000040201008040200000040000000040000 0x8000001000000001000000000000000200000000000000040201000040000008000200000040000008000000000000001000000000000000200000000001000000001008000201000040200008000200000000001000000001008040000
    0x1c0805028140c06028140a06030180a060381c0c05030200a05030140c06028140e07028140a06030180c060301410060301c0e05028140c07030140a05030200c060381c0c08028140e07038180a060401c0a060401c0e06038200e06040180c07030180e08038200c060301c08060281c0c06028180e04028100c060300c0806028100c04020180a05028140a05020140a040181406030280c06030200c06030180c06020200804030100c0402010080200008040000000000000 0x80000000000000020080804000100002010180c06050100c04010100c0604020040604010100c040201806050301006050201812040201c0a060401c0c07038181408028280a07048180c0804024180804824120b06028160d
    0x1000000000000000000008040201000040201008000001000000000008000001000000201000000000000040001008040001008040001000000201000040201000000201000040200000000201000000201000000200000000200008040201 0x40000000040001000000200000000001008000201008040201008040200008040000000000201000000000000040000008040001008000200008040200000040000008040000000040201000040001008040001000040001008040001
    0x200c07038200e05030201408040200c080381c0e08038200a06038201209038181209038200e07038180c07048200e080382010090482010080381c1207038240e06048280e080382410060402412080402410090482014080402412080402012090402414090482810090481c10080381c0e08030180c07030180e08030181008030200c050381c0c07038140e06020180c04028180805020140a03018100803018100603018080602010080601008080401010040401008040200 0x2000000000000000400020100404000080404020101006040180c0a040181006030180c0602028140805028181008030100e070301c0c0704028120504828120803820140a06030100d06024160d05034180604834180c06840180e
    0x8000000000000000000000000000000200000000000000000001000000000000000000000000000000000000000000200000080000000000200000000000000000000008000000000000000000000000000000400000000200000000000010000000000000000000000000000000000000000000008040200000000401000000200000000000000000000000000000000000000000040000000040000000040000000000000000000000000000000000000000008000201008000000 0x10000400000080402020080806000000802010100402000000000020080004010000800010100002000101004000000406010200002020100004020180800000100800000100800050000808020081802020201008030100806040100c0600000000000010040000000080001008080202008000003010000201018040200018000000010000201010000200010040200008000201000080202000040000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_85 : ¬ ∃ cv : Fin 85 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 85, cv j ≠ 0 → t + j.val < 2 * 85 - 1) →
      ∑ j : Fin 85, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 85 2
    0x1004000010010000000100000400800800004004008010020000100100400400002002008000010040000080000400400801002008008010000040100100400800802002004000010040040080000400800001002008010010040080100100200401001004004010020000040000000200400801 0x2002004000010020080000000200800000000004008010040040100000000000800000000000020000040080100000000002004004008000000000100200200400001002004008020020080000100200400000002004010000020080000100400400001004000000000020000000000000001001
    0xc0100300600a01a0280500c01602c0680c0160340600a01a0300580e0160280700b0160300580b01802c0580e01a0280700c0160340580b01a0340500e0180280680c0160340580b01e02c0680e01802c0680d0160380680b0200300580e01a0380680d01803c0700a0200380681001a0300800e01a0380700c01c0300680e01c0300700c0180380600c0160300600d0180280600c0160300480b0180240500a0180240580901002c04009014020048090100200400800e01c030060100180300700c0180300500c0180280500a0100200400600c0200200400c010020020040080100200400000 0x40100000600c000020060000100500600c04805008020028030100180280a0100200480800c0240680601c0280480f0140380880e018034098090280440481402404c0981402204c0b80f02e0600a81d02c0500c81702e0600d0190340680b01f0300701201c0380980e01f0440800f022
    0x1002004000008000000040100200000400001000004000020040040000200200400802002000010010000040100000000801000000008008020040040000200200400001000008010020020000000000200800001002008008020000000100200400401000002004010010000080080100400400001 0x4000000010040040000100000000000002000008010000040080200400400802000000010000000000080000200000001000000010020000040000100400400002000004008010000000100200400001001000000010020020000000200200400000000008000010020080100200000800801
    0x9014028058090140280600a0140300600b01402c0500a0160300500b0160280580c0140280580b0160300580b0160300580b0160340500c01802c0480b0160240680b01802c0680b01602c0600c0180300500b0160340580c0160340580d0180340680d01a0300680b01a0300700e0180340700e0180340680a0160340680b0160300580c0160300580c01802c0500b0140280500a01202c0480a01402805009014024048080100240400801001c0400800c01c0380600e0200300500c0180200600a0140280500c018020040080100280400600c0200200600c010020040040080100200000000 0x400801002006008000020040080180500c014030050080180280500a02403807010014028060180280580d0140200601001a02c0700e0160400700d01c04c0600d0220440801602a0400b01702c0540b8130180540b81702c0680b81002a06c0a81903e0780e01d0340540e0210480780f81a
    0x100200400001000002004010000040080000100400000003008010000010000040000100000800000000000010000020000200300200c0080000000000006008000000000000100100300200c0000100400000000000008000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x800000000000000020000000000400000001000008000010000100000000000000000002004008000000040080100a0000000000000000800000008010000000000000200a014008000000000000100200000801006004018000080080180400a0080200500e004030050100140200200801c028010040300380100e00c0000500e0080180300a0000200500c0080080500a02402002004024020060080100300500200401802006010030050060100200200a0100100200c00c0100300600802003004008008030020040080000000400000
    (by decide) (by decide) (by rfl)

private lemma h_86 : ¬ ∃ cv : Fin 86 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 86, cv j ≠ 0 → t + j.val < 2 * 86 - 1) →
      ∑ j : Fin 86, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 86 1
    0x1002004008008020000040100000000401001004008000010000040100200200400800000004010000020000000200400400800002000010000040000100200400400801000000010020020000100200400800802000004008020000000000100200000001002000008000020000100000200800001 0x1002002008008020040000000000200400000000000010000040000000100200000801000000000010020000100200400001002004000000010000040000100200400801000008000010020040100100200800800000004010020000040080200200400801002004000000020040080100000000801
    0x280580901602c058090120300500b01a0280580a0160280500a01602c0480901602c0600b0100280480a01a02c0600a01802c0500c01202c0500901402c0600b0160280580d0160300680a0180300680b014028060090160300680c0140340580e01802c0600b0180300680d01803c0600c01a0300680d0180300580b01a0300600b01802c0580b018028050090140240580a00e02804009012028048080120240400900e0200400600e020048060100180400800c0140380500a01c0300500a0140280500800c02004004010010020060040100200400401002002008010010040040080100200400000 0x10020040100180400400802000006014030070100300300901000c0400500e0240500800c0340480901e0280500f01e03c0780d01a02c0700e0240400681501c03c0b8130240440a00f02a06c0c01e02a04c0c81702e0580c01202a0600d81a0360700d81d03c0700e81a0340600e019
    0x401001004008000020040000000100000000802000004000010040080100200400000001002008000010000000000000400400002000004010010000040100200400000800000004010020000080100200200801000004004008000020080000100400801001004008008000020080080000400400801 0x2000008010020040000100200400400002004004000010000000080200000401001000004008010000040080100400001000002000008010040080000100400400800002000000000040080100100000000002004000000000020040080200400400002004004010010040080100100200001001
    0x300500b0180280500b01802c0580d0160300580b0180280600e0120280580b0180300680b0180280500e0160300600c0160300680b0160300580c01802c0680a0160340580c01a0340600b01a0340700c0160340480d01c02c0600c01a02c0700e01a0380600d01c0340680f01a0340680d01c0380700c01e030050100180300680b01602c0700a0140300500e01802c0680b01402805809014030040090140240580a01002c04809014028048080120200480900e020038070120200400800e01c0300700c0180300400c0140200600a010020040080100200200600c008020040040080100200400000 0x4010010060100080400800001004004008038070080280380501201402808010014030090080280580901c0280680f01c0340580f00c03c0900801c03c0500c0220400881701e03c0a81202c06c0c01602a0540a01402c04c080140260700c81903e0601001c0480880c01b0380740b81b
    0x2008008020040000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000010010000040000180000000000000000000008000000000000000000000000000000000000000080000000000c02000000010020030060080080000400c020010000040100000200400800002000010010040000080000200400001002008010020040080080200600c000010040040000000200000000000000000000000000000000000000000 0x80180300800c0280500a014028030000080080200200803005004018038020060140200500401400801004000030030080180180400a02c028040020000180400a00003801000008020070060080180700c00c040040020000000300000c0000000a0000300500a0140000400801c028050000080000300a00002001006000020020000000000100200000000000000000040000000000000200000000000000000020000000000000000400000000000008000000000000000000000000000000000000000000000000000400002002004010020000040080000200000000
    (by decide) (by decide) (by rfl)

private lemma h_87 : ¬ ∃ cv : Fin 87 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 87, cv j ≠ 0 → t + j.val < 2 * 87 - 1) →
      ∑ j : Fin 87, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 87 4
    0x8006002000000000800000000100040000020004008000000000c006002001800c004001000800400800200080040020030000008002002000000c002003002000c0000010018008000001001800c006000002000c0020010018008002003001000800000200080000000000018008006000000800c008000001800000400300000100060020020008008001 0x100080040010010006004001800c0060030018004002000000800800200300180080000020018000004001001800800000000080080080040008000000000000000c00000100080100040040020008004001001800c00400000080040020030008000004002001001000400300100080040020018000008003002001000200300200000080040000008000001
    0xb005802c01400b005802c01800a006002c01600b005004001600a006002c01600b005803001400c006003001800a006803001c00b005003001800c006002c01800d005803001600e006002801800d006802c01a00d006003001600f006802c01c00c006003001600c006003001800b007003401c00d007803801a00c007803401800d007003c01800f006804001c00a007003801e00d006003801a00b007003001800b006003001a00c006003401400a005802801400b004002801600c005002801400a005802001200b0048020010008004801c010007004002000e008003801800e0060038018008006002801400a004002801000a00400280140060040020010008002001800c006003001000c0040010010004002000 0x40030010000000006001800800c005003001000200c001000801c00a005803001800c005002c012012008002802800d006803801c014009805002601400c804c03e012007808003c01600d007c03601800e007803c022010808804e02301400a0042024012808c05002901180b404e02501600a405003201200cc05a02c01b80c405c02901800c406003b
    0x2000400400200180100000040020004006000001000000800100180100060000010004002000000800000200400100100000030010000000000001000800000000080040020000018000008002000801000600000080100060000018000002004000800c000003000000c00600400200100060040020000004004000800800600300180100020020008000002004 0x8003001000800400100080040020020010004008001002000c0020020020000004002001001000600000180040040000000000006003002000000800200100000060010010000000002002000800800000080000020040020008002002002000c0080000010008000001001000c0040040010000006001001000c006003001800c0080020010000000004
    0xb006803001200d007002001800e004802c01a00c005803401800c007803001c00e006003001a00b006803801a00c006002801600d006803001c00c007003801a00f006803401600d006003001c00b007004001400e007003401800d006803401e00c007003801800e007803002000f006003802000d006803c01a00d008003801e0100060044020010007804001a00f008002c01c010006003001c00a006803401a00c006802c01800d005002c016009005803001200d005802c01200c0058024016008005002c00e00a005802401200a0048024018009004002c00e008005002400e0080030018012008002802000e006003801c00c008003001000c0040018014008003001800c00400300100040020010000004002000 0x10002002001000c010001003002800a0090010024010005006002001a00d0050044014016007003002a00a009803001e009007006801c01700d005403601000a005402601b00a807003601f010805805001a00a807803e02100f008003601e014807405602d01000d004602801780a0058028018008004e03201500d806002a01980c805e03701b00d407e043
    0x8004002000800a008004802001800f006002c018008005001c014009007001c014005002002400800000380100060040010008010005002801400000500100000020000000000000000000000c00c003002001800c000005800000400000000040020000018004000003001801000200d003804401200a0038034022009009004401a01500400340180010040000008002003000c00000a0000000000000000000000000000100000000010000000000000000000000a00200380140000000008000000001001000400e007003802000c0030020018014002004001800c003002800c008006003802001400d004002801c006005002000600900080000060020010000000000000000000000000000000000000000000000000 0x20000000010000008002802000a00500100000000000000000000001000000c0000010008000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000040000018020006009004001800a007000002000e0000020030016008000000c000000000000000a004000000c002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000c004001001800800e004001001c0020000018000006000
    (by decide) (by decide) (by rfl)

private lemma h_88 : ¬ ∃ cv : Fin 88 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 88, cv j ≠ 0 → t + j.val < 2 * 88 - 1) →
      ∑ j : Fin 88, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 88 1
    0x8040201000040000008040201000040001008000000008040201000040201000040001000000200008000201000000001008000201008000001000000201000000200008040201000000200000040000008040000008000201000040201000000201 0x8040201000040200000040001000000001008040200000000000008000001000000201000000001000000201008000201008000201000000201008040200000040000000040001008000001000040000000000000008040201008000000008000001
    0x1c14090402010080382c0e0805020120a058240e090482812080581c100a03824160903824120905830120904028160604824140a04824120b04024160905028120a05028160a04824140804830120a06020140b0582c100c05030160a06824180c0483014090502c14090602c120a048241608040200e0b0482010090381c1606030280c070381c1206030181005028200806040100a07028140a04020180a040280c0a06018100a020181006020200c04030180c0602010080402008080401000040200 0x202010080201010040404018100401018080804018140807030100a03030180a080281c0c04038181007038240e0904028180a03828160b0481c140706038160c040341a0c0783c1e0d06834140f070341e0a068301e0e0804c20100903c2211
    0x1008000201000040000008040201000040200000040000008040001008040201008040200000000201008040200000000000000000001008000001000040000008000001000000201008000201000000000000000000008040001008040000000000201 0x200000000200000040201000000200000040001008000000000000201000040001000040200008000201008040200000040200008000201000000001000000001000000200008000000008000201008040000008000201008000001008000001
    0x201407038200a0804014120a038241406038280c070581c0e09040201007050280c0904014120b0382814060482c0e070481c1009038241607040240e090581c120b030241808040240e0904820160b0382c1607048300e0a0601c120c04824180a0582c100a0581c120a040281206048300e080481c0e090301c0e070481c0c07040180c060281410040201808040180c0805020100a050201404040280c08030181008040180c0803010080603008080201010080402010080202008040200000040200 0x404010080802020100006040101004010200c0404028100a06018140a030381c0a08040140c0702820140604828080805824140b048241809030240e0c0701c18100382c1c0606048180c0702c1e10058341e0906838140e0782c1e1106840240e
    0x80402010080404010000802010080002020080802010000400000100402040080404020000400000080002030080002000080400000000000000080c0201000000000010000001008080003010080400000000000000040203000000000000000000000000002000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000040000010000000000000000000000000000000000000000000000040000000000000000000000 0x10000000000000000000000000000000400000000000020000000010000404010000000000000002020000402000000000000000000010080804000100000000000000000001008000000808000000c0a010181400020201000030080002020100808020080c02010080004030180406040100c02020100800000100402030080404020000004020000006010080406010100c0201008040201010040202000000201000000201000000000
    (by decide) (by decide) (by rfl)

private lemma h_89 : ¬ ∃ cv : Fin 89 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 89, cv j ≠ 0 → t + j.val < 2 * 89 - 1) →
      ∑ j : Fin 89, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 89 1
    0x800002000004010000000080000100200000002000008008010020080100100000801000004004008000020040000000200001000004008008000000040100100200400000000008010020020040100100200800000002004010020020040100000400001002002000010000020000100100400000800 0x100200000000002004000020020080100100200400002002000008000020040100100200400802004008008000020040100000400001001002000008000020040080000400400001004008000010040000100200000401000002000008020020040100000000001001004000008020040040000000000400800
    0xb0120280500a012024050080140300480a0140200500c01802c0580a0140280500b01402c0500a0120300580c01602c0480901a0280480d01402c0580901802c0500b0180240500b01402c0600901802c0500c01a0300600901602c0600b0160340480b01602c0680e0160300680b01803c0580b01802c0700b0160380680c01a0300680b01a0280500c01602c0580b01602c0600b0180300480a012028050090120240380901402404009012020040080120240380601001c0400800e0180400600c0200380600c0180280500a0140280400a0180200400800c0200300600c01802004008010010020040100100200000000 0x200001001003008004018060000140280200c00c008080060180380800e0280500801601c0500b0120200480b00a020068080180340681101a0380800c01e03c0881101a0480601001e0300a81702804c0b0170260700a81203c0540d81802805c0b81303a0580e01f03e05c0d01b03c0800f019
    0x100100400400000000004008020040000100200400401000002004000020040080100200000800002004008008010000080000000200401000004008008020020040080100200400001002000000000000000100000200800802000000010020020080100000400000801004000008010000080100100000800001 0x400400801002008008010000080080200400800000002004000000020040000000000400000002008008000040080080000000400001000008008010040080000000000400800002000000010000080000200000400802000000010000000080000200200401000000000008020020040080100400000801
    0xa0180300500c0140280680a00e02c0500b0180340580c01a0280680d0160380680901802c0480d0160200600e0140380680a0220300500d01802c0600d0160340680b0180300480e01a02c0680c0160340680b01e0380600c01a0280800d01603c0580b01a0380600f01e0300780e0180440800d01c0380700f01c0300680e0160380700b0220340580d01802c0700c0140300600c01a02c0400e0120200580a01202c04008014024040090120180580700e024038060100140280900c014038050080200280400e0140280600a014038040080180200400c00c018030060080180300400c010010040080080100000400000 0x40040200400600c008010060100300600e0180280600e014048050120300400c01802c0400c00c0280800c0220440580f0180340780d01a0340a01402405c0881102e0400b81a0240580a8100240540a8130340540b01e02e0880d8180300600d81f0400740e0190320601001a04a0900b02403c07812827
    0x8010020040000000000000800004004008010020000080000200800801006010020010080080180200c0100300300201c0180600a0240400500c024030040100200300700c0280400700e0280380400e02c040020100100300301000c040030100240400300c0100580600c0380300701201805805002014020080040140400800c02c0300a00802c0480500601c0280500a0080300600801c010050000000100600000400804004004028040040000100000000c000020040000000400000801000000004000030020000000200000400000000004000000020000000000000001000000000000000000000000000000000000 0x80000200000001000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000800001006000010000000080100000600000000006000020000000000100000200000000000000018020000080000200000000001000004008010000040080100000000000
    (by decide) (by decide) (by rfl)

private lemma h_90 : ¬ ∃ cv : Fin 90 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 90, cv j ≠ 0 → t + j.val < 2 * 90 - 1) →
      ∑ j : Fin 90, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 90 1
    0x201008040001000000201008040001000040200000000201008040001008040001000040000008000200008040000000040200008040200000040000008040000008000201008040000008000001000000201000000200008040001008040000008040000 0x201008040001008000001000040000000040201008000000000000200000040000008040000000040000008040200008040200008040000008040201008000001000000001000040200000040001000000000000000201008040200000000200000040000
    0x241207050241008040200e0b03820140804828160903824120a048201607040280e09058240e0904824160c04824100a0581812090502812090482c100905824140a04828140a05828120905020120c0482818080502c160b04030140c058281a0906030120c05024140b05024180b0482812090582010080382c1208040240e07058180c0a0301c0e07048180c06040140a080201810040281c0a05028100806028100a030281806040280806040180808030100c0603018080402010080202010040001008000000 0x10080404010180c0404010080802020140806010080803028140a06030240e05038100e07028280a0803814120604820100a0382c140b0682c120a05834140705824180f06834140e070381e0f088341a0f0583c1e0f0782c1e0c08840221408848260f
    0x40200000000200000040201000000200008040000008000201008000000008000000008040001008040001000000201000000001008040001008040000000000001000040200000000001008040200000040000008040201008040000000040201008040201 0x40201008040201008000001008000000008000000000000000000040000000040200008000201008040000000000200000000001008040201008000200000000000008040201008000201008000201000000200000000001008040200008040001
    0x2c12080481c1008038201408050240e07048280c0704024160a0402412090481c100a0401812090482c120904820160b04024140904024120905020120a04824120a0482c140a048200e0a0482816080502c100905828120905828160a0582c120b0602c140b0582414090482c120804828160a04024140904020100a0481c10090402010070402010090381c10080301c10060301c0a07040180a07028140a04028180806030140a05018100a040281406040201006030201006030180c0402010080402008040200 0x2010000402020100404010100c04030181008000101404050280c0c03028180604020100a06038100c060381c0a08040180c080502012090301c140a05028120a048241a0c040241a0905830140c050301e0e070441809058381c110803c1e0e080381614
    0x80402010000000000000000000000000000000000000000000000080400000000000000080000000000000010000000010000000030000400030180000000000000000000402010000000000000800000000000000000404000000000000000c0000000000000000000000000000002000000402008000001000000000000000001000000002000000400000040001008080600000000000000000000000040000000000000000000000000000201000000000000000200008040001000000000000000000000000000 0x10080400000080402010000400010100000000000000000000804010000402020000000000000804000000400000080000000000402030000002000100000000100404010100002030080404020100000020080000030000004020000002020080c02000080c06000100800000000002000100802010080c0000010080000000080000008000200000000001008080201008000000000000202000040400008080601008000000000000000010040000000000000000040201000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_91 : ¬ ∃ cv : Fin 91 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 91, cv j ≠ 0 → t + j.val < 2 * 91 - 1) →
      ∑ j : Fin 91, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 91 1
    0x1008000000000000000008000000000000000008040000000000201000000200000040000008000000008000201008040000000000001000040001008000000000000001008000000008040000000000200008000200000040201008040200000040201 0x40201008040000008040001000000001000040201008000000000040000008040001008040200000000200000000001008040201008000000000000000008000000000000200000000201000000001008000201000040001008040001008000200000040001
    0x7030100e060301c0e05018140a07038100e06020200e06040140806038140e070201c0a04038200c06038180e080301c0e050401c0c08030100c070281c10050381c0c090381410060301810060381c0807030100e09030200e07040200c08048140e06030281205040180c07040140e07030200e050481c0a070301c0e080281810050301c0a07028140e07040140c06030180c060280c0a04020180a06020100a050281006040181408040280c06030201006030180c06020200c06020100c0602010080201008040200 0x2010000402010100400010000404000100800010080004020101408010100c04030200406050100c04020281408060300c0e06020180e020301c0608030141005020140e070382c0e090581412070102c120405828100906018100e048341c0b
    0x8040000000040000008040200000040001008000001000040201000000001000000001008000201008000200000040200000000201008000201008000000000000200008040000000000201008040000008000001008040201008000000008040201008040200 0x8040201008040201000000201000000001000000000000000000008000000008040001000040201008000000000040000000000201008040201000040000000000001008040201000040201000040200000040000000000201008040001008000200
    0xa05824100903820100704028100a0481c0e09050180e080482c14080482412090382014080302412090582412090402c160804828120804824120a0402414090482414090582814090401c14090502c100a05820120b05024120b0502c140b05824160c05828160b0482812090582410090502c1408048281208040201409038201208040200e08040201207038201006038200c06038140e08030140e05028140805030100c06028140a030201408050280c08040200c06040200c0603018080402010080401008040000 0x10080002010100802020080806020180c0804000080a02028140606018140c030201008050301c08060301c0e05040200c06040281009048180e0a05028140905024120d06020120d0482c180a06028180f07038220c0482c1c0e088401e0f070401c0b
    0x2010080402010000002010080402010080804020100c04010101006020100c04030000808030080804040200804030200c0404020080403020100a03018140400008080602020080604028080a030180800000181006020301c0a03010100804018080a020080c04050080402050180002030101008030180800010081406010100402010000000030100404000000000000100c0201000000000000000000000040000000000201000040000000000201008040401008040200008000201000000000000000000000000000 0x1000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000080401000000000000040202010080200008000400000080000000000201000000000000000000000000000000000000000040201000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_92 : ¬ ∃ cv : Fin 92 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 92, cv j ≠ 0 → t + j.val < 2 * 92 - 1) →
      ∑ j : Fin 92, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 92 1
    0x8040200008040000008040201008040001008000000000000201000040000000040201000040200000000201008000200000040201008000000000040200008000200008040200008000200008000000008040200000000001000000000008040001000040201 0x8000000008000200008000000000000000008000001008000000008040001008040200008040201000000001008000200000040000008000201008040200008040000000040201008000200000040001008000201008000200000040001000000201000040001
    0x200e0805020100a048201209048280e080401c0e0c05020100704024160b0502010070402012080402810070502c140a04820120804828140805828120904024160904024120905828120a05824140a05828100905024120b04820160c0502c160b06028140b05828160905030140905028140c048241008038241007040241009038201206038200c060401810060381c10070381c0a05038140c06020140805028140a050281008050280c08020181006030180806030180804010080c0202010040402010080201008040200 0x402010000804010080c0803020100603028100804030180405028080a05028100e07030180c06028100e0a038280e07048180e0804824160a0382c180a0502c1a0d048381409060341a0b06840120d0803c1e0f070381a0e078341c0f088301c0e07048260e
    0x1000040001000040001000000200000040200008000201000040001000000000000000000008000000000040200000000001008000000008040001008040001008040201000040001008040000008000001008000000008000200008040200008040200000040001 0x40200008040000008040000000040000000040000008000000000040001000040000008000001008000200008000001000000201008040000000000001000040000000000000000000200008000000000000001008000001008000001008040000008000201
    0x200e080302010050401c100b0301c10060482c10070481c0e09038201406038240e0a038240c080402014070402410080501c12090381c1208038280c090501c120b04024160a03820120805818100903824120904828100905024100c0382016080502c100a05024100b0502014060482c10080482012080481c1408028200c08040180a07030201008030200e060481c0e08028181007040140e06038180c09030180c05030180a050201408050280c06040180c06040200806020180c06020100c0401010040201000040000 0x80002000100004010100804030100804050080c0803018100603030080a040181c08040281408030181008050180c0e05028200607040240a070381c1403048240e0a0581c140d058241a0c04840120a07028160d0502c1809060381c0c0702420140603c1c0f
    0x80000000000000000080000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000404000000000000000002000080c00000100400000181002000100c04000100400050101404020080c0004000080002000040601008080600018080c030200808050181406020200c04050181004000101406040180806020180c06050280406020200c0405020080403018080203008080203010040201008080401008000200010000000008040000000000000000000000 0x1000040002000040202000080402008040601000040200000040200000040001008000200008080000008080002000040000018080203010000002000000002010040001000000201000000001000000000000000000000000200000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000001000000001008000000008000200
    (by decide) (by decide) (by rfl)

private lemma h_93 : ¬ ∃ cv : Fin 93 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 93, cv j ≠ 0 → t + j.val < 2 * 93 - 1) →
      ∑ j : Fin 93, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 93 1
    0x1008040001008000001008040201008000201000000000000040200008000000008040200008040000000040201000040000008040201000000000008040001000040001008040001000040001000000001008040000000000200000000001008000200008040200 0x1000000001000040001000000000000000001000000201000000001008000201008040001008040200000000201000040000008000001000040201008040001008000000008040201000040000008000201000040201000040000008000200000040200008000200
    0x70401c100a0402014090402412090501c10080381c180a040200e080482c160a040200e08040241008050200e0a05828140904024100905028100b0502412080482c120804824120b05024140b04828140b05020120a0482416090402c180a0582c160c05028160b0502c120a06028120a050281809048201007048200e08048201207040240c07040180c08030200c07038200e07038140a07028180c04028100a05028140a05020100a050181004030200c06030100c0603010080201018040402008080402010040201008040000 0x201008000402008040604018100803018140804020180c02028140405028140807038180c060301408070501c1407038240c0704024120b0501c160c05028160d068241c0a048301a0d058342009068401e0f078381c0d0703c1a0e07844180e070382413
    0x200000040000000040200008000201000000000008040200008000001000040000000040200000040200008040201008000001000040200000000201008040001000040000000040001000000201008000201008040201000040000008040001000000001008040001 0x40001000000201000000000008000000000000000008000000000040201000040201008040000000040000008000000000000201000000201008040000000040000000040201008040201000040001008000000008000001000040200008000200000000201
    0x80381c12080402c0e070601c12090402810090402012080501c0e0904028140905024120804824120b0481c100705828100a04028120a06028160803828120b040241208050241609048300e0806028160a03824120b05028160905828140c04030140a05028180a0602c120c05828160805824140a04024120a050281409048280e0b040241007048200e070482410080481c14080301c0e070301c0c050381c0a060281c0a06028100a050281408050200c0a05020100a03018100603010080402010080202008040202008040000 0x400000080400000180402030080c04020100808040180c0405018040a03028180804028100604038140e0602024080703010160704020140a0302c0c0706824160804820140c06828160a06830160f0383c180c0702c220c070401a1109044200c080381e14
    0x2000000000000000000000000000000000000000000000000000000000080402000000000000000400000000002000080000010100402000000406000000800000080806010000400000080000010080406010100002000000800030000c06020080400030081002010000000020180c00020200c08040080c06060300c00010180406020180802010100806030080406030200800020100c06000080002030000c04020180404010000c0000008040001000080202008080401010000201000000000008000200000000200000000000 0x1000000001008000001008040001008000001000000000000000000008000001010000201000040000000080400000000000008000000000000200000000000008000000000040400000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000001000040001000000000000040000
    (by decide) (by decide) (by rfl)

private lemma h_94 : ¬ ∃ cv : Fin 94 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 94, cv j ≠ 0 → t + j.val < 2 * 94 - 1) →
      ∑ j : Fin 94, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 94 2
    0x8010040040100200200000000002000008010040000100200000000802004000010000020080080200400400800004000008020040080100000400401002000004008020040080000100400400800000000000010040080100200000800001004004010020000080100200400800000002004000000040000000100200400002 0x10000040040080200400001001004000010020040080000000000000802002000000000020080100000200400800004008008000000080080100400400802000004008010020000100200400800802000000008020020080000000000401000004008000020000080080000000800800000008008000000080080200400001002
    0x2c0680c01a0340600a0140340600c01a0300600b01802c0680d0180340580b01802c0780c0180300700d01a0380680c0180300580c01802c0600f01c0300800e01c0340600e0160340780b01a0340600e01c03c0600d0180300680c01e0380700e01c0300680f0200340680e0160400780f01c0340780d01c0400801001e0400780f0220340780e0160300680f01c0380700d01a0380700e0160300780b01c0340680d01a0300500e0180280580a01402c0580c0160240500a01202c05008010020048070120200280700e0180300700e01c0300600e0180300700a010028060080140280400800c0200300600800802004004008020040000080100000400000 0x2004010020060100100300600c0180300c0180380600e0240200500e018038090160180400a00e0280580b01a0340980e01403c0580c01c0300900d02004c0681502204c0c8130320400a81602606c0a8110300600d81602805c0a81c0360640d81804806c0e82603a0880e82003e05c1402203c0940f01c04209411824
    0x8000020020040100100000800802000000010000000040000100000000000000008000010020040000100000801000000000008010040040100000000401000000008010000000080000100400000000004000008020040040100200000401002000004010000040040080100000000002004000010020020080000000200001002 0x20040080080000200400001000000008020040000100100200000801004008010010020080080100200400000002000000010000000100000400400801004008008000020000100200200800802004008000000000080100100200000801004008008020040000080000200800801002000008010000040100000000400802
    0x2c058090180280480b01a0240300c01202c0600a0100200500a0100300600b016024058080160380480a0160240480b0140280500a01202c0500c01c0280600b01802c0580b016034050080140300580b01602c0480c01802c0580b01e0280580d01202c078090140300580b0140380600d0160300600a01a0380600e01c0340600c0160280700c0100300600a0180280580b01002c04808016038048080160240480b0140200400b014028050090160240480a0120240500800e02804806010024030080100180400700e01c0300700e0180380700e0140380600601c030030080100200400800c0180400400c0200200600c010030040040080100200400800 0x200000801801008008018040080140180701000c0380700a0200180800e0100480400802002807008020058050160240400c0120240580c0140280480b01c030038110160300900f01a0400980e0200500800f02a04c080100220580781102e0540901c0320440e01b02e0680c81a0280640e8130440580a81a02e0740e817
    0x400001000000004000000040000280300801402004004000010000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000020000020080000000000800800006000000000000040180300600000000000008020000000040080000000800800002008018040060100180000400c0000200200001000 0x100000000000000000000000000000000300200000000006010010050060180100700400c018030000040000100200c020030060080300300a0140100600a0140000400e01c02807004010028020100140200400e01c0400300c0080400500402c0300601001c048010080240580600e00c030070120180380701200c03807002018038060120180280600e01c07007002018038020040080380600601c000060080000280000000c008050000080300100a010000010000000180200a0000000500000002801000000000000000040000000200000000002000000000000000000100000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_95 : ¬ ∃ cv : Fin 95 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 95, cv j ≠ 0 → t + j.val < 2 * 95 - 1) →
      ∑ j : Fin 95, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 95 1
    0x4008020020080100100000000001000004008020000080100000000401002000008000010040040100200200400002000004010020040080000200200801000002004010020040000080200200400000000000008020040080100000400000802002008010000040080100200400000001002000000020000000080100200001000 0x8000020020040100200000800802000008010020040000000000000401001000000000010040080000100200400002004004000000040040080200200401000002004008010000080100200400401000000004010010040000000000200800002004000010000040040000000400400000004004000000040040100200000801000
    0xc0160340600d01a0300500a01a0300600d0180300580c0160340680c01a02c0580c01603c0600c0180380680d01c0340600c01802c0600c0160300780e0180400700e01a0300700b01a03c0580d01a0300700e01e0300680c0180340600f01c0380700e0180340781001a0340700b02003c0780e01a03c0680e0200400800f02003c0781101a03c0700b0180340780e01c0380680d01c0380700b01803c0580e01a0340680d0180280700c01402c0500a01602c0600b0120280500901602804008010024038090100140380700c0180380700e0180300700c018038050080140300400a014020040060100180300400401002002004010020000040080000200000000 0x8010040080180400600c0200200800c0200400a0180400900c01c0500600e01c040070140340380a0180200580b01a034070150200300880b01c03c0701401a0440a00f02e04c0981a02a0680881502c04c0d8160260680d01d02c0580b81603c0700d81d0300980e81f05007c1101d0420800b8280480781281f03a08812825
    0x2000000010000000000100000800800004004010020000000000100000001001004000000020020040080100400001000002008008020000080080000000000801002000010010040040100000200801001000008008000000080100100400800802000000008020040000000100200400801004000008020040000000100400000801 0x10010040040100000000000002002008010020020080100200000800802000004010020000000000200200801002002004008000000080100000000400802002004010010040040100000400000002002000010010000080100200000400001004000008020000000100200200000802000000008000040080100100000801001
    0x901002c0480a0180280600b0120300500b018028048090180240500c01402c058090160280580d01402c0580c01402c0700a0140280500d0160280600a01602c0600b0160380500b01a02c0600b0180300480a0160300580b01c02c0680c0140380500c01a0300580a01c02c0600d0160340700a0180300700d0160300680f0160300780d018034058100180340680a01a02c0700b01402c0600d0180280680a0180280500b01602c0500a01602c050080140300400a01402404008012020048080120240380801201c0400700e0200380600c01c0300600c0140300600a014028040060100280400600c0180300600c01802006008010030020000080100200000000 0x40000000400000002002000018030000100280200e0100180500a01001808008020050030120240300b00e0180480b0100240680a0140340380b02002c0780d01c0400580c01a03c0700d0220380901801004c0a01203004c0b01003005c0881a0300600d8150320580b01a02e0540d8200360701101b03c0780d02303a0800e019
    0x80000000000000000000000000000000100100200400000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000100200000000000000000000000000000000000001001000000008030000000000000800800803002000000000060000000000000c0000000201000000000004000000000040000000600c00802004000008010000000080100000000000 0x100100600c01800002000000000000000200100801001802000010000030080080200200401c0200700201c0180200e0140300400401c0180600a0240480500c0240380b0080340400800c014028060060180280900a0140400600c00c0300400801c0480701001c0400a00a0240300500e01805806012028038060100240680300e024020030000180500800c00403007010010048040040080380a00400c0200000000c0200300201002800004004028040060100000000a0080000000800c000020000000000000000001805000000020020020000100300000001005006000010030000000180000000000000000000000000000040000000200000000
    (by decide) (by decide) (by rfl)

private lemma h_96 : ¬ ∃ cv : Fin 96 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 96, cv j ≠ 0 → t + j.val < 2 * 96 - 1) →
      ∑ j : Fin 96, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 96 1
    0x40000000000001000000201000000200008000201008000201008000201000000000008040001000040200000000000000040201000040201008040201008000200008000200000000201008000001008000000008000001000000000008000200000040200008000001 0x8040200000040201008000200000000201000040200000000200000000000008000001008000001008040200008040001000000201008040000000000200008000001000000000000000001000040200000000201000040001000040000000040001000000200008040201
    0x1c0e08040180e07048241207040240c090401c1608028240e08048200c080402016080382814090402010090381c0e08038241206058200e09050201608040241007048240e0904024100b0482c12070482412090481c180904028120805020100a0481c18090382c160a05024120b05824140a0382814080502c0e0a05024160a040201407048200e08040180e07038240e05038200c07030180e070301c0e06030180c06038100c05018140a030201008030200c0804010080603018080202018040402008040601010080201010040201000000000 0x200008000001008000401008080401010100004028080405018180805028180803028140a070301412050301c0a060301410070381012090382c100905824120c0402c180a05034100807038140f07034220b05038180c07030160e0783c1c0f06840220e088301a12
    0x1008000000008040200008000001000040201000040000008040000000040001000040000008000000000000200000040200008000201008040200000040201008000200000040200000000000008040000008000001000000200000040200008040201008040201000000001 0x40000000040000008000200000040201008040201008040200008040200008040000008000000008040001000000201000040200008040200000000200000040201000040000000040000008000001000040000008000201008000200000000201000040200000040201
    0x240c0804820120a030201408048300e0804818100b0381c1207048240e0b0581c120a040241406040200e09050200e0904024140a05028100805024140a04028120705030100905818140b0482818080502c100906020120903824160a0402c0e0b06028160c04828180906030100a06020160c0482414080482c10090401c1009040201207038200c080401c0c07030201207040200e07048200e07038140e07038180c050301c0a06030100804020140a030201006050280c08040180c08030181006020181006030180c0402010040201000000000 0x80402010000804020100c0202018080803018140a03020100806038040c05020100e040282008060280c10060281c0c0503828040903814140c0381c1406060340e0c05024180c050341c0a0602c0c0f07828160e04034260a06044160c080381c12068341e0d090501e0f
    0x8040200000040402010040202008040603008080202008040403008000000000000000000000000000000000000000000000000000000000600000000002000040001000040000000000000000000000000000000000000000000000000000000201000000203000000200000040000000000000000000000000000000000000000000000000008000002018040000000040001008000000008040200000000000008000000000000000000000000000080000010000001008080200010000201000040001008080201000080201008000000000000000 0x800000000002000000404010000802030080c0200008040000000000002000000000000000000018000200000040804010100602028180403018080a010080c08020080400000080000000000000010000004000000c00000180c0a020001404030300c08050100802010000402000000000010000002000000402000000000010000c00000000c0201010000201000040000000000200000000000000000001000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_97 : ¬ ∃ cv : Fin 97 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 97, cv j ≠ 0 → t + j.val < 2 * 97 - 1) →
      ∑ j : Fin 97, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 97 1
    0x8000000000000200000040200000040001000040201000040201000040200000000001008000200008040000000000000008040200008040201008040201000040001000040000000040201000000201000000001000000200000000001000040000008040001000000200 0x1008040000008040201000040000000040200008040000000040000000000001000000201000000201008040001008000200000040201008000000000040001000000200000000000000000200008040000000040200008000200008000000008000200000040001008040200
    0x90381c10080301c0e09048240e080481812080382c10050481c10090401810080402c10070502812080402012070381c1007048240c0b0401c120a0402c1008048200e090481c1208048201609058240e0904824120903830120805024100a0402014090383012070582c140a04824160b04828140705028100a0581c140a0482c1408040280e090401c10080301c0e070481c0a07040180e060301c0e060381c0c06030180c07020180a030281406040201006040181008020100c06030100404030080804010080c0202010040202008040200000000000 0x10000400000080400020080404020080808000201404020280c0c04028140c04018140a05038180a09028180e05030180a080381c08090481c16080482c120906020160c050281a08040381c0a078381a11058281c0c06038180b0703c1e0e07834201107044180d
    0x201000040001008040000000000001008040000000000200000000201000000001008000001008040001000000200008040001000000000008000201000000000008040200000040200000000200000000000008000200008040001008040001000040001008000000008000201 0x40200008040200008040200008040000008000001008040201008040001000000000008000000000040000008000201008040200000000000000040200000040201008000000008000000000040000008000200000000200000000000000000201008040200000000001
    0x8048200e08040201206030201006048240e08038201009048200c070481c0e09030200e07038241408040180e0a0401c14080402412080382412090401414080402c1009050201008050241208030280e0805024100a04020120a05824100605824120a04028160904028180b050200c0c040201208048201208040241008030181208028240e08038181008048181008030200e04038180e06030180c06028180806030180805030100a050281408040281008040180c0a040180c08030201006050180c06030180c0402010080202008000201008040200 0x402010100006020100c04010100806020280806050181006040201008040180c0a05020180a03028180e07038180e090300c100503820080a0482810050401c140c038380e0706020160b04030120c0582014060683c1211050381e09068281e1107028140f08030220d
    0x2010080400010100804010080402010080802000000004010000000000000000000000000000000400000000000000100400000000400000080804000000000000000000000000000000000000000000000000000000000000000000000002000080006010080800000000404000000c00000000004000000000010000000000080000010001004000200002030000c04010200004030000c00030000000000000400010000000010000000040080402010080400010080404000100404010100c0402010080202000040000008000200000000201008040000 0x80002010180404010100002020100002000000002010000000020000000020000000020000006020200800020180c06000200802020080c08010100804030101402000080000010000400000000002020100000020180000000100400000100006000100800060000c0400008000001000040000008000000000000000008000200000000201018000000008080000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_98 : ¬ ∃ cv : Fin 98 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 98, cv j ≠ 0 → t + j.val < 2 * 98 - 1) →
      ∑ j : Fin 98, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 98 2
    0x1000004008010010020000000000400001002000004000000000080000000400801001004000000010020080000200200401000000008000000000040080000400401002004000000020040040100100400401000004004008020020080100100400800002004000010000020080080000200400802004008010020040080100000000401001 0x802004008000000000000100200000800800004004000010040080080100000000801004000008010020040100100000400802002004010010040040100200000001001004000008000000000100100200000001002008008010020040080000200800001004008000010000000000100200001001000000010000040040100200000400001
    0x300600b01c0340580e0180300680d01a03c0700c01a0340600d0180300680d01802c0680d01a0380600d01c03c0780e01c0340680d01a02c0600d01c02c0600f01e0400800d0180400700e01e0380700f01c0340680c01c0340680f01e0380880f01c03c0800e01c0380701001e0380780f01e0340700c01e044070100220380881002004008010020040070100200380680e01c03c0780c01c03c0700d01e0380600f01e0340780c0180300600d0180300500d0180300700a0160340580b01802c0500c0180280600b01202c0500a0180240480b012020050080100240380701201c0380800c0180380500a0140280500c0140200400a01402004008010018030040080080000200400800 0x4000010040040140180400a00c0280500801c01809006014048040100240400a016020048090120240680d010034068060180200601301604c0800c0260280600a02003c0701801e0440a80e02204c0a8150300580b81802e0700b01803206c0c81a0380700d81e03a064110230300681201d04609c100240460940f02604609013022
    0x400800002008000010020000100000200400002004004010000040000080000400000002004004008010000040100000400000001000004010010000000100100400400002004000008000040040100100400800801002004000000040040080200000000800000000008000040040080200200401000002004008000000080000000000801001 0x2002004000010040040080100000000001000004008020000040080200400401001002000008020020040100100000401000004000000020040000000200200400801004008000000040080000200200001001000004008020040040000200200800001000000010020020080000100200400801002004010020040000000000200800001
    0x280580b01602c0480a0160280500b0180280580b01202c0500b0180280580a01602c0600c0140300580a0160240600b0120300580b01802c0580b0180280580b016034068090180280580b01802c0580d0160300680d0160300600b0180300680d0160280600c01a0300580c01c0300680c01a0300580c0160340680d01e02c0680e01a0380680d01a0340600c01e0340600d0160340700a01c0300580b0180280580a014024058090140300480b012028050090140200400901002404809010020058070120200400900e0140400800c0180400500c0200180600e01002804008014028030060100180300a00c0200400800c0180300600c01001004008008010020080080100200400800 0x10020000100300200c0180200c0040200700001c038030100140480800c02c0300a00e028058060160340380d014028078090160400380d0200280780d0200300701101404c0600f02e0300a81501e048098140220640a81402e0540d01902a0640d81402e05c0d0170300640c81a0380700e01b03807c0e01e04606c0a81e03806410820
    0x20040000100000000000000000000000020000000400200c0200100200000003002000000000020040080000000001002000000010000000100000100a00000004004004008010000040100000000000008002000000010000040000200000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0080000000000000 0x80100200000800000000000000000000000000000000000000000008010000000000000000c0000000000400003000000008000000000000000000000000002000000050060000080000000801000000000010000080080180000a0100380100c0080200201401803005006010030080020240400801c0200400b00e0140280400c0280580601202004801014024068080120440600c0140240480c0180300500601001c06008014024030080120140600a01202c0580c0140180500a0160280600a0100240400b00c024038060180280500600a01c0400701001c0380501001c020020040080300600a00c0200400401001004002008018020000000000000200000000
    (by decide) (by decide) (by rfl)

private lemma h_99 : ¬ ∃ cv : Fin 99 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 99, cv j ≠ 0 → t + j.val < 2 * 99 - 1) →
      ∑ j : Fin 99, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 99 2
    0x1002000000000020000080100000001002000004008000040040100100000800001004008008000000000100000400000802002000008020040040000000200801000004000000020020080080200200400000004000000000020040100100400400002002004000020020080080000000000802002004008020040000080000400400801 0x800000002000000020020000080000200001000000004008010040080000000200401002000008000020000080080100400000800004000000010020000100200400001002004000010000020080000200200000000000008000020040000100000400801002004004000000040040100000200001001004000010020020000100100200001001
    0xb01802c0580a01002c060080140240480c0180280580b0140280480a0180340580a0100200600b0160280580b0140300480a01c02c068090120300600b0160280400c0160280680c0140300580a01a0340680c01402c0580c0160280600a01a0280500f01a0300580c0140300700b01802c0600d0160280680c0160380600d01a0340580b01c0300780d0180340680d01c0380680c0180280700e0140380580b01a0300580d01802c0580a01402c0600701801c0480b0140280500b010028058090140240300a0100200400800e0200380701001c0380700c0140400600c0140280600c0180280600a010028040060140200500600c0180300600c0180300400c010020040040080100200400000 0x100200000801004004008030020080200400400c0280500a0100380800602c038030140240500701202c040090160240400c01a02c0580f01c0280600e0180440680f01a03008810020044090110280400781702c0440801302a04c0d0100240580a01b02c0680d81802e0740c01803c05c0c01803c0640f81d0380740d81e
    0x400000002002004008010040040100200400400002002000010010040040080100200800001000000000020000040100000000400801004004008010000080100200000800002002008008000000000000000400801000004008008000040080080000400400802004008000010040080000100200000001004008000020000040100000200400002 0x1000004000010020020000100000000800001002004010000020080000100200801001000008000020020000000200400000000000004000010020040000000000001000004008008010000080000200400400802000008000010040080100100000401002004000000020040080100100200001001000008010000020040100100400001002
    0xb01402c0780c01a0340580b01a0300600d01a0280580b01603c0600d01a02c0601001602c0700b0180300600e0200300600d0140300780d0160340580c01a0340680f0180300780b01c0440700b01e0300600e01a03c0700d0180380680e0200340580f01c0300800e01c03c0600e020034070110180300780f01c0400680f022034080120200380880f01a03c0780d01e0380601101c0340780d01403c0580c01a0300580b01602c0680c01202c0580901a02c0580901402c0500b016030050090160280500b0120240380901001c0380801201803809010020040060100180300700c0180280600c010030050080140180400800c010030060080180300400c008020040040080100000400000 0x40000000400200c0180200e00c0200900a0180300a00e010060070140300300e0140280700a0160340680c01403405808020028068110180400880b01e0480880e024050068160220400b80b02a050088150340540981a0300540e01702e07c0a8190400680c81f0300680f81f0420900d82004407c1002404207c1282203c0881301c
    0x10000000080000000400400801004008010020040040100100600c000020060000180400200401802002010008040000080280100c00002802002010010000060180000300a0100200500a0080180700a01802005004008008060100100380300c01c02801004024010070000200200700600c0280501001002805010024018060100040300800c0100480000400001808000018000030020000180100600c0000000a010030010000000000100c00c018000020000100100a010038000000080100100400002800004008000000000040000000000c0000000200000000008014000000020000000000000000000002000000000040000000000000000000002000000000000000000000000000000 0x4000000000000000100000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000140000000000002000000000000000000000080300000000000004008000000000000000100000c00000000000000040000000000000000400002000000018010080000080300600002000000000000020000000100100000800001000008010000000080180300000c0080000000400803000008000020020040000100200400000
    (by decide) (by decide) (by rfl)

private lemma h_100 : ¬ ∃ cv : Fin 100 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 100, cv j ≠ 0 → t + j.val < 2 * 100 - 1) →
      ∑ j : Fin 100, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 100 1
    0x1008040201000040201000000000008040201008040001008040200000000200000040201000000001000040201000000000000040200000000200008000201008000000008000001008040201008000001000040200000040200008040001008000000000000000008040001 0x8040200008040000008000001000000000000000201008000000000000000008040200008000000000040200000000000008040201008040200000000200000000201008000000008000000008040200008040200008000201000000200000040001000040200008040001000000201
    0x18120904024160804028100904820120b040200e0704828120a05020120903828180a050200c090502812090402814090583010080501c100a05024180905030120905024140904024160904830140b05828140b0482814080482c140b05824180d048281a0a06028120a06028140c05030180c06030140c05028140b03824160a0582c1009058241408040241005038240e070481c100a0301c0c070301c0e06030140c070281c10040301c0a05038140a06020100c050281806060300c0805010080803010140402020080403010040401008040001008000201008040000 0x402010080802020180c04030180c0803028100804020140a07030141007040180c08038200c06030200e07048240c0904820140c058200e0705018120705824120b0483c180b060341e0c04830140e0683c1e0d0703c180f09044260e0784022120884820120982c2413
    0x1008000200008040200000000000008040200000000001000000001008000000008040000008040200008000001000040200008000000000040001008000000000040201000000201000000001000000000000040001000040200008040200008000200008040000000040001008000000 0x201000040201000040201000040200000040000008040201008040200008000000000040000000000200000040001008040201000000000000000201000000201008040000000040000000000200000040001000000001000000000000000001008040201000000000008000000
    0x1812070402410070402010090301810080302412070401c1008048241006038240e070481810070381c120a040200c07050200e0a0402012090401c1209048200a0a0402016080482810080402812090401814070402812080502010090502c12080302c120905020140b04820140c058281006060201009040241009040201208040180c090401412070401c0c08040240c080401810070201c0c07030180c06030140c04030180c04028180805028140a040201408040200c06050200c06040181008030280c06030180c0602010080401010040001008040201000000000 0x402000080404010180404030080c0603020080403018100405010140c03020100c05020100c05020140e050381808060382010080381c1407018240c0804014160a058240a09048301807078240e0c04030160906028180d0482c0e0f08824260b0803c160e0583c24100502c2011
    0x80402010080802010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000010080000000000000000000002000000000000000000010000000000100400000000004020000006000100002040280400000200404040101002010080406000000800000080406020100c0602008080000000040003008040601010080202010000401008040201010080402008000200000040000008000001000000000 0x2000080802010080802010080804020100404050281008040200804000180804020180c04010080c08030181004020080400020180c0201008000401020100c040200404020100000020200c0400018140200000140600000000002008040405018040002010040001008000400000080402000000403008000000008040000000000000000000601000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_101 : ¬ ∃ cv : Fin 101 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 101, cv j ≠ 0 → t + j.val < 2 * 101 - 1) →
      ∑ j : Fin 101, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 101 2
    0x200800800004008008010000000000100400400800000008010020020080080000000000001000008000010020000100100400801001000008008020040040000100400800802004008010000000000000100000401001002004008010020040100000000001002000008000020020000000200200000000004004010020040040100000000001001 0x100200000002002004008000020080000200200800001000000008020000040100000400001000002008008020040040000200000800801000004008010000040100100200800001004008008020020080000000200801002002008010000040080100100400400001000000008010020080000100000000800002000008020000080100100400000001
    0xc01402c0680a01802c0580d01a02c0680b01402c0580b01a0340500d0180280600d01c0380580b01402c0580b01802c0680c0160380680d01c02c0480b01a0280580c0120380700c01a0340700f01a0340600d0160300600a02003c0600e0180340700d01a0300680c01a0340501001e0340700b01a03c0780d01a0380600c01a0300800f01a0400700f0220400780e01e0300680d0140380780c01c0340680e01c0380580d0160300580901a0300500d0160280680b0140240680a01802c0400b01602c0500a01202c040080120240400800e0140380700c018038060100180300600c0140300500601803004008014028050080100200400600c0180300800c0180300600c018020040040080000000400800 0x80200400801802008014010020080140280600c018028050120200300a010024030080120280680b0100340500b0120280700a0220300680b01404c0801302604409813022044088150260500900d0280540a0180300640d81a0340540b0150300680a81b0300581101a0320840e81f0280840c81e0460601181e03808c0e82004c06c12820
    0x80200200400000004008008020000040000200400401002004000000010000000080100400000000002000010000040080080000000401002002004008010040040000100000000801000008000020020080100200000001001004008000020020000100200000400000004000000010020080000000400400001004004000010040000000100400800801 0x400801001004000000010000040080000400400002000000010000040000000000200000000000008010020000000100100200800000002004010010000000080100200000001004008000020000080080100200400802000000000000020000100200000001001000004000020000000080200000800801000004008020020040100000400401001
    0xc0180300500d0180280600b01202c0680b01602c0600a0160340600d01a0280580a01a0380680c01602c0580d0180280680c0140300580b01a02c0580e01a0300600d0140340600c01e0280580d0160340700c01a0380680b01c0340700c0160380700d0180380580c01c03c0600e01a0300780d01a03c0680e0180300781001a0300800e01a0380700f01c0300701001e0340680e01a0340700d01a02c0600e01602c0580c01402c0580b01a02c0480a0160280600a014030048090160280500a0100200500901002c040070120240400900e01c048060100240300700e0140380800c0140300600a0140200500800c020040080100200400800c0180300800801003006008010020040040080200200400000 0x200801003002004018040080180180500a0180280900e024050060140140400a0140240500e0180180600701c02c068100140280680a01a0480701101a0400800d0220440781202004c058110220400a0120300700981501e0400e01b0320600c01703606c0a81d0380541081a0300840c81d03c0601002203c0781081b03e0840f01e0440740d824
    0x8010020000000000000000000000000008040040080000000400401003000004000000060080180400c01801002002000030010060080200100000c0080300a01002804000000000040020040000000000c01803008018040090040100280501202c0400c00c0040400200c03004801010010028030040180580800e01800803000008030060080100200100601c0100b0060000400101201401809004000030010060180100600e010010010060140180400600c010010040000280200000401802002000000000040040000100000c018030020140180300400c0200400400401800002008000000060000000000000000000000000000010000000000000000000000000000000000020000080000000000000 0x80100000001002000000000000000000000000000000000002000018000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000080000000400000000000008000000000000100000600000000000000000000000000000000000000002000000008010000140080000600004002002008018000020000200200200c01002002008010010000000000000000400800
    (by decide) (by decide) (by rfl)

private lemma h_102 : ¬ ∃ cv : Fin 102 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 102, cv j ≠ 0 → t + j.val < 2 * 102 - 1) →
      ∑ j : Fin 102, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 102 4
    0x2000800000300100080060030008000006003002000400000200200040080010010000000002001800c00200100080080040040018010004003002001000000100180000020000000004002001000000c004000000000c006002001000c0080010020008002004000800c00400300080000040040008010000000001800400200100000080060010020000002000001000400400000180100040000008004004002 0x80000010008006004001800400400300180080020030020004000002000800c004003002000000800000200080020000020010000002001800c00600100100100000030000010000003000800000800200080080080000010000002002001000c00200400080080060030000000006004001000c0080010008004000003001800000000200100100060000008000008004000000c00000200180100040040020000008002
    0x3001800d007003001600e005802c02000a006003401600b006803001600d006803001e00d006804001800d006002c01c00f005802c01c00c005803401800b008003401e010005803001c00f006803801600c007803001800f007003401c00d006803801c00d0080034018011006003801e00c007004801600d008003801800f007003002400c007804001e0100080038020010007003402000e006004401c00e009003c01e0130070038020010008004401c00d008003401e011006003001c00e007003401c00b007003001600d006003001a00b005803401800c006002c01000c00500200140090040028010009005002401200800480240120080040028012007004801c010008003801800c007003801c00a0040028014008006002001000a00300200100060040020008006003001800c004001001800800400200100040020000000004000000 0x2000800800500100140120070020028010009007802401c00a0060044026009007804c01e00a00b804802601c007005c02801600d807402c01c00d007803601f00b805405001800e008803a020010006c04402400d807004402000f809c048026019008804c02f01280ac06202d01100c405602f01d00a805603501880e006e03301980e807802602400d405804101780c008a03901f810006e040
    0x100000030018000002004001000c000001001001000600100080100080040018010002001002001000600200100100000040020010000002000800400600100080000060040008004004000001800800000100180100060040010010002004000800c006004001800400400400000100000000020010008000002000400400300100080040000020010008000001800c00200300100100000020008010004001001000c008002 0x2001000400600000100100020000008008008004000800c000002000800c0000030020008006003001000000400400100100060000010010008004000801000800400180000020040018008004002000000800000300000040040020008004008000001800c00200000100040040040020008008004000000800400100180080040020020008002002000000c006003001801000600100200100020030020010002002
    0x3c01e0110078040020010007804c01e00d00880400200110078038020013008004002200e009804001a012008004802400f0070044024010009004001c014009003c01e010009004c022010008804801e013008803802601100780480260110088048020012009804802601100880580220110090040026014009003c028015008804c02601000a804c0220140090050028014008805002401200a004c02001800b004802601400b005402601400a004802401400a8048028010008804c024012009004401e011009804001e00f006804c01a00e006803801c010006802c01e00d006003401a00a007003401800d006803001c00c006803401a00b005803001000d005002401400a0048024012009004802400c008004801c00e006003801800e006003001800a00600300140080040028010006003001800c00400300100080040010008004002000 0x10000007001800c00800800180280120040050030014010004003002a00e009004802001200a805c02801b00e805803a01e00a808803802500c805804801f00f007004202101000a004c01a0148098042023014009c04c02901280ac04403001480b805003b01780b007003301900e806602c01a811006a03a01f80b009803d02100e806c045021011408404e02600f80ae04801c016008604702201380a2052
    0x20000008004001001000e0030038010004006004801c00a003003002000c008004802001200a008001c01a00b004802c02400b0058038016006007804801000800000280120030008010008008003000000000a004001801e004006802001e009003005001c00a005803c02000b007002c00a014005803000200c004804c016004008801402000d00b803402400d007805c03400800780440260150098030000011005806001a008004001802200e0000020008014005003c036008006002801e00f00a80180180140060034012003002001800a006000000000000c003001c00000a007001801800c007803c014006005004c01a00700580300120050050008000007005002c00e0040000000016001002801c00c006005002c0020020030004010008003801c00800600200280000030020018006001001800400200200200140080030008008004000 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000800400600000000000060000000000000000000000000000000000000000000000000000000000000000800000000000000000000008000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_103 : ¬ ∃ cv : Fin 103 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 103, cv j ≠ 0 → t + j.val < 2 * 103 - 1) →
      ∑ j : Fin 103, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 103 4
    0x800000000200040000040000008002001002001000000300200000000040000004008004001800800400400100000040040018004004000001800c00400300080080060020010008008000001800c0040010008010000002001800c0000010008010000001002000c000003000001000600300000000080010008000002001002000c0060030000000000004000800c002002000800c00200300180080040020018000002002 0x40040040000004008004002000c002001000000400400200200080060010018004006004002000800200000080000080030020010004003001000c000003000001000800100000080000000010008002001000800c00400200080080040000008004002001000000800800400080000020020000004006004001001000600400180040080000020000004000001800000400100080040040010010008000002002000c006002
    0xc007003401600f006803001a00f006004001c00b0080034018010007003001e00f005803001c00b008003801a011007003002000e005803801e00d007003c01a00e006803402200f006003c01c00c007803c01a010007802c02000f006804401c00f008003c01a011008003002000e006804802000c009003c018011009003801c011006804002000e00980440180130078038020010007004802400d008804401e013008003c0280120070048022010008804001e0100088038026010006804002000f007004001c00e006803401c00f006003c01600e006802c01600c007002801600b006002801800a005802c01600b005802801200a0048024010009004002400c0080048024010008004001c00c007003801c00e005002801800c005002801000a005002801400800500100100080040018010006003001800c00400300100040040010000000000000 0x200000000080030000018008003002802000800a003801c01600d002804c01400500c003800c017009003c02a015008805803401100e005002802700c003404c01c00c009803c0180108074036024010007006202400e80b804002001400a003c03001500a005202500f00d804a02301d00dc03803601d80b006003501780c007802b01f00b805804301c00c007604501480e809a03101d814806c04c01a80e80a4042
    0x800c004003002000c006002000000000000100100000020020008004008004000001000800000180000080010008010006001000800800400100100080080020000000004004001000000200200200040020010010004002001000000c0080010018010000002001801000400100180100080020008010004004002000c0020040018010002003002000c0080040008000002004002000000400300200100040000018010000003 0x2002001000c00400100080100020000008010002003001000c006002000800800200300200040020040010008004001001800c0020020008000000004001000800800100080080060010008008000003000000c00000100180000080020000010000000000001000600400180000020020000004004000000001000600000000080040040000004002004002000c002001001000400000200000000060000010008006003
    0xe006803401e011008003402400f008004801c00f007803c01e00e0070034020010007803c01a00f009804001a00f008003c022010007004002000d008003c01c012008004002200d008004002200f00800440200120080044024010008004802000e0080040022012008803c026011008004c0200120090040020011009004001e012008004c02201200a00400260130090040026012008004c02201000a0050024015008804c02a0120090048022011009004402001200880400260100080044024011008004001e011008003802000d007804402000d007003c01c00e007803401c00d005803c01800d007003401800e007802c01800e006003001800a006803401600b006002801800d005002801600a005002c0100090050024010009004001c010008003001c00c006003801000a005001800c00a004001801000600300200080020020008004000000 0x2003001000c00a006003002000c006004002400e006004002401800a007004001200f00a002801e013008003802801200a805403801700e005403801c0068078036010010008003401200b808403a02300f808c0540200140078032025012805c04202500e009005202c01180c006003101c009805403701800d806403101900f406603201d00dc07004301d00fc08e03f020814008803a029011c09a04f01f80fc09a048
    0x2001001000c006004003001c00e006003801c0080030018000000001001001000c002004002000800600480000080010000004004002005000c00e00c001000000a006000001c00a0000000000000001000000000a002000001400000000180140060000010000000000005000c00000000480080000000040020008005008801c01e010006803401e00f005802801a0060090024024010007803801e00e009006c03400d010803402a018006804801e00b0038040008009005803002601e0070020028008006003c01400c006003c00e007006803002200b004804401e008006804000a00b009003002200b00480100240150078038022010008001c01e011007804c02a01100a0030022011008003801e00c009803402000f00a004001a00e007003400e007002001000a0060040014006000002001000a005001801000e002001800c0020020018008000000 0xc00200000000000000000000000000000000000800000000280000000000000000000000000000c00000000180000000010010010002000001000000000000480000000060000000000007000000001400200000000060030000000004003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_104 : ¬ ∃ cv : Fin 104 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 104, cv j ≠ 0 → t + j.val < 2 * 104 - 1) →
      ∑ j : Fin 104, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 104 1
    0x1008040201000040201000000000008040201008040001008040200000000200000040201000000001000040201000000000000040200000000200008000201008000000008000001008040201008000001000040200000040200008040001008000000000000000008040001000000000 0x8040200008040000008000001000000000000000201008000000000000000008040200008000000000040200000000000008040201008040200000000200000000201008000000008000000008040200008040200008000201000000200000040001000040200008040001000000201000000000
    0x280c0905018120904024160804028100904820120b040200e0704828120a05020120903828180a050200c090502812090402814090583010080501c100a05024180905030120905024140904024160904830140b05828140b0482814080482c140b05824180d048281a0a06028120a06028140c05030180c06030140c05028140b03824160a0582c1009058241408040241005038240e070481c100a0301c0c070301c0e06030140c070281c10040301c0a05038140a06020100c050281806060300c0805010080803010140402020080403010040401008040001008000201008040000000000000 0x10080402020080c06030080c0403020100604028140a05038180a05028180e070301814080401c0e0a038240e08030241008048280e0904824180c06020120806018140806824120c058401a0d07038200e05034160f06844220d078441a100a048260f0804022120904c2013
    0x1008000200000000000000040000000000001000040200000000000008000200000000201008040201000040200008040000000040201000040200008040201000000000000040000008040001000040200000040200000040000008000201008000200008040001008040001008040200000040001 0x40000008040201008040201000040201000040001000000000000040200008040201008040200008000001000000201008000000000000000008040000000000000000000201008000000008040001008040000008000200000000200000000001000000001000000000008040000008000201
    0x20160805024120704828100a04818140a03830120905020100a0602016080302810080582410090401c140a05030100705024100b0481c14090382c160a058280e0a05828160a0482414080602c120b05024160a0482c120805028120c05824160b04834140906024120a05824140b04834180b06828160c04824160a0402c120906028120c058241a0805030120806024100c040241809040301009050200c0a0402012060382c10060581c0e080301810060281c0a05040180808030140c060201c0a030281408050280c0a050181408040280c06030200c06030100c0402010040201000040000 0x10080002010080404000080802000100802040000c04020100c0402020080204020041203020100804030140c07028180805028280e080501c100a0302410090481c120805020140c04838160a06028160b04830140c05030160d070301c0f078301e0b080341e0c0803c1c13070402411
    0x8040201008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000010000000000000000020080000000040200000040600000000002018080202028040002028100a02018100802018080c050180808030200804060281006030201002010101004020100c0401010040405010080802018040402018040601010100401010080403010000402008080202010040201008040000000000000000000000 0x402010100c04030180c04020080806030181408030180806040200c08040201004030201406030200c04010181008040180c04010100804020180c02020080802010180c04000100408020100c06010180802020180004050100c06000000c0000008040001000000400018000003010000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_105 : ¬ ∃ cv : Fin 105 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 105, cv j ≠ 0 → t + j.val < 2 * 105 - 1) →
      ∑ j : Fin 105, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 105 1
    0x1008000000000000001008040001000000000000040200000040200008000000000040001000040200000040001000040001000040201008040000008000000008040000008040001000040201000040200008040001008040200000000000008040000000040001008040000008000001000040001 0x1000040201008000200000040000000040201000000001008000000000040201008040000000040200000000201000000200008000000000000200008000200000040000008000200000000001008040200008040201000040201000040000008040200008000200000040201008000001008000201
    0x8040200e0804818120a04820140703824100b0482412080381c14090482810090481c120a0402412070482c1009058280e0b0381c120705828100905024100b0482016080482c120b0502014090402816090482c0e0a06020140b03824140c05030120a0581c140a0502c16080502c140b06028140d04024140a058300e0b05828120c04820180705030120805024120b0482012090402c0e080501c0e0a038241208038280e080481810080381c0e06030200806048140c07028180a060301c08050281008060200c08030200c04030100806030180804020100c0203010040201008040201000040000 0x80400000000402000080804010100402020080806040100c0205018080405020080c03020100c05028100a04028180c07030280805030200a07038300e0a0301c160604020140a05820160905824140b05038100d0802c1811040381a0e068381e0c0802c2010058482608078501c10080442015
    0x200008040201008040201008000201000000201000040001008040000000000000000040200000040200008000200000000201008000001008040001000000201008000201000040001008040200000040001000000201008000201008000200000000200008040200000040200008040201008040201 0x201008040000008000000008000001008040000008000000008000201008040200008000201008040001000040000000040201008040201000040200000000201008040000000000001008000000008000201000040001000040000000040200000040001008040000000040200008040001
    0x80582c100a05028160b06824160b05030160c05024160b0582c160b05034160b068341a090482c160b06024180b0602c140c05030140a05830180b06030140c05834160b0682c140c060341a0c060301c0e060341c0c058241a0b0702c180c060401a0d068341c0d05834180e068301a0d068341c0d070401c0b070301a0c06034140c058301a0a06824100b05028140a04828180904830120a0402414090502410090402812080501c140a0402012090381c12070401c0e07030200e060381c0c050301c0a06028140c05028100a040281008040200c08030201006020180c0603018080402008040200 0x10000402010100404020180806030200c0803028140804030180c05028180c080181c0c08030140e090381c10090402012070482410050581c140605028140c05038100b06028160a05834160d0502c1e0e078301e14070381e0f0883c1c11078502210080402e0f0984420130a04828160b8502a14
    0x2000080402010080804030180806020080404020080806040100c06020100402000080804040180c04020100400000101000030100800000080400000000400000100002010000000040080800000080000020080404020080406010100404010180802020101006020180400020100000040100c02030300c08000100402000000006000100806000000002000080000010001004000001006000001000000100404010180400000100c02020180006030200c06020180c04020100808020180c0601020140405018080402020080602018080202010080401010040400010080402008040201008000200 0x2000000000000000000000100000010000000000080002000000002020000002000000000000000000000000000000000000000000000000000000000000002000000000000000000010000000000000400000000000000080c0000000040400000000000000000001000000200000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_106 : ¬ ∃ cv : Fin 106 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 106, cv j ≠ 0 → t + j.val < 2 * 106 - 1) →
      ∑ j : Fin 106, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 106 2
    0x8000040000080200400401002004008008010000040100100400000800004004010010020040000000400000800000000008000020080080000200000000004000008020000040080000000400001004004000000000080000200400400002004008000010000080080200400801000002008000000020000080000000000001004008008000000000100100400800802 0x8010000000100100400001000000004008020020000000200200401002000000000020040040100200200400000004008008020000000100000000000000002004000000000080000100200400802000008008010000000100200200801002000004008020040040000200400800802004004010000000000080200000800801000008008000040000100100400800002
    0x2c0580c0180240500a0140300500c01a0280580a0140300780c016030050090180280600c01802c0580c0180300700c0180300580c0140280700a01c0300580c01a0300580d01402c0680b01a0340500d0180300680c0180300680d01a0340600d01a0300700d01a0340680d01603c0680d01c0240600f01c0380780e01a0340680f0200380700d0160340780e0200380600e01e03c0681001e0340780c01a0380500b01a0300680c01602406809016030048090160280500a0140280500900e024048080160240380b0100200480a010020050080140240400900e0200400701201803808010020030080100180300700e0180280600a01c0300400a00c020040060100100300800c018020060080180300600c010020040080100200200400800 0x20040100200200c0280300a0100300601000c030050120200500700c02c0480b0160280600b01802c0680a01c02c060090220340601001e0300980e01c0380881001c044068100220300880e01c0400a813024050078150260480981501e04c0c01102a0540901b03406c0b81e0340780f0180380740d01e0340640e01c0380741401c04606c0c82004a09412825
    0x4010020000080100200400800800000000010000040000100100400400801000004010000040000080200400400000000004000010040000100200000401001004000008020020040100200200400001002000010010020040080000400000802000000010020020080000100400801002004000000010020040080000200000002004000010000020040000000200801002 0x10040080100100400400800004004000010000000000000200001001002004010000040000100200000401000002000000020020000100200200000000000000008020040040000000200000800000000010020040000000100000001001002000000000040080000200400400000004004008010000000080200400400801000008008010020080100200400000802
    0x300700e0100300680c0180300600e0200300780c01803c0680b01c0340680c01c0340680e0180380600d01e03c0600d01c0340700e01a0300780b0180400680f01e02c0600d0180300800e01e0400680e01e0340800e0180340700d01c0400800f02003c070110180400780c01c0400780e0220340781001803c0900e02403c0700f0200400881001c0400800f02204c0881101e030078110200380780e01c0400680e01e0300800e0180380680c0180340600d01c02c0600c01a0300600a0140300580a01802c0580d01002c06809014030040090160200500c00e02405005012024038080100140400900c01c0400600c0200300700e01403006008014030040060100180400a0080180300400c01802006008010020040040080100200800800 0x100601001002008014030060060100200500c0200280701002404809014018058070200240600b01a0240800d0160280580f02003c0800f02204c0881001a050070100220400b8110240500a81402a0580b0160320600c01302c05c0981302e0640c01a0380740d81f04205c0f01d04207c1182103608c0f01e044070108210380901402304c09c1302805207413027
    0x2004008000000040100000200000000000000000000000000000200000c0080100000c020000040000100100200c0080200a0040180200400003000006004008010040000180000600c0080600c00404808004014030000140180480900600c0480500c01c0380a0160080480900c0200600a0140140600800c020040040100240400e014024040080080140200801600c03802004018058090060200380500e01c0480901c0080600f00a0240300500601c0480d00c0240780800c020020090140180400800a0100280c0100080500800e01c0300200e00c0280700e0140300400801000002006000020000060040180300400c018000000040100300400001003004004008000000000000000000400000000000000000000000000000000400000 0x4000030020080100200800400000002000000000000000000100000c0000000000000000000000000000000000000100000000000000004000020000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000006000000000000000000000000000002000004010000060000080000000c008030020080080000000000000
    (by decide) (by decide) (by rfl)

private lemma h_107 : ¬ ∃ cv : Fin 107 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 107, cv j ≠ 0 → t + j.val < 2 * 107 - 1) →
      ∑ j : Fin 107, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 107 1
    0x4008020000000100200000800001002008000000000040000000200401000004000000020000000100200200400000000004000010040080080000000800800002008000010020040080100200801000002000008020000080000100000000002002000000010000000080000400800800004000000010040040100000400001002004008008000040000100100000001001 0x8010020020080000000200001000000004008010000000080200200401002004008010010000040100000400800801000008008010040040080100400000002004000010010040080100200200800000002008000010020040080100200401002002008008010000040080200400400801000000010020000080000100400400802002000010000040080000200400000001
    0x80120300500b0160200480d0120280580b0180340480901c0280580c0120300700901402c0500b01802c0580d01602c060080140380480c0180200580d0120280680b0160380380c0180200600d0140300680a0160380580b01e0280580f01402c0600c01c03c0500b01a0300600d01403c0780a0160300600d01e02c0580e0160300780a01c03c0580c01c028070100160300800d01603c0580f01e02c0600d0180340600a0160380580901e0240600c0120280580a0180300480a0160280400b010024058090140280400a01202804809010024048070120240380801001c0400700e0180400700c0180280700e0100300600a0140300600a0180300400c0140280500a0100200500a0100280200801001803006008010020020040100000000400800 0x401003004000010050060100100200a02001804004014028080040180480900a02402009014010060080140300580201403405009020030050130100300780b01e03c0401301802c0781101a0440d00e01a05c060120300400a0150220440780e02c058070160360600a81a0120740f0140320680b01703604c0b01c03405c120140440800c82004606412024
    0x2008010000040080100200400400000000008000020000080080200200400800002008000020000040100200200000000002000008020000080100000200800802000004010010020080100100200000801000008008010020040000200000401000000008010010040000080200400801002000000008010020040000100000001002000008000010020000000100400801000 0x8020040080080200200400002002000008000000000000100000800801002008000020000080100000200800001000000010010000080100100000000000000004010020020000000100000400000000008010020000000080000000800801000000000020040000100200200000002002004008000000040100200200400800004004008010040080100200000401000
    0xd018038070080180340600c0180300701001803c0600c01e0340580e01a0340600e01a0340700c01c0300680f01e0300680e01a0380700d01803c0580c0200340780f0160300680c0180400700f0200340700f01a0400700c01a0380680e0200400781001e0380880c02003c0600e02003c0701101a03c0800c01e0480701201e038078100200440800e020040078110260440880f01803c0881001c03c0700e0200340700f0180400700c01c0340600c01a0300680e0160300600d0180300500a01802c0500c01602c068080160340480a0180200480b010028060070120280280901201c0400800a0200480600e020030060100180380700a0180300400a0180200300800c0200500400c0180200600c01003004008010020020040080100400400000 0x200c020020040100280600c00c0200400a0180400500e020048090120280300b00e0400480c0160340481001a02c0500b01e0400781001e044098110200340a00e020044080170220480a0150280540b01602c0640c0180260580b81302605c0c8180340700e81b03e0840b81e03a0840f82304206c1181e03c0880e02104207012028046098138260500a40e826
    0x802006008010020060080180200200000000000004000020080100280500e00c0280600e0140300600a01c020040080000400401002804006010018030090100200500a00c0240380a01e02c0700a01601c060080100240580a018030060080220340680e02203c0a00e0220500680b01e044080110160480780a01c0200781301e03c0901002003c0681200c0440880f01e0440580c01c0300600b01203c0600f01a0380500c01202c0600c01203c0500b0180140300f010028058060140240200a0100240500700e02c0400800a0280500a0080200100200a01c0300a00000003003008018020050020000080800601402800004000000000060040000000000000000000000000000000000000000000000000000004000000020000000100000000000 0x10010000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400400000000000000000000000000000000000000000000010010000000180100401000804006004020040000180180100400800003006000008000000040000000000400000
    (by decide) (by decide) (by rfl)

private lemma h_108 : ¬ ∃ cv : Fin 108 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 108, cv j ≠ 0 → t + j.val < 2 * 108 - 1) →
      ∑ j : Fin 108, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 108 1
    0x4008008000000040080000200001002002000000000040000000200400400001000000008000000040080200400000000004000010010020080000000200800002002000010020040080100200200400002000008008000020000100000000000802000000010000000080000100200800001000000010010040040000100000400801002008000010000040100000000401000 0x2004008020020000000200000400000004008010000000080080200400400801002004010000040040000100200801000002008010010040080100100000000801000004010010020040080200200000002002000010020040080100200400400802002008010000040080080100400801000000004008000020000100100400800802000004000010020000080100000001000
    0x30038090180280680c010028060090160280580d0160240400b016030068090180340480b0160300680b0160280680b01602c0380b01a0280700b012034060090140300600d0180180580e0140300580b0180300500a01c0300680d0100300700b01a0300580f01c02c0600c0180380580801e0380580d0140300700e01802c0700c01a0380480f01e0300600b01403c0800c01c0380680d01e0240780e0160380600c01c0300500b01a02c0580f0100300600901802c0500b0180240500d0140280600801402c0480b0120200500901202805009012028038090140200480600c0200300700a01c0280500c00c030060080180280400a01402804008014020040080100180400800c020040060100080200600801002004008010010020080080000200400000 0x801001000000018050060080000300c010010010080240380300800c0400700a0100480a012010038060160280280900e0340780900a0300680e0180300580b02602c0600e01e05008806026040088150240500a81a01a03c0981102a0540881a02e04c098140200680e0130360700d0180340300e01d02e07c0b8170400780c01b0420680f0210220981001c0440640d823
    0x2002000010020020040100200400400002000004008000020040080200200400802004000008010040040100000400800002000004008020040080100200200000000002008010010000000080100400000000000008008000040040080200400400001000004010000000080000100400800000002008010010000080000000200401001004004008020020000000000200400802 0x10020000000080200200001002000004010020000000080100000400000004004010020020000080200400400802000008008020040000080200200000001000004010010020040000100200400000000008008020040040100200000400001004004000000000000000000200800001004008008010040080080100000401002002008000010040080080100000400002
    0x340580e01e02c0600e0140340680b01e0340600d01a03c0780f0180340800b01a03c0500d01a02c0880d01803c0700c01a0400600f01e0280780f0140380680c01e0380600d0200300700f0140340800d020040070110200300601001a03c0800a01c03807811020038080100180400800e020040058100200380801001a03c0880f0220480700f0260300901101a0440801102604c07010022038080100180400700e02003c0680e01e0340780f0180380800b0180340580d01802c0680c0180300600901802c0400c0120240600901002805009012028030090120180500800e02403807014020030060120180380900a0180300500e0180280600c0180280700a010028030080140200400600c0180300800c01802004008010020020000080100200400800 0x40040000200400c020030080180200400c0100380800601804006012020030080180300480a0100400680b01603c0600e026024068120200480900d02a04c0a81102a0500b8180160480981502a068078140300500e0160240680d01a0340640c0150380500d81a02a0680d8180400900d0220420601182003407c0f8230400980d81e0420701282903e09c1502205a0a010828
    0x20040080100000001004002000018020040040000100200c0180200601c0200300a014030030080200180600e0140300100c028038020100240480b00a0240500800c01c0500500802c0380700a0200400700c0180580500a01803006012030048100120140500c01c0300480c01a0340680c0160300380a01a02c0580b00e0300700c0120280680f0220340500b01801c0581401202c0680c0160180480d0160100380c01401c0300b014020030030140140480b00c0240280701201c0080000600c020030040100200300801802000006000020030000180300300e0100300700c0100280500e00401808008014028040080100100000a010000000000040000000200000800000004000000000000000000200000000000000000000000000000100000000000 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000300200000000000004000040020000100300200c0000000000000801004004000010020040080000000000000
    (by decide) (by decide) (by rfl)

private lemma h_109 : ¬ ∃ cv : Fin 109 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 109, cv j ≠ 0 → t + j.val < 2 * 109 - 1) →
      ∑ j : Fin 109, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 109 1
    0x1008000000000000001008040001000000000000040200000040200008000000000040001000040200000040001000040001000040201008040000008000000008040000008040001000040201000040200008040001008040200000000000008040000000040001008040000008000001000040001000000000 0x1000040201008000200000040000000040201000000001008000000000040201008040000000040200000000201000000200008000000000000200008000200000040000008000200000000001008040200008040201000040201000040000008040200008000200000040201008000001008000201000000000
    0x8048201608040200e0804818120a04820140703824100b0482412080381c14090482810090481c120a0402412070482c1009058280e0b0381c120705828100905024100b0482016080482c120b0502014090402816090482c0e0a06020140b03824140c05030120a0581c140a0502c16080502c140b06028140d04024140a058300e0b05828120c04820180705030120805024120b0482012090402c0e080501c0e0a038241208038280e080481810080381c0e06030200806048140c07028180a060301c08050281008060200c08030200c04030100806030180804020100c0203010040201008040201000040000000000000 0x404010000000010100804020080804010100c0403020080203018100a050101004060280c0606030100c05028181006030180c0603824100a0382c0c07038240c0904830100c0402418070582c160c068281a0c0602c1a0d06840100e088301c13048381a0f07840220e088302212060502809088541e11
    0x200000040201000040201000000000008000000000040201008040000000040001008040001000040201008000201000000201008000000000040000000000000000040201000040001000040201008000200000040001000040001000000000000040200008000001000000001008040000008000201000000201 0x8040200000040201008040001000040201000000001000000000000000001000040201008040001008040200000040000008040200000040200008040200000040200000040200000040201000000200000040000000000200008000200008040201008000001008000000008040000008040000008000001
    0x905024160902824120804024100b0582014090482c14070482c10090481c16080402c120a0602c0c0804824160b0482816070481c120c058200e0a0402c160805828120c05028160c04024140704828140b05024140c04834160905830100906024180a04830160a06030120b06028180c05038140a05830140d05828160b05028180805828120c05024160b0402c180805028100b0502412090402812060402410080401410090281c0e060301c0806040100c07020200c05038200a06038100a07020140c040301404050280c0805010100a020101004040180806030100c06010100c0403010040402008040401000040200 0x80400010100804020100c0602010040604018040203028180804010140a06020141005028180c06040240e070302410070402c120c040200c0c058200e0605024120706024180e0482c180d0602c1c0c05030120d048341e0e058481a0e078381a0d088381c0e060401e0e078481a1308834241109064220f
    0x2000000000010080802010080000000080000000000400000000806000000002010100400010100c04030080002000080802010000004010080000000000000000080000000080000000080400000000004000080400000000002000000000000000000000000c00000000000000000000000000004000000004010000000000100800000080406000000c0000000040000008000000000000000010000000000000000000000000000000000000000000000000000008080000010000400008040202000080001018000001008040401000040001008040002010000001008040201008000202000000201000000200000000000 0x2010000000000000000000000000000000000000000000000000000000000000000000000000000404010000c0403000040200000040400000000404000040002000000003018040004010040001018100200000000200010000000000000001008000001000080000018040202000000003000000004000000003000000603000040002010000203000000201000000200018000001000080403000000400008000400000000001000000000000000000000000000000000200000000000008000000000000200000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_110 : ¬ ∃ cv : Fin 110 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 110, cv j ≠ 0 → t + j.val < 2 * 110 - 1) →
      ∑ j : Fin 110, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 110 1
    0x8040201000040001000040201008000000008040001000040201008040001000000200008040001000040000008040000000000000000000001008000001000000200000000200008040200000000001000000201000040201000000001000000200000040201000040000000040201000040000000000201 0x201000040200008000001000000001008040200000000201008000000008000001000000201000040201008000201000000201000040200000000001000000000008000201008000000000040001000000001000040001008000201000040201008040000000040201000000000000040200000000001008000001
    0x241408050280e07040241608048240e0904820120a0501c100a0482812080382412090402416090402c1209050240c0804820160904828140a04020120a04828100a0482014080582c120905024120a05824140905020120d05028140a0483014090482c160905828160b0502c120b06030140a05828160b0483416090582c1a0d0502c120805030140a058280c0a050281009038201409048201008038181007030200c050381c0a07030140a06030180c05030180c07030100e060201c0e040201c0805038100a04018180a040281408030201008040100c06020180c06030180c04020100c0401010080202008040200000040200 0x40201010080602010040604020100603020100602028180c06018140c080301c08080401c10060402012070302810090402414090481c1009048300e0906828100903024160c050241a0d05834100d0501c1e0a0682c160c050381c0a080341c110703c1a0e078301c11080441a12068442811088442412
    0x40201000000001008000000008040000008000000008040200000000200000040200000000200008040200008000000000000001008040201000000000008000000000040001000000200008040201008000000000000200000000001000000000000040201008040200008040200008040000008000000000040001 0x40001000000200000000201008040200000000200008000000000040000000040000000000000000000001008040201008000200008000001008000000008040200000000000008000000008000000000000201000000000008000201008040200000000000008040200008040000008040200008000201
    0x281009048280e08030200e090481c10080481c100a0401c140705820140a028201009048201408040200c0804824120805024120b040200e07048201006040240e080582c140805024120b04820100904820120a0482012090482c1a0804824120a0402c140b05024140a058240e0804024180a05828160b05030160a050201409050280e0905024100906820100a0482810090381c1008048241008038181206048200e060381c0e08038140e07030240a07020140c05030140e060201c0c05038140c04028180a050201006040281006040181008040200c06040181008040200c0602018080202008040201008000001000040000 0x2010080404020100400020201004000081408020080c06060200c06050180c0a05030140a04028140e060281c1204030180c07040201007040201207040201008058140e0903820140e05020120b0502c140a058301208048381c0b05828140d06824160a07838220f058381c0c080402a1106844140f088401a0f
    0x80402010080402010000002000080002020080000000000802000000000000000400000000402000080802010080404010080400010080404010080402010000000020080c04000080800000180c00010000800020100800000000404020180004030080000030101402040000c04010100002040080c0a000000002020000000000000400000000000000000402000081406000100c0002008040200010040001000040000018040001000000003000080200000080000000000000008040200008040402000040000000040202000000000000000000000040000000000000000040000000000000000000000000000000000000000 0x40401000000000000040001000000400000000000000000000000000000000000200000000000000000000008040400000000000000000001000000200000000000000000000000000000000040000000040000000000000000000000000040000000000000000080000000040400000000200008040403008000000000000002000000000000000001000000200000000000000000000008000000000000001000000403010000001000000000000000000000000200008000000008040401008040200008000001008040400008000001010040201008000201008040000000000200
    (by decide) (by decide) (by rfl)

private lemma h_111 : ¬ ∃ cv : Fin 111 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 111, cv j ≠ 0 → t + j.val < 2 * 111 - 1) →
      ∑ j : Fin 111, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 111 1
    0x1008040200008000200008040201000000001008000200008040201008000200000040001008000200008000001008000000000000000000000201000000200000040000000040001008040000000000200000040200008040200000000200000040000008040200008000000008040200008000000000040200 0x40200008040001000000200000000201008040000000040201000000001000000200000040200008040201000040200000040200008040000000000200000000001000040201000000000008000200000000200008000201000040200008040201008000000008040200000000000008040000000000201000000200
    0x904828100a0501c0e080482c10090481c120904024140a0382014090502410070482412080482c120805824120a0481810090402c120905028140804024140905020140904028100b05824120a04824140b04828120a040241a0a0502814090602812090582c120b0502c160a05824160c06028140b0502c16090682c120b058341a0a05824100a06028140b05018140a050201207040281209040201007030200e06040180a07038140e06028140c06030180a06030180e060201c0c040381c0804038100a070201408030301408050281006040201008020180c04030180c0603018080402018080202010040401008040000008040000 0x80404020080c04040100c0404028100803020140804010180e07038100a07040181004048240e090302410090401c140804820120a048240e0905024180804834160804818140b0682c140d0682c1a0906828101005038180c060281c0f050401c0e0883c200e07040180e08844240e090382214088442413
    0x8040200008040000000040000008040200008000001000000001000000201000000001000040201000000000000040000008040201008040200000000000008000001008000000000040201000000001000000001000040201000040001000000001008040001008000200008000001008040200000040000008000001 0x201008040000008040001000040200000000200000040200008000000000000001008000201000040201008000000008040000000000201000000200000000001000040201008000001000040000000000001000000201008000200000000000000000000000040200008040001008040201008040000008040201
    0x8050301208048200c0903824120905020120905020100b0481c160a050240e0905024120a04020140a0402810080582412090502c160803824100604820140b04828140a058281409048240e0b0482c180905028140b05028120c0502814080502c140a05030160b06024140a04824120a0682c180c050301a0c04830120a05824160c03828140a0582c1609058240e0a04020120804028140a0581c0e0a0401c1206038240e08040200e090381c1208030240a050381c0a06038141007028180c04030180a06028100c06020180c040281806050201008050180c0a04020100404020040603008080601010080001008000201000000000 0x402020080804030180404020180c0604018100604020080a03020100c04020140804030180c050381c0e040401c0805038200a0b05020120a048240e0a03828120c0301c1c09028201a0a06030140a0682c1405048301e0908034180f0782c100c07040200c078441815070381e120784022130703c1e130883c2614
    0x2010080402010000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000002040080002000100000000000408000100000000000800000080000000000000000000c0403008040002010080002000080c03018100403000000a00000040000000040403010000000000000000010040000000000203010040400000000201010000002000000603000000200000000204018040800000040600018000001000000202010000002000040200010000000000000600000080000010000000000000200000000000000000000000000000000000000000000000000000000000000000 0x400000000402000000002000000000010000402010080402010000402000000002010000402000081002000080000000000000000000004010180000000000002010080004010000002010000400020000000000000000000000000000080000000000000000180400010000002010080000000000004020000002040000000010080800000000000010200400000000c00000080400000100400000000000000000000000080000010000002000080400000000400000100000010000000000080000010000000000000000010100000000000404010000402010180c0401008000202008040401000000000008040000
    (by decide) (by decide) (by rfl)

private lemma h_112 : ¬ ∃ cv : Fin 112 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 112, cv j ≠ 0 → t + j.val < 2 * 112 - 1) →
      ∑ j : Fin 112, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 112 1
    0x8040001000000001000000001000000000008000200000040000008040000000040001008040000000040001000040201008040201008040200000040200008040001000000000008040000008000001000040001008000200008000001000040001000040000000040201008000000000000201000040000000040001 0x8040200000040200008000001000000001008000200008000000008000200000040001000040200008000001000040000000000001008000201000040200000000201008000001008000000000000000000040000000040001000040201008040201000000001008000200008040000000040201008000200008000201
    0x1c140905024100804024100804020120a04028140804824100905824160704820120a0502c0e0b04018140a04028140a04024120a05020160a038280e0805820100905028140a05024140905828120a05028120a0482c140805830120b05020120b05828140b0482c160b05020160904028180c0582c140a0602c180d04830100a05828120d04828140b05028180906024120a04830140a04830100905828120a04820100904828100805820120a040201207030200a07030180c07038140c05028180a05028140a05030100a06018140a050281006030200c06040100c0602018100402018080403008040401008080201008040001000040000 0x10080404000100804010100004030180402020101002020180c08050080c0804018180804030100c04030180e010381c1006048200c0d04824100805030100e028241a0a04020160c05034160a0682c1c0805830160e0782c180f07034160f06840200e08034200f0604420100883c200e0883c1c10088482413
    0x1008040001008000000008000001008040001000000200000000200000040200000000200008040200000000000008000001008040201008040000000000001000000201000000000008040200000000200000000200008040200008000200000000201008000201000040001000000201008040000008000001000000200 0x40201008000001008000200008040000000040000008040001000000000000000201000040200008040201000000001008000000000040200000040000000000200008040201000000200008000000000000200000040201000040000000000000000000000008040001008000201008040201008000001008040200
    0x28100a06024100904018120704824120a04024120a0402016090382c140a0481c120a04824140804028140805020100b04824120a0582c1007048200c0904028160905028140b0502812090481c160905830120a05028160a05024180a05028100a05828140a0602c160c04828140904824140d05830180a06034180906024140b0482c180705028140b0582c120b0481c140804024100805028140b0381c1408038240c070481c10080401c1207038241006048140a07038140c07028200e05030180806030140c05020180c040301808050300c0a04020100a030181408040200808040080c06010100c0202010000201000040200000000000 0x2010100404020180c02020100c06030200c0803020100405018100806020100a04020180c060281c0e07020200e040281c10050582810090502412070501c1409060180e0e04814100d05030180a05034160a02824180f048401a0c0783c16080603820100603c220c0a8381c0f0903c2011098381e0f098441e13
    0x80402000000002010000002000000400010080802010100000000080000010100002020000402000080000000000400010000000000000800000080000000000000000100000000080400010000000000000402000000000000000000000000002000000400000080000040000800020000800000000404010080004000080402000080000010100002000000400000080806030000000010000402000000800000000000000000000010180000000000000010100404010000002000080402020000400020000402020000802020080c0201008000201010080201000040000008000400000000000000040000000000000000000000000000000 0x80002000080402000000000010000402010100404000000802020000000000100c06010000000020080006020100402000000000010100000000000000000000000000080000000080000000000400030000000020000000000000c00000080004010000000000080406000000000010180000030080406020100802000000c0202008080200000000000000040001000000000008000000008000000000000000000000000000000000000000000000000000000000000008040200000000000000040200000000000008000000
    (by decide) (by decide) (by rfl)

private lemma h_113 : ¬ ∃ cv : Fin 113 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 113, cv j ≠ 0 → t + j.val < 2 * 113 - 1) →
      ∑ j : Fin 113, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 113 1
    0x200400000800002008000020000000000200000001001002008010020020040080100400001002004008000010020040100000200000802000000010010040040000000400400802000004010010000040100200000400000002004000010020040000200200000002004000000000040040080000000000801000008008000020000000000400801002000000010020040080000100200800800 0x100400400802004004010010000000000100400000800000004010000040000000000400801001002008010020000080100000200801001000004000000020040000200200800000000000010000040080100200200800801004000000020040080000100200800002002004008000040000100100400000002000004010010020080000000200801000000000008000020000000100200000800
    0x110160380780a0160300700c01802c0480e0180300680b01c0380580c0180340600d0180280800c0180380580d01c0300600c01c0380680c0120340700e0200280680f0160340700b0180380600b01c0340600f0140340780c01c0380680c01c0380500e01a02c0800c01e0440680d01a0380781101c02c0780d01c0440680f01e0340700e01c03c0900f01603c07010024034080110180380801001c0400700c0220380601101c0400800d01a0380880e0200340581001a0300780d0180380600a0160340500b0160200580b014030040080160280500a01201c0500a010024048090120200480900e0200400600c01c0380600e0180280800c0180400600a0140300600c0140200600a010028040080180200300a01402004008008020050080100180300600c018030040080080100200400000 0x801000006008018050000180300300a00c0180501401403005008030050060140240500b01a02c0500f0120400780d01e03c0501301e030078100240400900e01a0500a8120280440b8170260480b015030070078110340540c81502c0640e01a02c0540c01a03a0600b01c0300640d81202e0880e8210300600d02503e05c0f0190360a00d81e03e07411021042074150230440a80f022
    0x100200200000800000000010010020000000200000000802004000000010040080100200200801002004004008010040000100100400800802000000010010000000100000000401000000000008000020040080100400800001000000010010020000000100200000802002000000000000040080200200401002004000010020000040080000400400800000004010020000080000200400000001 0x400400000002004010020040080000000400400802002004008020040000100100000000800000004008000040000100200200000801000000008020000040080100000800002004004008010040000100000400001000000004008010020080080100400001000002004008000020040000100400000002004004010000020000000200200400802000004000000040040100200400400801
    0xf01e0340580b01603c0700b0180340600c0160300700e01c0340600901c03c0680d01c0340580c0180340700d0180340600d01a0280780e0140340700e01a0380700c01a02c0700d0140340700c01a0300680e0220380600f01a03c0700b01c03c0600d0180340700f01e0300700b02003c0700f0220400700e01a03c0880e01803c0680e01e0300881101c0400780d0220480880e01e03c0881101603c0780f01c034078100220380781001803c0900c01a03c0700e01e0380700f0180340680a01a0340480b0180280600b0140280580901203003809012018048090100200480601002c040090140180500900a0200400600e01c03007010018030070080200380500c0180280600c014030080080140380300a0140180400600c0200300400c0180100600c010030020040080100000000000 0x40080080200600c01002008018020030040180180501001803803008020048070120280580c01801c0700d0200400700b01e048088130140480981302203c0881102c04c080160260540981002a0440b01602e04c0981702a0540b8180380640a81903605c0d8140320740d81b0240540e018036068100190340800d81c0420940f01e0420841101d0460800d8240420701082e04a09013821
    0x802002000010030040040000000000000003000000000000000000000000000000000000000010020040100080000401000000002004008010020100080100000c02802006000010000000100180200a00c01000004014018030060100080200400c0000300000c00000010000000020080000080300801801008006010018080100200400200e0200280400c014010010040000200000801400000000008008030000000100000800c01000000000000000000000180500000800802004010000000040000000000001400000000000000030000000000000000000000000000000000000040100100000401000002004000010000000000300000c0000000600000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x4008000000020040080200200000800006004010010000000000000000000000000000008040000000000000000000000002000000000000000000000800000000000000000010000000000000000000000000000000000060000100000001002000000000000000000000000000000000000000000000000000000000000000000000000004000030000000000500c000000000020140000100000000001004004008030040040000000800000000000000020070000000100200000001000000010028000020080100200400c0000200200c008000020000000000200000001000000000000020080180000800000802000000000050040080000000400402001000010030000040040080500a0100180500a0180200400800c0200400400c0100100200400000
    (by decide) (by decide) (by rfl)

private lemma h_114 : ¬ ∃ cv : Fin 114 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 114, cv j ≠ 0 → t + j.val < 2 * 114 - 1) →
      ∑ j : Fin 114, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 114 1
    0x201000040000000040000000040000000000200008000001000000201000000001000040201000000001000040001008040201008040201008000001008000201000040000000000201000000200000040001000040200008000200000040001000040001000000001008040200000000000008040001000000001000040000 0x201008000001008000200000040000000040200008000200000000200008000001000040001008000200000040001000000000000040200008040001008000000008040200000040200000000000000000001000000001000040001008040201008040000000040200008000201000000001008040200008000200008040000
    0x24140705024140904020100904020100804828100a0502012090402416090581c120804828140b0382c100605028100a050281009048281408058280e0a03820160804024140a05028140905024160a04828140a04828120b05020160c0482c14080482c160a0502c120b0582c140805824100a06030160b05028180b06034120c04028160a04834120a0502c140a06024180904828120c05028120c04024160a04828120804024120a0402016080482810080481c0c080281c0c060301c0e05030140a06028140a05028140c04028180605028140a040180c08030181004030180806040100806020100c0201010040202008040201000040001000000000 0x2010000802010100404020100804000100c0801010080405008080804020140204020140807020100c05030140c070400810080481c140903834120a04820160d0403c0a0906828120905830160d0582c1a0c07024180c06038200b060401c0e058401a1108038200e088401a1108040220f0883c2210070402213
    0x40200000000001000000001000040000000040001000040200000040000008040000000040001008040000008040001008040201008040201000000200008040201008000201000000200008040001000000201000040001000040001000000201000000001000000001008040000000040201000040201008000000000040201 0x8040000008040001000000000000000201008040000008040001008040200000000200000000000000040201008000200000000201000040000008000200008040201000040200000000200000000000000040001000000200008000000000000001000000001008000001008000201000040200008000000000040001
    0x2c12090582c140a05020160b03824140a06028160b0482c140a0482c160905030140a05024160c0602c120a05030160b0582c160a05024140c0582c140905824140c0582c160c0582c120a06024160b050301a0b06024140c06834140b05838180a05830160c050301a0d0582c180b06034160b060341c0c05838180b06038180c05828180e06034160d05834160c06830160e0582c180b0582c160a0702c120c0502c1a0a0502c120b0602c100b0482016090402c0e070502010090381c1207028200e06038140c08030180a050281c0c05028140a05020140805018100a040201006030181008040180c0602018100402010080402008040201008040200 0x40200008040202000040602008040202028080202010100c00010140805028080606018180804030240605030180c090302010060482c100a0681c140b0402c160c0582c160e048281a0d058341e0f058381c0b068381e0d078341c0e0883c220d080401c13088302014088481811088541a110904c2c16070482a16
    0x80402000000002000000000000100000000100402000000402000000002000000002000100002000100402010080002000000402020080002010000006020000002020080000020080000000080802000000402020000004030080402000080802030000400030080402020180404000180402040100004040081004020200002020180c06030181804000300408040101006060180c08000200008030201806040080806020100c0a000101802040080c02060200806020281402050100c00020100802010180c04020080c0601018000a020180802040080c0001020080801008000401010080400010040202008040202008040200008000200008000000 0x8000000000000200000000000000000001000000000000000000008000001000000000000000000000000000000000000000040000008000000008000000000000200000000201000000000010000000000000000000000000000000000000000200000000000000000003000000000000040000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_115 : ¬ ∃ cv : Fin 115 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 115, cv j ≠ 0 → t + j.val < 2 * 115 - 1) →
      ∑ j : Fin 115, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 115 1
    0x201008040001008040001008000000000000200008040001000000001008040201008040000008040201000000201008040201008040201008000000000000200000040201000040201008000201008040000008040200008000201008040000008040200000000201008040200000040200000000000008000201008000201 0x40000000040200000000201008040000008000000000000200008000200000040001008040000008040200008000000008000200008000000000000200000000201008040001008040000000000200000000201000040200008040000008000000000040001008000200000040000008000001000040001000040201000000001
    0xc068281a0c068381c0c05830180d05824120b05834180b06834180d06038180c060301a0b0582c160e060301a0b06030180c068381a0d0582c1c0d06030140e0682c140c068301c0c058381c0e078381c0d06030180d06838160b070381c0e060341c0e06838200c070341a10078381a0c070381c0d068381c100783822110803c1c1008030160d078341c0d058381c0d078381c0c07034180f05830180d070341c0b05834180c0502c180a0482c180b0582c140a060241209038200e0804020120804824120a0382010070401c0e06038180a06040180a05030140c060201008040281008030181008040180c06010100c0401010040402010040401008040200 0x8040201008080403008100802018100a03020080a060201008040181c0804038180e070201812080302810090581c100a06024160b058381408058301a11060281a0d07038140e0703c160b08030220d0784c20110803c26130904028120883c1c120a0582613088542c150984c2c180d85026160a8542e110b0542e13
    0x8000001000040201000040201008000000008040001000000201008040200000040001008000001000040000000000201008040201008040200008040200008000201008000001000040000000040001000000000008000001000040001000000000000040200000000201008000200008000001000040001008000001008040001 0x200008040000008040001000040000000000200008040201000040000008000201000000201008000200008040001008040200000000201000000000000040201008040201008040000000040200000000001008040200000000200000040201008040201000040000000000001008040000000040001000000200000000201
    0xa05024160b06830100a0502c160b0302812080582c140a06024140a0602c160b05028160b05024180b04830160b0502c160b05828160b0582c160b0502c140b0582414080582c180a05028120d06030180b05830160b0582c140b0602c180e0582c180c06830180c058341a0c05834180a06028180c0702c1a0d0683c180d06038180f05830180d050381a0a06028160d0682c1a0a0482c160a05828140b05024140b04024120804820100904828100a040241208040200c08038180c07038140e05030180c05028140a040281408050201408050281008050201406050180c08030200c0803018100804018080802010080403010080402010040202008040000 0x2000000402010080c00030180808030180c0a03028180604020180e050280c0c080381c0806030280e080301c0e080481c160804024120b05824140b068301c0a058381a100603c141007030180c058401e0c0682c1e0f080341e0d0803c200b070401c11068341e10088481c140985422100904824130785c26120883c2a16
    0x200000000000000000000000000000000000201008000201000000000000000000000000000008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000401008000001000000001000000002000040001008000000000000000 0x80002000000002010000000000000400000000004010000000010080402010000000000100804010080402030080404030181404020000800010000002030100404030380c0601020180c050000804050280c0603018080404018200806020141405028180c09030040a06028140a06030200a05030140805020100606030140a05028100a040102004080281c0e02038180a060200c0805028000c050301806030201808040200c04070181006050000c06050180002010281408010180c0c020180804020200c0600018080202008000200010040402008040402008000000000000000008000000000000000000000000000000200000000200
    (by decide) (by decide) (by rfl)

private lemma h_116 : ¬ ∃ cv : Fin 116 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 116, cv j ≠ 0 → t + j.val < 2 * 116 - 1) →
      ∑ j : Fin 116, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 116 1
    0x40201008000201008000201000000000000040001008000200000000201008040201008000001008040200000040201008040201008040201000000000000040000008040200008040201000040201008000001008040001000040201008000001008040000000040201008040000008040000000000001000040201000040200 0x8000000008040000000040201008000001000000000000040001000040000008000201008000001008040001000000001000040001000000000000040000000040201008000201008000000000040000000040200008040001008000001000000000008000201000040000008000001000000200008000200008040200000000200
    0x28180d05034180d07038180b060301a0b04824160b06830160d068301a0c07030180c06034160b0582c1c0c06034160c06030180d070341a0b058381a0c060281c0d05828180d06038180b070381c0f070381a0c060301a0d0702c160e070381c0c068381c0d07040180e06834200f07034180e070381a0d07038200f0704422100783820100602c1a0f068381a0b070381a0f07038180e068301e0b060301a0e06838160b06830180a05830140905830160b05828140c0482412070401c1008040241009048241407040200e080381c0c07030140c08030140a06028180c040201008050201006030201008030180c0202018080202008080402008080201008040000 0x2020100c04020180c06030280808040100c0a06020180606038100805030141206030240e0704018100b04818160a05834120a06038160d068301c0a0402c1a0e08834180f0703c200c0803c200d068481a11070442a110904420150a85022140984c220f090502e150a84c2e170a8502a170c06c28130b8582c190985c2c19
    0x1000000001000000201000000200008000001008000000008000200008040001000040000008040200000040201000040000000000000000000200000040001000040001000040001008040201000000001008040001008040000000000001008040000000000200000040000008000201000040000008000201008000000000000001 0x1008040201008000001000040000008040001008040000000000201000000201008000201008000201000000201000040200008040200000000200008040000000000200000040000008040200000000000008000200008000000000040201008000201000000200000040201000000001008040201000000201000040201
    0x241409050201008048281009038241209058201208038280e0705024120a0481c120704020160904828120903820180904024120904824100a04024120a0501c140a05824100904824100a0502c120705024100a05828100a0402c120a04828140a05824140b038301609050281609050241a0b05830140b04828120c05028160b05024180c0502c1009050281a0a05824120905024120b048281409050281008048201009040281007038240e060381c0c07038180e070301c0c08038200c080381810070281c0a07038180c05028100a060281408040281004050180c08040180c06020180c04030100c0602018080402010080401008040201008000000000000000 0x80400010080400030100404030100408020200c06030200c06060200c0c040301806060202008080201c12050481c1006040200c06040201205048181209050201009030340e0c030341a0a06024180b05038180e060301c0d0782c1a0e068341a0f0684012100603c1c0c0783c20100804c160f080342811090442210088482212
    0x8000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2010080404010080404020080002010080002010200402010080800020000806020100c0402018100602010080604020100e03030140c060201c08070080c0604018100804028140404028100c05020100e05030140e040301008040301c0605038200c03028100e040381c0a040181c10060480c0c050280c100b040201408030140e060380c1007048100604038200e06030100c03038140c07010181004020180c07030180a03030180e050200c06040181004020080806030180802040181004030201004050180408030201000040180808030100c04030200c08020080c0201010080201010040201008040201008080201008080201008040000
    (by decide) (by decide) (by rfl)

private lemma h_117 : ¬ ∃ cv : Fin 117 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 117, cv j ≠ 0 → t + j.val < 2 * 117 - 1) →
      ∑ j : Fin 117, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 117 2
    0x10020040100200000401002002000010010040080080000200000800002004010010000040100100400000000004004010000000040000200000801001000000010020000080000000000801000002008008010040080000000000000800002000010000040080100200000000000000000008000020040080000400401002004004008020040080100100400000802000000000020000040100000400800801 0x10000040100000000000801002008008000020080080000000800001000004010000000080100000400001002000004000010020040000200000000001004004008000020080100000200800000000004010010020080100100400000802004004000000040000080200000000001004008008000020000000200000800801002000010020020080100000200001002002004008010040000000200400401001
    0xf0180380600f01c0400580a01e0340700f0140340680d01a0340700d01c02c0680d01c0380700901803c0680f01c0380780e01c0340780d01c0380500e01e0340700d0160380780e01c0380700f01c0300600f01803c0700a01e0340600d01c0340681001a03c0901002203c0700e01e0380680d01a0380780d02004c0701002003c088120220380700e01e0440780f0200340780e0200480980e01e0440801202403c0801101e0400900e02203c0680f01c0340700f0140340880d01e03c0700d01c0380600d0160300580801c0300580c0180280580d0180340580a0120300580b0160200500901202c048090140280400801801c0400900e024040070100200400801001c0380800a0180480500c01c0300700e01c0300600e0140400500a01c0200500a00c018040060080180200200c010020040080100100200400000 0x2004010040080100300500a01c0280700e02404008016028048080140280480a0160340780c0160340581001c02c0400f0200400800a0200380881101e0480a01701e0340b8120300480781002c0640c01402c0680d0160320500c01903204c0901f0320700b01503c06c0d81e02c0640d01d02e06c0c81d0360780e01d04406c1301c03608c1082304c0a4130230520841502305209c130230440b011030
    0x8000000040100000200400800004000000010020040080000000000801004000008010020080000100400800800004004008000020000000200200001002004004010020040040100100200000002004008000000040000080000200800001004008008000040040100200200000802004008010010020080080000000000002000000008000000040000000400400801002000008000040000100100000400802 0x20080100100400401000002004008020020000080200400801000000004000010020000000200000400001004004010010000080080100000001002000008010000000040000100400400801002000010020000000100000200800001004008008010020000080200400400001002000000010020000100200200800001004000000010000080080100400401002000000010000020080000100400400002
    0xe0180340600d01c0300700c01e0380680e01802c0600a01a0380580d0160340600e0180340780c01a0380580e01c0340700b01a02c0600c01a0380600d01e0340780e0180340680f01a0340700c01c0300680c01803c0780d01a0340680f01e0300680f01c0340780d01a0400700e0180340700f01c0300900e01a03c0680f0200380700e0200380780e01e03c0681001e0380781001e040080100220400800d02403c0700f01c0400780f01e0300700e0200380700f0180400780e0200340780e0180380780e01c0380700c01a0340580d01a02c0680b01a0300680b0160280580d0180200580b0100280400a012024038080140240480900e02404807012018030070120180380700a0180380500c01c0200500800c0200300400c02003004010018030080080180200600c01002004008010020040040100100000400800 0x1000004010020040100180300a0100100500c0080300600a01c0280500c0240280a010018068080120280500b01a0340400d01602c0980901602408810020040080140260540901002805c0a00e02a0540b01802805c0b01c0280580c81403a05c0d8170300700d01e02e0600e01c04a0680f820042080100240380841101f03e0741201f03407c130200460980e02105209c1082205407c1302304608c0f828
    0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000001800000000000000000000180900600000002006000000000000000100000400000000000004000000000000000000000000004000000000000000000100000000000003004000000000060000000100601c000000060240200300e00c0180200600c000020080000000200600402007000000000000020080000000e0080000000000400003000000008000020100100200001000001000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000001800000004000000020000000100000000800 0x80200400801803006010020020080140280500601c038070080100180600c0180200400601802803004008010050060100280400a01c0000301401c030010080140280200000c0100100a0000200400a01402003006008030020000080000200e0040000400c01800002006008000000000180000000000800805006000000000000040280600e0000280a00a0040280300600c0180000e018020020120040000600000001800000000020010000080200000000000001000000000000000000000000000000000000004010000000000000000200c0000000000001001000000018000000000000000000000001000000000000000000000000000c01802004004008020020040000100000c0100500c0180480300801000802008000020030020080080000400000000000000000000000040080000000000000
    (by decide) (by decide) (by rfl)

private lemma h_118 : ¬ ∃ cv : Fin 118 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 118, cv j ≠ 0 → t + j.val < 2 * 118 - 1) →
      ∑ j : Fin 118, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 118 2
    0x8010020080100000200801001000008008020040040000100000400001002008008000020080080200000000002002008000000020000100000400800800000008010000040000000000400800001004004008020040000000000000400001000008000020040080100000000000000000004000010020040000200200801002002004010020040080080200000401000000000010000020080000200400400800 0x8000020080000000000400801004004000010040040000000400000800002008000000040080000200000801000002000008010020000100000000000802002004000010040080000100400000000002008008010040080080200000401002002000000020000040100000000000802004004000010000000100000400400801000008010010040080000100000801001002004008020000000100200200800800
    0x400780c01c0300780e02002c0500f01a0380780a01a0340680d01a0380680e0160340680e01c0380480c01e0340780e01c03c0700e01a03c0680e01c0280700f01a0380680b01c03c0700e01c0380780e0180300780c01e0380500f01a0300680e01a0340800d01e0480801101e0380700f01c0340680d01c03c068100260380801001e0440901101c0380700f02203c0781001a03c0701002404c0700f0220400901201e0400880f0200480701101e0340780e01a0380780a01a0440680f01e0380680e01c0300680b01802c0400e01802c0600c01402c0680c01a02c0500901802c0580b010028048090160240480a0140200400c00e02004807012020038080100200400800e01c0400500c0240280600e0180380700e0180300700a0200280500e0100280500600c0200300400c01001006008010020040080080100200000000 0x4008020080100200600a0140380500e01c0480801002c050090100280500901402c0680f01802c0680b0200380580801e040080100140400701102203c0901402e03c068170240600900f0200580c8180280580d01a02c0640a0180320640981203e0640e01602a0780d81b03c0580c81a03a05c0d81903a06c0f01c03a0880d82603806c11821046098148260460a41082a0460a41382604608816022
    0x4000020000040080200200000800004000010000040080100000400400002004000010000040080100100000400002004000008010000080100200000000001002008000000020000080100000400002002004010010020080000100400000002002004008020040000000200000401002004008000010020000100000200800001002000010010040040080100400400002000004000000000040100000400800802 0x40040100200200801000000008008010040080080200400000002002008010010000040000000400001000002004008020020000080100000801002000004010000000040100200000800801000004000020040000080000000000000000000008010020040080000200000800002004000010040080100200400400001004000010010020080100200000800001004004010000000000080000400800002
    0x340781001803c0880e01603c0680d01e0380600f0180340780d01c03c0600c0220340800e01a02c0680d01a0380700e01e0300680f0180380800c01e0440681001e02c0700f01a0300780e0180440600e0220380780e01c0380880c01e0400680f01c0300680e01c0400800f0200400701001e0400681001a0380980f01a0440780f02603c0701101a0400a00f0240440800f0200380881301e03c0881102004c0801102403c0801201e0400900f01e0400700f0240300701101c0400880d01c0380600d01e0380700d0180340680d01a0300500b01a0300580c01202c0500b01402c0580b0180240580c01002805008014028050090160280500a0120240480a00e020040080100180380900e01c0400700c0200280500c01002805008010030040080180180500a008018030060080180200200c008020060080100200200400800 0x2000018010060100180500601801007006014038060140180580a01601c0580a0140400380c01c03c0700f0180300880f016050050120280400880f0280380c80d0240440901402e044088110280440d01502a0600981a0340640c01a01c0640f8170340680c01c0400740a81f03207c1101b04e0700d82303a0740d81f0420801102403a094110210520841202604409c158240500941182304809012832
    0x2000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080100000000000000000000000000000000000000000000000000000000000000000000000c0000000400003002000000018000000040280000e01c00805008000020000060100000000000400000000008000000000000000000000401800000000000030000000180000000c000010040100580000e00c0000400a01001801002000008010100080000b008000020010000000000300000c0280200401000000006000028040020240200800c0180200600c008030020060100100c0060180300200201001001002000000000000000000100800400000000000000000000000000000000000001000000000000020000080100000c0080000200c000020040000100100000400000 0x100200400801803008008010030080140200500801402004004008030040080080200200a00400803006000008060000180000000400c03005008008020000100140080200201c0300700c0000300400601403802004000000020000000000000400800004000000000020000000000000000400001000000000020020000080300e000028030080000300100e000000040020100180000c0140000700000001800000000000010000000100000000000000000000000000000000000000000800000002010008000040000000000000001001000004000000000000000000000000000000000000000000000000000000000000000000000000000100080400a000000000000000000300800c028030020180000000600000800000000000010000080000000000000001000000008000000040000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_119 : ¬ ∃ cv : Fin 119 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 119, cv j ≠ 0 → t + j.val < 2 * 119 - 1) →
      ∑ j : Fin 119, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 119 1
    0x40200008000000000000200000000000008040001000040201000000000000040201008000201008000000008000001008000201008040201000000201000000200000040201000040001008000000008000200000040000000040201008000200000000200008000000008000000000000000000040200008040200000000201000040001 0x40000000000000000000200000000000008040201008000000000040200008000200000000001008000201008040201000040000000040001000040000008000200000000001000040201000040001000040001000040000008040000000000001008040000008040001008040201000000200000000201000040000008040201008000201
    0xb04020120a0382c140a05820120a04828100a04024100805020160a04824160a040280e080502c1209050241607050280e0a06024100a05024160a0503012090402416090482012090482c160a0582c140c04028120904024140a05020160c0503018080582c140805828140b0582c1a0a0502c120c06024120b050281a0c06038140b06830180a0582414090582c160b06028140e05828140b0502c180904824120a050301609050281608040240e0804024120a0401c12080401c0e050381c0e080281c0e050301c0e050381408070280c0c04028100a03030140605020100a040181008020180c06030180404030100804010180c04020180c0402010080401008040201000040000 0x2010080c02020100002020080406010100c0203030080805010140a04018140404030100e09038180e04040200c0304818120b03028160704834100b04824100e040301a0707038160b078281a0d050301a0a060381c0c0982c1c100583c1a11060381c100882c1a1207844260e07048200c070381e0f0804c2c12080481813
    0x8000000008000001008000001000040000008040000000040001000040200008000200000040201000000201008000200000000000000000001000000200008000200008000200008040201008000000008040200008040200000000000008040200000000001000000200000040001008000200000040001008040000000000000008000000 0x8040201008040000008000200000040200008040200000000001008000001008040001008040001008000001008000201000040201000000001000040200000000001000000200000040201000000000000040001000040000000000201008040001008000001000000201008000000008040201008000001008000201008000000
    0x904824120a0482810080402414080481c12090482c10090401c1407038281209050240e0903820100b0482414090481c100c048201209048241208050201209050280e0a0502c12080482412080502816090382812080502c140805020160905024140a0502c120a0581c180b04828140b04828120d0582c180a05824140906028140b05828120c06028160804828140d0502c120904828120905824140a0482814080402410080482014080381c12070301c0e060381c0c07038180e060401c10060401c0c08038140e050381c0c06028140805030140a040201408020280c06040200c06030100c06020180806030100c0402010080402008040201008040000000000000000000000 0x400010080402010100406020100808020081406040180c08040200c0e050181c08070300c0e05048101005040280a0a038200c08040180c08048240a0a03028120b040241207068201a0707038140c04834180b070341e0d060381a0f058381e0e068341e0d08824200d078381a0f0804420110982c2010070542412088442011
    0x2000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000002000000000000000c00000000000000000400000000800000000000000200000010100000000000000000080000000100000000000004000080000000000000000080000000000000000000400000000000000000000000000004000000000000000402000000000010100402040080000010080c0202010040002008000201008080400000000000008000000008040000000000200008000000008000001000000000000000000000000000000000000000000000 0x10080402010080002000080400000080002020080402000000802010080000010080408030100804000000800000080c02030080c0404010080601010080404018040602030100402028140400010080001018100402018000803028040c050100004020100002040180804010000400000000c00010080c02020000406030000408000080c00000000c00000080400010000c0003000000201000000203000000002000040003010080000018040403018000000000000200000000000000000200000000000000000000000040000000000001000040001000000000000000000000040001000000000000000200008040201000040201000000201008000200000000000
    (by decide) (by decide) (by rfl)

private lemma h_120 : ¬ ∃ cv : Fin 120 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 120, cv j ≠ 0 → t + j.val < 2 * 120 - 1) →
      ∑ j : Fin 120, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 120 1
    0x201000000001008040201000040001008000201008040000000040200000000200008000201008000200000000000008040000000000000000040201008040000000000201000000001000000001000000000000000200008000000000000000000040200008000201008040001008000200008040200008040200000040001000040201 0x8040000008040201008000200008000201000040200000040200008000200000040201008040201000000001008000000000040201008000000008040000008000000000000200008000201008000000008040201008000000000000000000000001008000000008040201000000200008040200008000200000040000008000201000040001
    0x38120904024140904828180a050240c0a05024140b0502812090402c120a04820100a0481c16090502c120805828180b04828160905020140904828100b04828160805830120a05028100a04020140905028100905824160b05028140b04830140a06824160a0502c140a0582c160a060301a0d04830180a04830160c05828160c058241a0906834180c05830180d05028160b0502c120b06024120a0502414080482c0e080601c1009038200e08038240e050401812080381c0e06028200e070381c0e080301c0c050301c0c06028180c06028101005028100806028180a05030140a05028180a05028180c050281008050281008040200c0603018100402018080402008080201008040200 0x1008000000008080402018040602018100805028100a05018140c08038140a060401c0e07028200c090381c100704828120603020100b0301c120a0582c0c0805028140a0602c180a0503016070701c1e0d0602c160b05830140b05830181104820180b06838120c07034180d0503c260f070401a10080482013070442410098482814
    0x1008040201000000200008000001008040001008000001008000000008000201008000001000000200008040000000040201008000201008040000000040000008040001008000000000040001000000001008000001000040200000040200008000000000000001008040200000040200008040200008000000008000200000000200008040001 0x40001000000000000040201008040200000040000008000200000040000000000000000040201008040001000040001008000001008040000000040201000000000000000200000000001008040000000040001008000201000000000000040001008000200000040200008000201008000201000000201008040200000000201000000201
    0x2818090582c120d0483416080582c160805824100a0482c160b0602c100b0582c120b04828160a0502c160b06020160b050241c0b04830160a05828140a0482c1a0c04028140906028160d0582c120a06030160904828140d0602c1a0d06830120c0602c140c0502c1c0a05034160d07030180d068281a0d05034160b068341a0d068301e0e0582c180c0782c1a0d05830160a0582c160b05028140c05824160906028120b0582c120a0481c1408040280e090501c140a0381c1407038200e060481c0a080281c0e07028180c060401c0a07028140e05030140c04030140805028140a040281006040201008050200c0803018140402020080402010040401008080201010040201008040000 0x80402010080002020101006030201004040180c0a03030140c050301c0808028180a07040180a070482010060381c0e0b04820100805024160a0582c120c058341809060281a0a0503420100703416070803c1a0a060401e0c060341811080401a10090282010068441a1107038240f0904c2a150584822130a84c24160885c2a11080502e0f
    0x8040201008040202018080401008040401010080402000080200010040402008040202010100406008080602008080804008040402010140802018080a02008000003020100a010180806030200c0001018140604028140a030180806060200c04050180c08030100c08050281000020300c08040081004020101000020001004020280802030000c04010180802000080000000100000020000806000080402000080004030081002020000000000080000010000c00000000002030000004000000000000000c0000008000000000040000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000010000002000080000010000000010000800000000000000000c02010000400000000000010100000000000000000080002000000004000000402010000002000080800000000002010080404030100800020100c06010180804000100406010180402020080402010080c0201010040000000040000000000200
    (by decide) (by decide) (by rfl)

private lemma h_121 : ¬ ∃ cv : Fin 121 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 121, cv j ≠ 0 → t + j.val < 2 * 121 - 1) →
      ∑ j : Fin 121, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 121 4
    0x400100000020030008008000004000800c00200400180000040000018010008002000800c008004001800c002002000000400800100200040040030000000002003002000400200200200040040020000000008003000800c00600200100100000040000004000000000001000400200080000080040010000008000002000800000200100040020030018000004000002000c0040030020000000004001800c0020000018010002004000000c008001000800400000400100040020000008008006001 0x30008000006004001000400200200100080000040000004000001000800c004002001000c002002000800000800300180080020010008010006004001800c006004001000800400400180000000030010008008004000000c0040020018008000000000800c00800000080100000010010008004001001000400200000000080060040008004008004002000400400300000000040000008000006003001800800600000180040000020008004008002002000400400200180080020040008004008001
    0xe008804001e011008003c022012008004401e00e009004401c0100070038026012006803c022010008804001e010007803402400f007804802200f007804801c01100980380220100070044022010008804401c011008803c022011008804802200f008004401c011009003c022012006004402600e009004001c0130098044024012007004c02800e00900440220120090040024014009005002200e0098058024014009003802c0130080050024012009804c02401400a80480280130078058028013009005002601600a8040028015009004402800f00a00400200140098044026011007004c0260100088040018010007003801e00f006803c01c00a007803c01a00f006802c01c00d005803801a009006803401600d006802801a00a0050034014009005002401200d005002001800a004802c01200a0048020010009004801c012007003002000e008004001400e007003801c00c0060030018008005002801000a0050018014006003002000c004002000800800400200080040020000008004000000 0x800200000040060010030008010008004001c018007004003001400b008805001a012005005c03201000b004c03801400f006803402000c807403401a00a8088036026013807803402000e809404c02500e00ac04002b0168078058024014008c06c02501300d405803001c809805c03001480e006202a019810805c03001c00a806804001780e808802a02380d005804401f00e806e04501680fc09603a01f811006605302100d0094050020016809a038026013409c04602700f80b804f
    0x400100200100000010000004006000001800c004001000000000600100180040020000020010008004001000c00800300100040060030010010002003002000c0080040008004002002000000c008002001800400800100080000060030020010004001000800c0000030018004000004000000c00400000080100060010000004006000001800400800200000040020010020010008004002000000800300200100040010000004004000001000400400300200000040020010000004001001000c006002 0x100080080020020000000002001000c0040020020000006001000801000600300100080000020010000006003000000000200100180040020010010000008003001800c0020030000004008000001800800000200080040000040018008006004002000000200200100100000030020008002003001800c00000100080000080020010000004002001000c006003001800c00000400080080080020018010006003001000c0060040008004008002002000c0000020008010000003001800c000002
    0x12007005002601200800440200110098044022012008804802000f009004402201100880400240130088044024010008004c022012009004401e011009004402601200880480200120098040026012009004002000f0088050024012009004c0220110090048024013009004402200f0090044024014009004c026011009004c026014009004c026014008004c024011009804c02601400a005002601300a004c02c014009805402601400b804802801400a004802601200a806002801500b005002a01500b005c026015009805002a01500a804c026012009004c02c01200a004c02801200a80500280140088048024010009004c022010007804001e012007003c01e00f007003802000d008003c01800d006803001c00b005803401c00c006803001200b005802c01600c005002801400a005002c014007005002401200900480240120080040020012008004001c00e0080040020010006003001400c0050020014008003002000c006003002000c006003001000800600200100040040010008004002000 0x80020040020000002002001002400e008007001c00e008001803001600f00600340160100088038026015008804c02201400f006c03a01b00d006403801e00d008804a020011807004002801680b004802501300ac05e01c01400c0056038017009405802701c00bc06603001b80ec06002f01a80cc06803b01980f407203601780e006e03e01f00e407004001e010408a03a02100dc09203d02200f007804b02381380920430210154094053025814c098050027812c094056027015c094045
    0x4001000800800000100080080040000000008000000000000000000000000000000000000000000000000000000000000180000040000000000002000000801000a0060018018008005002001800a003003801c01a008003801c01800a0028034012004006002c014006005802802000d001001001400600300300120070048020010003002001400e008002803800a0030050010006000001000801800400180100000030030010012000000001c00000300100000000000008000000000000001c01a000000000000c000001000000c0000000018008000003801801a00e0028018000000004003400600c001801c0240090010000000005005000000c0000000000000000000000000200000000000000000000000004000000000000000000080000000000000000000000000000000000000000040000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000100280040080040008004008002000800c0020010008008002000 0x20000000000000001001000000000100280040080050020014002006002801800e004003000c006008000000800000400180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000b004800000e000000000800a007000002c01000600500000000010020010000009000000c00000300100000000030000000000000000000000000000000000000000000000000000000000c00a0000000000000000001801c0000000058020000008004800000c008001002c00000a004800000800a0000010012006002001400800a008802401200500580000180050038014008006001001000e0020050004000000003000c00c001001801800c00000280080020030000008006004002000c0020000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_122 : ¬ ∃ cv : Fin 122 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 122, cv j ≠ 0 → t + j.val < 2 * 122 - 1) →
      ∑ j : Fin 122, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p5 122 4
    0x2002001800c004004000000400000100200080040040018010008000001800400400400180080060010010008002004000000c0060010020004004000000801000600200000080080030008008004000001000800200400080100080030008000002003000800c00000200000080020000008000000003000801000200200180040020010008008006002001800c002002000800c00800200000000080020000004008000000800000400400200000080000020004002001001000c0080010018000004004 0x20000020010004001000000c00000400200100020020018004008002000800c006003000800c000002002000c004001001001000400200080100000040010010004000001800c0080020018010004002001800c004002000000400200400200000040030018004006000001000000400200100100060020008000002004001800c00400400080100000000020008000000001000400400300000100000020020010000003001800c002000001000c008003001000800200100080000080030000004002004
    0x3c01c00f008004401e0100080040024011008804402200f007803c01e0100080040022012008004801a00f009004402000f007004801e00f007803c022011009003c0220120080044020010008004002600f008803c0200130078040024010009004001e012008004801e00f0088040022011008004c022010008803c0200100088048024011008805001e01200a004c022011008004c024013008004402801200980480240160098048024010009804c0280130090050024015009804c02a01300a004802601600a805002601300a00480280110098054026011008804402201000880440220100088048020010008003c02000e006803c01e00f007003401e00d007803401a00e006003c01a00a006002c01a00b005802c01400f005802c01800a005002801000a004802801000b004802801600700480280120090048020012008004801c010007004002400e007004801c00e007002801c00e005002001400e004002801000a005002001000a004002000c008002001800c00400300180080040010008004002000 0x1001000c006003003000c008002002801400a006005803802200d0070034014011005004802201500c006002a01900d804c03401800d807403801c00f807c03e01d00d807004602b00e808c03e029013008004601e01400a805a02b01600a405a02901480a405e02401980b007803201600c805603801a00c406c02701a80e806a03a01700bc07803001c80c406204401f810807e03601d00c406804301c80e8080048021010407404501f812008004a023013c08204d020012c094043025814c0a8056
    0x40000040020010004003001000c006000000800400800200100100080000018000004000000000c0040010018008004002000001000600300000040060020018000000004000000c0020000000010006004000800c00600100000040080030020004000000000000800800200080080000020018010006004000800c004001002000c00600200200080080040000010004003001000c00800300000080060010018008008001000000c0020020000010004004001800000600400000000080020000000002001 0x3001001000400000100100000010020008006000002000c0020030010000000002000801000000100080100060000010004006004000000000200300200100000030000010006004000000c0080010010000004001002000c000001000801000000100180000060030018000008004001800c0060010000008004004000800000400400080000080040010004000004001000c0000020008010004003001000400800400180040000000018008002002002000800800300000080060030008008004001
    0x440200110080048024011009003c020013008804402601200900400200120088048020010008804402400f008004402400f0090040020012009803c02001300a00500220100078048020013008004002800f008804802001100a004802001200a0050022011007004c0220110098038024011008004802a01400a004c02200e00a00500260140088054024012008804c026015009804402201400a804c02c0130090050028013009805c02801400a004402a01400a005002201400b805402a01600c005402801500a805c02801400980480260140088050024012009004c02600e00a804c020011008804c0260100078044022011008804402000f007004402400e007004001c00e007803c01e00f007003801c00e007803801800e006003001c00e006802c01c00b006003801800d005803001600b006003001400b005802c012009006002801200900480240100080030020012005003801c00c006002801400c00400200180080020020014006004001800c008003000800800400100080040020000000000000000 0x2000002001000a002003801800e005002000c01200c00500380200140070048016014005803c02201200b005803401900c006803401300b005004001f00d006803401e00f808003201b00f808804402500c808805c01c0140074050028015008805a02f01500ac04e02601880a405202f01800d407603501280b007403a01c00b005c04001900f407a03501f810006403b01a812809004a02400d408e03b024011407804c02601180a004b025813409404d02481440aa04f02c011c09c05e02b01540a2058
    0x80000020000008008006001000800800600700180100040030028004002008000800400a00400200040000040018000010000002000400600b00200100020050030028002003001000c0160000048000008008004803000c003001000000000a001802000a003005800800a0050010010008000000000801a010007803400000b002003c01200d005004801c00a007000c022005006002c010010009803c01c00b0060018024011006004402200a0080040036018004802c028014007801c01201300c00140140080030040000017005802c01200c003000000a00c00a804000800200600380000140028030008003005801c01a010003001c00c002003002c016004004001c00c004001001401400c0040018006009006001000c008000000000c00b009001800e0060030020000007001003000600a003000c00a0060020010000004002800c0000000000004000000000001400000000080000000030000000000000002000000000000000040000000000000000000000000000000000000000000000000000000000 0x200000000000000000000000000000000000000000000000000010000010000000000000000000000000040080000000000000000000000000000000000000000000010000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e000000000000000000000080000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000200000000000000000000000000000000000000a000000000000a001001000000e00300180000000020000010004000000001800a006000000400a00800200000080030048010000003004001000600300280100020020010008002000
    (by decide) (by decide) (by rfl)

private lemma h_123 : ¬ ∃ cv : Fin 123 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 123, cv j ≠ 0 → t + j.val < 2 * 123 - 1) →
      ∑ j : Fin 123, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 123 1
    0x800004008000010040080080100200000000004004008000040040080200200401002002000010000000040100000400800001004004000010040000000200000000000000000008000020080100100400400001000008010010040000000000400401000000004008010040040000100000801001000000008000040040080100200400002004000000020020080080100400800001004004000020040000100100400000000 0x800800002000010010040000100200400800001004004008010000000080200400000001002008008020040080000000400801001004000000010020040000000200000001002008008000040040000100000000002004008010010020080080000000401001000004010000020000000200200800802002008000010040080100000400801001000004010020020080100000200400002004004008010000000100000400000000
    0xb01a0300700e01a0380780d01a03c0800d01c0400600d01a0380580c01e0340680d01c0300700f01a02c0800d01a0380680d0160340600d01c0380700f0180340700f0200340700e01c0380600e01a02c0700d01e03c0780e01803c0700e01e0340680b01c0400700f01e02c0601001c0380800f01a0300780e01e0380880e01c0440701002003c0700f02003c0781001e0440780f02203c080110240380801001e0400880f01e0440781002204c0800f0220380780f01e0340700f01c0380801001e0340781001803c0780d01802c0700d01a0300600c01802c0600c0180280500c01402c0580b0120240500a01802c0500a016028060090160280400901202c0500901201c040090120240300800e0200400701201c0300700e0180400600a0140380600c0140200700a00c03006008014020040080100180400800801803004008010020040040080100000000000 0x100000c0100200600c0180500a008010040040180280600e01c0300b0140200480c00c02c0500b0120300680e0180300780f01e0480701001a03c078110200300900f026044088100200540881502604c0b01202e04c098140280580901603405c0c01c0300500c8180320740d81e02c0640d01b038068108140320900d8200440800e02303c0700f81e0440640d82104608014023042088148260560a81182005209c14028
    0x200400801004004010010040080080100200800800004000010000000000080000400000001002004000020020080000000000400800004008008010000040000100200800800000004010020020040100000400801002002008010000020040100200400800002002004000010040080080100400800000004000010020000080080100200401002002008008020000040080000200001000000000008010020080100200400401001 0x800004004008010040040100200400400000000008010000040000100100000401001002008010000040080080000200401001000004000020000040000000400800802002004000010040040080000400401000002004010020000080100000200401002002008008010000000100100000800800002008000010040000000000400400802004004008020020080100200200801001002004008020000000000000400400001
    0xf01c0380781001a044070100240380881201e03c0880f01c03c0800e0220380701101c0380880d0220440700f01c040070100200380900e0200480601002003c080110220400881001c0400780f0280380781101a038088110220480880f0200380781401c0400880e02203c0880e026048070120220480a01102004c07010020044078130240400a00f024054080120280400a0130260440981202005008012028040090150240440a0140260500981102a0440781301c0440800e02003c0780e0220440781201e03c0880e02203c0780f01e0400681001e03c0780c01c0480680e01c0340780e01e0300780d01a0400600e01e0280680c0160300580d0140340580b01a0280580d01202404808012020040080140240380901001c0400601001c0380700a01c0300600a0180300400a0140200400600c0180200600c0180200600c0180300600c0180200200400800 0x40080200400c01005006014020050080140280600e0200280b00e024040090100300480a012030048110160280800b01a0280700c022030060100200340880d01e0480780d01c03c0901502a03c0b8120280580a0170340580a81603405c0d81a02e0800c8190440680f0240380740d01e03e08c1101e0480700e82803e078120230480ac110210520941382504a07c1782204a0a41382705a0a81302e04e0b41982b0540ec1502e
    0x8010020040100100400800803004008008030040080200300a00c010010080100100200000000000000004000000020000080000800801001000008000000000000080000400000000002004000000000040180200000c008000040080080300a01c0280200200402003006010050020020080100300a0100200000c0140400800a01c030090120180600b00c0180380a0120100280300e00c01006002004000060000200400000001c00000014010010030080000000900000c0000400c000000000000140080600a00403805016018058090160100200f0140200200900800c0180600e01c018010080080480700802001802006008010020100240180700e01001005008008028010060180180000c0000000600800c0080300000800801008000018000000040000000000000800000000000000000040000100200400803002004018010000040000100000000000 0x600000001004000000030000040000500000000000000000008000020080000200001001002000000000010060000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000040000000200200000000000000000000000040000000200000000000008000020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000040000080300200800001002004008010040000080000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_124 : ¬ ∃ cv : Fin 124 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 124, cv j ≠ 0 → t + j.val < 2 * 124 - 1) →
      ∑ j : Fin 124, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 124 1
    0x201000000001008040201000040001008000201008040000000040200000000200008000201008000200000000000008040000000000000000040201008040000000000201000000001000000001000000000000000200008000000000000000000040200008000201008040001008000200008040200008040200000040001000040201000000000 0x8040000008040201008000200008000201000040200000040200008000200000040201008040201000000001008000000000040201008000000008040000008000000000000200008000201008000000008040201008000000000000000000000001008000000008040201000000200008040200008000200000040000008000201000040001000000000
    0x28120a05038120904024140904828180a050240c0a05024140b0502812090402c120a04820100a0481c16090502c120805828180b04828160905020140904828100b04828160805830120a05028100a04020140905028100905824160b05028140b04830140a06824160a0502c140a0582c160a060301a0d04830180a04830160c05828160c058241a0906834180c05830180d05028160b0502c120b06024120a0502414080482c0e080601c1009038200e08038240e050401812080381c0e06028200e070381c0e080301c0c050301c0c06028180c06028101005028100806028180a05030140a05028180a05028180c050281008050281008040200c0603018100402018080402008080201008040200000000000 0x402010080002020180804010180808030200c0804028140a05030140c06018180c0a0381c0c08048240e08028200c0a04020120704828120603824140d04020140a058300e0905828160a0682c1a0a058301607070201e0f06030160b05830140b060341a13048281a0d0783c160d0783c180f058442811078481c11088482413080482811
    0x1008040200008040201000040000000040200008000200008000200008040000000000200000000000008040001008000001008040000008000000000040201008000201008040001008000000008000200000000200000040201000040001000000000000000200000000000000040000000040001000000000008040200000000200008000001000000001 0x200000000200008000200000040000000000200000000201008000200008040001000000000000040000008000201000000200008000000008000000000000001008000201000000201008040000008000201000040201008000000000040001000040000008000000000000201008000201000040001000000200008000201000040000000040201
    0x1c10080502c140904028160a0502c120b0482012080501c0e0805028100a05028180904024140a048200e0a04820120a0502812080602c1a0a04828120a0402812090582412080502c14090502c140904828160c0501c120905828120a05020140b060241a0a0482c160d0482c120c05028120b0582c18090602c1a0b0502c1a0b06030140b07030120c05834140a06034180805824140b05024120b050240e09050280e0904024140704824120803818140a050180e09038240e080301c10060381c0e07030181007038180c060281c0805028100804020140a040181408030300c06030181006030180804020180c06030080806030180c02020100c04020100406010100c0201008040201008000201000000000 0x2010100802020100c0602010040602020100806018140a060281808060281c0808020280e05028181008048141207030280e07048240c0804024160704034140a0482c14100701c180707830160b0703c1a0f068341e0f0603c1c0f07030181207830180b09040240d080441e1205038220c06034200f09838220e0a0482412078542612090382412
    0x80402010080404030180804020100804040080804020180804030180c04020080c02050100802020200806010100c04010080806040180c06010201008050180406020181406020100c0a05010140a060281006060201006040100800030180804020100c0c03020180603010080201010080a000180402020180c0a01030080202008140001000080001000040001010000200008000000000000000000000000008000400000000801010000603000000000000000002000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x80004000200006000000400010000806010080004000100404030000400010080000000000800000000000020100804000000002020200806000080000030000408020200806010000c04030100c02010000c06040100006010180c0203000100403018080401018080601010080602018080402008040201010000202008080001000040000008040200000000000
    (by decide) (by decide) (by rfl)

private lemma h_125 : ¬ ∃ cv : Fin 125 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 125, cv j ≠ 0 → t + j.val < 2 * 125 - 1) →
      ∑ j : Fin 125, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 125 1
    0x1008000000008040000008000200008040001008040001000000200000000000000040201000040201008000001008000000000040000008000000008000000000000201008000201008000200008000000000000200000000200000040001000000000008040201000040201008040201000000000008040001000000200008000000000040201000000001 0x1008000201008040001008040201000000200008040200008040200008040200000000200008040200000040201008000201008040001008000001000000001000000001008040200000040000008040001000040000000040201008000000000040200000040001000040200000040200000040200000000001008000201008040001008040200000040201
    0xd0502414090583012070482c140804828160a04824100b06020120805828120b04828160904828120b0401c120b04824140b0502c160905828160a04024120905028120b0502812090502c14080582c120805824180c04028140b05024120905824160b05834180b05024180b05824120a0482c1a0c06830120c068301c0a04824160b05830160d0602c160c07030160905030160a0602c180c0502c160b058280c0a04824120a04028140805828140b0401c1209038181207040200c09040201205030201006038180e090401c1007030200c06040140c06028180e05028140c05038140a05028140a06028180805030140c050201008040181006030180404030180c0401008080401008040201008040201000000000 0x80400000080804010000804030080802030181006040201008040280c0805018100e04028141207040140c0a038280c0403820120603818160a038280c08058200e0a0501c120a05838100b0483c120f038201a0d058280e0f0603c160c050342009058381c0b0703c20100603c220d098341a0d09038181108050240f0a03828120a83c2014078402412
    0x201008040001008040200008000000008040001000040001000040001008000000000040000000000001008000201000000201008000001000000000008040201000040201008000201000000001000040000000040000008040200008000200000000000000040000000000000008000000008000200000000001008040000000040001000000200000000200 0x40000000040001000040000008000000000040000000040201000040001008000200000000000008000001000040200000040001000000001000000000000000201000040200000040201008000001000040200008040201000000000008000200008000001000000000000040201000040200008000200000040001000040200008000000008040200
    0x903820100a0582812080502c140a05824160904024100a0381c100a05020140a0503012080482814090401c140904024140a05024100c05834140905024140805024120b04824100a05828120a0582812090502c180a03824120b05024140a04028160c0483414090582c1a0905824180a05024160b05830120c05834160a05834160c06028160e06024180b06828140c06830100b04828160a04824160a0481c120a0501c1208048280e0904824100703028140a0301c12070481c1006038200c070381c0e06030200e07030180c05038100a050201008040281408030281006060180c06030200c06030100804030180c06010100c06030180404020180804020080c0202018040201008040201000040200000000000 0x10080402010100c06020100c06030100c0403018100a040380c0c05038180c04030141004040101407030180c09048240a0a0401c140704024120604024140c040201c0b05828160b088380e0c0403c1a0b05838200d078381c10078341e0f07838180c0903c1a0c05848201206844220f0902c1c12060301a10080501e110705026120983c2a14090481c13
    0x2010080402020180804020181004030100c04030200c04030200c06030281006040081006030180c0802010040a040200406040300c0c05028140a040200c0a050201406030301c0a07038140a05020240a02018180606000180e05030180605030180c05018080802020180606010040e040201004050100800030180806020081802050381406050001806070280804000180806000100404010000402020080404000000404010180800000180406000180000010000c0000000000000008000202008000201010000000000000000000000001000000000000000400000000000000000000000000000000000000000000000000000000000000001008040200000000202008000000008040000000000000000000000 0x18000000000000000000000000000000000010000000000000000000000000000000200000000000000000000008000200008040201000000000000140000000000000008000202010080400000040201000080002010100400000000202018040601008080602010000202000080002000000400000000000008000000000040000000000000008000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_126 : ¬ ∃ cv : Fin 126 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 126, cv j ≠ 0 → t + j.val < 2 * 126 - 1) →
      ∑ j : Fin 126, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 126 1
    0x201000000001008000001000040001008000201008000200000040000000000000008040200008040201000000201000000000008000001000000001000000000000040201000040201000040001000000000000040000000040000008000200000000001008040200008040201008040200000000001008000200000040001000000000008040200000000200 0x201000040201008000201008040200000040001008040001008040001008040000000040001008040000008040201000040201008000201000000200000000200000000201008040000008000001008000200008000000008040201000000000008040000008000200008040000008040000008040000000000201000040201008000201008040000008040200
    0x241a0a04828120b060240e090582810090502c140904820160c04024100b0502416090502c120905024160803824160904828160a0582c120b0502c140804824120a05024160a05024120a05828100b05824100b04830180805028160a04824120b0482c160b06830160a04830160b04824140905834180d06024180d0603814090482c160b0602c1a0c0582c180e0602c120a0602c140c05830180a0582c160b05018140904824140805028100b050281608038241207030240e08040181208040240a06040200c070301c1208038200e06040180c08028180c050301c0a05028180a07028140a05028140c05030100a06028180a040201008030200c0603008080603018080201010080201008040201008040200000000000 0x1008040200008080402010000602020080402020100804020100a04020140604028100a08020180c0a040200a070581c14060202010090381c0c0b0581c14060402c120805828100a0582c1e08060241e090781c120d0682c1607078341e0c060281a10050301e0f0583c20110883420120684c1a0d0704c1c0d088402a12080501c140905820110a03c2013
    0x40200000000201000000001008000201000040201000040201008000001000000000008040201000040000008040201008040201000040200008000001000040200008040000008040001008000000000000000008000201008040201000000001000000000000040201000040200008040200000040000008040200008000200000000200000000201000040001 0x1000000201000040201000040200000000200000040200000000000000040001000040200008040201000040001000040201000040201008000201000000001000040201000000200008000201008040201008000001008000001008000001000000201000040201000040200008000000008000201000040001000000001000000000008040201008000201
    0x30180d068201a0d04834140b0682c180b058301a0c0502c160806828140d06834140d06034180a06034120c0502c120c060281a0c06834180d0702c1c0a048301a0a04838180c06028180c05038180c068301a0a06030180e05030160a07030140e0682c180e078381e0c07034140d0502c1a0d060301e0f0703c160e070301e0c0683c1e0d0603c1c0f078301c0d068401a0d070301c0c080381e1005838180a07030100c05830160e060301c0906838100b05820160905828160905030100a0581814080302010080382010090481c0e08028200c06030180c050301c0e07038180e05040140a05020140805028140a04028180805020100803020100603018100402020080601010080401008080401008040201000040000 0x201008040001010080401008080604010040603028100804030180a040300c0e05020180e0704018100704018120c0502812080582816090402c1c0d06020160d0602c140c070401a0c078381e0f050341c0e070441a0f0983c1c1107050220e09844200f0703c1e12088402a0e0b05824150903c26110984826160906020160a844341a0906424170a8502c10
    0x80400000080402000000402010080002010100802010100804030180804040180802040280806040180804040200c04030281404030201406030280c0a03028200605030180805028100c040180804020180004050080c0605020080e05018100c050181008020280c08010100c08000300c04030280c0000028080002038100404028101005028100c06018140804000140802010040a050080408010100c04020280c0206020080200018080002008000401010000601000100002000000400000080200018080001008000000000000000000000002000000202010000202008000002000000201008040001008000001008000000010000201010040200000040201000040003008040000008000000000000000008000000 0x10000000000000000010000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000080000000000000000000000000000400000100c0200008080200008000000000040000000000000000000000000000000000000400000040000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_127 : ¬ ∃ cv : Fin 127 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 127, cv j ≠ 0 → t + j.val < 2 * 127 - 1) →
      ∑ j : Fin 127, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 127 1
    0x80000000400401001002004008000040080080100200401000002008010010040040100200400400800002004008000000000000100200800000002004010010040000080100200801001002000000010020080080200200000801002004010020040000100000000400801000004000020040040080200200400801004004010010000080100000400001001004000008000020080000200400000802002000008000040040080100000401002 0x80080100200801000000004000010000080100100400001000000004008000000080000200000000001002008008010000080100100200000000004004000010020040100000000400000004004000010040000100000200400000004008000000000000000100200800000002008000000020000080200200800801004004000000000040100000000401000002000000020040040080100200000002004000010020020000000100000800802
    0xf01c0400701001c0380880e0200380800d02404c0681101a03c09810020044068100200380700f01a0380801101e0440700f024038080100200400781001c0380780e0220300781201e0440900f01e04c0780f022044080100200380800e0220400680f02203c080110200400900f01e0480801302203c068100200400980f0200400801102604c09813020044088130200480900f02404409013024048098100240500980f02a048090160240480901202604c08813028040098110240440901002204807811024044080100200380800f01c03c0680f01e0300780d01c0300780d01c0380700d01a0380680e0180380600c01a0340680b01402c0580e0160280600b01602c058090140280580a014028050090100280480801401c0400a01201c0400900c01c0400601001c0300700c014038050080180280400a0100200500800c0200300601001802004008010020040080100100200400800 0x400001002002010020030080100100700c01802806008020030070100280300f0120300600e0160380580c02003c06013014030078100200480700f0260440a0190200440881302c0600881402804c0b81502c0580c81702a0680a01903e0500d8180360780e01b0320700d01e040078108200340801081c0460940f823040080120200440841402104c0981082c0480ac100250420a41382604c0a8130290520b41482d05c0ac1902f
    0x20040000200200801000000004010010040080080200400400802000008010010020000100200200000001000008008020020000100000400001000004000010010020080000200200800001002000000020000000100100400800001004000000000020080080100200400801002000010010020040000200000400002000000000020020080100200000400800004000008010040000000200200801001000008010020000000000000000400801 0x80000400001000002004000000040080000100000400801002004000010000000000000400000802004008008010040000100000000400802000000000020040080100000400000002004004000020040000000200000000802000004010010000040100000200800002000000000010000080000200200000001002008010020000000000000200400800000000010010020080100200400801000004008000010040080100200400001001
    0xe02003c0601001a0400780f01c0380780f02203c0800d0200340800f01c03c0781001e03c0680e01c03c0680f01e0480701001c0300780e0200340800e01e0380781101e0400780e0200440780e02003c0780e01e03c0801001e0400780e02003c0780f01a0400800f01e0400880f01a0380880f022040080100220400781101e0440781202203c0980f01e03c098110240440781102604c088130220440781202004c088120220440901402a04c0a0110240400901002004c0901001e0480901102003c0781001c0400780e02003c0600f0180380800e0180380780c0180340580d01c0240680a01c0380680a0160300480d0140240500b00e0280500a0120280500b0160280480801202004807012020040080100200400900e0180400700e01c0300600a01c0300700a0140380500a01c0300500a0100180400a0100200400600c0180300600c01002002008010010000000000000000400000 0x1002004018010080100180300800c0300800c0140380600e0280380501a0240600e01202c0680c0140340580b0280340901101c0380901202005c060140240600981701e0440b01402c0680881802e0600a01302c0580f01403a0500d81b0360700c01a0340800d81e0320780e01f03c0781002103c08010820044060130170440741381e04608c14825042078128250480940f02604c0ac110240440b01382b0560941982805e0901382c
    0x80100000800803004004010000060040000200800c0200300800c018020080080100200801800802006008000000020000200200400c0100100600c0000100600c0300300800401801002000000000000040000100000001003000000018000040000000000000000001000000000000000000000300000000005000000000000000000000000000000001000000000000000040080000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x100000000000000000000000000000080000000000000000000000000000080100100400002000002010000000000040000100000c008030060240080000200400004008008018000060040300000800000005008008020010080080280000001001008006000000050020000000100e0100300800a0100380500a0040300a018010020080080140500e01201c0400d018034058050120200380902402c0380c00000c0380a00e0200480a010010050090100200480300e0300480b0100280380900e01c0600a01401c050090100100680700c0100280700c01803807008024058050080140280200c0200200300a02003007010018040070080080280700a01c0400300400c0200300401c0100300801c0100300c0140200400a00c018030060040000300a0100200200200000800
    (by decide) (by decide) (by rfl)

private lemma h_128 : ¬ ∃ cv : Fin 128 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 128, cv j ≠ 0 → t + j.val < 2 * 128 - 1) →
      ∑ j : Fin 128, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 128 1
    0x40200000000201000040201008000201000040201000000001008000201000000200008000200000000001008040000000000201008040201008040201008000200008000000008000201008040000000000000008040001000000201008000201000040201000000200000040000008000200008000201008000200008000200000040001008040001000040201 0x8040200008000201000040200000000201000000001008040001000040201008040200008040000000000200000000200000040201000040000000040001008000201000040200000040001008000200008000200008000001000040200008000000000040201000000200008000000008000200008040001000000200008040001008040200000000201000040001
    0x30180d06034180d058281a0c05830140d05830140d06030200a06838140d06030160b06030140c05034120d078341a0d05834140c0602c200906828160d0603c1c09068301a0e0603c180d050281c0c05838160b050301e0b078341a0c06038160d068281a0d068301a0f060341a0e080381c0d058341a0e070341c0c070341a110683c1c0c080381e0d078381c0f07038240c070401c0e0683c1c0d0703c1a0e0603c160c060281c0b060281a0c05030180a0682c180b0582c160d0582c140906028140c05824160a050241409038280e0a038181207040200e07038200e06048181007038200e06038140e070281c0c07028180a04030140805018140a040281008040200c0a040180c06020180c0402010080403010080201008040200 0x10080002010100800020180c08020181006050200c0804028140a04030180a05038101007030240c0703024100a03818100b03828100a0602c140b0502c1e0c05824160c07034180e0483812110603c1c0e070381812070481e0d09034220e0904822100b04826110884c181308848260f0984822160885026130b0482e140a0602416090502e190a8642618
    0x1008000000008040000000040200008040001008040001008040200000040000000000201008040001000000201008040201008040001008000200000040001008000201000000201000040200000000000000000200008040201008040000000040000000000001008040001008000201008000001000000201008000200008000000008000000008040001000040000 0x40000008040001008040001008000000008000001008000000000000001000040001008000201008040001000040001008040001008040200008040000000040001008040000008000200008040201008040200000040200000040200000040000008040001008040001008000200000000200008040001000040000000040000000000201008040200008040000
    0x2c100c060341a0806834120d0502c1a0b0602c160c06830140b058201a0a050341a0d05034180d06028180d04830140b04830180a068301a0d060341c0b07028120c06828120e06030180a06030140e060301a0c06828180c06038140c058281c0c050381a0b060381e0e078301c0d05034140b06834180c0783c1c0f058381c0c078301a0f07834180f0703c1e0c070341a10068341c0c07030200e07840160e060281c0c04030160c05838180c070241a0e0402c160805824160a05824140c040281606050200c08040200e08040241207038200a08030180c06030140c070381c0e06038141005028140805020140a05028100a060201408040200c08040180c0604010080802018040402010040202010040201008040001000000000 0x40200008040402000040403018040403018140602018100c05028100c07028100c03040180a0703820100604820120705034160b04824180a06024100c070381a0806038180b058341c11070301e0e0783c140d078381e12070402810070441c15088382611080401e100784c24100b03c2e1609058240f0a04828120a0582618080582c110d068261a090602a15
    0x80402000000402010000002000000000010000000000100400000080804010080004010081002010080804000101004040000808000180804000000400000000002000000000010080806010000802010000800010000004010000406000000000020000000000000000000000000000000400000000800030000004000000c0001000000200000000001008000000010000000000000000008000000000080000000040000000000000000000000000000000000000000008000200000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000008000200000000000000000200008000200000000000000000000000000000000000000 0x10000000000000000000000000000000000000000000000000000000000000000000000000000002000080800000100004000000000000000000000080000000100400000080000000180c00000200400020100802000181002050100000010100002000000800000100008000100c00030280400000000400020002000030180404020001802000280008000300004010100004010300002030081004020201006030001c0000008080400030100a04018100404018080001008040803010080600018040401018080003010040201000080201008080600010040200010000000010000200000040001008040201008080001000040000008040201000080401008000200008000000
    (by decide) (by decide) (by rfl)

private lemma h_129 : ¬ ∃ cv : Fin 129 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 129, cv j ≠ 0 → t + j.val < 2 * 129 - 1) →
      ∑ j : Fin 129, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 129 1
    0x8040000000040200008040201000040200008040200000000201000040200000040001000040000000000201008000000000040201008040201008040201000040001000000001000040201008000000000000001008000200000040201000040200008040200000040000008000001000040001000040201000040001000040000008000201008000200008040200 0x1008040001000040200008040000000040200000000201008000200008040201008040001008000000000040000000040000008040200008000000008000201000040200008040000008000201000040001000040001000000200008040001000000000008040200000040001000000001000040001008000200000040001008000201008040000000040200008000200
    0xc060301a0c068301a0b05034180b060281a0b060281a0c06040140d070281a0c0602c160c06028180a068241a0f068341a0b06828180c05840120d0502c1a0c07838120d060341c0c078301a0a05038180b0702c160a0603c160f06834180c0702c1a0d050341a0d060341e0c068341c10070381a0b068341c0e06838180e06834220d0783818100703c1a0f070381e0e07048180e080381c0d078381a0e078341c0c0782c180c05038160c05034180a06030140d05830160b0582c1a0b05828120c05028180b0482c140a0482812070501c1407030240e080401c0e070401c0c09030200e070401c0c070281c0e05038180e05030140806028100a030281408050201008040181408030180c0403018080402010080602010040201008040000 0x80400010080804000100c06040100c0803028100604020140a05020180c050281c08080381812060381812080501c0c080581c140805030160a05828160f0602c120b060381a0c070241c09088301e0e070381c0c09038240f068481a1107048241108058241308844260c0984424130784c24110b04428130985824170a05030120b04828170c8543213
    0x201000040201008000201008000200000000000008040000008040001000000201000040001000000000000040200000000201008000000008000201000040000008040000008040200000040201008040000000040001000000200008000201000000201000040000008000001000000201008000000008040000008040201008000201000040000000040201008040201 0x40201000000000008040001000000200000000200008040001000040001000040001008000201008000000008000001008040000008000001008040001000000000008040201000000000000040001000040200000040001008000200000000001008040000008000001008040000008040201000040201008000200000040001008000001008040200008040001
    0xc06828160c05030160b0602c120e0682c180c050341c0a06034180b06830160a0482c180b06034140c0682c180e058341a090602c160c05028180d058301a0c06830160b07034180d0582c1a0b05830160d06024180c0603c1a090603c1a0e06828180d05828160d05838120c078341e10060301e0b07034180c070301c0c0683c1a0d0883c160f0683c1e0f06038220d0703c1a0d0702c1a0e050301e0a0603c160d07028180d05028180b05030160b06828160c0502c140a05038140806024140c04820160a0582c120804824100a040241409050281007040240e08038181206040200e08040180e07030180e060281c0c06028140c06030140a06020140c040201008040301006050201008030180c06020100c0402010080402008040200 0x2010000804020180406040180c0803018140403018100405018140a050201c0c060301c0a0904810100304020100404820140903818140a040200e0905034100a04820120b050341a07068301e0d058281a0f06834180b08040180c068441e1306034201109040181109828201107044280f0884c22100a0402a14078442411098581c160a8502c170985c3214
    0x2010080402010080804020180402010080402000080802000000404020100402030080806040000400000100000010080000000080402000100000000100000000100400000000000020000c0200008080002000080001020000000008000a000080000000180402000000800010080000020000000000000804000000004000000000010080004000000000010200c00000000000000100c0000008000000000040000008000001000000000000000200000000000000000000000000001000000000000000000000000200010000401008040000000000001000080001000000000000000000000080000000000000000000000000040000000000000000000000000000000000000000000080201008000000000000000000040000000000000 0x1000000000008000000000000000000000000000000000000000200000080400000000000000000200000000203000000001000080200000000000000000200000000000000000401000040000000080001000000002000000200000000000010040203010000001008080002000000000000040001008040600000000401010100401000000404000100004010000201000000a000180800010180400040100404020081004030080802000100000030000006020000400020000800000000004010000400000100002000080c00010000402020080004030080c0400008080201000000201008000201008000000008040000000040000000000000000040000000040201000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_130 : ¬ ∃ cv : Fin 130 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 130, cv j ≠ 0 → t + j.val < 2 * 130 - 1) →
      ∑ j : Fin 130, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 130 1
    0x200008040201000040200000040000008040001000000000008000201008040201008040201008000000000000001000000201000040201000040000008000200000040200008040000008000000008040000000040200000040200000040001008040200008000000000000000000000001000000200000000200000040001000000200000000201000000200000000201 0x201008040001008040001000040001008040200000040001008000000008000200008040200008000201000000000000000000000000001008000000008000201008040001000040200000040200008040201008040000000000000000000000000000000000000000000000201008040200000040000000000201000000001000000200000000001000000201008000001
    0x28180905824140b0601c100c0401c160804830140a06828160d0482c140a05828100905820140b0482c160905030140a0682c140a05028160a048300c0806820120c05830160b050301a0a05824140b04028160805834120c0602c180d048241c0a0482c140b06020180c05030180904834160a07030160e0502c160c06834120a07028140e060301c0b07038180d0802c160d06030180a06034140c0602c160d050241a0a0403014090582c180a0582c1607040301008050201009038201409038241006048240e080282010060381c0e05040140a08030140805040100a06028140806020140c040281808050281008040280c08030101004020200806020080c06030100c06010180c04020100c0401010080401008080401008040200000040200 0x80002020080c02030180804040100c08030181006030200408040201410050381c0e07038200e09030281407040280c0804020100a05028180706828180a06828140d06024180c0583c140e070301a130582c1a0f050341c0e0882c221007044280d0784c200e088402011070401e0f0785818110a040220e0804c26110885422100c0281e14098402814
    0x40200008040201000040201000040000000000001008000001008000200000040200008000200000000000008040000000040201000000001000040200008000001008000001008040000008040201008000000008000200000040001000040200000040200008000001000000200000040201000000001008000001008040201000040200008000000008040201008040200 0x8040200000000001008000200000040000000040001008000200008000200008000201000040201000000001000000201008000001000000201008000200000000001008040200000000000008000200008040000008000201000040000000000201008000001000000201008000001008040200008040201000040000008000201000000201008040001008000200
    0x28180d0502c180a0602c160c058241c0d05830180a06838140c06830160d0602c140905830160c06828180d058301c0b06834120c0582c180a050301a0b06034180d0602c160e068301a0b05834160b0602c1a0c04830180c07834120c078341c0d050301a0b0502c1a0b07024180f0683c200c0603c160e06830180e06038180d078341a110782c1e0d0783c1e0c070441a0e078341a0e058341c0a0603c140c0782c1a0e050301a0a05030160a0602c160d0502c180a05828140a07028100c0482818090402c140b05824100904820140804828120a050200e080481c1007030240c080401c10080301c0e060301c0c05038180c05028180c06028140c040281808040201008060200c0a040201006030180c0402018080402010080401008040000 0x10080004020100c02030200c06040180c0a020180c08020280c0a05028100e06030180e0504824080801820100802024100a0481c0c0a050201007048281a08050241009058281a0d03834180f0682c140d078341a0c05840200c06034220f098301a1008848200c0884c14100883822140784426110805020150a03c22120884c2c0e0b05428160b84c2e19
    0x80402010080404010080804020100404020080800030080804030100804000080400020100004000000000000100000000000002000000000000000000010000000030000000000000402000100400020100c04020101002000100002010000000000000400000000000000000000000180002040000000000000000000000000000080004030000002000000c0202020000201000000200000000200000000001000000000000000000000000000000000000008000000000000000000000000000000000008000001010040200010040002010000001000000000018000201000040000000000000000000000000000001000000000008040401010040402000000000008000001008000000008040000000000000008040000008040200000000000 0x10000000000000000000000400000000000000000400010100802020100402000080802000000000000080000010000002000000000000000000030000000000000002030100002020080c00010080404000000000000080c06000100c06010180400010000000000000000030300000000000400000080c00040000800000180400000000406000000808060101008000100806010000402010000406010000804000000004000000402000000000000000000000000400000180000030000000000000006020080c0202010000002010000000000000401000000000000000000008000201000040200000000000000000000000000201000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_131 : ¬ ∃ cv : Fin 131 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 131, cv j ≠ 0 → t + j.val < 2 * 131 - 1) →
      ∑ j : Fin 131, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 131 1
    0x8008000000000000100400800002004000008000020040100100200400001004000008000000000100000000800801004004000010040000000200400400801004004008020020080000200000400002002004010000000080080200000400801002004000010020000000000200000000004000000010020080000200000800802004008000020000000100000200801001000000000010000040080000000000802000008010020000080100200200000000 0x4010000040000080200000000802000000000020040000100100200000000002004000010000080000000200000800002000008010040000080100000800002002004000020000040000000000400802000008008000020080000100000400802002000008010040080100000200400000000000008010020080100200400001002004008008000000000100100400000000004000008010020080100000200800001000008010010040000100000200000000
    0xb01c0380600f01a03c0681001603c0680c01e0340500e01a0300700e0180340780b0220340780f01a028058100180380780e01a0340600e01c0380800c01a0380680c0200380700d01e0300700d01a0400680c0200380681001c0300780f01a03c0680c01a0340600f01a0380800e01c0300800e01e03c0680f01a0340800e0180380800e01e0440681102003c0780d01c03c0780d020040078100200380801201c0440700f0220400781201e0340901101e0480800e02203c070120260400881101e03c0780e0200440600e01c0300780f01a0380700d01a03c0680f01c03c0680c0160380700c01a0340680c01a0300680b01602c0580a01802c0500c0120280480c010024048080120200400901001c048090100200480701001c0300800e0140380800e0200380800e0200280700e01c038050080180280500a01402004008014028030060100100300600c0180300400c0200300600c010020020080080100000000000 0x100300200000000002014028020080140200300600c028080140140380300e0280380600e0180380c0140180480c00e030050090160400580f0160340681101c0440880c02605009815022040078150200540a0140300500a01702804c0c81602e0580c0130360600d015036054100160360640d8180380680e01e03605c0e81f03a0941081b03a07c0d81f03e0801302504c06c0f01704a0940f0230460741302503a0781282a04c09c0f02b04e09c16023
    0x4008010020000000080000200401000002000000000020080000200000000801004008000000040080000100000800802002004008010020080000100000800001004008000000000040000100400001001002004000000000080100000200801001004004010010040000080100400400801004004000020020000080000000000002004008008020000080000200200800800000004010010000040080000400000802004008000020000000100100000800802 0x20000000080200200400801000000008020040040000200000401001000004008020020000000100400801002002000008000020000080000200800801002008000020040000100100000800802004008000020020000080000400800800002008010000000080080100200800801004004000020000000080000400401001004000000020000040100200200000000004000008000040040100100400001001000004010000000000000200000800002
    0xf01e0400600c0220380700e0180440701101e0380700f02003c0781201c0380780d0200380800e01c03c0880d02003c0900e01e038060110200400701101c0380700d01e0480701001c0340800d02203c0801001e03c070100200380781001a0440781001e03c0880f0220380781301c03c0800f0220400700f0200440800f02003c0881002004007012024038088100240400780f01e050080110240440a8110200440901202604c080110260440881302404c0981101e044098110240400801101e03c078100260400781001e0480781101e03c0780e02003c0681201e03c0780e01e03c0680c0180400600d01a02c0780d01a0340580b01c0300580c01c0280600b0100300580b0160300580d0160280580c01002405008018024048090120200480800e01c0400601001c0280a00c0180380700e0200300600a01c0280500a01003004006018020040080100180300800c0180400400c010020040080100100200400800 0x8020040080080000100600c02007008014030020060140380801001c0180700a028038080060240580901802c0580d01c02c0500c0180440880c01e0240901002a03c0801001c048090100280480a00f02e0340b81102a0440c01602a0540b81b0360480d8160360740c01b0300800e01b02c0680f02203e08c0e01e03e0740a82103c0901082303c0840e0220420881202e044084108270560941381a05809c1582503e0a0178250580841382c0620ac1482e
    0x8020040080100200600400802002008018010000040000100400401800000000000010000000000100000800000006000000000000000000000000400000000010008000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000300000000000000000000020000000000000000000002000000000000000000000200400000000006000000000080000200000800000000004000000000020000280000000001000002000020020000000000400000000000000000000000000140000400000c000030000040180100200c0000000000401801000000000050000080180000600c0000700c01c0500600e00c048030060180280300000c000020060140100200601401002000010018030060040100200c0000200000a000008010060100100200000000800002004000040040080100100600000000004000008000020000000000000000000 0x4000000000000000000200400800000004004000000020000280300000c000000000000000000600001003004000000020020100100400801c0080800600c02006008004028090020240480900a014000020100000080600a00402807004010028010060040080000a00803800008004018000020000200600e01c0000000a0100200600c0000180000000c0080400000801005000008000020000240380200001001003000008000070080280000500000c0000000400c01000008004038080000040180000400000000002000030000020000000000000000000002000000000040040000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000001000000000000000000000000200400000000000010000000000000000000000001000000000020000080000100000000000
    (by decide) (by decide) (by rfl)

private lemma h_132 : ¬ ∃ cv : Fin 132 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 132, cv j ≠ 0 → t + j.val < 2 * 132 - 1) →
      ∑ j : Fin 132, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 132 1
    0x4004000010000000080000200001002000008010020000040000200200800802004000010000020080080200200400001004004008020000040080100000800802002008000000000000080000000801002000008008000020040080100200801000004004000000000000100100000801000004008010020040040000100200000000000008000020000080080000400001002000008000010040000080000200801002004000010020020080000200400401001 0x4000008020020080100200400401000000000000000040000000200400800801002004008000000040000100000000000002008000000000080000200000800002000000008020000080080200400801002004004010000040040080200000801000002000010000040000000100000001002002004008020000080080200400000001000000010010000000080100000000001004008000010020040100100200400001002004008000020040080000400400001
    0x480800e0200340900e0200400601101c0400800e02203c0781001e040080110200400800f0220400800f022034090100220400800f01c04c070100200400881002003c0701101c0400700c02403c0881101e044080100240440981101a0440681001e0380900e020048080130220440801202403c0881101a0440780f02203c0881002204008011024044080110280480981202004407811020048080120260480901202404c0a0130260540a01202804c088130220480901002a04809014022050098130260440a01201e04c0881302003c0801002203c0780f01a04c0800e02403c0801201a03c0780f01c0300700b01e0380580d0180340700b01a0300700a01a0380480d0140280580b0160300500b01802c0480a0160240500a0100300580a016024050070160240300a00e01c0400600e01c0380700e0200300800e0180380600c01c0300500a0140300500a010020050080140280300800c018040040080100200200400800 0x200600400801000004018020020140280400a0100300500801c020080100280400900e0240400801802c0880a02001c0480f01a0340780d0220400900d02404c0881401e04009815022054098110320440d8120360440b01502e0640c0160340600d8170340580d81d0320780c01d0340800c8180420701002504406c1081e03c0840d82303c09813823044084120250300b0108240560841381f04409c138290520b0180250540901303004c09c17827
    0x1000008008020000080080000400401001000000008020000000000000200000000004008008010000080080100200000002004004000010020080100000000000000004000008020000000100100400800802002008010000020080000100400401000004000008000000080000200400000002000004008020040040080200000801002004000010010020080000100000000001004008008020040040100100400800002000004000010000000000000400401002 0x4000020040080000000000000800000008010020000040000000000800801000004010020020080100200200000801004008010000000080100000400000002000000008020040080080100200800002000004010010040040080200000801001000000000010000000100000000800002002004010000020040000000000800001002008010020040080100200000000001002008010020040040000200000000802004004008010040000000200400800802
    0x4c0701201e0380601101a0380780e0200400700d024038080130180380900e0200380680f0200400780f01a0440880e01a0480700d02202c0781101c0440780f0220400700c0220400801101c0380880f01e040068110200340701101c0400900e01c04c0781002402c0901101a0340800d01e04c070100260400801101e0440980f02003c068110220380701101e0440a81202605007010024040090130200400980e02204c08812026040080140220500a011022058088110260400981301e0380900f0200480701002403c0801301e0400900f01e0400701101e0380700f01e0380980e01e03c0580e0200380680f0180380780c0200380600e01802c0680f0160340680b01c0340580c0180280680b01402c04808012028050090180240500c01202c04809010020040090120200400900e01c0480700e0180280600a0140280500a0100300500a0180200500800c0200300600c01001002008008020020040100100200400800 0x80100400c018020040100080400a0140300400a0080500400e01402806012014028070120200500400c0240580c014020038130160300600a0200480880701e0300881301602c0901101e0440980e02e04c07017022058080130200780a0140360580d01f02e0440c81703a06c0b0190420600b81b0280781382102e08c0b8220460701002503e08c1301b0480a41081b04a07015027048094170230500a40e0280580a01302904c0981702a0500bc1082f
    0x200000801002000010030060180280500a010018000040000100100400801002000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000c00000000000020000000000080000000000000000000000000000000180000000000001000000000000000000000000200002003000000020000000000180000000000001000000000000000000000000e00004007004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000040000000400000002000000000000040000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2000000010040080000000000000801000014028050040100300500a0100100000a0080300800a028040040060000180100400800005004008000010000040080200600803807004018000020000000200001400401004000008020010000080000000200000000002018000060000040080000600c0200700601800804000000000000000080180600e000038090000280600401002c048050180080200600e0280581201e02007004014038010090100080200800a02c0280e01001c0480100600c018090080140400000c0000080100000000000002018018060000180180001201004806000020008060080080400200401801801002004018060040180480400e0180380500a0280280600c01003002006014030070100240380901001c0300600e01002806008018028040080080100700c0180380500c010020040060080100300200400800
    (by decide) (by decide) (by rfl)

private lemma h_133 : ¬ ∃ cv : Fin 133 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 133, cv j ≠ 0 → t + j.val < 2 * 133 - 1) →
      ∑ j : Fin 133, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 133 2
    0x2002000008000000040000100000801000004008010000020000100100400401002000008000010040040100100200000802002004010000020040080000400401001004000000000000040000000400801000004004000010020040080100400800002002000000000000080080000400800002004008010020020000080100000000000004000010000040040000200000801000004000008020000040000100400801002000008010010040000100200200800800 0x2000004010010040080100200200800000000000000020000000100200400400801002004000000020000080000000000001004000000000040000100000400001000000004010000040040100200400801002002008000020020040100000400800001000008000020000000080000000801001002004010000040040100200000000800000008008000000040080000000000802004000008010020080080100200000801002004000010020040000200200000800
    0xd0240400701001a048070100200300880e0200400701101e03c0800f02004008810020040078110200400781101a048080110200400780e026038080100200440801001e0380880e0200380601201e0440880f0220400801202204c0880d0220340800f01c04807010024040098110220400901201e0440880d02203c0781101e04408011020040088120220400881402404c0901002203c0881002404009013024048090120260500981302a0500901402604409811024048080150240480a01102804c098130220500900f0260440981001e0400801101e03c0780d0260400701201e0400900d01e03c0780e0180380580f01c02c0680c01a0380580d0180380500d01c0240680a01402c0580b0180280580c0160240500b0120280500801802c0500b0120280380b0120180500700e0200300700e01c038070100180400700c01c0300600e0180280500a018028050080100280400a0140180400600c020020040080100100200400000 0x400c0080100200000803004004028050080140200600a010038040100200500801201c04808010030058110140400380901e0340680f01a0440801201a0480981102803c0801302a0440a8130220640881b02406c0881602a05c0c81802c0680c01b02e0680b01b03a0640f01803a068100190300840e02004a0880d82103c0781081b046078130270460881082404a060160210480ac1082703e088138270520a41603004a0a8120260600981382f
    0x1000000000008010020080080100000400802000004000020000040000100200800800000008008000040040000100200400802002004000010020080080100000800800002004008000000040000100200400001002000008020040040000200000001001004000000000020000000200000800000002004000000020000080100400400801000000010010020080000000400000800002004008020020040000100400800002002000008020020080000000200800001 0x2000010000040080100200400001000002004008000020000000200000400001000008010020020080080000000801001004000000000020000000000000800802000008010000020040000100000800002002008008010020000100200200000800002000008000040040000100200000001000008008010040080080200000001000002004000020020040100100000001000000000008020000040000100200000802000000000010020040100100000000801
    0xc01a0300680e01a0300680d0160340680c01803c0680c0180340700d01a0340600f01c0340600e01c0300680c01803c0700d0160340600e01e0380700d0160380580d0200340680b01a0300700d01a0340800e018030070100180340680c01a0400700c01c0340580e01c0340700f01a0340500f0200380680f0180340780d01c03c0680b01c0340780e0200340680f01c03c0700f01c0400700f01a0380881001a0400880e01e0380881001e0400780e0240440800f01e0400701101e03c0781001a0340780f01e03c0681001a03c0700d01a0400600b01e0300600e01c0300600f01a0280600d0180300600b01602c0600d01402c0500901402c0480b0140200480a014028048090120240500a0120200480800e020048080100200380701201c0380900c0200400501001c0280700e0140380900a0180380500c01c0280500c0100200600a010028040080180200400a0080180500600c0180200400c010020040040000100200400000 0x2004000000010040080280300400c010050080140180600a01c028050080200480800e00c0400801402006003016024070060220280680d0160300700e0220400600e02003c0801302203c0900b0280480a80f0260340a01302a0440b81402c0580681602e06c0c0180200600c81702e0680b81b0320400d81c02e0680b81603a07c0e81903a0580e01e0300800e81e03c0780b81d0420781082303e0841181d03409c0f8240380801282004c09812024
    0x1000000004000010020040080100200c0080300400401000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000040000080000000001800000000000000000000000000000000000000000000040000000000000200000000000000000000000000000000000000000008014000000000000000000000000000000000000000000040000000000000001000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000100000200002800000000010000000000000200000800800000000000000000000000000000c000000000000000100000000000000000000000000000000000000000000000000000000020000000000000000800000000000000040000000000000800002002000000000000040000000000000000000000000000000000000000000000000 0x400000002002004000010000000100200200c010000020140180000c0100200300a000010040060080180600201c02003000014000060000100000600200c00003004000008010040040000300200c0300200a008020000060000080600000c0100100a00c0200700a00c040030020100100700000001804002014040040080200000900a0140400301000001800000014010000000280180400a0000480500c02c0480800c0240480200800c040020120180400900c0180200401000c01004010008058020040140000600a0080000500001c0000100c0140000500200c008000040000000000400c0100100e00c008030060000300300602401000006000000060060140100100c000028040060140080200a014018040000000200000400c00001004008018010000080000200000000800000004008020000000180100200c00800002004010020020000080000000400000
    (by decide) (by decide) (by rfl)

private lemma h_134 : ¬ ∃ cv : Fin 134 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 134, cv j ≠ 0 → t + j.val < 2 * 134 - 1) →
      ∑ j : Fin 134, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p11 134 10
    0x200020004000800040003000200090009000700010002000500000004000400090003000200050007000a00080005000600020007000a00010006000a00070003000a0000000700010009000700060006000700080003000200050005000a0005000600030001000a000200090008000200010001000600080004000700030009000000040007000a000100030008000a000300010000000100030003000a00050005000300020001000000080003000a00090006000600040008000a000700010002000900030008000300070002000100020008000200050007000600010009000200080005000000060006000100090009000a000800050003000a000100040005000200070009 0x30004000a000400000001000200010002000500040005000a00070000000600000005000a00060004000400000006000700090000000800080004000000030006000300070000000800010006000900080001000200070006000500010001000200010002000600060009000000070000000200030002000100070009000200060003000900060009000000080003000400030001000100090000000a0006000a0004000600030007000000040006000a00030000000500020008000000070003000200070000000100030009000500000000000300080003000300090003000a00020009000100050005000600010002000a000100060008000a00080002000400090003000700050009
    0x12001300130014001600140014001400150014001400120014001500150012001700140013001500130013001500140017001500150015001600140014001700130014001600130013001700140015001500150016001600130014001600150016001700130015001500130014001300160016001400150013001900140015001300130015001600180017001600140014001600140016001700140015001500120014001700160016001300140019001800160016001700160016001700130014001300150017001500180016001900150015001500170019001a00160016001800160017001600180018001800160017001a00180015001a0018001900180019001a001700190019001c00180016001c0017001a001b0017001900190017001600170018001a00180016001700180016001700190016001500130015001700160016001500150014001100160015001400140013001300140013001300130012001100120012001200130011000f00110010000f001000110010000d000f001000120010000c000f000d000e000d000e000d000e000d000d000e000d000c000e000b000c000c000c000c000d000c000b000b000b000b000c000a000c000c000a0009000b000b0009000900080008000a0007000800080007000700090006000600080006000600070004000700060005000500050004000600050003000500040002000300020002000200010001000100010000 0x200040006000c000c00070005000d0014001400120009001000110015001c001c001b00180026001e002900240026002600260029002b002a00240036003d0033003d0042002b003e004b004f004a00510038005200490041005a0042005c005b007800450056005f006b006e006b004f0062005a0073007400760062006d007b006300760076007f00720083007b00920082006f0084006b00850099009200890075009c008b0094007a00880091009000a500ab0094009f009700be009000a6009700a700b000b000b400a4009500b200bb009c00a700be00c900c400b000ce00b600ae00b400b700c300b700c500b500af00de00cf00ee00cd
    0x4000200060007000800090009000900000004000700020007000000020003000800080006000400040006000800060009000a00000001000700080002000a00050006000100030003000800010006000400020004000100000006000800000004000200050000000100040009000700000006000800050005000900020006000600020000000400020006000300000009000000070002000200080008000100080001000a00060003000a0006000a0002000700060000000500030004000100050003000100090003000a000a0002000500020003000000040009000500070003000800050009000900090000000300010002000400000003000a00010009000500040003000a000100000000 0x20003000000050007000900070002000000080005000a0008000a0007000200030005000a000800080009000200060002000800060000000100040005000a00060006000a0009000900040005000700070009000a0006000900070000000700060009000900030008000a0007000a0005000700030003000800060002000200050000000400050001000000060000000a00010002000900010009000000000004000500090001000300040009000600070004000100070008000600060009000000050001000600010005000300050005000100030002000400060002000400040000000a000900020002000400030003000700010006000600070002000600030000000100000000
    0x1100130013001300150014001000120011001300110016000f0013001300140013001400140015001400120014001300150013001400130011001500120013001400120015001100120015001300150013001400130012001500140012001200130012001500120013001400130013001400120012001700150012001500120013001300130016001200150013001300140011001700150014001500100013001500140015001400140013001400140014001700120014001600120014001500140015001300140014001600160013001900150015001800150016001600130014001500170015001700150016001800160016001a001600180017001400170017001a0018001700170017001800180018001a00140016001500130016001500180012001600150014001600140014001500140012001300110013001100130012001400110011001300110011001300100012000f000f0012000d0011000e000f000f000e0011000f00110010000e000f0010000f000e000c000e000f000d000e000f000d000e000f000d000b000f000c000b000e0009000d000d000b000d000d000d000c000c000c000c000e0009000a000b0008000a00090009000700090009000800080008000900090007000800080006000800070005000600060006000700070005000600060004000500050002000400030002000300030002000300030002000200020001000100010001000000000000 0x400060008000d000f001100120016000b000a00160013001c0019001900150024002b00230027001d00220034002c002f00300027001f00370030002d00330046003e00480047003c00470049003e00560040003f004c004100470056006a003e0064004a00520059005c0051006e0056005c00680059004c00740076005a0075005e005a0072007a006600840064005d008500730072008000870061009400670073008f007600790096007e008d009f008000a0009300b4007300b60089008f00970091009d00bc0085009b00b4008500a000a9009f009700cd00b100bb00b700a8009f00c900a400bd00c3008e00ca00aa00b700a400da00cb00bc00ec
    0x2000200060007000a000d000d000d000b000700000000000800080007000000000004000e000b0004000300050000000000070000000b000000000000000000000002000e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000400020005000000070018001c001800120006001f00000012000000110006002100090008000000050013000a0004001c0000001a000300040000000000060000000000000006000b00000016000000110002000b0005001100090011001a000b000000130006000e000a00150014000b0000000d0009000000080000000000020004000200080008000a000b00090001000c0005000400050008000000000000 0x100010000000000000000000200000000000000000000000000030002000000000000000700060000000000020000000000040013000e0013000b0008000c0012000f00190026001a00280014001b0023002e00220040003f00340023001c0030004700330047003f0040003e00310049003900420035003300330034001e00400048004a003f003e003b003d003d001d003e0023003200260034002d00230015002900260032003b002300430025001e002b003d00260042001f0037004000500039003400330043002b0021001e002c0049002c0024003a0017002b00230040002f0033002900210034001b002d002a0034003f002100330037003a003c0032003a001700260021002d004e0034004d003b00270020002e00360026001b00200021001a003f0030004f001d002c0021001d003000200034001b002e002700140012001b003a001c0011002b0020001c000e00000006000500090010001400060000000000000003000000000000000000000000000000040000000500000000000000000000000300000000000000000000000d000000000000000d001000000007000300170000000000090000000200000000000000000000000000000000000000010000000000000000000000000000000100000000000100000004000400000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_135 : ¬ ∃ cv : Fin 135 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 135, cv j ≠ 0 → t + j.val < 2 * 135 - 1) →
      ∑ j : Fin 135, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 135 1
    0x800800004008000020040000000200000000000000004000020000000000200000800801002000010000040000080000400400800002004008020020040080000400001002000000008020040040000100200400002002004008020000000100000000800002004000000000000000100000200000800002008010020000040000200200000801002004010020040000000200000801002004004010000000000000000200000802004004000010000000100000200801001 0x400001004000000020020040100100400401002000004008020040040100100200000800002000010010020040080000200801002004000008020040000080000400401001004000000010020080000200400000002004008010020040040080200200400800002000008010000040100100400800800004004008010020080100200400401000004004008000040080080100400800000004004008000020000080000000400801000008008020000000000100400800001
    0xc01e0280700f01a03c0780e0160380680b01e0380780e01a0380700d01a03c0600f02203c0680e01c0300700b01c0380581001e0300780e0180380800f01a0400680f01e0380700f01803c0780c01e0380700e01c0300781001a0340780d0200480700e01c0300680f01603c0780c01c03c0700e0240300601201e0440880e01a03c0700f0180300800d01e0400900e0200400680f0240400881101e0380781001a044068110220380801201c0480980f022048080100260440801101c0400880e02203c0700f01c03c0781102003c0800c01e03c0801101a0380800f01a0400680c01a030060110200340780c01803c0680c0160300680d01a0280700b0120300580b01a0300480b01802c0600a00e024048080120280480a0120200480a01002004007012024050080100240380800e0200480700e0180380800c0180300700c0180380600a01802805008010030040060100180300600c0100300800801803004008010010040080100100200400800 0x1003002008020020040180180000c014010050080080380600c01c020020140180200900e0080500700c0240580602001c0700c0180180880c0140400580c01e044058130180400900f01c05c0701401e0480781402604c0b01102a060088140300540b01b02606c0c81602c05c0901c03e0440b81d02e0681101603606c0f81a03e0681001d0280841001a03e0840e01e05007c0d8250420a81381e04407c0f8220480801382604609811828
    0x400000000002004008020020040000100200800001000008000010000040080200200000002002000010010000040080100200800801000004008020020040000200200000801002000000010000040080100000400800002008010010000080000000400401000000000008000000080000200000000801000000008000020040100100200400000004004008020000000100000200000801002008008010000040100200000800800002008008020000000080200000400000 0x800004000010020040080100000400000801002000008000000080000100000400002004008008020020000000200400401000000000008000000000000200200800002004000008010000040000200000800802002004008000040080080000200000800002000010010000040080000000400002002004010020020080000000400000801000008008010040040000000400000000002008000010000040080000200800000000004008010040040000000200400000
    0xc0180300680c01a0380680c01a0340580d01a0300600f01a0300600d01c0340680d01803c0700d0180380700c01a0300600f01c0340580d0180380780e01c0340580e0160340800d01a02c0680c01c0340680d0200380600c01c0400600d01a0300681001c0300700d0160380700d01c03c0680d01403c0800e01a03c0600d01e0340700f01a02c0700d01e0380800d01a03c0700f01c03c0701001c03c0680e022040068100220380780e0220400781001e0380901102003c0781001c0440780f01e0400680d01e03c0780f01a0400680f01c0340681001802c0780c0180380700c01803c0680a0180340600c01802c0580b0180340500b0140240500b01202c050080120280500a0120240480901402804808012020038080120200400800e01c0480700e024030080100140400700a01c0380500e0240280600e0140300700a014030040080180280400a01002006008010028020060140180300600801003004008010010000040080100000000000 0x8010000000040100200a00c01003004014020050060180280700a01402008012020038030100200500801800c0580901c0180880a01a0340580c01c038088100180380800f02004c0880f02402c0a01202a03c0980d02804c0a81102e0500b01601a0580b81b0300600801803205c0b81a02e06c0c8100360700b81a02e0580e81f03a0640e8160380780c02003a0780f01e02e0741081e04208c0f8210460740d02703e0900e02004a08013026
    0x8000000040000000000000000000000000000000000000200400c01804002018010040080100000400600000001000000020010020000300100c00c0480100e00c038040100080080100401002000004008020020020080200100c004020020060080300300a020018070060140480400801803004016014030080060000280400801c000020040180400600a01c030050140180480300a014038050140140300200000c0480501200406007008014048070160280500801201c0380500a028010050140180300b00801c04009006010030020100140500000a0100080600600c038060140100300d000000030090060100280700c000018040020100280400c0080100a0060080000200a0100300600a00c018000000100180800c01003803000008020030060040080500e008018020000000180400a0000180100200002802002000000000060040000000400c01003002004010010000080080200000401002000000000000000040000000000000000 0x801000004010010060040180100200000800000000000000000000000000000001000000008008000000080000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000080000000000000000000000000000000000000000000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000020060000000000000000000000000000000000000000000000000000000004000000000000000000000400000000000008000000000000100000000000000000000000000000000000400000000000000010010000000000000200000000
    (by decide) (by decide) (by rfl)

private lemma h_136 : ¬ ∃ cv : Fin 136 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 136, cv j ≠ 0 → t + j.val < 2 * 136 - 1) →
      ∑ j : Fin 136, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 136 2
    0x400400801004004000010020080080100400400002004008008010000080000000000400001000004000000040040000000000400001000008008020040080080200200401001004008010020020000080200000000001004004000010000080100000400401000004000010000000080100000200800001004000010020020000100000000400000002004010010040000100200000001002000000008020000080080000200000800000008008020000040080000400800801 0x400400802000000010020020000100200400801001002000008000020000080200200400800004008000010040000080000000800800004008008000040080080200000000800000000008020040040080100400400001004008010000040040080100400000002000008008000040040000200000000802000008008010020040000000400800800002004000000020000000200200800001000004008010020040000000200400001002000008010020080100200400401001
    0x3c0681001a0300800d01e0440780f01e0480601101c0380880e01c0400700f026038068110220340700f01a0480780e0220300801201a03c0801001a0400700d02203c0881101a0440901101e03c0780d0220380701101e0400880e020044070120220480681102202c0800f01c0440601002203c080110220380901201804c0800f0240440781101e0440900f0200400a00e0240400781302004c098100240480801002203c0701502203c0a0110280500881102c04c088140260400a013020050078120260440800f02403c0901101e04c0700f0220400780f01c0380700f0180400800d01c03c0681101e03c0900f01e0380800d01e03c0500f01a0300780d01a03c0600a01802c0480d0140200680b0120300480901a0240480a0160200500900e02c04807014020050090100200400800c01c0400500e01c0300600a01c0380500e0180300600a0180280500800c030030080140180400600c0180300600801802004010010020040040080100200400000 0x1001002004010010000040080400800c0200400600c0280500a01c0280900a0140280b0100240480800e02c048070120200480c0100240600c020034060070200280780d01c03c0901102804c0881002c0480981202605c0d01102c0480a8170340540d8150320540c0110320640b81e0320740d01c0340700f01803a0900f81e0440800f02503e0801002603a094118200480880e0280400881182c0400a01281f04e094128250420981582a0460b41202a0560b81282d
    0x200400401001000000000010000040080000000800801004004008020020080000100200400802000008008010040080080200200800801000004010010020000080000400400000002000000020040040100000000400802004000010020040080080200000401001002004008000040080000200400400801004008010020040080000000200401001004004008000020080100200200800000002008000010020000080200200000002002008000010000040080200000800802 0x801000008008020000000000100000000000002000000010000040100000000400801000000008020000080080100400400001002004000010020000080000200400000000004010000000080100000000000001000000010000040080000200000000001000008010000020040100200400800800000008000020040000080000000000001000008008000020080100100000400001002004000010000080000100000401002002000008010000040000000000800002
    0x440880e01e0400901001c040080130220440800f02204c088120220440881101e04c0881302204407811022040088110200480901402404c0880f0220440881202203c08812026048080130200400901002204809010022044080120220440a011026048090100220440781102404c0881302404409814028050090100220440881302404c088110240440981302804c0981302204c0a0130240400a01502a0500a01202204c0b012026058098130280500c01702c04c0901502a0580981502604809813028050098140280500a01402a04c0981402604c08012026048080110240480801201e0400881102403c0901001c0400800e01a0400780d01c03c0701001c0380700f0200380700d01a03c0680e01c02c0700e0160300680c0160340500a0180240580b01802c0480a0160280480a01401c0480900e0200300801001c0380800e0180300600a01c0300400a010020050080100200400800c0200300600c0100300400c010020040080100200200400800 0x801001004004000000000040100500800c0180300200c0280300c01c0280600801c030070120200380a01201c048080140280500c0180380780f0220300700d02202c0980d01e044098120260480b01103203c0a01202a0500b8140280600b81802a0600b81c03606c0d0190320780e01d03208c0e01d03e07c0f81f0420740f02504208c1082904608811822048094120270480a41502904e098148290580b41702e062094138270500c41582c0500ac1883605c0c01882e
    0x400801003004004008010000040100300200c030030060100180100600c020030080140380501201c048080100200480400c01c0300601401c0580a01002c06006016010040060080080300501602804009014024050090160380580a01c0340580c01e0240600f00e0340780901c0340580f012030030080160340600c01e0380800a0160480800f02403c060130220400781101a0480580d020048068140220400500c02204c0500801a02c0780d0140380a812024038080100200280600a0180240880b0220400a0160220380980b0160400980701e024090080120200680d01e0400480a01a0100400a014024040040100100500b00e0240400500602c040000120200500e00a0180180a00e020060090120240480700801803809002010000060000180300600c0100080400602c0300c00600c020020080100180500a01401002006010000030020100100400600401002006008008010040040100300200401802006004018020080100180200200000800 0x4000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_137 : ¬ ∃ cv : Fin 137 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 137, cv j ≠ 0 → t + j.val < 2 * 137 - 1) →
      ∑ j : Fin 137, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 137 2
    0x200200400802002000008010040040080200200001002004004008000040000000000200000800002000000020020000000000200000800004004010020040040100100200800802004008010010000040100000000000802002000008000040080000200200800002000008000000040080000100400000802000008010010000080000000200000001002008008020000080100000000801000000004010000040040000100000400000004004010000020040000200400400800 0x200200401000000008010010000080100200400800801000004000010000040100100200400002004000008020000040000000400400002004004000020040040100000000400000000004010020020040080200200000802004008000020020040080200000001000004004000020020000100000000401000004004008010020000000200400400001002000000010000000100100400000800002004008010020000000100200000801000004008010040080100200200800800
    0xf01e0340800d0180400680f02203c0780f0240300880e01c0440700e0200380781301c0340881101a0380780d02403c070110180400900d01e0400800d0200380681101e0440880d0220480880f01e03c0681101c0380880f0200440701002203809011024034088110160400780e0220300801101e0400881101c0480900c0260400781202203c0880f022048078100200500701202003c0981002604c080120240400801101e0380a81101e05008814028044088160260440a0130200500981002803c090130220400781201e0480880f0260380781102003c0780e01c0380780c0200400680e01e0340880f01e0480780f01c0400680f01e0280780d01803c0680d01e0300500c0160240680a010034058090180240480d0120240500b010028048070160240380a010028048080100200400600e0200280700e0180300500e01c0280700c0180300500c014028040060180180400a00c0200300600c0180300400c01002008008010020020040080100200000000 0x400400803006008008030040080100200c0140180600c0140200600a01c0380501201802806016024048090140200580900e0280400a0180280500e01c0480700e0100440601001e040088140240500a013020058090140280500b81b0220600a01503206c0b81b02e0640b81802206c0d81703e06c0e81b03c0680f0200320741301f03c08c1001e04c08011021050074138250400901201e050080118250580881482504009c1302504a08c1382d054090170240580b417826
    0x100200000001001004004008010040000080100200800801000000000020040080080100200801001004008008020020080100100400800801002004010000040000080100400401002004008008010040080080200200401000004000010000040000080000000000001000004010020040080080200400000800002008008010000000100100200000802004008010020020080080000400001000004000010000000000000100200000001004008010020020080000000200000001 0x400801002004004008020020000000200400801002002000010000040080080200400801000004000010010020040100200200801001000008010010040000080000200000800002008008020020000080100400400801004004010020020040000100400000802004004008010000000100100400400802004008000000020080000000400801000000008000010000080080200400800802002004010010000040080000400001002002004010010040080100200200400801
    0xf0220440901002004c0801202203c098120260380801002804c0881002204c0901301e04408811024044090130260480801002204809010024048090120200500901502004809012026050088100200440901202604c0a0130200480901202603c0901202404809813024048088100280440a0140220500881402404c09013026048088120280440a011028050090130280500b0160260500a0130260480881402804c0a01202c0580b8140280540b0160280540a8170280540a81502a0580b01102c04c0b8140280500a0140280500a81402a054080140220480901102004809012028048090130260380900f01e0440700f0200380680e01c0340880f01c03c0780f01e0300580d01a02c0600c0160340600901402c0400a0100200580a0120280600901802c0480a0160240480800e0200480600e020038080100180400900a01c038060100180280500c0100280500600c0280200800c010030060080180400400c0180200600c008020020000000000000000000 0x2004000010040020080180200600c0080400e00c0180400a0140300500801c040070120200400d014028048080120480680d0120340601001a0340881101e04c0800d02e0500981602a0480d8140320740b0120300600d01f0320680d81b0320780c81b0420740d01d0340781182503c0801202104e0840f02503e084118240400a8110290420a01082a04a098140300520a8148290580b81302a05a09c1a0260560a01482c05a0c01582e0640c4180320580bc1782e0660c81702f
    0x100200000000000000004000000000040100000000000800000000000000000000000000000001002000000000040000040100200c00801004008000020030080000000000801000002004000010000000000180200a00c0380500c0080280000a004018000000000080000000000000000004000000000000080000000002007000000020040020000000100600802002000000018000000000000000c000000000000000000000000c0000100000000000000000000000000000000000000000000000000000000000000000000001000000000000000030000000080000000000000006000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000801000000000000000000000000000000000 0x200200000002000000000000020000000200600c018030040040080400600800000002008008000000000000000000000000000000000000000000100100000000000000004000040040000000000000000000000000000000000000000200000000003006014008000000000000400200c0000700200000000002004000000000000000000000000000002014000020060040100000000c02002002008040030040000280000400c0280200202804005010008008060040080400100c028008030060140200600e000028030100080080000e0080000100400803005000008000040020080400100a0180400800c0240600800002001805006004030050020140100000401c0280200e0040400c0100140580701402000806010008000070000100300200a0100300400e0080300300800c0200200600802802004004008020020140200400a014018030060140180500600c018020040040000100000000000002004010020040080080100200000000
    (by decide) (by decide) (by rfl)

private lemma h_138 : ¬ ∃ cv : Fin 138 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 138, cv j ≠ 0 → t + j.val < 2 * 138 - 1) →
      ∑ j : Fin 138, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 138 2
    0x100400800802004000008020020080100200000000000000008008000000040100000000801000004004008010000040080000400800001004008010010020000100100200800802004008010000040040080100400000800004004010020040080080000000801001004004008000040000000100000401002002008010000040080080000000000000002004008000020080080000000400000004000000020000040080000000400001002004000020020080100100400800802 0x100000000400001000000010020020040080200400400002000004010010040040100000000800001000004008010000000080000400800000000008000000020000080000000401000000004000010020080100200400001000004004000010020040000100200800800002000008020020080000200400800800002000010020000040100100200801002002004008000000000100100000800002002004000010020080000200400400002000004000020040080100100400800002
    0x400780f02003c0701001c03c0881101e0400900e0200480681001e0380801001e04c08010020044070120240340781101e0480800e01e0400881202003c0801201a0440800e02a04c088130220380801201e0440900f022038078120200400900f02004c0881002604c0781102403c0881001c04407810026048080110240440a01302404c088100280440881202003c0881002204808811028048088160260400a8150200440a00f020048080130280480a8140260540a81102c0540901502c04c0a814024050090110260480701202404009011022050088100260480781102403c0881001e03c0780e022040078120200400901102203c0780d01c03c0680f01c0340700e01c0340680d01802c0580b01802c0580b0120300600a01602404808014024040090100240400701601c0400900e0200400800c01c030040100180180700a0100300500a0180280400c0180100500a008030040060140200400800c0180300600c02003006010018030060080100200200400800 0x8020040080200400200c020010060100200500c0140180400800c0280700e0280480601201c0200b01802c06007014030040080180240600d02002c0701001e03c0700c02a0480801802c0480981701c0500b81602a0540a81a03405c0c81a02c0700e01503606c0c81e030064100220340840f81a03a0a40c82304209011022046098100210460981202804e07c11029052094120290560941202803a0881602c0500b8130260520a0140280540a01702c04c0b816027
    0x80000000200000000000000008020000080080200400801001004004000000040080000000400000001002008008010040000100100200800800004008000010000080100200000000802004004010020000000000200000401001004008010020000000100200200800801002000000000040040080100000400000002004010000000040100000000400801002008008010020040080200200400002002000000000040040080100400400801004004010020040080000000200401002 0x100200401000004008000000040080080200400800800004000008000000000000100200400801000008000020000080000200000401001002004010000000080080100400801001002000000010000080080000000000800002000000010020000100000200400000002004000010020080080100400400000004008008020040040000100400400801000004008000040080000100400801002002008000000040000100000400800800000008000020040080100100200800802
    0x340800f01a03c0681101c0380780c01e0440980f0220440701202203c0900f02003c0781101e03c080110200400781101e0500900f0240400901001c03c078100240400800f024040080100220480881301e0400800f01c0440981202003c08010022048088120260400781102203c0881202203c080140200480800f026040088100220500780f0240480901102204008813022044090110260440881101e0540a0130200480a01102404c0901402604c0981202a05009813028050090140280440a01402204c098150260500901202c0480901202604808011022048088110220380801301e038098100220440780f01e0400801001e0380700d01c0400700f0180300680e01c0340780c01802c0600c01a0340600b0140300600a01402c0480b01402c048090120240400901402004808010020048080100200380701001c0480700c0200380801001c0300700c014038070080140280400a0100280600a010020050080100200300800c018030040040080100200400800 0x400000003000000008000000040100000a01401005008010018060060080400500c0100280900e0180400801001c0500901602c0580901e01c0601101a0300780c01603c0580d02403c09010020064098130200580b0120220500a81b0340640b01303206c0c0150340780d81b0320680e01903605c0f81e03c0840d01c0440700d01e0480981281f0460701081f0420741182b0420881282204a09c140210480a81302c0400981482804609812031052084150300660b015829
    0x40000000100000000000000000000000000000000000000000000000000000010000000000300000c0080000600c0080000600c0000000000000000000000000000060000000000200000000000000000000000000000000000000000000000010000000000000200800001801000000000000000000000000000000000000000000000000000000000000c0000000000c000000000000100000401000003002014000000000000000000600400001008010000090080000080400400000000000000000000000180000000a0100380300e0140480000201c01802000000000000000000180000200400801000000000000000000000000000000000000004000000060100000300a0100100700e030020030080080000000c01401003002004018040080080100200000801000002000018060000000000000200c00804008010030040080140180200800c000010020000180000000c000030060040200000600c0100300600800800000000000000000000000000000000000 0x200401003004008018030020100200300e014028030060100080000000400000000000000000000000000300000001001002000018020040100180600000c0280300001802804010014020050100140100500e014010000060100000200c00c008000000000000000e0040100400a00c00002004008038010060040400400c010020060020000180c01400002805000008000070000000080000000002802002018028030000000200000000000800000004000000000080100400400003003000000000000000000000000000000005000000000000060040100600600800005000000000000080040380100401c0000500600c04803000000020000000000180000000000000000000000000000000000100000000000000000000000000000000000000000001000004000000000000100100000000000000000000000000000000000000000800000000000020000000080000000000000000000000000000000000000000c000020040040100100000400000
    (by decide) (by decide) (by rfl)

private lemma h_139 : ¬ ∃ cv : Fin 139 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 139, cv j ≠ 0 → t + j.val < 2 * 139 - 1) →
      ∑ j : Fin 139, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 139 1
    0x40200008040200008000000000040001008040200000040201000040201008040000000000001000000201000000200000000001000000001000040000008000201008040201008040200008040000008040201008040200008000001000000200008040000000000201000040001008000001008040201000000001008000200000040000008000201000000001000040000000000001008040001 0x40200008040200008000000008040000000000201008040000008000200008040001008040000008040201000040001000000001000000000000040001008000201008000000008000201000000201008040000000000200000000200000040201008000200000040200008000000000040201008000201008040000008000201000000200008000200000000200008000001008000200000000201
    0xd05030160b06830160c058281a0d0602c180b06030140d068341a0e060381a0e06030160c060301a0b0502c1a0b06834180d07834160d058301a0a05830140e06038180d0702c180c07038160c078301a0c0582c1c0d07038180c06830160d060401e0c058381c0d06028180d058341e0c068401a0d070281e0e0603c1c0d070341a0e078301c0f0783c1a0f0783c1a0e078381c0f078341e0f080401a0e078301c0e07040200d0683c180e070341a0d058341e0d060401a0c05828140c0502c1a0a04030160b06828160b0502c160a0582c160b05824180c05828140b0502c1409048280e090482410080482010090381c0c06038140e06038180e070281c0a04038140a07018180c050281408050281006050100c0a020180c04030180c0403010080602008080202008080201008040202008040000 0x2010000804010080802000080004020100c06040100c08010180c0a05020180c06018140405038140807030180e070201810070501c0c0905810100604024120a05828120a05824180c0482c1a0c06034140a080281e0d06840240a068381c100803c1c10080481a0c078501a110884c2216088402c100a8541c150984824130885832140a05826190c8442c19080502e110a0542e15
    0x8040200008040200008000200000040000000040201000040001000040000008040200008000200000000200008000000008000001008040001000000000008040000000000001008040200000000200000040200000040200008040201000040001008040000000000001000000001000040001008000000000040200008040200008040001008040000008000200008040200000000001008040001 0x8000001000000001000000201000040201008040000008040200008040001000040201000040201000040201000040200000000001000000201008000000000000001008000201008040201000040200000000201000040000008040201008040001000040000008000000008000000008040200000040000000000000000000000008040201008040200008040201008000200000000201
    0xa048301a0c0582c120d0502c180b0602c16090682c140b0682c1a0b058341a0c0782c160e05828180c05830160a058301c0d0582c1e0e05034160b06830120c06034160b06030180b0702c160e06030180a07034180b0682c140c0682c1c0c058341a0d06834180f0582c180c050341c0b068301a0d068301e0c0682c180d08030140d070301a1006844180c0603c1a10068341c0d078401c0e0983c1c0d07034200a060381a0c06034160f0702c180c05034180b06030140d05824180c06024140b05828120b05824160905024160a0582c1209050241009048280e0805028120a048201208038241007040201009040200e070382410060381c0c07030140c05030100c06030180807028180c05028100806028140a05028100804028100604018080602010080402010080201008040202008040000 0x402010080804010080802010080408020080806030180c0803020100804010140a070202006060281408060101c0e070381c0e050601810070581c16060302012090582c0c0d0502c0e0b03838120d04824160b06828200a060281c0c078281a0f078341a0e06050180f0583c1a1106844241007840240d0b040200e080402a0d0904428100984c20180b0402413098582a110a8502a14
    0x2010080402020100402020080402030000000020000002000080402010000002000100000010000002020000000000000000000000002000000000000000000000000004000000002020000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000080802020000000000000000000000000000000c0000000000400000000000000000000000000000000000000000000000000000000000000000010040000010040000008000000000000000000000000000000000000000000000000001000000000000000000000000400010040400018000802008040000000000002008040000000000002008040201000040000010080001008040001008000000000000000000000000000000000000000000000000000 0x40000008000000008040001010040003010000001000000001008040000008000000010000000010000001008080601000040000018180603000100002008000603018140c04018080e030200408040080804030080c04030080802030000002000000000000100402030200c0a000380800010100000010180c00030201004080280c0802028000804010080601000040a04010100600000080001000000402000000004000080601000080401008000004010080c01000000004010100400010080201000080001000000000000000000000040000000000001000080000000000000000000000000000000000000200000000000000000000000000000008040400000000201000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_140 : ¬ ∃ cv : Fin 140 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 140, cv j ≠ 0 → t + j.val < 2 * 140 - 1) →
      ∑ j : Fin 140, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 140 1
    0x8040001008040001000000000008000201008040000008040200008040201008000000000000200000040200000040000000000200000000200008000001000040201008040201008040001008000001008040201008040001000000200000040001008000000000040200008000201000000201008040200000000201000040000008000001000040200000000200008000000000000201008000200 0x8040001008040001000000001008000000000040201008000001000040001008000201008000001008040200008000200000000200000000000008000201000040201000000001000040200000040201008000000000040000000040000008040201000040000008040001000000000008040201000040201008000001000040200000040001000040000000040001000000201000040000000040200
    0x2c1a0a0602c160d0602c180b050341a0c05830160c060281a0d068341c0c070341c0c0602c180c06034160a05834160d068301a0f0682c1a0b06034140b060281c0c070301a0e05830180e0702c180f06034180b058381a0e07030180d0602c1a0c0803c180b070381a0c050301a0b0683c180d080341a0e0503c1c0c078381a0e068341c0f060381e0f078341e0f078341c0f070381e0f0683c1e10080341c0f060381c0e080401a0d078301c0e068341a0b0683c1a0c08034180b05028180a0583414080602c160d0502c160a0582c140b0582c160b04830180b05028160a0582812090501c1209048201009040201207038180c070281c0c070301c0e05038140807028140e03030180a05028100a050200c0a020181404030180806030180806020100c0401010040401010040201008040401008000000 0x201000040202008040402008040601008080203010080804028080805010100805028100c060380c0a030301c0a05038180c07040100c0804028100604830080903824140a05830160a05030140c06028180e068341c0b05044140f070342013050381e0e080401e0f08840260d06840280d0904828120b8442016088582a0f0a84c2612098482c1a0a8502c130d06424160c8402817090542c17
    0x1008000201000000201008040000008040001000000000008040001008040200000000001000040001000040200000000201000000200008000201000040001000000201008040000000000200008000000000000201000000201000040201008000001000040000000000001000040201000000200008040201008040000000040201008040201000000200000040000008000000000000200000040201 0x40201008040000008000200008000200008040000000040001000040201000040201000000200000000001008000201008040001000000200000000200008000201008000201008040000008040001000000000000040000008000201008000000000000000008040201008000001000040200000040201000040000008000201000000201000040001008040201000040200008040200000040001
    0x28120b048301a0b0603c180a0502c120f060201a0c05834120a0702c1e0c068301c0c048341a0a08028160d04830180a0583c160c06834180f050281e0a0602c160d0702c160d060341c0d05838160d0602c160f058241a0a07038180b07030160d060341c0c05838160b06830160c068341c0d0703c1809070341c11058341e0c050341a0c08034180f0703c220d0683c180d0703c1c110602c220f070441a0d080341c0f068301e0d05838140d060281a0e06838160b06834160a0602c160d05030180a0582812090682c140a04828180804830120a05024140b038241008040280e060502012090301c16060382410090401c0e090301c1005038240a08038180e06020140e050301c0a06038100a06028180a030281406040200c0804010100601018080201010040201008040201008040201008040200 0x402000080402010080c0601008080402010080404010040a030001008040300c0605028180a06018140a05038180807048180a05028201405050200c0a0482414070482c1a0905024100a068201a0a06834160805830160e06028180b07048180c070401a0e0682c220e07044180d07840201107838221607058200f08848261608848281208040240e0e04c26150a8442c130a85028150a858241b
    0x8040000008000000008000001008040201000000000000040000000000200008000000000000000008040202000080000008040000000000200000040400008040002000000400000000000000000000000000200000000003008000000000000000000000000000040000000000000000000200000000000008000200000080401000040000000080000000000400000000000000000000000000400000000000000000400000000000000000001000000000000000000000000000000080000000040003000000000000000000000000000000000000000000000000000000000000000000000000000040401000000001000040000008040000008040001000000000000000000000000000010000000000040001000000000000000000000000000000000000000000000000000000000000000000040000 0x2000000400000000000000080004000000002010000000000000804020000000000000000000000002000000000010100000000080000000000000000100000000081000010180c04000080800020101404000000c0803000100400010080400008000000000040a010280400020100c0203000080000010000000008000201018000c030180400010180c06050100806000100c00010080404030100000010200806000100804000180808030180404010000c06030180004020080004000100004060080808040080800030180804030000804050100c08040180806010100406010080000000080402000000004020000000000000000000080c0201018000201008000600000080000010000000000040201000000201000000201008080401008000200008040000000000200000000000
    (by decide) (by decide) (by rfl)

private lemma h_141 : ¬ ∃ cv : Fin 141 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 141, cv j ≠ 0 → t + j.val < 2 * 141 - 1) →
      ∑ j : Fin 141, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 141 1
    0x8040001000040000008040001000000001000040001008040200008040200008000001000000201008040000008040201000040000008040000008040200008000201008040000000040000000000200000000201000040000000000001000040201008040000008000200008000200000040200008040001008000001008000200000040000008000000000000201000000000000040200008000001 0x1000000001008000201008000000000000200000040000008040200008000001008000201008000000000000200000040001008000201000000201008040201000000200008000000000040200000040001008000000008000000000040200008000001008040001008000000008000000000040201008040201008040201000000001008040000008000001000000000000000201000000200008040201
    0xa05828160b06024160e0582c180b05028180a06028180a05830180a06034180c06830180b0582c120c05838160b04030180c0702c180d0602c160d05834160b06824180d06034180d0602c180c050301c0c0602c160c05838160b06034160b060281a0d0702c160d05834180d06030180c068301c0c06030160d07030180e078341a0e06034160e06040180c060301c0e078301e0c0783c1c0c0703c1a0e0783c1c0f060301c100683c1a0c068341a0e068301a0c07038180e0682c160b05028160a06024180c0582c140c0602812090402c1208048280e090502412080402012080401c0e060401c0c080301c1005038200e060301c0a08030140e070381c0e06030140805030100c05018140c040281406030280c06050100806020180c0601010080203010040401008080601008080001010040201000000000 0x402000100402010000c04000200802020080804010181006040180c0803018180805028140803030180c05038140e070381412060401c100406020160704030140a04028180c05828140a05830160d048381e0c0602c1c0b0702c1e0d060302012060481211090441a0f0784c22110603c1e130883424120c048280f0884c2c120985024140984022120a0542e160985820140a05026150a85c2c13
    0x200000000000008000001000040001008040000008040001008000000008040001008000201008040001008040000000000001000040001008040201000040200000000201008000201008000200000000001008000200008000000008000200008040200000040000000040001000000200000040000008040200000040201008040000008000000000000000008040201000000000000040001000000201 0x40001008000000008040200000040201000000201000040200008040000000000200008040201008040000000040200000040001000040200008040000008000201008040001000000201000000000008000000008000001008000000000040201000040001008040001008000201000040001008040200000040000008000201000000000008000200000040000008000000000040200008000001
    0xa0502c140c0502c180a05824120b0582c180c0582c180c06030140d0482c1c0b0482c160c0602c1a0c070341a0a05030140b05828160d06034180a06034140c060301a0d06030160c0602c160c0502c1a0e060281a0c06830180e0602c160c05034160c06034180c06830180c0682c180c06834180b068301a0b060381a0e068301a0c068341a0d060381c0d0603c1c0e0602c1a0e070301e0d0783c200f080301a0d060341a0f07038181007834180e07830180c06830180d06030160c06834160f0502814090582c140a05024160b05828180804828120a0482012080382814080402410080401810060201c0e080401c0c07040180e050281c0c05040180a05030100a060281408040281408050201008040281408040200c08040100c04010180804030100804020100c0401008040202008040201000040200 0x10000002000000400010100004010080c0201018080402020100202010100800028180205028100a050202008050381c0a03038140e070382010050501c0e090501c160a04028120c05830100c058241e0d05028180d07820180c07830200c0783c260c070341a110603c220e068541c100703c2612078481c12088402810090542219090542011098581e160805c2e13098442014098582e120c0543214
    0x2000000000000000000000000000000000000000080000000000000000000000000000000000100000000000000000000000000000000000000400000080000000000002000000000000080004000000000000000000000000000000100400010000002000000800000000000000000000000000000000100000000000000000000002010000400020080000000000000000000000000081000010000400000000400020080000000080000000080004000201000030000400010100406050200006010180000000000408000080000060000008000000402010100002000000c00010000004020000802000000402000000400030200404010000804000000000000100402000080002010080800000000404020200c0002010000602000040000010000201000000001010040200000000200008000001000040200 0x400000000004000000002010000000010000002020080404000080004020000402000100002020000402010180806040000004030000404000080c0002008080a020000800020100804000000806000080402020000000000000c00000200004010000402020280404030080002020000400040200400050280000000080002000001008030100002020000800020000002000080004000080004000000c0403000040800000000001000000600000000400000000000000040000000040201008000001000000000008040000000000000000040000000000000010000000010000002000000000000000200000000000000000000000000201000000000000040000000000201000000000000000000000000000008000200000000000008000000000000000008000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_142 : ¬ ∃ cv : Fin 142 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 142, cv j ≠ 0 → t + j.val < 2 * 142 - 1) →
      ∑ j : Fin 142, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 142 1
    0x201008000200000000000008040201008040200000040200000040001000000000008000001008000200000040001008040201008040000000040200008000201000040000000000201000000200000040001008040000000000000008000000000000001008040001000000000000040200008000001000040001000040000008000000000000001000000000008000001000000000008000000000000001 0x200000040200008040201008040200000000201008000200008000201008040201000040001008040201008000000008040001000000201000000001000000200008040200008040001008040201008000201008000001008000001000040001000040000008040200008040000008000201008000200000000001008000200008000000008000001008000000000040000008040200000000201000040201
    0x28100d04820120705028100a0482812090482814090482c120a06020140a05028100a0502c160904018160b03828180a0582812080602c10090402818070502c120c06028140b04824140906030120a04824160a0502c180a060280e0b0481c140a0502c180a05028160a05024160c04030140b0682c12090602c120c060281a080582c160d0582c180c05028180a05038120b060301a0b068341c0c0502c140e07024180c05030160b05838140b06024180b0402c120806028100b05020100a03824160704820100b0402814090382012060482408070381812060381c0c07028180a070300c0e05020180a040201c08050300c0805010140a030281004040300c0806010100a020200c04040180c0604010080602018100203008040402008040401000080202008000401008040201000000001008000000000000000 0x402010080802000080402020100c06020180802020180c08050280c06020180c0204030100c060101c0804028180c08030200c08038140c0a0402c100a05014140503820140c0582c160c0602c0e08060381c0b0603c180c058201c0d068381e0b06820180c0703c1e1008044180c068381e140703c20100a03822120883c220f06840281107040221108840261208850260f080481a0f090442a11
    0x40000000000001000000200008000201008000001008000201000000001008000201000040201008000201008000000000000200008000201008040200008040000000040201000040201000040000000000201000040001000000001000040001008040000008000000008000200000040000008000001008040000008040201008000001000000000000000001008040200000000000008000200000040200 0x8000201000000001008040000008040200000040200008040001008000000000040001008040201008000000008040000008000200008040001008000001000040201008000200000040200000000001000000001000000201000000000008040200008000201008000201000040200008000201008040000008000001000040200000000001000040000008000001000000000008040001000000200
    0x28140a05828180a05830140b04824160b05830180b05830180c060281a090583816090582c180c05834180e06834140a06028160b0502c1a0c06830140c06828180c060341a0c0602c180c0582c180a058341c0c05034180d060301c0c0582c180a0682c180c06830180d06030180d05830180d06830160d06034160c070341c0d06034180d068341a0c070381a0c078381c0c058341c0e0603c1a0f078401e10060341a0c068341e0e07030200f068301c0f06030180d060301a0c0602c180d0682c1e0a05028120b05828140a0482c160b050301009050241409040241007050281008048201008030200c040381c1008038180e080301c0a05038180a08030140a06020140c05028100805028100a04020100805028100804018100802018080203010080602010080402018080201008040401008040200008040000 0x80000010000002000080800020080406010080c0402010100801010080804000140c010281408050281010040281c0e050181c0a070381c1008028280e07048280e0b0502014090602c18080602c120f06828140c0683c100c0603c18100603c1e13060381a0d088301e11070342a0e080381e130903c240e090442014080482a110c8482a100884c2c0f0b0402e170984c22100a04c2c17090602a19
    0x80000000000000000000400000000000000000002000000002000000000000000802010080c02010000806010080c08040180802010080400000080402030180004020100c00020180802020080802030280c04030180806000100c0a03028080c08010100a030300c0604028080c030380404030300004020001404040101c0207018040c050201c0e06040080004018140e05030140606028080805030100607028180a05038140608008140a06038140008020100805028180e05010180a04020101205028180e01020000a04020180e03028080605020100603028100803020180403020180603010140401010140602008080c020100806010180c02040180006010080c00010180404040080404010180802030080c0402008080602000040402008000201000040402010040001008040200008040200008040000 0x40001000000000000000000008000000000000000000000000008000000000000000008000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_143 : ¬ ∃ cv : Fin 143 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 143, cv j ≠ 0 → t + j.val < 2 * 143 - 1) →
      ∑ j : Fin 143, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 143 2
    0x4010000000080000200000001002004000010020040000080200000801002000004010020040000100100000001002002008008020000040000000200800000000004000010020080080100000801000002000010010040080000100000400001002000008020040080100000400000801000000000000040080100000400800801004008008010020080000000000400001002000010010040040000200400401002002000008010000000000100200800800000004010010040080080000000800801 0x8008000040040000200000800000002004000010020040080200200801001004008008020020080000200200400800004000008000000000100100200000001004004010020000080080200000000000004000010010020080080000000001000002000000010000000000100200800002000004008020000000100100400400800000004010010020080000000200400800004004008000000040000100400000801004000000020040080000200000001001004004000010040000000000000401001
    0x100200380801001c03c078100200400800e0200380881001a0400880e0200480881101e0440801201e0480900f0260440681001e048090100260400801102604007012026038088110200440781101e0440881102404409012020050090100220380880e01e0480901001a04c0a01102404c08013022048080100240400880f0220440801202404008813024048098140260480801202203c0901102204c080110240500a0120280480a8150240500901202604c09012026044098140260540a81202c0540b0170260500981302804c0a81302404809814024048088110220440981202404c0880f0220380880f01a0400700f0180400700f0200340681001c0400700d01e0380680b01c0300680e01a0340700a01a03c0580e01802c0500d018030060090160300500c0180240500a014024050090140240480a0180240480a00e0240480801001c0380700e0180380700a01c0300600e01c0300600c0140300600a0140200400601002003006008018030080100100200400c018020040080080100200400000 0x8030040000180400400c0200200c0180180800c01c040050120180200b0140100380e0180200480b01601c0380c01c0340581001a0280800d01c0240781101e02c0680f01e04c0881001a0480a01202c03c0a81802205c0b0170260680d0160320540b8120300800f81903407c0d81d03605c0c81704006c1181b04608c0f01b03a0941102004008c1301d0460881082304208c1102104c0941402a0420941582505809c1483004c0b01102804a0ac148300520c8150310560a41502805a0a41982a
    0x4008010020000080080200200801000004008000020040040080200000401002002004008000040080000000400401000004000000000020040100100000401001002008010010040080080200200000002004008008000040080080100000000000002000000000040040000100000801002002000010010040000000100200800801004000008020040000100000000400800000004008010000000100100200801001000008008020000000080100400401001002008008020040080080000400400001 0x10000040000000200801001000000008000000000080100400400001002008000020040000080100200801000004008008020020080080000200000000000004010000000000100200400800800000008000020020040000100200400000000004010020020000100000400801001002008010000040000080200000800000004004008000040080080200200801000004008008020040040100200000800800000000010020000080000200400000801002000008000000040080100000800801
    0xd01a04c080100240380701202a0400881001e0500801002204808814020034098110220480881102805008014024040090120220480901102004407815020048098110280500981102604c09014020040098120260500980f028048088150280480881202404809011026048098130200480981302004c0901202c048088130260440a01502004c0901102804c0a01402604c0b0130260580901102a050088130280440b01402405c0a01502c04c0901702c0480a0140240580a81302e0580b81902e0540c01702c0540a81302c0500901502804c0a8140220500901202404c09010024040090100200480700f0260440780e0200340800f01c0440801001e040080110220380700e01c03c0680d01802c0580f01802c0680b01a0280600b0180280480c012028060090160280500b01602c0500c01002805809014028040080140200480900e0200480700e0200380600e0180300600e01c0300600a01c0300600e0140300500a0180200500800c0280400801002003006010010030060040080100200000000 0x8020040080100200500e0140380700801c0480800e028058050120240280a0120280600a0160280500b01402c0680f0140400780b0140400900b02803c0501302a0400a81001c04c0c01402e0540d0150320580c0180280700e01903a0680b01b03805c0c01c0280940f01b0360740c01e0420780f02303c09c1081e04208010022046088128250420a0128210500900e02c054084128250500a81282605009c1803105c0881802e0520a81502205a0b81583805409c188320620d01582d0560dc17837
    0x100200400c0100300800c0280300600c018060020100300500a0140180700e01c03007012024040060100180380a00601c0380600200c0300100a008028000060040200700e01404007008018040050040180300200c00c0480600e0140280900c0180280800600c0280400800c0300500a0180000200401800800000000010010000000100000000c0000000400c00804000000028000000000000000a0000000000000000000000000000000000000000000000000002000010000000000000300a0000000000000800c00000000008000000000000000000c0000000000000001000000000000000000000000000000000000000000000000000080080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000018000000000000000000400000000000020000020040080200401000803008008018010060040080200200801000000004000000000000000000000000000 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000200200400000002000000010020000080100000000000000008000010000100100200002401803012014030050000080100300c02002803004010030000000000100700c0080000000600401001000000020060080000380300c014028010000140180800c0000000600e02c0180700e014058060140200300600a01400801000000000040020000100800801c0500a00c0100380d014018040060160240700400800c0200a00c0180180500a0200380200c014040040040100100100600c0080300600c028010060000180300a0180000300800c0100100600001001002004000000000000000000000000000000000000000000000000000000000000002000000000000040000000000400000
    (by decide) (by decide) (by rfl)

private lemma h_144 : ¬ ∃ cv : Fin 144 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 144, cv j ≠ 0 → t + j.val < 2 * 144 - 1) →
      ∑ j : Fin 144, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 144 1
    0x8040200008000000000000201008040201008000001008000001000040000000000200000040200008000001000040201008040201000000001008000200008040001000000000008040000008000001000040201000000000000000200000000000000040201000040000000000001008000200000040001000040001000000200000000000000040000000000200000040000000000200000000000000040000 0x8000001008000201008040201008000000008040200008000200008040201008040001000040201008040200000000201000040000008040000000040000008000201008000201000040201008040200008040200000040200000040001000040001000000201008000201000000200008040200008000000000040200008000200000000200000040200000000001000000201008000000008040001008040000
    0x2c120a0403412080481c140a04028120a04824120a05024120b04828180805028140a04028140b0582410060582c0e0a06028160a04820180b04024100a0601c140b04830180a0502c120905024180c04828120905828140b06028180a0382c120705028140b06028140a05828140905830100c0502c1a0b04824180b04830180a06820160b05834160b06030140a06028140e0482c180c0682c1a0d07030140b050381c0906030140c0582c160e0502c18090602c100b04820180a0402c1408040280e090581c12080402c100a050240e080481812090201c0e06048180e070301c0a060281c0c03038140806028100807020140c030201404050280c0a04010100c030201804040280808030101006030181004020180806040080c0201010080201010040002008080200010040201008040000000040200000000000000000000 0x1010080202010040202008040603018100805020080804010080804028180a030180c0803010180e05038180608028180e080402810090302010070382c120c0502c1606050140e0906034160c060301a0c040281c0f0702c180f060341808070341a0e080341e09068341c0f078402213068341c0e080541e10088442a0f0884c240f0883c1a100a8481c100884824100a04c22140984022120683c2411
    0x1000000201008040200008000200000000001008000000008000200000000201008040001000040201000040000000040001000040001000000201008040001008000200008000001008040200000000200008000000008000000000040001008040201000000201008040201008000001000040000008040200000040200008000200008040000000000001000040201000000001000000200000000001008000001 0x8000200008000000008040001008000200000000001008040001008040200000000200000000001008000201008040201008000000000040201000040201000000000000040000000040201008040201008040001000040001000040200008040200000000000000000001000000001000040001000000201008040201000000000008040000008000200000000000008040001000040201008040201
    0x30140a0482c1a0e05030180d06028180b06830160d060301a0b05834160d058281a0d06030180d06034160c078301c0a050341a0b0582c160c07830181005838180a070381a0e06030180c0602c1c0b06830160f07030160c0583c1a0d068341a0b050281c0c06034180c078401c0d068301a0d068381a0b058341a0f070301c0f07038180e0703c1a0e068341e0e06030220d080341a0f070341c0e07840220f070402010068341c0e070341c0c0703c180e07034180e0603c1a0c0602c180d07030180d06830140a06034180904830160d0502c18090482c160b06024120905024140a03828140a0482012090301810080401c1006050200e080381c1206040200c08038180c09038180c05030180805028100a04028140a030201406030200806030100c06020100c0403010080602000080401008040201008000201000000000 0x2010000406020101004020180c06020080c06030200804040100c08020080c0c05028180804030181004028180e06048180808038200c06028201209038200c0c0502c140d030381209068241a0d05830180c05030180b078201a0c078201e0d07838200d08040260f0703426120a0482010090481c110904c28110885426140784c20190b05428130b0581c150985c2e160a0542a160b04c30140b05c2c19
    0x80000010080002010080404020180804020100400000080404020080400020000400030081008030180c0a020180806020080c0401010000001028080a000100400000000008040201408030101004020200c0403018180204008100005008080200008040402010100e07020180a03018180e03048080a050381c0c07020200606008140806028240e03028180a070101c0c050301c0607030140c08028100e060600408030300c0a05030180801030040803038140e05020180e040301c0806010140c060200c0a010080002070100c0404028080205030100e03028140a010280c0a040201408030181806000100806000080c0805008080a030200c06050280802030100802020200c0402000000400010040400000040200000040400008040601000000201008040201000000002008000000008000000008040000000000000 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_145 : ¬ ∃ cv : Fin 145 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 145, cv j ≠ 0 → t + j.val < 2 * 145 - 1) →
      ∑ j : Fin 145, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p7 145 6
    0xa00000010000000200000028000000c001800000060000000c00200000008001000200030006001000180060000000c0018001000400000010003000a000400000010008001400100030006000c0008006000400040030001000a00040018005000200080010006000400080000001000c00000018005000600080028001000c000400300040002000c00080030000001000000040000001800300020002000c00180020004001800100040002000c0028000000200180000004000200100028002000c00180008005000a000c0028002000200000020005000600080000005000000100028003000000100020004000200040030000000600000030002000a00000010002000200140030000 0x3000c001800280020002000c0018002000a001400300000000000c0010006000400180000005000800000028005000400140000002000400140000004000a000c0018000000c00140028006000200000008004000a00140010006000200040000000000c000c00280020000000c0020002000400140008001000600100030006000600040018000000c000400080060000000000280000008001000080000002000000000050006001800300050008001400000060004000000180020006001800080050008000c00100000004000800300040004000400080060004000000100030008000c0020002000a00180008002000600140030005000400080000002000c00040020001000a00100030000
    0x13002200480088013001c004c00900120022004400980130020004800880120024005000900120024004800a00120022004c00b00120028004800900130028004c0098013002a005000980100030004000a80140022004c0088013002a004400a0015002400500088016002a005000a00120028004800a00140024004800a80120028004800b00160026005400880130028005c00980120028005800980110024004c00a8013002a004c00880140028005400a0014002c005000a00140028005000a80150024004800a0014002a004800b0014002c005800b80170024005400a80170026005400b00130028005400b0015002c005000b8017002c006400a0016002e005c00a80160030006000b0015002c005c00b00180032005000b80160032005c0098017002e005800a00170028006000a80140028005400a00140026004400a80130028004800a80120028004400900130024004c009801100200054009801100200040009001200220040008800f002000480088010001e00400070010001e003c008800e001c0038006800e001e003c006800b001e0030007000d00180038005000d001a0030006000c00160030005800e00140030005000a0016002400580090012002c00480080014002400580080010002000400090010001c0030005000c001c0038005000a001c0020005000a001400300040006001000200030008000c0010002000600080020002000200080008001000200040000000 0x28000000400140030002000e0018003800d00140034007000e00160044009000d00320038008001b0016006400d000e003e006400a80180022004800b0015002e006c011801a0030007800e8020002e00ac00c002b004c00a00138021005e00c000f002d005600cc013002e006a00b001a8028004e00d001d802e009800c001a803c007a010001900480072013c01a004000ac00c4028804f0088011c01e804f00980118026005200a6010402c004500aa012c02b005f0098016402b805c008e015c030806c00a20180034006c00ce01ac02f806000b801f8030006000d20190042005f00e601bc034007500f0018c03a806d00f001bc03d806d010201b403a807e00ee01f80398087
    0x28004000600080008002000400100018002000800080010001000a00100008000000400080028006000200000030006000c00140010006000800080000002000c00100008002000c00140010001000800140018003000200100000003000c00000010003000c000c0000003000400040010006000a001400000020002000800280010008001000280010008000000200050006000000000030002000800280060004001800100020008000800280030008000c0018002000c000c0008004000200100020004000c00140030000000a00080000001000c00040030004000a000c0010000000200100010005000200040008001000400100010005000000000010000000000080010002000800100028003 0x400000020002000c001800180060004000c0020006000600100010006000800180018005000000040020002000400080020004000a000000000000002000c0010001000800080020000000c000800080030002001000100060008001000200040008001400000060000000400180000008001000300060002000400300010000000800300030006000000000040006000000280030004001400100050008001400080050002001800000050002001000180060008001400300020000000c0010001000600100010001000400040018001000a00180010003000c00100010004000200100030003000c00100008003000a001000300060002000c0008002000200040010006000c00140008003
    0x150024004000a00120028004c00a00120026004c00900140028004800b00130026005800980120026004400980150024005000a00140028005800b0014002e005000900140026005800b00140026005400a0013002c004c00980160028004c00a0014002c005800980160028005800b00170024004800b8014002600580098014002e004c00a8014002c005400b80150028005800a00140028005000a80160026005000b00140028005800a0013002e005800b00190028004c00a0016002e005800a8016002c004c00a0017002e005400b00150028005c00c00170030005800b0019002a005800c80170028005c00980140036006000c80180032005c00c8017002c006800c0017002e006400d0019002c005c00d00180030006400b00160038005400b8017002c005400b0014002c006000b8019002c005400a00190028004c00a8015002a004c0098014002c004800980140024004400900110024005000880110024003c008801200200040008801000200044008800f0022003c0070010001a0040007800e001c0040007000e00200038006000d00180030008000c001a0034006000c001a002c006000c00160028006000b00180030005000b00160024005000a001200200040009001000240048008001200180038007000e001c0030006000c001400300050008001000200030008001400180040006000800180030004000c0010001000400080010002000400080010001000200040008000 0xa0010001800700140024003800c00140024008800e0018002c00800120018004400b80100020004c008000e0034006c00780190048008c00f801a002e0070012801e003e008c012002a003a00940170026005200b00130029005600c40128020005e00e00198029004c010801c002d006a00e4019803a0082011801a003c0080010c022803e009e010c02180420082011c028804e008e015c023804500b4011c024805700be0158027005400ae017002f805500aa0174035807300b80130039805d00ce01bc02e806500dc018c035807500d801b003c006b00d001ec037807300dc020003a008800d401ac043806d00ec01e4039006e010e0220042808c00ec01bc03a8071010c023403f8087
    0x18006001200240048004000e0014004000a0018003400500040000001c001000a0004000000100060002001c0010006000a0010001800300140014006800100180044006000b001c002800d0013001e002c00d801b002800540098014001e00280040015002600640040004001a00480080008000a00600090010000e002800d0009002800280078010001c0014004000e001a00680050007001400640000009000a004800c80020002003c007001d002c00380038012001a000000d00040034004800000150018003000f0005001c002c00200000022002800d801c000a0020005000b001200540000015003400280040000002a00880068000001c00000038000000c000400600000002004400000040020000000000080000004c0000012000000000000000000000140000009000000240040004001c00000030000000000000038000000c000000480000002000000000000000000000080000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000012000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000040004000400000000006000c0000000 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000280000000000000000000000000000000020000000000000000000000000000000000000000300000000000000000020000000000000090000002000000050000000000000000000000000000000000003400a0000001200000098000000000300018000000800000020000000800000000000000000140000001000a00380000009000000300000001000000240060003001e002400000140002001000c000a002e0038005000800260040004800800000010003000d0014003400180140016002000480080000001c000000b0012001c0068007000000040060003001a0044006000b001e00080080001001400240048001000e000800000010012001400400100014003c0000001000c00080018007001c0028009800900160008001000900200018005800d00060030003000600100020004800b000400080028001000000000018004001000040018000000000000010000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_146 : ¬ ∃ cv : Fin 146 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 146, cv j ≠ 0 → t + j.val < 2 * 146 - 1) →
      ∑ j : Fin 146, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 146 1
    0x8040200000000201000000001008040000008040201008000201000040000008040200000000201008000001000000000000000201000000200008040001008000201008000001000000000000000200000040001008000000000040200000000000008000001000000000008040001000040000000040201008040201000040201000040001000000201000000000000000201008040200000000201008000201 0x200000040201000000000000040201000040001000040000008000001008000001000040201008000001008000200000000001000000201008000001008000201000040201008040001000000201000000201008000001008040200008000200008040201008040000008040000008000000008000001008040200008040200008000001008000000008040001008000200008040201000040000008040201000000001
    0x2c120c05828140b040381a0b05028140d05820140b0503816090402c180c0602c1a0f05034140a07030180c0682c160c060241a0b06034180d060281a0b06030160b05834140c070281c0d06030180d07834180a05830140c058341c0c06034140c070301a0d05834180906034160d06824180d058341e0a058381a0c060301c0e068301a0b06838140d06830220e058341c0d070381c0f0702c180d060401c0d078381a0f080381a10068341e0d07038180e07030180e060301c0c07038160b06030180b0682c140804830160b04824140a0382c16090503016080502414090382c12080582012090381c1208030201007048200e080381810070381c0c08038200c07030180c070381c0e08030180e070301c0c06038180c060301c0c05028180a05020140a040101008030180c06030100c06020100c0602018080402008040401008040200 0x8040201010080402008080603010080403028100604028100a05018100a050301c0a03028140e07020140e080401404070302012060181c16070301c0e08068300e0a048241e0b04828140b05820160a030441c0b0482c1a0d08824100c068441c09058381e11078201a1007040180d068481a110702c201108848220e0885026150a04428150903c26100a06020140803828140985c2e120a05c2412
    0x40000008040201008000200008000000000040200000000200008000000008040201000040001008040001000000001000040001000040000008040201000040200008000200000040201008000000008000200000000200000000001000040201008040000008040201008040200000040001000000201008000001008000200008000201000000000000040001008040000000040000008000000000040200000040000 0x200008000200000000201000040200008000000000040201000040201008000000008000000000040200008040201008040200000000001008040001008040000000000001000000001008040201008040201000040001000040001008000201008000000000000000000040000000040001000040000008040201008040000000000201000000200008000000000000201000040001008040201008040000
    0x2c1a0c05028120b06838140c06034180a0602c1a0c05834180c0682c160d05834160a06834180c06034180d058301e0c07028140d0682c160b058301e0c06040160e060281c0e06838180c06030180b0702c1a0c0583c1c0c05830160f068341a0d0682c140a07030180d060301e10070341a0c068341a0e0682c160d0683c1c0c0703c1c0e060381c0f068381a0d07838180c08834200d0683c1c0d070381e100883c1c10080401a0d070381c0d070301c0f060381c0d06038180f06830180b060341c0c060341a0c05028180d06024120c05834140b06024120b0582c1809048241409050280e0a050281208048240c06040201007040181408038200e07048181008030200e06030240e06030140c06020140a04028100a050280c08050180c08020180c04030180804030100c0402018080002010040201008040200008040000000000000 0x400000100802020200806040180806030180c04030180c0a020181004030280c0404030180a07028140c07040100a070381c1207020240e080381c0c0904828100803830160b050380e0f050241a0907034180c06030160c0602c1e09068342009080381e0e0883822110a0401e0d0984c28130804026130784424140a84424150a0502014080642c150a0502c170785826170b85c28150b0582c130c0542e17
    0x80000010080402010080402010080002010080400010080402000080002000000000000000000010100002000180406000000000010000000000000404000080800030080c00010100804000080806010100000000100802000000006030100404010200c06020080806030180c08060101002000101804040000c0c09010180a050301c0a05018141004010100a020200c08020201008040100c00070300c0404038180a02008000a030000804050200000020180804000080008040100800020280c0a04018100c030100406020280406010001000010100404030101000000180806020280c06020180c04000200c0200000080601000000401000040202010080600008080203008000601000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x20000000000000000000000400010000000010180002000080006000000000000000002000000008000000000000000000000000004000000000020000400000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100004000000000000000000010000000000000000000000000020000000010000000000000000000000000000000000000000000000000000000000000000100002020180802020080c04030100c0002010080000000000000008040000000000402010080601008040202010040201008000000
    (by decide) (by decide) (by rfl)

private lemma h_147 : ¬ ∃ cv : Fin 147 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 147, cv j ≠ 0 → t + j.val < 2 * 147 - 1) →
      ∑ j : Fin 147, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 147 1
    0x1008040000000040200000000201008000001008040201000040200008000001008040000000040201000000200000000000000040200000040001008000201000040201000000200000000000000040000008000201000000000008040000000000001000000200000000001008000200008000000008040201008040200008040200008000200000040200000000000000040201008040000000040201000040200 0x40000008040200000000000008040200008000200008000001000000201000000200008040201000000201000040000000000200000040201000000201000040200008040201008000200000040200000040201000000201008040001000040001008040201008000001008000001000000001000000201008040001008040001000000201000000001008000201000040001008040200008000001008040200000000200
    0x905824180b05028160807034160a050281a0b04028160a0702c120805830180c058341e0a06828140e06030180d0582c180c04834160c068301a0c05034160c0602c160b06828180e050381a0c060301a0f06830140b06028180b06838180c06828180e060341a0b06830120c0682c1a0d048301a0b0683c140b07034180c060381c0d06034160d070281a0d060441c0b068381a0e070381e0e058301a0c080381a0f070341e1007034200d0683c1a0e070301c0e060301c0c06038180e0702c160c06030160d0582810090602c16090482814070582c120a0602c100a04828120705824100b040241207038241006040200e090401c1007030200e07038181007040180e06030180e070381c10060301c0e06038180c07030180c06038180a05030140a040281408020201006030180c06020180c04020180c0403010080401008080201008040000 0x80402000000404020080804030180804030200c0603020140a04020180805030100a05028181006020140a08038100a07040200c03038181209038100e0c04018100804834180805024120f05824160a05830100c05818220e05828180d06844120806834220f0482c1c0f09040100e0803c200c06838260e0903c18110884826120704828140a85024150a8481e130805032110a8441e140a04c3018098503013
    0x8000001000000001000040200000000001000000000008000200008000200008000200000040001008000001008000201008000200008000200008040000000000000008040201000040200000000001000040200000000001008000200008000001008000001000040200008040000000040201000000201000040000008000200000000001000040001008000000008000000008000200008040200008040201000000201 0x200000000200000040000000000001008000000000040000000040201000040200000040200008000001000040201008040200008040201008000200000000000008040201008040201000000000008040000000040201000040000000000001008000000008040000008040000000000000000000201000040201000000001000000001008040200008000000008000200008000001008040201000000000008000001
    0xd04828160b05028140b0702c1409058281a0b04830140b06028140b0502c140c04830140b07030160c058281e09068281a0c05024120c050341c0a05840160c06030160d068241a0a06830160b0682c1a0d05838160b05834180c05828160e0502c1a0a0502c180d0782c1a0c058301a0d06034180a0682c1a0b0682c180e06840160b06830160f0602c1a0c06030180d070301c0c068341e0c0603c180d068381a10068341c0d060381a0e080341c0e060381e0b060301a0d0702c1a0d070301a0c06834180b06030180c05024160e0502c160a06028160a05824120905828140904828120c0502412080402012070402c0e080481c18070301c0e080401c0c080401c0e08030240e060381c1006030140a07030140e05030140a05028140604028100a04018100a040181006040200806040180c0602018100602018080402010080401000040200 0x400000080002000080804010080c00010280402030100c02030180c0402018080605010100a02030100404028140808028180c03030280a050481810070381410070401c0e0805014140803028120a0383c0e0c05824100c0402c140b06038180c0682c180905038200f05044140f07034101606844220f0803c1c0f0903c2612080382c0a098382410090501e15088502811060501c140b84828130984c28140b8503215
    0x2000000400000000400000000002010080400000000002000100000010100000000000004000000400010000400020000000000000000000000000000000800000000400000000000020000000000000004000000000020100000000000404000000002040000002030100c0403018040201010000403020100601018080a050100c0803010080805030000203010080600020140a030200c08000200408040000c0003008140600018040804020080801008080402008040402020040a02010080804020100002020080604010100202000040602000200804008080603018080608020140403020080402030140601028180802018180801000080c040300c02040080406020180c0400008000001018000400008000201008000200008000000010080000000000201008080202000000002008080201008000001008000001008040000000000000 0x10000000000000402000000000010100000000080002000080000000080000010080400000080802000180002010100000000000c06000100c0001018040000008040000000000205008000000010000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000080001000000000000040000000080400000000000000000000000000000000000000000000000000000200000000000000000001000000000
    (by decide) (by decide) (by rfl)

private lemma h_148 : ¬ ∃ cv : Fin 148 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 148, cv j ≠ 0 → t + j.val < 2 * 148 - 1) →
      ∑ j : Fin 148, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 148 1
    0x8000201000040001008040000000040001008000200008000201000000001000000000000000001000000000008040001008000200000000000000000200008040001000040200000000000000000001008000201008040000008000201008040001008000200000000000008040200008000000008000200000040000008000001000000200008000201000000200008000000000000200008000200000040200008000001 0x8040201000000000000040001000000200000040201008040201000000200000000001000040201008040000008000201008000000000040200008040201008000201008040201000000001008000200000040001000000201000000201008040201008000000000040200000040201000000201000040201000000001000040200000040000008040000000040001000040000008000200000040001000000200008040201
    0x2c140905820160904824160a05024140a0702c140904828140a05024140a04028160b058241809060341a0905820160a0482c140a05824140c05834120c0582c160a05824140a05028160b06028160c05030140c0582c160b05034120b0482418090502c160c05034160b06028180b05030140a06024180c05830140c0602c180d05830180b06034160b04830160b06828180c050301a0c07834180c060341c0d0582c160d060301c0e05834160e080301a0b05828160b0582016090482c160b06024120b04828140805828140904828140905024140904824120a0482810080482414090482410080401c12070382010070482012090401c1208038200c06048180a08030140c06028180c05030140a060300c0c040201408030300c08040201408020201006040200808040100c0802018080402018040402008080601010080201010040201000000000 0x10000402000100004030100804030180c0803020100205018100c03028080a06010100805018080e04010100805028140805020180c060301c0c070301414060381410050382410080402812080482012090302c0c0b0701c160c048301a0a088281a0b068301810050341c0e06838140f050301812078401e0c088341a0e07028220f0884026120804c1e14070442411080501c110804826100a84c24140804c2810
    0x1008000200008040201008040000000000000008000000000000000008000001000040201000000200008040001008040200008040201008000001000000001008000200000040200008000000000000201008040200008000001008040201000040200008000200008000001000040001000000201008040001000000200000000000008040001000040000008040201008000001008000000008040201000040200000000201 0x200008000000008040000008040000000000200000040001008000200008000000000040000008000000008040000000000001000040201008040001000040201008040201008000201000040201000000201008000200000000001000040201000040200008040000008040001000000001000040200000040000008040200000000001000000200000000200008000200000040000008000000008040201008000001
    0x2c1c0d06030160e0502c1a0d05038180e06030180a07838180d05838160c058281a0d06828180f060441a0c0682c1e0c068381a0b06034180c070301a10068381e0d078301a0c060441e0f058301e0b07030180f07838140f078341a0d060301c0c0682c1c10060301c0e060401c0d0883c1c0c0683c1a0e070341e0d080341c10068381c0d0703c1e0e0683c1a0d07030200c088381c120703c1a1109038220f0684420100703c220e0703c221008840180c080341a0e0583c180e06834200f070281c100703c1e0d068381a0c07038180e0582c1e0e06030120b06824160c060281c0904834120905024120a0582412090482c140805828120a040201409038201207040240c070401c0e07038180e06030200c07030100e07030100a06028140805028100a04020180a050201008040281006040180c04030180806020100c0402008040200000040200 0x2010000400020100406030180806030181406040200806030180c04040180406030200808050100c06060201414040381c0808030201009050241008040240e0b04014120a03828140a03028140a060301a090602c0e0d05040200b0802c1a10070301a10070441e0d08048200e07830220f0804424130904c20130904426130984c26120785c2a140805026190c04c28120a05824120b860281d0a04834160d0542c1d
    0x80402010080002010080802010000000000000400010100000010080004000100000020000402010080004030100c04050100806020200c0604020080402010080a040201408050100c08020180400020080c0802010080402018000c04028100404018180805040100804020080c02030140606020200805040040803018080a06028180a05030100805040101007020180e04020080a080181008070481412070301c0a00030140206018140c05028100a09020141202028140a05018180e02020180a04028180c09030140c05020100a050181406050301804030200402020181406010180802050180c0804008000403018080600018100405008180602010000804008080402018100003018000602010140403000040a000100c0401008000402008040400018000401008080001018040601008080001008000200008040001000000000000040200 0x40000008000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000040000000000000000000000000000000000000000000000200000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_149 : ¬ ∃ cv : Fin 149 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 149, cv j ≠ 0 → t + j.val < 2 * 149 - 1) →
      ∑ j : Fin 149, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 149 1
    0x8040000000040000000040000008000201008040001000040200008000201000040201000000000008040000000040001008000201008000001000040000000000000008000200008000000000000000008000001000000000008000000008040001008040200008000000008000000000000200008000001008000201000000200008000000000000200008000200008000001008040001008000201008000201000000001 0x1008040000008000000000040200008000000008040001008000201008040200008000200008000201000000001008000201000000001008000200000000200000000000000000001008000000000000201008000001008040000000040200008000000000040200000000000000000201000040201008000000000040200000000200008000000008000200008000000000000201000000000000000200008000200000040201
    0xa0581c160c04828160906024140c05024160a0302c140806824140b05820160a048281c0706024120e0502c1a0a0582c160906034100d04824180c0502c160c06828140d0602c180a0483c180a06828100d0582c140c05034120907834160d05824180b0482c160a05028120d060301e0b05834180a05834140c058201e0b05034160c05838140d060241e0c0583c160b06830120d068201a0e05030180c08030181006830220d058341c0b06830140f070341a0c0703c1a0b06830140d058281c0b0502c140a0602c120904020180904830120805824120b048201409030241007048200e0a0381816080402012050401c0a09038181007030200e07040140c09038141008030200e06048180c06030140e050281c0804038100a06030100c06028140805020100a040180c0a040181008040181008030200c06030180c0603010080402008040201000000000 0x2010000402010000004020000408020080c06040100c0802018100c03020200605030100c04028180a07028180c06038100e07020240e06030201206048181207038280c07058241208060201009030241a09040280e0b050241809060301607058401a0c068241e0d0583c200c0803c160e078341e0b0604c1e0a0884c16100803420100704c160c0b0481c13080442813058442a0f0a83c20150885c281208864260f
    0x201000040001008040201008000000000000001000000000000000001000000200008040200000040001008000201008040001008040201000000200000000201000040000008040001000000000000040201008040001000000201008040200008040001000040001000000200008000200000040201008000200000040000000000001008000200008000001008040201000000201000000001008040200008040000000040200 0x40001000000001008000001008000000000040000008000201000040001000000000008000001000000001008000000000000200008040201008000200008040201008040201000040200008040200000040201000040000000000200008040200008040001008000001008000200000000200008040000008000001008040000000000200000040000000040001000040000008000001000000001008040201000000200
    0xf058381a0c0602c1c0a058341a0a070301c0c06030140f070301a0b0702c180b050341a0d050301e0c08834180d0583c180d07034160c06830180e06034200d0703c1a0f06034180c0883c1e0b0603c160e060301e0f070281e0f068341a0c06038180d05838200c060381c0c080381a1107838180d078341c0e0683c1a1006838200d070381a0e0783c1c0d078341a0e06040181107038240e078342212070441e0d08840200e078441c0e078442011080301810068341c0b078301c0d068401e0e05038200e0783c1a0d07034180e070301c0b0583c1c0c06024160d0482c180c05038120906824120a04824140b04824120905828100b050241408040281207040240e08048180e080381c0e070301c0c06040180e060201c0e06020140c05028100a05020140804030140a040201008050200c08030180806030100c0402018080401008040000008040000 0x80400020080404010180c04030180c0403018100a030201004030181006020280c04040201004050280c0803038140c0b0202010050481c1008050281208048241208058200c0a05020140a05018140b058341a0e0483416070702c221106040180e0803c180e0803c220f0704026100783c18120804424120a04826110984822130985028130983c30150a0442a140d0642614098542c120906032150f050261b0b0682a17
    0x2010080400010080404010100402010080000020100400010080002000080802010100404020100004000100000020080c0002018000c030100800030000404000200404020000800030000400000080006020080802010000004010201004010080002000000802010000002010000000010000002020100806020081000020000002000180008020100c02010081006040100c04010180400000000804010000000000100c0e020080000040001004000000004000080802000100000020000404010100002020080002000100404000000004000000000000000000000080000000000000000000000000100000000180000000000400030000000010000006010000000000000000010000400000080c0200000040001008040000000000000008000000000000202000000001000000200000000000000040000000000000008000000008000000008040000 0x400000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000010000400000000000000080000000000000000000000000100000000080c00000000800000100000000000000000000000000000c00000000000000000000000000000000000000000000004000000000000000000010000000000000000000080000000000800040000000020000800000080000000000c00000000c00000000000040000400000100008010080c0602000140604010000200008040002000000001000040001008000000000000200008080000000080001020040200010000400000000000010000000000000000010040600000000200008000000008040000008040000000040003008000001010000201000000000000000200000000000
    (by decide) (by decide) (by rfl)

private lemma h_150 : ¬ ∃ cv : Fin 150 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 150, cv j ≠ 0 → t + j.val < 2 * 150 - 1) →
      ∑ j : Fin 150, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 150 1
    0x200000000001000000201000040001008040001000040201008000200008040201000040201000040000008040201000000201000000201008000001008040201000040001000000200008000000000040200000040200000000200000040201008000201000040200008000201000000200000000000000000000008000001000040200000000200008040200000000000008000001000040201000000200000000001000040001 0x200000000000008000001000000200000000001000000200000040201000040200008040201000040000000000201000040001000000000000000001008040000008040201008040001008040200008000200008040001000000000008000001000040200000040201008000001008040201008000200000040000000000201008000201008000201008000201008040001000000001008000001000040200000000001008000201
    0x30140e058281c0d050201c0906834140d060301a0b04834180a0682c1a0d06020160e06030160a07038160b068281a0e05838180b06834160f068301a0d0503c180c06038160b068301e0e058341e0c07030140e06838160c0583c1c0b06834160f070281c0d068341a0c07838160c060381c0d048381c0c0783c1c0e078281a0f0603c1c0a0703c180f0602c220f0603c1a0f0783c160d088301c0d0703c200d068441a1008034220f07048200d088441a100783c220d068381e0c0783c1a1007030180e068341a0a05830160c0582c1c0c05030140a06828120a0502c180a0483012090482014090401c1207040240e06040200e08038201207028240c05040140e090302010060301c0c04038100a05020180c040200c08030281004050200c0a040201406040181408030180c08020181002020100806020180806020080c0401008040201008040201000040000 0x1000000200008040002008000801008100602018080805018100a040201c0a05038140c070281c1204030240e070381c10080382012080382c0c0706024120c038241e0a05028100b068241c0a068301e09048381a0c078341a0f04838240b068441c10098381c11078482c0a0a04c24140884024170784c200d0b06022100984828150704c24100b0502a140b8442817090602a120a87024180b8483c180a05c28190c0582218
    0x40001000000200000040000008040000008000000008040001000040001008040000000040001008040200000000000000000201008000200008040201000000001008040001008040001008000000008000000008040200000040000008000201008000200000000001008040201000040200008000200000040201000040201000000000000040201008000000008000201008040000008040201008000000008040201008000201 0x1000000201008000200008040000000000000000000000000040200000000001008000201000000000000000201000000201000040200008000200008040001000000000000000000000000201000000001000000000000000000000000001008000201000000000008000200008040001000000000008040001008040000000040200008040200000040200000040201008040200008000201000000000008000201000000001
    0x341a0c0702c1a0a06038180d07828180c07034180d06838160d0582c1810060341c0e060281c0c078301a0f060381c0d078301c0d068381a0e058341c0c0803c1a0c0683c1e0e070341c0d0683c1a10088341a0d0683818100703c1a0e070301c0f070381e0e06030180e0803c1c0f060341e0c070401e0f07038180f0683c220c070401a0f07840200e07034200d078381c11088342010070341a11078441c0f080382013080441c100803c1e0e0803c201008044200f0803c200f080401a0d0783c1e0f0783c160c068441e0f070301a0b060301a0d0602c1c0e070341a0d06030160c0602c180e0582c180c06024160a05824140b0482814080582c120904828140a0502412080402410070402412090502410080302010060401c0c06038180e07028180c05030140a06028100a06020100a040281008050200c0603018100602018080403010080401008040200 0x2000080400020080006000001002010180c04020180c06020201402030400c0605028100605030100607038100e07020140606030180e07050180e0903018100704818140804824120c0582812090482c140c06830160c06020220a06834160c078241c0d0783c200b060441612070302015078502011088401e110903c2a110a0582c0e0984028140805428180906026130906028150b86c30170a05026160e0642c170e8583219
    0x80000000000000000080000000000000000000000000000000000000000000080000000100000010080000000000000020000000000000000000080000000000000000000000000000000030000000010080000010200c00020100404010000c04040100c0400030100a01008040204010040403028040806008140405038140a030180c0c040481406060180c0e030281804010301006020381408040101000000280c0402038140a06020280a060181406070301012090280c06090480c0a06038180e080401c04050500c0a030381404060301c0c03030180806020301407030240e07030180e07038180c080481810060280c0604030100a05030140804030140805018100c04030180c040181008060181008040201808040100806010180c06030180808040180002020080c0404018000202018080201000040002018040201008080001008040201008000200 0x1000000200000040001010000201008040201008000400000040201000080200000000401000040200008000200000000601000040000018040000000080401008000400008000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_151 : ¬ ∃ cv : Fin 151 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 151, cv j ≠ 0 → t + j.val < 2 * 151 - 1) →
      ∑ j : Fin 151, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 151 2
    0x80100000400401001002008000010020000080100400801002004004008000020040000000400801000002008008000020080100100400801000004004010020040040000100400000802004008010010040080000200000801002000008008000020040100000400800002002008008000040040100200200401002002004000020040080000000000800000000008010000020040000000000400801002008000010020000100100200800800000004010000000080000200400001001000004008000000000080100400800801 0x40100000000000001004004008000040080000200000401000004008000010020040080200000000801000000008010000040080200200001001004000010020040040080200400001001004000008020020080100000400800001002008008000040080080200200800801002008000000040000000200000401002002008000010040000080100000401002004008010010040000080000400400000004000000000020040000200400400002004000008020020040080100000801000000008000020000080000000400401001
    0x11028048088120220480901101a04c0901202c0440a8140200480901002404c08812026050090120200440a01302004c0801402c048088150280480a80f02404c090130240480a0140280480b015026050090120280480881502204c0a81302a0540a81302c044090160260500981202a0540a81202804c0801502a0480b8130260500801402a0480a81702c0540a012028058098120280540a8160280480c01502a05c0901502e04c0a0150280540b8140280580b01502e0540a0170260540b0150300600b01603205c0a81a02805c0c81602e05c0b0160300580a8180300500b01402a05c0a01402e044098160280480981402a0580781302a048098130240500a8110220540880f026040078110200380800f02204c0700f02203c0700f0180380800d0160340680e01a0300580d0180300680a0180300480a0160280580c0140280600a0140240380801001c0380a010020040060100240280600e0180300600c0180300600a01c0300600e0180280600a014030040060140200200a0140180400600c0200300600801002004008010010040040100200200400000 0x20080080100500a00c0300600801002007008010050090140240600d0100300600901201c0680c01403c0680e01e02c0780e0180300781301c030098130220480b01201e0440b01201c0600d01703006c0d01702a06c0c81402c0780e0190380740b82003e0641002003e07c0e02203a0740e82904c094150210420a41182504009c1502c04a0981282904c0a41282605c0a8140320480981602e0500a81702b06808c1802c0520bc168310600c01a82b06e0c0178340560c81f03505c0d8158350720bc1a03307c0cc1d831
    0x20040000100000800001000004000020040000100200000000800002004008000040000100100200001002002000008000040040000100400800001004000000010040080100000200401002004000008000020040000000200001001004004000020020040100100000800802002000000020020000080100400800800004004010020040080080200200401002000000008020020000100200400401002004008000020020040080000000800000002008000020040080000000200801002002004008020000080100100200800801 0x80100000000801000000008000020080100200200401000004008000000020080000000400800002004000010000000080000100000001001004000008010000040100200400800800004004010020040040080000000000801002008000010000040080200400001000000004000000040040080100200400000002008008020000040000000200800800002000010010020080100200400401002002008008010020080080000400801001004008000020000080080200400401002004000000020040080000200200401001
    0x140200440881002204c0801402403c0881202004809810022050088100260400901102204409011022050080110240480881502204c090120220500881202804c080160220500a811026044080140220440981502004c0a81102a05c090120280480a8140240480a0110240540901202a0400a0140220500a01302604c09814028040090140220440a8110240500901302c0480a81602a04c0b81202805408814026048090140240540a81402c05c0901502a0500a81502a0480b813028050090140320500a8160240540c81602a0640b0140300580b8170240580a81402c0540a01502a04c0a0170260580b81202804c0a8150280400a81302004c0a81302804807015026040088130220480881102804c078110240380901101a03c0800e020044068100260400781101a0400800c01e0380680e01c0340700f0160340800d0180340600d01a0300680c0160340680b0180340580b0160200500b010024048090120240400a01201c0400800c01c0380600c0180200600c0140280500a0180280500c0100180400801002003004010018020040080100100200400000 0x8020020040100300400c0100300400c038040060200380300c02002007010014040060100340480501a0340380a01601c0500b0120280600e01a0300680d01602c0780d01a04c0780f0240440a80e0220340b0110240440880d02e04c0981303405c0b8140200680b01602806c0b01e02c0740c81802e07c0d8180420740b02303c0881401a0400900f8240400880f8270420a00f02204c0c0110230500ac1402f0500981482805a0ac140280680901683204c0941a82f0540c01682d06a0b81983404c0bc198340640ec15832
    0x801000000000000000000000000000001800000000000000000000000000000000000000004000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000002000000028000000080000000000000000006008000000000000000000000000000000000000000000000000500000000000000008000000000000000300601000800004004000000000000000000c0000000000000c00000008000000000000080000000e0000200000000002000002000028000060000000000201800003000000018000040100180000c0100000a00801c0280600800c0000000e00801000000000020000060000300a008010020030080140300100a00c0280000201001800000000000000000000000000000000000000000000030000000000000000400000002004010010000000000000200800002002000000010000000000000000000000 0x40000000000400000002000000010020040080200800401804002004010020020000180400a0080280500a014028020000180100000e00c0180600601c00007002008038070080040080900e020030090060140280400c00c040040100300280000e0140500400801c0200200c00c02004004014038080060000300c00000006004008010000030040000000400600c0080000c008018000040180000500200001801002000018090000000300600000c0200200a004030010040140200200a00c0300000c0140180500a0000280700400400000000000000020000000300a00c00402801000004028010040000200100000c0000500800000001000004000000040000000100000800000000000000000000000000000400c000010000000000000000001800000000000000000000080100000000000004000000020000000000000000000000000000000000000000000200000000000000000008030040080180000401000800004008010000020080100000600000000000000000000000000200100000000000000000000000000000000100000000000
    (by decide) (by decide) (by rfl)

private lemma h_152 : ¬ ∃ cv : Fin 152 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 152, cv j ≠ 0 → t + j.val < 2 * 152 - 1) →
      ∑ j : Fin 152, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 152 2
    0x40080000000400000000000010020000080100100400800802004000008020040080080000200801000004000008020020040000200000000800002000010010020000000000000400800000008010000020000080100000800000004008010000000080100000400800001004000010020040000080200400400800004004010000000080100100000000801002008000000000080080100000001002002008010020020000100100000401000002004008010040080080200000800800002000008010000000100200200400001 0x40000000200000000802000004008010020080100200200801001000008010010000080000100200000800002008010020040080000200400400802004004008010000000080000400801000004004008010020040000100400400800004004010000040080100100200001001000000000010040080000000200801000004008008010020040080200200400802002008008020000000000200200400802000004010010000000000200200001001004000000010020080000000400401001004004008020040080000200400800801
    0x400a00f0180380880f022040060110220400800e01c0480800e02003c0701002003c0801201a0400800f028034070110240440781301a0480a01102003c07814024038088120200500980f0220500901002203c0880f0220440781102404c0701302803c0881002004c0800f02404c08012022040090120200480900f026040088140240400801401e0480b80e0240480701301e0400a01202204c0981002a050078100240400a01202004c088130260440881402c0440a01202205c0900f02604c0901402c0440a8160280500901302a054090150280500a8150260500c011026050090150280440901302a0440a00f024050068100220440901001c03c0881001e0440780d01e03c0700e01c0400680c0200400700e020034070110180340780c01e0300700e01c0380700e0180400700b0160340580d01802c0500d01c0280680c0160300500a0140200500901202005009010030048070120200380801001c03806010024038060100200380800c0180400500a0180280400a01402005008014028030080100180300400801002002008010010020040100100000000000 0x8010000040180100000801002006008020060080140480600c034040050180280380b0140280700b0100440680b0260340480f02202c0600f01c0440600d0200300700f01602c080120160340900d01c03c0801301c0380b80f0200580a00c02406c0a81402a0540e8160280700a0120400800801c04207c100200300800e81a04c0700d82804407011025036090100200520781102003e0a81002203209c150270580781002e05407c1382604a0b01682904a0ac1602b05a0a41902a04c0e81982c04a0cc1303006e0b81802c
    0x20000000080100000000802000000008010000040080000400400001004004010010000080080000000001001004004010010040000080000400400802002004008010040040100000400800802002004000000040000000100200000001002000010010020000000100000001000004008010010000000100100200800000004000000020040000100100000400002000004008010040080000000200000801002004008020020000000100400400802004000000000000040000100200001002000004000020020000100100200000802 0x100100000800002004000010020020080000000000000801004004000000000000080000000801001004004000010020000000000200400000002008010000020000080200400400002000008008020040080000000400400001000004000010020080000200000000001000000000010000000000200000801001000000010000020040080000400800001000000000010020000080000000000001002004000000000080080000400400801004008010010040080000100200401000004008008020000040080100400000002
    0x380780e01e0380681001e0340781101c0340700f01c03c0881102003c0680f01a0340780f01a0400800f0220380701001803c0800e0200440780e01e0440601202203c0900f01e0440681002003c0880f0220400900f01a0480781002403c0881101e0440781101e0480880e0240380881201c03c088100220480780e0200400881101e0400800e02204007811024048080110220380981001e044080120200400881002804409012022048088100220380801301e0400a01202204c09011026040088140200500a01002204c0a011028050088130240480a81102404c088110260480a0140220400981002404c078110200440800f026040088120200400801101e0300781001e038078100180340800d01c0340700d01803c0680b01a0280600a0160300580c0160280600b01402c0600b01202c0600a0180280580b01202c0480801602405008014024040090100200400a0120180480900c0200300701001c0380700e0180300700a0180380500c01403007008010028050080100280300600c0100400400c0200200600c01803002008010020040040100100000400800 0x400000003006000008050060000200500600402007002010048050060200480600e0240500a00a01c0680700c03c0400801c0300500c01603c0780b01803c0680c01c0380781301e0440a00d02a04c0801102a04c0681202e0440b00f02a0500701402e04c0981d03003c0a8190280540a01a0300480f8200260580e8200240800e0180420800c8200360800e022038090110210420880e822042080148230400900e8220520900f02604c0a4148210520b41282a0540881082f04e0941582805609c1502e0520981503005609c16032
    0x4000000020000000080200000000802002000008030000080180000000c000000000000000000000401000000008008010060080000600a0040280100a0100100300e0140180700e01c06005012020058080120240300601a018010090160100400600c018048050080040380400a00c02007008010048090060240300400e02c0400401c0340300a0100240380900e0340400e01002c0580d0120240480e0160340480900e0300600b0180300680b01002c0100901c02c0400800e0300300901c0100500d00a00c0380a0040200300b00c0200580600c01c0280701203c0500700a0280380600a02c0380601e02c0580700e0200000701a02c0880c01601c080080100380300401c0200680300c0380400300c0240200700e0100000000a0000000100800801005000000010030040000180100a0040080200401402801010014000020020140100000a00802005006008010040000000000200800801801000004000000000000000000000000000000000008000000000000100000000000000000000020020080000300800800803006008010010060080000100200400800 0x40000000000000000000004000000040000000300000001802000004000010060000000300600000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000800000000000000020000000200400c008020060000100000200c000040000000280000400400803000010008000000000000000000000000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_153 : ¬ ∃ cv : Fin 153 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 153, cv j ≠ 0 → t + j.val < 2 * 153 - 1) →
      ∑ j : Fin 153, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 153 1
    0x1000040001008000201008040200000000200000000201000000000000000200000040201008040201008000001008000001008000200000040200000000000008000201000040000008000001008000201008000201008040201000040201000040200000000001000040000000040200000040200008000200000000201008040000000000001000000000008000000008040201000040201000040200008000000000040001000000201 0x1000000001000040201000000201008040000008000001000000201008040001000040200000000001000000001008000001008000201000040200000040000008000200008040200008040201000040200000040201008000000000040000008000200008000000008040000000040001000000000000000200008040000000000001008000201000000201008000000008040201000000200000000000000000000000040200008000001
    0xf05030180e0683c1a0b06828180d058301c0b0682c160b07830140f0482c1c0c05834180d060301a0c0602c1e0b0583c180c0802c1a0e06834160d05838160e078341a0d058341c0d0583c180d0802c161007838200a068381a0c058341811060281e0b068441a0c0683c1a0b06834240c06838140d0902c1a0f0703c1e0e0603c1c0d078341c11058341a0d0703c1c0b080301c1206838200f070381e0e070381c100683c260e0804c1c0e090441a0e08034220d07040180e070301c0f07038200c05840180b080341a0e058381e0d06838180b08028160f050241c0b0502c16090602c140d04828160a05038140905028140c050201609048281209050241007048241408030240e08040200a06030140e07028180c060381c0c06038140e05028180a04020140a060281006040201008030201006040181008040200c08030181004020100c0401010040202008040201000040200 0x2000080404020080c06030181008020201402030201408020281408040281804050400c08060401c08090381410070301410080201c0e080482814080581c0e090402418070682c120a05020100f040181a0a05040140d060441e0c07044240a07850180f0a838201209840180f0884814120b04420150784022150704822110c83c22170884c30120984c2e130804c221d0904c36130a8702a140c0642a160984c3a160b8602c16
    0x200008000001000000200000040200000040000000040200008000200008040200000000200008040201000000000000000001008040001000040201008000000008040200008040200008040000000040000000040201000000200000040001008040001000000000008040201008000201000040001000000201008000201008000000000000201008040000000040001008040200000040201008040000000040201008040001008000000 0x8000001008040001000040200000000000000000000000000201000000000008040001008000000000000001008000001008000201000040001000040200008000000000000000000000001008000000008000000000000000000000000008040001008000000000040001000040200008000000000040200008040200000000201000040201000000201000000201008040201000040001008000000000040001008000000008000000
    0xb068341a0d06038160d050301c0c0683c140c060381a0c068341c0b0682c160c080301a0e07030140e0603c180d078301c0e0683c180e068341c0d0702c1a0e060401e0d060341e0f070381a0e068341e0d080441a0d068341c0c080381e0d07038180e078381c0f07030180c070401e0e078301a0f06038200f078381c0c078341e1106038200d0783c2010070381a100683c1c0e088441a10080381a0d0883c220e078401c1009840220e080401e0f070401e10080402210078401e1007840200d0683c1e0f0783c1e0b06034220f07838180d05830180d06830160e070381a0d06830180b06030160c0702c160c06030120b0502c120a05824140a0402c160904824140a050281209040201208038201209048281208040181008030200e060301c0c07038140c06028180a050301408050301008050201408040281006030180c08030100c0402018080402008040201000000000 0x400010080404010080804010101000010300402040200c0405020100605038080809020100a06030100e07028100e070201c100503010100703824100c03820140703824100b0402c120b058241a0c05824120a0602c1a0e06834180c05044160f070301c100483c1a10080441a0e09034280e070442c100a04824120884426130805824140b05c1e14090542a110b05032140c85428130d0542c190e86430150a8502e1e0d85c321f
    0x2000000000000000002000000000000000000000000800000080802020100408000100804010080404000000002000000000010000804010080404000080400000101404000180c0202018100402028100a050100c0a050081002010181002020101804020180c02030381006060280c0c030281404010100c0a050001c0e05010100402000080806028080606018080a03018040003038080602010080002018100804028040406018240a050200c0806018100a030201006000101004030181c0202038100402010040400000140601018040200010080201008140802028040001000040003020080201008040a02018000402008000601000000000008000002008000400000000000000080000000040200000080000000000400010040200000000002000000000008000001000000000008000000008000000000000000000000000008000201000040200000040000000000000 0x40001008040001008000201000000001000000000000000000000000000000000000000000000008000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000001000000000000000000000000000000000000000000200008000200000000000000000000000040000000000000018000000000040000000040000000040201000000202010000000000000602010080000000000001010000000000080201000000000000080200000000201000000201000040200008000001000000000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_154 : ¬ ∃ cv : Fin 154 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 154, cv j ≠ 0 → t + j.val < 2 * 154 - 1) →
      ∑ j : Fin 154, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 154 2
    0x10020020000080200400401000002000010010000040000100200000000000008000020040000100000400001000000008008000040080080200000000800004004010010020080000100000001002000004010010040040000200200001000004000008020040040100200200400000000004000010040080000100000800802000004010000040080000000000400000004004008000040040100100200000801000000010000020000000100200800800002004000020020000100200000400802000004008010020040080200400000800 0x8010000000100000200000001002000000010020080000000400400000000000010010020000080200200400002000008000000020040100100400001001000000010010040000000100000400000000008000000020080000200400801000002004010000020000000200200000000000008008020020000080000200001002000000008020040040000000000000800000000010010000080000100200001000002000010000040080000100400400800004004010020000000100100200800002000004008020040080000100000400800
    0x440980d024044058130220300801001e0380801001c0440780d02403c098110160440801001e0400700f02802c0800f01a0480900e01e040088110240380801301c0440900e0220480601102403c080110200400980e01e05407014022034080120240440a0110220500780f02203c0981101c044098100240480781102a03c0801301e0440980d024040078100240440901601c04c0900e02a054070130280440881102403c0a00e01e048098150260440981402004c0a81002205c070120260400b01301c0480a0140280500a0140300440a0160200500a80f02804c0901202c0440901601c0440980f02804c0601302a048088140200400900e02004c0800f024034088110200440800c01c0480700e0240300800f01403c0780e01a03c0700e01e0340780e0140380700b0160300580c0180280600d0160280580a01602c0380a0160200500a014024050080100280400901202004008012020038070100200280801001c0380700c0180400500c0180280600a014030050080140280400a01402005008010020040060100200300400c01802006008010020020040100100200000000 0x40080080200600c0200600e00c0280700e01c030080080100500700a0180400a00a028060060180280600901203c0480d01a0200800b01203c0500a01603c0880c02402807015018050088080260540881302804c0981a024040098130300680801602a05c0b01b02a0580e01603806c0c81e03c0640e81f02a0600f81d03a09c0a82004806c12823026090120230360801001a0520780f82004609c1601d0440a80f02505e08c1202d04a0941182404c0a80f82d05c0ac1402e0480a41b82305c0ac1303205a0981602f06209c1b826
    0x4010020000000080100000400002004008010010040080080200000800002004000008020020080000100400401001004000010020020000080200400400800000000010020000000000000200400802002004010000020000000100000000001004004000020000080100000200000801000008000010040080000000400800001002008008010040040100200200001001002008000010000040100000000800800004000010020000040080100000401002004000000000020080080000200800002000000008020040000100100000400801 0x20040040100000400400802002000000010020080000200000001001004004010020020080100100400400000002000000020020040080000200400002000004008000000000000200000800002000004008020020040100200400000002000004008020000000080200400400000000008010020000080100100200000800002004008000020080000200200401000002004008000000040000200000800802000008010000020000080000200001002000000010010040080000000400401001004004008010000080100000400001001
    0x480801101c0400900f01e044088100240400801202203c0781001e04c0881002603c0900f01e0440901501c03c0900f02a03c078130260480980f01e04c0981201c0440801602a0340901302405c08811024048088120200400a01002205009811026054080150260480901102604c0880f02a04c0901401e03c0a8140240480880f02804c0801502604c0a01102204809812024040090150220440b01502405c0981002a0500981102204c0b012026058098130260480981702c0480981402405c0a0140280580a01602c0480c0160260500a0140300500881802a0540c0160280580a81302804809015024048098120240500900f026048078100220440881201e0480880d0220300801201a0380700c0180400800c01c0400700e01c0340800e01a0300580d01a0340500c01e02c0780c0140380680d0160300580c0180280600c01602c0500a01a02c0400a0160280500b012028060080140280400a01001c0380800e020038050120200280700e0140400600a0180300600a0140280500a014028040060140180300800c0180300600c01003002008018020040040080100000400000 0x1004008008020060080180600600c0300600c0180400700c02c0480a01202c080090140380480d01a0340600b02603c0801001e0580680f02802c08014024044088160200400900f0240300901a02004c0a8120260500d01402604c0b81902404c0c81202a05c0a81403e06c0d81802c0501101b02e0680f81e0400700f81e0380901181e03e0a01081d0460a40e82704e0901302704e0a00e02a05e0781102a0540a01502b0440b41582d050094130320580981582e05e0d4170240580b41782f05809c1c02805c0cc1802d0700c816839
    0x2004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080080000000c000020000000100000600000001000004000000040000000000000000000002000000000000000000000000000000000000000020000080000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000001000000000000010000000000000200000000000000000000000000080000000000000000000018000000000000000000000002008000000050000200080000000000000000000000000000000000000600c00000006000000000000000000000000000000000000018000000000000000000000000000000008000000080100000000800005002000000000000000000000201400003000008020040000000080200c0000100000400000002000004000000000000280000400002800000008000030060040000000a000008020000040000000000000001000000000000000000000000000000000000000000000000000000000000000000 0x2004004000030080100200300400c0080300200801000000004020030000040000200c00801803004020010020020040100200200000001002000008000060040000100000802800004000010000000040180200c004038050000200200600a0040200200200c0200800a00c020000120000480100c0180300800c0180280900e0240000100401c050050100040180400a00400003008024068050080240580600400c0400300e00c00002008008048000040100000c000020018060040140100100e00c000010080040100601801c0000300e008008030000040300000001c0280000c000000040000140280001602c02002000014018050000000300300000c01806016008010080000100380500c02800009004018048020080080300c00401400005012000000030000000280000000803802002008000020000000180000a0000000000400c000000000000000100000400800000000000020020040000200000c0000000400002000000000010010000000000000000000003004000010000080080000100200c0180000200000801000004008000020040080200000000000
    (by decide) (by decide) (by rfl)

private lemma h_155 : ¬ ∃ cv : Fin 155 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 155, cv j ≠ 0 → t + j.val < 2 * 155 - 1) →
      ∑ j : Fin 155, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 155 2
    0x10040080100100000800800000008008010000000080200400400001004004000000000080080000400001002004000000020020000100200200400801000000008020000040100200400000802002008008000040080080200400400800004004000000000040000000000801002004000010020000080100200400400000002004000000000000080100200800800004008010000000080080100400000002002004010000040080080000000800000004008008000020080080100200800002004004000020040040080100200400802 0x8008000020000100200000800802002000010000040080000200000800802002000008020020000080200400400801000004000000000080100000000000000000000010000020000100000400000001002000010000040000100000000800800002008000000040000000100000800000002004008010040000000100200400801004004010020040000000100400400000004000010020020000100200400800000004008010010020040080000400400002000000000000020080000100200001000000000010010040080000200000400002
    0x1101e04c0900f0280440900f0200500700e0260480781102404409011024048078110260400801202203c090120220400881102403c080130200440a0120220440a0150240440681402404c0a00e01e0540a0110200500981502203c0901302805408811028048088120260540981302404c0981302c0400881502604c098110240540900f026040098150200480981502a0480a013028058098120220400a81101e0540a0120280540b01602a0480a0130260580881502a048098120260500a816024054098140320500981702c04c0a81502c0580a8140300540a0160260500b8140260500a8170280500a01502804c0a81002405408811028050090130240400a813026050080130260400901202003c08010020044070110240400801201e0400881001e03c0700e01e038060100180300800c0180340600c01a0340500d0180340700b0180300600b01602c0580c01202005009012028040080160280500a01202c048080120280300701401c0380900e0180380900e0180300600e0180280600a0140300500a0180280500a010020040080100180400600c010030040040100100200400800 0x200c0200500a00c02806006014038070100200200601602403809010020050090100240680f0140280600f02002c0680c01803c0681001e0400c00e0100440800c01c04c0881102804c0900f0280640981202c0680a8110380780b01a0360540c8180360440a01a0340580c01d0400800f01703a05c1002603c09011023040078100220460940b82004c0781202203609c1302104608c1502e050080140280540b41282c0500ac178250420a41902e04c0c41502d0640a41482f06a0c41a82c05a0e01a8310700b81b03d0560b01c038
    0x4008010010020080080000200800000002000000000000080100000400800800004004010000020080080200000800002004000008010000040000200200001000004008010000020080000000000000800000000008000000040100000200000802000004010010000040080100400000001002000010000040040000200000400002004008010020000040000100200800800002000000010020000080100400401002004004010020000000000200000400800000004000010000040000100400001001000000000010000080100000200000801 0x10010020080080100400001002004000010010000040080200400800802002008010020000000100100400800001002008008010020040000000400400000004000000010040000080000200000802004008010010020040000200200800002000004008020020080100200400400000002008008010040000100000400800001000000010010020000080100000800002000000000010040000080000400400802004000008020000040080000000800802004008000010000080100200400400801002004008000000080100200400801001
    0x10022030080120140440680e01e0400680d01e0380681201a03c0880e02403c078100200340780f01e03c0800d01c0480680f01c03c0701001c0480901201e0400780e0260340901001a03c0880e01e0440881102403c0781301e04c0800e02203c0681102603c0781302003c0900e01e0440681202603c0981002003c0880f0220500680e0240380781201c04008812022048088110260380881101c0440a00d02404c080120260440781301e04408010026048088100240480981402204c0b80e0260480801102404c0801402404c0a81202c05c08015028038090120200480981101e0440781102a0400901101c048088100260440700e02203c0781301803c0780d0200340680f0180340780e0180400800901e0340580c01a0300600d01602c060090160340480c0160300700d0140340680a0160300500a018024058090140240500a0140240500b0140240480a0100200480a00e028040080100200400700e01c0300600e0180380600c0180380800a0180300400c014028040040100180400600c0200100600c010040060080100200400801801002008008020040040080000000000000 0x80200400a010028060080140380700e01c028060100100300c00c0140600900e0280600d01c0280681201c02c088100120440780c0220300801201403c0980f0160440c81002204c0901301c0540a80f02c0540801101e0480881602a0400b0100280580781a02e0440b8180320640d81602e0800981b0380600d81e0340580d01f03808c0f8200540601282603007c1401e0480841102104c0880e82e038090128200560a8120280540a81202b04e0ac1902304e0a81202305e0b41302a0480b0140260620d81082f05609c1202d0560ac1a82d
    0x10020040080080200400000802002004008000000000000100600000002000000000000000040000000000801000004000008000000000000000000000000000000000000000140000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 0x2000010000000040000000000401001000000010020000000000100000000002006004018000020140080900000c0180100800002002002010028040000000500300a0200580b00e02806008010028068090160280480a01a0300380b01e03c0200f01603c048050280400501201c0380380d0160080580301a02c0000801001c0500a01e0080800900a0200300900c01c040040160280200901c0180300701002403808026034038060120240700e0220440900c01403c0580a01c0500601202604009019028044078190260380a01002a040098100220340a8140220500780f01c04c0800d01e0500a00e01e0540780b01402c0a00c01c0300701301004c0700c01e03c0800f026030088110120440500c01401c0500b00a0200600f010040040040120140600501202c0300500c0300080500c01c0480800800c0380400201802000006014028040160200400601401c0400a0100180280600e018020070080200480b0100240400801002004008014024048080160180280700801c040070080100200300a00c0180300400c0100300400800800
    (by decide) (by decide) (by rfl)

private lemma h_156 : ¬ ∃ cv : Fin 156 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 156, cv j ≠ 0 → t + j.val < 2 * 156 - 1) →
      ∑ j : Fin 156, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p2 156 1
    0x8000001000000001000040200008000001000040201008040001008000201008040201008000200008040000000040001000040001000040000000000001008040001008040201008040200008000000000000200000000201000040200008000001008000201008000201008000000008040200000040200008000000000040200000040000008000200008000000008000200008000200008000201008040200008040001000000001000000201 0x8000001000000201000000201008000201008000000000000000008040200000040200008000201000000001008040000008040001008000201000000001000040201000040001008000001000040001008040001000000201008000200000000001000000201000040200008000201008000201008000001000000200000000200008040201000040001008040000008040000008000001000040201008000000000040200008000200008000001
    0x34220c08030180b08034180e068301c0c06830180e08030140f050341e0c07038180e0702c1a0d06030200b068381c0c080281e10078381e0b06840160e0682c200e0683c1e0e068401c0e078341c0f068381c0c070381c10080381c110603c1e0d078401610070381a100583c200c0703c1c10080342010070341e0e07040180c080381e100683c2010088481a0d088301e11068441e0e080441c12080341c120703c260d078481e100883c221107840280d080441e13080402411080402210078481e0f0803c1c0f07834201008838180c0782c180d06030160c06834180d0602c180d04830180a06034160b0702c160c060281a080482c140a050181409040241807038301008048241009038201209048240e07050180e08030140e050401c0c05038180c06028140a050301808050281406050300c0c04018100a040200c08040200c0a030181006020180c0402010040202000040201000040200 0x1008000401000080201018100203028000605010140a05030100a07030140e09030201407048240e090501c120a03824140804828100b04820140903820160a05834140b04830140a078341c0d06834140c070281a0d060341e0c08034181109030221406848260f0884c22130a0401e150785028110b84428130b8402c150985032110b85428160b05034130906c2c120a87024130c8482e180b86432170e0702e1d0f854321b0c0743219
    0x1000040201000040001008000200008000200000040001000000000008040001008040001000000200008000000008000001000040200008040000008040001008040201000000200008040000000040201008040000000040001008040201008040000000000201000040200000040200000040201008000200000040000000040000000040001008040000008040200000000200000000200008040200008000001000000001000040000008000201 0x40001000040200000000001000040001008040000008000000008000000008000201000040201008000001008040000008040001008000200008000000000040200000000200008040200000000200008000200008040201008000000000000200008000201000000200000000200000040201008000201000000201000000201008000001000040001008000001000040000008000200008000201008000200008000001008000200000000001
    0x2c180e05834200b06040180d0782c160b070301c0c0603c140e0682c1a10068301e0e0603c140c0702c1a0e070281c0c070381c0d0782c1e11050341c0c0603c160b0783c1c0f06034200c0703c160d090341c0f068301e0c060441a0e078381c10068301e0e06040181008030180d06838240d068381c0e090301c0f05838200d070441a0e0883c18140603c200c080381e0e08830181207838240e0784c1c0e080381e12068401e100804c1c0f0a0302211070402210078481e0d078301c10068401c0d070401a0e088301c0f06838200c06830140d07830160f060301e0c0603c140a06830160f0682c180c05834160a05824140c05024160904830160905824120a0402410080382c0e08048240c090381c10070381c0c050401c0a070401410050281c0a04028180405030100805020180a040301006040200c08030100c0a01018100404018080402008080401008080202008040201008040200 0x2010080c04020180804050180c0a04020100a030281406060180c0c05028180e07030200c060381c1005040240a08040140e07030200c07058240c0a05018160d040301a08058301409088241a0d0502c180e07038140b078341c12068402611078441c0f09038220f0a8482c0e0885012140a03c26180805432110885c1c170a8482212098543a0e0b06824130c0502a190b86826120c8702a150e05c2c1e0a0603c110e06032160f068301c
    0x80000010000002000080402010080402020080006000100000000000000000000400000080000000000000000000000000000000010000004000000002000100000010100000000080000000000402010000800020080000020000402010180402020180800010000800000000404000080400000181002020000006020000c0000010140401008100000000100000028140002010080000000040003000040002010000002000080c01010100002010000000010000201018040200000000600000000800000040800000040800018100000018100000010000801018040a000100c0a00000040400018000800000000400000000400018040003010000600020000001000000200000080200000000200000000000000040001000000003000000000018000000000000400000000200010000400010000000000000000000000000000000000000040000000000000000040000000040000008000000 0x400000080000000000000010000402000080002000000000000000404000100c00020080000020000002000000402020000004000200000000080002000000404000080000000000000000000002000000002000100000010000000010000000000080000000180000000000000000000002010000004000000000000000000000100000000200002000000000000100000000000002000000402050000000000000000020101000050080800000000000020100000010000006010000002000000400000000000000000000020000000030000000000000000000000000000000000000000800010000400000000800000100000000000000000000402010000002000080000000100400000000c0201000040001000080002000000002000000002008040200010000200008000200008000001000040000000000000000000000000000000
    (by decide) (by decide) (by rfl)

private lemma h_157 : ¬ ∃ cv : Fin 157 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 157, cv j ≠ 0 → t + j.val < 2 * 157 - 1) →
      ∑ j : Fin 157, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 157 2
    0x4004010000000080000100200400001002004010000040080080000200400800002004010010020040100000200401000004004008000020000000000400400800002008000020020040100100400000800000008010020000040080000400801002004004010000040040080200200801002004008000010020000100200400401000002008010020040080080100200401002000004000020020040080200400801000004008000010000080000000200401002000000010010000080080100000400801004004010010020000000100400001001 0x1000008008000040040100200400001001000004000000020080100000400800801000008010010040000080100000001000000008008020000080000000400400000000004010000000040100100200801001000000000020040080000000200401002002004010000020040080000000401001004000008020040080000100000000001000008008020020080080100400800800002008000000000080000200000401001002000010000020000100000400001002004008010010020040000100000800801004004008020020000000100200000001
    0x12024048098150280440901102604c0a011026044088130220500a81302204c0801202604c0901402604c090130240500901202204c098140280440981402605009014026050098130260540a0150220500a01302a0440a0150260480a01202a0440a81302c0580981502404c0a8130280500a01402c0500881402c04c0a01302a0500a81502a04809815028054098140260540a01302c054098130280540a8160260580a8130320480c01702604c0a01402a05c0b01302a0580a01602e05c0b81602a0540a8180300580a01502c04c0c81502e0640b01702e0600c01702e0580b01602c0580a81602e0540a81502e05c0a81702a0540a01402c0480a8160240540a01302a0540a01202c0440881202404c0981302804408013028054090130240440980f02404c080100200440901202204009810022044078100200380700f0180400800e01e0380700d01a0300600d01602c0680c01a0300580a01a02c0500c0120280500a010024048080100200400901201c040070100200300500e0180200600c0140280600601802803008010020040060100200300600c01802006008010020020040100100200400800 0x801803008004020040040180200500e014028080100180500a00a01c050080140240500e01a0240601001402c0800a0180400780f0200340780e0180340780e01c0340881301c03c0881302603c0b01201c0500a8170200580d01502204c0d0130320780a8180380640e01b03c0740e82103c084108200420740c8270380a014029046080128230480b01382a0420b41202a05c0941482f0540a81382805c0b81502f0540c01802f05a0a81782f0640b81783206a0cc1583405c0bc1b83006c0d01a8330660d8198380720d41d033
    0x800002008010000040040100200000801001002004008010000040080200000800800002004000020040040080100400401002000000010020020080000000200000000002004010020040000100200400800801002008010010020080100000400000802000000010010020080080100000401002000004008010020080080200400000002004004000000020080080200400000800002004000000000040100200000800000002004000000040080100000400001001000008008020000080000200200400801002008000020020040080200400401002 0x8008020000000000100200400001004000010000040040080100200401001004008010020020080100100200400801002004010020040040080100400800802002004010020000000080000200800002002004008010000080080000000001001004004000020040040100200200801000002008010000040080000100200401001004000000020020000080200000801000000004008020000000100000000401002004004010010020040100000400000801000000008010040040100000200401002004008000000040040000100400800802
    0x1302405009816028044098110240580901202804c080120240440a011024050090150280440801402604c0a0130240540900f0280400a0150240440a81302804c0801102804c0a8160220500981402405809013028050098160220480b01502604c0981402c058098130280540b81302c05c090150280500901602804c0a01202c0600a81302c0480b01302a04c0a81502404c0a81502e054090160260580b0150260580b81402e0480b0180260540b81402e0580a01302e0600a81602c0580b01502a0600a0170320540b01702a0580c01402c0680b81703605c0c81602c0580c01802805c0b81502a0580a81902a04c0b01502805c0a8120280480901702a0480a0130240500901202a050078130260440981101e03c08810026048080130220480901001e0500800c0220400781001e0300800e01a0380680d01a0340680f0160340680b0140380600c01602c0580d016024068090160240400b0160240480a01402c050080120240380901001c0380801002403808010020030060120180300800c01c0380600a0180300500c01802806006014020040080100180300600c018040040080180200200400800 0x100200402004006014028040120180280b012020048090140240480901602c0400e0160200700b01a040060100220380701302602c098140180500a0100220400880e01a044098140240480981202e0540b81802e06c0b01a0300700e01d03606c0c01b03a0640a81c0360741181a03e0880e01f04a0681082105008c120250480a01082104e08c1182a054094120260480a8150270520781502d04c09c1602b0540b4170290520cc1502a04a0b8160310620c4158300620c41683505c0b81b03006a0ec190350680d81d8310660c01c83d
    0x80000200400001000004018040060140180400c01002003008008018040040140100500800801004008008018010040140000200a008008010060080000100200001800000000000000000000000000600400004006010010020000000080400600805000002018000000040100000500000000004000000000000000040180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000000000000000000000000000000000000000080000080000200000000002008018020020040280000200c01802002004000000000000000000000000000000000000010000000000000000000000 0x400002006000000030000140100200000000800000000000000000000000000000000003000000010010000000180000200c0180000200400005008000000040000080200800c0100200400a0240580400800c0180800c0200080900e0240380900801c0500a01601c04807018020048080140300400a0160100580100c0100400600c0180180b00c044018050160200380c00c00800008018024078060020240200d0120380080d00e04c0380d01202c0500701a03c0880601801c0800e00401c040080180280300b01201c0700900c02005003014024028070120140280c00c004028080140100280a00a0380480600e03c0280700e03005009018018028060120100400501201c0400200802c028070080140380300800404000010000030030080000200100400c0000300400c0180600000c0000100000401002000000000000000000000100000000000000000010030000040000000000401000002004000000020040080100400400800
    (by decide) (by decide) (by rfl)

private lemma h_158 : ¬ ∃ cv : Fin 158 → ℚ, cv ≠ 0 ∧
    ∀ t : ℕ, (∀ j : Fin 158, cv j ≠ 0 → t + j.val < 2 * 158 - 1) →
      ∑ j : Fin 158, cv j * (if Nat.Prime (2 * (t + j.val) + 3) then (1 : ℚ) else 0) = 0 :=
  cert_p3 158 2
    0x1004004000000020000100200400001002004004000010020080000200400800002004004010020040040000200400400001004008000020000000000100400800002002000008020040040100100000800000002004008000040080000100200400801004004000010040080080200200400801002000010020000040080100400400002002004008010020080100200400400800004000008020040080080100200400001002000010000020000000200400400800000004010000020080100000400801001004004010020000000100100000401000 0x1000002008000010040040080100000401000004000000020020040000100200801000002004010010000080100000000400000002008008000020000000100400000000004004000000040040100200200401000000000008010020000000200400400802004004000020040080000000400401001000008008010020000100000000001000002008008020020080100100200800002002000000000020000080000400401002000004000020000040000100000400801002004010020040000100000200801001004008008020000000100200000001000
    0x3c0b0130260500981202604c0881302404c0a81402204c0901202604809813026040090140220540901102c0480a0120200480981202604c0a013028044090160260480b0110280580a8120280540a8140280400b011028054090130280500981402a05c0b0150220500a81402c0480a01602a0500a81602604c0a01502c0500a0160220540b81702604c0a01302a0480a0170260540a8130280540981502c05c0a81702a0480b01602805c0a01402e0540a0160300540b8150280600a81602c0500b81902a0540a81702e0600b81503005c0a81702a0600d01802e05c0c0170340580a81b02a05c0c81502a05c0b81702c05c0b0180280400b01702a0540a01402804c098140280440981302004c080120280380881302204008812022048088100240400701001e0400780f0220400780f0200400700f01a0380800b01c0400700c01c0340680f01602c0680b0180300580c01802c0580d01602c0600c0120280580a0160240500a012020048080120240400801201c0380800c0180300600e0180380500c0180300600c0140280400a0180280300a0180180400a00c01803004008018010020080080000200400000 0x2008008000000040080500a0100100400801803805010024048070180240400b01a0240481001e0340680e01e0400800f0240400901402603c0881502c04c0981202404c070130300480a81b02a0400a0160280540c8180300540a81e02e0480c01a0320600d81c02407c0d01c034060108210380880e01e0460780f81c04c0981182004c084108270580741202b04808c1302e0540b0150280640a0158290580a01a02d05a0b41782c0680ac138300600bc1702c0620d01683305c0d41903405e0b81b03706e0d4180360760d81e03b0640d820831
    0x800002004000008010040080080200000001001002004000000000000000000000401002002008010000020040000100200001000002000000020000000000200200801002002008008020040000100000400800802002008000000020000100100200001001002000000020040040080100200801001000000010010000080100200200801001002004008000040000000000400400800004008000010020000000100400400802000004000000020080000100400000001002008010020020040000100400400801004008010010020080080000000401002 0x2002000000000020080000000000000000000000000010020000000200000800800002008010010040040080100400800002004008000020040000100100400400802004000010000000040080100000401001004008010010040000000000400000002002008010010020000000200200000801004004010020040040100100400401000000004000000040000000200400801000002000008000000080000100400001000002004000020020040080100200800001002000000000020000000100400800000004008010020020000100000000800802
    0x4c07811022040090130280480981102604407010026044090120200480981002203c098150260400801402404c0901002004c08011020040090100220480a01202005008811028048098140220480801002004c0981102604c0901402204c0981302a04c0881402a04c098150220440a8100260500a8150240400981502404c0981202a05c0881202404c098120220480a0120240500901302e0440a01402605c098130280540a81402a0440901502204c0a81603004c0901302a0540a8170240540c013024054090140280480a81502c0580c01402e0600a81502c0540b01502c0500b014026060090140280480a8150260500a0120280580a0140280400981502004c0981302603808810026048090130200480a0120240440881202003c0781402003c0800f0200480700f01e03c0700c01a0380880d01a03c0680c01e0340580d01c0300680b01803c0600a01602c0580d0120280600b01402c048090160240400b012020050080100240480801201c0300a0100140480900c0200300601001c0280600c0180380700a0140300500c0180280600a010020040080100200300600c010020040080080100200400800 0x1000004008000010060100200700800c030050100240400700c0280300701a0180400b00e01c0380b0120240680a01a034050110160280780e0180340980d0180400700b01a0300680d01e0500881202804c0781802a04c0c81002e0500c81d02e068098180300400e01402a08c0d0160360580e81d0380680b82003e08c1081d0460701082104007c1182a03a084118200400901202903e08c1482704a0a41481a0520ac128260440a4180250560a8160240560c80e82b06e0941483004e0d01402a0620c01783206c0a81803b0660c01903506a0dc18836
    0x4000010020000080180300800c010020060140280300600c018060040080200200800c02004008010008050060040280300000000802000000008000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000100000000400002000000000000000000000000000000000000000000000000000080000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000060000080000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000018040000000080000600000000008000000000000000080400800c02800000004008000000000180300600001800000000010000000000000000a01000001004000008000000080000000000001000006008000010000000000000000000005004000000010000000100200a00c010000080140080600c0100100100001002002004008020020000000000000000800000002000000000000000080000000000000 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000180000400a008010060080100300400a010010050040180200400002002802006014010010100140200200a0140200700a01c01002006000000010080000200000c01c0280700200c0300601001c0100700c00c0280100c0240000100600c0380000e0180100601602803805010018060080020080300301000c0380501600c0280100a0300180100c03804001016024020000060000080000400001004008018000020100100100001402c010040100040580701201c0400b00e02c0500c0100200400c0060140480a00c0180300800a000010040040100000000600400001000018010000000100180000200800000000000000030040000000300800000000000004000010000140000100000801801000000018000000000000100000000801000004000000000000000000000c0200300000000000000004000000020000000000000000001000000000000000000000000000000000000000000000000040000100000000800000000008000000000000000200000000
    (by decide) (by decide) (by rfl)

end OMA.OeisA228552_H1

theorem OMA.solution : OMA.R_OeisA228552_conjecture_R3_H1_R1_H1_R1.H1 := by
  intro m hlo hhi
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
                exact OMA.OeisA228552_H1.h_9
              ·
                have hm_eq : m = 10 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_10
            ·
              by_cases h_11 : m ≤ 11
              ·
                have hm_eq : m = 11 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_11
              ·
                have hm_eq : m = 12 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_12
          ·
            by_cases h_14 : m ≤ 14
            ·
              by_cases h_13 : m ≤ 13
              ·
                have hm_eq : m = 13 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_13
              ·
                have hm_eq : m = 14 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_14
            ·
              by_cases h_15 : m ≤ 15
              ·
                have hm_eq : m = 15 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_15
              ·
                by_cases h_16 : m ≤ 16
                ·
                  have hm_eq : m = 16 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_16
                ·
                  have hm_eq : m = 17 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_17
        ·
          by_cases h_21 : m ≤ 21
          ·
            by_cases h_19 : m ≤ 19
            ·
              by_cases h_18 : m ≤ 18
              ·
                have hm_eq : m = 18 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_18
              ·
                have hm_eq : m = 19 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_19
            ·
              by_cases h_20 : m ≤ 20
              ·
                have hm_eq : m = 20 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_20
              ·
                have hm_eq : m = 21 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_21
          ·
            by_cases h_23 : m ≤ 23
            ·
              by_cases h_22 : m ≤ 22
              ·
                have hm_eq : m = 22 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_22
              ·
                have hm_eq : m = 23 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_23
            ·
              by_cases h_24 : m ≤ 24
              ·
                have hm_eq : m = 24 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_24
              ·
                by_cases h_25 : m ≤ 25
                ·
                  have hm_eq : m = 25 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_25
                ·
                  have hm_eq : m = 26 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_26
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
                exact OMA.OeisA228552_H1.h_27
              ·
                have hm_eq : m = 28 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_28
            ·
              by_cases h_29 : m ≤ 29
              ·
                have hm_eq : m = 29 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_29
              ·
                have hm_eq : m = 30 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_30
          ·
            by_cases h_32 : m ≤ 32
            ·
              by_cases h_31 : m ≤ 31
              ·
                have hm_eq : m = 31 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_31
              ·
                have hm_eq : m = 32 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_32
            ·
              by_cases h_33 : m ≤ 33
              ·
                have hm_eq : m = 33 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_33
              ·
                by_cases h_34 : m ≤ 34
                ·
                  have hm_eq : m = 34 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_34
                ·
                  have hm_eq : m = 35 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_35
        ·
          by_cases h_40 : m ≤ 40
          ·
            by_cases h_37 : m ≤ 37
            ·
              by_cases h_36 : m ≤ 36
              ·
                have hm_eq : m = 36 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_36
              ·
                have hm_eq : m = 37 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_37
            ·
              by_cases h_38 : m ≤ 38
              ·
                have hm_eq : m = 38 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_38
              ·
                by_cases h_39 : m ≤ 39
                ·
                  have hm_eq : m = 39 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_39
                ·
                  have hm_eq : m = 40 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_40
          ·
            by_cases h_42 : m ≤ 42
            ·
              by_cases h_41 : m ≤ 41
              ·
                have hm_eq : m = 41 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_41
              ·
                have hm_eq : m = 42 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_42
            ·
              by_cases h_43 : m ≤ 43
              ·
                have hm_eq : m = 43 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_43
              ·
                by_cases h_44 : m ≤ 44
                ·
                  have hm_eq : m = 44 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_44
                ·
                  have hm_eq : m = 45 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_45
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
                exact OMA.OeisA228552_H1.h_46
              ·
                have hm_eq : m = 47 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_47
            ·
              by_cases h_48 : m ≤ 48
              ·
                have hm_eq : m = 48 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_48
              ·
                have hm_eq : m = 49 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_49
          ·
            by_cases h_51 : m ≤ 51
            ·
              by_cases h_50 : m ≤ 50
              ·
                have hm_eq : m = 50 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_50
              ·
                have hm_eq : m = 51 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_51
            ·
              by_cases h_52 : m ≤ 52
              ·
                have hm_eq : m = 52 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_52
              ·
                by_cases h_53 : m ≤ 53
                ·
                  have hm_eq : m = 53 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_53
                ·
                  have hm_eq : m = 54 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_54
        ·
          by_cases h_59 : m ≤ 59
          ·
            by_cases h_56 : m ≤ 56
            ·
              by_cases h_55 : m ≤ 55
              ·
                have hm_eq : m = 55 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_55
              ·
                have hm_eq : m = 56 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_56
            ·
              by_cases h_57 : m ≤ 57
              ·
                have hm_eq : m = 57 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_57
              ·
                by_cases h_58 : m ≤ 58
                ·
                  have hm_eq : m = 58 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_58
                ·
                  have hm_eq : m = 59 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_59
          ·
            by_cases h_61 : m ≤ 61
            ·
              by_cases h_60 : m ≤ 60
              ·
                have hm_eq : m = 60 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_60
              ·
                have hm_eq : m = 61 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_61
            ·
              by_cases h_62 : m ≤ 62
              ·
                have hm_eq : m = 62 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_62
              ·
                by_cases h_63 : m ≤ 63
                ·
                  have hm_eq : m = 63 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_63
                ·
                  have hm_eq : m = 64 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_64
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
                exact OMA.OeisA228552_H1.h_65
              ·
                have hm_eq : m = 66 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_66
            ·
              by_cases h_67 : m ≤ 67
              ·
                have hm_eq : m = 67 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_67
              ·
                have hm_eq : m = 68 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_68
          ·
            by_cases h_70 : m ≤ 70
            ·
              by_cases h_69 : m ≤ 69
              ·
                have hm_eq : m = 69 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_69
              ·
                have hm_eq : m = 70 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_70
            ·
              by_cases h_71 : m ≤ 71
              ·
                have hm_eq : m = 71 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_71
              ·
                by_cases h_72 : m ≤ 72
                ·
                  have hm_eq : m = 72 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_72
                ·
                  have hm_eq : m = 73 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_73
        ·
          by_cases h_78 : m ≤ 78
          ·
            by_cases h_75 : m ≤ 75
            ·
              by_cases h_74 : m ≤ 74
              ·
                have hm_eq : m = 74 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_74
              ·
                have hm_eq : m = 75 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_75
            ·
              by_cases h_76 : m ≤ 76
              ·
                have hm_eq : m = 76 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_76
              ·
                by_cases h_77 : m ≤ 77
                ·
                  have hm_eq : m = 77 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_77
                ·
                  have hm_eq : m = 78 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_78
          ·
            by_cases h_80 : m ≤ 80
            ·
              by_cases h_79 : m ≤ 79
              ·
                have hm_eq : m = 79 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_79
              ·
                have hm_eq : m = 80 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_80
            ·
              by_cases h_81 : m ≤ 81
              ·
                have hm_eq : m = 81 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_81
              ·
                by_cases h_82 : m ≤ 82
                ·
                  have hm_eq : m = 82 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_82
                ·
                  have hm_eq : m = 83 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_83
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
                exact OMA.OeisA228552_H1.h_84
              ·
                have hm_eq : m = 85 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_85
            ·
              by_cases h_86 : m ≤ 86
              ·
                have hm_eq : m = 86 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_86
              ·
                have hm_eq : m = 87 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_87
          ·
            by_cases h_89 : m ≤ 89
            ·
              by_cases h_88 : m ≤ 88
              ·
                have hm_eq : m = 88 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_88
              ·
                have hm_eq : m = 89 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_89
            ·
              by_cases h_90 : m ≤ 90
              ·
                have hm_eq : m = 90 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_90
              ·
                by_cases h_91 : m ≤ 91
                ·
                  have hm_eq : m = 91 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_91
                ·
                  have hm_eq : m = 92 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_92
        ·
          by_cases h_96 : m ≤ 96
          ·
            by_cases h_94 : m ≤ 94
            ·
              by_cases h_93 : m ≤ 93
              ·
                have hm_eq : m = 93 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_93
              ·
                have hm_eq : m = 94 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_94
            ·
              by_cases h_95 : m ≤ 95
              ·
                have hm_eq : m = 95 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_95
              ·
                have hm_eq : m = 96 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_96
          ·
            by_cases h_98 : m ≤ 98
            ·
              by_cases h_97 : m ≤ 97
              ·
                have hm_eq : m = 97 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_97
              ·
                have hm_eq : m = 98 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_98
            ·
              by_cases h_99 : m ≤ 99
              ·
                have hm_eq : m = 99 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_99
              ·
                by_cases h_100 : m ≤ 100
                ·
                  have hm_eq : m = 100 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_100
                ·
                  have hm_eq : m = 101 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_101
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
                exact OMA.OeisA228552_H1.h_102
              ·
                have hm_eq : m = 103 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_103
            ·
              by_cases h_104 : m ≤ 104
              ·
                have hm_eq : m = 104 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_104
              ·
                have hm_eq : m = 105 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_105
          ·
            by_cases h_107 : m ≤ 107
            ·
              by_cases h_106 : m ≤ 106
              ·
                have hm_eq : m = 106 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_106
              ·
                have hm_eq : m = 107 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_107
            ·
              by_cases h_108 : m ≤ 108
              ·
                have hm_eq : m = 108 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_108
              ·
                by_cases h_109 : m ≤ 109
                ·
                  have hm_eq : m = 109 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_109
                ·
                  have hm_eq : m = 110 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_110
        ·
          by_cases h_115 : m ≤ 115
          ·
            by_cases h_112 : m ≤ 112
            ·
              by_cases h_111 : m ≤ 111
              ·
                have hm_eq : m = 111 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_111
              ·
                have hm_eq : m = 112 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_112
            ·
              by_cases h_113 : m ≤ 113
              ·
                have hm_eq : m = 113 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_113
              ·
                by_cases h_114 : m ≤ 114
                ·
                  have hm_eq : m = 114 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_114
                ·
                  have hm_eq : m = 115 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_115
          ·
            by_cases h_117 : m ≤ 117
            ·
              by_cases h_116 : m ≤ 116
              ·
                have hm_eq : m = 116 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_116
              ·
                have hm_eq : m = 117 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_117
            ·
              by_cases h_118 : m ≤ 118
              ·
                have hm_eq : m = 118 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_118
              ·
                by_cases h_119 : m ≤ 119
                ·
                  have hm_eq : m = 119 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_119
                ·
                  have hm_eq : m = 120 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_120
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
                exact OMA.OeisA228552_H1.h_121
              ·
                have hm_eq : m = 122 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_122
            ·
              by_cases h_123 : m ≤ 123
              ·
                have hm_eq : m = 123 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_123
              ·
                have hm_eq : m = 124 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_124
          ·
            by_cases h_126 : m ≤ 126
            ·
              by_cases h_125 : m ≤ 125
              ·
                have hm_eq : m = 125 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_125
              ·
                have hm_eq : m = 126 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_126
            ·
              by_cases h_127 : m ≤ 127
              ·
                have hm_eq : m = 127 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_127
              ·
                by_cases h_128 : m ≤ 128
                ·
                  have hm_eq : m = 128 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_128
                ·
                  have hm_eq : m = 129 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_129
        ·
          by_cases h_134 : m ≤ 134
          ·
            by_cases h_131 : m ≤ 131
            ·
              by_cases h_130 : m ≤ 130
              ·
                have hm_eq : m = 130 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_130
              ·
                have hm_eq : m = 131 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_131
            ·
              by_cases h_132 : m ≤ 132
              ·
                have hm_eq : m = 132 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_132
              ·
                by_cases h_133 : m ≤ 133
                ·
                  have hm_eq : m = 133 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_133
                ·
                  have hm_eq : m = 134 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_134
          ·
            by_cases h_136 : m ≤ 136
            ·
              by_cases h_135 : m ≤ 135
              ·
                have hm_eq : m = 135 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_135
              ·
                have hm_eq : m = 136 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_136
            ·
              by_cases h_137 : m ≤ 137
              ·
                have hm_eq : m = 137 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_137
              ·
                by_cases h_138 : m ≤ 138
                ·
                  have hm_eq : m = 138 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_138
                ·
                  have hm_eq : m = 139 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_139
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
                exact OMA.OeisA228552_H1.h_140
              ·
                have hm_eq : m = 141 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_141
            ·
              by_cases h_142 : m ≤ 142
              ·
                have hm_eq : m = 142 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_142
              ·
                have hm_eq : m = 143 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_143
          ·
            by_cases h_145 : m ≤ 145
            ·
              by_cases h_144 : m ≤ 144
              ·
                have hm_eq : m = 144 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_144
              ·
                have hm_eq : m = 145 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_145
            ·
              by_cases h_146 : m ≤ 146
              ·
                have hm_eq : m = 146 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_146
              ·
                by_cases h_147 : m ≤ 147
                ·
                  have hm_eq : m = 147 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_147
                ·
                  have hm_eq : m = 148 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_148
        ·
          by_cases h_153 : m ≤ 153
          ·
            by_cases h_150 : m ≤ 150
            ·
              by_cases h_149 : m ≤ 149
              ·
                have hm_eq : m = 149 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_149
              ·
                have hm_eq : m = 150 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_150
            ·
              by_cases h_151 : m ≤ 151
              ·
                have hm_eq : m = 151 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_151
              ·
                by_cases h_152 : m ≤ 152
                ·
                  have hm_eq : m = 152 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_152
                ·
                  have hm_eq : m = 153 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_153
          ·
            by_cases h_155 : m ≤ 155
            ·
              by_cases h_154 : m ≤ 154
              ·
                have hm_eq : m = 154 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_154
              ·
                have hm_eq : m = 155 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_155
            ·
              by_cases h_156 : m ≤ 156
              ·
                have hm_eq : m = 156 := by omega
                subst hm_eq
                exact OMA.OeisA228552_H1.h_156
              ·
                by_cases h_157 : m ≤ 157
                ·
                  have hm_eq : m = 157 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_157
                ·
                  have hm_eq : m = 158 := by omega
                  subst hm_eq
                  exact OMA.OeisA228552_H1.h_158
