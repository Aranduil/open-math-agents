import OMAReductions.R_oeis_a005259_R3_H1_R1_H2_R1_H2_R1

/-!
# Irreducibility of the Apéry polynomials at odd composite indices from 607 to 1211

See Zhi-Wei Sun's conjecture at https://oeis.org/A005259.
The certificate checker and its soundness argument are adapted from
@seionwon, proofs/oeis-a005259.R3.H1.R1.H1.lean in lefttosolve2/open-math-agents
(blob 0d571c764b2cff4a8d8d78ffd22baac4a455839c).

The certificates below are new. For each index n we intersect possible factor
degrees using primes n < p ≤ n + 108. The reduction modulo p has degree
p - n - 1. Divisibility of the higher coefficients gives the additional
constraint on degrees near n/2 used by checkStep. Low-degree irreducible
factors of the visible polynomial are supplied explicitly and checked by
Frobenius and gcd tests. The search permits visible degrees up to 107
and primes up to 1369. The kernel verifies the primality test, the
bounds for packed arithmetic, and the individual certificate entries.
-/

open Polynomial

namespace AperyOdd1212

private inductive Step where
  | modP (p D lc : ℕ) (sirs birs : List (List ℕ))
  | qNoRoot (q : ℕ)

private inductive Cert where
  | primeSkip
  | qIrred (q : ℕ)
  | steps (ss : List Step)

private def B : ℕ := 4294967296

private def powB : ℕ → ℕ
  | 0 => 1
  | k + 1 => powB k * B

private def powModNatGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with | true => (acc * b) % m | false => acc
      powModNatGo m fuel ((b * b) % m) (e / 2) acc'

private def powModNat (b e m : ℕ) : ℕ := powModNatGo m 12 (b % m) e (1 % m)

private def isPrimeGo (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    match Nat.ble p (d * d - 1) with
    | true => true
    | false =>
      match Nat.beq (p % d) 0 with
      | true => false
      | false => isPrimeGo p fuel (d + 1)

private def isPrimeSmall (p : ℕ) : Bool :=
  match Nat.ble p 1 || Nat.ble 1370 p with
  | true => false
  | false => isPrimeGo p 36 2

private def modPackedGo (p mtail : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, a => a
  | steps + 1, pk, psh, a =>
    let ak := a / pk
    let aLo := a % pk
    let c := ak % p
    let a' := match Nat.beq c 0 with
      | true => aLo
      | false => aLo + (p - c) * mtail * psh
    modPackedGo p mtail steps (pk / B) (psh / B) a'

private def cleanLanesGo (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, pi, a, acc =>
    let c := (a % B) % p
    cleanLanesGo p n (pi * B) (a / B) (acc + c * pi)

private def modPacked (p dm mtail pkStart pshStart a : ℕ) : ℕ :=
  let r := modPackedGo p mtail (dm - 1) pkStart pshStart a
  cleanLanesGo p dm 1 r 0

private def mulModPacked (p dm mtail pkStart pshStart a b : ℕ) : ℕ :=
  modPacked p dm mtail pkStart pshStart (a * b)

private def powModPackedGo (p dm mtail pkStart pshStart : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with
        | true => mulModPacked p dm mtail pkStart pshStart acc b
        | false => acc
      match Nat.beq (e / 2) 0 with
      | true => acc'
      | false =>
        powModPackedGo p dm mtail pkStart pshStart fuel
          (mulModPacked p dm mtail pkStart pshStart b b) (e / 2) acc'

private def powModPacked (p dm mtail pkStart pshStart base exp : ℕ) : ℕ :=
  powModPackedGo p dm mtail pkStart pshStart 11 base exp 1

private def topLaneGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n + 1, k, pk, a =>
    match Nat.beq (a / pk) 0 with
    | true => topLaneGo n (k - 1) (pk / B) a
    | false => k

private def scaleLanesGo (p c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, pi, a, acc =>
    let v := ((a % B) * c) % p
    scaleLanesGo p c n (pi * B) (a / B) (acc + v * pi)

private def modGeneralPacked (p maxDeg pkMax a b : ℕ) : ℕ :=
  match Nat.beq b 0 with
  | true => a
  | false =>
    let db := topLaneGo (maxDeg + 1) maxDeg pkMax b
    let da := topLaneGo (maxDeg + 1) maxDeg pkMax a
    match Nat.ble da db with
    | true =>
      match Nat.beq da db with
      | false => a
      | true =>
        let pdb := powB db
        let lb := b / pdb
        let inv := powModNat lb (p - 2) p
        let btail := scaleLanesGo p inv db 1 b 0
        let r := modPackedGo p btail 1 pdb 1 a
        cleanLanesGo p db 1 r 0
    | false =>
      let pdb := powB db
      let pda := powB da
      let psh := powB (da - db)
      let lb := b / pdb
      let inv := powModNat lb (p - 2) p
      let btail := scaleLanesGo p inv db 1 b 0
      let r := modPackedGo p btail (da + 1 - db) pda psh a
      cleanLanesGo p db 1 r 0

private def gcdPacked (p maxDeg pkMax : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match Nat.beq b 0 with
    | true => a
    | false => gcdPacked p maxDeg pkMax fuel b (modGeneralPacked p maxDeg pkMax a b)

private def subXPacked (p a : ℕ) : ℕ :=
  let c1 := (a / B) % B
  let aNo1 := a - c1 * B
  let c1' := (c1 + p - 1) % p
  aNo1 + c1' * B

private def prodDiffGo (p dm mtail pkStart pshStart : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | d + 1, xp, acc =>
    let xp' := powModPacked p dm mtail pkStart pshStart xp p
    let diff := subXPacked p xp'
    let acc' := mulModPacked p dm mtail pkStart pshStart acc diff
    prodDiffGo p dm mtail pkStart pshStart d xp' acc'

private def checkNoFactorPacked (p dlim dm hFull mtail : ℕ) : Bool :=
  match Nat.beq dlim 0 with
  | true => true
  | false =>
    match Nat.ble 2 dm && Nat.ble dm 109 with
    | false => false
    | true =>
      let pkDm := powB dm
      let pshStart := powB (dm - 2)
      let pkStart := pkDm * pshStart
      let pr := prodDiffGo p dm mtail pkStart pshStart dlim B 1
      let g := gcdPacked p dm pkDm (dm + 2) hFull pr
      match Nat.beq g 0 with
      | true => false
      | false => Nat.beq (g / B) 0

private def packTailGo (p : ℕ) : ℕ → List ℕ → ℕ → Option ℕ
  | _, [], acc => some acc
  | pi, c :: cs, acc =>
    match Nat.ble p c with
    | true => none
    | false => packTailGo p (pi * B) cs (acc + c * pi)

private def packMonic (p : ℕ) (tail : List ℕ) : Option (ℕ × ℕ × ℕ) :=
  match packTailGo p 1 tail 0 with
  | none => none
  | some mtail =>
    let dm := tail.length
    some (dm, mtail + powB dm, mtail)

private def aperyModPGo (n p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, k, ck, pi, acc =>
    let acc' := acc + ck * pi
    let inv := powModNat (k + 1) (p - 2) p
    let inv2 := (inv * inv) % p
    let inv4 := (inv2 * inv2) % p
    let a := (n - k) % p
    let b := (n + k + 1) % p
    let num := (((a * a) % p) * ((b * b) % p)) % p
    let ck' := (((ck * num) % p) * inv4) % p
    aperyModPGo n p rem (k + 1) ck' (pi * B) acc'

private def aperyModP (n p g : ℕ) : ℕ :=
  aperyModPGo n p (g + 1) 0 1 1 0

private def mulClean (p degSum a b : ℕ) : ℕ :=
  cleanLanesGo p (degSum + 1) 1 (a * b) 0

private def checkFactors (p D : ℕ) (isSmall : Bool) : List (List ℕ) → Option (ℕ × ℕ)
  | [] => some (0, 1)
  | tail :: rest =>
    match checkFactors p D isSmall rest with
    | none => none
    | some (degRest, prodRest) =>
      match packMonic p tail with
      | none => none
      | some (dm, hFull, mtail) =>
        match Nat.ble dm 0 || Nat.ble 110 (dm + degRest) with
        | true => none
        | false =>
          let okDeg := match isSmall with
            | true => Nat.ble dm D
            | false => Nat.ble (D + 1) dm
          let dlim := match isSmall with
            | true => dm / 2
            | false => match Nat.ble D (dm / 2) with | true => D | false => dm / 2
          match okDeg && checkNoFactorPacked p dlim dm hFull mtail with
          | false => none
          | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest)

private def subsetMask : List (List ℕ) → ℕ
  | [] => 1
  | t :: ts =>
    let m := subsetMask ts
    m ||| (m <<< t.length)

private def evalPackedGo (q x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, a, xp, acc =>
    let c := a % B
    evalPackedGo q x n (a / B) ((xp * x) % q) ((acc + c * xp) % q)

private def checkNoRootGo (q len poly : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, x =>
    match Nat.beq (evalPackedGo q x len poly 1 0) 0 with
    | true => false
    | false => checkNoRootGo q len poly rem (x + 1)

private def checkStep (n : ℕ) (mask : ℕ) : Step → Option ℕ
  | Step.qNoRoot q =>
    match Nat.beq mask 2 && isPrimeSmall q && Nat.ble (2 * n + 1) q with
    | false => none
    | true =>
      let f := aperyModP n q n
      match checkNoRootGo q (n + 1) f q 0 with
      | false => none
      | true => some 0
  | Step.modP p D lc sirs birs =>
    let g := p - n - 1
    match isPrimeSmall p && Nat.ble (n + 1) p && Nat.ble p (2 * n) &&
          Nat.ble 1 lc && Nat.ble lc (p - 1) && Nat.ble g 107 && Nat.ble (2 * g + 1) n with
    | false => none
    | true =>
      match checkFactors p D true sirs with
      | none => none
      | some (degS, prodS) =>
        match checkFactors p D false birs with
        | none => none
        | some (degB, prodB) =>
          match Nat.beq (degS + degB) g with
          | false => none
          | true =>
            let prodAll := mulClean p g (scaleLanesGo p lc (degS + 1) 1 prodS 0) prodB
            let target := aperyModP n p g
            match Nat.beq prodAll target with
            | false => none
            | true =>
              let loMask := mask &&& ((1 <<< (g + 1)) - 1)
              let half := (n - g) / 2
              let hiEmpty := Nat.beq (mask >>> half) 0
              let evenGap := Nat.beq ((n - g) % 2) 0
              let needCase3 := evenGap && !hiEmpty
              let okLo := Nat.beq (loMask >>> (D + 1)) 0
              let okC3 := !needCase3 || Nat.beq (mask >>> (half + D + 1)) 0
              match okLo && okC3 with
              | false => none
              | true =>
                let sm := subsetMask sirs
                let allowed := match needCase3 with
                  | true => sm ||| (sm <<< half)
                  | false => sm
                some (mask &&& allowed)

private def checkStepsGo (n : ℕ) : ℕ → List Step → Bool
  | mask, [] => Nat.beq mask 0
  | mask, s :: ss =>
    match checkStep n mask s with
    | none => false
    | some mask' => checkStepsGo n mask' ss

private def checkCert (n : ℕ) : Cert → Bool
  | Cert.primeSkip => isPrimeSmall n
  | Cert.qIrred q =>
    match isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 109 with
    | false => false
    | true =>
      let f := aperyModP n q n
      let pn := powB n
      let lc := f / pn
      let inv := powModNat lc (q - 2) q
      let fMonic := scaleLanesGo q inv (n + 1) 1 f 0
      let mtail := fMonic % pn
      checkNoFactorPacked q (n / 2) n fMonic mtail
  | Cert.steps ss =>
    checkStepsGo n ((1 <<< (n / 2 + 1)) - 2) ss

private def checkStepGo (start stride : ℕ) : List Cert → Bool
  | [] => true
  | c :: cs => checkCert start c && checkStepGo (start + stride) stride cs

/-! ### Part 1: Basic number theory helpers -/

private lemma powB_eq (k : ℕ) : powB k = B ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [powB, pow_succ, ih]

private lemma B_pos : 0 < B := by decide
private lemma B_gt_1369 : 1369 < B := by decide
private lemma nat_beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; simp
private lemma nat_le_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle; push Not at hle; exact absurd (Nat.ble_eq_true_of_le hle) (by rw [h]; decide)

private lemma powModNatGo_cast (m : ℕ) :
    ∀ fuel b e acc, e < 2 ^ fuel →
    ((powModNatGo m fuel b e acc : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
      intro b e acc he
      have he0 : e = 0 := by omega
      subst he0
      simp [powModNatGo]
  | succ fuel ih =>
      intro b e acc he
      unfold powModNatGo
      cases h0 : Nat.beq e 0
      · have hhalf : e / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        rw [ih _ _ _ hhalf]
        have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
        cases h1 : Nat.beq (e % 2) 1
        · have hmod : e % 2 = 0 := by
            have := Nat.ne_of_beq_eq_false h1
            omega
          simp only [Nat.cast_mul, ZMod.natCast_mod]
          conv_rhs => rw [hdiv, hmod, add_zero, mul_comm 2, pow_mul, sq]
          rw [mul_pow]
        · have hmod : e % 2 = 1 := Nat.eq_of_beq_eq_true h1
          simp only [Nat.cast_mul, ZMod.natCast_mod]
          conv_rhs => rw [hdiv, hmod, pow_add, pow_one, mul_comm 2, pow_mul, sq]
          rw [mul_pow]; ring
      · have he0 : e = 0 := Nat.eq_of_beq_eq_true h0
        subst he0
        simp

private lemma powModNat_inv {p b : ℕ} (hp : p.Prime) (hp1369 : p ≤ 1369)
    (hb : (b : ZMod p) ≠ 0) :
    ((powModNat b (p - 2) p : ℕ) : ZMod p) * (b : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast := powModNatGo_cast p 12 (b % p) (p - 2) (1 % p) (by omega)
  unfold powModNat
  rw [hcast]
  simp only [ZMod.natCast_mod, Nat.cast_one, one_mul]
  have hp2 : 2 ≤ p := hp.two_le
  calc
    (b : ZMod p) ^ (p - 2) * (b : ZMod p) = (b : ZMod p) ^ (p - 2 + 1) := by rw [pow_succ]
    _ = (b : ZMod p) ^ (p - 1) := by congr 1; omega
    _ = 1 := ZMod.pow_card_sub_one_eq_one hb

private lemma isPrimeGo_sound (p : ℕ) :
    ∀ fuel d, 2 ≤ d → isPrimeGo p fuel d = true →
    ∀ q, d ≤ q → q < d + fuel → q * q ≤ p → ¬ q ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ _ q h1 h2; omega
  | succ fuel ih =>
      intro d hd hgo q hq1 hq2 hqsq
      unfold isPrimeGo at hgo
      cases hle : Nat.ble p (d * d - 1)
      · rw [hle] at hgo
        cases hmod : Nat.beq (p % d) 0
        · rw [hmod] at hgo
          have hnd : ¬ d ∣ p := by
            intro hdvd
            have := Nat.dvd_iff_mod_eq_zero.mp hdvd
            have ht := nat_beq_of_eq this
            rw [hmod] at ht; exact Bool.false_ne_true ht
          rcases eq_or_lt_of_le hq1 with rfl | hlt
          · exact hnd
          · exact ih (d + 1) (by omega) hgo q (by omega) (by omega) hqsq
        · rw [hmod] at hgo; simp at hgo
      · have hp_lt : p ≤ d * d - 1 := Nat.le_of_ble_eq_true hle
        have hdd : d * d ≤ q * q := Nat.mul_le_mul hq1 hq1
        have : 1 ≤ d * d := by nlinarith
        omega

private lemma isPrimeSmall_sound {p : ℕ} (h : isPrimeSmall p = true) :
    p.Prime ∧ p ≤ 1369 := by
  unfold isPrimeSmall at h
  cases hb : Nat.ble p 1 || Nat.ble 1370 p
  · rw [hb] at h
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hb
    have hp2 : 2 ≤ p := nat_le_of_ble_false h1
    have hp1369 : p ≤ 1369 := by have := nat_le_of_ble_false h2; omega
    refine ⟨?_, hp1369⟩
    by_contra hnp
    have hmf_p : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hmf_sq : p.minFac * p.minFac ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : p.minFac < 38 := by nlinarith
    exact isPrimeGo_sound p 36 2 (by omega) h p.minFac hmf_p.two_le (by omega) hmf_sq hmf_dvd
  · rw [hb] at h; simp at h

/-! ### Part 2: Zero-borrow packed polynomial algebra -/

private noncomputable def toPoly (p : ℕ) : ℕ → ℕ → Polynomial (ZMod p)
  | 0, _ => 0
  | k + 1, n => C ((n % B : ℕ) : ZMod p) + X * toPoly p k (n / B)

private def lanesLe (M : ℕ) : ℕ → ℕ → Prop
  | 0, n => n = 0
  | k + 1, n => n % B ≤ M ∧ lanesLe M k (n / B)

private lemma lanesLe_mono {M M' k n : ℕ} (hM : M ≤ M') (h : lanesLe M k n) :
    lanesLe M' k n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih => exact ⟨le_trans h.1 hM, ih h.2⟩

private lemma lanesLe_zero (M k : ℕ) : lanesLe M k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨by simp, by simpa using ih⟩

private lemma lanesLe_lt_pow {M k n : ℕ} (_hM : M < B) (h : lanesLe M k n) :
    n < B ^ k := by
  induction k generalizing n with
  | zero => simp [lanesLe] at h; simp [h]
  | succ k ih =>
      have hdiv := ih h.2
      have hmod : n % B < B := Nat.mod_lt _ B_pos
      have hdecomp := (Nat.div_add_mod n B).symm
      rw [pow_succ']
      nlinarith

private lemma lanesLe_succ {M k n : ℕ} (h : lanesLe M k n) :
    lanesLe M (k + 1) n := by
  induction k generalizing n with
  | zero => simp only [lanesLe] at h; subst h; exact lanesLe_zero M 1
  | succ k ih => exact ⟨h.1, ih h.2⟩

private lemma lanesLe_le {M k k' n : ℕ} (hk : k ≤ k') (h : lanesLe M k n) :
    lanesLe M k' n := by
  induction hk with
  | refl => exact h
  | step _ ih => exact lanesLe_succ ih

private lemma toPoly_zero (p k : ℕ) : toPoly p k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toPoly, ih]

private lemma toPoly_succ_of_lanesLe {p M k n : ℕ} (h : lanesLe M k n) :
    toPoly p (k + 1) n = toPoly p k n := by
  induction k generalizing n with
  | zero => simp only [lanesLe] at h; subst h; simp [toPoly]
  | succ k ih =>
      conv_lhs => unfold toPoly
      conv_rhs => unfold toPoly
      rw [ih h.2]

private lemma toPoly_le_of_lanesLe {p M k k' n : ℕ} (hk : k ≤ k') (h : lanesLe M k n) :
    toPoly p k' n = toPoly p k n := by
  induction hk with
  | refl => rfl
  | @step m hm ih => rw [toPoly_succ_of_lanesLe (lanesLe_le hm h), ih]

private lemma toPoly_coeff_of_ge (p : ℕ) :
    ∀ k n i, k ≤ i → (toPoly p k n).coeff i = 0 := by
  intro k
  induction k with
  | zero => intro n i _; simp [toPoly]
  | succ k ih =>
      intro n i hi
      cases i with
      | zero => omega
      | succ i' =>
          simp only [toPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
          exact ih (n / B) i' (by omega)

private lemma lanesLe_mul_B {M k n : ℕ} (h : lanesLe M k n) :
    lanesLe M (k + 1) (n * B) := by
  refine ⟨by simp, ?_⟩
  simpa [Nat.mul_div_cancel _ B_pos] using h

private lemma toPoly_mul_B (p k n : ℕ) :
    toPoly p (k + 1) (n * B) = X * toPoly p k n := by
  simp [toPoly, Nat.mul_div_cancel _ B_pos]

private lemma lanesLe_mul_powB {M k s n : ℕ} (h : lanesLe M k n) :
    lanesLe M (k + s) (n * B ^ s) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
      have : n * B ^ (s + 1) = (n * B ^ s) * B := by rw [pow_succ, mul_assoc]
      rw [this, ← add_assoc]
      exact lanesLe_mul_B ih

private lemma toPoly_mul_powB (p k s n : ℕ) :
    toPoly p (k + s) (n * B ^ s) = X ^ s * toPoly p k n := by
  induction s with
  | zero => simp
  | succ s ih =>
      have : n * B ^ (s + 1) = (n * B ^ s) * B := by rw [pow_succ, mul_assoc]
      rw [this, ← add_assoc, toPoly_mul_B, ih, pow_succ', mul_assoc]

private lemma lanesLe_add {M1 M2 k a b : ℕ} (hB : M1 + M2 < B)
    (ha : lanesLe M1 k a) (hb : lanesLe M2 k b) :
    lanesLe (M1 + M2) k (a + b) := by
  induction k generalizing a b with
  | zero => simp only [lanesLe] at ha hb ⊢; omega
  | succ k ih =>
      have ha1 := ha.1; have hb1 := hb.1
      have hsum : a % B + b % B < B := by omega
      have hdecomp : a + b = B * (a / B + b / B) + (a % B + b % B) := by
        have := Nat.div_add_mod a B; have := Nat.div_add_mod b B; linarith
      have hmod : (a + b) % B = a % B + b % B := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
      have hdiv : (a + b) / B = a / B + b / B := by
        rw [hdecomp, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hsum, add_zero]
      exact ⟨by omega, by rw [hdiv]; exact ih ha.2 hb.2⟩

private lemma toPoly_add {p M1 M2 k a b : ℕ} (hB : M1 + M2 < B)
    (ha : lanesLe M1 k a) (hb : lanesLe M2 k b) :
    toPoly p k (a + b) = toPoly p k a + toPoly p k b := by
  induction k generalizing a b with
  | zero => simp [toPoly]
  | succ k ih =>
      have ha1 := ha.1; have hb1 := hb.1
      have hsum : a % B + b % B < B := by omega
      have hdecomp : a + b = B * (a / B + b / B) + (a % B + b % B) := by
        have := Nat.div_add_mod a B; have := Nat.div_add_mod b B; linarith
      have hmod : (a + b) % B = a % B + b % B := by
        rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
      have hdiv : (a + b) / B = a / B + b / B := by
        rw [hdecomp, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hsum, add_zero]
      simp only [toPoly, hmod, hdiv, Nat.cast_add, map_add, ih ha.2 hb.2]
      ring

private lemma lanesLe_scale {M c k a : ℕ} (hB : c * M < B) (ha : lanesLe M k a) :
    lanesLe (c * M) k (c * a) := by
  induction k generalizing a with
  | zero => simp only [lanesLe] at ha ⊢; simp [ha]
  | succ k ih =>
      have hlt : c * (a % B) < B := lt_of_le_of_lt (Nat.mul_le_mul_left c ha.1) hB
      have hca : c * a = B * (c * (a / B)) + c * (a % B) := by
        have hda := Nat.div_add_mod a B
        calc c * a = c * (B * (a / B) + a % B) := by rw [hda]
          _ = B * (c * (a / B)) + c * (a % B) := by ring
      have hmod : (c * a) % B = c * (a % B) := by
        rw [hca, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hdiv : (c * a) / B = c * (a / B) := by
        rw [hca, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hlt, add_zero]
      exact ⟨by rw [hmod]; exact Nat.mul_le_mul_left c ha.1, by rw [hdiv]; exact ih ha.2⟩

private lemma toPoly_scale {p M c k a : ℕ} (hB : c * M < B) (ha : lanesLe M k a) :
    toPoly p k (c * a) = C (c : ZMod p) * toPoly p k a := by
  induction k generalizing a with
  | zero => simp [toPoly]
  | succ k ih =>
      have hlt : c * (a % B) < B := lt_of_le_of_lt (Nat.mul_le_mul_left c ha.1) hB
      have hca : c * a = B * (c * (a / B)) + c * (a % B) := by
        have hda := Nat.div_add_mod a B
        calc c * a = c * (B * (a / B) + a % B) := by rw [hda]
          _ = B * (c * (a / B)) + c * (a % B) := by ring
      have hmod : (c * a) % B = c * (a % B) := by
        rw [hca, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hdiv : (c * a) / B = c * (a / B) := by
        rw [hca, Nat.mul_add_div B_pos, Nat.div_eq_of_lt hlt, add_zero]
      simp only [toPoly, hmod, hdiv, Nat.cast_mul, map_mul, ih ha.2]
      ring

private lemma lanesLe_and_toPoly_mul {p M1 M2 k1 k2 a b : ℕ}
    (hB : k1 * M1 * M2 < B) (ha : lanesLe M1 k1 a) (hb : lanesLe M2 k2 b) :
    lanesLe (k1 * M1 * M2) (k1 + k2) (a * b) ∧
    toPoly p (k1 + k2) (a * b) = toPoly p k1 a * toPoly p k2 b := by
  induction k1 generalizing a with
  | zero => simp only [lanesLe] at ha; subst ha; simp [lanesLe_zero, toPoly, toPoly_zero]
  | succ k1 ih =>
      have hB1 : k1 * M1 * M2 < B :=
        lt_of_le_of_lt (Nat.mul_le_mul_right M2 (Nat.mul_le_mul_right M1 (Nat.le_succ k1))) hB
      have hB0 : M1 * M2 < B := by
        have hle : 1 * M1 * M2 ≤ (k1 + 1) * M1 * M2 :=
          Nat.mul_le_mul_right M2 (Nat.mul_le_mul_right M1 (Nat.succ_pos k1))
        simpa using lt_of_le_of_lt hle hB
      have hBsum : M1 * M2 + k1 * M1 * M2 < B := by
        have : M1 * M2 + k1 * M1 * M2 = (k1 + 1) * M1 * M2 := by ring
        omega
      have hrest := ih hB1 ha.2
      have hsc : (a % B) * M2 < B := lt_of_le_of_lt (Nat.mul_le_mul_right M2 ha.1) hB0
      have h1 : lanesLe (M1 * M2) k2 ((a % B) * b) :=
        lanesLe_mono (Nat.mul_le_mul_right M2 ha.1) (lanesLe_scale hsc hb)
      have h1' : lanesLe (M1 * M2) (k1 + 1 + k2) ((a % B) * b) :=
        lanesLe_le (by omega) h1
      have h2' : lanesLe (k1 * M1 * M2) (k1 + 1 + k2) ((a / B) * b * B) := by
        have := lanesLe_mul_B hrest.1
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      have hsplit : a * b = (a % B) * b + (a / B) * b * B := by
        have hda := Nat.div_add_mod a B
        calc a * b = (B * (a / B) + a % B) * b := by rw [hda]
          _ = (a % B) * b + (a / B) * b * B := by ring
      have hsum_eq : M1 * M2 + k1 * M1 * M2 = (k1 + 1) * M1 * M2 := by ring
      refine ⟨?_, ?_⟩
      · rw [hsplit, ← hsum_eq]; exact lanesLe_add hBsum h1' h2'
      · rw [hsplit, toPoly_add hBsum h1' h2', toPoly_le_of_lanesLe (by omega) h1, toPoly_scale hsc hb]
        have heq_idx : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
        rw [heq_idx, toPoly_mul_B, hrest.2]
        simp only [toPoly]; ring

private lemma lanesLe_split_top {M k a : ℕ} (ha : lanesLe M (k + 1) a) :
    lanesLe M k (a % B ^ k) ∧ a / B ^ k ≤ M := by
  induction k generalizing a with
  | zero =>
      simp only [pow_zero, Nat.mod_one, Nat.div_one]
      have ha0 : a / B = 0 := ha.2
      have ha_eq : a = a % B := by have := Nat.div_add_mod a B; rw [ha0, mul_zero, zero_add] at this; exact this.symm
      exact ⟨rfl, by rw [ha_eq]; exact ha.1⟩
  | succ k ih =>
      have hsub := ih ha.2
      have hmod_div : (a % B ^ (k + 1)) / B = (a / B) % B ^ k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have hmod_mod : (a % B ^ (k + 1)) % B = a % B := by
        rw [pow_succ', Nat.mod_mul_right_mod]
      have hdiv_div : a / B ^ (k + 1) = (a / B) / B ^ k := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      exact ⟨⟨by rw [hmod_mod]; exact ha.1, by rw [hmod_div]; exact hsub.1⟩,
        by rw [hdiv_div]; exact hsub.2⟩

private lemma toPoly_split_top {p M k a : ℕ} (ha : lanesLe M (k + 1) a) :
    toPoly p (k + 1) a =
      toPoly p k (a % B ^ k) + C ((a / B ^ k : ℕ) : ZMod p) * X ^ k := by
  induction k generalizing a with
  | zero =>
      have ha0 : a / B = 0 := ha.2
      have ha_eq : a = a % B := by have := Nat.div_add_mod a B; rw [ha0, mul_zero, zero_add] at this; exact this.symm
      simp only [toPoly, pow_zero, Nat.div_one, mul_one, zero_add, mul_zero, add_zero]
      rw [← ha_eq]
  | succ k ih =>
      have hsub := ih ha.2
      have hmod_div : (a % B ^ (k + 1)) / B = (a / B) % B ^ k := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have hmod_mod : (a % B ^ (k + 1)) % B = a % B := by
        rw [pow_succ', Nat.mod_mul_right_mod]
      have hdiv_div : a / B ^ (k + 1) = (a / B) / B ^ k := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      conv_lhs => unfold toPoly
      conv_rhs => rw [toPoly]
      rw [hsub, hmod_mod, hmod_div, hdiv_div, pow_succ']; ring

/-! ### Part 3: Soundness of packed modular reduction, powers, and GCD -/

private lemma modPackedGo_sound {p dm mtail : ℕ} (hp : 2 ≤ p)
    (hmtail : lanesLe (p - 1) dm mtail) :
    ∀ steps k M a,
    dm ≤ k → steps ≤ k + 1 - dm →
    M + steps * (p * p) < B →
    lanesLe M (k + 1) a →
    let r := modPackedGo p mtail steps (B ^ k) (B ^ (k - dm)) a
    lanesLe (M + steps * (p * p)) (k + 1 - steps) r ∧
    (X ^ dm + toPoly p dm mtail) ∣
      (toPoly p (k + 1) a - toPoly p (k + 1 - steps) r) := by
  intro steps
  induction steps with
  | zero => intro k M a _ _ _ ha; simp [modPackedGo, ha]
  | succ steps ih =>
      intro k M a hdk hst hB ha
      dsimp only [modPackedGo]
      have hsplit := lanesLe_split_top ha
      have htop_eq := toPoly_split_top (p := p) ha
      set ak := a / B ^ k
      set aLo := a % B ^ k
      set c := ak % p

      set a' := match Nat.beq c 0 with
        | true => aLo
        | false => aLo + (p - c) * mtail * B ^ (k - dm)
      have ha'_spec :
          lanesLe (M + p * p) k a' ∧
          (X ^ dm + toPoly p dm mtail) ∣ (toPoly p (k + 1) a - toPoly p k a') := by
        dsimp only [a']
        cases hc0 : Nat.beq c 0
        · have hpc_le : p - c ≤ p := Nat.sub_le p c
          have hpp_lt : (p - c) * (p - 1) < B := by
            have : (p - c) * (p - 1) ≤ p * p := Nat.mul_le_mul hpc_le (Nat.sub_le p 1)
            have : p * p ≤ M + (steps + 1) * (p * p) := by nlinarith
            omega
          have hsc_l' : lanesLe (p * p) dm ((p - c) * mtail) :=
            lanesLe_mono (Nat.mul_le_mul hpc_le (Nat.sub_le p 1)) (lanesLe_scale hpp_lt hmtail)
          have hsh_l := lanesLe_mul_powB (s := k - dm) hsc_l'
          have hdm_eq : dm + (k - dm) = k := by omega
          rw [hdm_eq] at hsh_l
          have hB1 : M + p * p < B := by nlinarith
          refine ⟨lanesLe_add hB1 hsplit.1 hsh_l, ?_⟩
          rw [toPoly_add hB1 hsplit.1 hsh_l, htop_eq]
          have hsh_p : toPoly p k ((p - c) * mtail * B ^ (k - dm)) =
              X ^ (k - dm) * (C ((p - c : ℕ) : ZMod p) * toPoly p dm mtail) := by
            have h1 := toPoly_mul_powB p dm (k - dm) ((p - c) * mtail)
            rw [hdm_eq] at h1
            rw [h1, toPoly_scale hpp_lt hmtail]
          rw [hsh_p]
          have hc_lt : c < p := Nat.mod_lt _ (by omega)
          have hcast_neg : ((p - c : ℕ) : ZMod p) = -((ak : ℕ) : ZMod p) := by
            have h1 : ((p - c : ℕ) : ZMod p) + (c : ZMod p) = 0 := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hc_lt.le, ZMod.natCast_self]
            have h2 : (c : ZMod p) = (ak : ZMod p) := ZMod.natCast_mod ak p
            rw [h2] at h1
            exact eq_neg_of_add_eq_zero_left h1
          rw [hcast_neg]
          refine ⟨C (ak : ZMod p) * X ^ (k - dm), ?_⟩
          have hpow : (X : Polynomial (ZMod p)) ^ k = X ^ (k - dm) * X ^ dm := by rw [← pow_add, Nat.sub_add_cancel hdk]
          rw [hpow]; simp only [map_neg]; ring
        · have hc : ak % p = 0 := Nat.eq_of_beq_eq_true hc0
          refine ⟨lanesLe_mono (by omega) hsplit.1, ?_⟩
          rw [htop_eq]
          have hak0 : (ak : ZMod p) = 0 := by rw [← ZMod.natCast_mod, hc, Nat.cast_zero]
          simp [hak0]
      cases steps with
      | zero =>
          simp only [modPackedGo, Nat.add_sub_cancel, zero_add, one_mul]
          exact ha'_spec
      | succ steps' =>
          have hdk' : dm ≤ k - 1 := by omega
          have hst' : steps' + 1 ≤ (k - 1) + 1 - dm := by omega
          have hk_eq : k - 1 + 1 = k := by omega
          have hB' : (M + p * p) + (steps' + 1) * (p * p) < B := by nlinarith
          have hM_eq : (M + p * p) + (steps' + 1) * (p * p) = M + (steps' + 1 + 1) * (p * p) := by ring
          have hlen_eq : (k - 1) + 1 - (steps' + 1) = k + 1 - (steps' + 1 + 1) := by omega
          have hpk_div : B ^ k / B = B ^ (k - 1) := by
            have hk_pos : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_pos, pow_succ]
            exact Nat.mul_div_cancel _ B_pos
          have hpsh_div : B ^ (k - dm) / B = B ^ (k - 1 - dm) := by
            have hpos : k - dm = (k - 1 - dm) + 1 := by omega
            conv_lhs => rw [hpos, pow_succ]
            exact Nat.mul_div_cancel _ B_pos
          rw [hpk_div, hpsh_div]
          have hih := ih (k - 1) (M + p * p) a' hdk' hst' hB' (by rw [hk_eq]; exact ha'_spec.1)
          rw [hM_eq, hlen_eq, hk_eq] at hih
          refine ⟨hih.1, ?_⟩
          have hsub : toPoly p (k + 1) a - toPoly p (k + 1 - (steps' + 1 + 1))
              (modPackedGo p mtail (steps' + 1) (B ^ (k - 1)) (B ^ (k - 1 - dm)) a') =
              (toPoly p (k + 1) a - toPoly p k a') +
              (toPoly p k a' - toPoly p (k + 1 - (steps' + 1 + 1))
                (modPackedGo p mtail (steps' + 1) (B ^ (k - 1)) (B ^ (k - 1 - dm)) a')) := by ring
          rw [hsub]
          exact dvd_add ha'_spec.2 hih.2

private lemma cleanLanesGo_shift (p : ℕ) :
    ∀ n pi a acc, cleanLanesGo p n pi a acc = acc + pi * cleanLanesGo p n 1 a 0 := by
  intro n
  induction n with
  | zero => intro pi a acc; simp [cleanLanesGo]
  | succ n ih =>
      intro pi a acc
      unfold cleanLanesGo
      rw [ih (pi * B) (a / B), ih (1 * B) (a / B)]; ring

private lemma cleanLanesGo_sound {p : ℕ} (hp : 1 ≤ p) (hpB : p < B) :
    ∀ n a,
    lanesLe (p - 1) n (cleanLanesGo p n 1 a 0) ∧
    toPoly p n (cleanLanesGo p n 1 a 0) = toPoly p n a := by
  intro n
  induction n with
  | zero => intro a; simp [cleanLanesGo, lanesLe, toPoly]
  | succ n ih =>
      intro a
      unfold cleanLanesGo
      rw [cleanLanesGo_shift]
      have hih := ih (a / B)
      set c := (a % B) % p
      have hc : c ≤ p - 1 := by have := Nat.mod_lt (a % B) (by omega : 0 < p); omega
      have hcB : c < B := by omega
      have h0 : 0 + c * 1 + 1 * B * cleanLanesGo p n 1 (a / B) 0 =
          c + cleanLanesGo p n 1 (a / B) 0 * B := by ring
      rw [h0]
      have hmod : (c + cleanLanesGo p n 1 (a / B) 0 * B) % B = c := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcB]
      have hdiv : (c + cleanLanesGo p n 1 (a / B) 0 * B) / B = cleanLanesGo p n 1 (a / B) 0 := by
        rw [Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hcB, zero_add]
      refine ⟨⟨by rw [hmod]; exact hc, by rw [hdiv]; exact hih.1⟩, ?_⟩
      simp only [toPoly, hmod, hdiv, hih.2, c, ZMod.natCast_mod]

private lemma scaleLanesGo_shift (p c : ℕ) :
    ∀ n pi a acc, scaleLanesGo p c n pi a acc = acc + pi * scaleLanesGo p c n 1 a 0 := by
  intro n
  induction n with
  | zero => intro pi a acc; simp [scaleLanesGo]
  | succ n ih =>
      intro pi a acc
      unfold scaleLanesGo
      rw [ih (pi * B) (a / B), ih (1 * B) (a / B)]; ring

private lemma scaleLanesGo_sound {p c : ℕ} (hp : 1 ≤ p) (hpB : p < B) :
    ∀ n a,
    lanesLe (p - 1) n (scaleLanesGo p c n 1 a 0) ∧
    toPoly p n (scaleLanesGo p c n 1 a 0) = C (c : ZMod p) * toPoly p n a := by
  intro n
  induction n with
  | zero => intro a; simp [scaleLanesGo, lanesLe, toPoly]
  | succ n ih =>
      intro a
      unfold scaleLanesGo
      rw [scaleLanesGo_shift]
      have hih := ih (a / B)
      set v := ((a % B) * c) % p
      have hv : v ≤ p - 1 := by have := Nat.mod_lt ((a % B) * c) (by omega : 0 < p); omega
      have hvB : v < B := by omega
      have h0 : 0 + v * 1 + 1 * B * scaleLanesGo p c n 1 (a / B) 0 =
          v + scaleLanesGo p c n 1 (a / B) 0 * B := by ring
      rw [h0]
      have hmod : (v + scaleLanesGo p c n 1 (a / B) 0 * B) % B = v := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvB]
      have hdiv : (v + scaleLanesGo p c n 1 (a / B) 0 * B) / B = scaleLanesGo p c n 1 (a / B) 0 := by
        rw [Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hvB, zero_add]
      refine ⟨⟨by rw [hmod]; exact hv, by rw [hdiv]; exact hih.1⟩, ?_⟩
      simp only [toPoly, hmod, hdiv, hih.2, v, ZMod.natCast_mod, Nat.cast_mul, map_mul]
      ring

private lemma mulModPacked_sound {p dm mtail a b : ℕ}
    (hp : 2 ≤ p) (hp1369 : p ≤ 1369) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 109)
    (hmtail : lanesLe (p - 1) dm mtail)
    (ha : lanesLe (p - 1) dm a) (hb : lanesLe (p - 1) dm b) :
    let r := mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) a b
    lanesLe (p - 1) dm r ∧
    (X ^ dm + toPoly p dm mtail) ∣ (toPoly p dm a * toPoly p dm b - toPoly p dm r) := by
  have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
  have hBmul : dm * (p - 1) * (p - 1) < B := by
    have h1 : p - 1 ≤ 1369 := by omega
    have h2 : dm * (p - 1) * (p - 1) ≤ 109 * 1369 * 1369 :=
      Nat.mul_le_mul (Nat.mul_le_mul hdm75 h1) h1
    have h3 : 109 * 1369 * 1369 < B := by decide
    omega
  have hprod := lanesLe_and_toPoly_mul (p := p) hBmul ha hb
  have hpk : B ^ dm * B ^ (dm - 2) = B ^ (2 * dm - 2) := by rw [← pow_add]; congr 1; omega
  have hsh : dm - 2 = (2 * dm - 2) - dm := by omega
  have hprod_len : lanesLe (dm * (p - 1) * (p - 1)) ((2 * dm - 2) + 1) (a * b) := by
    have hpa : a < p * B ^ (dm - 1) := by
      have hdm_s : dm = (dm - 1) + 1 := by omega
      have hs := lanesLe_split_top (by rwa [← hdm_s] : lanesLe (p - 1) ((dm - 1) + 1) a)
      have hlo := lanesLe_lt_pow (by omega : p - 1 < B) hs.1
      have hdiv := Nat.div_add_mod a (B ^ (dm - 1))
      have hm : B ^ (dm - 1) * (a / B ^ (dm - 1)) ≤ B ^ (dm - 1) * (p - 1) := Nat.mul_le_mul_left _ hs.2
      have hsum : B ^ (dm - 1) * (p - 1) + B ^ (dm - 1) = p * B ^ (dm - 1) := by
        calc B ^ (dm - 1) * (p - 1) + B ^ (dm - 1) = B ^ (dm - 1) * ((p - 1) + 1) := by ring
          _ = p * B ^ (dm - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
      omega
    have hpb : b < p * B ^ (dm - 1) := by
      have hdm_s : dm = (dm - 1) + 1 := by omega
      have hs := lanesLe_split_top (by rwa [← hdm_s] : lanesLe (p - 1) ((dm - 1) + 1) b)
      have hlo := lanesLe_lt_pow (by omega : p - 1 < B) hs.1
      have hdiv := Nat.div_add_mod b (B ^ (dm - 1))
      have hm : B ^ (dm - 1) * (b / B ^ (dm - 1)) ≤ B ^ (dm - 1) * (p - 1) := Nat.mul_le_mul_left _ hs.2
      have hsum : B ^ (dm - 1) * (p - 1) + B ^ (dm - 1) = p * B ^ (dm - 1) := by
        calc B ^ (dm - 1) * (p - 1) + B ^ (dm - 1) = B ^ (dm - 1) * ((p - 1) + 1) := by ring
          _ = p * B ^ (dm - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
      omega
    have hmul_lt : a * b < (p * B ^ (dm - 1)) * (p * B ^ (dm - 1)) := Nat.mul_lt_mul'' hpa hpb
    have hppB : p * p < B := by
      have : p * p ≤ 1369 * 1369 := by nlinarith
      have : 1369 * 1369 < B := by decide
      omega
    have hpow_eq : (p * B ^ (dm - 1)) * (p * B ^ (dm - 1)) = (p * p) * B ^ (2 * dm - 2) := by
      have : (dm - 1) + (dm - 1) = 2 * dm - 2 := by omega
      calc (p * B ^ (dm - 1)) * (p * B ^ (dm - 1))
          = (p * p) * (B ^ (dm - 1) * B ^ (dm - 1)) := by ring
        _ = (p * p) * B ^ ((dm - 1) + (dm - 1)) := by rw [pow_add]
        _ = (p * p) * B ^ (2 * dm - 2) := by rw [this]
    have hpow_lt : (p * p) * B ^ (2 * dm - 2) < B ^ (2 * dm - 1) := by
      have : 2 * dm - 1 = (2 * dm - 2) + 1 := by omega
      rw [this, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hppB (pow_pos B_pos _)
    have hlt_ab : a * b < B ^ (2 * dm - 1) := lt_trans hmul_lt (hpow_eq ▸ hpow_lt)
    have h2dm : dm + dm = (2 * dm - 1) + 1 := by omega
    have hsp := lanesLe_split_top (by rw [← h2dm]; exact hprod.1 : lanesLe (dm * (p - 1) * (p - 1)) ((2 * dm - 1) + 1) (a * b))
    have hidx : (2 * dm - 2) + 1 = 2 * dm - 1 := by omega
    rw [hidx, ← Nat.mod_eq_of_lt hlt_ab]
    exact hsp.1
  have hBmod : dm * (p - 1) * (p - 1) + (dm - 1) * (p * p) < B := by
    have h1 : p - 1 ≤ 1369 := by omega
    have ha1 : dm * (p - 1) * (p - 1) ≤ 109 * 1369 * 1369 := Nat.mul_le_mul (Nat.mul_le_mul hdm75 h1) h1
    have ha2 : (dm - 1) * (p * p) ≤ 109 * (1369 * 1369) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp1369 hp1369)
    have h3 : 109 * 1369 * 1369 + 109 * (1369 * 1369) < B := by decide
    omega
  have hmod := modPackedGo_sound hp hmtail (dm - 1) (2 * dm - 2) (dm * (p - 1) * (p - 1)) (a * b)
    (by omega) (by omega) hBmod hprod_len
  have hcl := cleanLanesGo_sound (p := p) (by omega) hpB dm
    (modPackedGo p mtail (dm - 1) (B ^ (2 * dm - 2)) (B ^ ((2 * dm - 2) - dm)) (a * b))
  have hdm_sub : (2 * dm - 2) + 1 - (dm - 1) = dm := by omega
  have hprod_poly : toPoly p ((2 * dm - 2) + 1) (a * b) = toPoly p dm a * toPoly p dm b := by
    have h2dm : dm + dm = ((2 * dm - 2) + 1) + 1 := by omega
    rw [← hprod.2, h2dm]
    exact (toPoly_succ_of_lanesLe hprod_len).symm
  dsimp only [mulModPacked, modPacked]
  rw [hpk, hsh]
  refine ⟨hcl.1, ?_⟩
  rw [hcl.2, ← hprod_poly]
  simpa [hdm_sub] using hmod.2

private lemma powModPackedGo_sound {p dm mtail : ℕ}
    (hp : 2 ≤ p) (hp1369 : p ≤ 1369) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 109)
    (hmtail : lanesLe (p - 1) dm mtail) :
    ∀ fuel b e acc, e < 2 ^ fuel →
    lanesLe (p - 1) dm b → lanesLe (p - 1) dm acc →
    let r := powModPackedGo p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) fuel b e acc
    lanesLe (p - 1) dm r ∧
    (X ^ dm + toPoly p dm mtail) ∣
      (toPoly p dm acc * (toPoly p dm b) ^ e - toPoly p dm r) := by
  intro fuel
  induction fuel with
  | zero =>
      intro b e acc he _ hacc
      have he0 : e = 0 := Nat.lt_one_iff.mp (by simpa using he)
      subst he0
      exact ⟨hacc, by simp [powModPackedGo]⟩
  | succ fuel ih =>
      intro b e acc he hb hacc
      unfold powModPackedGo
      cases h0 : Nat.beq e 0
      · set acc' := match Nat.beq (e % 2) 1 with
          | true => mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) acc b
          | false => acc
        have hacc'_spec :
            lanesLe (p - 1) dm acc' ∧
            (X ^ dm + toPoly p dm mtail) ∣
              (toPoly p dm acc * (toPoly p dm b) ^ (e % 2) - toPoly p dm acc') := by
          dsimp only [acc']
          cases h1 : Nat.beq (e % 2) 1
          · have hmod : e % 2 = 0 := by have := Nat.ne_of_beq_eq_false h1; omega
            simp [hmod, hacc]
          · have hmod : e % 2 = 1 := Nat.eq_of_beq_eq_true h1
            rw [hmod, pow_one]
            exact mulModPacked_sound hp hp1369 hdm2 hdm75 hmtail hacc hb
        cases hhalf0 : Nat.beq (e / 2) 0
        · have hhalf_lt : e / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
            omega
          have hsq := mulModPacked_sound hp hp1369 hdm2 hdm75 hmtail hb hb
          have hih := ih _ (e / 2) acc' hhalf_lt hsq.1 hacc'_spec.1
          refine ⟨hih.1, ?_⟩
          set M := X ^ dm + toPoly p dm mtail
          set b' := mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) b b
          set r := powModPackedGo p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) fuel b' (e / 2) acc'
          have hpow_dvd : M ∣ ((toPoly p dm b * toPoly p dm b) ^ (e / 2) - (toPoly p dm b') ^ (e / 2)) :=
            dvd_trans hsq.2 (sub_dvd_pow_sub_pow _ _ _)
          have hdiv_eq : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
          have hpow_split : (toPoly p dm b) ^ e =
              (toPoly p dm b) ^ (e % 2) * (toPoly p dm b * toPoly p dm b) ^ (e / 2) := by
            conv_lhs => rw [hdiv_eq, pow_add, mul_comm 2, pow_mul, sq]
            ring
          have hring : ∀ (A E1 B1 A' B2 R : Polynomial (ZMod p)),
              A * (E1 * B1) - R = (A * E1 - A') * B1 + A' * (B1 - B2) + (A' * B2 - R) := fun _ _ _ _ _ _ => by ring
          have hdecomp : toPoly p dm acc * (toPoly p dm b) ^ e - toPoly p dm r =
              (toPoly p dm acc * (toPoly p dm b) ^ (e % 2) - toPoly p dm acc') *
                (toPoly p dm b * toPoly p dm b) ^ (e / 2) +
              toPoly p dm acc' * ((toPoly p dm b * toPoly p dm b) ^ (e / 2) - (toPoly p dm b') ^ (e / 2)) +
              (toPoly p dm acc' * (toPoly p dm b') ^ (e / 2) - toPoly p dm r) := by
            rw [hpow_split]
            exact hring _ _ _ _ _ _
          rw [hdecomp]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_left hacc'_spec.2 _)
            (dvd_mul_of_dvd_right hpow_dvd _)) hih.2
        · have hediv : e / 2 = 0 := Nat.eq_of_beq_eq_true hhalf0
          have he_mod : e = e % 2 := by omega
          simpa [← he_mod] using hacc'_spec
      · have he0 : e = 0 := Nat.eq_of_beq_eq_true h0
        subst he0; simp [hacc]

private lemma subXPacked_sound {p dm a : ℕ} (hp : 2 ≤ p) (hp1369 : p ≤ 1369) (hdm2 : 2 ≤ dm)
    (ha : lanesLe (p - 1) dm a) :
    lanesLe (p - 1) dm (subXPacked p a) ∧
    toPoly p dm (subXPacked p a) = toPoly p dm a - X := by
  have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
  obtain ⟨k, rfl⟩ : ∃ k, dm = k + 2 := ⟨dm - 2, by omega⟩
  have ha0 : a % B ≤ p - 1 := ha.1
  have ha1 : (a / B) % B ≤ p - 1 := ha.2.1
  have ha2 : lanesLe (p - 1) k (a / B / B) := ha.2.2
  set c0 := a % B
  set c1 := (a / B) % B
  set hi := a / B / B
  have ha_eq : a = c0 + c1 * B + hi * B * B := by
    have h1 := Nat.div_add_mod a B
    have h2 := Nat.div_add_mod (a / B) B
    calc a = B * (a / B) + c0 := h1.symm
      _ = B * (B * hi + c1) + c0 := by rw [← h2]
      _ = c0 + c1 * B + hi * B * B := by ring
  have hc1' : (c1 + p - 1) % p ≤ p - 1 := by have := Nat.mod_lt (c1 + p - 1) (by omega : 0 < p); omega
  have hc1'B : (c1 + p - 1) % p < B := by omega
  have hc0B : c0 < B := by omega
  have hsub_eq : subXPacked p a = c0 + ((c1 + p - 1) % p) * B + hi * B * B := by
    dsimp only [subXPacked]
    have hno1 : a - c1 * B = c0 + hi * B * B := by omega
    rw [hno1]; ring
  have hmod0 : (subXPacked p a) % B = c0 := by
    rw [hsub_eq]
    have : c0 + ((c1 + p - 1) % p) * B + hi * B * B = c0 + ((c1 + p - 1) % p + hi * B) * B := by ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0B]
  have hdiv1 : (subXPacked p a) / B = (c1 + p - 1) % p + hi * B := by
    rw [hsub_eq]
    have : c0 + ((c1 + p - 1) % p) * B + hi * B * B = c0 + ((c1 + p - 1) % p + hi * B) * B := by ring
    rw [this, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hc0B, zero_add]
  have hmod1 : ((subXPacked p a) / B) % B = (c1 + p - 1) % p := by
    rw [hdiv1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1'B]
  have hdiv2 : (subXPacked p a) / B / B = hi := by
    rw [hdiv1, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hc1'B, zero_add]
  refine ⟨⟨by rw [hmod0]; exact ha0, by rw [hmod1]; exact hc1', by rw [hdiv2]; exact ha2⟩, ?_⟩
  simp only [toPoly, hmod0, hmod1, hdiv2]
  have hcast : (((c1 + p - 1) % p : ℕ) : ZMod p) = (c1 : ZMod p) - 1 := by
    rw [ZMod.natCast_mod]
    have hge : 1 ≤ c1 + p := by omega
    rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
  rw [hcast]
  change C (c0 : ZMod p) + X * (C ((c1 : ZMod p) - 1) + X * toPoly p k hi) =
    C (c0 : ZMod p) + X * (C (c1 : ZMod p) + X * toPoly p k hi) - X
  simp only [map_sub, map_one]; ring

private lemma prodDiffGo_sound {p dm mtail : ℕ}
    (hp : 2 ≤ p) (hp1369 : p ≤ 1369) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 109)
    (hmtail : lanesLe (p - 1) dm mtail) :
    ∀ d k xp acc,
    lanesLe (p - 1) dm xp → lanesLe (p - 1) dm acc →
    (X ^ dm + toPoly p dm mtail) ∣ (X ^ (p ^ k) - toPoly p dm xp) →
    let pr := prodDiffGo p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) d xp acc
    lanesLe (p - 1) dm pr ∧
    (X ^ dm + toPoly p dm mtail) ∣
      (toPoly p dm acc * (∏ i ∈ Finset.Icc (k + 1) (k + d), (X ^ (p ^ i) - X)) - toPoly p dm pr) := by
  intro d
  induction d with
  | zero =>
      intro k xp acc _ hacc _
      exact ⟨hacc, by simp [prodDiffGo]⟩
  | succ d ih =>
      intro k xp acc hxp hacc hxp_dvd
      unfold prodDiffGo
      set pkStart := B ^ dm * B ^ (dm - 2)
      set pshStart := B ^ (dm - 2)
      set M := X ^ dm + toPoly p dm mtail
      have h1 : lanesLe (p - 1) dm 1 := by
        cases dm with
        | zero => omega
        | succ dm' =>
            have h1B : 1 < B := by decide
            exact ⟨by rw [Nat.mod_eq_of_lt h1B]; omega, by rw [Nat.div_eq_of_lt h1B]; exact lanesLe_zero _ _⟩
      set xp' := powModPacked p dm mtail pkStart pshStart xp p
      have hpow : lanesLe (p - 1) dm xp' ∧ M ∣ ((toPoly p dm xp) ^ p - toPoly p dm xp') := by
        have hgo := powModPackedGo_sound hp hp1369 hdm2 hdm75 hmtail 11 xp p 1 (by omega) hxp h1
        have hto1 : toPoly p dm 1 = 1 := by
          cases dm with
          | zero => omega
          | succ dm' =>
              have h1B : 1 < B := by decide
              simp [toPoly, Nat.mod_eq_of_lt h1B, Nat.div_eq_of_lt h1B, toPoly_zero]
        rw [hto1, one_mul] at hgo
        exact hgo
      have hxp'_dvd : M ∣ (X ^ (p ^ (k + 1)) - toPoly p dm xp') := by
        have h1' : M ∣ ((X ^ (p ^ k)) ^ p - (toPoly p dm xp) ^ p) :=
          dvd_trans hxp_dvd (sub_dvd_pow_sub_pow _ _ _)
        have h2' : ((X : Polynomial (ZMod p)) ^ (p ^ k)) ^ p = X ^ (p ^ (k + 1)) := by
          rw [← pow_mul, ← pow_succ]
        rw [h2'] at h1'
        have h3' : X ^ (p ^ (k + 1)) - toPoly p dm xp' =
            (X ^ (p ^ (k + 1)) - (toPoly p dm xp) ^ p) + ((toPoly p dm xp) ^ p - toPoly p dm xp') := by ring
        rw [h3']
        exact dvd_add h1' hpow.2
      set diff := subXPacked p xp'
      have hdiff : lanesLe (p - 1) dm diff ∧ toPoly p dm diff = toPoly p dm xp' - X :=
        subXPacked_sound hp hp1369 hdm2 hpow.1
      set acc' := mulModPacked p dm mtail pkStart pshStart acc diff
      have hmul : lanesLe (p - 1) dm acc' ∧ M ∣ (toPoly p dm acc * toPoly p dm diff - toPoly p dm acc') :=
        mulModPacked_sound hp hp1369 hdm2 hdm75 hmtail hacc hdiff.1
      set pr := prodDiffGo p dm mtail pkStart pshStart d xp' acc'
      have hih : lanesLe (p - 1) dm pr ∧
          M ∣ (toPoly p dm acc' * (∏ i ∈ Finset.Icc (k + 1 + 1) (k + 1 + d), ((X : Polynomial (ZMod p)) ^ (p ^ i) - X)) - toPoly p dm pr) :=
        ih (k + 1) xp' acc' hpow.1 hmul.1 hxp'_dvd
      refine ⟨hih.1, ?_⟩
      have hprod_split : ∏ i ∈ Finset.Icc (k + 1) (k + (d + 1)), ((X : Polynomial (ZMod p)) ^ (p ^ i) - X) =
          ((X : Polynomial (ZMod p)) ^ (p ^ (k + 1)) - X) *
            ∏ i ∈ Finset.Icc (k + 1 + 1) (k + 1 + d), ((X : Polynomial (ZMod p)) ^ (p ^ i) - X) := by
        have hset : Finset.Icc (k + 1) (k + (d + 1)) =
            insert (k + 1) (Finset.Icc (k + 1 + 1) (k + 1 + d)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hset, Finset.prod_insert]
        simp only [Finset.mem_Icc]; omega
      rw [hprod_split]
      set P : Polynomial (ZMod p) := ∏ i ∈ Finset.Icc (k + 1 + 1) (k + 1 + d), ((X : Polynomial (ZMod p)) ^ (p ^ i) - X)
      have hdiff_dvd : M ∣ ((X ^ (p ^ (k + 1)) - X) - toPoly p dm diff) := by
        rw [hdiff.2]
        have : ((X : Polynomial (ZMod p)) ^ (p ^ (k + 1)) - X) - (toPoly p dm xp' - X) = X ^ (p ^ (k + 1)) - toPoly p dm xp' := by ring
        rw [this]; exact hxp'_dvd
      have hring : ∀ (A B1 B2 C D E : Polynomial (ZMod p)),
          A * (B1 * E) - D = A * (B1 - B2) * E + (A * B2 - C) * E + (C * E - D) := fun _ _ _ _ _ _ => by ring
      have hdecomp : toPoly p dm acc * (((X : Polynomial (ZMod p)) ^ (p ^ (k + 1)) - X) * P) - toPoly p dm pr =
          toPoly p dm acc * (((X : Polynomial (ZMod p)) ^ (p ^ (k + 1)) - X) - toPoly p dm diff) * P +
          (toPoly p dm acc * toPoly p dm diff - toPoly p dm acc') * P +
          (toPoly p dm acc' * P - toPoly p dm pr) := hring _ _ _ _ _ _
      rw [hdecomp]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiff_dvd _) _)
        (dvd_mul_of_dvd_left hmul.2 _)) hih.2

private lemma topLaneGo_succ (n k pk a : ℕ) :
    topLaneGo (n + 1) k pk a =
      match Nat.beq (a / pk) 0 with
      | true => topLaneGo n (k - 1) (pk / B) a
      | false => k := rfl

private lemma topLaneGo_spec {M : ℕ} (_hM : M < B) :
    ∀ k a, lanesLe M (k + 1) a → a ≠ 0 →
    topLaneGo (k + 1) k (B ^ k) a ≤ k ∧
    a / B ^ (topLaneGo (k + 1) k (B ^ k) a) ≠ 0 ∧
    lanesLe M (topLaneGo (k + 1) k (B ^ k) a + 1) a := by
  intro k
  induction k with
  | zero =>
      intro a ha hne
      have hbeq : Nat.beq (a / B ^ 0) 0 = false := by
        simp only [pow_zero, Nat.div_one]
        cases h : Nat.beq a 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hne
      have hval : topLaneGo 1 0 (B ^ 0) a = 0 := by
        rw [topLaneGo_succ, hbeq]
      rw [hval, pow_zero, Nat.div_one]
      exact ⟨le_rfl, hne, ha⟩
  | succ k ih =>
      intro a ha hne
      cases h0 : Nat.beq (a / B ^ (k + 1)) 0
      · have hval : topLaneGo (k + 2) (k + 1) (B ^ (k + 1)) a = k + 1 := by
          rw [topLaneGo_succ, h0]
        rw [hval]
        exact ⟨le_rfl, Nat.ne_of_beq_eq_false h0, ha⟩
      · have hdiv0 : a / B ^ (k + 1) = 0 := Nat.eq_of_beq_eq_true h0
        have hlt : a < B ^ (k + 1) := Nat.lt_of_div_eq_zero (pow_pos B_pos _) hdiv0
        have hsp := lanesLe_split_top ha
        have ha' : lanesLe M (k + 1) a := by simpa [Nat.mod_eq_of_lt hlt] using hsp.1
        have hpk_div : B ^ (k + 1) / B = B ^ k := by rw [pow_succ, Nat.mul_div_cancel _ B_pos]
        have hval : topLaneGo (k + 2) (k + 1) (B ^ (k + 1)) a = topLaneGo (k + 1) k (B ^ k) a := by
          rw [topLaneGo_succ, h0, Nat.add_sub_cancel, hpk_div]
        rw [hval]
        have hres := ih a ha' hne
        exact ⟨le_trans hres.1 (Nat.le_succ k), hres.2.1, hres.2.2⟩

private lemma modGeneralPacked_sound {p maxDeg a b : ℕ}
    (hp : p.Prime) (hp1369 : p ≤ 1369) (hmax : maxDeg ≤ 109)
    (ha : lanesLe (p - 1) (maxDeg + 1) a) (hb : lanesLe (p - 1) (maxDeg + 1) b) :
    let r := modGeneralPacked p maxDeg (B ^ maxDeg) a b
    lanesLe (p - 1) (maxDeg + 1) r ∧
    toPoly p (maxDeg + 1) b ∣ (toPoly p (maxDeg + 1) a - toPoly p (maxDeg + 1) r) := by
  have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
  have hp2 : 2 ≤ p := hp.two_le
  have hring1 : ∀ (x y : ZMod p) (P : Polynomial (ZMod p)),
      C x * (C y * P) = C (y * x) * P := fun _ _ _ => by simp only [map_mul]; ring
  have hring2 : ∀ (x y : ZMod p) (P Q : Polynomial (ZMod p)),
      C x * P * (C y * Q) = C (y * x) * (P * Q) := fun _ _ _ _ => by simp only [map_mul]; ring
  dsimp only
  unfold modGeneralPacked
  cases hb0 : Nat.beq b 0
  · dsimp only
    have hbne : b ≠ 0 := Nat.ne_of_beq_eq_false hb0
    have hdb := topLaneGo_spec (by omega : p - 1 < B) maxDeg b hb hbne
    set db := topLaneGo (maxDeg + 1) maxDeg (B ^ maxDeg) b
    set da := topLaneGo (maxDeg + 1) maxDeg (B ^ maxDeg) a
    have hba : a = 0 ∨ (da ≤ maxDeg ∧ a / B ^ da ≠ 0 ∧ lanesLe (p - 1) (da + 1) a) := by
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · exact Or.inr (topLaneGo_spec (by omega : p - 1 < B) maxDeg a ha ha0)
    -- Helper: b as scalar multiple of monic X^db + btail
    set lb := b / B ^ db
    set inv := powModNat lb (p - 2) p
    set btail := scaleLanesGo p inv db 1 b 0
    have hlb_le : lb ≤ p - 1 := (lanesLe_split_top hdb.2.2).2
    have hlb_pos : 0 < lb := Nat.pos_of_ne_zero hdb.2.1
    have hlb_ne : (lb : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ lb := (ZMod.natCast_eq_zero_iff lb p).mp h0
      have := Nat.le_of_dvd hlb_pos hdvd
      omega
    have hinv_mul := powModNat_inv hp hp1369 hlb_ne
    have hbtail_spec := scaleLanesGo_sound (p := p) (c := inv) (by omega) hpB db b
    have hbtail_eq : toPoly p db btail = C (inv : ZMod p) * toPoly p db (b % B ^ db) := by
      rw [hbtail_spec.2]
      have hsp := lanesLe_split_top hdb.2.2
      have : ∀ k n, toPoly p k (n % B ^ k) = toPoly p k n := by
        intro k
        induction k with
        | zero => intro n; simp [toPoly]
        | succ k ih =>
            intro n
            have hm1 : (n % B ^ (k + 1)) % B = n % B := by rw [pow_succ', Nat.mod_mul_right_mod]
            have hm2 : (n % B ^ (k + 1)) / B = (n / B) % B ^ k := by rw [pow_succ', Nat.mod_mul_right_div_self]
            simp only [toPoly, hm1, hm2, ih]
      rw [this]
    have hb_assoc : toPoly p (maxDeg + 1) b =
        C (lb : ZMod p) * (X ^ db + toPoly p db btail) := by
      rw [toPoly_le_of_lanesLe (by omega : db + 1 ≤ maxDeg + 1) hdb.2.2,
        toPoly_split_top hdb.2.2, hbtail_eq]
      have h1 : C (lb : ZMod p) * (C (inv : ZMod p) * toPoly p db (b % B ^ db)) =
          C ((inv : ZMod p) * (lb : ZMod p)) * toPoly p db (b % B ^ db) := hring1 _ _ _
      rw [mul_add, h1, hinv_mul, map_one, one_mul, add_comm]
    -- Now case split on da vs db
    cases hle : Nat.ble da db
    · dsimp only -- da > db
      have hgt : db < da := by
        have : ¬ da ≤ db := by intro h; have ht := Nat.ble_eq_true_of_le h; rw [hle] at ht; exact Bool.false_ne_true ht
        omega
      have ha_spec : da ≤ maxDeg ∧ lanesLe (p - 1) (da + 1) a := by
        rcases hba with rfl | h
        · have : da = 0 := by
            have : ∀ n k pk, topLaneGo n k pk 0 = 0 := by
              intro n; induction n with
              | zero => intros; rfl
              | succ n ih => intro k pk; rw [topLaneGo_succ, Nat.zero_div]; exact ih _ _
            exact this _ _ _
          omega
        · exact ⟨h.1, h.2.2⟩
      have hBmod : (p - 1) + (da + 1 - db) * (p * p) < B := by
        have h1 : (da + 1 - db) * (p * p) ≤ 110 * (1369 * 1369) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp1369 hp1369)
        have h2 : 1369 + 110 * (1369 * 1369) < B := by decide
        omega
      simp only [powB_eq]
      have hmod := modPackedGo_sound hp2 hbtail_spec.1 (da + 1 - db) da (p - 1) a
        (by omega) (by omega) hBmod ha_spec.2
      have hcl := cleanLanesGo_sound (p := p) (by omega) hpB db
        (modPackedGo p btail (da + 1 - db) (B ^ da) (B ^ (da - db)) a)
      have hlen_eq : da + 1 - (da + 1 - db) = db := by omega
      refine ⟨lanesLe_le (by omega : db ≤ maxDeg + 1) hcl.1, ?_⟩
      rw [toPoly_le_of_lanesLe (by omega : da + 1 ≤ maxDeg + 1) ha_spec.2,
        toPoly_le_of_lanesLe (by omega : db ≤ maxDeg + 1) hcl.1, hcl.2, hb_assoc]
      have hdiv_monic : (X ^ db + toPoly p db btail) ∣
          (toPoly p (da + 1) a - toPoly p db (modPackedGo p btail (da + 1 - db) (B ^ da) (B ^ (da - db)) a)) := by
        have hm2 := hmod.2
        rw [hlen_eq] at hm2
        exact hm2
      obtain ⟨q, hq⟩ := hdiv_monic
      refine ⟨C (inv : ZMod p) * q, ?_⟩
      rw [hq]; symm
      calc C (lb : ZMod p) * (X ^ db + toPoly p db btail) * (C (inv : ZMod p) * q)
          = C ((inv : ZMod p) * (lb : ZMod p)) * ((X ^ db + toPoly p db btail) * q) := hring2 _ _ _ _
        _ = (X ^ db + toPoly p db btail) * q := by rw [hinv_mul, map_one, one_mul]
    · dsimp only
      cases heq : Nat.beq da db
      · dsimp only; exact ⟨ha, by simp⟩
      · dsimp only
        have hda_eq : da = db := Nat.eq_of_beq_eq_true heq
        have ha_lanes : lanesLe (p - 1) (db + 1) a := by
          rcases hba with rfl | h
          · exact lanesLe_zero _ _
          · rw [← hda_eq]; exact h.2.2
        have hBmod : (p - 1) + 1 * (p * p) < B := by
          have h1 : p * p ≤ 1369 * 1369 := Nat.mul_le_mul hp1369 hp1369
          have h2 : 1369 + 1369 * 1369 < B := by decide
          omega
        simp only [powB_eq]
        have hmod := modPackedGo_sound hp2 hbtail_spec.1 1 db (p - 1) a
          le_rfl (by omega) hBmod ha_lanes
        have hcl := cleanLanesGo_sound (p := p) (by omega) hpB db
          (modPackedGo p btail 1 (B ^ db) 1 a)
        have hpow0 : B ^ (db - db) = 1 := by simp
        rw [hpow0] at hmod
        refine ⟨lanesLe_le (by omega : db ≤ maxDeg + 1) hcl.1, ?_⟩
        rw [toPoly_le_of_lanesLe (by omega : db + 1 ≤ maxDeg + 1) ha_lanes,
          toPoly_le_of_lanesLe (by omega : db ≤ maxDeg + 1) hcl.1, hcl.2, hb_assoc]
        have hm2 := hmod.2
        simp only [Nat.add_sub_cancel] at hm2
        obtain ⟨q, hq⟩ := hm2
        refine ⟨C (inv : ZMod p) * q, ?_⟩
        rw [hq]; symm
        calc C (lb : ZMod p) * (X ^ db + toPoly p db btail) * (C (inv : ZMod p) * q)
            = C ((inv : ZMod p) * (lb : ZMod p)) * ((X ^ db + toPoly p db btail) * q) := hring2 _ _ _ _
          _ = (X ^ db + toPoly p db btail) * q := by rw [hinv_mul, map_one, one_mul]
  · dsimp only; exact ⟨ha, by simp⟩

private lemma gcdPacked_succ (p maxDeg pkMax fuel a b : ℕ) :
    gcdPacked p maxDeg pkMax (fuel + 1) a b =
      match Nat.beq b 0 with
      | true => a
      | false => gcdPacked p maxDeg pkMax fuel b (modGeneralPacked p maxDeg pkMax a b) := rfl

private lemma gcdPacked_sound {p maxDeg : ℕ} (hp : p.Prime) (hp1369 : p ≤ 1369) (hmax : maxDeg ≤ 109) :
    ∀ fuel a b,
    lanesLe (p - 1) (maxDeg + 1) a → lanesLe (p - 1) (maxDeg + 1) b →
    gcdPacked p maxDeg (B ^ maxDeg) fuel a b ≠ 0 →
    gcdPacked p maxDeg (B ^ maxDeg) fuel a b / B = 0 →
    IsCoprime (toPoly p (maxDeg + 1) a) (toPoly p (maxDeg + 1) b) := by
  have : Fact p.Prime := ⟨hp⟩
  intro fuel
  induction fuel with
  | zero =>
      intro a b ha _ hne hdiv0
      change a ≠ 0 at hne
      change a / B = 0 at hdiv0
      have ha_lt : a < B := Nat.lt_of_div_eq_zero B_pos hdiv0
      have ha_le : a ≤ p - 1 := by simpa [Nat.mod_eq_of_lt ha_lt] using ha.1
      have ha_pos : 0 < a := Nat.pos_of_ne_zero hne
      have ha_ne : (a : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff a p).mp h0)
        omega
      have hta : toPoly p (maxDeg + 1) a = C (a : ZMod p) := by
        simp [toPoly, Nat.mod_eq_of_lt ha_lt, hdiv0, toPoly_zero]
      rw [hta]
      exact ⟨C (a : ZMod p)⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ ha_ne, map_one, zero_mul, add_zero]⟩
  | succ fuel ih =>
      intro a b ha hb hne hdiv0
      rw [gcdPacked_succ] at hne hdiv0
      cases hb0 : Nat.beq b 0
      · rw [hb0] at hne hdiv0; dsimp only at hne hdiv0
        have hmod := modGeneralPacked_sound hp hp1369 hmax ha hb
        have hcop := ih b (modGeneralPacked p maxDeg (B ^ maxDeg) a b) hb hmod.1 hne hdiv0
        obtain ⟨q, hq⟩ := hmod.2
        have ha_eq : toPoly p (maxDeg + 1) a =
            toPoly p (maxDeg + 1) (modGeneralPacked p maxDeg (B ^ maxDeg) a b) +
            toPoly p (maxDeg + 1) b * q := by linear_combination hq
        rw [ha_eq]
        obtain ⟨u, v, huv⟩ := hcop
        exact ⟨v, u - v * q, by linear_combination huv⟩
      · rw [hb0] at hne hdiv0; dsimp only at hne hdiv0
        have ha_lt : a < B := Nat.lt_of_div_eq_zero B_pos hdiv0
        have ha_le : a ≤ p - 1 := by simpa [Nat.mod_eq_of_lt ha_lt] using ha.1
        have ha_pos : 0 < a := Nat.pos_of_ne_zero hne
        have ha_ne : (a : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd ha_pos ((ZMod.natCast_eq_zero_iff a p).mp h0)
          omega
        have hta : toPoly p (maxDeg + 1) a = C (a : ZMod p) := by
          simp [toPoly, Nat.mod_eq_of_lt ha_lt, hdiv0, toPoly_zero]
        rw [hta]
        exact ⟨C (a : ZMod p)⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ ha_ne, map_one, zero_mul, add_zero]⟩

/-! ### Part 4: Finite-field irreducibility & no-small-factor certificate soundness -/

private lemma irred_dvd_X_pow_sub_X {p : ℕ} [Fact p.Prime] {q : Polynomial (ZMod p)}
    (hq : Irreducible q) :
    q ∣ X ^ (p ^ q.natDegree) - X := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let pb := AdjoinRoot.powerBasis hq.ne_zero
  let _ : Fintype (AdjoinRoot q) := Fintype.ofEquiv (Fin pb.dim → ZMod p) pb.basis.equivFun.toEquiv.symm
  have hcard : Fintype.card (AdjoinRoot q) = p ^ q.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rfl
  have hpow : pb.gen ^ (p ^ q.natDegree) = pb.gen := by
    rw [← hcard]
    exact FiniteField.pow_card pb.gen
  have hmk : AdjoinRoot.mk q (X ^ (p ^ q.natDegree) - X) = 0 := by
    rw [← AdjoinRoot.aeval_eq]
    have hgen : AdjoinRoot.root q = pb.gen := rfl
    rw [hgen]
    simp [hpow]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)

private lemma add_powB_lanes {M dm mtail : ℕ} (hM : 1 ≤ M) (hmtail : lanesLe M dm mtail) :
    lanesLe M (dm + 1) (mtail + B ^ dm) := by
  induction dm generalizing mtail with
  | zero =>
      simp only [lanesLe] at hmtail; subst hmtail
      exact ⟨by rw [zero_add, pow_zero, Nat.mod_eq_of_lt (by decide : 1 < B)]; exact hM,
        by rw [zero_add, pow_zero, Nat.div_eq_of_lt (by decide : 1 < B)]; rfl⟩
  | succ k ih =>
      have hm_mod : (mtail + B ^ (k + 1)) % B = mtail % B := by
        rw [pow_succ, Nat.add_mul_mod_self_right]
      have hm_div : (mtail + B ^ (k + 1)) / B = mtail / B + B ^ k := by
        rw [pow_succ, Nat.add_mul_div_right _ _ B_pos]
      exact ⟨by rw [hm_mod]; exact hmtail.1, by rw [hm_div]; exact ih hmtail.2⟩

private lemma add_powB_toPoly {p M dm mtail : ℕ} (hM : 1 ≤ M) (hMB : M < B)
    (hmtail : lanesLe M dm mtail) :
    toPoly p (dm + 1) (mtail + B ^ dm) = X ^ dm + toPoly p dm mtail := by
  have hlt : mtail < B ^ dm := lanesLe_lt_pow hMB hmtail
  have hlanes := add_powB_lanes hM hmtail
  have hsp := toPoly_split_top (p := p) hlanes
  have hmod : (mtail + B ^ dm) % B ^ dm = mtail := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hdiv : (mtail + B ^ dm) / B ^ dm = 1 := by
    rw [Nat.add_div_right _ (pow_pos B_pos _), Nat.div_eq_of_lt hlt, zero_add]
  rw [hmod, hdiv, Nat.cast_one, map_one, one_mul] at hsp
  rw [hsp, add_comm]

private lemma checkNoFactorPacked_sound {p dlim dm hFull mtail : ℕ}
    (hp : p.Prime) (hp1369 : p ≤ 1369)
    (hmtail : lanesLe (p - 1) dm mtail)
    (hfull : hFull = mtail + B ^ dm)
    (hck : checkNoFactorPacked p dlim dm hFull mtail = true) :
    ∀ q : Polynomial (ZMod p), Irreducible q → q ∣ (X ^ dm + toPoly p dm mtail) →
    dlim < q.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  intro q hq hqdvd
  have hqdeg : 1 ≤ q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hqC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hcne : q.coeff 0 ≠ 0 := by intro h; apply hq.ne_zero; rw [hqC, h, map_zero]
    exact hq.not_isUnit (by rw [hqC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcne))
  unfold checkNoFactorPacked at hck
  cases hd0 : Nat.beq dlim 0
  · rw [hd0] at hck
    cases hdm : Nat.ble 2 dm && Nat.ble dm 109
    · rw [hdm] at hck; simp at hck
    · rw [hdm] at hck
      have ⟨hd1, hd2⟩ := Bool.and_eq_true_iff.mp hdm
      have hdm2 : 2 ≤ dm := Nat.le_of_ble_eq_true hd1
      have hdm75 : dm ≤ 109 := Nat.le_of_ble_eq_true hd2
      have hp2 : 2 ≤ p := hp.two_le
      have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
      have hB_lanes : lanesLe (p - 1) dm B := by
        obtain ⟨k, rfl⟩ : ∃ k, dm = k + 2 := ⟨dm - 2, by omega⟩
        refine ⟨by simp, ?_, ?_⟩
        · rw [Nat.div_self B_pos, Nat.mod_eq_of_lt (by decide : 1 < B)]; omega
        · rw [Nat.div_self B_pos, Nat.div_eq_of_lt (by decide : 1 < B)]; exact lanesLe_zero _ _
      have h1_lanes : lanesLe (p - 1) dm 1 := by
        cases dm with
        | zero => omega
        | succ dm' =>
            exact ⟨by rw [Nat.mod_eq_of_lt (by decide : 1 < B)]; omega,
              by rw [Nat.div_eq_of_lt (by decide : 1 < B)]; exact lanesLe_zero _ _⟩
      have hB_poly : toPoly p dm B = X := by
        obtain ⟨k, rfl⟩ : ∃ k, dm = k + 2 := ⟨dm - 2, by omega⟩
        simp [toPoly, Nat.div_self B_pos, Nat.mod_eq_of_lt (by decide : 1 < B),
          Nat.div_eq_of_lt (by decide : 1 < B), toPoly_zero]
      have h1_poly : toPoly p dm 1 = 1 := by
        cases dm with
        | zero => omega
        | succ dm' =>
            simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B),
              Nat.div_eq_of_lt (by decide : 1 < B), toPoly_zero]
      have hprod := prodDiffGo_sound hp2 hp1369 hdm2 hdm75 hmtail dlim 0 B 1 hB_lanes h1_lanes
        (by rw [pow_zero, pow_one, hB_poly, sub_self]; exact dvd_zero _)
      rw [h1_poly, one_mul, zero_add] at hprod
      have hfull_lanes : lanesLe (p - 1) (dm + 1) hFull := by
        rw [hfull]; exact add_powB_lanes (by omega) hmtail
      have hfull_poly : toPoly p (dm + 1) hFull = X ^ dm + toPoly p dm mtail := by
        rw [hfull]; exact add_powB_toPoly (by omega) (by omega) hmtail
      simp only [powB_eq] at hck
      set pr := prodDiffGo p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) dlim B 1
      set g := gcdPacked p dm (B ^ dm) (dm + 2) hFull pr
      have hgne : g ≠ 0 := by
        cases h0 : Nat.beq g 0
        · exact Nat.ne_of_beq_eq_false h0
        · rw [h0] at hck; simp at hck
      have hgdiv : g / B = 0 := by
        cases h0 : Nat.beq g 0
        · rw [h0] at hck; exact Nat.eq_of_beq_eq_true hck
        · rw [h0] at hck; simp at hck
      have hcop_pr := gcdPacked_sound hp hp1369 hdm75 (dm + 2) hFull pr hfull_lanes
        (lanesLe_succ hprod.1) hgne hgdiv
      rw [hfull_poly, toPoly_succ_of_lanesLe hprod.1] at hcop_pr
      have hcop_prod : IsCoprime (X ^ dm + toPoly p dm mtail)
          (∏ i ∈ Finset.Icc 1 dlim, (X ^ (p ^ i) - X)) := by
        obtain ⟨u, v, huv⟩ := hcop_pr
        obtain ⟨w, hw⟩ := hprod.2
        simp only [zero_add] at hw
        have hpr_eq : toPoly p dm pr =
            (∏ i ∈ Finset.Icc 1 dlim, (X ^ (p ^ i) - X)) - (X ^ dm + toPoly p dm mtail) * w := by
          linear_combination -hw
        rw [hpr_eq] at huv
        exact ⟨u - v * w, v, by linear_combination huv⟩
      by_contra hle
      push Not at hle
      have hmem : q.natDegree ∈ Finset.Icc 1 dlim := Finset.mem_Icc.mpr ⟨hqdeg, hle⟩
      have hcop_i : IsCoprime (X ^ dm + toPoly p dm mtail) (X ^ (p ^ q.natDegree) - X) :=
        (IsCoprime.prod_right_iff.mp hcop_prod) q.natDegree hmem
      have hcop_q : IsCoprime q (X ^ (p ^ q.natDegree) - X) := by
        obtain ⟨c, hc⟩ := hqdvd
        rw [hc] at hcop_i
        exact hcop_i.of_mul_left_left
      have hdvd_q := irred_dvd_X_pow_sub_X hq
      obtain ⟨u, v, huv⟩ := hcop_q
      obtain ⟨w, hw⟩ := hdvd_q
      rw [hw] at huv
      have hunit : IsUnit q := isUnit_iff_exists_inv.mpr ⟨u + v * w, by linear_combination huv⟩
      exact hq.not_isUnit hunit
  · have hd : dlim = 0 := Nat.eq_of_beq_eq_true hd0
    omega

private lemma irred_of_no_factor_le {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hf : 1 ≤ f.natDegree)
    (hno : ∀ q : Polynomial (ZMod p), Irreducible q → q ∣ f → f.natDegree / 2 < q.natDegree) :
    Irreducible f := by
  have hfne : f ≠ 0 := by intro h0; subst h0; simp at hf
  have hnu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnu, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hfne hab
  have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hfne hab
  by_contra hneither
  push Not at hneither
  obtain ⟨hnu_a, hnu_b⟩ := hneither
  obtain ⟨qa, hqa_ir, hqa_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu_a ha0
  obtain ⟨qb, hqb_ir, hqb_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu_b hb0
  have ha_ge : f.natDegree / 2 < a.natDegree :=
    lt_of_lt_of_le (hno qa hqa_ir (dvd_trans hqa_dvd ⟨b, hab⟩)) (Polynomial.natDegree_le_of_dvd hqa_dvd ha0)
  have hb_ge : f.natDegree / 2 < b.natDegree :=
    lt_of_lt_of_le (hno qb hqb_ir (dvd_trans hqb_dvd ⟨a, by rw [mul_comm]; exact hab⟩))
      (Polynomial.natDegree_le_of_dvd hqb_dvd hb0)
  have hsum : f.natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  omega

private lemma irred_dvd_or_isCoprime {K : Type*} [Field K] {h u : Polynomial K}
    (hh : Irreducible h) : h ∣ u ∨ IsCoprime h u := by
  classical
  set g := EuclideanDomain.gcd h u
  have hgh : g ∣ h := EuclideanDomain.gcd_dvd_left h u
  have hgu : g ∣ u := EuclideanDomain.gcd_dvd_right h u
  obtain ⟨c, hc⟩ := hgh
  rcases hh.isUnit_or_isUnit hc with hgu_unit | hc_unit
  · right
    obtain ⟨w, hw⟩ := hgu_unit.exists_right_inv
    have hbez := EuclideanDomain.gcd_eq_gcd_ab h u
    refine ⟨EuclideanDomain.gcdA h u * w, EuclideanDomain.gcdB h u * w, ?_⟩
    calc EuclideanDomain.gcdA h u * w * h + EuclideanDomain.gcdB h u * w * u
        = (h * EuclideanDomain.gcdA h u + u * EuclideanDomain.gcdB h u) * w := by ring
      _ = g * w := by rw [← hbez]
      _ = 1 := hw
  · left
    obtain ⟨w, hw⟩ := hc_unit.exists_right_inv
    have hhg : h ∣ g := ⟨w, by calc g = g * (c * w) := by rw [hw, mul_one]
      _ = g * c * w := by ring
      _ = h * w := by rw [← hc]⟩
    exact dvd_trans hhg hgu

private lemma isCoprime_of_no_factor_le {K : Type*} [Field K] {u rem : Polynomial K} {D : ℕ}
    (hu0 : u ≠ 0) (huD : u.natDegree ≤ D)
    (hrem : ∀ q : Polynomial K, Irreducible q → q ∣ rem → D < q.natDegree) :
    IsCoprime u rem := by
  classical
  set g := EuclideanDomain.gcd u rem
  have hgu : g ∣ u := EuclideanDomain.gcd_dvd_left u rem
  have hgr : g ∣ rem := EuclideanDomain.gcd_dvd_right u rem
  have hg0 : g ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at hgu; exact hu0 hgu
  by_cases hunit : IsUnit g
  · obtain ⟨w, hw⟩ := hunit.exists_right_inv
    have hbez := EuclideanDomain.gcd_eq_gcd_ab u rem
    refine ⟨EuclideanDomain.gcdA u rem * w, EuclideanDomain.gcdB u rem * w, ?_⟩
    calc EuclideanDomain.gcdA u rem * w * u + EuclideanDomain.gcdB u rem * w * rem
        = (u * EuclideanDomain.gcdA u rem + rem * EuclideanDomain.gcdB u rem) * w := by ring
      _ = g * w := by rw [← hbez]
      _ = 1 := hw
  · exfalso
    obtain ⟨q, hq_ir, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hg0
    have hq_le : q.natDegree ≤ D :=
      le_trans (Polynomial.natDegree_le_of_dvd (dvd_trans hq_dvd hgu) hu0) huD
    have hq_gt : D < q.natDegree := hrem q hq_ir (dvd_trans hq_dvd hgr)
    omega

private lemma deg_dvd_prod_irred_mask {K : Type*} [Field K] :
    ∀ {hs : List (Polynomial K)} {ts : List (List ℕ)},
    (hlen : hs.length = ts.length) →
    (∀ i (hi : i < hs.length), Irreducible (hs[i]) ∧ (hs[i]).natDegree = (ts[i]'(hlen ▸ hi)).length) →
    ∀ {u : Polynomial K}, u ∣ hs.prod →
    Nat.testBit (subsetMask ts) u.natDegree = true := by
  intro hs
  induction hs with
  | nil =>
      intro ts hlen _ u hu
      cases ts with
      | nil =>
          simp only [List.prod_nil] at hu
          have hdeg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hu)
          simp [subsetMask, hdeg]
      | cons _ _ => simp at hlen
  | cons h rest ih =>
      intro ts hlen hall u hu
      cases ts with
      | nil => simp at hlen
      | cons t ts' =>
          have hlen' : rest.length = ts'.length := by simp at hlen; exact hlen
          have hh : Irreducible h ∧ h.natDegree = t.length := hall 0 (by simp)
          have hrest : ∀ i (hi : i < rest.length),
              Irreducible (rest[i]) ∧ (rest[i]).natDegree = (ts'[i]'(hlen' ▸ hi)).length := by
            intro i hi
            exact hall (i + 1) (by simp; omega)
          simp only [List.prod_cons] at hu
          simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true]
          rcases irred_dvd_or_isCoprime hh.1 (u := u) with ⟨u', rfl⟩ | hcop
          · right
            have hne : h ≠ 0 := hh.1.ne_zero
            have hu'dvd : u' ∣ rest.prod := by
              obtain ⟨k, hk⟩ := hu
              exact ⟨k, mul_left_cancel₀ hne (by linear_combination hk)⟩
            have hprod_ne : rest.prod ≠ 0 := by
              intro h0
              have := List.prod_eq_zero_iff.mp h0
              obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp this
              exact (hrest k hk).1.ne_zero hkz
            have hu'_ne : u' ≠ 0 := by
              intro h0; subst h0; rw [zero_dvd_iff] at hu'dvd; exact hprod_ne hu'dvd
            have hdeg : (h * u').natDegree = h.natDegree + u'.natDegree :=
              Polynomial.natDegree_mul hne hu'_ne
            have hbit := ih hlen' hrest hu'dvd
            rw [hdeg, hh.2, Nat.testBit_shiftLeft]
            simp only [decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨by omega, by simpa [Nat.add_sub_cancel_left] using hbit⟩
          · left
            have hudvd : u ∣ rest.prod := hcop.symm.dvd_of_dvd_mul_left hu
            exact ih hlen' hrest hudvd

/-! ### Part 5: `packMonic`, `checkFactors`, `aperyPolyZ`, `aperyModP` -/

private lemma packTailGo_cons (p pi c : ℕ) (cs : List ℕ) (acc : ℕ) :
    packTailGo p pi (c :: cs) acc =
      match Nat.ble p c with
      | true => none
      | false => packTailGo p (pi * B) cs (acc + c * pi) := rfl

private lemma packTailGo_eq_map (p : ℕ) :
    ∀ ts pi acc,
    packTailGo p pi ts acc = (packTailGo p 1 ts 0).map (fun v0 => acc + pi * v0) := by
  have hring : ∀ (a b c d e : ℕ), a + c * b + b * d * e = a + b * (0 + c * 1 + 1 * d * e) :=
    fun _ _ _ _ _ => by ring
  intro ts
  induction ts with
  | nil =>
      intro pi acc
      change some acc = Option.map (fun v0 => acc + pi * v0) (some 0)
      rw [Option.map_some]; simp
  | cons c cs ih =>
      intro pi acc
      rw [packTailGo_cons, packTailGo_cons]
      cases Nat.ble p c with
      | true => dsimp only; rw [Option.map_none]
      | false =>
          dsimp only
          rw [ih (pi * B) (acc + c * pi), ih (1 * B) (0 + c * 1)]
          cases packTailGo p 1 cs 0 with
          | none => rw [Option.map_none, Option.map_none, Option.map_none]
          | some v0 =>
              rw [Option.map_some, Option.map_some, Option.map_some]
              congr 1
              exact hring acc pi c B v0

private lemma packTailGo_lanes {p : ℕ} (hp : 1 ≤ p) (hpB : p < B) :
    ∀ ts v, packTailGo p 1 ts 0 = some v → lanesLe (p - 1) ts.length v := by
  have hring : ∀ (c b v0 : ℕ), 0 + c * 1 + 1 * b * v0 = c + v0 * b := fun _ _ _ => by ring
  intro ts
  induction ts with
  | nil =>
      intro v h
      change some 0 = some v at h
      cases h; rfl
  | cons c cs ih =>
      intro v h
      rw [packTailGo_cons] at h
      cases hle : Nat.ble p c
      · rw [hle] at h; dsimp only at h
        rw [packTailGo_eq_map] at h
        cases hcs : packTailGo p 1 cs 0 with
        | none => rw [hcs] at h; simp at h
        | some v0 =>
            rw [hcs] at h; simp only [Option.map_some, Option.some.injEq] at h
            have hclt : c < p := by
              have : ¬ p ≤ c := by intro h'; exact absurd (Nat.ble_eq_true_of_le h') (by rw [hle]; decide)
              omega
            have hcB : c < B := by omega
            have hv_eq : v = c + v0 * B := by rw [← h]; exact hring c B v0
            have hmod : v % B = c := by rw [hv_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcB]
            have hdiv : v / B = v0 := by rw [hv_eq, Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hcB, zero_add]
            exact ⟨by rw [hmod]; omega, by rw [hdiv]; exact ih v0 hcs⟩
      · rw [hle] at h; simp at h



private lemma monic_natDegree_eq {p dm mtail : ℕ} [Fact p.Prime] :
    (X ^ dm + toPoly p dm mtail : Polynomial (ZMod p)).natDegree = dm := by
  have hlt : (toPoly p dm mtail).degree < (X ^ dm : Polynomial (ZMod p)).degree := by
    rw [Polynomial.degree_X_pow]
    by_cases h0 : toPoly p dm mtail = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe dm
    · rw [Polynomial.degree_eq_natDegree h0]
      have hle : (toPoly p dm mtail).natDegree < dm := by
        by_contra hge
        push Not at hge
        have hc0 := toPoly_coeff_of_ge p dm mtail (toPoly p dm mtail).natDegree hge
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc0
      exact_mod_cast hle
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma mulClean_sound {p d1 d2 a b : ℕ}
    (hp : 2 ≤ p) (hp1369 : p ≤ 1369) (hd : d1 + d2 ≤ 109)
    (ha : lanesLe (p - 1) (d1 + 1) a) (hb : lanesLe (p - 1) (d2 + 1) b) :
    lanesLe (p - 1) (d1 + d2 + 1) (mulClean p (d1 + d2) a b) ∧
    toPoly p (d1 + d2 + 1) (mulClean p (d1 + d2) a b) =
      toPoly p (d1 + 1) a * toPoly p (d2 + 1) b := by
  have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
  have hBmul : (d1 + 1) * (p - 1) * (p - 1) < B := by
    have h1 : (d1 + 1) * (p - 1) * (p - 1) ≤ 110 * 1369 * 1369 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : 110 * 1369 * 1369 < B := by decide
    omega
  have hmul := lanesLe_and_toPoly_mul (p := p) hBmul ha hb
  have hpa : a < p * B ^ d1 := by
    have hs := lanesLe_split_top ha
    have hlo := lanesLe_lt_pow (by omega : p - 1 < B) hs.1
    have hdiv := Nat.div_add_mod a (B ^ d1)
    have hm : B ^ d1 * (a / B ^ d1) ≤ B ^ d1 * (p - 1) := Nat.mul_le_mul_left _ hs.2
    have hsum : B ^ d1 * (p - 1) + B ^ d1 = p * B ^ d1 := by
      calc B ^ d1 * (p - 1) + B ^ d1 = B ^ d1 * ((p - 1) + 1) := by ring
        _ = p * B ^ d1 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
    omega
  have hpb : b < p * B ^ d2 := by
    have hs := lanesLe_split_top hb
    have hlo := lanesLe_lt_pow (by omega : p - 1 < B) hs.1
    have hdiv := Nat.div_add_mod b (B ^ d2)
    have hm : B ^ d2 * (b / B ^ d2) ≤ B ^ d2 * (p - 1) := Nat.mul_le_mul_left _ hs.2
    have hsum : B ^ d2 * (p - 1) + B ^ d2 = p * B ^ d2 := by
      calc B ^ d2 * (p - 1) + B ^ d2 = B ^ d2 * ((p - 1) + 1) := by ring
        _ = p * B ^ d2 := by rw [Nat.sub_add_cancel (by omega : 1 ≤ p), mul_comm]
    omega
  have hlt_ab : a * b < B ^ (d1 + d2 + 1) := by
    have hmul_lt : a * b < (p * B ^ d1) * (p * B ^ d2) := Nat.mul_lt_mul'' hpa hpb
    have hppB : p * p < B := by
      have : p * p ≤ 1369 * 1369 := by nlinarith
      have : 1369 * 1369 < B := by decide
      omega
    have hpow_eq : (p * B ^ d1) * (p * B ^ d2) = (p * p) * B ^ (d1 + d2) := by
      calc (p * B ^ d1) * (p * B ^ d2) = (p * p) * (B ^ d1 * B ^ d2) := by ring
        _ = (p * p) * B ^ (d1 + d2) := by rw [pow_add]
    have hpow_lt : (p * p) * B ^ (d1 + d2) < B ^ (d1 + d2 + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hppB (pow_pos B_pos _)
    exact lt_trans hmul_lt (hpow_eq ▸ hpow_lt)
  have hcl := cleanLanesGo_sound (p := p) (by omega) hpB (d1 + d2 + 1) (a * b)
  refine ⟨hcl.1, ?_⟩
  rw [mulClean, hcl.2, ← hmul.2]
  have hsum : d1 + 1 + (d2 + 1) = (d1 + d2 + 1) + 1 := by omega
  have hsp := lanesLe_split_top (by rw [← hsum]; exact hmul.1 : lanesLe ((d1 + 1) * (p - 1) * (p - 1)) ((d1 + d2 + 1) + 1) (a * b))
  have hlen : lanesLe ((d1 + 1) * (p - 1) * (p - 1)) (d1 + d2 + 1) (a * b) := by
    simpa [Nat.mod_eq_of_lt hlt_ab] using hsp.1
  rw [hsum]
  exact (toPoly_succ_of_lanesLe hlen).symm

private lemma monic_X_pow_add_toPoly {p dm mtail : ℕ} [Fact p.Prime] :
    (X ^ dm + toPoly p dm mtail : Polynomial (ZMod p)).Monic := by
  have hlt : (toPoly p dm mtail).degree < (X ^ dm : Polynomial (ZMod p)).degree := by
    rw [Polynomial.degree_X_pow]
    by_cases h0 : toPoly p dm mtail = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe dm
    · rw [Polynomial.degree_eq_natDegree h0]
      have hle : (toPoly p dm mtail).natDegree < dm := by
        by_contra hge
        push Not at hge
        have hc0 := toPoly_coeff_of_ge p dm mtail (toPoly p dm mtail).natDegree hge
        exact Polynomial.leadingCoeff_ne_zero.mpr h0 hc0
      exact_mod_cast hle
  exact (Polynomial.monic_X_pow dm).add_of_left hlt

private lemma checkFactors_cons_small (p D : ℕ) (tail : List ℕ) (rest : List (List ℕ)) :
    checkFactors p D true (tail :: rest) =
      match checkFactors p D true rest with
      | none => none
      | some (degRest, prodRest) =>
        match packMonic p tail with
        | none => none
        | some (dm, hFull, mtail) =>
          match Nat.ble dm 0 || Nat.ble 110 (dm + degRest) with
          | true => none
          | false =>
            match Nat.ble dm D && checkNoFactorPacked p (dm / 2) dm hFull mtail with
            | false => none
            | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest) := rfl

private lemma checkFactors_cons_big (p D : ℕ) (tail : List ℕ) (rest : List (List ℕ)) :
    checkFactors p D false (tail :: rest) =
      match checkFactors p D false rest with
      | none => none
      | some (degRest, prodRest) =>
        match packMonic p tail with
        | none => none
        | some (dm, hFull, mtail) =>
          match Nat.ble dm 0 || Nat.ble 110 (dm + degRest) with
          | true => none
          | false =>
            let dlim := match Nat.ble D (dm / 2) with | true => D | false => dm / 2
            match Nat.ble (D + 1) dm && checkNoFactorPacked p dlim dm hFull mtail with
            | false => none
            | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest) := rfl

private lemma checkFactors_small_sound {p D : ℕ} (hp : p.Prime) (hp1369 : p ≤ 1369) :
    ∀ ts degS prodS, checkFactors p D true ts = some (degS, prodS) →
    degS ≤ 109 ∧ lanesLe (p - 1) (degS + 1) prodS ∧
    (toPoly p (degS + 1) prodS).Monic ∧ (toPoly p (degS + 1) prodS).natDegree = degS ∧
    ∃ hs : List (Polynomial (ZMod p)),
      ∃ hlen : hs.length = ts.length,
      (∀ i (hi : i < hs.length), Irreducible (hs[i]) ∧ (hs[i]).natDegree = (ts[i]'(hlen ▸ hi)).length) ∧
      toPoly p (degS + 1) prodS = hs.prod := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
  have hp2 : 2 ≤ p := hp.two_le
  intro ts
  induction ts with
  | nil =>
      intro degS prodS h
      change some (0, 1) = some (degS, prodS) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 : toPoly p 1 1 = 1 := by simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B)]
      refine ⟨by omega, ?_, by rw [h1]; exact Polynomial.monic_one, by rw [h1]; simp,
        [], ⟨rfl, by intro i hi; simp at hi, by rw [h1]; simp⟩⟩
      exact ⟨by rw [Nat.mod_eq_of_lt (by decide : 1 < B)]; omega,
        by rw [Nat.div_eq_of_lt (by decide : 1 < B)]; rfl⟩
  | cons tail rest ih =>
      intro degS prodS h
      rw [checkFactors_cons_small] at h
      cases hrest : checkFactors p D true rest with
      | none => rw [hrest] at h; simp at h
      | some rp =>
          obtain ⟨degRest, prodRest⟩ := rp
          rw [hrest] at h; dsimp only at h
          cases hpm : packMonic p tail with
          | none => rw [hpm] at h; simp at h
          | some pm =>
              obtain ⟨dm, hFull, mtail⟩ := pm
              rw [hpm] at h; dsimp only at h
              cases hbd : Nat.ble dm 0 || Nat.ble 110 (dm + degRest)
              · rw [hbd] at h; dsimp only at h
                cases hok : Nat.ble dm D && checkNoFactorPacked p (dm / 2) dm hFull mtail
                · rw [hok] at h; simp at h
                · rw [hok] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have ⟨hbd1, hbd2⟩ := Bool.or_eq_false_iff.mp hbd
                  have hdm_pos : 1 ≤ dm := nat_le_of_ble_false hbd1
                  have hdeg_le : dm + degRest ≤ 109 := by have := nat_le_of_ble_false hbd2; omega
                  have hck_true : checkNoFactorPacked p (dm / 2) dm hFull mtail = true := (Bool.and_eq_true_iff.mp hok).2
                  unfold packMonic at hpm
                  cases hpt : packTailGo p 1 tail 0 with
                  | none => rw [hpt] at hpm; simp at hpm
                  | some mt =>
                      rw [hpt] at hpm; dsimp only at hpm
                      simp only [Option.some.injEq, Prod.mk.injEq] at hpm
                      obtain ⟨rfl, rfl, rfl⟩ := hpm
                      have hmt_lanes := packTailGo_lanes (by omega) hpB tail mt hpt
                      have hfull_eq : mt + powB tail.length = mt + B ^ tail.length := by rw [powB_eq]
                      have hfull_lanes : lanesLe (p - 1) (tail.length + 1) (mt + powB tail.length) := by
                        rw [hfull_eq]; exact add_powB_lanes (by omega) hmt_lanes
                      have hfull_poly : toPoly p (tail.length + 1) (mt + powB tail.length) =
                          X ^ tail.length + toPoly p tail.length mt := by
                        rw [hfull_eq]; exact add_powB_toPoly (by omega) (by omega) hmt_lanes
                      have hno := checkNoFactorPacked_sound hp hp1369 hmt_lanes hfull_eq hck_true
                      have hdeg_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).natDegree = tail.length :=
                        monic_natDegree_eq
                      have hmon_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).Monic :=
                        monic_X_pow_add_toPoly
                      have hirr : Irreducible (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)) :=
                        irred_of_no_factor_le (by rw [hdeg_h]; exact hdm_pos) (by rw [hdeg_h]; exact hno)
                      obtain ⟨_, hpr_lanes, hpr_mon, hpr_deg, hs_rest, hlen_rest, hall_rest, hprod_rest⟩ :=
                        ih degRest prodRest hrest
                      have hmc := mulClean_sound hp2 hp1369 hdeg_le hfull_lanes hpr_lanes
                      refine ⟨hdeg_le, hmc.1, by rw [hmc.2, hfull_poly]; exact hmon_h.mul hpr_mon,
                        by rw [hmc.2, hfull_poly, hmon_h.natDegree_mul hpr_mon, hdeg_h, hpr_deg],
                        (X ^ tail.length + toPoly p tail.length mt) :: hs_rest,
                        ⟨by simp [hlen_rest], ?_, ?_⟩⟩
                      · intro i hi
                        cases i with
                        | zero => exact ⟨hirr, hdeg_h⟩
                        | succ i' => simpa using hall_rest i' (by simp at hi; omega)
                      · rw [hmc.2, hfull_poly, hprod_rest, List.prod_cons]
              · rw [hbd] at h; simp at h

private lemma checkFactors_big_sound {p D : ℕ} (hp : p.Prime) (hp1369 : p ≤ 1369) :
    ∀ ts degB prodB, checkFactors p D false ts = some (degB, prodB) →
    degB ≤ 109 ∧ lanesLe (p - 1) (degB + 1) prodB ∧
    (toPoly p (degB + 1) prodB).Monic ∧ (toPoly p (degB + 1) prodB).natDegree = degB ∧
    ∀ q : Polynomial (ZMod p), Irreducible q → q ∣ toPoly p (degB + 1) prodB → D < q.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
  have hp2 : 2 ≤ p := hp.two_le
  intro ts
  induction ts with
  | nil =>
      intro degB prodB h
      change some (0, 1) = some (degB, prodB) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 : toPoly p 1 1 = 1 := by simp [toPoly, Nat.mod_eq_of_lt (by decide : 1 < B)]
      refine ⟨by omega, ?_, by rw [h1]; exact Polynomial.monic_one, by rw [h1]; simp, ?_⟩
      · exact ⟨by rw [Nat.mod_eq_of_lt (by decide : 1 < B)]; omega,
          by rw [Nat.div_eq_of_lt (by decide : 1 < B)]; rfl⟩
      · intro q hq hqdvd
        rw [h1] at hqdvd
        exact absurd (isUnit_of_dvd_one hqdvd) hq.not_isUnit
  | cons tail rest ih =>
      intro degB prodB h
      rw [checkFactors_cons_big] at h
      cases hrest : checkFactors p D false rest with
      | none => rw [hrest] at h; simp at h
      | some rp =>
          obtain ⟨degRest, prodRest⟩ := rp
          rw [hrest] at h; dsimp only at h
          cases hpm : packMonic p tail with
          | none => rw [hpm] at h; simp at h
          | some pm =>
              obtain ⟨dm, hFull, mtail⟩ := pm
              rw [hpm] at h; dsimp only at h
              cases hbd : Nat.ble dm 0 || Nat.ble 110 (dm + degRest)
              · rw [hbd] at h; dsimp only at h
                set dlim := match Nat.ble D (dm / 2) with | true => D | false => dm / 2
                cases hok : Nat.ble (D + 1) dm && checkNoFactorPacked p dlim dm hFull mtail
                · rw [hok] at h; simp at h
                · rw [hok] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have ⟨hok1, hck_true⟩ := Bool.and_eq_true_iff.mp hok
                  have hdm_gtD : D + 1 ≤ dm := Nat.le_of_ble_eq_true hok1
                  have ⟨_, hbd2⟩ := Bool.or_eq_false_iff.mp hbd
                  have hdeg_le : dm + degRest ≤ 109 := by have := nat_le_of_ble_false hbd2; omega
                  unfold packMonic at hpm
                  cases hpt : packTailGo p 1 tail 0 with
                  | none => rw [hpt] at hpm; simp at hpm
                  | some mt =>
                      rw [hpt] at hpm; dsimp only at hpm
                      simp only [Option.some.injEq, Prod.mk.injEq] at hpm
                      obtain ⟨rfl, rfl, rfl⟩ := hpm
                      have hmt_lanes := packTailGo_lanes (by omega) hpB tail mt hpt
                      have hfull_eq : mt + powB tail.length = mt + B ^ tail.length := by rw [powB_eq]
                      have hfull_lanes : lanesLe (p - 1) (tail.length + 1) (mt + powB tail.length) := by
                        rw [hfull_eq]; exact add_powB_lanes (by omega) hmt_lanes
                      have hfull_poly : toPoly p (tail.length + 1) (mt + powB tail.length) =
                          X ^ tail.length + toPoly p tail.length mt := by
                        rw [hfull_eq]; exact add_powB_toPoly (by omega) (by omega) hmt_lanes
                      have hno := checkNoFactorPacked_sound hp hp1369 hmt_lanes hfull_eq hck_true
                      have hdeg_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).natDegree = tail.length :=
                        monic_natDegree_eq
                      have hmon_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).Monic :=
                        monic_X_pow_add_toPoly
                      have hno_D : ∀ q : Polynomial (ZMod p), Irreducible q →
                          q ∣ (X ^ tail.length + toPoly p tail.length mt) → D < q.natDegree := by
                        intro q hq hqdvd
                        dsimp only [dlim] at hno
                        cases hle_half : Nat.ble D (tail.length / 2)
                        · rw [hle_half] at hno
                          have hirr := irred_of_no_factor_le (by rw [hdeg_h]; omega) (by rw [hdeg_h]; exact hno)
                          obtain ⟨c, hc⟩ := hqdvd
                          rcases hirr.isUnit_or_isUnit hc with hqu | hcu
                          · exact absurd hqu hq.not_isUnit
                          · have hdeg_eq : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).natDegree =
                                q.natDegree := by
                              rw [hc, Polynomial.natDegree_mul hq.ne_zero hcu.ne_zero,
                                Polynomial.natDegree_eq_zero_of_isUnit hcu, add_zero]
                            omega
                        · rw [hle_half] at hno; exact hno q hq hqdvd
                      obtain ⟨_, hpr_lanes, hpr_mon, hpr_deg, hrest_no⟩ := ih degRest prodRest hrest
                      have hmc := mulClean_sound hp2 hp1369 hdeg_le hfull_lanes hpr_lanes
                      refine ⟨hdeg_le, hmc.1, by rw [hmc.2, hfull_poly]; exact hmon_h.mul hpr_mon,
                        by rw [hmc.2, hfull_poly, hmon_h.natDegree_mul hpr_mon, hdeg_h, hpr_deg], ?_⟩
                      intro q hq hqdvd
                      rw [hmc.2, hfull_poly] at hqdvd
                      rcases hq.prime.dvd_or_dvd hqdvd with h1 | h2
                      · exact hno_D q hq h1
                      · exact hrest_no q hq h2
              · rw [hbd] at h; simp at h

/-! ### Part 6: `aperyPolyZ` (A005259), binomial divisibility, `aperyModP`, and p-adic slope lemma -/

private noncomputable def aperyPolyZ (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C (((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ℤ)) * X ^ k

private lemma aperyPoly_eq_map (n : ℕ) :
    OMA.S_oeis_a005259.aperyPoly n = (aperyPolyZ n).map (Int.castRingHom ℚ) := by
  unfold OMA.S_oeis_a005259.aperyPoly aperyPolyZ
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

private lemma aperyPolyZ_coeff (n k : ℕ) :
    (aperyPolyZ n).coeff k = if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ℤ) else 0 := by
  unfold aperyPolyZ
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma aperyPolyZ_natDegree (n : ℕ) : (aperyPolyZ n).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [aperyPolyZ_coeff, if_neg (by omega)]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [aperyPolyZ_coeff, if_pos le_rfl]
    have hpos : 0 < n.choose n ^ 2 * (n + n).choose n ^ 2 := by
      have h1 : n.choose n = 1 := Nat.choose_self n
      have h2 : 0 < (n + n).choose n := Nat.choose_pos (by omega)
      rw [h1]; positivity
    exact_mod_cast hpos.ne'

private lemma aperyPolyZ_leadingCoeff (n : ℕ) :
    (aperyPolyZ n).leadingCoeff = ((((2 * n).choose n) ^ 2 : ℕ) : ℤ) := by
  rw [Polynomial.leadingCoeff, aperyPolyZ_natDegree, aperyPolyZ_coeff, if_pos le_rfl,
    Nat.choose_self, one_pow, one_mul, two_mul]

private lemma aperyPolyZ_isPrimitive (n : ℕ) : (aperyPolyZ n).IsPrimitive := by
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have h0 := congrArg (fun P => P.coeff 0) hq
  rw [aperyPolyZ_coeff, if_pos (Nat.zero_le n)] at h0
  simp only [Nat.choose_zero_right, one_pow, one_mul, Nat.cast_one, Polynomial.coeff_C_mul] at h0
  exact isUnit_iff_exists_inv.mpr ⟨q.coeff 0, h0.symm⟩

private lemma nat_dvd_choose_mid {n p k : ℕ} (hp : p.Prime) (hnp : n < p)
    (hlo : p ≤ n + k) (hk : k ≤ n) : p ∣ (n + k).choose k := by
  have hmul := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
  have hsub : n + k - k = n := by omega
  rw [hsub] at hmul
  have hdvd_fac : p ∣ (n + k).factorial := hp.dvd_factorial.mpr hlo
  rw [← hmul] at hdvd_fac
  have hnd1 : ¬ p ∣ k.factorial := by rw [hp.dvd_factorial]; omega
  have hnd2 : ¬ p ∣ n.factorial := by rw [hp.dvd_factorial]; omega
  rcases hp.dvd_mul.mp hdvd_fac with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h11 | h12
    · exact h11
    · exact absurd h12 hnd1
  · exact absurd h2 hnd2

private lemma not_sq_dvd_central_binom {n p : ℕ} (hp : p.Prime) (hlo : n < p) (hhi : p ≤ 2 * n) :
    ¬ p ^ 2 ∣ (2 * n).choose n := by
  have : Fact p.Prime := ⟨hp⟩
  intro hsq
  have hdvd_fac : p ^ 2 ∣ (2 * n).factorial := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    exact dvd_trans hsq ⟨n.factorial * (2 * n - n).factorial, by rw [← hmul, mul_assoc]⟩
  have hlt_pp : 2 * n < p ^ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hlog : Nat.log p (2 * n) < 2 := Nat.log_lt_of_lt_pow (by omega) hlt_pp
  have hval := padicValNat_factorial (p := p) (n := 2 * n) (b := 2) hlog
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, pow_one] at hval
  have hdiv1 : 2 * n / p = 1 := by
    have h1 : 1 * p ≤ 2 * n := by omega
    have h2 : 2 * n < 2 * p := by omega
    exact Nat.div_eq_of_lt_le h1 h2
  rw [hdiv1] at hval
  have hfac_ne : (2 * n).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hle2 : 2 ≤ padicValNat p (2 * n).factorial :=
    (padicValNat_dvd_iff_le hfac_ne).mp hdvd_fac
  omega

private lemma not_dvd_central_binom_of_gt {n q : ℕ} (hq : q.Prime) (hgt : 2 * n < q) :
    ¬ q ∣ (2 * n).choose n := by
  intro hd
  have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hd_fac : q ∣ (2 * n).factorial :=
    dvd_trans hd ⟨n.factorial * (2 * n - n).factorial, by rw [← hmul, mul_assoc]⟩
  rw [hq.dvd_factorial] at hd_fac
  omega

private lemma not_cube_dvd_central_binom_sq {n p : ℕ} (hp : p.Prime) (hlo : n < p) (hhi : p ≤ 2 * n) :
    ¬ p ^ 3 ∣ ((2 * n).choose n) ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hcube
  have hne : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hnsq := not_sq_dvd_central_binom hp hlo hhi
  have hlt2 : padicValNat p ((2 * n).choose n) < 2 := by
    by_contra hge
    push Not at hge
    exact hnsq ((padicValNat_dvd_iff_le hne).mpr hge)
  have hge3 : 3 ≤ padicValNat p (((2 * n).choose n) ^ 2) :=
    (padicValNat_dvd_iff_le (pow_ne_zero 2 hne)).mp hcube
  rw [sq, padicValNat.mul hne hne] at hge3
  omega

private lemma aperyModPGo_succ (n p rem k ck pi acc : ℕ) :
    aperyModPGo n p (rem + 1) k ck pi acc =
      let acc' := acc + ck * pi
      let inv := powModNat (k + 1) (p - 2) p
      let inv2 := (inv * inv) % p
      let inv4 := (inv2 * inv2) % p
      let a := (n - k) % p
      let b := (n + k + 1) % p
      let num := (((a * a) % p) * ((b * b) % p)) % p
      let ck' := (((ck * num) % p) * inv4) % p
      aperyModPGo n p rem (k + 1) ck' (pi * B) acc' := rfl

private lemma aperyModPGo_shift (n p : ℕ) :
    ∀ rem k ck pi acc,
    aperyModPGo n p rem k ck pi acc = acc + pi * aperyModPGo n p rem k ck 1 0 := by
  intro rem
  induction rem with
  | zero => intro k ck pi acc; change acc = acc + pi * 0; simp
  | succ rem ih =>
      intro k ck pi acc
      rw [aperyModPGo_succ, aperyModPGo_succ]
      dsimp only
      rw [ih _ _ (pi * B) _, ih _ _ (1 * B) _]; ring

private lemma aperyModPGo_sound {n p : ℕ} (hp : p.Prime) (hp1369 : p ≤ 1369) (hnp : n < p) :
    ∀ rem k ck, k + rem ≤ n + 1 → ck < p →
    (ck : ZMod p) = ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod p) →
    lanesLe (p - 1) rem (aperyModPGo n p rem k ck 1 0) ∧
    toPoly p rem (aperyModPGo n p rem k ck 1 0) =
      ∑ j ∈ Finset.range rem,
        C (((n.choose (k + j) ^ 2 * (n + (k + j)).choose (k + j) ^ 2 : ℕ) : ZMod p)) * X ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
  intro rem
  induction rem with
  | zero =>
      intro k ck _ _ _
      change lanesLe (p - 1) 0 0 ∧ toPoly p 0 0 = _
      simp [lanesLe, toPoly]
  | succ rem ih =>
      intro k ck hkr hck_lt hck_eq
      rw [aperyModPGo_succ]; dsimp only
      rw [aperyModPGo_shift]
      generalize hinv_def : powModNat (k + 1) (p - 2) p = inv
      set inv2 := (inv * inv) % p
      set inv4 := (inv2 * inv2) % p
      set a := (n - k) % p
      set b := (n + k + 1) % p
      set num := (((a * a) % p) * ((b * b) % p)) % p
      set ck' := (((ck * num) % p) * inv4) % p
      have hck'_lt : ck' < p := Nat.mod_lt _ hp.pos
      have hck'_eq : rem = 0 ∨
          (ck' : ZMod p) = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) := by
        by_cases hrem0 : rem = 0
        · exact Or.inl hrem0
        · right
          have hkn : k < n := by omega
          have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
            intro h0
            have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0)
            omega
          have hinv : (inv : ZMod p) * ((k + 1 : ℕ) : ZMod p) = 1 := by
            rw [← hinv_def]; exact powModNat_inv hp hp1369 hk1_ne
          have hch1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
            Nat.choose_succ_right_eq n k
          have hch2 : (n + k + 1).choose (k + 1) * (k + 1) = (n + k + 1) * (n + k).choose k := by
            have hf1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n + k + 1 by omega)
            have hf2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
            have hs1 : n + k + 1 - (k + 1) = n := by omega
            have hs2 : n + k - k = n := by omega
            rw [hs1, Nat.factorial_succ (n + k), Nat.factorial_succ k] at hf1
            rw [hs2] at hf2
            have hfac_ne : k.factorial * n.factorial ≠ 0 :=
              mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
            apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfac_ne)
            calc (n + k + 1).choose (k + 1) * (k + 1) * (k.factorial * n.factorial)
                = (n + k + 1).choose (k + 1) * ((k + 1) * k.factorial) * n.factorial := by ring
              _ = (n + k + 1) * (n + k).factorial := hf1
              _ = (n + k + 1) * ((n + k).choose k * k.factorial * n.factorial) := by rw [hf2]
              _ = (n + k + 1) * (n + k).choose k * (k.factorial * n.factorial) := by ring
          have hcomb : (n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2) * (k + 1) ^ 4 =
              (n.choose k ^ 2 * (n + k).choose k ^ 2) * ((n - k) ^ 2 * (n + k + 1) ^ 2) := by
            have hadd : n + (k + 1) = n + k + 1 := by omega
            rw [hadd]
            calc (n.choose (k + 1) ^ 2 * (n + k + 1).choose (k + 1) ^ 2) * (k + 1) ^ 4
                = (n.choose (k + 1) * (k + 1)) ^ 2 * ((n + k + 1).choose (k + 1) * (k + 1)) ^ 2 := by ring
              _ = (n.choose k * (n - k)) ^ 2 * ((n + k + 1) * (n + k).choose k) ^ 2 := by rw [hch1, hch2]
              _ = (n.choose k ^ 2 * (n + k).choose k ^ 2) * ((n - k) ^ 2 * (n + k + 1) ^ 2) := by ring
          have hcombZ : ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) *
              ((k + 1 : ℕ) : ZMod p) ^ 4 =
              ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod p) *
                (((n - k : ℕ) : ZMod p) ^ 2 * ((n + k + 1 : ℕ) : ZMod p) ^ 2) := by
            have h := congrArg (Nat.cast (R := ZMod p)) hcomb
            simpa [Nat.cast_mul, Nat.cast_pow] using h
          have hringZ1 : ∀ (x y z w : ZMod p), x * (y * y * (z * z)) * (w * w * (w * w)) = x * (y ^ 2 * z ^ 2) * w ^ 4 :=
            fun _ _ _ _ => by ring
          have hringZ2 : ∀ (x y z : ZMod p), x * y ^ 4 * z ^ 4 = x * (z * y) ^ 4 :=
            fun _ _ _ => by ring
          have hck'_cast : (ck' : ZMod p) =
              (ck : ZMod p) * (((n - k : ℕ) : ZMod p) ^ 2 * ((n + k + 1 : ℕ) : ZMod p) ^ 2) *
              ((inv : ZMod p) ^ 4) := by
            simp only [ck', num, a, b, inv4, inv2, ZMod.natCast_mod, Nat.cast_mul]
            exact hringZ1 _ _ _ _
          rw [hck'_cast, hck_eq, ← hcombZ]
          calc ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) *
                ((k + 1 : ℕ) : ZMod p) ^ 4 * (inv : ZMod p) ^ 4
              = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) *
                ((inv : ZMod p) * ((k + 1 : ℕ) : ZMod p)) ^ 4 := hringZ2 _ _ _
            _ = ((n.choose (k + 1) ^ 2 * (n + (k + 1)).choose (k + 1) ^ 2 : ℕ) : ZMod p) := by
                rw [hinv, one_pow, mul_one]
      have htail : lanesLe (p - 1) rem (aperyModPGo n p rem (k + 1) ck' 1 0) ∧
          toPoly p rem (aperyModPGo n p rem (k + 1) ck' 1 0) =
            ∑ j ∈ Finset.range rem,
              C (((n.choose (k + 1 + j) ^ 2 * (n + (k + 1 + j)).choose (k + 1 + j) ^ 2 : ℕ) : ZMod p)) * X ^ j := by
        rcases hck'_eq with rfl | heq
        · change lanesLe (p - 1) 0 0 ∧ toPoly p 0 0 = _; simp [lanesLe, toPoly]
        · exact ih (k + 1) ck' (by omega) hck'_lt heq
      have hckB : ck < B := by omega
      have hstep_comb : ∀ (tval : ℕ),
          lanesLe (p - 1) rem tval →
          toPoly p rem tval =
            ∑ j ∈ Finset.range rem,
              C (((n.choose (k + 1 + j) ^ 2 * (n + (k + 1 + j)).choose (k + 1 + j) ^ 2 : ℕ) : ZMod p)) * X ^ j →
          lanesLe (p - 1) (rem + 1) (0 + ck * 1 + 1 * B * tval) ∧
          toPoly p (rem + 1) (0 + ck * 1 + 1 * B * tval) =
            ∑ j ∈ Finset.range (rem + 1),
              C (((n.choose (k + j) ^ 2 * (n + (k + j)).choose (k + j) ^ 2 : ℕ) : ZMod p)) * X ^ j := by
        intro tval ht1 ht2
        have h0 : 0 + ck * 1 + 1 * B * tval = ck + tval * B := by ring
        rw [h0]
        have hmod : (ck + tval * B) % B = ck := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hckB]
        have hdiv : (ck + tval * B) / B = tval := by
          rw [Nat.add_mul_div_right _ _ B_pos, Nat.div_eq_of_lt hckB, zero_add]
        refine ⟨⟨by rw [hmod]; omega, by rw [hdiv]; exact ht1⟩, ?_⟩
        simp only [toPoly, hmod, hdiv, ht2, hck_eq]
        rw [Finset.sum_range_succ']
        simp only [add_zero, pow_zero, mul_one, Finset.mul_sum]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        have hidx : k + (j + 1) = k + 1 + j := by omega
        rw [hidx, pow_succ']; ring
      exact hstep_comb _ htail.1 htail.2

private lemma aperyModP_eq_map_gt2n {n q : ℕ} (hq : q.Prime) (hq1369 : q ≤ 1369) (hgt : 2 * n < q) :
    lanesLe (q - 1) (n + 1) (aperyModP n q n) ∧
    toPoly q (n + 1) (aperyModP n q n) = (aperyPolyZ n).map (Int.castRingHom (ZMod q)) := by
  have h1 := aperyModPGo_sound (n := n) hq hq1369 (by omega) (n + 1) 0 1 (by omega) hq.one_lt (by simp)
  refine ⟨h1.1, ?_⟩
  rw [aperyModP, h1.2]
  unfold aperyPolyZ
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp

private lemma aperyModP_eq_map_mid {n p : ℕ} (hp : p.Prime) (hp1369 : p ≤ 1369)
    (hlo : n < p) (hhi : p ≤ 2 * n) :
    lanesLe (p - 1) (p - n) (aperyModP n p (p - n - 1)) ∧
    toPoly p (p - n) (aperyModP n p (p - n - 1)) = (aperyPolyZ n).map (Int.castRingHom (ZMod p)) := by
  have hg : (p - n - 1) + 1 = p - n := by omega
  have h1 := aperyModPGo_sound (n := n) hp hp1369 hlo (p - n) 0 1 (by omega) hp.one_lt (by simp)
  refine ⟨by rw [aperyModP, hg]; exact h1.1, ?_⟩
  rw [aperyModP, hg, h1.2]
  ext k
  rw [Polynomial.coeff_map, aperyPolyZ_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, zero_add]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  by_cases hkg : k < p - n
  · rw [if_pos hkg, if_pos (by omega)]
    simp
  · rw [if_neg hkg]
    by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      have hdvd := nat_dvd_choose_mid hp hlo (by omega) hkn
      have hdvd2 : p ∣ n.choose k ^ 2 * (n + k).choose k ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow hdvd (by decide)) _
      have hz : ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hdvd2
      simpa using hz.symm
    · rw [if_neg hkn, map_zero]

private lemma natDegree_map_eq_of_lc_ne {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {u : Polynomial R} (hlc : φ u.leadingCoeff ≠ 0) :
    (u.map φ).natDegree = u.natDegree := by
  apply le_antisymm
  · exact Polynomial.natDegree_map_le
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map]
    exact hlc

private lemma evalPackedGo_succ (q x n a xp acc : ℕ) :
    evalPackedGo q x (n + 1) a xp acc =
      evalPackedGo q x n (a / B) ((xp * x) % q) ((acc + (a % B) * xp) % q) := rfl

private lemma evalPackedGo_cast (q x : ℕ) :
    ∀ k a xp acc,
    ((evalPackedGo q x k a xp acc : ℕ) : ZMod q) =
      (acc : ZMod q) + (xp : ZMod q) * (toPoly q k a).eval (x : ZMod q) := by
  intro k
  induction k with
  | zero => intro a xp acc; change (acc : ZMod q) = _; simp [toPoly]
  | succ k ih =>
      intro a xp acc
      rw [evalPackedGo_succ]
      rw [ih (a / B) ((xp * x) % q) ((acc + (a % B) * xp) % q)]
      simp only [toPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
      ring

private lemma checkNoRootGo_succ (q len poly rem x : ℕ) :
    checkNoRootGo q len poly (rem + 1) x =
      match Nat.beq (evalPackedGo q x len poly 1 0) 0 with
      | true => false
      | false => checkNoRootGo q len poly rem (x + 1) := rfl

private lemma checkNoRootGo_sound {q len poly : ℕ} (hqpos : 0 < q) (_hlen : 1 ≤ len) :
    ∀ rem x, checkNoRootGo q len poly rem x = true →
    ∀ y, x ≤ y → y < x + rem → (toPoly q len poly).eval (y : ZMod q) ≠ 0 := by
  intro rem
  induction rem with
  | zero => intro x _ y h1 h2; omega
  | succ rem ih =>
      intro x hck y hy1 hy2
      rw [checkNoRootGo_succ] at hck
      cases h0 : Nat.beq (evalPackedGo q x len poly 1 0) 0
      · rw [h0] at hck
        rcases eq_or_lt_of_le hy1 with rfl | hlt
        · intro hev
          have hcast := evalPackedGo_cast q x len poly 1 0
          rw [hev, mul_zero, add_zero, Nat.cast_zero] at hcast
          have hlt_q : evalPackedGo q x len poly 1 0 < q := by
            have hstep : ∀ k a xp acc, acc < q → evalPackedGo q x k a xp acc < q := by
              intro k
              induction k with
              | zero => intro _ _ _ ha; exact ha
              | succ k ihk => intro _ _ _ _; exact ihk _ _ _ (Nat.mod_lt _ hqpos)
            exact hstep len poly 1 0 hqpos
          have hdvd : q ∣ evalPackedGo q x len poly 1 0 := (ZMod.natCast_eq_zero_iff _ q).mp hcast
          have heq0 : evalPackedGo q x len poly 1 0 = 0 := by
            by_contra hne
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
            omega
          have ht := nat_beq_of_eq heq0; rw [h0] at ht; exact Bool.false_ne_true ht
        · exact ih (x + 1) hck y (by omega) (by omega)
      · rw [h0] at hck; simp at hck

private lemma linear_has_root {K : Type*} [Field K] {u : Polynomial K} (hdeg : u.natDegree = 1) :
    ∃ r : K, u.eval r = 0 := by
  have hu := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hdeg))
  have hlc : u.coeff 1 ≠ 0 := by
    have hne : u ≠ 0 := by intro h0; subst h0; simp at hdeg
    have := Polynomial.leadingCoeff_ne_zero.mpr hne
    rwa [Polynomial.leadingCoeff, hdeg] at this
  refine ⟨-(u.coeff 0) * (u.coeff 1)⁻¹, ?_⟩
  calc u.eval (-(u.coeff 0) * (u.coeff 1)⁻¹)
      = (C (u.coeff 1) * X + C (u.coeff 0)).eval (-(u.coeff 0) * (u.coeff 1)⁻¹) := by rw [← hu]
    _ = u.coeff 1 * (-(u.coeff 0) * (u.coeff 1)⁻¹) + u.coeff 0 := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    _ = 0 := by field_simp [hlc]; ring

private lemma split_mod_p {p : ℕ} [Fact p.Prime] (u : Polynomial ℤ)
    (hu_ne : u.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdu_dvd : (p : ℤ) ∣ u.leadingCoeff)
    (hdu_nsq : ¬ (p : ℤ) ^ 2 ∣ u.leadingCoeff) :
    (u.map (Int.castRingHom (ZMod p))).natDegree < u.natDegree ∧
    ∃ u0 u1 : Polynomial ℤ,
      u = u0 + C (p : ℤ) * u1 ∧
      (∀ k, (u.map (Int.castRingHom (ZMod p))).natDegree < k → u0.coeff k = 0) ∧
      ¬ (p : ℤ) ∣ u0.coeff (u.map (Int.castRingHom (ZMod p))).natDegree ∧
      (∀ k, u.natDegree < k → u1.coeff k = 0) ∧
      ¬ (p : ℤ) ∣ u1.coeff u.natDegree := by
  set du := (u.map (Int.castRingHom (ZMod p))).natDegree
  have hdu_le : du ≤ u.natDegree := Polynomial.natDegree_map_le
  have hdu_lt : du < u.natDegree := by
    by_contra hge
    have heq : du = u.natDegree := by omega
    have hlc0 : (u.map (Int.castRingHom (ZMod p))).coeff du = 0 := by
      rw [heq, Polynomial.coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdu_dvd
    exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne hlc0
  have hdvd_hi : ∀ k, du < k → (p : ℤ) ∣ u.coeff k := by
    intro k hk
    have hz : (u.map (Int.castRingHom (ZMod p))).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
    rw [Polynomial.coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  let u0 : Polynomial ℤ := ∑ k ∈ Finset.range (du + 1), C (u.coeff k) * X ^ k
  let u1 : Polynomial ℤ := ∑ k ∈ Finset.Ioc du u.natDegree, C (u.coeff k / (p : ℤ)) * X ^ k
  have hu0_c : ∀ k, u0.coeff k = if k ≤ du then u.coeff k else 0 := by
    intro k
    unfold u0
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hu1_c : ∀ k, u1.coeff k = if du < k ∧ k ≤ u.natDegree then u.coeff k / (p : ℤ) else 0 := by
    intro k
    unfold u1
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Ioc]
  refine ⟨hdu_lt, u0, u1, ?_, ?_, ?_, ?_, ?_⟩
  · ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hu0_c, hu1_c]
    by_cases h1 : k ≤ du
    · rw [if_pos h1, if_neg (by omega), mul_zero, add_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : k ≤ u.natDegree
      · rw [if_pos ⟨by omega, h2⟩]
        exact (Int.mul_ediv_cancel' (hdvd_hi k (by omega))).symm
      · rw [if_neg (by omega), mul_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro k hk; rw [hu0_c, if_neg (by omega)]
  · rw [hu0_c, if_pos le_rfl]
    intro hd
    have hz : (u.map (Int.castRingHom (ZMod p))).coeff du = 0 := by
      rw [Polynomial.coeff_map]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne hz
  · intro k hk; rw [hu1_c, if_neg (by omega)]
  · rw [hu1_c, if_pos ⟨hdu_lt, le_rfl⟩]
    intro hd
    apply hdu_nsq
    have hmul : (p : ℤ) * (u.coeff u.natDegree / (p : ℤ)) = u.leadingCoeff :=
      Int.mul_ediv_cancel' hdu_dvd
    obtain ⟨t, ht⟩ := hd
    refine ⟨t, ?_⟩
    rw [← hmul, ht]; ring

private lemma coeff_mul_eq_zero_of_gt {P Q : Polynomial ℤ} {a b k : ℕ}
    (hP : ∀ i, a < i → P.coeff i = 0) (hQ : ∀ j, b < j → Q.coeff j = 0) (hk : a + b < k) :
    (P * Q).coeff k = 0 := by
  have hPd : P.natDegree ≤ a := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP
  have hQd : Q.natDegree ≤ b := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQ
  have hmul : (P * Q).natDegree ≤ a + b := le_trans Polynomial.natDegree_mul_le (add_le_add hPd hQd)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hmul hk)

private lemma coeff_mul_top {P Q : Polynomial ℤ} {a b : ℕ}
    (hP : ∀ i, a < i → P.coeff i = 0) (hPa : P.coeff a ≠ 0)
    (hQ : ∀ j, b < j → Q.coeff j = 0) (hQb : Q.coeff b ≠ 0) :
    (P * Q).coeff (a + b) = P.coeff a * Q.coeff b := by
  have hPd : P.natDegree = a := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hP)
    (Polynomial.le_natDegree_of_ne_zero hPa)
  have hQd : Q.natDegree = b := le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQ)
    (Polynomial.le_natDegree_of_ne_zero hQb)
  have hP0 : P ≠ 0 := by intro h0; subst h0; exact hPa (by simp)
  have hQ0 : Q ≠ 0 := by intro h0; subst h0; exact hQb (by simp)
  have hmul : (P * Q).natDegree = a + b := by rw [Polynomial.natDegree_mul hP0 hQ0, hPd, hQd]
  calc (P * Q).coeff (a + b) = (P * Q).leadingCoeff := by rw [Polynomial.leadingCoeff, hmul]
    _ = P.leadingCoeff * Q.leadingCoeff := Polynomial.leadingCoeff_mul P Q
    _ = P.coeff a * Q.coeff b := by rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hPd, hQd]

private lemma deg_sub_mod_eq_half {n p g : ℕ} {u v : Polynomial ℤ}
    (hp : p.Prime) [Fact p.Prime]
    (huv : aperyPolyZ n = u * v)
    (hdeg_sum : u.natDegree + v.natDegree = n)
    (hdu_dvd : (p : ℤ) ∣ u.leadingCoeff) (hdv_dvd : (p : ℤ) ∣ v.leadingCoeff)
    (hnd_cube : ¬ (p : ℤ) ^ 3 ∣ (aperyPolyZ n).leadingCoeff)
    (hhi_sq : ∀ k, g < k → (p : ℤ) ^ 2 ∣ (aperyPolyZ n).coeff k)
    (hf_ne : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) ≠ 0)
    (hdeg_fmod : ((aperyPolyZ n).map (Int.castRingHom (ZMod p))).natDegree = g) :
    (n - g) % 2 = 0 ∧ u.natDegree = (u.map (Int.castRingHom (ZMod p))).natDegree + (n - g) / 2 := by
  have hmap_mul : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) =
      u.map (Int.castRingHom (ZMod p)) * v.map (Int.castRingHom (ZMod p)) := by rw [huv, Polynomial.map_mul]
  have hum_ne : u.map (Int.castRingHom (ZMod p)) ≠ 0 := by intro h0; apply hf_ne; rw [hmap_mul, h0, zero_mul]
  have hvm_ne : v.map (Int.castRingHom (ZMod p)) ≠ 0 := by intro h0; apply hf_ne; rw [hmap_mul, h0, mul_zero]
  have hd_sum : (u.map (Int.castRingHom (ZMod p))).natDegree + (v.map (Int.castRingHom (ZMod p))).natDegree = g := by
    rw [← hdeg_fmod, hmap_mul, Polynomial.natDegree_mul hum_ne hvm_ne]
  have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
    rw [huv, Polynomial.leadingCoeff_mul]
  have hdu_nsq : ¬ (p : ℤ) ^ 2 ∣ u.leadingCoeff := by
    intro h2; apply hnd_cube; rw [hlc_mul]
    have h3 : (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * (p : ℤ) := by ring
    rw [h3]; exact mul_dvd_mul h2 hdv_dvd
  have hdv_nsq : ¬ (p : ℤ) ^ 2 ∣ v.leadingCoeff := by
    intro h2; apply hnd_cube; rw [hlc_mul]
    have h3 : (p : ℤ) ^ 3 = (p : ℤ) * (p : ℤ) ^ 2 := by ring
    rw [h3]; exact mul_dvd_mul hdu_dvd h2
  obtain ⟨hdu_lt, u0, u1, hu_eq, hu0_hi, hu0_nd, hu1_hi, hu1_nd⟩ :=
    split_mod_p u hum_ne hdu_dvd hdu_nsq
  obtain ⟨hdv_lt, v0, v1, hv_eq, hv0_hi, hv0_nd, hv1_hi, hv1_nd⟩ :=
    split_mod_p v hvm_ne hdv_dvd hdv_nsq
  have hp_int_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_ne0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu0_ne : u0.coeff (u.map (Int.castRingHom (ZMod p))).natDegree ≠ 0 := fun h0 => hu0_nd (by rw [h0]; exact dvd_zero _)
  have hu1_ne : u1.coeff u.natDegree ≠ 0 := fun h0 => hu1_nd (by rw [h0]; exact dvd_zero _)
  have hv0_ne : v0.coeff (v.map (Int.castRingHom (ZMod p))).natDegree ≠ 0 := fun h0 => hv0_nd (by rw [h0]; exact dvd_zero _)
  have hv1_ne : v1.coeff v.natDegree ≠ 0 := fun h0 => hv1_nd (by rw [h0]; exact dvd_zero _)
  have hcross_dvd : ∀ k, g < k → (p : ℤ) ∣ (u0 * v1 + u1 * v0).coeff k := by
    intro k hk
    have hexp : aperyPolyZ n = u0 * v0 + C (p : ℤ) * (u0 * v1 + u1 * v0) + C ((p : ℤ) ^ 2) * (u1 * v1) := by
      rw [huv, hu_eq, hv_eq, map_pow]; ring
    have hc := congrArg (fun P => P.coeff k) hexp
    rw [Polynomial.coeff_add, Polynomial.coeff_add,
      coeff_mul_eq_zero_of_gt hu0_hi hv0_hi (by omega), zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hc
    have hsq := hhi_sq k hk
    rw [hc] at hsq
    have hd1 : (p : ℤ) ^ 2 ∣ (p : ℤ) * (u0 * v1 + u1 * v0).coeff k := by
      have h2 : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * (u1 * v1).coeff k := dvd_mul_right _ _
      exact (dvd_add_left h2).mp hsq
    obtain ⟨t, ht⟩ := hd1
    refine ⟨t, ?_⟩
    apply mul_left_cancel₀ hp_ne0
    calc (p : ℤ) * (u0 * v1 + u1 * v0).coeff k = (p : ℤ) ^ 2 * t := ht
      _ = (p : ℤ) * ((p : ℤ) * t) := by ring
  have hgap_eq : (u.map (Int.castRingHom (ZMod p))).natDegree + v.natDegree =
      u.natDegree + (v.map (Int.castRingHom (ZMod p))).natDegree := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hK_gt : g < u.natDegree + (v.map (Int.castRingHom (ZMod p))).natDegree := by omega
      have hd := hcross_dvd (u.natDegree + (v.map (Int.castRingHom (ZMod p))).natDegree) hK_gt
      rw [Polynomial.coeff_add, coeff_mul_eq_zero_of_gt hu0_hi hv1_hi hlt, zero_add,
        coeff_mul_top hu1_hi hu1_ne hv0_hi hv0_ne] at hd
      rcases hp_int_prime.dvd_or_dvd hd with h1 | h2
      · exact hu1_nd h1
      · exact hv0_nd h2
    · have hK_gt : g < (u.map (Int.castRingHom (ZMod p))).natDegree + v.natDegree := by omega
      have hd := hcross_dvd ((u.map (Int.castRingHom (ZMod p))).natDegree + v.natDegree) hK_gt
      rw [Polynomial.coeff_add, coeff_mul_eq_zero_of_gt hu1_hi hv0_hi hgt, add_zero,
        coeff_mul_top hu0_hi hu0_ne hv1_hi hv1_ne] at hd
      rcases hp_int_prime.dvd_or_dvd hd with h1 | h2
      · exact hu0_nd h1
      · exact hv1_nd h2
  exact ⟨by omega, by omega⟩

/-! ### Part 7: `checkStep_sound`, `checkStepsGo_sound`, `checkCert_sound` -/

private lemma checkStep_sound {n mask : ℕ} {s : Step} {mask' : ℕ}
    {u v : Polynomial ℤ}
    (huv : aperyPolyZ n = u * v)
    (hu_pos : 1 ≤ u.natDegree) (hu_le : u.natDegree ≤ n / 2)
    (hbit : Nat.testBit mask u.natDegree = true)
    (hstep : checkStep n mask s = some mask') :
    Nat.testBit mask' u.natDegree = true := by
  have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hu_pos
  have hf0 : aperyPolyZ n ≠ 0 := by
    intro h0
    have := aperyPolyZ_natDegree n
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  have hv0 : v ≠ 0 := by intro h0; rw [h0, mul_zero] at huv; exact hf0 huv
  have hdeg_sum : u.natDegree + v.natDegree = n := by
    have := congrArg Polynomial.natDegree huv
    rw [aperyPolyZ_natDegree, Polynomial.natDegree_mul hu0 hv0] at this
    exact this.symm
  cases s with
  | qNoRoot q =>
      unfold checkStep at hstep; dsimp only at hstep
      cases hcond : Nat.beq mask 2 && isPrimeSmall q && Nat.ble (2 * n + 1) q
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        have ⟨hc12, hc3⟩ := Bool.and_eq_true_iff.mp hcond
        have ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc12
        have hm2 : mask = 2 := Nat.eq_of_beq_eq_true hc1
        have ⟨hq, hq1369⟩ := isPrimeSmall_sound hc2
        have hgt : 2 * n + 1 ≤ q := Nat.le_of_ble_eq_true hc3
        cases hnr : checkNoRootGo q (n + 1) (aperyModP n q n) q 0
        · rw [hnr] at hstep; simp at hstep
        · exfalso
          have : Fact q.Prime := ⟨hq⟩
          have hu1 : u.natDegree = 1 := by
            rw [hm2] at hbit
            have hlt : u.natDegree < 2 := by
              by_contra hge
              have : Nat.testBit 2 u.natDegree = false := by
                rw [Nat.testBit_eq_decide_div_mod_eq]
                have hpow : 4 ≤ 2 ^ u.natDegree := by
                  have : 2 ^ 2 ≤ 2 ^ u.natDegree := Nat.pow_le_pow_right (by decide) (by omega)
                  exact this
                have hdiv : 2 / 2 ^ u.natDegree = 0 := Nat.div_eq_of_lt (by omega)
                simp [hdiv]
              rw [this] at hbit; exact absurd hbit (by decide)
            omega
          have hnd_sq : ¬ q ∣ ((2 * n).choose n) ^ 2 := by
            intro hd
            exact not_dvd_central_binom_of_gt (n := n) hq (by omega) (hq.dvd_of_dvd_pow hd)
          have hnd_lc : ¬ (q : ℤ) ∣ (aperyPolyZ n).leadingCoeff := by
            rw [aperyPolyZ_leadingCoeff, Int.natCast_dvd_natCast]
            exact hnd_sq
          have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
            rw [huv, Polynomial.leadingCoeff_mul]
          have hnd_u : (Int.castRingHom (ZMod q)) u.leadingCoeff ≠ 0 := by
            intro h0
            have hd : (q : ℤ) ∣ u.leadingCoeff := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0
            exact hnd_lc (by rw [hlc_mul]; exact dvd_mul_of_dvd_left hd _)
          have hdeg_um : (u.map (Int.castRingHom (ZMod q))).natDegree = 1 := by
            rw [natDegree_map_eq_of_lc_ne _ hnd_u, hu1]
          obtain ⟨r, hr⟩ := linear_has_root hdeg_um
          have hdvd_map : u.map (Int.castRingHom (ZMod q)) ∣ (aperyPolyZ n).map (Int.castRingHom (ZMod q)) := by
            refine ⟨v.map (Int.castRingHom (ZMod q)), ?_⟩
            rw [huv, Polynomial.map_mul]
          have hf_ev : ((aperyPolyZ n).map (Int.castRingHom (ZMod q))).eval r = 0 := by
            obtain ⟨w, hw⟩ := hdvd_map
            rw [hw, Polynomial.eval_mul, hr, zero_mul]
          have hap := aperyModP_eq_map_gt2n (n := n) hq hq1369 (by omega)
          rw [← hap.2] at hf_ev
          have hno := checkNoRootGo_sound hq.pos (by omega) q 0 hnr r.val (Nat.zero_le _) (by simpa using ZMod.val_lt r)
          rw [ZMod.natCast_zmod_val] at hno
          exact hno hf_ev
  | modP p D lc sirs birs =>
      unfold checkStep at hstep; dsimp only at hstep
      set g := p - n - 1
      cases hcond : isPrimeSmall p && Nat.ble (n + 1) p && Nat.ble p (2 * n) &&
          Nat.ble 1 lc && Nat.ble lc (p - 1) && Nat.ble g 107 && Nat.ble (2 * g + 1) n
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hp_all, hlo_b⟩, hhi_b⟩, hlc1_b⟩, hlc2_b⟩, hg73_b⟩, h2g_b⟩
        have ⟨hp, hp1369⟩ := isPrimeSmall_sound hp_all
        have : Fact p.Prime := ⟨hp⟩
        have hlo : n + 1 ≤ p := Nat.le_of_ble_eq_true hlo_b
        have hhi : p ≤ 2 * n := Nat.le_of_ble_eq_true hhi_b
        have hlc1 : 1 ≤ lc := Nat.le_of_ble_eq_true hlc1_b
        have hlc2 : lc ≤ p - 1 := Nat.le_of_ble_eq_true hlc2_b
        have hg73 : g ≤ 107 := Nat.le_of_ble_eq_true hg73_b
        have h2g : 2 * g + 1 ≤ n := Nat.le_of_ble_eq_true h2g_b
        cases hS : checkFactors p D true sirs with
        | none => rw [hS] at hstep; simp at hstep
        | some sres =>
            obtain ⟨degS, prodS⟩ := sres
            rw [hS] at hstep; dsimp only at hstep
            cases hB : checkFactors p D false birs with
            | none => rw [hB] at hstep; simp at hstep
            | some bres =>
                obtain ⟨degB, prodB⟩ := bres
                rw [hB] at hstep; dsimp only at hstep
                cases hdeg : Nat.beq (degS + degB) g
                · rw [hdeg] at hstep; simp at hstep
                · rw [hdeg] at hstep; dsimp only at hstep
                  have hdeg_eq : degS + degB = g := Nat.eq_of_beq_eq_true hdeg
                  set prodAll := mulClean p g (scaleLanesGo p lc (degS + 1) 1 prodS 0) prodB
                  set target := aperyModP n p g
                  cases heq : Nat.beq prodAll target
                  · rw [heq] at hstep; simp at hstep
                  · rw [heq] at hstep; dsimp only at hstep
                    have hprod_eq : prodAll = target := Nat.eq_of_beq_eq_true heq
                    set loMask := mask &&& ((1 <<< (g + 1)) - 1)
                    set half := (n - g) / 2
                    set hiEmpty := Nat.beq (mask >>> half) 0
                    set evenGap := Nat.beq ((n - g) % 2) 0
                    set needCase3 := evenGap && !hiEmpty
                    set okLo := Nat.beq (loMask >>> (D + 1)) 0
                    set okC3 := !needCase3 || Nat.beq (mask >>> (half + D + 1)) 0
                    cases hok : okLo && okC3
                    · rw [hok] at hstep; simp at hstep
                    · rw [hok] at hstep; dsimp only at hstep
                      simp only [Option.some.injEq] at hstep
                      subst hstep
                      have ⟨hokLo_b, hokC3_b⟩ := Bool.and_eq_true_iff.mp hok
                      have hlo_shr0 : loMask >>> (D + 1) = 0 := Nat.eq_of_beq_eq_true hokLo_b
                      obtain ⟨hdegS_le, hprodS_lanes, hprodS_mon, hprodS_deg, hs, hhs_len, hhs_all, hprodS_poly⟩ :=
                        checkFactors_small_sound hp hp1369 sirs degS prodS hS
                      obtain ⟨hdegB_le, hprodB_lanes, hprodB_mon, hprodB_deg, hrem_no⟩ :=
                        checkFactors_big_sound hp hp1369 birs degB prodB hB
                      have hpB : p < B := lt_of_le_of_lt hp1369 B_gt_1369
                      have hsc := scaleLanesGo_sound (p := p) (c := lc) hp.one_le hpB (degS + 1) prodS
                      have hmc := mulClean_sound hp.two_le hp1369 (by omega : degS + degB ≤ 109) hsc.1 hprodB_lanes
                      have hap := aperyModP_eq_map_mid hp hp1369 (by omega) hhi
                      have hpg : g + 1 = p - n := by omega
                      have hap_g : toPoly p (g + 1) target = (aperyPolyZ n).map (Int.castRingHom (ZMod p)) := by
                        have h2 := hap.2
                        change toPoly p (p - n) target = _ at h2
                        rwa [← hpg] at h2
                      have hf_eq : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) =
                          C (lc : ZMod p) * hs.prod * toPoly p (degB + 1) prodB := by
                        rw [← hap_g, ← hprod_eq]
                        dsimp only [prodAll]
                        rw [← hdeg_eq]
                        rw [hmc.2, hsc.2, hprodS_poly]
                      have hlc_ne : (lc : ZMod p) ≠ 0 := by
                        intro h0
                        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff lc p).mp h0)
                        omega
                      have hdeg_fmod : ((aperyPolyZ n).map (Int.castRingHom (ZMod p))).natDegree = g := by
                        rw [hf_eq, mul_assoc, Polynomial.natDegree_C_mul hlc_ne, ← hprodS_poly,
                          hprodS_mon.natDegree_mul hprodB_mon, hprodS_deg, hprodB_deg, hdeg_eq]
                      have hf_ne : (aperyPolyZ n).map (Int.castRingHom (ZMod p)) ≠ 0 := by
                        intro h0
                        have hc0 := congrArg (fun P => P.coeff 0) h0
                        rw [Polynomial.coeff_map, aperyPolyZ_coeff, if_pos (Nat.zero_le n)] at hc0
                        simp at hc0
                      set um := u.map (Int.castRingHom (ZMod p))
                      have hum_dvd : um ∣ C (lc : ZMod p) * hs.prod * toPoly p (degB + 1) prodB := by
                        rw [← hf_eq]
                        exact ⟨v.map (Int.castRingHom (ZMod p)), by rw [huv, Polynomial.map_mul]⟩
                      have hum_ne : um ≠ 0 := by
                        intro h0; apply hf_ne; rw [huv, Polynomial.map_mul]; exact mul_eq_zero_of_left h0 _
                      have hum_sm : um.natDegree ≤ D → Nat.testBit (subsetMask sirs) um.natDegree = true := by
                        intro humD
                        have hcop_rem : IsCoprime um (toPoly p (degB + 1) prodB) :=
                          isCoprime_of_no_factor_le hum_ne humD hrem_no
                        have hum_dvd_hs : um ∣ hs.prod := by
                          have h1 : um ∣ C (lc : ZMod p) * hs.prod := hcop_rem.dvd_of_dvd_mul_right hum_dvd
                          obtain ⟨w, hw⟩ := h1
                          refine ⟨C (lc : ZMod p)⁻¹ * w, ?_⟩
                          calc hs.prod = C (lc : ZMod p)⁻¹ * (C (lc : ZMod p) * hs.prod) := by
                                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]
                            _ = C (lc : ZMod p)⁻¹ * (um * w) := by rw [hw]
                            _ = um * (C (lc : ZMod p)⁻¹ * w) := by ring
                        exact deg_dvd_prod_irred_mask hhs_len hhs_all hum_dvd_hs
                      have hdv_dvd : (p : ℤ) ∣ v.leadingCoeff := by
                        by_contra hnv
                        have hv_lc_ne : (Int.castRingHom (ZMod p)) v.leadingCoeff ≠ 0 :=
                          fun hv_z => hnv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hv_z)
                        have hv_deg : (v.map (Int.castRingHom (ZMod p))).natDegree = v.natDegree :=
                          natDegree_map_eq_of_lc_ne _ hv_lc_ne
                        have hv_dvd : v.map (Int.castRingHom (ZMod p)) ∣ (aperyPolyZ n).map (Int.castRingHom (ZMod p)) :=
                          ⟨u.map (Int.castRingHom (ZMod p)), by rw [huv, Polynomial.map_mul, mul_comm]⟩
                        have hv_le := Polynomial.natDegree_le_of_dvd hv_dvd hf_ne
                        omega
                      have hallow : Nat.testBit (match needCase3 with
                          | true => subsetMask sirs ||| (subsetMask sirs <<< half)
                          | false => subsetMask sirs) u.natDegree = true := by
                        by_cases hdu_dvd : (p : ℤ) ∣ u.leadingCoeff
                        · have hnd_cube : ¬ (p : ℤ) ^ 3 ∣ (aperyPolyZ n).leadingCoeff := by
                            rw [aperyPolyZ_leadingCoeff]
                            have : ((p : ℤ) ^ 3) = (((p ^ 3 : ℕ) : ℤ)) := by push_cast; rfl
                            rw [this, Int.natCast_dvd_natCast]
                            exact not_cube_dvd_central_binom_sq hp (by omega) hhi
                          have hhi_sq : ∀ k, g < k → (p : ℤ) ^ 2 ∣ (aperyPolyZ n).coeff k := by
                            intro k hk
                            rw [aperyPolyZ_coeff]
                            by_cases hkn : k ≤ n
                            · rw [if_pos hkn]
                              have : ((p : ℤ) ^ 2) = (((p ^ 2 : ℕ) : ℤ)) := by push_cast; rfl
                              rw [this, Int.natCast_dvd_natCast]
                              have hd := nat_dvd_choose_mid hp (by omega) (by omega) hkn
                              exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) _
                            · rw [if_neg hkn]; exact dvd_zero _
                          have ⟨heven, hdeg_eq3⟩ :=
                            deg_sub_mod_eq_half hp huv hdeg_sum hdu_dvd hdv_dvd hnd_cube hhi_sq hf_ne hdeg_fmod
                          change u.natDegree = um.natDegree + half at hdeg_eq3
                          have heven_t : evenGap = true := nat_beq_of_eq heven
                          have hhi_f : hiEmpty = false := by
                            cases h : hiEmpty
                            · rfl
                            · have hshr0 : mask >>> half = 0 := Nat.eq_of_beq_eq_true h
                              have htb : Nat.testBit (mask >>> half) um.natDegree = true := by
                                rw [Nat.testBit_shiftRight, add_comm, ← hdeg_eq3]
                                exact hbit
                              rw [hshr0, Nat.zero_testBit] at htb
                              exact absurd htb (by decide)
                          have hnc3 : needCase3 = true := by simp [needCase3, heven_t, hhi_f]
                          have hhi_shr0 : mask >>> (half + D + 1) = 0 := by
                            dsimp only [okC3] at hokC3_b
                            rw [hnc3] at hokC3_b
                            exact Nat.eq_of_beq_eq_true (by simpa using hokC3_b)
                          have hum_le_D : um.natDegree ≤ D := by
                            by_contra hgtD
                            push Not at hgtD
                            have htb : Nat.testBit (mask >>> (half + D + 1)) (u.natDegree - (half + D + 1)) = true := by
                              rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' (by omega)]
                              exact hbit
                            rw [hhi_shr0, Nat.zero_testBit] at htb
                            exact absurd htb (by decide)
                          have hsm := hum_sm hum_le_D
                          rw [hnc3]; dsimp only
                          rw [Nat.testBit_or, Nat.testBit_shiftLeft]
                          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                          right
                          exact ⟨by omega, by simpa [hdeg_eq3, Nat.add_sub_cancel] using hsm⟩
                        · have hu_lc_ne : (Int.castRingHom (ZMod p)) u.leadingCoeff ≠ 0 :=
                            fun hu_z => hdu_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hu_z)
                          have hum_deg : um.natDegree = u.natDegree := natDegree_map_eq_of_lc_ne _ hu_lc_ne
                          have hu_le_g : u.natDegree ≤ g := by
                            rw [← hum_deg, ← hdeg_fmod]
                            exact Polynomial.natDegree_le_of_dvd (by rw [hf_eq]; exact hum_dvd) hf_ne
                          have hlo_bit : Nat.testBit loMask u.natDegree = true := by
                            rw [Nat.testBit_and, hbit, Bool.true_and]
                            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_eq_decide_div_mod_eq]
                            have h1 : 1 ≤ 2 ^ (g + 1 - u.natDegree) := Nat.one_le_pow _ _ (by decide)
                            have h2 : 1 ≤ 2 ^ u.natDegree := Nat.one_le_pow _ _ (by decide)
                            have hmul : 2 ^ (g + 1 - u.natDegree) * 2 ^ u.natDegree = 2 ^ (g + 1) := by
                              rw [← pow_add, Nat.sub_add_cancel (by omega)]
                            have hsplit : 2 ^ (g + 1) - 1 =
                                2 ^ u.natDegree * (2 ^ (g + 1 - u.natDegree) - 1) + (2 ^ u.natDegree - 1) := by
                              zify [h1, h2, Nat.one_le_pow (g + 1) 2 (by decide)]
                              have hmulZ : ((2 ^ (g + 1 - u.natDegree) : ℕ) : ℤ) * ((2 ^ u.natDegree : ℕ) : ℤ) =
                                  ((2 ^ (g + 1) : ℕ) : ℤ) := by exact_mod_cast hmul
                              linarith
                            have hlt_r : 2 ^ u.natDegree - 1 < 2 ^ u.natDegree := by omega
                            rw [hsplit, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_r, add_zero]
                            obtain ⟨t, ht⟩ : ∃ t, g + 1 - u.natDegree = t + 1 := ⟨g - u.natDegree, by omega⟩
                            rw [ht, pow_succ']
                            have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
                            have hodd : (2 * 2 ^ t - 1) % 2 = 1 := by omega
                            simp [hodd]
                          have hu_le_D : u.natDegree ≤ D := by
                            by_contra hgtD
                            push Not at hgtD
                            have htb : Nat.testBit (loMask >>> (D + 1)) (u.natDegree - (D + 1)) = true := by
                              rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hgtD]
                              exact hlo_bit
                            rw [hlo_shr0, Nat.zero_testBit] at htb
                            exact absurd htb (by decide)
                          have hsm := hum_sm (by omega)
                          rw [hum_deg] at hsm
                          cases needCase3
                          · exact hsm
                          · dsimp only; rw [Nat.testBit_or, hsm]; rfl
                      rw [Nat.testBit_and, hbit, hallow]; rfl

private lemma checkStepsGo_cons (n mask : ℕ) (s : Step) (ss : List Step) :
    checkStepsGo n mask (s :: ss) =
      match checkStep n mask s with
      | none => false
      | some mask' => checkStepsGo n mask' ss := rfl

private lemma checkStepsGo_sound {n : ℕ} {u v : Polynomial ℤ}
    (huv : aperyPolyZ n = u * v) (hu_pos : 1 ≤ u.natDegree) (hu_le : u.natDegree ≤ n / 2) :
    ∀ ss mask, Nat.testBit mask u.natDegree = true →
    checkStepsGo n mask ss = true → False := by
  intro ss
  induction ss with
  | nil =>
      intro mask hbit hck
      change Nat.beq mask 0 = true at hck
      have hm0 : mask = 0 := Nat.eq_of_beq_eq_true hck
      rw [hm0, Nat.zero_testBit] at hbit
      exact absurd hbit (by decide)
  | cons s ss ih =>
      intro mask hbit hck
      rw [checkStepsGo_cons] at hck
      cases hs : checkStep n mask s with
      | none => rw [hs] at hck; simp at hck
      | some mask' =>
          rw [hs] at hck
          exact ih mask' (checkStep_sound huv hu_pos hu_le hbit hs) hck

private lemma checkCert_sound {n : ℕ} {c : Cert} (hn : 1 ≤ n) (hnp : ¬ n.Prime) (hck : checkCert n c = true) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  rw [aperyPoly_eq_map]
  have hmap : Int.castRingHom ℚ = algebraMap ℤ ℚ := by ext; simp
  rw [hmap]
  have hiff := (aperyPolyZ_isPrimitive n).irreducible_iff_irreducible_map_fraction_map (K := ℚ)
  rw [← hiff]
  cases c with
  | primeSkip =>
      unfold checkCert at hck; dsimp only at hck
      exact absurd (isPrimeSmall_sound hck).1 hnp
  | qIrred q =>
      unfold checkCert at hck; dsimp only at hck
      cases hcond : isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 109
      · rw [hcond] at hck; simp at hck
      · rw [hcond] at hck; dsimp only at hck
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨hq_b, hgt_b⟩, hn2_b⟩, hn75_b⟩
        have ⟨hq, hq1369⟩ := isPrimeSmall_sound hq_b
        have : Fact q.Prime := ⟨hq⟩
        have hgt : 2 * n + 1 ≤ q := Nat.le_of_ble_eq_true hgt_b
        have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn2_b
        have hn75 : n ≤ 109 := Nat.le_of_ble_eq_true hn75_b
        have hqB : q < B := lt_of_le_of_lt hq1369 B_gt_1369
        have hap := aperyModP_eq_map_gt2n (n := n) hq hq1369 (by omega)
        set f := aperyModP n q n
        set lc := f / B ^ n
        set inv := powModNat lc (q - 2) q
        set fMonic := scaleLanesGo q inv (n + 1) 1 f 0
        set mtail := fMonic % B ^ n
        simp only [powB_eq] at hck
        have hsp_f := lanesLe_split_top hap.1
        have hlc_coeff : (lc : ZMod q) = ((((2 * n).choose n) ^ 2 : ℕ) : ZMod q) := by
          have hcf := congrArg (fun P => P.coeff n) hap.2
          rw [toPoly_split_top hap.1] at hcf
          simp only [Polynomial.coeff_add, toPoly_coeff_of_ge q n _ n le_rfl, zero_add,
            Polynomial.coeff_C_mul_X_pow, ↓reduceIte, Polynomial.coeff_map,
            aperyPolyZ_coeff, if_pos le_rfl, Nat.choose_self, one_pow, one_mul] at hcf
          rw [two_mul]
          simpa using hcf
        have hnd_sq : ¬ q ∣ ((2 * n).choose n) ^ 2 := by
          intro hd
          exact not_dvd_central_binom_of_gt (n := n) hq (by omega) (hq.dvd_of_dvd_pow hd)
        have hlc_ne : (lc : ZMod q) ≠ 0 := by
          rw [hlc_coeff]
          intro h0
          exact hnd_sq ((ZMod.natCast_eq_zero_iff _ q).mp h0)
        have hinv_mul := powModNat_inv hq hq1369 hlc_ne
        have hsc := scaleLanesGo_sound (p := q) (c := inv) hq.one_le hqB (n + 1) f
        have hsp_m := lanesLe_split_top hsc.1
        have htop_one : fMonic / B ^ n = 1 := by
          have hcf := congrArg (fun P => P.coeff n) hsc.2
          rw [toPoly_split_top hsc.1, toPoly_split_top hap.1] at hcf
          simp only [Polynomial.coeff_add, toPoly_coeff_of_ge q n _ n le_rfl, zero_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcf
          change ((fMonic / B ^ n : ℕ) : ZMod q) = (inv : ZMod q) * (lc : ZMod q) at hcf
          rw [hinv_mul] at hcf
          have hle_q : fMonic / B ^ n < q := by
            have hle1 : fMonic / B ^ n ≤ q - 1 := hsp_m.2
            omega
          have hval := congrArg ZMod.val hcf
          rw [ZMod.val_natCast_of_lt hle_q, ZMod.val_one] at hval
          exact hval
        have hfull_eq : fMonic = mtail + B ^ n := by
          have := Nat.div_add_mod fMonic (B ^ n)
          rw [htop_one, mul_one, add_comm] at this
          exact this.symm
        have hno := checkNoFactorPacked_sound hq hq1369 hsp_m.1 hfull_eq hck
        have hm_poly : toPoly q (n + 1) fMonic = X ^ n + toPoly q n mtail := by
          rw [hfull_eq]; exact add_powB_toPoly (by omega) (by omega) hsp_m.1
        have hdeg_m : (X ^ n + toPoly q n mtail : Polynomial (ZMod q)).natDegree = n := monic_natDegree_eq
        have hirr_m : Irreducible (X ^ n + toPoly q n mtail : Polynomial (ZMod q)) :=
          irred_of_no_factor_le (by rw [hdeg_m]; omega) (by rw [hdeg_m]; exact hno)
        have hfne : aperyPolyZ n ≠ 0 := by
          intro h0; have := aperyPolyZ_natDegree n; rw [h0, Polynomial.natDegree_zero] at this; omega
        have hfnu : ¬ IsUnit (aperyPolyZ n) := by
          intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [aperyPolyZ_natDegree] at this; omega
        refine ⟨hfnu, ?_⟩
        intro u v huv
        by_contra hneither
        push Not at hneither
        obtain ⟨hnu_u, hnu_v⟩ := hneither
        have hprim := aperyPolyZ_isPrimitive n
        have hdeg_pos : ∀ w : Polynomial ℤ, w ∣ aperyPolyZ n → ¬ IsUnit w → 1 ≤ w.natDegree := by
          intro w hwd hwnu
          by_contra h0
          have hw0 : w.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hwd hwnu
          exact hwnu (Polynomial.isUnit_C.mpr (hprim (w.coeff 0) hwd))
        have hu_pos : 1 ≤ u.natDegree := hdeg_pos u ⟨v, huv⟩ hnu_u
        have hv_pos : 1 ≤ v.natDegree := hdeg_pos v ⟨u, by rw [mul_comm]; exact huv⟩ hnu_v
        have hnd_lc : ¬ (q : ℤ) ∣ (aperyPolyZ n).leadingCoeff := by
          rw [aperyPolyZ_leadingCoeff, Int.natCast_dvd_natCast]
          exact hnd_sq
        have hlc_mul : (aperyPolyZ n).leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
          rw [huv, Polynomial.leadingCoeff_mul]
        have hu_lc_ne : (Int.castRingHom (ZMod q)) u.leadingCoeff ≠ 0 := by
          intro h0; exact hnd_lc (by rw [hlc_mul]; exact dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0) _)
        have hv_lc_ne : (Int.castRingHom (ZMod q)) v.leadingCoeff ≠ 0 := by
          intro h0; exact hnd_lc (by rw [hlc_mul]; exact dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0) _)
        have hfac_m : (X ^ n + toPoly q n mtail : Polynomial (ZMod q)) =
            (C (inv : ZMod q) * u.map (Int.castRingHom (ZMod q))) * v.map (Int.castRingHom (ZMod q)) := by
          rw [← hm_poly, hsc.2, hap.2, huv, Polynomial.map_mul, mul_assoc]
        rcases hirr_m.isUnit_or_isUnit hfac_m with h1 | h2
        · have hu_unit : IsUnit (u.map (Int.castRingHom (ZMod q))) :=
            isUnit_of_mul_isUnit_right h1
          have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
          rw [natDegree_map_eq_of_lc_ne _ hu_lc_ne] at h0; omega
        · have h0 := Polynomial.natDegree_eq_zero_of_isUnit h2
          rw [natDegree_map_eq_of_lc_ne _ hv_lc_ne] at h0; omega
  | steps ss =>
      unfold checkCert at hck; dsimp only at hck
      have hfne : aperyPolyZ n ≠ 0 := by
        intro h0; have := aperyPolyZ_natDegree n; rw [h0, Polynomial.natDegree_zero] at this; omega
      have hfnu : ¬ IsUnit (aperyPolyZ n) := by
        intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [aperyPolyZ_natDegree] at this; omega
      refine ⟨hfnu, ?_⟩
      intro u v huv
      by_contra hneither
      push Not at hneither
      obtain ⟨hnu_u, hnu_v⟩ := hneither
      have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact hfne huv
      have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; exact hfne huv
      have hprim := aperyPolyZ_isPrimitive n
      have hdeg_pos : ∀ w : Polynomial ℤ, w ∣ aperyPolyZ n → ¬ IsUnit w → 1 ≤ w.natDegree := by
        intro w hwd hwnu
        by_contra h0
        have hw0 : w.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hwd hwnu
        exact hwnu (Polynomial.isUnit_C.mpr (hprim (w.coeff 0) hwd))
      have hu_pos : 1 ≤ u.natDegree := hdeg_pos u ⟨v, huv⟩ hnu_u
      have hv_pos : 1 ≤ v.natDegree := hdeg_pos v ⟨u, by rw [mul_comm]; exact huv⟩ hnu_v
      have hdeg_sum : u.natDegree + v.natDegree = n := by
        have := congrArg Polynomial.natDegree huv
        rw [aperyPolyZ_natDegree, Polynomial.natDegree_mul hu0 hv0] at this
        exact this.symm
      have hinit_bit : ∀ d, 1 ≤ d → d ≤ n / 2 → Nat.testBit ((1 <<< (n / 2 + 1)) - 2) d = true := by
        intro d hd1 hd2
        rw [Nat.shiftLeft_eq, one_mul]
        have hsub : 2 ^ (n / 2 + 1) - 2 = 2 * (2 ^ (n / 2) - 1) := by
          have : 1 ≤ 2 ^ (n / 2) := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ']; omega
        rw [hsub, Nat.testBit_eq_decide_div_mod_eq]
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rw [pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
        have hd' : d' < n / 2 := by omega
        have h2m : 2 ^ (n / 2) - 1 = (2 ^ (n / 2 - d') - 1) * 2 ^ d' + (2 ^ d' - 1) := by
          have h1 : 1 ≤ 2 ^ (n / 2 - d') := Nat.one_le_pow _ _ (by decide)
          have h2 : 1 ≤ 2 ^ d' := Nat.one_le_pow _ _ (by decide)
          have hmul : 2 ^ (n / 2 - d') * 2 ^ d' = 2 ^ (n / 2) := by
            rw [← pow_add, Nat.sub_add_cancel hd'.le]
          zify [h1, h2, Nat.one_le_pow (n / 2) 2 (by decide)]
          have hmulZ : ((2 ^ (n / 2 - d') : ℕ) : ℤ) * ((2 ^ d' : ℕ) : ℤ) = ((2 ^ (n / 2) : ℕ) : ℤ) := by
            exact_mod_cast hmul
          linarith
        have hlt_rem : 2 ^ d' - 1 < 2 ^ d' := by have := Nat.one_le_pow d' 2 (by decide); omega
        rw [h2m, mul_comm (2 ^ (n / 2 - d') - 1), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_rem, add_zero]
        have hge2 : 2 ≤ 2 ^ (n / 2 - d') := by
          have : 1 ≤ n / 2 - d' := by omega
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ (n / 2 - d') := Nat.pow_le_pow_right (by decide) this
        have heven : 2 ∣ 2 ^ (n / 2 - d') := by
          obtain ⟨t, ht⟩ : ∃ t, n / 2 - d' = t + 1 := ⟨n / 2 - d' - 1, by omega⟩
          rw [ht, pow_succ']; exact dvd_mul_right 2 _
        obtain ⟨q, hq⟩ := heven
        have hqpos : 1 ≤ q := by omega
        have hodd : (2 * q - 1) % 2 = 1 := by omega
        simp [hq, hodd]
      by_cases hle : u.natDegree ≤ n / 2
      · exact checkStepsGo_sound huv hu_pos hle ss _ (hinit_bit u.natDegree hu_pos hle) hck
      · have hv_le : v.natDegree ≤ n / 2 := by omega
        exact checkStepsGo_sound (by rw [mul_comm]; exact huv) hv_pos hv_le ss _
          (hinit_bit v.natDegree hv_pos hv_le) hck

private lemma checkStepGo_cons (start stride : ℕ) (c : Cert) (cs : List Cert) :
    checkStepGo start stride (c :: cs) = (checkCert start c && checkStepGo (start + stride) stride cs) := rfl

private lemma checkStepGo_sound (stride : ℕ) :
    ∀ start cs, checkStepGo start stride cs = true →
    ∀ j, j < cs.length → 1 ≤ start + j * stride → ¬ (start + j * stride).Prime →
    Irreducible (OMA.S_oeis_a005259.aperyPoly (start + j * stride)) := by
  intro start cs
  induction cs generalizing start with
  | nil => intro _ j hj; simp at hj
  | cons c cs ih =>
      intro hck j hj h1 hnp
      rw [checkStepGo_cons] at hck
      have ⟨hc, hcs⟩ := Bool.and_eq_true_iff.mp hck
      cases j with
      | zero =>
          simp only [zero_mul, add_zero] at h1 hnp ⊢
          exact checkCert_sound h1 hnp hc
      | succ j' =>
          have heq : start + (j' + 1) * stride = (start + stride) + j' * stride := by ring
          rw [heq] at h1 hnp ⊢
          exact ih (start + stride) hcs j' (by simp at hj; omega) h1 hnp

-- Odd indices 607 to 653.
private def batch607 : List Cert := [
  Cert.primeSkip,
  Cert.steps [Step.modP 641 31 482 [[389],[412],[461,233,2,409,545,388,113,518,235,568],[619,413,357,420,75,205,432,421,292,368,463,108,148,597,173,257,391,380,634]] [], Step.modP 617 2 94 [] [[315,222,259],[514,543,271,216]], Step.modP 613 0 400 [] [[319],[175],[581]]],
  Cert.steps [Step.modP 617 5 570 [[105,99,532,561,469]] [], Step.modP 613 0 4 [] [[460]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 619 3 400 [[342,347,157]] [], Step.modP 617 0 4 [] [[463]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 641 19 353 [[205],[424],[502,554,613,550],[105,274,616,227,614,611,573,269,606,396,402,462,33]] [], Step.modP 631 6 458 [[73],[596,454],[555,35],[548,71,311,247]] [], Step.modP 647 9 200 [[477],[586,642]] [[39,259,546,471,639,542,567,142,642,577,178,277,499,156,327,229,635,394,383,362,238,493]], Step.modP 661 2 554 [] [[41,324,609,564],[623,61,180,81,71,659],[233,428,478,367,261,365,31],[145,339,189,346,114,309,272,216,403,443,398,80,570,428,593,368,244,494,8,95,77,283]]],
  Cert.steps [Step.modP 641 17 93 [[358,79],[434,492],[546,481],[33,246,339,76,629,172,584,366,554,196,142]] [], Step.modP 631 6 378 [[325],[457,566],[241,11,377,541]] [], Step.modP 643 7 478 [[514]] [[341,634,464,291,450,38,232,15,203,396,377,129,304,137,39,475,133,380]]],
  Cert.steps [Step.modP 641 15 49 [[251],[142,497],[12,91,481,369,273,214,295,528,571,90,305,430]] [], Step.modP 643 15 380 [[351,623],[481,591,206,184],[351,469,171,536,66],[635,479,597,246,111,3]] [], Step.modP 631 2 404 [[177],[370]] [[432,257,248]], Step.modP 709 2 225 [] [[270,316,61],[513,86,6,462],[514,358,671,550,418],[288,430,632,30,177,82,95],[254,453,242,238,439,306,405,255],[417,638,342,299,569,338,606,684,354,658,278,151,14,640,397,383,466,41,368,355,418,180,405,513],[2,393,229,641,688,398,365,38,317,94,596,82,498,288,543,386,0,380,563,247,229,179,319,384,327,314,83,131,190,392,520,450]]],
  Cert.steps [Step.modP 661 33 235 [[124],[643,95,643,660,184,553,140],[318,160,185,145,559,359,116],[495,411,443,242,53,525,371],[489,288,372,133,414,393,241,422,362,468,17]] [], Step.modP 641 12 246 [[270,633,466,426,93,154],[486,589,359,412,269,543,369]] [], Step.modP 631 0 400 [] [[445],[173],[173]]],
  Cert.steps [Step.modP 643 13 481 [[551],[84,436,238],[343,557,431,462,518,472,119,327,57]] [], Step.modP 631 1 4 [[158]] [], Step.modP 647 1 502 [] [[467,28],[574,399],[129,278,80,454],[436,284,590,166,77,94,341,581,0]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 647 13 449 [[582],[305,69,207,529,292,45,284,280,597,267,530,269]] [], Step.modP 641 1 249 [] [[45,427],[564,4,202,46,66]]],
  Cert.steps [Step.modP 653 17 516 [[326,452,14,593,257,641],[286,322,277,621,197,449,397,396,570,210,574]] [], Step.modP 647 11 43 [[545],[159],[308,241,589,353],[348,602,128,458,429]] [], Step.modP 641 0 45 [] [[106],[526],[461,262,496]]],
  Cert.steps [Step.modP 643 5 490 [[332,448,90,640,167]] [], Step.modP 641 0 400 [] [[383,26,483]]],
  Cert.steps [Step.modP 647 7 636 [[622],[40,53,370,319,458,199]] [], Step.modP 641 1 4 [[481]] [], Step.modP 659 1 508 [] [[548,187],[640,614,637],[58,249,619,390],[345,132,104,460,311,248,570,372,440,359]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 653 7 463 [[41],[302],[197,615,617,576,159]] [], Step.modP 647 1 4 [[162]] [], Step.modP 661 1 121 [] [[73,563],[40,3,255,406],[128,592,188,34,467,184,169,194,244]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 653 3 400 [[462,575,492]] [], Step.modP 661 4 534 [] [[229,300,256,601,591,81,485,138,396,152,526]]],
  Cert.steps [Step.modP 659 7 317 [[290],[657,368,319,157,405,546]] [], Step.modP 653 1 4 [[490]] [], Step.modP 673 1 92 [] [[225,300],[193,320],[228,184],[333,61,593,80],[196,467,42,276,391],[64,534,509,163,207,13]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified607 : checkStepGo 607 2 batch607 = true := by decide +kernel

-- Odd indices 655 to 701.
private def batch655 : List Cert := [
  Cert.steps [Step.modP 659 3 400 [[430,633,167]] [], Step.modP 673 7 255 [] [[417,98,55,242,255,385,570,108,252,458,106,189,644,252,42,50,577]]],
  Cert.steps [Step.modP 683 25 559 [[134],[192,509],[108,438],[166,589,127,438,327,666],[542,543,239,52,462,270,161,86,10,574,277,14,427,629]] [], Step.modP 659 1 4 [[165]] [], Step.modP 677 1 414 [] [[205,190,41],[572,437,31,88,213,80,224,372,39,494,602,373,348,359,16,557]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 677 13 460 [[506,511],[238,289,140,59,562,533,244,586,279,402,39]] [], Step.modP 673 2 649 [[485],[380]] [[143,411,98],[563,222,161,235]], Step.modP 683 5 476 [[401]] [[516,188,675,143,564,424,430,277,292,204,570,594,283,590,308,366,93,543]]],
  Cert.steps [Step.modP 691 25 216 [[181,206,647,44,9,62,333,259,635,346,151,247],[672,468,322,66,277,535,496,520,325,235,10,12,82]] [], Step.modP 673 3 451 [[257],[251]] [[376,252,232,148,9]]],
  Cert.steps [Step.modP 677 9 482 [[571],[126,260,86,266,446,625,316,634]] [], Step.modP 673 1 242 [] [[381,343,655,545,511]]],
  Cert.steps [Step.modP 677 7 178 [[445,223,191,571,637,372,520]] [], Step.modP 673 0 400 [] [[106,458,507]]],
  Cert.steps [Step.modP 677 5 543 [[581,256,358,590,514]] [], Step.modP 673 0 4 [] [[505]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 683 7 289 [[282],[79],[450,556,567,98,505]] [], Step.modP 677 1 4 [[508]] [], Step.modP 701 1 117 [] [[526,632,568],[24,350,242,337,188,445,258,329,661,424,125,644,201,378,350,400,312,212,73,478,505,114]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 701 21 117 [[492,110,69,198,369,621],[436,374,24,674,370,678,171,625,54,320,386,44,521,424,15]] [], Step.modP 683 0 400 [] [[447],[276,409]]],
  Cert.steps [Step.modP 691 9 310 [[586],[682,83],[630,253,439,89,490,215]] [], Step.modP 683 1 4 [[171]] [], Step.modP 709 1 218 [] [[240,465,628],[395,190,452],[253,700,444,117,328,486,184,494,644,407,696,113,345,375,453,330,37,42,528,410,343]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 709 23 243 [[138],[116],[247,319,443,608,267,263],[699,196,550,706,571,358,353,377,396,573,644,536,58,345,147]] [], Step.modP 691 2 623 [] [[315,190,327,22,179]]],
  Cert.steps [Step.modP 719 31 573 [[584,653,55,621,621,279,445],[46,487,55,369,594,581,307,425,332,37,289,14,90,48,613,557,148,410,327,467,554,686,639,694]] [], Step.modP 691 0 400 [] [[672,28,175]]],
  Cert.steps [Step.modP 701 11 604 [[491],[116,244],[636,134,414,263,209,155,583,522]] [], Step.modP 691 1 4 [[173]] [], Step.modP 743 1 369 [] [[128,711,51,709,131,233],[323,53,547,672,439,400,476],[108,512,464,219,350,343,669,654,702,280,310,148,424,668,282,737],[356,671,350,466,276,657,557,246,234,736,714,379,479,423,562,237,483,519,604,630,511,619,212,185]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 727 33 167 [[344],[354,92],[459,335,180],[666,569,557],[281,722,19,4,417,265,242,429,694,553,54,257,609,669,582,135,163,640,190,268,153,458,704,8]] [], Step.modP 719 25 20 [[69],[130],[241,606],[426,62,694,75,373,307,686,62,490],[103,566,714,641,486,610,235,126,384,693,253,479]] [], Step.modP 701 4 422 [[461]] [[411,486,36,671,348,77]], Step.modP 739 1 401 [] [[242,56],[514,43,321,571,72],[71,38,478,25,462,349,570,295,731],[22,370,566,600,587,92,429,586,610,179,524,50,600,169,181,466,416,154,371,242,697,15,175,120,484,323,646,348,571]]],
  Cert.steps [Step.modP 709 13 560 [[590,612],[591,491,682,627,355,629,297,8,633,4,671]] [], Step.modP 701 2 414 [[692]] [[203,151,391,541]]],
  Cert.steps [Step.modP 709 11 529 [[193,45,560,574,28,309,649,286,431,112,562]] [], Step.modP 701 0 400 [] [[659],[555,570]]],
  Cert.steps [Step.modP 709 9 558 [[601,106,256,479,361,448,693,295,552]] [], Step.modP 701 0 4 [] [[526]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified655 : checkStepGo 655 2 batch655 = true := by decide +kernel

-- Odd indices 703 to 749.
private def batch703 : List Cert := [
  Cert.steps [Step.modP 727 23 72 [[121,427,291],[424,203,179,530,434,522,322,52,13,119,82,167,234,535,391,100,532,215,418,23]] [], Step.modP 719 3 214 [[177,375]] [[133,650,460,388],[533,664,59,716,532,240,442,450,192]]],
  Cert.steps [Step.modP 719 13 482 [[150],[663,53],[285,428,615,474,207,577,669,112,712,19]] [], Step.modP 709 3 400 [[570],[640,673]] [], Step.modP 733 3 65 [[626],[158]] [[653,716,16,582,144,26,259,215,513],[33,264,380,664,689,368,358,569,376,535,565,607,498,510,177,168]], Step.modP 743 2 54 [[634]] [[249,545,279],[585,260,678,622],[341,663,696,262,625,319],[196,215,419,331,251,118,529,158],[530,391,258,306,66,110,431,16,422,662,452,623,297,696,2]], Step.modP 751 1 304 [] [[616,529],[734,507,409,120,102,416,395,278,301,81,702,293,59,7,427,720,306,123,524,665,730,134,151,666,271,396,741,662,613,138,96,131,717,554,601,330,339,334,277,394,124,167,165]]],
  Cert.steps [Step.modP 733 25 361 [[350],[308,508],[156,4,209,67],[601,357,546,399,121,667,409,526,611,689,32,595,116,437,522,579,471,514]] [], Step.modP 709 1 4 [[532]] [], Step.modP 719 1 21 [] [[5,474],[158,92,579,693],[407,273,50,132,481]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 733 21 654 [[616],[135,614],[598,55,155],[451,345,557,435,55,560,27,54,132,439,634,31,375,516,8]] [], Step.modP 719 6 685 [[160],[315],[257],[633,640,432,179]] [], Step.modP 743 6 269 [[171,492,352]] [[621,334,255,566,607,326,657,150,204,564,99,538,215,13,20,322,450,112,360,693,433,68,562,340,97,698,658,74]], Step.modP 727 3 643 [] [[564,163,450,363,168,583],[6,281,71,270,714,649,205,137,382]]],
  Cert.steps [Step.modP 733 19 633 [[692,583,354,405,475,632,235,633],[519,693,220,289,548,218,370,371,43,2,7]] [], Step.modP 727 11 142 [[618],[327,684,682],[139,169,32,723,711,509,333,441,378]] []],
  Cert.steps [Step.modP 743 27 717 [[197,707,361,429,407,149,384,267,626,419],[348,337,629,95,321,460,280,577,677,640,734,554,346,4,411,195,692]] [], Step.modP 719 0 400 [] [[472],[673,429]]],
  Cert.steps [Step.modP 751 33 309 [[750],[726],[654,184,562,57,325,604,456,312,736],[560,436,263,127,115,128,52,449,467,418,80,203,477,688,536,360,109,491,278,697,364,501]] [], Step.modP 719 1 4 [[180]] [], Step.modP 743 1 609 [] [[682,684,16,450,207,715,24,3,11,436,507,140,98,279,498,195,517,138,108,53,554,106,47,254,342]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 733 11 433 [[271],[128,188,487,142,541,367,640,343,661,309]] [], Step.modP 727 1 255 [[506]] [[29,665,587,409]], Step.modP 743 1 19 [] [[730,3,76],[290,209,495],[61,27,119,676,241,384,577],[34,561,83,731,79,708,221,634]]],
  Cert.steps [Step.modP 733 9 657 [[23],[720,635,358,268,241,591,388,547]] [], Step.modP 727 1 400 [[147]] [[610,37]], Step.modP 739 1 408 [] [[92,370],[483,311,88,196,113,91,567,365,329,428,712,574,610]]],
  Cert.steps [Step.modP 733 7 47 [[78,519,214,569,409,223,562]] [], Step.modP 727 0 4 [] [[182]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 743 13 709 [[98],[311,224],[287,271,196,663,719,253,653,285,696,649]] [], Step.modP 733 3 400 [[372,59,552]] [], Step.modP 757 3 147 [[582],[116]] [[390,250,127,248],[147,487,114,539,192,513,509,677,213,173],[569,29,14,120,561,526,324,658,561,445,388]]],
  Cert.steps [Step.modP 743 11 119 [[579,270],[379,690,352,191,609,600,442,320,689]] [], Step.modP 733 0 4 [] [[550]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 743 7 588 [[441,253,229,280,260,129,198]] [], Step.modP 739 0 400 [] [[630,562,187]]],
  Cert.steps [Step.modP 743 5 349 [[66,703,269,592,192]] [], Step.modP 739 0 4 [] [[185]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 761 19 34 [[423],[622,196],[471,370],[489,638,296,15,30,459,6,601,210,237,555,411,536,433]] [], Step.modP 743 1 4 [[186]] [], Step.modP 757 1 94 [] [[616,208],[262,390,276,66,28],[4,631,452,507,434,281,522,388]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 757 11 137 [[639,551],[439,142,300,259,112,645,326,412,47]] [], Step.modP 751 2 420 [[621,538]] [[522,702,407]], Step.modP 773 2 692 [] [[456,169,335,64],[546,280,257,286,109,175,93,456,747],[579,362,751,410,234,508,449,242,49,354,342,298,672,724]]],
  Cert.steps [Step.modP 761 13 169 [[436,11,256],[338,101,3],[83,481,710,139,212,98,354]] [], Step.modP 757 7 61 [[421,675,474],[332,273,95,24,331,114]] [], Step.modP 751 3 400 [[343],[390,598]] [], Step.modP 769 3 697 [[471]] [[172,226,300,66,485,323,420,748,28,394,611,602,439,146,4,575,582,180,34,216]]],
  Cert.steps [Step.modP 773 23 705 [[350,455],[68,672],[7,763],[51,417,615,751,536,572,166,694,107,281,317,735,753,11,629,313,368]] [], Step.modP 751 0 4 [] [[188]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified703 : checkStepGo 703 2 batch703 = true := by decide +kernel

-- Odd indices 751 to 773.
private def batch751 : List Cert := [
  Cert.primeSkip,
  Cert.steps [Step.modP 769 15 513 [[708],[236],[714],[118,147],[6,591,556,209,709,395,128,72,538,366]] [], Step.modP 757 3 400 [[581,394,570]] [], Step.modP 797 3 694 [[350,697]] [[372,758,131,272,711],[43,36,3,391,67,293,758,540,614,15,492,486,492,469,627,145,3,120,507,13,724,279,522,149,182,569,151,60,222,438,617,598,91,52,434,449]]],
  Cert.steps [Step.modP 769 13 245 [[738,234,727,739],[170,108,634,645,423,147,609,304,649]] [], Step.modP 757 0 4 [] [[568]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 769 9 707 [[187],[391,286,155,75,393,258,33,410]] [], Step.modP 761 1 4 [[571]] [], Step.modP 773 1 84 [] [[727,652,16,660,638,707,169,86,359,282,256,87,622]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 823 59 573 [[95],[24],[263,102,453,801,557,710],[607,561,150,27,583,355,347,738,494,284,410,347,37,615,573,133],[803,411,528,375,528,425,287,458,118,544,441,253,717,695,623,304,268,609,803,562,481,174,308,310,640,405,210,118,207,684,551,473,636,74,114]] [], Step.modP 773 8 57 [[611],[134,731,494],[57,190,422,193,268]] [], Step.modP 769 1 446 [] [[456,77],[408,480,506]]],
  Cert.steps [Step.modP 787 21 362 [[591,648,393],[37,200,414],[686,145,496],[209,497,541,70,273,486,726,765,212,738,194,578]] [], Step.modP 773 6 423 [[320,59,392],[482,166,566,200]] [], Step.modP 797 3 708 [] [[176,213,275,679,128,119,723,95],[540,297,117,217,293,584,95,346,114,264,516,187,87,554,107,203,631,141,331,279,169,672,743]]],
  Cert.steps [Step.modP 787 19 373 [[547],[432,244,264],[462,783,489,344,754,579,597,430,223,105,602,178,104,230,263]] [], Step.modP 773 4 118 [[445,313],[501,38,273]] [], Step.modP 769 0 4 [] [[577]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 797 25 74 [[115,710,691,96,724,87],[710,254,776,17,244,244,23,707,253],[519,150,666,83,132,550,727,461,58,414]] [], Step.modP 773 0 4 [] [[580]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified751 : checkStepGo 751 2 batch751 = true := by decide +kernel

-- Odd indices 775 to 789.
private def batch775 : List Cert := [
  Cert.steps [Step.modP 827 51 647 [[268,751,273,292],[804,498,824,599,259,773,797,461,579],[160,712,125,359,495,424,620,693,44,44],[717,140,328,201,1,389,639,251,746,153],[15,261,123,459,94,603,743,779,631,27,208,196,88,587,118,369,140,616]] [], Step.modP 797 20 144 [[737,219],[322,74,144,287],[555,571,586,451,79,681,599,686,69,522,391,52,10,556,202]] [], Step.modP 787 4 487 [[434],[98],[314,593,564,329]] [[19,773,634,169,153]], Step.modP 811 4 483 [[552]] [[720,393,138,197,10,21],[410,495,283,575,290,721,155,731,692,302,285,479,253,741,781,382,173,140,9,367,266,706,404,409,778,629,69,747]]],
  Cert.steps [Step.modP 809 31 712 [[366],[96],[728,485,618],[97,630,221,685,163,11,155,156,178,353,378,634,731,291,467,357,774,132,622,792,509,313,604,508,597,576]] [], Step.modP 797 5 541 [[693],[527,663,737,688,679]] [[106,484,92,224,518,485],[379,628,341,10,654,646,425]], Step.modP 787 5 370 [[621,114,54]] [[162,515,75,577,676,163]]],
  Cert.steps [Step.modP 787 7 382 [[457],[579,287,557,754,418,539]] [], Step.modP 809 12 769 [[441,684]] [[681,362,243,411,143,13,538,327,435,654,368,214,506,541,206,784,414,524,204,429,95,11,485,521,547,598,133]]],
  Cert.steps [Step.modP 809 27 178 [[272,342,401,249,179,713,127,649,347],[137,356,519,472,165,140,524,307,574,756,767,329,660,250,440,241,292,442]] [], Step.modP 787 0 544 [] [[252],[258,778],[270,747]]],
  Cert.steps [Step.modP 797 13 334 [[702],[206],[441,592],[236,108,469,136,238,568,435,362,734]] [], Step.modP 787 3 400 [[759],[313],[701]] [], Step.modP 821 3 131 [[67]] [[261,143,554,346,813,265],[7,31,500,97,581,527,210,260,247],[553,263,474,570,645,683,457,78,41,593,367,779,152,574,321,239,415,791,162,602,379]], Step.modP 809 1 226 [] [[665,324,437],[532,255,324,578,22,435,724,471,54,220,807,426,161,37,22,204,13,777,212,314,165,326]]],
  Cert.steps [Step.modP 809 23 87 [[594,172,50,250,464,798,266],[421,665,15,62,425,787,135,455,142,68,649,489,688,442,448,473]] [], Step.modP 787 0 4 [] [[197]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 797 7 558 [[10,277,73,787,24,264,610]] [], Step.modP 809 7 609 [] [[360,87,494,315,790,720,549,132,640,172,411,714,305,634,631,49,479,576,697]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified775 : checkStepGo 775 2 batch775 = true := by decide +kernel

-- Odd indices 791 to 837.
private def batch791 : List Cert := [
  Cert.steps [Step.modP 809 17 739 [[6],[647],[183,439,338,46,277,718,403,805,578,708,36,489,131,426,26]] [], Step.modP 797 2 541 [[52,420]] [[417,346,184]], Step.modP 829 2 192 [] [[264,110,760,7,383,390,804,412,396,667,817,607,353,516,119,742,0,448],[209,28,694,30,279,0,642,425,105,28,9,459,793,616,656,324,379,53,516]]],
  Cert.steps [Step.modP 811 17 376 [[282],[777,117],[416,546,414,13,745,129,409,296,396,626,644,112,149,687]] [], Step.modP 797 3 400 [[532,96,600]] [], Step.modP 829 3 355 [[153]] [[214,187,483,220,735,224,741,191],[301,609,384,681,798,422,496,609],[661,757,204,552,710,176,297,459,583,19,231,279,282,80,331,158,578,804]]],
  Cert.steps [Step.modP 809 13 317 [[245,301,348,466,199,125,121,575,681,623,737,498,649]] [], Step.modP 797 0 4 [] [[598]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 809 9 737 [[191,292,562,776,543,471,769,682,627]] [], Step.modP 811 9 391 [[710,796,214],[121,489,106,91,254,637,775,19]] []],
  Cert.steps [Step.modP 811 9 789 [[696],[301,18,506,532,755,340,126,338]] [], Step.modP 809 1 393 [[101]] [[669,745,211,392,616,518]], Step.modP 823 7 226 [[50,181],[745,536,429]] [[424,563,559,466,228,615,733,498,268,707,45,416,590,152,780,529]]],
  Cert.steps [Step.modP 821 17 699 [[4],[527,365],[280,151,775,87],[533,702,442,577,225,244,295,208,193,232]] [], Step.modP 809 5 402 [[83,505],[308,344,108]] [], Step.modP 823 7 451 [] [[573,72,215,52,349,208,447,800,31,170,689,735,816,576,62,365,594,336,296]]],
  Cert.steps [Step.modP 821 15 758 [[806],[482],[204,191,695,590,263,443,706,469,62,109,607,697,205]] [], Step.modP 811 2 246 [[308]] [[315,589,540,712]], Step.modP 827 1 764 [] [[663,65,38],[75,5,495,417,652,639,461,220,694,6,4,452,315,651,280,644,774,279]]],
  Cert.steps [Step.modP 829 21 703 [[560,65,720,40,65,697,649],[372,111,792,420,338,297,823],[802,485,164,313,475,519,89]] [], Step.modP 809 0 4 [] [[607]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 839 25 808 [[476],[64,789,444,24,119,719],[456,572,157,731,40,440],[651,602,718,57,808,415,600,774,176,657,774,409]] [], Step.modP 827 13 306 [[196],[71,810],[34,258,556,621,753,491,520,757,758,70]] [], Step.modP 821 1 558 [[466],[452]] [[640,738],[329,520,614]], Step.modP 859 1 305 [] [[813,511,805],[245,30,746,788,36,855,19,62,375,87,137,189],[805,508,419,737,695,303,636,286,258,431,522,708,524],[366,56,47,48,487,527,508,260,325,96,543,616,129,701,712,799,62]]],
  Cert.steps [Step.modP 839 23 460 [[549,159,586,324,106,49,444,685,294,605,28,457,118,76,448,286,43,106,537,663,640,54,342]] [], Step.modP 821 0 287 [] [[791,131],[782,279,491]]],
  Cert.steps [Step.modP 827 9 157 [[82,254],[529,773,372,131,178,392,800]] [], Step.modP 821 2 400 [] [[39,690,618]]],
  Cert.steps [Step.modP 823 3 400 [[644,560,208]] [], Step.modP 821 0 4 [] [[616]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 839 13 47 [[722],[126],[130],[426,763,831,195,316,391,670,118,174,113]] [], Step.modP 827 1 4 [[207]] [], Step.modP 853 1 85 [] [[609,380],[528,286],[101,297,75,220,177,532,206,811,108,52],[707,408,166,736,146,600,100,276,14,180,517,627,104]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 853 21 421 [[228,801],[603,153,389,775,599,373,324],[19,282,207,311,196,199,323,57,357,52,704,478]] [], Step.modP 839 7 742 [[733,245,128],[247,663,679,94]] [], Step.modP 859 10 479 [[23],[89,391,436,137]] [[617,655,601,739,208,513,157,353,393,537,695,778,836,374,554,183,806,100,226,245,627,237]]],
  Cert.steps [Step.modP 857 23 793 [[677,252,404,841],[554,245,720,296,686,96,127,90,211,91,265,173,227,198,274,685,386,269,791]] [], Step.modP 839 4 579 [[324,614],[343,629,441]] []],
  Cert.steps [Step.modP 853 17 151 [[729],[324,47,326],[567,355,16,727,434],[209,493,39,688,387,641,569,76]] [], Step.modP 839 3 400 [[86,638,212]] [], Step.modP 857 3 325 [] [[715,28,581,594,643,662,228,99,820],[154,280,11,18,53,442,749,83,257,21,594,790]]],
  Cert.steps [Step.modP 853 15 263 [[324],[445,423],[514,668,760,199,426,42,124,604,375,56,378,802]] [], Step.modP 839 1 4 [[210]] [], Step.modP 863 1 586 [] [[414,780,744,438],[691,848,583,742,13,692,758,219,740],[732,28,169,653,517,338,64,395,293,723,650,57]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified791 : checkStepGo 791 2 batch791 = true := by decide +kernel

-- Odd indices 839 to 885.
private def batch839 : List Cert := [
  Cert.primeSkip,
  Cert.steps [Step.modP 881 39 392 [[579,86],[398,378,44,322,147],[240,473,173,331,814,172,617,820],[517,409,638,504,842,604,118,37],[658,197,518,633,582,313,215,95,153,513,238,435,625,222,98,832]] [], Step.modP 863 21 553 [[170,615,449,373,142],[757,692,667,110,399,505,504,478,354,167,301,470,464,108,634,184]] [], Step.modP 853 5 1 [[779,420],[509,582,769,275],[592,212,305,402,828]] [], Step.modP 877 5 48 [[568],[518,258]] [[161,531,114,656,93,846],[790,518,260,749,431,709,536,583,624,13,320,515,197,612,848,471,403,385,836,755,569,807,549,337,352,169]]],
  Cert.steps [Step.modP 857 13 590 [[91],[546,265,834],[290,491,727,856,718,576,779,389,617]] [], Step.modP 859 13 370 [[273],[550,563,842,780,720,233,213],[37,80,631,141,66,204,644]] [], Step.modP 853 1 1 [[687],[476],[698],[53]] [[338,328],[169,576,124]], Step.modP 881 1 453 [] [[136,215],[401,159,831],[348,738,191,39,659,303,22,574,418],[553,41,642,38,59,149,414,502,130,210,161,660,548,589,438,861,769,126,19,134,463,301,420]]],
  Cert.steps [Step.modP 857 11 72 [[786,320],[200,41,456,827,24,293,167,286,353]] [], Step.modP 853 2 400 [[319,260],[298,824]] [[113,275,421]], Step.modP 859 3 378 [] [[25,24,496,276,717,596,773,753,527,137,17,782,257]]],
  Cert.steps [Step.modP 857 9 164 [[162,133,97,832,62,109,398,736,663]] [], Step.modP 853 0 382 [] [[642,188],[197,286,458]]],
  Cert.steps [Step.modP 857 7 16 [[550],[585,353,806,769,372,105]] [], Step.modP 853 1 400 [] [[177,751,642]]],
  Cert.steps [Step.modP 857 5 86 [[560],[403,401,802,89]] [], Step.modP 853 1 4 [[640]] [], Step.modP 863 1 8 [] [[283,217,852,767],[470,553,711,716,644,833,342]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 881 25 329 [[482],[440,328,115,720,505,538,363,343,135,262,203,420,69,611,855,593,406,731,135,528,505,381,814,335]] [], Step.modP 863 1 400 [] [[542,158],[544,45],[806,729,25]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 881 19 296 [[492,468],[868,783],[247,153,850,798],[746,549,767,720,537,774,518,492,878,222,464]] [], Step.modP 863 0 4 [] [[216]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 883 17 383 [[83,505,331,646,208,808,301,690,769,880,383,437,566,311,9,174,293]] [], Step.modP 877 0 613 [] [[293,440],[647,708,481],[290,18,182],[335,720,462]]],
  Cert.steps [Step.modP 887 19 169 [[369,224],[851,675,796,121,273,19,339,232,475,271,865,82,148,883,637,326,88]] [], Step.modP 877 2 12 [[670]] [[578,228,773,834],[298,759,714,51]]],
  Cert.steps [Step.modP 883 13 707 [[53],[226],[128,682,504,210,327,721,116,411,861,426,867]] [], Step.modP 877 2 514 [[364],[428]] [[783,729,821,533,755]], Step.modP 881 2 331 [] [[269,713,601],[319,164,333,435,661,412,418,90]]],
  Cert.steps [Step.modP 881 9 795 [[420,459,144,210,338,606,215,465,681]] [], Step.modP 877 0 360 [] [[223],[603],[107],[251,608]]],
  Cert.steps [Step.modP 883 9 376 [[502],[534,85,363,240,99,183,865,622]] [], Step.modP 877 1 400 [[418]] [[857,242]], Step.modP 919 1 362 [] [[305,641,473,811,83],[813,399,503,803,185,432,462,8,47,20],[184,653,188,411,716,396,241,129,8,842,836,690,21,78,149,87,776,447,400,561,398,641,752,41,432,841,637,283,607,633]]],
  Cert.steps [Step.modP 883 7 287 [[40,54,570,881,316,384,233]] [], Step.modP 877 0 4 [] [[658]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 883 3 400 [[117,71,223]] [], Step.modP 881 0 4 [] [[661]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 911 25 568 [[476,794,106,429,374,519,360],[674,422,12,30,417,60,54,752],[741,810,236,250,717,548,23,837,824,183]] [], Step.modP 887 0 4 [] [[222]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified839 : checkStepGo 839 2 batch839 = true := by decide +kernel

-- Odd indices 887 to 907.
private def batch887 : List Cert := [
  Cert.primeSkip,
  Cert.steps [Step.modP 929 39 446 [[827],[376],[314,201,859,453,924,682,521,376,61,367,134,434,478,316,689,83,26],[596,129,176,760,692,48,318,151,887,315,133,253,754,750,763,615,631,0,314,777]] [], Step.modP 919 22 26 [[551],[475,588,69,400,329,83,818,128],[610,194,378,260,557,445,821,231,461,775,119,301,309,364,143,99,527,449,207,680]] [], Step.modP 907 1 689 [[549]] [[180,449],[182,791,630,592,179,780,187,749,299,224,770,224,626,208]], Step.modP 997 1 774 [] [[756,524,92],[144,189,588,675,802],[378,70,754,615,505,840,674],[687,802,83,267,958,68,470,469,218,930,154,76,172],[558,107,736,21,378,763,938,868,892,355,148,823,949,351,221,940,315,502,400,274,802,848,148,325,963,759,507,510,866,627,639,3,304,336],[987,568,179,610,549,742,100,147,962,446,415,107,582,60,168,78,230,379,136,205,153,188,10,136,944,107,200,877,692,633,264,518,716,661,355,764,373,511,570,557,678,829,748,453,537]]],
  Cert.steps [Step.modP 911 19 746 [[478],[645,368,419,388,677,716,605,607,304,822,322,191,278,96,892,589,471,751]] [], Step.modP 907 1 185 [[876],[796]] [[272,15,891],[436,897,502,785,374,703,235,750,479,441]], Step.modP 929 1 483 [] [[665,65,71],[502,102,78,575],[267,398,834,815,124],[674,884,432,559,24,685],[136,9,898,434,450,9,695,788,516,471,675,768,97,15,221,656,586,418,513]]],
  Cert.steps [Step.modP 929 35 88 [[562],[24,734,91],[695,784,230,480,759,376,758],[515,709,59,224,759,113,462,745,611,1,40,700,696,870,712,36,831,871,288,839,886,243,461,521]] [], Step.modP 911 11 284 [[313,640,764]] [[59,469,757,229,16,711,371,699,909,464,68,379,477,447]], Step.modP 919 3 17 [] [[782,376,278,909,454,833,502],[423,201,891,686,663,303,618,677,676,837,904,215,272,112,416,414,95,803]]],
  Cert.steps [Step.modP 911 15 193 [[674],[62,653,659,71,363,327,120,135,138,417,365,342,518,521]] [], Step.modP 907 1 446 [[510]] [[686,751,332,746,610,65,307,355,535,654]], Step.modP 919 1 128 [] [[288,633,101,553],[416,465,454,706],[453,326,42,129,285,466,48],[459,683,573,834,628,665,697,893]]],
  Cert.steps [Step.modP 911 13 379 [[426,561,632],[889,858,846,888,519,404,436,812,701,549]] [], Step.modP 907 3 277 [[418,167]] [[828,658,427,13,337,630,80]]],
  Cert.steps [Step.modP 919 19 900 [[532,671,88,590,569,25,335,173,546,524,400,844,654,554,569,844,11,650,320]] [], Step.modP 907 0 322 [] [[627,597,443],[734,665,408,703]]],
  Cert.steps [Step.modP 911 9 605 [[612],[643],[141,446,467,486,638,755,815]] [], Step.modP 907 2 14 [[389],[113],[749],[708,796]] [], Step.modP 919 6 710 [[711,837]] [[56,911,263,186,727,297,696,10,596,370,287,96,362,245,384]], Step.modP 929 2 380 [] [[315,484,264],[40,727,80,274,635],[746,360,334,699,498,867,478,2,488,734,685,790,899,708,614,230,921,639,909]]],
  Cert.steps [Step.modP 919 15 241 [[888],[139,284,107,93,385,11,848,358,800,722,63,206,38,317]] [], Step.modP 911 1 305 [] [[881,615,169],[706,183,212,71]]],
  Cert.steps [Step.modP 919 13 452 [[915],[337,9,175,4,744,480,596,490,422,144,284,276]] [], Step.modP 907 1 4 [[227]] [], Step.modP 929 1 378 [] [[248,77],[306,865,709,292,104,222,156],[465,698,569,58,272,863,163,570,411,89,346,614,511,596]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified887 : checkStepGo 887 2 batch887 = true := by decide +kernel

-- Odd indices 909 to 955.
private def batch909 : List Cert := [
  Cert.steps [Step.modP 919 9 217 [[72,554,707,423,389,256,609,571,250]] [], Step.modP 911 0 4 [] [[228]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 937 23 420 [[68],[508,524,226],[308,472,789,199,678],[260,486,282,107,81,688,932,99,584,253,240,688,680,800]] [], Step.modP 929 15 608 [[836,232,854],[582,494,261,697,837,904],[100,676,316,346,303,853]] [], Step.modP 919 3 93 [[118]] [[17,370,229,118]]],
  Cert.steps [Step.modP 929 13 148 [[805,804,676],[273,897,68,529,702,879,623,6,724,63]] [], Step.modP 919 3 400 [[278,515,232]] [], Step.modP 937 3 214 [] [[454,168,452,381,328,797],[722,792,833,926,814,212,693,67,758,134,302,788,927,555,16]]],
  Cert.steps [Step.modP 929 11 851 [[9],[44],[744,569,478,34,496,732,160,97,674]] [], Step.modP 919 1 4 [[230]] [], Step.modP 937 1 441 [] [[581,637],[477,495,455,86,870,108,500,354],[658,329,20,719,854,325,249,245,739]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 937 15 361 [[7],[538],[721,929,890,173,929,351],[727,373,300,64,105,399,800]] [], Step.modP 929 7 762 [[239],[82,495,306,633,75,470]] [], Step.modP 947 7 822 [[291],[587],[940]] [[477,707,155,416,83,485,263,384,858,101,946,518,517,581,125,768,267,466,427,776,184,469]], Step.modP 977 1 747 [] [[180,660,268],[92,536,525,338,426,435,544,453],[284,637,824,461,93,521,393,148,92,330,645,901,896],[4,670,134,661,687,92,572,329,347,252,570,967,510,677],[410,68,533,753,679,629,151,707,721,556,785,842,719,269,713,716,172]]],
  Cert.steps [Step.modP 941 17 69 [[438,11],[712,284,294,53,475,595],[464,712,797,103,616,63,725,861,172]] [], Step.modP 937 11 630 [[314],[535],[721],[926,563,190,373,677],[508,868,193,789,372]] [], Step.modP 929 2 332 [[452]] [[396,699,797,251]]],
  Cert.steps [Step.modP 937 11 712 [[467],[769,611],[611,843,394,281,741,432,598,592]] [], Step.modP 929 3 400 [[919],[736,709]] [], Step.modP 941 3 179 [[168,771]] [[153,690,448,105],[403,714,516,485,393,569,584,893,827]], Step.modP 953 2 692 [] [[555,242,362,722,607,460,715,656,271,347,711,41,664,67,385,157,458,632,925,555,904,501,900,648,528,480,897]]],
  Cert.steps [Step.modP 937 9 509 [[865],[602],[491],[731,475,700,844,199,639]] [], Step.modP 929 1 4 [[697]] [], Step.modP 941 1 190 [] [[439,788],[6,64,59,37,308],[130,416,793,424,268,593]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 953 21 131 [[650],[907,137],[449,202],[301,550,598,836,66,779,865,190,162,922,837,467,372,250,905,789]] [], Step.modP 947 5 643 [[530]] [[730,603,230,196,239,521],[393,10,682,894,463,126,909,189]], Step.modP 937 1 725 [[498],[316],[83]] [[197,749]], Step.modP 977 1 973 [] [[389,644],[657,227,669,884,92,761,97,834,17,927,801,254,751],[455,264,690,413,25,61,596,646,193,917,920,118,300,481,801,359,303,571,820,301,96,765,898,192,759,601,213,424,619,821]]],
  Cert.steps [Step.modP 947 13 636 [[741,586],[66,613,577,646,284,121,674,892,383,86,640]] [], Step.modP 937 2 400 [[154],[151,551]] [], Step.modP 953 2 34 [] [[295,207,54,584,91],[730,77,99,802,29,671,9,624,191,143,556,773,942,714]]],
  Cert.steps [Step.modP 947 11 260 [[680,36],[367,439,746,399,557,613,221,551,231]] [], Step.modP 937 0 4 [] [[703]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 947 7 785 [[713],[575,936,529,397,218,483]] [], Step.modP 941 1 4 [[706]] [], Step.modP 971 1 787 [] [[854,873,459],[628,906,176],[734,53,57],[834,818,430,604],[364,94,341,16,164,692,175,574,65,688,528,748,569,332,200,666,36,158]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 967 23 496 [[580],[629],[915,512,18],[163,760,162,181],[133,360,471,530,11,592,50,164,227,699,781,414,472,900]] [], Step.modP 947 3 400 [[277,114,239]] [], Step.modP 971 3 915 [[959],[734]] [[464,452,156,578,20,131],[959,61,368,709,694,629,330,407,295],[815,963,695,293,563,617,630,89,545,248]]],
  Cert.steps [Step.modP 953 7 497 [[186,60,452,138,448,531,727]] [], Step.modP 947 0 4 [] [[237]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 971 21 535 [[695],[716,775],[584,876,672,311,537,446,266,961,296,901,341,881,667,241,150,748,74,825]] [], Step.modP 953 3 400 [[387],[831,330]] [], Step.modP 977 3 567 [[898]] [[607,603,668,129],[272,926,521,272,18,235,173,382,9],[926,83,171,453,849,796,443,238,169,457,631,197,856]], Step.modP 991 1 492 [] [[420,739],[494,546,394],[607,757,632,16],[227,901,404,494,687,850,295,773,502,924,95,182,694,321,293,332,296,444,903,320,930,186,763,235,606,306,6,248,562,899,936,510]]],
  Cert.steps [Step.modP 967 15 120 [[417],[725,714],[353,753,693],[911,856,522,459,330,275,423,503,408]] [], Step.modP 953 1 4 [[715]] [], Step.modP 983 1 565 [] [[631,734],[553,177,718,674,228],[109,256,35,357,544,663,893,536],[714,27,337,527,657,117,571,777,867,240,738,259,670,333,583,954]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 971 15 75 [[877],[736],[958,442,428,833,43,557,878,537,535,818,418,470,628]] [], Step.modP 977 15 963 [[163,180,90],[339,583,36,368,597,629,614,877],[478,432,763,684,723,505,373,926,507,853]] [], Step.modP 967 0 272 [] [[32,576,157,795,962,534,580,274,817,439,272]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified909 : checkStepGo 909 2 batch909 = true := by decide +kernel

-- Odd indices 957 to 999.
private def batch957 : List Cert := [
  Cert.steps [Step.modP 971 13 382 [[455,529,212,468,945,872,285,226,51,364,291,787,285]] [], Step.modP 967 0 375 [] [[83],[899,515,16,433],[603,525,920,713]]],
  Cert.steps [Step.modP 983 23 673 [[513,184],[698,38,286,70],[658,276,89,460,625,212,885,412,130,130,520,592,15,643,409,660,124]] [], Step.modP 967 6 564 [[29],[233,695,260,497,10,225]] [], Step.modP 997 6 117 [[174]] [[156,103,134,363,649,934,175],[494,169,919,9,317,544,518],[116,600,633,18,787,854,231,896,812,869,407,727,816,764,341,585,235,924,331,324,518,223]]],
  Cert.steps [Step.modP 977 15 838 [[60],[315,768,354],[424,109,974,905,153,21,186,721,742,384,375]] [], Step.modP 971 4 45 [[123],[712],[284]] [[499,726,665,663,877,115]], Step.modP 967 3 649 [[350]] [[285,258,881,865]], Step.modP 997 1 230 [] [[822,673],[159,665,333],[712,254,129,633,478,29,702,217,545,36,732,860,522,529,983,974,400,610,5,853,148,6,123,769,44,594,86,461,255,48]]],
  Cert.steps [Step.modP 971 7 394 [[739,190],[471,760,850,833,65]] [], Step.modP 967 2 400 [[446],[84,765]] [], Step.modP 977 5 664 [[892]] [[281,566,763,874,225,269,23,895,252,873,313,860]]],
  Cert.steps [Step.modP 977 11 467 [[906],[304,149],[617,743,674,483,334,803,452,685]] [], Step.modP 971 3 389 [[795,741],[57,568,479]] [], Step.modP 967 0 4 [] [[242]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 977 7 889 [[715,283],[162,786,212,972,462]] [], Step.modP 971 0 4 [] [[243]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 983 9 745 [[493,70],[592,351,302,342,743,233,196]] [], Step.modP 977 2 400 [[428],[812,307]] [], Step.modP 997 2 829 [[688]] [[44,543,996,976,655,114,593,447,360,122,854,581,388,574,384,850,899,841,849,586,582,192]]],
  Cert.steps [Step.modP 991 15 101 [[428],[651,504,319,913,730,269,504,966,504,327,432,939,416,867]] [], Step.modP 977 1 4 [[733]] [], Step.modP 1019 1 23 [] [[69,391,771,694],[382,160,320,98,607],[310,244,147,769,9,670,121,939,587],[512,522,921,346,36,157,684,914,181,404,14,363,1013,303,363,394,490,647,565,880,890,759,706,880,867]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 997 17 846 [[225],[897],[67,639,301,175],[955,708,92,407,686,665,603,573,830,412,520]] [], Step.modP 983 2 400 [] [[376,79,248]]],
  Cert.steps [Step.modP 991 9 748 [[356,54,58],[126,686,758,535,467,210]] [], Step.modP 983 0 4 [] [[246]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1013 27 348 [[189,240,753,540],[111,410,25,303,605,351,85,395,907,862,504,587,231,608,4,778,906,649,821,276,227,355,402]] [], Step.modP 997 4 727 [[966,785,257]] [[706,740,504,102,354,955,245,521]]],
  Cert.steps [Step.modP 1013 25 503 [[700],[932,362,407],[31,21,32,760,116,751,63,244,917,92,2,655,55,757,923,912,902,803,390,242,822]] [], Step.modP 991 3 400 [[683],[461,558]] [], Step.modP 1021 3 820 [[100]] [[655,280,767,1011,137],[602,46,388,520,915,726,240,151,316,47,300,444,1010],[335,992,204,540,569,228,160,74,456,211,159,397,347,812]], Step.modP 1033 1 127 [] [[771,313,107,814,578],[711,803,272,457,51],[538,554,754,702,289,706,314,541,868,951,540,886,26,209,540,766,257,435,49,579,259,400,529,441,374,656,89,222,253,683,936,313,1026,1004,652]]],
  Cert.steps [Step.modP 997 7 66 [[27],[174,77,573,653,25,733]] [], Step.modP 991 1 4 [[248]] [], Step.modP 1009 1 127 [] [[866,994,1000,378,180,799,536,128,758,9,671,969,417,218,985,505,809,500,847]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1009 15 333 [[675,883,901],[735,717,875,481,600,861,988,436,221,674,145,921]] [], Step.modP 997 3 400 [[167,120,750]] [], Step.modP 1013 3 44 [] [[679,890,562,506],[180,677,785,715],[508,967,696,862,584,793,419,364,921,588,642]]],
  Cert.steps [Step.modP 1009 13 323 [[835],[431,494,921,207,658,108,864,776,121,65,607,973]] [], Step.modP 997 1 4 [[748]] [], Step.modP 1013 1 875 [] [[253,336,172],[996,675,414,91,683,781],[975,477,910,40,839,946,336,892]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1031 31 243 [[779,836,536,857,265,300,901,691,515,495,551,779,718,831],[993,532,765,619,488,174,802,1026,928,1005,916,64,711,516,208,158,698]] [], Step.modP 1009 3 29 [[257],[188]] [[503,435,951,202,174,872,332]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified957 : checkStepGo 957 2 batch957 = true := by decide +kernel

-- Odd indices 1001 to 1047.
private def batch1001 : List Cert := [
  Cert.steps [Step.modP 1039 37 924 [[139],[618,421,814,917,82,670,348,1028,722],[1001,866,697,377,3,154,327,1025,955,22,727,694,982,847,723,125,880,922,804,276,454,426,552,893,678,932,780]] [], Step.modP 1009 1 567 [] [[783,591,1008,729,405,525,769]]],
  Cert.steps [Step.modP 1019 15 923 [[795,932],[765,933],[110,422,412,284,645,783,485,266,929,388,484]] [], Step.modP 1009 4 946 [[999,25],[402,574,738]] [], Step.modP 1021 2 104 [] [[42,538,300],[586,727,812,430,795,394,114,891,451,113,963,322,452,538]]],
  Cert.steps [Step.modP 1031 25 495 [[154,236,940,61,188],[55,510,662,323,962],[466,178,598,973,261,508,686,381,562,133,159,263,702,978,295]] [], Step.modP 1009 0 400 [] [[949],[668,819]]],
  Cert.steps [Step.modP 1031 23 994 [[805],[976],[384,298,864,124,171,192,542],[576,751,845,970,1016,201,344],[497,971,280,570,606,398,816]] [], Step.modP 1009 1 4 [[757]] [], Step.modP 1019 1 155 [] [[713,129,162,649,106],[504,646,514,653,910,179]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1019 7 3 [[718],[571,390,472,542,312,568]] [], Step.modP 1013 1 4 [[760]] [], Step.modP 1031 1 624 [] [[296,513,938],[592,471,102,544,994,77,304,776,350,151,995,387,810,17,1024,441]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1031 15 709 [[586],[149,502],[790,437],[382,670,306,912,328,429,241,139,772,851]] [], Step.modP 1021 5 202 [[225],[33,649,118,547]] [], Step.modP 1019 1 400 [[708]] [[932,568]], Step.modP 1061 1 6 [] [[181,364],[361,839,1026,345,357,602,751,898,787,674,138,791,572,732,801,142,345,565,584,800],[245,49,133,83,867,348,879,1058,995,437,1050,359,318,134,334,384,892,47,33,125,517,41,138]]],
  Cert.steps [Step.modP 1021 3 400 [[559,858,768]] [], Step.modP 1019 0 4 [] [[255]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 1039 15 225 [[933],[350,816],[943,251],[13,1007,186,276,677,560,629,906,123,394]] [], Step.modP 1031 5 480 [] [[363,144,469,665,454,176,270]], Step.modP 1033 1 629 [] [[720,786],[565,511,309,46,409,842,9]]],
  Cert.steps [Step.modP 1039 13 462 [[403,447],[816,643,392,705,381,844,73,623,341,775,894]] [], Step.modP 1031 2 613 [[543],[462]] [[229,695,290]], Step.modP 1049 2 911 [[156]] [[153,836,49,351,596],[561,43,779,439,20,998],[1004,288,689,967,264,345,957,455,1028,833,218]]],
  Cert.steps [Step.modP 1063 35 537 [[143,446],[135,124],[29,518,342,416,491,954,735,262,599],[110,942,42,898,510,338,308,953,582,531,299],[538,786,64,30,844,885,669,305,175,19,167]] [], Step.modP 1033 4 491 [[540],[930,670,278,241]] [], Step.modP 1031 0 400 [] [[344],[482,947]]],
  Cert.steps [Step.modP 1033 3 400 [[266,83,777]] [], Step.modP 1031 0 4 [] [[258]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 1049 13 677 [[454,881,725,927,815,629,11,625,430,102,897,97,829]] [], Step.modP 1039 0 400 [] [[750],[281],[270]]],
  Cert.steps [Step.modP 1049 11 158 [[839],[172,298,964],[653,661,76,67,452,618,63]] [], Step.modP 1039 1 4 [[260]] [], Step.modP 1051 1 808 [] [[836,136],[796,399,546,964,848,151,38,541,41,579,169]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1063 21 391 [[787],[256,822,275,446,482],[1018,658,695,36,310,762,432,542,689,1027,911,676,217,466,170]] [], Step.modP 1049 6 452 [[122],[562],[866,320,906,634,115]] [], Step.modP 1069 6 626 [[906]] [[301,942,96,907,729,276,970,873,154,38,123,1066,382,989,427,137,892,658,404,183,574,1056,198,544,928,78]], Step.modP 1061 1 441 [] [[652,1032],[201,424,687,948],[322,372,831,220,182,720,792,89,533,769,702,479,1028]]],
  Cert.steps [Step.modP 1063 19 514 [[756],[164],[222,977],[441,580,400],[688,1047,406,400,609,1002,955,3,849,554,748,185]] [], Step.modP 1061 17 104 [[27],[330,78,918,774,506,1054],[817,1004,99,412,441,532,224,254,445,848]] [], Step.modP 1051 7 67 [[959,598],[426,292],[106,867,436]] [], Step.modP 1049 0 564 [] [[1004],[71,307],[753,531]]],
  Cert.steps [Step.modP 1051 5 444 [[848,157],[120,984,112]] [], Step.modP 1049 3 400 [[396,378,789]] [], Step.modP 1061 3 865 [[146,935]] [[753,46,648,348,416,331,334,278,487,633,935,854,978]]],
  Cert.steps [Step.modP 1091 43 313 [[544],[999,422,25],[226,787,732,953,451,930,526,117,885,1001,750,836],[440,621,706,454,822,266,741,679,865,366,228,42,188,77,264,801,350,508,563,625,282,874,968,406,823,929,421]] [], Step.modP 1049 1 4 [[787]] [], Step.modP 1063 1 257 [] [[621,791],[655,495,843],[833,188,296,122],[524,631,878,678,347,692]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified1001 : checkStepGo 1001 2 batch1001 = true := by decide +kernel

-- Odd indices 1049 to 1095.
private def batch1049 : List Cert := [
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 1069 15 795 [[640,228],[206,263,481],[879,57,50,640,423,583,314,497,437,149]] [], Step.modP 1063 5 748 [[343,117,343]] [[784,378,688,532,26,1006]], Step.modP 1061 3 463 [[679],[761],[423,765],[843,952,725]] [], Step.modP 1091 3 1006 [[342]] [[721,1051,356,741,1011,134],[73,692,808,992,501,816,74,906,42,946,327,675,851,61,961,457,20,688,850,680,354,521,632,925,973,862,1028,697,451,139]]],
  Cert.steps [Step.modP 1069 13 674 [[640],[859],[257,336,756,422,845,498,568,289,71,438,414]] [], Step.modP 1061 2 905 [[116],[929],[874],[302,1005]] [], Step.modP 1091 2 109 [[1070]] [[1056,239,746,780,664,1034,1019],[1041,739,518,776,138,21,85,1039,488],[19,219,996,151,713,938,292,3,407,288,195,1003,982,811,1068,37,899,184]], Step.modP 1103 1 603 [] [[589,1098,383,194,853,743,134,768,834,291,576,51,824,67,1019,201,763,549,199,661,696,243,1082,625,784,383,332,166,917,844,108,232,933,922,906,256,12,542,249,324,1025,465,824,70,461,661,828]]],
  Cert.steps [Step.modP 1069 11 974 [[859],[555],[920,901,125,997,33,67,881,736,487]] [], Step.modP 1061 2 400 [[102],[350,696]] [], Step.modP 1091 2 615 [] [[449,997,174],[870,408,579,29,79,396,100],[242,65,423,221,400,727,998,585,818,311,962],[1055,135,210,390,973,711,603,195,88,211,745,400]]],
  Cert.steps [Step.modP 1069 9 113 [[579],[295,403],[698,224,153,574,709,909]] [], Step.modP 1061 1 4 [[796]] [], Step.modP 1091 1 439 [] [[141,270],[769,238,874,358,697,762,418,513,710,998,190,142,980,1012,756,425,287,173,400,160,977,1044,25,985,509,895,474,658,243]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 1087 21 60 [[299],[1040],[112],[1062],[672,745,938],[872,240,107,627,826,188,599,1011,621,341,616,152,553,192]] [], Step.modP 1069 3 400 [[1050],[201,823]] [], Step.modP 1103 3 444 [] [[208,388,462,714,447,258,851,440,435],[570,758,846,151,1018,194,289,1089,539,799],[63,565,506,686,984,326,630,938,1065,44,784,904,147,352,232,835,489,487]]],
  Cert.steps [Step.modP 1087 19 1029 [[697],[354,221],[1041,794,509,680,504,1,843,773,431,316,28,930,205,164,722,531]] [], Step.modP 1069 1 4 [[802]] [], Step.modP 1091 1 463 [] [[1054,999,398,135,927],[47,800,777,91,622,164,886,1048,630,41,123,1010,316,190,589,685,376,569]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1087 15 1082 [[801],[431,114,865,918,251,1018,124,155,401,381,978,244,111,614]] [], Step.modP 1091 15 610 [[450],[919,825,3,380,518,853,223,1034],[348,312,691,1083,871,167,864,831,531,1061]] [], Step.modP 1097 1 444 [] [[940,530,564,550,130,124,816,1052,450,931,763,76],[147,377,344,57,560,733,974,948,1044,626,45,849,903]]],
  Cert.steps [Step.modP 1097 23 928 [[600,930,205,190,137,802],[749,445,650,893,1042,770,1000,426,272,9,418,1018,809,198,13,318,153]] [], Step.modP 1087 6 159 [[744]] [[93,925,359,476,194,769,729,668,429,47,602,657]], Step.modP 1091 3 993 [[32,587]] [[229,18,439,41],[266,770,993,951],[645,327,693,975,85,703,948]]],
  Cert.steps [Step.modP 1093 17 941 [[332,577,32,202],[570,662,673,6,398,1057,748,422,908,477,757,759,690]] [], Step.modP 1091 13 993 [[276,230,1084,938,363,963,568],[620,144,547,536,1043,2,508,852]] []],
  Cert.steps [Step.modP 1091 13 681 [[934,329,715,734,48,345,857,205,199,877,65,326,315]] [], Step.modP 1087 0 65 [] [[800],[401],[303],[938,800],[884,567,782,162]]],
  Cert.steps [Step.modP 1091 11 554 [[321,638,195,35,605,674,380,634,698,597,303]] [], Step.modP 1087 0 979 [] [[1011],[568,349,489,34,916,360]]],
  Cert.steps [Step.modP 1093 11 883 [[669],[498],[729,248,808,859,990,414,123,245,776]] [], Step.modP 1087 2 458 [[203,832]] [[888,835,533]], Step.modP 1103 2 520 [] [[564,27,276,767],[888,540,102,809,928,867,795,742,76,462,817,368,942,1047,195,80,722]]],
  Cert.steps [Step.modP 1097 13 1055 [[365],[431,184,3,83,99,725,361,622,546,957,142,500]] [], Step.modP 1091 1 188 [] [[799,1030,429],[350,631,35,947]]],
  Cert.steps [Step.modP 1091 5 226 [[291],[1009,527,197,1079]] [], Step.modP 1087 1 4 [[272]] [], Step.modP 1103 1 440 [] [[198,136],[519,319,363,658,520,56,795,997,690,432,649,871,417,341,212]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1097 7 135 [[317],[640,9,630,63,1088,518]] [], Step.modP 1091 1 4 [[273]] [], Step.modP 1117 1 887 [] [[70,731],[502,485,96,475,47,112,1011,604,614],[995,460,845,350,108,334,1074,76,91,430,807,1044,472,168,891,792]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 1103 7 790 [[74,434,232,311,77,885,288]] [], Step.modP 1097 0 4 [] [[823]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified1049 : checkStepGo 1049 2 batch1049 = true := by decide +kernel

-- Odd indices 1097 to 1131.
private def batch1097 : List Cert := [
  Cert.primeSkip,
  Cert.steps [Step.modP 1103 3 400 [[91,971,278]] [], Step.modP 1117 7 441 [[491]] [[408,704,761,518,683,358,632,594,598,756,160,102,494,127,128,419]]],
  Cert.steps [Step.modP 1109 7 1044 [[667,970],[1077,5,1069,433,983]] [], Step.modP 1103 0 4 [] [[276]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1129 23 315 [[60,664,174],[309,37,961,25,1039,387],[385,312,485,393,612,173,919,417,35,160,246,1116,549,418]] [], Step.modP 1109 3 400 [[181],[426,653]] [], Step.modP 1153 3 757 [[428],[1031]] [[1062,1080,229,41,438,374,37,784,66],[70,564,839,1115,332,374,1021,478,975,506],[363,941,571,281,26,618,1084,827,44,430,1012,1078,113,1133,233,886,698,1030,289,677,631,565,206,975,197,539]]],
  Cert.steps [Step.modP 1123 15 764 [[1001,534,1046,729,709,417,620,719,521,824,731,984,1115,175,337]] [], Step.modP 1109 0 4 [] [[832]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1123 11 531 [[785],[256],[104,705,875,948,985,505,841,710,393]] [], Step.modP 1117 2 952 [] [[88,1010,342,198,844]]],
  Cert.steps [Step.modP 1129 15 1058 [[615],[182,532,358,94,381,99,774,718,318,942,891,700,1115,288]] [], Step.modP 1117 1 400 [[163]] [[143,677]], Step.modP 1171 1 951 [] [[436,138,293,932,786,147,1043],[884,995,375,379,370,223,249,18,720,710,587,444,353,755,588,1011,789,470,1083,1097,175,265,639,792,743,1061,1084,324,417,375,210,189,743,1058,361,792,1067,1079,258,374,201,364,343,768,323,157,1087,988,1068,62]]],
  Cert.steps [Step.modP 1129 13 280 [[184,1019],[1099,592,481,689,141,7,106,276,717,81,999]] [], Step.modP 1117 0 4 [] [[838]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1153 33 357 [[903,1141,170,542,1052,486],[430,96,172,433,1065,884,1091,105],[582,20,145,812,682,374,690,625,911,418,968,878,750,930,590,896,476,191,546]] [], Step.modP 1123 0 400 [] [[915],[699,491]]],
  Cert.steps [Step.modP 1163 41 970 [[80,334,769,5,649,89],[348,749,998,986,9,904,731,622],[938,596,614,275,374,797,269,1143,805,954,743],[885,436,987,481,242,586,368,1107,180,1162,178,1106,839,293,506,420]] [], Step.modP 1123 0 4 [] [[281]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1153 27 761 [[1023],[607,942],[123,935,197,961,442,551,326,158],[1059,571,269,1076,947,1049,75,40,506,98,162,1062,1019,541,1140,77]] [], Step.modP 1129 3 400 [[823],[234,26]] [], Step.modP 1151 3 1047 [[174]] [[172,622,734,556,567,217,1032,702,420,271,475],[83,642,722,612,76,79,315,311,741,586,679,640,946]], Step.modP 1223 1 216 [] [[591,495,706,855],[904,66,413,1151,823],[898,977,446,848,882,381,1124],[741,445,12,1079,974,416,940,1056,530,102,537,177,678,151],[1042,958,17,610,278,982,675,892,974,1092,188,752,227,826,631,799,782,739],[309,363,889,753,1201,762,668,1117,833,1018,124,513,186,915,829,832,600,337,1141,1035,199,913,674,1081,521,262,847,455,259,978,842,1171,72,664,939,649,108,430,1118,384,277,365,1156,265,58,689,1074,778,189]]],
  Cert.steps [Step.modP 1151 23 1134 [[821,654,170],[127,663,779,214,348,634,814,289,27,440,1093,805,579,1125,602,1143,1139,790,692,250]] [], Step.modP 1129 0 4 [] [[847]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1163 31 788 [[425,290,67,953,1110,759,900,890,189,116],[185,551,488,269,868,835,121,693,53,414,664,764,468,1035,399,160,617,769,764,502,415]] [], Step.modP 1151 10 314 [[802,892]] [[277,576,328,398,707,1136,753,749,69,486,1139,890,998,904,1021,532,637]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified1097 : checkStepGo 1097 2 batch1097 = true := by decide +kernel

-- Odd indices 1133 to 1135.
private def batch1133 : List Cert := [
  Cert.steps [Step.modP 1213 79 225 [[506,1029,1134,926,670],[386,598,539,526,1176],[1068,1064,288,720,437,582,305,487,451,1101,93,891,1176,283,887,1029,764,1027],[81,658,140,695,315,666,24,921,811,922,149,786,991,710,746,509,1037,377],[27,171,987,237,90,776,799,1189,1196,1091,3,1,185,856,420,698,867,214,398,246,308,968,891,50,838,718,575,1137,260,925,410,151,433]] [], Step.modP 1181 46 201 [[124,1158],[81,69,1003,492,738,1085,397],[1109,1012,459,432,1077,1178,460,450,993],[695,884,389,978,509,931,850,37,453,39,781,266,1082,671,869,1077,120,349,627,703,255,34,457,416,971,781,631,542,71]] [], Step.modP 1151 0 50 [] [[275],[420],[987,139],[529,826,107],[731,425,340,559],[920,279,738,215,630,11]]],
  Cert.steps [Step.modP 1151 15 430 [[265,589,1034,327,147,242,1009,167,643,333,1037,457,329,318,344]] [], Step.modP 1153 15 22 [[217,1057,1138],[791,502,825],[584,995,120,822],[73,915,348,526,188,573,458]] []]
]

set_option maxHeartbeats 8000000 in
private lemma verified1133 : checkStepGo 1133 2 batch1133 = true := by decide +kernel

-- Odd indices 1137 to 1145.
private def batch1137 : List Cert := [
  Cert.steps [Step.modP 1171 33 813 [[876],[915],[958,940],[215,457,900],[566,817,104,978,268,681,1073,867,166,651,1120,792,1017,866,690,683,925,1165,183,908,1140,1062,769,587,139,447]] [], Step.modP 1153 7 840 [[960],[40,409,521,243,386,1022,235],[116,417,33,1048,763,750,879]] [], Step.modP 1181 7 597 [[592],[838,897,589]] [[514,214,41,147,182,463,601,328,977,688,879,1145,508,1113,989,420,347,669,551,908,112,897,1064,151,399,824,774,42,1087,100,47,642,480,312,1145,131,979,720,167]], Step.modP 1187 1 999 [] [[845,1062],[134,692],[899,555,1049],[936,670,799,726,880],[1031,722,151,670,870,72],[966,580,115,98,229,425,781,427,1074,646,715,255,222,1079,815,373,1176,974,1002,948,517,520,274,650,509,630,74,770,491,696,703]]],
  Cert.steps [Step.modP 1171 31 232 [[760],[705,1144,629],[538,794,111,1110],[844,618,301,1092,1002,101,903,8,244,216,176,774,408,1095,600,534,851,338,281,690,938,25,376]] [], Step.modP 1151 8 1047 [[915]] [[1043,1146,445,1101,811,353,372,253,307,554]], Step.modP 1163 1 437 [] [[845,1135,1076,1133,1146],[425,442,808,784,1132,533],[265,179,860,334,706,521,563,780,419,681,256,1070]]],
  Cert.steps [Step.modP 1163 21 421 [[218],[751],[1149,103,587,214,85,119,742,208,745,602,833,366,63,804,759,734,1132,239,595]] [], Step.modP 1151 2 167 [[623],[578]] [[199,43,627],[254,810,604,782]], Step.modP 1187 2 1034 [] [[175,673,1059,381],[648,995,693,279,1180,124,72,343,681,154,1153],[902,953,242,493,1056,1004,906,581,1067,134,614,454,807,159],[137,409,630,692,1140,232,467,929,1108,756,797,119,637,279,1137,297]]],
  Cert.steps [Step.modP 1163 19 651 [[969],[978],[716],[254,308],[432,61,796,603,93,692,121,176,824,316,1087,627,1162,899]] [], Step.modP 1153 5 740 [[1016],[864,869]] [[183,614,675,607,404,153]], Step.modP 1151 3 441 [[756],[1091],[779],[431,890],[519,237]] [], Step.modP 1181 3 1085 [] [[474,1038,166,961,513,736,1079,551],[521,283,535,1054,765,825,423,637,189,645,948,1107,464],[317,1074,822,67,1018,798,563,780,1058,766,952,418,649,984,703,213]]],
  Cert.steps [Step.modP 1171 25 13 [[1076],[417,959,883],[760,558,695],[135,935,55,252,1158],[496,688,325,1044,154,26,784,381,320,211,343,1131,150]] [], Step.modP 1153 7 729 [[455],[1128,967,699,371,660,422]] [], Step.modP 1151 1 199 [[533],[1106],[579]] [[889,378]], Step.modP 1181 1 809 [] [[720,476],[976,1099],[1085,500,896,783,308],[1023,204,134,501,955,1063],[646,799,1123,820,61,905,255,678,151,775],[569,1117,1100,470,314,448,168,734,229,1014]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified1137 : checkStepGo 1137 2 batch1137 = true := by decide +kernel

-- Odd indices 1147 to 1173.
private def batch1147 : List Cert := [
  Cert.steps [Step.modP 1171 23 1003 [[144],[52],[1138],[986,1063,1077],[1021,13,28,272],[247,907,826,1027,858,600,466,797,44,680,574,744,84]] [], Step.modP 1153 5 89 [[741,831],[177,557,40]] [], Step.modP 1151 3 400 [[455],[997,986]] [], Step.modP 1217 3 451 [[1086]] [[1055,1036,1046,745,630,524,583,480,594,922,649,855,217,748,171,1032,1154],[1050,536,1063,76,671,381,274,201,803,1194,988,790,853,542,849,140,122,646,1142,122,182,350,468,464,830,1084,67,1020,639,845,512,533,648,582,243,710,1198,214,1168,1114,928,1082,510,134,1089,455,862,110,903,1177,1080]]],
  Cert.steps [Step.modP 1163 13 251 [[515,993,424],[548,374,774,471,652],[395,595,886,514,420]] [], Step.modP 1151 0 4 [] [[288]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 1171 15 623 [[896,1091,1134,653],[851,915,269,287],[48,336,144,898,1082,216,580]] [], Step.modP 1163 7 923 [[236],[689],[921,126,949,49,541]] [], Step.modP 1187 12 16 [[307,746,1179,397]] [[152,728,1064,991,873,118,49,174,808,445,638,808,1166,1097,255,1116,99,121,33,956,252,1152,246,580,835,1042,140]]],
  Cert.steps [Step.modP 1193 35 338 [[994,311],[735,30],[43,477,142,197,155,631,426,358,493,1096],[590,1141,935,459,1033,1124,251,826,798,717,52,584,803,632,813,655,839,805,239,339,957]] [], Step.modP 1163 4 702 [[773],[617,315,287,687]] [], Step.modP 1181 4 944 [] [[1163,6,915,593,1057,82,137,227,901,318],[771,159,449,744,1120,363,177,818,141,458,110,314,700]]],
  Cert.steps [Step.modP 1171 11 45 [[189,879,591],[103,1144,795],[197,1005,438,374,108]] [], Step.modP 1163 3 400 [[503,326,293]] [], Step.modP 1187 3 455 [[536]] [[582,432,129,940,503,76],[332,383,53,543,1123,632,169,587,1082,245,527,215,172,1081,621,1143,610,91,478,1054]]],
  Cert.steps [Step.modP 1193 31 743 [[278],[157,993,232,447,92],[389,43,1129,296,484,81,958,838,99,928,400,622],[322,980,1034,371,1144,1040,1116,775,270,608,809,52,143]] [], Step.modP 1163 1 4 [[291]] [], Step.modP 1181 1 164 [] [[49,785,977,526,45,479,41,882,171],[409,59,343,777,789,363,1017,1167,573,805]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1193 27 932 [[599,776],[307,7,266],[64,1156,1166,327,508,83],[1043,995,230,553,564,488,1113,1191,363,942,942,12,1143,609,10,1145]] [], Step.modP 1181 11 581 [[620],[725,1041,129,151,420,588],[1157,1028,890,977,661,598,766,915]] [], Step.modP 1171 0 270 [] [[777],[427,222,16,693]]],
  Cert.steps [Step.modP 1181 13 785 [[337,1157,1002,978,980,14,235,1123,368,854,891,957,928]] [], Step.modP 1171 0 400 [] [[42],[897,253]]],
  Cert.steps [Step.modP 1181 11 86 [[970],[277,1030,1020],[1103,597,702,714,366,687,107]] [], Step.modP 1171 1 4 [[293]] [], Step.modP 1193 1 280 [] [[751,1097],[411,768,620,1135,107],[1039,191,872,1111,146,913,770,727,617,336,1183,1134,413,9,977,1016]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1181 7 511 [[1077,993,1167,676,93,310,898]] [], Step.modP 1193 7 333 [[893]] [[1128,146,418,338,659,221,386,348,634,246,1068,861,1051,976,257,582,1031,92]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified1147 : checkStepGo 1147 2 batch1147 = true := by decide +kernel

-- Odd indices 1175 to 1203.
private def batch1175 : List Cert := [
  Cert.steps [Step.modP 1213 37 707 [[100,301],[669,851,778,247,1125,1212,960,625],[917,545,374,882,475,475,581,188,219,922,796,57,699,764,468,36,1101,1200,1137,910,405,1034,823,1037,17,526,326]] [], Step.modP 1181 2 911 [] [[573,784,624,107,892]]],
  Cert.steps [Step.modP 1187 9 1022 [[705,1030,1167,368,140,148,543,43,317]] [], Step.modP 1181 0 400 [] [[249],[1080],[740]]],
  Cert.steps [Step.modP 1201 21 20 [[217],[1069,88,1160,1010,547],[400,271,1150,169,248,880,1110,1185,745,1165,597,196,150,420,247]] [], Step.modP 1181 1 4 [[886]] [], Step.modP 1193 1 676 [] [[165,725,524],[736,635,169],[262,792,484,682,488,714,244]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1193 9 1146 [[1106],[66],[512],[672,155,66,193,624,424]] [], Step.modP 1187 3 400 [[210],[1157,89]] [], Step.modP 1201 7 133 [[953]] [[1132,210,76,43,1006,437,543,719,318,1108,417,719,985,696,739,20]], Step.modP 1223 1 556 [] [[1037,711,326],[5,1162,500,816,331,647,428,433,193],[24,551,166,356,1093,108,1117,1086,1057,321],[1179,4,353,488,10,514,116,1148,948,952,667,82,386,284,888,963,1069]]],
  Cert.steps [Step.modP 1201 15 168 [[789,50,569,33],[932,607,1184,393,61,562,1108,1011,207,616,924]] [], Step.modP 1187 0 4 [] [[297]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1223 33 156 [[553],[380,861,561,43,1085],[475,354,649,208,981,270,38,1188,773,315,169],[928,901,636,633,1122,923,982,188,331,231,217,1116,849,1130,578,1217]] [], Step.modP 1193 1 400 [] [[1023,573,897]]],
  Cert.steps [Step.modP 1217 25 1140 [[786],[886,1174,134,26,288,214,106,596,160,880],[1112,266,543,1132,830,1147,516,1191,717,252,885,410,314,620]] [], Step.modP 1193 1 4 [[895]] [], Step.modP 1201 1 120 [] [[649,543],[466,506],[573,419,1152,916,1073]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1213 17 524 [[215],[578,118,1172,620,256,460,587,346,234,963,848,925,87,1146,925,767]] [], Step.modP 1201 1 1052 [[317],[941]] [[521,599,850]], Step.modP 1223 1 812 [] [[239,629],[576,493,547,377,86,253,489,627,920,310,1095],[729,427,947,954,944,1142,358,90,1079,626,89,734,551,1210]]],
  Cert.steps [Step.modP 1217 19 856 [[1186,497,599],[921,1069,1168,644,464,533,118],[1120,600,1176,988,1004,506,882,7,286]] [], Step.modP 1213 12 939 [[177],[612],[551],[1148],[132,814],[670,503,604,641,189,22,1088,227,90]] [], Step.modP 1201 3 400 [[909],[218,1195]] [], Step.modP 1223 3 446 [[1028,381]] [[143,313,906,532,976,872],[319,78,966,1052,1190,530,196,263,223,714,1033,482,1104,438,195,764,432]]],
  Cert.steps [Step.modP 1217 17 240 [[1088,194],[1151,185,166],[358,452,338,134,50,266,513,63,960,465,15,625]] [], Step.modP 1201 0 4 [] [[901]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 1223 19 9 [[749],[1187],[82,469,110,705,223,865,78,1215,587,545,1145,411,796,336,163,776,906]] [], Step.modP 1213 2 296 [] [[800,378,226,373],[769,561,866,343,557]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified1175 : checkStepGo 1175 2 batch1175 = true := by decide +kernel

-- Odd indices 1205 to 1211.
private def batch1205 : List Cert := [
  Cert.steps [Step.modP 1231 25 729 [[1111],[694],[627,1204],[501,4,645],[184,214,173,374,78,766,1150,688,675,820,303,1045,1208,498,969,421,352,503]] [], Step.modP 1213 7 394 [[690,343,357],[418,333,446,565]] [], Step.modP 1259 7 589 [[1157,45,1145,537],[474,742,78,1163,1000],[410,1009,994,124,944,869]] [[375,33,1158,799,355,801,459,86,229,206,138,928,536,629,209,1119,357],[748,1084,700,65,640,976,472,784,146,585,225,246,584,131,1191,399,680,888,417,22,772]], Step.modP 1297 4 1212 [[478,13],[33,989,1255]] [[746,1111,723,464,274,1009,611],[458,1061,353,676,264,1118,369,746,1198,305,408,431,206,113,528,125,167,531,329],[825,804,429,1014,1206,587,750,451,440,183,107,315,142,304,390,344,928,242,1095,670,5,890,438],[1145,367,481,705,1103,779,815,15,774,826,111,1256,612,295,582,1082,262,806,141,892,244,47,1066,734,530,650,998,770,1123,445,570,779,14,96,520,523,397]]],
  Cert.steps [Step.modP 1231 23 55 [[217],[551,1151,1055],[817,686,597,1043,651],[987,175,1144,648,1166,200,708,905,785,953,55,1108,301,979]] [], Step.modP 1217 9 1166 [[1009,268,196],[769,1121,859,1190,878,737]] [], Step.modP 1213 3 428 [[641]] [[826,897,184,275]]],
  Cert.steps [Step.modP 1231 21 393 [[181],[445,22,904,35],[667,698,1200,400,892,481,484,391,417,328,563,724,177,916,783,202]] [], Step.modP 1213 1 400 [] [[373,340,912]]],
  Cert.steps [Step.modP 1223 11 863 [[614],[390,216,11,741,723,293,609,146,212,945]] [], Step.modP 1217 1 220 [] [[760,174],[801,480,745]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified1205 : checkStepGo 1205 2 batch1205 = true := by decide +kernel

end AperyOdd1212

open AperyOdd1212

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_oeis_a005259_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi ho hcomp
  obtain ⟨k, hk⟩ := ho
  by_cases b607 : k < 327
  · have heq : n = 607 + (k - 303) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 607 batch607 verified607 (k - 303)
      (by simp only [batch607, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b655 : k < 351
  · have heq : n = 655 + (k - 327) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 655 batch655 verified655 (k - 327)
      (by simp only [batch655, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b703 : k < 375
  · have heq : n = 703 + (k - 351) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 703 batch703 verified703 (k - 351)
      (by simp only [batch703, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b751 : k < 387
  · have heq : n = 751 + (k - 375) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 751 batch751 verified751 (k - 375)
      (by simp only [batch751, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b775 : k < 395
  · have heq : n = 775 + (k - 387) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 775 batch775 verified775 (k - 387)
      (by simp only [batch775, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b791 : k < 419
  · have heq : n = 791 + (k - 395) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 791 batch791 verified791 (k - 395)
      (by simp only [batch791, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b839 : k < 443
  · have heq : n = 839 + (k - 419) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 839 batch839 verified839 (k - 419)
      (by simp only [batch839, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b887 : k < 454
  · have heq : n = 887 + (k - 443) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 887 batch887 verified887 (k - 443)
      (by simp only [batch887, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b909 : k < 478
  · have heq : n = 909 + (k - 454) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 909 batch909 verified909 (k - 454)
      (by simp only [batch909, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b957 : k < 500
  · have heq : n = 957 + (k - 478) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 957 batch957 verified957 (k - 478)
      (by simp only [batch957, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b1001 : k < 524
  · have heq : n = 1001 + (k - 500) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 1001 batch1001 verified1001 (k - 500)
      (by simp only [batch1001, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b1049 : k < 548
  · have heq : n = 1049 + (k - 524) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 1049 batch1049 verified1049 (k - 524)
      (by simp only [batch1049, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b1097 : k < 566
  · have heq : n = 1097 + (k - 548) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 1097 batch1097 verified1097 (k - 548)
      (by simp only [batch1097, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b1133 : k < 568
  · have heq : n = 1133 + (k - 566) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 1133 batch1133 verified1133 (k - 566)
      (by simp only [batch1133, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b1137 : k < 573
  · have heq : n = 1137 + (k - 568) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 1137 batch1137 verified1137 (k - 568)
      (by simp only [batch1137, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b1147 : k < 587
  · have heq : n = 1147 + (k - 573) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 1147 batch1147 verified1147 (k - 573)
      (by simp only [batch1147, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b1175 : k < 602
  · have heq : n = 1175 + (k - 587) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 1175 batch1175 verified1175 (k - 587)
      (by simp only [batch1175, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  have heq : n = 1205 + (k - 602) * 2 := by omega
  rw [heq] at hcomp ⊢
  exact checkStepGo_sound 2 1205 batch1205 verified1205 (k - 602)
    (by simp only [batch1205, List.length_cons, List.length_nil]; omega) (by omega) hcomp
