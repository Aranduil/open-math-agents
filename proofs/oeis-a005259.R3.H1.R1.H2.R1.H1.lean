import OMAReductions.R_oeis_a005259_R3_H1_R1_H2_R1

/-!
# Irreducibility of the Apéry polynomials at odd composite indices from 305 to 605

Source: Zhi-Wei Sun's conjecture at https://oeis.org/A005259.
Credit: the certificate checker and its soundness argument are adapted from
@seionwon, proofs/oeis-a005259.R3.H1.R1.H1.lean in lefttosolve2/open-math-agents
(blob 0d571c764b2cff4a8d8d78ffd22baac4a455839c).

The certificates below are new. For each index n we intersect possible factor
degrees using primes n < p ≤ n + 96. Only degree p - n - 1 remains visible
modulo p. Divisibility of the higher coefficients gives the additional
constraint on degrees near n/2 used by checkStep. Low-degree irreducible
factors of the visible polynomial are supplied explicitly and checked by
Frobenius and gcd tests. For n = 595 the last prime is 691. This
leaves degree 95, where the gcd with X^691 - X suffices to exclude
the only remaining candidate degree, one. This requires raising the
visible degree bound from 73 to 95 and the packed degree bound from
75 to 97. The kernel checks the lane bounds and all certificate entries.
-/

open Polynomial

namespace AperyOdd606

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
  match Nat.ble p 1 || Nat.ble 901 p with
  | true => false
  | false => isPrimeGo p 30 2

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
  powModPackedGo p dm mtail pkStart pshStart 10 base exp 1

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
    match Nat.ble 2 dm && Nat.ble dm 97 with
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
        match Nat.ble dm 0 || Nat.ble 98 (dm + degRest) with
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
          Nat.ble 1 lc && Nat.ble lc (p - 1) && Nat.ble g 95 && Nat.ble (2 * g + 1) n with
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
    match isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 97 with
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
private lemma B_gt_900 : 900 < B := by decide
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

private lemma powModNat_inv {p b : ℕ} (hp : p.Prime) (hp900 : p ≤ 900)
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
    p.Prime ∧ p ≤ 900 := by
  unfold isPrimeSmall at h
  cases hb : Nat.ble p 1 || Nat.ble 901 p
  · rw [hb] at h
    have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hb
    have hp2 : 2 ≤ p := nat_le_of_ble_false h1
    have hp900 : p ≤ 900 := by have := nat_le_of_ble_false h2; omega
    refine ⟨?_, hp900⟩
    by_contra hnp
    have hmf_p : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hmf_sq : p.minFac * p.minFac ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : p.minFac < 32 := by nlinarith
    exact isPrimeGo_sound p 30 2 (by omega) h p.minFac hmf_p.two_le (by omega) hmf_sq hmf_dvd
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 97)
    (hmtail : lanesLe (p - 1) dm mtail)
    (ha : lanesLe (p - 1) dm a) (hb : lanesLe (p - 1) dm b) :
    let r := mulModPacked p dm mtail (B ^ dm * B ^ (dm - 2)) (B ^ (dm - 2)) a b
    lanesLe (p - 1) dm r ∧
    (X ^ dm + toPoly p dm mtail) ∣ (toPoly p dm a * toPoly p dm b - toPoly p dm r) := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hBmul : dm * (p - 1) * (p - 1) < B := by
    have h1 : p - 1 ≤ 900 := by omega
    have h2 : dm * (p - 1) * (p - 1) ≤ 97 * 900 * 900 :=
      Nat.mul_le_mul (Nat.mul_le_mul hdm75 h1) h1
    have h3 : 97 * 900 * 900 < B := by decide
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
      have : p * p ≤ 900 * 900 := by nlinarith
      have : 900 * 900 < B := by decide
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
    have h1 : p - 1 ≤ 900 := by omega
    have ha1 : dm * (p - 1) * (p - 1) ≤ 97 * 900 * 900 := Nat.mul_le_mul (Nat.mul_le_mul hdm75 h1) h1
    have ha2 : (dm - 1) * (p * p) ≤ 97 * (900 * 900) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp900 hp900)
    have h3 : 97 * 900 * 900 + 97 * (900 * 900) < B := by decide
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 97)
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
            exact mulModPacked_sound hp hp900 hdm2 hdm75 hmtail hacc hb
        cases hhalf0 : Nat.beq (e / 2) 0
        · have hhalf_lt : e / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
            omega
          have hsq := mulModPacked_sound hp hp900 hdm2 hdm75 hmtail hb hb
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

private lemma subXPacked_sound {p dm a : ℕ} (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm)
    (ha : lanesLe (p - 1) dm a) :
    lanesLe (p - 1) dm (subXPacked p a) ∧
    toPoly p dm (subXPacked p a) = toPoly p dm a - X := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hdm2 : 2 ≤ dm) (hdm75 : dm ≤ 97)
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
        have hgo := powModPackedGo_sound hp hp900 hdm2 hdm75 hmtail 10 xp p 1 (by omega) hxp h1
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
        subXPacked_sound hp hp900 hdm2 hpow.1
      set acc' := mulModPacked p dm mtail pkStart pshStart acc diff
      have hmul : lanesLe (p - 1) dm acc' ∧ M ∣ (toPoly p dm acc * toPoly p dm diff - toPoly p dm acc') :=
        mulModPacked_sound hp hp900 hdm2 hdm75 hmtail hacc hdiff.1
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
    (hp : p.Prime) (hp900 : p ≤ 900) (hmax : maxDeg ≤ 97)
    (ha : lanesLe (p - 1) (maxDeg + 1) a) (hb : lanesLe (p - 1) (maxDeg + 1) b) :
    let r := modGeneralPacked p maxDeg (B ^ maxDeg) a b
    lanesLe (p - 1) (maxDeg + 1) r ∧
    toPoly p (maxDeg + 1) b ∣ (toPoly p (maxDeg + 1) a - toPoly p (maxDeg + 1) r) := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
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
    have hinv_mul := powModNat_inv hp hp900 hlb_ne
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
        have h1 : (da + 1 - db) * (p * p) ≤ 98 * (900 * 900) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp900 hp900)
        have h2 : 900 + 98 * (900 * 900) < B := by decide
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
          have h1 : p * p ≤ 900 * 900 := Nat.mul_le_mul hp900 hp900
          have h2 : 900 + 900 * 900 < B := by decide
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

private lemma gcdPacked_sound {p maxDeg : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hmax : maxDeg ≤ 97) :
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
        have hmod := modGeneralPacked_sound hp hp900 hmax ha hb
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
    (hp : p.Prime) (hp900 : p ≤ 900)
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
    cases hdm : Nat.ble 2 dm && Nat.ble dm 97
    · rw [hdm] at hck; simp at hck
    · rw [hdm] at hck
      have ⟨hd1, hd2⟩ := Bool.and_eq_true_iff.mp hdm
      have hdm2 : 2 ≤ dm := Nat.le_of_ble_eq_true hd1
      have hdm75 : dm ≤ 97 := Nat.le_of_ble_eq_true hd2
      have hp2 : 2 ≤ p := hp.two_le
      have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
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
      have hprod := prodDiffGo_sound hp2 hp900 hdm2 hdm75 hmtail dlim 0 B 1 hB_lanes h1_lanes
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
      have hcop_pr := gcdPacked_sound hp hp900 hdm75 (dm + 2) hFull pr hfull_lanes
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
    (hp : 2 ≤ p) (hp900 : p ≤ 900) (hd : d1 + d2 ≤ 97)
    (ha : lanesLe (p - 1) (d1 + 1) a) (hb : lanesLe (p - 1) (d2 + 1) b) :
    lanesLe (p - 1) (d1 + d2 + 1) (mulClean p (d1 + d2) a b) ∧
    toPoly p (d1 + d2 + 1) (mulClean p (d1 + d2) a b) =
      toPoly p (d1 + 1) a * toPoly p (d2 + 1) b := by
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
  have hBmul : (d1 + 1) * (p - 1) * (p - 1) < B := by
    have h1 : (d1 + 1) * (p - 1) * (p - 1) ≤ 98 * 900 * 900 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : 98 * 900 * 900 < B := by decide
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
      have : p * p ≤ 900 * 900 := by nlinarith
      have : 900 * 900 < B := by decide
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
          match Nat.ble dm 0 || Nat.ble 98 (dm + degRest) with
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
          match Nat.ble dm 0 || Nat.ble 98 (dm + degRest) with
          | true => none
          | false =>
            let dlim := match Nat.ble D (dm / 2) with | true => D | false => dm / 2
            match Nat.ble (D + 1) dm && checkNoFactorPacked p dlim dm hFull mtail with
            | false => none
            | true => some (dm + degRest, mulClean p (dm + degRest) hFull prodRest) := rfl

private lemma checkFactors_small_sound {p D : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) :
    ∀ ts degS prodS, checkFactors p D true ts = some (degS, prodS) →
    degS ≤ 97 ∧ lanesLe (p - 1) (degS + 1) prodS ∧
    (toPoly p (degS + 1) prodS).Monic ∧ (toPoly p (degS + 1) prodS).natDegree = degS ∧
    ∃ hs : List (Polynomial (ZMod p)),
      ∃ hlen : hs.length = ts.length,
      (∀ i (hi : i < hs.length), Irreducible (hs[i]) ∧ (hs[i]).natDegree = (ts[i]'(hlen ▸ hi)).length) ∧
      toPoly p (degS + 1) prodS = hs.prod := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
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
              cases hbd : Nat.ble dm 0 || Nat.ble 98 (dm + degRest)
              · rw [hbd] at h; dsimp only at h
                cases hok : Nat.ble dm D && checkNoFactorPacked p (dm / 2) dm hFull mtail
                · rw [hok] at h; simp at h
                · rw [hok] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have ⟨hbd1, hbd2⟩ := Bool.or_eq_false_iff.mp hbd
                  have hdm_pos : 1 ≤ dm := nat_le_of_ble_false hbd1
                  have hdeg_le : dm + degRest ≤ 97 := by have := nat_le_of_ble_false hbd2; omega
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
                      have hno := checkNoFactorPacked_sound hp hp900 hmt_lanes hfull_eq hck_true
                      have hdeg_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).natDegree = tail.length :=
                        monic_natDegree_eq
                      have hmon_h : (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)).Monic :=
                        monic_X_pow_add_toPoly
                      have hirr : Irreducible (X ^ tail.length + toPoly p tail.length mt : Polynomial (ZMod p)) :=
                        irred_of_no_factor_le (by rw [hdeg_h]; exact hdm_pos) (by rw [hdeg_h]; exact hno)
                      obtain ⟨_, hpr_lanes, hpr_mon, hpr_deg, hs_rest, hlen_rest, hall_rest, hprod_rest⟩ :=
                        ih degRest prodRest hrest
                      have hmc := mulClean_sound hp2 hp900 hdeg_le hfull_lanes hpr_lanes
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

private lemma checkFactors_big_sound {p D : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) :
    ∀ ts degB prodB, checkFactors p D false ts = some (degB, prodB) →
    degB ≤ 97 ∧ lanesLe (p - 1) (degB + 1) prodB ∧
    (toPoly p (degB + 1) prodB).Monic ∧ (toPoly p (degB + 1) prodB).natDegree = degB ∧
    ∀ q : Polynomial (ZMod p), Irreducible q → q ∣ toPoly p (degB + 1) prodB → D < q.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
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
              cases hbd : Nat.ble dm 0 || Nat.ble 98 (dm + degRest)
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
                  have hdeg_le : dm + degRest ≤ 97 := by have := nat_le_of_ble_false hbd2; omega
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
                      have hno := checkNoFactorPacked_sound hp hp900 hmt_lanes hfull_eq hck_true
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
                      have hmc := mulClean_sound hp2 hp900 hdeg_le hfull_lanes hpr_lanes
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

private lemma aperyModPGo_sound {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900) (hnp : n < p) :
    ∀ rem k ck, k + rem ≤ n + 1 → ck < p →
    (ck : ZMod p) = ((n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ZMod p) →
    lanesLe (p - 1) rem (aperyModPGo n p rem k ck 1 0) ∧
    toPoly p rem (aperyModPGo n p rem k ck 1 0) =
      ∑ j ∈ Finset.range rem,
        C (((n.choose (k + j) ^ 2 * (n + (k + j)).choose (k + j) ^ 2 : ℕ) : ZMod p)) * X ^ j := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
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
            rw [← hinv_def]; exact powModNat_inv hp hp900 hk1_ne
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

private lemma aperyModP_eq_map_gt2n {n q : ℕ} (hq : q.Prime) (hq900 : q ≤ 900) (hgt : 2 * n < q) :
    lanesLe (q - 1) (n + 1) (aperyModP n q n) ∧
    toPoly q (n + 1) (aperyModP n q n) = (aperyPolyZ n).map (Int.castRingHom (ZMod q)) := by
  have h1 := aperyModPGo_sound (n := n) hq hq900 (by omega) (n + 1) 0 1 (by omega) hq.one_lt (by simp)
  refine ⟨h1.1, ?_⟩
  rw [aperyModP, h1.2]
  unfold aperyPolyZ
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp

private lemma aperyModP_eq_map_mid {n p : ℕ} (hp : p.Prime) (hp900 : p ≤ 900)
    (hlo : n < p) (hhi : p ≤ 2 * n) :
    lanesLe (p - 1) (p - n) (aperyModP n p (p - n - 1)) ∧
    toPoly p (p - n) (aperyModP n p (p - n - 1)) = (aperyPolyZ n).map (Int.castRingHom (ZMod p)) := by
  have hg : (p - n - 1) + 1 = p - n := by omega
  have h1 := aperyModPGo_sound (n := n) hp hp900 hlo (p - n) 0 1 (by omega) hp.one_lt (by simp)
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
        have ⟨hq, hq900⟩ := isPrimeSmall_sound hc2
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
          have hap := aperyModP_eq_map_gt2n (n := n) hq hq900 (by omega)
          rw [← hap.2] at hf_ev
          have hno := checkNoRootGo_sound hq.pos (by omega) q 0 hnr r.val (Nat.zero_le _) (by simpa using ZMod.val_lt r)
          rw [ZMod.natCast_zmod_val] at hno
          exact hno hf_ev
  | modP p D lc sirs birs =>
      unfold checkStep at hstep; dsimp only at hstep
      set g := p - n - 1
      cases hcond : isPrimeSmall p && Nat.ble (n + 1) p && Nat.ble p (2 * n) &&
          Nat.ble 1 lc && Nat.ble lc (p - 1) && Nat.ble g 95 && Nat.ble (2 * g + 1) n
      · rw [hcond] at hstep; simp at hstep
      · rw [hcond] at hstep; dsimp only at hstep
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨hp_all, hlo_b⟩, hhi_b⟩, hlc1_b⟩, hlc2_b⟩, hg73_b⟩, h2g_b⟩
        have ⟨hp, hp900⟩ := isPrimeSmall_sound hp_all
        have : Fact p.Prime := ⟨hp⟩
        have hlo : n + 1 ≤ p := Nat.le_of_ble_eq_true hlo_b
        have hhi : p ≤ 2 * n := Nat.le_of_ble_eq_true hhi_b
        have hlc1 : 1 ≤ lc := Nat.le_of_ble_eq_true hlc1_b
        have hlc2 : lc ≤ p - 1 := Nat.le_of_ble_eq_true hlc2_b
        have hg73 : g ≤ 95 := Nat.le_of_ble_eq_true hg73_b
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
                        checkFactors_small_sound hp hp900 sirs degS prodS hS
                      obtain ⟨hdegB_le, hprodB_lanes, hprodB_mon, hprodB_deg, hrem_no⟩ :=
                        checkFactors_big_sound hp hp900 birs degB prodB hB
                      have hpB : p < B := lt_of_le_of_lt hp900 B_gt_900
                      have hsc := scaleLanesGo_sound (p := p) (c := lc) hp.one_le hpB (degS + 1) prodS
                      have hmc := mulClean_sound hp.two_le hp900 (by omega : degS + degB ≤ 97) hsc.1 hprodB_lanes
                      have hap := aperyModP_eq_map_mid hp hp900 (by omega) hhi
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
      cases hcond : isPrimeSmall q && Nat.ble (2 * n + 1) q && Nat.ble 2 n && Nat.ble n 97
      · rw [hcond] at hck; simp at hck
      · rw [hcond] at hck; dsimp only at hck
        simp only [Bool.and_eq_true] at hcond
        rcases hcond with ⟨⟨⟨hq_b, hgt_b⟩, hn2_b⟩, hn75_b⟩
        have ⟨hq, hq900⟩ := isPrimeSmall_sound hq_b
        have : Fact q.Prime := ⟨hq⟩
        have hgt : 2 * n + 1 ≤ q := Nat.le_of_ble_eq_true hgt_b
        have hn2 : 2 ≤ n := Nat.le_of_ble_eq_true hn2_b
        have hn75 : n ≤ 97 := Nat.le_of_ble_eq_true hn75_b
        have hqB : q < B := lt_of_le_of_lt hq900 B_gt_900
        have hap := aperyModP_eq_map_gt2n (n := n) hq hq900 (by omega)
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
        have hinv_mul := powModNat_inv hq hq900 hlc_ne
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
        have hno := checkNoFactorPacked_sound hq hq900 hsp_m.1 hfull_eq hck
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

-- Odd indices 305 to 353.
private def batch305 : List Cert := [
  Cert.steps [Step.modP 307 1 4 [[77]] [], Step.modP 311 2 60 [[240,41]] [[268,10,43]], Step.modP 313 3 121 [[117]] [[100,32,94,276,119,130]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 311 1 4 [[78]] [], Step.modP 313 1 87 [] [[18,88,237]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 317 1 4 [[238]] [], Step.modP 337 10 181 [[85,242,96,148],[71,126,147,0,3,10,136,191],[20,137,200,16,72,270,11,261,24]] []],
  Cert.primeSkip,
  Cert.steps [Step.modP 331 11 76 [[3],[290,55,188],[211,144,195,180,203,237,253]] [], Step.modP 337 11 72 [[235],[73],[215,292,17,172,33,267,300],[191,0,239,91,309,32,202,54]] [], Step.modP 349 13 264 [[3,37,333,75],[37,310,196,172]] [[29,9,24,340,110,278,263,121,187,161,240,14,14,186,157,338,333,134,277,294,225]], Step.modP 373 8 266 [[172,284],[263,311,341,148,35,337,99]] [[63,158,99,199,214,2,166,327,344,160,340,72,326,362,99,372,354,266],[147,47,217,130,50,110,349,357,250,145,94,367,251,93,118,26,329,163,265,348,209,278,245,158,4,333]]],
  Cert.steps [Step.modP 331 9 45 [[103,180,67,283,266,20,313,121,103]] [], Step.modP 337 9 290 [[3]] [[239,95,274,183,104,229,324,323,62,101,212,161,196,306]]],
  Cert.steps [Step.modP 331 7 320 [[18],[194,92],[62,305,272,316]] [], Step.modP 337 7 115 [[131]] [[246,228,266,82,240,35,257,295,148,11,2,164]], Step.modP 359 1 34 [] [[71,250],[32,118],[154,65,176,219,256],[55,77,131,259,311,355,334,48,147],[66,303,252,11,145,248,205,79,130,49,102,12,121,346,217,320,343]]],
  Cert.steps [Step.modP 331 5 283 [[24,82],[102,261,7]] [], Step.modP 337 5 193 [[165],[292]] [[10,212,169,252,261,299,321,21,163]], Step.modP 347 2 156 [] [[334,216,304,227],[212,187,122,11,111],[231,114,218,21,37,311,237,191,73,51,279,206]]],
  Cert.steps [Step.modP 331 3 69 [[205],[252,211]] [], Step.modP 337 4 39 [[269,110,248]] [[23,224,43,123,335,25]], Step.modP 347 8 71 [[147,174,106],[116,296,235,178]] [[270,130,237,14,52,55,157,225,230,63,268,240]], Step.modP 367 3 215 [[212]] [[144,80,349,32],[34,107,5,233,48,9,312,337],[119,142,281,21,318,341,200,241,47,132],[82,68,121,90,342,221,118,188,229,227,26,165,40,7,104,126]]],
  Cert.steps [Step.modP 331 1 4 [[83]] [], Step.modP 349 9 268 [[57,48],[326,255,221]] [[169,215,216,206,324,340,55,311,116,338,233,275,133,83]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 337 3 63 [[173],[211,82]] [], Step.modP 359 12 292 [[295,114,297,286],[295,155,254,250],[269,307,172,300,341,65,304,64],[313,190,305,12,50,29,288,130,5]] [], Step.modP 349 7 301 [[88],[323]] [[22,42,256,26,190,174,308,270,238,157,198,327,256]]],
  Cert.steps [Step.modP 337 1 4 [[253]] [], Step.modP 349 6 158 [[226,87],[192,128]] [[254,169,52,244,276,194,185,331,89]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 347 7 56 [[9,24,3],[42,87,194,96]] [], Step.modP 373 16 109 [[299,21,244,273,117,321,64,170,98,50,171,200,338]] [[8,165,239,158,193,127,56,228,176,146,85,217,284,28,349,24,277,239,255,214]], Step.modP 367 10 110 [[104],[197],[80,185],[210,179,89,51]] [[100,325,261,262,276,326,199,254,173,24,85,82,96,111,355,274,109,109,104]]],
  Cert.steps [Step.modP 347 5 3 [[116,300,126,202,93]] [], Step.modP 349 5 223 [[154,31,3],[177,319,338,271]] []],
  Cert.steps [Step.modP 347 3 53 [[284],[249,152]] [], Step.modP 349 3 335 [[193]] [[159,58,119,75]], Step.modP 353 3 11 [[206,13],[122,328]] [[20,254,281,60,297]]],
  Cert.steps [Step.modP 347 1 4 [[87]] [], Step.modP 349 1 51 [] [[219,126,264]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 353 1 4 [[265]] [], Step.modP 367 7 332 [[277]] [[355,130,227,169,147,187,279,301,35,141,321,337,110,238]], Step.modP 389 1 347 [] [[4,47,90,360],[178,293,287,263,300,222,214],[73,280,176,10,150,76,290,151],[302,371,355,340,215,157,244,357,87,313,380,20,388,199,368,290,259,298]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified305 : checkStepGo 305 2 batch305 = true := by decide +kernel

-- Odd indices 355 to 403.
private def batch355 : List Cert := [
  Cert.steps [Step.modP 359 3 41 [[324,345,92]] [], Step.modP 367 4 61 [] [[361,51,195,52,356,74,329,102,313,283,122]]],
  Cert.steps [Step.modP 359 1 4 [[90]] [], Step.modP 379 10 367 [[373,133,244],[339,283,115,220]] [[192,59,142,234,351,103,159,235,350,361,150,67,327,120]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 367 5 13 [[59,223],[89,305,242]] [], Step.modP 373 5 88 [[214]] [[207,176,64,246,33,328,192,310,200,96]]],
  Cert.steps [Step.modP 367 3 33 [[119],[10,342]] [], Step.modP 383 9 18 [[325,127,250,308,267,175,176]] [[321,376,366,1,86,129,337,225,98,38,358,10]]],
  Cert.steps [Step.modP 367 1 4 [[92]] [], Step.modP 383 8 348 [[261,137,208,111,220]] [[168,153,166,220,259,44,13,188,45,128,77,331]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 373 3 27 [[139],[146,143]] [], Step.modP 397 13 104 [[295,236,147,112,275,36,229,300,66]] [[93,111,50,238,232,96,137,160,146,196,235,246,180,323,120,357,282,17]]],
  Cert.steps [Step.modP 373 1 4 [[280]] [], Step.modP 379 3 62 [[36,351]] [[9,185,127,352,135]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 379 3 21 [[313],[20],[143]] [], Step.modP 383 3 225 [] [[303,368,43,268,16,130,108]]],
  Cert.steps [Step.modP 379 1 4 [[95]] [], Step.modP 383 2 309 [] [[295,81,139,265,102]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 383 1 4 [[96]] [], Step.modP 389 3 93 [[46],[358]] [[251,175,46,116,289]], Step.modP 409 1 266 [] [[366,223,289,172,216,89],[263,118,54,297,358,260,369,222,256,194,251,177,51,243,113,31,91,81,199,85,400]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 389 3 11 [[361],[365,322]] [], Step.modP 397 5 178 [[111,29,143,71]] [[315,60,262,242,355,102,257]], Step.modP 419 15 286 [[39,362],[412,66,395],[115,188,368,93]] [[44,389,392,389,240,357,106,247,4,183,319,194,161,113,414,22,214,134,119,69,234,317,235,365]]],
  Cert.steps [Step.modP 389 1 4 [[292]] [], Step.modP 409 10 399 [[26,146,163,139,13,242],[404,253,140,165,76,244],[381,114,114,177,171,11,317,4,340]] []],
  Cert.primeSkip,
  Cert.steps [Step.modP 397 5 381 [[82,385],[292,387,316]] [], Step.modP 409 8 392 [[392,20,389,188]] [[167,328,270,221,364,251,396,331,393,215,325,127,191]]],
  Cert.steps [Step.modP 397 3 3 [[265,48,300]] [], Step.modP 419 11 333 [] [[190,47,351,238,106,291,386,5,310,295,117,117,345,52,108,251,145,80,152,198,295,191,245,379,261]]],
  Cert.steps [Step.modP 397 1 4 [[298]] [], Step.modP 401 2 146 [[335,250]] [[167,351,57]], Step.modP 409 6 98 [[273],[370],[197]] [[152,333,20,226,61,229,393,321,87,327]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 401 1 4 [[301]] [], Step.modP 409 4 147 [] [[64,197,51,80,163,100,96,318,327]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 409 5 109 [[134],[33,341],[48,247]] [], Step.modP 431 13 128 [[2,166,326,305]] [[298,153,38,32,229,337,207,18,411,382,13,68,57,20,55,218,362,333,171,95,240,342,416]], Step.modP 421 4 12 [[114],[295]] [[127,125,192,127,42,245,396,223,386,127,269,20,203,118,400]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified355 : checkStepGo 355 2 batch355 = true := by decide +kernel

-- Odd indices 405 to 453.
private def batch405 : List Cert := [
  Cert.steps [Step.modP 409 3 400 [[221],[168,88]] [], Step.modP 421 7 269 [[195,83]] [[52,240,16,24,167,88,209,125,161,162,11,154,289]], Step.modP 431 2 288 [] [[306,33,66],[222,14,365,140,393],[209,196,418,396,323,391,266,162,208,337,261,391,348,286,94,201,236]]],
  Cert.steps [Step.modP 409 1 4 [[307]] [], Step.modP 419 5 80 [] [[110,134,125,198,34,73,39,219,281,295,135]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 421 9 346 [[174,313,353,64,258,204,286,417,336]] [], Step.modP 419 0 115 [] [[109],[45,333,347],[307,267,80]]],
  Cert.steps [Step.modP 419 5 235 [[395],[82],[294],[111,178]] [], Step.modP 421 5 307 [[48]] [[1,303,259,156,332,280]], Step.modP 431 6 75 [[43,90,248,396]] [[201,239,318,286,396,54,245,42,222,228,222,325,215]]],
  Cert.steps [Step.modP 419 3 400 [[188],[379,338]] [], Step.modP 421 3 354 [[92]] [[329,138,186,230]], Step.modP 431 6 379 [[264,305,210,237,123,160]] [[330,411,334,106,192,379,85,234,4]], Step.modP 433 7 394 [[199],[319,127]] [[170,219,173,173,68,202,375,37,106,236,94,195,179,71]]],
  Cert.steps [Step.modP 419 1 4 [[105]] [], Step.modP 421 1 400 [] [[20,354,318]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 433 9 221 [[421,84,233],[8,339,363,54,89,112]] [], Step.modP 431 6 256 [[261],[40],[425],[239,381],[18,306]] [], Step.modP 439 6 176 [[340],[33],[267],[408,369]] [[331,285,351,345,364,108,233,98,380,35]], Step.modP 467 3 185 [[464,13],[358,218]] [[211,149,447,398,183],[224,87,88,45,367,43,30,464,319,349,346,12,161,314,153],[108,165,276,90,442,226,17,299,128,383,131,200,89,207,165,31,422,15,12]]],
  Cert.steps [Step.modP 431 5 147 [[353],[222],[393,208,401]] [], Step.modP 433 5 158 [[187],[275,268,219],[237,137,364]] [], Step.modP 457 15 72 [[337,6],[288,122,207],[135,316,298,400,171,223,249]] [[324,141,93,227,62,112,163,354,287,447,206,444,23,343,285,87,192,58,121]], Step.modP 461 3 24 [[26],[191]] [[238,77,120,195,221,193,107,249,111,111,60,3,82,245,271,225,81,45,102,396,298,172,124,104,180,234,230,291,82,257,60,345,435]]],
  Cert.steps [Step.modP 431 3 400 [[193],[82],[266]] [], Step.modP 433 3 286 [] [[162,312,133,176,331]]],
  Cert.steps [Step.modP 431 1 4 [[108]] [], Step.modP 439 4 28 [[39,157]] [[359,196,182,277,386,181,412]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 439 3 400 [[313],[31,238]] [], Step.modP 449 6 398 [] [[44,2,9,199,359,111,399,50,228,154,70,224,379]]],
  Cert.steps [Step.modP 439 1 4 [[110]] [], Step.modP 443 2 155 [] [[423,163,13,437,117]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 443 1 4 [[111]] [], Step.modP 461 9 172 [[373,145,233]] [[6,369,225,396,283,285,370,79,297,398,109,167,106,413,13,203]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 449 3 400 [[223],[99],[17]] [], Step.modP 479 16 15 [[345,103,325,214,25]] [[107,326,229,31,400,371,181,383,250,238,94,436,331,178,124,378,105,365,326,444,407,88,376,355,436,119,162,367]]],
  Cert.steps [Step.modP 449 1 4 [[337]] [], Step.modP 457 4 151 [[254,406,409,318]] [[336,380,14,108,45]], Step.modP 461 6 441 [[21],[81],[151,414,216]] [[19,410,198,122,273,234,129,70]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 457 5 438 [[375],[105],[257,265,326]] [], Step.modP 463 5 453 [[69,229],[338,101,428,424],[228,262,212,161,419]] [], Step.modP 461 5 125 [[286],[315,264]] [[151,66,274,164,345,277]], Step.modP 479 12 284 [[112],[418,420,256,367]] [[248,50,134,211,94,404,451,354,70,345,40,311,304,31,328,400,282,365,402,5,154,302]]],
  Cert.steps [Step.modP 457 3 400 [[379],[328,423]] [], Step.modP 467 6 448 [[131]] [[94,398,121,243,43,464,254,157,280,410,402,28]], Step.modP 479 1 55 [] [[426,273],[367,458],[463,279,286,438,287,33],[57,204,157,450,305,215,361],[342,400,95,34,397,478,242,109]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified405 : checkStepGo 405 2 batch405 = true := by decide +kernel

-- Odd indices 455 to 491.
private def batch455 : List Cert := [
  Cert.steps [Step.modP 457 1 4 [[343]] [], Step.modP 487 15 282 [[13,388,418,308,85,354]] [[451,87,331,185,312,199,77,363,451,174,245,10,286,26,244,429,254,209,408,89,21,449,143,148,8]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 461 1 4 [[346]] [], Step.modP 463 1 400 [] [[316,130,118]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 467 1 4 [[117]] [], Step.modP 479 6 60 [[137,434,290,436],[291,251,218,394],[122,297,205,271,290]] []],
  Cert.primeSkip,
  Cert.steps [Step.modP 479 9 122 [[321],[128,263,200,403,271,271,169,298]] [], Step.modP 499 11 434 [] [[261,293,226,489,170,413,361,225,277,259,69,436,6,439,293,188,100,287,51,91,9,111,406,487,227,136,281,472,335]]],
  Cert.steps [Step.modP 479 7 14 [[308,224,109,230,3,66,132]] [], Step.modP 487 7 362 [[113,162,106,175,124]] [[243,369,380,139,7,1,43,282,140,54]]],
  Cert.steps [Step.modP 479 5 276 [[210,274,14,206,126]] [], Step.modP 487 5 362 [[338,480]] [[221,143,78,7,176,326,127,410,178,117,171]]],
  Cert.steps [Step.modP 479 3 400 [[52],[269,70]] [], Step.modP 499 11 382 [] [[145,121,365,276,136,320,414,412,170,155,6,9,482,235,4,30,258,126,125,31,346,21,257]]],
  Cert.steps [Step.modP 479 1 4 [[120]] [], Step.modP 487 4 69 [[93,262]] [[17,360,176,6,291,30,367]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 487 5 194 [[40],[350,24,411,88]] [], Step.modP 491 5 121 [[355],[389]] [[224,284,76,208,47,365,381]], Step.modP 499 6 387 [[276,346,35],[248,256,261,281]] [[435,248,464,224,227,203,20,360,475,380]]],
  Cert.steps [Step.modP 487 3 400 [[45],[279],[287]] [], Step.modP 499 7 159 [] [[204,447,38,239,472,464,209,371,439,245,177,307,391,122,181]]],
  Cert.steps [Step.modP 487 1 4 [[122]] [], Step.modP 491 2 165 [[158]] [[397,182,174,462]], Step.modP 509 1 234 [] [[211,245,4,187,20,21,216,253,403,483,189,94,326,207,322,498,11,388,17,326,5,357,5]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 491 1 4 [[123]] [], Step.modP 503 6 234 [[458,98],[375,377,223]] [[420,471,410,252,301,105,109,350]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified455 : checkStepGo 455 2 batch455 = true := by decide +kernel

-- Odd indices 493 to 503.
private def batch493 : List Cert := [
  Cert.steps [Step.modP 499 5 131 [[373,288],[435,209,342]] [], Step.modP 557 31 297 [[117,504,153,272,384,480],[25,352,334,279,234,216,167,366]] [[537,437,286,104,547,389,33,375,308,264,118,494,238,44,17,171,62,11,256,183,452,198,59,291,271,16,285,390,540,8,56,339,350,394,493,156,347,218,350,141,360,358,430,407,314,115,203,3,7]]],
  Cert.steps [Step.modP 499 3 400 [[51],[385],[190]] [], Step.modP 521 12 130 [[265,169,184,227]] [[57,434,262,309,496,492,257,151,196,336,310,160,45,146,340,426,229,331,29,26,320]]],
  Cert.steps [Step.modP 499 1 4 [[125]] [], Step.modP 503 2 126 [] [[4,79,350,421,132]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 503 1 4 [[126]] [], Step.modP 523 10 89 [[321,411]] [[8,372,91,515,281,157,159,93,239,68,168,385,50,127,9,121,376,140,353]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified493 : checkStepGo 493 2 batch493 = true := by decide +kernel

-- Odd indices 505 to 523.
private def batch505 : List Cert := [
  Cert.steps [Step.modP 509 3 400 [[202],[373,182]] [], Step.modP 523 8 468 [[463],[14,470,268,101,288]] [[419,388,59,342,260,285,274,117,473,504,498]], Step.modP 541 1 243 [] [[171,420,489,97],[508,187,189,498,336,351,48,476,456,124,272,475],[32,413,11,484,219,466,500,295,445,136,462,210,175,472,116,77,83,531,140]]],
  Cert.steps [Step.modP 509 1 4 [[382]] [], Step.modP 541 16 367 [[342,381,240,406,127,538,127],[259,80,118,50,254,534,464,359]] [[47,204,403,391,201,182,383,232,3,381,274,95,105,512,74,455,417,192]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 521 9 276 [[500,276,492,110],[8,450,115,497,301]] [], Step.modP 541 14 172 [[293],[206,216,258,366,373,359,3,341,279,452,447,527]] [[316,386,326,58,473,429,244,260,365,136,180,116,52,524,479,337]]],
  Cert.steps [Step.modP 521 7 377 [[95,275],[486,382,520,64,128]] [], Step.modP 523 7 361 [[313,346,354,13],[272,289,243,137,138]] [], Step.modP 541 5 64 [[174,70,233]] [[327,90,473,539,419,253,281,25,165,14,368,295,341,145,440,307,362,139,210,33,50,318,493,355]]],
  Cert.steps [Step.modP 521 5 463 [[512,236,102,378,397]] [], Step.modP 523 5 141 [] [[319,408,92,76,444,73,143]]],
  Cert.steps [Step.modP 521 3 400 [[424],[184],[306]] [], Step.modP 541 11 540 [[34,53,300,480,398,144,504]] [[175,201,206,335,207,282,282,369,219,11,173,404,436,31,249,34]]],
  Cert.steps [Step.modP 521 1 4 [[391]] [], Step.modP 523 1 400 [] [[17,356,133]]],
  Cert.primeSkip,
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified505 : checkStepGo 505 2 batch505 = true := by decide +kernel

-- Odd indices 525 to 535.
private def batch525 : List Cert := [
  Cert.steps [Step.modP 569 43 69 [[33,529,205,174,254,276,85,90,182,562,254,67,153,175,520,456,131,347,418,276,556,130,65,564,458,263,151,389,229,564,85,56,70,456,340,165,364,497,285,82,327,262,320]] [], Step.modP 541 0 387 [] [[155],[397],[283],[243,354],[77,340],[313,83,135],[229,97,493,143,421]]],
  Cert.steps [Step.modP 541 13 477 [[113],[465,422,368],[363,300,263],[512,342,97,187,77,245]] [], Step.modP 547 13 100 [[105],[169],[527,129,486,34,528,3,531],[447,448,340,447,532,514,388,340,476,516]] [], Step.modP 571 21 117 [[394],[480,194,224]] [[498,84,83,271,84,131,84,33,7,80,220,555,455,113,149,268,114,280,9,504,455,96,13,64,403,428,458,112,474,561,228,177,157,217,34,450,279,178,558]], Step.modP 601 1 333 [] [[148,60,400],[438,92,280,501,177],[274,418,59,313,64,236,82],[30,233,220,58,498,316,157,89,378,189,288,357,325,98,392,325],[413,414,554,564,483,108,330,322,32,228,128,188,283,343,468,399,192,455,238],[183,111,174,422,334,293,375,510,279,65,258,105,470,509,107,231,260,39,257,222,95,390,561]]],
  Cert.steps [Step.modP 541 11 483 [[360,519],[354,532],[156,536,531,162,200,501,467]] [], Step.modP 557 12 263 [[446,388]] [[467,4,219,445,395,436,367,318,444,103,55,248,320,107,239,490,438,327,129,63,106,176,76,95,212]], Step.modP 571 2 361 [[305]] [[384,370,549,220,384,149,72,292,132],[497,13,216,172,273,356,425,100,259,360,282,550,326,36,431,321,141,62,185,296,319,296,31,289,214,475,541,509,338,545,126]]],
  Cert.steps [Step.modP 541 9 31 [[81],[535],[434,506],[298,307,19,216,386]] [], Step.modP 547 9 53 [[41,153],[126,403,435,174,300,15],[134,432,39,353,141,198,25]] [], Step.modP 563 15 127 [[267],[99,112,277]] [[136,36,91,356,513,401,475,276,261,166,158,355,153,386,317,18,244,201,446,521,123,154,160,473,530,70,400]]],
  Cert.steps [Step.modP 541 7 513 [[89],[281],[179,107],[416,487,482]] [], Step.modP 547 7 82 [[439],[241,496,413]] [[307,315,13,101,463,28,399,14,421]], Step.modP 563 12 271 [[4,379],[360,363,309,320,281,500],[26,369,144,181,541,15,465,358,375],[536,51,454,10,262,444,249,302,49,298,394,223]] [], Step.modP 569 15 411 [[526,236],[455,130],[98,292,359,31,30]] [[562,500,351,221,550,183,227,91,254,338,429,257,239,330,374,289,493,448,53,114,511,116,195,455,286,337]]],
  Cert.steps [Step.modP 541 5 207 [[179],[9],[306,497,224]] [], Step.modP 557 10 94 [[287],[36],[377,478,444,180,420]] [[144,238,123,526,489,172,285,211,379,502,480,431,61,342]], Step.modP 587 5 198 [[575,107]] [[316,317,267,204,388,517,268],[418,308,462,179,523,502,29,543,540,586,490,478,44,505,158,230,429,222,454],[179,387,93,258,243,301,570,228,404,501,372,284,520,350,197,556,541,61,15,469,105,78,555]], Step.modP 577 2 169 [[348]] [[231,353,405],[108,353,179,159],[385,165,190,72],[404,326,386,520],[440,26,276,99,0,427,66],[59,8,204,568,198,92,389,98,391],[216,272,556,398,547,521,494,450,46]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified525 : checkStepGo 525 2 batch525 = true := by decide +kernel

-- Odd indices 537 to 563.
private def batch537 : List Cert := [
  Cert.steps [Step.modP 541 3 400 [[362],[141,46]] [], Step.modP 563 12 147 [[202,73,165],[305,266,384],[502,13,127]] [[214,244,217,545,227,140,429,45,562,536,133,535,516,449,430,184]], Step.modP 557 3 256 [[514,250]] [[477,41,453,184],[160,531,76,248,551],[440,233,190,511,275,383,23,80]]],
  Cert.steps [Step.modP 541 1 4 [[406]] [], Step.modP 557 8 132 [[351,68,356,269,341,296]] [[182,343,122,250,407,538,554,126,229,537,194]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 547 3 400 [[160,66,139]] [], Step.modP 557 5 167 [[376,43],[361,17]] [[434,260,208,532,195,499,194,164,400]]],
  Cert.steps [Step.modP 547 1 4 [[137]] [], Step.modP 557 5 490 [[248]] [[160,252,295,492,23,467,348,160,267,200]], Step.modP 571 1 204 [] [[155,308,482,525,322],[373,92,148,519,97,302,373,139],[468,90,144,49,148,26,330,7,414,238,32,409]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 557 7 302 [[356],[3],[422,420,453,509,71]] [], Step.modP 569 8 18 [] [[411,562,505,239,113,262,252,317,5,361,26,431,107,90,501,490,483,536,517]]],
  Cert.steps [Step.modP 557 5 6 [[423],[336,442,414,1]] [], Step.modP 563 5 49 [[195]] [[387,61,34,203,8,548,415,488,456,539]], Step.modP 569 1 315 [] [[450,197,249,500],[33,277,205,563,224,130,384,220,360,53,532,409,568]]],
  Cert.steps [Step.modP 557 3 400 [[149,290,420]] [], Step.modP 563 3 268 [[64]] [[101,121,554,543,283,298,160,97]]],
  Cert.steps [Step.modP 557 1 4 [[418]] [], Step.modP 569 6 41 [[485,485,104]] [[550,546,164,314,502,176,94,325,419,365]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 563 3 400 [[525,158,143]] [], Step.modP 569 3 159 [] [[68,8,458,383,505,90,250,56,447]]],
  Cert.steps [Step.modP 563 1 4 [[141]] [], Step.modP 593 15 225 [[278,89,362,106,408],[575,102,326,492,507,43]] [[106,64,391,434,46,224,511,428,90,312,475,292,274,227,386,255,60,583,237,234]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified537 : checkStepGo 537 2 batch537 = true := by decide +kernel

-- Odd indices 565 to 593.
private def batch565 : List Cert := [
  Cert.steps [Step.modP 571 5 123 [[65,258,80,442,149]] [], Step.modP 569 0 400 [] [[28],[471,401]]],
  Cert.steps [Step.modP 569 1 4 [[427]] [], Step.modP 587 9 182 [[284,71,168,299,538,405,256,158]] [[532,564,445,145,19,25,440,157,356,212,79]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 577 3 400 [[20],[440],[552]] [], Step.modP 593 9 179 [[370],[526,329,118,208]] [[66,139,532,516,300,327,256,420,503,41,527,317,22,550]], Step.modP 587 1 346 [] [[39,87],[359,342,567,423,547],[402,272,363,538,285,142]]],
  Cert.steps [Step.modP 577 1 4 [[433]] [], Step.modP 599 11 71 [] [[135,512,160,520,201,307,304,480,78,385,427,32,6,192,308,426,180,413,106,39,529,50,282]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 587 7 469 [[145,109],[560,103,114,427,50]] [], Step.modP 593 7 136 [[325,456,74,253],[114,587,30,94],[578,282,379,498,140]] [], Step.modP 599 8 147 [[332],[306],[434]] [[283,377,292,285,175,385,264,576,461,577,549,281,61,476,151,366]]],
  Cert.steps [Step.modP 587 5 108 [[360],[301,112],[38,268]] [], Step.modP 593 5 309 [[524],[270,70]] [[167,67,183,560,269,531,128,474]], Step.modP 601 7 222 [[128,266],[3,352]] [[390,335,175,471,128,321,121,484,356,405,101,500,441,341,524]], Step.modP 599 2 83 [[425]] [[6,363,78,352,458,105],[180,372,493,410,456,372,271,517,32,291]]],
  Cert.steps [Step.modP 587 3 400 [[365],[403],[555]] [], Step.modP 593 4 36 [[260,467]] [[227,250,400,392,455,44,591]], Step.modP 599 2 384 [[154]] [[574,15,522],[490,468,492,555],[238,322,504,398,217,364,173]]],
  Cert.steps [Step.modP 587 1 4 [[147]] [], Step.modP 617 15 312 [[153,348],[391,4,295,116,571,152,58,536,291,573]] [[339,93,132,350,376,461,382,282,464,157,227,266,481,281,72,514,489,582,399]]],
  Cert.primeSkip,
  Cert.steps [Step.modP 593 3 400 [[72],[563,375]] [], Step.modP 599 4 18 [[62,358],[482,190]] [[60,287,304,461,221]], Step.modP 607 8 104 [[246],[325],[319,141]] [[281,270,363,98,323,30,267,605,49,338,380,166,119]], Step.modP 619 2 554 [] [[564,533,106,463,507,502,91,568,283,546,403,84,564,19],[285,463,614,493,319,530,5,588,542,539,201,165,401,184,346]]],
  Cert.steps [Step.modP 593 1 4 [[445]] [], Step.modP 599 3 487 [[204,31]] [[397,471,568,352,131]]],
  Cert.primeSkip
]

set_option maxHeartbeats 8000000 in
private lemma verified565 : checkStepGo 565 2 batch565 = true := by decide +kernel

-- Odd indices 595 to 595.
private def batch595 : List Cert := [
  Cert.steps [Step.modP 599 3 400 [[25],[36,127]] [], Step.modP 601 3 399 [[374]] [[287,324,163,83]], Step.modP 613 7 268 [[157],[185,56,117,199]] [[234,583,463,436,117,598,293,167,365,504,596,176]], Step.modP 691 1 500 [] [[123,647,497,401,282,120,689,143,625,9,203,357,451,104,235,491,61,431,673,310,317,63,500,69,508,49,678,37,125,631,256,71,249,152,412,413,353,544,49,689,414,63,613,235,413,184,484,297,231,193,51,451,289,484,600,619,441,601,352,145,357,416,247,270,317,550,39,25,544,174,486,103,441,480,139,625,414,448,670,263,188,132,500,617,608,500,483,508,592,283,448,563,42,651,356]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified595 : checkStepGo 595 2 batch595 = true := by decide +kernel

-- Odd indices 597 to 605.
private def batch597 : List Cert := [
  Cert.steps [Step.modP 599 1 4 [[150]] [], Step.modP 601 1 400 [] [[299,385,453]]],
  Cert.primeSkip,
  Cert.primeSkip,
  Cert.steps [Step.modP 607 3 400 [[48],[84,106]] [], Step.modP 613 4 469 [[361],[68,603,218,514],[542,414,409,218]] [], Step.modP 643 19 433 [[402,509,362],[44,625,547,572,137,330,629],[401,629,449,509,5,419,300,383]] [[122,545,626,255,75,362,431,141,268,596,554,486,19,401,74,551,48,234,611,225,453]]],
  Cert.steps [Step.modP 607 1 4 [[152]] [], Step.modP 619 6 246 [] [[541,34,141,435,42,484,482,107,182,505,472,602,197]]]
]

set_option maxHeartbeats 8000000 in
private lemma verified597 : checkStepGo 597 2 batch597 = true := by decide +kernel

end AperyOdd606

open AperyOdd606

theorem OMA.solution : OMA.R_oeis_a005259_R3_H1_R1_H2_R1.H1 := by
  intro n lo hi ho hcomp
  obtain ⟨k, hk⟩ := ho
  by_cases b305 : k < 177
  · have heq : n = 305 + (k - 152) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 305 batch305 verified305 (k - 152)
      (by simp only [batch305, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b355 : k < 202
  · have heq : n = 355 + (k - 177) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 355 batch355 verified355 (k - 177)
      (by simp only [batch355, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b405 : k < 227
  · have heq : n = 405 + (k - 202) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 405 batch405 verified405 (k - 202)
      (by simp only [batch405, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b455 : k < 246
  · have heq : n = 455 + (k - 227) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 455 batch455 verified455 (k - 227)
      (by simp only [batch455, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b493 : k < 252
  · have heq : n = 493 + (k - 246) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 493 batch493 verified493 (k - 246)
      (by simp only [batch493, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b505 : k < 262
  · have heq : n = 505 + (k - 252) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 505 batch505 verified505 (k - 252)
      (by simp only [batch505, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b525 : k < 268
  · have heq : n = 525 + (k - 262) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 525 batch525 verified525 (k - 262)
      (by simp only [batch525, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b537 : k < 282
  · have heq : n = 537 + (k - 268) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 537 batch537 verified537 (k - 268)
      (by simp only [batch537, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b565 : k < 297
  · have heq : n = 565 + (k - 282) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 565 batch565 verified565 (k - 282)
      (by simp only [batch565, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  by_cases b595 : k < 298
  · have heq : n = 595 + (k - 297) * 2 := by omega
    rw [heq] at hcomp ⊢
    exact checkStepGo_sound 2 595 batch595 verified595 (k - 297)
      (by simp only [batch595, List.length_cons, List.length_nil]; omega) (by omega) hcomp
  have heq : n = 597 + (k - 298) * 2 := by omega
  rw [heq] at hcomp ⊢
  exact checkStepGo_sound 2 597 batch597 verified597 (k - 298)
    (by simp only [batch597, List.length_cons, List.length_nil]; omega) (by omega) hcomp
