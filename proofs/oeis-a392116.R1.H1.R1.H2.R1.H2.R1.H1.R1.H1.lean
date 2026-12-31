import OMAReductions.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a392116.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: exact prime gaps of length 10*k for 251 <= k <= 400
-- Source: https://lefttosolve.com/r/27727#proofs/oeis-a392116.R1.H1.R1.H2.R1.H1.lean
-- Credit: @huurou, @king-p3nguin, @pankajarm
-- Uses Prime Gap List Project endpoints certified by Pocklington (p-1), Morrison (p+1),
-- combined (p-1)/(p+1), and cubic Brillhart-Lehmer-Selfridge certificates in a 1-based
-- binary tree, plus two-stage primorial gcd and base-256 Fermat base-2 compositeness
-- checks for all interior odd integers.

namespace OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

private def powModRec (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      ((((powModRec m a fuel (e / 16)) ^ 4 % m) ^ 4 % m) * a ^ (e % 16)) % m

private def powMod (m a e : ℕ) : ℕ :=
  powModRec m (a % m) 54 e

private lemma powModRec_zmod (m ℓ a : ℕ) (hℓ : ℓ ∣ m) :
    ∀ fuel e : ℕ, e < 16 ^ fuel →
      ((powModRec m a fuel e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e := by
  have hmod : ∀ x : ℕ, ((x % m : ℕ) : ZMod ℓ) = (x : ZMod ℓ) := by
    intro x
    obtain ⟨t, rfl⟩ := hℓ
    have heq : x = (x % (ℓ * t)) + ℓ * (t * (x / (ℓ * t))) := by
      have h := (Nat.mod_add_div x (ℓ * t)).symm
      linarith
    conv_rhs => rw [heq]
    push_cast
    simp
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [powModRec, hmod]
  | succ fuel ih =>
    intro e he
    by_cases he0 : e = 0
    · subst he0
      simp [powModRec, hmod]
    · simp only [powModRec, he0, ↓reduceIte]
      have hdiv : e / 16 < 16 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 16)]
        simpa [pow_succ] using he
      rw [hmod, Nat.cast_mul, hmod, Nat.cast_pow, hmod, Nat.cast_pow, ih (e / 16) hdiv, Nat.cast_pow]
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega

private lemma powMod_zmod (m ℓ a e : ℕ) (hℓ : ℓ ∣ m) (he : e < 2 ^ 216) :
    ((powMod m a e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e := by
  unfold powMod
  have hmod : ((a % m : ℕ) : ZMod ℓ) = (a : ZMod ℓ) := by
    obtain ⟨t, rfl⟩ := hℓ
    have heq : a = (a % (ℓ * t)) + ℓ * (t * (a / (ℓ * t))) := by
      have h := (Nat.mod_add_div a (ℓ * t)).symm
      linarith
    conv_rhs => rw [heq]
    push_cast
    simp
  have he16 : e < 16 ^ 54 := by
    have hpow : (16 : ℕ) ^ 54 = 2 ^ 216 := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
    omega
  rw [powModRec_zmod m ℓ (a % m) hℓ 54 e he16, hmod]

private def pow2ModRec (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      ((((((pow2ModRec m fuel (e / 256)) ^ 4 % m) ^ 4 % m) ^ 4 % m) ^ 4 % m) * 2 ^ (e % 256)) % m

private def pow2Mod (m e : ℕ) : ℕ :=
  pow2ModRec m 27 e

private lemma pow2ModRec_zmod (m ℓ : ℕ) (hℓ : ℓ ∣ m) :
    ∀ fuel e : ℕ, e < 256 ^ fuel →
      ((pow2ModRec m fuel e : ℕ) : ZMod ℓ) = (2 : ZMod ℓ) ^ e := by
  have hmod : ∀ x : ℕ, ((x % m : ℕ) : ZMod ℓ) = (x : ZMod ℓ) := by
    intro x
    obtain ⟨t, rfl⟩ := hℓ
    have heq : x = (x % (ℓ * t)) + ℓ * (t * (x / (ℓ * t))) := by
      have h := (Nat.mod_add_div x (ℓ * t)).symm
      linarith
    conv_rhs => rw [heq]
    push_cast
    simp
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [pow2ModRec, hmod]
  | succ fuel ih =>
    intro e he
    by_cases he0 : e = 0
    · subst he0
      simp [pow2ModRec, hmod]
    · simp only [pow2ModRec, he0, ↓reduceIte]
      have hdiv : e / 256 < 256 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
        simpa [pow_succ] using he
      rw [hmod, Nat.cast_mul, hmod, Nat.cast_pow, hmod, Nat.cast_pow, hmod, Nat.cast_pow,
        hmod, Nat.cast_pow, ih (e / 256) hdiv, Nat.cast_pow]
      simp only [Nat.cast_ofNat]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      omega

private lemma pow2Mod_zmod (m ℓ e : ℕ) (hℓ : ℓ ∣ m) (he : e < 2 ^ 216) :
    ((pow2Mod m e : ℕ) : ZMod ℓ) = (2 : ZMod ℓ) ^ e := by
  unfold pow2Mod
  have he256 : e < 256 ^ 27 := by
    have hpow : (256 : ℕ) ^ 27 = 2 ^ 216 := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]
    omega
  exact pow2ModRec_zmod m ℓ hℓ 27 e he256

private lemma pow2Mod_lt (m e : ℕ) (hm : 0 < m) : pow2Mod m e < m := by
  have h : ∀ fuel e, pow2ModRec m fuel e < m := by
    intro fuel e
    cases fuel with
    | zero => exact Nat.mod_lt _ hm
    | succ fuel =>
      rw [pow2ModRec]
      by_cases he : e = 0
      · rw [if_pos he]; exact Nat.mod_lt _ hm
      · rw [if_neg he]; exact Nat.mod_lt _ hm
  exact h 27 e

private structure Quad (ℓ D : ℕ) where
  re : ZMod ℓ
  im : ZMod ℓ
  deriving DecidableEq

private lemma Quad.ext {ℓ D : ℕ} {x y : Quad ℓ D} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private instance (ℓ D : ℕ) : Zero (Quad ℓ D) := ⟨⟨0, 0⟩⟩
private instance (ℓ D : ℕ) : One (Quad ℓ D) := ⟨⟨1, 0⟩⟩
private instance (ℓ D : ℕ) : Add (Quad ℓ D) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance (ℓ D : ℕ) : Neg (Quad ℓ D) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance (ℓ D : ℕ) : Mul (Quad ℓ D) :=
  ⟨fun x y => ⟨x.re * y.re + (D : ZMod ℓ) * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance (ℓ D : ℕ) : NatCast (Quad ℓ D) := ⟨fun n => ⟨n, 0⟩⟩
private instance (ℓ D : ℕ) : IntCast (Quad ℓ D) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] private lemma Quad.zero_re {ℓ D : ℕ} : (0 : Quad ℓ D).re = 0 := rfl
@[simp] private lemma Quad.zero_im {ℓ D : ℕ} : (0 : Quad ℓ D).im = 0 := rfl
@[simp] private lemma Quad.one_re {ℓ D : ℕ} : (1 : Quad ℓ D).re = 1 := rfl
@[simp] private lemma Quad.one_im {ℓ D : ℕ} : (1 : Quad ℓ D).im = 0 := rfl
@[simp] private lemma Quad.add_re {ℓ D : ℕ} (x y : Quad ℓ D) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma Quad.add_im {ℓ D : ℕ} (x y : Quad ℓ D) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma Quad.neg_re {ℓ D : ℕ} (x : Quad ℓ D) : (-x).re = -x.re := rfl
@[simp] private lemma Quad.neg_im {ℓ D : ℕ} (x : Quad ℓ D) : (-x).im = -x.im := rfl
@[simp] private lemma Quad.mul_re {ℓ D : ℕ} (x y : Quad ℓ D) :
    (x * y).re = x.re * y.re + (D : ZMod ℓ) * x.im * y.im := rfl
@[simp] private lemma Quad.mul_im {ℓ D : ℕ} (x y : Quad ℓ D) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] private lemma Quad.natCast_re {ℓ D : ℕ} (n : ℕ) : (n : Quad ℓ D).re = n := rfl
@[simp] private lemma Quad.natCast_im {ℓ D : ℕ} (n : ℕ) : (n : Quad ℓ D).im = 0 := rfl
@[simp] private lemma Quad.intCast_re {ℓ D : ℕ} (n : ℤ) : (n : Quad ℓ D).re = n := rfl
@[simp] private lemma Quad.intCast_im {ℓ D : ℕ} (n : ℤ) : (n : Quad ℓ D).im = 0 := rfl

private instance (ℓ D : ℕ) : CommRing (Quad ℓ D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Quad.ext (by simp [add_assoc]) (by simp [add_assoc])
  zero_add a := Quad.ext (by simp) (by simp)
  add_zero a := Quad.ext (by simp) (by simp)
  add_comm a b := Quad.ext (by simp [add_comm]) (by simp [add_comm])
  neg_add_cancel a := Quad.ext (by simp) (by simp)
  mul_assoc a b c := Quad.ext (by simp; ring) (by simp; ring)
  one_mul a := Quad.ext (by simp) (by simp)
  mul_one a := Quad.ext (by simp) (by simp)
  mul_comm a b := Quad.ext (by simp; ring) (by simp; ring)
  left_distrib a b c := Quad.ext (by simp; ring) (by simp; ring)
  right_distrib a b c := Quad.ext (by simp; ring) (by simp; ring)
  zero_mul a := Quad.ext (by simp) (by simp)
  mul_zero a := Quad.ext (by simp) (by simp)
  natCast_zero := Quad.ext (by simp) (by simp)
  natCast_succ n := Quad.ext (by simp) (by simp)
  intCast_ofNat n := Quad.ext (by simp) (by simp)
  intCast_negSucc n := Quad.ext (by simp [Int.cast_negSucc]) (by simp)

private lemma charP_quad (ℓ D : ℕ) [NeZero ℓ] : CharP (Quad ℓ D) ℓ := by
  constructor
  intro n
  constructor
  · intro h
    have hre : (n : ZMod ℓ) = 0 := congrArg Quad.re h
    exact (ZMod.natCast_eq_zero_iff n ℓ).mp hre
  · intro h
    apply Quad.ext
    · exact (ZMod.natCast_eq_zero_iff n ℓ).mpr h
    · rfl

private def qMul (m D : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * (x.2 * y.2 % m)) % m, (x.1 * y.2 + x.2 * y.1) % m)

private def qSq (m D : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 ^ 2 + D * (x.2 ^ 2 % m)) % m, (2 * x.1 * x.2) % m)

private def qPowRec (m D a b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1 % m, 0)
  | fuel + 1, e =>
    if e = 0 then (1 % m, 0)
    else if e % 2 = 0 then qSq m D (qPowRec m D a b fuel (e / 2))
    else qMul m D (qSq m D (qPowRec m D a b fuel (e / 2))) (a, b)

private def qPow (m D a b e : ℕ) : ℕ × ℕ :=
  qPowRec m D (a % m) (b % m) 216 e

private def toQuad (ℓ D : ℕ) (x : ℕ × ℕ) : Quad ℓ D :=
  ⟨(x.1 : ZMod ℓ), (x.2 : ZMod ℓ)⟩

private lemma qMul_toQuad (m ℓ D : ℕ) (hℓ : ℓ ∣ m) (x y : ℕ × ℕ) :
    toQuad ℓ D (qMul m D x y) = toQuad ℓ D x * toQuad ℓ D y := by
  have hmod : ∀ u : ℕ, ((u % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u
    obtain ⟨t, rfl⟩ := hℓ
    have heq : u = (u % (ℓ * t)) + ℓ * (t * (u / (ℓ * t))) := by
      have h := (Nat.mod_add_div u (ℓ * t)).symm; linarith
    conv_rhs => rw [heq]
    push_cast; simp
  apply Quad.ext
  · simp only [toQuad, qMul, Quad.mul_re]
    rw [hmod]; push_cast; rw [hmod]; push_cast; ring
  · simp only [toQuad, qMul, Quad.mul_im]
    rw [hmod]; push_cast; ring

private lemma qSq_toQuad (m ℓ D : ℕ) (hℓ : ℓ ∣ m) (x : ℕ × ℕ) :
    toQuad ℓ D (qSq m D x) = toQuad ℓ D x * toQuad ℓ D x := by
  have hmod : ∀ u : ℕ, ((u % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u
    obtain ⟨t, rfl⟩ := hℓ
    have heq : u = (u % (ℓ * t)) + ℓ * (t * (u / (ℓ * t))) := by
      have h := (Nat.mod_add_div u (ℓ * t)).symm; linarith
    conv_rhs => rw [heq]
    push_cast; simp
  apply Quad.ext
  · simp only [toQuad, qSq, Quad.mul_re]
    rw [hmod]; push_cast; rw [hmod]; push_cast; ring
  · simp only [toQuad, qSq, Quad.mul_im]
    rw [hmod]; push_cast; ring

private lemma qPowRec_toQuad (m ℓ D a b : ℕ) (hℓ : ℓ ∣ m) :
    ∀ fuel e, e < 2 ^ fuel →
      toQuad ℓ D (qPowRec m D a b fuel e) = (⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ e := by
  have hmod : ∀ u : ℕ, ((u % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u
    obtain ⟨t, rfl⟩ := hℓ
    have heq : u = (u % (ℓ * t)) + ℓ * (t * (u / (ℓ * t))) := by
      have h := (Nat.mod_add_div u (ℓ * t)).symm; linarith
    conv_rhs => rw [heq]
    push_cast; simp
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    apply Quad.ext <;> simp [qPowRec, toQuad, hmod]
  | succ fuel ih =>
    intro e he
    by_cases he0 : e = 0
    · subst he0
      apply Quad.ext <;> simp [qPowRec, toQuad, hmod]
    · have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using he
      by_cases hev : e % 2 = 0
      · simp only [qPowRec, he0, hev, ↓reduceIte]
        rw [qSq_toQuad m ℓ D hℓ, ih (e / 2) hdiv]
        have heq : e = (e / 2) * 2 := by omega
        conv_rhs => rw [heq, pow_mul, pow_two]
      · simp only [qPowRec, he0, hev, ↓reduceIte]
        rw [qMul_toQuad m ℓ D hℓ, qSq_toQuad m ℓ D hℓ, ih (e / 2) hdiv]
        have heq : e = (e / 2) * 2 + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
        rfl

private lemma qPow_toQuad (m ℓ D a b e : ℕ) (hℓ : ℓ ∣ m) (he : e < 2 ^ 216) :
    toQuad ℓ D (qPow m D a b e) = (⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ e := by
  unfold qPow
  have hmod : ∀ u : ℕ, ((u % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u
    obtain ⟨t, rfl⟩ := hℓ
    have heq : u = (u % (ℓ * t)) + ℓ * (t * (u / (ℓ * t))) := by
      have h := (Nat.mod_add_div u (ℓ * t)).symm; linarith
    conv_rhs => rw [heq]
    push_cast; simp
  rw [qPowRec_toQuad m ℓ D (a % m) (b % m) hℓ 216 e he, hmod a, hmod b]

private lemma quad_order_bound {ℓ D : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (hD : Nat.Coprime D ℓ) (α : Quad ℓ D) (hnorm : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1) :
    α ^ (ℓ - 1) = 1 ∨ α ^ (ℓ + 1) = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : CharP (Quad ℓ D) ℓ := charP_quad ℓ D
  have hsplit : α = ⟨α.re, 0⟩ + ⟨0, α.im⟩ := Quad.ext (by simp) (by simp)
  have hpow : α ^ ℓ = ⟨α.re, 0⟩ ^ ℓ + ⟨0, α.im⟩ ^ ℓ := by
    conv_lhs => rw [hsplit]
    exact add_pow_char _ _ ℓ
  have hre_pow : (⟨α.re, 0⟩ : Quad ℓ D) ^ ℓ = ⟨α.re, 0⟩ := by
    have hgen : ∀ k : ℕ, (⟨α.re, 0⟩ : Quad ℓ D) ^ k = ⟨α.re ^ k, 0⟩ := by
      intro k; induction k with
      | zero => exact Quad.ext (by simp) (by simp)
      | succ k ih =>
        rw [pow_succ, ih]; apply Quad.ext <;> [simp [pow_succ]; simp]
    rw [hgen ℓ, ZMod.pow_card]
  have him_pow : (⟨0, α.im⟩ : Quad ℓ D) ^ ℓ = ⟨0, α.im * (D : ZMod ℓ) ^ ((ℓ - 1) / 2)⟩ := by
    have hsq : (⟨0, α.im⟩ : Quad ℓ D) ^ 2 = ⟨(D : ZMod ℓ) * α.im ^ 2, 0⟩ := by
      rw [pow_two]; apply Quad.ext
      · simp [pow_two]; ring
      · simp
    have hgen : ∀ k : ℕ, (⟨(D : ZMod ℓ) * α.im ^ 2, 0⟩ : Quad ℓ D) ^ k =
        ⟨((D : ZMod ℓ) * α.im ^ 2) ^ k, 0⟩ := by
      intro k; induction k with
      | zero => exact Quad.ext (by simp) (by simp)
      | succ k ih =>
        rw [pow_succ, ih]; apply Quad.ext <;> [simp [pow_succ]; simp]
    have heq : ℓ = 2 * ((ℓ - 1) / 2) + 1 := by omega
    have hpow' : (⟨0, α.im⟩ : Quad ℓ D) ^ ℓ = (⟨0, α.im⟩ : Quad ℓ D) ^ (2 * ((ℓ - 1) / 2) + 1) :=
      congrArg (fun n => (⟨0, α.im⟩ : Quad ℓ D) ^ n) heq
    rw [hpow', pow_succ, pow_mul, hsq, hgen]
    apply Quad.ext
    · simp
    · simp only [Quad.mul_im, mul_pow, ← pow_mul, mul_zero, add_zero]
      rw [mul_assoc, ← pow_succ, ← heq, ZMod.pow_card, mul_comm]
  have hDne : (D : ZMod ℓ) ≠ 0 := by
    intro h0
    have hd : ℓ ∣ D := (ZMod.natCast_eq_zero_iff D ℓ).mp h0
    have : ℓ ∣ 1 := by
      rw [← hD.gcd_eq_one]
      exact Nat.dvd_gcd hd (dvd_refl ℓ)
    exact hℓ.not_dvd_one this
  have hDsq : ((D : ZMod ℓ) ^ ((ℓ - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (ℓ - 1) / 2 * 2 = ℓ - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hDne
  have hconj : α * ⟨α.re, -α.im⟩ = 1 := by
    apply Quad.ext
    · change α.re * α.re + (D : ZMod ℓ) * α.im * (-α.im) = 1
      rw [← hnorm]; ring
    · change α.re * (-α.im) + α.im * α.re = 0
      ring
  have hαℓ : α ^ ℓ = ⟨α.re, α.im * (D : ZMod ℓ) ^ ((ℓ - 1) / 2)⟩ := by
    rw [hpow, hre_pow, him_pow]
    apply Quad.ext <;> simp
  rcases sq_eq_one_iff.mp hDsq with h1 | hm1
  · left
    rw [h1, mul_one] at hαℓ
    have hmul := congrArg (· * ⟨α.re, -α.im⟩) hαℓ
    have h1' : α ^ ℓ = α ^ (ℓ - 1) * α := by
      rw [← pow_succ, Nat.sub_add_cancel hℓ.pos]
    rw [h1', mul_assoc, hconj, mul_one] at hmul
    simpa [hconj] using hmul
  · right
    rw [hm1, mul_neg_one] at hαℓ
    rw [pow_succ, hαℓ]
    rw [mul_comm]
    exact hconj

private def facProd : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (q, _, e) :: rest => q ^ e * facProd rest

private lemma dvd_facProd_mem (q : ℕ) (hq : q.Prime) :
    ∀ fac : List (ℕ × ℕ × ℕ), (∀ x ∈ fac, x.1.Prime) → q ∣ facProd fac →
      ∃ j e, (q, j, e) ∈ fac := by
  intro fac
  induction fac with
  | nil =>
    intro _ hd
    simp only [facProd, Nat.dvd_one] at hd
    exact (hq.ne_one hd).elim
  | cons x rest ih =>
    rcases x with ⟨r, j, e⟩
    intro hall hd
    simp only [facProd] at hd
    rcases hq.dvd_mul.mp hd with hpow | hrest
    · have hrp : r.Prime := hall (r, j, e) List.mem_cons_self
      have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hpow)
      subst hqr
      exact ⟨j, e, List.mem_cons_self⟩
    · obtain ⟨j', e', hmem⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hrest
      exact ⟨j', e', List.mem_cons_of_mem _ hmem⟩

private lemma factor_dvd_order {M : Type*} [Monoid M] (α : M) (N F : ℕ)
    (hN : 0 < N) (hF : 0 < F) (hFN : F ∣ N)
    (hpow : α ^ N = 1)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ F → α ^ (N / q) ≠ 1) :
    F ∣ orderOf α := by
  have hdN : orderOf α ∣ N := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hdpos : 0 < orderOf α := Nat.pos_of_dvd_of_pos hdN hN
  rw [← Nat.factorization_le_iff_dvd hF.ne' hdpos.ne']
  intro q
  by_cases hqF : q ∣ F
  · by_cases hqp : q.Prime
    · have hqN : q ∣ N := hqF.trans hFN
      have hle : F.factorization q ≤ N.factorization q :=
        (Nat.factorization_le_iff_dvd hF.ne' hN.ne').mpr hFN q
      have hge : N.factorization q ≤ (orderOf α).factorization q := by
        by_contra! hlt
        have hd_dvd : orderOf α ∣ N / q := by
          rw [← Nat.factorization_le_iff_dvd hdpos.ne' (Nat.div_pos (Nat.le_of_dvd hN hqN) hqp.pos).ne']
          intro r
          rw [Nat.factorization_div hqN]
          simp only [Finsupp.tsub_apply, hqp.factorization, Finsupp.single_apply]
          by_cases hr : r = q
          · subst hr; simp; omega
          · simp [Ne.symm hr]; exact (Nat.factorization_le_iff_dvd hdpos.ne' hN.ne').mpr hdN r
        exact hdiv q hqp hqF (orderOf_dvd_iff_pow_eq_one.mp hd_dvd)
      exact hle.trans hge
    · rw [Nat.factorization_eq_zero_of_not_prime F hqp]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_dvd hqF]
    exact Nat.zero_le _

private lemma pocklington_dvd_sub_one (p a : ℕ) (fac : List (ℕ × ℕ × ℕ)) (ℓ : ℕ)
    (hp3 : 3 ≤ p) (hplt : p + 1 < 2 ^ 216)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p - 1) % facProd fac = 0)
    (hFpos : 0 < facProd fac)
    (hpow : powMod p a (p - 1) = 1)
    (hcop : ∀ x ∈ fac, Nat.gcd ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1)
    (hℓp : ℓ.Prime) (hℓd : ℓ ∣ p) :
    facProd fac ∣ ℓ - 1 := by
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have ha1 : (a : ZMod ℓ) ^ (p - 1) = 1 := by
    rw [← powMod_zmod p ℓ a (p - 1) hℓd (by omega), hpow]; simp
  have hane : (a : ZMod ℓ) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at ha1
    exact zero_ne_one ha1
  have haℓ : (a : ZMod ℓ) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hane
  have hFd : facProd fac ∣ orderOf (a : ZMod ℓ) := by
    apply factor_dvd_order (a : ZMod ℓ) (p - 1) (facProd fac) (by omega) hFpos
      (Nat.dvd_of_mod_eq_zero hFdvd) ha1
    intro q hqp hqF heq
    obtain ⟨j, e, hmem⟩ := dvd_facProd_mem q hqp fac hall hqF
    have hcop' : Nat.Coprime ((powMod p a ((p - 1) / q) + p - 1) % p) p :=
      Nat.coprime_iff_gcd_eq_one.mpr (hcop (q, j, e) hmem)
    have hpm : ((powMod p a ((p - 1) / q) : ℕ) : ZMod ℓ) = 1 := by
      rw [powMod_zmod p ℓ a ((p - 1) / q) hℓd (by have := Nat.div_le_self (p - 1) q; omega)]
      exact heq
    have h0 : (((powMod p a ((p - 1) / q) + p - 1) % p : ℕ) : ZMod ℓ) = 0 := by
      have hmod : ∀ u : ℕ, ((u % p : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
        intro u; obtain ⟨t, ht⟩ := hℓd
        have heq' : u = (u % p) + ℓ * (t * (u / p)) := by
          calc u = u % p + p * (u / p) := (Nat.mod_add_div u p).symm
            _ = u % p + (ℓ * t) * (u / p) := by rw [ht]
            _ = u % p + ℓ * (t * (u / p)) := by ring
        conv_rhs => rw [heq']
        push_cast; simp
      rw [hmod]
      have hge1 : 1 ≤ powMod p a ((p - 1) / q) + p := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, hpm, (ZMod.natCast_eq_zero_iff p ℓ).mpr hℓd]
      ring
    have hℓdvd : ℓ ∣ (powMod p a ((p - 1) / q) + p - 1) % p :=
      (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
    have : ℓ ∣ 1 := by
      rw [← hcop'.gcd_eq_one]
      exact Nat.dvd_gcd hℓdvd hℓd
    exact hℓp.not_dvd_one this
  exact hFd.trans (orderOf_dvd_iff_pow_eq_one.mpr haℓ)

private lemma morrison_dvd_pm_one (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ)) (ℓ : ℕ)
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1) (hplt : p + 1 < 2 ^ 216)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p + 1) % facProd fac = 0)
    (hFpos : 0 < facProd fac)
    (hDcop : Nat.gcd D p = 1)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p)
    (hpow : qPow p D a b (p + 1) = (1, 0))
    (hcop : ∀ x ∈ fac,
      let xy := qPow p D a b ((p + 1) / x.1)
      Nat.gcd ((xy.1 + p - 1) % p) p = 1 ∨ Nat.gcd xy.2 p = 1)
    (hℓp : ℓ.Prime) (hℓd : ℓ ∣ p) :
    facProd fac ∣ ℓ - 1 ∨ facProd fac ∣ ℓ + 1 := by
  have hℓodd : ℓ % 2 = 1 := by
    by_contra he
    have h2ℓ : 2 ∣ ℓ := Nat.dvd_of_mod_eq_zero (by omega)
    have h2p : 2 ∣ p := h2ℓ.trans hℓd
    omega
  have hDℓ : Nat.Coprime D ℓ :=
    Nat.Coprime.coprime_dvd_right hℓd (Nat.coprime_iff_gcd_eq_one.mpr hDcop)
  let α : Quad ℓ D := ⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩
  have hmod : ∀ u : ℕ, ((u % p : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u; obtain ⟨t, ht⟩ := hℓd
    have heq' : u = (u % p) + ℓ * (t * (u / p)) := by
      calc u = u % p + p * (u / p) := (Nat.mod_add_div u p).symm
        _ = u % p + (ℓ * t) * (u / p) := by rw [ht]
        _ = u % p + ℓ * (t * (u / p)) := by ring
    conv_rhs => rw [heq']
    push_cast; simp
  have hnorm' : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1 := by
    have h := congrArg (fun u : ℕ => (u : ZMod ℓ)) hnorm
    rw [hmod, hmod] at h
    push_cast at h
    rw [hmod] at h
    push_cast at h
    change (a : ZMod ℓ) ^ 2 - (D : ZMod ℓ) * (b : ZMod ℓ) ^ 2 = 1
    linear_combination h
  have hα1 : α ^ (p + 1) = 1 := by
    have h := qPow_toQuad p ℓ D a b (p + 1) hℓd hplt
    rw [hpow] at h
    rw [← h]
    exact Quad.ext (by simp [toQuad]) (by simp [toQuad])
  have hFd : facProd fac ∣ orderOf α := by
    apply factor_dvd_order α (p + 1) (facProd fac) (by omega) hFpos
      (Nat.dvd_of_mod_eq_zero hFdvd) hα1
    intro q hqp hqF heq
    obtain ⟨j, e, hmem⟩ := dvd_facProd_mem q hqp fac hall hqF
    have hlt' : (p + 1) / q < 2 ^ 216 := (Nat.div_le_self _ _).trans_lt hplt
    have hqp' := qPow_toQuad p ℓ D a b ((p + 1) / q) hℓd hlt'
    change toQuad ℓ D (qPow p D a b ((p + 1) / q)) = α ^ ((p + 1) / q) at hqp'
    rw [heq] at hqp'
    have hre1 : ((qPow p D a b ((p + 1) / q)).1 : ZMod ℓ) = 1 := congrArg Quad.re hqp'
    have him0 : ((qPow p D a b ((p + 1) / q)).2 : ZMod ℓ) = 0 := congrArg Quad.im hqp'
    rcases hcop (q, j, e) hmem with hc1 | hc2
    · have hcop' := Nat.coprime_iff_gcd_eq_one.mpr hc1
      have h0 : ((((qPow p D a b ((p + 1) / q)).1 + p - 1) % p : ℕ) : ZMod ℓ) = 0 := by
        rw [hmod, Nat.cast_sub (by omega), Nat.cast_add, hre1, (ZMod.natCast_eq_zero_iff p ℓ).mpr hℓd]
        ring
      have hℓdvd : ℓ ∣ ((qPow p D a b ((p + 1) / q)).1 + p - 1) % p :=
        (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
      have : ℓ ∣ 1 := by rw [← hcop'.gcd_eq_one]; exact Nat.dvd_gcd hℓdvd hℓd
      exact hℓp.not_dvd_one this
    · have hcop' := Nat.coprime_iff_gcd_eq_one.mpr hc2
      have hℓdvd : ℓ ∣ (qPow p D a b ((p + 1) / q)).2 := (ZMod.natCast_eq_zero_iff _ ℓ).mp him0
      have : ℓ ∣ 1 := by rw [← hcop'.gcd_eq_one]; exact Nat.dvd_gcd hℓdvd hℓd
      exact hℓp.not_dvd_one this
  rcases quad_order_bound hℓp hℓodd hDℓ α hnorm' with hm | hp'
  · left; exact hFd.trans (orderOf_dvd_iff_pow_eq_one.mpr hm)
  · right; exact hFd.trans (orderOf_dvd_iff_pow_eq_one.mpr hp')

private lemma pocklington_prime (p a : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hplt : p + 1 < 2 ^ 216)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p - 1) % facProd fac = 0)
    (hFsq : p < facProd fac * facProd fac)
    (hpow : powMod p a (p - 1) = 1)
    (hcop : ∀ x ∈ fac, Nat.gcd ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1) :
    p.Prime := by
  by_contra hnp
  have hFpos : 0 < facProd fac := by
    by_contra! h0
    have h0' : facProd fac = 0 := by omega
    rw [h0'] at hFsq
    norm_num at hFsq
  let ℓ := p.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓd : ℓ ∣ p := Nat.minFac_dvd p
  have hℓsq : ℓ * ℓ ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hFd := pocklington_dvd_sub_one p a fac ℓ hp3 hplt hall hFdvd hFpos hpow hcop hℓp hℓd
  have hF_le : facProd fac ≤ ℓ - 1 := Nat.le_of_dvd (by have := hℓp.two_le; omega) hFd
  have : facProd fac * facProd fac ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma morrison_prime (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1) (hplt : p + 1 < 2 ^ 216)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p + 1) % facProd fac = 0)
    (hFsq : p < (facProd fac - 1) * (facProd fac - 1))
    (hDcop : Nat.gcd D p = 1)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p)
    (hpow : qPow p D a b (p + 1) = (1, 0))
    (hcop : ∀ x ∈ fac,
      let xy := qPow p D a b ((p + 1) / x.1)
      Nat.gcd ((xy.1 + p - 1) % p) p = 1 ∨ Nat.gcd xy.2 p = 1) :
    p.Prime := by
  by_contra hnp
  have hFpos : 0 < facProd fac := by
    by_contra! h0
    have h0' : facProd fac = 0 := by omega
    rw [h0'] at hFsq
    norm_num at hFsq
  let ℓ := p.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓd : ℓ ∣ p := Nat.minFac_dvd p
  have hℓsq : ℓ * ℓ ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hFd := morrison_dvd_pm_one p D a b fac ℓ hp3 hodd hplt hall hFdvd hFpos hDcop hnorm hpow hcop hℓp hℓd
  have hF_le : facProd fac ≤ ℓ + 1 := by
    rcases hFd with hm | hp'
    · exact (Nat.le_of_dvd (by have := hℓp.two_le; omega) hm).trans (by omega)
    · exact Nat.le_of_dvd (by omega) hp'
  have : (facProd fac - 1) * (facProd fac - 1) ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma comb_prime (p a D u v : ℕ) (fac1 fac2 : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1) (hplt : p + 1 < 2 ^ 216)
    (hall1 : ∀ x ∈ fac1, x.1.Prime) (hall2 : ∀ x ∈ fac2, x.1.Prime)
    (hF1dvd : (p - 1) % facProd fac1 = 0)
    (hF2dvd : (p + 1) % facProd fac2 = 0)
    (hF2odd : facProd fac2 % 2 = 1)
    (hLsq : p < (facProd fac1 * facProd fac2) * (facProd fac1 * facProd fac2))
    (hpow1 : powMod p a (p - 1) = 1)
    (hcop1 : ∀ x ∈ fac1, Nat.gcd ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1)
    (hDcop : Nat.gcd D p = 1)
    (hnorm : (u * u) % p = (1 + D * (v * v % p)) % p)
    (hpow2 : qPow p D u v (p + 1) = (1, 0))
    (hcop2 : ∀ x ∈ fac2,
      let xy := qPow p D u v ((p + 1) / x.1)
      Nat.gcd ((xy.1 + p - 1) % p) p = 1 ∨ Nat.gcd xy.2 p = 1)
    (hs : let L := facProd fac1 * facProd fac2; let s := p % L; s < 2 ∨ s = p ∨ p % s ≠ 0) :
    p.Prime := by
  set F1 := facProd fac1
  set F2 := facProd fac2
  have hF1pos : 0 < F1 := by
    by_contra! h0
    have h0' : F1 = 0 := by omega
    rw [h0'] at hLsq
    norm_num at hLsq
  have hF2pos : 0 < F2 := by omega
  have hCop : Nat.Coprime F1 F2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd F1 F2
    have hg1 : g ∣ p - 1 := (Nat.gcd_dvd_left F1 F2).trans (Nat.dvd_of_mod_eq_zero hF1dvd)
    have hg2 : g ∣ p + 1 := (Nat.gcd_dvd_right F1 F2).trans (Nat.dvd_of_mod_eq_zero hF2dvd)
    have hg_sub : g ∣ 2 := (Nat.dvd_add_right hg1).mp (by simpa [show p - 1 + 2 = p + 1 by omega] using hg2)
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_sub (by decide)
    have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hg_sub
    have hg_ne2 : g ≠ 2 := by
      intro h2
      have h2f : 2 ∣ F2 := h2 ▸ Nat.gcd_dvd_right F1 F2
      have := Nat.mod_eq_zero_of_dvd h2f
      omega
    omega
  by_contra hnp
  let ℓ := p.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓd : ℓ ∣ p := Nat.minFac_dvd p
  have hℓsq : ℓ * ℓ ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hℓle : ℓ ≤ p := Nat.le_of_dvd (by omega) hℓd
  have hℓlt : ℓ < F1 * F2 := by
    by_contra! hge
    have : (F1 * F2) * (F1 * F2) ≤ ℓ * ℓ := Nat.mul_le_mul hge hge
    omega
  have h1 : F1 ∣ ℓ - 1 := pocklington_dvd_sub_one p a fac1 ℓ hp3 hplt hall1 hF1dvd hF1pos hpow1 hcop1 hℓp hℓd
  have h2 : F2 ∣ ℓ - 1 ∨ F2 ∣ ℓ + 1 := morrison_dvd_pm_one p D u v fac2 ℓ hp3 hodd hplt hall2 hF2dvd hF2pos hDcop hnorm hpow2 hcop2 hℓp hℓd
  rcases h2 with h2m | h2p
  · have hmul : F1 * F2 ∣ ℓ - 1 := hCop.mul_dvd_of_dvd_of_dvd h1 h2m
    have : F1 * F2 ≤ ℓ - 1 := Nat.le_of_dvd (by have := hℓp.two_le; omega) hmul
    omega
  · have hF1_sub : F1 ∣ p - ℓ :=
      (Nat.dvd_add_right h1).mp (by simpa [show ℓ - 1 + (p - ℓ) = p - 1 by have := hℓp.two_le; omega] using Nat.dvd_of_mod_eq_zero hF1dvd)
    have hF2_sub : F2 ∣ p - ℓ :=
      (Nat.dvd_add_right h2p).mp (by simpa [show ℓ + 1 + (p - ℓ) = p + 1 by omega] using Nat.dvd_of_mod_eq_zero hF2dvd)
    obtain ⟨k, hk⟩ := hCop.mul_dvd_of_dvd_of_dvd hF1_sub hF2_sub
    have hp_eq : p = ℓ + (F1 * F2) * k := by omega
    have hmod : p % (F1 * F2) = ℓ := by
      rw [hp_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hℓlt]
    dsimp only at hs
    rw [hmod] at hs
    rcases hs with h | h | h
    · have := hℓp.two_le; omega
    · have : 2 * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hℓp.two_le; omega
    · exact h (Nat.mod_eq_zero_of_dvd hℓd)

private lemma not_sq_of_between {d t : ℕ} (h1 : t * t < d) (h2 : d < (t + 1) * (t + 1)) (k : ℕ) :
    d ≠ k * k := by
  intro heq
  subst heq
  have hlt : t < k := by
    by_contra! hle
    have := Nat.mul_le_mul hle hle
    omega
  have hge : (t + 1) * (t + 1) ≤ k * k := Nat.mul_le_mul hlt hlt
  omega

private lemma minus3_prime (p a t : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hplt : p + 1 < 2 ^ 216)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p - 1) % facProd fac = 0)
    (hF3 : 3 ≤ facProd fac)
    (hFcube : p < facProd fac * facProd fac * (facProd fac - 1))
    (hpow : powMod p a (p - 1) = 1)
    (hcop : ∀ x ∈ fac, Nat.gcd ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1)
    (hdisc : let F := facProd fac; let R := (p - 1) / F; let r := R % F; let s := R / F;
      r * r < 4 * s ∨ (t * t < r * r - 4 * s ∧ r * r - 4 * s < (t + 1) * (t + 1))) :
    p.Prime := by
  set F := facProd fac
  have hFpos : 0 < F := by omega
  have hpdvd : ∀ q : ℕ, q.Prime → q ∣ p → F ∣ q - 1 := fun q hqp hqd =>
    pocklington_dvd_sub_one p a fac q hp3 hplt hall hFdvd hFpos hpow hcop hqp hqd
  have hplb : ∀ q : ℕ, q.Prime → q ∣ p → F + 1 ≤ q := fun q hqp hqd => by
    have := Nat.le_of_dvd (by have := hqp.two_le; omega) (hpdvd q hqp hqd)
    omega
  by_contra hnp
  let ℓ1 := p.minFac
  let m := p / ℓ1
  have hℓ1p : ℓ1.Prime := Nat.minFac_prime (by omega)
  have hℓ1d : ℓ1 ∣ p := Nat.minFac_dvd p
  have hm_eq : ℓ1 * m = p := Nat.mul_div_cancel' hℓ1d
  have hmd : m ∣ p := ⟨ℓ1, by rw [Nat.mul_comm, hm_eq]⟩
  have hm2 : 2 ≤ m := by
    by_contra! hm1
    interval_cases m
    · simp at hm_eq; omega
    · simp at hm_eq; exact hnp (hm_eq ▸ hℓ1p)
  have hm_prime : m.Prime := by
    by_contra hmn
    let ℓ2 := m.minFac
    let k := m / ℓ2
    have hℓ2p : ℓ2.Prime := Nat.minFac_prime (by omega)
    have hℓ2d : ℓ2 ∣ m := Nat.minFac_dvd m
    have hk_eq : ℓ2 * k = m := Nat.mul_div_cancel' hℓ2d
    have hkd : k ∣ m := ⟨ℓ2, by rw [Nat.mul_comm, hk_eq]⟩
    have hk2 : 2 ≤ k := by
      by_contra! hk1
      interval_cases k
      · simp at hk_eq; omega
      · simp at hk_eq; exact hmn (hk_eq ▸ hℓ2p)
    let ℓ3 := k.minFac
    have hℓ3p : ℓ3.Prime := Nat.minFac_prime (by omega)
    have hℓ3d : ℓ3 ∣ k := Nat.minFac_dvd k
    have hℓ3_le : ℓ3 ≤ k := Nat.le_of_dvd (by omega) hℓ3d
    have hlb1 : F + 1 ≤ ℓ1 := hplb ℓ1 hℓ1p hℓ1d
    have hlb2 : F + 1 ≤ ℓ2 := hplb ℓ2 hℓ2p (hℓ2d.trans hmd)
    have hlb3 : F + 1 ≤ ℓ3 := hplb ℓ3 hℓ3p (hℓ3d.trans (hkd.trans hmd))
    have h12 : (F + 1) * (F + 1) ≤ ℓ1 * ℓ2 := Nat.mul_le_mul hlb1 hlb2
    have h123 : (F + 1) * (F + 1) * (F + 1) ≤ ℓ1 * ℓ2 * k := Nat.mul_le_mul h12 (hlb3.trans hℓ3_le)
    have hp_eq : ℓ1 * ℓ2 * k = p := by rw [Nat.mul_assoc, hk_eq, hm_eq]
    rw [hp_eq] at h123
    have hF1 : F * F * (F - 1) ≤ (F + 1) * (F + 1) * (F + 1) := by
      have : F * F ≤ (F + 1) * (F + 1) := Nat.mul_le_mul (by omega) (by omega)
      exact Nat.mul_le_mul this (by omega)
    omega
  obtain ⟨a0, ha0⟩ := hpdvd ℓ1 hℓ1p hℓ1d
  obtain ⟨b0, hb0⟩ := hpdvd m hm_prime hmd
  have ha1 : 1 ≤ a0 := by
    by_contra h
    have h0 : a0 = 0 := by omega
    rw [h0, Nat.mul_zero] at ha0
    have := hℓ1p.two_le
    omega
  have hb1 : 1 ≤ b0 := by
    by_contra h
    have h0 : b0 = 0 := by omega
    rw [h0, Nat.mul_zero] at hb0
    have := hm_prime.two_le
    omega
  have hℓ1_eq : ℓ1 = F * a0 + 1 := by have := hℓ1p.two_le; omega
  have hm_eq' : m = F * b0 + 1 := by have := hm_prime.two_le; omega
  have hp_exp : p = (a0 * b0 * F + (a0 + b0)) * F + 1 := by
    calc p = ℓ1 * m := hm_eq.symm
      _ = (F * a0 + 1) * (F * b0 + 1) := by rw [hℓ1_eq, hm_eq']
      _ = (a0 * b0 * F + (a0 + b0)) * F + 1 := by ring
  have hR : (p - 1) / F = a0 * b0 * F + (a0 + b0) := by
    rw [show p - 1 = (a0 * b0 * F + (a0 + b0)) * F by omega, Nat.mul_div_cancel _ hFpos]
  have hab_lt : a0 * b0 + 1 < F := by
    have h1 : F * F * (a0 * b0) < F * F * (F - 1) := by
      have hp' : p = F * F * (a0 * b0) + (a0 + b0) * F + 1 := by rw [hp_exp]; ring
      omega
    have h2 : a0 * b0 < F - 1 := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hsum_le : a0 + b0 ≤ a0 * b0 + 1 := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha1
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb1
    have hring : (1 + a') * (1 + b') + 1 = (1 + a') + (1 + b') + a' * b' := by ring
    omega
  have hsum_lt : a0 + b0 < F := by omega
  have hr : ((p - 1) / F) % F = a0 + b0 := by
    rw [hR, Nat.mul_comm (a0 * b0) F, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]
  have hs : ((p - 1) / F) / F = a0 * b0 := by
    rw [hR, Nat.mul_comm (a0 * b0) F, Nat.mul_add_div hFpos, Nat.div_eq_of_lt hsum_lt, add_zero]
  dsimp only at hdisc
  rw [hr, hs] at hdisc
  rcases le_total a0 b0 with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hring : (a0 + (a0 + d)) * (a0 + (a0 + d)) = 4 * (a0 * (a0 + d)) + d * d := by ring
    rcases hdisc with hlt | ⟨hd1, hd2⟩
    · omega
    · exact not_sq_of_between hd1 hd2 d (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have hring : (b0 + d + b0) * (b0 + d + b0) = 4 * ((b0 + d) * b0) + d * d := by ring
    rcases hdisc with hlt | ⟨hd1, hd2⟩
    · omega
    · exact not_sq_of_between hd1 hd2 d (by omega)

private def smallPrime (q : ℕ) : Bool :=
  if q < 2 then false
  else if q = 2 then true
  else if q % 2 = 0 then false
  else (List.range 49).all (fun i =>
    let d := 2 * i + 3
    decide (q < d * d) || decide (q % d ≠ 0))

private lemma smallPrime_sound (q : ℕ) (hq : q < 10000) (h : smallPrime q = true) : q.Prime := by
  unfold smallPrime at h
  by_cases hlt : q < 2
  · simp [hlt] at h
  by_cases h2 : q = 2
  · subst h2; exact Nat.prime_two
  by_cases heven : q % 2 = 0
  · simp [hlt, h2, heven] at h
  simp only [hlt, h2, heven, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  let m := q.minFac
  have hm_dvd : m ∣ q := Nat.minFac_dvd q
  have hm_prime : m.Prime := Nat.minFac_prime (by omega)
  have hm_sq : m * m ≤ q := by simpa [sq, m] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt100 : m < 100 := by
    by_contra! hm100
    have : 100 * 100 ≤ m * m := Nat.mul_le_mul hm100 hm100
    omega
  have hm_odd : m % 2 = 1 := by
    by_contra hme
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2q : 2 ∣ q := h2m.trans hm_dvd
    omega
  have hm_ge3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hi_mem : (m - 3) / 2 ∈ List.range 49 := List.mem_range.mpr (by omega)
  have hcheck := h ((m - 3) / 2) hi_mem
  have hm_eq : 2 * ((m - 3) / 2) + 3 = m := by omega
  rw [hm_eq] at hcheck
  rcases hcheck with hbig | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd hm_dvd)

private inductive NTree
  | leaf
  | node (v : ℕ) (l r : NTree)

private def NTree.getAux : ℕ → NTree → ℕ → ℕ
  | 0, _, _ => 0
  | _, .leaf, _ => 0
  | fuel + 1, .node v l r, idx =>
    if idx ≤ 1 then v
    else if idx % 2 = 0 then l.getAux fuel (idx / 2)
    else r.getAux fuel (idx / 2)

set_option maxHeartbeats 2000000 in
private def certTree : NTree := (.node 10091 (.node 10303 (.node 10657 (.node 11353 (.node 12659 (.node 15749 (.node 21881 (.node 56773 (.node 287849 (.node 13103161 (.node 13590862977499 .leaf .leaf) (.node 6584951497934181223900304968110317 .leaf .leaf)) (.node 2155641623 (.node 207223894875519340991 .leaf .leaf) (.node 791266884504211549534616316721499168310855970597 .leaf .leaf))) (.node 1735753 (.node 135071659 (.node 10929031565283577 .leaf .leaf) (.node 496314401874027565508302488114817964839621 .leaf .leaf)) (.node 65195911279 (.node 83724298550026550122951183 .leaf .leaf) (.node 8733811645031579746044332809211218431055221411240068767 .leaf .leaf)))) (.node 112691 (.node 730399 (.node 40742423 (.node 434903588826683 .leaf .leaf) (.node 198465865026068859170459820982482771659 .leaf .leaf)) (.node 9893630413 (.node 67055442867633826271473 .leaf .leaf) (.node 1444609118341014841031009747805006052430218702064977 .leaf .leaf))) (.node 4838681 (.node 671218321 (.node 781979129285760799 .leaf .leaf) (.node 1620793037512421045613555859641699213787415509 .leaf .leaf)) (.node 834962091653 (.node 595413268457994461520156943487 .leaf .leaf) (.node 30946805937061066428830561183582692686200902300127788964767 .leaf .leaf))))) (.node 31729 (.node 84559 (.node 498163 (.node 23071331 (.node 53948528462033 .leaf .leaf) (.node 4154583683688190966618859176114900499 .leaf .leaf)) (.node 4575279041 (.node 3532060392796513797907 .leaf .leaf) (.node 1236296242565169685217830799194453612548614515813 .leaf .leaf))) (.node 2829061 (.node 278659853 (.node 89812809981514219 .leaf .leaf) (.node 27844615746143589807917833165647833080361707 .leaf .leaf)) (.node 257811501611 (.node 8040735199081708109041908917 .leaf .leaf) (.node 1542703186461395983910165238154273282423217647415195691943 .leaf .leaf)))) (.node 184309 (.node 1080767 (.node 71793223 (.node 2186191231082653 .leaf .leaf) (.node 32724524450620915083473589156103659956599 .leaf .leaf)) (.node 28063832723 (.node 1296835410516535608686351 .leaf .leaf) (.node 51798285608209378241402406395644148570633158511916239 .leaf .leaf))) (.node 7373369 (.node 1159666139 (.node 16237540661082615331 .leaf .leaf) (.node 9488402125167585331838699868155745208145942327 .leaf .leaf)) (.node 3997079295263 (.node 50297286448243815947909641091143 .leaf .leaf) .leaf))))) (.node 18451 (.node 25633 (.node 67601 (.node 375341 (.node 16223087 (.node 24090635623919 .leaf .leaf) (.node 72692156019487586828501424790728827 .leaf .leaf)) (.node 3048344269 (.node 946123345021932089431 .leaf .leaf) (.node 911039241053770189711596106207994380132047698011 .leaf .leaf))) (.node 2226041 (.node 202716469 (.node 34664719843131239 .leaf .leaf) (.node 2548163524436170843234762838534424693056053 .leaf .leaf)) (.node 118136346701 (.node 1169464324234236742947931687 .leaf .leaf) (.node 89505268198814523126404034913056672056001368208612876479 .leaf .leaf)))) (.node 135209 (.node 915049 (.node 59015603 (.node 907800829139969 .leaf .leaf) (.node 1038494900527533600524934574393797384503 .leaf .leaf)) (.node 15179297951 (.node 244530722395532781509839 .leaf .leaf) (.node 39016375878267012857031009747807006000009657751796563 .leaf .leaf))) (.node 6105997 (.node 876858571 (.node 2463761067111775247 .leaf .leaf) (.node 5371445709319044737262133841891435189246423893 .leaf .leaf)) (.node 1634325940439 (.node 6139629830672907593062195147141 .leaf .leaf) .leaf)))) (.node 42473 (.node 100613 (.node 558611 (.node 29522299 (.node 173014873201019 .leaf .leaf) (.node 42535295865117307933004435081571416407 .leaf .leaf)) (.node 6822489679 (.node 11581339007947679207053 .leaf .leaf) (.node 25471758353853572686859941380267409964558367180653 .leaf .leaf))) (.node 3692527 (.node 380389117 (.node 313649579177537179 .leaf .leaf) (.node 219738735385230556619127260775630622783317727 .leaf .leaf)) (.node 401244141569 (.node 72330280930993498044994280353 .leaf .leaf) (.node 5213971286480158870228878240042322426850583566941565097581 .leaf .leaf)))) (.node 225061 (.node 1304419 (.node 101352347 (.node 5746631864280277 .leaf .leaf) (.node 89716205028390781118360803129935642258869 .leaf .leaf)) (.node 38978500531 (.node 7801664935127662895570501 .leaf .leaf) (.node 526005285606870504186984010030552952616329989744370329 .leaf .leaf))) (.node 10342139 (.node 1577911417 (.node 67510290067569495257 .leaf .leaf) (.node 115214666510467999415128522682982969295146694103 .leaf .leaf)) (.node 7128802374461 (.node 603913908850682936944610876694181 .leaf .leaf) .leaf)))))) (.node 14207 (.node 17467 (.node 23899 (.node 62327 (.node 318077 (.node 14413409 (.node 16193188090447 .leaf .leaf) (.node 46377813184847964956466530034087367 .leaf .leaf)) (.node 2447989723 (.node 362831523288635795753 .leaf .leaf) (.node 849300318873287945326282484351563205501020855351 .leaf .leaf))) (.node 1852699 (.node 163122649 (.node 21711320569038923 .leaf .leaf) (.node 783163027269049230720326042061704352801851 .leaf .leaf)) (.node 85585719797 (.node 309053956906604842640184181 .leaf .leaf) (.node 39152946608367843001315313379951020080172915951780520773 .leaf .leaf)))) (.node 122509 (.node 798799 (.node 44163551 (.node 612384830436749 .leaf .leaf) (.node 296008760233079703446294328895733496287 .leaf .leaf)) (.node 11126495921 (.node 109332908496139577943587 .leaf .leaf) (.node 5389185521224031850485994423724093590323339711401033 .leaf .leaf))) (.node 5531129 (.node 754026743 (.node 1249912304218384669 .leaf .leaf) (.node 3131055535361010126621226066046365605774460357 .leaf .leaf)) (.node 1050950350171 (.node 1222431983268198851389793771561 .leaf .leaf) (.node 1147339425656386565091987686757103135022221131088675456960769 .leaf .leaf))))) (.node 37313 (.node 91921 (.node 526951 (.node 26263481 (.node 86971328024261 .leaf .leaf) (.node 13520474920229954839920223721793645937 .leaf .leaf)) (.node 5322337421 (.node 6204585120412270988161 .leaf .leaf) (.node 5627240975073059127093746588135153665742924603599 .leaf .leaf))) (.node 3105857 (.node 319976957 (.node 141554805997176659 .leaf .leaf) (.node 65878370237393635561761617778609174804521839 .leaf .leaf)) (.node 347350354859 (.node 21945787683588481523590144663 .leaf .leaf) (.node 3715890594080311381888305149003662566638111139366603477983 .leaf .leaf)))) (.node 209939 (.node 1237939 (.node 85916533 (.node 3300560225054759 .leaf .leaf) (.node 58195474492926505225118285151941496806689 .leaf .leaf)) (.node 33527656187 (.node 4090340246485432328846077 .leaf .leaf) (.node 53891855212240318504859944237240935903233397114010331 .leaf .leaf))) (.node 8564653 (.node 1339508147 (.node 22905887961880030931 .leaf .leaf) (.node 41168505012691148171371020409047063515512314587 .leaf .leaf)) (.node 5116659641809 (.node 211047161836735056892472515244671 .leaf .leaf) .leaf))))) (.node 20399 (.node 28751 (.node 75041 (.node 415963 (.node 19883137 (.node 34465408490533 .leaf .leaf) (.node 1099960213213567128917520373226304319 .leaf .leaf)) (.node 3692445089 (.node 1669215427662602188279 .leaf .leaf) (.node 1064409938460957780066017723656332475608744051343 .leaf .leaf))) (.node 2630839 (.node 236704591 (.node 53449899962946691 .leaf .leaf) (.node 8562010904184750784316087048343282708370511 .leaf .leaf)) (.node 179844437863 (.node 2488099035445347449209772899 .leaf .leaf) (.node 282057162658300079012042031304738708006057460859410095309 .leaf .leaf)))) (.node 150083 (.node 1007939 (.node 66398971 (.node 1444336840344899 .leaf .leaf) (.node 6249761541915195826289703677625742743887 .leaf .leaf)) (.node 20008097771 (.node 646737025312764854873183 .leaf .leaf) (.node 49221743356922831989981050456078615730741411959284561 .leaf .leaf))) (.node 6635777 (.node 985446563 (.node 9396357853775791447 .leaf .leaf) (.node 6805203989759114948045836315196113348013221319 .leaf .leaf)) (.node 2555393479549 (.node 22482644899902624205785911480569 .leaf .leaf) .leaf)))) (.node 51199 (.node 106277 (.node 606443 (.node 33477713 (.node 284622826278449 .leaf .leaf) (.node 48877267209296067029248334791955603683 .leaf .leaf)) (.node 8498246837 (.node 24465770022545179537309 .leaf .leaf) (.node 381635136407738509489012231671581051036844379467913 .leaf .leaf))) (.node 4123849 (.node 552983941 (.node 498860456681361641 .leaf .leaf) (.node 616209007875619729613799116789178280256255963 .leaf .leaf)) (.node 531033404801 (.node 202892134887705711735999507749 .leaf .leaf) (.node 6258313592519692235585266129129595290330480893463299778357 .leaf .leaf)))) (.node 247001 (.node 1513271 (.node 116176591 (.node 7699788776538889 .leaf .leaf) (.node 245943667352747495184986545324836518905237 .leaf .leaf)) (.node 55253751431 (.node 21812805319417789320410297 .leaf .leaf) (.node 3999767528097017627639428564383580515640607719086793057 .leaf .leaf))) (.node 11362271 (.node 1804596709 (.node 120812426301299137217 .leaf .leaf) (.node 268556748745096370836254664858396699648433508883 .leaf .leaf)) (.node 11377658992883 (.node 1369348016401209577872455044104653 .leaf .leaf) .leaf))))))) (.node 11681 (.node 13577 (.node 16633 (.node 22303 (.node 59167 (.node 311653 (.node 13695151 (.node 14768075285309 .leaf .leaf) (.node 11218922368217717408375257417734539 .leaf .leaf)) (.node 2340103919 (.node 311563908887626477991 .leaf .leaf) (.node 820082259560965931143296165383289379517986968811 .leaf .leaf))) (.node 1809551 (.node 144279151 (.node 17435549775395617 .leaf .leaf) (.node 732494364631653980460803945342360620739879 .leaf .leaf)) (.node 72086329199 (.node 180628193173093581033092521 .leaf .leaf) (.node 23072419967527458329380191875492707892191363999121944889 .leaf .leaf)))) (.node 113903 (.node 760901 (.node 43546913 (.node 521437499576069 .leaf .leaf) (.node 272326642258812639429415789683577595801 .leaf .leaf)) (.node 10483509601 (.node 80195549519959493086681 .leaf .leaf) (.node 2793133748671101695278930561720377455056290306624853 .leaf .leaf))) (.node 5102953 (.node 739743247 (.node 831151312085377753 .leaf .leaf) (.node 3131055535361010126621226066046075903836032319 .leaf .leaf)) (.node 888279341617 (.node 927137428069045443699038250223 .leaf .leaf) (.node 406300682282537239240769099430901456908941416657576657640173 .leaf .leaf))))) (.node 36389 (.node 86297 (.node 520679 (.node 24423989 (.node 77841363464387 .leaf .leaf) (.node 7257590932529989535883359185968918121 .leaf .leaf)) (.node 4960821161 (.node 4196626421884167302627 .leaf .leaf) (.node 1332716656212168091309233036618936500895292336987 .leaf .leaf))) (.node 2939347 (.node 303963733 (.node 108326708043330017 .leaf .leaf) (.node 40993167576599244700170353730318493013974451 .leaf .leaf)) (.node 291535855349 (.node 18873970558869210162468277751 .leaf .leaf) (.node 3496569934529504602494684338350730680438663897489425503183 .leaf .leaf)))) (.node 199921 (.node 1136227 (.node 75929537 (.node 2896025566457909 .leaf .leaf) (.node 39321627672447483305416040069579598379579 .leaf .leaf)) (.node 29263120967 (.node 2495863951286795635929221 .leaf .leaf) (.node 52941083093487340267697967901175525687309434670660177 .leaf .leaf))) (.node 7774709 (.node 1240411787 (.node 19486027807309386997 .leaf .leaf) (.node 27285190588640143724834724685871928026778096881 .leaf .leaf)) (.node 4808866883377 (.node 120049925049034398360003516448801 .leaf .leaf) .leaf))))) (.node 19867 (.node 26881 (.node 71983 (.node 388351 (.node 18396221 (.node 28568443065917 .leaf .leaf) (.node 242072673903039461758621742831953793 .leaf .leaf)) (.node 3308397847 (.node 1307878559300217796481 .leaf .leaf) (.node 966709131554656974514379593194005771020806124289 .leaf .leaf))) (.node 2368417 (.node 229461059 (.node 44416513612158991 .leaf .leaf) (.node 5778904212196451569954133412420348290705213 .leaf .leaf)) (.node 150318604651 (.node 1808695374032836517947944091 .leaf .leaf) (.node 94248016577564898012211056009711567056000594378294239259 .leaf .leaf)))) (.node 142789 (.node 961861 (.node 61708573 (.node 1303419685971019 .leaf .leaf) (.node 3139000044711360528319860477081784044721 .leaf .leaf)) (.node 15700208569 (.node 594401543246240466275989 .leaf .leaf) (.node 48558238414697762367942196275180307866297298788588571 .leaf .leaf))) (.node 6450107 (.node 937580603 (.node 4180109445080531041 .leaf .leaf) (.node 5955384313407062386378427907332564092770163471 .leaf .leaf)) (.node 2178143251849 (.node 15765824239003176604801642918871 .leaf .leaf) .leaf)))) (.node 48299 (.node 101749 (.node 583391 (.node 30945191 (.node 202509240459571 .leaf .leaf) (.node 42535295865117307933010783281518251923 .leaf .leaf)) (.node 7991698493 (.node 16924285408427461294957 .leaf .leaf) (.node 71903111304519961644673667600884237187329950950687 .leaf .leaf))) (.node 3935821 (.node 408914579 (.node 411843684699600949 .leaf .leaf) (.node 331830844242438758343888693612183273423929509 .leaf .leaf)) (.node 468855766823 (.node 117906725226730466709190365917 .leaf .leaf) (.node 5970826323939933890216033317617446599912243900786470095929 .leaf .leaf)))) (.node 238207 (.node 1379867 (.node 107564711 (.node 6439040839680101 .leaf .leaf) (.node 121408071408603381605875552949334615708119 .leaf .leaf)) (.node 48579548513 (.node 15050277030788852196180911 .leaf .leaf) (.node 1629059132143782156335876133290119893552835593742573339 .leaf .leaf))) (.node 10988893 (.node 1691144453 (.node 73479991401243646787 .leaf .leaf) (.node 159560963064630157392178028656945107051144216821 .leaf .leaf)) (.node 10139816208227 (.node 720876999159329403507228960053333 .leaf .leaf) .leaf)))))) (.node 15131 (.node 18181 (.node 24373 (.node 65657 (.node 347621 (.node 15126973 (.node 20525816129641 .leaf .leaf) (.node 67499859160952759180258513442185623 .leaf .leaf)) (.node 2699356463 (.node 668296245999662442389 .leaf .leaf) (.node 889634254774775631708948692963628658556663058523 .leaf .leaf))) (.node 2117971 (.node 175784159 (.node 26411461895200441 .leaf .leaf) (.node 1411203727288694419150760642358099366672449 .leaf .leaf)) (.node 105530802929 (.node 506411407005048127695170431 .leaf .leaf) (.node 69940873625113107198098676702664603323386896050373190183 .leaf .leaf)))) (.node 132173 (.node 827923 (.node 50529833 (.node 740858011197817 .leaf .leaf) (.node 825725010435831708313039031614392713087 .leaf .leaf)) (.node 13229081387 (.node 141341702182977272154469 .leaf .leaf) (.node 7409182059091940245285731394330415285487542329285463 .leaf .leaf))) (.node 5881973 (.node 823882429 (.node 1875878580727488751 .leaf .leaf) (.node 4131002074353108734377020038047179756955411691 .leaf .leaf)) (.node 1352218520767 (.node 3199806445601134238896353875039 .leaf .leaf) (.node 785357184119619629307686993281593847629064456953402734996400763 .leaf .leaf))))) (.node 40847 (.node 95723 (.node 540809 (.node 27974249 (.node 113927730811537 .leaf .leaf) (.node 29222371815488069375448681426689158823 .leaf .leaf)) (.node 6086019517 (.node 8952307837902625573933 .leaf .leaf) (.node 9741147228716011441129076369006049152363926600201 .leaf .leaf))) (.node 3254393 (.node 340259693 (.node 204737377013635061 .leaf .leaf) (.node 154224979076206962323522613341862963773809831 .leaf .leaf)) (.node 365801578481 (.node 25873948877682797382517248701 .leaf .leaf) (.node 4216768439008180288781919226126703397357515588003178044191 .leaf .leaf)))) (.node 217643 (.node 1254637 (.node 92641037 (.node 4477064089193191 .leaf .leaf) (.node 78717168758702982866992048343417699440171 .leaf .leaf)) (.node 36763276591 (.node 4991727902573591271858443 .leaf .leaf) (.node 128607570586332717655549532696444849625782344497292363 .leaf .leaf))) (.node 9224687 (.node 1407608621 (.node 44843775549720466789 .leaf .leaf) (.node 86978246948928184579443689514332920133964548357 .leaf .leaf)) (.node 6060135745553 (.node 487509443617262997917887804267579 .leaf .leaf) .leaf))))) (.node 21149 (.node 30389 (.node 80447 (.node 448843 (.node 21059273 (.node 45215362405799 .leaf .leaf) (.node 1696846334082055508940157245986241017 .leaf .leaf)) (.node 4039816229 (.node 2615757118600435592963 .leaf .leaf) (.node 1092202996711732441545456770792152718436794348771 .leaf .leaf))) (.node 2683463 (.node 271031987 (.node 69314033763807389 .leaf .leaf) (.node 16345309013680035746100687594623885577033581 .leaf .leaf)) (.node 209872414831 (.node 5225741790406102291567460207 .leaf .leaf) (.node 406952711788491263933456538549336448145610554109426675103 .leaf .leaf)))) (.node 169607 (.node 1044767 (.node 68773193 (.node 1563365423899481 .leaf .leaf) (.node 24687709534723458649649405033994275580281 .leaf .leaf)) (.node 25402847429 (.node 874663267969116623548697 .leaf .leaf) (.node 50462345162543396743628052580980136731930178877745137 .leaf .leaf))) (.node 6794929 (.node 1100654539 (.node 12929924625749944151 .leaf .leaf) (.node 8131004257044129049238443326046185056527292363 .leaf .leaf)) (.node 3340057404287 (.node 37022711721193366546685774897939 .leaf .leaf) .leaf)))) (.node 54679 (.node 109229 (.node 675929 (.node 37676173 (.node 378387829143421 .leaf .leaf) (.node 86186142641812892267851250432224960909 .leaf .leaf)) (.node 9043684109 (.node 31520957974884899545033 .leaf .leaf) (.node 1106060798500492794385233817756636505233408263385151 .leaf .leaf))) (.node 4538563 (.node 579833069 (.node 618235928258350049 .leaf .leaf) (.node 1055126025065438870554541266664834278435196863 .leaf .leaf)) (.node 623135428957 (.node 284900073818004081332620684343 .leaf .leaf) (.node 8259926348374830081918108691426389425404508311685656270261 .leaf .leaf)))) (.node 260339 (.node 1591753 (.node 123499801 (.node 9355690334267479 .leaf .leaf) (.node 279833953615900763431366453213144476749941 .leaf .leaf)) (.node 59369043751 (.node 38425694352586097496788869 .leaf .leaf) (.node 7083527011799261325852315255188806006056544154674154459 .leaf .leaf))) (.node 12452149 (.node 2045056367 (.node 182195241590652895103 .leaf .leaf) (.node 584687468121328199919700979479111820768943433367 .leaf .leaf)) (.node 12045317811959 (.node 3031143433229187123808738583982859 .leaf .leaf) .leaf)))))))) (.node 10937 (.node 11549 (.node 13099 (.node 16273 (.node 22147 (.node 56951 (.node 302171 (.node 13150567 (.node 13898898181769 .leaf .leaf) (.node 8363682800195059654669401770947301 .leaf .leaf)) (.node 2260921027 (.node 242023167527017487033 .leaf .leaf) (.node 801368923315998575853249601085916204529013007539 .leaf .leaf))) (.node 1772213 (.node 140548901 (.node 13830802056413581 .leaf .leaf) (.node 581141670936122601919884539796940948335217 .leaf .leaf)) (.node 70079765783 (.node 116473545407395444003999453 .leaf .leaf) (.node 15435939170664354490351697453909865860568181570689148973 .leaf .leaf)))) (.node 113111 (.node 737413 (.node 41875643 (.node 452064332979473 .leaf .leaf) (.node 227201521069770027465286480021936576367 .leaf .leaf)) (.node 10262969597 (.node 73354910772634015697597 .leaf .leaf) (.node 1711644233161501114010404713804007052209574105196299 .leaf .leaf))) (.node 4979393 (.node 687332267 (.node 790632176620515731 .leaf .leaf) (.node 1861055565361010826821226383045135098864581289 .leaf .leaf)) (.node 847572000937 (.node 716205611858484986974067574283 .leaf .leaf) (.node 41195259376720670639274607501536349175427156715255542587413 .leaf .leaf))))) (.node 36191 (.node 84793 (.node 504853 (.node 24143059 (.node 61447526034259 .leaf .leaf) (.node 6121758659097711024322503704089231687 .leaf .leaf)) (.node 4757088101 (.node 3840719751099543568093 .leaf .leaf) (.node 1279450955951865465351847807777521178632662151031 .leaf .leaf))) (.node 2874481 (.node 298250741 (.node 97067260717963451 .leaf .leaf) (.node 34868500256167356115193072387816456900110247 .leaf .leaf)) (.node 272735394829 (.node 10396021138840354521031811641 .leaf .leaf) (.node 3220437752017973038642054045638562394699476387698794833627 .leaf .leaf)))) (.node 190787 (.node 1112093 (.node 73045877 (.node 2387023046687843 .leaf .leaf) (.node 33605034158176104758909467448415311978803 .leaf .leaf)) (.node 28603589137 (.node 1650250141827260625217373 .leaf .leaf) (.node 52487331510872943289797952128530990953713224583163969 .leaf .leaf))) (.node 7631969 (.node 1215854933 (.node 17811504157180248523 .leaf .leaf) (.node 10294506012661108274371020409047046586957293463 .leaf .leaf)) (.node 4376886372701 (.node 57509617104024989579510620878739 .leaf .leaf) .leaf))))) (.node 18793 (.node 26261 (.node 68611 (.node 377291 (.node 17124973 (.node 25407859003819 .leaf .leaf) (.node 146761642581258046775880610824838621 .leaf .leaf)) (.node 3164883929 (.node 1050283227710319461479 .leaf .leaf) (.node 951941408020313518961351734932930315263943067553 .leaf .leaf))) (.node 2310767 (.node 214418273 (.node 38515844705076989 .leaf .leaf) (.node 3883072041196406444164264736811283349467831 .leaf .leaf)) (.node 132865334207 (.node 1389926425126440101076892259 .leaf .leaf) (.node 91943792054124751353982644656737235764338722010361063771 .leaf .leaf)))) (.node 139439 (.node 920833 (.node 61571407 (.node 1221477485737837 .leaf .leaf) (.node 1477085022944233476006470237867298554981 .leaf .leaf)) (.node 15433769621 (.node 287820165212874145604023 .leaf .leaf) (.node 48077060273514903272212044546484721648593997319524513 .leaf .leaf))) (.node 6243487 (.node 903277723 (.node 3009973697589925459 .leaf .leaf) (.node 5654373145401696294710020757948338124940087811 .leaf .leaf)) (.node 2079216563233 (.node 9288147891258435627119230724617 .leaf .leaf) .leaf)))) (.node 47441 (.node 101203 (.node 575717 (.node 29833429 (.node 190356391769179 .leaf .leaf) (.node 42535295865117307933005824382244132181 .leaf .leaf)) (.node 7256443907 (.node 14297186765567400328729 .leaf .leaf) (.node 63908121094609911650966126715628473394617533851693 .leaf .leaf))) (.node 3888571 (.node 395610491 (.node 321388372257763157 .leaf .leaf) (.node 263619970464870853137044026323047878778740673 .leaf .leaf)) (.node 422448206897 (.node 74582607344669668249045145659 .leaf .leaf) (.node 5337487907150259508121333952494776360422732374017837615097 .leaf .leaf)))) (.node 226609 (.node 1324061 (.node 101967373 (.node 6046082074484479 .leaf .leaf) (.node 116022627770262335779064742169640106745217 .leaf .leaf)) (.node 41466197951 (.node 13387866057158995488632459 .leaf .leaf) (.node 550910431878605267091543478423191608444660002019575409 .leaf .leaf))) (.node 10640501 (.node 1623950249 (.node 70511929962640407011 .leaf .leaf) (.node 140848168320575549094411902396593287924746554933 .leaf .leaf)) (.node 7770601676941 (.node 674441805245315307981632098338961 .leaf .leaf) .leaf)))))) (.node 14593 (.node 17791 (.node 24109 (.node 62639 (.node 340793 (.node 14906209 (.node 19163673792911 .leaf .leaf) (.node 58402196079226436234741155333984217 .leaf .leaf)) (.node 2603486531 (.node 480346953622420864099 .leaf .leaf) (.node 869192163488619189734202893008329725477336368813 .leaf .leaf))) (.node 1952627 (.node 168373069 (.node 23079268403111797 .leaf .leaf) (.node 821163821909383688099598786622243755323569 .leaf .leaf)) (.node 92405421049 (.node 403151373053498042340561907 .leaf .leaf) (.node 50279737852978746285874280608696821383747872206430493113 .leaf .leaf)))) (.node 124493 (.node 809143 (.node 47570881 (.node 701265815522771 .leaf .leaf) (.node 642669965741581601438879934452094554743 .leaf .leaf)) (.node 12373609333 (.node 126275365914644504046173 .leaf .leaf) (.node 5711644233861501114010404713804007052002758385324517 .leaf .leaf))) (.node 5687767 (.node 793168993 (.node 1646674615678784869 .leaf .leaf) (.node 4065502128522064524619221663023092528263646181 .leaf .leaf)) (.node 1240152734207 (.node 2316176142387868420013780774813 .leaf .leaf) (.node 1603084415229273320618318804980536650235172234258884973654211 .leaf .leaf))))) (.node 38177 (.node 95393 (.node 539533 (.node 27179717 (.node 101708640112441 .leaf .leaf) (.node 21549783514283917822238406414629043593 .leaf .leaf)) (.node 5525375143 (.node 8093106447988487451503 .leaf .leaf) (.node 8731133256746730441012679218808000572942796215067 .leaf .leaf))) (.node 3223043 (.node 328034621 (.node 160996793354063099 .leaf .leaf) (.node 67543210670000000000000000000035408275710081 .leaf .leaf)) (.node 353388478031 (.node 23510302914526419927597133547 .leaf .leaf) (.node 3828913450076220370373541621092376752044370298300511952237 .leaf .leaf)))) (.node 215681 (.node 1246073 (.node 88831733 (.node 3389084229599323 .leaf .leaf) (.node 68967796697802820815251986282270846242563 .leaf .leaf)) (.node 34301903491 (.node 4678409151337320390836549 .leaf .leaf) (.node 75311515601011746100782044211458431053361982922675101 .leaf .leaf))) (.node 8596649 (.node 1343264297 (.node 31548639051242818709 .leaf .leaf) (.node 66268797012789108271371020409047043863454284531 .leaf .leaf)) (.node 5788503361441 (.node 387979702237074869838871293838679 .leaf .leaf) .leaf))))) (.node 20897 (.node 29683 (.node 77351 (.node 435287 (.node 20894417 (.node 40495718521387 .leaf .leaf) (.node 1592409039199048903846782820840324343 .leaf .leaf)) (.node 3874836157 (.node 2390044749313836850783 .leaf .leaf) (.node 1074226994980385483345018659433586798593734035533 .leaf .leaf))) (.node 2648123 (.node 251516327 (.node 54673679348291929 .leaf .leaf) (.node 9586891455322808134998568581685737155685523 .leaf .leaf)) (.node 189041235143 (.node 2599365621335096929018248967 .leaf .leaf) (.node 288428016057303078012199031091747606057057252033006690473 .leaf .leaf)))) (.node 157411 (.node 1040581 (.node 67517453 (.node 1528741157743651 .leaf .leaf) (.node 21924626130300820444454758315274466074513 .leaf .leaf)) (.node 23323851311 (.node 678222290348903151254539 .leaf .leaf) (.node 50251975713980908832260429478624334822298679572422181 .leaf .leaf))) (.node 6658051 (.node 1094144273 (.node 12444239907339844393 .leaf .leaf) (.node 7031007008044129049007743326046920813201886009 .leaf .leaf)) (.node 2981300336389 (.node 24005149134050152740175552559921 .leaf .leaf) .leaf)))) (.node 53923 (.node 108061 (.node 631549 (.node 36523733 (.node 355797310918493 .leaf .leaf) (.node 51122400236762007784700045406548521651 .leaf .leaf)) (.node 8702210137 (.node 27608917253718785929613 .leaf .leaf) (.node 391645136407748509489012211671581051441892441022689 .leaf .leaf))) (.node 4235557 (.node 555846223 (.node 570886458199320961 .leaf .leaf) (.node 697782925819809251777517908361419843525251151 .leaf .leaf)) (.node 593482949867 (.node 265402529797384717157732656879 .leaf .leaf) (.node 6975314597715707114085355880039701651744475408820830803649 .leaf .leaf)))) (.node 254557 (.node 1534019 (.node 118090477 (.node 8466420435396373 .leaf .leaf) (.node 263095513563609845333457099783293592894157 .leaf .leaf)) (.node 57242949479 (.node 25418552418154184944929181 .leaf .leaf) (.node 4298167160043173312303446808147809006056345917104526827 .leaf .leaf))) (.node 11999461 (.node 1890922547 (.node 159685466295109743749 .leaf .leaf) (.node 281214014601067102014332209222048084955765770609 .leaf .leaf)) (.node 11925201345557 (.node 2052606964088092834074467951937781 .leaf .leaf) .leaf))))))) (.node 12109 (.node 14083 (.node 17041 (.node 23279 (.node 62047 (.node 312677 (.node 14031089 (.node 15459888661291 .leaf .leaf) (.node 32518345024022324091551700063655271 .leaf .leaf)) (.node 2343152401 (.node 331616747856529255789 .leaf .leaf) (.node 847150021285967908094897080289652778092253763447 .leaf .leaf))) (.node 1818923 (.node 154640921 (.node 20132158700311477 .leaf .leaf) (.node 759378079489481076420827811940418548991399 .leaf .leaf)) (.node 77901377179 (.node 302106455704653832748868917 .leaf .leaf) (.node 36731028249080856759765839003673173391028991605123706951 .leaf .leaf)))) (.node 121061 (.node 769159 (.node 43955573 (.node 556450577524727 .leaf .leaf) (.node 294178077660721098181937815327854427547 .leaf .leaf)) (.node 10548332629 (.node 98275106774098619602847 .leaf .leaf) (.node 4545969681672805996876521839824234250400308640079309 .leaf .leaf))) (.node 5250683 (.node 751910657 (.node 837320973895025161 .leaf .leaf) (.node 3131055535361010126621226066046237223530169911 .leaf .leaf)) (.node 1033764035659 (.node 982920366798834142415458154123 .leaf .leaf) (.node 590586068091373812177513240349524270942853084313913563938013 .leaf .leaf))))) (.node 36887 (.node 91127 (.node 522829 (.node 25152937 (.node 81050993102647 .leaf .leaf) (.node 9830059648045615575155226566838008519 .leaf .leaf)) (.node 5065580123 (.node 5702753902983704398883 .leaf .leaf) (.node 1403780175703357752829821611893136116699619686463 .leaf .leaf))) (.node 2952197 (.node 313629149 (.node 117776055424828327 .leaf .leaf) (.node 57138158224249049235760326044127120423201701 .leaf .leaf)) (.node 311731041599 (.node 20911464649490854485103294291 .leaf .leaf) (.node 3673479516788587678348299979275745870325488751864439955549 .leaf .leaf)))) (.node 202493 (.node 1151471 (.node 78932797 (.node 3198720829399253 .leaf .leaf) (.node 46569954891206520938040370920317044854397 .leaf .leaf)) (.node 30346272211 (.node 2909036395229789979287093 .leaf .leaf) (.node 52985016627999854126736512400645213890058753450597719 .leaf .leaf))) (.node 8182073 (.node 1294379293 (.node 21894982270695762287 .leaf .leaf) (.node 33844855911067878567335731446047145673961614997 .leaf .leaf)) (.node 5052979909183 (.node 137259767047286905046852048346217 .leaf .leaf) .leaf))))) (.node 20183 (.node 27691 (.node 73379 (.node 404713 (.node 19520881 (.node 34398159044141 .leaf .leaf) (.node 719131238892541166384587368876508009 .leaf .leaf)) (.node 3621995071 (.node 1442920723782424336327 .leaf .leaf) (.node 1021796261168609173866093556594110821634982236973 .leaf .leaf))) (.node 2501327 (.node 236255543 (.node 47468981332098917 .leaf .leaf) (.node 6303105228174514718033316043380411098899511 .leaf .leaf)) (.node 169974991987 (.node 2221313589150806838059473021 .leaf .leaf) (.node 95057162658330079120427031304730708006056301988731833259 .leaf .leaf)))) (.node 147197 (.node 978049 (.node 63358037 (.node 1363029964339111 .leaf .leaf) (.node 4425369202256386209529739655871986241879 .leaf .leaf)) (.node 16004418929 (.node 608539366234499794937839 .leaf .leaf) (.node 49206718370629257362812048361923870899762707216367503 .leaf .leaf))) (.node 6506177 (.node 978331531 (.node 7194617364956037019 .leaf .leaf) (.node 6191547812503076044410640157459451246935627197 .leaf .leaf)) (.node 2216718241547 (.node 20782338075466986758123432592029 .leaf .leaf) .leaf)))) (.node 49057 (.node 103471 (.node 594091 (.node 33312683 (.node 243752133214691 .leaf .leaf) (.node 46488968975156308813172408501868473887 .leaf .leaf)) (.node 8151974951 (.node 21589275734214975550177 .leaf .leaf) (.node 217917119385057066037815629245012214279045362626043 .leaf .leaf))) (.node 3998639 (.node 511938121 (.node 435504706123576699 .leaf .leaf) (.node 346957852617085906728056091444171299266839427 .leaf .leaf)) (.node 487995197867 (.node 146725381173283564273721730233 .leaf .leaf) (.node 5970999374665520750557441403553694990556242981911870512147 .leaf .leaf)))) (.node 244087 (.node 1470493 (.node 110121307 (.node 7114730014312111 .leaf .leaf) (.node 131509895339504567311053240901850955436969 .leaf .leaf)) (.node 54775063139 (.node 16734152964124317551456129 .leaf .leaf) (.node 2332826336777477263459295873908862214789353107522048489 .leaf .leaf))) (.node 11201041 (.node 1738713733 (.node 89397630274967395333 .leaf .leaf) (.node 211787505321491977023724270072413194523063440029 .leaf .leaf)) (.node 11034109034743 (.node 1090396118356636919053682976461251 .leaf .leaf) .leaf)))))) (.node 15583 (.node 18367 (.node 25153 (.node 67181 (.node 354353 (.node 16125107 (.node 23460718769959 .leaf .leaf) (.node 67738768138472280533084677894977547 .leaf .leaf)) (.node 3003868331 (.node 729402432893671248197 .leaf .leaf) (.node 891280718259938986094961357355814611376202885107 .leaf .leaf))) (.node 2187629 (.node 179137697 (.node 31580242306909739 .leaf .leaf) (.node 2236105726815261281036716043420142316648051 .leaf .leaf)) (.node 110571944183 (.node 544612569500342043314746721 .leaf .leaf) (.node 89505268198814523126404034913056672056001063181066198849 .leaf .leaf)))) (.node 134363 (.node 863047 (.node 51736147 (.node 856163274668983 .leaf .leaf) (.node 826116256784536931178073854553252332929 .leaf .leaf)) (.node 13593341819 (.node 176633541244781751314243 .leaf .leaf) (.node 12305857060198897076925418373067011063828492984930623 .leaf .leaf))) (.node 6069941 (.node 865930369 (.node 2208224023927867303 .leaf .leaf) (.node 5080748552307802136745348843993289136928438833 .leaf .leaf)) (.node 1582817605529 (.node 4208181368978692479236999820557 .leaf .leaf) .leaf)))) (.node 42071 (.node 98443 (.node 549551 (.node 28752541 (.node 133979228144473 .leaf .leaf) (.node 42535295865117307932925299354618930277 .leaf .leaf)) (.node 6484741981 (.node 9904040135875478583139 .leaf .leaf) (.node 11247546909428411271106647970061429057786901174223 .leaf .leaf))) (.node 3626951 (.node 350035937 (.node 265078478267607439 .leaf .leaf) (.node 207969416335951167080102826337901740844333777 .leaf .leaf)) (.node 384796309999 (.node 27768464281437485386071519847 .leaf .leaf) (.node 5142012565554764062932502198935033620128505484137960480569 .leaf .leaf)))) (.node 221723 (.node 1281257 (.node 97587067 (.node 5352611766335137 .leaf .leaf) (.node 89497308719484171405369931386594217119869 .leaf .leaf)) (.node 37630563413 (.node 6587141443903596933618227 .leaf .leaf) (.node 213962770172370010569623507594246243702290284317485199 .leaf .leaf))) (.node 9896479 (.node 1521556469 (.node 49859380998676745071 .leaf .leaf) (.node 90190880805341554385846517382197716219032158689 .leaf .leaf)) (.node 6449985636901 (.node 561637788200698505586751093077881 .leaf .leaf) .leaf))))) (.node 21277 (.node 31123 (.node 82981 (.node 477469 (.node 22285363 (.node 52950558432469 .leaf .leaf) (.node 2507717431422154274632360912228439597 .leaf .leaf)) (.node 4281569783 (.node 3007527722957091558799 .leaf .leaf) (.node 1191363311676470536570608445922098345197338008739 .leaf .leaf))) (.node 2704841 (.node 276185461 (.node 70777402998588329 .leaf .leaf) (.node 18032123632552249139007387044877876430006339 .leaf .leaf)) (.node 228097969189 (.node 7872328346814400443123855107 .leaf .leaf) (.node 521397128648015887022887824004232242685058356694156509383 .leaf .leaf)))) (.node 171827 (.node 1073593 (.node 69384251 (.node 1772888362442083 .leaf .leaf) (.node 28027425864086056229418334326883927235021 .leaf .leaf)) (.node 26589019423 (.node 1016770821800722473412211 .leaf .leaf) (.node 51451499412052740156951718626282623358101511816518893 .leaf .leaf))) (.node 7277317 (.node 1110242431 (.node 14615264560613459593 .leaf .leaf) (.node 9031007008044129049007443326046152451144301351 .leaf .leaf)) (.node 3637635423283 (.node 41139067603640555191207963674131 .leaf .leaf) .leaf)))) (.node 56209 (.node 110933 (.node 684053 (.node 38963213 (.node 393322383000181 .leaf .leaf) (.node 170141183460469231731689334680489976841 .leaf .leaf)) (.node 9615211829 (.node 41171523758580874718921 .leaf .leaf) (.node 1339147847721456011406792076007052000314826231715519 .leaf .leaf))) (.node 4612343 (.node 612616531 (.node 653981225463606413 .leaf .leaf) (.node 1161831703699179138751374324855353562230346371 .leaf .leaf)) (.node 681441200437 (.node 423826818819090557852086280653 .leaf .leaf) (.node 15848645757237170332266306025344629951337383026446270259661 .leaf .leaf)))) (.node 272651 (.node 1647953 (.node 125757113 (.node 10855660284519461 .leaf .leaf) (.node 375015121014769190726596621458874826757719 .leaf .leaf)) (.node 60413390203 (.node 75526613926163458187217229 .leaf .leaf) (.node 8488161012341687129791037077710801006055820594113760011 .leaf .leaf))) (.node 12784043 (.node 2087289559 (.node 200473345960271387137 .leaf .leaf) (.node 738436220076210631391020971540609710918963125943 .leaf .leaf)) (.node 12626745902479 (.node 5122038526302274216418747148294217 .leaf .leaf) .leaf))))))))) (.node 10331 (.node 10733 (.node 11471 (.node 13043 (.node 15959 (.node 22091 (.node 56941 (.node 287933 (.node 13141517 (.node 13820342754089 .leaf .leaf) (.node 7322606326917742975633633255349917 .leaf .leaf)) (.node 2223384893 (.node 225468611700224815501 .leaf .leaf) (.node 801368923315998575853249601085916204529013004359 .leaf .leaf))) (.node 1754891 (.node 136951511 (.node 11477371822882211 .leaf .leaf) (.node 496872650741000253118769753736540535366219 .leaf .leaf)) (.node 66037226183 (.node 101172110123681739501794563 .leaf .leaf) (.node 8733811645031579746044332809211218431055221411240072287 .leaf .leaf)))) (.node 112921 (.node 732233 (.node 41481073 (.node 442593805766663 .leaf .leaf) (.node 208652940766082656740842819689233603331 .leaf .leaf)) (.node 10057594231 (.node 67502480874629130031589 .leaf .leaf) (.node 1444609118341014841031009747805006052430218702068427 .leaf .leaf))) (.node 4951757 (.node 676927747 (.node 789257475586061789 .leaf .leaf) (.node 1861055565361010826821226383045135098864578139 .leaf .leaf)) (.node 842163318197 (.node 666477321307217405296446950687 .leaf .leaf) (.node 41195259376720670639274607501536349175427156715255542583523 .leaf .leaf))))) (.node 32321 (.node 84653 (.node 503969 (.node 23626321 (.node 56600021797247 .leaf .leaf) (.node 5104959802040973910311477732558659201 .leaf .leaf)) (.node 4596346093 (.node 3632759911641013539361 .leaf .leaf) (.node 1236296242565169685217830799194453612548614519213 .leaf .leaf))) (.node 2847181 (.node 288257699 (.node 91174323987932579 .leaf .leaf) (.node 27844615746143589807917833165647833080364537 .leaf .leaf)) (.node 263563502519 (.node 9121124534334380237605953271 .leaf .leaf) (.node 3220437752017973038642054045638562394699476387698794829767 .leaf .leaf)))) (.node 184721 (.node 1084429 (.node 72091141 (.node 2302365364872137 .leaf .leaf) (.node 32724524450620915083473589156103659959249 .leaf .leaf)) (.node 28393563097 (.node 1413910524859795514288761 .leaf .leaf) (.node 52487331510872943289797952128530990953713224583160309 .leaf .leaf))) (.node 7397539 (.node 1197855013 (.node 17741035789996508411 .leaf .leaf) (.node 10294506012661108274371020409047046586957290423 .leaf .leaf)) (.node 4349771679907 (.node 55639851957833359476209416341839 .leaf .leaf) .leaf))))) (.node 18517 (.node 25771 (.node 67993 (.node 376097 (.node 16433077 (.node 24586228403861 .leaf .leaf) (.node 127275362562716979538550873617295833 .leaf .leaf)) (.node 3130665457 (.node 1016414344876748682089 .leaf .leaf) (.node 951941408020313518961351734932930315263943064553 .leaf .leaf))) (.node 2273477 (.node 204457289 (.node 38242448682277817 .leaf .leaf) (.node 3360906721431234329463297758582029088479871 .leaf .leaf)) (.node 122335352761 (.node 1325035760090467119509877173 .leaf .leaf) (.node 91943792054124751353982644656737235764338722010361059971 .leaf .leaf)))) (.node 138629 (.node 919811 (.node 60222817 (.node 1133880118598837 .leaf .leaf) (.node 1399169768079503817156832266065722383737 .leaf .leaf)) (.node 15213866537 (.node 273636867133142485022081 .leaf .leaf) (.node 48077060273514903272212044546484721648593997319521293 .leaf .leaf))) (.node 6157741 (.node 894341221 (.node 2600489612255755733 .leaf .leaf) (.node 5371445709319044737262133841891435189246426843 .leaf .leaf)) (.node 1945662311851 (.node 7056210584773627266406049138747 .leaf .leaf) .leaf)))) (.node 43891 (.node 100733 (.node 575699 (.node 29594687 (.node 181893107881361 .leaf .leaf) (.node 42535295865117307933004435081571419017 .leaf .leaf)) (.node 7178765119 (.node 11624796291263679037487 .leaf .leaf) (.node 56553425018479571371144806221319971760106530403031 .leaf .leaf))) (.node 3749021 (.node 389090629 (.node 319877478093281957 .leaf .leaf) (.node 223299284296447130295691752422837747967695741 .leaf .leaf)) (.node 413368278041 (.node 73959315515059874302657419433 .leaf .leaf) (.node 5337487907150259508121333952494776360422732374017837611397 .leaf .leaf)))) (.node 225671 (.node 1306367 (.node 101542943 (.node 5775829762828091 .leaf .leaf) (.node 116022627770262335779064742169640106742597 .leaf .leaf)) (.node 40273099267 (.node 9090010571379953193669359 .leaf .leaf) (.node 550910431878605267091543478423191608444660002019571899 .leaf .leaf))) (.node 10410083 (.node 1584584797 (.node 69352723438854492547 .leaf .leaf) (.node 136431662209818126978972961753785795897917760341 .leaf .leaf)) (.node 7159643342623 (.node 638247076419099460048010866294801 .leaf .leaf) .leaf)))))) (.node 14347 (.node 17657 (.node 24061 (.node 62603 (.node 326617 (.node 14905687 (.node 18993811266349 .leaf .leaf) (.node 48587204674979791179564507299275709 .leaf .leaf)) (.node 2595281077 (.node 445302049761914465933 .leaf .leaf) (.node 869192163488619189734202893008329725477336365733 .leaf .leaf))) (.node 1881223 (.node 163380179 (.node 22954743645764423 .leaf .leaf) (.node 783163027269049230720326042061704352804451 .leaf .leaf)) (.node 86819855893 (.node 325651870863168937453849843 .leaf .leaf) (.node 50279737852978746285874280608696821383747872206430489483 .leaf .leaf)))) (.node 124339 (.node 803813 (.node 46980181 (.node 683566384869223 .leaf .leaf) (.node 474826004243919800418220980886355320559 .leaf .leaf)) (.node 12072510221 (.node 125880015787500451588421 .leaf .leaf) (.node 5711644233861501114010404713804007052002758385321167 .leaf .leaf))) (.node 5631013 (.node 771688481 (.node 1289834704216192817 .leaf .leaf) (.node 3131055535361010126621226066046365605774463337 .leaf .leaf)) (.node 1221736173023 (.node 1360937984858367963823717329931 .leaf .leaf) (.node 1603084415229273320618318804980536650235172234258884973650361 .leaf .leaf))))) (.node 37993 (.node 92077 (.node 536051 (.node 26628857 (.node 89841326250209 .leaf .leaf) (.node 14954489801364747845264390308500819047 .leaf .leaf)) (.node 5362812509 (.node 7626078619051189921553 .leaf .leaf) (.node 7009758867877013598426009013537499717725844796757 .leaf .leaf))) (.node 3139681 (.node 326360053 (.node 152036786181917339 .leaf .leaf) (.node 67543210670000000000000000000035408275707171 .leaf .leaf)) (.node 348448726397 (.node 22154672198189225173822145581 .leaf .leaf) (.node 3828913450076220370373541621092376752044370298300511948417 .leaf .leaf)))) (.node 211493 (.node 1242977 (.node 87911147 (.node 3385209626354063 .leaf .leaf) (.node 61154487644039467194970901357059422378871 .leaf .leaf)) (.node 33988428893 (.node 4302247757339789487917513 .leaf .leaf) (.node 75311515601011746100782044211458431053361982922671731 .leaf .leaf))) (.node 8568737 (.node 1340703127 (.node 30093321726650593093 .leaf .leaf) (.node 66268797012789108271371020409047043863454281431 .leaf .leaf)) (.node 5191100033627 (.node 334326184082118173215564979279537 .leaf .leaf) .leaf))))) (.node 20479 (.node 29063 (.node 77153 (.node 422077 (.node 20562631 (.node 35997109382963 .leaf .leaf) (.node 1308567662996042630151383730415107467 .leaf .leaf)) (.node 3782006453 (.node 2185116126287352524359 .leaf .leaf) (.node 1074226994980385483345018659433586798593734032263 .leaf .leaf))) (.node 2633321 (.node 246834293 (.node 53581266023632211 .leaf .leaf) (.node 9586891455322808134998568581685737155682643 .leaf .leaf)) (.node 185076523153 (.node 2595411278972375431902571823 .leaf .leaf) (.node 288428016057303078012199031091747606057057252033006686893 .leaf .leaf)))) (.node 154589 (.node 1034639 (.node 66782449 (.node 1453265971317757 .leaf .leaf) (.node 9110754641823405888963218101004031131687 .leaf .leaf)) (.node 21451250039 (.node 669796291084900769156891 .leaf .leaf) (.node 50251975713980908832260429478624334822298679572418921 .leaf .leaf))) (.node 6657107 (.node 1000276183 (.node 9746513703076238119 .leaf .leaf) (.node 7031007008044129049007743326046920813201883089 .leaf .leaf)) (.node 2823475316141 (.node 23544016153451795767343888993083 .leaf .leaf) .leaf)))) (.node 53381 (.node 107719 (.node 615997 (.node 35153837 (.node 288778268353423 .leaf .leaf) (.node 49365576328642855597242207545739848137 .leaf .leaf)) (.node 8680769287 (.node 24713604053652943121633 .leaf .leaf) (.node 391645136407748509489012211671581051441892441019579 .leaf .leaf))) (.node 4192121 (.node 553139273 (.node 533817171740173291 .leaf .leaf) (.node 687922840121662519162813741922740019530791299 .leaf .leaf)) (.node 584862549317 (.node 245236606633546678108784477507 .leaf .leaf) (.node 6975314597715707114085355880039701651744475408820830799739 .leaf .leaf)))) (.node 251897 (.node 1521803 (.node 117254923 (.node 7863350604815351 .leaf .leaf) (.node 245943667352747495184986545324836518907977 .leaf .leaf)) (.node 56701330321 (.node 24743885460204136700786069 .leaf .leaf) (.node 4298167160043173312303446808147809006056345917104523057 .leaf .leaf))) (.node 11995261 (.node 1850847199 (.node 147041156280645981139 .leaf .leaf) (.node 281214014601067102014332209222048084955765767559 .leaf .leaf)) (.node 11395797150553 (.node 1737108787038144605727837994316993 .leaf .leaf) .leaf))))))) (.node 11903 (.node 13757 (.node 16901 (.node 22567 (.node 60779 (.node 311867 (.node 13890277 (.node 15318411279257 .leaf .leaf) (.node 15214884463485754652313365682102697 .leaf .leaf)) (.node 2342617241 (.node 327662124640180740079 .leaf .leaf) (.node 847150021285967908094897080289652778092253760117 .leaf .leaf))) (.node 1815691 (.node 150546287 (.node 17792001876962603 .leaf .leaf) (.node 732494364631653980460803945342360620742539 .leaf .leaf)) (.node 76517824153 (.node 256575613086394504092338969 .leaf .leaf) (.node 26828133068137335054174445692460390968247982341618579999 .leaf .leaf)))) (.node 120391 (.node 760939 (.node 43817227 (.node 542783014225973 .leaf .leaf) (.node 294178077660721098181937815327854424997 .leaf .leaf)) (.node 10524444941 (.node 82190432184597918722111 .leaf .leaf) (.node 3770131281974630236677887814601829717962747294986973 .leaf .leaf))) (.node 5208559 (.node 745434097 (.node 835436691183028079 .leaf .leaf) (.node 3131055535361010126621226066046075903836035259 .leaf .leaf)) (.node 925589507729 (.node 966940242739858427333084533501 .leaf .leaf) (.node 590586068091373812177513240349524270942853084313913563934043 .leaf .leaf))))) (.node 36571 (.node 90529 (.node 522383 (.node 24837691 (.node 78638313176287 .leaf .leaf) (.node 7851405977976255780908302382490644803 .leaf .leaf)) (.node 4995666073 (.node 5676740070131592536587 .leaf .leaf) (.node 1332716656212168091309233036618936500895292340237 .leaf .leaf))) (.node 2941199 (.node 308474533 (.node 110130925534756807 .leaf .leaf) (.node 43250386742704875732748724888041846348164529 .leaf .leaf)) (.node 307143739057 (.node 20295158244902460317341123723 .leaf .leaf) (.node 3673479516788587678348299979275745870325488751864439951809 .leaf .leaf)))) (.node 201209 (.node 1149413 (.node 78115811 (.node 3173680960438823 .leaf .leaf) (.node 39321627672447483305416040069579598382369 .leaf .leaf)) (.node 29436998081 (.node 2894010572882628896434901 .leaf .leaf) (.node 52985016627999854126736512400645213890058753450594259 .leaf .leaf))) (.node 7965073 (.node 1264765823 (.node 20019813202943156221 .leaf .leaf) (.node 33844855911067878567335731446047145673961611937 .leaf .leaf)) (.node 4906359938663 (.node 122207278975718505286668459356851 .leaf .leaf) .leaf))))) (.node 19991 (.node 27077 (.node 72671 (.node 397721 (.node 18954079 (.node 30274865483651 .leaf .leaf) (.node 382075916625253973200104662688434279 .leaf .leaf)) (.node 3458101763 (.node 1396988393075704713989 .leaf .leaf) (.node 1021796261168609173866093556594110821634982233763 .leaf .leaf))) (.node 2425469 (.node 233249309 (.node 47446668849394901 .leaf .leaf) (.node 5811416709361226019198845397969409483352171 .leaf .leaf)) (.node 157086927649 (.node 1906163988871077942891353401 .leaf .leaf) (.node 95057162658330079120427031304730708006056301988731829589 .leaf .leaf)))) (.node 144569 (.node 977861 (.node 62973137 (.node 1352823929145313 .leaf .leaf) (.node 3553979325723560897555058594734791290697 .leaf .leaf)) (.node 15983396987 (.node 605541965152597752556567 .leaf .leaf) (.node 49206718370629257362812048361923870899762707216364073 .leaf .leaf))) (.node 6490007 (.node 944527253 (.node 5368493579100047479 .leaf .leaf) (.node 6191547812503076044410640157459451246935624227 .leaf .leaf)) (.node 2190150705731 (.node 17786831664388385639540609449919 .leaf .leaf) .leaf)))) (.node 48437 (.node 102229 (.node 588937 (.node 31624423 (.node 230006375639231 .leaf .leaf) (.node 42535295865117307933010783281518254563 .leaf .leaf)) (.node 8099528737 (.node 17378612424747184197791 .leaf .leaf) (.node 71903111304519961644673667600884237187329950954007 .leaf .leaf))) (.node 3981871 (.node 497446591 (.node 430016252885302613 .leaf .leaf) (.node 340587800546477393091317221235178527030446129 .leaf .leaf)) (.node 480165172987 (.node 142450036909002040666310342171 .leaf .leaf) (.node 5970999374665520750557441403553694990556242981911870508357 .leaf .leaf)))) (.node 238499 (.node 1469921 (.node 108076481 (.node 6601120450109519 .leaf .leaf) (.node 131509895339504567311053240901850955434299 .leaf .leaf)) (.node 51306139193 (.node 15892208170812217641503507 .leaf .leaf) (.node 2332826336777477263459295873908862214789353107522044989 .leaf .leaf))) (.node 11030377 (.node 1735004021 (.node 76781620189994711279 .leaf .leaf) (.node 166705017661531031193955687826754607028509401377 .leaf .leaf)) (.node 10191607718291 (.node 1076076970450977718132770818562511 .leaf .leaf) .leaf)))))) (.node 15359 (.node 18301 (.node 24671 (.node 66931 (.node 350431 (.node 15984211 (.node 22687463469137 .leaf .leaf) (.node 67499859160952759180258513442188153 .leaf .leaf)) (.node 2815217243 (.node 703338102223690805819 .leaf .leaf) (.node 891280718259938986094961357355814611376202881797 .leaf .leaf))) (.node 2137273 (.node 178502237 (.node 31383304923079969 .leaf .leaf) (.node 2236105726815261281036716043420142316645291 .leaf .leaf)) (.node 109774661873 (.node 538297830472106857983507851 .leaf .leaf) (.node 89505268198814523126404034913056672056001063181066195169 .leaf .leaf)))) (.node 133571 (.node 843779 (.node 50771471 (.node 799679718954247 .leaf .leaf) (.node 825725010435831708313039031614392715597 .leaf .leaf)) (.node 13359629033 (.node 154065536253168576724867 .leaf .leaf) (.node 7409182059091940245285731394330415285487542329288663 .leaf .leaf))) (.node 6069199 (.node 855470669 (.node 2171012209274705371 .leaf .leaf) (.node 4403125952285706460732140665307231893016554969 .leaf .leaf)) (.node 1473859039399 (.node 3984598138852496478132268191607 .leaf .leaf) .leaf)))) (.node 40961 (.node 96997 (.node 541537 (.node 28043339 (.node 130200370244387 .leaf .leaf) (.node 32517557900437579743026533235938081811 .leaf .leaf)) (.node 6168606539 (.node 9015854047051084031111 .leaf .leaf) (.node 9741147228716011441129076369006049152363926603441 .leaf .leaf))) (.node 3621269 (.node 343666133 (.node 226123603246970743 .leaf .leaf) (.node 188479104846723209823667358598277937498002927 .leaf .leaf)) (.node 370495253341 (.node 26614715382880078564464347731 .leaf .leaf) (.node 5142012565554764062932502198935033620128505484137960476619 .leaf .leaf)))) (.node 218137 (.node 1280567 (.node 94550383 (.node 4671654784220119 .leaf .leaf) (.node 83216961706891904625560668094040948931651 .leaf .leaf)) (.node 36792710131 (.node 5775185826970219659920933 .leaf .leaf) (.node 213962770172370010569623507594246243702290284317481559 .leaf .leaf))) (.node 9538619 (.node 1460917541 (.node 45811775923760061863 .leaf .leaf) (.node 87049771555108912402752624214145565602094371611 .leaf .leaf)) (.node 6158325589187 (.node 496183233726077247896981846353559 .leaf .leaf) .leaf))))) (.node 21163 (.node 31121 (.node 81097 (.node 468613 (.node 22232389 (.node 51168588893623 .leaf .leaf) (.node 2421818993927337069060394676207970337 .leaf .leaf)) (.node 4122671023 (.node 2998289317181939761261 .leaf .leaf) (.node 1098124613358727364597469611796977467641247127797 .leaf .leaf))) (.node 2704111 (.node 274734037 (.node 70003345515487673 .leaf .leaf) (.node 18032123632552249139007387044877876430003499 .leaf .leaf)) (.node 218641089871 (.node 7657729047741593877379866353 .leaf .leaf) (.node 444790658929188292343444496041231363368561031168153134283 .leaf .leaf)))) (.node 171673 (.node 1065041 (.node 68871667 (.node 1660996261280483 .leaf .leaf) (.node 24687709534723458649649405033994275583101 .leaf .leaf)) (.node 26403012931 (.node 914835435095086504961593 .leaf .leaf) (.node 51451499412052740156951718626282623358101511816515453 .leaf .leaf))) (.node 6913607 (.node 1110150851 (.node 13853801828247099331 .leaf .leaf) (.node 8131004257044129049238443326046185056527295533 .leaf .leaf)) (.node 3358971223613 (.node 39635089202756291377508064391531 .leaf .leaf) .leaf)))) (.node 55313 (.node 109807 (.node 676147 (.node 37693657 (.node 388257946368031 .leaf .leaf) (.node 128559577115469477788427343074743122537 .leaf .leaf)) (.node 9278191837 (.node 31568841478661126011543 .leaf .leaf) (.node 1106060798500492794385233817756636505233408263388801 .leaf .leaf))) (.node 4603091 (.node 609656783 (.node 639539508572157517 .leaf .leaf) (.node 1084570525064012130609042983580945690633390113 .leaf .leaf)) (.node 644027333419 (.node 364512877053659369139172628453 .leaf .leaf) (.node 15848645757237170332266306025344629951337383026446270255661 .leaf .leaf)))) (.node 270191 (.node 1618853 (.node 124020529 (.node 9628961176269247 .leaf .leaf) (.node 375015121014769190726596621458874826755009 .leaf .leaf)) (.node 60381491897 (.node 71614909241996352434629793 .leaf .leaf) (.node 7083527011799261325852315255188806006056544154674158179 .leaf .leaf))) (.node 12546371 (.node 2061276089 (.node 189711240964973187419 .leaf .leaf) (.node 738436220076210631391020971540609710918963122783 .leaf .leaf)) (.node 12624290218321 (.node 3171174949972725903642141180851651 .leaf .leaf) .leaf)))))))) (.node 11311 (.node 11617 (.node 13313 (.node 16607 (.node 22157 (.node 57139 (.node 303497 (.node 13339049 (.node 14150005449311 .leaf .leaf) (.node 9939319987592939192368240789657597 .leaf .leaf)) (.node 2332385131 (.node 287933248447352722657 .leaf .leaf) (.node 820082259560965931143296165383289379517986965581 .leaf .leaf))) (.node 1777441 (.node 143943133 (.node 16367358473252533 .leaf .leaf) (.node 592394911842094830116181125478061067848489 .leaf .leaf)) (.node 71568172199 (.node 162027553363130703081421369 .leaf .leaf) (.node 15612985689413073033144139281527993977471055207422703689 .leaf .leaf)))) (.node 113123 (.node 752513 (.node 42471139 (.node 471803803763129 .leaf .leaf) (.node 227201521069770027465286480021936578997 .leaf .leaf)) (.node 10322388143 (.node 73923731123071263731963 .leaf .leaf) (.node 1711644233161501114010404713804007052209574105199829 .leaf .leaf))) (.node 5003819 (.node 711457381 (.node 801610004788075277 .leaf .leaf) (.node 2081747115702515440368336548665027795601036563 .leaf .leaf)) (.node 872750100491 (.node 759495629641499735530656457339 .leaf .leaf) (.node 406300682282537239240769099430901456908941416657576657636193 .leaf .leaf))))) (.node 36263 (.node 86083 (.node 506531 (.node 24399517 (.node 70928726920591 .leaf .leaf) (.node 6679811644618555073986863082958286157 .leaf .leaf)) (.node 4847419561 (.node 4195922380217745606727 .leaf .leaf) (.node 1279450955951865465351847807777521178632662154601 .leaf .leaf))) (.node 2886353 (.node 300265111 (.node 100913837510721377 .leaf .leaf) (.node 34868500256167356115193072387816456900113027 .leaf .leaf)) (.node 276726731821 (.node 16343754151965223385826116263 .leaf .leaf) (.node 3496569934529504602494684338350730680438663897489425499633 .leaf .leaf)))) (.node 193201 (.node 1117253 (.node 73047467 (.node 2695887776825993 .leaf .leaf) (.node 33605034158176104758909467448415311981603 .leaf .leaf)) (.node 28827989087 (.node 1898864231536092198962357 .leaf .leaf) (.node 52941083093487340267697967901175525687309434670656757 .leaf .leaf))) (.node 7656379 (.node 1237127369 (.node 18758785807274887511 .leaf .leaf) (.node 11992875179201794783655713706909471566154044469 .leaf .leaf)) (.node 4778087289139 (.node 87725934332209029200953723455443 .leaf .leaf) .leaf))))) (.node 19759 (.node 26573 (.node 71089 (.node 379607 (.node 18353551 (.node 28300010898623 .leaf .leaf) (.node 206475712677002638872947882530013599 .leaf .leaf)) (.node 3262240361 (.node 1057909353524038364191 .leaf .leaf) (.node 966709131554656974514379593194005771020806121009 .leaf .leaf))) (.node 2315057 (.node 227614931 (.node 42607579558669123 .leaf .leaf) (.node 4227390153806060332478933198865870445102769 .leaf .leaf)) (.node 132887911097 (.node 1528253523227350758683215009 .leaf .leaf) (.node 94248016577564898012211056009711567056000594378294235529 .leaf .leaf)))) (.node 142189 (.node 959659 (.node 61657423 (.node 1298733965615467 .leaf .leaf) (.node 2023371337875872408300183510887753768549 .leaf .leaf)) (.node 15653304497 (.node 412562535456815156304343 .leaf .leaf) (.node 48558238414697762367942196275180307866297298788584971 .leaf .leaf))) (.node 6441559 (.node 903900307 (.node 3226157083862130007 .leaf .leaf) (.node 5654373145401696294710020757948338124940090881 .leaf .leaf)) (.node 2121237666481 (.node 11340245085881475540058746834941 .leaf .leaf) .leaf)))) (.node 47947 (.node 101641 (.node 575867 (.node 29938633 (.node 200586841504109 .leaf .leaf) (.node 42535295865117307933005824382244134751 .leaf .leaf)) (.node 7389978187 (.node 16879925521862799786067 .leaf .leaf) (.node 67526891700876709525124959057621843988915095243189 .leaf .leaf))) (.node 3917791 (.node 398682307 (.node 405126234700650443 .leaf .leaf) (.node 263619970464870853137044026323047878778743603 .leaf .leaf)) (.node 430045747303 (.node 114133359626296973124492955159 .leaf .leaf) (.node 5970826323939933890216033317617446599912243900786470092059 .leaf .leaf)))) (.node 236729 (.node 1333583 (.node 102423611 (.node 6056528250061987 .leaf .leaf) (.node 120656355746142189673556076517599221253703 .leaf .leaf)) (.node 46122027097 (.node 14917927705999448643179983 .leaf .leaf) (.node 1629059132143782156335876133290119893552835593742569869 .leaf .leaf))) (.node 10878157 (.node 1653842471 (.node 72323870316563412793 .leaf .leaf) (.node 158841722196287575103963221084465343669528238307 .leaf .leaf)) (.node 7938511622297 (.node 698811648015670834039137342985421 .leaf .leaf) .leaf)))))) (.node 14879 (.node 18131 (.node 24229 (.node 63103 (.node 341647 (.node 14912537 (.node 20117900262121 .leaf .leaf) (.node 66830384570149765500544713497995807 .leaf .leaf)) (.node 2695375607 (.node 541252022258116722493 .leaf .leaf) (.node 889634254774775631708948692963628658556663055143 .leaf .leaf))) (.node 2096569 (.node 172134763 (.node 25809369398784511 .leaf .leaf) (.node 821163821909383688099598786622243755326249 .leaf .leaf)) (.node 102569756659 (.node 409851439274822200023803339 .leaf .leaf) (.node 69940873625113107198098676702664603323386896050373186573 .leaf .leaf)))) (.node 126823 (.node 821759 (.node 50293541 (.node 722168420172449 .leaf .leaf) (.node 707381711065450783124932810088031516949 .leaf .leaf)) (.node 12498026111 (.node 127053354771792292612621 .leaf .leaf) (.node 6502729313044502142838501624634501000001609625299427 .leaf .leaf))) (.node 5734541 (.node 811511279 (.node 1868695550997973493 .leaf .leaf) (.node 4131002074353108734377020038047179756955408801 .leaf .leaf)) (.node 1324882193471 (.node 2575111547327739621558432653131 .leaf .leaf) (.node 785357184119619629307686993281593847629064456953402734996396933 .leaf .leaf))))) (.node 39139 (.node 95603 (.node 540383 (.node 27376289 (.node 109874978114851 .leaf .leaf) (.node 25712037364295126230605480983734757497 .leaf .leaf)) (.node 5590672097 (.node 8219043218459791872211 .leaf .leaf) (.node 8731133256746730441012679218808000572942796218257 .leaf .leaf))) (.node 3245003 (.node 334544897 (.node 190699131366532903 .leaf .leaf) (.node 104027481330834257338743517527903475665758791 .leaf .leaf)) (.node 361696479139 (.node 24879962801173828943775408863 .leaf .leaf) (.node 4216768439008180288781919226126703397357515588003178040571 .leaf .leaf)))) (.node 215693 (.node 1252073 (.node 91395739 (.node 3489144333744703 .leaf .leaf) (.node 72792003066707521782759278487906260837131 .leaf .leaf)) (.node 36516117103 (.node 4718517329239970756362099 .leaf .leaf) (.node 128607570586332717655549532696444849625782344497288773 .leaf .leaf))) (.node 8709221 (.node 1375169129 (.node 34125463857620356049 .leaf .leaf) (.node 86978246948928184579443689514332920133964545497 .leaf .leaf)) (.node 5907494756561 (.node 441805643579262318529590928732357 .leaf .leaf) .leaf))))) (.node 21067 (.node 29759 (.node 79613 (.node 438853 (.node 20937821 (.node 43307843180123 .leaf .leaf) (.node 1640239397783532909534854968244253367 .leaf .leaf)) (.node 3888194081 (.node 2502679794238719474979 .leaf .leaf) (.node 1092202996711732441545456770792152718436794345431 .leaf .leaf))) (.node 2667167 (.node 255680861 (.node 65239441408528741 .leaf .leaf) (.node 16345309013680035746100687594623885577030811 .leaf .leaf)) (.node 190930650577 (.node 2759727715919846766134855447 .leaf .leaf) (.node 406952711788491263933456538549336448145610554109426671393 .leaf .leaf)))) (.node 169307 (.node 1043011 (.node 68268341 (.node 1559095092646921 .leaf .leaf) (.node 24496500767619712037278171793698455764233 .leaf .leaf)) (.node 24096450979 (.node 784410822991498751656807 .leaf .leaf) (.node 50462345162543396743628052580980136731930178877741377 .leaf .leaf))) (.node 6718541 (.node 1094576953 (.node 12845257233997900013 .leaf .leaf) (.node 7504781960039150057079662693141117325908492581 .leaf .leaf)) (.node 3167643989249 (.node 36873094583493540875002768994597 .leaf .leaf) .leaf)))) (.node 54401 (.node 108821 (.node 656587 (.node 36895571 (.node 365092882124381 .leaf .leaf) (.node 60822912176225172610087062845310828523 .leaf .leaf)) (.node 8821006309 (.node 30284080147011708196001 .leaf .leaf) (.node 952805544667643336239846641227455988112990959565101 .leaf .leaf))) (.node 4261183 (.node 564880027 (.node 581426712005950753 .leaf .leaf) (.node 720452355807208441269132167362735205447910557 .leaf .leaf)) (.node 610868086511 (.node 275859016917320138793985446871 .leaf .leaf) (.node 8259926348374830081918108691426389425404508311685656266451 .leaf .leaf)))) (.node 255877 (.node 1535971 (.node 120311129 (.node 9039175040297497 .leaf .leaf) (.node 279833953615900763431366453213144476747401 .leaf .leaf)) (.node 57536004989 (.node 29289881992769217537322789 .leaf .leaf) (.node 6427937788059968786624798540994843933725735043360908639 .leaf .leaf))) (.node 12035869 (.node 1975996817 (.node 176207500352240918761 .leaf .leaf) (.node 584687468121328199919700979479111820768943430237 .leaf .leaf)) (.node 12043858829609 (.node 2260974161613860528194593254145943 .leaf .leaf) .leaf))))))) (.node 12401 (.node 14107 (.node 17239 (.node 23887 (.node 62311 (.node 312841 (.node 14314889 (.node 16055592327767 .leaf .leaf) (.node 44923838556042632272998965863255249 .leaf .leaf)) (.node 2443585433 (.node 359961353577042037763 .leaf .leaf) (.node 849300318873287945326282484351563205501020852451 .leaf .leaf))) (.node 1845577 (.node 156381941 (.node 20943995835181123 .leaf .leaf) (.node 759378079489481076420827811940418548994089 .leaf .leaf)) (.node 80507114801 (.node 305022629017850219339150173 .leaf .leaf) (.node 39152946608367843001315313379951020080172915951780516813 .leaf .leaf)))) (.node 122099 (.node 789377 (.node 44121509 (.node 581075233129609 .leaf .leaf) (.node 296008760233079703446294328895733493587 .leaf .leaf)) (.node 10725625019 (.node 101545712450564767769743 .leaf .leaf) (.node 4545969681672805996876521839824234250400308640082699 .leaf .leaf))) (.node 5270737 (.node 752995417 (.node 1143572834975078381 .leaf .leaf) (.node 3131055535361010126621226066046237223530172661 .leaf .leaf)) (.node 1038265712387 (.node 1077585210359104373690336086271 .leaf .leaf) (.node 1147339425656386565091987686757103135022221131088675456956889 .leaf .leaf))))) (.node 37049 (.node 91529 (.node 525221 (.node 25713733 (.node 84057994150157 .leaf .leaf) (.node 12364087642924945196321451981937359709 .leaf .leaf)) (.node 5091824701 (.node 5777316732324056961647 .leaf .leaf) (.node 1403780175703357752829821611893136116699619689753 .leaf .leaf))) (.node 3052783 (.node 315497093 (.node 122587463521197977 .leaf .leaf) (.node 57138158224249049235760326044127120423204661 .leaf .leaf)) (.node 319667939741 (.node 21436808586871934206828504819 .leaf .leaf) (.node 3715890594080311381888305149003662566638111139366603474043 .leaf .leaf)))) (.node 204791 (.node 1204711 (.node 83751287 (.node 3225840076153831 .leaf .leaf) (.node 46569954891206520938040370920317044856957 .leaf .leaf)) (.node 31308448571 (.node 4040848375437195261920713 .leaf .leaf) (.node 53891855212240318504859944237240935903233397114006341 .leaf .leaf))) (.node 8330507 (.node 1326755737 (.node 22277437216730500759 .leaf .leaf) (.node 41168505012691148171371020409047063515512311557 .leaf .leaf)) (.node 5073657308501 (.node 204807877790507639822970772250801 .leaf .leaf) .leaf))))) (.node 20341 (.node 27733 (.node 74729 (.node 405799 (.node 19627301 (.node 34451552800913 .leaf .leaf) (.node 969196859008174486335948024666352777 .leaf .leaf)) (.node 3639329101 (.node 1581229488522230706407 .leaf .leaf) (.node 1064409938460957780066017723656332475608744048323 .leaf .leaf))) (.node 2523931 (.node 236583323 (.node 51471285274424947 .leaf .leaf) (.node 6303105228174514718033316043380411098902321 .leaf .leaf)) (.node 177906642079 (.node 2351482390917515197496356723 .leaf .leaf) (.node 282057162658300079012042031304738708006057460859410091409 .leaf .leaf)))) (.node 149459 (.node 997651 (.node 63894793 (.node 1428229217027813 .leaf .leaf) (.node 5129867806576776793368518335613997813827 .leaf .leaf)) (.node 18577207367 (.node 625392306429174677180863 .leaf .leaf) (.node 49221743356922831989981050456078615730741411959281071 .leaf .leaf))) (.node 6516463 (.node 979625783 (.node 8981280998151421901 .leaf .leaf) (.node 6805203989759114948045836315196113348013218309 .leaf .leaf)) (.node 2400436382719 (.node 22199238997070727026111955027803 .leaf .leaf) .leaf)))) (.node 49669 (.node 104803 (.node 601021 (.node 33369131 (.node 245995542460961 .leaf .leaf) (.node 47685809665594415399008465416078010883 .leaf .leaf)) (.node 8212783363 (.node 23876047846441865039081 .leaf .leaf) (.node 381635136407738509489012231671581051036844379464553 .leaf .leaf))) (.node 4064407 (.node 543905629 (.node 440363492332603687 .leaf .leaf) (.node 477902455763341673513426865463367693043761239 .leaf .leaf)) (.node 514304059781 (.node 173568023875800373561194200021 .leaf .leaf) (.node 6258313592519692235585266129129595290330480893463299774427 .leaf .leaf)))) (.node 244199 (.node 1490677 (.node 111721703 (.node 7498616647366231 .leaf .leaf) (.node 240348493914131651483144687440480275084353 .leaf .leaf)) (.node 55011043877 (.node 20707097955728102113219811 .leaf .leaf) (.node 3999767528097017627639428564383580515640607719086789497 .leaf .leaf))) (.node 11270393 (.node 1801193117 (.node 94080249149547881603 .leaf .leaf) (.node 253907540544862769632790682079021041277643986793 .leaf .leaf)) (.node 11215504399279 (.node 1091124048061314199606834155321503 .leaf .leaf) .leaf)))))) (.node 15731 (.node 18443 (.node 25183 (.node 67433 (.node 355723 (.node 16179467 (.node 24050628992879 .leaf .leaf) (.node 72692156019487586828501424790726097 .leaf .leaf)) (.node 3009574517 (.node 869653171703173146119 .leaf .leaf) (.node 911039241053770189711596106207994380132047694921 .leaf .leaf))) (.node 2200049 (.node 200150173 (.node 33865681741585493 .leaf .leaf) (.node 2456099747490909266107753200638990574190547 .leaf .leaf)) (.node 117026865833 (.node 790823821103545592004127649 .leaf .leaf) (.node 89505268198814523126404034913056672056001368208612872789 .leaf .leaf)))) (.node 134857 (.node 872549 (.node 52828003 (.node 907455986932549 .leaf .leaf) (.node 1020687531984154668219923824737435656843 .leaf .leaf)) (.node 14789721053 (.node 203622388679525359079533 .leaf .leaf) (.node 39016375878267012857031009747807006000009657751793083 .leaf .leaf))) (.node 6094019 (.node 874262573 (.node 2440811555965030637 .leaf .leaf) (.node 5080748552307802136745348843993289136928441703 .leaf .leaf)) (.node 1604154592559 (.node 5147624513027594403938385486617 .leaf .leaf) .leaf)))) (.node 42073 (.node 99679 (.node 557201 (.node 28812523 (.node 141226413887683 .leaf .leaf) (.node 42535295865117307932925299354618932797 .leaf .leaf)) (.node 6712183211 (.node 10692220723858733481127 .leaf .leaf) (.node 18520629722320703090141150612884692979874598744467 .leaf .leaf))) (.node 3651023 (.node 359726447 (.node 302908106992857829 .leaf .leaf) (.node 207969416335951167080102826337901740844336627 .leaf .leaf)) (.node 386868971383 (.node 33231572403216891821521757473 .leaf .leaf) (.node 5213971286480158870228878240042322426850583566941565093831 .leaf .leaf)))) (.node 223241 (.node 1299491 (.node 100921913 (.node 5626617272684587 .leaf .leaf) (.node 89716205028390781118360803129935642256279 .leaf .leaf)) (.node 38694223619 (.node 7505771248339995461542819 .leaf .leaf) (.node 526005285606870504186984010030552952616329989744366919 .leaf .leaf))) (.node 10095697 (.node 1567836877 (.node 63097278102485637419 .leaf .leaf) (.node 91443085214795976559197222836669197616395797769 .leaf .leaf)) (.node 6775781513269 (.node 598170999854226657083702020767389 .leaf .leaf) .leaf))))) (.node 21323 (.node 31319 (.node 84131 (.node 479209 (.node 22484513 (.node 53047569262139 .leaf .leaf) (.node 2845576099409200360294554130701082741 .leaf .leaf)) (.node 4399392059 (.node 3495984330922328993029 .leaf .leaf) (.node 1191363311676470536570608445922098345197338011879 .leaf .leaf))) (.node 2791783 (.node 278072807 (.node 78857413578710233 .leaf .leaf) (.node 19304092135358559814557564772559073909878797 .leaf .leaf)) (.node 245643173233 (.node 7872503629133652197627348867 .leaf .leaf) (.node 1542703186461395983910165238154273282423217647415195688103 .leaf .leaf)))) (.node 178439 (.node 1074581 (.node 70888061 (.node 1819535962251149 .leaf .leaf) (.node 30096441653941012998719817166430619179747 .leaf .leaf)) (.node 27687919019 (.node 1213667441347455767517389 .leaf .leaf) (.node 51798285608209378241402406395644148570633158511912699 .leaf .leaf))) (.node 7302871 (.node 1117866443 (.node 14616655912092626347 .leaf .leaf) (.node 9031007008044129049007443326046152451144304471 .leaf .leaf)) (.node 3912947976481 (.node 48010298268100305480351105119843 .leaf .leaf) .leaf)))) (.node 56533 (.node 111487 (.node 710207 (.node 39995069 (.node 424792562232407 .leaf .leaf) (.node 170141183460469231731689334680489979421 .leaf .leaf)) (.node 9791958893 (.node 46606153542399205512347 .leaf .leaf) (.node 1339147847721456011406792076007052000314826231718819 .leaf .leaf))) (.node 4802087 (.node 666253661 (.node 750290321648254159 .leaf .leaf) (.node 1362351202185909572365268884940714108121784517 .leaf .leaf)) (.node 792446714197 (.node 428028440604235037393299229587 .leaf .leaf) (.node 30946805937061066428830561183582692686200902300127788960847 .leaf .leaf)))) (.node 286789 (.node 1687559 (.node 131031611 (.node 10882255260529157 .leaf .leaf) (.node 496314401874027565508302488114817964836901 .leaf .leaf)) (.node 62514609851 (.node 80068816604640225174168227 .leaf .leaf) (.node 8488161012341687129791037077710801006055820594113763791 .leaf .leaf))) (.node 12946289 (.node 2124561709 (.node 207093054669846954149 .leaf .leaf) (.node 791266884504211549534616316721499168310855967607 .leaf .leaf)) (.node 12887559690223 (.node 5184641715559272317588598148525027 .leaf .leaf) .leaf))))))))))

private inductive Cert
  | minus (p a : ℕ) (fac : List (ℕ × ℕ × ℕ))
  | plus (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ))
  | comb (p a D u v : ℕ) (fac1 fac2 : List (ℕ × ℕ × ℕ))
  | minus3 (p a t : ℕ) (fac : List (ℕ × ℕ × ℕ))

private def checkFac (idx : ℕ) (fac : List (ℕ × ℕ × ℕ)) : Bool :=
  fac.all (fun x =>
    if x.2.1 = 0 then decide (x.1 < 10000) && smallPrime x.1
    else decide (1 ≤ x.2.1) && decide (x.2.1 < idx) && decide (certTree.getAux 12 x.2.1 = x.1))

private def checkCert (idx : ℕ) : Cert → Bool
  | .minus p a fac =>
    let F := facProd fac
    decide (certTree.getAux 12 idx = p) &&
    decide (3 ≤ p) &&
    decide (p + 1 < 2 ^ 216) &&
    checkFac idx fac &&
    decide ((p - 1) % F = 0) &&
    decide (p < F * F) &&
    decide (powMod p a (p - 1) = 1) &&
    fac.all (fun x => decide (Nat.gcd ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1))
  | .plus p D a b fac =>
    let F := facProd fac
    decide (certTree.getAux 12 idx = p) &&
    decide (3 ≤ p) &&
    decide (p % 2 = 1) &&
    decide (p + 1 < 2 ^ 216) &&
    checkFac idx fac &&
    decide ((p + 1) % F = 0) &&
    decide (p < (F - 1) * (F - 1)) &&
    decide (Nat.gcd D p = 1) &&
    decide ((a * a) % p = (1 + D * (b * b % p)) % p) &&
    decide (qPow p D a b (p + 1) = (1, 0)) &&
    fac.all (fun x =>
      let xy := qPow p D a b ((p + 1) / x.1)
      decide (Nat.gcd ((xy.1 + p - 1) % p) p = 1) || decide (Nat.gcd xy.2 p = 1))
  | .comb p a D u v fac1 fac2 =>
    let F1 := facProd fac1
    let F2 := facProd fac2
    let L := F1 * F2
    let s := p % L
    decide (certTree.getAux 12 idx = p) &&
    decide (3 ≤ p) &&
    decide (p % 2 = 1) &&
    decide (p + 1 < 2 ^ 216) &&
    checkFac idx fac1 &&
    checkFac idx fac2 &&
    decide ((p - 1) % F1 = 0) &&
    decide ((p + 1) % F2 = 0) &&
    decide (F2 % 2 = 1) &&
    decide (p < L * L) &&
    decide (powMod p a (p - 1) = 1) &&
    fac1.all (fun x => decide (Nat.gcd ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1)) &&
    decide (Nat.gcd D p = 1) &&
    decide ((u * u) % p = (1 + D * (v * v % p)) % p) &&
    decide (qPow p D u v (p + 1) = (1, 0)) &&
    fac2.all (fun x =>
      let xy := qPow p D u v ((p + 1) / x.1)
      decide (Nat.gcd ((xy.1 + p - 1) % p) p = 1) || decide (Nat.gcd xy.2 p = 1)) &&
    (decide (s < 2) || decide (s = p) || decide (p % s ≠ 0))
  | .minus3 p a t fac =>
    let F := facProd fac
    let R := (p - 1) / F
    let r := R % F
    let s := R / F
    decide (certTree.getAux 12 idx = p) &&
    decide (3 ≤ p) &&
    decide (p + 1 < 2 ^ 216) &&
    checkFac idx fac &&
    decide ((p - 1) % F = 0) &&
    decide (3 ≤ F) &&
    decide (p < F * F * (F - 1)) &&
    decide (powMod p a (p - 1) = 1) &&
    fac.all (fun x => decide (Nat.gcd ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1)) &&
    (decide (r * r < 4 * s) || (decide (t * t < r * r - 4 * s) && decide (r * r - 4 * s < (t + 1) * (t + 1))))

private def checkCerts : ℕ → List Cert → Bool
  | _, [] => true
  | idx, c :: rest => checkCert idx c && checkCerts (idx + 1) rest

private lemma checkCerts_get (start : ℕ) :
    ∀ (L : List Cert) (i : ℕ) (hi : i < L.length),
      checkCerts start L = true → checkCert (start + i) L[i] = true := by
  intro L
  induction L generalizing start with
  | nil => intro i hi; simp at hi
  | cons c rest ih =>
    intro i hi h
    simp only [checkCerts, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hi' : i < rest.length := by simpa using hi
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start + 1) i hi' h.2

private def certs_0 : List Cert := [
  .minus 10091 2 [(1009,0,1)],
  .minus 10303 2 [(17,0,1),(101,0,1)],
  .minus 10331 2 [(1033,0,1)],
  .minus 10657 5 [(2,0,5),(37,0,1)],
  .minus 10733 2 [(2683,0,1)],
  .minus 10937 2 [(1367,0,1)],
  .minus 11311 2 [(13,0,1),(29,0,1)],
  .minus 11353 2 [(11,0,1),(43,0,1)],
  .minus 11471 3 [(31,0,1),(37,0,1)],
  .minus 11549 2 [(2887,0,1)],
  .minus 11617 2 [(11,0,2)],
  .minus 11681 3 [(2,0,5),(73,0,1)],
  .minus 11903 2 [(541,0,1)],
  .minus 12109 2 [(1009,0,1)],
  .minus 12401 2 [(5,0,2),(31,0,1)],
  .minus 12659 2 [(6329,0,1)],
  .minus 13043 2 [(6521,0,1)],
  .minus 13099 3 [(37,0,1),(59,0,1)],
  .minus 13313 3 [(2,0,10)],
  .minus 13577 2 [(1697,0,1)],
  .minus 13757 2 [(181,0,1)],
  .minus 14083 2 [(2347,0,1)],
  .minus 14107 2 [(2351,0,1)],
  .minus 14207 2 [(7103,0,1)],
  .minus 14347 2 [(797,0,1)],
  .minus 14593 5 [(2,0,8)],
  .minus 14879 2 [(173,0,1)],
  .minus 15131 2 [(17,0,1),(89,0,1)],
  .minus 15359 2 [(1097,0,1)],
  .minus 15583 5 [(7,0,2),(53,0,1)],
  .minus 15731 2 [(11,0,2),(13,0,1)],
  .minus 15749 2 [(127,0,1)],
  .minus 15959 2 [(79,0,1),(101,0,1)],
  .minus 16273 5 [(2,0,4),(113,0,1)],
  .minus 16607 2 [(19,0,2)],
  .minus 16633 2 [(3,0,3),(11,0,1)],
  .minus 16901 2 [(13,0,2)],
  .minus 17041 7 [(2,0,4),(71,0,1)],
  .minus 17239 2 [(13,0,2)],
  .minus 17467 3 [(41,0,1),(71,0,1)],
  .minus 17657 2 [(2207,0,1)],
  .minus 17791 2 [(593,0,1)],
  .minus 18131 2 [(7,0,2),(37,0,1)],
  .minus 18181 2 [(3,0,2),(101,0,1)],
  .minus 18301 2 [(5,0,2),(61,0,1)],
  .minus 18367 2 [(3061,0,1)],
  .minus 18443 2 [(9221,0,1)],
  .minus 18451 3 [(5,0,2),(41,0,1)],
  .minus 18517 2 [(1543,0,1)],
  .minus 18793 3 [(3,0,4),(29,0,1)],
  .minus 19759 2 [(37,0,1),(89,0,1)],
  .minus 19867 2 [(11,0,1),(43,0,1)],
  .minus 19991 2 [(1999,0,1)],
  .minus 20183 2 [(10091,1,1)],
  .minus 20341 2 [(3,0,2),(113,0,1)],
  .minus 20399 2 [(31,0,1),(47,0,1)],
  .minus 20479 2 [(3413,0,1)],
  .minus 20897 2 [(653,0,1)],
  .minus 21067 2 [(3511,0,1)],
  .minus 21149 2 [(311,0,1)],
  .minus 21163 2 [(3527,0,1)],
  .minus 21277 2 [(197,0,1)],
  .minus 21323 2 [(1523,0,1)],
  .minus 21881 2 [(547,0,1)],
  .minus 22091 2 [(47,0,2)],
  .minus 22147 2 [(3691,0,1)],
  .minus 22157 2 [(191,0,1)],
  .minus 22303 2 [(3,0,3),(59,0,1)],
  .minus 22567 2 [(3761,0,1)],
  .minus 23279 3 [(103,0,1),(113,0,1)],
  .minus 23887 2 [(1327,0,1)],
  .minus 23899 2 [(569,0,1)],
  .minus 24061 2 [(401,0,1)],
  .minus 24109 2 [(7,0,2),(41,0,1)],
  .minus 24229 2 [(673,0,1)],
  .minus 24373 2 [(677,0,1)],
  .minus 24671 2 [(2467,0,1)],
  .minus 25153 5 [(2,0,6),(131,0,1)],
  .minus 25183 2 [(1399,0,1)],
  .minus 25633 5 [(2,0,5),(89,0,1)],
  .minus 25771 2 [(859,0,1)],
  .minus 26261 2 [(13,0,1),(101,0,1)],
  .minus 26573 2 [(13,0,1),(73,0,1)],
  .minus 26881 11 [(2,0,8)],
  .minus 27077 2 [(967,0,1)],
  .minus 27691 2 [(13,0,1),(71,0,1)],
  .minus 27733 2 [(2311,0,1)],
  .minus 28751 2 [(5,0,4)],
  .minus 29063 2 [(1321,0,1)],
  .minus 29683 2 [(17,0,1),(97,0,1)],
  .minus 29759 2 [(14879,27,1)],
  .minus 30389 2 [(71,0,1),(107,0,1)],
  .minus 31121 2 [(389,0,1)],
  .minus 31123 2 [(13,0,1),(19,0,1)],
  .minus 31319 2 [(2237,0,1)],
  .minus 31729 2 [(661,0,1)],
  .minus 32321 3 [(2,0,6),(101,0,1)],
  .minus 36191 2 [(11,0,1),(47,0,1)],
  .minus 36263 2 [(18131,43,1)],
  .minus 36389 2 [(827,0,1)],
  .minus 36571 2 [(23,0,1),(53,0,1)],
  .minus 36887 2 [(18443,47,1)],
  .minus 37049 2 [(421,0,1)],
  .minus 37313 3 [(2,0,6),(53,0,1)],
  .minus 37993 2 [(1583,0,1)],
  .minus 38177 2 [(1193,0,1)],
  .minus 39139 2 [(593,0,1)],
  .minus 40847 2 [(1571,0,1)],
  .minus 40961 3 [(2,0,13)],
  .minus 42071 2 [(601,0,1)],
  .minus 42073 2 [(1753,0,1)],
  .minus 42473 2 [(5309,0,1)],
  .minus 43891 2 [(7,0,1),(11,0,1),(19,0,1)],
  .minus 47441 2 [(593,0,1)],
  .minus 47947 2 [(61,0,1),(131,0,1)],
  .minus 48299 2 [(31,0,1),(41,0,1)],
  .minus 48437 2 [(12109,14,1)],
  .minus 49057 5 [(2,0,5),(73,0,1)],
  .minus 49669 2 [(4139,0,1)],
  .minus 51199 3 [(23,0,1),(53,0,1)]
]
private def certs_1 : List Cert := [
  .minus 53381 2 [(17,0,1),(157,0,1)],
  .minus 53923 2 [(19,0,1),(43,0,1)],
  .minus 54401 3 [(2,0,7),(5,0,2)],
  .minus 54679 2 [(701,0,1)],
  .minus 55313 2 [(3457,0,1)],
  .minus 56209 2 [(1171,0,1)],
  .minus 56533 2 [(673,0,1)],
  .minus 56773 2 [(19,0,1),(83,0,1)],
  .minus 56941 2 [(13,0,1),(73,0,1)],
  .minus 56951 2 [(5,0,2),(67,0,1)],
  .minus 57139 2 [(89,0,1),(107,0,1)],
  .minus 59167 2 [(19,0,1),(173,0,1)],
  .minus 60779 2 [(30389,92,1)],
  .minus 62047 2 [(383,0,1)],
  .minus 62311 2 [(31,0,1),(67,0,1)],
  .minus 62327 2 [(2833,0,1)],
  .minus 62603 2 [(277,0,1)],
  .minus 62639 2 [(31319,95,1)],
  .minus 63103 2 [(809,0,1)],
  .minus 65657 2 [(283,0,1)],
  .minus 66931 2 [(23,0,1),(97,0,1)],
  .minus 67181 2 [(3359,0,1)],
  .minus 67433 2 [(8429,0,1)],
  .minus 67601 3 [(5,0,2),(13,0,2)],
  .minus 67993 2 [(2833,0,1)],
  .minus 68611 2 [(2287,0,1)],
  .minus 71089 2 [(1481,0,1)],
  .minus 71983 2 [(31,0,1),(43,0,1)],
  .minus 72671 2 [(13,0,2),(43,0,1)],
  .minus 73379 2 [(1931,0,1)],
  .minus 74729 2 [(9341,0,1)],
  .minus 75041 3 [(2,0,5),(67,0,1)],
  .minus 77153 2 [(2411,0,1)],
  .minus 77351 3 [(5,0,2),(17,0,1)],
  .minus 79613 2 [(1531,0,1)],
  .minus 80447 2 [(29,0,1),(73,0,1)],
  .minus 81097 2 [(31,0,1),(109,0,1)],
  .minus 82981 2 [(461,0,1)],
  .minus 84131 2 [(47,0,1),(179,0,1)],
  .minus 84559 2 [(829,0,1)],
  .minus 84653 2 [(21163,61,1)],
  .minus 84793 2 [(3533,0,1)],
  .minus 86083 2 [(14347,25,1)],
  .minus 86297 2 [(23,0,1),(67,0,1)],
  .minus 90529 7 [(2,0,5),(41,0,1)],
  .minus 91127 2 [(23,0,1),(283,0,1)],
  .minus 91529 2 [(673,0,1)],
  .minus 91921 2 [(383,0,1)],
  .minus 92077 2 [(7673,0,1)],
  .minus 95393 3 [(2,0,5),(271,0,1)],
  .minus 95603 2 [(3677,0,1)],
  .minus 95723 2 [(19,0,1),(229,0,1)],
  .minus 96997 2 [(59,0,1),(137,0,1)],
  .minus 98443 2 [(1823,0,1)],
  .minus 99679 2 [(449,0,1)],
  .minus 100613 2 [(25153,78,1)],
  .minus 100733 2 [(25183,79,1)],
  .minus 101203 2 [(101,0,1),(167,0,1)],
  .minus 101641 13 [(2,0,3),(11,0,2)],
  .minus 101749 2 [(61,0,1),(139,0,1)],
  .minus 102229 2 [(1217,0,1)],
  .minus 103471 2 [(3449,0,1)],
  .minus 104803 2 [(17467,40,1)],
  .minus 106277 2 [(163,0,2)],
  .minus 107719 2 [(1381,0,1)],
  .minus 108061 2 [(1801,0,1)],
  .minus 108821 2 [(5441,0,1)],
  .minus 109229 2 [(47,0,1),(83,0,1)],
  .minus 109807 2 [(18301,45,1)],
  .minus 110933 2 [(27733,87,1)],
  .minus 111487 2 [(1093,0,1)],
  .minus 112691 2 [(59,0,1),(191,0,1)],
  .minus 112921 2 [(941,0,1)],
  .minus 113111 2 [(11311,7,1)],
  .minus 113123 2 [(347,0,1)],
  .minus 113903 2 [(56951,130,1)],
  .minus 120391 2 [(4013,0,1)],
  .minus 121061 2 [(6053,0,1)],
  .minus 122099 2 [(1489,0,1)],
  .minus 122509 2 [(41,0,1),(83,0,1)],
  .minus 124339 2 [(23,0,1),(53,0,1)],
  .minus 124493 2 [(31123,94,1)],
  .minus 126823 2 [(919,0,1)],
  .minus 132173 2 [(173,0,1),(191,0,1)],
  .minus 133571 2 [(19,0,2),(37,0,1)],
  .minus 134363 2 [(67181,142,1)],
  .minus 134857 2 [(1873,0,1)],
  .minus 135209 2 [(16901,37,1)],
  .minus 138629 2 [(4951,0,1)],
  .minus 139439 2 [(31,0,1),(173,0,1)],
  .minus 142189 2 [(17,0,2),(41,0,1)],
  .minus 142789 2 [(73,0,1),(163,0,1)],
  .minus 144569 2 [(1063,0,1)],
  .minus 147197 2 [(751,0,1)],
  .minus 149459 2 [(74729,151,1)],
  .minus 150083 2 [(75041,152,1)],
  .minus 154589 2 [(5521,0,1)],
  .minus 157411 2 [(3,0,3),(53,0,1)],
  .minus 169307 2 [(84653,161,1)],
  .minus 169607 2 [(619,0,1)],
  .minus 171673 2 [(23,0,1),(311,0,1)],
  .minus 171827 2 [(1621,0,1)],
  .minus 178439 2 [(6863,0,1)],
  .minus 184309 2 [(15359,29,1)],
  .minus 184721 2 [(2309,0,1)],
  .minus 190787 2 [(95393,170,1)],
  .minus 193201 2 [(5,0,2),(23,0,1)],
  .minus 199921 3 [(7,0,2),(17,0,1)],
  .minus 201209 2 [(3593,0,1)],
  .minus 202493 2 [(31,0,1),(71,0,1)],
  .minus 204791 2 [(20479,57,1)],
  .minus 209939 2 [(2837,0,1)],
  .minus 211493 2 [(1429,0,1)],
  .minus 215681 3 [(2,0,7),(337,0,1)],
  .minus 215693 2 [(53923,122,1)],
  .minus 217643 2 [(108821,187,1)],
  .minus 218137 2 [(61,0,1),(149,0,1)],
  .minus 221723 2 [(1879,0,1)],
  .minus 223241 2 [(5581,0,1)],
  .minus 225061 2 [(11,0,2),(31,0,1)]
]
private def certs_2 : List Cert := [
  .minus 225671 2 [(22567,69,1)],
  .minus 226609 2 [(4721,0,1)],
  .minus 236729 2 [(127,0,1),(233,0,1)],
  .minus 238207 2 [(37,0,2)],
  .minus 238499 2 [(9173,0,1)],
  .minus 244087 2 [(2393,0,1)],
  .minus 244199 2 [(122099,199,1)],
  .minus 247001 2 [(5,0,3),(19,0,1)],
  .minus 251897 2 [(37,0,2)],
  .minus 254557 2 [(2357,0,1)],
  .minus 255877 2 [(21323,63,1)],
  .minus 260339 2 [(19,0,1),(31,0,1)],
  .minus 270191 2 [(659,0,1)],
  .minus 272651 2 [(5,0,2),(41,0,1)],
  .minus 286789 2 [(23899,72,1)],
  .minus 287849 2 [(3271,0,1)],
  .minus 287933 2 [(71983,148,1)],
  .minus 302171 2 [(41,0,1),(67,0,1)],
  .minus 303497 2 [(643,0,1)],
  .minus 311653 2 [(787,0,1)],
  .minus 311867 2 [(29,0,1),(283,0,1)],
  .minus 312677 2 [(859,0,1)],
  .minus 312841 2 [(11,0,1),(79,0,1)],
  .minus 318077 2 [(7229,0,1)],
  .minus 326617 2 [(31,0,1),(439,0,1)],
  .minus 340793 2 [(1039,0,1)],
  .minus 341647 2 [(56941,129,1)],
  .minus 347621 2 [(13,0,1),(191,0,1)],
  .minus 350431 2 [(11681,12,1)],
  .minus 354353 2 [(22147,66,1)],
  .minus 355723 2 [(101,0,1),(587,0,1)],
  .minus 375341 2 [(7,0,2),(383,0,1)],
  .minus 376097 3 [(2,0,5),(73,0,1)],
  .minus 377291 2 [(1301,0,1)],
  .minus 379607 2 [(3217,0,1)],
  .minus 388351 2 [(863,0,1)],
  .minus 397721 2 [(61,0,1),(163,0,1)],
  .minus 404713 2 [(11,0,1),(73,0,1)],
  .minus 405799 2 [(1439,0,1)],
  .minus 415963 2 [(7703,0,1)],
  .minus 422077 2 [(2069,0,1)],
  .minus 435287 2 [(217643,236,1)],
  .minus 438853 2 [(36571,101,1)],
  .minus 448843 2 [(239,0,1),(313,0,1)],
  .minus 468613 2 [(4339,0,1)],
  .minus 477469 2 [(4421,0,1)],
  .minus 479209 2 [(41,0,1),(487,0,1)],
  .minus 498163 2 [(29,0,1),(409,0,1)],
  .minus 503969 2 [(15749,32,1)],
  .minus 504853 2 [(42071,110,1)],
  .minus 506531 2 [(37,0,3)],
  .minus 520679 2 [(260339,252,1)],
  .minus 522383 2 [(37313,104,1)],
  .minus 522829 2 [(47,0,1),(103,0,1)],
  .minus 525221 2 [(26261,82,1)],
  .minus 526951 2 [(1171,0,1)],
  .minus 536051 2 [(71,0,1),(151,0,1)],
  .minus 539533 2 [(2141,0,1)],
  .minus 540383 2 [(270191,253,1)],
  .minus 540809 2 [(67601,144,1)],
  .minus 541537 2 [(5641,0,1)],
  .minus 549551 2 [(29,0,1),(379,0,1)],
  .minus 557201 2 [(5,0,2),(199,0,1)],
  .minus 558611 2 [(4297,0,1)],
  .minus 575699 2 [(287849,256,1)],
  .minus 575717 2 [(883,0,1)],
  .minus 575867 2 [(287933,257,1)],
  .minus 583391 2 [(227,0,1),(257,0,1)],
  .minus 588937 2 [(53,0,1),(463,0,1)],
  .minus 594091 2 [(23,0,1),(41,0,1)],
  .minus 601021 2 [(3,0,4),(53,0,1)],
  .minus 606443 2 [(15959,33,1)],
  .minus 615997 2 [(71,0,1),(241,0,1)],
  .minus 631549 2 [(53,0,1),(331,0,1)],
  .minus 656587 2 [(3,0,5),(193,0,1)],
  .minus 675929 2 [(7681,0,1)],
  .minus 676147 2 [(112691,192,1)],
  .minus 684053 2 [(5897,0,1)],
  .minus 710207 2 [(7247,0,1)],
  .minus 730399 2 [(43,0,1),(149,0,1)],
  .minus 732233 2 [(91529,167,1)],
  .minus 737413 2 [(29,0,1),(163,0,1)],
  .minus 752513 2 [(5879,0,1)],
  .minus 760901 2 [(1087,0,1)],
  .minus 760939 2 [(126823,203,1)],
  .minus 769159 2 [(19,0,1),(173,0,1)],
  .minus 789377 3 [(2,0,7),(881,0,1)],
  .minus 798799 2 [(7,0,2),(19,0,1)],
  .minus 803813 2 [(1951,0,1)],
  .minus 809143 2 [(134857,207,1)],
  .minus 821759 2 [(79,0,1),(743,0,1)],
  .minus 827923 2 [(3209,0,1)],
  .minus 843779 2 [(23,0,1),(83,0,1)],
  .minus 863047 2 [(47947,115,1)],
  .minus 872549 2 [(218137,237,1)],
  .minus 915049 2 [(71,0,1),(179,0,1)],
  .minus 919811 2 [(1559,0,1)],
  .minus 920833 5 [(2,0,8),(109,0,1)],
  .minus 959659 2 [(73,0,1),(313,0,1)],
  .minus 961861 3 [(17,0,1),(23,0,1),(41,0,1)],
  .minus 977861 2 [(3761,0,1)],
  .minus 978049 11 [(2,0,7),(283,0,1)],
  .minus 997651 2 [(3,0,3),(739,0,1)],
  .minus 1007939 2 [(503969,289,1)],
  .minus 1034639 2 [(131,0,1),(359,0,1)],
  .minus 1040581 2 [(41,0,1),(47,0,1)],
  .minus 1043011 2 [(3863,0,1)],
  .minus 1044767 2 [(522383,293,1)],
  .minus 1065041 2 [(13313,19,1)],
  .minus 1073593 2 [(31,0,1),(37,0,1)],
  .minus 1074581 2 [(4133,0,1)],
  .minus 1080767 2 [(540383,299,1)],
  .minus 1084429 2 [(3347,0,1)],
  .minus 1112093 2 [(9587,0,1)],
  .minus 1117253 2 [(7549,0,1)],
  .minus 1136227 2 [(2081,0,1)],
  .minus 1149413 2 [(151,0,1),(173,0,1)],
  .minus 1151471 2 [(113,0,1),(1019,0,1)],
  .minus 1204711 2 [(3089,0,1)],
  .minus 1237939 2 [(59,0,1),(269,0,1)]
]
private def certs_3 : List Cert := [
  .minus 1242977 3 [(2,0,5),(179,0,1)],
  .minus 1246073 2 [(41,0,1),(131,0,1)],
  .minus 1252073 2 [(2953,0,1)],
  .minus 1254637 2 [(11617,11,1)],
  .minus 1280567 2 [(73,0,1),(179,0,1)],
  .minus 1281257 2 [(9421,0,1)],
  .minus 1299491 2 [(4481,0,1)],
  .minus 1304419 2 [(7013,0,1)],
  .minus 1306367 2 [(9749,0,1)],
  .minus 1324061 2 [(239,0,1),(277,0,1)],
  .minus 1333583 2 [(61,0,1),(643,0,1)],
  .minus 1379867 2 [(3467,0,1)],
  .minus 1469921 2 [(9187,0,1)],
  .minus 1470493 2 [(40847,108,1)],
  .minus 1490677 2 [(23,0,1),(491,0,1)],
  .minus 1513271 2 [(13757,21,1)],
  .minus 1521803 2 [(760901,324,1)],
  .minus 1534019 2 [(683,0,1),(1123,0,1)],
  .minus 1535971 2 [(51199,120,1)],
  .minus 1591753 2 [(2287,0,1)],
  .minus 1618853 2 [(404713,278,1)],
  .minus 1647953 2 [(127,0,1),(811,0,1)],
  .minus 1687559 2 [(843779,333,1)],
  .minus 1735753 2 [(2333,0,1)],
  .minus 1754891 2 [(1553,0,1)],
  .minus 1772213 2 [(173,0,1),(197,0,1)],
  .minus 1777441 11 [(2,0,5),(23,0,2)],
  .minus 1809551 2 [(36191,98,1)],
  .minus 1815691 2 [(2087,0,1)],
  .minus 1818923 2 [(173,0,1),(751,0,1)],
  .minus 1845577 2 [(25633,80,1)],
  .minus 1852699 2 [(43,0,2)],
  .minus 1881223 2 [(47,0,1),(953,0,1)],
  .minus 1952627 2 [(13,0,2),(109,0,1)],
  .minus 2096569 2 [(37,0,1),(787,0,1)],
  .minus 2117971 2 [(101,0,1),(233,0,1)],
  .minus 2137273 2 [(43,0,1),(109,0,1)],
  .minus 2187629 2 [(53,0,1),(607,0,1)],
  .minus 2200049 2 [(7237,0,1)],
  .minus 2226041 2 [(29,0,1),(101,0,1)],
  .minus 2273477 2 [(443,0,1),(1283,0,1)],
  .minus 2310767 2 [(16273,34,1)],
  .minus 2315057 2 [(257,0,1),(563,0,1)],
  .minus 2368417 2 [(24671,77,1)],
  .minus 2425469 2 [(5563,0,1)],
  .minus 2501327 2 [(7489,0,1)],
  .minus 2523931 2 [(84131,159,1)],
  .minus 2630839 2 [(62639,138,1)],
  .minus 2633321 2 [(43,0,1),(1531,0,1)],
  .minus 2648123 2 [(1324061,370,1)],
  .minus 2667167 2 [(1333583,371,1)],
  .minus 2683463 2 [(36263,99,1)],
  .minus 2704111 2 [(3919,0,1)],
  .minus 2704841 2 [(3559,0,1)],
  .minus 2791783 2 [(22157,67,1)],
  .minus 2829061 2 [(13,0,2),(31,0,1)],
  .minus 2847181 2 [(6779,0,1)],
  .minus 2874481 2 [(29,0,1),(59,0,1)],
  .minus 2886353 2 [(25771,81,1)],
  .minus 2939347 2 [(2677,0,1)],
  .minus 2941199 2 [(113123,195,1)],
  .minus 2952197 2 [(56773,128,1)],
  .minus 3052783 2 [(56533,127,1)],
  .minus 3105857 2 [(3733,0,1)],
  .minus 3139681 7 [(2,0,5),(211,0,1)],
  .minus 3223043 2 [(20399,56,1)],
  .minus 3245003 2 [(4649,0,1)],
  .minus 3254393 2 [(331,0,1),(1229,0,1)],
  .minus 3621269 2 [(283,0,1),(457,0,1)],
  .minus 3626951 2 [(17,0,2),(251,0,1)],
  .minus 3651023 2 [(73,0,1),(1471,0,1)],
  .minus 3692527 2 [(16633,36,1)],
  .minus 3749021 2 [(17041,38,1)],
  .minus 3888571 2 [(18517,49,1)],
  .minus 3917791 2 [(101,0,1),(431,0,1)],
  .minus 3935821 2 [(9371,0,1)],
  .minus 3981871 2 [(151,0,1),(293,0,1)],
  .minus 3998639 2 [(53,0,1),(317,0,1)],
  .minus 4064407 2 [(5171,0,1)],
  .minus 4123849 2 [(171827,222,1)],
  .minus 4192121 2 [(104803,183,1)],
  .minus 4235557 2 [(19,0,1),(1429,0,1)],
  .minus 4261183 2 [(2269,0,1)],
  .minus 4538563 2 [(108061,186,1)],
  .minus 4603091 2 [(27077,85,1)],
  .minus 4612343 2 [(3079,0,1)],
  .minus 4802087 2 [(73,0,1),(1061,0,1)],
  .minus 4838681 2 [(11,0,1),(1571,0,1)],
  .minus 4951757 2 [(1237939,360,1)],
  .minus 4979393 2 [(11,0,2),(643,0,1)],
  .minus 5003819 2 [(13099,18,1)],
  .minus 5102953 2 [(149,0,1),(1427,0,1)],
  .minus 5208559 2 [(41,0,1),(683,0,1)],
  .minus 5250683 2 [(90529,165,1)],
  .minus 5270737 2 [(109807,189,1)],
  .minus 5531129 2 [(36389,100,1)],
  .minus 5631013 2 [(3067,0,1)],
  .minus 5687767 2 [(41,0,1),(367,0,1)],
  .minus 5734541 2 [(40961,109,1)],
  .minus 5881973 2 [(1470493,374,1)],
  .minus 6069199 2 [(503,0,1),(2011,0,1)],
  .minus 6069941 2 [(303497,259,1)],
  .minus 6094019 2 [(435287,282,1)],
  .minus 6105997 2 [(4349,0,1)],
  .minus 6157741 2 [(6037,0,1)],
  .minus 6243487 2 [(1040581,346,1)],
  .minus 6441559 2 [(1073593,350,1)],
  .minus 6450107 2 [(14593,26,1)],
  .minus 6490007 2 [(3245003,427,1)],
  .minus 6506177 2 [(277,0,1),(367,0,1)],
  .minus 6516463 2 [(4327,0,1)],
  .minus 6635777 3 [(2,0,8),(23,0,2)],
  .minus 6657107 2 [(239,0,1),(733,0,1)],
  .minus 6658051 2 [(5,0,2),(373,0,1)],
  .minus 6718541 2 [(5507,0,1)],
  .minus 6794929 2 [(3,0,4),(107,0,1)],
  .minus 6913607 2 [(7,0,2),(79,0,1)],
  .minus 7277317 2 [(606443,312,1)],
  .minus 7302871 2 [(53,0,1),(1531,0,1)],
  .minus 7373369 2 [(179,0,1),(271,0,1)]
]
private def certs_4 : List Cert := [
  .minus 7397539 2 [(20897,58,1)],
  .minus 7631969 2 [(238499,245,1)],
  .minus 7656379 2 [(109,0,1),(509,0,1)],
  .minus 7774709 2 [(6917,0,1)],
  .minus 7965073 2 [(55313,125,1)],
  .minus 8182073 2 [(701,0,1),(1459,0,1)],
  .minus 8330507 2 [(134363,206,1)],
  .minus 8564653 2 [(3259,0,1)],
  .minus 8568737 2 [(11,0,2),(2213,0,1)],
  .minus 8596649 2 [(1074581,351,1)],
  .minus 8709221 2 [(19,0,1),(41,0,1),(43,0,1)],
  .minus 9224687 2 [(4612343,446,1)],
  .minus 9538619 2 [(79,0,1),(827,0,1)],
  .minus 9896479 2 [(31121,93,1)],
  .minus 10095697 2 [(5393,0,1)],
  .minus 10342139 2 [(47441,114,1)],
  .minus 10410083 2 [(37993,105,1)],
  .minus 10640501 2 [(5,0,3),(1637,0,1)],
  .minus 10878157 2 [(302171,258,1)],
  .minus 10988893 2 [(101749,180,1)],
  .minus 11030377 2 [(65657,140,1)],
  .minus 11201041 2 [(47,0,1),(331,0,1)],
  .minus 11270393 2 [(28751,88,1)],
  .minus 11362271 2 [(1136227,356,1)],
  .minus 11995261 2 [(199921,228,1)],
  .minus 11999461 2 [(18181,44,1)],
  .minus 12035869 2 [(77153,153,1)],
  .minus 12452149 2 [(113,0,1),(3061,0,1)],
  .minus 12546371 2 [(1254637,364,1)],
  .minus 12784043 2 [(1831,0,1),(3491,0,1)],
  .minus 12946289 2 [(809143,330,1)],
  .minus 13103161 2 [(19,0,1),(821,0,1)],
  .minus 13141517 2 [(7841,0,1)],
  .minus 13150567 2 [(13,0,2),(131,0,1)],
  .minus 13339049 2 [(15583,30,1)],
  .minus 13695151 2 [(13043,17,1)],
  .minus 13890277 2 [(241,0,1),(1601,0,1)],
  .minus 14031089 2 [(421,0,1),(2083,0,1)],
  .minus 14314889 2 [(107,0,1),(2389,0,1)],
  .minus 14413409 2 [(4373,0,1)],
  .minus 14905687 2 [(7937,0,1)],
  .minus 14906209 2 [(43,0,1),(157,0,1)],
  .minus 14912537 2 [(47,0,1),(2333,0,1)],
  .minus 15126973 2 [(101,0,1),(1783,0,1)],
  .minus 15984211 2 [(48437,117,1)],
  .minus 16125107 2 [(132173,204,1)],
  .minus 16179467 2 [(6781,0,1)],
  .minus 16223087 2 [(737413,322,1)],
  .minus 16433077 2 [(124493,202,1)],
  .minus 17124973 2 [(62047,134,1)],
  .minus 18353551 2 [(31,0,1),(3947,0,1)],
  .minus 18396221 2 [(919811,337,1)],
  .minus 18954079 2 [(22091,65,1)],
  .minus 19520881 2 [(163,0,1),(499,0,1)],
  .minus 19627301 3 [(5,0,2),(2549,0,1)],
  .minus 19883137 5 [(2,0,7),(569,0,1)],
  .minus 20562631 2 [(62311,135,1)],
  .minus 20894417 2 [(293,0,1),(4457,0,1)],
  .minus 20937821 2 [(23,0,2),(1979,0,1)],
  .minus 21059273 2 [(202493,230,1)],
  .minus 22232389 2 [(1852699,392,1)],
  .minus 22285363 2 [(59,0,2),(97,0,1)],
  .minus 22484513 2 [(24229,75,1)],
  .minus 23071331 2 [(8329,0,1)],
  .minus 23626321 2 [(98443,174,1)],
  .minus 24143059 2 [(379,0,1),(3539,0,1)],
  .minus 24399517 2 [(1201,0,1),(1693,0,1)],
  .minus 24423989 2 [(6105997,464,1)],
  .minus 24837691 2 [(827923,332,1)],
  .minus 25152937 2 [(24373,76,1)],
  .minus 25713733 2 [(83,0,1),(2347,0,1)],
  .minus 26263481 2 [(656587,315,1)],
  .minus 26628857 2 [(929,0,1),(3583,0,1)],
  .minus 27179717 2 [(6794929,476,1)],
  .minus 27376289 2 [(283,0,1),(3023,0,1)],
  .minus 27974249 2 [(53,0,1),(3881,0,1)],
  .minus 28043339 2 [(23887,71,1)],
  .minus 28752541 2 [(479209,287,1)],
  .minus 28812523 2 [(4802087,447,1)],
  .minus 29522299 2 [(8053,0,1)],
  .minus 29594687 2 [(7043,0,1)],
  .minus 29833429 2 [(911,0,1),(2729,0,1)],
  .minus 29938633 2 [(73379,150,1)],
  .minus 30945191 2 [(9349,0,1)],
  .minus 31624423 2 [(5270737,455,1)],
  .minus 33312683 2 [(1281257,366,1)],
  .minus 33369131 2 [(10331,3,1)],
  .minus 33477713 2 [(673,0,1),(3109,0,1)],
  .minus 35153837 2 [(10303,2,1)],
  .minus 36523733 2 [(1304419,368,1)],
  .minus 36895571 2 [(1733,0,1),(2129,0,1)],
  .minus 37676173 2 [(3139681,425,1)],
  .minus 37693657 2 [(13,0,1),(523,0,1)],
  .minus 38963213 2 [(31729,96,1)],
  .minus 39995069 2 [(151,0,1),(2879,0,1)],
  .minus 40742423 2 [(21881,64,1)],
  .minus 41481073 2 [(3,0,5),(227,0,1)],
  .minus 41875643 2 [(20937821,539,1)],
  .minus 42471139 2 [(244087,246,1)],
  .minus 43546913 2 [(59167,132,1)],
  .minus 43817227 2 [(7302871,479,1)],
  .minus 43955573 2 [(10988893,500,1)],
  .minus 44121509 2 [(11030377,501,1)],
  .minus 44163551 2 [(18793,50,1)],
  .minus 46980181 3 [(17,0,1),(1181,0,1)],
  .minus 47570881 2 [(7079,0,1)],
  .minus 50293541 2 [(7883,0,1)],
  .minus 50529833 2 [(353,0,1),(617,0,1)],
  .minus 50771471 2 [(21067,59,1)],
  .minus 51736147 2 [(113,0,1),(991,0,1)],
  .minus 52828003 2 [(757,0,1),(3877,0,1)],
  .minus 59015603 2 [(1735753,384,1)],
  .minus 60222817 2 [(67,0,1),(3121,0,1)],
  .minus 61571407 2 [(789377,327,1)],
  .minus 61657423 2 [(354353,270,1)],
  .minus 61708573 2 [(59,0,1),(1709,0,1)],
  .minus 62973137 2 [(3935821,436,1)],
  .minus 63358037 2 [(347,0,1),(6521,0,1)],
  .minus 63894793 2 [(204791,231,1)],
  .minus 66398971 2 [(201209,229,1)]
]
private def certs_5 : List Cert := [
  .minus 66782449 2 [(154589,217,1)],
  .minus 67517453 2 [(15731,31,1)],
  .minus 68268341 2 [(89,0,1),(5479,0,1)],
  .minus 68773193 2 [(8596649,490,1)],
  .minus 68871667 2 [(54401,123,1)],
  .minus 69384251 2 [(5,0,3),(577,0,1)],
  .minus 70888061 2 [(1193,0,1),(2971,0,1)],
  .minus 71793223 2 [(86083,163,1)],
  .minus 72091141 2 [(109229,188,1)],
  .minus 73045877 2 [(80447,156,1)],
  .minus 73047467 2 [(36523733,570,1)],
  .minus 75929537 2 [(761,0,1),(1559,0,1)],
  .minus 78115811 2 [(10657,4,1)],
  .minus 78932797 2 [(111487,191,1)],
  .minus 83751287 2 [(41875643,578,1)],
  .minus 85916533 2 [(71,0,1),(7757,0,1)],
  .minus 87911147 2 [(43955573,582,1)],
  .minus 88831733 2 [(103,0,1),(1153,0,1)],
  .minus 91395739 2 [(38177,106,1)],
  .minus 92641037 2 [(487,0,1),(2503,0,1)],
  .minus 94550383 2 [(173,0,1),(349,0,1)],
  .minus 97587067 2 [(37049,103,1)],
  .minus 100921913 2 [(138629,209,1)],
  .minus 101352347 2 [(2667167,411,1)],
  .minus 101542943 2 [(50771471,589,1)],
  .minus 101967373 2 [(23,0,1),(9473,0,1)],
  .minus 102423611 2 [(95723,172,1)],
  .minus 107564711 2 [(977861,341,1)],
  .minus 108076481 2 [(19867,52,1)],
  .minus 110121307 2 [(18353551,531,1)],
  .minus 111721703 2 [(91127,166,1)],
  .minus 116176591 2 [(18181,44,1)],
  .minus 117254923 2 [(26881,84,1)],
  .minus 118090477 2 [(468613,285,1)],
  .minus 120311129 2 [(1327,0,1),(1619,0,1)],
  .minus 123499801 2 [(68611,146,1)],
  .minus 124020529 2 [(151,0,1),(241,0,1)],
  .minus 125757113 2 [(61,0,1),(461,0,1)],
  .minus 131031611 2 [(13103161,512,1)],
  .minus 135071659 2 [(2501327,406,1)],
  .minus 136951511 2 [(13695151,516,1)],
  .minus 140548901 2 [(17791,42,1)],
  .minus 143943133 2 [(11995261,505,1)],
  .minus 144279151 2 [(961861,340,1)],
  .minus 150546287 2 [(199,0,1),(251,0,1)],
  .minus 154640921 2 [(79,0,1),(6991,0,1)],
  .minus 156381941 2 [(54679,124,1)],
  .minus 163122649 2 [(522829,294,1)],
  .minus 163380179 2 [(47,0,1),(5813,0,1)],
  .minus 168373069 2 [(14031089,518,1)],
  .minus 172134763 2 [(109,0,1),(6121,0,1)],
  .minus 175784159 2 [(1277,0,1),(6257,0,1)],
  .minus 178502237 2 [(57139,131,1)],
  .minus 179137697 2 [(22303,68,1)],
  .minus 200150173 2 [(82981,158,1)],
  .minus 202716469 2 [(5631013,457,1)],
  .minus 204457289 2 [(3651023,431,1)],
  .minus 214418273 2 [(337,0,2)],
  .minus 227614931 2 [(42073,111,1)],
  .minus 229461059 2 [(99679,175,1)],
  .minus 233249309 2 [(798799,328,1)],
  .minus 236255543 2 [(236729,243,1)],
  .minus 236583323 2 [(16607,35,1)],
  .minus 236704591 2 [(1259,0,1),(2089,0,1)],
  .minus 246834293 2 [(61708573,596,1)],
  .minus 251516327 2 [(7397539,481,1)],
  .minus 255680861 2 [(12784043,510,1)],
  .minus 271031987 2 [(169607,220,1)],
  .minus 274734037 2 [(113903,196,1)],
  .minus 276185461 2 [(4603091,445,1)],
  .minus 278072807 2 [(549551,302,1)],
  .minus 278659853 2 [(215681,234,1)],
  .minus 288257699 2 [(863047,334,1)],
  .minus 298250741 2 [(14912537,523,1)],
  .minus 300265111 2 [(1112093,354,1)],
  .minus 303963733 2 [(37,0,1),(43,0,1),(61,0,1)],
  .minus 308474533 2 [(8568737,489,1)],
  .minus 313629149 2 [(11201041,502,1)],
  .minus 315497093 2 [(2,0,2),(6151,0,1)],
  .minus 319976957 2 [(150083,216,1)],
  .minus 326360053 2 [(1103,0,1),(8219,0,1)],
  .minus 328034621 2 [(18367,46,1)],
  .minus 334544897 3 [(2,0,14),(2917,0,1)],
  .minus 340259693 2 [(5003819,451,1)],
  .minus 343666133 2 [(85916533,616,1)],
  .minus 350035937 2 [(575717,306,1)],
  .minus 359726447 2 [(487,0,1),(1627,0,1)],
  .minus 380389117 2 [(3229,0,1),(9817,0,1)],
  .minus 389090629 2 [(3,0,6),(167,0,1)],
  .minus 395610491 2 [(883,0,1),(4073,0,1)],
  .minus 398682307 2 [(103,0,1),(113,0,1),(173,0,1)],
  .minus 408914579 2 [(204457289,657,1)],
  .minus 497446591 2 [(71,0,1),(4969,0,1)],
  .minus 511938121 2 [(39139,107,1)],
  .minus 543905629 2 [(340793,266,1)],
  .minus 552983941 2 [(133571,205,1)],
  .minus 553139273 2 [(43,0,1),(89,0,2)],
  .minus 555846223 2 [(92641037,620,1)],
  .minus 564880027 2 [(60779,133,1)],
  .minus 579833069 2 [(3917791,435,1)],
  .minus 609656783 2 [(43546913,580,1)],
  .minus 612616531 2 [(72671,149,1)],
  .minus 666253661 2 [(33312683,566,1)],
  .minus 671218321 2 [(147197,214,1)],
  .minus 676927747 2 [(2,0,1),(3,0,3),(11,0,1),(47,0,1)],
  .minus 687332267 2 [(343666133,685,1)],
  .minus 711457381 2 [(2,0,2),(3,0,2),(5,0,1),(353,0,1)],
  .minus 739743247 3 [(2,0,1),(3,0,3),(11,0,1),(47,0,1)],
  .minus 745434097 2 [(89,0,1),(547,0,1)],
  .minus 751910657 3 [(2,0,8),(3203,0,1)],
  .minus 752995417 2 [(1845577,391,1)],
  .minus 754026743 2 [(431,0,1),(6577,0,1)],
  .minus 771688481 2 [(53,0,2),(101,0,1)],
  .minus 793168993 2 [(47,0,1),(761,0,1)],
  .minus 811511279 2 [(9896479,494,1)],
  .minus 823882429 2 [(641,0,1),(3967,0,1)],
  .minus 855470669 2 [(31,0,2),(53,0,1)],
  .minus 865930369 7 [(2,0,7),(269,0,1)],
  .minus 874262573 2 [(2633321,409,1)],
  .minus 876858571 11 [(3,0,2),(5,0,1),(7,0,1),(103,0,1)]
]
private def certs_6 : List Cert := [
  .minus 894341221 2 [(14905687,521,1)],
  .minus 903277723 2 [(150546287,645,1)],
  .minus 903900307 2 [(3,0,1),(37,0,1),(277,0,1)],
  .minus 937580603 2 [(415963,280,1)],
  .minus 944527253 2 [(769159,326,1)],
  .minus 978331531 2 [(102229,181,1)],
  .minus 979625783 2 [(28812523,559,1)],
  .minus 985446563 2 [(2,0,1),(41,0,1),(661,0,1)],
  .minus 1000276183 2 [(135209,208,1)],
  .minus 1094144273 2 [(1583,0,1),(3323,0,1)],
  .minus 1094576953 2 [(1049,0,1),(6211,0,1)],
  .minus 1100654539 2 [(947,0,1),(1997,0,1)],
  .minus 1110150851 2 [(541537,301,1)],
  .minus 1110242431 7 [(3,0,3),(5,0,1),(11,0,1),(23,0,1)],
  .minus 1117866443 2 [(223,0,1),(757,0,1)],
  .minus 1159666139 2 [(579833069,700,1)],
  .minus 1197855013 2 [(2,0,2),(3,0,1),(5987,0,1)],
  .minus 1215854933 2 [(303963733,676,1)],
  .minus 1237127369 2 [(154640921,646,1)],
  .minus 1240411787 2 [(15126973,524,1)],
  .minus 1264765823 2 [(4979393,450,1)],
  .minus 1294379293 2 [(79,0,1),(113,0,1),(281,0,1)],
  .minus 1326755737 10 [(2,0,3),(3,0,2),(23,0,1),(41,0,1)],
  .minus 1339508147 2 [(2874481,418,1)],
  .minus 1340703127 2 [(10640501,498,1)],
  .minus 1343264297 3 [(2,0,3),(11,0,1),(683,0,1)],
  .minus 1375169129 2 [(48299,116,1)],
  .minus 1407608621 2 [(157,0,1),(491,0,1)],
  .minus 1460917541 2 [(73045877,610,1)],
  .minus 1521556469 2 [(380389117,688,1)],
  .minus 1567836877 2 [(101203,178,1)],
  .minus 1577911417 2 [(233,0,1),(2909,0,1)],
  .minus 1584584797 2 [(139439,210,1)],
  .minus 1623950249 2 [(509,0,1),(4481,0,1)],
  .minus 1653842471 2 [(23626321,545,1)],
  .minus 1691144453 2 [(14207,24,1),(29759,91,1)],
  .minus 1735004021 2 [(5102953,452,1)],
  .minus 1738713733 2 [(504853,290,1)],
  .minus 1801193117 2 [(171673,221,1)],
  .minus 1804596709 2 [(4064407,439,1)],
  .minus 1850847199 2 [(308474533,677,1)],
  .minus 1890922547 2 [(77351,154,1)],
  .minus 1975996817 2 [(123499801,636,1)],
  .minus 2045056367 2 [(388351,276,1)],
  .minus 2061276089 3 [(2,0,3),(7901,0,1)],
  .minus 2087289559 2 [(3998639,438,1)],
  .minus 2124561709 2 [(59015603,592,1)],
  .minus 2155641623 2 [(62327,136,1)],
  .minus 2223384893 2 [(555846223,698,1)],
  .minus 2260921027 2 [(142789,212,1)],
  .minus 2332385131 2 [(757,0,1),(3313,0,1)],
  .minus 2340103919 2 [(1231,0,1),(1249,0,1)],
  .minus 2342617241 2 [(1246073,362,1)],
  .minus 2343152401 2 [(1952627,394,1)],
  .minus 2443585433 2 [(1687559,383,1)],
  .minus 2447989723 2 [(448843,284,1)],
  .minus 2595281077 2 [(72091141,609,1)],
  .minus 2603486531 2 [(563,0,1),(2837,0,1)],
  .minus 2695375607 2 [(617,0,1),(1493,0,1)],
  .minus 2699356463 2 [(2315057,403,1)],
  .minus 2815217243 2 [(1407608621,748,1)],
  .minus 3003868331 2 [(1084429,353,1)],
  .minus 3009574517 2 [(197,0,1),(3301,0,1)],
  .minus 3048344269 2 [(226609,242,1)],
  .minus 3130665457 5 [(2,0,4),(5869,0,1)],
  .minus 3164883929 2 [(395610491,690,1)],
  .minus 3262240361 2 [(2630839,408,1)],
  .minus 3308397847 2 [(67433,143,1)],
  .minus 3458101763 2 [(286789,255,1)],
  .minus 3621995071 2 [(124339,201,1)],
  .minus 3639329101 2 [(11,0,2),(1453,0,1)],
  .minus 3692445089 2 [(2683463,412,1)],
  .minus 3782006453 2 [(135071659,640,1)],
  .minus 3874836157 2 [(96997,173,1)],
  .minus 3888194081 6 [(2,0,5),(5,0,1),(587,0,1)],
  .minus 4039816229 2 [(144279151,644,1)],
  .minus 4122671023 2 [(431,0,1),(2383,0,1)],
  .minus 4281569783 2 [(587,0,1),(1613,0,1)],
  .minus 4399392059 2 [(872549,335,1)],
  .minus 4575279041 2 [(752513,323,1)],
  .minus 4596346093 2 [(2,0,2),(13,0,1),(2647,0,1)],
  .minus 4757088101 2 [(47570881,586,1)],
  .minus 4847419561 2 [(211493,233,1)],
  .minus 4960821161 2 [(124020529,637,1)],
  .minus 4995666073 2 [(69384251,606,1)],
  .minus 5065580123 2 [(110121307,630,1)],
  .minus 5091824701 2 [(110933,190,1)],
  .minus 5322337421 2 [(2,0,2),(5,0,1),(6199,0,1)],
  .minus 5362812509 2 [(1340703127,745,1)],
  .minus 5525375143 2 [(449,0,1),(2203,0,1)],
  .minus 5590672097 2 [(4261183,443,1)],
  .minus 6086019517 2 [(29833429,562,1)],
  .minus 6168606539 2 [(92077,169,1)],
  .minus 6484741981 2 [(139,0,1),(7549,0,1)],
  .minus 6712183211 2 [(671218321,704,1)],
  .minus 6822489679 2 [(3,0,1),(23,0,1),(2297,0,1)],
  .minus 7178765119 2 [(83,0,2),(577,0,1)],
  .minus 7256443907 2 [(5250683,454,1)],
  .minus 7389978187 2 [(42471139,579,1)],
  .minus 7991698493 2 [(131,0,1),(3467,0,1)],
  .minus 8099528737 2 [(6490007,469,1)],
  .minus 8151974951 2 [(2351,0,1),(9907,0,1)],
  .minus 8212783363 5 [(3,0,1),(7,0,1),(59,0,1),(163,0,1)],
  .minus 8498246837 2 [(2124561709,767,1)],
  .minus 8680769287 2 [(10878157,499,1)],
  .minus 8702210137 2 [(2503,0,1),(4673,0,1)],
  .minus 8821006309 2 [(14413409,520,1)],
  .minus 9043684109 2 [(2260921027,770,1)],
  .minus 9278191837 2 [(1881223,393,1)],
  .minus 9615211829 2 [(40742423,576,1)],
  .minus 9791958893 2 [(2447989723,776,1)],
  .minus 9893630413 5 [(2,0,2),(3,0,3),(23,0,1),(79,0,1)],
  .minus 10057594231 2 [(730399,320,1)],
  .minus 10262969597 2 [(233249309,661,1)],
  .minus 10322388143 2 [(17657,41,1),(26573,83,1)],
  .minus 10483509601 2 [(857,0,1),(1699,0,1)],
  .minus 10524444941 2 [(1151471,358,1)],
  .minus 10548332629 2 [(615997,313,1)],
  .minus 10725625019 2 [(5362812509,809,1)],
  .minus 11126495921 3 [(2,0,4),(5,0,1),(17,0,1),(283,0,1)]
]
private def certs_7 : List Cert := [
  .minus 12072510221 2 [(959659,339,1)],
  .minus 12373609333 2 [(422077,281,1)],
  .minus 12498026111 2 [(109,0,1),(2749,0,1)],
  .minus 13229081387 2 [(389090629,689,1)],
  .minus 13359629033 2 [(27376289,555,1)],
  .minus 13593341819 2 [(6516463,471,1)],
  .minus 14789721053 3 [(47,0,1),(5521,0,1)],
  .minus 15179297951 3 [(5,0,2),(61,0,1),(467,0,1)],
  .minus 15213866537 2 [(419,0,1),(8779,0,1)],
  .minus 15433769621 2 [(771688481,713,1)],
  .minus 15653304497 2 [(978331531,726,1)],
  .minus 15700208569 2 [(6037,0,1),(9851,0,1)],
  .minus 15983396987 2 [(7991698493,820,1)],
  .minus 16004418929 2 [(1000276183,729,1)],
  .minus 18577207367 2 [(379607,275,1)],
  .minus 20008097771 2 [(5,0,1),(109,0,1),(337,0,1)],
  .minus 21451250039 2 [(10725625019,839,1)],
  .minus 23323851311 2 [(2332385131,771,1)],
  .minus 24096450979 2 [(684053,318,1)],
  .minus 25402847429 2 [(137,0,1),(2011,0,1)],
  .minus 26403012931 2 [(190787,226,1)],
  .minus 26589019423 2 [(341647,267,1)],
  .minus 27687919019 2 [(139,0,1),(3407,0,1)],
  .minus 28063832723 2 [(60222817,593,1)],
  .minus 28393563097 2 [(43817227,581,1)],
  .minus 28603589137 2 [(13577,20,1),(43891,113,1)],
  .minus 28827989087 2 [(13,0,1),(137,0,1),(433,0,1)],
  .minus 29263120967 2 [(631,0,1),(2287,0,1)],
  .minus 29436998081 2 [(13141517,513,1)],
  .minus 30346272211 2 [(506531,291,1)],
  .minus 31308448571 2 [(63894793,599,1)],
  .minus 33527656187 2 [(6450107,468,1)],
  .minus 33988428893 2 [(803813,329,1)],
  .minus 34301903491 2 [(536051,297,1)],
  .minus 36516117103 2 [(6086019517,812,1)],
  .minus 36763276591 3 [(3,0,2),(23,0,1),(37,0,2)],
  .minus 36792710131 2 [(1149413,357,1)],
  .minus 37630563413 2 [(3105857,424,1)],
  .minus 38694223619 2 [(1151,0,1),(1439,0,1)],
  .minus 38978500531 2 [(6157741,465,1)],
  .minus 40273099267 2 [(6712183211,815,1)],
  .minus 41466197951 2 [(525221,295,1)],
  .minus 46122027097 2 [(7656379,483,1)],
  .minus 48579548513 2 [(12546371,509,1)],
  .minus 51306139193 2 [(3621269,429,1)],
  .minus 54775063139 2 [(2952197,422,1)],
  .minus 55011043877 2 [(307,0,1),(1223,0,1)],
  .minus 55253751431 2 [(5525375143,810,1)],
  .minus 56701330321 2 [(236255543,662,1)],
  .minus 57242949479 2 [(200150173,655,1)],
  .minus 57536004989 2 [(6441559,467,1)],
  .minus 59369043751 2 [(3,0,1),(5,0,5),(37,0,1)],
  .minus 60381491897 2 [(12946289,511,1)],
  .minus 60413390203 2 [(4493,0,1),(4969,0,1)],
  .minus 62514609851 2 [(438853,283,1)],
  .minus 65195911279 2 [(3621995071,790,1)],
  .minus 66037226183 2 [(367,0,1),(2243,0,1)],
  .minus 70079765783 2 [(2695375607,779,1)],
  .minus 71568172199 2 [(2648123,410,1)],
  .minus 72086329199 2 [(3888571,434,1)],
  .minus 76517824153 2 [(163,0,1),(3299,0,1)],
  .minus 77901377179 2 [(1535971,379,1)],
  .minus 80507114801 2 [(28752541,558,1)],
  .minus 85585719797 2 [(6243487,466,1)],
  .minus 86819855893 2 [(2,0,2),(3,0,1),(7,0,1),(11,0,1),(449,0,1)],
  .minus 92405421049 2 [(61,0,1),(6229,0,1)],
  .minus 102569756659 2 [(29938633,563,1)],
  .minus 105530802929 2 [(21149,60,1),(311867,261,1)],
  .minus 109774661873 2 [(236583323,663,1)],
  .minus 110571944183 2 [(7,0,1),(23,0,1),(4621,0,1)],
  .minus 117026865833 2 [(539533,298,1)],
  .minus 118136346701 2 [(137,0,1),(8719,0,1)],
  .minus 122335352761 2 [(35153837,569,1)],
  .minus 132865334207 2 [(22285363,542,1)],
  .minus 132887911097 2 [(874262573,719,1)],
  .minus 150318604651 2 [(1381,0,1),(3011,0,1)],
  .minus 157086927649 19 [(2,0,5),(3,0,2),(1399,0,1)],
  .minus 169974991987 2 [(14314889,519,1)],
  .minus 177906642079 2 [(520679,292,1)],
  .minus 179844437863 2 [(1110150851,733,1)],
  .minus 185076523153 2 [(1933,0,1),(1973,0,1)],
  .minus 189041235143 2 [(676147,317,1)],
  .minus 190930650577 5 [(2,0,4),(41,0,1),(761,0,1)],
  .minus 209872414831 2 [(1490677,375,1)],
  .minus 218641089871 2 [(3,0,2),(7,0,1),(71,0,1),(487,0,1)],
  .minus 228097969189 2 [(2226041,400,1)],
  .minus 245643173233 2 [(61657423,595,1)],
  .minus 257811501611 2 [(2,0,1),(5,0,1),(13,0,1),(71,0,1),(83,0,1)],
  .minus 263563502519 2 [(5208559,453,1)],
  .minus 272735394829 2 [(2273477,401,1)],
  .minus 276726731821 2 [(1618853,381,1)],
  .minus 291535855349 2 [(1375169129,747,1)],
  .minus 307143739057 10 [(2,0,4),(3,0,1),(7,0,1),(11,0,1),(17,0,2)],
  .minus 311731041599 2 [(1181,0,1),(5051,0,1)],
  .minus 319667939741 2 [(15983396987,853,1)],
  .minus 347350354859 2 [(13359629033,845,1)],
  .minus 348448726397 2 [(3003868331,782,1)],
  .minus 353388478031 2 [(49669,119,1),(101641,179,1)],
  .minus 361696479139 2 [(2704111,413,1)],
  .minus 365801578481 3 [(2,0,4),(5,0,1),(13,0,1),(953,0,1)],
  .minus 370495253341 2 [(732233,321,1)],
  .minus 384796309999 2 [(903277723,722,1)],
  .minus 386868971383 2 [(2223384893,769,1)],
  .minus 401244141569 3 [(2,0,11),(1999,0,1)],
  .minus 413368278041 2 [(543905629,695,1)],
  .minus 422448206897 2 [(26403012931,861,1)],
  .minus 430045747303 2 [(131031611,639,1)],
  .minus 468855766823 2 [(29063,89,1),(120391,197,1)],
  .minus 480165172987 2 [(3,0,1),(157,0,1),(1879,0,1)],
  .minus 487995197867 2 [(8182073,486,1)],
  .minus 514304059781 2 [(5,0,1),(7,0,2),(4079,0,1)],
  .minus 531033404801 3 [(2,0,7),(5,0,2),(499,0,1)],
  .minus 584862549317 2 [(197,0,1),(4547,0,1)],
  .minus 593482949867 2 [(31,0,2),(8693,0,1)],
  .minus 610868086511 2 [(11,0,1),(43,0,1),(47,0,1),(113,0,1)],
  .minus 623135428957 2 [(19,0,1),(137,0,1),(359,0,1)],
  .minus 644027333419 3 [(3,0,2),(61,0,1),(2297,0,1)],
  .minus 681441200437 2 [(288257699,673,1)],
  .minus 792446714197 2 [(66037226183,897,1)],
  .minus 834962091653 2 [(944527253,725,1)]
]
private def certs_8 : List Cert := [
  .minus 842163318197 2 [(12659,16,1),(272651,254,1)],
  .minus 847572000937 5 [(2,0,3),(71,0,1),(2699,0,1)],
  .minus 872750100491 2 [(2523931,407,1)],
  .minus 888279341617 2 [(6168606539,813,1)],
  .minus 925589507729 2 [(13150567,514,1)],
  .minus 1033764035659 2 [(118090477,634,1)],
  .minus 1038265712387 2 [(1577911417,752,1)],
  .minus 1050950350171 3 [(3,0,2),(7,0,3),(41,0,1),(53,0,1)],
  .minus 1221736173023 2 [(610868086511,955,1)],
  .minus 1240152734207 2 [(281,0,1),(5857,0,1)],
  .minus 1324882193471 2 [(19520881,534,1)],
  .minus 1352218520767 2 [(68773193,604,1)],
  .minus 1473859039399 2 [(245643173233,927,1)],
  .minus 1582817605529 2 [(6822489679,816,1)],
  .minus 1604154592559 2 [(7,0,1),(19,0,1),(73,0,1),(139,0,1)],
  .minus 1634325940439 2 [(21059273,540,1)],
  .minus 1945662311851 2 [(23279,70,1),(557201,303,1)],
  .minus 2079216563233 2 [(2847181,417,1)],
  .minus 2121237666481 7 [(2,0,4),(479,0,1),(523,0,1)],
  .minus 2178143251849 2 [(91395739,619,1)],
  .minus 2190150705731 2 [(276185461,670,1)],
  .minus 2216718241547 2 [(1100654539,732,1)],
  .minus 2400436382719 2 [(75929537,612,1)],
  .minus 2555393479549 2 [(2340103919,772,1)],
  .minus 2823475316141 2 [(5,0,1),(283,0,1),(3331,0,1)],
  .minus 2981300336389 2 [(853,0,1),(2801,0,1)],
  .minus 3167643989249 2 [(12373609333,842,1)],
  .minus 3340057404287 2 [(66782449,601,1)],
  .minus 3358971223613 2 [(2,0,2),(241,0,1),(2531,0,1)],
  .minus 3637635423283 3 [(3,0,2),(7,0,2),(41,0,1),(271,0,1)],
  .minus 3912947976481 2 [(8151974951,822,1)],
  .minus 3997079295263 2 [(24061,73,1),(66931,141,1)],
  .minus 4349771679907 2 [(552983941,696,1)],
  .minus 4376886372701 2 [(2,0,2),(5,0,2),(29,0,1),(1283,0,1)],
  .minus 4778087289139 2 [(4192121,441,1)],
  .minus 4808866883377 2 [(251897,249,1),(397721,277,1)],
  .minus 4906359938663 5 [(2,0,1),(7,0,1),(13,0,1),(61,0,1),(283,0,1)],
  .minus 5052979909183 2 [(842163318197,961,1)],
  .minus 5073657308501 2 [(19627301,535,1)],
  .minus 5116659641809 2 [(745434097,709,1)],
  .minus 5191100033627 2 [(8680769287,825,1)],
  .minus 5788503361441 2 [(11471,9,1),(350431,269,1)],
  .minus 5907494756561 2 [(5734541,459,1)],
  .minus 6060135745553 3 [(2,0,4),(47,0,1),(61,0,1),(157,0,1)],
  .minus 6158325589187 2 [(4575279041,800,1)],
  .minus 6449985636901 2 [(1653842471,755,1)],
  .minus 6775781513269 2 [(67517453,602,1)],
  .minus 7128802374461 2 [(13,0,1),(79,0,1),(2971,0,1)],
  .minus 7159643342623 3 [(3,0,2),(461,0,1),(1993,0,1)],
  .minus 7770601676941 2 [(2443585433,775,1)],
  .minus 7938511622297 2 [(13593341819,846,1)],
  .minus 10139816208227 2 [(86297,164,1),(169307,219,1)],
  .minus 10191607718291 2 [(36887,102,1),(95603,171,1)],
  .minus 11034109034743 2 [(1801193117,759,1)],
  .minus 11215504399279 2 [(26263481,552,1)],
  .minus 11377658992883 2 [(62514609851,895,1)],
  .minus 11395797150553 2 [(144569,213,1),(193201,227,1)],
  .minus 11925201345557 2 [(2981300336389,986,1)],
  .minus 12043858829609 2 [(8702210137,826,1)],
  .minus 12045317811959 2 [(55253751431,888,1)],
  .minus 12624290218321 13 [(2,0,4),(5,0,1),(11,0,1),(17,0,1),(19,0,1),(41,0,1)],
  .minus 12626745902479 2 [(3,0,2),(43,0,1),(53,0,1),(1277,0,1)],
  .minus 12887559690223 2 [(359726447,687,1)],
  .minus 13590862977499 2 [(1197855013,737,1)],
  .minus 13820342754089 2 [(132887911097,915,1)],
  .minus 13898898181769 2 [(178502237,653,1)],
  .minus 14150005449311 2 [(24143059,546,1)],
  .minus 14768075285309 2 [(89,0,1),(197,0,1),(809,0,1)],
  .minus 15318411279257 2 [(67,0,1),(389,0,1),(2833,0,1)],
  .minus 15459888661291 6 [(3,0,2),(17,0,1),(23,0,1),(29,0,1),(73,0,1)],
  .minus 16055592327767 2 [(52828003,591,1)],
  .minus 16193188090447 2 [(431,0,1),(9539,0,1)],
  .minus 18993811266349 2 [(1582817605529,974,1)],
  .minus 19163673792911 2 [(25713733,551,1)],
  .minus 20117900262121 2 [(157411,218,1),(1065041,349,1)],
  .minus 20525816129641 2 [(3639329101,791,1)],
  .minus 22687463469137 2 [(687332267,706,1)],
  .minus 23460718769959 2 [(326360053,681,1)],
  .minus 24050628992879 2 [(67,0,1),(79,0,1),(2311,0,1)],
  .minus 24090635623919 2 [(12045317811959,1020,1)],
  .minus 24586228403861 2 [(27179717,554,1)],
  .minus 25407859003819 2 [(100733,177,1),(575867,307,1)],
  .minus 28300010898623 2 [(14150005449311,1027,1)],
  .minus 28568443065917 2 [(811511279,715,1)],
  .minus 30274865483651 2 [(2,0,1),(5,0,2),(53,0,1),(2113,0,1)],
  .minus 34398159044141 2 [(39995069,575,1)],
  .minus 34451552800913 2 [(4039816229,796,1)],
  .minus 34465408490533 2 [(68268341,603,1)],
  .minus 35997109382963 2 [(375341,272,1),(526951,296,1)],
  .minus 40495718521387 2 [(22232389,541,1)],
  .minus 43307843180123 2 [(17,0,1),(83,0,1),(7321,0,1)],
  .minus 45215362405799 2 [(9538619,493,1)],
  .minus 51168588893623 2 [(1709,0,1),(9721,0,1)],
  .minus 52950558432469 2 [(23,0,1),(673,0,1),(2593,0,1)],
  .minus 53047569262139 2 [(156381941,647,1)],
  .minus 53948528462033 2 [(202716469,656,1)],
  .minus 56600021797247 2 [(28300010898623,1043,1)],
  .minus 61447526034259 2 [(107719,185,1),(1044767,348,1)],
  .minus 70928726920591 2 [(17124973,530,1)],
  .minus 77841363464387 2 [(401244141569,944,1)],
  .minus 78638313176287 2 [(319667939741,935,1)],
  .minus 81050993102647 2 [(7,0,2),(431,0,1),(9281,0,1)],
  .minus 84057994150157 2 [(50529833,588,1)],
  .minus 86971328024261 2 [(3262240361,787,1)],
  .minus 89841326250209 2 [(33477713,568,1)],
  .minus 101708640112441 2 [(847572000937,962,1)],
  .minus 109874978114851 2 [(24423989,548,1)],
  .minus 113927730811537 2 [(8212783363,823,1)],
  .minus 130200370244387 2 [(263563502519,929,1)],
  .minus 133979228144473 2 [(1691144453,756,1)],
  .minus 141226413887683 2 [(1215854933,738,1)],
  .minus 173014873201019 2 [(33369131,567,1)],
  .minus 181893107881361 2 [(10937,6,1),(377291,274,1)],
  .minus 190356391769179 2 [(2342617241,773,1)],
  .minus 200586841504109 2 [(81097,157,1),(8709221,491,1)],
  .minus 202509240459571 2 [(4757088101,802,1)],
  .minus 230006375639231 2 [(9278191837,829,1)],
  .minus 243752133214691 2 [(278659853,672,1)],
  .minus 245995542460961 3 [(2,0,5),(73,0,1),(149,0,1),(1237,0,1)],
  .minus 284622826278449 2 [(9043684109,828,1)]
]
private def certs_9 : List Cert := [
  .minus 288778268353423 2 [(76517824153,901,1)],
  .minus 355797310918493 2 [(17239,39,1),(149459,215,1)],
  .minus 365092882124381 2 [(739743247,708,1)],
  .minus 378387829143421 2 [(15131,28,1),(223241,239,1)],
  .minus 388257946368031 2 [(2603486531,778,1)],
  .minus 393322383000181 2 [(12072510221,841,1)],
  .minus 424792562232407 2 [(179844437863,920,1)],
  .minus 434903588826683 2 [(15213866537,849,1)],
  .minus 442593805766663 2 [(20117900262121,1035,1)],
  .minus 452064332979473 2 [(6484741981,814,1)],
  .minus 471803803763129 2 [(106277,184,1),(326617,265,1)],
  .minus 521437499576069 2 [(1945662311851,977,1)],
  .minus 542783014225973 2 [(29594687,561,1)],
  .minus 556450577524727 2 [(7389978187,819,1)],
  .minus 581075233129609 2 [(56701330321,889,1)],
  .minus 612384830436749 2 [(6635777,472,1),(23071331,544,1)],
  .minus 683566384869223 2 [(113927730811537,1068,1)],
  .minus 701265815522771 2 [(2699356463,780,1)],
  .minus 722168420172449 2 [(480165172987,949,1)],
  .minus 740858011197817 2 [(36792710131,877,1)],
  .minus 799679718954247 2 [(11903,13,1),(2137273,397,1)],
  .minus 856163274668983 2 [(36895571,571,1)],
  .minus 907455986932549 2 [(2,0,2),(103,0,1),(331,0,1),(617,0,1)],
  .minus 907800829139969 2 [(50293541,587,1)],
  .minus 1133880118598837 2 [(40495718521387,1050,1)],
  .minus 1221477485737837 2 [(18451,48,1),(113111,194,1)],
  .minus 1298733965615467 2 [(24050628992879,1039,1)],
  .minus 1303419685971019 2 [(10733,5,1),(184721,225,1)],
  .minus 1352823929145313 2 [(7178765119,817,1)],
  .minus 1363029964339111 17 [(2,0,1),(3,0,1),(5,0,1),(23,0,1),(47,0,1),(1429,0,1)],
  .minus 1428229217027813 2 [(1264765823,741,1)],
  .minus 1444336840344899 2 [(722168420172449,1099,1)],
  .minus 1453265971317757 2 [(38963213,574,1)],
  .minus 1528741157743651 2 [(10191607718291,1013,1)],
  .minus 1559095092646921 2 [(122509,200,1),(312841,263,1)],
  .minus 1563365423899481 3 [(2,0,3),(5,0,1),(23,0,1),(89,0,1),(2143,0,1)],
  .minus 1660996261280483 2 [(583391,308,1),(2096569,395,1)],
  .minus 1772888362442083 2 [(175784159,652,1)],
  .minus 1819535962251149 2 [(710207,319,1),(37676173,572,1)],
  .minus 2186191231082653 2 [(23323851311,858,1)],
  .minus 2302365364872137 2 [(101967373,626,1)],
  .minus 2387023046687843 2 [(10262969597,834,1)],
  .minus 2695887776825993 2 [(319976957,680,1)],
  .minus 2896025566457909 2 [(1634325940439,976,1)],
  .minus 3173680960438823 2 [(3997079295263,992,1)],
  .minus 3198720829399253 2 [(70079765783,898,1)],
  .minus 3225840076153831 2 [(32321,97,1),(121061,198,1)],
  .minus 3300560225054759 2 [(78932797,614,1)],
  .minus 3385209626354063 2 [(130200370244387,1069,1)],
  .minus 3389084229599323 2 [(84559,160,1),(4951757,449,1)],
  .minus 3489144333744703 2 [(937580603,724,1)],
  .minus 4477064089193191 2 [(497446591,693,1)],
  .minus 4671654784220119 2 [(4349771679907,993,1)],
  .minus 5352611766335137 2 [(328034621,682,1)],
  .minus 5626617272684587 2 [(13590862977499,1024,1)],
  .minus 5746631864280277 2 [(97587067,622,1)],
  .minus 5775829762828091 2 [(14789721053,847,1)],
  .minus 6046082074484479 2 [(1299491,367,1),(19883137,536,1)],
  .minus 6056528250061987 2 [(313629149,678,1)],
  .minus 6439040839680101 2 [(11353,8,1),(71793223,608,1)],
  .minus 6601120450109519 2 [(3300560225054759,1128,1)],
  .minus 7114730014312111 2 [(19991,53,1),(558611,304,1)],
  .minus 7498616647366231 2 [(540809,300,1),(601021,311,1)],
  .minus 7699788776538889 2 [(405799,279,1),(5687767,458,1)],
  .minus 7863350604815351 2 [(214418273,658,1)],
  .minus 8466420435396373 2 [(2155641623,768,1)],
  .minus 9039175040297497 2 [(1237127369,739,1)],
  .minus 9355690334267479 2 [(54775063139,886,1)],
  .minus 9628961176269247 3 [(2,0,1),(3,0,1),(7,0,1),(523,0,1),(6037,0,1)],
  .minus 10855660284519461 2 [(542783014225973,1093,1)],
  .minus 10882255260529157 2 [(676927747,705,1)],
  .minus 10929031565283577 2 [(347350354859,936,1)],
  .minus 11477371822882211 2 [(7128802374461,1008,1)],
  .minus 13830802056413581 2 [(276726731821,931,1)],
  .minus 16367358473252533 3 [(3,0,4),(2699,0,1),(5233,0,1)],
  .minus 17435549775395617 2 [(31308448571,871,1)],
  .minus 17792001876962603 2 [(55011043877,887,1)],
  .minus 20132158700311477 2 [(350035937,686,1)],
  .minus 20943995835181123 2 [(281,0,1),(701,0,1),(1873,0,1)],
  .minus 21711320569038923 2 [(10855660284519461,1150,1)],
  .minus 22954743645764423 2 [(11477371822882211,1153,1)],
  .minus 23079268403111797 2 [(1584584797,753,1)],
  .minus 25809369398784511 13 [(2,0,1),(3,0,1),(5,0,1),(7,0,3),(11,0,1),(1489,0,1)],
  .minus 26411461895200441 2 [(422448206897,946,1)],
  .minus 31383304923079969 2 [(498163,288,1),(7373369,480,1)],
  .minus 31580242306909739 2 [(10095697,495,1),(120311129,635,1)],
  .minus 33865681741585493 2 [(8466420435396373,1146,1)],
  .minus 34664719843131239 2 [(29683,90,1),(2187629,398,1)],
  .minus 38242448682277817 2 [(101708640112441,1066,1)],
  .minus 38515844705076989 2 [(9628961176269247,1149,1)],
  .minus 42607579558669123 2 [(112921,193,1),(1513271,376,1)],
  .minus 44416513612158991 2 [(10322388143,835,1)],
  .minus 47446668849394901 2 [(11034109034743,1014,1)],
  .minus 47468981332098917 2 [(3358971223613,989,1)],
  .minus 51471285274424947 2 [(6158325589187,1005,1)],
  .minus 53449899962946691 5 [(3,0,1),(5,0,1),(7,0,1),(523,0,1),(4801,0,1)],
  .minus 53581266023632211 2 [(62603,137,1),(229461059,660,1)],
  .minus 54673679348291929 2 [(77901377179,902,1)],
  .minus 65239441408528741 2 [(27691,86,1),(3223043,426,1)],
  .minus 69314033763807389 2 [(6069199,461,1),(66398971,600,1)],
  .minus 70003345515487673 2 [(40273099267,881,1)],
  .minus 70777402998588329 2 [(3912947976481,991,1)],
  .minus 78857413578710233 2 [(190930650577,923,1)],
  .minus 89812809981514219 2 [(28603589137,866,1)],
  .minus 91174323987932579 2 [(442593805766663,1089,1)],
  .minus 97067260717963451 2 [(18954079,533,1),(102423611,627,1)],
  .minus 100913837510721377 2 [(22687463469137,1037,1)],
  .minus 108326708043330017 2 [(3385209626354063,1129,1)],
  .minus 110130925534756807 2 [(133979228144473,1070,1)],
  .minus 117776055424828327 2 [(66931,141,1),(4838681,448,1)],
  .minus 122587463521197977 2 [(15984211,525,1),(136951511,641,1)],
  .minus 141554805997176659 2 [(70777402998588329,1182,1)],
  .minus 152036786181917339 2 [(3048344269,784,1)],
  .minus 160996793354063099 2 [(1094144273,730,1)],
  .minus 190699131366532903 2 [(12401,15,1),(6069941,462,1)],
  .minus 204737377013635061 2 [(118136346701,912,1)],
  .minus 226123603246970743 2 [(15179297951,848,1)],
  .minus 265078478267607439 2 [(701265815522771,1098,1)],
  .minus 302908106992857829 2 [(11549,10,1),(18396221,532,1)],
  .minus 313649579177537179 2 [(1521803,377,1),(13890277,517,1)]
]
private def certs_10 : List Cert := [
  .minus 319877478093281957 2 [(48579548513,884,1)],
  .minus 321388372257763157 2 [(247001,248,1),(477469,286,1)],
  .minus 405126234700650443 2 [(36763276591,876,1)],
  .minus 411843684699600949 2 [(386868971383,943,1)],
  .minus 430016252885302613 2 [(139,0,1),(149,0,1),(433,0,1),(1511,0,1)],
  .minus 435504706123576699 2 [(1038265712387,967,1)],
  .minus 440363492332603687 2 [(1204711,359,1),(87911147,617,1)],
  .minus 498860456681361641 2 [(1352218520767,972,1)],
  .minus 533817171740173291 2 [(243752133214691,1078,1)],
  .minus 570886458199320961 2 [(823882429,716,1)],
  .minus 581426712005950753 2 [(6056528250061987,1139,1)],
  .minus 618235928258350049 2 [(215693,235,1),(2368417,404,1)],
  .minus 639539508572157517 2 [(177906642079,919,1)],
  .minus 653981225463606413 2 [(30945191,564,1),(278072807,671,1)],
  .minus 750290321648254159 2 [(13898898181769,1026,1)],
  .minus 781979129285760799 2 [(169974991987,918,1)],
  .minus 789257475586061789 2 [(11215504399279,1015,1)],
  .minus 790632176620515731 2 [(57242949479,890,1)],
  .minus 801610004788075277 2 [(92405421049,906,1)],
  .minus 831151312085377753 2 [(34301903491,874,1)],
  .minus 835436691183028079 2 [(16055592327767,1031,1)],
  .minus 837320973895025161 2 [(209939,232,1),(3981871,437,1)],
  .minus 1143572834975078381 2 [(5907494756561,1003,1)],
  .minus 1249912304218384669 2 [(311653,260,1),(6506177,470,1)],
  .minus 1289834704216192817 2 [(20341,55,1),(1379867,372,1)],
  .minus 1646674615678784869 2 [(3,0,3),(11,0,1),(907,0,1),(5449,0,1)],
  .minus 1868695550997973493 2 [(7159643342623,1009,1)],
  .minus 1875878580727488751 2 [(36516117103,875,1)],
  .minus 2171012209274705371 2 [(63103,139,1),(10342139,496,1)],
  .minus 2208224023927867303 2 [(7938511622297,1011,1)],
  .minus 2440811555965030637 2 [(584862549317,953,1)],
  .minus 2463761067111775247 2 [(56209,126,1),(8330507,487,1)],
  .minus 2600489612255755733 2 [(5881973,460,1),(6657107,473,1)],
  .minus 3009973697589925459 2 [(100921913,623,1),(236704591,664,1)],
  .minus 3226157083862130007 2 [(821759,331,1),(340259693,684,1)],
  .minus 4180109445080531041 2 [(28393563097,865,1)],
  .minus 5368493579100047479 2 [(7774709,484,1),(68871667,605,1)],
  .minus 7194617364956037019 2 [(7256443907,818,1)],
  .minus 8981280998151421901 2 [(89812809981514219,1184,1)],
  .minus 9396357853775791447 2 [(21451250039,857,1)],
  .minus 9746513703076238119 2 [(378387829143421,1084,1)],
  .minus 12444239907339844393 2 [(16004418929,854,1)],
  .minus 12845257233997900013 2 [(19163673792911,1034,1)],
  .minus 12929924625749944151 2 [(6913607,477,1),(7631969,482,1)],
  .minus 13853801828247099331 2 [(24090635623919,1040,1)],
  .minus 14615264560613459593 2 [(30346272211,870,1)],
  .minus 14616655912092626347 2 [(1534019,378,1),(4538563,444,1)],
  .minus 16237540661082615331 2 [(365801578481,940,1)],
  .minus 17741035789996508411 2 [(13820342754089,1025,1)],
  .minus 17811504157180248523 2 [(1252073,363,1),(1850847199,761,1)],
  .minus 18758785807274887511 2 [(1875878580727488751,1228,1)],
  .minus 19486027807309386997 2 [(117026865833,911,1)],
  .minus 20019813202943156221 2 [(2310767,402,1),(28043339,557,1)],
  .minus 21894982270695762287 2 [(1754891,385,1),(612616531,702,1)],
  .minus 22277437216730500759 2 [(33988428893,873,1)],
  .minus 22905887961880030931 2 [(6601120450109519,1141,1)],
  .minus 30093321726650593093 2 [(468855766823,948,1)],
  .minus 31548639051242818709 2 [(353388478031,938,1)],
  .minus 34125463857620356049 2 [(7699788776538889,1144,1)],
  .minus 44843775549720466789 2 [(2216718241547,982,1)],
  .minus 45811775923760061863 2 [(22905887961880030931,1256,1)],
  .minus 49859380998676745071 2 [(2555393479549,984,1)],
  .minus 63097278102485637419 2 [(31548639051242818709,1258,1)],
  .minus 67510290067569495257 2 [(51736147,590,1),(315497093,679,1)],
  .minus 69352723438854492547 2 [(355797310918493,1082,1)],
  .minus 70511929962640407011 3 [(5,0,1),(7,0,1),(11,0,1),(29,0,1),(431,0,1),(6367,0,1)],
  .minus 72323870316563412793 2 [(132865334207,914,1)],
  .minus 73479991401243646787 2 [(1815691,389,1),(7277317,478,1)],
  .minus 76781620189994711279 2 [(84793,162,1),(16433077,529,1)],
  .minus 89397630274967395333 2 [(152036786181917339,1193,1)],
  .minus 94080249149547881603 2 [(71089,147,1),(1738713733,758,1)],
  .minus 120812426301299137217 2 [(26589019423,862,1)],
  .minus 147041156280645981139 2 [(1289834704216192817,1225,1)],
  .minus 159685466295109743749 2 [(6775781513269,1007,1)],
  .minus 176207500352240918761 2 [(1306367,369,1),(11270393,503,1)],
  .minus 182195241590652895103 2 [(384796309999,942,1)],
  .minus 189711240964973187419 2 [(238207,244,1),(8821006309,827,1)],
  .minus 200473345960271387137 5 [(2,0,9),(101,0,1),(233,0,1),(1361,0,1)],
  .minus 207093054669846954149 2 [(37630563413,878,1)],
  .minus 207223894875519340991 2 [(1591753,380,1),(3052783,423,1)],
  .minus 225468611700224815501 2 [(11362271,504,1),(13229081387,844,1)],
  .minus 242023167527017487033 2 [(49057,118,1),(3308397847,788,1)],
  .minus 287933248447352722657 2 [(376097,273,1),(16125107,526,1)],
  .minus 311563908887626477991 2 [(12043858829609,1019,1)],
  .minus 327662124640180740079 2 [(2896025566457909,1124,1)],
  .minus 331616747856529255789 2 [(300265111,675,1),(1804596709,760,1)],
  .minus 359961353577042037763 2 [(257811501611,928,1)],
  .minus 362831523288635795753 2 [(60413390203,894,1)],
  .minus 445302049761914465933 2 [(45215362405799,1052,1)],
  .minus 480346953622420864099 2 [(1324882193471,971,1)],
  .minus 541252022258116722493 2 [(799679718954247,1101,1)],
  .minus 668296245999662442389 2 [(173014873201019,1072,1)],
  .minus 703338102223690805819 2 [(200586841504109,1075,1)],
  .minus 729402432893671248197 2 [(83,0,1),(283,0,1),(2711,0,1),(9781,0,1)],
  .minus 869653171703173146119 2 [(13830802056413581,1154,1)],
  .minus 946123345021932089431 2 [(122335352761,913,1)],
  .minus 1016414344876748682089 2 [(86819855893,905,1)],
  .minus 1050283227710319461479 2 [(1117253,355,1),(1647953,382,1)],
  .minus 1057909353524038364191 2 [(750290321648254159,1215,1)],
  .minus 1307878559300217796481 2 [(70888061,607,1),(28827989087,867,1)],
  .minus 1396988393075704713989 2 [(5775829762828091,1137,1)],
  .minus 1442920723782424336327 2 [(5531129,456,1),(25152937,550,1)],
  .minus 1581229488522230706407 2 [(38515844705076989,1170,1)],
  .minus 1669215427662602188279 2 [(105530802929,908,1)],
  .minus 2185116126287352524359 2 [(34451552800913,1047,1)],
  .minus 2390044749313836850783 2 [(683566384869223,1097,1)],
  .minus 2502679794238719474979 2 [(255680861,667,1),(855470669,717,1)],
  .minus 2615757118600435592963 2 [(1307878559300217796481,1300,1)],
  .minus 2998289317181939761261 2 [(3225840076153831,1127,1)],
  .minus 3007527722957091558799 2 [(17435549775395617,1156,1)],
  .minus 3495984330922328993029 2 [(4778087289139,995,1)],
  .minus 3532060392796513797907 2 [(14768075285309,1028,1)],
  .minus 3632759911641013539361 2 [(20183,54,1),(298250741,674,1)],
  .minus 3840719751099543568093 2 [(2829061,416,1),(865930369,718,1)],
  .minus 4195922380217745606727 2 [(888279341617,964,1)],
  .minus 4196626421884167302627 2 [(7,0,1),(1471,0,1),(1879,0,1),(6863,0,1)],
  .minus 5676740070131592536587 2 [(946123345021932089431,1296,1)],
  .minus 5702753902983704398883 2 [(34398159044141,1046,1)],
  .minus 5777316732324056961647 2 [(83751287,615,1),(101352347,624,1)],
  .minus 6204585120412270988161 2 [(612384830436749,1096,1)]
]
private def certs_11 : List Cert := [
  .minus 7626078619051189921553 2 [(2886353,419,1),(793168993,714,1)],
  .minus 8093106447988487451503 2 [(2200049,399,1),(1339508147,744,1)],
  .minus 8219043218459791872211 2 [(594091,310,1),(1094576953,731,1)],
  .minus 8952307837902625573933 2 [(70003345515487673,1181,1)],
  .minus 9015854047051084031111 2 [(69352723438854492547,1265,1)],
  .minus 9904040135875478583139 2 [(1818923,390,1),(1521556469,750,1)],
  .minus 10692220723858733481127 2 [(2208224023927867303,1230,1)],
  .minus 11581339007947679207053 2 [(111721703,631,1),(1343264297,746,1)],
  .minus 11624796291263679037487 2 [(588937,309,1),(271031987,668,1)],
  .minus 14297186765567400328729 2 [(225671,241,1),(27974249,556,1)],
  .minus 16879925521862799786067 2 [(1240152734207,970,1)],
  .minus 16924285408427461294957 2 [(41481073,577,1),(62973137,597,1)],
  .minus 17378612424747184197791 2 [(230006375639231,1077,1)],
  .minus 21589275734214975550177 2 [(24586228403861,1041,1)],
  .minus 23876047846441865039081 2 [(16367358473252533,1155,1)],
  .minus 24465770022545179537309 2 [(831151312085377753,1220,1)],
  .minus 24713604053652943121633 2 [(13339049,515,1),(711457381,707,1)],
  .minus 27608917253718785929613 2 [(348448726397,937,1)],
  .minus 30284080147011708196001 2 [(35997109382963,1049,1)],
  .minus 31520957974884899545033 2 [(274734037,669,1),(3130665457,785,1)],
  .minus 31568841478661126011543 2 [(3749021,433,1),(2061276089,765,1)],
  .minus 41171523758580874718921 2 [(147041156280645981139,1273,1)],
  .minus 46606153542399205512347 2 [(1050950350171,968,1)],
  .minus 67055442867633826271473 2 [(1396988393075704713989,1301,1)],
  .minus 67502480874629130031589 2 [(7114730014312111,1142,1)],
  .minus 73354910772634015697597 2 [(5352611766335137,1134,1)],
  .minus 73923731123071263731963 2 [(2941199,421,1),(3782006453,793,1)],
  .minus 80195549519959493086681 2 [(668296245999662442389,1292,1)],
  .minus 82190432184597918722111 2 [(8219043218459791872211,1323,1)],
  .minus 98275106774098619602847 2 [(23460718769959,1038,1)],
  .minus 101545712450564767769743 2 [(16924285408427461294957,1332,1)],
  .minus 109332908496139577943587 2 [(541252022258116722493,1291,1)],
  .minus 125880015787500451588421 2 [(644027333419,957,1)],
  .minus 126275365914644504046173 2 [(31568841478661126011543,1341,1)],
  .minus 127053354771792292612621 2 [(925589507729,965,1)],
  .minus 141341702182977272154469 2 [(1528741157743651,1114,1)],
  .minus 154065536253168576724867 2 [(7194617364956037019,1238,1)],
  .minus 176633541244781751314243 2 [(12444239907339844393,1242,1)],
  .minus 203622388679525359079533 2 [(61571407,594,1),(24096450979,859,1)],
  .minus 244530722395532781509839 2 [(1772213,386,1),(10410083,497,1)],
  .minus 273636867133142485022081 2 [(31624423,565,1),(246834293,665,1)],
  .minus 287820165212874145604023 2 [(67993,145,1),(150318604651,916,1)],
  .minus 412562535456815156304343 2 [(69314033763807389,1180,1)],
  .minus 594401543246240466275989 2 [(609656783,701,1),(531033404801,952,1)],
  .minus 605541965152597752556567 2 [(242023167527017487033,1282,1)],
  .minus 608539366234499794937839 2 [(91921,168,1),(140548901,642,1)],
  .minus 625392306429174677180863 2 [(11581339007947679207053,1328,1)],
  .minus 646737025312764854873183 2 [(3389084229599323,1130,1)],
  .minus 669796291084900769156891 2 [(141554805997176659,1192,1)],
  .minus 678222290348903151254539 2 [(15459888661291,1030,1)],
  .minus 784410822991498751656807 2 [(97067260717963451,1186,1)],
  .minus 874663267969116623548697 2 [(109332908496139577943587,1352,1)],
  .minus 914835435095086504961593 2 [(34125463857620356049,1259,1)],
  .minus 1016770821800722473412211 2 [(8981280998151421901,1239,1)],
  .minus 1213667441347455767517389 2 [(3840719751099543568093,1314,1)],
  .minus 1296835410516535608686351 2 [(10483509601,836,1),(57536004989,891,1)],
  .minus 1413910524859795514288761 2 [(108326708043330017,1188,1)],
  .minus 1650250141827260625217373 2 [(412562535456815156304343,1363,1)],
  .minus 1898864231536092198962357 2 [(265078478267607439,1198,1)],
  .minus 2495863951286795635929221 2 [(78857413578710233,1183,1)],
  .minus 2894010572882628896434901 2 [(178439,223,1),(60381491897,893,1)],
  .minus 2909036395229789979287093 2 [(221723,238,1),(1034639,345,1),(1469921,373,1)],
  .minus 4040848375437195261920713 2 [(9904040135875478583139,1326,1)],
  .minus 4090340246485432328846077 2 [(5777316732324056961647,1319,1)],
  .minus 4302247757339789487917513 2 [(8498246837,824,1),(311731041599,934,1)],
  .minus 4678409151337320390836549 2 [(553139273,697,1),(1890922547,762,1)],
  .minus 4718517329239970756362099 2 [(70511929962640407011,1266,1)],
  .minus 4991727902573591271858443 2 [(2495863951286795635929221,1380,1)],
  .minus 5775185826970219659920933 2 [(575699,305,1),(12035869,507,1)],
  .minus 6587141443903596933618227 2 [(1623950249,754,1),(834962091653,960,1)],
  .minus 7505771248339995461542819 2 [(3489144333744703,1131,1)],
  .minus 7801664935127662895570501 2 [(511938121,694,1),(1604154592559,975,1)],
  .minus 9090010571379953193669359 2 [(10929031565283577,1152,1)],
  .minus 13387866057158995488632459 2 [(608539366234499794937839,1366,1)],
  .minus 14917927705999448643179983 2 [(100913837510721377,1187,1)],
  .minus 15050277030788852196180911 2 [(125757113,638,1),(163380179,649,1)],
  .minus 15892208170812217641503507 2 [(41171523758580874718921,1342,1)],
  .minus 16734152964124317551456129 2 [(84057994150157,1063,1)],
  .minus 20707097955728102113219811 2 [(20562631,537,1),(88831733,618,1)],
  .minus 21812805319417789320410297 2 [(907455986932549,1103,1)],
  .minus 24743885460204136700786069 2 [(6204585120412270988161,1320,1)],
  .minus 25418552418154184944929181 2 [(365092882124381,1083,1)],
  .minus 29289881992769217537322789 2 [(89397630274967395333,1270,1)],
  .minus 38425694352586097496788869 2 [(24399517,547,1),(792446714197,959,1)],
  .minus 71614909241996352434629793 2 [(1660996261280483,1117,1)],
  .minus 75526613926163458187217229 2 [(5626617272684587,1135,1)],
  .minus 80068816604640225174168227 2 [(3254393,428,1),(1473859039399,973,1)],
  .minus 83724298550026550122951183 2 [(176633541244781751314243,1358,1)],
  .minus 101172110123681739501794563 2 [(141226413887683,1071,1)],
  .minus 116473545407395444003999453 2 [(154065536253168576724867,1357,1)],
  .minus 162027553363130703081421369 2 [(1567836877,751,1),(4596346093,801,1)],
  .minus 180628193173093581033092521 2 [(12452149,508,1),(29522299,560,1)],
  .minus 256575613086394504092338969 2 [(424792562232407,1087,1)],
  .minus 302106455704653832748868917 2 [(75526613926163458187217229,1406,1)],
  .minus 305022629017850219339150173 2 [(25418552418154184944929181,1402,1)],
  .minus 309053956906604842640184181 2 [(37693657,573,1),(78115811,613,1)],
  .minus 325651870863168937453849843 2 [(5676740070131592536587,1317,1)],
  .minus 403151373053498042340561907 2 [(65239441408528741,1179,1)],
  .minus 409851439274822200023803339 2 [(3164883929,786,1),(272735394829,930,1)],
  .minus 506411407005048127695170431 2 [(1242977,361,1),(2190150705731,981,1)],
  .minus 538297830472106857983507851 2 [(10882255260529157,1151,1)],
  .minus 544612569500342043314746721 2 [(116176591,632,1),(2087289559,766,1)],
  .minus 790823821103545592004127649 2 [(53581266023632211,1177,1)],
  .minus 1169464324234236742947931687 2 [(669796291084900769156891,1369,1)],
  .minus 1325035760090467119509877173 2 [(8093106447988487451503,1322,1)],
  .minus 1389926425126440101076892259 2 [(203622388679525359079533,1359,1)],
  .minus 1528253523227350758683215009 2 [(1669215427662602188279,1304,1)],
  .minus 1808695374032836517947944091 2 [(15700208569,852,1),(2178143251849,980,1)],
  .minus 1906163988871077942891353401 2 [(13853801828247099331,1245,1)],
  .minus 2221313589150806838059473021 2 [(837320973895025161,1222,1)],
  .minus 2351482390917515197496356723 2 [(4847419561,803,1),(157086927649,917,1)],
  .minus 2488099035445347449209772899 2 [(639539508572157517,1213,1)],
  .minus 2595411278972375431902571823 2 [(1772888362442083,1118,1)],
  .minus 2599365621335096929018248967 2 [(23079268403111797,1162,1)],
  .minus 2759727715919846766134855447 2 [(85585719797,904,1),(5116659641809,1000,1)],
  .minus 5225741790406102291567460207 2 [(653981225463606413,1214,1)],
  .minus 7657729047741593877379866353 2 [(3009574517,783,1),(189041235143,922,1)],
  .minus 7872328346814400443123855107 2 [(6439040839680101,1140,1)],
  .minus 7872503629133652197627348867 2 [(5322337421,808,1),(3167643989249,987,1)],
  .minus 8040735199081708109041908917 2 [(5073657308501,999,1),(56600021797247,1057,1)]
]
private def certs_12 : List Cert := [
  .minus 9121124534334380237605953271 2 [(288778268353423,1081,1)],
  .minus 10396021138840354521031811641 2 [(979625783,727,1),(10057594231,833,1)],
  .minus 16343754151965223385826116263 2 [(29289881992769217537322789,1403,1)],
  .minus 18873970558869210162468277751 2 [(16179467,527,1),(10548332629,838,1)],
  .minus 20295158244902460317341123723 2 [(94080249149547881603,1271,1)],
  .minus 20911464649490854485103294291 2 [(29263120967,868,1),(46122027097,883,1)],
  .minus 21436808586871934206828504819 2 [(790632176620515731,1218,1)],
  .minus 21945787683588481523590144663 2 [(1007939,344,1),(11925201345557,1018,1)],
  .minus 22154672198189225173822145581 2 [(7863350604815351,1145,1)],
  .minus 23510302914526419927597133547 2 [(2695887776825993,1123,1)],
  .minus 24879962801173828943775408863 2 [(10524444941,837,1),(12887559690223,1023,1)],
  .minus 25873948877682797382517248701 2 [(15653304497,851,1),(61447526034259,1058,1)],
  .minus 26614715382880078564464347731 2 [(1249912304218384669,1224,1)],
  .minus 27768464281437485386071519847 2 [(2615757118600435592963,1308,1)],
  .minus 33231572403216891821521757473 2 [(740858011197817,1100,1)],
  .minus 72330280930993498044994280353 2 [(2909036395229789979287093,1382,1)],
  .minus 73959315515059874302657419433 2 [(434903588826683,1088,1)],
  .minus 74582607344669668249045145659 2 [(14107,23,1),(19759,51,1),(334544897,683,1)],
  .minus 114133359626296973124492955159 2 [(9355690334267479,1148,1)],
  .minus 117906725226730466709190365917 2 [(94550383,621,1),(20008097771,856,1)],
  .minus 142450036909002040666310342171 2 [(1444336840344899,1112,1)],
  .minus 146725381173283564273721730233 2 [(21589275734214975550177,1334,1)],
  .minus 173568023875800373561194200021 2 [(179137697,654,1),(754026743,712,1)],
  .minus 202892134887705711735999507749 2 [(227614931,659,1),(38978500531,880,1)],
  .minus 245236606633546678108784477507 2 [(127053354771792292612621,1355,1)],
  .minus 265402529797384717157732656879 2 [(789257475586061789,1217,1)],
  .minus 275859016917320138793985446871 2 [(2045056367,764,1),(521437499576069,1092,1)],
  .minus 284900073818004081332620684343 2 [(142450036909002040666310342171,1461,1)],
  .minus 364512877053659369139172628453 2 [(30284080147011708196001,1339,1)],
  .minus 423826818819090557852086280653 2 [(44416513612158991,1172,1)],
  .minus 428028440604235037393299229587 2 [(23876047846441865039081,1335,1)],
  .minus 595413268457994461520156943487 2 [(646737025312764854873183,1368,1)],
  .minus 666477321307217405296446950687 2 [(33527656187,872,1),(12624290218321,1021,1)],
  .minus 716205611858484986974067574283 2 [(533817171740173291,1209,1)],
  .minus 759495629641499735530656457339 2 [(302106455704653832748868917,1414,1)],
  .minus 927137428069045443699038250223 2 [(355723,271,1),(53047569262139,1055,1)],
  .minus 966940242739858427333084533501 2 [(874663267969116623548697,1372,1)],
  .minus 982920366798834142415458154123 2 [(3692445089,792,1),(2400436382719,983,1)],
  .minus 1077585210359104373690336086271 2 [(117776055424828327,1190,1)],
  .minus 1222431983268198851389793771561 2 [(12498026111,843,1),(623135428957,956,1)],
  .minus 1360937984858367963823717329931 2 [(1296835410516535608686351,1376,1)],
  .plus 2316176142387868420013780774813 2 2316176142387868420013780774810 2316176142387868420013780774811 [(24743885460204136700786069,1401,1)],
  .minus 2575111547327739621558432653131 2 [(362831523288635795753,1288,1)],
  .minus 3199806445601134238896353875039 2 [(160996793354063099,1194,1)],
  .minus 3984598138852496478132268191607 2 [(605541965152597752556567,1365,1)],
  .minus 4208181368978692479236999820557 2 [(4718517329239970756362099,1387,1)],
  .minus 5147624513027594403938385486617 2 [(6658051,474,1),(245995542460961,1079,1)],
  .minus 6139629830672907593062195147141 2 [(3007527722957091558799,1310,1)],
  .minus 7056210584773627266406049138747 2 [(5368493579100047479,1237,1)],
  .minus 9288147891258435627119230724617 2 [(3198720829399253,1126,1)],
  .minus 11340245085881475540058746834941 2 [(31580242306909739,1166,1)],
  .minus 15765824239003176604801642918871 2 [(17792001876962603,1157,1)],
  .minus 17786831664388385639540609449919 2 [(2117971,396,1),(10139816208227,1012,1)],
  .minus 20782338075466986758123432592029 2 [(102569756659,907,1),(872750100491,963,1)],
  .minus 22199238997070727026111955027803 2 [(49859380998676745071,1262,1)],
  .minus 22482644899902624205785911480569 2 [(26411461895200441,1164,1)],
  .minus 23544016153451795767343888993083 2 [(1581229488522230706407,1303,1)],
  .minus 24005149134050152740175552559921 2 [(30093321726650593093,1257,1)],
  .minus 36873094583493540875002768994597 2 [(3495984330922328993029,1311,1)],
  .minus 37022711721193366546685774897939 2 [(117906725226730466709190365917,1460,1)],
  .minus 39635089202756291377508064391531 2 [(325651870863168937453849843,1417,1)],
  .minus 41139067603640555191207963674131 2 [(445302049761914465933,1289,1)],
  .minus 48010298268100305480351105119843 2 [(24005149134050152740175552559921,1498,1)],
  .minus 50297286448243815947909641091143 2 [(570886458199320961,1210,1)],
  .minus 55639851957833359476209416341839 2 [(869653171703173146119,1295,1)],
  .minus 57509617104024989579510620878739 2 [(1016414344876748682089,1297,1)],
  .minus 87725934332209029200953723455443 2 [(1809551,388,1),(80507114801,903,1)],
  .minus 120049925049034398360003516448801 2 [(16223087,528,1),(218641089871,925,1)],
  .minus 122207278975718505286668459356851 2 [(31383304923079969,1165,1)],
  .minus 137259767047286905046852048346217 2 [(1050283227710319461479,1298,1)],
  .minus 204807877790507639822970772250801 2 [(15318411279257,1029,1),(1453265971317757,1113,1)],
  .minus 211047161836735056892472515244671 2 [(38694223619,879,1),(1559095092646921,1115,1)],
  .minus 334326184082118173215564979279537 2 [(24713604053652943121633,1337,1)],
  .minus 387979702237074869838871293838679 2 [(22484513,543,1),(228097969189,926,1)],
  .minus 441805643579262318529590928732357 2 [(41466197951,882,1),(556450577524727,1094,1)],
  .minus 487509443617262997917887804267579 2 [(47446668849394901,1173,1)],
  .minus 496183233726077247896981846353559 2 [(1294379293,742,1),(1352823929145313,1109,1)],
  .minus 561637788200698505586751093077881 2 [(120812426301299137217,1272,1)],
  .minus 598170999854226657083702020767389 2 [(184309,224,1),(631549,314,1),(44163551,584,1)],
  .minus 603913908850682936944610876694181 2 [(6094019,463,1),(28063832723,864,1)],
  .minus 638247076419099460048010866294801 2 [(185076523153,921,1),(2823475316141,985,1)],
  .minus 674441805245315307981632098338961 2 [(4090340246485432328846077,1384,1)],
  .minus 698811648015670834039137342985421 2 [(3226157083862130007,1235,1)],
  .minus 720876999159329403507228960053333 2 [(21436808586871934206828504819,1447,1)],
  .minus 1076076970450977718132770818562511 2 [(107564711,628,1),(3340057404287,988,1)],
  .minus 1090396118356636919053682976461251 2 [(985446563,728,1),(34465408490533,1048,1)],
  .minus 1091124048061314199606834155321503 2 [(2425469,405,1),(2704841,414,1),(3626951,430,1)],
  .minus 1369348016401209577872455044104653 2 [(103471,182,1),(3173680960438823,1125,1)],
  .minus 1737108787038144605727837994316993 2 [(8952307837902625573933,1324,1)],
  .minus 2052606964088092834074467951937781 2 [(2595411278972375431902571823,1433,1)],
  .minus 2260974161613860528194593254145943 2 [(311563908887626477991,1284,1)],
  .minus 3031143433229187123808738583982859 2 [(12929924625749944151,1244,1)],
  .minus 3171174949972725903642141180851651 2 [(2171012209274705371,1229,1)],
  .minus 5122038526302274216418747148294217 2 [(759495629641499735530656457339,1475,1)],
  .minus 5184641715559272317588598148525027 2 [(20295158244902460317341123723,1445,1)],
  .minus 6584951497934181223900304968110317 2 [(5775185826970219659920933,1389,1)],
  .minus 7322606326917742975633633255349917 2 [(2463761067111775247,1232,1)],
  .minus 8363682800195059654669401770947301 2 [(14906209,522,1),(91174323987932579,1185,1)],
  .minus 9939319987592939192368240789657597 2 [(1868695550997973493,1227,1)],
  .minus 11218922368217717408375257417734539 2 [(14615264560613459593,1246,1)],
  .minus 15214884463485754652313365682102697 2 [(44843775549720466789,1260,1)],
  .minus 32518345024022324091551700063655271 2 [(226123603246970743,1197,1)],
  .minus 44923838556042632272998965863255249 2 [(117254923,633,1),(5590672097,811,1)],
  .minus 46377813184847964956466530034087367 2 [(67502480874629130031589,1345,1)],
  .minus 48587204674979791179564507299275709 2 [(2575111547327739621558432653131,1483,1)],
  .minus 58402196079226436234741155333984217 2 [(14297186765567400328729,1330,1)],
  .minus 66830384570149765500544713497995807 2 [(25407859003819,1042,1),(2387023046687843,1122,1)],
  .minus 67499859160952759180258513442185623 2 [(321388372257763157,1202,1)],
  .minus 67499859160952759180258513442188153 2 [(109774661873,909,1),(89841326250209,1065,1)],
  .minus 67738768138472280533084677894977547 2 [(1057909353524038364191,1299,1)],
  .minus 72692156019487586828501424790726097 2 [(57509617104024989579510620878739,1506,1)],
  .minus 72692156019487586828501424790728827 2 [(79613,155,1),(1777441,387,1),(29436998081,869,1)],
  .minus 127275362562716979538550873617295833 2 [(22277437216730500759,1255,1)],
  .minus 146761642581258046775880610824838621 2 [(3532060392796513797907,1312,1)],
  .minus 206475712677002638872947882530013599 2 [(225468611700224815501,1281,1)],
  .minus 242072673903039461758621742831953793 2 [(20782338075466986758123432592029,1494,1)],
  .minus 382075916625253973200104662688434279 2 [(3637635423283,990,1),(411843684699600949,1204,1)],
  .minus 719131238892541166384587368876508009 2 [(159685466295109743749,1274,1)],
  .minus 969196859008174486335948024666352777 2 [(4995666073,805,1),(681441200437,958,1)],
  .minus 1099960213213567128917520373226304319 2 [(126275365914644504046173,1354,1)]
]
private def certs_13 : List Cert := [
  .minus 1308567662996042630151383730415107467 2 [(1650250141827260625217373,1378,1)],
  .minus 1592409039199048903846782820840324343 2 [(1360937984858367963823717329931,1481,1)],
  .minus 1640239397783532909534854968244253367 2 [(16879925521862799786067,1331,1)],
  .minus 1696846334082055508940157245986241017 2 [(6139629830672907593062195147141,1488,1)],
  .minus 2421818993927337069060394676207970337 2 [(514304059781,951,1),(51168588893623,1053,1)],
  .minus 2507717431422154274632360912228439597 2 [(287933248447352722657,1283,1)],
  .minus 2845576099409200360294554130701082741 2 [(182195241590652895103,1276,1)],
  .minus 4154583683688190966618859176114900499 2 [(101542943,625,1),(1819535962251149,1119,1)],
  .minus 5104959802040973910311477732558659201 2 [(73047467,611,1),(190699131366532903,1195,1)],
  .minus 6121758659097711024322503704089231687 2 [(1906163988871077942891353401,1429,1)],
  .minus 6679811644618555073986863082958286157 2 [(287820165212874145604023,1362,1)],
  .minus 7257590932529989535883359185968918121 2 [(370495253341,941,1),(77841363464387,1060,1)],
  .minus 7851405977976255780908302382490644803 2 [(1308567662996042630151383730415107467,1561,1)],
  .minus 9830059648045615575155226566838008519 2 [(10396021138840354521031811641,1442,1)],
  .minus 12364087642924945196321451981937359709 2 [(73923731123071263731963,1347,1)],
  .minus 13520474920229954839920223721793645937 2 [(876858571,720,1),(313649579177537179,1200,1)],
  .minus 14954489801364747845264390308500819047 2 [(50297286448243815947909641091143,1504,1)],
  .minus 21549783514283917822238406414629043593 2 [(82190432184597918722111,1349,1)],
  .minus 25712037364295126230605480983734757497 2 [(25873948877682797382517248701,1452,1)],
  .minus 29222371815488069375448681426689158823 2 [(83724298550026550122951183,1408,1)],
  .minus 32517557900437579743026533235938081811 2 [(9121124534334380237605953271,1441,1)],
  .minus 42535295865117307932925299354618930277 2 [(3199806445601134238896353875039,1484,1)],
  .minus 42535295865117307932925299354618932797 2 [(1117866443,735,1),(435504706123576699,1206,1)],
  .minus 42535295865117307933004435081571416407 2 [(1442920723782424336327,1302,1)],
  .minus 42535295865117307933004435081571419017 2 [(7626078619051189921553,1321,1)],
  .minus 42535295865117307933005824382244132181 2 [(856163274668983,1102,1),(42607579558669123,1171,1)],
  .minus 42535295865117307933005824382244134751 2 [(13387866057158995488632459,1394,1)],
  .minus 42535295865117307933010783281518251923 2 [(7872503629133652197627348867,1439,1)],
  .minus 42535295865117307933010783281518254563 2 [(1389926425126440101076892259,1426,1)],
  .minus 46488968975156308813172408501868473887 2 [(284900073818004081332620684343,1468,1)],
  .minus 47685809665594415399008465416078010883 2 [(1325035760090467119509877173,1425,1)],
  .minus 48877267209296067029248334791955603683 2 [(9015854047051084031111,1325,1)],
  .minus 49365576328642855597242207545739848137 2 [(20894417,538,1),(452064332979473,1090,1)],
  .minus 51122400236762007784700045406548521651 2 [(137259767047286905046852048346217,1510,1)],
  .minus 60822912176225172610087062845310828523 2 [(162027553363130703081421369,1411,1)],
  .minus 86186142641812892267851250432224960909 2 [(1460917541,749,1),(2079216563233,978,1)],
  .minus 128559577115469477788427343074743122537 2 [(364512877053659369139172628453,1469,1)],
  .minus 170141183460469231731689334680489976841 2 [(22199238997070727026111955027803,1495,1)],
  .minus 170141183460469231731689334680489979421 2 [(273636867133142485022081,1361,1)],
  .minus 198465865026068859170459820982482771659 2 [(5052979909183,998,1),(28568443065917,1044,1)],
  .minus 208652940766082656740842819689233603331 2 [(894341221,721,1),(70928726920591,1059,1)],
  .minus 227201521069770027465286480021936576367 2 [(309053956906604842640184181,1416,1)],
  .minus 227201521069770027465286480021936578997 2 [(245236606633546678108784477507,1465,1)],
  .minus 272326642258812639429415789683577595801 2 [(180628193173093581033092521,1412,1)],
  .minus 294178077660721098181937815327854424997 2 [(20707097955728102113219811,1399,1)],
  .minus 294178077660721098181937815327854427547 2 [(163122649,648,1),(4671654784220119,1133,1)],
  .minus 296008760233079703446294328895733493587 2 [(15892208170812217641503507,1397,1)],
  .minus 296008760233079703446294328895733496287 2 [(122207278975718505286668459356851,1509,1)],
  .minus 474826004243919800418220980886355320559 2 [(207223894875519340991,1280,1)],
  .minus 642669965741581601438879934452094554743 2 [(125880015787500451588421,1353,1)]
]
private def certs_14 : List Cert := [
  .minus3 707381711065450783124932810088031516949 2 9913589682434 [(2,0,2),(42473,112,1),(172134763,651,1)],
  .minus 825725010435831708313039031614392713087 2 [(4960821161,804,1),(20943995835181123,1159,1)],
  .minus 825725010435831708313039031614392715597 2 [(9830059648045615575155226566838008519,1574,1)],
  .minus 826116256784536931178073854553252332929 2 [(211047161836735056892472515244671,1512,1)],
  .minus 1020687531984154668219923824737435656843 2 [(5191100033627,1001,1),(21894982270695762287,1254,1)],
  .minus 1038494900527533600524934574393797384503 2 [(6587141443903596933618227,1390,1)],
  .minus 1399169768079503817156832266065722383737 2 [(331616747856529255789,1286,1)],
  .minus 1477085022944233476006470237867298554981 2 [(403151373053498042340561907,1418,1)],
  .minus3 2023371337875872408300183510887753768549 2 223709296667779 [(8969,0,1),(27687919019,863,1)],
  .minus 3139000044711360528319860477081784044721 2 [(5702753902983704398883,1318,1)],
  .minus 3553979325723560897555058594734791290697 2 [(4906359938663,997,1),(1303419685971019,1108,1)],
  .minus 4425369202256386209529739655871986241879 2 [(914835435095086504961593,1373,1)],
  .minus 5129867806576776793368518335613997813827 2 [(16343754151965223385826116263,1443,1)],
  .minus 6249761541915195826289703677625742743887 2 [(209872414831,924,1),(12845257233997900013,1243,1)],
  .minus 9110754641823405888963218101004031131687 2 [(98275106774098619602847,1350,1)],
  .minus 21924626130300820444454758315274466074513 2 [(10692220723858733481127,1327,1)],
  .minus 24496500767619712037278171793698455764233 2 [(1020687531984154668219923824737435656843,1615,1)],
  .minus 24687709534723458649649405033994275580281 2 [(16193188090447,1032,1),(405126234700650443,1203,1)],
  .minus 24687709534723458649649405033994275583101 2 [(327662124640180740079,1285,1)],
  .minus 28027425864086056229418334326883927235021 2 [(903900307,723,1),(4808866883377,996,1)],
  .minus 30096441653941012998719817166430619179747 2 [(6718541,475,1),(7965073,485,1),(1110242431,734,1)],
  .minus 32724524450620915083473589156103659956599 2 [(38425694352586097496788869,1404,1)],
  .minus 32724524450620915083473589156103659959249 2 [(7657729047741593877379866353,1437,1)],
  .minus 33605034158176104758909467448415311978803 2 [(22954743645764423,1161,1),(51471285274424947,1175,1)],
  .minus 33605034158176104758909467448415311981603 2 [(595413268457994461520156943487,1472,1)],
  .minus 39321627672447483305416040069579598379579 2 [(7257590932529989535883359185968918121,1572,1)],
  .minus 39321627672447483305416040069579598382369 2 [(5091824701,807,1),(45811775923760061863,1261,1)],
  .minus 46569954891206520938040370920317044854397 2 [(202509240459571,1076,1),(63097278102485637419,1263,1)],
  .minus 46569954891206520938040370920317044856957 2 [(428028440604235037393299229587,1471,1)],
  .minus 58195474492926505225118285151941496806689 2 [(594401543246240466275989,1364,1)],
  .minus 61154487644039467194970901357059422378871 2 [(8564653,488,1),(17741035789996508411,1249,1)],
  .minus 68967796697802820815251986282270846242563 2 [(46377813184847964956466530034087367,1544,1)],
  .minus 72792003066707521782759278487906260837131 2 [(181893107881361,1073,1),(122587463521197977,1191,1)],
  .minus 78717168758702982866992048343417699440171 2 [(2351482390917515197496356723,1431,1)],
  .minus 83216961706891904625560668094040948931651 2 [(37022711721193366546685774897939,1500,1)],
  .minus 89497308719484171405369931386594217119869 2 [(1076076970450977718132770818562511,1525,1)],
  .minus 89716205028390781118360803129935642256279 2 [(8363682800195059654669401770947301,1538,1)],
  .minus 89716205028390781118360803129935642258869 2 [(67738768138472280533084677894977547,1550,1)],
  .minus3 116022627770262335779064742169640106742597 2 43858026267683 [(19,0,1),(142189,211,1),(26628857,553,1)],
  .minus 116022627770262335779064742169640106745217 2 [(33231572403216891821521757473,1455,1)],
  .minus 120656355746142189673556076517599221253703 2 [(44923838556042632272998965863255249,1543,1)],
  .minus 121408071408603381605875552949334615708119 2 [(47685809665594415399008465416078010883,1591,1)],
  .minus 131509895339504567311053240901850955434299 2 [(6449985636901,1006,1),(1363029964339111,1110,1)],
  .minus 131509895339504567311053240901850955436969 2 [(49365576328642855597242207545739848137,1593,1)],
  .minus 240348493914131651483144687440480275084353 2 [(581075233129609,1095,1),(20132158700311477,1158,1)],
  .minus 245943667352747495184986545324836518905237 2 [(966940242739858427333084533501,1477,1)],
  .minus 245943667352747495184986545324836518907977 2 [(11395797150553,1017,1),(78638313176287,1061,1)],
  .minus 263095513563609845333457099783293592894157 2 [(21924626130300820444454758315274466074513,1626,1)],
  .minus 279833953615900763431366453213144476747401 2 [(1399169768079503817156832266065722383737,1617,1)],
  .minus 279833953615900763431366453213144476749941 2 [(2845576099409200360294554130701082741,1567,1)]
]
private def certs_15 : List Cert := [
  .minus 375015121014769190726596621458874826755009 2 [(729402432893671248197,1294,1)],
  .minus 375015121014769190726596621458874826757719 2 [(52950558432469,1054,1),(1221477485737837,1106,1)],
  .minus 496314401874027565508302488114817964836901 2 [(1221736173023,969,1),(189711240964973187419,1277,1)],
  .plus 496314401874027565508302488114817964839621 2 496314401874027565508302488114817964839618 496314401874027565508302488114817964839619 [(5104959802040973910311477732558659201,1569,1)],
  .minus 496872650741000253118769753736540535366219 2 [(720876999159329403507228960053333,1524,1)],
  .minus 581141670936122601919884539796940948335217 2 [(11624796291263679037487,1329,1)],
  .minus 592394911842094830116181125478061067848489 2 [(11218922368217717408375257417734539,1540,1)],
  .minus 732494364631653980460803945342360620739879 2 [(9791958893,831,1),(33865681741585493,1167,1)],
  .minus 732494364631653980460803945342360620742539 2 [(74582607344669668249045145659,1458,1)],
  .minus 759378079489481076420827811940418548991399 2 [(116473545407395444003999453,1410,1)],
  .minus 759378079489481076420827811940418548994089 2 [(2502679794238719474979,1307,1)],
  .minus 783163027269049230720326042061704352801851 2 [(927137428069045443699038250223,1476,1)],
  .minus 783163027269049230720326042061704352804451 2 [(120049925049034398360003516448801,1508,1)],
  .minus 821163821909383688099598786622243755323569 2 [(11340245085881475540058746834941,1491,1)],
  .minus 821163821909383688099598786622243755326249 2 [(1646674615678784869,1226,1),(207093054669846954149,1279,1)],
  .minus 1411203727288694419150760642358099366672449 2 [(6679811644618555073986863082958286157,1571,1)],
  .minus 2236105726815261281036716043420142316645291 2 [(716205611858484986974067574283,1474,1)],
  .minus 2236105726815261281036716043420142316648051 2 [(23544016153451795767343888993083,1497,1)],
  .minus 2456099747490909266107753200638990574190547 2 [(409851439274822200023803339,1419,1)],
  .minus 2548163524436170843234762838534424693056053 2 [(544612569500342043314746721,1422,1)],
  .minus 3360906721431234329463297758582029088479871 2 [(6121758659097711024322503704089231687,1570,1)],
  .minus 3883072041196406444164264736811283349467831 2 [(423826818819090557852086280653,1470,1)],
  .minus 4227390153806060332478933198865870445102769 2 [(9110754641823405888963218101004031131687,1625,1)],
  .minus 5778904212196451569954133412420348290705213 2 [(4123849,440,1),(9746513703076238119,1241,1)],
  .minus 5811416709361226019198845397969409483352171 2 [(581141670936122601919884539796940948335217,1666,1)],
  .minus 6303105228174514718033316043380411098899511 2 [(242072673903039461758621742831953793,1556,1)],
  .plus 6303105228174514718033316043380411098902321 7 2101035076058171572677772014460137032967439 2101035076058171572677772014460137032967440 [(7322606326917742975633633255349917,1537,1)],
  .minus 8562010904184750784316087048343282708370511 2 [(21945787683588481523590144663,1448,1)],
  .minus 9586891455322808134998568581685737155682643 2 [(32517557900437579743026533235938081811,1581,1)],
  .minus 9586891455322808134998568581685737155685523 2 [(18577207367,855,1),(18758785807274887511,1251,1)],
  .minus 16345309013680035746100687594623885577030811 2 [(5184641715559272317588598148525027,1535,1)],
  .minus 16345309013680035746100687594623885577033581 2 [(1222431983268198851389793771561,1480,1)],
  .minus 18032123632552249139007387044877876430003499 2 [(265402529797384717157732656879,1466,1)],
  .minus 18032123632552249139007387044877876430006339 2 [(9288147891258435627119230724617,1490,1)],
  .minus 19304092135358559814557564772559073909878797 2 [(7801664935127662895570501,1392,1)],
  .minus 27844615746143589807917833165647833080361707 2 [(361696479139,939,1),(20019813202943156221,1253,1)],
  .minus 27844615746143589807917833165647833080364537 2 [(1159666139,736,1),(359961353577042037763,1287,1)],
  .minus 34868500256167356115193072387816456900110247 2 [(15214884463485754652313365682102697,1541,1)],
  .minus 34868500256167356115193072387816456900113027 2 [(5811416709361226019198845397969409483352171,1685,1)],
  .minus 40993167576599244700170353730318493013974451 2 [(244530722395532781509839,1360,1)],
  .minus 43250386742704875732748724888041846348164529 2 [(487995197867,950,1),(200473345960271387137,1278,1)],
  .minus 57138158224249049235760326044127120423201701 2 [(12364087642924945196321451981937359709,1575,1)],
  .minus3 57138158224249049235760326044127120423204661 2 30109825585553938 [(9224687,492,1),(3874836157,794,1)],
  .minus 65878370237393635561761617778609174804521839 2 [(120656355746142189673556076517599221253703,1651,1)],
  .minus 67543210670000000000000000000035408275707171 2 [(334326184082118173215564979279537,1513,1)],
  .minus 67543210670000000000000000000035408275710081 2 [(564880027,699,1),(2390044749313836850783,1306,1)],
  .minus 104027481330834257338743517527903475665758791 2 [(675929,316,1),(4235557,442,1),(18993811266349,1033,1)],
  .minus 154224979076206962323522613341862963773809831 2 [(4376886372701,994,1),(498860456681361641,1208,1)],
  .minus 188479104846723209823667358598277937498002927 2 [(67055442867633826271473,1344,1)],
  .minus 207969416335951167080102826337901740844333777 2 [(9893630413,832,1),(5746631864280277,1136,1)]
]
private def certs_16 : List Cert := [
  .minus 207969416335951167080102826337901740844336627 2 [(666477321307217405296446950687,1473,1)],
  .minus 219738735385230556619127260775630622783317727 2 [(3692527,432,1),(11999461,506,1),(4122671023,797,1)],
  .minus 223299284296447130295691752422837747967695741 2 [(59369043751,892,1),(7770601676941,1010,1)],
  .minus 263619970464870853137044026323047878778740673 2 [(3553979325723560897555058594734791290697,1621,1)],
  .minus 263619970464870853137044026323047878778743603 2 [(3984598138852496478132268191607,1485,1)],
  .plus 331830844242438758343888693612183273423929509 2 331830844242438758343888693612183273423929506 331830844242438758343888693612183273423929507 [(29222371815488069375448681426689158823,1580,1)],
  .minus 340587800546477393091317221235178527030446129 2 [(36873094583493540875002768994597,1499,1)],
  .minus3 346957852617085906728056091444171299266839427 2 23758552465693263 [(63358037,598,1),(1735004021,757,1)],
  .minus 477902455763341673513426865463367693043761239 2 [(441805643579262318529590928732357,1515,1)],
  .minus 616209007875619729613799116789178280256255963 2 [(784410822991498751656807,1371,1)],
  .plus 687922840121662519162813741922740019530791299 2 687922840121662519162813741922740019530791296 687922840121662519162813741922740019530791297 [(34664719843131239,1168,1),(73479991401243646787,1268,1)],
  .minus 697782925819809251777517908361419843525251151 2 [(1975996817,763,1),(618235928258350049,1212,1)],
  .minus 720452355807208441269132167362735205447910557 2 [(4154583683688190966618859176114900499,1568,1)],
  .plus 1055126025065438870554541266664834278435196863 3 1055126025065438870554541266664834278435196861 1055126025065438870554541266664834278435196862 [(1808695374032836517947944091,1428,1)],
  .minus 1084570525064012130609042983580945690633390113 2 [(4208181368978692479236999820557,1486,1)],
  .minus 1161831703699179138751374324855353562230346371 2 [(48877267209296067029248334791955603683,1592,1)],
  .minus 1362351202185909572365268884940714108121784517 2 [(340587800546477393091317221235178527030446129,1717,1)],
  .minus 1620793037512421045613555859641699213787415509 2 [(430045747303,947,1),(16237540661082615331,1248,1)],
  .minus 1861055565361010826821226383045135098864578139 2 [(30274865483651,1045,1),(9039175040297497,1147,1)],
  .minus 1861055565361010826821226383045135098864581289 2 [(4991727902573591271858443,1388,1)],
  .minus 2081747115702515440368336548665027795601036563 2 [(346957852617085906728056091444171299266839427,1718,1)],
  .minus 3131055535361010126621226066046075903836032319 2 [(1640239397783532909534854968244253367,1563,1)],
  .minus 3131055535361010126621226066046075903836035259 2 [(2599365621335096929018248967,1434,1)],
  .minus 3131055535361010126621226066046237223530169911 2 [(593482949867,954,1),(43307843180123,1051,1)],
  .minus 3131055535361010126621226066046237223530172661 2 [(168373069,650,1),(2185116126287352524359,1305,1)],
  .minus 3131055535361010126621226066046365605774460357 2 [(6249761541915195826289703677625742743887,1624,1)],
  .minus 3131055535361010126621226066046365605774463337 2 [(387979702237074869838871293838679,1514,1)],
  .minus 4065502128522064524619221663023092528263646181 2 [(302908106992857829,1199,1),(440363492332603687,1207,1)],
  .minus3 4131002074353108734377020038047179756955408801 7 1363189709971594 [(2,0,5),(7643,0,1),(25402847429,860,1)]
]
private def certs_17 : List Cert := [
  .plus 4131002074353108734377020038047179756955411691 2 4131002074353108734377020038047179756955411688 4131002074353108734377020038047179756955411689 [(719131238892541166384587368876508009,1558,1)],
  .minus 4403125952285706460732140665307231893016554969 2 [(101545712450564767769743,1351,1)],
  .minus 5080748552307802136745348843993289136928438833 2 [(202892134887705711735999507749,1464,1)],
  .minus3 5080748552307802136745348843993289136928441703 2 2274555050003721 [(3,0,2),(587,0,1),(915049,336,1),(1080767,352,1)],
  .minus 5371445709319044737262133841891435189246423893 2 [(666253661,703,1),(27608917253718785929613,1338,1)],
  .minus 5371445709319044737262133841891435189246426843 2 [(24496500767619712037278171793698455764233,1627,1)],
  .minus 5654373145401696294710020757948338124940087811 2 [(188479104846723209823667358598277937498002927,1709,1)],
  .minus 5654373145401696294710020757948338124940090881 2 [(907800829139969,1104,1),(67510290067569495257,1264,1)],
  .minus 5955384313407062386378427907332564092770163471 2 [(109874978114851,1067,1),(19486027807309386997,1252,1)],
  .minus 6191547812503076044410640157459451246935624227 2 [(474826004243919800418220980886355320559,1609,1)],
  .plus 6191547812503076044410640157459451246935627197 2 6191547812503076044410640157459451246935627194 6191547812503076044410640157459451246935627195 [(17786831664388385639540609449919,1493,1)],
  .minus 6805203989759114948045836315196113348013218309 2 [(642669965741581601438879934452094554743,1610,1)],
  .minus 6805203989759114948045836315196113348013221319 2 [(382075916625253973200104662688434279,1557,1)],
  .minus3 7031007008044129049007743326046920813201883089 11 2215830605633078 [(2,0,4),(7,0,2),(179,0,1),(53381,121,1),(347621,268,1)],
  .minus 7031007008044129049007743326046920813201886009 2 [(87725934332209029200953723455443,1507,1)],
  .minus 7504781960039150057079662693141117325908492581 2 [(22154672198189225173822145581,1449,1)],
  .minus 8131004257044129049238443326046185056527292363 2 [(4065502128522064524619221663023092528263646181,1738,1)],
  .minus 8131004257044129049238443326046185056527295533 2 [(110571944183,910,1),(393322383000181,1086,1)],
  .minus 9031007008044129049007443326046152451144301351 2 [(6584951497934181223900304968110317,1536,1)],
  .minus 9031007008044129049007443326046152451144304471 2 [(6046082074484479,1138,1),(17378612424747184197791,1333,1)],
  .minus3 9488402125167585331838699868155745208145942327 2 1044916467234549290 [(4327,0,1),(14083,22,1),(24109,74,1),(920833,338,1)],
  .plus 10294506012661108274371020409047046586957290423 3 10294506012661108274371020409047046586957290421 10294506012661108274371020409047046586957290422 [(17811504157180248523,1250,1),(703338102223690805819,1293,1)],
  .minus 10294506012661108274371020409047046586957293463 2 [(388257946368031,1085,1),(4180109445080531041,1236,1)],
  .minus 11992875179201794783655713706909471566154044469 2 [(86186142641812892267851250432224960909,1596,1)],
  .minus 27285190588640143724834724685871928026778096881 2 [(272326642258812639429415789683577595801,1604,1)],
  .minus 33844855911067878567335731446047145673961611937 2 [(20525816129641,1036,1),(7498616647366231,1143,1)],
  .minus 33844855911067878567335731446047145673961614997 2 [(3883072041196406444164264736811283349467831,1682,1)],
  .minus 41168505012691148171371020409047063515512311557 2 [(1213667441347455767517389,1375,1)],
  .minus 41168505012691148171371020409047063515512314587 2 [(598170999854226657083702020767389,1519,1)]
]
private def certs_18 : List Cert := [
  .plus 66268797012789108271371020409047043863454281431 3 66268797012789108271371020409047043863454281429 66268797012789108271371020409047043863454281430 [(1033764035659,966,1),(110130925534756807,1189,1)],
  .minus3 66268797012789108271371020409047043863454284531 2 2713306279679129730 [(1326755737,743,1),(3458101763,789,1)],
  .plus 86978246948928184579443689514332920133964545497 5 43489123474464092289721844757166460066982272747 43489123474464092289721844757166460066982272748 [(477902455763341673513426865463367693043761239,1719,1)],
  .minus 86978246948928184579443689514332920133964548357 2 [(22482644899902624205785911480569,1496,1)],
  .minus 87049771555108912402752624214145565602094371611 2 [(190356391769179,1074,1),(1143572834975078381,1223,1)],
  .minus 90190880805341554385846517382197716219032158689 2 [(58195474492926505225118285151941496806689,1640,1)],
  .plus 91443085214795976559197222836669197616395797769 11 73154468171836781247357778269335358093116638214 73154468171836781247357778269335358093116638215 [(678222290348903151254539,1370,1)],
  .minus 115214666510467999415128522682982969295146694103 2 [(1413910524859795514288761,1377,1)]
]
private def certs_19 : List Cert := [
  .plus 136431662209818126978972961753785795897917760341 2 136431662209818126978972961753785795897917760338 136431662209818126978972961753785795897917760339 [(1298733965615467,1107,1),(781979129285760799,1216,1)],
  .minus 140848168320575549094411902396593287924746554933 2 [(4040848375437195261920713,1383,1)],
  .minus 158841722196287575103963221084465343669528238307 2 [(9090010571379953193669359,1393,1)],
  .minus 159560963064630157392178028656945107051144216821 2 [(2221313589150806838059473021,1430,1)],
  .minus 166705017661531031193955687826754607028509401377 2 [(71614909241996352434629793,1405,1)],
  .minus 211787505321491977023724270072413194523063440029 2 [(89497308719484171405369931386594217119869,1646,1)],
  .minus 253907540544862769632790682079021041277643986793 2 [(4425369202256386209529739655871986241879,1622,1)],
  .minus 268556748745096370836254664858396699648433508883 2 [(30096441653941012998719817166430619179747,1631,1)],
  .minus 281214014601067102014332209222048084955765767559 2 [(43250386742704875732748724888041846348164529,1701,1)],
  .minus 281214014601067102014332209222048084955765770609 2 [(2440811555965030637,1231,1),(3009973697589925459,1234,1)],
  .minus 584687468121328199919700979479111820768943430237 2 [(5065580123,806,1),(176207500352240918761,1275,1)],
  .minus 584687468121328199919700979479111820768943433367 2 [(204807877790507639822970772250801,1511,1)],
  .minus 738436220076210631391020971540609710918963122783 2 [(208652940766082656740842819689233603331,1601,1)],
  .minus 738436220076210631391020971540609710918963125943 2 [(408914579,692,1),(3888194081,795,1),(86971328024261,1064,1)],
  .minus 791266884504211549534616316721499168310855967607 2 [(826116256784536931178073854553252332929,1614,1)],
  .minus 791266884504211549534616316721499168310855970597 2 [(2121237666481,979,1),(24465770022545179537309,1336,1)],
  .minus 801368923315998575853249601085916204529013004359 2 [(4403125952285706460732140665307231893016554969,1741,1)],
  .minus 801368923315998575853249601085916204529013007539 2 [(12626745902479,1022,1),(31520957974884899545033,1340,1)],
  .minus 820082259560965931143296165383289379517986965581 2 [(5225741790406102291567460207,1436,1)],
  .minus 820082259560965931143296165383289379517986968811 2 [(15050277030788852196180911,1396,1)],
  .minus 847150021285967908094897080289652778092253760117 2 [(211787505321491977023724270072413194523063440029,1782,1)],
  .minus 847150021285967908094897080289652778092253763447 2 [(5122038526302274216418747148294217,1534,1)],
  .minus 849300318873287945326282484351563205501020852451 2 [(173568023875800373561194200021,1463,1)],
  .minus 849300318873287945326282484351563205501020855351 2 [(1898864231536092198962357,1379,1)],
  .minus3 869192163488619189734202893008329725477336365733 2 3875447900286070 [(211,0,1),(21277,62,1),(51306139193,885,1)],
  .minus 869192163488619189734202893008329725477336368813 2 [(3139000044711360528319860477081784044721,1620,1)],
  .minus 889634254774775631708948692963628658556663055143 2 [(1528253523227350758683215009,1427,1)],
  .minus 889634254774775631708948692963628658556663058523 2 [(1016770821800722473412211,1374,1)],
  .minus 891280718259938986094961357355814611376202881797 2 [(26614715382880078564464347731,1453,1)],
  .minus 891280718259938986094961357355814611376202885107 2 [(146761642581258046775880610824838621,1554,1)],
  .minus 911039241053770189711596106207994380132047694921 2 [(1084570525064012130609042983580945690633390113,1725,1)],
  .minus 911039241053770189711596106207994380132047698011 2 [(47468981332098917,1174,1),(204737377013635061,1196,1)],
  .plus 951941408020313518961351734932930315263943064553 3 951941408020313518961351734932930315263943064551 951941408020313518961351734932930315263943064552 [(11126495921,840,1),(284622826278449,1080,1)],
  .minus 951941408020313518961351734932930315263943067553 2 [(72086329199,900,1),(141341702182977272154469,1356,1)],
  .minus3 966709131554656974514379593194005771020806121009 2 43967936848340870 [(523,0,1),(225061,240,1),(398682307,691,1)],
  .minus 966709131554656974514379593194005771020806124289 2 [(55639851957833359476209416341839,1505,1)],
  .minus 1021796261168609173866093556594110821634982233763 2 [(114133359626296973124492955159,1459,1)],
  .minus 1021796261168609173866093556594110821634982236973 2 [(6060135745553,1004,1),(2998289317181939761261,1309,1)],
  .plus 1064409938460957780066017723656332475608744048323 2 1064409938460957780066017723656332475608744048320 1064409938460957780066017723656332475608744048321 [(2302365364872137,1121,1),(4196626421884167302627,1316,1)],
  .minus 1064409938460957780066017723656332475608744051343 2 [(68967796697802820815251986282270846242563,1642,1)],
  .minus 1074226994980385483345018659433586798593734032263 2 [(307143739057,933,1),(625392306429174677180863,1367,1)],
  .minus 1074226994980385483345018659433586798593734035533 2 [(268556748745096370836254664858396699648433508883,1784,1)],
  .minus 1092202996711732441545456770792152718436794345431 2 [(2456099747490909266107753200638990574190547,1679,1)],
  .minus 1092202996711732441545456770792152718436794348771 2 [(538297830472106857983507851,1421,1)],
  .minus 1098124613358727364597469611796977467641247127797 2 [(430016252885302613,1205,1),(835436691183028079,1221,1)]
]
private def certs_20 : List Cert := [
  .plus 1191363311676470536570608445922098345197338008739 2 1191363311676470536570608445922098345197338008736 1191363311676470536570608445922098345197338008737 [(4678409151337320390836549,1386,1)],
  .minus 1191363311676470536570608445922098345197338011879 2 [(263095513563609845333457099783293592894157,1658,1)],
  .minus 1236296242565169685217830799194453612548614515813 2 [(720452355807208441269132167362735205447910557,1723,1)],
  .minus 1236296242565169685217830799194453612548614519213 2 [(707381711065450783124932810088031516949,1611,1)],
  .minus3 1279450955951865465351847807777521178632662151031 2 451672812088852161 [(797,0,1),(997651,343,1),(2815217243,781,1)],
  .minus3 1279450955951865465351847807777521178632662154601 2 141561118323315112 [(244199,247,1),(760939,325,1),(1043011,347,1)],
  .minus 1332716656212168091309233036618936500895292336987 2 [(24837691,549,1),(9396357853775791447,1240,1)],
  .minus 1332716656212168091309233036618936500895292340237 2 [(7056210584773627266406049138747,1489,1)],
  .minus 1403780175703357752829821611893136116699619686463 2 [(471803803763129,1091,1),(801610004788075277,1219,1)],
  .minus 1403780175703357752829821611893136116699619689753 2 [(1169464324234236742947931687,1424,1)],
  .minus 5627240975073059127093746588135153665742924603599 2 [(698811648015670834039137342985421,1523,1)],
  .minus 7009758867877013598426009013537499717725844796757 2 [(146725381173283564273721730233,1462,1)],
  .plus 8731133256746730441012679218808000572942796215067 2 8731133256746730441012679218808000572942796215064 8731133256746730441012679218808000572942796215065 [(4227390153806060332478933198865870445102769,1683,1)],
  .minus 8731133256746730441012679218808000572942796218257 2 [(592394911842094830116181125478061067848489,1667,1)],
  .plus 9741147228716011441129076369006049152363926600201 11 1948229445743202288225815273801209830472785320039 1948229445743202288225815273801209830472785320040 [(121408071408603381605875552949334615708119,1652,1)],
  .minus 9741147228716011441129076369006049152363926603441 2 [(3171174949972725903642141180851651,1533,1)],
  .minus 11247546909428411271106647970061429057786901174223 2 [(219738735385230556619127260775630622783317727,1712,1)],
  .minus 18520629722320703090141150612884692979874598744467 2 [(2421818993927337069060394676207970337,1565,1)],
  .minus 25471758353853572686859941380267409964558367180653 2 [(9615211829,830,1),(1133880118598837,1105,1)],
  .minus 56553425018479571371144806221319971760106530403031 2 [(21812805319417789320410297,1400,1)],
  .minus 63908121094609911650966126715628473394617533851693 2 [(83216961706891904625560668094040948931651,1645,1)],
  .minus 67526891700876709525124959057621843988915095243189 2 [(5627240975073059127093746588135153665742924603599,1832,1)],
  .minus 71903111304519961644673667600884237187329950950687 2 [(87049771555108912402752624214145565602094371611,1773,1)],
  .minus 71903111304519961644673667600884237187329950954007 2 [(9488402125167585331838699868155745208145942327,1760,1)],
  .minus 217917119385057066037815629245012214279045362626043 2 [(154224979076206962323522613341862963773809831,1708,1)],
  .minus 381635136407738509489012231671581051036844379464553 2 [(46488968975156308813172408501868473887,1590,1)],
  .minus 381635136407738509489012231671581051036844379467913 2 [(3031143433229187123808738583982859,1532,1)],
  .minus 391645136407748509489012211671581051441892441019579 2 [(15433769621,850,1),(73354910772634015697597,1346,1)],
  .minus 391645136407748509489012211671581051441892441022689 2 [(256575613086394504092338969,1413,1)],
  .minus 952805544667643336239846641227455988112990959565101 2 [(41,0,1),(100613,176,1),(318077,264,1),(978049,342,1),(46980181,585,1)],
  .minus 1106060798500492794385233817756636505233408263385151 2 [(275859016917320138793985446871,1467,1)],
  .minus 1106060798500492794385233817756636505233408263388801 2 [(115214666510467999415128522682982969295146694103,1776,1)],
  .minus 1339147847721456011406792076007052000314826231715519 2 [(32518345024022324091551700063655271,1542,1)]
]
private def certs_21 : List Cert := [
  .plus 1339147847721456011406792076007052000314826231718819 2 1339147847721456011406792076007052000314826231718816 1339147847721456011406792076007052000314826231718817 [(104027481330834257338743517527903475665758791,1707,1)],
  .minus 1444609118341014841031009747805006052430218702064977 2 [(54673679348291929,1178,1),(581426712005950753,1211,1)],
  .minus 1444609118341014841031009747805006052430218702068427 2 [(18520629722320703090141150612884692979874598744467,1839,1)],
  .plus 1711644233161501114010404713804007052209574105196299 2 1711644233161501114010404713804007052209574105196296 1711644233161501114010404713804007052209574105196297 [(1563365423899481,1116,1),(76781620189994711279,1269,1)],
  .plus 1711644233161501114010404713804007052209574105199829 2 1711644233161501114010404713804007052209574105199826 1711644233161501114010404713804007052209574105199827 [(1038494900527533600524934574393797384503,1616,1)],
  .minus 2793133748671101695278930561720377455056290306624853 2 [(66830384570149765500544713497995807,1547,1)],
  .minus 3770131281974630236677887814601829717962747294986973 2 [(790823821103545592004127649,1423,1)],
  .minus 4545969681672805996876521839824234250400308640079309 2 [(2595281077,777,1),(4399392059,799,1),(53948528462033,1056,1)],
  .minus 4545969681672805996876521839824234250400308640082699 2 [(51122400236762007784700045406548521651,1594,1)],
  .minus 5389185521224031850485994423724093590323339711401033 2 [(638247076419099460048010866294801,1521,1)],
  .minus 5711644233861501114010404713804007052002758385321167 2 [(14616655912092626347,1247,1),(3632759911641013539361,1313,1)],
  .minus 5711644233861501114010404713804007052002758385324517 2 [(159560963064630157392178028656945107051144216821,1780,1)],
  .minus 6502729313044502142838501624634501000001609625299427 2 [(5778904212196451569954133412420348290705213,1684,1)],
  .minus 7409182059091940245285731394330415285487542329285463 2 [(217917119385057066037815629245012214279045362626043,1846,1)],
  .minus 7409182059091940245285731394330415285487542329288663 2 [(39635089202756291377508064391531,1501,1)],
  .minus 12305857060198897076925418373067011063828492984930623 2 [(23510302914526419927597133547,1450,1)],
  .minus 39016375878267012857031009747807006000009657751793083 2 [(2023371337875872408300183510887753768549,1619,1)],
  .minus 39016375878267012857031009747807006000009657751796563 2 [(6502729313044502142838501624634501000001609625299427,1867,1)],
  .minus 48077060273514903272212044546484721648593997319521293 2 [(166705017661531031193955687826754607028509401377,1781,1)]
]
private def certs_22 : List Cert := [
  .plus 48077060273514903272212044546484721648593997319524513 3 48077060273514903272212044546484721648593997319524511 48077060273514903272212044546484721648593997319524512 [(687922840121662519162813741922740019530791299,1721,1)],
  .minus 48558238414697762367942196275180307866297298788584971 2 [(2759727715919846766134855447,1435,1)],
  .minus 48558238414697762367942196275180307866297298788588571 2 [(5955384313407062386378427907332564092770163471,1748,1)],
  .minus 49206718370629257362812048361923870899762707216364073 2 [(28027425864086056229418334326883927235021,1630,1)],
  .minus 49206718370629257362812048361923870899762707216367503 2 [(751910657,710,1),(2600489612255755733,1233,1)],
  .minus 49221743356922831989981050456078615730741411959281071 2 [(1592409039199048903846782820840324343,1562,1)],
  .minus 49221743356922831989981050456078615730741411959284561 2 [(331830844242438758343888693612183273423929509,1716,1)],
  .minus 50251975713980908832260429478624334822298679572418921 2 [(305022629017850219339150173,1415,1)],
  .minus 50251975713980908832260429478624334822298679572422181 2 [(81050993102647,1062,1),(80195549519959493086681,1348,1)],
  .minus 50462345162543396743628052580980136731930178877741377 2 [(1428229217027813,1111,1),(4195922380217745606727,1315,1)],
  .plus 50462345162543396743628052580980136731930178877745137 3 50462345162543396743628052580980136731930178877745135 50462345162543396743628052580980136731930178877745136 [(48587204674979791179564507299275709,1545,1)],
  .plus 51451499412052740156951718626282623358101511816515453 2 51451499412052740156951718626282623358101511816515450 51451499412052740156951718626282623358101511816515451 [(952805544667643336239846641227455988112990959565101,1851,1)],
  .minus 51451499412052740156951718626282623358101511816518893 2 [(21711320569038923,1160,1),(2894010572882628896434901,1381,1)]
]
private def certs_23 : List Cert := [
  .plus 51798285608209378241402406395644148570633158511912699 2 51798285608209378241402406395644148570633158511912696 51798285608209378241402406395644148570633158511912697 [(158841722196287575103963221084465343669528238307,1779,1)],
  .minus 51798285608209378241402406395644148570633158511916239 2 [(5788503361441,1002,1),(4302247757339789487917513,1385,1)],
  .minus 52487331510872943289797952128530990953713224583160309 2 [(2081747115702515440368336548665027795601036563,1731,1)],
  .minus 52487331510872943289797952128530990953713224583163969 2 [(72792003066707521782759278487906260837131,1643,1)],
  .plus 52941083093487340267697967901175525687309434670656757 2 52941083093487340267697967901175525687309434670656754 52941083093487340267697967901175525687309434670656755 [(127275362562716979538550873617295833,1553,1)],
  .minus 52941083093487340267697967901175525687309434670660177 2 [(67526891700876709525124959057621843988915095243189,1843,1)],
  .minus 52985016627999854126736512400645213890058753450594259 2 [(9939319987592939192368240789657597,1539,1)],
  .plus 52985016627999854126736512400645213890058753450597719 7 35323344418666569417824341600430142593372502300398478 35323344418666569417824341600430142593372502300398479 [(65878370237393635561761617778609174804521839,1704,1)]
]
private def certs_24 : List Cert := [
  .plus 53891855212240318504859944237240935903233397114006341 2 53891855212240318504859944237240935903233397114006338 53891855212240318504859944237240935903233397114006339 [(2488099035445347449209772899,1432,1)],
  .minus 53891855212240318504859944237240935903233397114010331 2 [(5389185521224031850485994423724093590323339711401033,1864,1)],
  .minus 75311515601011746100782044211458431053361982922671731 2 [(253907540544862769632790682079021041277643986793,1783,1)],
  .minus 75311515601011746100782044211458431053361982922675101 2 [(140848168320575549094411902396593287924746554933,1778,1)],
  .minus 128607570586332717655549532696444849625782344497288773 2 [(8562010904184750784316087048343282708370511,1688,1)],
  .minus 128607570586332717655549532696444849625782344497292363 2 [(11377658992883,1016,1),(101172110123681739501794563,1409,1)],
  .minus 213962770172370010569623507594246243702290284317481559 2 [(27285190588640143724834724685871928026778096881,1764,1)],
  .plus 213962770172370010569623507594246243702290284317485199 11 171170216137896008455698806075396994961832227453988158 171170216137896008455698806075396994961832227453988159 [(25471758353853572686859941380267409964558367180653,1840,1)],
  .minus 526005285606870504186984010030552952616329989744366919 2 [(5129867806576776793368518335613997813827,1623,1)],
  .minus 526005285606870504186984010030552952616329989744370329 2 [(14954489801364747845264390308500819047,1577,1)],
  .minus 550910431878605267091543478423191608444660002019571899 2 [(53449899962946691,1176,1),(80068816604640225174168227,1407,1)],
  .minus 550910431878605267091543478423191608444660002019575409 2 [(90190880805341554385846517382197716219032158689,1774,1)],
  .minus3 1629059132143782156335876133290119893552835593742569869 2 681500134032241607959 [(312677,262,1),(2939347,420,1),(1240411787,740,1)],
  .minus 1629059132143782156335876133290119893552835593742573339 2 [(487509443617262997917887804267579,1516,1)],
  .plus 2332826336777477263459295873908862214789353107522044989 2 2332826336777477263459295873908862214789353107522044986 2332826336777477263459295873908862214789353107522044987 [(2316176142387868420013780774813,1482,1)],
  .minus 2332826336777477263459295873908862214789353107522048489 2 [(15765824239003176604801642918871,1492,1)],
  .minus 3999767528097017627639428564383580515640607719086789497 2 [(2793133748671101695278930561720377455056290306624853,1860,1)],
  .minus 3999767528097017627639428564383580515640607719086793057 2 [(3360906721431234329463297758582029088479871,1681,1)],
  .minus 4298167160043173312303446808147809006056345917104523057 2 [(206475712677002638872947882530013599,1555,1)],
  .minus 4298167160043173312303446808147809006056345917104526827 2 [(223299284296447130295691752422837747967695741,1713,1)],
  .minus 6427937788059968786624798540994843933725735043360908639 2 [(5147624513027594403938385486617,1487,1)],
  .minus 7083527011799261325852315255188806006056544154674154459 2 [(8040735199081708109041908917,1440,1)],
  .minus 7083527011799261325852315255188806006056544154674158179 2 [(71568172199,899,1),(506411407005048127695170431,1420,1)],
  .minus 8488161012341687129791037077710801006055820594113760011 2 [(1055126025065438870554541266664834278435196863,1724,1)],
  .minus 8488161012341687129791037077710801006055820594113763791 2 [(18873970558869210162468277751,1444,1)],
  .minus 8733811645031579746044332809211218431055221411240068767 2 [(63908121094609911650966126715628473394617533851693,1842,1)],
  .minus 8733811645031579746044332809211218431055221411240072287 2 [(7872328346814400443123855107,1438,1)],
  .minus 15435939170664354490351697453909865860568181570689148973 2 [(91443085214795976559197222836669197616395797769,1775,1)]
]
private def certs_25 : List Cert := [
  .plus 15612985689413073033144139281527993977471055207422703689 7 5204328563137691011048046427175997992490351735807567895 5204328563137691011048046427175997992490351735807567896 [(2260974161613860528194593254145943,1531,1)],
  .minus 23072419967527458329380191875492707892191363999121944889 2 [(73959315515059874302657419433,1457,1)],
  .minus3 26828133068137335054174445692460390968247982341618579999 2 91118107409781925692 [(283,0,1),(108076481,629,1),(4281569783,798,1)],
  .plus 36731028249080856759765839003673173391028991605123706951 17 32139649717945749664795109128214026717150367654483243581 32139649717945749664795109128214026717150367654483243582 [(1620793037512421045613555859641699213787415509,1728,1)],
  .minus 39152946608367843001315313379951020080172915951780516813 2 [(561637788200698505586751093077881,1518,1)],
  .minus 39152946608367843001315313379951020080172915951780520773 2 [(1477085022944233476006470237867298554981,1618,1)],
  .minus 50279737852978746285874280608696821383747872206430489483 2 [(20911464649490854485103294291,1446,1)],
  .minus 50279737852978746285874280608696821383747872206430493113 2 [(136431662209818126978972961753785795897917760341,1777,1)],
  .minus 69940873625113107198098676702664603323386896050373186573 2 [(1362351202185909572365268884940714108121784517,1727,1)],
  .minus 69940873625113107198098676702664603323386896050373190183 2 [(24879962801173828943775408863,1451,1)],
  .minus3 89505268198814523126404034913056672056001063181066195169 3 2179637260754227870 [(2,0,5),(17,0,1),(1280567,365,1),(8099528737,821,1)],
  .minus 89505268198814523126404034913056672056001063181066198849 2 [(1091124048061314199606834155321503,1527,1)],
  .minus 89505268198814523126404034913056672056001368208612872789 2 [(7851405977976255780908302382490644803,1573,1)],
  .plus 89505268198814523126404034913056672056001368208612876479 7 59670178799209682084269356608704448037334245472408584318 59670178799209682084269356608704448037334245472408584319 [(72323870316563412793,1267,1),(480346953622420864099,1290,1)]
]
private def certs_26 : List Cert := [
  .comb 91943792054124751353982644656737235764338722010361059971 2 2 91943792054124751353982644656737235764338722010361059968 91943792054124751353982644656737235764338722010361059969 [(331,0,1),(413368278041,945,1)] [(23,0,1),(254557,250,1),(44121509,583,1)],
  .plus 91943792054124751353982644656737235764338722010361063771 2 91943792054124751353982644656737235764338722010361063768 91943792054124751353982644656737235764338722010361063769 [(11247546909428411271106647970061429057786901174223,1838,1)],
  .minus 94248016577564898012211056009711567056000594378294235529 2 [(25809369398784511,1163,1),(319877478093281957,1201,1)],
  .plus 94248016577564898012211056009711567056000594378294239259 2 94248016577564898012211056009711567056000594378294239256 94248016577564898012211056009711567056000594378294239257 [(1099960213213567128917520373226304319,1560,1)],
  .minus 95057162658330079120427031304730708006056301988731829589 2 [(13520474920229954839920223721793645937,1576,1)],
  .minus 95057162658330079120427031304730708006056301988731833259 2 [(128559577115469477788427343074743122537,1597,1)],
  .minus 282057162658300079012042031304738708006057460859410091409 2 [(1737108787038144605727837994316993,1529,1)],
  .minus 282057162658300079012042031304738708006057460859410095309 2 [(616209007875619729613799116789178280256255963,1720,1)],
  .minus 288428016057303078012199031091747606057057252033006686893 2 [(1696846334082055508940157245986241017,1564,1)],
  .minus 288428016057303078012199031091747606057057252033006690473 2 [(72330280930993498044994280353,1456,1)],
  .minus 406952711788491263933456538549336448145610554109426671393 2 [(198465865026068859170459820982482771659,1600,1)],
  .minus 406952711788491263933456538549336448145610554109426675103 2 [(1090396118356636919053682976461251,1526,1)]
]
private def certs_27 : List Cert := [
  .plus 444790658929188292343444496041231363368561031168153134283 2 444790658929188292343444496041231363368561031168153134280 444790658929188292343444496041231363368561031168153134281 [(11992875179201794783655713706909471566154044469,1763,1)],
  .minus 521397128648015887022887824004232242685058356694156509383 2 [(19304092135358559814557564772559073909878797,1695,1)],
  .minus 1542703186461395983910165238154273282423217647415195688103 2 [(4477064089193191,1132,1),(46606153542399205512347,1343,1)],
  .minus 1542703186461395983910165238154273282423217647415195691943 2 [(36731028249080856759765839003673173391028991605123706951,1926,1)],
  .minus 3220437752017973038642054045638562394699476387698794829767 2 [(240348493914131651483144687440480275084353,1655,1)],
  .minus3 3220437752017973038642054045638562394699476387698794833627 2 7481550895274847458125 [(65195911279,896,1),(291535855349,932,1)],
  .minus 3496569934529504602494684338350730680438663897489425499633 2 [(2186191231082653,1120,1),(7505771248339995461542819,1391,1)],
  .plus 3496569934529504602494684338350730680438663897489425503183 5 1748284967264752301247342169175365340219331948744712751590 1748284967264752301247342169175365340219331948744712751591 [(674441805245315307981632098338961,1522,1)],
  .minus 3673479516788587678348299979275745870325488751864439951809 2 [(25712037364295126230605480983734757497,1579,1)],
  .minus 3673479516788587678348299979275745870325488751864439955549 2 [(38242448682277817,1169,1),(27768464281437485386071519847,1454,1)],
  .minus 3715890594080311381888305149003662566638111139366603474043 2 [(969196859008174486335948024666352777,1559,1)],
  .minus 3715890594080311381888305149003662566638111139366603477983 2 [(15612985689413073033144139281527993977471055207422703689,1923,1)],
  .plus 3828913450076220370373541621092376752044370298300511948417 5 1914456725038110185186770810546188376022185149150255974207 1914456725038110185186770810546188376022185149150255974208 [(1077585210359104373690336086271,1479,1)],
  .minus 3828913450076220370373541621092376752044370298300511952237 2 [(58402196079226436234741155333984217,1546,1)],
  .minus 4216768439008180288781919226126703397357515588003178040571 2 [(982920366798834142415458154123,1478,1)],
  .minus 4216768439008180288781919226126703397357515588003178044191 2 [(603913908850682936944610876694181,1520,1)],
  .minus 5142012565554764062932502198935033620128505484137960476619 2 [(697782925819809251777517908361419843525251151,1722,1)]
]
private def certs_28 : List Cert := [
  .plus 5142012565554764062932502198935033620128505484137960480569 11 4113610052443811250346001759148026896102804387310368384454 4113610052443811250346001759148026896102804387310368384455 [(7504781960039150057079662693141117325908492581,1755,1)],
  .minus 5213971286480158870228878240042322426850583566941565093831 2 [(521397128648015887022887824004232242685058356694156509383,1950,1)],
  .minus 5213971286480158870228878240042322426850583566941565097581 2 [(496183233726077247896981846353559,1517,1)],
  .minus 5337487907150259508121333952494776360422732374017837611397 2 [(444790658929188292343444496041231363368561031168153134283,1949,1)],
  .plus 5337487907150259508121333952494776360422732374017837615097 3 5337487907150259508121333952494776360422732374017837615095 5337487907150259508121333952494776360422732374017837615096 [(41139067603640555191207963674131,1502,1)],
  .plus 5970826323939933890216033317617446599912243900786470092059 2 5970826323939933890216033317617446599912243900786470092056 5970826323939933890216033317617446599912243900786470092057 [(2052606964088092834074467951937781,1530,1)],
  .minus 5970826323939933890216033317617446599912243900786470095929 2 [(1161831703699179138751374324855353562230346371,1726,1)],
  .minus3 5970999374665520750557441403553694990556242981911870508357 2 5368932088225893148 [(2,0,2),(7,0,2),(143943133,643,1),(752995417,711,1)],
  .minus 5970999374665520750557441403553694990556242981911870512147 2 [(40993167576599244700170353730318493013974451,1700,1)],
  .minus 6258313592519692235585266129129595290330480893463299774427 2 [(61154487644039467194970901357059422378871,1641,1)],
  .minus 6258313592519692235585266129129595290330480893463299778357 2 [(1411203727288694419150760642358099366672449,1676,1)]
]
private def certs_29 : List Cert := [
  .plus 6975314597715707114085355880039701651744475408820830799739 2 6975314597715707114085355880039701651744475408820830799736 6975314597715707114085355880039701651744475408820830799737 [(26828133068137335054174445692460390968247982341618579999,1925,1)],
  .minus 6975314597715707114085355880039701651744475408820830803649 2 [(2507717431422154274632360912228439597,1566,1)],
  .minus 8259926348374830081918108691426389425404508311685656266451 2 [(78717168758702982866992048343417699440171,1644,1)],
  .plus 8259926348374830081918108691426389425404508311685656270261 2 8259926348374830081918108691426389425404508311685656270258 8259926348374830081918108691426389425404508311685656270259 [(23072419967527458329380191875492707892191363999121944889,1924,1)],
  .minus3 15848645757237170332266306025344629951337383026446270255661 18 22353371840023144536 [(2,0,2),(3,0,2),(5,0,1),(431,0,1),(2791783,415,1),(251516327,666,1)],
  .minus3 15848645757237170332266306025344629951337383026446270259661 2 35050507976258914536 [(67,0,1),(1811,0,1),(255877,251,1),(2343152401,774,1)],
  .minus 30946805937061066428830561183582692686200902300127788960847 2 [(2548163524436170843234762838534424693056053,1680,1)],
  .plus 30946805937061066428830561183582692686200902300127788964767 3 30946805937061066428830561183582692686200902300127788964765 30946805937061066428830561183582692686200902300127788964766 [(3770131281974630236677887814601829717962747294986973,1861,1)],
  .minus 41195259376720670639274607501536349175427156715255542583523 2 [(12305857060198897076925418373067011063828492984930623,1870,1)]
]
private def certs_30 : List Cert := [
  .plus 41195259376720670639274607501536349175427156715255542587413 2 41195259376720670639274607501536349175427156715255542587410 41195259376720670639274607501536349175427156715255542587411 [(14917927705999448643179983,1395,1),(16734152964124317551456129,1398,1)],
  .minus 406300682282537239240769099430901456908941416657576657636193 2 [(496872650741000253118769753736540535366219,1665,1)],
  .minus 406300682282537239240769099430901456908941416657576657640173 2 [(1369348016401209577872455044104653,1528,1)],
  .minus 590586068091373812177513240349524270942853084313913563934043 2 [(6427937788059968786624798540994843933725735043360908639,1915,1)],
  .plus 590586068091373812177513240349524270942853084313913563938013 2 590586068091373812177513240349524270942853084313913563938010 590586068091373812177513240349524270942853084313913563938011 [(1098124613358727364597469611796977467641247127797,1821,1)],
  .minus 1147339425656386565091987686757103135022221131088675456956889 2 [(48010298268100305480351105119843,1503,1)],
  .minus 1147339425656386565091987686757103135022221131088675456960769 2 [(56553425018479571371144806221319971760106530403031,1841,1)],
  .minus 1603084415229273320618318804980536650235172234258884973650361 2 [(60822912176225172610087062845310828523,1595,1)],
  .minus 1603084415229273320618318804980536650235172234258884973654211 2 [(21549783514283917822238406414629043593,1578,1)],
  .minus 785357184119619629307686993281593847629064456953402734996396933 2 [(15435939170664354490351697453909865860568181570689148973,1922,1)],
  .minus 785357184119619629307686993281593847629064456953402734996400763 2 [(7009758867877013598426009013537499717725844796757,1833,1)]
]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_0_ok : checkCerts 1 certs_0 = true := by decide +kernel
private lemma certs_0_len : certs_0.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_1_ok : checkCerts 121 certs_1 = true := by decide +kernel
private lemma certs_1_len : certs_1.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_2_ok : checkCerts 241 certs_2 = true := by decide +kernel
private lemma certs_2_len : certs_2.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_3_ok : checkCerts 361 certs_3 = true := by decide +kernel
private lemma certs_3_len : certs_3.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_4_ok : checkCerts 481 certs_4 = true := by decide +kernel
private lemma certs_4_len : certs_4.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_5_ok : checkCerts 601 certs_5 = true := by decide +kernel
private lemma certs_5_len : certs_5.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_6_ok : checkCerts 721 certs_6 = true := by decide +kernel
private lemma certs_6_len : certs_6.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_7_ok : checkCerts 841 certs_7 = true := by decide +kernel
private lemma certs_7_len : certs_7.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_8_ok : checkCerts 961 certs_8 = true := by decide +kernel
private lemma certs_8_len : certs_8.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_9_ok : checkCerts 1081 certs_9 = true := by decide +kernel
private lemma certs_9_len : certs_9.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_10_ok : checkCerts 1201 certs_10 = true := by decide +kernel
private lemma certs_10_len : certs_10.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_11_ok : checkCerts 1321 certs_11 = true := by decide +kernel
private lemma certs_11_len : certs_11.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_12_ok : checkCerts 1441 certs_12 = true := by decide +kernel
private lemma certs_12_len : certs_12.length = 120 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_13_ok : checkCerts 1561 certs_13 = true := by decide +kernel
private lemma certs_13_len : certs_13.length = 50 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_14_ok : checkCerts 1611 certs_14 = true := by decide +kernel
private lemma certs_14_len : certs_14.length = 50 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_15_ok : checkCerts 1661 certs_15 = true := by decide +kernel
private lemma certs_15_len : certs_15.length = 50 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_16_ok : checkCerts 1711 certs_16 = true := by decide +kernel
private lemma certs_16_len : certs_16.length = 29 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_17_ok : checkCerts 1740 certs_17 = true := by decide +kernel
private lemma certs_17_len : certs_17.length = 29 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_18_ok : checkCerts 1769 certs_18 = true := by decide +kernel
private lemma certs_18_len : certs_18.length = 8 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_19_ok : checkCerts 1777 certs_19 = true := by decide +kernel
private lemma certs_19_len : certs_19.length = 45 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_20_ok : checkCerts 1822 certs_20 = true := by decide +kernel
private lemma certs_20_len : certs_20.length = 33 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_21_ok : checkCerts 1855 certs_21 = true := by decide +kernel
private lemma certs_21_len : certs_21.length = 19 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_22_ok : checkCerts 1874 certs_22 = true := by decide +kernel
private lemma certs_22_len : certs_22.length = 13 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_23_ok : checkCerts 1887 certs_23 = true := by decide +kernel
private lemma certs_23_len : certs_23.length = 8 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_24_ok : checkCerts 1895 certs_24 = true := by decide +kernel
private lemma certs_24_len : certs_24.length = 28 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_25_ok : checkCerts 1923 certs_25 = true := by decide +kernel
private lemma certs_25_len : certs_25.length = 14 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_26_ok : checkCerts 1937 certs_26 = true := by decide +kernel
private lemma certs_26_len : certs_26.length = 12 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_27_ok : checkCerts 1949 certs_27 = true := by decide +kernel
private lemma certs_27_len : certs_27.length = 17 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_28_ok : checkCerts 1966 certs_28 = true := by decide +kernel
private lemma certs_28_len : certs_28.length = 11 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_29_ok : checkCerts 1977 certs_29 = true := by decide +kernel
private lemma certs_29_len : certs_29.length = 9 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma certs_30_ok : checkCerts 1986 certs_30 = true := by decide +kernel
private lemma certs_30_len : certs_30.length = 11 := rfl
set_option maxHeartbeats 2000000 in
private lemma cert_exists (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx ≤ 1996) :
    ∃ c : Cert, checkCert idx c = true := by
  if h1661 : idx < 1661 then
    if h841 : idx < 841 then
      if h361 : idx < 361 then
        if h121 : idx < 121 then
          have hi' : idx - 1 < certs_0.length := by rw [certs_0_len]; omega
          have hc := checkCerts_get 1 certs_0 (idx - 1) hi' certs_0_ok
          exact ⟨certs_0[idx - 1], by simpa [show 1 + (idx - 1) = idx by omega] using hc⟩
        else
          if h241 : idx < 241 then
            have hi' : idx - 121 < certs_1.length := by rw [certs_1_len]; omega
            have hc := checkCerts_get 121 certs_1 (idx - 121) hi' certs_1_ok
            exact ⟨certs_1[idx - 121], by simpa [show 121 + (idx - 121) = idx by omega] using hc⟩
          else
            have hi' : idx - 241 < certs_2.length := by rw [certs_2_len]; omega
            have hc := checkCerts_get 241 certs_2 (idx - 241) hi' certs_2_ok
            exact ⟨certs_2[idx - 241], by simpa [show 241 + (idx - 241) = idx by omega] using hc⟩
      else
        if h601 : idx < 601 then
          if h481 : idx < 481 then
            have hi' : idx - 361 < certs_3.length := by rw [certs_3_len]; omega
            have hc := checkCerts_get 361 certs_3 (idx - 361) hi' certs_3_ok
            exact ⟨certs_3[idx - 361], by simpa [show 361 + (idx - 361) = idx by omega] using hc⟩
          else
            have hi' : idx - 481 < certs_4.length := by rw [certs_4_len]; omega
            have hc := checkCerts_get 481 certs_4 (idx - 481) hi' certs_4_ok
            exact ⟨certs_4[idx - 481], by simpa [show 481 + (idx - 481) = idx by omega] using hc⟩
        else
          if h721 : idx < 721 then
            have hi' : idx - 601 < certs_5.length := by rw [certs_5_len]; omega
            have hc := checkCerts_get 601 certs_5 (idx - 601) hi' certs_5_ok
            exact ⟨certs_5[idx - 601], by simpa [show 601 + (idx - 601) = idx by omega] using hc⟩
          else
            have hi' : idx - 721 < certs_6.length := by rw [certs_6_len]; omega
            have hc := checkCerts_get 721 certs_6 (idx - 721) hi' certs_6_ok
            exact ⟨certs_6[idx - 721], by simpa [show 721 + (idx - 721) = idx by omega] using hc⟩
    else
      if h1321 : idx < 1321 then
        if h1081 : idx < 1081 then
          if h961 : idx < 961 then
            have hi' : idx - 841 < certs_7.length := by rw [certs_7_len]; omega
            have hc := checkCerts_get 841 certs_7 (idx - 841) hi' certs_7_ok
            exact ⟨certs_7[idx - 841], by simpa [show 841 + (idx - 841) = idx by omega] using hc⟩
          else
            have hi' : idx - 961 < certs_8.length := by rw [certs_8_len]; omega
            have hc := checkCerts_get 961 certs_8 (idx - 961) hi' certs_8_ok
            exact ⟨certs_8[idx - 961], by simpa [show 961 + (idx - 961) = idx by omega] using hc⟩
        else
          if h1201 : idx < 1201 then
            have hi' : idx - 1081 < certs_9.length := by rw [certs_9_len]; omega
            have hc := checkCerts_get 1081 certs_9 (idx - 1081) hi' certs_9_ok
            exact ⟨certs_9[idx - 1081], by simpa [show 1081 + (idx - 1081) = idx by omega] using hc⟩
          else
            have hi' : idx - 1201 < certs_10.length := by rw [certs_10_len]; omega
            have hc := checkCerts_get 1201 certs_10 (idx - 1201) hi' certs_10_ok
            exact ⟨certs_10[idx - 1201], by simpa [show 1201 + (idx - 1201) = idx by omega] using hc⟩
      else
        if h1561 : idx < 1561 then
          if h1441 : idx < 1441 then
            have hi' : idx - 1321 < certs_11.length := by rw [certs_11_len]; omega
            have hc := checkCerts_get 1321 certs_11 (idx - 1321) hi' certs_11_ok
            exact ⟨certs_11[idx - 1321], by simpa [show 1321 + (idx - 1321) = idx by omega] using hc⟩
          else
            have hi' : idx - 1441 < certs_12.length := by rw [certs_12_len]; omega
            have hc := checkCerts_get 1441 certs_12 (idx - 1441) hi' certs_12_ok
            exact ⟨certs_12[idx - 1441], by simpa [show 1441 + (idx - 1441) = idx by omega] using hc⟩
        else
          if h1611 : idx < 1611 then
            have hi' : idx - 1561 < certs_13.length := by rw [certs_13_len]; omega
            have hc := checkCerts_get 1561 certs_13 (idx - 1561) hi' certs_13_ok
            exact ⟨certs_13[idx - 1561], by simpa [show 1561 + (idx - 1561) = idx by omega] using hc⟩
          else
            have hi' : idx - 1611 < certs_14.length := by rw [certs_14_len]; omega
            have hc := checkCerts_get 1611 certs_14 (idx - 1611) hi' certs_14_ok
            exact ⟨certs_14[idx - 1611], by simpa [show 1611 + (idx - 1611) = idx by omega] using hc⟩
  else
    if h1887 : idx < 1887 then
      if h1777 : idx < 1777 then
        if h1740 : idx < 1740 then
          if h1711 : idx < 1711 then
            have hi' : idx - 1661 < certs_15.length := by rw [certs_15_len]; omega
            have hc := checkCerts_get 1661 certs_15 (idx - 1661) hi' certs_15_ok
            exact ⟨certs_15[idx - 1661], by simpa [show 1661 + (idx - 1661) = idx by omega] using hc⟩
          else
            have hi' : idx - 1711 < certs_16.length := by rw [certs_16_len]; omega
            have hc := checkCerts_get 1711 certs_16 (idx - 1711) hi' certs_16_ok
            exact ⟨certs_16[idx - 1711], by simpa [show 1711 + (idx - 1711) = idx by omega] using hc⟩
        else
          if h1769 : idx < 1769 then
            have hi' : idx - 1740 < certs_17.length := by rw [certs_17_len]; omega
            have hc := checkCerts_get 1740 certs_17 (idx - 1740) hi' certs_17_ok
            exact ⟨certs_17[idx - 1740], by simpa [show 1740 + (idx - 1740) = idx by omega] using hc⟩
          else
            have hi' : idx - 1769 < certs_18.length := by rw [certs_18_len]; omega
            have hc := checkCerts_get 1769 certs_18 (idx - 1769) hi' certs_18_ok
            exact ⟨certs_18[idx - 1769], by simpa [show 1769 + (idx - 1769) = idx by omega] using hc⟩
      else
        if h1855 : idx < 1855 then
          if h1822 : idx < 1822 then
            have hi' : idx - 1777 < certs_19.length := by rw [certs_19_len]; omega
            have hc := checkCerts_get 1777 certs_19 (idx - 1777) hi' certs_19_ok
            exact ⟨certs_19[idx - 1777], by simpa [show 1777 + (idx - 1777) = idx by omega] using hc⟩
          else
            have hi' : idx - 1822 < certs_20.length := by rw [certs_20_len]; omega
            have hc := checkCerts_get 1822 certs_20 (idx - 1822) hi' certs_20_ok
            exact ⟨certs_20[idx - 1822], by simpa [show 1822 + (idx - 1822) = idx by omega] using hc⟩
        else
          if h1874 : idx < 1874 then
            have hi' : idx - 1855 < certs_21.length := by rw [certs_21_len]; omega
            have hc := checkCerts_get 1855 certs_21 (idx - 1855) hi' certs_21_ok
            exact ⟨certs_21[idx - 1855], by simpa [show 1855 + (idx - 1855) = idx by omega] using hc⟩
          else
            have hi' : idx - 1874 < certs_22.length := by rw [certs_22_len]; omega
            have hc := checkCerts_get 1874 certs_22 (idx - 1874) hi' certs_22_ok
            exact ⟨certs_22[idx - 1874], by simpa [show 1874 + (idx - 1874) = idx by omega] using hc⟩
    else
      if h1949 : idx < 1949 then
        if h1923 : idx < 1923 then
          if h1895 : idx < 1895 then
            have hi' : idx - 1887 < certs_23.length := by rw [certs_23_len]; omega
            have hc := checkCerts_get 1887 certs_23 (idx - 1887) hi' certs_23_ok
            exact ⟨certs_23[idx - 1887], by simpa [show 1887 + (idx - 1887) = idx by omega] using hc⟩
          else
            have hi' : idx - 1895 < certs_24.length := by rw [certs_24_len]; omega
            have hc := checkCerts_get 1895 certs_24 (idx - 1895) hi' certs_24_ok
            exact ⟨certs_24[idx - 1895], by simpa [show 1895 + (idx - 1895) = idx by omega] using hc⟩
        else
          if h1937 : idx < 1937 then
            have hi' : idx - 1923 < certs_25.length := by rw [certs_25_len]; omega
            have hc := checkCerts_get 1923 certs_25 (idx - 1923) hi' certs_25_ok
            exact ⟨certs_25[idx - 1923], by simpa [show 1923 + (idx - 1923) = idx by omega] using hc⟩
          else
            have hi' : idx - 1937 < certs_26.length := by rw [certs_26_len]; omega
            have hc := checkCerts_get 1937 certs_26 (idx - 1937) hi' certs_26_ok
            exact ⟨certs_26[idx - 1937], by simpa [show 1937 + (idx - 1937) = idx by omega] using hc⟩
      else
        if h1977 : idx < 1977 then
          if h1966 : idx < 1966 then
            have hi' : idx - 1949 < certs_27.length := by rw [certs_27_len]; omega
            have hc := checkCerts_get 1949 certs_27 (idx - 1949) hi' certs_27_ok
            exact ⟨certs_27[idx - 1949], by simpa [show 1949 + (idx - 1949) = idx by omega] using hc⟩
          else
            have hi' : idx - 1966 < certs_28.length := by rw [certs_28_len]; omega
            have hc := checkCerts_get 1966 certs_28 (idx - 1966) hi' certs_28_ok
            exact ⟨certs_28[idx - 1966], by simpa [show 1966 + (idx - 1966) = idx by omega] using hc⟩
        else
          if h1986 : idx < 1986 then
            have hi' : idx - 1977 < certs_29.length := by rw [certs_29_len]; omega
            have hc := checkCerts_get 1977 certs_29 (idx - 1977) hi' certs_29_ok
            exact ⟨certs_29[idx - 1977], by simpa [show 1977 + (idx - 1977) = idx by omega] using hc⟩
          else
            have hi' : idx - 1986 < certs_30.length := by rw [certs_30_len]; omega
            have hc := checkCerts_get 1986 certs_30 (idx - 1986) hi' certs_30_ok
            exact ⟨certs_30[idx - 1986], by simpa [show 1986 + (idx - 1986) = idx by omega] using hc⟩

set_option maxHeartbeats 2000000 in
private lemma tree_prime (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx ≤ 1996) :
    (certTree.getAux 12 idx).Prime := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    obtain ⟨c, hc⟩ := cert_exists idx h1 h2
    have hfac_sound : ∀ fac : List (ℕ × ℕ × ℕ), checkFac idx fac = true →
        ∀ x ∈ fac, x.1.Prime := by
      intro fac hcf x hx
      simp only [checkFac, List.all_eq_true] at hcf
      have hx' := hcf x hx
      by_cases hj : x.2.1 = 0
      · simp only [hj, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hx'
        exact smallPrime_sound x.1 hx'.1 hx'.2
      · simp only [hj, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hx'
        rw [← hx'.2]
        exact ih x.2.1 hx'.1.2 hx'.1.1 (by omega)
    cases c with
    | minus p a fac =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hplt⟩, hcf⟩, hFdvd⟩, hFsq⟩, hpow⟩, hcop⟩
      rw [hget]
      exact pocklington_prime p a fac hp3 hplt (hfac_sound fac hcf) hFdvd hFsq hpow hcop
    | plus p D a b fac =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hodd⟩, hplt⟩, hcf⟩, hFdvd⟩, hFsq⟩, hDcop⟩, hnorm⟩, hpow⟩, hcop⟩
      rw [hget]
      exact morrison_prime p D a b fac hp3 hodd hplt (hfac_sound fac hcf) hFdvd hFsq hDcop hnorm hpow hcop
    | comb p a D u v fac1 fac2 =>
      simp only [checkCert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hodd⟩, hplt⟩, hcf1⟩, hcf2⟩, hF1dvd⟩, hF2dvd⟩, hF2odd⟩, hLsq⟩, hpow1⟩, hcop1⟩, hDcop⟩, hnorm⟩, hpow2⟩, hcop2⟩, hs⟩
      rw [hget]
      have hs' : let L := facProd fac1 * facProd fac2; let s := p % L; s < 2 ∨ s = p ∨ p % s ≠ 0 := by
        dsimp only; rcases hs with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
      exact comb_prime p a D u v fac1 fac2 hp3 hodd hplt (hfac_sound fac1 hcf1) (hfac_sound fac2 hcf2) hF1dvd hF2dvd hF2odd hLsq hpow1 hcop1 hDcop hnorm hpow2 hcop2 hs'
    | minus3 p a t fac =>
      simp only [checkCert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hplt⟩, hcf⟩, hFdvd⟩, hF3⟩, hFcube⟩, hpow⟩, hcop⟩, hdisc⟩
      rw [hget]
      exact minus3_prime p a t fac hp3 hplt (hfac_sound fac hcf) hFdvd hF3 hFcube hpow hcop hdisc

private def P1 : ℕ := 3899961020841730776624599553164906938343998394951775472546516237434255768082350405
private def P2 : ℕ := 37099683870749265901446093321797447884978439649910402409549654997036322445501289041721383707189297497762210394472408710501951425159859434929956771489530217678068038830940838797726851272013156929726453892841508541707196728501330091730182363203899739981499541060425945715663948486550618335743455044625539651810040023485642053873718571691670512502525883935984724840272057432807910438536444539531378099142381772086293331633886818461008734077214306199978477745972794504535209644282239036196017471637629107921452709588841304044029369505669697753420778108278531830943923121232685868149459878650116682327723459681985675535904136610884034205907973622543335219852811732748823230485051196328478662380949613132817112141026053068376770658207649429598477495301636665843192907

private def hasSmallFactor (q : ℕ) : Bool :=
  (let g1 := Nat.gcd q P1; decide (1 < g1) && decide (g1 < q)) ||
  (let g2 := Nat.gcd q P2; decide (1 < g2) && decide (g2 < q))

private lemma hasSmallFactor_sound (q : ℕ) (h : hasSmallFactor q = true) : ¬ q.Prime := by
  intro hqp
  simp only [hasSmallFactor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases hqp.eq_one_or_self_of_dvd (Nat.gcd q P1) (Nat.gcd_dvd_left q P1) with heq | heq <;> omega
  · rcases hqp.eq_one_or_self_of_dvd (Nat.gcd q P2) (Nat.gcd_dvd_left q P2) with heq | heq <;> omega

private def checkWit (q d : ℕ) : Bool :=
  if d = 0 then decide (pow2Mod q (q - 1) ≠ 1)
  else decide (1 < d) && decide (d < q) && decide (q % d = 0)

private lemma checkWit_sound (q d : ℕ) (hq3 : 3 ≤ q) (hqlt : q < 2 ^ 216)
    (h : checkWit q d = true) : ¬ q.Prime := by
  unfold checkWit at h
  by_cases hd0 : d = 0
  · simp only [hd0, ↓reduceIte, decide_eq_true_eq] at h
    intro hqp
    have : Fact q.Prime := ⟨hqp⟩
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
      have := Nat.le_of_dvd (by decide : 0 < 2) hq2
      omega
    have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have hpm : ((pow2Mod q (q - 1) : ℕ) : ZMod q) = 1 := by
      rw [pow2Mod_zmod q q (q - 1) (dvd_refl q) (by omega)]
      exact hf
    have hpm_lt : pow2Mod q (q - 1) < q := pow2Mod_lt q (q - 1) (by omega)
    have hmod : pow2Mod q (q - 1) % q = 1 % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa using hpm)
    rw [Nat.mod_eq_of_lt hpm_lt, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
    exact h hmod
  · simp only [hd0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hd1, hdq⟩, hmod⟩
    intro hqp
    rcases hqp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def checkOddRange (p : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | off, fuel + 1, ds =>
    if hasSmallFactor (p + off) then checkOddRange p (off + 2) fuel ds
    else match ds with
      | [] => false
      | d :: rest => checkWit (p + off) d && checkOddRange p (off + 2) fuel rest

private lemma checkOddRange_sound (p : ℕ) (hp : 3 ≤ p) :
    ∀ (fuel off : ℕ) (ds : List ℕ) (j : ℕ), j < fuel →
      p + off + 2 * j < 2 ^ 216 →
      checkOddRange p off fuel ds = true →
      ¬ (p + off + 2 * j).Prime := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hj; omega
  | succ fuel ih =>
    intro off ds j hj hlt h
    simp only [checkOddRange] at h
    by_cases hsd : hasSmallFactor (p + off) = true
    · simp only [hsd, ↓reduceIte] at h
      cases j with
      | zero => simpa using hasSmallFactor_sound (p + off) hsd
      | succ j =>
        have hrec := ih (off + 2) ds j (by omega) (by omega) h
        simpa [Nat.add_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using hrec
    · have hsdf : hasSmallFactor (p + off) = false := Bool.eq_false_iff.mpr hsd
      simp only [hsdf, Bool.false_eq_true, ↓reduceIte] at h
      cases ds with
      | nil => simp at h
      | cons d rest =>
        simp only [Bool.and_eq_true] at h
        cases j with
        | zero =>
          simpa using checkWit_sound (p + off) d (by omega) (by omega) h.1
        | succ j =>
          have hrec := ih (off + 2) rest j (by omega) (by omega) h.2
          simpa [Nat.add_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using hrec

private def checkGap (k : ℕ) (item : ℕ × ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (k0, p, il, ih, ds) := item
  decide (k0 = k) &&
  decide (1 ≤ il) && decide (il ≤ 1996) &&
  decide (1 ≤ ih) && decide (ih ≤ 1996) &&
  decide (certTree.getAux 12 il = p) &&
  decide (certTree.getAux 12 ih = p + 10 * k) &&
  decide (32 ≤ p) && decide (p % 2 = 1) &&
  decide (p + 10 * k < 2 ^ 216) &&
  checkOddRange p 2 (5 * k - 1) ds

private def checkGaps : ℕ → List (ℕ × ℕ × ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | k, x :: rest => checkGap k x && checkGaps (k + 1) rest

private lemma checkGaps_get (start : ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (i : ℕ) (hi : i < L.length),
      checkGaps start L = true → checkGap (start + i) L[i] = true := by
  intro L
  induction L generalizing start with
  | nil => intro i hi; simp at hi
  | cons x rest ih =>
    intro i hi h
    simp only [checkGaps, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start + 1) i (by simpa using hi) h.2

private lemma gap_of_checkGap {k : ℕ} {item : ℕ × ℕ × ℕ × ℕ × List ℕ} (hk : 0 < k)
    (h : checkGap k item = true) :
    ∃ p' : ℕ, p'.Prime ∧ (p' + 10 * k).Prime ∧ ∀ q : ℕ, p' < q → q < p' + 10 * k → ¬ q.Prime := by
  rcases item with ⟨k0, p, il, ih, ds⟩
  simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hil1⟩, hil2⟩, hih1⟩, hih2⟩, hgetl⟩, hgeth⟩, hp32⟩, hpodd⟩, hplt⟩, hodd⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [← hgetl]; exact tree_prime il hil1 hil2
  · rw [← hgeth]; exact tree_prime ih hih1 hih2
  · intro q hlo hhi
    by_cases hqe : q % 2 = 0
    · intro hqp
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero hqe
      rcases hqp.eq_one_or_self_of_dvd 2 h2q with h1 | h2 <;> omega
    · have hdiff_even : (q - p) % 2 = 0 := by omega
      let j := (q - p) / 2 - 1
      have hj : j < 5 * k0 - 1 := by omega
      have hq_eq : p + 2 + 2 * j = q := by omega
      have hcomp := checkOddRange_sound p (by omega) (5 * k0 - 1) 2 ds j hj (by omega) hodd
      rwa [hq_eq] at hcomp

set_option maxHeartbeats 1000000 in
private def gaps_0 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (251,825725010435831708313039031614392713087,1612,1613,[5297,29663,2027,67079,2605313,2143,647562961,0,87977,158623999,55541,3623,11003,1885776383,3505627,236129,4889,2801,606593189,4871,0,3637,2999,46449943,0,2969,2039,0,136189,6917,3863,61129,139678039,4842917,1040310433,2441437,0,1097292253,0,1113569,4621,5669,111103,0,9473,154760449,74639634701,1678697,98075269,0,17977,0,114077,434831,229631,5136863,1124581,198841,797813,144239687,0,56383,8612471788901,2477,5647,4471132531,10471757,679897,1654869180641,0,0,26987,35374951,11969,4813,0,22843543,2067719,5393,2273,36671,2803,0,132331,7630746839,15641,16620017,8047424659,15373,2447,4253,104107,564437,2265391,2837,1814951,0,26449,6367,3934549193,12227,5273,4815221,154719479,836981176313,4007723,194479,41959,7727,2498588041,34348123,46358790637,54323,634841,0,10391,0,626917,0,9479,0,6863,30517,3083,40961,6030569,17029745891,428243987,0,36389,842396199343,3461,0,544813,1712929,992607257,10993,2237671,127763,10729,28008023,5252701,3306131,12613,0,9279703,322431470827,33863,665507,109157300891,0,0,2734307,127843,29473,77608481250401,11988131,41533977157,11939,4079,10396104841,4001,5562929,4567,749511493,1309141283,940853,3491,0,2029,3624289,51759529,2137,3541,25609,5957821,16477,0,23919291769,5869]),
  (252,42535295865117307932925299354618930277,1582,1583,[99023,9049,5711216033,261881,42015047,5073659,2273,0,28125827027,38287114453815037,26113,707634007,46271,1590461,357689,31153,6699821,0,15503291,117989,34422987637,23053,601309,26437,13633,3691,82561,280921,49057,61268704934483,0,5016029,24847,0,0,23372449,594533,392999639,66587,103651,203954581,3257,0,2483099,41609,91309,377749,9833,3343,674867,4951,2735441,5641,2143,322891,4441,61981,3430261,11897,3631,7517,6653,2333,130069,1487359,5794219,226676041,115011728317,3613,188519,1037747,8009,13001,22067,7259057411,1776673,3359,215249,214351,26495765399041,38377,0,71713,14031583,95569,1701571,5849,417661081,135848252867,8233,0,3733,0,82453687,6143,4133,0,134401,112241,138407139402437,3307,36563,165507107,0,77839,0,7459,47699,3333893,17008564259,692061473,139187,3647797,1477921202437,4468621,429127,81071,342521,1259627,3445199,0,160091,2459,10177,305761,794363,28513,103087,14057,2274407,3259,0,0,11777,5399,21023,1051258183,901443553,42181,29611,5419,74093,17132387,1541591,2608751,2651429219,1482967,174799,152063,13907,149093205817,3593,3499,82496724377,43987,201599,1076011,246015271,11239,8573,6095332759,152599873,697317544103107,3980240081,5119,6269,0,3061,7752533404907,432352518427,0,36261499,0,0]),
  (253,67499859160952759180258513442185623,1548,1549,[12944033717,377297,3137,3475730120415093119,0,11166116623,198259,2111,261749047271,20930401,1335209,346210079,390877,0,21587,1106692387,1403357,5522140399,1392061658497451,156749,2203657,27061,0,34949,2912969,27191,23053,0,5683,13499,800659,6011869,42023,115727,7955439841,2467,67624356699793,725507,16741,4261,46471771,3671,0,12329,21821,82590193291,18743,0,0,7254661759,14867,294293,168929581,1311127,108766247,3407,5927,24509,1993681,52489,6907,244759,6247,2333,2503,356989,592817161,44281,14159,2551,32203670591,10369,10591721923,4049,120721,315407,0,1067909,0,0,9109,30689,376463,106417,6364019,3539,90907,56826667,2383,1553222669,111491,0,463807,3181,33638289108119,6862387957,7877,6043,940739,2003,34819,9203,32467,16709710132081,7577,98678924983,5336476091,2327541375292597,486179,19141033,171571,3803,2851,0,0,233417,137300963,27583,24524538293,0,52837,2230072217,4523,135145039,3691,10039,3881,11527,40699,66841,21404083,335579775978877,123030223,412901,3049,3053537,2927,100621,7314331,72610963,124213,0,0,5569,61450520581,150144914069,15287,20071,7853,126127,308127085641931,2297,544682681,11519,0,2393,209185970347034441,2339,3109,3821]),
  (254,279833953615900763431366453213144476747401,1659,1660,[223759,48627847,493481,0,11329,3042707,462373729,741409,110233,1063457,8467,30203,3370230755413,306067773083,0,1542299579,259681,54709,112605310684733,39371,289423,3191,17393,369731,5576647,262697,814901683,685367,25969,2273,10012423,7949,0,2572123,7517,82531367,0,3067,9209,2389,0,5806313519,0,2663,23844719,176352871,76596151,156353,4003,438517,0,0,1605416291,682801363,399304651,69929,89261,8699,3109,2767,19528958983,8377,0,35993,5023,4283,22787,15749,22271,0,188927,0,197551,157606858183,765581,11677,10903,85061,26801,2683,1196269,0,19853,5689,1705324871,32251,480017,1174739,50101,1508719,529007,16033,2728753,511001,537919,7397372636573,35977,25660441,4877,3189997,4957,94601723,928313,133541,142097,2027,79757,2287,170189,48860986477,2689,107903,887141,0,43863089,22364161,5966351,4289,67999717,418739,53453,464571929,7159,310433,5431,103393,2029,27653,3331,35963,133949,17401451,11699,1672037,3877,46929481,7219,776599,11311253,10303,7589,374064497,0,29599,37591507,6067,13729,636241,1880129,14957,1440983,15466943,56186796389,14437,16273]),
  (255,294178077660721098181937815327854424997,1605,1606,[85517,61861,4969,0,5420944439545906701371,7414321,586837,30490771,454151,908129,0,25903,1230391,130981,2711,5101,280249,29133526577081,34772209,718692209,0,17627,0,98672182681,77687,11356313057,9938807,948139199767,8821,13095977,25693,18089,3079,0,627471038039,72818506361,4569451895003,10560888911,9497,663365660303,62299,9539,36899,1711981,888661,0,4357,4783719545807,4457,4951,32303,3278708369,49009,14153,0,3407,15601,18253,2923504487,4801,1551510029,20509,5413,2168951,4852051,358417,15078313,3785932271159,40699,126730259,11927,3533,4411453,58979,8951,14627,0,846487,11119463,6361,6144707,4663,221071,543427,2448553,0,1698461,2437,462607,102054181,4003,1249405999,344162783,0,69239,23087,122509,235064509,5348839,3739,0,3194383,1485238165891,1681877,5839,44819,733769447,6037,0,0,3989,29909111,2932872563,393727,24317,53126807,4212353,24031507,33487,0,2416741,158189,6823,36587,4229,5617189,5471,44983,3482249,117937,5347,4283,3172357,5023,767330831,226621,53710337,2481499,0,11779,147311,1478357,2837,2953,0,229446179041,7056703,552918469,135647,249833,122753,2069]),
  (256,46569954891206520938040370920317044854397,1638,1639,[32195629,1698313,11037161,2357701,522251,1206467,109579,2522567891,0,202729,8387,518071384387,9028247,85005821,1195539617483,32917,18719,19786891673,2383,0,8881967797,22735292621,14461,486293723,1297669,0,68122501,0,57789137297,37922267,7006941596231,3020086008631,106038973,1298537,11443,3413,191899,28411,10755377,36191,1896019,34887249121,456433427,353557,3023,148331,965989,212981,40939,38118987659,2243,83458147,11083,22129,2551,2953,10753,3572584403,1582778009,0,0,111022621,23678437999,705396470088311,183289,27947,0,17672675844331,2377,0,471253,11717047,2918462493629,263405449,4373,357611,1746551603,1743412421,17597,0,11453642503,0,2084393,57271,18973,49559,31489,9397,149893,35801,3217,0,16787,2137,30456953,3853,3101867,10343,16763,26833,2339,0,4517057533,1110583,1876416559859,2143,54167,0,243135527897,4229,3294989,426641,2467,257219,9743729,4895486227,25013,35671,5330719,4091,1514599,3253,15287357,5479,1128773,911231,0,31193,4112137,3019,20551,7607,33023,132283,0,3931,2851,1461293,23903727641156563,560239,3797,158623501,15955871,1749029,5718437,49429,2027849356583,9227,15312571,57259,3021281146841,3581,0,0,12326371])
]
set_option maxHeartbeats 1000000 in
private def gaps_1 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (257,42535295865117307933005824382244132181,1586,1587,[6659,8039,56963,7451,502060006477,496303,201151,13417,19387,455081111,0,85669663,121229,4243,7573,10193,5857,3149249,3413,8780423,51797,21044129,9769,0,12409,0,52253,2293,57694633,0,3041,290677,0,0,28719611,14323,814337,8326823,0,186583,3719401657,0,0,557743,2521,37021,4725569,158269,0,45041910779,0,921456026903891,0,41507,181949771,0,18077,2039,7922567,39367,13290283,24312097,0,52127,1158876723989,12713,10160999,47161,3929,41271907,129176023,51973,229703,871298861,5417,9661,24547,9091,14939,14904011,185543351813,2333,7229,133562599,19256253503,888179,2285317,385079,2129,255839,40705037,471192545077,14503,63331,6657345941,11633,140670269,59999,59069,5477,1160207,1507056913,633791,9034351,5984186843,668022913,3200213,0,0,456461,0,60619267,137514371146829113,53535081468823,2399,361789,6701,15508048789,0,79867,3425037887,61471,3583,12721,57571,252383,60443,11672343863,170480988296501,0,59015342141837,265157,1517045573,14891,21319,7844591621,24748294462949,22343,394717,0,129678103,23767,177592823,113736281069,0,2767,31649,0,18367,2267,2617,1669331,5362079,23977,309059,200003,43449433228681,4253,5581,4766188967,64262110963,36979,0,1048049,806304563289233,176545223]),
  (258,170141183460469231731689334680489976841,1598,1599,[14504156942489,20981,115657,476009,496481,135887,4813,7297,1348967849,32815505127871,3931,197183111,5563,146503012889,12323,6911,390223,29989,21773,0,2530799,3191,98887,19746889,0,63986491,17806651,3366624941,11268457,0,41686657,2203,2083,553933,15661,0,4349,25579,368029,6287,0,305643763,19661,2377,547101551641,4513,0,6863,3319,45757,22901,3449,6767837,3361,6491,116751443,4737324497,1498361,2784288211,3371,21193,18287,13829,2221,45778627,400305679,2311,6067547,3173787157,16009956511,5309,418079,6043,5749,18539,131998117,19801094913907,6606101,2819,36653,457871,45197,212909,66103,72173,3257,844297,267133,4357,18542759,6011,1147058917,9714577,7247,0,0,2699,2579,5953,11279623,73460879,0,0,33803503,48635371,1863497,6197,166835899,5297,235577,8167,7307,2029,22012597,1625207,2348833,101863,1179389,514282541081,67733,2741,14087,43158699977989,294013,35827091,25233137,308411,361901,2648617501,245863,0,0,14657,101149,20287,87327761,114773,24836378242133,176053,10357,814199,3469,0,18457,6131,1176121999730339,9649,604310479,256019,3853,30147353,2333,1023257,75854507,16709513706877,159906903581,138815293,162269,0,0,12703865767,13841146243,4583,204666887,65843,201947,115237,140773,9421,2106093081583,2979299,28597,56591,5490293,385663,7692103,0,188609,5721851]),
  (259,89716205028390781118360803129935642256279,1647,1648,[56859389,202289,511584611,1203435833,6017831,22067,7901,1021799,1964447,11412691,0,69259,981731,329009,2917,0,57633049,112121,0,47237,532895747,13830728959,5437,11939,23087,27186742399,9635663,0,6162850021,13538377,21806483,46171,1645681,2021843,0,3299494921,0,4567,63467,353622768857,45757,0,2207,2333483,2741,382493,43793,3359,101429,0,19073,0,5573,35537,7349,3739,7691,49853,0,208493,2837339,166640813,32467,2767,2161,29297,0,948081341,52711,0,11987,12102566700599,38277341,194297689,608273,711947,5671492051,547061,418871,200193004919,3643,0,24889,3857758661,454681673,3571,8951,4397,41879,0,509543,8317,20123,4243,221657,9377,5039,16267,13147,724847,12241,3319,0,0,8482939,0,0,405227,2339,79712183,448747184476361,5099,1260401,0,9852439,11621,210629819893,7425193,10247,0,1437328522159,26701,0,1097101917319,14717,201029923,14197,54001,3853,25771,6947,27179,11188139,311869,3758702333,268729883,726701,6133,0,1240739,224855615297,19471,6375983279,2689,2909,0,22039,29383,3817279,7541,5287200749,11227445821,4241,0,591985676027,36353,2551,3607,6087421213,435576487,6977,1032617,7969319711,0,24389317,126359,117851,2371,2311,98999]),
  (260,783163027269049230720326042061704352801851,1672,1673,[0,206221009,2799589419247,0,1734415139,8402857,0,0,198630667699,1318241,8353,13151,2748547,3049,564403127,2559437,352549,272940254687,3521489,59002889435263,0,0,3347,10253,0,0,3931,3001,20611,3303057581,0,4688273179,37489,5659,240551,2467,167506093,22003841,2749046431,7654681,16787,527610631,80446819,8819,121828463,10046501,2767,12702607,319223,2126717526386291,2383,2683259,58468133429,731945267,92063908366819,235057,22037,141276169,785987599,15107,2357,1224863,0,99761,363563,1847896837,342629297,0,1442591,7127,42961,28277,45053,25321,0,11239,3863,682294727,11299,76103,2957,0,261407,15877,57193249733,0,0,44381,221909,2423,31586269523,0,6531118787,4903,0,2687,1800609737,0,126019,9371,0,4057,17573,14321,2309,691662201473,18919,1194712369,402739,454907,21433481467,155581,20113,288416929,3879851,4391,98899,0,0,237161,0,0,0,2609,88117,0,53585437,94397,897947,3361,289067,14249,347317,197773,0,159631,0,169177,12251177068003,23801,0,0,7243,9382806569,10869069803,4201,37921913,3889453,4567,35437,478879,24631,56614249,3331,0,14543,2677,3137,2359187,30954839,19961,3313,34429,5737,19494763,4357,28351,2693,25171,15054379,2096930201,2281,0,566999,664891,108136291,4723,50591,3089,97862431,57483427,2063,11832523,218720819,25229]),
  (261,42535295865117307933004435081571416407,1584,1585,[3527,57781,940820653,131009,0,76611307,0,4976317,0,7485333959,9721,119723,3253,3343,6673,31891,2027,150728939,8923,0,9544349599,0,405277097,3917,52609,82279,1635970249,2017427,2557,77359,41558821,33966271,58259813,2731,30341,14851,46813961,0,67153,3271,8971,32503,930847,3697,976721,539811689,64843797761,0,5479,4787,65423,19677887,3147721,0,27343048091,153745689511,2371,0,99709,0,6743851,2137,2221,533837,0,1787377,11383,2897,395513777,2601481,214155289297,15679,3407,811076024933,8933,566899519,2420071705127,10633527143,56267,18065458711,0,0,1415189208623,2621,4889,8941,2574575737,2347,19979,3853,108714740371,32784779,30869,181553,167213,12271709,2089,154823,969869,632147,15466567,3825851,1035659,20639891533,3653237297,2059931,7789,849571,16453,11197,19858183,188459339,96587,0,7785445933,31951727,0,2549,584766175883,21442753,27211,19463,9397,122053,4049,13187,720497,59617,70997,611993,3557,2503,2148765253,7019,0,15380513,261504079,73019,55299865519,573031,2381,396567659,3079,2991719,0,4013,2837,0,0,161998558991,8821,1279043,4051,2399676197,244691,15139,10765866019,6219847,10984819037651,2689,331937,2191291,2539,91141,43399,0,4919,51839,2241409,10487,0,2551,3676111,618349,2762601431,35137337,0,20140613,127111657,0,1455140413,6367,2593,11660549,1238371,2179,1304366768281]),
  (262,116022627770262335779064742169640106742597,1649,1650,[4967,11177,885791,6257,152597,15806939,3391,4789,17187563,100663099,2659,2845639,39314057,52769,34241897551,17903,0,339318191,3267317,7349,0,0,2113,59011,57689,40237,2683,5783,3467,17117,0,4880111,454494263,2296847123,2351,13007,426499663,14419,257311,66923,2063,0,6679,15287,5675311,117340530661,53440613,5637959,11786764316829471981413,35657289431,14840047,131149,42490991,84014213,4091,4261,3407,3358639241,0,20816796589,2297,131231,3889,8887,2131,3539,515028241489,2713,46219,2437441,4695874019,327529,13870253,8821,2083,15373,874879,6321961,7321829,19381,15668309,1216644103,111781,67726441,938207,2153561,161999,25799,171168629,2337683,0,523553,4481,36251,35963,0,170957,2730779453977,1447549,295459,0,44501,55511,7265797707073,121727,67607,89557033,0,9413,0,5158305207743,8291562827,183659881,0,0,75659,3292019,7853,20297,396170541421,88397,11283143,10141,8539,140443,904663,0,2459,8353,82891,20981,3849794888971511,588947,11083,5807,39508793,0,7873,0,2687,461627,63863,21155843,2953,61291,14015527,21961,0,3105604020011,354091,0,29123,0])
]
set_option maxHeartbeats 1000000 in
private def gaps_2 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (263,227201521069770027465286480021936576367,1602,1603,[1469696153,12598291,20023,15299,135101,30119,4931,2102052109,26437,91873,2777,0,9257,758036194753,0,154619,7035369149231,5497825817593,19739,44851,258157,2940184903,0,3835303,50293634731,11743,83923079,0,801833,2107749727,0,6632239,26891,12703,0,0,0,1054755773,2861,35302093,2963,5107,2767,1691297,1137811,18269,2003,54127361,47237,301997,3067,3322247113,0,0,38426185104623339,27017683140233,10433,6763,5209,0,44701,49081,643328383,21379159,0,6047,7127,30372147251,153840187,17311643,5792099,0,0,3373,0,44189,8204587,825007,14610767,3727,91621,7595657,7789459,325491097,11071,8009,12799,301657,217771,359911,448397,2339,62723,56527141001,6599647501,1572281,185172715369694881,138311,2129,132851,104999,8941,868663,3559,2680864589269,102433,127368569,653713,0,34512771919,1766911,11674998672031,3023,23813,20149,33331,1557443,10243,46933,4817,0,48589,7213,2087,10789,23117,2269,2901487,6871441,678169,12473,25132663,226669,13097683,163811,0,1013429,4231,3659,12497,102915259,15090029,1737457301,5897,2417,327367757,45172643,990887,326609,4637,9949,1282031,0,73999,12175774167191,0,8191,1474203078659,272003,48329919830519,0,26884918078538153,13749421799,304961,0,0,8293,0,2381,3917,2250581,0]),
  (264,42535295865117307933010783281518251923,1588,1589,[8123,11959,0,7499,21467,2791,32587,30853,0,3371,0,459469,51971,4271,3083,8301961,30045370063,3769,2969,3677,636407,4931,9419,3931,0,119781175615601,19501,2614934657,4800043,2290429,2911081,9613,26261,559525663,0,9397,0,62727523,4651,23629,4093,3373,3229,16493,29129,12203,17159,5927,486227603,43350677,70767070081,0,3343,3793,4957,0,36373,9007,5003,814763,4733,0,150767,2267,13297,4597,123658389781,13023383,10331,2887,30097,4621,5570647,83009,9098423,2503,432997681,704967019,20539829,6781,118661,7127,10099,2089,2243,548227,40351,223103,18119,100129,6438143,52313,240664549,5903,12577,3299,11777,2339,0,34259,8464045607,0,20771,4493,3593,3280603,1545913,0,0,64871,37528369450753,13627,0,116031991,31091,0,139582741,0,16745030479,0,0,1024559,7487,179261,292788571,4801,33710041,45389,0,24499,409943,964307567,0,7717,2685539,674977,0,5206511,24923,0,24749,7771219,24337,816502919,49871,2857,0,3012353,42743,4127,0,11867,17470807351,508704244597,108457847,1471361,11699,26801,2039,1285649,210139,48883,0,56041,1495777,11632303181,19069,2392586051,4716847,0]),
  (265,32724524450620915083473589156103659956599,1632,1633,[8363,40343,0,17832277,150221,3709,152890733,1984806677027,16823,17351,3461,664121,155074817159599,6337953693089,0,4337,0,2699,5912801069867,0,6473,450045931,30871901,85243,8435037467870809148831,0,79451,7649,1723637,0,578041,49843,8389,3167,6121,116989,85439,2184202464593,2069,0,0,35083,350776058239,2791,370241,14620961,0,12161,4451,7260067,91541,634237,9803,92060459,249671,169627,2113,3931,2452103,2663,2175082241,4977667,141172621,0,3389,895463,11251,6397,8457073,809407,14669,7549,6829,844469,715969,349067821,0,2153,107941,6116582186879,457043,5112307,4251906537234997,0,34057,7627381,0,4441,87481,750961,24091,241771157,3323,367879,23558053,23803163,29803,1609669,189011,284551,25013,32027,6343,457654567,2209913,0,270239,8713,103787,19753,2235161,6337,2969,7177,7043,2677,2141,34171,6859022567,341959,222791,4091,351691,0,856799,137413,11169948623,9439,2357,863017,147307925898803,0,23593,3061,65111949779,9377,27689,4131398567,7939244431,54503,165776542951,6011,7901,6301721,75083,278123,2297,0,16127,37321,9951128571237817,1129789,203535979,4787,2671,442973,7607006189,1576522781,0,0,766943,1287163,12247051,6337943,0,3253333,5615174707,4231,131611,55547,15473,435937847,14412134411,2083,12287089,1006007,2267,0,123887,3137934099239]),
  (266,732494364631653980460803945342360620739879,1668,1669,[44701,1892497,0,6516334092407,31561177,0,0,38557099181,4380413,6792810641,10729,35051,142716947,5903,6701,24317,17123,3919,580535812187,0,39607,815257,0,0,56663,528691,43361491,0,10979,4001,0,2134637,2153,48679,28711,4523,23279,2880169,44389,12823,12097,3121,16217,9433,19961,0,226957141,4049,150041,137597,2408671,648997,2062644223,0,2035967,13789,2063844191,28612697,2239103387,1250078407,173923751,25931,13893313148531,557295752195227,962861,119119092481,0,58114504829,14171909,18503,2657,14741,0,143512277,73756643,185849,6199,4259,0,0,0,4547,8747,7197041,570381689723603,2659,3319,0,4679,373753,2647,49697,5189,1136389,10337,6311,291619,10457,508297249,299477,813529,17033,22641679981,19471,615367591,18899,0,1168043,3041,22360757593,126097,3433,148579,4231,429137,6173,0,2267,5813,37181909,262111,344719,426808549,16979,123055489,0,3907,1496759888017,1257346169,0,41453,127269383,2731,0,8338339,9295213,0,8672445949,15269,735451291,0,30866309,301711,66169,11106397,703599835181,2053,0,14052397,10018843,3203,9467,12821,2293,5049853,6899,21089,362357,96493,5085709,114847,4799]),
  (267,131509895339504567311053240901850955434299,1653,1654,[6619,672137,432053,319206363221,12299473,130274909,0,23509,320101,53897,4391,12954673,43313,282486367,101627,0,34730279,0,2549,6221,5419,2851,7951,0,685753,0,30271,4945314211,649110217729,685519,167099,1736508443,32003359,309905242709,11399,85781,234553901,47251,87531757,7357670911,0,0,0,245513,66037,0,0,158060477,7793,9477014749,6192799,453983,281291,554747,39866731914769,2137,196583,11047,0,4959083,3489425879,0,17759587,754378571,48907,11489,2503,6971,6073,64019,11701,4583,2100698441,693731,9419,160807,4272833,24221991061,37831,459317,0,120431,56478965737,0,3617,1784173,2824313,42611,127157,237789877427,151717,3061,413827,5540849,2131,6037440041,53713109,46925982833,4931,2833,18823397,2077829279,8563,0,0,4673,84857,27923059,6791,21649535623,558913,0,68611,7561,125509,6659,79903,10499287,0,0,4733,82039,1240717,8849417287,0,5479441861,21284910461,0,274477788833,1775737,498167,26300251,83717,8025558105529,3547,5778943,9829,40768667,0,131149981,7243,12647,2389,9137,57991,46244180369,0,2623781551,23117,2857,33124111,372859,759557,3613,0]),
  (268,821163821909383688099598786622243755323569,1674,1675,[4700123,1131769,0,0,0,3539,32057,5922011633,2207,6211,27059,365107,14779,393818059,2341,13219,115513,46663,6216885629,3803,12739,87119,53042849,795016993,18481,33151,839019404789,108174719,0,29936993,125149,2461613179,13877,5231,4397,113723,6203,46679,4431131,59981,5827,2992267661,11014293768187,20366659520353,4652366785906703,88236731047,0,381239,5417,3292170881,15269,28547,100393,12263,0,9552685802381,20123,5443,9739,965249,22645957,1198229,364042009,4357,234964307,13497413872571,2798869,14414425342483553,153155450977,2113,0,0,26003,2339,712889,41017,19739,22288523,225611077,45191,0,16728433,2788142805499,0,20158206080289091,700751,8774346433481,3209,17191,6679,661695852859,7331,4219,13933,341701,486579882169,137183,267941,117127,67567,86197,651827674789,932286843091,1865911529,431626393351,6199,112047653,0,87679,74857915577,8419,0,691931,150061571399,2389,375709,1822241,34019,6367,3863,209071,581384711,10159,9585408887,102301,7789,2381053,11593,0,8573,0,3828161873,0,36913,223030627,0,683477,60779,0,2137,30269,0,34231,0,4093,0,22069771,0,0,147221,61197029,0,9293,0,78517,7598571161,2939,7970357,7951,329120167,38699,2003,38280374401,486043,104651,437701951])
]
set_option maxHeartbeats 1000000 in
private def gaps_3 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (269,759378079489481076420827811940418548991399,1670,1671,[44553317,0,166086458532283,1155457,34534146504457,29819,13591,18217,0,50329,238481,3967,760079,1284746429459,49939,631648139,0,200564041938331,105336503837,165811,38935409759,60870440874469,62929,0,5207207,135301,2399,2749,0,450929,2591,14629,99685291,14407,2729,112312451,2196413,758144713,9927083,905060605901,3167,13063,2293,211927,0,1399907844773,223018683443,0,23771520373,13109,1968569,7241951461,6607,11821,14639,2441,114073,0,101019911,1681907,19309613,130729580909,653267,673201,18593,24798092639,53811859999,6361,9060683,11399,9181,3889,9649039,3271757346089,21481,5175551,165555179,12763,2549,334171,325750391,25237,0,0,1109897,3931,12959,2357297,129705413,0,26641,1988353,166818609473,26119,9739,5333,0,128273,5647,21735536359,246133,0,0,9679,0,88997,4081261,7547,727673,3109,34185649,7049677,65357,15578881,21157,94261,714247,7151,0,14717,29501,197567,3236751827,497117,0,1312673333,0,0,0,40429993,21967081,1321769,2887,2138197,148949,2423,5126183,110603,50593,7592089,87541,991187,12097,12309391,2477681,2086907,403979,2391256379,21799,8783,0,46091,21377,29437,40123,818189,163169821489,38612451928529,4409,15269,7499,85834711,2683,2521,0,26107,217460743,2897,22229,2677,0,0,50857,10289,0,27539,1331307540150491,97463257,870609541,2903,8629,2129]),
  (270,296008760233079703446294328895733493587,1607,1608,[60737,21713,313430123,228353,190051,32304959119,1589239,0,0,2029,728755259,24337,283837,4817,9207137,0,103529,24971,526652612043293,2288957431,9293761,0,2281,3461,2011,3951553,4349,115793,67537,22013,212363502650531,29759,600451,6379,3923,2309,219001,640943,3733,63524300863,2549359,0,4051,2741,11903,16883,348643,162907,14621,4759,4580958143519,0,592706677039,2043070963,4463,5884379,463247,2131,10271,2141,0,274829,0,5806729,12569,0,15823,5623567,84421,4030008293,5501,172093,0,3371,3019,2709729683,0,76777,6007,1479198890759,2957,267117354193,9377091721,3323,2237,29537,10433,33479,1527775757,0,0,486833,8677,20123,50000277641,34829791,378229,399201137,5573,24419,157279,3433,497266111,0,9840199,66530599,549140694653,0,64661,0,32933,2615969,20641,4127,43130341,1336939,0,127592903,21491,55399,3631,19803067,237911539,12763,14057,4283,27031,0,0,17959,9227,6287,0,0,20903,13933,5867,88958123,8087,19248898519,5623,804443,4651,214900003,1214035859,6700237,12401,70439,12437791,0,2129,216451,52453,36151,9175308871,0,64621,120647,479861,91740443,3187,7153891,26317,3301,99565891,0,86861,35899,9901,7517,3299,325807,6073,16871,1272071,17825891,958843273,4149849738899,727750307,12809,52021,141008093,66330887353]),
  (271,375015121014769190726596621458874826755009,1661,1662,[56983,0,172411,2113,85237,399647,3539,0,636541,1004651,15747947,28847845001,18077,2683,2379737,0,1417393,275027,2002249,8023787,2141,687007,0,1948147,8652979,1336939,0,2374041223193,82421,9305773,492909653,29471879,0,0,22751,845340384737,19087,2971,33629,1664101,101535017653,8629,0,1209760333,113147,18844991707,5503,66567071,163305528577,4040629,18787,2341,43133,3449,180247157,656174989,4679,4941071,0,206993,612244531,102293,2377,761069,3271,222311,299527,7753,77761,20693,5303,1954963,26881,4591,1150183,9551,457189,63317,63689,4577569,4318099,35742643,487723177,5681729,900491,867079,8317,2011,20687529671,361577,15287,7583,3543289,0,1147832909,56026613,0,337339,2843,3163,59123,12073,269863547,33745417,1623054493,2969,6437071,2758121,349357195633,4967,32833,300163,75577,75801741481,11251,0,382420111,3119,0,5711006857519,11839,126127,1283881,5051692673,166349,0,3917,39901,21647,0,47293,7669782487,137940931459,268757,8111,355212401,23489651,3697,7477,50069,418357,14813,2383,1648400382121,9923,15991,57089,0,693127,0,728873,15078007254017,0,102826753910453,111871,957557,7529,0,111449537,26113,0,75337,361993,26822189,138241,0,369843535081,70575966863,47310833,9817,2015961331]),
  (272,496314401874027565508302488114817964836901,1663,1664,[4453499,3940793,16007,4561,2063,0,47353,651239,2441,4406188219007,22907,58030103,2609,114113,45778407919,57271,141982241,353807,0,338287,189876199,8867,2711,9837516991,287341,0,20257321961,3299,49670551129,6823,299418643,1475561,19121,7860959574497,28631,4185851,9547536709961009265698726203,1673018023,84121,3287603239,197147,0,0,3557,4951,2861,9755170553,3301,3167,87517,3373,675739,2143,797729,0,1196550133,0,2952168227,626347,2028809,0,0,579331,8513,35353,322494167565331,7274467,41467,0,0,58309,1064488627,30323,0,7057,286453,607178977,290328954269,2960910611623,12829,57427,740651,876820927313,46811,148243,84919,5765135309,888809,12433,233599,14537063,36653,4871,36953159,16843,2383,110130649127,758690887399,1173811,198377,864107,366547,1401788407,540697,11791781,2923998083,4481,34490805719,471299,0,20441,38499911,2168021,2557,7151571433,57912461,2551,1579047840866339,22739,48541,98096143,23466059,2695031,25367347,80213543,6229247,74718199727,0,56053,47303,17981,266711,70297,2787233,0,0,42495977,2777,293431,0,5839,63022187,31891,389706975127,16896091141,13291,0,169552349,0,236407,4914821243,0,6581,4412249,1348223]),
  (273,72692156019487586828501424790726097,1551,1552,[0,186191641,5351,10223,521161,3923,2339,0,4721,3621727597,1878659,6182321,23861399,23201,0,1021346823493,37361,3089,4605869,0,1162460837,38609,343531,2969,2647,2656427,1835948069,1082099,6561689429,219159121157,43577,12727537,2017,774667,439982102257,18246623,131303,100031044769,65929,6511512062711,543509,26372426813,2476597,29490203,4049,8971,22087644037,41486437,39373,2677,0,0,4643,866009,173126171,28661,113083,24315959,123318761,78568151,14143,2411,3969077606629,187198853,88037,35771,35089,107857,1679773,58231,9341,5381219,40351,47933,164410703,4363,3221,23163991,1236414833,58150457,41299,3779,230761,0,13906691,7541,530063,0,94907,517250693,6120253,5743,12068603,41341,26387,27763,4810849,96487,2089,0,19427,2383,22799713789,32299,71444772881,59195555207,178489,54869,9041,6337,997802520551,85487,12113,17029,673933297,143401,24971,2087021,0,12763,3083,31859,70771350277,169256489,2833,403433,163866361,7621,2292391,23393597431,126949,7591,983104920803,370433983,2083,8089,4621,271787,0,2729332591,0,2237491,17602743663083,27299,3413,9067,12241,5744677,68770651,6604909277,3389,2203,28279,34273,51787,7459,6379,3803,4118161,2246107,13340501,47951,2963,15031,7069,4799,2003,40230913,2837,5399,7774248719663,11239,57139,0,44053,6798373,87035573]),
  (274,245943667352747495184986545324836518905237,1656,1657,[682675967587,51607,117797,638333981,2179,201925819,0,29017,0,13050632537,4817,14747,0,795679793,58264777,284810843873,10853,428173,11173,13397,221717,917609113,0,229423,1336732666067,2858944427,18251,15809,5381,1052873,0,0,3187,22232219,0,85469,0,66644353,56417,5741,985351,5851,7517,1810262175731,2087,2815567941759511,8423,2677,11903,0,148949813,3157204279,3527,2861,152567,123803,10531,0,0,0,1761669431,14431,368791,12703,0,2293,0,46288763,398591,9677,84059,3387971287,4608220303,0,245039,8807,680575622473,0,2009810521,20261,599143,40939,49223327,6728555287,77711,179351,0,51531341,2152449254710591,158923,43456081,782311,30649,2633,33349,0,46005336149,52181576813,4098449,692677709,47837,21418433,7151,13463,35448827,181253,5981,3307,3923,3371,0,27191,5807,29231,7883,2591,0,27201319,0,3537391393,136709,9049,19507,311477445311,2803,548039,0,359311,248058653,1799599,114661,11398367,1128172261,152365979,53719,62299,0,0,0,92330639,6979781,0,30683977,196165283,0,288934651,3176513,200689,4591,31277,1877483,343771,27211,1251641,5237,291287,2789,24327461,54292229,130805729,78162971281,1783202767,0,67709,23368607,2122391597,119591,270859,4001,16987,7213,0,2143,6781967,1833023,2333,422377,19727,3947,6469,55691821,0])
]
set_option maxHeartbeats 1000000 in
private def gaps_4 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (275,3131055535361010126621226066046237223530169911,1734,1735,[6505137563,39408157,67489,25243,10578957533,132763,15889,13709,49031,658153,174281,24551,568069,46489,85144162171,0,210031,2794811,2777,36877,151844872477,31147,4114725947,62165437,2551,7349,11213,0,0,1936871,23156114627,0,4091,2179,2963423107,10723015649,6197,7825199,2693,29047223,113334168511,2137,8563,34389469,0,1708439,28019491,352771,45119,3739,10937,57090997,1013438513,3121,150427,365471,37409,185699,763027,0,183397,33529,0,10840069,178067,0,349662059,1128553,0,2287,289818293,7753289,54083,729511,9397,8623027909,3433,49886362621,1939039,0,13183,18701,116335297231,32717,0,797104329727,174659,0,330287,22204925557,164251,2015063,3957439,24137,19973,0,25087,0,113719,31277,493438013,0,0,5657,6735761,4851659,9463,162091,11383,53697227,146519,0,0,0,303959,45553,20452181,68633,20023,0,108131,0,3960893,771179,2663,2311,73583,1688047,7159338277118472037,2111,234967,103333,285937,0,0,4003,584627,3129043,2020565761,3912817,543364860781,18191,0,54323,5347,19583,242844689,0,2113,17191,6306401,6073,17209,178131991,92387047,6131,143831,3511,11907151,65447,4909,77491,24725579,66198449,10861,5167,33905258539,952487,0,46558843,88160507,0,2539,6955643,9966539401801,234907,12103246583,47317,12377,27271,15139,0,94524701,9072467,61151,26591,59887651987,2454113,28687,92593428294077,0,6047,2238483277,0,0,49524919,64442899,5153,2410228463,3001]),
  (276,2236105726815261281036716043420142316645291,1677,1678,[9661,13147,4079,2148354427,2673074634499,39781519,4073,81233,55214909,3637,26085554901037,192911153,6211,0,343237,0,4129,10627,258921563,56711,273131,190649,2087,0,0,553811,0,5333,344609118743,20593,7044077,7698277,131071,4211,5113798957,5209,178853,14057,7335775507,3624601,6053,1001939023,280717,53959,17055973307,2521,339679,5417,7001,12323,0,2247143,9525157571,613817,18919,405493819,11519,39209,10739,5084242658389507,5501,5791,6827,0,2287,2293,9013,28102799831,76213,8077536751,19301,0,2711,8163828373,38404669,103735286771,12398716241,2311,4621,255713,0,3853,346561,2579,16184719,153529,11562442194701,2609,1696883,6803,906566197463,159113,14489,0,10441583393,105899,0,4142497,9311,0,22697,0,636043,851040473,6229,191227,3191,17333,1031309,1506877,1660434479689,564889049,2510249263,0,2297051,6334709,433883,6029,4036159051159,88663,109145677,0,65371,1703063,2447153,8209,189270863,86579,54871543,13607604683,760237,0,14349443,172097,19763,161683,460437919,164057,27346513,181457,12197369,3119,9601,103079,4421,1188973,7949,84127,15139,4297,4933,101273,702539,64260672353903,7362233,237824939861,745357,2258095897,269419,10646024527,14169003063619,3911,131817766319,15817,4967,8167,218461,2699,2259853,143640108251,5762953771,26520397,7841,0,57601,5669,72073,35897,5099,5521,8694947,7639,10100089,4201,37094501,601001399,23063,219931,225241,0,2207,2237]),
  (277,16345309013680035746100687594623885577030811,1691,1692,[86114143,24197,3089,14939,199337,26917573,366773418901921,91183768061,540833219,28593857,31230079,22819037,3514184777,2447,2391695096953,66875863,55663,764876916783850051,0,0,93187,1026317209,1344947,21317,66046822759,29303,0,0,191281,3109,1423381,32899759,2221,9739,2423,14120713,488529229,725928349,0,312617,8627,3919,147011,52889,2003,5737559,87629,0,0,0,66874439,2087,29222237789,6529,0,725113,1651649117,0,1525927803028429,5431,25182029,134489,0,12242881799,5343493,569093599,29491739803,17291,0,16111,85661,0,11821,4507,0,35069,6091,255253,1564487,14442248141,184753,1365224543,5417,41296361,44531,34651,7529,6073,0,7331,1788767,0,985937,608087,47287,3069924773659,11761853,14341,2437,0,15516443,36762043,67723,2410519,8609,4461577607,32828209,0,0,121697,2671,1351111,3150896279,164623,4352849,3823,3257,3433,2557,34603,2393,99901,9926801,246447612419,28119758233967,14563,111910481,29699063,2469233573533,9839,0,102010397,0,80781557821,14776423,276300701,2226293,2640721,75617,261142597,8867,25541,2251,2803,1171081333,2273,2011363,7241009,3373,0,4794177823,4431811,48281,2647,13339,432661,4281839,339948617431,11113,2939,0,37507,15131,4595772827,4448913031,692032932241433,5279]),
  (278,34868500256167356115193072387816456900110247,1698,1699,[7213,0,4234907,33341992421,0,84349,63527,422393,1566353,6791,129037,102104299904773,3919,610541,656407,5839,26113,8928511,72963697,0,0,2435051,324550333013,166353818237,2633,179527,306253,52103,24481,2477388973,0,5417,11197,739241,0,157736477,49787623,14891,21945757583,2129,0,147551,92951,2152303,171851,5399,302841797,6886757,49139,7156344859,0,10061,6607,2339,376631,190387,513749,174991,131233061,156901,268881949001,0,0,3863,11016277,1859311,3943,89508875021,123289,8111,141671833,16703,3677,11467,0,0,39181423,8537,100829083,0,29919883676299,458734767053,10771,11059,9427387,2267,292508633,88631386537,0,6238938193,28111,523309693,0,4648577191,5410417,1073651,0,1231426321,0,11299,6414071,224936981,340583,12775065731,0,13477,225079,134681,8461,0,4759,109220803,2617,435349,333491,4139,3347,42719835589,675519720233,111695669,145453687,736121,5235649,33802674839,3839839,0,2089,16246739,0,14751301,2837,2754631871,13751,2155327,0,17299,16865777,383381536529,2647,15155269,1606499,873617,10902223,7793,7405461263,4507,69202329311,3068903,82792081,2411,1717571423,2953,8219,3191,159553272871,11833,17986344966763,11875029572333,303714263,0,0,2452259,7596343877,47351,0,815669,3257,34519,184014024982451,716741,482861]),
  (279,39321627672447483305416040069579598379579,1636,1637,[10186991,8737,0,251143,1732610186327,3517,0,1478999,0,4933,8597,169653978937,37951,0,0,313465872763,936226657,304357879967,8130703567229,186455363,252037649,112103,1385561,302579,2521,2507627,2453795186653957,0,86501,0,50923,577931,3977893,9127,271217,53541823807,235091,12541,5531,15299,2288821,371971,663309301,11337372283,18229,8015737,8522233,5643623759,276875119643,15277,45827,619494650227,12953,0,0,3529,711181,10455721,0,43049,0,3041,206047,0,223493,3430541,0,2309,7621,689201,0,66293,185323,540121,66601,52498241203,5171,5437,0,10259,387631,3037,136769,72719,5741,273613,443363,992051,56355223,0,161731771,1867958511421,6722603,33191,15928138823,432797,13567,91101541607,507907,30577,364212047,1024442743,20681,8727815205353,109749484196701,4969,3554971632391637,373669,788542457,5791,50014667,1955025223,8478907,746326481,4363,2083,213229,6763,5659,15582683867,61629149,2446622141,0,372071543,27953,2357,106297,7933,17851,61880607287,16633,49459,438439,373207,2383,17489,0,40703286880889,0,467353,24551,8647,4423,5779,2351,71663,61589183,55889,3350983,30347,952809997,1126319,52071499,117269,314243,160285603,7829,18798349,13240651,35993,450944339,4463,58960399,2531,5647,51329,5628841469,0,4583,2539,4643,1483597,4801,26693,5241517,3779,49154891189,683477,5087,956111617,271969,1374041,482641,47841168827,38749,4159,0,2075189,212057,2471369041,0,44987,3823,0,415447]),
  (280,33605034158176104758909467448415311978803,1634,1635,[1370000066471,178753378537,12037,22783,5233,10429,67182953,31357,2700067,2389242652603,104009,100459,5783,2447,2777,116279,23297,6991,3391,2711,57271,0,9227,6270481843,6133,20897,541282429,50307223,689986951,2377,0,332951,0,36583,1715290769567,38549777491,0,23627,1915667753,0,3727,22085946367,79379,0,7419565583,145703,1702639,8647,59663,12438079,0,0,262237483,0,0,130062157741,26183,49299613788391,48079,33911,0,78929,786333169,300239,18199,14923327,936337483,0,632925457,75066773,1862347,4049,0,389111,537769,7435531,0,1015364759,324877646609,19463,348788821,207371,27109,200678555797537,44501,4153,350899,3433,3541,4423,3180804551,14083,3559,4307377,22894043,7907,4665039949,741383047,300925259,2389,49637663,2522665927,1043332753,820001449151,43661,3449,79043,52103,197737181,2118753899,2017,11863,215827,6110977,2861,53507,6110567,40308923,307481,1417583,1327189603,3187,17551,2727037,156371,276389,12499694807,360901,1204626751,32191,0,3371,39293,0,35251,24164797,0,70183,129011,15564221473,66523,7484849699,0,4673,0,12941,2548822805819,0,4099,595004418397,8440667,39503,63131839,626113,30091,988483,29437,27367,41597,0,13441,86413,7720717,2663,4995187,70589,0,705821,961841,69757491893,2633,374137,140634215741,1225577,327614411,438953,4919,85650437634301])
]
set_option maxHeartbeats 1000000 in
private def gaps_5 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (281,6303105228174514718033316043380411098899511,1686,1687,[709913,0,160228361,1625263,602977,0,59364079,9173,3592861,3557,0,20431,0,104161,5659,3041,380383,35928707,108769,104130853,14957,616673,331511,744676893073,1157251,0,53279,5937271,0,195973,495954439,24907,21121417,8677,40499,7639322413,212608283,0,2560213,3191,0,258707,303866365151,4111,0,21491,134482421,19009,3760658597,2027,5419,38461,2903,675496142023,1234039,8089,37683599,578542999,0,3467,245527,2137,98729,0,4703,398693593,18187623341,15173,12049,29238112229129,11409847067,18959,84653,0,1662191,4243,3343,1798813,2743943,5575601,29063,5827,25320989,27075396479,0,2659,26559317,0,122510809,2063,2053,59663,3793,7507,6860834693,311640079,432783389,32330593,3733,3170107,2999,19796141,63521,3109,40646591,2381,17293,0,12940813,20101,666117865219,25969,2531,10646543,562181,2221,560405317,2532824839,2503,0,22447,12589,0,2539,4093,4273,2459,9787,28604963,17837,35353,33340789,6619,127649,25343,36784846169,3567259,0,62927,111005674543,2520521287,265739,4013,892471,875183129,40849,0,67477,9933271,12242254877,0,68972986793,0,0,2377,0,10712480067271,1037273,577098551,43229191,13327,6195547,77659,6083083,1155097089187,312990709,7057,2411,13633,742075549,6097057,0,233231,7481,3919,10163,3491,3527,6133,23497,419598521,0,2713,1827367,2267,32987,424661,2311,585289,1518311]),
  (282,24687709534723458649649405033994275580281,1628,1629,[678829,3221,7002524369,2099,0,2212547,7483813,8737,46679,5995817,46099489309229,206021,6247,457319,1533476213,11584277,10499,647215391,100267,6883,0,377907221,4483,0,504853,8396807,0,12647,57540451,162119,74827,4133,6456337633,4241,5179,13417,5829121,4799,24247,19717,16354913,15349,73859,1521589,48299,4831,0,7109,4408427,1232245103,24361680113,139121,757035589,0,117959,149570803,21713,271807,59585641,0,377521,26253943,14957,9173,53517949,2633,5573,2791,224209,19574379413,223621,2089,0,113752817,2328479,182279,3109,0,60763,2309,25759,7433,894343,50383369,2357,4072841,0,6373,15439,1570889,1195937,138863,10733,301949,13103,2917,14939,0,8101,3913369,2677,3079,2833213004053,0,237971,8839,997739,125693,268528681,177127,91507529,247691,0,4154779,15713141,19081,54752861,2423,25703,2039,192343,9161,4903,102001,3037,0,54206767,2671,59153351,0,157851213521,0,64871,0,275522399,46224753529,102733441,94153489,21059,1992891202273,5999629,0,146719,278511619,0,6776491,4703,3423354761,4583,2861,322878329,207589,91673,3701,33581,443761,48412751,176989,0,10531,107303724251,42181]),
  (283,27844615746143589807917833165647833080361707,1696,1697,[0,3581,50221,106019,127781,8741,4423,32621,2767,0,0,72977287,69779,4363,11677,0,12291931937,4933,0,760783,826099793,24710177,20101,0,509588503,87701,6659,2243,6593286017,4997401,13657660831,0,0,358297,4679157183523,2551,25349,21841133,12553,6492611,22283,3433,2131,7307,58013,118163,2441,73379,3701,7369,0,11438213,101353300039,18688421,45491,1441729,0,1133666519,28135847,4476863,333206467271,0,5849,4867903,37607,2153,51893008763,4349,8689,7756057,678891919,14401,1041343,0,509062133,0,78841577,11933,5823821,0,5261,1120153,35803,55619,49477,20210039,13681,8747,29453,2287,1117433,0,15139,6502361651,0,90523,41351599907,17892977,0,3457,186793,148885799,434363,0,9744641,529129,3517,8937811,0,14593,0,0,73583,0,5951313889,3209,36629,242534861,0,9786911,36263,1498439,3041,0,183495563527,2239,33893,56479,4660720607,170497,20325191,8317,3529,67157513,69911,0,0,1949471,51188729,2579,17441515043923,0,125303,18359417,5573,17093,243198587,36098467,2320606151,46447,108019680493,2927,74159,8719,47791,3836415962441,0,2707,4898741,7639,294803,0,8347837068133,0,3187,18863477,169859,0,22621,0,0,36131,1872633463,436184171,40343,0,1401015444623,3767,17489,2917,2237,3770083,4495541,31081,1190203369,8831,0,30137,3391,0,14009,886973,144196872247,223508839,231043693,340409,0,263541133,53653,17830793,53754479,3061,866051,0,75377,0,14479,7309,1496129]),
  (284,18032123632552249139007387044877876430003499,1693,1694,[1986899,3006405361,4475959,3661817567,26177,12377,14627407124781137,91868083,2843,947431,0,9993725203471,5895403,248550435677,40543,219044731,12553,183763,117751,3967,1298797,0,80565409577,1254577,434561,3277113253,11083,6679,198833,0,0,3853,2927,0,0,938702987179,239682259,0,9290743274713,40583,13217,4355424221,14985793,29327,12161,0,1396108321,5614280914678991,2089,13131030581,246343,120427,3851,25307,0,427169,12823,10333,750401,133321,1030247,72869,94309,0,1348493,12967,9437,20117,0,124924759,288907,147689,2053,5527,16943,5741,696853,2017,4441,10609613123,691820486191,2706923,4024332509,138294088379,475831,0,0,7168019775199,19961,98301861481,145968653,565039,143791,29692843,5501,6151,187907,733278754283,284509,22391,411827749,12349195283,10091,33370471,9643,0,2753,182607031,364303,0,5153,8387,1123120373,58789,4271,53503,107903,7595873,2398142083,0,128564467,0,143821,4139,47413609,6301,42131,1117481,13986748687,46649,31657,2615515913,3157600081,3253,12671,1137007,4786975813,276019,4051,487513633,6091,3137,47717129,2447,33577,29639437,3331,3929,5530338427,0,4229,139493339,3812843,45343,1183840583,19163,2131,24294857,5791,19374093971,4460653,5659,759970770583,3121,43319,0,5900827,267719,6751081,3534757,75211,145971472399,18572963533,2467,6247,4919,108468427,0,59971,11369,17203,517481,2269923203,162653233,31177,392531,19433,0,188268581,0,10391082259,20509,7321,29231,20327,27283,43946741]),
  (285,207969416335951167080102826337901740844333777,1710,1711,[3385782899,88663983689,124021,820049143,510017699,0,1798639,2050813,3877,0,8150321,14813,188273,54544829,107867,142453,0,7100471267,0,7823,635729,0,174466763287,119891,92467,12180221,0,843511601,34033,83273,2633,4933,60970377595319,0,17321,2671,22637,57128589841,258113,3251,12253,5213183,0,14503,27527,5197,1159787,54134347,1056311040270383,5849,12024949,206221,1208234893,156797,13810999,14251,2417,144259,9461,2749,0,9555379,19452814146791,656273,0,3307,2833,76060969,112069,209900780267,1042121,3079,35617,54151,22448411,12323483,5591,16073,12107,1229441494531,47576569,2429509,1204497479046013,0,47782771,78577,0,5194601,0,2707,1489651383989,23627,247241,11839,9059,34871,210822865861,341258431,2148437,0,0,0,0,38406499,24029,90931,1623167713,125737,0,78787,4517,0,20857,343418930689,6791,127746349,345244831,18341,2207,0,4606991,44729,0,27791,107603,151603,338251,54034693,136563403,51859,799151,208073,0,494147,344843,539677,427152129197,0,8783,68791,7751543,15101,187189,22039,0,6444601,3343,5531,0,4831,18461,74707,0,182166560897,19959739,4673,136449832217,0,179999,25121,4973,5983801,521675479309,2243,0,11279,0,19541,3709,31265107,93559,9241]),
  (286,86978246948928184579443689514332920133964545497,1771,1772,[10001461,300799,43838131,138433,17519,2371,121189,13217297081,208406659387,0,26959,7561,61609,4441,0,1500038207,113524153,549359509,352563439469,135092615849,21756193,16430926583,417523,14275483963627,43098947,197093411,3343,14746600937,5890321,0,4099,3323,10061,263009,1212199,0,0,1243337,5485313,0,41039,6203,1623568847,769487,2350697,5955517,0,10789,73699,2801,0,9481907387,482437,486641,5591,48746561,6833,0,6653,2753,40486343,121967,0,5903,2659,10009,10301,126079,15247785541,0,80021,190093,1620823,2414081,3041,0,0,110088449,50993,7951,87296853793,0,3371,19612609,23497,15263,14697349,0,4241,0,27851,2300407369254167,7349,3819709,5939,3169721,5023199,13043,2273,168731,1079785783,2017,13159,73910234663,44569905803,1892123627,19073,31087842607,5867,16193,1015081,180951952429,698073137617,12907,20411,163147,11633,682097813,275576397973,61234564163,62549,807427,140201417,3108411923,0,5953,22528543,2137687,7121489,50857,22947294163,2423,0,4937,0,0,0,2230280623,51043,19717543,310301063,40948931033641,0,14869,4663,0,56821,289721,177577007110427,215518066531,0,2207,3181,536773,3163,1006935493,3547,2467,0,0,2705851,193355171,7523,141397,47659,6133])
]
set_option maxHeartbeats 1000000 in
private def gaps_6 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (287,5080748552307802136745348843993289136928438833,1742,1743,[0,0,0,0,75520180247,0,0,27803,2791,24697,32693,5848980383,117074621,3874531,191736463,8171,275813,25887727,15227,25667,12833539,8150473819,94379107,23131,0,11240387999,100672093,9403,60223,3916802501,33637,0,49180420109,21521,11807,16763,2514271082159,142547,16556513,151306957,2273,0,80173,5573,0,120929,10853576126259649,953782714919,5717,4093,0,964889,13879,66809,1286587,2053,2857,9413,461379216329,3671045775246697,34687,207609286351,2861,299969388343,0,658111,1271047,9479,158941,32909,6073,5081,588493,6823,591193,7420822663,4477735099751,3547,4729,0,78234203,18059,3671,593183,453193458479,353099,543131,105589024417,5651,3408917,0,988257371,0,1892713,4259995391,3253,7276119751,2657,7121,0,4211,10448032611571,7901,289492158359,216967,958159,5608515184687399,239779,8563,1501363,316861,2207,3847,0,178042251631,423653022917,6346973,6619867,8369,0,692269,5279,928927,0,21479422121,0,13099,2707,2983073969,0,4027,6353,0,21467,637124197,0,265538891,0,0,0,74411,1169449,151972058332021,10687,47252083,26917144120837,0,11173,2593,770981,412637,5386561,20671139,0,37230553,0,4079,10950127,4554029,326785995763,7095118333,1135663,26357,31602079,305302831,211243679,15073711,3923]),
  (288,9586891455322808134998568581685737155682643,1689,1690,[0,0,16889,13463,88954888489,3085601,0,0,533963,306139,234187,20071,97259,296071,4241,0,10099363,23339,1323941,9551,0,15901,14081,865957,2113,83026003,121929413,37900195379,16007,139871,3923,454183,3221,234892350229,15139,4678833253,3950656363,248490778507,100196483,44579,380628712613,12821,881958673,11773619579,22189,0,2845646437,265549303,3389,0,305471,5303323,0,161274331,10787365087,0,18011479,0,639353529161,76421,196879,7621,10559,0,0,43669937,45184089877,17954131163,6151,0,54949,0,3089,0,238512577,104849,224662974827,54727103,18131857,293107,89839,29173,0,2411,0,153930337907243,5791,15928967,3187,125508211,378569,292597609,71754313,2880331,37085353,0,3180271,0,24338863693,71971,688453,2221,0,0,796849,174829069,8431,5983583867,0,0,8307683,512591,215810653,20897,2837,4694161,0,182933,6967,23977433,0,130573007,454141,101709403,76039,763447,4663,16417,10531,3581,0,53149,3571,2561402922139,46679,7616839,2851,594899,66347,11370703,177323,67477,225613,176962139,5773376093,2111,2143,5879,5869,0,9239,32933,2011]),
  (289,4131002074353108734377020038047179756955408801,1739,1740,[252076973,3833,653136907,0,23714021,64662827,4211,0,72067459,4003185587,6151,260467,13906397,5995110838559,510827,3167014927,275573,0,0,17239,1300257231167,16009817486516729,2650381,762039893,14731,18413,318362069210257,85061,161167,72575297793101,0,2309,6709,0,3805367,3911523881,6863,36131,7411,25087,0,135688933,3809077,29221,4691,89809,142097,3307,0,3169,16024412153,4337,4993,6791,26953,0,4791866077,2513156803,24107,72775117,5197,0,9859,0,155778353,0,8376601433,2797,12613,24091,23813,367350587,6503907887,24473,221987,0,64997,468704447,9013,23879,45345813907,48429977,0,0,359063,4817,3418753187,15349,140639,12583,14821,109473159001,32526106819,4243,12269423993863,9056529199,4567,5801483,18864802969,4985489,12553,13751,62087334878761,0,2446513,129959,148763,31123,3137,21267767993,1048213,26153,11083512703,0,349423,5623,7621,30293,0,158863,62716631,0,30058219,0,7938803,2269,63241,101777209,0,0,667417,160969,0,6229,0,5109221083,334717,0,434111,41357,57373,0,11447,4789409,463537,1345153,1530827,5068465788343,542911,66889,21851,0,170369,24103,136245427,0,2648189,0,2003,3240161,10399021,0,8093,35985689,364213348673,0,13497937487,49279,3893725247,4563737,14593,41113,9631,206519,521299,35965439602021,36648421,197061293621,0,0,2820197,656407,2814334273,1092501383,4903,59863,67433,3770479,61480763,56813,32542733144953474975057811,5189,11839,0,8363,0,47981,56473]),
  (290,849300318873287945326282484351563205501020852451,1799,1800,[573967,99278095999,530851,2963,20794157,31333,0,11445209,656671,2111,13001,4703,0,915907639,12539,20021,11627240459,2200771,8093,569083,294659,2689,345853,17354371,0,217661,0,946111,30707,0,0,51419,88860851,48817,3821,4261,1027493,0,565207,0,486188707,423641291,2371,134287,2663,3109,359671097,1776149,0,4013,16633,1266077,2618767,4185394013,4742407,0,2693,77163859,2273,115603,82799,13394096953,5515217,215921,4091,17489,11497,0,716791241,13921,12893,10126223,113947,4003,10973,5441453,0,1277197,477991,29209,993137,108565374271,19181,2798359,12589,23957,27211,0,666857,0,2003,87523,1388183647,3623,2917,10009,2557,1903865820743,134257741,3469,5591,12407117,2801,0,8677,5981,2943713,0,7127,97289651,1577297,6581,437794448041,6089,3090827,522479,17077,0,8443,4889,93480649,2488709,2791,7027,1469977,16981,5477,0,5923,104651,50069,377557,2347,10007,1389371,141283,404017,6113,280897,0,5381,45169819,0,9550724003,72673,66791,11467,5323,11093,0,26622437,30036997,0,364543,0,1372771,49451,74602147,0,14713,58224763,111227,0,8641,3853741,0,5689,360989,6599]),
  (291,67543210670000000000000000000035408275707171,1705,1706,[4861,53593,7477,2608583,3323,18149,361877,170625383,2153,3701,0,0,2753,0,532655909,4937,4093,23773,2333,2251,21061,77339840269,34607,27367,910751,342975329,189509,98011,280321,3731653973,7529,2591,697079,0,290971,14939,7823,16457899,37493,12437,0,0,2473,3361,3058361,3881,8011,2012717701,1376131,4505368691,466101760633,0,5252818619,7876587001,620896183,1035571,7433,0,0,12054197809,235439,73331221,2407333,17417,0,149417,48973,0,7574721079,9103,109751,0,3319,3137,3880422196288753,9745847777,0,0,0,0,8069,70627,40009159,775603,8219,0,5857,450473,89909323523,0,5728913,2383,15980162789,270407897,4325459812697,71953939,15170083,33479371,7418501,402356351,481283950472713,0,4980088159,16603,1019663,10364941,93584957,136691,33457,20297,4021,2207,12037,19891,15985159,296741,1085389,2801,354971143,2411,3331,3167,54449,41387,126178873,23170290732691,2134927,228611239,879404069,312743,0,1301669,62327,259581809,0,5189,454231,122039,58843991,0,3019,5569,2017,247218955547,43261,11549189233,0,0,34253,1487423384743,0,59078254663,10863239,0,0,10012372907,7296181,24623,13435547,83443,10200403,111211,15579661,23011,10695173,0,117163,21521,0,187089361,2243,11288567,0,361421,296527533791,8748893,0,14157097,5653,479041,9539,2749,386339,2201565659,44087,28349,792442841,4463,6163,0,336041,185547477967,16927,6883,61631,942433,104323090507,9851,63773,0,2347,5233,30631,14633,117993749777,5498981,2111,17702957,191033,15870287,35437,2521,0,28573,8731,26966279,46229,3527,6056989]),
  (292,7031007008044129049007743326046920813201883089,1753,1754,[18257,2407687,0,3391,0,275762989,4483,6607,6869,0,226561343,1910827,4271,0,11953,1667341927,57943,29585323,2861,3203,192666217,1391735731327,0,85669907,32734563761,17957,4113061,5696693,0,5639,9859,15974759,0,0,19127634938107,6547,6651011411251,4567,672379,14019791347,9109,11404201,2371,421973,65777,4741057301,550577,140587,24979,4359983,57549073,406591,18443,234323161619,33769842114299,280103,8699,4651,38303,3947,18019904933,2383,0,4771504229,580553,9283,0,14153,173811551,2561231459,12119,19449821,55955656456081,228647,120668568653,0,1701871123,2658797,5939,7823,2131,3479453449,411967,74891,2153,4643,904429871,209755529,11579,0,16487819,20051,9908531,18076327,5077,130841,583171,806233,26824319,223303,102214751,207997,6719,0,271409,187663830829,1867093733957,7634391241,7346837,6079,197469023,5051,0,6667685417,113754359,0,2857,46445317,35027,367957,9187,350623561,1870429309921,14011,9721,13831,58709169551,0,4217,54377,1336799,16231,3972363188663,338573,0,88093,2813519,116897149,288077,5233,0,0,303677629,2657,27961,557449,4481989,635249,47653,15349,5814323443,0,7057,0,57195869,7457,8442997,1574123,1632457,22109,7880681191,3343,77323,121013,90031,59951,0,4219,32000203591,272377207,223291,28151,1523603,6589981,38699,6871,75787289,0,8208251,0,907009151,25171,3330988711,1908013,3001,5149891,71789,2803,571679,835909,0,48887408789,1211659,27127,326061016387,0,64439,3533,11353,5749,22332802733,293010973,107171,0,5957249,3671,61885441457569,824227,3449,1274293,15289,85643,124739,83437,153259,4733,1329949,301949,95453173,51510913])
]
set_option maxHeartbeats 1000000 in
private def gaps_7 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (293,263619970464870853137044026323047878778740673,1714,1715,[1212241,0,2477,3318319,5009,8957629,181631267,4999,0,1383799,186743,0,3457,15149,2140231411,0,0,29389183,6563,7993,24767,369959,20341,197887,12405997927,6691,0,104798167777,4709965247047,0,16746133,1080802199,12551442773,1815259,8636627,6439033,30803,76943,106675883,0,567974501,0,2687,1420470932219,2391388538953009,2963,1907333,8123,8453741,11329,2562737,0,2995823,1546903,1493677,765137,1560035509,139247419,0,17970221,9091,2199143,6323,4127,864629,70451157289739,4723,167946011,748597,0,12983,82787,0,13299707,47681479,2027,119557,0,25608101,5862973,633473,5021,97151,57149,570887,22972693,12893,0,14783,376927,0,206242151,3559,101222543,28627,30133,5555677,71993,3061,0,71711,0,28729,2617,24843743,186959,1163977,41669,0,1881954838061,2131,18215003,25476677,62597,334993,0,14009,858699693641,734941,260609,3655550299,143509,1109352195451,4597,2969,114473,0,2591,12853,940813,13380659,19819,1977512683,3742861,206526997,432073,231901404199,32099,2657843,4523,245892358609,4368782986324433,6689,339763393,3677,26041,3607607,349423,81527,1074923,41348977,45767,70481,1538203,2633,36992281,325777,17401,0,0,35099,18982018593761,10253,2579,44012291,2711,180007,2064899,2616659,5843,807202367]),
  (294,3131055535361010126621226066046075903836032319,1732,1733,[4463,623431,26021,2459,71261,68607523,2317519,61981,497101891163,467153737,22534157,39371,71916991,1909421,0,7109339,0,39659,460841500709,4937,25339,0,5659,253601,0,1778849291835211,569623,187237,137437,600203,770630039223817973,7331,17657,3257,8707,680341,10271,24559663,16619,34705159,0,1130471,10711,81929,12109,94961,2099,22653889,2237,4027,2815469,1693187,6439003,63616207,1503731,3529,1800811,53593,41281,2753,114827,42349,2079013,7695973,1155923,1605268603,172561,13487,381019,2727301,19403,2069,1482617,19441,3187,25931,2351,12503,0,20947,6563,40114931,54609283,4716553,2056577,2749,18119,596623,19489,1452134309,78487,3767,1949809,53831,8387,1913003,209090577601,1243511,0,1203773663,4567,7211,64243717303,0,25942283,1045903,5879,4717049,9199,13441,5101,832296379631441980243,76597,0,5128219,51871,9324314339,26834340107,2333,2089,328837,1391970109,4061027,10909,2699,10891763,1485889703,0,16487591,35511559,18743,22193,1495379341,8364977,43134485763283,26573,1387328381,0,9149759,0,1839734423,0,0,16858949,542131,4996687,16111,0,2357,209383594657,3313,3259,0,13367,0,23664247,10211,3181,41161,0,0,7879051,0,2269,165369227599,6481,57373,0,4349,0,2441,6483889,683783,1354443203,1224299,171803,9601,357389,0,8498722896397,2293,117727,6007080217,1093927,85429,3654529,33736444849,1520842146079,70663,203821,0,7963696375307209,2439527,10457029291,5581,25476419,834863137,34217,70381,4339,0,777880854937,101969233,308437,0,0,2693,22039,17449,0,34283,23581,2035151,2837]),
  (295,5371445709319044737262133841891435189246423893,1744,1745,[521517979,3719,603881,2741,0,3279800591,0,16033,12859207,10247,57643393,28084601,154183,189196392289,167017,0,6029,158341,4232597,8513,12300763,872396011,4447,34510109,64580011,15427,377353,1676357869,2027,0,2087,2539,7853,5101,372413,11071,10597,19638669451,148303,0,1185889,521061379,144188290217,55492741,9901,5419,305457629,1573921,8287,0,440970331259,5717,10837,564407,85429,6614327,26717,54907,295357,147341,15749,16901,4519,9617623,8999,0,789221,0,406769861,739204651,410039771,16492747,4973,2593,2903,3067,2141,0,23081,138241,939931,121151,2111,4583,1058878871,0,422557,108697621,2909,9931,129361,4792031,14476357307,11842057,2837,0,0,16981,3547,18608546431,27067,10333,9885443,25801,6418497573349,0,96097,81083,4259,4855007,0,216617923,3677,0,16603,87623147,0,3391,21739,13633,939169793,169177,1808652087791,121687,188166853703,125183,2153,0,1393314649,1631447,3142870613503,73571,3989,4357,180001,0,157159949,2371,987473,257863,0,0,51449,167537,461609,660391,11308889,73877,166799,207593,0,9403,10093,1406174617,7844651,649619,1768712723,190591,2522735167,2808017,7079,11712937,0,26832395753,33837283,8069,38609,2591,562427,0,10270991,75563941,6949507931,512503,1104491,27594703,524649163,0,1826048776193,13291,1022403883,1070527]),
  (296,57138158224249049235760326044127120423201701,1702,1703,[3863839823,6577,0,6819121,1483073,3691,5059,2617,25463,1010881,11936957102129,97429,0,15907,4603,75541,0,4871,137907443,1309831,13610699,1441289,43633091,22271,140171,62819,4243,13417,1331443,9516541,17099,407789,2557,1393933,0,10477,6317,6143,549421,4973,646823,20393,4563703,22726159,42689,73063,0,15874637,406866136889,12179440598123,8430391,8467,2729,0,984001979,2689,40787,11057,8369,0,22031,12497,2011,0,31657,816589,4235773,49681,2731,2267,173909,26347,253607,6705300197,0,35537,41764759,2001487,0,0,9431,82549,21180494141,16223,68765759,22561313,3169,49795429,412567027,1329847,2251,6661363417,106203059,7211,138841,20929361,2473,1389010019,0,1020746687,3391,29017,7460423,10426379,46201418231,698491,48563,76003,54401,191911,6899,2767,27431,6841,7984035832061,362791777,34468859,3571,2221,2085607,103451,15889,0,34679,38783,18457,0,58093285981,52082683,10343,19087,15427,403861,20249,21169,0,0,3907,4126034219,2213,22093,0,14220423793,11838272647,8059,1441679,0,2141,0,44779001,6971,0,28547,0,163409,1186278893,24943,320906280371,0,12277,2138593,175854946514329,24223200271,30727,30105071,0,2711,0,1573543,0,3019,272755999,12466471,4031497,71268683,515559713,418273,2382173,32114653,23801,364393,117977,2083,22721,2003,47124248909,112979,280303,0,165083,129553,4740971,38873,3810409,1140563,92489,3400824838129,18353,6481,37257156641,36432197,195479,8447,12967,1050901,2927,15761,2633,0,2159639,0,0,399557203,3008567,1790729117,25228078904827,1399943,45361]),
  (297,6191547812503076044410640157459451246935624227,1749,1750,[4481,4397,163363,0,5285281,376127,468196273,0,13327183,21848527,1344151,2311,0,0,2719,6521,8599,4185094021,0,4231,4760409443,64013,26903,53623,77359,4799,8293,209767,7639,0,23633251,0,0,4889,3048545641,37485983,9403,66318127171,71261,9281,0,8747,53759,0,978283,119869,3617155417,27953,32008619,1837393,6701,17851,55287847,57163,289469,2880389,456806617,79609,122219,3583,2477,90987512573,505157,384581,0,18637,20533,51071,0,5273,0,433319,2851,7673,418672601,2741,6716257,244007581,175333,284388191,1797161,0,66636864373,2616659,14561,0,538966545089783,70181,0,61879,172035173,8857624837,15149,217937,108131,67189753,168013,1420151,2168879,126374429,4567,380629,1503659,2787619,10399,32833,6997,10682471,4019,0,4703,3307,202471,293814608207,2256689,2213,9029,4447,8392570379,1693605817691,0,15739,57925513,12953,5591,0,10881521071,6163,39181,0,52517,0,2129,71527,14831,4877,0,14535511,2819,22109,5659,6269,40493,22171,2158333,430819,2131,401671,11927,86627,6671424523,6311,385531,96760499089,3264193,307106587,7945219,0,206179,1256757067,10469311,155333,13037,3075147351767,14431,14415497,10937,37265191,121357,0,0,692917,70223,2713,326479523899]),
  (298,3131055535361010126621226066046365605774460357,1736,1737,[1046371,414433,9020887,17903,162293,0,67129,39891759143,92893,27211,0,5653,4549,4271,19709,392656237,71387,0,2423,2657,110437,6287,24799391,0,32237,30139,170473463,372067,22543,41611,183373,331183,26911123,1726694346860939,299029,302368262257,30937,515687,2393,0,5724809,206039,43825253,2466679531,14804981,14549,25747,467657,1636741,0,372241,69247,29873,187961881,4534477979,49277,8543,202001,42177649,98655031,1841951,0,348563,42863,0,1420253,57641,7761697,16557717151,1637747941,10639,6719,2317182047,87679,1734668567,33113,14692821683,5764290431,42257,81517,937351,1044729691,65539,10049849,35129,7993,85620527,624387991,707911,599513,1083613,7742521,0,0,0,19777,4324932805292809,900493465811,2511521,87708513143,0,890994384093991,2897,0,16433,17585069,56566567,2357,3661211,2267,5683,403339,11329,1718881,0,5323,11064313879,3121,228713,61176079,269441,25183,3019,834544951,0,42023,53939,392929,17098818382123,46535565577,53987,0,243336563543,3727,90401809,48049,0,15061,81764363,0,126143,8231,120749,104033,76579,3245587,0,20618863,3733,2543,109343491,159931,8406253,64152061,0,29338357,56049151,252847424437,2696666879,117172631,704681,3347,50256763,90059,7193,211469,90709,102746557,6883,8069,25013,2507017,73063,0,420779,137737,99508156673,38518873686329,25087,16477,3917,2073403,338431,17747,6481,11981,0,0,0,0,12509869,192037,37781,1982273,195493,2371,11352725869462823,0,7517,59929,13433977,0,72253,2531701,12541,312451,2017,330689,87223,3691])
]
set_option maxHeartbeats 1000000 in
private def gaps_8 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (299,791266884504211549534616316721499168310855967607,1791,1792,[209717,59207,214309,781111,9161,0,5821,4513933,145985029,185051039,2203,19841,2377,2741,0,0,0,0,89266741,0,4363,997333,624183089,0,14009,20939,5591,72271,2003,0,15923,69997,2079839,14771,0,15492889,920921,335653,60521,0,346349,534617,63148669,50216053,35951,2380031,892905947,5261,43783,173891,3045076583,35759,0,397027,16242535649,16703,0,3059138791,26393,0,19031,184831,814355999,0,0,2488893431,2591233,7079,74139763,2081,8803,814531,37611949,11801,238284679,0,10259,2437,994583,6269,3120937,228785833,930499,70039,263538799,196058783,100699,10067,5471,624623183,37181,2551,122260841,10180249,3187,188016757,545319239363,106627,17540441,1682948873,0,2591,89528639,2311,310596509921,6121471,5442443887,26286553,33301,246833,41086717421,4969,0,7817,5783,166789841,5881,17341,7135205041,39371,3323,1118659,5407,0,11320643438243,4957,5087,206243193547,1269757,699385717,0,172687,17291,42017,28351,2719,4690466785936194522601,0,69021839,56212341989,248569,28109,179099,8997259,111583695218069,1618091,29947,281609,6571,6726327169,4101259,385109,297233,9011,4583,4397,2459,74903,0,9629,0,16273,13121,0,0,1069775296901,82759,3616231,37783,11197,208049,72109,11351,3433,0,7197977,680917,128937456770921,5849,14910097,6454783801,0,28087,2161,2971,40177,0,5531,73177103,0,6453989,2389,23633]),
  (300,951941408020313518961351734932930315263943064553,1809,1810,[9746707,845691211,203330053249,0,3321403,7901,54151,0,76909131811,469787,0,0,3851,11494909,2929837831,841572779683,118815841,176210513,7399771,0,17807,10891,543664579,30674981,8219,0,53611,0,0,0,26516446889,13844189,9447787,190097,1215069222047,6132975127,417807637747,5099357,165568891289,0,203869,6101,14864431,102181,117034147,3967,595339,15649,122074932899,79533229,578865899167,50539,0,20749,0,6969445468663,284651,191141,0,58027,10692959,48869,7583,0,11896678427,101723,6351907909,3617,3919,15559373,7243,178242331741,1480757,6966257,99257,315037,115267213,3823,993856021,8307418597,0,0,31065133259,2853911,2293,0,71809,19681,22064473,255317107,155995969,2737127,0,161033,12372644699,40577,6803,4211,10429777,25247,225751,22859,3061,3631,3109,1047251333,2939,6361,4566203,2069,24749,2633,13513,0,31189,15121,0,236713,0,0,0,1315891,196775521,5230447,28643,0,45631,3301,0,10337,28309,871358687,89626915403,167013577,5033741,2339,84769295729719,583273,0,47688721,20946017,0,144967,1652351,656377,30118013,9613,18229,5484949,321109,20201,1686743,5717,0,3491,9811,80189363,2917,0,1012861,0,8951,1106069,40151,115877,0]),
  (301,6805203989759114948045836315196113348013218309,1751,1752,[26434999,0,531919,304847,1244756536207,4245851,3230207,0,22153,0,531977,2603483,5717,2310677,46993,68447,93407,88095659,53880271,203213,65832329,3877,31511,4969330118551,0,0,0,1861303,0,3631,16103,229072477,11126023,217199,13944673,48331033,926003700818179,235813,0,5387059052802127,2729,5849,1025153,15881,0,25847,535669,143569,3673,4138451,421284733957,0,201306552541,603965083,147832207,2447,0,23293,39373933,20030474279983,5639,869453869643,40927,0,78709340513,127703,157207,11093,9816551,9225017010619,0,371719,1283839,0,16737474824977,5039,25679,4036733,1109533,413330903,62057,81173,7572437,0,652837,186071,60271,0,0,702613,210670896437,1209035339,34499,23537,0,32503,0,6449,16151693,4409,3533,287117,17891,21885217,704783,18133,617479,256710941,310981997,106859,54907,5062133,753461,12906456487,8122903,37400471,189067,0,41887,8461,107357,861107131,5419,2843,1250141,44867,5471,8761,3181,2539,0,2687,1684327,2927,2071935763,9187,0,5386620599,1034488477207,458543,49633,687443,11917859819,814859,0,4164497,0,30863273092153,0,0,0,218083,0,3671,49411,5779,45641,160817,3388181,38461,267634319,311567,43271,4405189,25117,0,125303,774998491,53569,12011,8009,30363953,2656801267,390236981,116820491741,7069861,3950509]),
  (302,1064409938460957780066017723656332475608744048323,1815,1816,[1559573,0,0,4391,0,2423,205981,237067,2687,11136329,12119,87187,853211,2837,1185361321,22481,568913,274283,8539232419,104447513,53825339,424819321,8088371099,77687,51199,8713,140988461,2448343,12097,41261959,0,0,0,453239,4817,2137,84479444562551,0,0,2099,842857,7071739,226307,0,0,1084217,12037,22921,2589514163,579397633,2161,1063661,16361,2269,77983,2141,27936878341,1099892413,3527,8422173209,15166651,55091321,146786611,554209,0,69414823,2503,3847,327023,2293,252398659,2791,303628799,22123,2713,1908167,760997,26821,1198861,9749,31337,29303,3559,1105609,32359,4396439,0,2371,16427,4603,34039,18596621581,634523,14713,8167,20543,104671108651727,1116631,0,33767,49395737,0,1426716271,627709,2072101,37948349561,125113,1353977,71191,16561,173981,28297,1363069,2643671,13072093,351218953,5835257,2911151071,2719,2239,158236649,10909,252559,347821,32072403799,318473,4729,1552583,1077413,4691,84154061,315223,7253,80347,7573,504689354911711,116191,9767,350616683,4425679,33354091,27779,3373,2063,16997557,2591,122387,13259,0,845659,43063,34237909,3714731,6871,6264265681,1999819,46099,38249688991,990738647,62081,403483,6411962003,20593,5409483899,2473,311025119651,3360116941,1448039683,32143,174582584053,505447,16741,18831284317,65881,366133,0,6857,100613159]),
  (303,41168505012691148171371020409047063515512311557,1767,1768,[4292339,521179,0,0,22051793,79813,521357,0,15641473,30293,9421,21310027147,48023,23719727,3099936929,28605488213,3767,9283,113749,2029,3167,75148562903,140747541643,3917,3989,16927,875373013,140221,2909,30561833,827199658501,4211,2657,132887,3041,81001,2663,1154369346527,0,108529,54583,1479182629,0,862584769,8667137,0,377749,11351,188417,82487,21757,0,950423,237157,80849,3709631,824189,42719,227177,3080963,766794463,33053,138053,201667,1335977,0,160877,3217666683949,0,3527,2447,646897,123183457,23677,4513,12211,5333,4937,533255846419,11863,9783101,0,66889,76541,115059227,126042929,58169,18041,0,0,0,1006969,0,0,2063,4909,367309,0,38905081,3137,743767567,66251932951,9817,136403,368198683,0,2857,4583,27449249,5351,0,12893,60563953,162986431,452983,1430222246111,10459,2592263,2437,58073,11393,145549,11423,438047,0,437979142429,66173,5808474041,0,20873,124777,7823,546646993,270315139136347,2557,105687938297,174481,14447,8539,2053,316610881,0,4349,18234211,4889,20945891,40639,702613,22600951,95317,1537247,109789828877,0,0,3557,5230627,2671,37810561,35953926237863,45949,3261185033,13099,6043,10085329826843,16631,30703,0,1517819,0,627197402047,36166433,181903,0,1385693,685643743,144241,1029103,3347,0,28621,0,11633,734749747,39229,29033,903751,0,0,5477,2357,11213,308527,317411,5168249813,67741,3371,3659,3191,3499,119359,8987047,0,3632499487171,130111757,131209373,27893,0,85381,2755970059,19921387,3025999877]),
  (304,10294506012661108274371020409047046586957290423,1761,1762,[920879575817,11292096421,17109847,232070603,2053,73144162159,7079,102079309,3307,9702557,2221,2311,0,258617,284881,7727,38113,96757,808837,9601883,679487,1374407,4211,1190477,3027337,3940747,3495787993,13007,4283,2309,399647,25189,76486589,0,82007,6359,13327,2239,12569,11857067,2723845272649,29179,0,0,19661,0,24023,0,0,224530721,7078991,0,159857,6173,5707547,4228883,37663,7828595310049,2351,74789559050263,2467,6473,2179,9059,8971,32957,3163417,0,3749399,2687241287,21701,2729,68213,8297,0,2840104805609,17419,581597,0,221773,0,454417,0,13983037,11447,82657,0,2551,0,5209,34301,11213,155387,0,0,6869,234527,1874441,0,20504489183,195443,45526920841,0,403241,7732729,12781,40763,0,300499,250874741263759,0,164837,7523527703,43331,47743547,0,116389349,0,881731893577,64928632819207,225366319,10103,88394303,0,89203,342697,1916322752048681,197859479,4603,61291259,108377,7177,0,4507,86201,340753557527,0,3977396977243,20756159,47041926671,6948379,5393,25227405251,0,2543,1240718359,25457461,64948133,3136742827,8689,49481,138641,51335670739,11618231,2039,16183,0,40637243,484201,2170821061,45792751,11987,20431,681883,3203,15377,39877,8431,51059,0,272809,4766941,7589,7507,192173,981451,1480601,47657,4214503,11777,789115669,0,809034907,27481,0,10891,0,393491700097,555554441779,246889,8167,4721,2333,6824479,3221,346751,0,2087,0,25411,2617,71740321,10753,1000039,4273,18421158848761,60953,239933,718093,0,106911001,111191,853949,397633099,9721069,0,1010753,2753,17377,2741,10739,470167,65171])
]
set_option maxHeartbeats 1000000 in
private def gaps_9 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (305,281214014601067102014332209222048084955765767559,1785,1786,[0,1071630379,63532687,0,1698511,5779,2333,969719,27779,156593,0,0,154267237,260128139,32443,13417982047,711899,12809,5657,1609219,1477937117,86077,3479921,4461901,0,0,0,5279,27809,9719,119611,92507,3847,3854308631009,2399,377263,34267974863,3559,3209,87991741,0,0,6521,54373853,0,30091606258669,7759,16421,1170517367,2635141,166669,6553,36422430349,0,1880201,33531978901,52709,21493,4659223,23567,0,11197,8803,7963,37550581,0,532187,0,111217,1709881559,67789,58441,0,39769,10289,17383,149249,388771604659,375983,1895343411919,4165822567,2355799,0,1943067612119,161591,32003,1127762137,42829,0,0,18059,390223,3539,16560121271,13859,0,5021,0,4373,11119,0,29567,1855250827,3331,2143,0,7703,3719,9103,412249,14901668723341,0,5913221,2073166423,0,21503,2089,0,26399,5669,5843,10273,128796514453,4963443161,17433397,93493,0,109891,986369,109259123,4691,0,0,19073,2657,11437,1799804737597,213949,4722816229,149827,227299,6953173,0,2935399,12149923153,3137,10369,84961,586363,20602013,2417,313249,2726680301,2381,262349,0,7247,0,17903,279146761,6143,6085571,4774733,13815623,2589563,264893,20294873659,0,0,3463,0,117193,126913,0,2801,213982340983,674786153,2549,263951,5984803823,1057056913439,574949,0,2269,3963833,2618839,30672769,40483,45599,45893,454063,5851,4042102186218925163249,2887,7039,490499,3472457,3329,269041,18269,26641,622793,0,23333,75641,17635073,9973,75663503,20201,864959,15100609,0,0,2426908979777,23209,48669877043,181558011769]),
  (306,33844855911067878567335731446047145673961611937,1765,1766,[2251,29023,1319077,106334881999,96150023143,146862657113,2339866447,39239,62989,95861524337,6983,6469,8442029,3146833,0,3707035332659,0,102253,50356421,3138636899663,1761847,244351,0,192786031,0,649679879,55337,0,1848665101,2101843,7333,14083,13127,393727,17077,233423,0,2333,2731,146539,15817,22027509241,0,10607,428299,76099,201547,59447,2609092841,2753,7210591,14537735039,0,0,7937,9297767737,469250127811,677459,23447,2081,874987,13400468017,150379,42677,15134731,117303243247,60149,39749,28333713236669,9013,469229,14591,3531618737,3463,317783,4357,0,20411,6863,10253,3511,859847693,77713,7459,0,4801,0,2161,44457291885278284511,4384483,733871,0,43742969,0,0,0,0,385739,0,9587,2969,1036039,6163,3923867,0,0,0,1435504541,8293,0,10259,2423,59453,151477,2417,2252009,0,15083,1373563,1049537,2357,13009,24934753,0,193181,15237699299,3473251,7451,0,890437,139728431,470593,0,0,0,356154983,0,91127,6073,4703,6299,7583,4057060653887,2503,0,7582787,143022587,8741,3089,379343,728527,85447,1860821,660867667,2011,7243,231779,3171481,5209,12853,2089,3367687,70729,0,2071842167,0,1228613,0,0,3929,109835611,181497484957,158573,21433,0,2297,2683,9887,20879,350107,36460469,6899,42272147,4639,0,2846588621,1988015899,6907,1206377,102222023,89923,13337917,336491,7727,10289677,580459751,11549,15307,14563,1893162647,9467,3254748490561,296719,0,386185439,6018427,102945205789157,42667,22137319,13757,746454221]),
  (307,5654373145401696294710020757948338124940087811,1746,1747,[187931,12404011,17199181,0,8595409,9442847,1158685995947,8566357,4621,4059037,0,2129,0,12613,27919877,69911,0,8513,26711,7900125515833,2803,456529,5413,6469,2377,6121,9643,106487,77983,4928650429,780143863,11953,11311,11677,4126817,9061818569,2551,7717993,3911,18713,23063,48271,31019,6911,68743,182344979,6257,6841,29104027,246536659,247768979,49746139,95556437,0,66083,581760481,3467,2903,9376875049,4007,2749,30757,5514697,466651,1510703,1901489,4951649,7789,89627,27091,4570171,2029,5521,12487,0,2507003,7127,0,273043,2011,1492871,0,12738629,342197,0,1703809,1494738727,6791,12171713,1809673,106968546847,519427,7216051043,4457,8039,1307444232529,44963,0,20483,38575813,26591,19550581,25409931493,0,0,75079,2221,36787589173,6173,476087,407971,67103,2833,4951,8274952033,926407081,578839,5081,0,280009,34843,28723,367856899,2857,3538141097,49248449155091,0,2969,41612638049,11989565017,1186751,35671,75875542843,59333,0,11299,766807081,9665987,338162921,2293,23609,4523,16451,238841,146989,150503,4561,7411,49787,77003,486509,17107,0,5881,318899849,20963,55949,37337,2691803,11517617,2239,0,1298963,57122121289,9833,214363,39671129,0,551129,7227971,3361,0,0,5281,99292199,776035591,0,4211,932927,2231769104830171,0,540713,28513,0,738781,0,29506261,0,0,23417,0,851051,533757743,3851,26777]),
  (308,869192163488619189734202893008329725477336365733,1801,1802,[0,57557,134287,0,26717,518941139,2141,7727,14591,38231,28470042109,18701,3016927,92928930047,9479,9437,177134950192680923,6619,97729,13436024299,1648529,6871,297503,7639,0,5881,214882231,7087099,4937,17299,2207,0,11579831,61235567,8014477,2137,4273,7901,2621,5397521,3781657849,6091,3413,14067890383,3863,27795421,175319189,1522505911,0,13006291,0,0,7901909,1575811249,3709,7171135421,13911929,99439,5483,1705141,91771,3274153,506501,82703972699,15753937,425712071801,105239723,0,4253,338980861,3793,6205259227,5749,0,54333491,8963,0,10789,17704741,2930651,24168863,16594033,244451,7371869535403,72914820491,22846876783,22727,613523,3984967781,0,2221,196329779,3278837,161753,11903,0,4903,0,294809,2716669,46301,6311891,973523,3499,0,37601563,148374559,683087,18973,27127,26681503,265502663689,18798469,73052149,4357,8297,2539,0,3942545917,346561,157637,15302305409,0,40847,31247,9421,1812821,0,27077,2423,46112480839,1590541,1383139,2219806071619,75944279,2239,54667,0,224760001217,9652917247,33301,16493,5923,3386767,0,0,737119,13907,5851193,113627024419,0,47521,33767,5741,34819,2389,0,2083,6917,85751,126613,237531979649,5627009,0,2371,32465115077,11443,47701,235013,5231,54959,3847,5076793,25423,0,13913,657589,77613353,306941,5784497,114901,3437897,606587,32303,2713,10111,3371,5136629,0,64037,6947,9433,1087129,0,144349,725068621,3251694547,8901418313429,14143,21336283,25171]),
  (309,911039241053770189711596106207994380132047694921,1807,1808,[37818818711,3577643879,70183,2711,28759,3209,6367,1371079,55905290770717,0,0,4877,1233784243,0,472691,3823,54973,696052507,18583,10267,1091303251,51766381,4462753,334787,3813499,395543,989465219,0,0,15809,47777,63860471,139861,148461553,9643,0,88529843,2500755181,15383,20147,2543,86959,2731,0,13836671,18452383,0,2069,2887,71143,15187,3569089,59809,192043,87151,10313,2683,5088331,184870162903,47791,2143,54499,3767,0,35069,1188029,0,5501,794868023,30973054547,18451,2356935929,7643,240379,53161,11424467,4681517,1612309,7646315429,2729,224281410277231,1250801,2657,13103,90539269,6719,156772934281,110419,449413739,2502559,4050647,79537,157150139,106747,13536424905067,508091,116789,2221,138646811,0,393929,2939,0,0,2437,8387,0,5443,501780289011871,19176167,2389,3056969,0,13334491,144719,6007,0,0,0,0,3482939,0,0,9749358259,3449,72047,2017,74933,693146059,5189,10093,12231096517,19739,1240437157,41617621,113021,18089,2236183,52901,954600797,4275389,42466979593,87991,896733713,24375559071049,0,4567,0,25031,2459680650239,6653,0,16417,2027,15031,8807,13697,0,101789,0,2161,618521,0,1325263,14957,11821,873553,22259,2713,14969,3464554567859599,10259,530030093,0,9478358251,0,29423,2381,168697,0,3181,3079,9080186957,8837,9311,10723,385481,66169,12781,4423,10909,0,2833,672593,354197959,761297,2467,630279119,3907]),
  (310,66268797012789108271371020409047043863454281431,1769,1770,[127637,866461,1123189,5233,2212959571,1688161,22877,6311479,0,5477,22157,2971,2066203,47968052893,62311,84347,2634893,3061,12107,450913,0,9049,1478723,115079237939,3956681,855461,8117761,0,15607,3121,180647387,26448179,143699,2579,1407317,11148647,93911,415797443,3535811986297,0,7741,986851,6716461,80598591487,11131,6630101,5068571,13451,39005209,1165993,0,1262017,69877,0,0,129585773,8443,517846573,0,3889,58342073,20552626139,6928847,33505403,32769589,26261,261824563139,104323,4793632589,0,14510359,52789484411,0,224153,30859,268831951,11939,143951179,14304863,116483,7901,6091,8436280579,3769,10193,8819,0,0,0,5641,43577,23417,2894307389,0,8209,5843,223679,75503,32159,2111,0,73009,0,2677,3613,3492725003,61351790329,0,6353,7612897609,5813,187155594547,11701,5693,4259,22921,653593,3042127349,10094593,9029,9547,49958549,0,878573,5988371962973,45341,6955663393207,202073281,482569,21169,0,0,51479,187861,16139,0,244688661521,25423,2687,191775791,0,77377,1827269,104047,2246342389,118787,217823,7211,63281,47639,3976950443,17393,3304031459,7441147421,2207,1201245337759,2217553727,11857327,27763,3314243,100361,35729,11233081,4633767683555545970797,7879,1052829809,0,755543807,0,0,828542170993,86013457,0,299743,213198511,4271563,3571,113093,416387,0,2339,9403,5381,6373,2473,24977,0,891559,225355997,19219,32771,8462599273,0,27274967,40673497,1053257,2661107,7300037,18807221,586769,48552677,154417,0,1858691,148793,2153,7511545477,1638487,2617,21974722541,79135487,0,3169,5154701,3389,18658901,46681])
]
set_option maxHeartbeats 1000000 in
private def gaps_10 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (311,391645136407748509489012211671581051441892441019579,1849,1850,[32003,8940037,4530172783,1775413571,16421,1588183,199909,2179366639,49109,0,36307,418087,15359,68375136032045197,697691,6053,40312109,9749,12239,8263,5519,7999372562053,262026101,14303,7013,63311,185323471087529,2251,9257,623059,15785147919881,2139211,38653,2456244863887,70729,0,413069,2083,1769652707,6803,0,201997,28060009519,2780031497713,1007957,339433,580631,0,14639,23567,1184931481,25747,17231,5192927,4046470733,749939,90203,317089,148711,28283,14323,0,1774813,9391,19801,20085485477,3037,494761,41467,78167,3014153743,2789,38298457,270819611,6761,2887,651581164811,116140333,13260283,2111,424548728767,26959,0,4297,0,28649,1007459,1380287888191,4603,322319,1124006231,2639415113011,27367,4373,5898632227,95012063,3911,10613,0,189471923,0,0,3109,33427,0,93649921,13411,2220919699,3929,25609,4118273,9901446484561,3948101,0,2232677,3847,6421,3533,16530304477,781799,2851,11353,3523627,2894929,22353694024507,677422635847,162922289,634373,352250069,26474939,1056271,78007,3709,3023,2423,221307413,7993,0,4671137,3091484839,71812813,3041,3943631,20891670781,73916039089,536060177333,236477,0,326937607,0,9505061567,3307,1587977,1824607,4201,28111,5152423,57116159,796730413,4159,0,17682149777,0,13763,0,16553,21661,7027,0,5208285527,9371110459,12583,946859,8311,818591923,1069741,0,33835686553,55579,150297139,404081,35785947331,1116319,356206943,79281867505891,5569,23327,159916887199,68897,82349,0,1153781297,3697,3407,73363,5813,396239,512554829,5701,2297,15649,103577,1080199,0,206347,0,30449,3304369,0,1058273961996659423,143333,2039,184157445161,0,41113,107053,2507647,120726298453,41576411,81689,15161]),
  (312,9031007008044129049007443326046152451144301351,1758,1759,[4057,464617,20681,707923,571799,22291,35543,10151,4516737689,1452511,8682533,2153,6497929,6251688332077,6435492277,387106628177,463831,2521,316957,2631347,0,38377,0,11047,85553131,2473,2327621243,38189,375864925577,2017,3167,1110983267,17797187021,19841,19993,676912627,0,0,4787,33347,0,124673,5872040423,0,391631,8627,8221,13781,1282689539,3463,26641,111127,2767,0,88237,10487,290317,1585754979187,53149,35771,5009,35141,2143,601597968978571,6163,3559,32801,18313,133117,3765689,5827,777151,209819045791,57689,41801,375709,2512469,6374029,0,0,2111,1073353,6011,142147469,0,29531,1334171449099,0,80523689,0,0,4483,750119,13802318059,8171,6659,13220436312917,77593129,246271,21036623,8353,28671023,28615225183,0,13487,7357930673,5113,3420457,123457,9076733,0,25841,91521239267,250818571,43403,1027123963,0,19079,4201271,93491,246143453,97327,6469,3527,0,83092489,116239,4637,4523,7193,45761042941,152846093,0,0,7219,3391,21841,0,0,2749,5693,67141,56923,0,2187959,1083793,17137,1294351,108653837503,2170219,1504981207,130108507,52861,264359,2377,6343,58349659417339,8894921933,2781210293,0,2260403,15393223,85264519603,2719,9263047,469037,786472601,134917,230904165727,0,6666467,868830073,4361249671,0,1286732501,29967013889,6098167,925926923,12721,1092763933,0,9551,15009148279,0,0,117809,9323,24631,8191,3361,1580309,14887,309409567,128693,454231,0,0,0,549844307,27704492841073,76245237099853,1147193,0,754452359,2141,8861,580031,11393,0,26861,0,4530263,194413,349979896619369,3940631,7834817,631307,3407,2105357,0,5529827,0,2271161,65033,27229791487739,63743,89712191,277087,29576831,3617,42257,0,13679293,0]),
  (313,584687468121328199919700979479111820768943430237,1787,1788,[3347,128599,187469,1137551,0,0,18008993,3214199,154676744539,10979,0,0,11851759163,185813,605639,0,9227,0,32251,0,354818003,4787,4073,88607,68683,0,15559,2063,145193,70410427,4271,2418679,4129,75684677,586933,7833563,19541,15809,264059,399491,36877,6199,0,6379,7817,8501,0,187702646970617,6091,33240354913,3833,6009337,0,161059,0,106759,18277339,0,4759,423997997,5869,14401,4217,35407,5513451113,53404621,2399,35837,0,464983,4133,12119,998381,17390270669,14281,17341,2551,75181,94792901543,2221,29177969789,4935573959,8326193,19617977,136217,7417,10273,32749,0,774175451953,131437,0,520357,19993,289577,22129,24571,12791,2339,330952757,2909799863,5923,10039,98897,2531,102793,0,25679,1513075483,0,7588016781689,517861,2711,227189,6653,27646963,1229023,9803,2993098343,7489,133597,1588813,2113,432114637,0,3793,1135241,7369,4906373,4252700531,3800675377,5113,373003,1295603,4987,0,9689,568405811,267893,56116703,0,70321,2617,2161,4261,107473,1702409295149,6397,858740883617,2753,95471,2173777,3832748173,2714204869,0,5447873,1349251,165910967,407483,22541,206887,401773,139970041,2791,132299,0,0,13997,0,132589,1390789,0,2790676313,0,0,6217,955481,79669,687637,181106021,21419737,2217233,0,1727839,2347,3923,5722117,99523]),
  (314,1191363311676470536570608445922098345197338008739,1822,1823,[3617,0,566417,11600159,2423,20963,24625637,5644080955027,2039,10865543208331136344207,0,0,11197334557,1699829,0,28631,146299,24593,0,3187159,6029,0,1920769,529007293,240287,6657786533,335440169,7109569,24488879,4159,0,0,3780653,122489,28661,6599,10639864369,0,5897,0,220811,22300309,2789,523575557,3371,77198659,549021821,40533016112263,158393,6317,33088895137,10429,2017,25847,98593697,28068587,0,4481,9465161,2803,3935443763,0,2543,0,682943,9172159,197090863,5376727,2069426459,7863110399,70572101,5109710141,5036453,1350049,224603,17231,4243,0,1256407,1021836421,7517,5651,4263242669317,85703,2531,28493,925649,0,4261,1461359,64789541,2477,332611,678047507,2689,110491,9029,55347157583,13553,2753,3046351547,24809,10882012891,29825761241,5581,755137,6221,802037,0,128297017,514216687,4031998571,53561777,89849,29173,684803843587,4973,300085883,143502871,3833099,21034420247,40763708147,16646237,143113,39870112063,239333,45537092879,894180918136343,941382608781871,140779276871,30029,2179,51347,67399,163115014210697,103409,0,0,5693,29841829,13147,35771,10663,0,7019,28277,2579249,3743381,0,13913,5749,6311,681623,235519,16941380849,0,19867,6006391,19922993,0,3559,1223543249,147401,114003161,139429,2801,3797,170711,0,19770859,483557,9326946749,32037067,0,9949,8912219,0,171449,30241,2143,0,10949,2837,0,940607087087,14519,36383,12369127]),
  (315,1861055565361010826821226383045135098864578139,1729,1730,[7594079,52962957667,2411,254147,11334576677,12583,0,13873,11480372671,3707349479,3624671,39623,0,64471919,2753,20258341,2851,3782953,72461,0,24079427,0,28933,34327483,6668472647,17612909,2942531,41651737,6529,1992101,0,29027,101051,0,292393,7911601769,3299,0,12800336030591,1499053,23864783,82029769,18287,312503309,189479,8629,43331,13109453677,2333,26371,65119,0,0,39431573,1468189,917753,12630067,2861,236574978517,195919,22650941,626459742803,67849890373,120472171,0,54779,3181,4093,73819,159221591,8243839,519527,11119,0,480802541,284057,6079991,3767,326257,12413,221172251,117070844929,0,13967,4337,2113,503303,4828644728231,1019717,0,0,6949,1246367,190380885825601,13103,22409,555491,0,6073283351,2180380165561471,9141019711,227207,2801,9127,3823,647753,19891,14133201572813,6737,362147,1729457,102527981,8443,1773689,6997,288653,387493,81281,97577,0,150697,2239,320911,0,49261,8186069429971,2084506807,2311,319618447,1139384891,6679,0,95160649,2626685627,12757,6083227,1424927003,3449,3691,260782069,63299,18869,2103301,221957,4329265601,1937041,26407,0,4082582109131,19082546333,0,4241,98129,4297,0,7949,39761,148747,190891,0,8627,176942039,0,1567824357709,5323,8941,128512559759627,0,11850292351,2297,81307,3267547,518897151217,8581,2388797,5953,0,35963,331130956073,0,11971,0,9161,9423518704283,0,119183,4300444897813,305947,0,13159,498119,124096729,43223,73331,7081056029,27791,14245205647,0,3217,10169,353767,822343,7001,11072617,1151089,531696541,5527,129612018509,2693,0,27211,5669,0,19717,0,3013595579,26387,10209307,618997,5281,6053,362459,2341,377599,703213219,12109217,0,24121,15817,277259,7607,169508267,1470466014859,31741663,4671031,80677,2719,0,54559,51859]),
  (316,738436220076210631391020971540609710918963122783,1789,1790,[11197,177893,32596621,2531,6311,0,7717,3517,928559,4004873,34040521,9803701,0,319313,7499,104459,1651961,17811571,41141651,229781,2251,50123,77359910687,9721,2003,759961,627191,51049291,11987,2243,28619,0,11353,11689,28954133088233,4388539,22554041693041,0,18954568627,15527,0,2147487677353,19121,0,113119057,1790472857,260753,0,0,865871,1757521,0,164828633,17077,346836927631,294993509,8521,213181,5061473,0,25999,2927,4972399,2221,2719,54877261,3358567,38929703759,0,113497,265513,0,0,5821,3274823,3793,2558189,6323,13147,4691,36877,10643941267,0,3407,8953757,867695371,63369001,0,2113,0,178909,61079656067,47513,282127,50333,0,116099,0,0,5253859031,5264251,6211,49390416979,23994163,3253,13093,71327,586603,858782028290341,15601,462705761209,285964484482793,202693,2782065222659,0,450199,6761,16709652679,17477,4451,19387,3456269,27539,51032557,3079,7673,9587843,17761123,2826774347,0,0,1606487,2161,57618859,3023,592343,168697,8004869,14723,8454493,49783,198483053,0,12668857,408075383,15275123,20161,287549,26729,0,12197,56168268059,25577,9439,38231,4895220691,102071,0,50129,50767,5003671,0,2331097,0,608766298031,4177,43338979,3139147981700299,4987,117651019,0,56767,2087,36788963461,38447,24063803,0,16191190867,186587,2683591,18713,12433,55201600970587,14110757,4349])
]
set_option maxHeartbeats 1000000 in
private def gaps_11 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (317,8131004257044129049238443326046185056527292363,1756,1757,[722336911,5881,916599241,31657,2027,0,7751172997,3557,2570137,9266239,253885007,2383,2141,1494473798879,2801,3593,9397,7817,2562361817,6132107,3221,44753,1976780412641,76761077,31391,17088751,143629,0,145549,11703247,54914207,218440577,11941,66721,0,0,632899741511563,16433,0,106720843711,5123693,85627,13853729,8475050611,443261981,2609,162059,7044108067,2957,6221,148693,3597831675877,85243897,241981,23167,3089,129539,134257,3469,4783,91989923,0,6451,78229,25799,0,12721,550279,6271,0,11821,12713,265739,86027,4679,9151,1261489,65116531,55496533,30391,15105198952527673243,7210991,8573,0,4759,2218283,60306845777,21559,6833,9923,1215139921,23857,0,3045697,134924423,215921,1201873,0,8945340043,0,39841,148193,0,4394323,72603721,3203,0,397633,39929,0,142841,0,9337,9657743,596899,0,90023,2789,3533,248621,1002503,1007609,10151,338084359,68993,0,0,408943,4073,48476917,57625219,0,0,10233954707,242689,9739,14281,1484911271,10487,1388483,354163,126271,213508769329,0,65411713,7691,11969,5390471509,2623913,37423,0,21533219,13037,1951723190765807,93487,4003,46330913,0,42795377,0,12493391,40200071,18181492081,1933936799172128857,128056838431,10615890647,41243,2243,34897,1547677,3643,4273,13767067,753527,6217,80239,52733,2799899,2539,0,41333,8938471,5648677,65033,168536600406311,757130147,10993,31570290139,1371661,0,43787,17293,1091843,6343,0,1857088462861373689,567811,4651,1070933,26345012957,10659409,30469,2633,0,152311,45528187,5003,0,28813,9689,94291,47857,0,0,0,122533,65679893,11618279,15658206345031,733921,98689,21393633797]),
  (318,801368923315998575853249601085916204529013004359,1793,1794,[59576541403,1021541,3898073,19534903,300977,34429,1319623,256931,21839,32507,179727817,0,974867,919242421,6411187,152685817,365056224073,27854243369,284369,1464995869,0,4513,178234711,8623,11157467,14353050193,8167,2763487,2251,6305023,0,5927,2851,2965369633,2550495781357,63853,0,0,15767,46261,10501,927116731,12239,2837,7307,37663,4451,19507,14834551,0,1039597739,517303,7177,0,5179,5381,69695165459,0,949439,9463,435793321,58073,7673,41729,0,102560699,27925517526397,5430851,35060693,9313817,11093,12457,3307,390113,325301,452027,0,0,366382018243,8821,120587,0,29641,0,3919,75288989,2609,2281183,35491,1530703,4349,0,4401373,2719,619620359,58758356303,102299,6733,2617,36992273,6691,34513,1680788749,276229937,0,638905823,8753,997891,0,2237,12849173,143281,11003,109537,53693,22697,544937,0,142573,0,16451,0,3520483,1866918013,20903,3700655951497,103965356969,44064947,6823,2767,396145987,49339,11171,182587,8839,1394573,529681,75641,94529,62861,2593,1390695749,0,10267,7669,1080075097,0,74929,8053,2039,479286659,0,25537,15567329,0,2459,145589,0,32287763,73320387348811,3881,84785868989,539687173,0,108881,3853,6871,154617527,118661,107253719,0,2887,2791,0,35527,0,985451,378757,2411,12143,1535411269451,2448337849,491539,275657,491653,114577,990396227,18947,780856757,5347,662500537,31849,1116327382721,11933,14698529,0,76130024591,127727,0,4357,0,65063,0]),
  (319,8731133256746730441012679218808000572942796215067,1834,1835,[259967,32749,130084309,19379,0,73440337,6833,14557,6871782821,146543,213979573,16993,3967,0,16024069651,3253,0,14149,0,0,112200919,13816241,2662951,36721,0,23879,90631,30323,13499,2749,6714647263,120047,2699,6783863,184139243,306135161,8447102697919,18353,0,0,2130523,60231713,403199730653,127541,86629,6997,0,23977,0,15809,0,0,10240571087,5279,0,2129,18307,192859,7001,0,995699,3302815531,647363,533213,287297,0,1222893664801,509513,22343,17417,1621732817,2357,1434387853763,17551,3547,8787683,81931,22689731,637073,0,184627,693689,145271033,0,0,57709,14855798313241,24319407289,6662069,16303019,236618114009,6507004249,14731,5715841,0,12959,1671907,8101,7321,1248428663,17021,44139023,48748267,211931,31601,451087249,30259,1451041,54881,6581,896203247,2729,0,3329,523927,0,19603,101544514963,2654467,1427389,29429,2011,3676459,3192169,1993477,151967,2029,7212487,17467,3964117181173,113832929871809,727211,0,18433,4693285679,72883,9666661,64433,2137,122471,234089,3527,4129,43403,4079783,0,947729,7649,2797,37747,75797,6182573,44773,4527580123589,0,27437,1110779,27168289,0,606313,95017093,2411,3109,4670952943,16901,4327,4007,343997,0,97459,70919,83424617,2539567,19259,2287,45577787,43721,309823,30430849,2039,92593,0,16197989,5261726233,16061,12211,8707,94747,61687,1451083,1027562891,0,9209,276401,0,16701833,263819,95239,2507003,11399,15193,212969,80513,321299263,0,6857,5167,5527,926807677,2833,17123,11047]),
  (320,7409182059091940245285731394330415285487542329285463,1868,1869,[14410589,0,1860015847,1440587,1136327,10027397,0,71854354751,124972307,16216141,4366039,9281,543353,6571,0,0,3259,14401,5391024761,0,281609,11527,0,0,17435897189,6691,0,4057,6074753,14371949,80447,0,3163,20126503,41299,106627,1843063,1096859,3613,170873,8418001,0,37123,13553,133666938973,295313,11587,11639213,3173923,9477850187327773606423,89213,2333,3821219,65290333,7937,1251947,1305907,4783,0,14937229,2617,1755213011,229403893,2113,9127,94668403,3203,362716507,0,10499,1888594553,2699,7621,17707,0,61261,17162597897,0,0,8537,5206676051,3290873,28361026919,7057,60223,9631,206979329,26393,0,2637259,17757841,20287,211583,40235287,29049019,2663,7563943,1017011,8269,58839499637099,31247,89399,0,21074737,8573,31940611,422587229,16380971,330626237047,2937391,0,0,39224393827,17209,14929,175694743717,79867,2069,6803,26513,33629,0,117529,184013,24967,58369,1322869,67531,8821139,93179,2843,3989,0,0,2003,2383,3491,529819,2239,0,18307,5738713,33023,6731267,1543286221,95291520997,5521,136687994089,13999,141443,9973,0,5143078385023,0,0,171795593,16567,730823,0,1297193,28297,115749933748651,64151,0,0,7229,6481,3457,12941,19549289,21124759,9595306182493,172455739,31147,324053,1694447,5618113,8821976699,5056577,25673,0,9030877,27416561,1599271,0,22697,599080209577]),
  (321,1021796261168609173866093556594110821634982233763,1813,1814,[308902721,1045021,91033,3167,69646747,7907297,0,29131,17027,27107,0,1668617,1117489,5779,38092069,2579,11589337,14040413,8243,0,35863,0,221139481,24971,15762667,3175789,231643,3967837,307267,4394651,48474989,14087,3954727558871,86813,13417,0,4517,448169,322261,32519231,0,412987,32159,6229,2246687,0,2433906440389,1955494033,4339,101105891,17820505529,0,10937,5387,428573019841,6585721,12973,44732939,54673,0,168143,0,5197,3654577,505559,0,10270973101,352034479,24477577,13994119,46643,9265073,19675759,18803,32161355911,25815697903,1649773,0,0,41081,0,19323012161,0,0,23110179431117,10949,3549811,21407,42927571,2517354787,425309,0,249367,542821,5527,0,2347,23459,12163,5281,32429,4248017,24097,398509,27337,306765871,0,342678463,2969,47563,0,8231,0,0,2570537,1252059841,86824169,9283,14227492268081,1158887,297247,27323717,160319,6237103,27481,3407,772637771,3467,9929,921989,3929,552053,6347927,68729,10103,30071323,690419,4373,83278626031,4831,0,2293,175993,2089,119659,3701,65519,1093537,0,23173,7877724223,9127,40231567,7007947,3878404399,27541320193,2195351,629513,36083,22076582996779,38948719,8597,639937,11665649,3761,481051,11266061557,581639,3571,277531,9892681,2155267,2029,69109,2311,12959,2179,36923,23948017,5580293,4269901,42312539,25939,0,0,19068671,33961,34253,0,8673109,1792524731,6911,8669,190212221,185723,2811761,347613289,2389,2297,9836143,3113101,3343,40937653,2500116469,697009,6139513,214043677,4133]),
  (322,48077060273514903272212044546484721648593997319521293,1873,1874,[0,25819,5521,420397,36973,10709,64434343,0,9941,632227,0,0,16661,13313,21656819,32261,0,39199,483940463,9965093,2593,107339,1016573,0,242479,0,2019077,481571,21589,737411,246469,0,0,0,4473241,20249,2351,154041637,17359,18583,294439,0,102199,8647,13495429,0,0,295079,0,19753,20627,0,44359867,56269,46703,15749,10529,89603650907347,2237,0,0,17329393,0,4003,12097,0,0,0,2099,2006923,2251,1376513,0,1081781,0,1029361,33289,0,0,665512171,34283,0,4649,1795877,14857847779,860381,6803,3413,0,72973,3037,13679,15359,9424169,1302017,3547,0,82734808309,187043,196727,0,328519,0,761591,0,386587,64727323,89009,1457741,458573470193,0,270223,0,0,39807066841,9973,5149921369,0,3331,3471747885833,98778577,328331,2808583,5309,75989,327941,276257,0,2837,844309,11102051,38861,23279,3828509,5003,6481,16453,104173,0,2447,2435250157,240353,0,33674050021,12969810709,9323,18191,108769,3675149,5471,41874901063,107999,0,0,13150028999,64842441877,0,12455533,91926931483,890016839,15923697732097,7572607743672859,3251,0,3852645653,0,0,3676999,793298969,1624684147,64953893,1608462967,0,0,0,0,0,2389,90173,92153,29869933,0,9643,15443,110879693,2003,26247620563,13205347,268573,32537,9349,71359,1535291,0,0,2677,598999,4447,2417,19571,86461,6554413,12713,2683,306768811,11789,11251,12647])
]
set_option maxHeartbeats 1000000 in
private def gaps_12 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (323,820082259560965931143296165383289379517986965581,1795,1796,[0,29723,4951,78887,51673,0,3244083581,3605621,12401,27997,147727,165469,1366019,91309,474895891,2711,6473,5657,9166219499,2137,53461237,542080841,22343,0,21410978851,10463,117991,8693,636634450051,282747463279,114737663,215011010471,3234893,0,11550823,15120991,740303,85213,0,6691,0,0,0,198337,12043,349487566199,227641876559,22320559,219523,3793,2081,12241,24043,11833,3060263917,173149,10061,213929,3137,7211,0,2139497,3177887789,17453047,0,1528859,104123,40965692359,2654387,2417963393,12071266730043667,24711461591,10939,9473,85674311,18571193,2166431,1141381,6588233,3041,18493,2333,606251,0,4099,2357,367777,2293,2610059,0,378167,6955085993,229694929,8039,38713,3889,2953,1515797453,68881,13463,38074644497,161341,2132659,10001777,16067,0,26693,38124059429639,2903,140689,4967,32077,929399,3539,0,3947,31333,547769,32063,0,3368551,0,85165644299,14341,907457,3229,0,90289,2551,29589362711,2736804531024871,0,0,22699,110587,1145432243,1896199,37811,22613,10657,642596543,67619,0,2237,3854089,0,1666727,0,0,1104787,2693,3631729,18743,0,340265014261,290443,0,2347,310250779,0,75324143,13099,102293,924946669,22877,31957,10139,531117978807137,25550531,7691,9833,592008812293,9587,82067,30509,115641432827,2351,17597,41258773879,325877,791387,0,0,20047,12541,460721,65155549,116371,189361,4619741729,42157,2205283,5209,1455991,8501,3973133,180949927,2087,19139]),
  (324,9741147228716011441129076369006049152363926600201,1836,1837,[5653,5122697,4666362641,32287961,51673,317021,3881,90149,5436569,3539,6094567,38752349,456791,2281,0,42988079,13411,13679735101,20147,29573,1155216119,32759059351,60943,0,56269,33679,2179,0,19507,0,27477277,11494653506627,1474407629,1325719289201,2789,7507,22804742473,17114604972947,2029,12163,2239,0,1523099,645800757517,16223,2011,12583,1360283,4969,455419,291569,71695213,2003,0,0,0,23603,7733197,4117277957329,11720081,0,158455221011,90071,75330851,35747,0,26387,2357,23099,94648699,3361,15554351,1077311281,2099,3167,0,0,2089,630607,0,103208899,15973,58057,744649,2371,2121979,21667159,16823,0,65687,17609,560935117,101611,2017,79900273,36887,17359,2635121,18379,8237,7582807,4500271,14026550413,2671,0,0,19213,94649,1149593,0,3163,171671,0,4619833,11869467431,5569,98145661,95987,0,0,4751,15331,134591,6709,176357,385843,113621,1488017,23246933,4594691,0,3733,10667,3109,0,9049,2182184357,3229,153997,888047,3718072504123,9661,24023,16607,0,28817,153277,5409442193249,24049,31286143927,29672029,0,6961,3929,9851,3467,3712662431,3312448499,5521,0,972473,484084763,5827,13163,11597,0,22853,584464021,0,77069,12056089447,8124863,2459,12748470887,12547,5903,12575617,1137109,0,182899,2803,997741,2039,1193513,3581,104987,6575783,7058016532543,383321,7271483,6397,387534493,14946341,43613,185299,2069,0,32783,7213,6977177,695293,3301,0,56973701,617059,87323,21727,4217,272011,5312227,23057,1081392208093,1179389,1977827,3793,1859023282541,40963309,95219,221776459,0,51644318597,27407,329143,1714519,15307,8827909,37633,1330547,59879,103067,526531,3191,0]),
  (325,1332716656212168091309233036618936500895292336987,1828,1829,[40841,2473,317857,1132697,4380132929,6790422689,12785813,24517,175391,19808537410526265241,21649,6761,1615483,165667,302751870139,13553,169491143,46446553,29635989679,20359,340019371,34159,50054135143,49839289327,48799,162823,5393,26165273,1606603,2411,17783,0,4561,943137431,0,21517,5295029,136547,7034899,124919,41149,1263978223,2357,108439,4857146571623,27283104883,50087,2069,48674471,51267289,11676143,24499,39210793,0,442763,57627863,48524546407,3853130447,622123,243829,0,641521,4177,31319,0,519947,6007,3637,2543,3321551,8027823863,119827,6328837,3839863327,122393,817783,345803,34147,87288479,12007,87623,2756129,7461203131,9043,3528683831,0,59471412197,81223,111417191,568979,11423,12517,0,0,5563,1680901,0,18457,65680663063,563821,428741,7234289,22147,27689086591,64738369,759433,3877,42337231,17851,0,361158559,0,16547,7817,14832841,35117,13484071,2731,2111,394981,6199,13600243,2356408384159,0,53611,0,1883581289,6473,4783,1593889229,157299809,29251,10879619111,8627,0,16421,19579691,83777,1884066389,3533,15809,428503,2719,2011,182984903,45181,0,4691,4639699781,6356323,3121,0,25117,18503,7139163329,4259,7489,4861,23599,350899,486817,3041,1867867,0,92083,1289532281,1465823,9425865941,309623,0,2287,0,739493,2707,14107,0,118453,9267829009,1310807347,7030841,8707,0,18131,8931961,2946852238853,2741,1571709193,607681,23087,48193,0,0,2837,57791,117872059,2957,0,4140973,6037,0,2203,9733153117,136657,95717,610926031,0,63519187961,9497,1922250907]),
  (326,50251975713980908832260429478624334822298679572418921,1881,1882,[11321,605927613377,34759,65717,2819,11783,0,2797,201451,4798446777839023,0,8581,5044489,74293,635568301,701621,1224077,128147,50839,3846228878507,0,12511,9677,3174811,8501,11351,0,78225812191,2423,46867,21179,4363,1354983829,6553,0,3559,226367,84011,34211,261510070741,0,205702017391511,17167,0,240637277,3319,7677613,0,0,2393,0,192637,459883,8599,0,537332303,851239,525719,48247,1768184329801,0,0,14976859,154808249,0,4603,6833,5779,15727693469,62989,55243,2087,77551,135389911,9018421,372523,0,45137,354779,337583,19729421,6823,17537917,6311,2539,15439,4412183,4211579,209089,5162501,4177,4093,32382001,31808191,1244609,3629099,41440272301,547260959801,1569013,127762709,101021,0,3004954189,669591659483,3947,82617801697,0,26656365889,4441,4217,15253085666674834931,20903,0,0,170741,7253,24179,42290701,49547,412413929,87107,7618770851,0,2362946432837,82781,159023,7103,7919,3989202641,2095087067,150377,4297,32917,0,0,60485651,4451,10367479,607199,4721,17310169,6714193,325802991830021,857929,9897426701,976859959,0,57251,504817,5701,424709,3789073,130043,4567,559072609,292688393,1339902199,2317801,16181171,0,34841,2261099,18258683,18903011,194653,0,0,2521,2494213,656456321,523754111,41519,48884753,0,12421010387417,9241,164599861,4357,34543,40455976027,202633077989,10136327,811039,19742663,0,24907,940957,231547,6653,0,26407,3181,1191209,0,0,31153,0,414767,5791,6488809,7577,32079617,2713,4729,76391699,1595945561387]),
  (327,1074226994980385483345018659433586798593734032263,1817,1818,[78520609,14401529,96167,0,1387961,2083,195025476952051,16051159,78993227993,2371,60289,11897,6136363,19738077941,61613,2667499,199657,3069359,0,42023,115183,12346589,0,1601142718187,2713,0,7615176863003,2131,57713,0,2473,14069650219,0,368257514147,90023,235441,22279,5333,16453,32411,16573,3476632542653,5390783940851,0,163127,33560587,0,12739,1171865231,428489983,3347,0,4637,37249383817,0,13644317,209039,27073,0,2239,0,13658401,317405041,30269,19321103,594679,5741,3307559,1321582937,17483,2437,16797046793,0,2129,0,12703,0,3929,0,0,2118122128949,131945946389,5381,16267,1379803,41117,2138189,3340459,0,31219,1620566657,4817,39791,3253,0,285818173,385519,350941,408719,25603,141803,1283088101,0,0,0,2153,3677,19880687,42197,3701069,0,0,4603,1508959,4818893,20563,1061689,115710145417,4483,2111,12271447,0,1015043,200351,11827,2579,1295873,0,2237,140422223,0,468719,0,7069423,0,2897,14669,115304719,5471,2020253,277919,0,0,4003,32983,775011959,11867,1591871,29815031473,41357,0,4703,1551677063,0,0,0,7687,494609,80651,116107,3613,0,17837,56544727,41149,26987,115094841377,2543,8450623,40237,3691913,121687,3543751,678907,0,208993,140351,5508943829,2837,9187,117119,0,11159,3803,973957,15799757,81299741,2087,2017,0,203846899,2609,5907497,3823,38609,51921427,75511,0,63353,13627,5350426577,2683,0,0,51581,1564741,2549,71566264313,7069,1242289,2287591,182821,138581,736429,639689,143811385327,13508701,36473,2503,0,5107]),
  (328,966709131554656974514379593194005771020806121009,1811,1812,[991973,0,10026077,3581,22303,3391,24847,865477,48458666449,3931,586123,0,4013,3011,47129,6114817,0,411251,44867,5863807,1417807,15263,0,675833303,12055222031,1160297,7103,4877263,0,5196913,3023,101501,9923,10847,137711560387,0,3511,790331,1446703,38851,6785593,0,105619,0,4236010658323,207589,1073899111,70841,18289,0,196171,2333237,0,6269,6961,102653,425107,5051,379499,0,2966987,5839,4199044678693,26062073,7360700573,0,5692823,4073,3171479401,0,1826063,1553634397957,156815653,52379,0,113344379,0,11069,222104833,4049,0,11827,23780131789,419893,51581,7756925633,529157,5069413,6703,306541709,13214009,2789,231631,9137,544653217,11969,294993323,1851029,0,0,187141,5531,1461407,284731,1083211,6263,8581,1007819,10457,2399,7127,8623,21407,99083,290347,2593,20707,36761,3373,14563,298261,7193,11027,474497,50069,1834083269,170311637,0,4219,41813,0,1278013813,0,40994507,717317,378289,1273507,1468469,1321571,1567755988231,39959209369,24229,213029,16091,1678889,5281,9781,2039,7726469,8474771,18526150003,10853,10208873,11113253,11497,500891,22777073113,0,37379369,1301149,0,62195453,26981,20283886669,35803,2741,82487,24691,107251,9360459039871,3253,0,132157,113017,10783387,58979,60217771,10091,8599,2111,0,96808253,3079,25951,5101,0,75037,325747,48847,763183,0,145399,3697,3557,174735697,531114481,3637,474443237,480535063,101917,0,232643,22853,0,103350811,17977,12966377,96721717,2281,2693,0,20755661,107599,104849,71078177,61333])
]
set_option maxHeartbeats 1000000 in
private def gaps_13 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (329,1403780175703357752829821611893136116699619686463,1830,1831,[6521,13112129,0,157234901,45247,2027,0,5881,91733,343117849,5483,7393,2829901459771,1676101102309429,56963,364034969737,275087,2209027,10651,4846093991,189067,0,1651183,1844503,47724689,633559,11273,611467,4759,1545067,27743,0,8713,2235307,6373,41250791,185533,22717,24911167,440911,2477,137140177,0,162225887,14449,137993,35923,66794401,1670367499,0,2287,12329,902420969,8609,22985099,5237,0,15767071,156913,407350343,7129,0,16451,3079,7369,567601,6301,57089,0,1859983,63073,13297,22271911,27359261,158231,41719,3611374999,46691,19001,2520011107,8563,52919,2011,80777,900719,5943803,0,32707,2089,82141,153987765011,4987,10662881,198337,4649,0,332427103,499869335983,344153,82963877,29147,0,559483,0,612679,2963,0,3685883,221987,246439,6159577,366919307,0,1369299587,624417947,93479,0,1650596297173,0,5500120069,2753,7468187,16941734099,35537,0,9739,938989,126421,70843813,7873,0,2647,20923945156841,24551,5171,5297,0,184386871699,786011413849,0,32009,144139673,0,1957984697,67339,77527,5011,3500557,74311,157842694927,560621107,38609,436282408087,3048236617,531263298611,9547,0,17585929,34351,0,20236430999,383633,1618157189641,5009,40609,1298602677085573,0,6197,5629307,0,0,919556021,0,17252657,31123,0,2791,0,0,2161,1611227,90617,0,2803781,3877,2689691,1880347433,695939,11647021,742940055721,71987,0,0,8699,50445253,54870463,214413403,344221,3919,81810382037,7211,3359,13879,3709,27109,74587,320611,0,0,87739,0,3067,168761,35603,32151671,633004573,460871,0,0,2333,0,54581]),
  (330,1339147847721456011406792076007052000314826231715519,1854,1855,[4003,316847,12781,4799,3499,10209724831,0,21727,32797,15839603220013,3536737,89269,7550251,4714162410779,3719,2689,925163,25905823187,5947058389,23813,82939,0,241135078099,16607,170887,18917,0,563657,9844739,589997,113021,0,32687,51960301,43063,6011,9704621,10273,99919447219,197521,0,3079,60103,4091,34883,2687,1011075589,0,29772637933,4271,134863661,3359,716161,0,2731,39749,17074451,1139549,1094089,60773,0,4201,9497,6860406379,52543,109303,0,3659,0,311291,5026789,883397,7283,26813,7193,4575971,0,0,38281,3359989,4673,696079,6037,0,16633,49193,3860057983,952981,1216337,26759,42461,87973,3709,17093,379124929,3209,1139041,2027,39499,21261697,6113,0,0,3767,122719,2351,2071049527,7159,17183,6599,0,2803,8317,0,62353783,8550341,51449,2441,8197465325711,88379,14151589,0,3407,2150879,3391,24889,437262271,237689,269076609653573,0,3037259,79187,997727,5381,183244583,894276701,16231,171799,11497,94602701,50599,90600199,2626079,5903,157672104932233,342233,4081601,0,1656288841,130043,27961,309013,251467,24967,7673,2221,1261387,3919169,21089,462149,11731,366521,19597,39966102097,148229,284293,4207843,52489,0,2087,8783,73565797,13049,2270447,16601039419,2573261,5702845793,0,2383,3283005373,115036571333,402359,34757,9043,232937,185723099489,3313,77687,9787,2411,9851,0,32009,79098343,0,104506210356540681540041,242533,0,26141,1228429,14847439,19163,146091347,59999,0,2389,3251,309857,155887,0,2758297,0,39509,23597700013,2779303,119311,99138227,240473,394727,5776429,62989,2767,2745157,169409,3881904351989,9227,9547,62873,175709,0,38461,3559,20873,18098579,0,12973,18341,2296813,949121]),
  (331,891280718259938986094961357355814611376202881797,1805,1806,[0,7741,3359,7218162691,2213,274403,0,137869,3607,458573,754059253,934387,39233,155119,2137,1268485241,6329,10981307,0,25999,0,0,58049,2803,0,8081,21738823,97847,10574310139,327665111,2027,6277,40391713,180176157923,32369,119869,9239,3001,76597,7564177,65539,2623529,10993,2543,385159,130267,0,2290117,0,13209571,632141,4229,3049,0,83634443,2111,4423,2647,182402833,128749,122929,64923283,15901,0,580231,14557,62047879,5801,213029,36459661549,10453,6087536418443,299604457,659145217,113557,22063,0,5288869,14243,1326049,277097,0,104467744521781,7607,135968591279,14533,2830439,725035599523,11621,16027547,5881,21658810661,26456161,236288006609,24812609,2576931758420143,2129702741,138647459,4183397,69758813,25746619658509,3911,3415692829,2053,0,0,641129,20899,3906398796017,11177,9494769131,48079,26175135867113,1399125731,57731,5434087,185749,45763,3493273309,3023,0,0,360023,23039,544099,7177,6869,2239,846577,2389,43803743,189420493,3331,4603,104779322369,1677253,544713343,7451,36791,11411,188533643,2711,5477,31380258199093,13183,2467,623762341,2633,31337,0,87315661,51607,11923,182617408009,6563,178513,45121,0,185987,7757,2435304959,3659,1270981,947959,309450891973,11831,241600001,7187,4651,26647,39821,0,0,97553,174576569,233417,1649611,4211,4019,203419,6703,2917,69991,0,0,0,280339,37897,6101,457469210059,19471,4943,80216853319,5693,0,65851,55987369,3533,78307,0,351457,76213,156157,21347,1972408730587,8669,1022633,3240833707,12511,97914457,4253649797,13499,101340070463,192398501599,231323]),
  (332,71903111304519961644673667600884237187329950950687,1844,1845,[202987,4519733,55501,5157547,106308162109,14153,0,470669,12553,2143,14747,45491,29959,151949262449,2243987,12923,41185813,1758453043,5737,28904969,1821427,20149,83833,83737,7154557,0,23131,32953844828224499,2003,36451,422136010091,12489212063,149143,297494150501,1532693,3511,22549,2423,0,5507077,85394663,113417,52951,0,132611,42249570859,4337,616981033,61717,61057,309319009,187407163327,23159,48991,5443,1759318840007,1033537,53891,56591,2207,118033,1999819,0,76253951,148667,138461,42443,10301,14411,2239,7393,59521379,7703257,0,3889,20297,14512363,2018488721,0,0,71147,2383,3677,174329,14551,8243533,0,209647,0,5634644779,0,124847,0,32429,225583,635363,52670396069,8389,0,135799,53683876313,486947,238201,4463,0,5477,6011,41147471,18013,1668323011155653,67829,697093,2267,9629,0,2393033698621,436677911897,80447,44257,0,7673,0,207017,9043,0,8329,70440647,0,132371,0,2243,2543,2393,1077771104647,0,10581629,8624617,98041,214651,0,7867,2473,3623,133800163324033,19090875275713,38868901,17519,700081891161997,36632326064647,0,2771381,94063,0,0,5021,767279,4338577,622129,2851,3049,172929803,6619,61051,52291,3943,0,0,2887,479593,510208351,17029,67493,7793,341451769,0,5303,68447,474659,0,23024076197,30689,9421,22063,0,5609100990719,1276037850007,0,35096839,107923,3449,0,28643,0,783151,505129,4838497,0,22031,0,3121,56779]),
  (333,847150021285967908094897080289652778092253760117,1797,1798,[0,996067,30133,3906617705377,113749,6563,2381,3525311,2311,9199,4019,3867223,0,387146479,49113035507,2503,248819099,0,3323,28307,1704683261,1918991,35897,2123617,61409,105251,2083,2003,317236349,116303339,6229877,8768329685303,32970239,5973497,13537,179947,3109,3088949,450113,0,1820711,246539,0,25913,1976812351,20109109,139964623,2029,49941413,73320293,19861,0,4283,2657,30763,765103,0,565393,12687911321,6709,2207,442535987,3689281,94763539867,0,34748759,0,12978990637,24943,4909,0,128857,0,776813,4721806043,2477,6449,1372583,7211,448867,0,6949,73286687,3359,41719891,0,1352863,71761,77506902041,26743067629,0,0,0,5483,3929,32609,3551489,2167471,2851841,2467,4973,1219134773,814949,19596541,32647,484737119,0,24103,435041,2333,1595149,68984441,3547,42101,121152461,41879,0,57571,13241,30436591,0,281549,3191,199211,100673,7159,8737,0,3041,118887204613,116189,301772641,14761051,94291,774906223519,296687,59273,5381,648673099,1484927,3709,2876233,4020847,31327,19289,247895095561,8521,31626653084513,1027613,21191,109441,1573326373,38609,1198969879,137230867,2971,9643,617144113,53279,43591,0,6373,274199,29209,1762039,1075929809,101197,5839,51217259,4217,302142869513,206335399,70138207,14969,11497,0,2753,72081593,0,4001,2087,2575219,274259,109507,2131,0,66343,0,57089,2999,3917,41201,10627,4073680865437,0,29350031,98453,23913283,2591,9013,21143,5657,68271901,7311593,1912656143,0,3307,83444267,22615924337]),
  (334,1092202996711732441545456770792152718436794345431,1819,1820,[846650159,0,239573819021,7110673,3463,9419,22711566751,902849,2945333,6761,0,44079206233,172700779,3931,2633,0,10331,0,0,6191659,2897,4637,7129,1325873,19274998751,0,0,15959,29151197,1022377,215897393,0,7177,1934806379843,2179,42985139,74891,5793971,1471184657,0,0,43049,6263,9787,248627,1458997,120205369,327829,46868896541,2253659,34439,0,2857,192254177,18979,209347,0,238159,82837,194819,0,141667,2903,0,8019289,127819,34678153,14669,2320362409,2822963783,391117,450817,204599,0,582851,1666665437,3292024831813,0,13709,231155153,36749,3165707,229433,0,98711,4751,22963,10193,298138963,60207981901,4949743,0,1213690879,9722684429,2441,58686451,6067,4561,5273,0,2459,1854731,10273,5230414043,0,116191,50503,10691,169752901,1662919532003,84629,0,272983,74307679,25601,11171,5399,10268861,130204901,4174157493577,464993,59992190941,3121609,15137,128861,69328609771,4639,2176443329,1333841,3001,391247,2789,5531,142831589,2711,5065747,215723,2753,4759,87403,462901,2794541,12802194099451,2341329733,0,3779,4283,33301,207169,73854104393,13249,211571,3709,2027,15887,57294632509,112061,2593,663529,2129245379,2879,14797,10949,427329137,0,1221793,180287,237509,79433,5081767,755159753,0,0,5741,901287644014423,203311,0,5179,424247,3461,3666809,54829,7757,19975993,2707,2784689,7411,5784497,56041,3319,679999])
]
set_option maxHeartbeats 1000000 in
private def gaps_14 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (335,5711644233861501114010404713804007052002758385321167,1865,1866,[1765789,0,2699,0,138543529,31803047,4723,6143,5180459,328777,313343,327689360521,28603,2671,23887,190901,0,72056817103,1522051,121583471473,64063,54102500351,2267,9043,1760390622560113,121783117,152993,24402613,1268751563,3559,0,35963,2537501,2417,563420947,11779541,84421,3313,24919,13089418897,6212445888049,92987,927869,0,3907,4627213379,24692287,0,10993,3628399,0,153645192047,6781,34759,1303873,4583,2729,2003,550410643,0,190391,0,25643,14907287,2377,0,468039707,17167,199281944731,0,7589,0,12391,76421,0,102913,0,0,0,6367,34981,591193,36767,20117,0,16343213,4229,2707,71766749,15607,14773686751,3931,250619,3540527101,0,34213,8951,8231,413446559,0,22651,0,7909829,0,79329949,7001,17644540355263,246971,244561,929251,52957,43049,154097,2411,38651,5657,22444673,97187,1970581,7193,53899,2399,2957,0,749181193,86743,0,343087,18743,0,3121,4027,29221,10037207,216407383,32153273783,3511,174017,148361,20947613,0,11907943,9551,141767,2251,12433,3492043,21379,66169,89627,0,762049,0,5849,2973511,0,1042949,0,0,813070997,8851582601,844087,3458573,162623,36644801,57076249,0,4679,201439883,81043,7312880681,60473797,0,2795387377,2087,418239034679,4554933319218288943,30565506353,6473,3389,18006181329893,96081921977,2767,1190084669,440081209,51977,265112087,9907,34031,46307,67619,2990783,7882009211,0,21031,44656531,17137,10135134623,0,27599331673367,2927,76463,122471,47483818757489,4153,6719,346897589,39887,20071,48145379,3532799849209,2737639,0,47431,2525579191,123134059823,737857,603689,0,17214809,0,73655651,1258291841,7640837097484597,0,3841113869939,5560385453989,2857,141090445709,812920751,9329987,0,2911357,671161]),
  (336,381635136407738509489012231671581051036844379464553,1847,1848,[6451,0,0,1958050771,622875349069,3632306017,761633,1184243,12941,125219,39727,0,3049,0,2089,2029,3476741,7211,14869,15217,3150031,0,3299,25548431,624229,0,18044717,76715227,3368374453,93949363,181957,39313,6783971,50796377677,153043213,1346539,3143318527,0,219054709,9839,1975153,92831,2239,9067,135829,23833,16363,25163,55399,258809,3984809,5009,254209,3719,359719,38662157,280681,38303,54371,6857,395677,0,2581687,35327,171213607,0,137251,0,72417626717,7917487,2713,11677,584403971287,77963713,0,32971,0,24223,0,18089,33732379,152407,15629761831,733226513,3391,2357,225115272373,2083,0,0,1525501,8693,5279,2423,5670219962089,585274958011,25583,232199453,0,0,14173,55201,53881,1391072533,11232155549,14479,4973,1013431,8870322841,258551,9851,0,335921741,33589,20011,232963,27851,11497,126359,0,10429,65521,14177,25621,583081973,10301,2843,0,40351,0,6632537,1683491,0,57487,71761454928481,11566249,0,0,15089292121,0,17449,5476322567,8527,26404333,1204913236803139,518003115631439,0,5816683,0,34763,1710077,56503,7877,2263927,736741,824995580008597,62783689,0,3037,2531876273,2467,0,23473,885671419627,45427,607909,47713,5849177,0,24979,7649,67962247,7151017,17597947,22027,63132959,10453,77867,117841,23917,384581,21157739,43781,12923,205063,18740713,5158189,5972689,331067239,195929,2269,21649,737683,12038017,0,14394049,0,0,11719,8861,0,12635587,1071671,1111130093,11930473,0,136429886167,496289,1131701,9341,23813,3559,74159,4021,1627187563,3181,107071,5239567,102559,494973623,0,6173,31771,0,204749,468719,50614458463,37811]),
  (337,75311515601011746100782044211458431053361982922671731,1897,1898,[0,33311,3876179,5077,4351091,13421,2053,2620847,10357,11827,5981,6712697423,60383,438533,41413,100990829231,0,184901,3119,0,119101,16661,519889,10337,0,1877609,999199,0,3049,182693780105983,231325276313,16421,15091,44820995239,90911,2692709,29423,4093907,43457585189,92951,67927,54347,2731,770811367,33199,5923,11447,24678695807,16765289,5623,17672913829,0,5399,4155997,19289,0,0,2143,7687,554152223568143,2423,31346427459367,6125137,1309717,2027,492602083,8259019,14303,57458461,9377,2267,1082233,16361,20339311,3779,6229,4561,3463,0,4022567,2819,144026999761,0,0,3181,12511,1742771,454516427,58237,66939876179287,0,1929563,0,0,0,460157,865217,24731892557,0,0,0,6648669637,1091477,647334353,162022363,0,0,942869,15891347,1671347,8295467,602801,2429941,2925641,11035303,6869,305759,271383138673,12679811,649534447,0,18855398363,58431746547323,1847354107,170188451,31321,0,431247259,2315045849,5651,355339150918783,9181,14051933671,601767179053,0,22111,56713,4978233331,0,101803181,1807314401003,7079,8475319,2814697,59119,15737,1490671159,236881,2351,349579,0,108007,0,1381721030401,156608617171,30740851,70079,2389,84653,0,6129248479,4128370733,0,93179,4273,283138099,70945189369,0,40591,11353941313049,2087,1673669,0,272423,0,14957,143567,195341,9199,0,12277,3631,10037527,4027,13672619327,0,0,17341,3667673,6619,3541,7103600111,3253,207619001,856006061,753719,0,136897124321,0,0,4051,0,902119,2671,13122437,59051,19878319,3187,24949237,43961,0,617987057,1712589173,458129879,2011,1483331,605194013,19891]),
  (338,889634254774775631708948692963628658556663055143,1803,1804,[596039882839,6734879,4421,2168549,6757451,6480095646251,224171,0,1094878619,147293,1872943,63361,2311,243517,0,8178011,2625036670931,3709,9997903739,82757,23744107,896097044989,1145446241,44533,0,6911,2621,4603,0,762809,13993306231,179066247487,7321,0,3469,176021,444015254569,12011,37561,1560817,23081,10993,6793,0,23586471353,26166109,8634253,14561,17399980603,76679,173497,7951,16510786249,2776421,0,4957,10889,201055163,142862003,15817,619700399,80429,37159,53455547,2801,3210293,11657,19801,580549,2909,560313006457,724673476039,7229,0,0,780683,7924643,245321423,19441,4542645203,4507,352309,0,200201,0,42607343,3566340961,0,94153,114513975691,832259660341,88220117569,5051,0,79576583,3931,134923,26113,1161313817,0,0,0,2539,6323,1898027,0,10067,0,1011671,172993,7297,20789,212855183,0,28463,6101,1240777,0,20939556482213,5281,1731227,25303,0,71081,2334460013,136481,2861,18576082391,6271,11699,61987,1745511191,2313947,277958701,659072321,19213,23357,3000377,169471,35923,16686191,0,2245766113649,7589,0,26122609,11083,0,0,0,3947,19559,22073,121386623,28590769583,6991,4723,0,11131,10015234849,0,140629,241139557,16633,45359903621,29159183,14969,5479,281159,1750913,20563,613230979,176797,2437,182083339,17707,43648343,4349,170335237,2267,31951453,41227,23537,9491,14653,939345014473,14947,0,10391,19211,4044455897,0,22549,2179,2351,11939,0,1552567,3485197,0,57041,2141,26026157,110332241,60623,72203057363,2797213,111590866369,17987,2213,145487,0,3449,38569,3005521,1293931,0,15919]),
  (339,4545969681672805996876521839824234250400308640079309,1862,1863,[33911,11047,14221,4780429,58788053,65894657,253047239,280501873,45377,2997859,874076778013,0,198391,0,6197,0,21061,31771,49380593,378503,16949045549,942091,53887,533600874491,5531,12509243,465349002617,14563,5849,84127853,534283,5692409699,154927,3163,3350351,16253,3019,27961,5581,15537901,12593591,9871,32522669,80849,18016759,32587,222166228861,9081599,0,1601749,12757,36037,38639,0,17929,13229,11863,40291421,13709,124717,3299,2953,4729,0,0,253427,3709,4637,2609,7717,0,4831,223543,0,0,0,2339,29873,20593,124572992431,6168061,2723195747,9654563,1454899,53657,6304999,4621,12091381,575931311,12713,6813536293,3780929,40591007,1136741,30389,255779071,3623,3060081185389,273061363,243709,17231,0,2089,68920361,659939701,70199,27701,1602907,282827,77479,43501117236911,1869719,34439,15522323,81991297307,664117,6627287,59263,2591680781,583543,6761,20753,10064917,3852472801,0,1003635707,59199612413,0,8544453165667,0,6529,0,0,188687,49595927,2153369,12239,3613,130096024451,3527129,214831,3761,5441,4687399,7151,285455773,14603117,1581737,0,323131,7911193033,0,497079889,74903,11083,3433,540181,149579,30257621,8713,474307,764999,5233,13147,176123,4003,9383071,1104346487,2377,4483,14766769,533572603,38167,55073,3673,521684519,10369,0,0,3001,7311463,0,9661,2447,368327,4363,4190863,172489,582721,5607356221,123252743,61257199,31391,33029,38320459,1771458817,6277,69056651,513869621,376099,0]),
  (340,1236296242565169685217830799194453612548614515813,1824,1825,[1404736679,28470049,122120177,2741,7931411,5431,20771,336247,1576879,4657,7699,8431,27581,40955293,70379,77237,2083,90071,2551,4001,22332691,38117181121,10091,8339527993,3583,568439,8681,10774343731,23559326689,27431,8707,125149,0,34253,3104459,7583,15149,30700874917,0,0,20593,601039,571204787,46093,10163,4810019,3863,1163137,4729,0,1097559191,58067,20261,11681,0,5092183,29173,17761,626033,2017,13360151401433,106543,46119167,32031541,1821371,8221,78864529,38449,3739,190495699,4637,9403,15390940149523,42402302693,122399,174877,94847,1063627,67841214709,15263,31541,0,14126958701,0,380753,6427,34672621,134867,19933429,24097,9011,0,106537,475669,252650369,5909615977,62701,0,6997,442450577,3793,228916205659,5758817,412463,10909,0,10633759,77153,1841487833,0,0,35027,21161690881,6039707170099,4229747,3670834649,799524889039,47290184477,4073,2053,980448121,0,124243690463,102191,7451,288913,2729,138277747273,136217,0,208993,6380246347,8219,68531327,1912643,13893371,458977,12497,30881884477,418408914103,2347,6277,104681,25577,31649,24121,14683,8273,27653,583659757,17681,0,0,10931081827,240943,232597,5563,1456171,0,19708977719,13907,426905641,2281,0,976771719883,10177,62417,6624727,1911243101,82031,15324571243,3282913,0,3932445707,10949,5154559,38407181,7517,143398471,55673237,12479,47947,97018397153,661513,0,709927,412558307891,604690003,0,7673,20341,67411,2916305137829,194523179,186456503,24007,0,14951,8867,1466441153531,13313,0,242621,25943,20912149,705863,240853,3976261,8719,22973,0,61082011519313,0])
]
set_option maxHeartbeats 1000000 in
private def gaps_15 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (341,526005285606870504186984010030552952616329989744366919,1903,1904,[432227,214258823551,0,0,114060559,1317521,40169,3137,70507,444379829,3079,1389809,51637,8677,77431,101923529,247087,64621,208837,122921,12211,277897,22818242077,4145191,29077,400849,602779,12026065663,12713,3191,2777,227511127,136587551,674771,37028084839,5818247,73013,100937,9302753,0,171671,5840309,0,8291,23531,95904493,23231121659,904577,68281,5888923,4831,977923,2663,128833,20411,192383,2273,7098271,154078531127,0,27281,4608552866777,2213,2840657,3089,98041,6229,0,12497,12973,301290149971,2793319,184580371,196541,2089,0,8233,15368987,6469,16043777,7873,0,35537,3818412989,0,57798359,0,0,9385553,9833,106659601,45766681,33617,283121,5393,270346268617,0,11330773807,243703,90675451,29729863,3371,3469,45503,0,15375188167,11971,12907,0,62168489815581913,542093,54675393277,46035247,23027,3491,0,27937753542197,65111,5298757,124277,0,47579897,64037,689317,0,909809,12714568019,5827,197161,163127,0,4679,0,0,9749,2053,1580770861,67141,0,20809,0,81114987103,2439604789,0,309193,40041811,834544106219,20521,2940437,6509668007,9040539139,102284881,0,78159937,0,269441,0,46954152533,114343,0,3559,958367773093,37561,0,0,998162203,44313031403,10126861,27488899,22742893517,14061158875613,0,0,14149,0,6841,2453179,28263233,0,254818891,720144923,28019,0,10939,152717,126751,4556891,2075599,649631,0,0,14503,3803,0,161659,0,74827,13997,40065359,14341,30841,2939,3709,408913]),
  (342,52941083093487340267697967901175525687309434670656757,1891,1892,[29599,2251,27179,3259,9257,3491,0,9689,16650273299581,7649,650574998191,10079,136546229,344629,2347,0,2243,4357,0,2339,94273,2417,679138739,12347,90397,2857,0,3229,378294559,18269,478571,1955251,0,8682659,11279,19661,8431,22730119,73026529,6612983291,32445184477,12923,678343,20678513,253738031,970469476211,30757,3807869885327,2897,78419074357901,0,195253,34327,70051,462953,2309,290243,10169,5563,3139049,28557509,4523628259,168481,1520777,0,9187,290141,26407,213357490231,2333,34261,222793,848837879,57917,84547190099,356990681,60029,578093,2677,3163,148229,40597,48273794281,14423,4397,11576401,1104179,0,0,47138167,789411630212081,4021,4483,15803,6199,170231,284091121,4133,0,51827,29120284397,52541,2237,0,4166698033,653267,14796907,0,990559,38609,0,0,10732740990527,88969,144851009,61613,0,10639,17389,101749,15915671,3617115151487,0,74177,50153,135319,126456703,35059,35923,1921494778991,73948159973,0,1115683,768049,0,3361,47627939,0,0,3803,4520648765131,249427,0,1125209,4759,61469,8011,6751117,43567829,2151817,17957,26585831,92033,23601179494369,44273,57223,326044907,0,381149363921,39569,10457674607,6827,0,0,3121,2069,510589,3165884299,17789,36899,100234805131,0,13679,28999337,0,25031,278807,0,0,292441,386339,3134249,2053,1297631,10037,0,17881,4183639,70501,72901,483715121,44537099,11617,69263,9181,97254403]),
  (343,49206718370629257362812048361923870899762707216364073,1877,1878,[564533,10499,3157665521,68213,296587,6399664763,2081,35094797,1940597,0,0,5443,28571,12713,3557,5167,20316229,19699,143519941,0,2467,1641840587,1197067,0,0,43573,84670349,182179,1242898598503,1854194687,0,98188177,202011917,4079,6469,32603,2393,33629093,22063,7912867,662843,0,1047859,2269,28132130115227,351011,3797,0,0,9619,0,0,0,241545310561,6763,6653,3323,2409269339047,7561,3329,51907,132527741,1742989,3187,0,1809671,0,2593,27179,2657,242147,0,45867631919,3923,69857,2459,0,26284777,13907,120041479,0,2371,3907,0,122527,90571781,36913,42379,189851,24683,0,3313,6337,0,0,4973,31466387,13075040653,29889715656085072195663,2083,7714153,4813,4495541,79423,8647,4957739,2689,5519,4129,206369,42410741,1450828841971,10463,361903,177957686393,3489263,20297,133979,0,0,4691,6659,4559287,588485001697,326228384443847,2341,5003,2456939,22339087,6685543,6569,275943331,3271,2447,4649,701960813797,83299,15806339,38903,46670907852847,341121863,17033,88379,7589,68059,0,0,262553,0,0,414511079,29759,55921,18726245189,4574767,0,121385569,0,10601,0,507103,2687930341,23475143,19583,3079,31319,3957769,3939753513559,567374453,66590359139,4182689939,920858340499,35642329,3083,2017,780343,43649,239527,0,417037,3137,2063983,0,32029,0,1215484006039,501719,2907120919,0,2903,8329,0,12421,2754380021,1164327543227,162727,4259,12739,0,1310184860041,1940483,2297,665866499,0,3950383,75262123,91420961,402361,22643,36583]),
  (344,51451499412052740156951718626282623358101511816515453,1885,1886,[20029,2749,8503237,0,270583,62191,1990123,77543,9603107,16223,4057,5591,2039,358427,16111,398683,34687,507322763,343341443,74890367,6196521639719,21535798393,10069,1699307,0,0,10035343,269387,3118931507,20747,0,1374349771,602717,18056317,0,70039,4425533843,15091,307962881,11974499,111091,41508023,894425083,0,0,3936137,5347,20947,659678563,0,492251,115589,467625229,157523,6961,7808756161,12731429,307789903,5154239,2986952743,0,3911,0,327647,35401,128147,44906803,146059,5231,0,264935831,57557,0,0,67231,0,3593,4602341,13631963,14009,0,2086079,27067,864299,19157,0,2379569,0,6841,20087773,16927,254578771,36606391,268783,402581,3251,0,15241,0,0,2907143,0,6089,368442077,11657,0,24989,655247611,2591,2616277,2003,0,3354642833,3691,4953451,7879,0,84247,0,2107289,0,333233,97987,80221,511237,0,1163759,70957,4397,71263,62469553,55615673,3529,2437,3324234279061,230309,2909,0,8597,18723251,0,0,0,2063,0,355867,97205573,152982329,7753,52973,74929,22972601,5021,83921,1855988828861,8969,109819,1086466305179990844019,5936224741,160079,0,15679,33037,12289,26777,11997778939,94603,4345903,297191,24495637,124929766083037,10830227,8423,12611,1438181,3438684342463,3239154167,5638067987,0,450881,2251,1441949,4153225357,14251,0,17839,15524563003,0,3783797,165391,27827,42293,2389,444278977,0,7972326059,16361,1110973,162220064779,3491,11369,10267,144341,132409,0,835097,3673,4813,79359262799,2711,4457,0,4937843161]),
  (345,1444609118341014841031009747805006052430218702064977,1856,1857,[3253,4951,43283,0,8513,21839,34515924629,1305697681,0,2203,0,46181627,2293,6481,362357,3257,22147004147,2095182137,64237,49559,44694145621,186773,292717,0,4933,2309,7505643737,0,68414233,10595579177,495041,2069,26701,9177549817,0,0,0,152620453,3341339117,0,56681,0,27764843,16240657,0,35381,8431,9413,0,1029383,46304983631,105727,7669,500239,55117,13176999361,13859,490251904973,129113,999449701,0,8699,2551,1915741,751193,22063,7417,9887,2731,7848559,19507,20731,31089053,0,3517,96461,266380847899,27789515687,19501,0,3413,58537,970423,2740597,59809,9323,2029,2437,17960981,36584343902699,71761,4903963,14081,876431,2969,0,20753,0,0,130099,95603,271573,106187,181451833891,1884607,124349,0,48481,0,275699,0,73449227,3453757,9311,175327,7789,6791,65479,0,317054799181,3643,4861,4274591,0,106958107,0,2467,14447,368318077,291191057,3437860833361,102461,623477,28431791,2521,448575593,1400093741,3329,11242053421,1276301598653,18253,259353977,13877,0,0,2181965149687,330199,0,23687,5003,3631,37529,4439887147,168106719227,641429371603,0,25141357,32237,8599,34061,0,4057,735719779,2631281,47353,28751,1589363,1177164029,5153867,2671,4507,7188007,6653,14419,40108979159,7481,40387,0,4439135722271,0,28163,3769,12128639,2228351,2687,0,77797,195928055131,2543,0,24112499,32653,743059,6151,341205906617,6648269,6241387,9161,16427,10534243,8165813,9187,1126978147,0,2600837,204781,0,0,0,19687,3215543,0,4349,105953,7703,39359,7211,2131,0,32029,2099,758651429,17569,1936066057,4327,557840141,224656661,2244653,8513303134309,5281,54049,65150417,0,0,3061,18143,3815797,2693,46751,6047,25741,3881,196522129,118415963,0,19575763,57493,18521,35089,13490303857,98387,1135111,2505917,4451,82217,299113,0]),
  (346,52985016627999854126736512400645213890058753450594259,1893,1894,[0,0,0,1074991,0,2843,9672727,29231,24315014783,2998363,633337,0,833479,6043,3299,0,943073,2477,118457,421659569,146683,0,7481,0,11261,432479,0,3349763,2017,158663,688861,2731,4436947,0,2099,52973,68239,3769,562613,451313,29039867690565731,0,65951,9548563,0,7934763601,6029,41593,667697,4789,266759,3134213,8434037,21529,2389,29297819,38569,5651,3102763,59768879,5838764969,6781,0,2557,7247,5639,98993221,0,2729,50363,40423,0,949381,65011,0,79811,63311,23415331,2971,1080874658407,3727,16633,18451,3229544729,2462327672971,33647,3166439,5323,4287121,147937,120881793707,24991943,4679,21081493,652879483631,40756719919,3257,4813,212440743947,1783813,0,0,354689,5437,199697,100403,5693,11789,3313,0,302171,11035995983,63907451477,21377,0,23250793,4261,237319,2876487343005361,0,2339,30884553151,0,1446732041,2239,3067,90173,0,0,102153479,2090441,0,19403,359063,0,27158143,10093,15859,0,10752189809,276175531,0,58169,2113,0,0,2031996478063,74634377,825329,2661137,67289273101,3332363,5237,1957639,313471,0,2267,1354104487,3947,133076251741,0,0,13911847,6128257,3821,10153926119,16811,6581,129083,153007426021,26306893,14771,20123,31357,3929,244721,19793,7814293,11549,122443,7027,69088792033,7489,3061,3209,50140927,14827577,43759,1799397773323,132820525933,970029167,1504421,8273,3361,0,255297883,144511,25633997,2767,27691,3191,12889,3443383304267,3271,2836619,1012147,863593,303473,28410745604197146989,2953,197921,9301915127,6229,65062869479,0])
]
set_option maxHeartbeats 1000000 in
private def gaps_16 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (347,1629059132143782156335876133290119893552835593742569869,1907,1908,[960677,68528934491,318777313,42533,12799,61343,0,24979,20405137,2593,6791383,4111,0,3079,60752969030723,1178278943,0,16619,20183,0,5821,113723,72481,0,1266107,0,3780047107,38092884926561,23484427,333647,2704813,3114967,0,228049,5066810633,9613,202637,34631,1229443,177091,1039740929,3284675087,74172031,370793,94709,21787,147091349,43212629,0,215796923,4679,564989,3691,0,65867,616111,7603,0,0,0,32503,0,154243,65843,1148971,1043047,10303,10474733,162293,17482471,33637,5669,3739,950647,2777,43777933,19727,0,5851,11813,9161,127277,4733,0,5657,0,311038979,0,78241,2990401,3169,13757,7643,8150453,2903,222311,28307,22224149,86950967,280541,3578000977,221549,13416482724991,37126987,4953313,2707,262081560229,2297,0,3533,1265861,1476961,237287,9133,0,2917,1783469,3821,2551,8000637803,4649,225257,0,30948997,212423,10667,0,108485387,15349,8803,24917,3167273,4229,13098634499,145381,24697,303143,2478222577,205477,510691,484171,23316823613,0,0,2833,937187,2281,17203,308681,17010307,57601,30829,52639,0,6653,4117601,62473,22961,142567,2377,0,12821,360287,0,73869799,179719,179617044067,4759,32083,64951,18097,3989,826349,151403128969,3109,31769,0,3192138909709,0,79147,111493,48221,140449,28349,0,0,11251,345659,42499367,22120386709,32983,328981,2357,26849,43874630627,189517,3389,125311,704549,106661,15161,8849,62053,141772441,413521,194118426797,4294681,156548527]),
  (348,39016375878267012857031009747807006000009657751793083,1871,1872,[347759,3974611,279815737,1439329,890933,0,3154267,8011,146389,8609,2591,3787261,2671,57878966133061,9931,8753,603431,4049,49891,31991,61471,130517,31337,1822165061,11299,3433,0,3863,3761,0,15817,81967,352116319,4831,8620049,0,94951,2794117,0,1097069399,0,293257,17994097897,0,1606859,0,5413,2461729,14983,9649,12437,20327,221432406527,5107,8831,939912683,121523,15041291,101059003,14107,0,20549,1040651,17739350771,9403,25011970097,58313,5082281,0,20509459,339117941,534931,35573,4943,53432263,177257,12041,2854337,3301,21407,3467,411556391,13063,3797,481181,577399,97950649,107978263,40343,2917,53129,0,1038797,101489,384343,18679,14053147,0,0,3727,325660613,0,80958457,30491,2753,1751023,4079,0,24917,2293,8963237,3218843,194696147,249653219,6183829,233115671,39113,2423,153911,16567,65563,13564931,0,21027367,35437,357817087,7177,980071,65881,8069,5437,7945243,0,155783,11717,75707,9144259,0,12315461,35285945089,21737,886247,1867823,4567,4703,430436880607,0,0,1094573,193513,10453,0,364891,4019,45953,1273367,16189,10739,5839,483031,0,248447,24697712189,44909,13793316094799,4349,14851,0,0,80255909,211889,0,45697,0,2724151,0,3163,36705569,70366960199361907,0,7573,1380277,350249,29825245433,14869,0,2450291,3247696339,13397,573431387,18174698441,6019132909,41166997,0,5279,2297,1421269643,0,0,11003,1343257,100207,21728183749,147304144157,0,7758253,12052283,0,2416782869,6791,206651,18443,1188204011,2833,200779,65633,51071,289889,150343,56359,1496140675199,153319,0,958963,53113232699,0,0,31849,6761,79561,5059,2011,549643,25170555373,7691,3023,2233576643,0,10181,27953,3271]),
  (349,49221743356922831989981050456078615730741411959281071,1879,1880,[7193,7001,0,4113521,2814952061,0,14983,6091,3960673,33347,5657,7043,0,4327,96233,315375187,0,546109,0,158507837,111271,1870411,6184499,52757,12001574548927,2674951859,654089,5441,0,123833,6988260977,0,104761,790753,15919,640793,148361,50599,0,15313,99377,67619,47459,152851202453,0,17981,574373,567082489,122263,19082171,5018341,117294701,3967253,3169,87443,3779,1684389857,5813,835739,10631,122799239,5113,8508103,0,6299,2029,26960304667,48079,14107,5140637096217823,8921467,0,223007,5563,4479636142753,5303,58393,90615893,4213935043,167633,56041,35153,290249,475583491,2441,2559783979,12107107,198337,0,35926228972649243,0,44788067,1212149,75703,476754937,7561531,0,0,0,2545861,721733,68807807821,200683337,172748749,35201,57241,5536463,0,22692854167,246613,17033,5231,1846153,136261,4079,2027,0,4001,10903689991,195822343,4723,0,193151317,26647129811,40844892289,0,4973,29569,26489,135829,0,29959,167843957233,1057093,131023,0,10592053,2539,462887,11831,2004091,9435059,0,331360688677,2511499,39119,60299699,4943998991,6959,46499,7844351,164449,4013,0,0,48751,1677583,35393,43119287,1454464097,1390066793,30553,1270675052579,53857,147289,521281,1734203,10607,4091,6763,24996583,7354427,6833,992141,4242193,897746831,11867066977,1368529,13520179,65309,255499,21557,10883,3001,3313,81086011,0,89833,11213,1073297,105967,825049,88998648317,26813,2310559,71310151860553,1390681,1774609,129581917,264041003,2683,0,25759,2917,0,19843,403526372863,103043,8543,733067879,16421,119600534167,51973,124759,398423,48413986487,122173,3626780011]),
  (350,2332826336777477263459295873908862214789353107522044989,1909,1910,[0,1979617,10037,6022087,30225583,12329,1525783997,0,3271459,16451,306589,2218759639183,0,3823,910691,0,4021,387613,1270756998487,0,34273,0,22277,20341,1979683,5939743,2551,225012001,0,3907,48867773959,7129,8263,80489,3229,5978069,190390877,34778327,7217071,28429,223469,512843,6293579857,0,0,13870579049,44566397,212297,0,0,788903,28537,40140766068349,28099,7896757327,0,0,33941,0,3761,0,2557,177787,2677,2531,37997,16726621,1701209957,662610413,1456393,4747648649,306913,87701,1411472267,10009,2081311,3259,2617,3889,9213798323,13751,0,0,0,24359,52571,8750101,21961,0,2887,0,6961,0,5825947,0,0,0,8069,406253,3191,0,11548111,39241,8210063,704357,3170983,98563,176047,3558011,12020083,0,7247,3571,715504516021,41687,78577,42719,45119,1429531,554041843721,828449,1164402731,0,1674161,14249,3609479,114319,20842733,7237,8783,158444899,22287659,3011,141659465969323,2671,138380809757,0,2053,388937,16137212873927,18367,2207,739813453,31991,137383,138956623829,2707,3607,0,45109294687,50051,7621,170169289,5669,32479,29077,24481,5632476659,30223,3041,170099,58831,2287,120041,852563,816887,8305519,0,10588529069,0,0,339772633,341729,0,182111,15913,0,1184751809,3739,62869,97725907,655905305567,2657,174491,613847681,33211,0,2351,3433,1276571,32308403,0,3603737,541798639,9371,2027,4129,155797,0,3581,274171,1911779039,0,0,1792381,35759,371447217829,46823573]),
  (351,550910431878605267091543478423191608444660002019571899,1905,1906,[3388774915859,77001073,18481543,5227,3863,46093,61414051,68141,0,16927,2069,8612413,4733,7701769,30418027,24229,2758589,8369,1130712353369,7159013,4243,3851,1806903457081,12809,3691,6947,0,0,1717637,87121868503,2767,3680987,0,17359,10753291,11209609,37693,4409,74048011,21157,13721051,71569,0,0,92115070651,25331641,42473509979,145133789,0,22796633818253,0,2705519,2644573,1571387,13823617,16251209795651,27941,2017,3253,30910710577,34715947421,386543,937813,4793029,22469154468417257,11251,296627,53227337,76188631,21787,32497,2621,58711,1869293,16061,382253,2725823,134053,302189,2063,12721,150072160529,214885789,0,3301,418751,6619,0,190379309,2689,8982724067,19037,197495377,9811,59617,2689997,0,13927847,0,76943,8990573,26203,14723,679319,17569,129457,10091,79847,0,155339099,45077611,0,326159,0,9769,19273,0,43155773,408167987,145477,0,10657933841,47460272401,3995449,294219647201,57601,23813227,664962091,2671,2053,12541,2369527,9689,10837,2565103,13398547,20261,73369,801817,3371,2099,30395929,73277,7235224421,0,2897,857653,183677023,65494579,2917,0,39631,1197827,3833007107,471817,880571,3629346647,16657,145837903,468773687,2717287,3847,381621624947,64187447,1529459,2293,310027,3609959,241335557,15661,0,2633,3217,13421,23308067,0,568643,4751,82429606723,688637,0,25605581,12907,0,2939,1178087,17966353,1516486459,0,0,4253,0,45371226281,0,5527,424679,7417,1797686837,40801426116613,7537,130084027,0,19763,442536119,8627,10037,0,864169]),
  (352,8733811645031579746044332809211218431055221411240068767,1920,1921,[37022612194969,2196539,37693,19553,178657877,16422089,2801,15733,0,151177931,14723,7643,8753,36624559819,3019,3253,0,0,27751155310079,108413,4139,82237,3885330175019,3511,81049,1533503,2146904608031,18522139,0,251417,7517,142756337,103279753,16396650007,63073,2621,77687,22500857,125737,8681579,5521,20743,0,6991,137251,5081,0,0,2608471,4281086261,0,0,7362533261,3499,43403,155567569949492147,52168279,27221716169,9431,124363,4348621,644593,614649389,5879,0,114859,2194531,101361671,9479,5976679,11096017,4441,13147,5108423,9689,0,1375639471,189671,34747,4397,124157101,11287,52859,10091,5669,10487,49331,22133,132194569187,63342619,403176707,46663839853,10616470919,382256723111,19927,2341,10597,139324057,8855279,0,192246667,157769,4703,10005777109,4523,143677,12689,39569,0,5881,6609023,81400639643,40193,1794293,2061289,2910217,62039143,237078133,295513,4723,198257,0,0,173477267,295283,21557,444325997,4726457,3607,0,143501,29387,10981483,0,6379,58477,3463,5254231,0,245899,60937,4363,11681,3011,0,3659,392911,10111,0,0,8539,7681,2767,2591,0,17977,18621017,5717,5791,22453,26263,21893,169891,0,1582981,3674106959,6666946957813,30289991,2111,3643,170759,12507932881,513769,3691,6311,0,1472687,28463,3181,2113,32507,2267,1064671,1601050153,0,129944671523,45589,2371,2843,3637,7146761,1527359296777,2789,0,86131,2543,801557,106937723,3121,3167,114649,9901,6226336591,2153779,3739,516493,7867,3491,3219767,0,4229,3126696567331,0,2011,76697,4696271,2137,4643,7159,8700104107,2897,283957,12068383,0,0,6163,3533,8363,2143,12022481,202063,558319,0,0,29819147,0,0,132301151,1792642427,14293,0,0,2099927,444928747])
]
set_option maxHeartbeats 1000000 in
private def gaps_17 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (353,1711644233161501114010404713804007052209574105196299,1858,1859,[99607,26209,117811,506761222897,0,5309,425603,174067783157,0,248818133,2711,153682037,2712915613,238939,257797,9242356841,0,28961,708641,12015769,0,218951527,3637,36950715541,16529,2017,4008097,36887,0,4721,3337251403767781,0,102071,96689004443,9041,45077,19403,890801467,4091,2477,3769,483318169,35897711,3877,644753,11027,3819995141,313665239,274856707777627,44041,9533,2557,0,25889,2891676929,0,6469,8175319,597133,4817,3257,78684953,1136303476591,4129,3582343,880247,8074427,7858299619,2083,1452990361,5545447,128621,10530175394747,172031,5870083301,4999,448295251,399493,475252410293,0,47497,44674360901,86435861,64904417,49031,463766861,3643,21817,44381,34757,5943162223,631229,4337,57065756528321,5413,527898677,29129141,10590071,187573,492403,7624831,2539,531229,22777,26407,0,48878593,325439,1345583,0,0,7968870713,29201,41508641,920077501039,0,56909,828977,5608913,149197,699723763,1206780076921,6470801,31391,6177887,2180863,27043,13043301781,9485183,38317,2833,31769,15352231,17792275283,2351,4283,6788443,583427353,67547,6242478533,9403,98856509281,16113649,3146183,165499074889,8809991,0,2772554083777,8367485029,251149,0,77106431,1419919,2203,8753,631273,7951367033,2243,29443,13469,0,484493,3511,231613,127727,7901,48149407,1625869033,26863,6653,7941457,14436151,5783,3571,77202613,3797,9887,372413,86371,19465549,0,19759,194113,148968271,13913,703107737,22632367,75418129,16693,11836723,348419,0,0,0,197101,0,2803,429294209,6133,0,2713,127195801,145197233,4712783,106867,1222279,2663,243421,846801563,478399,19081,16219702345283,12377,0,5813,0,36619249,8311,19469,8291,15619,21252047,0,67247,15762883,394865623,39341,37689440093,2530261,9857,220687,49346961217,0]),
  (354,51798285608209378241402406395644148570633158511912699,1887,1888,[966609878909,145703,6067,24588002139341,4987,210487,513683,21089143723,14009,13913,6011,83896823,11024129,78716142731,3966107497003,43934263,0,8814331,2657,211987103,5437,271841,2473,12308327,5438639,0,5652299,12097,11597,97841,0,8369,73961,4533497,27743,3449,0,33995137601,2395873,0,10684031,45269442107,15161,37337,126199,0,64273667,656101655723,13063,4521119381,483077359,57706031573,347957,14173,875836121597,320687,16447,13613,0,2293,163147,3823,30859,140453,3413,0,3779,0,3313259,14298077,43057799,1659223,0,22349,223481,2594131,326449,1659769388731,1078169,18227317,227501,6803,22619,2347,10883,2609,236188181,23220389,2309,81293,448042951,41189,2269,0,773834681,2347033733041,114997,1392271,0,2683,0,0,206827,0,496477,2930137321,4871,72383,2551177,139597,734817475882379119767871,4447,391373,0,95329799,18127,792218347,21871,2237,36015601,0,12405587,84448747,362749,6469,4679,0,36109,0,2221,291217,282601927,1844607757549,10429,67931,376199,207121,5233,2113511,19801,85243,9342158383,4956269237,0,314777327,420866037841,18994677733,11657,0,0,10487,0,95581,11827,0,62039,6418981,13903,17741936629,20323883267267,0,273107,5399,4547,2063,30488742563,0,4587389,130259,2399,0,319375841,4139,864053059,3137,9067,0,117056227289,0,99593311,5689,19697,4517,46141,823468769,6569,990959527,1011460917029,3807743,3463,1176574034959,474498131,29887129065949,11159,566537,0,298679,0,985151,3257,1771421017,50459,0,0,0,634241,6724958101,13001,32363,0,11699,12343,5009,0,26981,0,183259,0,2027,0,2473057,236891]),
  (355,3496569934529504602494684338350730680438663897489425499633,1955,1956,[0,4679,0,6861479,1603601,0,0,15641,8609,8423,14231143,6553,0,2718846829,6841,5077,276251,4297,278329861,16998100453669,1124805607,20599,0,33686540357,19913,5471,0,6029,0,281889953,24267119,3041,8647277,5479,176747,5281,0,307361,5099,14613918443,0,11471,5011,164953,0,3851,82601,2554623204589,76507,0,3539,1076657232433,510793,45289,609138241,0,75431,710971,0,0,12941,587107,62761,15271,10789,82657,2912401,28417867,8719,14827,14479,4789,0,12907,0,47623,2609,0,25555379,3191,21391,5749,2663831,1408797850961,10141,16352503,124699,8053,0,729781441678669,0,0,37491599,0,18587,5689,0,39433241714353,0,0,0,0,0,0,4756403117447,0,158025187399,36451,0,1531331,564607,31567,1335431,1946647,18259609,18443,2579,22273,1006507,3851389,541057678103,1283343179,2221,9482873,8724304097,1461138587,12281,0,5477,48589,15194041,341603,77621,0,6312043,6793,20543,83417,29629,0,10853,7547,234534997,6689,8341309,0,1078711,733800551941999,2300301659,17281063,1728675079,2143,95152199,210101,38047,1381883,120349,3253,0,58945253,7237,2491943138161,669173,536023,0,1410546601,132269397707,1389459131,13339,263083,326939,19200287,8143183,197689,655337,107227,59467,101287,6947,56893,200381,198707647,25537,0,14969,1052172523,47755163,0,59529422741,9203,0,14717,0,678368423,0,4366123,1242662087,1026359,6841993,17098819,53765599,17389,11611273,56767,10201230217,606512999,3121,10247,2287,8803,0,2027,0,2003,4861,16339,0,2207,323567,0,21713,0]),
  (356,3999767528097017627639428564383580515640607719086789497,1911,1912,[365551309,53653,8677,81043,523959341,22671779839,0,4001,6076558082143,29852878870091,662287,111984779,4999,12409,3769,1926217,3225139,10267,3069271,186619,630307,89123,0,0,21751,72647,192775409,12433,230246371057,24943,153664297,2969,0,163272337,0,0,2945149,422393,0,492040421,21785059,0,2621,22027,10909,4679,5147,65981,0,41856158723227,3303409653919,17957,157747643,1321477,75683,0,4357,282661,762469529,68546057383,819131,30559,122719,25657,2909,1015747,3132379,3341483,88398696751,0,8539,52127,8878258549,24066803771,4143870580834627,962983397,53299,2725769,56999,0,0,2935171,4349,0,0,29399207,3251,0,1468193,91367,6263,0,0,392761,35837,74750957,0,0,3405841,44201,92269,10601,12281,130200484301,2557,0,213970571389,12491,16373782147,4547,2011,0,206414671,98571487579,294067,0,34253,164251,462518861689,734911,1497659461,427381,27509071,1251529,5532706275289,874682332129,96587,2503,7873,9806653,2129,3138561137,15259,1109363,544961,6659,24097,2099,9463,147097,2663,6022223,6199,3833,604829,5683,41454971,23591779,2039,3167,327133,4993,1339673,132965088271,26717,0,1471573,4986337,64627,3733,171077,2420471,18869,6871,7177,4549,250841,0,296482409,84919817,1069406699,9029,11887,13465726793,6660029,567499,1979339,1089677,0,37951,0,2778420457,292953531617,13968991,0,734021,1710791,0,22525494941,71483,47947,0,3345893,163809563,0,475637,932203,31327,2477,2536350254533,3109,0,3460559909,1767863,917327,32242997,2995093,531673,0,0,10984549,409018513]),
  (357,1279450955951865465351847807777521178632662151031,1826,1827,[0,0,44932155259,71143,2887,194003,16621307,20021,819629,19469,1140408796224959,252013,123786171817573,4931,64781,308615269,3221,1779881,10303,5869,7830293,789491,2141,74873,9697,9491687,10711,9743,9011,4363973,59522305765861,0,488041923557,2273477,12601,1238717,16883,4817,2467,19593400349,2961743239740179,3847,0,113167,2753,15527,0,864917,0,463576522133,11943795341,3539,15896821,8931493,168293361679,9871,5923,1091863,46133,11517487,0,16057,23879,20177,2233298956822679,28601206969,3271,204667,0,337870259,2311,1202939,12608297873,615971,0,1247546557,115361,2759468096953,0,17441027,2940407,5782627,83077,1072824799,2267,14172399243817,0,838112449,0,3449,33329,41689480751183,280845589,0,6967,1871713,871963,59069,1895008319,6687325109,0,3917,0,7297,1585258282087,3467,1262903,13309523,1090746245683,1748723,8720171,190823,0,83351431,48923453,3943,49794319,3741449,0,5942915831,11113,33647,0,27751,168626757469,105644758859,1760567,282349,26157011513,628636297,1404341651,1909513,171103,952823,22171,2699,37309,464459,84719,616904604118721,3167,1747891,19213,18438166628797,24371,992170893491,5791,0,84191,10613,3389,909371,92268851,16628077,5077,76907,0,48259,21391,883073,6214346676001,1016257439,49697,846689,0,36017,0,0,0,5398849,0,331970963143,0,4643,66161,0,16761653,1199183,0,629758163,0,0,258526013,41333,67427,6553,64932676499,7331,15107,305722465901,1596781,0,1500071,1169023,2145401,38689633,9421,156703,0,13873,0,1374367,73684441,0,79006999,1891627,4778098567171,3697,0,116167769,10506659,1950643,3757892939293,280129,4091,0,413923,28201,22073,0,3677,21101,0,479727704857,40897,2330462435801,25951]),
  (358,288428016057303078012199031091747606057057252033006686893,1945,1946,[9887321,7536790957,266971,0,1248781,13883,61749659,12323,73547,629339,0,0,1463113,42196861027,3517,39480037,5422989064219,2341,0,2711,2111,284131,151773148487,2789,6703,0,23003,32582186083,1567001,109253702797,104123,9319,146164927,63463,1627553,3163,6547,5675987,5077,66457,63793,35081,228757,69143,5999909,84509,7363631581,4999,43481,1337989,57208897,0,712493,35327,0,96589,13421,3181,10529,248020777,27883,8746300665860327,2287624957,0,1422012019,56737,4153,530977,390083,0,23269,30779831,0,0,4049,112097,8914573,4603,192757,0,0,59393,4549,21481,14442245443,2557,559483,425869,5939,0,10429,298819,1440179813,240859,17903,13278654199,223133,0,209249,0,38621431,401341,2089,8707,0,3128693741,0,660617,476981,24697,7307,0,9157,21617,3541,213616289,2273,0,0,23458166617,4831,2719,1775783,13121,49277,0,63649163783,86197,0,18719,60209,0,2024927938783,9174492557,9227,0,17623,42943,69151,3547,5827,612915031,0,3010913327,0,15877,2393,0,195967,3783047,30757,1082177,3671,107978702017,122363,6481,46307,0,6211,2849663,4201,7517,0,5807,24371,2389,316578995189,5659,43427,2280949199,25579,32866883879,59123,39344083,20071,5264291,107201,27673,0,80616751561,2137,120263555077,77621,30671,27241,10457,11981,3061,374018087,16747,9781,3721337,394367,3833,469439,0,1076046721,4139,2887,0,6037,1829407439,574258813,12437,11117,106669,21841,37550195477,11471,374501,0,3118897,4597,1020997,21977,0,5640090961,0,18637,0,6159115553,589601,138739,6963479,142039,11443,0,4297,308339451054917,228523,4796253151,12383195820253,809441833,11197,0,4089937,11447,4463,22277,6067,0,1177433,5623,4943,944706563,39372797080009,12068199709157,2048569,5592173491,33211,1399777,14983,2311,535804499,4441,10831,0,92849,4562707446391,10526888778547,0,2939,761140561])
]
set_option maxHeartbeats 1000000 in
private def gaps_18 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (359,128607570586332717655549532696444849625782344497288773,1899,1900,[663062363,1666616230511,613439,35531,674649037,0,46051,2003,40739,6510262714693,5572510409,9391,4597,0,2381,10267,14749837,2221,0,27673,10163,69481,4782029023637,0,3171893,125737,2141,14303,324053,104151991,53898631,465529,0,234383,2729,2099,6043,70891,4370279,104639,2684173211,18041,41440763491,181054106440177,0,164617,2843,162457,23563,0,3607,10613,2431636049,3911,27620926507,0,328381,893363,4580141,127373,0,155863,5693,87917,340183,3967,0,14173,31741,73960163,2081,8677,6343,248867,0,11177,16493,100981,14657,3583,5563,5737,4398421151,8017,37483,3167033,15561857,2191346449,0,20921,14341,3331,0,92893130374441,10691,3446867,0,536590927,1528441,119237,15679,35419,5501,2111,2538733,0,2879,25537,6459701,315005191,10267139,59215560857,7691,0,3780390343,0,2053,170844151657,2741,6367,177581843,20250661,110213310935323,665897,0,1317227,0,0,2202269,1066999,2456562593,0,28871,63803,0,3466901,99149,2857,43096048871,8689,39301,5702387,541935749,26161,121067,0,139335629,2753,0,0,0,303619781,18289,0,2300633018461,0,63270281,11173,8821,662559627467,268267,958921,110039,0,6397,846943133,0,1716343,0,12253,20183,673971257,846059,1921183003,12176371,2687223577,2281,0,41460924097,17567903,341281,4370789,5788441,13648267,2239,2683,5669,1632925291,6767843,0,253433,32099,0,27617,12489899,29633,1079173,16349,276767,0,0,1191077,2459,169657,1364489725223,1221328594781,2489873,0,142057,25589,422040765744061,5081,2273,5443]),
  (360,48558238414697762367942196275180307866297298788584971,1875,1876,[2087,0,1045078427,0,1971049,1320983,2621,9446741676269,2595833459,2545489213,4793,395642593,787807,14983945651,0,9341,0,124717,10138463,0,0,14778301,2347,6791,28743961,0,421303,31883,174569,0,6551,6173,0,25703,1886993,16521859,937384919,18541,3253,0,73291,230929,22571,124781,183707,1269391,1362833,592061,444857983,20389217,254491,0,15199,3803,451642663,9649,142973,26407,58231,3463,59086847,0,22483,24061,41794444379,1934287,23814953,298614743993,381943,11261,40591,4747357,48609073,2039,31206079,25879688437,19493987,0,108457,20381443481837,439252841,0,251701,187542931,13035199,0,352361,32611,14347,69031,281531,0,0,0,3593,39887,37483,14723,270438831329,701219,56294039,6247,203969,5274713,1348133,64091,44267,0,8563,181594211413,2063,0,4069782883,1949081,2543,69859,4735189493,66954553,5716253,10627951,25943,2140459,14071,0,14249,939091,3511,99173,3067,80970940003,1000861,227192906819,853819,3187073,131354195657,217937,6587926535693,131352731,3200423,0,8839,28589191,1048573,17327139871,3559,7057,195967,68847480461,23027,10744387,229766093,616703,415427,174391769,23509,2348977739,104623,0,25801,795203,82546952951,0,0,29873,10831,0,1494769487,23167,3911,4707149,49307,6011,53453,2579,70481,1755599,14771,2251,4211,7121,10949,0,2297,7723,46456099,367667603,6287,20807,8678941,636319,3121,0,0,743833,0,0,13487,227377,362851,0,0,16313287,107761,18803,2313539,8713,20510167,16421,0,0,1417751,364291,14269027429759,34403,3833,366563243,992417,28303013,2431007,0,20707]),
  (361,69940873625113107198098676702664603323386896050373186573,1931,1932,[0,41269,0,0,36901537,125017,2647,367831,489901,1332120145757,0,561668959261,18199,2203,5653,2083,22811,4239650251,696691,544726289,0,5847060463,2011,652543,2659,141252453887,1928334778141,2309,0,13313,14411,19577,41623931,0,7158821,12456517,13309,0,50033813,61667,2161,861589,11617,6590257870123,0,830812849,6203,0,18706829,12343,0,3727,612113,457013,102251,781307,14524879,19391,2213,12451,7927,18451,33577,34717391,2311,2730844215569,2687,17743049,9649,25609,0,2026871832677,2789,232153,18742547,1151993,3187,47951,0,0,5081,2965177,0,2457967,217830589673,2155200791,924979379,5153,133811,1194971,9521,2031982921,64918999,0,17123,45861283199,19891,8597,9181,4127812769279,169837,2557,36523,0,195769087,2800397,6779,528511,16763,3001759,6911,92383,3395531,0,0,302573,7759,7643,0,35863,0,3469,18839,168199121,20237689,184364937109,2063,1304981,0,53597,0,115879,20402209,0,1661766723923,0,4327,2301684761,432458737,20747,0,179089,6679,165121189,0,6863,32789,89203,109063,0,4099643406169,31609531,14556473,217661,20071,3319,26211928607,4827721,404507,0,0,800315836222603,19861,656237,11587,4033283,603833,3119,103913,2953,0,34871,18413358149,899368842829,43086223,0,0,0,2933993,11698505323,6991091,120661217,0,499519,4167260156849,44689597,136963,37217,8089,20507,1331633,10427,13859,64451,2636957,2667341,8927077,730679,28323301,3306915197,32003,924997,12323,197552675033429,6877796864429797,0,181950116581,2399,9036162719,6822271]),
  (362,4216768439008180288781919226126703397357515588003178040571,1963,1964,[5192100697213,4708853,12281,0,9181,5527,3517,0,1426996757,555761,18304931963,38039,2837,1514897,0,92314313556001,406289381,0,28027983064295729,0,283676837,563359936603,434989757509,2267,22441,42953,69709,0,111641,294331111,10159,12413,15770873,61129,0,0,3313,298611872921,3449,5003,952962760531,1905599,5006983696919,29027,4357,59743,160751,494471,108503,1586513,35759,0,7103,0,0,83921,1747079,5252059117,3789122546383,3407,490033,15787,4902424529,467832431449,1748519,78479,7933,0,322829046352753,2572981,29423,0,11353,6108607,2447,9007,18330397,0,1397008819,189467,53173,928163,6737,0,43711,542853473,360953,1675679,8233,394055317,24659,825421,33869288953,59243,3269635799,0,1843943,55871,94531,2306864207,51059,15017,1000503709253,2551,2039,20731,105883,21559,0,11927,38944183,0,930499,2286797,3529,7641527,242686909,0,61339,28182911858191,0,29017,1039398341141,31290154573,360996066421,0,47695069193,1110401,23253679815829,61280231,8069,559577,2063,809423,14323,2918160276321883,0,1284083,59446999849,9103183,3467,0,44699,153499,43037,0,4027,523763,4767479,0,8923,0,3778894169,2017,0,2657,134707,3929,20399,0,25282021,29819,19429,13841,1660430801,1414904791,1080383,263941,461568047,1116289,119069,40433398729,12018401,38005603,2291621429,25373,178681,35569,508867,3231757,0,0,13487,813311,3917,2393,5059,295513,59497,0,13397,109365629]),
  (363,50279737852978746285874280608696821383747872206430489483,1929,1930,[0,40357,9439,116159,12240865731659,1277889919,812573227,10657,47119,2659,0,53441,1729957,4733,7529,4314671,274139,13799,0,530969,0,293639,0,49684139,6208351,28019,2903,397854707,10831,7318019,0,49098529,2081,6571,2243,139297,27717581,831043,26786291201,106862595919,0,2543,3463,0,41927,407203,34543,4919231,7867,27967,0,0,0,0,9167933,28635442567,13999,622657631,3313267,80021,91302877,89689,3331,0,0,79397,3083,8872063,11447,49991,4841359,687691,5465459,580757,33613,2821289,0,7681,3499413581,10827918499,34583,20247421,2521,1669859117,8737,4461377,319919,3593,1904171,1361479439,9281,11831,2161,1529774221,10487,0,745141,24691,128201,7448555345417,1268549,5645891,2459,6133,4691850337,1420833819253,2027,304974647,59747,0,10574957,0,26393,2857,115961118379,34820419,82960159,331537,10133,0,0,21601,1297393,99877,57367,34351,1955126231,0,5237,0,227012693,0,4447,10009,26171,125639,6329,23767,61169679393157,15319,40493,34123,1565351,357682648229,66133783,342871,0,3079,12659,0,0,2140267,43517,17627,88291435087,21383,1355492989,18257,0,2549,11731,13781,95267,2178947,600109157,63179,556331,6449,248371,153708053,884191127,4027,637829383,85009,51521,11969,1408986991,65485491853,37993,0,404827,2633,293257,12653,24547,0,4561,0,0,632746863217123,2677,630349,8543,93539881,0,4019,0,3298259,70949,23041,470689,19379,524291592905677,64609,8681,3307,58221699802004903,0,5791,409289,922601,2643051086437,9283,147557,714751,1163629,339491]),
  (364,213962770172370010569623507594246243702290284317481559,1901,1902,[1899572309,0,2053,600316567,1333805454277,0,35491,5992319,0,6971,0,0,25638517,2179,26118203,22193,1024981817,54727,4999,80683,4219,63866620189,153682951,3989,711023,4987,8839,18077,5697983,94529,741859,10193,0,15091,274709,10161113,0,0,85853,65466827,18558803,3371,10960099,5153,60779,1569101,12739,7649,0,42433,821963491,2243,28366721,47884517,580628143,0,7392103,0,47599,3433,0,1266493,483289,86453,389979089,994252799,121171,384343,58901,29442437,9029,2411,1384247,11036933,4133,9343,246577,42193,19009,5569,0,1099097,1069383457,4506670387,1386703,56288873,0,12829,15107,889171,0,11719,1765369,4048222279,64661411,44659033,4186774231,25463,1536613761181,1306103,229123,172219,232591,8232929,9181,23741,18797,0,6065467,33236729,9497,2297,355139,58420519,11399,140897,13688334884993,0,2273,324199,953914746007,734647,14458579,41281,0,2753831,77269,2309,10559,0,321661,335021,6883,53309,3917,2927,0,0,53030695489,710179557078569,183259,58498339,188483,0,12263,41227,4337,2507251,8581,356434423,0,398407,0,9161,2539,3342541,2543,3833,0,0,51343,171053,0,0,8269,789669767,173807,37002301757,1386067979,2719,12856255921,2971,5662357,5503,4349,310931,2897,7549,426707,32717,41221,0,51517953967,0,0,3041,6221,2237,2789,4931,0,368192472601,20358883,15656712661,11257,36107,6681287,16177438873])
]
set_option maxHeartbeats 1000000 in
private def gaps_19 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (365,1106060798500492794385233817756636505233408263385151,1852,1853,[631577,670249,427250630167,142852522619,172036705223,0,47507,2620663,11093,2621,27953,169681,0,7079,1393817,2332129,234463,18679,2861,118897,39103,516991,113439439,14533,0,13219,9883,12739,25970209,1188787,17184019,2503,0,111076799,3881,252811622546956271,79657,42160500583,0,2081,17361049,2677,59690087,4139,357174071,11437207,113993821,0,3961417,51229,0,58321,90149,3413,230873,36473,9677,230539229,0,4243,0,3949087,4160994619,365419,3167,4657,12289,375227,63907,2393,239963,0,335299,11161,2239,63608350037,137209,8573,0,303203009,6301,141340824487,276689753,40075762423,5869,1898131,1268017,12517,5809607,117443,6154843,4549,22481,20066369,0,179581,7867,285673,1916255927,1023947,12281,2003,0,1161143,16699,1299673,1971577,2029,410943301,2219082043,44874041777,12941,13093,6803,13597,2273,0,168462997939,6353,231760667,6571,0,2297,0,19658680651,1281937,94121,0,58997053,2579,786026097803,65761,0,11989727,3002161,3643,5261,169243,0,106291,11199471561547537,39133,17651737,38153,2459,123239,5219143,32080187533,657743,0,20333,718331,334031,1374277,4327,0,63960649,47459,1177507,6053,352109,0,2046937,31859,2251058333,220021,12763,0,33493,56663,184721,24242791,42844579,240232147,14273741,2171759,33071,114883032169,602483639,16152761,0,10811953441,0,0,3665573,102841,0,59333,23593,1573969,0,8019961,37117,87803,36131,0,1913602649624371,3229,4952871143833,2351,1572689,3089059,3257,9539,283512744479,24989,3089,5693,7639,201790909,3041671,221554213,3697,1573489299373,0,25177323713]),
  (366,52487331510872943289797952128530990953713224583160309,1889,1890,[16921,0,11827,283183993,17754155131,4919,4402063,363277,125959,177601,1925393,19417,5335307,3793,7726801,876371,0,46471,8490739565249,2027,0,93797578649,7537,17959,7487,402052867,16057,3163,35656289,2281,475923306841,3769,3643,42737,135908445073,0,0,4091,1059235802369,16927,0,8947441,1215509,1550243,59771,44927,1410859,5003,3461,3304963,824179613,86975671,6221,6451,49057,8737,11981,7529,291779,5471,150697831,0,20479,22943447953,0,13228655269,3739,35597069,11329,0,0,17401,19352670317,211789,5956573547,5711,2687,82787,210401,14173,15619,0,6317,989749,0,5308067,0,7591,6397,281927,1591103,2503,29787504457,385719946242329,35129,21023,166372127,16383803,21589947960857663,2063,57492943,121949231,2749,0,198938717,27066167926267,12281,180168891823,1136389,9559843,5843,0,0,231871,0,4231,16273,8803,196717,24151,15018161,0,268271,4493,478339,0,3289877,6571,3802207,23929331,0,19831897,36899,20356097,0,0,365903,71993,2277715151,3026321,2753,78173,127853727301088581462160663,10429,30997789,10292719,21491,325781,4001,4603,1375727,191057,12161,11944417,22397,1819063,4127,1531898023,5507,0,14867,521861953,6377772606929,0,112794739,2789491,11743,355753,3697,0,5830129,5779,5710871,1125253,1824047551,4597,669218300119444727,0,0,18457,18839,1420362227,45744551,245519189,0,90997,3541,6131,416441,81847,801107,6838201,104717,5021,0,0,6233959,114577,8753,134851,117527327,276337,8210491,128147,166259,0,13127,0,30119,84463,0,249089,2239,908821,322172087,2521,0,762379,6703,0,0,484111,2083,57991,0,5953]),
  (367,95057162658330079120427031304730708006056301988731829589,1941,1942,[0,42018920131,36097,28573,3406939,6263,12066370021,1108677173,0,98997182909,94508668609,98554777,166843,24310731235723,30118303,11595119,103593881,41983,1854417401,3779,0,55903,4357,23071,2017,34301,2879,7057,9909707,2842021742533,5851,601341319,27490783,7459,674644819,7919,201247,3962627,0,0,427969,10178893,0,6899,8951,2837,0,1640272663,2250257,2334881,2131,26779117,20450776231,25717,40093,3407,18263444847094609,0,151664129207,367627302071,0,2563303,0,0,4736052353,2103953,461435893,0,28597,3049,8623,2423,134597,0,6329,8741,4447903,0,12619,1210441,11617,98897,2657,4451,13529293,12829,24697,164426810813,1838087,80963518001,4380648025489,9157,5939051,0,0,6323027,13177,5647,0,7537,9419,115577377,0,281993,20249,903367,197849731,0,0,5413,6089,14287037,42612403,532512068813,0,0,607154419,11681,0,994913,14083,154727,238109,38441363,291689,0,41409906231773381,0,12215458183,143187083849,80495273,4637,3607,594641,53166809,14029,0,5012084983,6553,10103,159779,101516873,0,29747333339,0,41463841,47741,17345819,2161,0,2029,34759,4476599,0,18301,0,4397,0,6079,1510501211,2712891227,2287,41941,0,145536160079,301300817,3821,98302927,0,0,9301973,10273,103979,44804833,5171,144037,431453789551357,254209,0,3919,0,144289,1779316037,285960223,4871,39968986781,3253,12811313,0,109673,5807,6379,327853,1621471,0,28759,7883,182803,0,0,376831377409,0,14293,3523903,9697,327033569,13229,3463,4498093,0,50119,28947029,8161,0,2549,18481,4542851,0,3289369,11657,2083,0,0,158712361,4093,0,1808309,0,0,0,3497003,2039,7039,903626651,0,3547,9343,76401973,10333,45427,713470063,0,14731,276949,127079,7789,102393803,223277,2341,776799013,257093,1365731,76631,39015703,15311717,2005938041,3113221,0,1537099,0,449759954767,670177589,52627,351871691]),
  (368,89505268198814523126404034913056672056001063181066195169,1933,1934,[1753575833,6709,17881,4273,2833,50261,51999383,0,0,63589,3847,0,3257,87107,3511,2107709,0,76837,2638793,118751,3253,51941,109841,36559,91598123,157963189,6323,0,2331781,769049599,0,5573,152267,0,0,56131,0,119923,73351,0,1766003,9603582631,40949,857889341,1825970677,2593,124183,13963,5791,0,252100582007,1141757,32276397255353,2131,1452263,8893,5569,460711,3617,0,2687,43151,2677,64018349,136447,1979827,1237031,0,19597,0,14737,0,7703,41603,0,2243,41983,2239,0,336703,0,25801,28489823,833588465893,0,15374613409,0,581204030279,15619091,23498854823,174749,12487,2081,17317997,0,142049,3797,3631794889,1651829,372881,2114429,557867237,7321,959209,0,52563409,59116901,23011,11807,15077761,376046609,2887,192149,107029213,1355534327011,12733027,98809,44773,0,26263,65101,28663,1391419,106961,20306623,500519,0,3083,15737,623685247799,7687,47581,68743,23476891,155723,783257,0,0,1876993267,7203437639,447101883559,3434791,0,355071573683,139686017,0,60631003,11827,23971,2113,13394747,0,11411,16275041,8933,727673,292351726463,91823,87030217,189239,723271,0,1361950071953,12967,24602507,57143,1624766651,2257803311,137623,102911,7692043,5081,42157,3565591,5581,7451,15559,24793,9679,0,13271739067,3851,2295633853,146935361,0,312353,0,7468211,5686810691011,317824901,5849,352763637181,0,0,54727,2713,989045500943,28703,1141948946011,0,102001,25098446547071,181039,1988339,2341,0,760737608621,776729,0,2221,0,2683,27617,0,10358398336249,2297,59183,65449,39799,41777,0,0,766887131,329957,141233,923603,7348651,0,90901,3671,87071,51059,551069777,23773,29033,28109,37511,139369,0,277789,38933,31445693,289871,3221,0,2393119,1206181,898153,46518601,348671,5779,754295897603,3329,4363,0,36187,81407317]),
  (369,89505268198814523126404034913056672056001368208612872789,1935,1936,[3613,431257,9133,254992589,8237,591523,1920361,3767,687031531,131592040243,64451,8423,25089401,9433,2347,47581,597901,0,52318157,523635659,8117,1639831279,57791,0,0,1019267245697,0,0,4671529,158393,504607,0,3779,6659377,34293023561,2950939,8269,27275561,9181,111499249,14939,0,112543,2829571,127031,82437731,8329,4297,2777,303966583,35165983,2357,20183,67321927,0,3130451,2539630823,98283197,3520399,554594581,265486624163,8835553,8260882337767,1535539,2663,7207,24468089,1543999,38816008169,2729,3616421,0,7913093,0,2003,26709061,241783,216259,8429,2215217,6397,658047831817,343005289793,1875625357,9859,0,123713861,302009,14082269,4447,294396749,11467,6343,308688964483,37561,669839,2343106377011201,67383509,19834957,5111336521,5927143,0,0,7873553,469589,0,0,112111169,32119,142395241,783710887,10559,0,7151,6986521,5309,5679263,1293750487,19853,3271,12433,11714485513,2531,35111,0,0,0,6015094583,0,1888279759,230946889,136217,5801,73361,199621,0,6857,0,123077,202637,107102465081379348589,6833,0,62617889,38459,0,0,481097,6133,338631274523,3163,3343,223883797,5333,269023,0,45491203,1182455321,3547,1394753,0,3148919,2311,0,82824113,6430937,6142320143,0,36307,1917733,117203,19799453,19927,155317,3607,2741,5691667,950459,28254266107,11821,258551,2131,0,76961,4944174319657,122489,842160447823,1108181668621,24473,59331439,9619,14347,29587,4423157,181914119,5680112394443,2203,23911,13717372057,3301,172213,74707,274310593,0,0,6947,20784871,54919,90901,6751819,0,101561,6865129,5647,0,0,0,10313,3583,2258429,0,4915331,19009,137567,628993,308101,191959459,368311729,201233,83639,4999,3033859,0,7608709,3181,0,90829966949,20113,157751999,15319,0,26603909,0,2081,4793,0,167543,86413,2539,2992147,0,2633,45757,223733077,14951971,2464183,1831341679,1551416417,3580259,25303,0,71160043,2087,0,2309,28349137]),
  (370,5337487907150259508121333952494776360422732374017837611397,1969,1970,[0,2677,520607,94121,0,716818369,2624981,15083,2517893407,0,2927,3958158553,2063,264463,10459,0,28643,866709097,2423,109621,0,1001839,2267,13877,1251999029,0,2213,6387803,0,3803,18503,560107,63901,5927,0,425939,0,0,11411,16871351011,184957,12101,9227,330793,4787,9413,3491,4259,2801,3708049,284305852027151,111974309,8689,2861,13907,449353543,12713,4903,221858359,1259171,0,2333,24907,31337,787999,132887,0,74787533,46489,196439,4951,4651,662897,38833,6233819689,68329,3203,0,2957,128113,4051,343787,38104987903217,0,0,38183,81645547,119871979,0,0,34734389,149523562843,10151848051,406128341,1169847697,4231,172079,0,4337,2011277,26209759099,3121,2239,2473,38579509,9343,6599,2221,1416061,71105179,2837,6551,572183,2309,10753,0,15319,761441,29347,37097,259339,41759,41964761,4511491,83093,25303,170627,0,6945945431203,724837,1877179,921029,2381,1557509,93007919,12503,13397,37271220001,16447,57163,3011,2999,7537,92624226809,32365680227,1376258479,97501361,0,1505511181,3167,11423,74167,234331,2179,39779,3067,0,555461701,0,6337,2767411,3371,4796779213,92051,0,107208130417,655630883,1215787,7841,190753,46743227,1049429,1870373,3808327,1915777,18443,0,80107,4557257,25919,507313,22291,11801,167160956267,7590673,41778546757,187081,4019,1208021,10271,146683,146033,1467054756649,0,0,0,0,3617,3631,5309,2843,23447,6966065930249,8317,26713,15139,26717,403889,649897,208877,6719,2137,4793,62383,2413573,765859,5647,3677,8074616491,38839,3607,0,162289,2423670367])
]
set_option maxHeartbeats 1000000 in
private def gaps_20 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (371,406952711788491263933456538549336448145610554109426671393,1947,1948,[1869563,3266089,0,680917,11351,6950303,5791,6937123,261059,19423,11907354709,29380751,3889,457365541,0,1160437829,90738413,964373,0,25930966101479,2932678570083259,504780377,686583311,34211,0,443369,8849,24889,7018481,3691,99689,7487,27622792991,32203,179243,147547,49663,3433,30689,0,561761,0,119701,0,2647,45191,126019,668991643,46589,72097573,1650536221927,2281,43781,0,173659,7850653,1000849,5929067,4967,100649,176852519,0,18301,9257,2484973,153854621539,0,10726861,54941,796013609,3023,1143647,879143,844157,485717,3217,33487,12517,3623,4789061,2160163039,679074901,45503,0,11681,0,247939,148794883846727,195121510501,116304641,32079757,42522329,5297,375536531,0,4259,22453,28429,5861,6269,7297,51599,36451,4657,4799,196799,0,65285890711,13553,36017,18397,131504240737,0,3833419,133681127381,21389707571,0,215587,1603039,0,184833091,0,8681,1355269,66359,2609,139661,597035922311,7559,14081,38959,25050386323,195311,3821,434657653,14411,0,2712089,12262603,38508387284447,47501,2069,0,4335936889,21191,10889,3299,567373259,4027,4285367,0,2731,0,6367,0,548489,16458493,14591,4637,19351289005709,128699709473,15173,0,0,4675883,13931,18935879,63421,2477,3911,3947331467,65701,0,2104657,8467,0,13883,4691,214984451597,30517,506683,0,114310264106783,21932927,0,8971,179527,0,102409,0,0,0,4434197,495017,5503,284165513627,13709,697999,3769,0,8753,0,0,200158807,13797481,1441301,1286940427,5233,5867,14503,1393890023,97034519,30181,94327351177,78233,28365265534201,239423,0,72701,334821797,9649,335519,5471,682229,23168633,70663]),
  (372,7083527011799261325852315255188806006056544154674154459,1916,1917,[3169,395069,1556010671,4481,167381,0,302507,4211,13063,0,61638874559,0,667038476119,387341,5179,4259,5399,7297,13151,2295367,47269,561359,10280279447,2333,13187,89603,7717,3389,1380341,0,14051,45377,116191,222709087,7481,0,279823,1647376223,2789,20712382423,6983,610879,14669,13020541,91529,76045247,1643669,1237862789,153996121667,70627,95261,15959,55787,3359,3461,35089746449,139291,112763718259,0,2203,183037,7342331,1165949,10885652779,842449,9026111,6871,1496039,13001,29878727027,6337,8537,1013291,110879,74149,7920833,1214265719,7853,2647,0,0,0,4339,0,18799489,4703,0,1135164787,0,214399,771439,4651,9546287,195297019,6301,9833,20193521,12073,2344259474663,50411,0,2359459,0,14294219,12917,1631407,631129823,34030457,2503,7253,1079651,30133,30911,172001,0,14207,61559417531,7949,9799201333,266521,598387,961097,805131979,0,40120259,0,0,19538574560783,34171,0,40847,414361,1200377,6073,15738148313,28069,14921173,0,1722857,65119,72421,0,2713,44519,102241,3764669,1780021,18211,18397,0,8501,459029,81043,3001,71486951,8599,2969992641205703,0,3193559,34601543,748823,20791779259,0,0,1266238543217,0,5413,0,20549,16103,14387,10399,203221,10225666963,0,0,2761277,0,58889,4337,28981529,101149,2311,8117,100301393,0,4729,6448762249,0,0,172673,0,3155791,39371,0,1835187173,3847,184729837333,647548687,381061,3593,89677156109,17497,35830819,17623,31469197,12671915467,4654109,2057023,297719,95680961,2351,11657,61211,13967,65579,3467,54300582313,0,1026401,2203589,213079,4639,207290959,7057,151909,3271,3253,23117,2417,8307077,26537351,2446971583471,0,30689,0,27601009,32959351,392963,1555633,61651621,22111,452443,18289,508066974307,0,341293,8999,25367,53974805149,0,23917,8171415799,5441,0,61017763,0,16987,3011,4673,6037,36112889,71380411,6958813,4139,5117083,16567,1468759459,6106883]),
  (373,94248016577564898012211056009711567056000594378294235529,1939,1940,[2697517,1966871,3209,31223,1887923,23558123119,42191299983407,14627766697,3533,209809,4007,4253,817615363,174257,28813,1020457,16190219783237,0,0,82007,21947179667869,128239939,206467,7229,68399,22827347986757,0,24438835243,1341409,1366957,17299,63179,6155969,16405897,0,221815621,949497701,0,6581,1567903,4041581,12809,1860399675779,32347418197,689621,5591,547400195601577,0,150281281,96527,2039,0,35662200867731,129010427071,94933,593323,34519,2267,35597,3682171,4813,0,0,0,5449,24359,9439,149277692424551,7103,968431,0,218627,0,32939,2824070094163,11896097,5857,6837937,58982179,5078774083,322429,2239,912227,0,0,100130249,3917,524301886921,169951,8317,7243,2372417,2311,169177471,2099,2579,2281,8524253,167429,4334581,2357,114217,5087,6029,26437507,0,0,12258821,14633,66934411,0,0,690127033,3167,4218438457,50261329711,2626901,0,16981,8215114437353,12343,31365359,258768451,107516239,21132119,675185849357023,278017,2351,2964751759,5201309,0,555924067,13399,4021,2521,2027,30564459509,141481,1533882943,8347200692983,7697453,0,5849,69054107,794449,3023,211129,15469829,122194801033,14057,4721,17174827,12809897669,0,0,149749,0,4919,3613,570881,120401,5807,24772753,7187,1170477793,441417013,72459731,28631,0,3347,23696711,0,884591,5839,10597,11831,0,37379,232907657,111857,19277074667,2971,76259748953,16069,44159,2441,3767,0,1860377,4993,0,507797,3976229,62493503207257,227844103,9381553,147541,0,0,2423359,0,42491,22307,39043,171293,0,13711,91639,3557,10604221,0,72343890647261,47129,211691,4317073,105673213,549547,11937724571,39829639,8893,1179853,2144713,2029,5101,199872433,666850819,128584230557,429283,64663,297707,6869,3623,106693,289733,39799,5791,1997731,44623,21318337,207433,9300149,0,116867,420764959,136399,22079,2621,111075910823,784367,0,8627,0,0,0,202540805723,763417309,0,6829,14561,0,18341,0,12377]),
  (374,3673479516788587678348299979275745870325488751864439951809,1957,1958,[0,917630123,27067,0,60251,0,67429,0,178017569,4497114551,47140005572189,829469,14891,416915509,2897,3203,15361,3842801,12097048391149,2207,2157307,0,0,0,0,14897,442436971,0,1587760189,6708739,978719166289,2099,1189897,2053,7624349,20047,131849,0,6317,3787892741,212937919,0,178859,0,27102899,0,96025723,11003,392213,11497,78901,22163153075977,16142947,0,714521,7507,22247,7375243,21089,2118959,10037,21187,36209820967,26489,0,4999,0,1546873,2287946865293774147,0,51503,23357,3499,32233,660227693,3343511,215507,0,182957,45481,12034748384819,81215311,44879,15661,0,9521,635842295911,0,670037,0,696623,7321,10121669801,2557,0,7577,166169,81023,44453,7860187,3469,12635801,23909,66343,18401,0,4813,3468779,41908169,0,256798757213,0,272054561,4447,3547,1360327,3302373801541,2477,2411,0,109649987119,0,609911,6977,0,414913,632503,303161909,9467,12964841,2383,10891,12743,8377,266647,1311403057,357491579,0,2063,53017,917841230993,5714869,465893,18587,7492547,15101,0,6983,3623,17581819,11113,11969,22439536477,10151,113066077,240677,891813389,0,5669,0,11302157759,7032217,24616979,207552511,148817,152111,0,6648713,2037829,0,27739249,1150117,9001,0,149105309,871657,637773119930711,882733,637025237,16631,90767505827,0,163063216843,292601,236503,3733,18049,13267,2857,509666779,2837,23189003608409,176051,8091679,3209,384151,2143,0,5172197,145732841,2161,8111,3259377705239,0,1167293,13487,8081,5783,0,36251,2339,2179,0]),
  (375,5213971286480158870228878240042322426850583566941565093831,1967,1968,[3847,1544533,111641,33391,1360412741,118137791,319169,26481313,582763,0,174917,2341,4930328693,0,3697,329267599,15973,59511383,2551,39507933637,94999,18367,0,510589,239543,6421,3593,41416886977,1439377,0,0,781819,90089,7489,2333,3733,112663,3015497,14243,71233,2621,0,5003296183,65141,125539,209510971289,5023,91009,68468152057,204059,0,16239023,234161,16603,0,321829,0,39043,170777,6514214129,0,4218947,208056131,8673571,50873,6673,2003,32059,3229,8984771,1023697,449773,60397,2861,109639818936511,643091851,92893,4481,73751,7207,8831,0,10039,53411,0,0,2091151,0,8161,21199849171995007,2513881,2204864951,7589,0,0,16267,7702529,0,2833,2503,5171,97716194746217,0,1629586411,40414943,2437,26061483211,22027,30817,0,3037,1128251,0,367438127197,3373,26230103,0,16561,3109,482480617,296213,12923,14447,3169,22763448487271,2377,0,5953,193811,204797,1040071,1437245978359,121931,10253,0,56671,656977,9311,12583,196501,247993,5987,57637,11621,216052757,62549,202841,6661,0,101323,6070987231,11768843,57621457,556627,3067,309007,0,3467,2851,0,11777,70879,52239641183,2363653,2243,1559170969,1271173,82889,0,2372437,46591,133391021119,1953799,0,3964614169,8232575837,85331,4729325347,2824097,1789399,0,2863187827,232331951013961,7393,2707,313109,152145883973,0,60459779,2683,103349,3371,0,24421,1181093351,5367690214303,0,38833,17141001503,126691,15413,288349,945293,0,0,0,583066079,3856597,124369099301,4304821,0,0,4289,8089,17917681,1228163,2292541,0,5477,801127,51133,51361,4019767,122203,0,0,188685823,297613,44819,0,0,14874829]),
  (376,50462345162543396743628052580980136731930178877741377,1883,1884,[2791,33826451,14419,7151,97981519,19309,0,11087,0,0,22441,29101,18211342930977414811,6163,36907430509,3106783,200363,0,190589683,2543,1225977944141,174569,4201375309754501,6211,34939,8747,14083,8761,10450221583,475159,0,3583,0,100228660943,0,102571307,0,11467,21851,179321,50873,674266316441,550007,285091357,71167,3217,12647,539849,0,45143865738193,986281,5417,227473,0,10909,2539,0,255939517,4632343,947083,3943,0,2741,26597,8408115169,89659,294989399,0,16622112781,0,21529,1057183,0,0,3041,774638861,38783,21019,25153,35574184147,4243,2164387,215087,180348262847,25667,2156317,19259,79537973,370564091,105601,36560702493830792079371,172223,0,0,46853603,24007253,631901,206193599,0,21587,3529,7069,286619,5572518338053,63367,221717,16229,5167,18021599,8807,16791851737,669869,241489,63199,344167,8269,2777,98639,0,232523,3564213551,186910729,448927,78791,3607,131101,11642537,0,12289,39047,3301,81307,5059,0,14887,15601,129187,21767,2767321,21711301,304653917,6949,2945711,65991319,9431,20452843,0,23057,32621,24659,7377053,0,1638983,479131,617879,1236834975601,15619,588251497,27697,263681698440799,0,545641,0,188412271,12941,2351,67293389965933,5315819,558661,169633,65751225269,43517,6823,15319,533363,0,0,51713,7853,33403,0,12907,32429,0,0,9923,10128733,31219,94872133,29803,1927073,26263,20842141,644375569,23663,4357,11551,0,20177,0,0,10259,616579,0,101853037687417,0,3671,56377,11821,62129,8533787,20443306109,1234414457,11867,402576538349,14900549,50131,2377,2029,23293,495069539,2087,8664369841,5693,43133983,5779,6971,278976557,0,9806249,26021,126359,2371,42401209,31091,144203,144253299497,272863,8863,282707])
]
set_option maxHeartbeats 1000000 in
private def gaps_21 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (377,4298167160043173312303446808147809006056345917104523057,1913,1914,[1129872239,0,3433,15854281,7403117,262865479,0,2287,3539,0,69763,0,0,10303,82720063,0,236875307,0,17055130243,0,17827,9437,6761,0,33767,2711,4441,2087,264391,362633,3659,24733,6029,3181,0,4918861,98042738327,106441,32575583,21326929681,0,23721749837,159312827,15607,0,17683,216757,44521755403,4096357,3719,134857,1843697,15809,7247,3809677,9311,105817,3833,111049,65908867,37038347,25440043,18253,11690663283990425957,6079,19421,147504682349,0,208231601,1058110293638479,772573,0,0,217351,5407,2972141,8792963867,12046816318819,1919581,17443,9497,973654831,2003,1870300427,12301,3923,32976289,325424087,3395433704893,2228874071,2146987,6343,336143,6043,956261,40344013937,42379,3020231,49331,0,3130583,0,65726957,150779,0,253049,10179623,52237,6060484477,1426129,21950678627,2698079,14627,5333,441607,5016358091,2917,71551,199181,0,35977,33819899,0,2677,30091,174281,947627,1003941781,2009093,7841,0,141601,85829,269719,7639,1852817,3671,9161,1989681227,5071481,11597,4153,0,138289,11337055507,51040683611521,1953167,2919769,0,899159,1646717,0,12427907,2543,0,11719,950991179,23497,9681540829,2555002843,473863571,3457513229,21221,0,23416229,9587,0,118937037649,4011899,0,0,55337,4404251,577351,0,578642962169,30254537,788377,7873,60961,57764831,0,3209,0,21259603,0,18637,346873,140533496468587,553966417,81181,466919,158606831,3019,0,34033,2423,8166217,1027547,181997,1584979969,31988731,11715511,357421,173359,124310827,2593,0,3306341,2803,8583569,396881,5381,2767,446983,449906773,45007,4001,0,682151,108883,257652491087,811957,961319,1516935247,85427,32843,1155527,0,6949,9349,11927,2441,0,14683,37993,531673,10529,79481,0,1085047,0,2467,39438709,5268619,123477698056813,0,2238421,462557,19034376527,744061553,10139,5399,385417,0,21329401,406653637727,19543703,14251,0,0,3217]),
  (378,8488161012341687129791037077710801006055820594113760011,1918,1919,[97649,38329,12122371,10146079,9011,60589369,30137,306253,6723643,10649609,120181,0,805309,57992871669419,2131,0,0,15519500761,5639,9433591,14633,0,1672771,5653,5711089,0,848097337,17651393,24814651,0,9383741,135367,3491,110275383871,0,6323,0,18637230673,101917,34966614348881,856901,361919,29921,2752663427,33850771,9833,13411,13577,23531,6917,93979,1596007337,667837,0,1075853,9739,1539971,5381,0,0,18427,3381876152533,4021,0,4931,11383,13291,54098209743624479,677786561,56503,222403,16137337,104033,54907,51479,16000711,0,3712101203,4799,79831726001063,16313929092443,286283232379,31551577,1004221,31570558121,22142383,37853,14503,11545561,5641,235091,1023101,5407,21089483381,2113,317701,0,7867,61310791,395453,175758254701,138451,24889,2243,44704732517,0,666187,65257,0,0,2027,3564935687,21189521,13377470549,318405471913,85109,2683,0,11168873831,0,8369,0,8993773,2437,2303971,2221,3167,0,3457,18869,1185769597,21929,28649,80585619509221876021729,198700382616979,0,131946169,89393,0,3067,342877357,6007,0,7561,1850089,5923,748175149,26342602309,4493,0,0,2659,7529,9359369428081,1573132446551,0,22705877,2129,68389,0,0,4783151,0,0,3836179,252800971253,495587,17737,0,173669,3745493,1587587,2677,214559,34259,98639,0,0,126541,40427,165799,3931,2377,18853622323,78346799,43366693234309117,446780549,85720771,5727897167,31999271,9397,210173,68907282093373,4127,0,6869,2029,0,13171,153997,14519,13691,0,1466741,21757,25471081,3373,3823213,0,15091,2447,345377707,12781,12239,87541,19867,22159,1805634563,0,5171,103402658171,1376165933,46261,105051923,602752999,53283193,0,1183961,3354269,7853,25913,81953,904683683719,3511171,21977,3251,487873,0,6791,10069,521190491,10333,105239,0,0,326119,27673,15439,0,2251,9142949,90749,376886891,0,1473663557,1197094201,115471,472037463253,1688917,122653,9533,10933508021,0,3323,60610274269,0,19928231,505367,0,2411,483377,3923,40361,37589]),
  (379,5970999374665520750557441403553694990556242981911870508357,1973,1974,[15980389,53269,245593,53531719,7577,0,29339,10399,926153,2371,0,2963,1163068297,44947943189,4268074972313,23497,13678069,214009,3167,215241113,0,137465131,2579,20399,2593,6217,93337,130322776537,21011,192596297,3079,1908304995853,35989507,205883417,0,10271,3585289,32155301023,766721,19147433,25121,4783,66413,6691,0,824753,3097711,3529,4091,4129,77510226727,3450952949,7229,478665077021,289309,37230643,18049,3517,192623052997,2191627,86755231,966442259,63689,34120938989,113517797,0,10956559921,4139,24439,38851,7583995349341,0,2309,4273,0,2887,946477955329,8557940736589,11263897,6989761,2638003,783608117,168408885031,280769,135173,0,4697843,95369,299029,0,4483,5918687,1226663,8317,200671,1244911,56257787,1385079193,1133861,5303,172283,229736537,3507326171,744108671,0,4781989,3039847,2847685697,0,0,0,58787,2081,284173,2003,19498632631,184134633446339,24913289,2447,89657,259321,6337,34828583,624977,143197,29173,216026484195499,36683,3209623,500527,675029,856853,1952413,4523,3430711,0,0,2250091,10313,212981,12713,13163,32603191,0,695497369811,14434163,285997,8147,17585999,2372914471,2267413,10859,0,81001,3557,0,2586709,9931,3449,49783,4919989,256211,78031,26083,5581,35677,0,5477,36469,5503,10501,0,2791783,1798367,11059,20743,11917879,283079,32794116107,717884747,14543,82557025501,2495567,0,2677,0,1941763,4935687269,22447,29373901,42929,651863,0,6971,0,0,1266323,5501,282700150069,122090977,41843,21613,13172363,12553,18097,2297,91571,2835113,10811753,3883955519,3931,1357233067,0,0,13997,77489,52177,0,6763,0,543333491,543889,22807093,53540269,3041,24853511,4513637,3420919,27271,69481,51318811,16921,23459,452431141,10973,167123653,0,36451,6729631,2377,22717,237841672501]),
  (380,91943792054124751353982644656737235764338722010361059971,1937,1938,[29036369543,2579,0,14582252317,1685926667,102354193,120067411,1147843,0,1748849,4217,0,1634153,2857,2218367,17881,391639,12517,5287669,7459,55439,143797,0,0,106883951,71162477447,0,82009,363541,5099,12323711,4359863,6661,0,7723,45775657,26633,23255333,21169,2371,11273,0,349483,216743,17919689,0,2039,84629,71147,5501,11131,34939,2997077,0,0,2028413,16981357,192571,0,6335701,96149,4596054817,4877,102518304197767,31873,52849799,4799,87878531009,6271,52253,4219,1288842318341,26839,37428641,57713,0,8407482386711,2304403,373489,7523,0,2711476849,5003,3943,3089,0,4218251,2647,269761,0,0,268951170073,21031,34537,5389968394519,645049,361314599,0,232549951,3110793649,13573513,259514081,618599521,133519,0,8427439,30469,520971173,134852311427,491899,0,65590741,6903041,32027,16691,1149061,3100213973,239137,0,0,3187,0,64763,8248711,3594665059,4241,36151,59912449,37882241,13487,52849806059,152941,0,8609,0,4297,5737,15607,1632796397,1056993527,7507,15667,13151,0,13037,135197669,4870610021,13309461917,449417,72923,0,2311430699,7301021053,4261,6763,212544349,0,6709,0,10987,13465362571,5776279,19813,23297,56806424629,14071,4691,1523974546619732300173,0,8861,0,22807,0,309851,389500963,18061,72937,2137,96013,637513,12577,25537,13649,4861,3511767271,5687867,0,460297,17863,6563,2237361589909,6857,2411,203921,991713659,278609,18787,3299,16349,0,7937,15137,119824218853,469237,0,12271507,66315023,665953,820321,4567,0,200779,2467,7109,6353,0,0,16354384521259,2143,76663002677,0,73626945127699,942857,6229,650833,0,2801,2399,57506658767,6911,632321,32687,182431,0,0,1407629,114671,4970089,5839,1312301,10402936251613,1023601,0,0,357197,2791,2441,360853]),
  (381,8259926348374830081918108691426389425404508311685656266451,1979,1980,[0,0,0,3436813,0,2422183,3358902951773,142553501,2244371,3919,20349683,15643,5455519,2383079539,2310687959,5927,873034809527,238841,55249,459770471,3837118253113,499639650751,3559,2180383661,8419,12041,4067773573,108289,73037,70717,85213969,24001,1403533,112169149,3529,125983139,157856477,1127701,22277,4721,426973,16561,0,0,35083,33623,17191567,391733,49921,270898959619,23819,7333,35573,15923,12382327,4931,1038807697,1750447,0,0,9260939,743551,18061,3119,29723,19503289733,0,6717486319,91251160751,123959299,17165927,1184749,19379,5479,1607839,2442949,0,2221,423021121,0,682079,188927,637873,691489,2953,2999,65578557427,454449514297,0,2304961,880097,2053,11743,0,2579,229841,0,28547,839316674743,0,0,79399597,0,904637,2237,14923,2467,1025984987,3739,0,0,5851,925147,4336531,7649,9096407,16421,329774655653,2657399,398303,5351,14653,15728500259,75367,28961,4783,5197,149731,14556418027,1557593,0,87853,10827389,8126449,23899,4225547,102292369,2309,59416369,782381,0,107180587,0,0,4561,51229,109717,0,0,18457,4339,5741,130957,187835331163,2685416837,3687039179,207127,43961,147229,3780995311,11867,68001497,0,9929,15607,2062799677,6050413,0,10567,7603,27901,45677,7193,710777,1886543,9697,0,2129,7537,33071,170851,16831,6069199,100887599,35869,0,7753,2027,37871,4153,2239,206033,4157,13723,237375137,627169,5956103755397,19606383383,568153,0,684751,535181,0,29527,3011,0,10993,189229,0,74471,217798001,1103059,16001,16903,1319966731,0,444118603,87642103,72763,13177,2741636840489,0,0,11587,4523,9203]),
  (382,3828913450076220370373541621092376752044370298300511948417,1961,1962,[0,65931937,802223769761,1353733,0,4873403077877,440888744819,183979,0,7618973,8369,0,151279,6871,51737706457,932941,666815227307,1249733,119973017,1007557,4259,6733,9774596749373551,3667669,8061688109,6451,151986781,3803,39925381,10103,14613785129,4523,4466600707,0,0,213599,0,442699,2347,21563,17443,11287,1458713,0,2174261759,30747683,5807,95401,5536877,4513,5701,3331,1227758639,557888153,13053923,4129,0,7013,7086012443,14519,2683,1297979,2879,220667,0,75531613,30029,24320891748763,17747,17417,2273,25523,18217,0,12893,8837,0,3727,17967401,13397,588389,4733,3083,1594191628427,39181,35883565607,5513687,39642824803,147457,40861763,6151,21157,755627,3313,2297,10456483,1045533443429,0,0,2971,3019,26953,8641,9403,0,23498005243,2269,6361,137057681,46687,195121,0,178531,7201217249,0,36476678633957,244711,69821,0,9137,4649,79399,10639,8611374053,2037391,354658292621,10477,215797,0,2741,85517,1267577,0,208657,317957,0,6899,1025327,5927,1561560199,0,7187,14767,2213,0,2521,16774333,13367,674698267,142151,1981409,2621,4397,15887,12613,36746243,8111,406183,9631,0,3251,97019479,4349,0,36176821,89797,3517,0,4943153,3997745509,42923,2332754861,3541,7727,0,42618302113,758205607,8741,894217399,592204111,1537729,14683,126949,0,929197,17865629,158537,0,16229,32286452987,5863729,26141023319,4498787,6904501,298999,79105531121249,13749601,5879,5233,0,0,4006591,907397,20819809,0,22973,5791,213229,113731,3163,2551,29004779,26573,69383465999,0,3863,84239,0,49547,5822428495537,7605193,0,5167,43509547,0,59077,7297401593])
]
set_option maxHeartbeats 1000000 in
private def gaps_22 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (383,785357184119619629307686993281593847629064456953402734996396933,1995,1996,[2713157,4211,58728939251,0,4932439,0,339091,0,153768151,21059,32993,1260343640579,33170339,4931,151289,376519301,15091,5399,0,262153,4902117653,8190571543367173,11117,2039,3119,356701,80387,633679727,0,0,0,6529,23627,0,0,5351,377561,6703,569573,251159,0,42409,5233,2963,2749,46851271,10847,15973,3343,25469,1362271,90071,27943,716161,60588053,226691,0,2063,2741,15625427,2549,7549,311803,63521,21467218321,6428833,280681,0,72341,2341,747862721,5472277,5922223,8287,239849,4277443,124669,15985132091,33073,0,14831,368651,3469,385327,38231,16661,8243,3181,6967,3609623,276929,3407,2977033,25703,3259,60631,4777219,9854087,0,77070290249,39396073,210283,10039629499,0,1258084073,45234766799,18786592789,5297,1096999,0,326867,139397,493075697,12797731,0,37217,3118267729307,268913,19991,257249,5323,603689,34483,0,463363,0,42183345972017,0,2153,326701,16690673,3539,25147,15124913171,44119,59651,0,0,1718881,20479,109229,111431,3079074637,0,6871,35993,546869,0,2239,549751,3217827419,4347821,59951,341927,56783729084611427,2693,4513524167,0,0,2999,0,3557,12290687,734543,106663,0,0,0,3907,7745847799,7512319,44298327781,15551,1669727,4414703,2778421,8467,5171,2765219,1522789,62189,464717027,2079401,232934903,49831,13451,9818742979,0,0,1198348321,5347,0,0,3323,170957,2753,2087,0,5033289719,303370539707,4838681,65617039,445829,1632557,0,2137,2347,26396560067,0,34693,0,4099,9173,48991,1826374903,0,92269,481501,3209,21494513,0,4199711,0,52691,39679,229811360039,14563,6737,2647,12289,95027]),
  (384,1542703186461395983910165238154273282423217647415195688103,1951,1952,[67559,0,1063757,44963,332509,3209,17359,104369,0,134507,18460285357,3389,492970054949,49433,639270245843,288481559,4412454731221,101950591,7573,8563,48473,3769,1763843,3492971,31585486477,4999,163567,27061,3919,0,25834429,4759,496698985109,5113,712693,7433,2474291,13007,11119,0,13122563873,4723,27031,522815971,50798659559503,13469,42787,6581,21059,64633,0,16369,44657,572870153,143357,312709913,1198204823,45317,232937,2473,15493,7901,48571,30553,465701,92861,212183,5849,2399,4021,8059,4219,0,41183,8046487,226516657,446333,0,1602527,7182121,0,171879541888387,9591223,149153,52423159,11113,2221,4762999,6287,16823,268189,0,2674673,4949788199,2671,427591,14779,109103,6249517,180793,0,2969,4357,0,7767631,655379,35069,83939,4481,467899,247095466593181,103963,0,9739,21787,596419,81223,861734729,0,6268403,2579390741,33881213,1300597,268330824191,255857509,3881,20639,1142633,115044547,8009,514853,3617,0,118687,4397,694387,874693327,4238487329,77551,2109193739,0,161599,710607949,44123,2699,2131,12821,21319,0,0,0,2261621,559841,0,4234076017487,11218619,14621458143137,0,367751,0,39041,73408547447,3283863577,11833,11807,112172329,220447,0,0,64761675439,0,1570957,54121,2242847,77274331,2089,4211,0,0,3283295641,4363,0,772120039,0,10394465429,0,8579026009,178076305587281,1037233,681466725521,266089,9419,1293931,56509,2749,441011,269177,3121,70229,7351,61417,5449,0,0,76379,186163,1750169,985851659197,39499,1026481,0,142907,56136259,183571,130003,6551,706341323,4381681,8951,2311,411924749,52103,3104530147,8237,24421,6183935601847,106742947406083,667982933,54181,34157,20101,33377,0,137119]),
  (385,1603084415229273320618318804980536650235172234258884973650361,1993,1994,[213181,532159,886663,182575031339,2069,101483,28112789,163088027,2909,8669,42922949,4391,305717,7583,40037,0,9623,9059,0,0,3691,163487,592049,166632395253679,16693,2309,14934079,9533,3145800127,1704649781,57000913,108092021,4801,19603,391711,32693,3581,0,162649,70917827,5651,0,3981782524283,8297,127005847,0,56239,2791,0,13981291,36637,144230531,2141,18102691667,1359995473,6481,19256779,124919,7417,2734561,4736330869,27583,0,21399834100483,56662439,249037,207558301,2801,1890923,2153,6354443,10291393792951,1205563,3347,151329961,51229,10267,935021,56087,143113,175597021,0,8837,316779041,0,145969,4919,12107,0,0,6928655213,5099,21269,11062619,170249,5693,47797,54234043027,0,2333,937341527,3015841,0,0,9467,52660199,827111039,272549,6353,172169,2953,10151863,2687879,8933,1216201541,1217361130109,718908542467,13015601059,0,179354807,1016592631,850694447,2769747290447,20479,1215487993099,0,4703,21163,0,0,0,8893,0,67783,374118001,2643889,7211,0,2269,3880999,51347,28187404541,48929249,60375122501,2687,3260634437,232907,26367713,6438114859639,5813,12183719,2293,3359,8932951,0,259235383867,0,4969,0,9175268387,27191,11123263,109831,0,2441867,9791,133493,7845379851017,77101,92912737,6281917,58427,37003,0,16993,694871,47387,0,27109,0,11065057,136813,0,21652643,0,208207,83719,2741,301079,32411,5167,2381,155473,6793,26017,12953,7193,119759,9700637,21192750791,13597,0,15139,378019,61055396767,0,4813,0,16417,7321,180347,0,0,421349,228626419367,0,81761,4129,2089,364291,34213973]),
  (386,3220437752017973038642054045638562394699476387698794829767,1953,1954,[2837,8612235803,2245157,12449803,7140611287,285631,0,5693460489719,4483,104479477,179483,5279,220666049,0,40639,41023,482819,101611,4421,326947,0,23293,0,112019,0,0,377584871,2063,3511868603,578183,85429,2579,0,1230791194205231,0,0,32213,127837,0,0,408403,0,658961,3687247,0,2591,11664373121,135349,58937513,8329,4337,61221529,376483,36373,42961,2017,4793,22120593799,3361,304706524705123,1948421407,1115539,197609,1097209,0,2207,99409,68699,0,62597,0,11923,64928249,0,5843,9209,95813,2273,745621,6529,12547,23269,53551,5657,7349183,1795841417,54401,0,6203,13259716097,361511,55073,615028805617,2663,269057,26157799,66104867831,3089,6311,37062383087,2217537319,0,148091,4267651,825593,139663,0,478957714861,6827,627169,20271197,10559,1240957,11278313,22453,2447,12497,0,0,0,3947,6411291659,3841523278304209,7161859,19777,354911,0,0,6341612219,14758277,453131179,10181,87832371788815417,2917,269825789,38008237,155593,8389,17325811,28027625537,1123631,5323,3457,1040692099,121493,6151,487062133,9078367,110419,261379,17467,3556680359,18195283,13267,1796666479,106283227,17623,97777,7307,4733,0,9479,20293873,6047023,138247,175380964211,3929,22751,3028930901,36677,11542284757723,20623196597,0,2379659,4007,396881,2099,24270831691,1055107257916043,6845353,1915729757,5146639,15739,98321,31379,0,86201,0,300066017,65381,32983,4127,3020999,0,67181,0,6460709,6841,76837,628423,0,0,1946429,565979,1111741,16193,50261,5351,54493,10903,0,1852304809,155783,94961,7867,38125903,13249,14939,0,0,6149624989,4391,6317,0,7477,5800433,7583,1237384231,771357721,0,75407,12024319,2029,1621699,343193,0,80706042779,567863,34810493,49451]),
  (387,5970826323939933890216033317617446599912243900786470092059,1971,1972,[3469,361363,0,8247103,0,10501,9872299,86049451,0,3527,167537,291951805606687,0,9041,0,7477,36728969,19813,3259,34753553,7717,895702769659,8346077,111509,78779,16487,2117321,28597,40151,10271,15467,6571,9091,249677131568933,46663,0,4157,44123,54251,0,2124679,3079,3613,3492631,0,0,4231,158630531863,12409,11091467,960977,16645183931,3041,28817479,0,936769,0,4093,1480033103,36822497,2849419,24179,104934761963,5873471,2609,13693,18848653409,32363,0,5910769,0,1533046841,2732021,14939,0,47591,2237,42839,3221,8837,25553173,1025393,5303,0,30983,16937,16879,0,121258999,5011,7151,31267,160753,320687,282724049,36947,5483,28211,69383,0,0,0,47604466003,14047218509,3611287,42179,2169992575627,829967425493,1135210381,1663547,17333,0,79822307,3511,35434921,6793,6217,227489642551,3573491,2999,2833,7573,161339,109841,2953,130773449969,328633,1168859,0,804989,150517,2586709,45863,277757,3541,122954837,2289817633,17209,76597,8539,3371,21101,4827211,6037,247583989,110967161,24687493208629,15193,2564917,0,8941,7793,129461,370399,28277,2348747,2675316759283621,7606981,0,273929,0,1480541,0,34127,45918157193,14943809,2467,2689,0,5689,0,3867713,223936403,8839,11731,0,4096297,68869571,18289,4283,107843,71347,5366737,29928911711,11083,23021,63854171,170633,4532863019,36493297,587292847,0,225193363698649,11897,0,305600369,0,2377,200041,66797,1350176021,7370168009,48187,5261827,3461,103967,9349,467671,2917,456969427,314597,0,122277577,47071889,0,0,14923,513511,6599,7949,0,16453,115963,30341,0,4133,850243,82903,3463,16795139,33413,5869,2887,18541,28256771422007,85549279,1237763,252533,1852663733,21163,18481,2767,225658123,2542792238617,171465103,4723,187361]),
  (388,1147339425656386565091987686757103135022221131088675456956889,1991,1992,[0,91914593,474119,2971,5323,1123973831,4129,3553463,1290293,404941,0,301378291,994447,7919,8831,0,3745243129483,19945241,52395899,55550191,190172921,78229,5683,15661,4759,2713,980827,196297961,134393210408053,2473,0,3041,5399,452633873,6257,1540169,5879,5494387,5099,0,0,172243,762233,0,267987271,2591,0,2939149,7759,0,325833659,4447,3739,24851,3793,3733,35381,0,0,3945701,13671353,1831554810149,94727837,28097,0,0,196039,819017,18947,15809054929663,4415639,0,61729,4054499,2046038963878051,13799,0,0,102503,0,0,35969,0,87299,0,15053,106657,168810287,16547,592343,1252991,7038100649,20731,151523,27437,0,3082016633,2671,77983,43200299,121333,19819,13793557,23531,204347839,194867,2789,247425851,3722683,2243,163775450123,8101,2357,83339,146766779,0,3576943,116881729,2762496891829,19477,30853,55577553547409,31333,1185851,0,4373,98041,3019,0,5279,2099,3083,0,129419,850331,0,0,354143,435983927,3865991,333757,2027,53254231,0,867743,32251,221984561,1529977,4729793889728367748126339,42841,0,24473,8513,247649,35573,11173,0,112459,4363,6481,1667233,41387,21727,3307,21737,71391191,1336801696457,132817,3319,10619263,5101,0,63540703,0,2143,1581941916287,40196729,5233,3373,640499,5147,28604297,0,9743,0,35227,3947,63901,41045505749,2287,39847,3193929653687,56999,383802389,99133,172933,4057,181922603,44867,0,142167353,0,0,13411,165589,0,0,85691,54198870217,259771,9613,51583929193,0,2531,13877,36097,13841,17977,133250189,161047,1356737,9337,145389679])
]
set_option maxHeartbeats 1000000 in
private def gaps_23 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (389,41195259376720670639274607501536349175427156715255542583523,1985,1986,[126026807,3943,4598159,72047,2389,0,0,3121,0,95629,19051386281,0,0,477854991307,195029,0,1271903,0,237075257,0,1580536126891,924396064051,17129473,6314933,12211,2039,162577,4217,8289383,3541,12239,0,906539,3546371,0,163567,21529,60923,0,10986623,46199,2441,0,160669,1971679300187,0,2351,3307,141907,4321061,2689,0,9001,22153,8477945167,219577,0,1402231,5689,11311,22541,37997,0,1793761,49363,5077,0,0,6277,251707,31891,5801,2369689877,2473,463055477,3067,305789389537,0,375950973887,397118611,444043,3024499,6121,0,265399,50867,8521,3467,30169,8007720907,2939,2423,202391671,0,5749,3259,0,38048681117,0,11044997,93607,5227,4790047,41651,109199,17420077,0,0,12820151,4124953433,0,35969,203843,23459,7159,41959,49131827989,2287,0,481667,397323161,5791,10867,11503,21019,101895847,14767,645181020023,0,2719,19146344263,243673,0,215917231,1605551,2069,15551629,4945849,113093,18773,1181245699,22229,38354653,4704481,196549,2122633,19571,0,6899,67153091,3299,244471,5839,14731,9451141300873,0,39733,5303,8947699,167413,8340127,119237,9293,0,130099877,772691,4349,3191,178788081709,5026902679,26994167,3647782513,5189,12031337,362333,0,37049,112771,3617,17595679,229343,12799,10853,87728981,14303,688918271,2087,2207,30253,210199963,42488233,31541,923659183,3323,55049,3221,441458153,0,2994547,552990371,436289281,12601,0,1147997,0,129001,2137,0,23197,1096741,2503,12230922761,4437709,0,4597,1316963,55051,0,3556087,33589,1412227,260997259,0,257263,167899,2777,71527,7451,5959842241,4652567,44017,213195803,5897299,14140457,2315471,2426639,227426149877,83257,4666905963703,0,2663,1342934893,2790328696417,0,5136463940929,2609,5010104409282569]),
  (390,282057162658300079012042031304738708006057460859410091409,1943,1944,[4409,3514137672347,2689,3098199298609,2129,4219,2273,8513,616289,31219957,2377393,0,2204669,4679,5317181,63377,666488171,188285729,0,3169,73681603,0,0,1026197,13477,7703,0,171251,9855371,0,72379,2551,0,0,635989,2153,56390839,98033821,0,7122793,0,2176423,19447,0,23753,221907053,23593,13513,8049967,6529,48497,591089,8665949,13167953,6076943,23909,0,31541,0,9838521019,0,2731,3637,3709,0,0,4759,0,4297,0,0,318229,2531,114252867807619,21517,0,10159,10321,3323,0,17639777,17489,69772757,77267,12923061949776518188004683,401555074071791,311291,182779,566939,108139,9547,88558609,0,2683,85717,0,5824124567,3163,0,3970186457,19309,765211,0,334973,0,60564836303,5973329,17359982780057,121342790119,1870147,0,0,55081811,1127527,0,59129662073,20218183,308148708313,6907,33149,323215723,9337,80885617,0,0,0,1670368177,5147,2903,0,0,0,68917,3610837201,0,0,28619,4665149,0,21716151773,7210243,244003,13997,5153,2301197,33964019,197083,46229,1041139067141,4639,18251,10135933,9777305760637,0,0,16481,5668924381,19937,7057,345519091,10067,7603,9343,18933043,93787,32630947,962489141,4003,94603,2396029,0,198571,13807,316073,3079,0,12715923526337,3203,4769581,0,27114499,6779,0,2116949,67427,127301,534599644344967,0,246017,50989,0,881899,0,4777159601,8501,12959,71713,100649,118621231,12203,3495953,177127,2237,9387047,599270599,0,0,3659,0,35593388997563,2711,1314769,7534375201636949,2687,0,13544201849,69991,43496359,2787503,25913,1002289,520957,112867387,0,2801,85203607,2887,8689,8467,515793250289,6254323,1128150331703,0,4243,829399,2347,381739,10753,26693,0,14191403,20681,246349,477553,48424963,0,782723,9109,4397,0,49603031,10333,2170871,4523,170141,440133623,75590853307,10822117,116993,1329707,61991,9871,0,3167,0,705794051,4888512341,655289,7333,2749,11974253449,276019,7507,32257,337077899,138130392737,595381,13043,0,10883]),
  (391,6975314597715707114085355880039701651744475408820830799739,1977,1978,[63719,78229,33967,9029,219971,17322119,0,4787,18892469,24976387,228911,8423,75753061,60383,121357303,1569553,35053,0,10426951,4575137843,0,98689,3095184017927,0,15567461383,453119,62191,42349,318263296128076721,7123462350541,4099,905118923,0,4037069,77269,0,2473,10273,604547,306691291,0,91183,0,12277,4003,0,128341,1353089,11969,11273,2381,75979,3293047,581551,38275499,587291611,352258425191,636241,259943,5743,1549699637,2538557617,153739,119027,107273,18307,3821,65755399,28569341,21529,2761169,59578667,17033,23029,14389,0,2087,3767977,593998519,6661,2053,11087,2481300167,2161,934441,0,2069,8081,0,4257410375936741,37561,1659109,3491,28433,2234737447,54666881,4657,237467,2833,2789,0,0,33941,5849,82811,155124247,1002457,20353,16529,3401873755909,77977,29501,78929,8447,0,164113,305803,92003,164173,3383502971,0,0,76319393,8429,8842591,337949803,6827,279023,52223917,9103,45139,11071,10159,231331,0,3469,9649,1091135827,8053,28229,16369,0,90289,30757,0,2804187049,0,313588871,10208646499,22058749,8641,2131,11867,406339,63241,117751,0,0,8969,1156229,2113,5741,18233,123449,4259,202061,41189,0,52757,60937,0,176789,188953,2437,12260033,214771,9319,2503,25679,74265647,284735371,2477,204431,208279,67714334197,13291753,3062989,45631,208073,0,1289801,375451,4532813447,0,9973,4391,2538765108071,67511,0,1229561,19572461,0,113356687,966389,0,5861,61521983,310237,154075857911,20443,0,589512997,86083,447900347,10559,88513,24781,0,1523959159,67247,188985553,548465941,234361,95834311,96100972883059,2698101409,962861,2549,6047,0,0,0,71569,456911357467,3209,2011,35803,2253151513,0]),
  (392,30946805937061066428830561183582692686200902300127788960847,1983,1984,[2213,24197,0,28393411,9907,112551661,262009057,25183,480439459,27457,110749,323755027,22871,0,0,0,0,23279,1661646187,0,330899,43086839,5113789,28219,20921,11159,0,26548729,0,99767,71176661,1463879,137567,331349,629893793,19001314291,19447,0,90887,2143,1572419,3083,2339,81231419,123707,7589,0,4789510543,58907,0,1383879863,49194418627979,99901,3739850629730074280107,0,11015841143,0,0,2939,23977,2593,3037,295942747,112877,20443,0,393629,0,126911003,78764993,13523,0,1930603,0,8089,26365777,328357,718262443,163543,3709,939669733,2029,154147241,1171199,0,472697,20965111,9677,0,105167,2437,846327141509,0,12391,13103,3123007,38228587337,18988943,4553233,51859,2441,839903,1876084650953,0,70549,159293,732489841,1442012389,0,3236071,0,149551,9413,26891,8761,1552913,52207343,90793,2633,5641,1347877,2099,46402387,13411999,282461,13121,432519349,127261,15271,1631897,54917,31849,2803,215587,0,57041,36230993,2137,43649,31573,6427,31686044749,39848584571,2491891,1323199,49193,482494196423,107927,1003729,7499,7127,0,0,16231,0,0,132001,19213289,0,0,2293,1385429,40973,714283,421493,11769137,54347,68356257758141,312887,0,2819,0,1578001,2971,42839,4441,358239896719,64109,6581,6473,1494137,0,135607,48787,173267,0,60013,40587941777,9323,23459,5791,1523377,694511,1228243,2999,2281,11887,4943,726043,352604125387,9439,4493,29287,2953,409573,0,117833,0,1574717,17333,9467,90359,694081,0,2251,185291,0,28027,0,0,4855109977,0,105323,1019646269,7653797,455219,2843,685717,37861,696644213,0,6961,0,16747,1863335842559,58453,9525779,32625469137997,62039]),
  (393,6258313592519692235585266129129595290330480893463299774427,1975,1976,[58817349187,0,2311,17389,272191,7159469,0,6916025437,21512539,66503701283,2207,6881629927,67961,2069,6781,192191,0,29947,11549,21517,161957,102810030013,32719,29879249,9391,4521217,0,54799,0,4733,12563189,7213,79901,4603,0,2981311,0,867343,7027,514528891,0,1360634833,7307,18143,12421,586459,93471596693,389023,0,4259,18787,5354078893,0,9721,251831,0,0,23167,302416703,180391,872334665351,2141,2729,0,0,13649,4767949,241463,0,11699,2399,0,35419,1333419933289,1695817537,126943,2384110433941,178950628777,0,2797,7791448214597,167393,34267,7039,26309083,0,15958639,4294903,10639,189467,11749237,0,2350973749,183299,4553473,0,326523319,2879,367841,414691,9550199,3881,0,16363,346739,6053,0,1613471,88977526097,0,116789765353,0,559991,1450690778309,266637199,329935102039,6121,5503,4445557,4967,0,2297,15439,0,0,2650619,454297,0,0,14137681,1261325909,51949,139399649,1977429413,0,863887,2837,4997119,870589,2659571,0,0,101741,0,86297,11946827,99236083,470749,952681,69767,142103023093,2417,5266577,13331,846187,21929,2683,9479,2089,95731789,6133,0,4160947991,79280177,96513191,4871,11329,35023,410819,115575694141,3301,6323,14057,4759,2269,4001,2380673197871,2927,21559,99000029,28288607,110269,51071,0,10181,0,0,5069310032179,260671,0,0,4061251,0,6427,1839653,2347,90373,1360579885153,0,3023,0,13046029,34739,30559,514445154913,0,0,5919929,28914437,822761,0,120713598077,22027,5309,175993,9463,8189604748333951,0,5659,6141203,0,1694669419,164011,6449,3354316103,0,0,13967,628781,4789,251417,1546238671,225067481,2953,0,0,1941151]),
  (394,3715890594080311381888305149003662566638111139366603474043,1959,1960,[0,46687,4021,8150281,5440922764283,6203,9871,11222851,3285421,10530691,23633,0,10891,6917,4729,0,5717,63409,4026509,3646337,2089,228337,3109,22051,41453,28541,9803279,3049,1231381,21211,3307,186757117,0,3697,0,3589741,983657074531,209871073,137183,1481801,126601,4219,0,5557,16434311,23251,0,196543,0,14081,29433961,2699,71917,0,444708026057,0,0,98641,13477,93239,3793,45966553,4396480643,584089303961,1552123,11443,21493,38762719,284068511,484061,39164371,1570963,1322897,3643,254725643,649067549951,0,119633,4813,0,376501,2887,1559800861579,224033,4969,15592427,0,73361,140940533,1185010759571,7113606001,0,87678119,0,139411667,0,3176377,12110873,0,11071,5639,373157,0,41959,454756111,339539,4523,164621,240497779,0,84221,8287,1499167,0,0,41201,190271,0,17467,5308609,0,13868766629,824489,2341,3352831,234341,3826661,281381,2039,6287,36073,34457,122483140151,0,4759,51691,228587,15276043,551093,411287,898243,34781,0,82997581,11437,4933,2803,1964951,4463,9199,1594867,31601,5362117,31990313,6251530097,0,363989,39373,803483,990889,14629,7867,0,25183,1759717,518830694971,0,5873159729,3019,14546087,876141266947,70117,164881,34356163,30581669,8719,4397,6679,4029940303,36883493,0,15007807,176459,2417,22541,0,26289911,0,71923157,2297,1130699,6691,132996307,40357,20231,4111,97309493,4801,10039669897,739282339,17118797,25289063,5807,14783,118843,4561,2753,46722761,31327,37967,49937,3371,0,34877,1485950891,81786553,364583,489941,42923,0,0,342416489,11299,2381,107101987,68537197,0,158927,2333,15031,19717,71089])
]
set_option maxHeartbeats 1000000 in
private def gaps_24 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (395,5142012565554764062932502198935033620128505484137960476619,1965,1966,[405221,352287241,75773,8527,254627,0,4027,0,24875141,11855329,107857,3760843,7817,25760359,930289663,3671,2789,5711,635095857001,63378173093923,139999,89567,0,43717,1333693121,47717,447011,0,116250401,0,953693119,117823362439,0,86474977,0,197010431,47221,1332979,3331,2441,39227,7433,0,131477,0,7697539,7440227,0,9547,2953,21958877,3474371,0,54623,0,63617,8807,6855089159,1174115646787,398273,27647,26083,0,512379757,0,2591,586363,16069,671921,2137,189362233,109313,12706453043,0,69127,11629058003,9103,669863,784697,1332620491,17789,107980924663,56519,222177083,3329,1458833113,582643,68956995199,24923,3186919,3407,31667,69011,16993,35839,3884017409,5147,0,0,520969,143261,1307353,0,0,473719,1164629,2543,907343959,0,171243899,1626791,0,2639923733,3119,114797153292691,2016554485943,108543937,30283849,0,199309856483,316133,309179467,3907,1083871,0,572941,16333,93139,27953,215403521,389399,3851379011091028799,26309,566833649,37813,160553,0,12569,6703,2111,5202727,3163,519104167,21328496719,2287,330287,0,5361913,5227,5507,116818297,0,0,6653,2000699,0,7159,0,24137,19319,400297,13007,0,1195969693,3590051,282103,463973,2081,194671,149924351,0,1518919141,83701,0,2381,1009237,8123,889197419651,24229,20659097551,0,0,0,14723,445771,231752722363,49123,2729,343667,2249861,386876931451,29256883,0,57839,284068937,29473,82619,94309,0,0,0,11251,1227360348303373,343161919,0,4219753,0,0,0,213263,9068897,3049,1629071,0,0,915148237,25616671151,2673484444583,96761417,33353,18167700899,129061,0,922081,2297,0,438467,36901,58165171357,846179,4964699,204301,5465783657,0,6008791]),
  (396,39152946608367843001315313379951020080172915951780516813,1927,1928,[335258365695548149,87403,2971357,2731,0,4253,125261,2113,518521541,46889,2287,4441,9419,82757,6703,28013071,0,0,0,45218363,7513928341,2281,37561,3387174983,16103,388009,9209,0,2747939731,312677,3461,29018977069,1233641,500719,819101,2297,1776833,26053,44055283,13824463,713515843,4219513,2656211,721945450370447,4799,45343,55496677381,201709,58546646731,307189,13156930081,7607,2593,7457,0,2117355246289,1543169,156901,0,51599,0,14447,66643,28434552589,8713,3457,11257,0,6863,8881972425127,630941,2917,6506243,4861,87912589,173543,2339257,0,2111,3701,7875073,2878147,179096993809,3373,9719,24907,2467,3491,0,2539,4643,86075321,22259971,9241,1763131,69691,330401548903,364082815891,5641,136511,0,176753,8753,17159,658274971,8111,1517321453,373193,7238038729,0,46771,0,3137,32713,322459,0,2797,37853,4397,5431,107585029997,0,0,42293,33199,189613,0,2994150851,2953,36929,118917990933823,70877,38891,46023541,233571167,98473,38447,60245712959,415223284123,3156584250821,35720908739,33151,6770113253,340632602119,3917,0,2166635843,11943257,12838753,1279628011,11927,6869741,6521,0,19603,5021,276781,0,10789,6782561,113041,11399,109141,3388481,627638255693,412312309,18385139465659,7103,0,94399,11887,2970116887,1350313123,4721,0,11820883,22945777,6454597,887903,1595653,14063378519,0,362749,0,158625344503,7774533948281,135859,26704259,0,5039,29727673,14797,281368441511,2540407,0,15588203,2833,0,5807,9221,3121,684163,8731,15417511,19937,16481,190876307,446417,19141,303827,362237,4493,0,0,5801,832621,75990217,10073204111669,5227,2693,3607,667421,52837,3041,6314459449919,0,4481,0,186128587,26229893,9181]),
  (397,590586068091373812177513240349524270942853084313913563934043,1989,1990,[131591,0,18587,0,4082021,0,332489,0,1920318442781,135271,0,353576969,591827,654427,21727,9739,155047,20323,0,108312557,28541,0,108332647,10554827,15329,61223,8209,0,669479,572705321,6657449,0,23753,2027,17467,6619,21701,95089,4205797,291636253,1314194311,156371,5026523,2111,9767,3988109813,55400586851,7672787,22182607,0,3559,35205991,0,460017469217,0,13841,2692303,99487,862649,2106971227,5647,98009,0,52836857,11719,4003,1578047,46103,0,7489,93097,8941,12619,1805628832009,2069,14741,1768884347,617739887,0,712651,60169,0,771543537553,0,2333,179461,5732827,18253,42943,490921,85407613,0,32749,587053,60733,31585501,8803,676931,4201,240353,352123,15887,0,0,0,152249,0,4871,1300253,1602919,20849,172853,5581,74586422346913,764839,238611181,6247,3061,2801,0,2791,3788861,31387,34646531,2969,195311,83933,44129,1253723,2339,6841,5323,22003,570253,28306424129,222972073,26693,29041894747,182929,4398811,0,0,115873,10667,33413,0,15384251,0,1823429,46613477711,1180709,0,684289,7187,0,609503,7948261,7211,17489,79043,86197,8543,5623,2579,2531,44017,289139,2221,2781743,420097,4254671,9629,2693,2039,371633,0,35107,140235247,76216925111,89261,2237,27673,2903,14584228319,0,2389306559,400157,2423,1169754390157,7321,5387,65659224432493,790747,3583,11987,2547579137,5101,2207,41941,2503,9349,13759,12227,1105913,313249,21031,2527597363,305441,3343,3511,35032172489,72577,671451539257,752705641,902204717,105309667,0,22193,137938421,69151,1623829,27497964437,11523042499127,1280401,104789,81492893987,0,275453,218186827,70843,23992907,128608177673,7012487,2897,506591,2441,5237949187]),
  (398,406300682282537239240769099430901456908941416657576657636193,1987,1988,[183465617,38327,140741,260327414783,4451,15881,34261,0,2696402280071,199501,0,2146009,18049,517095374219,3499,17729359,10001903,1834395601,17987,0,4657,14887,23687,3547,4523,0,502446309823,1282988263,3033069439,0,195593,257508359,0,36389,0,4637,4808911,0,41957,9533,273281,4139,19472906813,0,2861224181,87425131,2081,301501,21773,270421,93559,0,115099,56687,0,558931127,8543,1309093,261071753,2489483,245177,73964982183707,2357,0,2129,1277249,5337793427,0,0,83999847266011,55457,532217551603,16487,13606545011,3381017,48017,158381957,435503,2281,27481,2488188389,2767,0,2833,24974321227,2412222779,0,0,1495447,8796761,2234143,0,708099661,3023,100875343,148997,0,0,3477811,3209,0,260317,0,3529,2417,165644993,0,0,4457,5231,1413317137,2782353779,38677,63997,4877,11823797,27211,2298618131627,39103,36401371,0,18863723,57737,2857,813749,531353,7996711,0,2083,3181331,65837,1191019,2741,1843981,32074283,5197,385001,2457953990071,4969,84913,235979,559643207,9791,0,3167,0,283487,2252345989,16339,5581,0,3137,4621,0,2175269947,4649,4909,3779,7164329,370061,3061,19423,2637961,21247160273459,3851,119997043,3191,7393,5378231,213298860367,26981,93383,18030928261,127079,150907,0,1287353,36529,6208733,8081,6389,5347,20694493,70223,2957,715577,0,4303911062123,0,48915631,2655571,10356193,632001803,13159,15727,53678965137883,2742284491,459703,11789,610957,74527,4919,0,2689,0,487793786189,1219861,1093327,50191891,55217821,195809,27791,748283,3323,4589069,1747181,19079,2789,0,93889]),
  (399,53891855212240318504859944237240935903233397114006341,1895,1896,[24077,0,38532071,18550559,65942683,511148111833,0,14864071,1701391,79665119977,1748029,26737,27793,3822037,7951,53584995251789,6043,42701,73237501,611698621,807024453041,23539481821,197892133,8677,56345741,13832115067,85445533,0,2792551133,1331785649,3455266553,28231627,1167599,106963,27583,5309,0,9166166918509,8573,1521677,0,0,61967,510045839,10463,44221,8581,5813,12492397,22210203833,0,23339399,0,0,0,0,17807269983199,0,0,3833,13711,321490153,20504095907,0,7129,4363,10489421,3251,154396427,109469,136561530713,19777,12703,4003,646993,97931,23759563,0,8563,13740901,155209,12113,35851,0,3733,23857,2801,860939,47407,6301,0,61121,61813,8377,1208561,1025209,107981543,0,29129,305717,21517,2927,85333,8317,3115039009,30949,1140498241,0,1798529,2741,53623,0,735827189,0,30677,12101,0,2632051189,3427848971,1068960943,17203,56995209979,3037,0,159918122597,55249,0,0,0,1250939,10161797,90737089,47609,278881,1830571,29537,6379,20789,2621,127297,2857,0,4127,0,467076098347,40823,0,359407,21377,24334927,0,0,21397,485365703,1013729,23497,21151437647,117423181747,7583,5807,60053779,2657,2707,7252807,7177,7414151,21145991,225754379,140839,2753,1339778899,2286199,4361031419,5331691,7243,2507430907,1156819,9043,3474797,2535907111,0,0,88962095533,1211489,3121,0,781483,2670225157,2557,157979369,991410019,0,1121076377,3319,617447,11909,4738540696873192787407,87743819,154543,1462872606673,0,79903,2263879,0,14929,113287166851,537611,2828053,0,251159,7248378091,615829198529,2347,0,0,16529,0,234287,231893,14149,493813,0,0,0,4211,38699,3467,25663740007,5521,3391,90089,15254378203,0,411049,5666288051,2251850891,50053,0,70409707,0,4637,204246017]),
  (400,15848645757237170332266306025344629951337383026446270255661,1981,1982,[3075161,1147432549,159263801,1716647,1002241,172607,1596251491,161278979,149531,1110367681,74663051,2027,24476929,246930977,126151,3259,2372873,139367,12161,27407,634927,483910948837,6151,244589,36653,6691,8329,34589,103981,138528889,16729,11911678661117093,2579,0,2530277,96156026437,3767,4967,2753,5641,87291907767079,182593,6871,51535013,6576768061,0,258151547,0,1400939,0,63599,0,3664310251576157965907585279,19546477,12119,1380227894473,1520329,146085487,3851,4397,89767,1371551,0,141181,88861,126223,2473,3889,108631,1960163912999,3803,8157320656721,0,0,379531,444754169,2971,0,2389,1756452449,992570792065789,261667937,0,17041,4349,12277,1072444474633369,1813148993,332943089,20089,30727,487463,263213,32413,18388823797,338254489,111869,0,0,31333,23497,1660553,6803,3227579,250293973883,1483711,28252702623947,693397,3457,2763967,3797,2531,82217,29342513,0,14541691,2186424901,126597619,49068388063,4153013093,13219,2903,3461723,449797,8294959,22035443,18691,28649,0,1737161,543359,0,0,0,64663,2713,0,949987,153929,0,761719591,27091434857,8353,0,54059,1371397,7759079,0,802429207,11491,236484497,0,7883,29269,3511,1057781,5113,15113467,100507109,87433,662387555213,5153,23461147,13093,78929,10337,5827,0,16916623019,2405069,103628428039,176713,29327,32327,142710280213,1316998546679,234917,121020947,9549385740589157,109913,38337599,0,928079983,4889,1445047,10651,4357,875438287,789288133,5507,0,2129,44753,131969,116950849181,23407621687,20697408551,51637,951791,0,306023,335292580547,0,4271,14389,522829,101879,3011,0,4177,106631225557,15895402693,20371122139,2533966817,5557,4289279,19328501,936679,70459,2211715417,151916293,15083,0,353879,115891,7637659,4445621,7949,5777927,203330095907,0,0,66919,21121,205633,1463953219,2646773])
]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_0_ok : checkGaps 251 gaps_0 = true := by decide +kernel
private lemma gaps_0_len : gaps_0.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_1_ok : checkGaps 257 gaps_1 = true := by decide +kernel
private lemma gaps_1_len : gaps_1.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_2_ok : checkGaps 263 gaps_2 = true := by decide +kernel
private lemma gaps_2_len : gaps_2.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_3_ok : checkGaps 269 gaps_3 = true := by decide +kernel
private lemma gaps_3_len : gaps_3.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_4_ok : checkGaps 275 gaps_4 = true := by decide +kernel
private lemma gaps_4_len : gaps_4.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_5_ok : checkGaps 281 gaps_5 = true := by decide +kernel
private lemma gaps_5_len : gaps_5.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_6_ok : checkGaps 287 gaps_6 = true := by decide +kernel
private lemma gaps_6_len : gaps_6.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_7_ok : checkGaps 293 gaps_7 = true := by decide +kernel
private lemma gaps_7_len : gaps_7.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_8_ok : checkGaps 299 gaps_8 = true := by decide +kernel
private lemma gaps_8_len : gaps_8.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_9_ok : checkGaps 305 gaps_9 = true := by decide +kernel
private lemma gaps_9_len : gaps_9.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_10_ok : checkGaps 311 gaps_10 = true := by decide +kernel
private lemma gaps_10_len : gaps_10.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_11_ok : checkGaps 317 gaps_11 = true := by decide +kernel
private lemma gaps_11_len : gaps_11.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_12_ok : checkGaps 323 gaps_12 = true := by decide +kernel
private lemma gaps_12_len : gaps_12.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_13_ok : checkGaps 329 gaps_13 = true := by decide +kernel
private lemma gaps_13_len : gaps_13.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_14_ok : checkGaps 335 gaps_14 = true := by decide +kernel
private lemma gaps_14_len : gaps_14.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_15_ok : checkGaps 341 gaps_15 = true := by decide +kernel
private lemma gaps_15_len : gaps_15.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_16_ok : checkGaps 347 gaps_16 = true := by decide +kernel
private lemma gaps_16_len : gaps_16.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_17_ok : checkGaps 353 gaps_17 = true := by decide +kernel
private lemma gaps_17_len : gaps_17.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_18_ok : checkGaps 359 gaps_18 = true := by decide +kernel
private lemma gaps_18_len : gaps_18.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_19_ok : checkGaps 365 gaps_19 = true := by decide +kernel
private lemma gaps_19_len : gaps_19.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_20_ok : checkGaps 371 gaps_20 = true := by decide +kernel
private lemma gaps_20_len : gaps_20.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_21_ok : checkGaps 377 gaps_21 = true := by decide +kernel
private lemma gaps_21_len : gaps_21.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_22_ok : checkGaps 383 gaps_22 = true := by decide +kernel
private lemma gaps_22_len : gaps_22.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_23_ok : checkGaps 389 gaps_23 = true := by decide +kernel
private lemma gaps_23_len : gaps_23.length = 6 := rfl
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
private lemma gaps_24_ok : checkGaps 395 gaps_24 = true := by decide +kernel
private lemma gaps_24_len : gaps_24.length = 6 := rfl

end OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  open OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1 in
  intro k hlo hhi
  if h323 : k < 323 then
    if h287 : k < 287 then
      if h269 : k < 269 then
        if h257 : k < 257 then
          have hi' : k - 251 < gaps_0.length := by rw [gaps_0_len]; omega
          have hg := checkGaps_get 251 gaps_0 (k - 251) hi' gaps_0_ok
          exact gap_of_checkGap (by omega) (by simpa [show 251 + (k - 251) = k by omega] using hg)
        else
          if h263 : k < 263 then
            have hi' : k - 257 < gaps_1.length := by rw [gaps_1_len]; omega
            have hg := checkGaps_get 257 gaps_1 (k - 257) hi' gaps_1_ok
            exact gap_of_checkGap (by omega) (by simpa [show 257 + (k - 257) = k by omega] using hg)
          else
            have hi' : k - 263 < gaps_2.length := by rw [gaps_2_len]; omega
            have hg := checkGaps_get 263 gaps_2 (k - 263) hi' gaps_2_ok
            exact gap_of_checkGap (by omega) (by simpa [show 263 + (k - 263) = k by omega] using hg)
      else
        if h275 : k < 275 then
          have hi' : k - 269 < gaps_3.length := by rw [gaps_3_len]; omega
          have hg := checkGaps_get 269 gaps_3 (k - 269) hi' gaps_3_ok
          exact gap_of_checkGap (by omega) (by simpa [show 269 + (k - 269) = k by omega] using hg)
        else
          if h281 : k < 281 then
            have hi' : k - 275 < gaps_4.length := by rw [gaps_4_len]; omega
            have hg := checkGaps_get 275 gaps_4 (k - 275) hi' gaps_4_ok
            exact gap_of_checkGap (by omega) (by simpa [show 275 + (k - 275) = k by omega] using hg)
          else
            have hi' : k - 281 < gaps_5.length := by rw [gaps_5_len]; omega
            have hg := checkGaps_get 281 gaps_5 (k - 281) hi' gaps_5_ok
            exact gap_of_checkGap (by omega) (by simpa [show 281 + (k - 281) = k by omega] using hg)
    else
      if h305 : k < 305 then
        if h293 : k < 293 then
          have hi' : k - 287 < gaps_6.length := by rw [gaps_6_len]; omega
          have hg := checkGaps_get 287 gaps_6 (k - 287) hi' gaps_6_ok
          exact gap_of_checkGap (by omega) (by simpa [show 287 + (k - 287) = k by omega] using hg)
        else
          if h299 : k < 299 then
            have hi' : k - 293 < gaps_7.length := by rw [gaps_7_len]; omega
            have hg := checkGaps_get 293 gaps_7 (k - 293) hi' gaps_7_ok
            exact gap_of_checkGap (by omega) (by simpa [show 293 + (k - 293) = k by omega] using hg)
          else
            have hi' : k - 299 < gaps_8.length := by rw [gaps_8_len]; omega
            have hg := checkGaps_get 299 gaps_8 (k - 299) hi' gaps_8_ok
            exact gap_of_checkGap (by omega) (by simpa [show 299 + (k - 299) = k by omega] using hg)
      else
        if h311 : k < 311 then
          have hi' : k - 305 < gaps_9.length := by rw [gaps_9_len]; omega
          have hg := checkGaps_get 305 gaps_9 (k - 305) hi' gaps_9_ok
          exact gap_of_checkGap (by omega) (by simpa [show 305 + (k - 305) = k by omega] using hg)
        else
          if h317 : k < 317 then
            have hi' : k - 311 < gaps_10.length := by rw [gaps_10_len]; omega
            have hg := checkGaps_get 311 gaps_10 (k - 311) hi' gaps_10_ok
            exact gap_of_checkGap (by omega) (by simpa [show 311 + (k - 311) = k by omega] using hg)
          else
            have hi' : k - 317 < gaps_11.length := by rw [gaps_11_len]; omega
            have hg := checkGaps_get 317 gaps_11 (k - 317) hi' gaps_11_ok
            exact gap_of_checkGap (by omega) (by simpa [show 317 + (k - 317) = k by omega] using hg)
  else
    if h359 : k < 359 then
      if h341 : k < 341 then
        if h329 : k < 329 then
          have hi' : k - 323 < gaps_12.length := by rw [gaps_12_len]; omega
          have hg := checkGaps_get 323 gaps_12 (k - 323) hi' gaps_12_ok
          exact gap_of_checkGap (by omega) (by simpa [show 323 + (k - 323) = k by omega] using hg)
        else
          if h335 : k < 335 then
            have hi' : k - 329 < gaps_13.length := by rw [gaps_13_len]; omega
            have hg := checkGaps_get 329 gaps_13 (k - 329) hi' gaps_13_ok
            exact gap_of_checkGap (by omega) (by simpa [show 329 + (k - 329) = k by omega] using hg)
          else
            have hi' : k - 335 < gaps_14.length := by rw [gaps_14_len]; omega
            have hg := checkGaps_get 335 gaps_14 (k - 335) hi' gaps_14_ok
            exact gap_of_checkGap (by omega) (by simpa [show 335 + (k - 335) = k by omega] using hg)
      else
        if h347 : k < 347 then
          have hi' : k - 341 < gaps_15.length := by rw [gaps_15_len]; omega
          have hg := checkGaps_get 341 gaps_15 (k - 341) hi' gaps_15_ok
          exact gap_of_checkGap (by omega) (by simpa [show 341 + (k - 341) = k by omega] using hg)
        else
          if h353 : k < 353 then
            have hi' : k - 347 < gaps_16.length := by rw [gaps_16_len]; omega
            have hg := checkGaps_get 347 gaps_16 (k - 347) hi' gaps_16_ok
            exact gap_of_checkGap (by omega) (by simpa [show 347 + (k - 347) = k by omega] using hg)
          else
            have hi' : k - 353 < gaps_17.length := by rw [gaps_17_len]; omega
            have hg := checkGaps_get 353 gaps_17 (k - 353) hi' gaps_17_ok
            exact gap_of_checkGap (by omega) (by simpa [show 353 + (k - 353) = k by omega] using hg)
    else
      if h377 : k < 377 then
        if h365 : k < 365 then
          have hi' : k - 359 < gaps_18.length := by rw [gaps_18_len]; omega
          have hg := checkGaps_get 359 gaps_18 (k - 359) hi' gaps_18_ok
          exact gap_of_checkGap (by omega) (by simpa [show 359 + (k - 359) = k by omega] using hg)
        else
          if h371 : k < 371 then
            have hi' : k - 365 < gaps_19.length := by rw [gaps_19_len]; omega
            have hg := checkGaps_get 365 gaps_19 (k - 365) hi' gaps_19_ok
            exact gap_of_checkGap (by omega) (by simpa [show 365 + (k - 365) = k by omega] using hg)
          else
            have hi' : k - 371 < gaps_20.length := by rw [gaps_20_len]; omega
            have hg := checkGaps_get 371 gaps_20 (k - 371) hi' gaps_20_ok
            exact gap_of_checkGap (by omega) (by simpa [show 371 + (k - 371) = k by omega] using hg)
      else
        if h389 : k < 389 then
          if h383 : k < 383 then
            have hi' : k - 377 < gaps_21.length := by rw [gaps_21_len]; omega
            have hg := checkGaps_get 377 gaps_21 (k - 377) hi' gaps_21_ok
            exact gap_of_checkGap (by omega) (by simpa [show 377 + (k - 377) = k by omega] using hg)
          else
            have hi' : k - 383 < gaps_22.length := by rw [gaps_22_len]; omega
            have hg := checkGaps_get 383 gaps_22 (k - 383) hi' gaps_22_ok
            exact gap_of_checkGap (by omega) (by simpa [show 383 + (k - 383) = k by omega] using hg)
        else
          if h395 : k < 395 then
            have hi' : k - 389 < gaps_23.length := by rw [gaps_23_len]; omega
            have hg := checkGaps_get 389 gaps_23 (k - 389) hi' gaps_23_ok
            exact gap_of_checkGap (by omega) (by simpa [show 389 + (k - 389) = k by omega] using hg)
          else
            have hi' : k - 395 < gaps_24.length := by rw [gaps_24_len]; omega
            have hg := checkGaps_get 395 gaps_24 (k - 395) hi' gaps_24_ok
            exact gap_of_checkGap (by omega) (by simpa [show 395 + (k - 395) = k by omega] using hg)
