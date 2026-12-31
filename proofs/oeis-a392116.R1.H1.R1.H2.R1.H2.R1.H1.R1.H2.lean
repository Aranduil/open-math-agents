import OMAReductions.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a392116.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2: exact prime gaps of length 10*k for 400 < k <= 550
-- Source: adapted from https://lefttosolve.com/r/27727#proofs/oeis-a392116.R1.H1.R1.H2.R1.H1.lean
-- Credit: @pankajarm / @king-p3nguin (Pocklington/Morrison + binary cert tree + interior gap checking framework)
-- Data source: Prime Gap List Project (https://github.com/primegap-list-project/prime-gap-list)
-- Extended with BLS75 cubic N-1/N+1 tests, combined N-1/N+1 tests, elliptic curve primality certificates
-- (using |E(F_l)| <= 2*l + 1 over WeierstrassCurve.Affine.Point and Jacobian arithmetic),
-- 8-bit/4-bit MSB modular exponentiation with product-tree shared Pocklington checks,
-- scalar Lucas V-sequence Montgomery ladder with product-tree shared Morrison checks,
-- 3-stage short-circuit primorial sieving up to 4999 using Nat.gcd, 16-bit MSB base-2 Fermat check,
-- and kernel-builtin Nat.beq/Nat.ble/Nat.blt checks.

namespace OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

private lemma not_beq_eq_true (a b : ℕ) : ((!(Nat.beq a b)) = true) ↔ a ≠ b := by
  cases h : Nat.beq a b with
  | true => simp [Nat.eq_of_beq_eq_true h]
  | false =>
    simp only [Bool.not_false, true_iff]
    intro hab; subst hab; simp [Nat.beq_refl] at h

private lemma ne_of_beq_eq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro hab; subst hab; simp [Nat.beq_refl] at h

private lemma lt_of_ble_eq_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have : Nat.ble a b = true := Nat.ble_eq_true_of_le (Nat.le_of_not_lt hle)
  rw [h] at this; exact Bool.noConfusion this

private lemma zmod_mod {m ℓ : ℕ} (hℓ : ℓ ∣ m) (u : ℕ) :
    ((u % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
  obtain ⟨t, rfl⟩ := hℓ
  have heq : u = u % (ℓ * t) + ℓ * (t * (u / (ℓ * t))) := by
    have h := (Nat.mod_add_div u (ℓ * t)).symm
    linarith
  conv_rhs => rw [heq]
  push_cast
  simp

private lemma zmod_sub_mod {m ℓ : ℕ} (hℓ : ℓ ∣ m) (u v : ℕ) (hv : v < m) :
    (((u + m - v) % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) - (v : ZMod ℓ) := by
  rw [zmod_mod hℓ, Nat.cast_sub (by omega), Nat.cast_add, (ZMod.natCast_eq_zero_iff m ℓ).mpr hℓ]
  ring

-- 8-bit MSB modular exponentiation using kernel-builtin Nat.pow (depth <= 35, zero CPS overhead)
private def powModAux (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    match Nat.ble e 255 with
    | true => (Nat.pow a e) % m
    | false =>
      ((Nat.pow (Nat.pow (powModAux m a fuel (e / 256)) 16 % m) 16 % m) * (Nat.pow a (e % 256) % m)) % m

private def powMod (m a e : ℕ) : ℕ :=
  powModAux m a 37 e

private lemma powModAux_zmod (m ℓ a : ℕ) (hℓ : ℓ ∣ m) :
    ∀ fuel e : ℕ, e < 256 ^ fuel →
      ((powModAux m a fuel e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [powModAux, zmod_mod hℓ]
  | succ fuel ih =>
    intro e he
    cases hle : Nat.ble e 255 with
    | true =>
      simp only [powModAux, hle, zmod_mod hℓ]
      change ((a ^ e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e
      exact Nat.cast_pow a e
    | false =>
      have hdiv : e / 256 < 256 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
        simpa [pow_succ] using he
      have hx := ih (e / 256) hdiv
      simp only [powModAux, hle, zmod_mod hℓ]
      change (((((powModAux m a fuel (e / 256)) ^ 16 % m) ^ 16 % m) * (a ^ (e % 256) % m) : ℕ) : ZMod ℓ) = _
      rw [Nat.cast_mul, zmod_mod hℓ, zmod_mod hℓ, Nat.cast_pow, zmod_mod hℓ, Nat.cast_pow, hx,
          ← pow_mul, ← pow_mul, Nat.cast_pow, ← pow_add]
      congr 1
      have := Nat.div_add_mod e 256
      omega

private lemma powMod_zmod (m ℓ a e : ℕ) (hℓ : ℓ ∣ m) (he : e < 2 ^ 290) :
    ((powMod m a e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e := by
  unfold powMod
  have h256 : 2 ^ 290 ≤ 256 ^ 37 := by decide
  exact powModAux_zmod m ℓ a hℓ 37 e (by omega)

-- 4-bit MSB modular exponentiation for large bases in product-tree Pocklington checks
private def powMod4Aux (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    match Nat.ble e 15 with
    | true => (Nat.pow a e) % m
    | false =>
      ((Nat.pow (powMod4Aux m a fuel (e / 16)) 16 % m) * (Nat.pow a (e % 16) % m)) % m

private def powMod4 (m a e : ℕ) : ℕ :=
  powMod4Aux m a 73 e

private lemma powMod4Aux_zmod (m ℓ a : ℕ) (hℓ : ℓ ∣ m) :
    ∀ fuel e : ℕ, e < 16 ^ fuel →
      ((powMod4Aux m a fuel e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [powMod4Aux, zmod_mod hℓ]
  | succ fuel ih =>
    intro e he
    cases hle : Nat.ble e 15 with
    | true =>
      simp only [powMod4Aux, hle, zmod_mod hℓ]
      change ((a ^ e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e
      exact Nat.cast_pow a e
    | false =>
      have hdiv : e / 16 < 16 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 16)]
        simpa [pow_succ] using he
      have hx := ih (e / 16) hdiv
      simp only [powMod4Aux, hle, zmod_mod hℓ]
      change ((((powMod4Aux m a fuel (e / 16)) ^ 16 % m) * (a ^ (e % 16) % m) : ℕ) : ZMod ℓ) = _
      rw [Nat.cast_mul, zmod_mod hℓ, zmod_mod hℓ, Nat.cast_pow, hx,
          ← pow_mul, Nat.cast_pow, ← pow_add]
      congr 1
      have := Nat.div_add_mod e 16
      omega

private lemma powMod4_zmod (m ℓ a e : ℕ) (hℓ : ℓ ∣ m) (he : e < 2 ^ 290) :
    ((powMod4 m a e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e := by
  unfold powMod4
  have h16 : 2 ^ 290 ≤ 16 ^ 73 := by decide
  exact powMod4Aux_zmod m ℓ a hℓ 73 e (by omega)

-- 16-bit MSB base-2 modular exponentiation using kernel-builtin Nat.pow / Nat.shiftLeft (depth <= 18)
private def pow2ModAux (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    match Nat.ble e 65535 with
    | true => (Nat.shiftLeft 1 e) % m
    | false =>
      (Nat.shiftLeft
        (Nat.pow (Nat.pow (Nat.pow (Nat.pow (pow2ModAux m fuel (e / 65536)) 16 % m) 16 % m) 16 % m) 16 % m)
        (e % 65536)) % m

private def pow2Mod (m e : ℕ) : ℕ :=
  pow2ModAux m 19 e

private lemma pow2ModAux_zmod (m ℓ : ℕ) (hℓ : ℓ ∣ m) :
    ∀ fuel e : ℕ, e < 65536 ^ fuel →
      ((pow2ModAux m fuel e : ℕ) : ZMod ℓ) = (2 : ZMod ℓ) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [pow2ModAux, zmod_mod hℓ]
  | succ fuel ih =>
    intro e he
    cases hle : Nat.ble e 65535 with
    | true =>
      simp only [pow2ModAux, hle, zmod_mod hℓ]
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat]
    | false =>
      have hdiv : e / 65536 < 65536 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 65536)]
        simpa [pow_succ] using he
      have hx := ih (e / 65536) hdiv
      simp only [pow2ModAux, hle, zmod_mod hℓ]
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.cast_mul, zmod_mod hℓ]
      change (((((((((pow2ModAux m fuel (e / 65536)) ^ 16 % m) ^ 16 % m) ^ 16 % m) ^ 16 : ℕ) : ZMod ℓ)) * ((2 ^ (e % 65536) : ℕ) : ZMod ℓ))) = _
      rw [Nat.cast_pow, zmod_mod hℓ, Nat.cast_pow, zmod_mod hℓ, Nat.cast_pow, zmod_mod hℓ, Nat.cast_pow, hx,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      congr 1
      have := Nat.div_add_mod e 65536
      omega

private lemma pow2ModAux_lt (m : ℕ) (hm : 0 < m) :
    ∀ fuel e : ℕ, pow2ModAux m fuel e < m := by
  intro fuel
  induction fuel with
  | zero => intro e; exact Nat.mod_lt _ hm
  | succ fuel _ =>
    intro e
    cases hle : Nat.ble e 65535 <;> simp only [pow2ModAux, hle] <;> exact Nat.mod_lt _ hm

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

-- Scalar Lucas V-sequence Montgomery ladder (2 muls/bit vs 7 muls/bit for 2-component qPow)
private def qConj {ℓ D : ℕ} (x : Quad ℓ D) : Quad ℓ D := ⟨x.re, -x.im⟩

@[simp] private lemma qConj_re {ℓ D : ℕ} (x : Quad ℓ D) : (qConj x).re = x.re := rfl
@[simp] private lemma qConj_im {ℓ D : ℕ} (x : Quad ℓ D) : (qConj x).im = -x.im := rfl

private lemma qConj_mul {ℓ D : ℕ} (x y : Quad ℓ D) : qConj (x * y) = qConj x * qConj y := by
  apply Quad.ext
  · simp only [qConj_re, Quad.mul_re, qConj_im]; ring
  · simp only [qConj_im, Quad.mul_im, qConj_re]; ring

private lemma qConj_pow {ℓ D : ℕ} (x : Quad ℓ D) : ∀ n : ℕ, qConj (x ^ n) = (qConj x) ^ n
  | 0 => Quad.ext (by simp) (by simp)
  | n + 1 => by rw [pow_succ, pow_succ, qConj_mul, qConj_pow x n]

private lemma quad_norm_of_nat {p ℓ D a b : ℕ} (hℓd : ℓ ∣ p)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p) :
    (⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D).re ^ 2 -
      (D : ZMod ℓ) * (⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D).im ^ 2 = 1 := by
  have h := congrArg (fun u : ℕ => (u : ZMod ℓ)) hnorm
  rw [zmod_mod hℓd, zmod_mod hℓd] at h
  push_cast at h
  rw [zmod_mod hℓd] at h
  push_cast at h
  change (a : ZMod ℓ) ^ 2 - (D : ZMod ℓ) * (b : ZMod ℓ) ^ 2 = 1
  linear_combination h

private lemma quad_mul_qConj_of_norm {ℓ D : ℕ} (α : Quad ℓ D)
    (hnorm : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1) : α * qConj α = 1 := by
  apply Quad.ext
  · simp only [Quad.mul_re, qConj_re, qConj_im, Quad.one_re]; linear_combination hnorm
  · simp only [Quad.mul_im, qConj_re, qConj_im, Quad.one_im]; ring

private lemma quad_pow_norm {ℓ D : ℕ} (α : Quad ℓ D) (n : ℕ)
    (hnorm : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1) :
    (α ^ n).re ^ 2 - (D : ZMod ℓ) * (α ^ n).im ^ 2 = 1 := by
  have h : α ^ n * qConj (α ^ n) = 1 := by
    rw [qConj_pow, ← mul_pow, quad_mul_qConj_of_norm α hnorm, one_pow]
  have hre := congrArg Quad.re h
  simp only [Quad.mul_re, qConj_re, qConj_im, Quad.one_re] at hre
  linear_combination hre

private lemma quad_add_qConj {ℓ D : ℕ} (x : Quad ℓ D) : x + qConj x = ⟨2 * x.re, 0⟩ := by
  apply Quad.ext
  · simp; ring
  · simp

private lemma lucas_double_id {ℓ D : ℕ} (α : Quad ℓ D)
    (hnorm : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1) (k : ℕ) :
    (2 * (α ^ k).re) * (2 * (α ^ k).re) - 2 = 2 * (α ^ (2 * k)).re := by
  have h1 : α * qConj α = 1 := quad_mul_qConj_of_norm α hnorm
  have hsq : (α ^ k + qConj (α ^ k)) * (α ^ k + qConj (α ^ k)) =
      (α ^ (2 * k) + qConj (α ^ (2 * k))) + (1 + 1) := by
    rw [qConj_pow, qConj_pow, two_mul, pow_add, pow_add]
    have hmul : α ^ k * (qConj α) ^ k = 1 := by rw [← mul_pow, h1, one_pow]
    linear_combination (1 + 1 : Quad ℓ D) * hmul
  rw [quad_add_qConj, quad_add_qConj] at hsq
  have hre := congrArg Quad.re hsq
  simp only [Quad.mul_re, Quad.add_re, Quad.one_re, mul_zero, add_zero] at hre
  linear_combination hre

private lemma lucas_step_id {ℓ D : ℕ} (α : Quad ℓ D)
    (hnorm : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1) (k : ℕ) :
    (2 * (α ^ k).re) * (2 * (α ^ (k + 1)).re) - 2 * α.re = 2 * (α ^ (2 * k + 1)).re := by
  have h1 : α * qConj α = 1 := quad_mul_qConj_of_norm α hnorm
  have hmul_eq : (α ^ k + qConj (α ^ k)) * (α ^ (k + 1) + qConj (α ^ (k + 1))) =
      (α ^ (2 * k + 1) + qConj (α ^ (2 * k + 1))) + (α + qConj α) := by
    rw [qConj_pow, qConj_pow, qConj_pow, show 2 * k + 1 = (k + k) + 1 by omega,
        pow_succ α (k + k), pow_succ (qConj α) (k + k),
        pow_add α k k, pow_add (qConj α) k k,
        pow_succ α k, pow_succ (qConj α) k]
    have hm : α ^ k * (qConj α) ^ k = 1 := by rw [← mul_pow, h1, one_pow]
    linear_combination (α + qConj α) * hm
  rw [quad_add_qConj, quad_add_qConj, quad_add_qConj, quad_add_qConj] at hmul_eq
  have hre := congrArg Quad.re hmul_eq
  simp only [Quad.mul_re, Quad.add_re, mul_zero, add_zero] at hre
  linear_combination hre

private lemma quad_eq_one_of_two_re_eq_two {ℓ D : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (hD : Nat.Coprime D ℓ) (γ : Quad ℓ D)
    (hnorm : γ.re ^ 2 - (D : ZMod ℓ) * γ.im ^ 2 = 1)
    (h2re : 2 * γ.re = 2) : γ = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hℓ.two_le; omega
  have hre : γ.re = 1 := mul_left_cancel₀ h2ne (by simpa [mul_one] using h2re)
  have hDne : (D : ZMod ℓ) ≠ 0 := by
    intro h0
    have hd : ℓ ∣ D := (ZMod.natCast_eq_zero_iff D ℓ).mp h0
    have : ℓ ∣ 1 := by rw [← hD.gcd_eq_one]; exact Nat.dvd_gcd hd (dvd_refl ℓ)
    exact hℓ.not_dvd_one this
  have him2 : γ.im ^ 2 = 0 := by
    have h0 : (D : ZMod ℓ) * γ.im ^ 2 = 0 := by rw [hre] at hnorm; linear_combination -hnorm
    exact (mul_eq_zero.mp h0).resolve_left hDne
  have him : γ.im = 0 := sq_eq_zero_iff.mp him2
  exact Quad.ext hre him

private def lucasVAux (m P : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (2 % m, P % m)
  | fuel + 1, e =>
    match Nat.beq e 0 with
    | true => (2 % m, P % m)
    | false =>
      match lucasVAux m P fuel (e / 2) with
      | (v0, v1) =>
        match Nat.beq (e % 2) 1 with
        | true => ((v0 * v1 + m - P) % m, (v1 * v1 + m - 2) % m)
        | false => ((v0 * v0 + m - 2) % m, (v0 * v1 + m - P) % m)

private def lucasV (m P e : ℕ) : ℕ :=
  (lucasVAux m (P % m) 290 e).1

private lemma lucasVAux_zmod (m ℓ D P : ℕ) (hℓ : ℓ ∣ m) (hm3 : 3 ≤ m) (hPm : P < m)
    (α : Quad ℓ D) (hnorm : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1)
    (hP : (P : ZMod ℓ) = 2 * α.re) :
    ∀ fuel e : ℕ, e < 2 ^ fuel →
      ((lucasVAux m P fuel e).1 : ZMod ℓ) = 2 * (α ^ e).re ∧
      ((lucasVAux m P fuel e).2 : ZMod ℓ) = 2 * (α ^ (e + 1)).re := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [lucasVAux, zmod_mod hℓ, hP]
  | succ fuel ih =>
    intro e he
    cases he0 : Nat.beq e 0 with
    | true =>
      have he0' : e = 0 := Nat.eq_of_beq_eq_true he0
      subst he0'
      simp [lucasVAux, zmod_mod hℓ, hP]
    | false =>
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using he
      have ⟨hv0, hv1⟩ := ih (e / 2) hdiv
      simp only [lucasVAux, he0]
      generalize lucasVAux m P fuel (e / 2) = st at hv0 hv1 ⊢
      rcases st with ⟨v0, v1⟩
      dsimp only at hv0 hv1 ⊢
      cases hodd : Nat.beq (e % 2) 1 with
      | true =>
        dsimp only
        have hodd' : e % 2 = 1 := Nat.eq_of_beq_eq_true hodd
        have heq1 : e = 2 * (e / 2) + 1 := by omega
        have heq2 : e + 1 = 2 * (e / 2 + 1) := by omega
        constructor
        · rw [zmod_sub_mod hℓ _ P hPm, Nat.cast_mul, hv0, hv1, hP]
          conv_rhs => rw [heq1]
          exact lucas_step_id α hnorm (e / 2)
        · rw [zmod_sub_mod hℓ _ 2 (by omega), Nat.cast_mul, Nat.cast_ofNat, hv1]
          conv_rhs => rw [heq2]
          exact lucas_double_id α hnorm (e / 2 + 1)
      | false =>
        dsimp only
        have hodd' : e % 2 ≠ 1 := ne_of_beq_eq_false hodd
        have heq1 : e = 2 * (e / 2) := by omega
        have heq2 : e + 1 = 2 * (e / 2) + 1 := by omega
        constructor
        · rw [zmod_sub_mod hℓ _ 2 (by omega), Nat.cast_mul, Nat.cast_ofNat, hv0]
          conv_rhs => rw [heq1]
          exact lucas_double_id α hnorm (e / 2)
        · rw [zmod_sub_mod hℓ _ P hPm, Nat.cast_mul, hv0, hv1, hP]
          conv_rhs => rw [heq2]
          exact lucas_step_id α hnorm (e / 2)

private lemma lucasV_zmod (m ℓ D P e : ℕ) (hℓ : ℓ ∣ m) (hm3 : 3 ≤ m) (he : e < 2 ^ 290)
    (α : Quad ℓ D) (hnorm : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1)
    (hP : (P : ZMod ℓ) = 2 * α.re) :
    ((lucasV m P e : ℕ) : ZMod ℓ) = 2 * (α ^ e).re := by
  unfold lucasV
  have hPm : P % m < m := Nat.mod_lt P (by omega)
  have hP' : ((P % m : ℕ) : ZMod ℓ) = 2 * α.re := by rw [zmod_mod hℓ, hP]
  exact (lucasVAux_zmod m ℓ D (P % m) hℓ hm3 hPm α hnorm hP' 290 e he).1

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

private def facRad : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (q, _, _) :: rest => q * facRad rest

private lemma facRad_append (L1 L2 : List (ℕ × ℕ × ℕ)) :
    facRad (L1 ++ L2) = facRad L1 * facRad L2 := by
  induction L1 with
  | nil => simp [facRad]
  | cons x rest ih => rcases x with ⟨q, j, e⟩; simp [facRad, ih, mul_assoc]

private lemma facRad_pos (L : List (ℕ × ℕ × ℕ)) (hall : ∀ x ∈ L, 0 < x.1) : 0 < facRad L := by
  induction L with
  | nil => simp [facRad]
  | cons x rest ih =>
    rcases x with ⟨q, j, e⟩
    simp only [facRad]
    exact Nat.mul_pos (hall _ List.mem_cons_self) (ih fun y hy => hall y (List.mem_cons_of_mem _ hy))

private lemma mem_dvd_facRad {x : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)} (hx : x ∈ L) :
    x.1 ∣ facRad L := by
  induction L with
  | nil => cases hx
  | cons y rest ih =>
    rcases y with ⟨q, j, e⟩
    simp only [facRad]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hrest) _

-- Product-tree shared Pocklington coprimality checker (reduces powMod calls by ~3.5x)
private def checkPTree (p : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => false
  | _, _, [] => true
  | _, base, [_] => Nat.beq (Nat.gcd ((base + p - 1) % p) p) 1
  | fuel + 1, base, L =>
    let n := L.length / 2
    let left := L.take n
    let right := L.drop n
    checkPTree p fuel (powMod4 p base (facRad right)) left &&
      checkPTree p fuel (powMod4 p base (facRad left)) right

private lemma checkPTree_sound (p a : ℕ) :
    ∀ (fuel : ℕ) (base M : ℕ) (L : List (ℕ × ℕ × ℕ)),
      (∀ x ∈ L, 0 < x.1) →
      facRad L < 2 ^ 290 →
      (∀ ℓ : ℕ, ℓ ∣ p → (base : ZMod ℓ) = (a : ZMod ℓ) ^ M) →
      checkPTree p fuel base L = true →
      ∀ x ∈ L, ∃ y : ℕ,
        (∀ ℓ : ℕ, ℓ ∣ p → (y : ZMod ℓ) = (a : ZMod ℓ) ^ (M * (facRad L / x.1))) ∧
        Nat.gcd ((y + p - 1) % p) p = 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [checkPTree] at h
  | succ fuel ih =>
    intro base M L hpos hrad hbase hchk x hx
    cases L with
    | nil => cases hx
    | cons y rest =>
      cases rest with
      | nil =>
        have hxy : x = y := List.mem_singleton.mp hx
        subst hxy
        simp only [checkPTree, Nat.beq_eq] at hchk
        refine ⟨base, ?_, hchk⟩
        intro ℓ hℓ
        have h1 : facRad [x] / x.1 = 1 := by
          rcases x with ⟨q, j, e⟩
          simp only [facRad, mul_one]
          exact Nat.div_self (hpos _ List.mem_cons_self)
        rw [h1, mul_one]
        exact hbase ℓ hℓ
      | cons z rest2 =>
        simp only [checkPTree, Bool.and_eq_true] at hchk
        set L0 := y :: z :: rest2
        set n := L0.length / 2
        set left := L0.take n
        set right := L0.drop n
        have hsplit : left ++ right = L0 := List.take_append_drop n L0
        have hrad_eq : facRad L0 = facRad left * facRad right := by
          rw [← hsplit, facRad_append]
        have hposL : ∀ u ∈ left, 0 < u.1 := fun u hu => hpos u (hsplit ▸ List.mem_append_left _ hu)
        have hposR : ∀ u ∈ right, 0 < u.1 := fun u hu => hpos u (hsplit ▸ List.mem_append_right _ hu)
        have hpL_pos : 0 < facRad left := facRad_pos left hposL
        have hpR_pos : 0 < facRad right := facRad_pos right hposR
        have hpL_lt : facRad left < 2 ^ 290 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hpR_pos) (hrad_eq ▸ hrad)
        have hpR_lt : facRad right < 2 ^ 290 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hpL_pos) (hrad_eq ▸ hrad)
        have hx' : x ∈ left ∨ x ∈ right := List.mem_append.mp (hsplit ▸ hx)
        rcases hx' with hxL | hxR
        · have hbL : ∀ ℓ : ℕ, ℓ ∣ p → ((powMod4 p base (facRad right) : ℕ) : ZMod ℓ) =
              (a : ZMod ℓ) ^ (M * facRad right) := by
            intro ℓ hℓ
            rw [powMod4_zmod p ℓ base (facRad right) hℓ hpR_lt, hbase ℓ hℓ, ← pow_mul]
          obtain ⟨y', hy_eq, hy_c⟩ := ih _ (M * facRad right) left hposL hpL_lt hbL hchk.1 x hxL
          refine ⟨y', ?_, hy_c⟩
          intro ℓ hℓ
          rw [hy_eq ℓ hℓ]
          congr 1
          have hd : x.1 ∣ facRad left := mem_dvd_facRad hxL
          rw [hrad_eq, mul_comm (facRad left) (facRad right), Nat.mul_div_assoc _ hd, mul_assoc]
        · have hbR : ∀ ℓ : ℕ, ℓ ∣ p → ((powMod4 p base (facRad left) : ℕ) : ZMod ℓ) =
              (a : ZMod ℓ) ^ (M * facRad left) := by
            intro ℓ hℓ
            rw [powMod4_zmod p ℓ base (facRad left) hℓ hpL_lt, hbase ℓ hℓ, ← pow_mul]
          obtain ⟨y', hy_eq, hy_c⟩ := ih _ (M * facRad left) right hposR hpR_lt hbR hchk.2 x hxR
          refine ⟨y', ?_, hy_c⟩
          intro ℓ hℓ
          rw [hy_eq ℓ hℓ]
          congr 1
          have hd : x.1 ∣ facRad right := mem_dvd_facRad hxR
          rw [hrad_eq, Nat.mul_div_assoc _ hd, mul_assoc]

private lemma pocklington_checks_of_tree (p a : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hplt : p + 1 < 2 ^ 290)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hrad_dvd : (p - 1) % facRad fac = 0)
    (hrad_lt : facRad fac < 2 ^ 290)
    (hpow : powMod4 p (powMod p a ((p - 1) / facRad fac)) (facRad fac) = 1)
    (htree : checkPTree p 10 (powMod p a ((p - 1) / facRad fac)) fac = true) :
    (∀ ℓ : ℕ, ℓ ∣ p → (a : ZMod ℓ) ^ (p - 1) = 1) ∧
    (∀ x ∈ fac, ∃ y : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (y : ZMod ℓ) = (a : ZMod ℓ) ^ ((p - 1) / x.1)) ∧
      Nat.gcd ((y + p - 1) % p) p = 1) := by
  have hbase_lt : (p - 1) / facRad fac < 2 ^ 290 := by
    have := Nat.div_le_self (p - 1) (facRad fac); omega
  have hbase : ∀ ℓ : ℕ, ℓ ∣ p →
      ((powMod p a ((p - 1) / facRad fac) : ℕ) : ZMod ℓ) =
      (a : ZMod ℓ) ^ ((p - 1) / facRad fac) :=
    fun ℓ hℓ => powMod_zmod p ℓ a ((p - 1) / facRad fac) hℓ hbase_lt
  have hrad_dvd' : facRad fac ∣ p - 1 := Nat.dvd_of_mod_eq_zero hrad_dvd
  constructor
  · intro ℓ hℓ
    have hq := powMod4_zmod p ℓ (powMod p a ((p - 1) / facRad fac)) (facRad fac) hℓ hrad_lt
    rw [hbase ℓ hℓ, ← pow_mul, Nat.div_mul_cancel hrad_dvd'] at hq
    rw [← hq, hpow]; simp
  · have hpos : ∀ x ∈ fac, 0 < x.1 := fun x hx => (hall x hx).pos
    have htr := checkPTree_sound p a 10 _ ((p - 1) / facRad fac) fac hpos hrad_lt hbase htree
    intro x hx
    obtain ⟨y, hy_eq, hy_c⟩ := htr x hx
    refine ⟨y, ?_, hy_c⟩
    intro ℓ hℓ
    rw [hy_eq ℓ hℓ]
    congr 1
    have hx_dvd : x.1 ∣ facRad fac := mem_dvd_facRad hx
    obtain ⟨k1, hk1⟩ := hrad_dvd'
    obtain ⟨k2, hk2⟩ := hx_dvd
    have hrad_pos : 0 < facRad fac := facRad_pos fac hpos
    have hx_pos : 0 < x.1 := hpos x hx
    have h1 : (p - 1) / facRad fac = k1 := by rw [hk1, Nat.mul_div_cancel_left _ hrad_pos]
    have h2 : facRad fac / x.1 = k2 := by rw [hk2, Nat.mul_div_cancel_left _ hx_pos]
    have h3 : (p - 1) / x.1 = k2 * k1 := by
      rw [hk1, hk2, mul_assoc, Nat.mul_div_cancel_left _ hx_pos]
    rw [h1, h2, h3, mul_comm]

-- Product-tree shared scalar Lucas V-sequence coprimality checker
private def checkVTree (p : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => false
  | _, _, [] => true
  | _, base, [_] => Nat.beq (Nat.gcd ((base + p - 2) % p) p) 1
  | fuel + 1, base, L =>
    let n := L.length / 2
    let left := L.take n
    let right := L.drop n
    checkVTree p fuel (lucasV p base (facRad right)) left &&
      checkVTree p fuel (lucasV p base (facRad left)) right

private lemma checkVTree_sound (p D a b : ℕ) (hp3 : 3 ≤ p)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p) :
    ∀ (fuel : ℕ) (base M : ℕ) (L : List (ℕ × ℕ × ℕ)),
      (∀ x ∈ L, 0 < x.1) →
      facRad L < 2 ^ 290 →
      (∀ ℓ : ℕ, ℓ ∣ p → (base : ZMod ℓ) = 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ M).re) →
      checkVTree p fuel base L = true →
      ∀ x ∈ L, ∃ v : ℕ,
        (∀ ℓ : ℕ, ℓ ∣ p → (v : ZMod ℓ) = 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ (M * (facRad L / x.1))).re) ∧
        Nat.gcd ((v + p - 2) % p) p = 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [checkVTree] at h
  | succ fuel ih =>
    intro base M L hpos hrad hbase hchk x hx
    cases L with
    | nil => cases hx
    | cons y rest =>
      cases rest with
      | nil =>
        have hxy : x = y := List.mem_singleton.mp hx
        subst hxy
        simp only [checkVTree, Nat.beq_eq] at hchk
        refine ⟨base, ?_, hchk⟩
        intro ℓ hℓ
        have h1 : facRad [x] / x.1 = 1 := by
          rcases x with ⟨q, j, e⟩
          simp only [facRad, mul_one]
          exact Nat.div_self (hpos _ List.mem_cons_self)
        rw [h1, mul_one]
        exact hbase ℓ hℓ
      | cons z rest2 =>
        simp only [checkVTree, Bool.and_eq_true] at hchk
        set L0 := y :: z :: rest2
        set n := L0.length / 2
        set left := L0.take n
        set right := L0.drop n
        have hsplit : left ++ right = L0 := List.take_append_drop n L0
        have hrad_eq : facRad L0 = facRad left * facRad right := by
          rw [← hsplit, facRad_append]
        have hposL : ∀ u ∈ left, 0 < u.1 := fun u hu => hpos u (hsplit ▸ List.mem_append_left _ hu)
        have hposR : ∀ u ∈ right, 0 < u.1 := fun u hu => hpos u (hsplit ▸ List.mem_append_right _ hu)
        have hpL_pos : 0 < facRad left := facRad_pos left hposL
        have hpR_pos : 0 < facRad right := facRad_pos right hposR
        have hpL_lt : facRad left < 2 ^ 290 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hpR_pos) (hrad_eq ▸ hrad)
        have hpR_lt : facRad right < 2 ^ 290 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hpL_pos) (hrad_eq ▸ hrad)
        have hx' : x ∈ left ∨ x ∈ right := List.mem_append.mp (hsplit ▸ hx)
        rcases hx' with hxL | hxR
        · have hbL : ∀ ℓ : ℕ, ℓ ∣ p → ((lucasV p base (facRad right) : ℕ) : ZMod ℓ) =
              2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ (M * facRad right)).re := by
            intro ℓ hℓ
            let α : Quad ℓ D := ⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩
            have hnM := quad_pow_norm α M (quad_norm_of_nat hℓ hnorm)
            rw [lucasV_zmod p ℓ D base (facRad right) hℓ hp3 hpR_lt (α ^ M) hnM (hbase ℓ hℓ), ← pow_mul]
          obtain ⟨v, hv_eq, hv_c⟩ := ih _ (M * facRad right) left hposL hpL_lt hbL hchk.1 x hxL
          refine ⟨v, ?_, hv_c⟩
          intro ℓ hℓ
          rw [hv_eq ℓ hℓ]
          have hd : x.1 ∣ facRad left := mem_dvd_facRad hxL
          have hexp : M * facRad right * (facRad left / x.1) = M * (facRad L0 / x.1) := by
            rw [hrad_eq, mul_comm (facRad left) (facRad right), Nat.mul_div_assoc _ hd, mul_assoc]
          rw [hexp]
        · have hbR : ∀ ℓ : ℕ, ℓ ∣ p → ((lucasV p base (facRad left) : ℕ) : ZMod ℓ) =
              2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ (M * facRad left)).re := by
            intro ℓ hℓ
            let α : Quad ℓ D := ⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩
            have hnM := quad_pow_norm α M (quad_norm_of_nat hℓ hnorm)
            rw [lucasV_zmod p ℓ D base (facRad left) hℓ hp3 hpL_lt (α ^ M) hnM (hbase ℓ hℓ), ← pow_mul]
          obtain ⟨v, hv_eq, hv_c⟩ := ih _ (M * facRad left) right hposR hpR_lt hbR hchk.2 x hxR
          refine ⟨v, ?_, hv_c⟩
          intro ℓ hℓ
          rw [hv_eq ℓ hℓ]
          have hd : x.1 ∣ facRad right := mem_dvd_facRad hxR
          have hexp : M * facRad left * (facRad right / x.1) = M * (facRad L0 / x.1) := by
            rw [hrad_eq, Nat.mul_div_assoc _ hd, mul_assoc]
          rw [hexp]

private lemma morrison_checks_of_vtree (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hplt : p + 1 < 2 ^ 290)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p)
    (hrad_dvd : (p + 1) % facRad fac = 0)
    (hrad_lt : facRad fac < 2 ^ 290)
    (hpow : lucasV p (lucasV p ((2 * a) % p) ((p + 1) / facRad fac)) (facRad fac) = 2)
    (htree : checkVTree p 10 (lucasV p ((2 * a) % p) ((p + 1) / facRad fac)) fac = true) :
    (∀ ℓ : ℕ, ℓ ∣ p → 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ (p + 1)).re = 2) ∧
    (∀ x ∈ fac, ∃ v : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (v : ZMod ℓ) = 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ ((p + 1) / x.1)).re) ∧
      Nat.gcd ((v + p - 2) % p) p = 1) := by
  have hbase_lt : (p + 1) / facRad fac < 2 ^ 290 := (Nat.div_le_self _ _).trans_lt hplt
  have hbase : ∀ ℓ : ℕ, ℓ ∣ p →
      ((lucasV p ((2 * a) % p) ((p + 1) / facRad fac) : ℕ) : ZMod ℓ) =
      2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ ((p + 1) / facRad fac)).re := by
    intro ℓ hℓ
    have hP : (((2 * a) % p : ℕ) : ZMod ℓ) = 2 * (⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D).re := by
      rw [zmod_mod hℓ, Nat.cast_mul, Nat.cast_ofNat]
    exact lucasV_zmod p ℓ D ((2 * a) % p) ((p + 1) / facRad fac) hℓ hp3 hbase_lt
      ⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ (quad_norm_of_nat hℓ hnorm) hP
  have hrad_dvd' : facRad fac ∣ p + 1 := Nat.dvd_of_mod_eq_zero hrad_dvd
  constructor
  · intro ℓ hℓ
    let α : Quad ℓ D := ⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩
    have hnM := quad_pow_norm α ((p + 1) / facRad fac) (quad_norm_of_nat hℓ hnorm)
    have hq := lucasV_zmod p ℓ D (lucasV p ((2 * a) % p) ((p + 1) / facRad fac)) (facRad fac) hℓ hp3 hrad_lt
      (α ^ ((p + 1) / facRad fac)) hnM (hbase ℓ hℓ)
    rw [← pow_mul, Nat.div_mul_cancel hrad_dvd', hpow] at hq
    simpa using hq.symm
  · have hpos : ∀ x ∈ fac, 0 < x.1 := fun x hx => (hall x hx).pos
    have htr := checkVTree_sound p D a b hp3 hnorm 10 _ ((p + 1) / facRad fac) fac hpos hrad_lt hbase htree
    intro x hx
    obtain ⟨v, hv_eq, hv_c⟩ := htr x hx
    refine ⟨v, ?_, hv_c⟩
    intro ℓ hℓ
    rw [hv_eq ℓ hℓ]
    have hx_dvd : x.1 ∣ facRad fac := mem_dvd_facRad hx
    obtain ⟨k1, hk1⟩ := hrad_dvd'
    obtain ⟨k2, hk2⟩ := hx_dvd
    have hrad_pos : 0 < facRad fac := facRad_pos fac hpos
    have hx_pos : 0 < x.1 := hpos x hx
    have h1 : (p + 1) / facRad fac = k1 := by rw [hk1, Nat.mul_div_cancel_left _ hrad_pos]
    have h2 : facRad fac / x.1 = k2 := by rw [hk2, Nat.mul_div_cancel_left _ hx_pos]
    have h3 : (p + 1) / x.1 = k2 * k1 := by
      rw [hk1, hk2, mul_assoc, Nat.mul_div_cancel_left _ hx_pos]
    have hexp : (p + 1) / facRad fac * (facRad fac / x.1) = (p + 1) / x.1 := by
      rw [h1, h2, h3, mul_comm]
    rw [hexp]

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

private lemma pocklington_dvd_sub_one (p a : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p - 1) % facProd fac = 0)
    (hFpos : 0 < facProd fac)
    (hpow : ∀ ℓ : ℕ, ℓ ∣ p → (a : ZMod ℓ) ^ (p - 1) = 1)
    (hcop : ∀ x ∈ fac, ∃ y : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (y : ZMod ℓ) = (a : ZMod ℓ) ^ ((p - 1) / x.1)) ∧
      Nat.gcd ((y + p - 1) % p) p = 1)
    (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓd : ℓ ∣ p) :
    facProd fac ∣ ℓ - 1 := by
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have ha1 : (a : ZMod ℓ) ^ (p - 1) = 1 := hpow ℓ hℓd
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
    obtain ⟨y, hy_eq, hy_cop⟩ := hcop (q, j, e) hmem
    have hcop' : Nat.Coprime ((y + p - 1) % p) p :=
      Nat.coprime_iff_gcd_eq_one.mpr hy_cop
    have hpm : (y : ZMod ℓ) = 1 := (hy_eq ℓ hℓd).trans heq
    have h0 : (((y + p - 1) % p : ℕ) : ZMod ℓ) = 0 := by
      rw [zmod_sub_mod hℓd _ 1 (by omega), hpm]; ring
    have hℓdvd : ℓ ∣ (y + p - 1) % p :=
      (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
    have : ℓ ∣ 1 := by
      rw [← hcop'.gcd_eq_one]
      exact Nat.dvd_gcd hℓdvd hℓd
    exact hℓp.not_dvd_one this
  exact hFd.trans (orderOf_dvd_iff_pow_eq_one.mpr haℓ)

private lemma pocklington_prime (p a : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p - 1) % facProd fac = 0)
    (hFsq : p < facProd fac * facProd fac)
    (hpow : ∀ ℓ : ℕ, ℓ ∣ p → (a : ZMod ℓ) ^ (p - 1) = 1)
    (hcop : ∀ x ∈ fac, ∃ y : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (y : ZMod ℓ) = (a : ZMod ℓ) ^ ((p - 1) / x.1)) ∧
      Nat.gcd ((y + p - 1) % p) p = 1) :
    p.Prime := by
  by_contra hnp
  let ℓ := p.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓd : ℓ ∣ p := Nat.minFac_dvd p
  have hℓsq : ℓ * ℓ ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hFpos : 0 < facProd fac := by
    by_contra! h0; have h0' : facProd fac = 0 := by omega
    rw [h0'] at hFsq; norm_num at hFsq
  have hFd : facProd fac ∣ ℓ - 1 :=
    pocklington_dvd_sub_one p a fac hp3 hall hFdvd hFpos hpow hcop ℓ hℓp hℓd
  have hF_le : facProd fac ≤ ℓ - 1 := Nat.le_of_dvd (by have := hℓp.two_le; omega) hFd
  have : facProd fac * facProd fac ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma dvd_zmod_one_of_prime_dvd_sub_one {p F : ℕ}
    (hF : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p → F ∣ ℓ - 1) :
    ∀ d : ℕ, 0 < d → d ∣ p → (d : ZMod F) = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd0 hdp
    by_cases hd1 : d = 1
    · subst hd1; simp
    · let ℓ := d.minFac
      have hℓp : ℓ.Prime := Nat.minFac_prime hd1
      have hℓd : ℓ ∣ d := Nat.minFac_dvd d
      have hFℓ : F ∣ ℓ - 1 := hF ℓ hℓp (hℓd.trans hdp)
      have hℓ1 : (ℓ : ZMod F) = 1 := by
        have h0 : ((ℓ - 1 : ℕ) : ZMod F) = 0 := (ZMod.natCast_eq_zero_iff _ F).mpr hFℓ
        rw [Nat.cast_sub hℓp.pos, Nat.cast_one, sub_eq_zero] at h0
        exact h0
      have hqpos : 0 < d / ℓ := Nat.div_pos (Nat.le_of_dvd hd0 hℓd) hℓp.pos
      have hqlt : d / ℓ < d := Nat.div_lt_self hd0 hℓp.one_lt
      have hqd : d / ℓ ∣ p := dvd_trans (⟨ℓ, (Nat.div_mul_cancel hℓd).symm⟩ : d / ℓ ∣ d) hdp
      have hq1 : ((d / ℓ : ℕ) : ZMod F) = 1 := ih (d / ℓ) hqlt hqpos hqd
      have hmul : ℓ * (d / ℓ) = d := Nat.mul_div_cancel' hℓd
      rw [← hmul, Nat.cast_mul, hℓ1, hq1, mul_one]

private lemma pocklington3_prime (p a : ℕ) (fac : List (ℕ × ℕ × ℕ)) (t : ℕ)
    (hp3 : 3 ≤ p)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p - 1) % facProd fac = 0)
    (hFge2 : 2 ≤ facProd fac)
    (hFcube : p ≤ facProd fac * facProd fac * facProd fac)
    (hpow : ∀ ℓ : ℕ, ℓ ∣ p → (a : ZMod ℓ) ^ (p - 1) = 1)
    (hcop : ∀ x ∈ fac, ∃ y : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (y : ZMod ℓ) = (a : ZMod ℓ) ^ ((p - 1) / x.1)) ∧
      Nat.gcd ((y + p - 1) % p) p = 1)
    (hnsq : let F := facProd fac; let R := (p - 1) / F; let s := R / F; let r := R % F;
            s = 0 ∨ r * r < 4 * s ∨ (t * t < r * r - 4 * s ∧ r * r - 4 * s < (t + 1) * (t + 1))) :
    p.Prime := by
  set F := facProd fac
  set R := (p - 1) / F
  set s := R / F
  set r := R % F
  by_contra hnp
  let d1 := p.minFac
  let d2 := p / d1
  have hd1p : d1.Prime := Nat.minFac_prime (by omega)
  have hd1d : d1 ∣ p := Nat.minFac_dvd p
  have hd1sq : d1 * d1 ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hd1d2 : d1 * d2 = p := Nat.mul_div_cancel' hd1d
  have hd1gt1 : 1 < d1 := hd1p.one_lt
  have hd2gt1 : 1 < d2 := by
    by_contra! hle
    have h1 : d1 * d2 ≤ d1 * 1 := Nat.mul_le_mul_left d1 hle
    have h2 : d1 * 2 ≤ d1 * d1 := Nat.mul_le_mul_left d1 (by omega)
    omega
  have hd2d : d2 ∣ p := ⟨d1, by rw [mul_comm, hd1d2]⟩
  have hallF : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p → F ∣ ℓ - 1 :=
    fun ℓ hℓp hℓd => pocklington_dvd_sub_one p a fac hp3 hall hFdvd (by omega) hpow hcop ℓ hℓp hℓd
  have hd1z : (d1 : ZMod F) = 1 := dvd_zmod_one_of_prime_dvd_sub_one hallF d1 (by omega) hd1d
  have hd2z : (d2 : ZMod F) = 1 := dvd_zmod_one_of_prime_dvd_sub_one hallF d2 (by omega) hd2d
  have hFd1 : F ∣ d1 - 1 :=
    (ZMod.natCast_eq_zero_iff (d1 - 1) F).mp (by rw [Nat.cast_sub (by omega), hd1z, Nat.cast_one, sub_self])
  have hFd2 : F ∣ d2 - 1 :=
    (ZMod.natCast_eq_zero_iff (d2 - 1) F).mp (by rw [Nat.cast_sub (by omega), hd2z, Nat.cast_one, sub_self])
  obtain ⟨c1, hc1⟩ := hFd1
  obtain ⟨c2, hc2⟩ := hFd2
  have hd1eq : d1 = c1 * F + 1 := by
    have : d1 = F * c1 + 1 := by omega
    rw [this, mul_comm]
  have hd2eq : d2 = c2 * F + 1 := by
    have : d2 = F * c2 + 1 := by omega
    rw [this, mul_comm]
  have hc1pos : 1 ≤ c1 := by
    by_contra! h0; have : c1 = 0 := by omega
    subst this; simp at hd1eq; omega
  have hc2pos : 1 ≤ c2 := by
    by_contra! h0; have : c2 = 0 := by omega
    subst this; simp at hd2eq; omega
  have hFR : F * R = p - 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hFdvd)
  have hR : R = F * (c1 * c2) + (c1 + c2) := by
    have hp_eq : p = F * (F * (c1 * c2) + (c1 + c2)) + 1 := by
      rw [← hd1d2, hd1eq, hd2eq]; ring
    have hp1 : p - 1 = F * (F * (c1 * c2) + (c1 + c2)) := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < F) (hFR.trans hp1)
  by_cases hsum : c1 + c2 < F
  · have hs : s = c1 * c2 := by
      change R / F = c1 * c2
      rw [hR, Nat.mul_add_div (by omega : 0 < F), Nat.div_eq_of_lt hsum, add_zero]
    have hr : r = c1 + c2 := by
      change R % F = c1 + c2
      rw [hR, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
    rcases hnsq with hs0 | hlt | ⟨ht1, ht2⟩
    · change s = 0 at hs0
      have : 0 < c1 * c2 := Nat.mul_pos hc1pos hc2pos
      omega
    · change r * r < 4 * s at hlt
      rcases le_total c1 c2 with hle | hle
      · set d := c2 - c1
        have hsub : c1 + d = c2 := by omega
        have hsq : r * r = d * d + 4 * s := by rw [hr, hs, ← hsub]; ring
        rw [hsq] at hlt
        omega
      · set d := c1 - c2
        have hsub : c2 + d = c1 := by omega
        have hsq : r * r = d * d + 4 * s := by rw [hr, hs, ← hsub]; ring
        rw [hsq] at hlt
        omega
    · rcases le_total c1 c2 with hle | hle
      · set d := c2 - c1
        have hsub : c1 + d = c2 := by omega
        have hsq_eq : r * r = d * d + 4 * s := by rw [hr, hs, ← hsub]; ring
        have hsq : r * r - 4 * s = d * d := Nat.sub_eq_of_eq_add hsq_eq
        rw [hsq] at ht1 ht2
        by_cases hct : d ≤ t
        · have := Nat.mul_le_mul hct hct; omega
        · have hgt : t + 1 ≤ d := by omega
          have := Nat.mul_le_mul hgt hgt; omega
      · set d := c1 - c2
        have hsub : c2 + d = c1 := by omega
        have hsq_eq : r * r = d * d + 4 * s := by rw [hr, hs, ← hsub]; ring
        have hsq : r * r - 4 * s = d * d := Nat.sub_eq_of_eq_add hsq_eq
        rw [hsq] at ht1 ht2
        by_cases hct : d ≤ t
        · have := Nat.mul_le_mul hct hct; omega
        · have hgt : t + 1 ≤ d := by omega
          have := Nat.mul_le_mul hgt hgt; omega
  · have hge : F ≤ c1 + c2 := by omega
    have hmul : F - 1 ≤ c1 * c2 := by
      set a1 := c1 - 1
      set a2 := c2 - 1
      have h1 : a1 + 1 = c1 := by omega
      have h2 : a2 + 1 = c2 := by omega
      have hid : c1 * c2 + 1 = a1 * a2 + (c1 + c2) := by
        rw [← h1, ← h2]
        ring
      omega
    have hp_eq : p = F * F * (c1 * c2) + F * (c1 + c2) + 1 := by
      rw [← hd1d2, hd1eq, hd2eq]; ring
    have hm1 : F * F * (F - 1) ≤ F * F * (c1 * c2) := Nat.mul_le_mul_left (F * F) hmul
    have hm2 : F * F ≤ F * (c1 + c2) := Nat.mul_le_mul_left F hge
    have hcube : F * F * F = F * F * (F - 1) + F * F := by
      set F1 := F - 1
      have hFsub : F1 + 1 = F := by omega
      rw [← hFsub]
      ring
    omega

private lemma morrison_dvd_pm_one (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p + 1) % facProd fac = 0)
    (hFpos : 0 < facProd fac)
    (hDcop : Nat.gcd D p = 1)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p)
    (hpow : ∀ ℓ : ℕ, ℓ ∣ p → 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ (p + 1)).re = 2)
    (hcop : ∀ x ∈ fac, ∃ v : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (v : ZMod ℓ) = 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ ((p + 1) / x.1)).re) ∧
      Nat.gcd ((v + p - 2) % p) p = 1)
    (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓd : ℓ ∣ p) :
    facProd fac ∣ ℓ - 1 ∨ facProd fac ∣ ℓ + 1 := by
  have hℓodd : ℓ % 2 = 1 := by
    by_contra he
    have h2ℓ : 2 ∣ ℓ := Nat.dvd_of_mod_eq_zero (by omega)
    have h2p : 2 ∣ p := h2ℓ.trans hℓd
    omega
  have hDℓ : Nat.Coprime D ℓ :=
    Nat.Coprime.coprime_dvd_right hℓd (Nat.coprime_iff_gcd_eq_one.mpr hDcop)
  let α : Quad ℓ D := ⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩
  have hnorm' : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1 := quad_norm_of_nat hℓd hnorm
  have hα1 : α ^ (p + 1) = 1 :=
    quad_eq_one_of_two_re_eq_two hℓp hℓodd hDℓ (α ^ (p + 1)) (quad_pow_norm α (p + 1) hnorm') (hpow ℓ hℓd)
  have hFd : facProd fac ∣ orderOf α := by
    apply factor_dvd_order α (p + 1) (facProd fac) (by omega) hFpos
      (Nat.dvd_of_mod_eq_zero hFdvd) hα1
    intro q hqp hqF heq
    obtain ⟨j, e, hmem⟩ := dvd_facProd_mem q hqp fac hall hqF
    obtain ⟨v, hv_eq, hv_cop⟩ := hcop (q, j, e) hmem
    have hv' : (v : ZMod ℓ) = 2 * (α ^ ((p + 1) / q)).re := hv_eq ℓ hℓd
    rw [heq, Quad.one_re, mul_one] at hv'
    have hcop' := Nat.coprime_iff_gcd_eq_one.mpr hv_cop
    have h0 : (((v + p - 2) % p : ℕ) : ZMod ℓ) = 0 := by
      rw [zmod_sub_mod hℓd _ 2 (by omega), Nat.cast_ofNat, hv']; ring
    have hℓdvd : ℓ ∣ (v + p - 2) % p :=
      (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
    have : ℓ ∣ 1 := by rw [← hcop'.gcd_eq_one]; exact Nat.dvd_gcd hℓdvd hℓd
    exact hℓp.not_dvd_one this
  rcases quad_order_bound hℓp hℓodd hDℓ α hnorm' with hm | hp'
  · left; exact hFd.trans (orderOf_dvd_iff_pow_eq_one.mpr hm)
  · right; exact hFd.trans (orderOf_dvd_iff_pow_eq_one.mpr hp')

private lemma morrison_prime (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p + 1) % facProd fac = 0)
    (hFsq : p < (facProd fac - 1) * (facProd fac - 1))
    (hDcop : Nat.gcd D p = 1)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p)
    (hpow : ∀ ℓ : ℕ, ℓ ∣ p → 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ (p + 1)).re = 2)
    (hcop : ∀ x ∈ fac, ∃ v : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (v : ZMod ℓ) = 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ ((p + 1) / x.1)).re) ∧
      Nat.gcd ((v + p - 2) % p) p = 1) :
    p.Prime := by
  by_contra hnp
  let ℓ := p.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓd : ℓ ∣ p := Nat.minFac_dvd p
  have hℓsq : ℓ * ℓ ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hFpos : 0 < facProd fac := by
    by_contra! h0; have h0' : facProd fac = 0 := by omega
    rw [h0'] at hFsq; norm_num at hFsq
  have hFpm := morrison_dvd_pm_one p D a b fac hp3 hodd hall hFdvd hFpos hDcop hnorm hpow hcop ℓ hℓp hℓd
  have hF_le : facProd fac ≤ ℓ + 1 := by
    rcases hFpm with hm | hp'
    · exact (Nat.le_of_dvd (by have := hℓp.two_le; omega) hm).trans (by omega)
    · exact Nat.le_of_dvd (by omega) hp'
  have : (facProd fac - 1) * (facProd fac - 1) ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma dvd_zmod_pm_one_of_prime_dvd {p F : ℕ}
    (hF : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p → F ∣ ℓ - 1 ∨ F ∣ ℓ + 1) :
    ∀ d : ℕ, 0 < d → d ∣ p → (d : ZMod F) = 1 ∨ (d : ZMod F) = -1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd0 hdp
    by_cases hd1 : d = 1
    · subst hd1; left; simp
    · let ℓ := d.minFac
      have hℓp : ℓ.Prime := Nat.minFac_prime hd1
      have hℓd : ℓ ∣ d := Nat.minFac_dvd d
      have hℓz : (ℓ : ZMod F) = 1 ∨ (ℓ : ZMod F) = -1 := by
        rcases hF ℓ hℓp (hℓd.trans hdp) with hm | hp'
        · left
          have h0 : ((ℓ - 1 : ℕ) : ZMod F) = 0 := (ZMod.natCast_eq_zero_iff _ F).mpr hm
          rw [Nat.cast_sub hℓp.pos, Nat.cast_one, sub_eq_zero] at h0; exact h0
        · right
          have h0 : ((ℓ + 1 : ℕ) : ZMod F) = 0 := (ZMod.natCast_eq_zero_iff _ F).mpr hp'
          push_cast at h0; linear_combination h0
      have hqpos : 0 < d / ℓ := Nat.div_pos (Nat.le_of_dvd hd0 hℓd) hℓp.pos
      have hqlt : d / ℓ < d := Nat.div_lt_self hd0 hℓp.one_lt
      have hqd : d / ℓ ∣ p := dvd_trans (⟨ℓ, (Nat.div_mul_cancel hℓd).symm⟩ : d / ℓ ∣ d) hdp
      have hqz := ih (d / ℓ) hqlt hqpos hqd
      have hmul : ℓ * (d / ℓ) = d := Nat.mul_div_cancel' hℓd
      rw [← hmul, Nat.cast_mul]
      rcases hℓz with h1 | h1 <;> rcases hqz with h2 | h2
      · left; rw [h1, h2]; ring
      · right; rw [h1, h2]; ring
      · right; rw [h1, h2]; ring
      · left; rw [h1, h2]; ring

private lemma morrison3_prime (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ)) (t1 t2 : ℕ)
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p + 1) % facProd fac = 0)
    (hFge3 : 3 ≤ facProd fac)
    (hFcube : p < (facProd fac - 1) * (facProd fac * facProd fac + 1))
    (hDcop : Nat.gcd D p = 1)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p)
    (hpow : ∀ ℓ : ℕ, ℓ ∣ p → 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ (p + 1)).re = 2)
    (hcop : ∀ x ∈ fac, ∃ v : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (v : ZMod ℓ) = 2 * ((⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ ((p + 1) / x.1)).re) ∧
      Nat.gcd ((v + p - 2) % p) p = 1)
    (hnsq1 : let F := facProd fac; let R := (p + 1) / F; let s := R / F; let r := R % F;
             t1 * t1 < r * r + 4 * s ∧ r * r + 4 * s < (t1 + 1) * (t1 + 1))
    (hnsq2 : let F := facProd fac; let R := (p + 1) / F; let s := R / F; let r := R % F;
             t2 * t2 < (F - r) * (F - r) + 4 * (s + 1) ∧ (F - r) * (F - r) + 4 * (s + 1) < (t2 + 1) * (t2 + 1)) :
    p.Prime := by
  set F := facProd fac
  set R := (p + 1) / F
  set s := R / F
  set r := R % F
  by_contra hnp
  let d1 := p.minFac
  let d2 := p / d1
  have hd1p : d1.Prime := Nat.minFac_prime (by omega)
  have hd1d : d1 ∣ p := Nat.minFac_dvd p
  have hd1sq : d1 * d1 ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hd1d2 : d1 * d2 = p := Nat.mul_div_cancel' hd1d
  have hd1gt1 : 1 < d1 := hd1p.one_lt
  have hd2gt1 : 1 < d2 := by
    by_contra! hle
    have h1 : d1 * d2 ≤ d1 * 1 := Nat.mul_le_mul_left d1 hle
    have h2 : d1 * 2 ≤ d1 * d1 := Nat.mul_le_mul_left d1 (by omega)
    omega
  have hd2d : d2 ∣ p := ⟨d1, by rw [mul_comm, hd1d2]⟩
  have hallF : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p → F ∣ ℓ - 1 ∨ F ∣ ℓ + 1 :=
    fun ℓ hℓp hℓd => morrison_dvd_pm_one p D a b fac hp3 hodd hall hFdvd (by omega) hDcop hnorm hpow hcop ℓ hℓp hℓd
  have hd1z := dvd_zmod_pm_one_of_prime_dvd hallF d1 (by omega) hd1d
  have hd2z := dvd_zmod_pm_one_of_prime_dvd hallF d2 (by omega) hd2d
  have hpz : (p : ZMod F) = -1 := by
    have h0 : ((p + 1 : ℕ) : ZMod F) = 0 := (ZMod.natCast_eq_zero_iff (p + 1) F).mpr (Nat.dvd_of_mod_eq_zero hFdvd)
    push_cast at h0; linear_combination h0
  have hone_ne : (1 : ZMod F) ≠ -1 := by
    intro heq
    have h2 : ((2 : ℕ) : ZMod F) = 0 := by push_cast; linear_combination heq
    have hd2 := (ZMod.natCast_eq_zero_iff 2 F).mp h2
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have huv : ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u * v = p ∧ (u : ZMod F) = 1 ∧ (v : ZMod F) = -1 := by
    rcases hd1z with h1 | h1 <;> rcases hd2z with h2 | h2
    · exfalso
      have : (p : ZMod F) = 1 := by rw [← hd1d2, Nat.cast_mul, h1, h2, mul_one]
      exact hone_ne (this.symm.trans hpz)
    · exact ⟨d1, d2, hd1gt1, hd2gt1, hd1d2, h1, h2⟩
    · exact ⟨d2, d1, hd2gt1, hd1gt1, by rw [mul_comm, hd1d2], h2, h1⟩
    · exfalso
      have : (p : ZMod F) = 1 := by rw [← hd1d2, Nat.cast_mul, h1, h2]; ring
      exact hone_ne (this.symm.trans hpz)
  rcases huv with ⟨u, v, hu1, hv1, huvp, huz, hvz⟩
  have hFu : F ∣ u - 1 :=
    (ZMod.natCast_eq_zero_iff (u - 1) F).mp (by rw [Nat.cast_sub (by omega), huz, Nat.cast_one, sub_self])
  have hFv : F ∣ v + 1 :=
    (ZMod.natCast_eq_zero_iff (v + 1) F).mp (by push_cast; rw [hvz]; ring)
  obtain ⟨c1, hc1⟩ := hFu
  obtain ⟨c2, hc2⟩ := hFv
  have hueq : u = c1 * F + 1 := by
    have : u = F * c1 + 1 := by omega
    rw [this, mul_comm]
  have hveq : v + 1 = c2 * F := by rw [hc2, mul_comm]
  have hc1pos : 1 ≤ c1 := by
    by_contra! h0; have : c1 = 0 := by omega
    subst this; simp at hueq; omega
  have hc2pos : 1 ≤ c2 := by
    by_contra! h0; have : c2 = 0 := by omega
    subst this; simp at hveq
  have hc1lt : c1 < F := by
    by_contra! hge
    have hu_ge : F * F + 1 ≤ u := by have := Nat.mul_le_mul_right F hge; omega
    have hv_ge : F - 1 ≤ v := by have := Nat.mul_le_mul_right F hc2pos; omega
    have hmul : (F * F + 1) * (F - 1) ≤ u * v := Nat.mul_le_mul hu_ge hv_ge
    rw [mul_comm (F * F + 1) (F - 1), huvp] at hmul
    omega
  have hc2lt : c2 < F := by
    by_contra! hge
    have hu_ge : F + 1 ≤ u := by have := Nat.mul_le_mul_right F hc1pos; omega
    have hv_ge : F * F - 1 ≤ v := by have := Nat.mul_le_mul_right F hge; omega
    have hmul : (F + 1) * (F * F - 1) ≤ u * v := Nat.mul_le_mul hu_ge hv_ge
    have hFsq_eq : F * F = (F - 1) * (F + 1) + 1 := by
      set F1 := F - 1
      have hFsub : F1 + 1 = F := by omega
      rw [← hFsub]
      ring
    have hFsq_sub : F * F - 1 = (F - 1) * (F + 1) := by omega
    have hle1 : F * F + 1 ≤ (F + 1) * (F + 1) := by
      have : (F + 1) * (F + 1) = F * F + 2 * F + 1 := by ring
      omega
    have hcmp : (F - 1) * (F * F + 1) ≤ (F + 1) * (F * F - 1) := by
      rw [hFsq_sub, show (F + 1) * ((F - 1) * (F + 1)) = (F - 1) * ((F + 1) * (F + 1)) by ring]
      exact Nat.mul_le_mul_left (F - 1) hle1
    omega
  have hFR : F * R = p + 1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hFdvd)
  have hp_id : p + 1 + c1 * F = (c1 * F + 1) * (c2 * F) := by
    have : u * (v + 1) = u * v + u := by ring
    rw [huvp, hueq, hveq] at this
    omega
  by_cases hle : c1 ≤ c2
  · set d := c2 - c1
    have hsub : c1 + d = c2 := by omega
    have hR : R = F * (c1 * c2) + d := by
      have hp1_add : p + 1 + c1 * F = F * (F * (c1 * c2) + d) + c1 * F := by
        rw [hp_id, ← hsub]; ring
      have hp1 : p + 1 = F * (F * (c1 * c2) + d) := Nat.add_right_cancel hp1_add
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < F) (hFR.trans hp1)
    have hltF : d < F := by omega
    have hs : s = c1 * c2 := by
      change R / F = c1 * c2
      rw [hR, Nat.mul_add_div (by omega : 0 < F), Nat.div_eq_of_lt hltF, add_zero]
    have hr : r = d := by
      change R % F = d
      rw [hR, Nat.mul_add_mod, Nat.mod_eq_of_lt hltF]
    have hsq : r * r + 4 * s = (c1 + c2) * (c1 + c2) := by rw [hr, hs, ← hsub]; ring
    rcases hnsq1 with ⟨ht1, ht2⟩
    rw [hsq] at ht1 ht2
    by_cases hct : c1 + c2 ≤ t1
    · have := Nat.mul_le_mul hct hct; omega
    · have hgt : t1 + 1 ≤ c1 + c2 := by omega
      have := Nat.mul_le_mul hgt hgt; omega
  · have hlt : c2 < c1 := by omega
    set d := c1 - c2
    have hsub1 : c2 + d = c1 := by omega
    set Fd := F - d
    have hsub2 : d + Fd = F := by omega
    have hmul1 : 1 ≤ c1 * c2 := Nat.mul_pos hc1pos hc2pos
    set m1 := c1 * c2 - 1
    have hsub3 : m1 + 1 = c1 * c2 := by omega
    have hR : R = F * m1 + Fd := by
      have hmid : F * m1 + Fd + c1 = F * (c1 * c2) + c2 := by
        calc F * m1 + Fd + c1
            = F * m1 + (d + Fd) + c2 := by rw [← hsub1]; ring
          _ = F * (m1 + 1) + c2 := by rw [hsub2]; ring
          _ = F * (c1 * c2) + c2 := by rw [hsub3]
      have hp1_add : p + 1 + c1 * F = F * (F * m1 + Fd) + c1 * F := by
        calc p + 1 + c1 * F
            = F * (F * (c1 * c2) + c2) := by rw [hp_id]; ring
          _ = F * (F * m1 + Fd + c1) := by rw [← hmid]
          _ = F * (F * m1 + Fd) + c1 * F := by ring
      have hp1 : p + 1 = F * (F * m1 + Fd) := Nat.add_right_cancel hp1_add
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < F) (hFR.trans hp1)
    have hltF : Fd < F := by omega
    have hs : s = m1 := by
      change R / F = m1
      rw [hR, Nat.mul_add_div (by omega : 0 < F), Nat.div_eq_of_lt hltF, add_zero]
    have hr : r = Fd := by
      change R % F = Fd
      rw [hR, Nat.mul_add_mod, Nat.mod_eq_of_lt hltF]
    have hFr : F - r = d := by omega
    have hs1 : s + 1 = c1 * c2 := by omega
    have hsq : (F - r) * (F - r) + 4 * (s + 1) = (c1 + c2) * (c1 + c2) := by
      rw [hFr, hs1, ← hsub1]; ring
    rcases hnsq2 with ⟨ht1, ht2⟩
    rw [hsq] at ht1 ht2
    by_cases hct : c1 + c2 ≤ t2
    · have := Nat.mul_le_mul hct hct; omega
    · have hgt : t2 + 1 ≤ c1 + c2 := by omega
      have := Nat.mul_le_mul hgt hgt; omega

private lemma combined_prime (p a1 : ℕ) (fac1 : List (ℕ × ℕ × ℕ))
    (D a2 b2 : ℕ) (fac2 : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hall1 : ∀ x ∈ fac1, x.1.Prime)
    (hall2 : ∀ x ∈ fac2, x.1.Prime)
    (hF1dvd : (p - 1) % facProd fac1 = 0)
    (hF2dvd : (p + 1) % facProd fac2 = 0)
    (hF1even : facProd fac1 % 2 = 0)
    (hF2even : facProd fac2 % 2 = 0)
    (hF1pos : 0 < facProd fac1)
    (hF2ge3 : 3 ≤ facProd fac2)
    (hMsq : p ≤ ((facProd fac1 / 2) * facProd fac2) * ((facProd fac1 / 2) * facProd fac2))
    (hpmod : p % (p % ((facProd fac1 / 2) * facProd fac2)) ≠ 0)
    (hpow1 : ∀ ℓ : ℕ, ℓ ∣ p → (a1 : ZMod ℓ) ^ (p - 1) = 1)
    (hcop1 : ∀ x ∈ fac1, ∃ y : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (y : ZMod ℓ) = (a1 : ZMod ℓ) ^ ((p - 1) / x.1)) ∧
      Nat.gcd ((y + p - 1) % p) p = 1)
    (hDcop : Nat.gcd D p = 1)
    (hnorm : (a2 * a2) % p = (1 + D * (b2 * b2 % p)) % p)
    (hpow2 : ∀ ℓ : ℕ, ℓ ∣ p → 2 * ((⟨(a2 : ZMod ℓ), (b2 : ZMod ℓ)⟩ : Quad ℓ D) ^ (p + 1)).re = 2)
    (hcop2 : ∀ x ∈ fac2, ∃ v : ℕ,
      (∀ ℓ : ℕ, ℓ ∣ p → (v : ZMod ℓ) = 2 * ((⟨(a2 : ZMod ℓ), (b2 : ZMod ℓ)⟩ : Quad ℓ D) ^ ((p + 1) / x.1)).re) ∧
      Nat.gcd ((v + p - 2) % p) p = 1) :
    p.Prime := by
  set F1 := facProd fac1
  set F2 := facProd fac2
  set M := (F1 / 2) * F2
  have hF1_2 : 2 * (F1 / 2) = F1 := by omega
  have hF1dvd' : F1 ∣ p - 1 := Nat.dvd_of_mod_eq_zero hF1dvd
  have hF2dvd' : F2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero hF2dvd
  have hg2 : Nat.gcd F1 F2 ∣ 2 := by
    have h1 : Nat.gcd F1 F2 ∣ p - 1 := (Nat.gcd_dvd_left F1 F2).trans hF1dvd'
    have h2 : Nat.gcd F1 F2 ∣ p + 1 := (Nat.gcd_dvd_right F1 F2).trans hF2dvd'
    have hsub : (p + 1) - (p - 1) = 2 := by omega
    rw [← hsub]; exact Nat.dvd_sub h2 h1
  have h2g : 2 ∣ Nat.gcd F1 F2 :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hF1even) (Nat.dvd_of_mod_eq_zero hF2even)
  have hg : Nat.gcd F1 F2 = 2 := Nat.dvd_antisymm hg2 h2g
  have hlcm : Nat.lcm F1 F2 = M := by
    have hgl := Nat.gcd_mul_lcm F1 F2
    rw [hg] at hgl
    have hM2 : 2 * M = F1 * F2 := by
      change 2 * ((F1 / 2) * F2) = F1 * F2
      rw [← mul_assoc, hF1_2]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hgl.trans hM2.symm)
  have hMpos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have : NeZero M := ⟨by omega⟩
  have hF2M : F2 ∣ M := ⟨F1 / 2, by ring⟩
  have hpsq : (p : ZMod M) * (p : ZMod M) = 1 := by
    have hpp : p * p - 1 = (p - 1) * (p + 1) := by
      set pm1 := p - 1
      have h1' : pm1 + 1 = p := by omega
      have : p * p = pm1 * (p + 1) + 1 := by rw [← h1']; ring
      omega
    have h1 : F1 ∣ p * p - 1 := hpp ▸ hF1dvd'.mul_right (p + 1)
    have h2 : F2 ∣ p * p - 1 := hpp ▸ hF2dvd'.mul_left (p - 1)
    have hM : M ∣ p * p - 1 := hlcm ▸ Nat.lcm_dvd h1 h2
    have h0 : ((p * p - 1 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ M).mpr hM
    rw [Nat.cast_sub (Nat.mul_pos (by omega) (by omega)), Nat.cast_mul, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hpne1 : (p : ZMod M) ≠ 1 := by
    intro h1
    have hM1 : M ∣ p - 1 :=
      (ZMod.natCast_eq_zero_iff (p - 1) M).mp (by rw [Nat.cast_sub (by omega), h1, Nat.cast_one, sub_self])
    have hF2p1 : F2 ∣ p - 1 := hF2M.trans hM1
    have hF2_2' : F2 ∣ 2 := by
      have hsub : (p + 1) - (p - 1) = 2 := by omega
      rw [← hsub]; exact Nat.dvd_sub hF2dvd' hF2p1
    have := Nat.le_of_dvd (by decide : 0 < 2) hF2_2'
    omega
  have hprime_mod : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p → (ℓ : ZMod M) = 1 ∨ (ℓ : ZMod M) = (p : ZMod M) := by
    intro ℓ hℓp hℓd
    have h1 := pocklington_dvd_sub_one p a1 fac1 hp3 hall1 hF1dvd hF1pos hpow1 hcop1 ℓ hℓp hℓd
    have h2 := morrison_dvd_pm_one p D a2 b2 fac2 hp3 hodd hall2 hF2dvd (by omega) hDcop hnorm hpow2 hcop2 ℓ hℓp hℓd
    rcases h2 with h2m | h2p
    · left
      have hMℓ : M ∣ ℓ - 1 := hlcm ▸ Nat.lcm_dvd h1 h2m
      have h0 : ((ℓ - 1 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ M).mpr hMℓ
      rw [Nat.cast_sub hℓp.pos, Nat.cast_one, sub_eq_zero] at h0
      exact h0
    · right
      have hℓle : ℓ ≤ p := Nat.le_of_dvd (by omega) hℓd
      have hF1sub : F1 ∣ p - ℓ := by
        have hsub : (p - 1) - (ℓ - 1) = p - ℓ := by have := hℓp.pos; omega
        rw [← hsub]; exact Nat.dvd_sub hF1dvd' h1
      have hF2sub : F2 ∣ p - ℓ := by
        have hsub : (p + 1) - (ℓ + 1) = p - ℓ := by omega
        rw [← hsub]; exact Nat.dvd_sub hF2dvd' h2p
      have hMsub : M ∣ p - ℓ := hlcm ▸ Nat.lcm_dvd hF1sub hF2sub
      have h0 : ((p - ℓ : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ M).mpr hMsub
      rw [Nat.cast_sub hℓle, sub_eq_zero] at h0
      exact h0.symm
  have hdvd_mod : ∀ d : ℕ, 0 < d → d ∣ p → (d : ZMod M) = 1 ∨ (d : ZMod M) = (p : ZMod M) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd0 hdp
      by_cases hd1 : d = 1
      · subst hd1; left; simp
      · let ℓ := d.minFac
        have hℓp : ℓ.Prime := Nat.minFac_prime hd1
        have hℓd : ℓ ∣ d := Nat.minFac_dvd d
        have hℓz := hprime_mod ℓ hℓp (hℓd.trans hdp)
        have hqpos : 0 < d / ℓ := Nat.div_pos (Nat.le_of_dvd hd0 hℓd) hℓp.pos
        have hqlt : d / ℓ < d := Nat.div_lt_self hd0 hℓp.one_lt
        have hqd : d / ℓ ∣ p := dvd_trans (⟨ℓ, (Nat.div_mul_cancel hℓd).symm⟩ : d / ℓ ∣ d) hdp
        have hqz := ih (d / ℓ) hqlt hqpos hqd
        have hmul : ℓ * (d / ℓ) = d := Nat.mul_div_cancel' hℓd
        rw [← hmul, Nat.cast_mul]
        rcases hℓz with h1 | h1 <;> rcases hqz with h2 | h2
        · left; rw [h1, h2, mul_one]
        · right; rw [h1, h2, one_mul]
        · right; rw [h1, h2, mul_one]
        · left; rw [h1, h2, hpsq]
  by_contra hnp
  let d1 := p.minFac
  let d2 := p / d1
  have hd1p : d1.Prime := Nat.minFac_prime (by omega)
  have hd1d : d1 ∣ p := Nat.minFac_dvd p
  have hd1sq : d1 * d1 ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hd1d2 : d1 * d2 = p := Nat.mul_div_cancel' hd1d
  have hd1gt1 : 1 < d1 := hd1p.one_lt
  have hd2gt1 : 1 < d2 := by
    by_contra! hle
    have h1 : d1 * d2 ≤ d1 * 1 := Nat.mul_le_mul_left d1 hle
    have h2 : d1 * 2 ≤ d1 * d1 := Nat.mul_le_mul_left d1 (by omega)
    omega
  have hd2d : d2 ∣ p := ⟨d1, by rw [mul_comm, hd1d2]⟩
  have hd1z := hdvd_mod d1 (by omega) hd1d
  have hd2z := hdvd_mod d2 (by omega) hd2d
  have huv : ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u * v = p ∧ (u : ZMod M) = 1 ∧ (v : ZMod M) = (p : ZMod M) := by
    rcases hd1z with h1 | h1 <;> rcases hd2z with h2 | h2
    · exfalso; apply hpne1; rw [← hd1d2, Nat.cast_mul, h1, h2, mul_one]
    · exact ⟨d1, d2, hd1gt1, hd2gt1, hd1d2, h1, h2⟩
    · exact ⟨d2, d1, hd2gt1, hd1gt1, by rw [mul_comm, hd1d2], h2, h1⟩
    · exfalso; apply hpne1; rw [← hd1d2, Nat.cast_mul, h1, h2, hpsq]
  rcases huv with ⟨u, v, hu1, hv1, huvp, huz, hvz⟩
  have hMu : M ∣ u - 1 :=
    (ZMod.natCast_eq_zero_iff (u - 1) M).mp (by rw [Nat.cast_sub (by omega), huz, Nat.cast_one, sub_self])
  have hu_ge : M + 1 ≤ u := by
    have := Nat.le_of_dvd (by omega : 0 < u - 1) hMu
    omega
  have hv_lt : v < M := by
    by_contra! hge
    have hmul : (M + 1) * M ≤ u * v := Nat.mul_le_mul hu_ge hge
    rw [huvp] at hmul
    have : (M + 1) * M = M * M + M := by ring
    omega
  have hv_mod : v % M = p % M := by
    have hval := congrArg ZMod.val hvz
    simpa [ZMod.val_natCast] using hval
  have hv_eq : v = p % M := by
    rw [Nat.mod_eq_of_lt hv_lt] at hv_mod
    exact hv_mod
  have hvdvd : v ∣ p := ⟨u, by rw [mul_comm, huvp]⟩
  rw [hv_eq] at hvdvd
  exact hpmod (Nat.mod_eq_zero_of_dvd hvdvd)

-- =========================================================================
-- ECPP primality certificate verifier (Jacobian arithmetic + |E(F_l)| <= 2l + 1)
-- =========================================================================

private def ecDbl (p a X Y Z acc : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match Nat.beq (Z % p) 0 || Nat.beq (Y % p) 0 with
  | true => (1, 1, 0, acc)
  | false =>
    let Y2 := (Y * Y) % p
    let Y4 := (Y2 * Y2) % p
    let Z2 := (Z * Z) % p
    let Z4 := (Z2 * Z2) % p
    let M := (3 * ((X * X) % p) + a * Z4) % p
    let S := (4 * ((X * Y2) % p)) % p
    let X3 := ((M * M) % p + p - (2 * S) % p) % p
    let Y3 := ((M * ((S + p - X3) % p)) % p + p - (8 * Y4) % p) % p
    let tY := (2 * Y) % p
    let Z3 := (tY * Z) % p
    let acc2 := (acc * tY) % p
    (X3, Y3, Z3, acc2)

private def ecAdd (p a X1 Y1 Z1 X2 Y2 Z2 acc : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match Nat.beq (Z1 % p) 0 with
  | true => (X2, Y2, Z2, acc)
  | false =>
    match Nat.beq (Z2 % p) 0 with
    | true => (X1, Y1, Z1, acc)
    | false =>
      let Z1sq := (Z1 * Z1) % p
      let Z2sq := (Z2 * Z2) % p
      let U1 := (X1 * Z2sq) % p
      let U2 := (X2 * Z1sq) % p
      let S1 := (Y1 * ((Z2sq * Z2) % p)) % p
      let S2 := (Y2 * ((Z1sq * Z1) % p)) % p
      let H := (U2 + p - U1) % p
      let R := (S2 + p - S1) % p
      match Nat.beq H 0 with
      | true =>
        match Nat.beq R 0 with
        | true => ecDbl p a X1 Y1 Z1 acc
        | false =>
          match Nat.beq ((S1 + S2) % p) 0 with
          | true => (1, 1, 0, acc)
          | false => (1, 1, 0, 0)
      | false =>
        let H2 := (H * H) % p
        let H3 := (H2 * H) % p
        let V := (U1 * H2) % p
        let X3 := ((R * R) % p + p - (H3 + (2 * V) % p) % p) % p
        let Y3 := ((R * ((V + p - X3) % p)) % p + p - (S1 * H3) % p) % p
        let Z3 := (((Z1 * Z2) % p) * H) % p
        let acc2 := (acc * H) % p
        (X3, Y3, Z3, acc2)

private def ecMulAux (p a : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, _, _, _, rx, ry, rz, _, acc => (rx, ry, rz, acc)
  | fuel + 1, bx, by_, bz, rx, ry, rz, e, acc =>
    match Nat.beq e 0 with
    | true => (rx, ry, rz, acc)
    | false =>
      let r1 := match Nat.beq (e % 2) 1 with | true => ecAdd p a rx ry rz bx by_ bz acc | false => (rx, ry, rz, acc)
      let e' := e / 2
      match Nat.beq e' 0 with
      | true => r1
      | false =>
        let b1 := ecDbl p a bx by_ bz r1.2.2.2
        ecMulAux p a fuel b1.1 b1.2.1 b1.2.2.1 r1.1 r1.2.1 r1.2.2.1 e' b1.2.2.2

private def ecMulJ (p a bx by_ bz e acc : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ecMulAux p a 290 bx by_ bz 1 1 0 e acc

private def shortW {ℓ : ℕ} (a b : ℕ) : WeierstrassCurve.Affine (ZMod ℓ) :=
  ⟨0, 0, 0, (a : ZMod ℓ), (b : ZMod ℓ)⟩

private lemma shortW_negY {ℓ : ℕ} (a b : ℕ) (x y : ZMod ℓ) :
    (shortW (ℓ := ℓ) a b).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, shortW]

private def JValid {ℓ : ℕ} [Fact ℓ.Prime] (W : WeierstrassCurve.Affine (ZMod ℓ))
    (p X Y Z : ℕ) (P : W.Point) : Prop :=
  (Z % p = 0 ∧ P = 0) ∨
  (∃ (_hZ : (Z : ZMod ℓ) ≠ 0)
     (hns : W.Nonsingular ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3)),
     P = WeierstrassCurve.Affine.Point.some _ _ hns)

private lemma zmod_mul_ne_zero_left {ℓ : ℕ} [Fact ℓ.Prime] {u v : ℕ}
    (h : ((u * v : ℕ) : ZMod ℓ) ≠ 0) : (u : ZMod ℓ) ≠ 0 := by
  intro hu; apply h; simp [hu]

private lemma zmod_mul_ne_zero_right {ℓ : ℕ} [Fact ℓ.Prime] {u v : ℕ}
    (h : ((u * v : ℕ) : ZMod ℓ) ≠ 0) : (v : ZMod ℓ) ≠ 0 := by
  intro hv; apply h; simp [hv]

private lemma ecDbl_sound {p ℓ a b : ℕ} [Fact ℓ.Prime] (hp : 5 ≤ p) (hℓd : ℓ ∣ p)
    (X Y Z acc : ℕ) (P : (shortW (ℓ := ℓ) a b).Point)
    (hP : JValid (shortW (ℓ := ℓ) a b) p X Y Z P)
    (hacc : ((ecDbl p a X Y Z acc).2.2.2 : ZMod ℓ) ≠ 0) :
    (acc : ZMod ℓ) ≠ 0 ∧
      JValid (shortW (ℓ := ℓ) a b) p
        (ecDbl p a X Y Z acc).1 (ecDbl p a X Y Z acc).2.1 (ecDbl p a X Y Z acc).2.2.1 (P + P) := by
  set W := shortW (ℓ := ℓ) a b
  unfold ecDbl at hacc ⊢
  cases hZY : (Nat.beq (Z % p) 0 || Nat.beq (Y % p) 0) with
  | true =>
    simp only [hZY] at hacc ⊢
    refine ⟨hacc, Or.inl ⟨Nat.zero_mod p, ?_⟩⟩
    simp only [Bool.or_eq_true, Nat.beq_eq] at hZY
    rcases hZY with hZ0 | hY0
    · rcases hP with ⟨_, rfl⟩ | ⟨hZne, _, _⟩
      · simp
      · exfalso; apply hZne
        rw [← zmod_mod hℓd Z, hZ0]; simp
    · rcases hP with ⟨_, rfl⟩ | ⟨hZne, hns, rfl⟩
      · simp
      · have hYℓ : (Y : ZMod ℓ) = 0 := by rw [← zmod_mod hℓd Y, hY0]; simp
        have hy0 : (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 = 0 := by simp [hYℓ]
        have hyneg : (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 =
            W.negY ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) := by
          rw [shortW_negY, hy0, neg_zero]
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hyneg
  | false =>
    simp only [hZY] at hacc ⊢
    have hZ0 : Z % p ≠ 0 := by
      intro h; simp [h, Nat.beq_refl] at hZY
    rcases hP with ⟨hZ', _⟩ | ⟨hZne, hns, rfl⟩
    · exact (hZ0 hZ').elim
    rw [zmod_mod hℓd] at hacc
    have hacc0 : (acc : ZMod ℓ) ≠ 0 := zmod_mul_ne_zero_left hacc
    have htY0 : (((2 * Y) % p : ℕ) : ZMod ℓ) ≠ 0 := zmod_mul_ne_zero_right hacc
    rw [zmod_mod hℓd, Nat.cast_mul, Nat.cast_ofNat] at htY0
    have h2ne : (2 : ZMod ℓ) ≠ 0 := left_ne_zero_of_mul htY0
    have hYne : (Y : ZMod ℓ) ≠ 0 := right_ne_zero_of_mul htY0
    refine ⟨hacc0, Or.inr ?_⟩
    have hZ3ne : ((((2 * Y) % p * Z) % p : ℕ) : ZMod ℓ) ≠ 0 := by
      rw [zmod_mod hℓd, Nat.cast_mul, zmod_mod hℓd, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_ne_zero htY0 hZne
    have hy_ne_neg : (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 ≠
        W.negY ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) := by
      rw [shortW_negY]
      intro heq
      have h2y : 2 * ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) = 0 := by
        linear_combination heq
      have : (2 : ZMod ℓ) * (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 = 0 := by
        simpa [mul_div_assoc] using h2y
      exact div_ne_zero htY0 (pow_ne_zero 3 hZne) this
    have hadd := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns) hy_ne_neg
    have hslope : W.slope ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2)
        ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) =
        (3 * (X : ZMod ℓ) ^ 2 + (a : ZMod ℓ) * (Z : ZMod ℓ) ^ 4) / (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, shortW_negY]
      change (3 * ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ^ 2 + 2 * 0 * ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) +
          (a : ZMod ℓ) - 0 * ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3)) /
          ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 - -((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3)) = _
      simp only [mul_zero, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
      have hnum : 3 * ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ^ 2 + (a : ZMod ℓ) =
          (3 * (X : ZMod ℓ) ^ 2 + (a : ZMod ℓ) * (Z : ZMod ℓ) ^ 4) / (Z : ZMod ℓ) ^ 4 := by
        rw [eq_div_iff (pow_ne_zero 4 hZne), add_mul, div_pow, ← pow_mul]
        have h4 : (2 : ℕ) * 2 = 4 := rfl
        rw [h4, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 4 hZne)]
      have hden : (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 + (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 =
          (2 * (Y : ZMod ℓ)) / (Z : ZMod ℓ) ^ 3 := by ring
      rw [hnum, hden, div_div_div_eq,
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 4 hZne) htY0) (mul_ne_zero htY0 hZne)]
      ring
    have hX3 :
        ((((((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p) *
            ((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p)) % p + p -
            (2 * ((4 * ((X * ((Y * Y) % p)) % p)) % p)) % p) % p : ℕ) : ZMod ℓ) /
          ((((2 * Y) % p * Z) % p : ℕ) : ZMod ℓ) ^ 2 =
        W.addX ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2)
          (W.slope ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2)
            ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3)) := by
      rw [hslope, WeierstrassCurve.Affine.addX]
      change _ = _ + 0 * _ - 0 - _ - _
      simp only [zero_mul, add_zero, sub_zero]
      rw [zmod_sub_mod hℓd _ _ (Nat.mod_lt _ (by omega))]
      simp only [zmod_mod hℓd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h2yZ : (2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ) ≠ 0 := mul_ne_zero htY0 hZne
      rw [div_eq_iff (pow_ne_zero 2 h2yZ), sub_mul, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2yZ)]
      have hterm : (X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2 * ((2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 2 =
          4 * (X : ZMod ℓ) * (Y : ZMod ℓ) ^ 2 := by
        rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hZne)]
        ring
      rw [hterm]
      ring
    have hY3 :
        ((((((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p) *
            (((4 * ((X * ((Y * Y) % p)) % p)) % p + p -
              (((((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p) *
                ((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p)) % p + p -
                (2 * ((4 * ((X * ((Y * Y) % p)) % p)) % p)) % p) % p)) % p)) % p + p -
            (8 * ((((Y * Y) % p) * ((Y * Y) % p)) % p)) % p) % p : ℕ) : ZMod ℓ) /
          ((((2 * Y) % p * Z) % p : ℕ) : ZMod ℓ) ^ 3 =
        W.addY ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2)
          ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3)
          (W.slope ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2)
            ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) ((Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3)) := by
      rw [WeierstrassCurve.Affine.addY, shortW_negY, WeierstrassCurve.Affine.negAddY, ← hX3, hslope]
      set X3n : ℕ := (((((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p) *
          ((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p)) % p + p -
          (2 * ((4 * ((X * ((Y * Y) % p)) % p)) % p)) % p) % p)
      have hX3nlt : X3n < p := Nat.mod_lt _ (by omega)
      have h2yZ : (2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ) ≠ 0 := mul_ne_zero htY0 hZne
      set Mz : ZMod ℓ := 3 * (X : ZMod ℓ) ^ 2 + (a : ZMod ℓ) * (Z : ZMod ℓ) ^ 4
      have hY3z :
          ((((((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p) *
              (((4 * ((X * ((Y * Y) % p)) % p)) % p + p - X3n) % p)) % p + p -
              (8 * ((((Y * Y) % p) * ((Y * Y) % p)) % p)) % p) % p : ℕ) : ZMod ℓ) =
          Mz * (4 * (X : ZMod ℓ) * (Y : ZMod ℓ) ^ 2 - (X3n : ZMod ℓ)) - 8 * (Y : ZMod ℓ) ^ 4 := by
        rw [zmod_sub_mod hℓd _ _ (Nat.mod_lt _ (by omega)),
            zmod_mod hℓd, Nat.cast_mul,
            zmod_sub_mod hℓd _ X3n hX3nlt]
        simp only [zmod_mod hℓd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Mz]
        ring
      have hZ3z : ((((2 * Y) % p * Z) % p : ℕ) : ZMod ℓ) = (2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ) := by
        simp only [zmod_mod hℓd, Nat.cast_mul, Nat.cast_ofNat]
      rw [hY3z, hZ3z, div_eq_iff (pow_ne_zero 3 h2yZ)]
      have h1 : Mz / ((2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ)) *
          ((X3n : ZMod ℓ) / ((2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 2) *
          ((2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 3 = Mz * (X3n : ZMod ℓ) := by
        rw [div_mul_div_comm, ← pow_succ', div_mul_cancel₀ _ (pow_ne_zero 3 h2yZ)]
      have h2 : Mz / ((2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ)) *
          ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) *
          ((2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 3 =
          Mz * (4 * (X : ZMod ℓ) * (Y : ZMod ℓ) ^ 2) := by
        rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero h2yZ (pow_ne_zero 2 hZne))]
        ring
      have h3 : (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 *
          ((2 : ZMod ℓ) * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 3 = 8 * (Y : ZMod ℓ) ^ 4 := by
        rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 hZne)]
        ring
      have hdist : -(Mz / (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) *
          ((X3n : ZMod ℓ) / (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 2 - (X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) +
          (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3) * (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 3 =
          -(Mz / (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) * ((X3n : ZMod ℓ) / (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 2) * (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 3) +
          Mz / (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) * ((X : ZMod ℓ) / (Z : ZMod ℓ) ^ 2) * (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 3 -
          (Y : ZMod ℓ) / (Z : ZMod ℓ) ^ 3 * (2 * (Y : ZMod ℓ) * (Z : ZMod ℓ)) ^ 3 := by ring
      rw [hdist, h1, h2, h3]
      ring
    have hns3 : W.Nonsingular
        (((((((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p) *
            ((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p)) % p + p -
            (2 * ((4 * ((X * ((Y * Y) % p)) % p)) % p)) % p) % p : ℕ) : ZMod ℓ) /
          ((((2 * Y) % p * Z) % p : ℕ) : ZMod ℓ) ^ 2)
        (((((((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p) *
            (((4 * ((X * ((Y * Y) % p)) % p)) % p + p -
              (((((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p) *
                ((3 * ((X * X) % p) + a * (((Z * Z) % p * ((Z * Z) % p)) % p)) % p)) % p + p -
                (2 * ((4 * ((X * ((Y * Y) % p)) % p)) % p)) % p) % p)) % p)) % p + p -
            (8 * ((((Y * Y) % p) * ((Y * Y) % p)) % p)) % p) % p : ℕ) : ZMod ℓ) /
          ((((2 * Y) % p * Z) % p : ℕ) : ZMod ℓ) ^ 3) := by
      rw [hX3, hY3]
      exact WeierstrassCurve.Affine.nonsingular_add hns hns (fun h => hy_ne_neg h.2)
    refine ⟨hZ3ne, hns3, ?_⟩
    rw [hadd, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hX3.symm, hY3.symm⟩

private lemma ecAdd_sound {p ℓ a b : ℕ} [Fact ℓ.Prime] (hp : 5 ≤ p) (hℓd : ℓ ∣ p)
    (X1 Y1 Z1 X2 Y2 Z2 acc : ℕ) (P1 P2 : (shortW (ℓ := ℓ) a b).Point)
    (hP1 : JValid (shortW (ℓ := ℓ) a b) p X1 Y1 Z1 P1)
    (hP2 : JValid (shortW (ℓ := ℓ) a b) p X2 Y2 Z2 P2)
    (hacc : ((ecAdd p a X1 Y1 Z1 X2 Y2 Z2 acc).2.2.2 : ZMod ℓ) ≠ 0) :
    (acc : ZMod ℓ) ≠ 0 ∧
      JValid (shortW (ℓ := ℓ) a b) p
        (ecAdd p a X1 Y1 Z1 X2 Y2 Z2 acc).1
        (ecAdd p a X1 Y1 Z1 X2 Y2 Z2 acc).2.1
        (ecAdd p a X1 Y1 Z1 X2 Y2 Z2 acc).2.2.1 (P1 + P2) := by
  set W := shortW (ℓ := ℓ) a b
  unfold ecAdd at hacc ⊢
  cases hZ1b : Nat.beq (Z1 % p) 0 with
  | true =>
    have hZ1 : Z1 % p = 0 := Nat.eq_of_beq_eq_true hZ1b
    simp only [hZ1b] at hacc ⊢
    rcases hP1 with ⟨_, rfl⟩ | ⟨hZ1ne, _, _⟩
    · exact ⟨hacc, by simpa using hP2⟩
    · exfalso; apply hZ1ne; rw [← zmod_mod hℓd Z1, hZ1]; simp
  | false =>
    have hZ1 : Z1 % p ≠ 0 := ne_of_beq_eq_false hZ1b
    simp only [hZ1b] at hacc ⊢
    cases hZ2b : Nat.beq (Z2 % p) 0 with
    | true =>
      have hZ2 : Z2 % p = 0 := Nat.eq_of_beq_eq_true hZ2b
      simp only [hZ2b] at hacc ⊢
      rcases hP2 with ⟨_, rfl⟩ | ⟨hZ2ne, _, _⟩
      · exact ⟨hacc, by simpa using hP1⟩
      · exfalso; apply hZ2ne; rw [← zmod_mod hℓd Z2, hZ2]; simp
    | false =>
      have hZ2 : Z2 % p ≠ 0 := ne_of_beq_eq_false hZ2b
      simp only [hZ2b] at hacc ⊢
      rcases hP1 with ⟨hZ1', _⟩ | ⟨hZ1ne, hns1, rfl⟩
      · exact (hZ1 hZ1').elim
      rcases hP2 with ⟨hZ2', _⟩ | ⟨hZ2ne, hns2, rfl⟩
      · exact (hZ2 hZ2').elim
      set Z1sq := (Z1 * Z1) % p
      set Z2sq := (Z2 * Z2) % p
      set U1 := (X1 * Z2sq) % p
      set U2 := (X2 * Z1sq) % p
      set S1 := (Y1 * ((Z2sq * Z2) % p)) % p
      set S2 := (Y2 * ((Z1sq * Z1) % p)) % p
      set H := (U2 + p - U1) % p
      set R := (S2 + p - S1) % p
      have hU1 : (U1 : ZMod ℓ) = (X1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 2 := by
        simp only [U1, Z2sq, zmod_mod hℓd, Nat.cast_mul]; ring
      have hU2 : (U2 : ZMod ℓ) = (X2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 2 := by
        simp only [U2, Z1sq, zmod_mod hℓd, Nat.cast_mul]; ring
      have hS1 : (S1 : ZMod ℓ) = (Y1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 3 := by
        simp only [S1, Z2sq, zmod_mod hℓd, Nat.cast_mul]; ring
      have hS2 : (S2 : ZMod ℓ) = (Y2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 3 := by
        simp only [S2, Z1sq, zmod_mod hℓd, Nat.cast_mul]; ring
      have hHval : (H : ZMod ℓ) = (U2 : ZMod ℓ) - (U1 : ZMod ℓ) :=
        zmod_sub_mod hℓd U2 U1 (Nat.mod_lt _ (by omega))
      have hRval : (R : ZMod ℓ) = (S2 : ZMod ℓ) - (S1 : ZMod ℓ) :=
        zmod_sub_mod hℓd S2 S1 (Nat.mod_lt _ (by omega))
      cases hH0b : Nat.beq H 0 with
      | true =>
        have hH0 : H = 0 := Nat.eq_of_beq_eq_true hH0b
        simp only [hH0b] at hacc ⊢
        have hx_eq : (X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2 = (X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2 := by
          have h0 : (U2 : ZMod ℓ) - (U1 : ZMod ℓ) = 0 := by rw [← hHval, hH0]; simp
          rw [hU1, hU2] at h0
          rw [div_eq_div_iff (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)]
          linear_combination -h0
        cases hR0b : Nat.beq R 0 with
        | true =>
          have hR0 : R = 0 := Nat.eq_of_beq_eq_true hR0b
          simp only [hR0b] at hacc ⊢
          have hy_eq : (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3 = (Y2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 3 := by
            have h0 : (S2 : ZMod ℓ) - (S1 : ZMod ℓ) = 0 := by rw [← hRval, hR0]; simp
            rw [hS1, hS2] at h0
            rw [div_eq_div_iff (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)]
            linear_combination -h0
          have hPeq : WeierstrassCurve.Affine.Point.some _ _ hns1 =
              WeierstrassCurve.Affine.Point.some _ _ hns2 := by
            rw [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hx_eq, hy_eq⟩
          rw [← hPeq]
          exact ecDbl_sound hp hℓd X1 Y1 Z1 acc _ (Or.inr ⟨hZ1ne, hns1, rfl⟩) hacc
        | false =>
          simp only [hR0b] at hacc ⊢
          cases hSsumb : Nat.beq ((S1 + S2) % p) 0 with
          | true =>
            have hSsum : (S1 + S2) % p = 0 := Nat.eq_of_beq_eq_true hSsumb
            simp only [hSsumb] at hacc ⊢
            refine ⟨hacc, Or.inl ⟨Nat.zero_mod p, ?_⟩⟩
            have hy_neg : (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3 =
                W.negY ((X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2) ((Y2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 3) := by
              rw [shortW_negY]
              have h0 : ((S1 + S2 : ℕ) : ZMod ℓ) = 0 := by rw [← zmod_mod hℓd, hSsum]; simp
              push_cast at h0
              rw [hS1, hS2] at h0
              rw [eq_neg_iff_add_eq_zero, div_add_div _ _ (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne),
                div_eq_zero_iff]
              left; linear_combination h0
            exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx_eq hy_neg
          | false =>
            simp only [hSsumb] at hacc
            exact (hacc (by simp)).elim
      | false =>
        simp only [hH0b] at hacc ⊢
        rw [zmod_mod hℓd] at hacc
        have hacc0 : (acc : ZMod ℓ) ≠ 0 := zmod_mul_ne_zero_left hacc
        have hHne : (H : ZMod ℓ) ≠ 0 := zmod_mul_ne_zero_right hacc
        refine ⟨hacc0, Or.inr ?_⟩
        have hx_ne : (X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2 ≠ (X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2 := by
          intro heq
          apply hHne
          rw [hHval, hU1, hU2]
          rw [div_eq_div_iff (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)] at heq
          linear_combination -heq
        have hZ3ne : ((((Z1 * Z2) % p * H) % p : ℕ) : ZMod ℓ) ≠ 0 := by
          rw [zmod_mod hℓd, Nat.cast_mul, zmod_mod hℓd, Nat.cast_mul]
          exact mul_ne_zero (mul_ne_zero hZ1ne hZ2ne) hHne
        have hZ3ne' : (Z1 : ZMod ℓ) * (Z2 : ZMod ℓ) * (H : ZMod ℓ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hZ1ne hZ2ne) hHne
        have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := hns1) (h₂ := hns2) hx_ne
        have hslope : W.slope ((X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) ((X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2)
            ((Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3) ((Y2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 3) =
            (R : ZMod ℓ) / ((Z1 : ZMod ℓ) * (Z2 : ZMod ℓ) * (H : ZMod ℓ)) := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, hRval, hHval, hU1, hU2, hS1, hS2]
          have hUdiff : (X2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 2 - (X1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 2 ≠ 0 := by
            rw [← hU1, ← hU2, ← hHval]; exact hHne
          have hUdiff' : (X1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 2 - (X2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 2 ≠ 0 := by
            intro h; apply hUdiff; linear_combination -h
          have hnum : (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3 - (Y2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 3 =
              ((Y1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 3 - (Y2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 3) /
              ((Z1 : ZMod ℓ) ^ 3 * (Z2 : ZMod ℓ) ^ 3) := by
            rw [div_sub_div _ _ (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)]; ring
          have hdx : (X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2 - (X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2 =
              ((X1 : ZMod ℓ) * (Z2 : ZMod ℓ) ^ 2 - (X2 : ZMod ℓ) * (Z1 : ZMod ℓ) ^ 2) /
              ((Z1 : ZMod ℓ) ^ 2 * (Z2 : ZMod ℓ) ^ 2) := by
            rw [div_sub_div _ _ (pow_ne_zero 2 hZ1ne) (pow_ne_zero 2 hZ2ne)]; ring
          rw [hnum, hdx, div_div_div_eq,
            div_eq_div_iff
              (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hZ1ne) (pow_ne_zero 3 hZ2ne)) hUdiff')
              (mul_ne_zero (mul_ne_zero hZ1ne hZ2ne) hUdiff)]
          ring
        set H2 := (H * H) % p
        set H3 := (H2 * H) % p
        set V := (U1 * H2) % p
        set X3 := ((R * R) % p + p - (H3 + (2 * V) % p) % p) % p
        set Y3 := ((R * ((V + p - X3) % p)) % p + p - (S1 * H3) % p) % p
        set Z3 := (((Z1 * Z2) % p) * H) % p
        have hZ3z : ((Z3 : ℕ) : ZMod ℓ) = (Z1 : ZMod ℓ) * (Z2 : ZMod ℓ) * (H : ZMod ℓ) := by
          simp only [Z3, zmod_mod hℓd, Nat.cast_mul]
        have hX3 : ((X3 : ℕ) : ZMod ℓ) / ((Z3 : ℕ) : ZMod ℓ) ^ 2 =
            W.addX ((X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) ((X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2)
              (W.slope ((X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) ((X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2)
                ((Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3) ((Y2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 3)) := by
          rw [hslope, WeierstrassCurve.Affine.addX]
          change _ = _ + 0 * _ - 0 - _ - _
          simp only [zero_mul, add_zero, sub_zero]
          have hX3z : ((X3 : ℕ) : ZMod ℓ) =
              (R : ZMod ℓ) ^ 2 - (H : ZMod ℓ) ^ 3 - 2 * (U1 : ZMod ℓ) * (H : ZMod ℓ) ^ 2 := by
            change ((((R * R) % p + p - (H3 + (2 * V) % p) % p) % p : ℕ) : ZMod ℓ) = _
            rw [zmod_sub_mod hℓd _ _ (Nat.mod_lt _ (by omega))]
            simp only [H3, H2, V, zmod_mod hℓd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
            ring
          rw [hX3z, hZ3z, div_eq_iff (pow_ne_zero 2 hZ3ne'), sub_mul, sub_mul, div_pow,
            div_mul_cancel₀ _ (pow_ne_zero 2 hZ3ne')]
          have ht1 : (X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2 * ((Z1 : ZMod ℓ) * (Z2 : ZMod ℓ) * (H : ZMod ℓ)) ^ 2 =
              (U1 : ZMod ℓ) * (H : ZMod ℓ) ^ 2 := by
            rw [hU1, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hZ1ne)]; ring
          have ht2 : (X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2 * ((Z1 : ZMod ℓ) * (Z2 : ZMod ℓ) * (H : ZMod ℓ)) ^ 2 =
              (U2 : ZMod ℓ) * (H : ZMod ℓ) ^ 2 := by
            rw [hU2, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hZ2ne)]; ring
          have hU2eq : (U2 : ZMod ℓ) = (U1 : ZMod ℓ) + (H : ZMod ℓ) := by linear_combination -hHval
          rw [ht1, ht2, hU2eq]; ring
        have hY3 : ((Y3 : ℕ) : ZMod ℓ) / ((Z3 : ℕ) : ZMod ℓ) ^ 3 =
            W.addY ((X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) ((X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2)
              ((Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3)
              (W.slope ((X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) ((X2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 2)
                ((Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3) ((Y2 : ZMod ℓ) / (Z2 : ZMod ℓ) ^ 3)) := by
          rw [WeierstrassCurve.Affine.addY, shortW_negY, WeierstrassCurve.Affine.negAddY, ← hX3, hslope]
          have hX3lt : X3 < p := Nat.mod_lt _ (by omega)
          have hY3z : ((Y3 : ℕ) : ZMod ℓ) =
              (R : ZMod ℓ) * ((U1 : ZMod ℓ) * (H : ZMod ℓ) ^ 2 - ((X3 : ℕ) : ZMod ℓ)) - (S1 : ZMod ℓ) * (H : ZMod ℓ) ^ 3 := by
            change ((((R * ((V + p - X3) % p)) % p + p - (S1 * H3) % p) % p : ℕ) : ZMod ℓ) = _
            rw [zmod_sub_mod hℓd _ _ (Nat.mod_lt _ (by omega)),
                zmod_mod hℓd, Nat.cast_mul,
                zmod_sub_mod hℓd V X3 hX3lt]
            simp only [V, H3, H2, zmod_mod hℓd, Nat.cast_mul]
            ring
          rw [hY3z, hZ3z, div_eq_iff (pow_ne_zero 3 hZ3ne')]
          set Z3z : ZMod ℓ := (Z1 : ZMod ℓ) * (Z2 : ZMod ℓ) * (H : ZMod ℓ)
          change Z3z ≠ 0 at hZ3ne'
          have h1 : (R : ZMod ℓ) / Z3z * (((X3 : ℕ) : ZMod ℓ) / Z3z ^ 2) * Z3z ^ 3 =
              (R : ZMod ℓ) * ((X3 : ℕ) : ZMod ℓ) := by
            rw [div_mul_div_comm, ← pow_succ', div_mul_cancel₀ _ (pow_ne_zero 3 hZ3ne')]
          have h2 : (R : ZMod ℓ) / Z3z * ((X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) * Z3z ^ 3 =
              (R : ZMod ℓ) * ((U1 : ZMod ℓ) * (H : ZMod ℓ) ^ 2) := by
            rw [hU1, div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hZ3ne' (pow_ne_zero 2 hZ1ne))]
            simp only [Z3z]; ring
          have h3 : (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3 * Z3z ^ 3 = (S1 : ZMod ℓ) * (H : ZMod ℓ) ^ 3 := by
            rw [hS1, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 hZ1ne)]
            simp only [Z3z]; ring
          have hdist : -((R : ZMod ℓ) / Z3z * (((X3 : ℕ) : ZMod ℓ) / Z3z ^ 2 - (X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) +
              (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3) * Z3z ^ 3 =
              -((R : ZMod ℓ) / Z3z * (((X3 : ℕ) : ZMod ℓ) / Z3z ^ 2) * Z3z ^ 3) +
              (R : ZMod ℓ) / Z3z * ((X1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 2) * Z3z ^ 3 -
              (Y1 : ZMod ℓ) / (Z1 : ZMod ℓ) ^ 3 * Z3z ^ 3 := by ring
          rw [hdist, h1, h2, h3]; ring
        have hns3 : W.Nonsingular (((X3 : ℕ) : ZMod ℓ) / ((Z3 : ℕ) : ZMod ℓ) ^ 2)
            (((Y3 : ℕ) : ZMod ℓ) / ((Z3 : ℕ) : ZMod ℓ) ^ 3) := by
          rw [hX3, hY3]
          exact WeierstrassCurve.Affine.nonsingular_add hns1 hns2 (fun h => hx_ne h.1)
        refine ⟨hZ3ne, hns3, ?_⟩
        rw [hadd, WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hX3.symm, hY3.symm⟩

private lemma ecDbl_acc_ne_zero {p ℓ a : ℕ} [Fact ℓ.Prime] (hℓd : ℓ ∣ p)
    (X Y Z acc : ℕ) (h : ((ecDbl p a X Y Z acc).2.2.2 : ZMod ℓ) ≠ 0) :
    (acc : ZMod ℓ) ≠ 0 := by
  unfold ecDbl at h
  cases hZY : (Nat.beq (Z % p) 0 || Nat.beq (Y % p) 0) with
  | true => simp only [hZY] at h; exact h
  | false =>
    simp only [hZY] at h
    rw [zmod_mod hℓd] at h; exact zmod_mul_ne_zero_left h

private lemma ecAdd_acc_ne_zero {p ℓ a : ℕ} [Fact ℓ.Prime] (hℓd : ℓ ∣ p)
    (X1 Y1 Z1 X2 Y2 Z2 acc : ℕ) (h : ((ecAdd p a X1 Y1 Z1 X2 Y2 Z2 acc).2.2.2 : ZMod ℓ) ≠ 0) :
    (acc : ZMod ℓ) ≠ 0 := by
  unfold ecAdd at h
  cases hZ1 : Nat.beq (Z1 % p) 0 with
  | true => simp only [hZ1] at h; exact h
  | false =>
    simp only [hZ1] at h
    cases hZ2 : Nat.beq (Z2 % p) 0 with
    | true => simp only [hZ2] at h; exact h
    | false =>
      simp only [hZ2] at h
      set Z1sq := (Z1 * Z1) % p
      set Z2sq := (Z2 * Z2) % p
      set U1 := (X1 * Z2sq) % p
      set U2 := (X2 * Z1sq) % p
      set S1 := (Y1 * ((Z2sq * Z2) % p)) % p
      set S2 := (Y2 * ((Z1sq * Z1) % p)) % p
      set H := (U2 + p - U1) % p
      set R := (S2 + p - S1) % p
      cases hH0 : Nat.beq H 0 with
      | true =>
        simp only [hH0] at h
        cases hR0 : Nat.beq R 0 with
        | true =>
          simp only [hR0] at h
          exact ecDbl_acc_ne_zero hℓd X1 Y1 Z1 acc h
        | false =>
          simp only [hR0] at h
          cases hSsum : Nat.beq ((S1 + S2) % p) 0 with
          | true => simp only [hSsum] at h; exact h
          | false => simp only [hSsum] at h; exact (h (by simp)).elim
      | false =>
        simp only [hH0] at h
        rw [zmod_mod hℓd] at h; exact zmod_mul_ne_zero_left h

private lemma ecMulAux_acc_ne_zero {p ℓ a : ℕ} [Fact ℓ.Prime] (hℓd : ℓ ∣ p) :
    ∀ fuel bx by_ bz rx ry rz e acc,
      ((ecMulAux p a fuel bx by_ bz rx ry rz e acc).2.2.2 : ZMod ℓ) ≠ 0 →
      (acc : ZMod ℓ) ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; exact h
  | succ f ih =>
    intro bx by_ bz rx ry rz e acc h
    cases hzb : Nat.beq e 0 with
    | true => simpa [ecMulAux, hzb] using h
    | false =>
      simp only [ecMulAux, hzb] at h
      cases hz2b : Nat.beq (e / 2) 0 with
      | true =>
        simp only [hz2b] at h
        cases hodd : Nat.beq (e % 2) 1 with
        | true => simp only [hodd] at h; exact ecAdd_acc_ne_zero hℓd _ _ _ _ _ _ _ h
        | false => simp only [hodd] at h; exact h
      | false =>
        simp only [hz2b] at h
        have hm1 := ih _ _ _ _ _ _ _ _ h
        have hm2 := ecDbl_acc_ne_zero hℓd _ _ _ _ hm1
        cases hodd : Nat.beq (e % 2) 1 with
        | true => simp only [hodd] at hm2; exact ecAdd_acc_ne_zero hℓd _ _ _ _ _ _ _ hm2
        | false => simp only [hodd] at hm2; exact hm2

private lemma ecMulAux_sound {p ℓ a b : ℕ} [Fact ℓ.Prime] (hp : 5 ≤ p) (hℓd : ℓ ∣ p) :
    ∀ fuel bx by_ bz rx ry rz e acc
      (B R : (shortW (ℓ := ℓ) a b).Point),
      e < 2 ^ fuel →
      JValid (shortW (ℓ := ℓ) a b) p bx by_ bz B →
      JValid (shortW (ℓ := ℓ) a b) p rx ry rz R →
      ((ecMulAux p a fuel bx by_ bz rx ry rz e acc).2.2.2 : ZMod ℓ) ≠ 0 →
      (acc : ZMod ℓ) ≠ 0 ∧
        JValid (shortW (ℓ := ℓ) a b) p
          (ecMulAux p a fuel bx by_ bz rx ry rz e acc).1
          (ecMulAux p a fuel bx by_ bz rx ry rz e acc).2.1
          (ecMulAux p a fuel bx by_ bz rx ry rz e acc).2.2.1 (R + e • B) := by
  intro fuel
  induction fuel with
  | zero =>
    intro bx by_ bz rx ry rz e acc B R he _ hR hacc
    have : e = 0 := by omega
    subst this
    simpa [ecMulAux] using ⟨hacc, hR⟩
  | succ fuel ih =>
    intro bx by_ bz rx ry rz e acc B R he hB hR hacc
    cases he0b : Nat.beq e 0 with
    | true =>
      have he0 : e = 0 := Nat.eq_of_beq_eq_true he0b
      subst he0
      simpa [ecMulAux] using ⟨hacc, hR⟩
    | false =>
      have he0 : e ≠ 0 := ne_of_beq_eq_false he0b
      simp only [ecMulAux, he0b] at hacc ⊢
      cases he1b : Nat.beq (e / 2) 0 with
      | true =>
        simp only [he1b] at hacc ⊢
        have he1 : e / 2 = 0 := Nat.eq_of_beq_eq_true he1b
        have heq1 : e = 1 := by omega
        subst heq1
        simpa [one_nsmul] using ecAdd_sound hp hℓd rx ry rz bx by_ bz acc R B hR hB hacc
      | false =>
        simp only [he1b] at hacc ⊢
        have hdiv : e / 2 < 2 ^ fuel := by
          rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
          simpa [pow_succ] using he
        cases hoddb : Nat.beq (e % 2) 1 with
        | true =>
          have hodd : e % 2 = 1 := Nat.eq_of_beq_eq_true hoddb
          simp only [hoddb] at hacc ⊢
          set res1 := ecAdd p a rx ry rz bx by_ bz acc
          set b1 := ecDbl p a bx by_ bz res1.2.2.2
          have hb1_acc : (b1.2.2.2 : ZMod ℓ) ≠ 0 :=
            ecMulAux_acc_ne_zero hℓd fuel _ _ _ _ _ _ _ _ hacc
          have ⟨hres1_acc, hB1⟩ := ecDbl_sound hp hℓd bx by_ bz res1.2.2.2 B hB hb1_acc
          have ⟨hacc0, hR1⟩ := ecAdd_sound hp hℓd rx ry rz bx by_ bz acc R B hR hB hres1_acc
          have ⟨_, hfinal⟩ := ih b1.1 b1.2.1 b1.2.2.1 res1.1 res1.2.1 res1.2.2.1 (e / 2) b1.2.2.2
            (B + B) (R + B) hdiv hB1 hR1 hacc
          refine ⟨hacc0, ?_⟩
          have heq : (R + B) + (e / 2) • (B + B) = R + e • B := by
            have he2 : e = 2 * (e / 2) + 1 := by omega
            conv_rhs => rw [he2, add_nsmul, one_nsmul, mul_nsmul, two_nsmul]
            abel
          rwa [heq] at hfinal
        | false =>
          have hodd : e % 2 ≠ 1 := ne_of_beq_eq_false hoddb
          simp only [hoddb] at hacc ⊢
          set b1 := ecDbl p a bx by_ bz acc
          have hb1_acc : (b1.2.2.2 : ZMod ℓ) ≠ 0 :=
            ecMulAux_acc_ne_zero hℓd fuel _ _ _ _ _ _ _ _ hacc
          have ⟨hacc0, hB1⟩ := ecDbl_sound hp hℓd bx by_ bz acc B hB hb1_acc
          have ⟨_, hfinal⟩ := ih b1.1 b1.2.1 b1.2.2.1 rx ry rz (e / 2) b1.2.2.2
            (B + B) R hdiv hB1 hR hacc
          refine ⟨hacc0, ?_⟩
          have heq : R + (e / 2) • (B + B) = R + e • B := by
            have he2 : e = 2 * (e / 2) := by omega
            conv_rhs => rw [he2, mul_nsmul, two_nsmul]
          rwa [heq] at hfinal

private lemma ecpp_prime (p a b x y s q invD invA : ℕ)
    (hp5 : 5 ≤ p) (hodd : p % 2 = 1) (h3 : p % 3 ≠ 0)
    (hq_prime : q.Prime) (hs_lt : s < 2 ^ 290) (hq_lt : q < 2 ^ 290)
    (hq_bound : 4 * p < (q - 1) * (q - 1))
    (hdisc : (((4 * (((a * a) % p) * a % p) + 27 * ((b * b) % p)) % p) * invD) % p = 1)
    (hon : (y * y) % p = ((((x * x) % p) * x % p) + a * x + b) % p)
    (hQnz : (ecMulJ p a x y 1 s 1).2.2.1 % p ≠ 0)
    (hR0 : (let Q := ecMulJ p a x y 1 s 1;
            ecMulJ p a Q.1 Q.2.1 Q.2.2.1 q ((Q.2.2.2 * Q.2.2.1) % p)).2.2.1 % p = 0)
    (hacc : ((let Q := ecMulJ p a x y 1 s 1;
            ecMulJ p a Q.1 Q.2.1 Q.2.2.1 q ((Q.2.2.2 * Q.2.2.1) % p)).2.2.2 * invA) % p = 1) :
    p.Prime := by
  by_contra hnp
  let ℓ := p.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓd : ℓ ∣ p := Nat.minFac_dvd p
  have hℓsq : ℓ * ℓ ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hℓodd : ℓ % 2 = 1 := by
    by_contra he
    have h2p : 2 ∣ p := (Nat.dvd_of_mod_eq_zero (by omega)).trans hℓd
    omega
  have hℓne3 : ℓ ≠ 3 := by
    intro h3eq
    rw [h3eq] at hℓd
    exact h3 (Nat.mod_eq_zero_of_dvd hℓd)
  have hℓge5 : 5 ≤ ℓ := by have := hℓp.two_le; omega
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have : NeZero ℓ := ⟨hℓp.ne_zero⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  set W := shortW (ℓ := ℓ) a b
  have hΔne : W.Δ ≠ 0 := by
    have hΔeq : W.Δ = -(16 : ZMod ℓ) * (4 * (a : ZMod ℓ) ^ 3 + 27 * (b : ZMod ℓ) ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, W, shortW]
      ring
    rw [hΔeq]
    have h16ne : -(16 : ZMod ℓ) ≠ 0 := by
      intro h0
      have h16 : (16 : ZMod ℓ) = 0 := neg_eq_zero.mp h0
      have hd16 : ℓ ∣ 16 := (ZMod.natCast_eq_zero_iff 16 ℓ).mp h16
      have hd2 : ℓ ∣ 2 := hℓp.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 4 by simpa using hd16)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    have h427ne : (4 * (a : ZMod ℓ) ^ 3 + 27 * (b : ZMod ℓ) ^ 2) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u : ℕ => (u : ZMod ℓ)) hdisc
      simp only [zmod_mod hℓd, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h1
      have h1' : (4 * (a : ZMod ℓ) ^ 3 + 27 * (b : ZMod ℓ) ^ 2) * (invD : ZMod ℓ) = 1 := by
        linear_combination h1
      rw [h0, zero_mul] at h1'
      exact zero_ne_one h1'
    exact mul_ne_zero h16ne h427ne
  have hEq0 : W.Equation (x : ZMod ℓ) (y : ZMod ℓ) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (y : ZMod ℓ) ^ 2 + 0 * (x : ZMod ℓ) * (y : ZMod ℓ) + 0 * (y : ZMod ℓ) =
      (x : ZMod ℓ) ^ 3 + 0 * (x : ZMod ℓ) ^ 2 + (a : ZMod ℓ) * (x : ZMod ℓ) + (b : ZMod ℓ)
    have h := congrArg (fun u : ℕ => (u : ZMod ℓ)) hon
    simp only [zmod_mod hℓd, Nat.cast_add, Nat.cast_mul] at h
    linear_combination h
  have hns0 : W.Nonsingular (x : ZMod ℓ) (y : ZMod ℓ) :=
    (W.equation_iff_nonsingular_of_Δ_ne_zero hΔne).mp hEq0
  let P0 : W.Point := WeierstrassCurve.Affine.Point.some (x : ZMod ℓ) (y : ZMod ℓ) hns0
  have hP0_valid : JValid W p x y 1 P0 := by
    right
    refine ⟨by simp, ?_, ?_⟩
    · simpa using hns0
    · simp [P0]
  have hZero_valid : JValid W p 1 1 0 (0 : W.Point) := Or.inl ⟨Nat.zero_mod p, rfl⟩
  set Q := ecMulJ p a x y 1 s 1
  set R := ecMulJ p a Q.1 Q.2.1 Q.2.2.1 q ((Q.2.2.2 * Q.2.2.1) % p)
  have hRacc_ne : (R.2.2.2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : ℕ => (u : ZMod ℓ)) hacc
    rw [zmod_mod hℓd, Nat.cast_mul, Nat.cast_one] at h1
    change (R.2.2.2 : ZMod ℓ) * (invA : ZMod ℓ) = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hR_acc_pull : (((Q.2.2.2 * Q.2.2.1) % p : ℕ) : ZMod ℓ) ≠ 0 :=
    ecMulAux_acc_ne_zero hℓd 290 Q.1 Q.2.1 Q.2.2.1 1 1 0 q ((Q.2.2.2 * Q.2.2.1) % p) hRacc_ne
  rw [zmod_mod hℓd] at hR_acc_pull
  have hQacc_ne : (Q.2.2.2 : ZMod ℓ) ≠ 0 := zmod_mul_ne_zero_left hR_acc_pull
  have ⟨_, hQ_valid⟩ := ecMulAux_sound hp5 hℓd 290 x y 1 1 1 0 s 1 P0 0 hs_lt hP0_valid hZero_valid hQacc_ne
  rw [zero_add] at hQ_valid
  have ⟨_, hR_valid⟩ := ecMulAux_sound hp5 hℓd 290 Q.1 Q.2.1 Q.2.2.1 1 1 0 q ((Q.2.2.2 * Q.2.2.1) % p)
    (s • P0) 0 hq_lt hQ_valid hZero_valid hRacc_ne
  rw [zero_add] at hR_valid
  have hQpt_ne : s • P0 ≠ 0 := by
    rcases hQ_valid with ⟨hQz0, _⟩ | ⟨_, _, hQsome⟩
    · exact (hQnz hQz0).elim
    · rw [hQsome]
      exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have hRq_zero : q • (s • P0) = 0 := by
    rcases hR_valid with ⟨_, h0⟩ | ⟨hRzne, _, _⟩
    · exact h0
    · exfalso; apply hRzne
      change ((R.2.2.1 : ℕ) : ZMod ℓ) = 0
      rw [← zmod_mod hℓd R.2.2.1, hR0]; simp
  have hord : addOrderOf (s • P0) = q := addOrderOf_eq_prime hRq_zero hQpt_ne
  classical
  let f : W.Point → Option (ZMod ℓ × Bool) := fun P =>
    match P with
    | .zero => none
    | .some xP yP _ => some (xP, decide (yP.val ≤ ℓ / 2))
  have hf : Function.Injective f := by
    rintro (_ | ⟨x1, y1, h1⟩) (_ | ⟨x2, y2, h2⟩) heq
    · rfl
    · simp [f] at heq
    · simp [f] at heq
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hb⟩
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | hneg
      · rfl
      · rw [shortW_negY] at hneg
        by_cases hy2 : y2 = 0
        · subst hy2; simp only [neg_zero] at hneg; subst hneg; rfl
        · have : NeZero y2 := ⟨hy2⟩
          have hv1 : y1.val = ℓ - y2.val := by rw [hneg, ZMod.val_neg_of_ne_zero]
          have hv2_pos : 0 < y2.val := ZMod.val_pos.mpr hy2
          have hv2_lt : y2.val < ℓ := ZMod.val_lt y2
          have hcontra : decide (y1.val ≤ ℓ / 2) ≠ decide (y2.val ≤ ℓ / 2) := by
            rw [hv1]
            by_cases hle : y2.val ≤ ℓ / 2
            · have : ¬ (ℓ - y2.val ≤ ℓ / 2) := by omega
              simp [hle, this]
            · have : ℓ - y2.val ≤ ℓ / 2 := by omega
              simp [hle, this]
          exact (hcontra hb).elim
  let : Fintype W.Point := Fintype.ofInjective f hf
  have hcard_le : Fintype.card W.Point ≤ 2 * ℓ + 1 := by
    have h1 := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at h1
    omega
  have hcard_pos : 0 < Fintype.card W.Point := Fintype.card_pos_iff.mpr ⟨0⟩
  have hq_le : q ≤ 2 * ℓ + 1 :=
    (Nat.le_of_dvd hcard_pos (hord ▸ addOrderOf_dvd_card (x := s • P0))).trans hcard_le
  have : (q - 1) * (q - 1) ≤ (2 * ℓ) * (2 * ℓ) := Nat.mul_le_mul (by omega) (by omega)
  have : (2 * ℓ) * (2 * ℓ) = 4 * (ℓ * ℓ) := by ring
  omega

-- =========================================================================
-- Small primes, binary cert tree, and unified 6-variant Cert verifier
-- =========================================================================

private def smallPrime (q : ℕ) : Bool :=
  match Nat.ble q 1 with
  | true => false
  | false =>
    match Nat.beq q 2 with
    | true => true
    | false =>
      match Nat.beq (q % 2) 0 with
      | true => false
      | false =>
        (List.range 49).all (fun i =>
          let d := 2 * i + 3
          Nat.blt q (d * d) || !(Nat.beq (q % d) 0))

private lemma smallPrime_sound (q : ℕ) (hq : q < 10000) (h : smallPrime q = true) : q.Prime := by
  unfold smallPrime at h
  cases hlt : Nat.ble q 1 with
  | true => simp [hlt] at h
  | false =>
    have hlt' : 1 < q := lt_of_ble_eq_false hlt
    cases h2 : Nat.beq q 2 with
    | true =>
      have h2' : q = 2 := Nat.eq_of_beq_eq_true h2
      subst h2'; exact Nat.prime_two
    | false =>
      have h2' : q ≠ 2 := ne_of_beq_eq_false h2
      cases heven : Nat.beq (q % 2) 0 with
      | true => simp [hlt, h2, heven] at h
      | false =>
        have heven' : q % 2 ≠ 0 := ne_of_beq_eq_false heven
        simp only [hlt, h2, heven, List.all_eq_true, Bool.or_eq_true, Nat.blt_eq, not_beq_eq_true] at h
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
    match Nat.ble idx 1 with
    | true => v
    | false =>
      match Nat.beq (idx % 2) 0 with
      | true => l.getAux fuel (idx / 2)
      | false => r.getAux fuel (idx / 2)

private noncomputable def certTree_0 : NTree := (.node 28275593 (.node 3307162089299617 (.node 284157791 (.node 153278743481 (.node 544301567602066809184760312188393012134807128063788905665854763 (.node 291766293875358419401473017584946883942987383373947399685885236921821 .leaf .leaf) (.node 3948521 .leaf .leaf)) (.node 208314131 (.node 5480268851 .leaf .leaf) (.node 34607 .leaf .leaf))) (.node 343023240187 (.node 296596117 (.node 90239 .leaf .leaf) (.node 6884495866035517 .leaf .leaf)) (.node 2260651874988067196629055714031764788715549911 (.node 139584155664162131237924257612427709479830561127608352070979011213637 .leaf .leaf) (.node 421241 .leaf .leaf)))) (.node 19391 (.node 100031563 (.node 190400280509 (.node 4210205954863 .leaf .leaf) (.node 42945061159887147500410847322194896094652547 .leaf .leaf)) (.node 373072544036832637217945649056911808442315553941828997025383779528953 (.node 159052816183 .leaf .leaf) (.node 118476075330790864605462683763912522329468313472655309563647643947507182160811 .leaf .leaf))) (.node 349684851476104118748495143362842592692072881 (.node 630113863 (.node 666072292855894763469085514807475083511911750205361398563037374118107291381 .leaf .leaf) (.node 73529 .leaf .leaf)) (.node 12113243093284462664819097775612276079204890912739580828530003684819 (.node 26967314328144292885246934500415259808871065929416350731521429 .leaf .leaf) .leaf)))) (.node 66086273571770786523474679287242734884559524271 (.node 597371200889896885490314914556933201725053646329674363935788359 (.node 8062345567043382849012711722856393012784807673064007533167016229 (.node 9422813171 (.node 6100379 .leaf .leaf) (.node 12678493 .leaf .leaf)) (.node 1897729 (.node 280009 .leaf .leaf) (.node 15439 .leaf .leaf))) (.node 1351778500652711623 (.node 14522769749739894051422419989442240241800772743513041122863657249621 (.node 133407415729704999689 .leaf .leaf) (.node 7523281394434721947 .leaf .leaf)) (.node 84089 (.node 186303041 .leaf .leaf) (.node 4299881437622076663345756783327350263705167202046789 .leaf .leaf)))) (.node 49800894427 (.node 11800554941104192013911 (.node 752283302567057745399563339 (.node 74846827475331988653149346853517035073403641643861295751285739741455468024563 .leaf .leaf) (.node 294964173493499 .leaf .leaf)) (.node 325219 (.node 102118408827066197626478269355327222870066223305578641687275077102337528942723 .leaf .leaf) (.node 34390732373 .leaf .leaf))) (.node 23887 (.node 88469 (.node 35159944707334703978155089310653699120608386581821260626029 .leaf .leaf) (.node 11423 .leaf .leaf)) (.node 316209263 (.node 52623328449632102040340949305605159242908402937 .leaf .leaf) .leaf)))))
private noncomputable def certTree_1 : NTree := (.node 101873 (.node 2564434925825243 (.node 298890960989 (.node 76722881 (.node 4471739115388187 (.node 6164762113 .leaf .leaf) (.node 1062162377108183585946849050912214581817044806613 .leaf .leaf)) (.node 11749898623373338841428191189704646278019040371117402016578817 (.node 69233 .leaf .leaf) (.node 31806511190827565798821510117670058962930319813655583011693589997289429 .leaf .leaf))) (.node 11168903461 (.node 810659 (.node 6842639026386980530015773730442769542277694279721321670359490134677 .leaf .leaf) (.node 3406729874423859760263929202817293196952934033025904447959 .leaf .leaf)) (.node 210839 (.node 506708884152217284900205200940567 .leaf .leaf) (.node 2055580943038490053595294939961319901504485325929145503406559803733641284839537029827 .leaf .leaf)))) (.node 7779053669 (.node 10007 (.node 993197 (.node 19067829351449 .leaf .leaf) (.node 227483651359003443217941789938756832031114522621 .leaf .leaf)) (.node 176087 (.node 1030281883285735857812645827933547125338868216242071693 .leaf .leaf) (.node 1251128071 .leaf .leaf))) (.node 11549 (.node 40487 (.node 19073807 .leaf .leaf) (.node 57107 .leaf .leaf)) (.node 16229 (.node 19515577 .leaf .leaf) .leaf)))) (.node 119046510958318537867481439381066291006088995373074517 (.node 3918983 (.node 1452527 (.node 380441 (.node 1637298965394655683640373574212429323996812534462480286903783995999163289567 .leaf .leaf) (.node 14809573 .leaf .leaf)) (.node 71071944550913308098964243199960733275097114606728817672369903155387 (.node 13107517 .leaf .leaf) (.node 133327 .leaf .leaf))) (.node 522105239269727611093396760599539525376989602015123755889 (.node 680177 (.node 11381647 .leaf .leaf) (.node 4245568274237555506197560561353860020305697565198068174642131881189385773383741233 .leaf .leaf)) (.node 178744759253 (.node 334511 .leaf .leaf) .leaf))) (.node 1081561939 (.node 320944008198898631832680989141 (.node 1442509 (.node 498588705902544619024494099831298516083365839921 .leaf .leaf) (.node 120386593 .leaf .leaf)) (.node 3487868694578396252816955221147963223196321505197124420249101 (.node 254741 .leaf .leaf) (.node 5398297 .leaf .leaf))) (.node 10595231595727353395432540739948493 (.node 11609422326634702555923483599372368789305481135637 (.node 357509 .leaf .leaf) (.node 1887432445919242527630309511498747254509799381382508930200343965664996842373029 .leaf .leaf)) (.node 45081007289 (.node 10828185414092154950681878084758976634629188678995953613811104932269810578729 .leaf .leaf) .leaf)))))
private noncomputable def certTree_2 : NTree := (.node 8716727 (.node 18149 (.node 144153941 (.node 976255548223069657673227301236496293234904039899965479 (.node 31048499591924563725296703559875576622919484765919103569591 (.node 14196121 .leaf .leaf) (.node 6856246070129583996192354302735520046780498520477989792638345576263 .leaf .leaf)) (.node 355002647518725319535759512023807222520481671886016922264318079189359 (.node 1338571099 .leaf .leaf) (.node 2006595818149344539938883946601645107375801736079844884144930867479755795721724149501 .leaf .leaf))) (.node 27248621 (.node 38100473 (.node 110462261919729125208923310129078167696275440626431220881482664296800319907757 .leaf .leaf) (.node 143599601 .leaf .leaf)) (.node 13421453 (.node 82129 .leaf .leaf) (.node 76852383146818117 .leaf .leaf)))) (.node 109919 (.node 4239647531997248641932079869786901380524254178284193 (.node 94309745454011838181 (.node 259930568655610025655629752063200910360998597495997 .leaf .leaf) (.node 341141 .leaf .leaf)) (.node 38091293 (.node 17788695919 .leaf .leaf) (.node 17547644034873196868677557546024095473714420171153 .leaf .leaf))) (.node 163764495658091 (.node 90917 (.node 2976529757 .leaf .leaf) (.node 14510106822268271792203326067295837078594301970421728130654921010128707 .leaf .leaf)) (.node 13826152808012716961866890661182304498048222030058582008797328319717 (.node 126757282214616767011013142073505834672285784822239511272410051234633 .leaf .leaf) .leaf)))) (.node 140121402115754732106021610994300765578552156334491 (.node 12249121 (.node 5830435109 (.node 45449106661661 (.node 1160377878997245908146391809026368563508558967579228509 .leaf .leaf) (.node 65356229881 .leaf .leaf)) (.node 3528593 (.node 33793375493164710559 .leaf .leaf) (.node 18046147781 .leaf .leaf))) (.node 49969851923 (.node 3741497 (.node 1097712079 .leaf .leaf) (.node 105167 .leaf .leaf)) (.node 228457 (.node 70477879 .leaf .leaf) (.node 80734208812259 .leaf .leaf)))) (.node 463687957 (.node 1474270986481 (.node 223799028539 (.node 13367792872417395805739623589241423229879062498988158615799 .leaf .leaf) (.node 1609931317160207202768007664793041252794966888348771937616634458742347276881 .leaf .leaf)) (.node 6104635109 (.node 15641 .leaf .leaf) (.node 663001 .leaf .leaf))) (.node 8773413301 (.node 258324524238640393420701742844285182509883443869 (.node 1479265232346887 .leaf .leaf) (.node 8451931 .leaf .leaf)) (.node 335823382983473782589 (.node 6289937111 .leaf .leaf) .leaf)))))
private noncomputable def certTree_3 : NTree := (.node 9815076914501107580473780376104325147611649838310187137021 (.node 1517433056465727201372713011821364259612630430840379090711221962743 (.node 28949180716578739993770877100589645770683 (.node 13839038551858866803374003953871259030065395808580736563207820301423 (.node 645463099189 (.node 93023051945891 .leaf .leaf) (.node 264416507 .leaf .leaf)) (.node 74393209683239710850417 (.node 345887 .leaf .leaf) (.node 5090881 .leaf .leaf))) (.node 218038672796809646527331307535399 (.node 61396340136386201523382841554307324467058708752117838575719149773 (.node 32292866882834318194347065027977331631367812637401884629875256993 .leaf .leaf) (.node 22518997 .leaf .leaf)) (.node 4024022398859 (.node 13717183477826075190536686205243717094357179411932981370533968947911 .leaf .leaf) (.node 16640621 .leaf .leaf)))) (.node 35381 (.node 43591 (.node 93146269 (.node 9533639597252114536849636128258186975193325142324907301839 .leaf .leaf) (.node 23777813 .leaf .leaf)) (.node 422864985677951934809516529883317875571820484311131499679024333814451 (.node 615493 .leaf .leaf) (.node 180223999 .leaf .leaf))) (.node 92413 (.node 189949 (.node 553913197 .leaf .leaf) (.node 16845641 .leaf .leaf)) (.node 3202429 (.node 3208501493 .leaf .leaf) .leaf)))) (.node 1176454840936446489519031249908951962634739461510029371048531687 (.node 4431132362423427229142780012157014443841071678066002171729123917 (.node 25867258974429688792497336581 (.node 14359687028616908069669992123165319837763348605103733084895814002903 (.node 1145843 .leaf .leaf) (.node 681007112497645236984909493393337134871966272492909408593097 .leaf .leaf)) (.node 7548150296209 (.node 766674489197795863139020779798947049277865438426153783690358919 .leaf .leaf) (.node 5360223439771293046005994433153144384027760991898076817851547605902949418048926109 .leaf .leaf))) (.node 1812443 (.node 67979903184511051131041029 (.node 666072292855894763469085514807475083511911750205361398563037374118107286421 .leaf .leaf) (.node 1100850031 .leaf .leaf)) (.node 1345984993150144225716819882933132354039161889503614610942251 (.node 61327855583 .leaf .leaf) .leaf))) (.node 1372329695633691936150805469895785040974605851523073207 (.node 3790569929 (.node 145907457800173130075205968270955880874929023930208939470385242295649 (.node 110462261919729125208923310129078167696275440626431220881482664296800319902827 .leaf .leaf) (.node 6494944054916963557428567765036304975429194149376370097074599542491 .leaf .leaf)) (.node 25595027373763 (.node 367089991 .leaf .leaf) (.node 80833 .leaf .leaf))) (.node 1884626683099724157453576344892541 (.node 13975702423427971221362662816136716955415054623565319959333488895377 (.node 3087971 .leaf .leaf) (.node 368928900237820579 .leaf .leaf)) (.node 12743 (.node 6579907 .leaf .leaf) .leaf)))))
private noncomputable def certTree_4 : NTree := (.node 7832132362423327229014780012157010443841071678064155030066464319 (.node 165833 (.node 4340189913955495987841341706262358411483327922027 (.node 43074202244504717941446348148366680920982929406860868339579817 (.node 91551199 (.node 291766293875358419401473017584946883942987383373947399685885236926661 .leaf .leaf) (.node 55511 .leaf .leaf)) (.node 2638579 (.node 13944968903629819984850563544564802341942633458328147063619753598187 .leaf .leaf) (.node 438669683006754141644579665348870259525033 .leaf .leaf))) (.node 268016168250497 (.node 14039877892754923115808563229334499642135949959058966662187589651009 (.node 30805082475015623141141694504539838335537 .leaf .leaf) (.node 39776921 .leaf .leaf)) (.node 356432651 (.node 459658789 .leaf .leaf) (.node 23090204453 .leaf .leaf)))) (.node 55434341567667012711722856393012784043807113673065068002014110589 (.node 447541 (.node 14535851835981303734964782396021578931877339779086031030041905619633 (.node 441526378154944043135238644574194584473084409120700874891414738720319 .leaf .leaf) (.node 114106836835005359299397921910906985520061298248509241485554351337041946780689 .leaf .leaf)) (.node 23558842492666828488085594029529 (.node 3417980772397553041168135856227 .leaf .leaf) (.node 44561102987 .leaf .leaf))) (.node 10083756533906772389 (.node 339863 (.node 255915337 .leaf .leaf) (.node 554765521 .leaf .leaf)) (.node 164767591 (.node 4377223927 .leaf .leaf) .leaf)))) (.node 379429669 (.node 1628317 (.node 12510005774723 (.node 466551203391113250458817612055521121 (.node 600414151331 .leaf .leaf) (.node 27284302571421393838731519619288843179085047632514791 .leaf .leaf)) (.node 176895414467 (.node 159631 .leaf .leaf) (.node 3791898241259413 .leaf .leaf))) (.node 193841 (.node 21345526297 (.node 166326505393622140896047301639708380879763159494338204043077385788169 .leaf .leaf) (.node 19148377127953783264870020866257675531012215349 .leaf .leaf)) (.node 4764211 (.node 63593098358666104237441163525699392850949419037368765600418793076008868879319047 .leaf .leaf) (.node 2430229897 .leaf .leaf)))) (.node 1494524279 (.node 944699809613534742479407517169271744220998804672126842607837832653 (.node 13523 (.node 176213 .leaf .leaf) (.node 21327553316748338463788401112363663 .leaf .leaf)) (.node 14487639956691003536413314604464412341313987807 (.node 356571570373 .leaf .leaf) (.node 27194895681652373381355683 .leaf .leaf))) (.node 521867349403 (.node 1053539 (.node 295281797809903 .leaf .leaf) (.node 104257329072712186594327300624409712803455319578217142908869538634854197618156907 .leaf .leaf)) (.node 26315169679 (.node 82644165431 .leaf .leaf) .leaf)))))
private noncomputable def certTree_5 : NTree := (.node 59661521 (.node 1151089 (.node 9894881719 (.node 14341 (.node 12018571751917 (.node 60010982916201157 .leaf .leaf) (.node 8853114025562685075915385108698634789237890876987009376177099194750469631 .leaf .leaf)) (.node 136261 (.node 794699555958473477513578450059332616135340446617393506088016435691191749 .leaf .leaf) (.node 85640609655166591 .leaf .leaf))) (.node 2361849097 (.node 388541 (.node 411743 .leaf .leaf) (.node 3813087961 .leaf .leaf)) (.node 35576736835577401 (.node 1581240607 .leaf .leaf) (.node 38256142769307114270289202914499625432444997612207601072877879129509207147303197 .leaf .leaf)))) (.node 667276983791611 (.node 2008075857257575200695941505746299430046651149301460005641534017931 (.node 27409344985206050860979425539152063837 (.node 66243747467 .leaf .leaf) (.node 1553971 .leaf .leaf)) (.node 224337894785596428551372355682364966316327230098744964375797 (.node 396674862625104437977 .leaf .leaf) (.node 1019560242897011159267019021986953863029493311441950178542271 .leaf .leaf))) (.node 874241763193 (.node 375163 (.node 337374469223764273079703533348226432180420213286678752313 .leaf .leaf) (.node 60115448721135941855762482340776082063186282932727350273327 .leaf .leaf)) (.node 10593097 (.node 981463649 .leaf .leaf) .leaf)))) (.node 29493726883 (.node 705909686799966934844557 (.node 12726162953064975043697131284359 (.node 14359687028616908069669992123165319837763348605103733084895813998423 (.node 313378889 .leaf .leaf) (.node 60482926765728908317238427151822642833354521761374919624997275148163982042391077 .leaf .leaf)) (.node 2373015949 (.node 110509393 .leaf .leaf) (.node 1793641996163393 .leaf .leaf))) (.node 36283531 (.node 13568681534475263074999851039988972867449809219127059306347477843987 (.node 183810920327 .leaf .leaf) (.node 123551813390119 .leaf .leaf)) (.node 421622455043972677304805445239541076590461653102853985193700944800963 (.node 1071113756964745036577671673583602402606163166191387645182471548260286590749 .leaf .leaf) .leaf))) (.node 253987 (.node 110161 (.node 226864753 (.node 69907205803 .leaf .leaf) (.node 3068137 .leaf .leaf)) (.node 192792436117 (.node 1142335238732595554714486140968406235354552509 .leaf .leaf) (.node 400307 .leaf .leaf))) (.node 23021471173 (.node 17114429 (.node 14504121015377833025625380899922923102416309211986061194735639184339 .leaf .leaf) (.node 72871252804278337930021128331665011821391 .leaf .leaf)) (.node 137786958436787508956641695168163236250755775146569 (.node 9236423857 .leaf .leaf) .leaf)))))
private noncomputable def certTree_6 : NTree := (.node 7832132362423327229014780012157010443841071678064155030066468359 (.node 4082248474868236414790185763293958072631813963421894086013 (.node 18027576099088530609496063667851870391050667 (.node 60017 (.node 1621537 (.node 7039893985178185960571706012802517483186481227367843733345535763235775464601 .leaf .leaf) (.node 1003369 .leaf .leaf)) (.node 8038874773 (.node 11634080449 .leaf .leaf) (.node 6588896505015602686537610569511082391007 .leaf .leaf))) (.node 347472602671075127507265274423453 (.node 361055702259070962605000920438113332358706163581920034478401190882260619 (.node 2396588627 .leaf .leaf) (.node 331314945751 .leaf .leaf)) (.node 5561760237288467350675707334216328777144903906442176110835447 (.node 182716823 .leaf .leaf) (.node 1876763646959994871472814680994740775271 .leaf .leaf)))) (.node 55434341567667012711722856393012784043807113673065068002014114769 (.node 4938644507 (.node 34306572238750665808188131311235246614960244764817 (.node 427151 .leaf .leaf) (.node 8914334479 .leaf .leaf)) (.node 3067637 (.node 5118288024543265938417663180231143913541634777022854779354288933272903509 .leaf .leaf) (.node 1994855846367682862443418226173031347700236241103331329346922224569289565537607480127 .leaf .leaf))) (.node 400429 (.node 5798264429 (.node 72470196123905143305647315330511533265607171 .leaf .leaf) (.node 152747741171 .leaf .leaf)) (.node 16184324177405459 (.node 50203431619724791753705783765434632332939155403186609 .leaf .leaf) .leaf)))) (.node 16482281 (.node 31245964419908127874249414895811295309969 (.node 924084535367517047447011342336781560652907097 (.node 576186547545135868971083779436588058979 (.node 10968943 .leaf .leaf) (.node 7864337119239327325555816250455923700497270027478012601 .leaf .leaf)) (.node 36722253665193310423633075433 (.node 3145524221275713859709460581715821198261318175634043962828117565648956982641 .leaf .leaf) (.node 664660155133541408926613982670808977044315864039947 .leaf .leaf))) (.node 8911313 (.node 3794947093374073007389217342660517211058104193342132007167603 (.node 132913990905194973247588384378643069698102024962254769248119 .leaf .leaf) (.node 4245568274237555506197560561353860020305697565198068174642131881189385773383735903 .leaf .leaf)) (.node 37571 (.node 70409440393 .leaf .leaf) .leaf))) (.node 1298575246068103625731660963116026020051231345883219893 (.node 2101024212769 (.node 714219730176927284565549160867399169373764587 (.node 37999987 .leaf .leaf) (.node 26790672301 .leaf .leaf)) (.node 83147929 (.node 11174950621 .leaf .leaf) (.node 134578747150667 .leaf .leaf))) (.node 314941772220377834395936022700331759813112051223216192186707 (.node 19344096426043091 (.node 5850096849519213963121 .leaf .leaf) (.node 5421381111781033702905019632469305065779797011411409114346989437430484168771628879 .leaf .leaf)) (.node 340973649559 (.node 143701519676180019975059656533360644283884696587033192081 .leaf .leaf) .leaf)))))
private noncomputable def certTree_7 : NTree := (.node 1610087246527385307465312781525731431748989069787111435919 (.node 4883129 (.node 374008961 (.node 11719 (.node 1415386145506774553899897787405369396517744630313 (.node 253308616418304625375210224410766459668981807702054677118562114571243 .leaf .leaf) (.node 16462028685647 .leaf .leaf)) (.node 328398740183988172409246972596661827 (.node 5764095730742551 .leaf .leaf) (.node 2306333873465981466401277569185753171 .leaf .leaf))) (.node 20876293 (.node 13694985977 (.node 1611439 .leaf .leaf) (.node 701559186053418842633658012394047201605230664795949344491181 .leaf .leaf)) (.node 7242720656203871842852641167318717664607259 (.node 2357507 .leaf .leaf) (.node 2159657350611212587127001408455955233 .leaf .leaf)))) (.node 23701482476878364545051197717358844504657637127850417 (.node 14479 (.node 4078709 (.node 84829918484653 .leaf .leaf) (.node 4937026642576554132514394210193152027265175798628740345501 .leaf .leaf)) (.node 669901 (.node 31321 .leaf .leaf) (.node 4208916226430488983359002594981809678122092723434575674622805829813969682417354341 .leaf .leaf))) (.node 111496519 (.node 762401 (.node 52903 .leaf .leaf) (.node 229114968107 .leaf .leaf)) (.node 261659352163650203563407387849338496649222169305301 (.node 164443 .leaf .leaf) .leaf)))) (.node 5740328341314036964913069892465748503359860254356658641 (.node 988700123166199 (.node 6136013517095132727311298111679468181061069046837440379321739 (.node 1664909 (.node 776569 .leaf .leaf) (.node 11564746331 .leaf .leaf)) (.node 2931150054647424433879842615524797 (.node 2354986457 .leaf .leaf) (.node 5360223439771293046005994433153144384027760991898076817851547605902949418048931539 .leaf .leaf))) (.node 31425644629 (.node 733823 (.node 948395244581 .leaf .leaf) (.node 69139508083692461502198364710205477891741 .leaf .leaf)) (.node 5585119 (.node 7188319063374181488482452093 .leaf .leaf) .leaf))) (.node 1121725314146511160844390072789 (.node 3403027475196040667791056598194962619696828629616082843151312648089 (.node 12218480148470484662707436994594992235402654957714666068639 (.node 15307 .leaf .leaf) (.node 28128383 .leaf .leaf)) (.node 19455923 (.node 1142021 .leaf .leaf) (.node 4099645621987 .leaf .leaf))) (.node 5481583 (.node 12810041 (.node 571747943621271379807953909978511295447863055804371989359 .leaf .leaf) (.node 28264523302459450901311189860179149213694895696004778844643 .leaf .leaf)) (.node 132076339 (.node 15146982457421236199511383955511 .leaf .leaf) .leaf)))))
private noncomputable def certTree_8 : NTree := (.node 3795693346647428515751934331313 (.node 1316971091208968688786627207844185879827 (.node 66967524502065139558876401231196873216575501005545455881 (.node 456157540599473 (.node 544301567602066809184760312188393012134807128063788905665859203 (.node 96252901 .leaf .leaf) (.node 205472879 .leaf .leaf)) (.node 219881 (.node 302659246279452833882788368943221394902952134691159 .leaf .leaf) (.node 49124861926127694936610404313 .leaf .leaf))) (.node 2163419281750260933028514624993141654059319955253732691999508315907 (.node 73721075232947 (.node 351210203 .leaf .leaf) (.node 421993057317570346579731665516632112767682184287088806509722086403891226883 .leaf .leaf)) (.node 1435521021142817215424969144704158989510653687518801370249092865378255417 (.node 593146181 .leaf .leaf) (.node 283045922491 .leaf .leaf)))) (.node 41609 (.node 221665072436635366590852554742582461021330845883891 (.node 13025679669509858378306709930115552100950307122243 (.node 212356418273542388124349227638349988011120202567 .leaf .leaf) (.node 3145543673465239505716757071169105302949426697219316930168570141237 .leaf .leaf)) (.node 9865252444097 (.node 718486303 .leaf .leaf) (.node 1476511 .leaf .leaf))) (.node 35715749 (.node 62011 (.node 2289193 .leaf .leaf) (.node 188323 .leaf .leaf)) (.node 4120793 (.node 3920299 .leaf .leaf) .leaf)))) (.node 66791 (.node 72923 (.node 379999 (.node 561695725818558295841 (.node 10588425291780008258695654093301760360793111148359961520815693 .leaf .leaf) (.node 128173 .leaf .leaf)) (.node 47276195971 (.node 411321722956012286563247813705306774251816569302653424578637713312688311 .leaf .leaf) (.node 19697994891607 .leaf .leaf))) (.node 55125378054700393878367763420510724839862759491 (.node 21679010520203 (.node 257743127189790059399287 .leaf .leaf) (.node 23008700178189484565443363297 .leaf .leaf)) (.node 19793858797 (.node 21575237729 .leaf .leaf) (.node 4147830071048303566670471294652525380802115646664051378822504855199497887383477717 .leaf .leaf)))) (.node 711312412644919163014235288156010343408071673063212817631867437 (.node 7194207375799775372945480037313 (.node 3063265886099361578002809435928177179334186577703319737461719 (.node 236017 .leaf .leaf) (.node 31771294141860693181 .leaf .leaf)) (.node 1058583942439 (.node 573473 .leaf .leaf) (.node 5917414588801 .leaf .leaf))) (.node 6397133 (.node 1569252727556791591767924336617027117502323273481117701429311093 (.node 77849015123101 .leaf .leaf) (.node 1528999 .leaf .leaf)) (.node 13730754957646828032119243408378229664136432833099309256731965459623 (.node 91699296345714742148047123510387600750163027001557687186069520987415060853177 .leaf .leaf) .leaf)))))
private noncomputable def certTree_9 : NTree := (.node 125181554474067631189509070379825565783449 (.node 34184049409 (.node 65323905120002142814026848892667663039656874946543 (.node 1376508619 (.node 993367 (.node 1259329 .leaf .leaf) (.node 59551207616452507813668374210893895462438575642225452952277 .leaf .leaf)) (.node 19489 (.node 6272239892467048379550906348648701342568923532654463 .leaf .leaf) (.node 167942521973 .leaf .leaf))) (.node 37271644636142930297148841578542882862770257983251969137457 (.node 16433 (.node 18443 .leaf .leaf) (.node 4911895829 .leaf .leaf)) (.node 342059 (.node 12136956702790172625580032885826229751902301363900362089 .leaf .leaf) (.node 2321932938733 .leaf .leaf)))) (.node 19866240451 (.node 2470457580323 (.node 236992055003844951196059329 (.node 374097411547851839845555182442506144684520744645643238504091830012239 .leaf .leaf) (.node 466405214777404460477169276447095926831878380792596715217458287895621053612187 .leaf .leaf)) (.node 28840340152224082346137696214028312326542623349 (.node 220505093052593 .leaf .leaf) (.node 942573538049570568100907217111011959721 .leaf .leaf))) (.node 12379 (.node 1748790859008703 (.node 19079147 .leaf .leaf) (.node 573999047 .leaf .leaf)) (.node 10589942078096065450965588662078463419409702825761 (.node 5179062202164502282769706564477566727703110299913013718650519996348413008808914891 .leaf .leaf) .leaf)))) (.node 25125194705192577363668280714555812555482704393870719880993949 (.node 658389157 (.node 1080803810987 (.node 82175293 (.node 34549811 .leaf .leaf) (.node 2291180335870818090495062955612295998346949504699227416562995589545964507 .leaf .leaf)) (.node 293071 (.node 3145524221275713859709460581715821198261318175634043962828117565648956987691 .leaf .leaf) (.node 114708253435484174273433609490876517393496842278976876029533991931683730878567 .leaf .leaf))) (.node 2819221 (.node 78350949293 (.node 44909 .leaf .leaf) (.node 874999686721 .leaf .leaf)) (.node 2477131823 (.node 10728127 .leaf .leaf) .leaf))) (.node 11087 (.node 27852213910529563374124307611327644561583891 (.node 13938127407244318879622778415814650227933286941078365769681929802961 (.node 2446781 .leaf .leaf) (.node 772999390713732367234317569994713785287100190939269 .leaf .leaf)) (.node 18854761 (.node 6962441 .leaf .leaf) (.node 6605768190757 .leaf .leaf))) (.node 12687042317464054729922687704095371445445281372822424091526091 (.node 13975702423427971221362662816136716955415054623565319959333488890747 (.node 3258803967807923 .leaf .leaf) (.node 965010341 .leaf .leaf)) (.node 214651 (.node 239543 .leaf .leaf) .leaf)))))
private noncomputable def certTree_10 : NTree := (.node 396227544407 (.node 7200701 (.node 1024420487 (.node 1148753781198761472654450120623918034605361834523644338326191685531 (.node 13480975112109370482106144177387879808484153734669864460368192050327 (.node 4104854679647791 .leaf .leaf) (.node 90337898220027398733830460292843212136379848505817993507802841312841533 .leaf .leaf)) (.node 3336451 (.node 5887833406493518508907333861054731959524557500723114064033398248784336699 .leaf .leaf) (.node 287482271 .leaf .leaf))) (.node 1723182963893 (.node 121447504147 (.node 53117 .leaf .leaf) (.node 36637303910710758035899046635760928295606978204469345135784033847 .leaf .leaf)) (.node 1000179835017203596876273118483603045194107703 (.node 20168957576813 .leaf .leaf) (.node 83455370838767197 .leaf .leaf)))) (.node 139703803 (.node 1728409 (.node 1506008920603604517429201458638991 (.node 374097411547851839845555182442506144684520744645643238504091830007339 .leaf .leaf) (.node 466405214777404460477169276447095926831878380792596715217458287895621053606927 .leaf .leaf)) (.node 25081982147437 (.node 8306169023 .leaf .leaf) (.node 261301951334022226573472160152875077749675693298250386755823325369 .leaf .leaf))) (.node 1874544720716762066715376896148342661831791185211069851703 (.node 374316937 (.node 8803634235610027663 .leaf .leaf) (.node 84551 .leaf .leaf)) (.node 371449164074489 (.node 3620331654246823842101 .leaf .leaf) .leaf)))) (.node 774047 (.node 4109825080717 (.node 18313453 (.node 9863835397211 (.node 189517 .leaf .leaf) (.node 111435408611 .leaf .leaf)) (.node 435706387411 (.node 91468915072791344740220037476740099656861348486043 .leaf .leaf) (.node 57357972818009189 .leaf .leaf))) (.node 13532226673484196301196896958038393451415297847491947284471395560129 (.node 18881380629615790320751224845153256538789 (.node 25642554165521 .leaf .leaf) (.node 4408691981 .leaf .leaf)) (.node 658448479001265558646432658683610310957576641709851 (.node 111187 .leaf .leaf) (.node 4147830071048303566670471294652525380802115646664051378822504855199497887383483217 .leaf .leaf)))) (.node 765784696253678142934532583021151 (.node 1023016171 (.node 830008059347666536279 (.node 17921 .leaf .leaf) (.node 881171 .leaf .leaf)) (.node 13675420147166364511137674737904015873154503864242432818235587754501 (.node 9132025013 .leaf .leaf) (.node 66914038651 .leaf .leaf))) (.node 12941 (.node 34511 (.node 1619843403752219 .leaf .leaf) (.node 25829101139 .leaf .leaf)) (.node 10663111 (.node 526602809 .leaf .leaf) .leaf)))))
private noncomputable def certTree_11 : NTree := (.node 56124139 (.node 2880509 (.node 2851850113048367731330763402094799105035406107577865413429453621717 (.node 141179 (.node 53885724624724762304678580328079 (.node 225004811206958856853850644178290866697883919449791649846529569 .leaf .leaf) (.node 13749658367 .leaf .leaf)) (.node 3247709961931512816885804587 (.node 1823040781368738157416148964436109021414470984540300702965909703475593877237 .leaf .leaf) (.node 6855133172431 .leaf .leaf))) (.node 15869811343693571870087383692924873950052861790006991597165846161 (.node 119972431 (.node 22381 .leaf .leaf) (.node 37873930579 .leaf .leaf)) (.node 8722711424629189477159 (.node 634971179 .leaf .leaf) (.node 32432437264939 .leaf .leaf)))) (.node 23869 (.node 189558084883 (.node 4019396940595783108621670339545567265965407565828701520476170423521 (.node 74846827475331988653149346853517035073403641643861295751285739741455468019653 .leaf .leaf) (.node 112264188977 .leaf .leaf)) (.node 1271336527 (.node 253151014789 .leaf .leaf) (.node 2005811210666860027424051315708056356596582021785369265898326228075179853 .leaf .leaf))) (.node 20743 (.node 5540456456492284551334797059117240613298514016919 (.node 1096748130083 .leaf .leaf) (.node 948041 .leaf .leaf)) (.node 65933711 (.node 189997 .leaf .leaf) .leaf)))) (.node 303657619 (.node 24944498011 (.node 4333701762678572000028332156439900661027348943 (.node 267260944451 (.node 441526378154944043135238644574194584473084409120700874891414738715429 .leaf .leaf) (.node 114106836835005359299397921910906985520061298248509241485554351337041946775439 .leaf .leaf)) (.node 258985130297 (.node 610733 .leaf .leaf) (.node 1644367 .leaf .leaf))) (.node 149809288693 (.node 576652589517355887662352602338079996525690097927284809 (.node 39918360562001 .leaf .leaf) (.node 22096916521 .leaf .leaf)) (.node 33073 (.node 1804782627730190153 .leaf .leaf) .leaf))) (.node 4649544227 (.node 213319024605233 (.node 72000155390862106686121962603048007345969 (.node 171807076271 .leaf .leaf) (.node 392904079 .leaf .leaf)) (.node 1435521021142817215424969144704158989510653687518801370249092865378250687 (.node 5154842868677507506616542833626955311090142622442576441981254884119609299 .leaf .leaf) (.node 468522613973 .leaf .leaf))) (.node 1733006513314051410876321175786227911007379946681 (.node 120899 (.node 592890457 .leaf .leaf) (.node 235877 .leaf .leaf)) (.node 305446081 (.node 62790420452239 .leaf .leaf) .leaf)))))
private noncomputable def certTree_12 : NTree := (.node 164233 (.node 42104887603 (.node 47591 (.node 1287343 (.node 140825567 (.node 665319320797 .leaf .leaf) (.node 150220800149704179888895680716865458446377979 .leaf .leaf)) (.node 1047903317221902025377403097073534894593 (.node 12100894486441 .leaf .leaf) (.node 9678403740470393005575585574060960063569851148426776491318624847 .leaf .leaf))) (.node 2163419281750260933028514624993141713507939100037953176974363038959 (.node 144828463127501 (.node 1871321150250827561645935892372664439790571491075579217659 .leaf .leaf) (.node 59833 .leaf .leaf)) (.node 90687837725130833233177813508797758337792683169486195097003899510391 (.node 14005470425055385684222309953679792690687669973811931846480117 .leaf .leaf) (.node 2055580943038490053595294939961319901504485325929145503406559803733641284839537024347 .leaf .leaf)))) (.node 27479 (.node 5120681 (.node 131927 (.node 360806554469 .leaf .leaf) (.node 3483209 .leaf .leaf)) (.node 373072544036832637217945649056911808442315553941828997025383779533633 (.node 853420330023083451263999114764668097655222269359720607812701 .leaf .leaf) (.node 39971 .leaf .leaf))) (.node 1808920609 (.node 4994460715986626117883293551595907788245196760618304831772985913 (.node 5003008567435382849012711135856393012784807673064916271450080703 .leaf .leaf) (.node 302725814658226043662929744045202601320027283768167 .leaf .leaf)) (.node 611574701930147638363377879001147219163740417 (.node 475072194247573940327771983994777185403 .leaf .leaf) .leaf)))) (.node 671323 (.node 13546431134140378750224587687305366893547250189876149923002863151 (.node 460455918132210705642156251121356591878120823 (.node 13513504835466456086994849576840153927749454571281113293312335017089 (.node 5411797537 .leaf .leaf) (.node 109688894539417262299397589851651584859752534646629676398585654367210936271761 .leaf .leaf)) (.node 810131175361612581430950413927461634081691126232091801216388104044896628043 (.node 131477 .leaf .leaf) (.node 26479 .leaf .leaf))) (.node 18313 (.node 85903839302605534693080939613513074731413438407485209629179 (.node 869017 .leaf .leaf) (.node 318854706603061640814433504704889614232859011421164927174405069599128238074453 .leaf .leaf)) (.node 56921 (.node 44159 .leaf .leaf) (.node 4878244853 .leaf .leaf)))) (.node 18933976633096432848989010911329535721261882714017577909761554747 (.node 163859 (.node 3619594189 (.node 1467829837 .leaf .leaf) (.node 93050192228765962687312898890998370961359693 .leaf .leaf)) (.node 25117 (.node 51059204413533098813239134677663611435033111652789320843637538551168764473907 .leaf .leaf) (.node 30443432498743706941458769033712576352053205686285378957011637 .leaf .leaf))) (.node 13388483694271240934727842683068131475832909561957774964803089379 (.node 10468561 (.node 15228364884574370663382744853404984021156364806592944065408575375177 .leaf .leaf) (.node 928099 .leaf .leaf)) (.node 82796871362615351579658021024458608973977371846471331743556909267 (.node 2706761706196469 .leaf .leaf) .leaf)))))
private noncomputable def certTree_13 : NTree := (.node 139607129413 (.node 441243029 (.node 94678487 (.node 827588219 (.node 482243 (.node 56023000277 .leaf .leaf) (.node 27584651 .leaf .leaf)) (.node 4456433 (.node 308249 .leaf .leaf) (.node 1539443930461 .leaf .leaf))) (.node 123455849574224526797 (.node 216628828189 (.node 4323301751 .leaf .leaf) (.node 369015772843301866383625920287439794359476506596808469368719930940473 .leaf .leaf)) (.node 4658497 (.node 1087222427375993674008514262153496419752351363658326171193495466454305437611 .leaf .leaf) (.node 4400600928853 .leaf .leaf)))) (.node 84631554149796892614355276664948511555126467698397833868951 (.node 2008075857257575200695941505746299430046651149301460005641534022231 (.node 94621282958754749482093933564922229253402929465738695980446460573 (.node 41132292781 .leaf .leaf) (.node 744137338537 .leaf .leaf)) (.node 104149 (.node 2738243 .leaf .leaf) (.node 38959 .leaf .leaf))) (.node 23713561987782738453269117857653644005662392143 (.node 35438539 (.node 159246171743 .leaf .leaf) (.node 17604022793330560675549134375194924312834492706869602525960804404411310649 .leaf .leaf)) (.node 325883759512748254166949966737578350007372220393975878726494162841271 (.node 172635406738816742758990218815918890923437009997100457288350666544947100293630669 .leaf .leaf) .leaf)))) (.node 292093 (.node 2255403262704375670543890284031097090339 (.node 2375581912859479898700727928256083042747329199146178757512096291591 (.node 11673514935647 (.node 57301392429163411181 .leaf .leaf) (.node 2478547 .leaf .leaf)) (.node 1747257013 (.node 9615501193327 .leaf .leaf) (.node 157840495662378587 .leaf .leaf))) (.node 4799179572108120370963359438894501045773968995499761989061238475191 (.node 642711876977 (.node 862538233035552243896564891098231110413281758199 .leaf .leaf) (.node 848659843427216061000498484365593456766530169052594155710291533721494971573062857 .leaf .leaf)) (.node 11850477971711 (.node 38821 .leaf .leaf) .leaf))) (.node 8801917 (.node 8659037 (.node 60995332465332405811134199248938393608882357649 (.node 140509442358837960396579017141182965370163882808513874646410243861697 .leaf .leaf) (.node 199002880012361450547699856097703256980414633627673 .leaf .leaf)) (.node 6410940248928079365103672905660947336017811181375662095602543141459996593 (.node 1059738365152629650865711017441256875808728069120968136077328823493671313 .leaf .leaf) (.node 584641368372506047469872060118704046916053638548191323729884456426290257 .leaf .leaf))) (.node 89973787094709680411 (.node 23827 (.node 865247 .leaf .leaf) (.node 1396207054227258971421359036401080718850224674867595391152210284241903 .leaf .leaf)) (.node 66574148137910049023887894340998648680666384771202781329602960282106619 (.node 13508112988526448523197814743672932558934577628198054092754384336867 .leaf .leaf) .leaf)))))
private noncomputable def certTree_14 : NTree := (.node 20897 (.node 1619086561322773022367305619652233577736446610794384973684581 (.node 164330291 (.node 4161769 (.node 126218797 (.node 1797032438731 .leaf .leaf) (.node 447571506571883484838346484914769869565511 .leaf .leaf)) (.node 14952307078091 (.node 20435155228869471480087955564171424449098421389179269846240157 .leaf .leaf) (.node 1440023970757683998417898315301003838629948031608217 .leaf .leaf))) (.node 1341779206901145490697358296829047848249726629513282240507323 (.node 559051 (.node 1021796515812050385933850620527741776908818141182602439 .leaf .leaf) (.node 800572906982054781814972428553892882251 .leaf .leaf)) (.node 90687837725130833233177813508797758337792683169486195097003899515131 (.node 2923469177 .leaf .leaf) (.node 19981811409654325696304640559843616890461386837245041805381 .leaf .leaf)))) (.node 1588859 (.node 1029860348930071846989762545909224976422558290199805782538383 (.node 36577927 (.node 238347866893 .leaf .leaf) (.node 1449421444549348532541108941 .leaf .leaf)) (.node 34087649 (.node 51673 .leaf .leaf) (.node 40809917 .leaf .leaf))) (.node 7928939 (.node 87669758166841 (.node 229194941 .leaf .leaf) (.node 333190718665280078721327797627344496471433474777452068317529792127 .leaf .leaf)) (.node 264301 (.node 136781521 .leaf .leaf) .leaf)))) (.node 301395250418491955180333 (.node 13546431134140378750224587687305366893547250189876149923002867311 (.node 6598838646831888607502022022933564007631469997628274326422489687 (.node 1061902440213095213791801360191847777073198001486457 (.node 6318111313 .leaf .leaf) (.node 10607 .leaf .leaf)) (.node 358828380962582495115840080391527188612796354533 (.node 6021517 .leaf .leaf) (.node 114708253435484174273433609490876517393496842278976876029533991931683730873147 .leaf .leaf))) (.node 1083895937 (.node 13568681534475263074999851039988972867449809219127059306347477839407 (.node 49919 .leaf .leaf) (.node 515777 .leaf .leaf)) (.node 2771959 (.node 63593098358666104237441163525699392850949419037368765600418793076008868879324197 .leaf .leaf) .leaf))) (.node 27183913 (.node 12780503671507591264442537 (.node 406171 (.node 70059497 .leaf .leaf) (.node 17417 .leaf .leaf)) (.node 3305011 (.node 81931 .leaf .leaf) (.node 79420140464401943351997165128305350108839977313121617682814789650180394661447 .leaf .leaf))) (.node 3805259 (.node 184232073279998657733880011005221 (.node 14504121015377833025625380899922923102416309211986061194735639179339 .leaf .leaf) (.node 42727622291 .leaf .leaf)) (.node 563512591 (.node 346004999 .leaf .leaf) .leaf)))))
private noncomputable def certTree_15 : NTree := (.node 118170769 (.node 81401 (.node 217233125490737937189310076935913521131886057610923247 (.node 2221602359191 (.node 366881 (.node 12149 .leaf .leaf) (.node 17609 .leaf .leaf)) (.node 14207812916802314100311188791914202414332731350189966874818873417613 (.node 26737 .leaf .leaf) (.node 40947743940180540439130733069955244308048833725107804967273478150953 .leaf .leaf))) (.node 422118644471 (.node 23487329 (.node 92936725363 .leaf .leaf) (.node 22323188267 .leaf .leaf)) (.node 18393067858631714003885997333569069952248609153433456085099504270961817124913 (.node 13717183477826075190536686205243717094357179411932981370533968953051 .leaf .leaf) (.node 34284951183438131206112111073349118442954800809 .leaf .leaf)))) (.node 162529 (.node 117098326669 (.node 248148656341 (.node 16808699497 .leaf .leaf) (.node 52745236204079 .leaf .leaf)) (.node 8475547 (.node 201557 .leaf .leaf) (.node 142889069 .leaf .leaf))) (.node 16829470402607736477751142454232274968773640991872836139 (.node 1289129 (.node 7314169680643103 .leaf .leaf) (.node 68412011152335491723593146147544499795852644559083713869 .leaf .leaf)) (.node 16578736553088876897777492087044839911079856096367859703 (.node 33001662176185935257832421575676895096149 .leaf .leaf) .leaf)))) (.node 53819 (.node 2070543260689743303827974821598898754272533331931207389123 (.node 11509140277 (.node 22067 (.node 1269041 .leaf .leaf) (.node 47308449722120445337835261707 .leaf .leaf)) (.node 4240180638285814095152061194457792359023829239 (.node 61031 .leaf .leaf) (.node 1816163287 .leaf .leaf))) (.node 6819793797851995096358136905146309 (.node 2794921 (.node 31509530709503101391822461322669515534151827 .leaf .leaf) (.node 1275715595807015519572416054194611924691438564494635491646553141 .leaf .leaf)) (.node 18773 (.node 8991082814267236420428139024136990308361667862878409937 .leaf .leaf) .leaf))) (.node 43074202244504717941446348148366680920982929406860868339575587 (.node 3403027475196040667791056598194962619696828629616082843151312652419 (.node 145907457800173130075205968270955880874929023930208939470385242300179 (.node 156253 .leaf .leaf) (.node 6494944054916963557428567765036304975429194149376370097074599547781 .leaf .leaf)) (.node 1138986227 (.node 43899726723913 .leaf .leaf) (.node 64581783191004721952288624357908315529251665004832708011105295502761777108935481 .leaf .leaf))) (.node 50812235203 (.node 355002647518725319535759512023807222520481671886016922264318079184719 (.node 66863 .leaf .leaf) (.node 2006595818149344539938883946601645107375801736079844884144930867479755795721724144111 .leaf .leaf)) (.node 837753406581387506629974724040519321398028407 (.node 13508112988526448523197814743672932558934577628198054092754384342077 .leaf .leaf) .leaf)))))
private noncomputable def certTree_16 : NTree := (.node 735165419 (.node 3447568301594158871169181172366978743 (.node 152198919322875317179264548252720166401307956830785127 (.node 28509846287467 (.node 695743140504467591 (.node 320843 .leaf .leaf) (.node 415937 .leaf .leaf)) (.node 2252292384373 (.node 69091961985957298352532458795211406154221 .leaf .leaf) (.node 4683037 .leaf .leaf))) (.node 7178790370633537 (.node 215857 (.node 25086443 .leaf .leaf) (.node 210996528658785173289865832758316056383841092143544403254861043201945613441 .leaf .leaf)) (.node 9981498801876263422511667801173274969893244215420892069647599 (.node 5154842868677507506616542833626955311090142622442576441981254884119614409 .leaf .leaf) (.node 842483 .leaf .leaf)))) (.node 33993097 (.node 3601136269 (.node 380800561019 (.node 538733516656565874105889920737901847 .leaf .leaf) (.node 2448327688197164184974647376800067409102196245941041116823 .leaf .leaf)) (.node 10901888111 (.node 119747717 .leaf .leaf) (.node 1994855846367682862443418226173031347700236241103331329346922224569289565537607474687 .leaf .leaf))) (.node 4799179572108120370963359438894501045773968995499761989061238479571 (.node 5188700554412862439086016370156310226051654902946954195951085198093 (.node 95383 .leaf .leaf) (.node 31387 .leaf .leaf)) (.node 39623 (.node 83546873043250112853058390539520987403280726962928236324232780764302354083581 .leaf .leaf) .leaf)))) (.node 1517433056465727201372713011821364259612630430840379090711221966833 (.node 2851850113048367731330763402094799105035406107577865413429453625867 (.node 7423751 (.node 56536879027 (.node 477523112615707 .leaf .leaf) (.node 912851497 .leaf .leaf)) (.node 22772749 (.node 522979159 .leaf .leaf) (.node 916501 .leaf .leaf))) (.node 5512537805470039387836776342051072483986275949 (.node 30103 (.node 1867703820215869995647 .leaf .leaf) (.node 30093125577738887789 .leaf .leaf)) (.node 2522671 (.node 1490424329 .leaf .leaf) (.node 2603622201547806816323188103404451434301375948158069802335922862169559417 .leaf .leaf)))) (.node 24577118912128097012101830494834496489079060466929 (.node 37469830082290496734091041861 (.node 25565595754438890419658760512577 (.node 22619 .leaf .leaf) (.node 1008235565861122994262367511626103447915044495062674465461939248838566086181349177 .leaf .leaf)) (.node 16039150643 (.node 17837 .leaf .leaf) (.node 3989324955269 .leaf .leaf))) (.node 228469 (.node 2836688449949 (.node 365480757229784895921185876481719616507752755358230657569805808999257 .leaf .leaf) (.node 254833 .leaf .leaf)) (.node 898134979981 (.node 7644861558590853350339718630783202992983518871984441179066631 .leaf .leaf) .leaf)))))
private noncomputable def certTree_17 : NTree := (.node 76042345359833 (.node 1619086561322773022367305619652233577736446610794384973688661 (.node 744874640687145766805202411243502207 (.node 4024879 (.node 13480975112109370482106144177387879808484153734669864460368192054777 (.node 73977145357 .leaf .leaf) (.node 67518375982372457838626274615525958574193396419756749379 .leaf .leaf)) (.node 14207812916802314100311188791914202414332731350189966874818873412963 (.node 509959 .leaf .leaf) (.node 15839642573032127767813112038599689363539299267200480339823407818650135641 .leaf .leaf))) (.node 8306922480415464012031960749131992357154027 (.node 361055702259070962605000920438113332358706163581920034478401190882265169 (.node 7047918197178589945916246942356052628546025108112961320470274838717311 .leaf .leaf) (.node 369015772843301866383625920287439794359476506596808469368719930935163 .leaf .leaf)) (.node 171029 (.node 16884796566635099796779657682429031420594581241 .leaf .leaf) (.node 46687 .leaf .leaf)))) (.node 132363750690282340048851652703979472072217795480294212171035173 (.node 105691 (.node 6320087939467 (.node 10480257745747127359840785894290871458217653141287605321690721 .leaf .leaf) (.node 1702652985983295217207669133917535838284004277890666349979 .leaf .leaf)) (.node 28182283714755408694108625042843418337 (.node 5118288024543265938417663180231143913541634777022854779354288933272908579 .leaf .leaf) (.node 6439995041 .leaf .leaf))) (.node 23099 (.node 96589 (.node 84421 .leaf .leaf) (.node 43966231 .leaf .leaf)) (.node 2763701327 (.node 74849448413 .leaf .leaf) .leaf)))) (.node 214283719724973368161466590885919323810960191671534130599 (.node 54865763 (.node 540401905493 (.node 2282647 (.node 259159 .leaf .leaf) (.node 351220957 .leaf .leaf)) (.node 13723 (.node 356833302350064443728725216563198478204881869427714823468474817 .leaf .leaf) (.node 849731801 .leaf .leaf))) (.node 13532226673484196301196896958038393451415297847491947284471395564499 (.node 254386199 (.node 196841459197 .leaf .leaf) (.node 2781169 .leaf .leaf)) (.node 421622455043972677304805445239541076590461653102853985193700944796193 (.node 644649493 .leaf .leaf) .leaf))) (.node 40097191995235068136178209877231683120507360377722635915267108669787 (.node 159273825759304416847511337629825839547 (.node 218004931 (.node 428181248828304134559439219590201716162582209485588024721045271974181 .leaf .leaf) (.node 1606679839 .leaf .leaf)) (.node 6410940248928079365103672905660947336017811181375662095602543141459991873 (.node 174061 .leaf .leaf) (.node 2536777339 .leaf .leaf))) (.node 324023401462149885158712392560061648916446613263702479 (.node 78117927914219161994346339497037927986140405251110607600461 (.node 764611 .leaf .leaf) (.node 53457631895669 .leaf .leaf)) (.node 75209 (.node 119771 .leaf .leaf) .leaf)))))
private noncomputable def certTree_18 : NTree := (.node 209201449 (.node 36299 (.node 288307883 (.node 7761849872964604544962500815026473206792985368403002285987781659 (.node 112457665521950769813024660293869338528214373822158993129058603 (.node 312314663 .leaf .leaf) (.node 370237287786997535794387132347718082526146920105811448802470661118203 .leaf .leaf)) (.node 20021 (.node 7359114437453350547354114314725942098308191966669823 .leaf .leaf) (.node 17939 .leaf .leaf))) (.node 33138133921 (.node 196516997 (.node 610578301 .leaf .leaf) (.node 539647300559 .leaf .leaf)) (.node 12025621889 (.node 82601 .leaf .leaf) (.node 122010776080069 .leaf .leaf)))) (.node 28359103 (.node 201012262345567143382849812760746856393784113673066028015181736051 (.node 91669072581299506711933 (.node 4022552812342492901565109488629097946647373698470223966040040980867 .leaf .leaf) (.node 35884522214384676598567029678292998661799467542105878160383541767 .leaf .leaf)) (.node 7113335791 (.node 11933 .leaf .leaf) (.node 841093673879542072309452687413965689628747010682639719 .leaf .leaf))) (.node 273058504661071225188428617 (.node 2228077 (.node 41671416599 .leaf .leaf) (.node 863604714259346356277036097099558014539747954042635398952102645899220300009502327 .leaf .leaf)) (.node 278030811433 (.node 1262436432381389 .leaf .leaf) .leaf)))) (.node 1522187663566802000497705091084701474666635155153975014777927 (.node 1469894521 (.node 48658732937 (.node 986383539721 (.node 445892671642494215184658059088881220134277765295265298390371517106561 .leaf .leaf) (.node 159629 .leaf .leaf)) (.node 173651833 (.node 16700375945534972706214868381 .leaf .leaf) (.node 1078589 .leaf .leaf))) (.node 9844579060903390800539073113571102872519384726357804503 (.node 1421768861 (.node 320531927069 .leaf .leaf) (.node 268707343 .leaf .leaf)) (.node 20459238179 (.node 281911517 .leaf .leaf) (.node 373055771051516397405068647912494596185298841572236065722704627 .leaf .leaf)))) (.node 727566302099572109 (.node 11043464997379825777616765979141877014972598668235196453354673409 (.node 447598057079 (.node 428181248828304134559439219590201716162582209485588024721045271969261 .leaf .leaf) (.node 88117 .leaf .leaf)) (.node 12209270219 (.node 26141 .leaf .leaf) (.node 26520041 .leaf .leaf))) (.node 314941772220377834395936022700331759813112051223216192182287 (.node 2137322214932350147987912946472390934038164298481282309346721713287 (.node 3979013 .leaf .leaf) (.node 12914550569 .leaf .leaf)) (.node 305851642813501108735256729664350101549872411600865099460699222837119 (.node 490615094659 .leaf .leaf) .leaf)))))
private noncomputable def certTree_19 : NTree := (.node 3166549 (.node 720127 (.node 5253878364620911217509459819280396002108200691483 (.node 70589 (.node 79011326429215193995129883179 (.node 501429956749223368135447313064782729335795566488100617 .leaf .leaf) (.node 6874829183 .leaf .leaf)) (.node 95520881233279788731935429 (.node 85088203 .leaf .leaf) (.node 620401 .leaf .leaf))) (.node 1361592425854254479579597781676991404222354733 (.node 1333027 (.node 7047918197178589945916246942356052628546025108112961320470274838722251 .leaf .leaf) (.node 4188533443 .leaf .leaf)) (.node 524637233 (.node 317485589 .leaf .leaf) (.node 532499873 .leaf .leaf)))) (.node 3608863 (.node 53569 (.node 233051965039 (.node 205623152404758210585575128718453393058801213307311252063971812476526011043 .leaf .leaf) (.node 118923929 .leaf .leaf)) (.node 2320237973 (.node 456695807 .leaf .leaf) (.node 264247211 .leaf .leaf))) (.node 1108957 (.node 3136272287 (.node 49852187731 .leaf .leaf) (.node 33691283 .leaf .leaf)) (.node 6593371 (.node 56993 .leaf .leaf) .leaf)))) (.node 69379 (.node 4482250231 (.node 29483435765810056541122665781820845289 (.node 20233 (.node 9552094501586911 .leaf .leaf) (.node 38456790354070675430508748029564656087999055487890120984855409159397 .leaf .leaf)) (.node 32373141287 (.node 106922612423204169486798015297484417584632671014291868339247485984345918331801 .leaf .leaf) (.node 274061 .leaf .leaf))) (.node 1783443913 (.node 52990170747937742495063925781562584127 (.node 9655237 .leaf .leaf) (.node 744174620957 .leaf .leaf)) (.node 12113243093284462664819097775612276079204890912739580828530003680039 (.node 33239697725987 .leaf .leaf) .leaf))) (.node 40097191995235068136178209877231683120507360377722635915267108674007 (.node 3573422417 (.node 2019077594123 (.node 160567361 .leaf .leaf) (.node 52583 .leaf .leaf)) (.node 229536460048419765817871625312465460427031289977422668731866463923609 (.node 386153881 .leaf .leaf) (.node 484999 .leaf .leaf))) (.node 131373556825515571567773899849769248029 (.node 60449 (.node 24703769 .leaf .leaf) (.node 19231 .leaf .leaf)) (.node 1524452638337 (.node 184237397 .leaf .leaf) .leaf)))))
private noncomputable def certTree_20 : NTree := (.node 13121 (.node 259888801 (.node 66967524502065139558876401231196873216575501005545460011 (.node 647609 (.node 327407 (.node 221093 .leaf .leaf) (.node 2040473339 .leaf .leaf)) (.node 69810435719977 (.node 7756387 .leaf .leaf) (.node 6373016348065604102917430410404453455848041031544777 .leaf .leaf))) (.node 2234383295206003607606083848005806115743967508095052029429029 (.node 1479208103 (.node 935660575125413780822967946186332219895285745537789608829 .leaf .leaf) (.node 20763552763 .leaf .leaf)) (.node 5963149333 (.node 118591967563 .leaf .leaf) (.node 184306011943847 .leaf .leaf)))) (.node 15877 (.node 179016401 (.node 65963 (.node 13331 .leaf .leaf) (.node 435401 .leaf .leaf)) (.node 524731831382243089729879295938318217939638721968756057 (.node 879166508060830834424717662321735079643599 .leaf .leaf) (.node 21211085021813 .leaf .leaf))) (.node 13563610311186800616923512818580759048725779065251361078736521784119 (.node 99481439 (.node 2575546918520569109 .leaf .leaf) (.node 1250384976403841 .leaf .leaf)) (.node 1251241377799474982233491229 (.node 1753049518838227 .leaf .leaf) .leaf)))) (.node 1522187663566802000497705091084701474666635155153975014773827 (.node 17235540841 (.node 78938538986721404736861132551842399913 (.node 17518010050692458347782064067187669105555208553 (.node 22637533553 .leaf .leaf) (.node 764885285850722665234721454907864073862015330540810352829718142037407 .leaf .leaf)) (.node 3982134568091 (.node 32869 .leaf .leaf) (.node 5054086987624442105961138962384793694746525721966936654695624887259468832696504949 .leaf .leaf))) (.node 236377 (.node 36666200824703923019 (.node 36209 .leaf .leaf) (.node 4952692378676559103380041215833261133673416863664913598213254159 .leaf .leaf)) (.node 96362872861 (.node 22079 .leaf .leaf) (.node 93812401 .leaf .leaf)))) (.node 8287777971541607772034342295265214896183798152933 (.node 81929 (.node 61909 (.node 46520233 .leaf .leaf) (.node 431243128064651403737801470491993265861 .leaf .leaf)) (.node 13675420147166364511137674737904015873154503864242432818235587749791 (.node 14976005955667 .leaf .leaf) (.node 417189155870246836239221054116526971379747357 .leaf .leaf))) (.node 17033694267520662766829316390671922997242887483406838377612073 (.node 18029009 (.node 6415769709042021931334584045721129051699080001 .leaf .leaf) (.node 5421381111781033702905019632469305065779797011411409114346989437430484168771623509 .leaf .leaf)) (.node 616564425578971 (.node 7603263219653 .leaf .leaf) .leaf)))))
private noncomputable def certTree_21 : NTree := (.node 26735993 (.node 20719603 (.node 5621180947 (.node 1118947 (.node 546924747099367421174675641645299249847377099605138905520622279173663 (.node 253308616418304625375210224410766459668981807702054677118562114566383 .leaf .leaf) (.node 551693 .leaf .leaf)) (.node 919556268413 (.node 1823040781368738157416148964436109021414470984540300702965909703475593872207 .leaf .leaf) (.node 13487 .leaf .leaf))) (.node 318185179315011667 (.node 2992037 (.node 17293207 .leaf .leaf) (.node 1083520165167842824157734049044964664869390288097168113 .leaf .leaf)) (.node 18393067858631714003885997333569069952248609153433456085099504270961817120163 (.node 3592177613 .leaf .leaf) (.node 17798918251 .leaf .leaf)))) (.node 2568484192710072613485744360089484417454521022713136081 (.node 2302290373783219 (.node 1290838845548979990337476395219553766767446262936254909 (.node 24710227907 .leaf .leaf) (.node 197641 .leaf .leaf)) (.node 422864985677951934809516529883317875571820484311131499679024333809751 (.node 59271989474684895555488386867518970882850624861140101224642979475135427110171 .leaf .leaf) (.node 4208916226430488983359002594981809678122092723434575674622805829813969682417348891 .leaf .leaf))) (.node 1635064830647 (.node 256801 (.node 885174880759962225887300584254089448058797033718714289724656250117453285833 .leaf .leaf) (.node 4401005698332640168887283593798731078906508491723824887721450696164771001 .leaf .leaf)) (.node 5741516704037 (.node 13223589151 .leaf .leaf) .leaf)))) (.node 25125194705192577363668280714555812555482704393870719880998059 (.node 171281926405143977070683310481 (.node 9007196699214885916444038043911435657200461081 (.node 272407 (.node 3399534187873 .leaf .leaf) (.node 76873 .leaf .leaf)) (.node 71071944550913308098964243199960733275097114606728817672369903160057 (.node 1105093931 .leaf .leaf) (.node 78920247831189293 .leaf .leaf))) (.node 116179866263 (.node 3089960947 (.node 3686060824938257452549422611530902181253340847 .leaf .leaf) (.node 158085802176592728677100778736013412980914462985107520934907 .leaf .leaf)) (.node 3937035871 (.node 83546873043250112853058390539520987403280726962928236324232780764302354078421 .leaf .leaf) .leaf))) (.node 104233 (.node 5067407 (.node 4047750769 (.node 19713832036447 .leaf .leaf) (.node 404429119 .leaf .leaf)) (.node 10410791550319 (.node 4535749712394630925607296251321443097737066320725695430460969 .leaf .leaf) (.node 25540143026731 .leaf .leaf))) (.node 98130371 (.node 342288581 (.node 4065010657 .leaf .leaf) (.node 184717985871027702473256980977697516139141088792749134645023 .leaf .leaf)) (.node 3072373599223487874715196518859703841919352274218195563 (.node 150738437346241 .leaf .leaf) .leaf)))))
private noncomputable def certTree_22 : NTree := (.node 485160166873 (.node 20046371944817 (.node 4431132362423427229142780012157014443841071678064691693431686079 (.node 434867 (.node 6486149 (.node 16141 .leaf .leaf) (.node 20745157283 .leaf .leaf)) (.node 48233248639 (.node 1291641764860829353 .leaf .leaf) (.node 1682270993875799063572311116005845605876107513561 .leaf .leaf))) (.node 18445320093407431273405410468319527672251651 (.node 433759 (.node 3803385748986436511313866317576008742916251 .leaf .leaf) (.node 274615524219897018031034192111789 .leaf .leaf)) (.node 5272548704949467048440570552837079680733368903307182953072003757 (.node 365433647 .leaf .leaf) (.node 6225212444826914187183281479909657516764611983614359 .leaf .leaf)))) (.node 666089 (.node 1217329017647839062635653127552275385842267482505680594017 (.node 94621282958754749482093933564922229253402929465738695980446456073 (.node 15377437 .leaf .leaf) (.node 137692524797995879 .leaf .leaf)) (.node 15503029 (.node 13093 .leaf .leaf) (.node 1457497 .leaf .leaf))) (.node 718349 (.node 243527106019 (.node 5003008567435382849012711135856393012784807673064916271450085673 .leaf .leaf) (.node 94306520572091 .leaf .leaf)) (.node 13826152808012716961866890661182304498048222030058582008797328324507 (.node 126757282214616767011013142073505834672285784822239511272410051239803 .leaf .leaf) .leaf)))) (.node 9135075107579539 (.node 100277082938340208381261290156972143708248206305989709993359 (.node 565895900002879922928066158409719126815812229428954127 (.node 501844253408835167198393862004251233392004454617 (.node 43875773 .leaf .leaf) (.node 60482926765728908317238427151822642833354521761374919624997275148163982042385837 .leaf .leaf)) (.node 73444507330386620847266150867 (.node 161569 .leaf .leaf) (.node 937609723083774889854661951549613430315622720011248864761769 .leaf .leaf))) (.node 213871513 (.node 796938889608555331551735641958708614322201880601847721505196631 (.node 166326505393622140896047301639708380879763159494338204043077385793119 .leaf .leaf) (.node 25409 .leaf .leaf)) (.node 225427 (.node 100403862000419 .leaf .leaf) .leaf))) (.node 18933976633096432848989010911329535721261882714017577909761558957 (.node 2359768033882494694321 (.node 13938127407244318879622778415814650227933286941078365769681929798441 (.node 673649 .leaf .leaf) (.node 10009 .leaf .leaf)) (.node 33179 (.node 1059738365152629650865711017441256875808728069120968136077328823493666213 .leaf .leaf) (.node 20652772192364721611110996602239971983064202294262250964119 .leaf .leaf))) (.node 82723 (.node 334196966505976490731313 (.node 36860712698557245364514157437491424698072421810839 .leaf .leaf) (.node 10937 .leaf .leaf)) (.node 66574148137910049023887894340998648680666384771202781329602960282101789 (.node 10828185414092154950681878084758976634629188678995953613811104932269810573529 .leaf .leaf) .leaf)))))
private noncomputable def certTree_23 : NTree := (.node 2461891 (.node 3584216687 (.node 251674894741245939719766117908780052699029 (.node 1101587 (.node 546924747099367421174675641645299249847377099605138905520622279178123 (.node 45281 .leaf .leaf) (.node 109688894539417262299397589851651584859752534646629676398585654367210936266531 .leaf .leaf)) (.node 43994901526986297133050658989989243478363977029 (.node 14807582026416442316276921293391043873065396494895523284830957679256774157 .leaf .leaf) (.node 1203515274637770234787784644200610408656675392699 .leaf .leaf))) (.node 42211864447 (.node 61396340136386201523382841554307324467058708752117838575719154333 (.node 240111117899 .leaf .leaf) (.node 318854706603061640814433504704889614232859011421164927174405069599128238069133 .leaf .leaf)) (.node 39794709813462066883052908411299270501379475666926549 (.node 3044473306147124609 .leaf .leaf) (.node 3006243032050807921280785960570689684337 .leaf .leaf)))) (.node 711312412644919163014235288156010343408071673063212817631863237 (.node 144791 (.node 318139303 (.node 14207 .leaf .leaf) (.node 1008235565861122994262367511626103447915044495062674465461939248838566086181343907 .leaf .leaf)) (.node 61417 (.node 50359 .leaf .leaf) (.node 9128681 .leaf .leaf))) (.node 148513363309 (.node 161141 (.node 3657084840321551 .leaf .leaf) (.node 1028267976864217 .leaf .leaf)) (.node 75357893423131258626261327700609487034975984759926689 (.node 1973317 .leaf .leaf) .leaf)))) (.node 1176454840936446489519031249908951962634739461510029371048535807 (.node 3573685350853737066183813246434844394363228196627477 (.node 3188008774901395874403676113009852829026382215726628173612593490287 (.node 97125401 (.node 65696184263 .leaf .leaf) (.node 44431755403703 .leaf .leaf)) (.node 13230800985670823255112866388512760186421 (.node 2543385373561 .leaf .leaf) (.node 95774326649 .leaf .leaf))) (.node 935230105240524806659381 (.node 23291 (.node 585436917724443397519755715175611 .leaf .leaf) (.node 8438106224298985095302512392392554692186109953553846469 .leaf .leaf)) (.node 1697876177 (.node 3324734493319341325871488732300649756083 .leaf .leaf) .leaf))) (.node 54136585525927748995812270958459500922101931393 (.node 930077348759599 (.node 5837232269169992401792525534923822400556793574188689138299458581 (.node 6013010089 .leaf .leaf) (.node 39210965903 .leaf .leaf)) (.node 856060613 (.node 2284043 .leaf .leaf) (.node 4035167924106203249992354105755116732447411992334798242888151123 .leaf .leaf))) (.node 25129691 (.node 1793405741 (.node 13944968903629819984850563544564802341942633458328147063619753593177 .leaf .leaf) (.node 113312021687187099312142139170420446331315417726952022311712272711 .leaf .leaf)) (.node 1192649341171 (.node 3647040935981753865782883827848393223126367613 .leaf .leaf) .leaf)))))
private noncomputable def certTree_24 : NTree := (.node 17981196170121406120399319113998938712917879 (.node 1610087246527385307465312781525731431748989069787111439979 (.node 13959088084950317 (.node 21537101122252358970723174074183340460491464703430434169789909 (.node 209021 (.node 88910615402803 .leaf .leaf) (.node 325541 .leaf .leaf)) (.node 439763 (.node 478825995146609988731105815347674255461944663411609440317 .leaf .leaf) (.node 1912922123403412440831609143948221 .leaf .leaf))) (.node 2163419281750260933028514624993141713507939100037953176974363034619 (.node 251320337113084284052969627890272722882635951360630587 (.node 135110010855331680444531773638479305083 .leaf .leaf) (.node 28652053 .leaf .leaf)) (.node 33533 (.node 19661 .leaf .leaf) (.node 14771 .leaf .leaf)))) (.node 183518907823 (.node 3188008774901395874403676113009852829026382215726628173612593494567 (.node 134833186887465499386267865541162598622442548325530366649 (.node 1066446975348754395364762091270397752169538436971397499947 .leaf .leaf) (.node 48514811579509081334778028023344806768733545173685901992157462303164093019 .leaf .leaf)) (.node 981618437194451187003566417897 (.node 376749634299539 .leaf .leaf) (.node 44295331 .leaf .leaf))) (.node 71431499 (.node 18587 (.node 10663139 .leaf .leaf) (.node 6779629 .leaf .leaf)) (.node 13105654435990007 (.node 243179107 .leaf .leaf) .leaf)))) (.node 133583 (.node 15077 (.node 145465183427 (.node 3370174354911349775047 (.node 445892671642494215184658059088881220134277765295265298390371517101691 .leaf .leaf) (.node 10292387125995504665475694915458686492159 .leaf .leaf)) (.node 810131175361612581430950413927461634081691126232091801216388104044896623383 (.node 14807582026416442316276921293391043873065396494895523284830957679256779197 .leaf .leaf) (.node 315991520104951 .leaf .leaf))) (.node 15869811343693571870087383692924873950052861790006991597165850521 (.node 43358021040407 (.node 6214123453465222170456276526127043917114891563 .leaf .leaf) (.node 8237114663791835474428724060327 .leaf .leaf)) (.node 104924555751546999431067080715083656508093509372801529882076429121419984341 (.node 459030050380741670497806169454935175749005636624640492530294318937 .leaf .leaf) (.node 254171779 .leaf .leaf)))) (.node 392059 (.node 693123059062079686636596207081954896477472601 (.node 4019396940595783108621670339545567265965407565828701520476170428031 (.node 44053 .leaf .leaf) (.node 70573 .leaf .leaf)) (.node 177842102329753 (.node 1146947 .leaf .leaf) (.node 992480609662881323 .leaf .leaf))) (.node 71823197 (.node 2137322214932350147987912946472390934038164298481282309346721708667 (.node 180361 .leaf .leaf) (.node 22016382397 .leaf .leaf)) (.node 93563 (.node 6935921 .leaf .leaf) .leaf)))))
private noncomputable def certTree_25 : NTree := (.node 9815076914501107580473780376104325147611649838310187132971 (.node 23981 (.node 4431132362423427229142780012157014443841071678064691693431690219 (.node 13839038551858866803374003953871259030065395808580736563207820297173 (.node 872479913 (.node 27705239 .leaf .leaf) (.node 239785676823196379527095137505377971198700196997900328683179145243 .leaf .leaf)) (.node 194891 (.node 9394055935960015574182921770052161049403523176242298762211173527013 .leaf .leaf) (.node 335885043947 .leaf .leaf))) (.node 1341779206901145490697358296829047848249726629513282240511673 (.node 19427 (.node 99241 .leaf .leaf) (.node 11279 .leaf .leaf)) (.node 86198869 (.node 1087222427375993674008514262153496419752351363658326171193495466454305432481 .leaf .leaf) (.node 18493 .leaf .leaf)))) (.node 2890001 (.node 138345624498089 (.node 4219418870875315711032102488601109 (.node 87856429 .leaf .leaf) (.node 14717 .leaf .leaf)) (.node 890229741212684240283223633660178437763203294042638747523 (.node 169788921650496611 .leaf .leaf) (.node 94509874785014201994185972021071246041108514604083121 .leaf .leaf))) (.node 148549 (.node 149580262852577885095664462904881094570648171356859078475059918178511 (.node 3848185377679 .leaf .leaf) (.node 890645621277551 .leaf .leaf)) (.node 325883759512748254166949966737578350007372220393975878726494162836471 (.node 2011111 .leaf .leaf) .leaf)))) (.node 14561177747 (.node 444809693 (.node 1153953959 (.node 130986301037 (.node 69099623 .leaf .leaf) (.node 5040243897144075693103202262651886902779543480114576635416439595680331836865923 .leaf .leaf)) (.node 197751329 (.node 328897 .leaf .leaf) (.node 87163887533 .leaf .leaf))) (.node 1353226081 (.node 2350528478791 (.node 179033 .leaf .leaf) (.node 24421121 .leaf .leaf)) (.node 1190036869121 (.node 7240400772008186737 .leaf .leaf) .leaf))) (.node 42331 (.node 11043464997379825777616765979141877014972598668235196453354677729 (.node 12428234229391 (.node 45337 .leaf .leaf) (.node 1609931317160207202768007664793041252794966888348771937616634458742347282161 .leaf .leaf)) (.node 6222071131 (.node 181023467 .leaf .leaf) (.node 200153 .leaf .leaf))) (.node 126870423174640547299226877040953714454452813728224240915260911 (.node 4278607 (.node 269703615147045874253884132915372886727217620811225058476247521 .leaf .leaf) (.node 14517785463536211895399767092597 .leaf .leaf)) (.node 1481014196339 (.node 17493227 .leaf .leaf) .leaf)))))
private noncomputable def certTree_26 : NTree := (.node 2044534129140121 (.node 14401403 (.node 1123389750249071 (.node 12855339083 (.node 215503 (.node 11255511531594242923 .leaf .leaf) (.node 8853114025562685075915385108698634789237890876987009376177099194750464411 .leaf .leaf)) (.node 223302077 (.node 37633 .leaf .leaf) (.node 6473285023 .leaf .leaf))) (.node 425994953235844103 (.node 27228936821951052986802482687640522802315698611004527487058913339537 (.node 14683 .leaf .leaf) (.node 421993057317570346579731665516632112767682184287088806509722086403891232183 .leaf .leaf)) (.node 824650344343942851235932720075085971820845352926445211 (.node 15949999287801693565590787399725035388197962960809441382986162606687704959 .leaf .leaf) (.node 402934381906780840445645971 .leaf .leaf)))) (.node 6426374939 (.node 8427721 (.node 39156231935693717453159237924613767 (.node 41113 .leaf .leaf) (.node 28088659 .leaf .leaf)) (.node 286672161030726040391840290780781810801302056594749097904181436814663 (.node 16758254436993470871388792461776963766558999092676308927 .leaf .leaf) (.node 4274899923824603626742004540101036271984694342359376327325269603036841 .leaf .leaf))) (.node 13563610311186800616923512818580759048725779065251361078736521788509 (.node 6077409789133 (.node 10928169551813555947677623868581 .leaf .leaf) (.node 224491 .leaf .leaf)) (.node 1102441 (.node 329371255590361184758438697044127 .leaf .leaf) .leaf)))) (.node 306522613 (.node 30620329840604888786562372500873449 (.node 14248624977223261 (.node 473464099066129 (.node 10991987 .leaf .leaf) (.node 3211643234479 .leaf .leaf)) (.node 44247517453554176294369 (.node 17480990235221445058682412242329707405821399754561621901 .leaf .leaf) (.node 110272867573813473308259087623297482199 .leaf .leaf))) (.node 556957 (.node 190688958765116986498257435564165536270197374020407 (.node 1363891731216053728751310019373201595895331 .leaf .leaf) (.node 934642699973 .leaf .leaf)) (.node 104924555751546999431067080715083656508093509372801529882076429121419989101 (.node 10246326799 .leaf .leaf) .leaf))) (.node 935494819119800568170836525511184407508377 (.node 4037308213 (.node 512944980676857919420423 (.node 204301 .leaf .leaf) (.node 58157287 .leaf .leaf)) (.node 3464497 (.node 20694353 .leaf .leaf) (.node 23853021473 .leaf .leaf))) (.node 335896147 (.node 1104353 (.node 24375403539663391513 .leaf .leaf) (.node 142667923994237729023816306117613291204731500300300239851236564142907478125569181 .leaf .leaf)) (.node 3177607079 (.node 542843456014581520002491902891208236188745454015689 .leaf .leaf) .leaf)))))
private noncomputable def certTree_27 : NTree := (.node 58676648925925120534450174253853186288228464642387443 (.node 610391 (.node 337751 (.node 250721 (.node 41996289000994062956118397207405465485019 (.node 7036350456064017371533617344743511983376225929033884474000672681769 .leaf .leaf) (.node 1283297 .leaf .leaf)) (.node 3000884004824717842802483438389 (.node 2192437195609 .leaf .leaf) (.node 3117108441971290635137 .leaf .leaf))) (.node 37889 (.node 244553321 (.node 268573 .leaf .leaf) (.node 4999358836429 .leaf .leaf)) (.node 1542974149169976958426212434452219357607 (.node 1178753 .leaf .leaf) (.node 225775103380758846121552801 .leaf .leaf)))) (.node 288640920173467 (.node 944699809613534742479407517169271744220998804672126842607837828343 (.node 59981 (.node 10061 .leaf .leaf) (.node 2119866438254563288330351146343012268003 .leaf .leaf)) (.node 12713365271 (.node 59271989474684895555488386867518970882850624861140101224642979475135427115251 .leaf .leaf) (.node 68602755027227946657957403099846943508316298309103199632254553652627301332307 .leaf .leaf))) (.node 1866871 (.node 149580262852577885095664462904881094570648171356859078475059918183121 (.node 885174880759962225887300584254089448058797033718714289724656250117453290813 .leaf .leaf) (.node 64466789 .leaf .leaf)) (.node 131867423 (.node 27407 .leaf .leaf) .leaf)))) (.node 1016322841 (.node 449000964199 (.node 35168353835084676780277917829410934815892462969756213 (.node 14535851835981303734964782396021578931877339779086031030041905615143 (.node 609421 .leaf .leaf) (.node 12994097 .leaf .leaf)) (.node 99810564406267115920577 (.node 294373307 .leaf .leaf) (.node 27691483 .leaf .leaf))) (.node 280143369855911 (.node 5188700554412862439086016370156310226051654902946954195951085193503 (.node 67433 .leaf .leaf) (.node 13717861028592752066637724741 .leaf .leaf)) (.node 124799 (.node 22144682842249433177311 .leaf .leaf) .leaf))) (.node 39723162197 (.node 67155203345538273673124274371388811273632227086083333017287 (.node 17136036983025181391297027099525425748340622001 (.node 1374456610169 .leaf .leaf) (.node 14064191 .leaf .leaf)) (.node 572233 (.node 1824989 .leaf .leaf) (.node 937045227947 .leaf .leaf))) (.node 126870423174640547299226877040953714454452813728224240915265341 (.node 20650589 (.node 26767225824965888567788104399743038176398083136908801 .leaf .leaf) (.node 5945419289537116302337229671924294894342852153563646343 .leaf .leaf)) (.node 3054460811 (.node 518648872935494141 .leaf .leaf) .leaf)))))
private noncomputable def certTree_28 : NTree := (.node 189961084849 (.node 4082248474868236414790185763293958072631813963421894081943 (.node 380729 (.node 2866592153 (.node 18259825682711345620016290400610553319884451 (.node 2761075181307551 .leaf .leaf) (.node 3807913734478151059706110113448074700817523138853757550089 .leaf .leaf)) (.node 27630255387786990645490555393095367802014657741 (.node 74365061 .leaf .leaf) (.node 100204535238419202993202693962628969157343540041985842720932983448540098133146331 .leaf .leaf))) (.node 923107 (.node 14039877892754923115808563229334499642135949959058966662187589655549 (.node 110462261919729125208923310129078167695824337012167601324113005363654080528813 .leaf .leaf) (.node 358999 .leaf .leaf)) (.node 305033 (.node 15949999287801693565590787399725035388197962960809441382986162606687699839 .leaf .leaf) (.node 552217 .leaf .leaf)))) (.node 54959 (.node 87347043037 (.node 8328378059 (.node 44266105016282361317375643359287121920118460817 .leaf .leaf) (.node 15671 .leaf .leaf)) (.node 221461 (.node 106922612423204169486798015297484417584632671014291868339247485984345918336861 .leaf .leaf) (.node 3054385689886541944572934980446719 .leaf .leaf))) (.node 528272566639 (.node 14999947535528548427799622304441566195084068114701088779106350453572914577 (.node 298606328686621 .leaf .leaf) (.node 1210903258632904174651718976180810405280109135072669 .leaf .leaf)) (.node 3714704739523716755419157237052968209200559292857 (.node 14656302707254432554299938892324589551062216281571 .leaf .leaf) .leaf)))) (.node 36229766101922581 (.node 40500365203 (.node 8062345567043382849012711722856393012784807673064007533167020489 (.node 6027732979 (.node 2630133602983 .leaf .leaf) (.node 31754873 .leaf .leaf)) (.node 220537 (.node 788863 .leaf .leaf) (.node 188830661 .leaf .leaf))) (.node 30971 (.node 14522769749739894051422419989442240241800772743513041122863657254191 (.node 6278315307449 .leaf .leaf) (.node 10903 .leaf .leaf)) (.node 113843 (.node 618227 .leaf .leaf) (.node 18854322469 .leaf .leaf)))) (.node 67217 (.node 6142795777 (.node 111899514269 (.node 10266001879979 .leaf .leaf) (.node 5234763745294422844604490424328429574489016020172061 .leaf .leaf)) (.node 135690767 (.node 102118408827066197626478269355327222870066223305578641687275077102337528947813 .leaf .leaf) (.node 79420140464401943351997165128305350108839977313121617682814789650180394655987 .leaf .leaf))) (.node 13495591563825410862205665424532676527639572838453437164521514094033 (.node 2231020750229 (.node 365480757229784895921185876481719616507752755358230657569805809004247 .leaf .leaf) (.node 32442299 .leaf .leaf)) (.node 305851642813501108735256729664350101549872411600865099460699222832299 (.node 91699296345714742148047123510387600750163027001557687186069520987415060858367 .leaf .leaf) .leaf)))))
private noncomputable def certTree_29 : NTree := (.node 2741878056405654263176255143328848183296022528577 (.node 595175194188912509936967089378416036826733465307 (.node 160764070927 (.node 7517811381397 (.node 20552423 (.node 867443 .leaf .leaf) (.node 514429 .leaf .leaf)) (.node 5171941718801425949 (.node 31071097 .leaf .leaf) (.node 15839642573032127767813112038599689363539299267200480339823407818650141041 .leaf .leaf))) (.node 34073814482485969395973 (.node 3655673067847822535059623246239829067733868529 (.node 1072178834249 .leaf .leaf) (.node 5410647369148883 .leaf .leaf)) (.node 26130015577 (.node 34219508475002707 .leaf .leaf) (.node 38256142769307114270289202914499625432444997612207601072877879129509207147308687 .leaf .leaf)))) (.node 132363750690282340048851652703979472072217795480294212171039363 (.node 13649 (.node 66000451799 (.node 1788926333899483525186933267217795009908751 .leaf .leaf) (.node 14783 .leaf .leaf)) (.node 296499496823 (.node 16429459 .leaf .leaf) (.node 1305971 .leaf .leaf))) (.node 13578959391206647044738099055418025427768182505216544830311771399157 (.node 30137 (.node 361857349811 .leaf .leaf) (.node 175218828373 .leaf .leaf)) (.node 414107399369 (.node 5179062202164502282769706564477566727703110299913013718650519996348413008808920071 .leaf .leaf) .leaf)))) (.node 4385879211737 (.node 61684007495175500155114149063937502698383424439918733945781 (.node 9304769415262477982912711 (.node 6163615886021617 (.node 1637298965394655683640373574212429323996812534462480286903783995999163294447 .leaf .leaf) (.node 6363761 .leaf .leaf)) (.node 157253131171 (.node 96155011933271 .leaf .leaf) (.node 33570635935186904528126726580780011173218268878925764500855186358758373007133 .leaf .leaf))) (.node 31249 (.node 46040949433 (.node 550561604299525139488152956247565310701239399385454497 .leaf .leaf) (.node 78422681251 .leaf .leaf)) (.node 543457218398033590892613060893 (.node 3990210331 .leaf .leaf) .leaf))) (.node 210237239 (.node 10081303 (.node 48064321982681935779173749008163454163799297827413 (.node 83462608761149748475567936181862681429877346388257241539967684853848017 .leaf .leaf) (.node 166537027049152911728937635000930866168605623464532520738084703969 .leaf .leaf)) (.node 2588567254963 (.node 797593 .leaf .leaf) (.node 64581783191004721952288624357908315529251665004832708011105295502761777108930011 .leaf .leaf))) (.node 90873524965656777215111 (.node 4783235462581 (.node 20765929 .leaf .leaf) (.node 1887432445919242527630309511498747254509799381382508930200343965664996842378409 .leaf .leaf)) (.node 298801 (.node 10719853 .leaf .leaf) .leaf)))))
private noncomputable def certTree_30 : NTree := (.node 243367 (.node 205423 (.node 74722740247 (.node 1148753781198761472654450120623918034605361834523644338326191689771 (.node 2235869557694093 (.node 7039893985178185960571706012802517483186481227367843733345535763235775469451 .leaf .leaf) (.node 5370858078862601818060157818977238434786133 .leaf .leaf)) (.node 50628511766416127 (.node 5887833406493518508907333861054731959524557500723114064033398248784341719 .leaf .leaf) (.node 85501374168891305910810511069005534846586881219504255407778467734649 .leaf .leaf))) (.node 16287211 (.node 17623 (.node 24557857461026818975534165813763745866226535205182667018927 .leaf .leaf) (.node 528995322115506173954026273729393353564120191463649759 .leaf .leaf)) (.node 33037 (.node 126446556317 .leaf .leaf) (.node 79927245638617302785218562239772808033692125521654550909339 .leaf .leaf)))) (.node 1944763417 (.node 201012262345567143382849812760746856393784113673066028015181740341 (.node 248299 (.node 2383478668931 .leaf .leaf) (.node 385004020629865253304764603562067 .leaf .leaf)) (.node 286672161030726040391840290780781810801302056594749097904181436819353 (.node 72738217 .leaf .leaf) (.node 126918841871 .leaf .leaf))) (.node 13578959391206647044738099055418025427768182505216544830311771394757 (.node 14999947535528548427799622304441566195084068114701088779106350453572919177 (.node 9536903 .leaf .leaf) (.node 863604714259346356277036097099558014539747954042635398952102645899220300009507677 .leaf .leaf)) (.node 31247 (.node 625343951 .leaf .leaf) .leaf)))) (.node 184768919408130995242709114740259 (.node 17959 (.node 2375581912859479898700727928256083042747329199146178757512096287321 (.node 13513504835466456086994849576840153927749454571281113293312335021559 (.node 292283053441 .leaf .leaf) (.node 11093 .leaf .leaf)) (.node 35535972275456654049482121599980366637548557303364408836184951577693 (.node 12404653 .leaf .leaf) (.node 37021 .leaf .leaf))) (.node 8773053714079 (.node 206299543 (.node 99839 .leaf .leaf) (.node 3116862488251 .leaf .leaf)) (.node 81100163 (.node 52387 .leaf .leaf) .leaf))) (.node 1376033 (.node 160472004099449315916340494571 (.node 120209 (.node 81452325516193 .leaf .leaf) (.node 418009 .leaf .leaf)) (.node 395858212235979460700148608438147708637007346371 (.node 819311 .leaf .leaf) (.node 224929 .leaf .leaf))) (.node 1489659307261453 (.node 14239916332041463611738887355190530643003 (.node 54779 .leaf .leaf) (.node 1122692041463 .leaf .leaf)) (.node 5635125911 (.node 10055767241293 .leaf .leaf) .leaf)))))
private noncomputable def certTree_31 : NTree := (.node 340095473183 (.node 2135299801 (.node 117305887764998486082227441545393301411218471109898553381 (.node 5838904049274900306176584279151609814120293 (.node 21913519 (.node 1117709 .leaf .leaf) (.node 1056541 .leaf .leaf)) (.node 25471 (.node 144271 .leaf .leaf) (.node 5054086987624442105961138962384793694746525721966936654695624887259468832696499539 .leaf .leaf))) (.node 22353052562303 (.node 26822529719 (.node 17572104284734589 .leaf .leaf) (.node 611573416747 .leaf .leaf)) (.node 881813 (.node 217144177541 .leaf .leaf) (.node 1074970359405519165836439195831837565926291800511697 .leaf .leaf)))) (.node 2119919 (.node 1044163552213 (.node 376141651283528872699781669 (.node 375069320576059 .leaf .leaf) (.node 6412264641163 .leaf .leaf)) (.node 84755471 (.node 1876093 .leaf .leaf) (.node 370159 .leaf .leaf))) (.node 13495591563825410862205665424532676527639572838453437164521514089623 (.node 2578259 (.node 1103601913734665274846621460207403304831436979831 .leaf .leaf) (.node 17604022793330560675549134375194924312834492706869602525960804404411316009 .leaf .leaf)) (.node 13730754957646828032119243408378229664136432833099309256731965454813 (.node 5847036494403566893371201460248978211765102927 .leaf .leaf) .leaf)))) (.node 4059397 (.node 4431132362423427229142780012157014443841071678066002171729128087 (.node 5557309 (.node 132403 (.node 36931631183 .leaf .leaf) (.node 7157510193314524583401807887032482682442091 .leaf .leaf)) (.node 419743961745189308907292841761765781204486904027089 (.node 88658203 .leaf .leaf) (.node 3661385186593 .leaf .leaf))) (.node 122756288361335911734446464292633563 (.node 447187361 (.node 86408355036791192870055330842870194636416658780904437 .leaf .leaf) (.node 848659843427216061000498484365593456766530169052594155710291533721494971573068197 .leaf .leaf)) (.node 594953155343 (.node 15770359256224732681430955848196058367760857268664532591533 .leaf .leaf) .leaf))) (.node 572649231607 (.node 7366357951 (.node 8238781 (.node 45119 .leaf .leaf) (.node 11251 .leaf .leaf)) (.node 332807433833782603 (.node 80185730225327445633112920826204941855097930256318911 .leaf .leaf) (.node 10531 .leaf .leaf))) (.node 3000923858472729929675927136633952365418116464310935756629 (.node 6055793 (.node 36067 .leaf .leaf) (.node 15971 .leaf .leaf)) (.node 488228442801996009721307856374220440933911505272652032098094111 (.node 98713 .leaf .leaf) .leaf)))))
private noncomputable def certTree : NTree := (.node 34140193 (.node 22356684589 (.node 4431132362423427229142780012157014443841071678064799523217928863 (.node 88381339 (.node 17918080051 certTree_0 certTree_1) (.node 148680340066039 certTree_2 certTree_3)) (.node 3338633495393218129 (.node 646309 certTree_4 certTree_5) (.node 165343154388239131979976070177502681204753618499991757263139 certTree_6 certTree_7))) (.node 4431132362423427229142780012157014443841071678064799523217932873 (.node 165247 (.node 287352071255487473345960911218341064050519 certTree_8 certTree_9) (.node 165343154388239131979976070177502681204753618499991757259109 certTree_10 certTree_11)) (.node 432318054167241014588012855010314774837673060006365006075321 (.node 6911461 certTree_12 certTree_13) (.node 220903 certTree_14 certTree_15)))) (.node 78458744713 (.node 66614339821 (.node 27541 (.node 52363903775657014223 certTree_16 certTree_17) (.node 771142693526213790986152571891414579175757787 certTree_18 certTree_19)) (.node 344086987400413040297086573072424408972749 (.node 2585237 certTree_20 certTree_21) (.node 167119 certTree_22 certTree_23))) (.node 313409 (.node 48582619 (.node 432318054167241014588012855010314774837673060006365006079341 certTree_24 certTree_25) (.node 6241016911187621 certTree_26 certTree_27)) (.node 20681 (.node 16923233 certTree_28 certTree_29) (.node 3534449 certTree_30 certTree_31)))))

private inductive Cert
  | minus (p a : ℕ) (fac : List (ℕ × ℕ × ℕ))
  | minus3 (p a : ℕ) (fac : List (ℕ × ℕ × ℕ)) (t : ℕ)
  | plus (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ))
  | plus3 (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ)) (t1 t2 : ℕ)
  | comb (p a1 : ℕ) (fac1 : List (ℕ × ℕ × ℕ)) (D a2 b2 : ℕ) (fac2 : List (ℕ × ℕ × ℕ))
  | ecpp (p a b x y s q jq invD invA : ℕ)

private noncomputable def checkRef (idx q j : ℕ) : Bool :=
  match Nat.beq j 0 with
  | true => Nat.blt q 10000 && smallPrime q
  | false => Nat.ble 1 j && Nat.blt j idx && Nat.beq (certTree.getAux 13 j) q

private noncomputable def checkFac (idx : ℕ) (fac : List (ℕ × ℕ × ℕ)) : Bool :=
  fac.all (fun x => checkRef idx x.1 x.2.1)

private noncomputable def checkCert (idx : ℕ) : Cert → Bool
  | .minus p a fac =>
    let F := facProd fac
    let rad := facRad fac
    Nat.beq (certTree.getAux 13 idx) p &&
    Nat.ble 3 p &&
    Nat.blt (p + 1) (2 ^ 290) &&
    checkFac idx fac &&
    Nat.beq ((p - 1) % F) 0 &&
    Nat.blt p (F * F) &&
    Nat.beq ((p - 1) % rad) 0 &&
    Nat.blt rad (2 ^ 290) &&
    (let base := powMod p a ((p - 1) / rad)
     Nat.beq (powMod4 p base rad) 1 && checkPTree p 10 base fac)
  | .minus3 p a fac t =>
    let F := facProd fac
    let rad := facRad fac
    let R := (p - 1) / F
    let s := R / F
    let r := R % F
    Nat.beq (certTree.getAux 13 idx) p &&
    Nat.ble 3 p &&
    Nat.blt (p + 1) (2 ^ 290) &&
    checkFac idx fac &&
    Nat.beq ((p - 1) % F) 0 &&
    Nat.ble 2 F &&
    Nat.ble p (F * F * F) &&
    Nat.beq ((p - 1) % rad) 0 &&
    Nat.blt rad (2 ^ 290) &&
    (let base := powMod p a ((p - 1) / rad)
     Nat.beq (powMod4 p base rad) 1 && checkPTree p 10 base fac) &&
    (Nat.beq s 0 || Nat.blt (r * r) (4 * s) ||
      (Nat.blt (t * t) (r * r - 4 * s) && Nat.blt (r * r - 4 * s) ((t + 1) * (t + 1))))
  | .plus p D a b fac =>
    let F := facProd fac
    let rad := facRad fac
    Nat.beq (certTree.getAux 13 idx) p &&
    Nat.ble 3 p &&
    Nat.beq (p % 2) 1 &&
    Nat.blt (p + 1) (2 ^ 290) &&
    checkFac idx fac &&
    Nat.beq ((p + 1) % F) 0 &&
    Nat.blt p ((F - 1) * (F - 1)) &&
    Nat.beq (Nat.gcd D p) 1 &&
    Nat.beq ((a * a) % p) ((1 + D * (b * b % p)) % p) &&
    Nat.beq ((p + 1) % rad) 0 &&
    Nat.blt rad (2 ^ 290) &&
    (let base := lucasV p ((2 * a) % p) ((p + 1) / rad)
     Nat.beq (lucasV p base rad) 2 && checkVTree p 10 base fac)
  | .plus3 p D a b fac t1 t2 =>
    let F := facProd fac
    let rad := facRad fac
    let R := (p + 1) / F
    let s := R / F
    let r := R % F
    Nat.beq (certTree.getAux 13 idx) p &&
    Nat.ble 3 p &&
    Nat.beq (p % 2) 1 &&
    Nat.blt (p + 1) (2 ^ 290) &&
    checkFac idx fac &&
    Nat.beq ((p + 1) % F) 0 &&
    Nat.ble 3 F &&
    Nat.blt p ((F - 1) * (F * F + 1)) &&
    Nat.beq (Nat.gcd D p) 1 &&
    Nat.beq ((a * a) % p) ((1 + D * (b * b % p)) % p) &&
    Nat.beq ((p + 1) % rad) 0 &&
    Nat.blt rad (2 ^ 290) &&
    (let base := lucasV p ((2 * a) % p) ((p + 1) / rad)
     Nat.beq (lucasV p base rad) 2 && checkVTree p 10 base fac) &&
    (Nat.blt (t1 * t1) (r * r + 4 * s) && Nat.blt (r * r + 4 * s) ((t1 + 1) * (t1 + 1))) &&
    (Nat.blt (t2 * t2) ((F - r) * (F - r) + 4 * (s + 1)) && Nat.blt ((F - r) * (F - r) + 4 * (s + 1)) ((t2 + 1) * (t2 + 1)))
  | .comb p a1 fac1 D a2 b2 fac2 =>
    let F1 := facProd fac1
    let rad1 := facRad fac1
    let F2 := facProd fac2
    let rad2 := facRad fac2
    let M := (F1 / 2) * F2
    Nat.beq (certTree.getAux 13 idx) p &&
    Nat.ble 3 p &&
    Nat.beq (p % 2) 1 &&
    Nat.blt (p + 1) (2 ^ 290) &&
    checkFac idx fac1 &&
    checkFac idx fac2 &&
    Nat.beq ((p - 1) % F1) 0 &&
    Nat.beq ((p + 1) % F2) 0 &&
    Nat.beq (F1 % 2) 0 &&
    Nat.beq (F2 % 2) 0 &&
    Nat.blt 0 F1 &&
    Nat.ble 3 F2 &&
    Nat.ble p (M * M) &&
    !(Nat.beq (p % (p % M)) 0) &&
    Nat.beq ((p - 1) % rad1) 0 &&
    Nat.blt rad1 (2 ^ 290) &&
    (let base1 := powMod p a1 ((p - 1) / rad1)
     Nat.beq (powMod4 p base1 rad1) 1 && checkPTree p 10 base1 fac1) &&
    Nat.beq (Nat.gcd D p) 1 &&
    Nat.beq ((a2 * a2) % p) ((1 + D * (b2 * b2 % p)) % p) &&
    Nat.beq ((p + 1) % rad2) 0 &&
    Nat.blt rad2 (2 ^ 290) &&
    (let base2 := lucasV p ((2 * a2) % p) ((p + 1) / rad2)
     Nat.beq (lucasV p base2 rad2) 2 && checkVTree p 10 base2 fac2)
  | .ecpp p a b x y s q jq invD invA =>
    let Q := ecMulJ p a x y 1 s 1
    let R := ecMulJ p a Q.1 Q.2.1 Q.2.2.1 q ((Q.2.2.2 * Q.2.2.1) % p)
    Nat.beq (certTree.getAux 13 idx) p &&
    Nat.ble 5 p &&
    Nat.beq (p % 2) 1 &&
    !(Nat.beq (p % 3) 0) &&
    checkRef idx q jq &&
    Nat.blt s (2 ^ 290) &&
    Nat.blt q (2 ^ 290) &&
    Nat.blt (4 * p) ((q - 1) * (q - 1)) &&
    Nat.beq ((((4 * (((a * a) % p) * a % p) + 27 * ((b * b) % p)) % p) * invD) % p) 1 &&
    Nat.beq ((y * y) % p) (((((x * x) % p) * x % p) + a * x + b) % p) &&
    !(Nat.beq (Q.2.2.1 % p) 0) &&
    Nat.beq (R.2.2.1 % p) 0 &&
    Nat.beq ((R.2.2.2 * invA) % p) 1

private noncomputable def checkCerts : ℕ → List Cert → Bool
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

private noncomputable def certs_0 : List Cert := [
  .minus3 34140193 5 [(2,0,5),(3,0,1),(29,0,1)] 1126,
  .minus3 22356684589 2 [(2,0,2),(3,0,1),(7,0,1),(233,0,1)] 7102,
  .minus3 78458744713 5 [(2,0,3),(3,0,1),(211,0,1)] 2654,
  .minus3 4431132362423427229142780012157014443841071678064799523217928863 5 [(2,0,1),(337,0,1),(34140193,1,1),(22356684589,2,1),(78458744713,3,1)] 29059903549455990205599920629614,
  .minus 66614339821 11 [(2,0,2),(3,0,1),(5,0,1),(7,0,1),(4603,0,1)],
  .plus3 4431132362423427229142780012157014443841071678064799523217932873 5 2215566181211713614571390006078507221920535839032399761608966438 2215566181211713614571390006078507221920535839032399761608966437 [(2,0,1),(19,0,2),(103,0,1),(313,0,1),(421,0,1),(823,0,1),(66614339821,5,1)] 48826094171637960405845 488414003095768345807149,
  .minus 313409 3 [(2,0,6),(59,0,1)],
  .minus 88381339 7 [(2,0,1),(3,0,1),(47,0,1),(313409,7,1)],
  .minus 27541 7 [(2,0,2),(3,0,4)],
  .minus 165247 3 [(2,0,1),(3,0,1),(27541,9,1)],
  .minus 48582619 2 [(2,0,1),(3,0,1),(7,0,2),(165247,10,1)],
  .minus 3338633495393218129 11 [(2,0,4),(3,0,1),(139,0,1),(48582619,11,1)],
  .minus 344086987400413040297086573072424408972749 2 [(2,0,2),(3,0,2),(7,0,1),(3338633495393218129,12,1)],
  .minus 432318054167241014588012855010314774837673060006365006075321 3 [(2,0,3),(5,0,1),(13,0,1),(73,0,1),(197,0,1),(1901,0,1),(88381339,8,1),(344086987400413040297086573072424408972749,13,1)],
  .minus3 20681 3 [(2,0,3),(5,0,1)] 36,
  .minus 17918080051 3 [(2,0,1),(3,0,1),(5,0,2),(13,0,1),(1723,0,1)],
  .minus3 52363903775657014223 5 [(2,0,1),(11,0,2),(109,0,1),(113,0,2)] 190892568,
  .minus3 287352071255487473345960911218341064050519 13 [(2,0,1),(52363903775657014223,17,1)] 20876171949694203736,
  .minus 432318054167241014588012855010314774837673060006365006079341 2 [(2,0,2),(5,0,1),(7,0,1),(29,0,1),(20681,15,1),(17918080051,16,1),(287352071255487473345960911218341064050519,18,1)],
  .minus3 646309 7 [(2,0,2),(3,0,2),(13,0,1)] 444,
  .minus 2585237 2 [(2,0,2),(646309,20,1)],
  .minus3 6911461 2 [(2,0,2),(3,0,3),(5,0,1)] 378,
  .minus 16923233 3 [(2,0,5),(509,0,1)],
  .minus3 148680340066039 3 [(2,0,1),(3,0,1),(11,0,1),(73,0,1),(83,0,1)] 297850,
  .minus 771142693526213790986152571891414579175757787 2 [(2,0,1),(229,0,1),(16923233,23,1),(148680340066039,24,1)],
  .minus 165343154388239131979976070177502681204753618499991757259109 2 [(2,0,2),(3,0,1),(2585237,21,1),(6911461,22,1),(771142693526213790986152571891414579175757787,25,1)],
  .minus3 6241016911187621 2 [(2,0,2),(5,0,1),(61,0,1),(647,0,1)] 597502,
  .plus3 165343154388239131979976070177502681204753618499991757263139 2 165343154388239131979976070177502681204753618499991757263136 165343154388239131979976070177502681204753618499991757263137 [(2,0,2),(3,0,1),(5,0,1),(11,0,1),(67,0,1),(1997,0,1),(6241016911187621,27,1)] 150093587347211883479251 401034014974783167958889,
  .minus 167119 3 [(2,0,1),(3,0,1),(7,0,1),(23,0,1)],
  .minus3 220903 3 [(2,0,1),(3,0,1),(11,0,1)] 44,
  .minus 3534449 3 [(2,0,4),(220903,30,1)],
  .minus 28275593 3 [(2,0,3),(3534449,31,1)],
  .minus 735165419 2 [(2,0,1),(13,0,1),(28275593,32,1)],
  .minus3 3795693346647428515751934331313 3 [(2,0,4),(2267,0,1),(3329,0,1),(5279,0,1)] 311169551006,
  .minus 17981196170121406120399319113998938712917879 19 [(2,0,1),(1721,0,1),(3795693346647428515751934331313,34,1)],
  .plus 7832132362423327229014780012157010443841071678064155030066464319 7 2610710787474442409671593337385670147947023892688051676688821436 5221421574948884819343186674771340295894047785376103353377642878 [(2,0,6),(3,0,2),(5,0,1),(1231,0,1),(167119,29,1),(735165419,33,1),(17981196170121406120399319113998938712917879,35,1)],
  .minus3 13121 3 [(2,0,6)] 12,
  .minus3 164233 5 [(2,0,3),(3,0,2)] 47,
  .minus 189961084849 11 [(2,0,4),(3,0,1),(164233,38,1)],
  .minus3 8716727 5 [(2,0,1),(1123,0,1)] 1634,
  .minus 209201449 11 [(2,0,3),(3,0,1),(8716727,40,1)],
  .minus 396227544407 5 [(2,0,1),(947,0,1),(209201449,41,1)],
  .minus 2044534129140121 7 [(2,0,3),(3,0,1),(5,0,1),(43,0,1),(396227544407,42,1)],
  .minus 7832132362423327229014780012157010443841071678064155030066468359 11 [(2,0,1),(3,0,1),(41,0,1),(13121,37,1),(189961084849,39,1),(2044534129140121,43,1)],
  .minus3 485160166873 5 [(2,0,3),(3,0,2),(1301,0,1)] 27390,
  .minus3 20897 3 [(2,0,5)] 9,
  .minus3 243367 3 [(2,0,1),(3,0,1),(47,0,1)] 16,
  .minus 101873 3 [(2,0,4),(6367,0,1)],
  .minus 76042345359833 3 [(2,0,3),(2903,0,1),(101873,48,1)],
  .minus 125181554474067631189509070379825565783449 3 [(2,0,3),(7,0,2),(20897,46,1),(243367,47,1),(76042345359833,49,1)],
  .minus 9815076914501107580473780376104325147611649838310187132971 3 [(2,0,1),(3,0,1),(5,0,1),(5387,0,1),(485160166873,45,1),(125181554474067631189509070379825565783449,50,1)],
  .minus3 59661521 3 [(2,0,4),(5,0,1),(19,0,1)] 1250,
  .minus 26735993 3 [(2,0,3),(1307,0,1)],
  .minus3 139607129413 2 [(2,0,2),(3,0,2),(509,0,1)] 14352,
  .minus3 2741878056405654263176255143328848183296022528577 7 [(2,0,6),(3,0,2),(26735993,53,1),(139607129413,54,1)] 151089123248072366260,
  .minus 9815076914501107580473780376104325147611649838310187137021 6 [(2,0,2),(3,0,1),(5,0,1),(59661521,52,1),(2741878056405654263176255143328848183296022528577,55,1)],
  .minus3 3166549 14 [(2,0,2),(3,0,1),(7,0,1),(11,0,1)] 654,
  .minus3 56124139 2 [(2,0,1),(3,0,1),(7,0,1),(19,0,1)] 105,
  .minus3 58676648925925120534450174253853186288228464642387443 5 [(2,0,1),(3,0,2),(163,0,1),(3166549,57,1),(56124139,58,1)] 112619165893382547,
  .plus 1610087246527385307465312781525731431748989069787111435919 3 1610087246527385307465312781525731431748989069787111435917 1610087246527385307465312781525731431748989069787111435918 [(2,0,4),(5,0,1),(7,0,3),(58676648925925120534450174253853186288228464642387443,59,1)],
  .minus 2461891 3 [(2,0,1),(3,0,1),(5,0,1),(137,0,1)],
  .minus 118170769 7 [(2,0,4),(3,0,1),(2461891,61,1)],
  .minus 340095473183 5 [(2,0,1),(1439,0,1),(118170769,62,1)],
  .minus 3307162089299617 5 [(2,0,5),(3,0,2),(139,0,1),(1933,0,1)],
  .plus 3447568301594158871169181172366978743 3 3447568301594158871169181172366978741 3447568301594158871169181172366978742 [(2,0,3),(239,0,1),(281,0,1),(317,0,1),(3307162089299617,64,1)],
  .minus 1316971091208968688786627207844185879827 2 [(2,0,1),(191,0,1),(3447568301594158871169181172366978743,65,1)],
  .plus 1610087246527385307465312781525731431748989069787111439979 2 1610087246527385307465312781525731431748989069787111439976 1610087246527385307465312781525731431748989069787111439977 [(2,0,2),(3,0,4),(5,0,1),(7,0,1),(317,0,1),(340095473183,63,1),(1316971091208968688786627207844185879827,66,1)],
  .minus3 165833 3 [(2,0,3),(19,0,1)] 26,
  .minus3 259888801 22 [(2,0,5),(3,0,1),(5,0,2)] 286,
  .minus3 42104887603 5 [(2,0,1),(3,0,1),(137,0,1),(229,0,1)] 35440,
  .minus3 4082248474868236414790185763293958072631813963421894081943 5 [(2,0,1),(257,0,1),(165833,68,1),(259888801,69,1),(42104887603,70,1)] 333795408377992181856788584,
  .minus3 18149 2 [(2,0,2),(13,0,1)] 36,
  .minus 36299 2 [(2,0,1),(18149,72,1)],
  .minus3 7200701 3 [(2,0,2),(5,0,2),(13,0,1)] 338,
  .minus 14401403 2 [(2,0,1),(7200701,74,1)],
  .minus3 4082248474868236414790185763293958072631813963421894086013 2 [(2,0,2),(3,0,3),(157,0,1),(8389,0,1),(36299,73,1),(14401403,75,1)] 51515224807862964628,
  .minus3 20046371944817 5 [(2,0,4),(7,0,1),(83,0,1),(241,0,1)] 2226922,
  .minus3 1619086561322773022367305619652233577736446610794384973684581 6 [(2,0,2),(3,0,1),(5,0,1),(31,0,1),(59,0,1),(479,0,1),(20046371944817,77,1)] 577868329457053763748,
  .minus 205423 3 [(2,0,1),(3,0,1),(7,0,1),(67,0,1)],
  .minus3 2564434925825243 2 [(2,0,1),(23,0,1),(29,0,1),(113,0,1)] 91338
]
private noncomputable def certs_1 : List Cert := [
  .plus3 1619086561322773022367305619652233577736446610794384973688661 2 3 2 [(2,0,1),(205423,79,1),(2564434925825243,80,1)] 846732777018147055699 206855054517450729879,
  .minus3 34184049409 7 [(2,0,8),(3,0,3)] 3528,
  .minus 23981 3 [(2,0,2),(5,0,1),(11,0,1)],
  .minus 1151089 19 [(2,0,4),(3,0,1),(23981,83,1)],
  .minus 20719603 2 [(2,0,1),(3,0,2),(1151089,84,1)],
  .minus3 441243029 2 [(2,0,2),(673,0,1)] 2388,
  .plus3 595175194188912509936967089378416036826733465307 2 595175194188912509936967089378416036826733465304 595175194188912509936967089378416036826733465305 [(2,0,2),(647,0,1),(20719603,85,1),(441243029,86,1)] 10969751552777218171 12690728889807478185,
  .minus 1517433056465727201372713011821364259612630430840379090711221962743 11 [(2,0,1),(3,0,3),(11,0,1),(241,0,1),(521,0,1),(34184049409,82,1),(595175194188912509936967089378416036826733465307,87,1)],
  .minus3 720127 3 [(2,0,1),(3,0,2),(11,0,1)] 72,
  .minus 2880509 2 [(2,0,2),(720127,89,1)],
  .minus3 610391 17 [(2,0,1),(5,0,1),(11,0,1)] 46,
  .minus 4883129 3 [(2,0,3),(610391,91,1)],
  .minus 3584216687 5 [(2,0,1),(367,0,1),(4883129,92,1)],
  .minus3 81401 3 [(2,0,3),(5,0,2)] 6,
  .minus3 2135299801 7 [(2,0,3),(3,0,1),(5,0,2),(19,0,1)] 4906,
  .minus3 66086273571770786523474679287242734884559524271 13 [(2,0,1),(3,0,1),(5,0,1),(19,0,1),(73,0,1),(81401,94,1),(2135299801,95,1)] 1826382424368729666,
  .minus 1517433056465727201372713011821364259612630430840379090711221966833 3 [(2,0,4),(139,0,1),(2880509,90,1),(3584216687,93,1),(66086273571770786523474679287242734884559524271,96,1)],
  .minus 66791 7 [(2,0,1),(5,0,1),(6679,0,1)],
  .minus 133583 5 [(2,0,1),(66791,98,1)],
  .minus 379429669 7 [(2,0,2),(3,0,2),(619,0,1)],
  .minus3 1522187663566802000497705091084701474666635155153975014773827 2 [(2,0,1),(11,0,1),(97,0,1),(137,0,1),(157,0,1),(223,0,1),(133583,99,1),(379429669,100,1)] 3348352353591295854640,
  .minus3 671323 3 [(2,0,1),(3,0,1),(127,0,1)] 118,
  .minus3 36229766101922581 2 [(2,0,2),(3,0,1),(5,0,1),(11,0,1),(83,0,1),(101,0,1)] 2924170,
  .minus3 140121402115754732106021610994300765578552156334491 7 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(36229766101922581,103,1)] 163878169021375468,
  .minus 1522187663566802000497705091084701474666635155153975014777927 5 [(2,0,1),(3,0,2),(29,0,1),(31,0,1),(671323,102,1),(140121402115754732106021610994300765578552156334491,104,1)],
  .minus3 774047 5 [(2,0,1),(7,0,1),(13,0,1)] 66,
  .minus 306522613 2 [(2,0,2),(3,0,2),(11,0,1),(774047,106,1)],
  .minus 16482281 3 [(2,0,3),(5,0,1),(107,0,1)],
  .minus 9135075107579539 17 [(2,0,1),(3,0,1),(13,0,1),(37,0,1),(16482281,108,1)],
  .minus 301395250418491955180333 2 [(2,0,2),(167,0,1),(9135075107579539,109,1)],
  .minus 184768919408130995242709114740259 2 [(2,0,1),(306522613,107,1),(301395250418491955180333,110,1)],
  .minus 119046510958318537867481439381066291006088995373074517 2 [(2,0,2),(3,0,2),(23,0,1),(184768919408130995242709114740259,111,1)],
  .plus 214283719724973368161466590885919323810960191671534130599 7 71427906574991122720488863628639774603653397223844710196 142855813149982245440977727257279549207306794447689420398 [(2,0,3),(3,0,2),(5,0,2),(119046510958318537867481439381066291006088995373074517,112,1)],
  .minus 25125194705192577363668280714555812555482704393870719880993949 6 [(2,0,2),(3,0,2),(3257,0,1),(214283719724973368161466590885919323810960191671534130599,113,1)],
  .minus3 14561177747 2 [(2,0,1),(3919,0,1)] 158,
  .minus3 29493726883 2 [(2,0,1),(3,0,1),(3463,0,1)] 6564,
  .plus3 25125194705192577363668280714555812555482704393870719880998059 2 25125194705192577363668280714555812555482704393870719880998056 25125194705192577363668280714555812555482704393870719880998057 [(2,0,2),(5,0,1),(71,0,1),(2297,0,1),(14561177747,115,1),(29493726883,116,1)] 947171886080105890180441129 453626062816499911873144611,
  .minus 292093 2 [(2,0,2),(3,0,1),(101,0,1)],
  .minus 4385879211737 3 [(2,0,3),(11,0,1),(17,0,1),(292093,118,1)],
  .plus3 1176454840936446489519031249908951962634739461510029371048531687 3 1176454840936446489519031249908951962634739461510029371048531685 1176454840936446489519031249908951962634739461510029371048531686 [(2,0,3),(11,0,1),(17,0,2),(19,0,1),(1447,0,1),(4385879211737,119,1)] 2801562052621145249915 265053358722687542397,
  .minus3 69379 2 [(2,0,1),(3,0,1),(31,0,1)] 0,
  .minus 303657619 2 [(2,0,1),(3,0,1),(11,0,1),(347,0,1)],
  .minus3 1016322841 11 [(2,0,3),(3,0,2),(5,0,1),(13,0,1)] 1882,
  .minus3 5740328341314036964913069892465748503359860254356658641 3 [(2,0,4),(5,0,1),(19,0,1),(303657619,122,1),(1016322841,123,1)] 451144881388638568312,
  .minus 1176454840936446489519031249908951962634739461510029371048535807 7 [(2,0,1),(7,0,1),(211,0,1),(69379,121,1),(5740328341314036964913069892465748503359860254356658641,124,1)],
  .minus3 53819 2 [(2,0,1),(71,0,1)] 94,
  .minus3 4059397 2 [(2,0,2),(3,0,4)] 216,
  .minus 284157791 7 [(2,0,1),(5,0,1),(7,0,1),(4059397,127,1)],
  .minus3 152198919322875317179264548252720166401307956830785127 5 [(2,0,1),(373,0,1),(9109,0,1),(9257,0,1),(53819,126,1),(284157791,128,1)] 478106521966507802134782,
  .minus 66967524502065139558876401231196873216575501005545455881 3 [(2,0,3),(5,0,1),(11,0,1),(152198919322875317179264548252720166401307956830785127,129,1)],
  .minus3 13959088084950317 3 [(2,0,2),(7,0,1),(11,0,1),(1123,0,1)] 316312,
  .plus3 4340189913955495987841341706262358411483327922027 2 4340189913955495987841341706262358411483327922024 4340189913955495987841341706262358411483327922025 [(2,0,2),(3,0,1),(7,0,1),(17,0,1),(89,0,1),(13959088084950317,131,1)] 1364638577091971016707 409449845800534671457,
  .minus 66967524502065139558876401231196873216575501005545460011 3 [(2,0,1),(3,0,1),(5,0,1),(31,0,1),(47,0,1),(353,0,1),(4340189913955495987841341706262358411483327922027,132,1)],
  .minus 47591 11 [(2,0,1),(5,0,1),(4759,0,1)],
  .minus 380729 3 [(2,0,3),(47591,134,1)],
  .minus 144153941 2 [(2,0,2),(5,0,1),(7,0,1),(163,0,1)],
  .minus 288307883 2 [(2,0,1),(144153941,136,1)],
  .minus 1024420487 5 [(2,0,1),(67,0,1),(2539,0,1)],
  .minus 1123389750249071 7 [(2,0,1),(5,0,1),(1024420487,138,1)],
  .minus3 18027576099088530609496063667851870391050667 2 [(2,0,1),(593,0,1),(1123389750249071,139,1)] 137019067755405806,
  .minus 4431132362423427229142780012157014443841071678064691693431686079 17 [(2,0,1),(997,0,1),(1123,0,1),(380729,135,1),(288307883,137,1),(18027576099088530609496063667851870391050667,140,1)],
  .minus3 164330291 2 [(2,0,1),(5,0,1),(263,0,1)] 1992,
  .minus3 74722740247 3 [(2,0,1),(3,0,4),(7,0,1),(11,0,1)] 2758,
  .minus 298890960989 2 [(2,0,2),(74722740247,143,1)],
  .minus3 744874640687145766805202411243502207 5 [(2,0,1),(3,0,1),(298890960989,144,1)] 735496021348,
  .minus 65323905120002142814026848892667663039656874946543 5 [(2,0,1),(13,0,1),(41,0,1),(53,0,1),(5443,0,1),(744874640687145766805202411243502207,145,1)],
  .minus 4431132362423427229142780012157014443841071678064691693431690219 2 [(2,0,1),(11,0,1),(29,0,1),(647,0,1),(164330291,142,1),(65323905120002142814026848892667663039656874946543,146,1)],
  .minus3 9894881719 3 [(2,0,1),(3,0,2),(137,0,1)] 331,
  .minus3 5621180947 3 [(2,0,1),(3,0,1),(6073,0,1)] 8514,
  .minus3 94678487 5 [(2,0,1),(7,0,2),(37,0,1)] 728,
  .minus 160764070927 3 [(2,0,1),(3,0,1),(283,0,1),(94678487,150,1)],
  .minus 28949180716578739993770877100589645770683 2 [(2,0,1),(3,0,1),(5621180947,149,1),(160764070927,151,1)],
  .minus 5253878364620911217509459819280396002108200691483 2 [(2,0,1),(3,0,1),(17,0,1),(41,0,1),(28949180716578739993770877100589645770683,152,1)],
  .minus 2851850113048367731330763402094799105035406107577865413429453621717 2 [(2,0,2),(3,0,1),(41,0,1),(43,0,1),(2593,0,1),(9894881719,148,1),(5253878364620911217509459819280396002108200691483,153,1)],
  .minus3 337751 7 [(2,0,1),(5,0,3)] 100,
  .minus3 374008961 3 [(2,0,7),(5,0,1),(13,0,1)] 3352,
  .minus3 251674894741245939719766117908780052699029 2 [(2,0,2),(13,0,1),(337751,155,1),(374008961,156,1)] 2534830896330478,
  .minus 217233125490737937189310076935913521131886057610923247 5 [(2,0,1),(251674894741245939719766117908780052699029,157,1)],
  .minus 117305887764998486082227441545393301411218471109898553381 10 [(2,0,2),(3,0,3),(5,0,1),(217233125490737937189310076935913521131886057610923247,158,1)]
]
private noncomputable def certs_2 : List Cert := [
  .ecpp 597371200889896885490314914556933201725053646329674363935788359 0 3 966260837 97387326611040864072029513646259126724915911568189555791191474 5092423 117305887764998486082227441545393301411218471109898553381 159 491663539827075625917954662186776297716093536073806060852500707 45306033533236777747208988550628298841078975572211801704696269,
  .minus 2851850113048367731330763402094799105035406107577865413429453625867 2 [(2,0,1),(7,0,1),(11,0,1),(31,0,1),(597371200889896885490314914556933201725053646329674363935788359,160,1)],
  .minus 72923 2 [(2,0,1),(19,0,2)],
  .minus 15077 2 [(2,0,2),(3769,0,1)],
  .minus 1628317 5 [(2,0,2),(3,0,3),(15077,163,1)],
  .minus3 17235540841 11 [(2,0,3),(3,0,1),(5,0,1),(7,0,1),(127,0,1)] 54882,
  .minus3 13546431134140378750224587687305366893547250189876149923002863151 13 [(2,0,1),(5,0,2),(6571,0,1),(72923,162,1),(1628317,164,1),(17235540841,165,1)] 400672371077814234577443712,
  .minus3 40500365203 3 [(2,0,1),(3,0,3),(11,0,2)] 4170,
  .minus3 12249121 14 [(2,0,5),(3,0,1),(5,0,1)] 77,
  .minus 1469894521 17 [(2,0,3),(3,0,1),(5,0,1),(12249121,168,1)],
  .minus 4109825080717 2 [(2,0,2),(3,0,1),(233,0,1),(1469894521,169,1)],
  .minus3 30620329840604888786562372500873449 11 [(2,0,3),(3,0,1),(4109825080717,170,1)] 56684343869386,
  .minus 31245964419908127874249414895811295309969 11 [(2,0,4),(3,0,1),(7,0,1),(3037,0,1),(30620329840604888786562372500873449,171,1)],
  .minus 100277082938340208381261290156972143708248206305989709993359 6 [(2,0,1),(3,0,1),(89,0,1),(179,0,1),(829,0,1),(40500365203,167,1),(31245964419908127874249414895811295309969,172,1)],
  .minus 13546431134140378750224587687305366893547250189876149923002867311 7 [(2,0,1),(3,0,2),(5,0,1),(19,0,1),(79,0,1),(100277082938340208381261290156972143708248206305989709993359,173,1)],
  .minus 17959 6 [(2,0,1),(3,0,1),(41,0,1)],
  .minus3 3918983 5 [(2,0,1),(107,0,1)] 121,
  .minus 54865763 2 [(2,0,1),(7,0,1),(3918983,176,1)],
  .minus 658389157 2 [(2,0,2),(3,0,1),(54865763,177,1)],
  .minus3 444809693 2 [(2,0,2),(17,0,1),(47,0,1)] 1748,
  .minus 705909686799966934844557 2 [(2,0,2),(3,0,3),(53,0,1),(83,0,1),(444809693,179,1)],
  .minus 171281926405143977070683310481 21 [(2,0,4),(3,0,2),(5,0,1),(337,0,1),(705909686799966934844557,180,1)],
  .plus 2255403262704375670543890284031097090339 2 2255403262704375670543890284031097090336 2255403262704375670543890284031097090337 [(2,0,2),(5,0,1),(658389157,178,1),(171281926405143977070683310481,181,1)],
  .minus 61684007495175500155114149063937502698383424439918733945781 2 [(2,0,2),(3,0,2),(5,0,1),(7,0,1),(83,0,2),(113,0,1),(557,0,1),(2255403262704375670543890284031097090339,182,1)],
  .minus 4431132362423427229142780012157014443841071678066002171729123917 2 [(2,0,2),(17959,175,1),(61684007495175500155114149063937502698383424439918733945781,183,1)],
  .minus 4482250231 7 [(2,0,1),(3,0,1),(5,0,1),(7001,0,1)],
  .minus3 24944498011 3 [(2,0,1),(3,0,2),(5,0,1),(113,0,1)] 1782,
  .minus 449000964199 3 [(2,0,1),(3,0,2),(24944498011,186,1)],
  .minus 988700123166199 3 [(2,0,1),(3,0,1),(367,0,1),(449000964199,187,1)],
  .minus 3573685350853737066183813246434844394363228196627477 2 [(2,0,2),(19,0,1),(863,0,1),(4482250231,185,1),(988700123166199,188,1)],
  .minus 2070543260689743303827974821598898754272533331931207389123 2 [(2,0,1),(19,0,1),(79,0,1),(193,0,1),(3573685350853737066183813246434844394363228196627477,189,1)],
  .minus 4431132362423427229142780012157014443841071678066002171729128087 5 [(2,0,1),(7,0,1),(71,0,1),(2153,0,1),(2070543260689743303827974821598898754272533331931207389123,190,1)],
  .minus3 19391 11 [(2,0,1),(5,0,1),(7,0,1)] 66,
  .minus3 33993097 5 [(2,0,3),(3,0,1),(71,0,1)] 1204,
  .minus3 41609 3 [(2,0,3),(7,0,1)] 13,
  .minus 183518907823 3 [(2,0,1),(3,0,3),(41609,194,1)],
  .minus3 55434341567667012711722856393012784043807113673065068002014110589 2 [(2,0,2),(3,0,2),(19391,192,1),(33993097,193,1),(183518907823,195,1)] 4257753907913577320808222,
  .minus 15877 5 [(2,0,2),(3,0,4)],
  .minus 27479 7 [(2,0,1),(11,0,1),(1249,0,1)],
  .minus 54959 7 [(2,0,1),(27479,198,1)],
  .minus 109919 17 [(2,0,1),(54959,199,1)],
  .minus 28359103 5 [(2,0,1),(3,0,1),(43,0,1),(109919,200,1)],
  .minus 139703803 2 [(2,0,1),(3,0,1),(7,0,2),(317,0,1)],
  .minus 6426374939 2 [(2,0,1),(23,0,1),(139703803,202,1)],
  .minus3 55434341567667012711722856393012784043807113673065068002014114769 3 [(2,0,4),(883,0,1),(15877,197,1),(28359103,201,1),(6426374939,203,1)] 4383304795373969752467542,
  .minus 666089 3 [(2,0,3),(139,0,1)],
  .minus 1588859 2 [(2,0,1),(631,0,1)],
  .minus 1944763417 29 [(2,0,3),(3,0,2),(17,0,1),(1588859,206,1)],
  .minus 7779053669 2 [(2,0,2),(1944763417,207,1)],
  .minus3 132363750690282340048851652703979472072217795480294212171035173 2 [(2,0,2),(433,0,1),(439,0,1),(666089,205,1),(7779053669,208,1)] 35258678955238849106,
  .minus3 19866240451 2 [(2,0,1),(3,0,2),(5,0,2),(7,0,1)] 433,
  .minus 2890001 3 [(2,0,4),(5,0,4)],
  .minus 667276983791611 7 [(2,0,1),(3,0,1),(5,0,1),(19,0,1),(2890001,211,1)],
  .minus 2568484192710072613485744360089484417454521022713136081 11 [(2,0,4),(3,0,2),(5,0,1),(643,0,1),(19866240451,210,1),(667276983791611,212,1)],
  .minus 84631554149796892614355276664948511555126467698397833868951 11 [(2,0,1),(5,0,2),(659,0,1),(2568484192710072613485744360089484417454521022713136081,213,1)],
  .plus 132363750690282340048851652703979472072217795480294212171039363 2 132363750690282340048851652703979472072217795480294212171039360 132363750690282340048851652703979472072217795480294212171039361 [(2,0,2),(17,0,1),(23,0,1),(84631554149796892614355276664948511555126467698397833868951,214,1)],
  .minus 35381 3 [(2,0,2),(5,0,1),(29,0,1)],
  .minus 3608863 6 [(2,0,1),(3,0,1),(17,0,1),(35381,216,1)],
  .minus3 23869 2 [(2,0,2),(3,0,3)] 4,
  .minus3 288640920173467 7 [(2,0,1),(3,0,1),(7,0,1),(1831,0,1)] 4447,
  .plus 23701482476878364545051197717358844504657637127850417 3 2 1 [(2,0,1),(3,0,3),(7,0,1),(233,0,1),(769,0,1),(23869,218,1),(288640920173467,219,1)]
]
private noncomputable def certs_3 : List Cert := [
  .minus 711312412644919163014235288156010343408071673063212817631863237 2 [(2,0,2),(3,0,3),(7,0,1),(11,0,1),(3608863,217,1),(23701482476878364545051197717358844504657637127850417,220,1)],
  .minus3 162529 7 [(2,0,5),(3,0,1)] 60,
  .minus3 2119919 7 [(2,0,1),(71,0,1)] 0,
  .minus3 49800894427 2 [(2,0,1),(3,0,2),(17,0,2)] 1730,
  .minus3 24577118912128097012101830494834496489079060466929 7 [(2,0,4),(3,0,1),(197,0,1),(2647,0,1),(49800894427,224,1)] 1095746525578040740,
  .minus 711312412644919163014235288156010343408071673063212817631867437 2 [(2,0,2),(3,0,1),(7,0,1),(162529,222,1),(2119919,223,1),(24577118912128097012101830494834496489079060466929,225,1)],
  .minus3 392059 2 [(2,0,1),(3,0,2),(23,0,1)] 118,
  .minus3 1494524279 19 [(2,0,1),(13,0,1),(61,0,1)] 233,
  .plus3 8287777971541607772034342295265214896183798152933 2 4735873126595204441162481311580122797819313230249 7103809689892806661743721967370184196728969845372 [(2,0,1),(3,0,1),(7,0,1),(71,0,1),(157,0,1),(2957,0,1),(1494524279,228,1)] 1858162445739802039 210842795028584483,
  .minus 18933976633096432848989010911329535721261882714017577909761554747 2 [(2,0,1),(3,0,5),(13,0,1),(17,0,1),(227,0,1),(239,0,1),(392059,227,1),(8287777971541607772034342295265214896183798152933,229,1)],
  .minus 67217 3 [(2,0,4),(4201,0,1)],
  .minus3 463687957 5 [(2,0,2),(3,0,3),(31,0,1)] 1228,
  .minus 727566302099572109 2 [(2,0,2),(19,0,1),(463687957,232,1)],
  .minus 765784696253678142934532583021151 15 [(2,0,1),(3,0,1),(5,0,2),(151,0,1),(2711,0,1),(727566302099572109,233,1)],
  .minus 935494819119800568170836525511184407508377 5 [(2,0,3),(7,0,1),(37,0,1),(765784696253678142934532583021151,234,1)],
  .minus 1298575246068103625731660963116026020051231345883219893 7 [(2,0,2),(3,0,1),(11,0,1),(31,0,1),(2677,0,1),(935494819119800568170836525511184407508377,235,1)],
  .plus 18933976633096432848989010911329535721261882714017577909761558957 2 3 2 [(2,0,1),(3,0,4),(13,0,1),(103,0,1),(67217,231,1),(1298575246068103625731660963116026020051231345883219893,236,1)],
  .minus 27183913 15 [(2,0,3),(3,0,1),(7,0,1),(43,0,1)],
  .minus3 1376033 3 [(2,0,5),(7,0,1)] 94,
  .minus 1081561939 3 [(2,0,1),(3,0,1),(131,0,1),(1376033,239,1)],
  .minus3 40097191995235068136178209877231683120507360377722635915267108669787 2 [(2,0,1),(13,0,1),(199,0,1),(367,0,1),(27183913,238,1),(1081561939,240,1)] 45309124363357488719792,
  .minus3 11087 5 [(2,0,1),(23,0,1)] 10,
  .minus 42331 3 [(2,0,1),(3,0,1),(5,0,1),(17,0,1)],
  .minus 253987 3 [(2,0,1),(3,0,1),(42331,243,1)],
  .minus 104233 7 [(2,0,3),(3,0,1),(43,0,1)],
  .minus3 8801917 2 [(2,0,2),(3,0,1),(23,0,1)] 149,
  .minus 210237239 7 [(2,0,1),(107,0,1),(109,0,1)],
  .plus3 1372329695633691936150805469895785040974605851523073207 5 686164847816845968075402734947892520487302925761536602 686164847816845968075402734947892520487302925761536603 [(2,0,3),(3,0,2),(83,0,1),(104233,245,1),(8801917,246,1),(210237239,247,1)] 465992697320464622764879 686671330180044280045625,
  .plus 40097191995235068136178209877231683120507360377722635915267108674007 3 40097191995235068136178209877231683120507360377722635915267108674005 40097191995235068136178209877231683120507360377722635915267108674006 [(2,0,3),(1297,0,1),(11087,242,1),(253987,244,1),(1372329695633691936150805469895785040974605851523073207,248,1)],
  .minus3 4649544227 2 [(2,0,1),(19,0,1),(883,0,1)] 4352,
  .minus 39723162197 2 [(2,0,2),(149,0,1),(821,0,1)],
  .minus 1121725314146511160844390072789 2 [(2,0,2),(43,0,1),(167,0,1),(39723162197,251,1)],
  .minus 54136585525927748995812270958459500922101931393 5 [(2,0,7),(3,0,3),(281,0,1),(5981,0,1),(1121725314146511160844390072789,252,1)],
  .minus 43074202244504717941446348148366680920982929406860868339575587 3 [(2,0,1),(3,0,3),(3169,0,1),(4649544227,250,1),(54136585525927748995812270958459500922101931393,253,1)],
  .minus 572649231607 3 [(2,0,1),(3,0,1),(17,0,1),(73,0,1),(467,0,1)],
  .minus3 153278743481 3 [(2,0,3),(5,0,1),(67,0,1),(127,0,1)] 109982,
  .minus 28509846287467 2 [(2,0,1),(3,0,1),(31,0,1),(153278743481,256,1)],
  .minus 456157540599473 3 [(2,0,4),(28509846287467,257,1)],
  .plus3 21537101122252358970723174074183340460491464703430434169789909 2 3 2 [(2,0,1),(5,0,1),(572649231607,255,1),(456157540599473,258,1)] 1928875517076848692017419651 683307134083422503974011459,
  .plus 43074202244504717941446348148366680920982929406860868339579817 5 21537101122252358970723174074183340460491464703430434169789910 21537101122252358970723174074183340460491464703430434169789909 [(2,0,1),(21537101122252358970723174074183340460491464703430434169789909,259,1)],
  .minus 647609 3 [(2,0,3),(13,0,2)],
  .minus3 1287343 5 [(2,0,1),(3,0,2),(7,0,1)] 0,
  .minus 2866592153 3 [(2,0,3),(8011,0,1)],
  .minus3 976255548223069657673227301236496293234904039899965479 11 [(2,0,1),(37,0,1),(647609,261,1),(1287343,262,1),(2866592153,263,1)] 118639986258418685124826,
  .minus 7761849872964604544962500815026473206792985368403002285987781659 2 [(2,0,1),(31,0,1),(4007,0,1),(976255548223069657673227301236496293234904039899965479,264,1)],
  .plus 1148753781198761472654450120623918034605361834523644338326191685531 2 1148753781198761472654450120623918034605361834523644338326191685528 1148753781198761472654450120623918034605361834523644338326191685529 [(2,0,2),(37,0,1),(7761849872964604544962500815026473206792985368403002285987781659,265,1)],
  .minus3 12855339083 2 [(2,0,1),(43,0,1),(383,0,1)] 27970,
  .minus 60017 3 [(2,0,4),(11,0,2)],
  .minus3 434867 2 [(2,0,1),(103,0,1)] 50,
  .minus3 4161769 11 [(2,0,3),(3,0,1),(13,0,1)] 234,
  .comb 1148753781198761472654450120623918034605361834523644338326191689771 6 [(2,0,1),(5,0,1),(41,0,1),(79,0,1),(631,0,1),(2221,0,1),(12855339083,267,1)] 2 1148753781198761472654450120623918034605361834523644338326191689768 1148753781198761472654450120623918034605361834523644338326191689769 [(2,0,2),(3,0,2),(7,0,1),(353,0,1),(60017,268,1),(434867,269,1),(4161769,270,1)],
  .minus3 76722881 6 [(2,0,6),(5,0,1),(13,0,1)] 1802,
  .minus3 4024879 3 [(2,0,1),(3,0,1),(11,0,1),(13,0,1)] 400,
  .minus 1376508619 2 [(2,0,1),(3,0,2),(19,0,1),(4024879,273,1)],
  .minus3 13839038551858866803374003953871259030065395808580736563207820297173 2 [(2,0,2),(607,0,1),(1741,0,1),(7687,0,1),(76722881,272,1),(1376508619,274,1)] 55303193688528491190917866,
  .minus3 14341 2 [(2,0,2),(3,0,1),(5,0,1)] 58,
  .minus3 1118947 2 [(2,0,1),(3,0,1),(43,0,1)] 208,
  .minus3 827588219 2 [(2,0,1),(883,0,1)] 632,
  .minus 7517811381397 2 [(2,0,2),(3,0,1),(757,0,1),(827588219,278,1)],
  .minus3 13839038551858866803374003953871259030065395808580736563207820301423 3 [(2,0,1),(3,0,1),(14341,276,1),(1118947,277,1),(7517811381397,279,1)] 224887347361569306473784,
  .minus 70589 2 [(2,0,2),(7,0,1),(2521,0,1)],
  .minus 141179 2 [(2,0,1),(70589,281,1)],
  .minus3 250721 6 [(2,0,5),(5,0,1)] 126,
  .minus3 11719 6 [(2,0,1),(3,0,3)] 0,
  .minus 1101587 2 [(2,0,1),(47,0,1),(11719,284,1)],
  .minus 2221602359191 3 [(2,0,1),(3,0,1),(5,0,1),(73,0,1),(1237,0,1)],
  .minus3 5838904049274900306176584279151609814120293 2 [(2,0,2),(41,0,1),(877,0,1),(2221602359191,286,1)] 147495012240962542,
  .minus 8062345567043382849012711722856393012784807673064007533167016229 6 [(2,0,2),(3,0,1),(13,0,1),(227,0,1),(141179,282,1),(250721,283,1),(1101587,285,1),(5838904049274900306176584279151609814120293,287,1)],
  .minus3 7423751 11 [(2,0,1),(5,0,4)] 938,
  .minus 379999 3 [(2,0,1),(3,0,3),(31,0,1)],
  .minus 145465183427 2 [(2,0,1),(1571,0,1),(2837,0,1)],
  .minus 12510005774723 2 [(2,0,1),(43,0,1),(145465183427,291,1)],
  .minus 78938538986721404736861132551842399913 5 [(2,0,3),(23,0,1),(41,0,1),(157,0,1),(379999,290,1),(12510005774723,292,1)],
  .minus 460455918132210705642156251121356591878120823 5 [(2,0,1),(59,0,1),(78938538986721404736861132551842399913,293,1)],
  .minus 8062345567043382849012711722856393012784807673064007533167020489 7 [(2,0,3),(3,0,3),(41,0,1),(139,0,1),(277,0,1),(6917,0,1),(7423751,289,1),(460455918132210705642156251121356591878120823,294,1)],
  .minus3 5830435109 2 [(2,0,2),(661,0,1)] 19,
  .minus3 48658732937 3 [(2,0,3),(11,0,1),(17,0,1),(19,0,1)] 6448,
  .minus3 18313453 5 [(2,0,2),(3,0,5)] 372,
  .minus 14248624977223261 2 [(2,0,2),(3,0,1),(5,0,1),(13,0,1),(41,0,1),(18313453,298,1)]
]
private noncomputable def certs_4 : List Cert := [
  .plus 924084535367517047447011342336781560652907097 5 462042267683758523723505671168390780326453550 462042267683758523723505671168390780326453549 [(2,0,1),(17,0,1),(48658732937,297,1),(14248624977223261,299,1)],
  .plus 565895900002879922928066158409719126815812229428954127 3 565895900002879922928066158409719126815812229428954125 565895900002879922928066158409719126815812229428954126 [(2,0,4),(7,0,1),(17,0,1),(924084535367517047447011342336781560652907097,300,1)],
  .minus 6598838646831888607502022022933564007631469997628274326422489687 5 [(2,0,1),(5830435109,296,1),(565895900002879922928066158409719126815812229428954127,301,1)],
  .minus 2375581912859479898700727928256083042747329199146178757512096287321 21 [(2,0,3),(3,0,2),(5,0,1),(6598838646831888607502022022933564007631469997628274326422489687,302,1)],
  .minus3 1452527 5 [(2,0,1),(389,0,1)] 310,
  .minus3 540401905493 2 [(2,0,2),(31,0,1),(3253,0,1)] 129594,
  .minus 1080803810987 2 [(2,0,1),(540401905493,305,1)],
  .minus 1153953959 7 [(2,0,1),(61,0,1),(1399,0,1)],
  .minus3 12726162953064975043697131284359 19 [(2,0,1),(19,0,1),(1153953959,307,1)] 21402995478,
  .minus 9007196699214885916444038043911435657200461081 43 [(2,0,3),(3,0,1),(5,0,1),(7,0,1),(29,0,1),(233,0,1),(12726162953064975043697131284359,308,1)],
  .plus 2375581912859479898700727928256083042747329199146178757512096291591 11 475116382571895979740145585651216608549465839829235751502419258317 475116382571895979740145585651216608549465839829235751502419258318 [(2,0,3),(3,0,1),(7,0,1),(1452527,304,1),(1080803810987,306,1),(9007196699214885916444038043911435657200461081,309,1)],
  .minus3 9304769415262477982912711 7 [(2,0,1),(5,0,1),(13,0,1),(839,0,1),(8803,0,1)] 359651060,
  .minus 25867258974429688792497336581 2 [(2,0,2),(5,0,1),(139,0,1),(9304769415262477982912711,311,1)],
  .minus 29483435765810056541122665781820845289 3 [(2,0,3),(25867258974429688792497336581,312,1)],
  .minus 4333701762678572000028332156439900661027348943 5 [(2,0,1),(17,0,1),(31,0,1),(29483435765810056541122665781820845289,313,1)],
  .minus 35168353835084676780277917829410934815892462969756213 2 [(2,0,2),(3,0,2),(173,0,1),(1303,0,1),(4333701762678572000028332156439900661027348943,314,1)],
  .minus 6136013517095132727311298111679468181061069046837440379321739 2 [(2,0,1),(29,0,1),(35168353835084676780277917829410934815892462969756213,315,1)],
  .ecpp 3188008774901395874403676113009852829026382215726628173612593490287 794136616249112414322253410048417135567589888465119586424961815979 529424410832741609548168940032278090378393258976746390949974543986 208645301 561440512612712686110019341892884492368853373346594132280707889179 519557 6136013517095132727311298111679468181061069046837440379321739 316 2906835666166440017983526073150252309259168909175625608934917362713 2572356166439103702496063259414939226916432775384742097402663352697,
  .minus 11509140277 2 [(2,0,2),(3,0,2),(9157,0,1)],
  .minus3 5557309 2 [(2,0,2),(3,0,1),(31,0,1)] 57,
  .minus 100031563 2 [(2,0,1),(3,0,2),(5557309,319,1)],
  .minus 3601136269 2 [(2,0,2),(3,0,2),(100031563,320,1)],
  .plus3 221665072436635366590852554742582461021330845883891 2 221665072436635366590852554742582461021330845883888 221665072436635366590852554742582461021330845883889 [(2,0,2),(3,0,1),(673,0,1),(1163,0,1),(1721,0,1),(3601136269,321,1)] 14284338475151001265 43925507610359358947,
  .plus 3188008774901395874403676113009852829026382215726628173612593494567 3 3188008774901395874403676113009852829026382215726628173612593494565 3188008774901395874403676113009852829026382215726628173612593494566 [(2,0,3),(181,0,1),(863,0,1),(11509140277,318,1),(221665072436635366590852554742582461021330845883891,322,1)],
  .minus 447541 2 [(2,0,2),(3,0,1),(5,0,1),(7459,0,1)],
  .minus 179016401 3 [(2,0,4),(5,0,2),(447541,324,1)],
  .minus 5120681 6 [(2,0,3),(5,0,1),(313,0,1)],
  .minus3 87347043037 2 [(2,0,2),(3,0,5),(11,0,1)] 692,
  .minus3 4239647531997248641932079869786901380524254178284193 3 [(2,0,5),(6131,0,1),(5120681,326,1),(87347043037,327,1)] 44011811290279133977130,
  .minus 201012262345567143382849812760746856393784113673066028015181736051 2 [(2,0,1),(5,0,2),(5297,0,1),(179016401,325,1),(4239647531997248641932079869786901380524254178284193,328,1)],
  .minus3 1728409 13 [(2,0,3),(3,0,1),(11,0,1)] 210,
  .minus3 8427721 17 [(2,0,3),(3,0,1),(5,0,1),(7,0,1)] 792,
  .minus 4938644507 2 [(2,0,1),(293,0,1),(8427721,331,1)],
  .minus3 1217329017647839062635653127552275385842267482505680594017 3 [(2,0,5),(691,0,1),(1728409,330,1),(4938644507,332,1)] 103278592517525859354,
  .minus 1029860348930071846989762545909224976422558290199805782538383 5 [(2,0,1),(3,0,2),(47,0,1),(1217329017647839062635653127552275385842267482505680594017,333,1)],
  .ecpp 201012262345567143382849812760746856393784113673066028015181740341 78759190509666658518426534824386195195225354480090198111211559069 105012254012888878024568713099181593593633805973453597481615412092 661422878 34401459719038715737654830870113628736363551261728266531765577895 195184 1029860348930071846989762545909224976422558290199805782538383 334 182092866243371327967736160869907966478955854482681638174593039027 23770894409529357182100340278167585063693324427756446125394415285,
  .minus 10007 5 [(2,0,1),(5003,0,1)],
  .minus 105691 2 [(2,0,1),(3,0,1),(5,0,1),(13,0,1)],
  .minus 2470457580323 2 [(2,0,1),(1117,0,1),(105691,337,1)],
  .minus 138345624498089 3 [(2,0,3),(7,0,1),(2470457580323,338,1)],
  .minus3 2008075857257575200695941505746299430046651149301460005641534017931 12 [(2,0,1),(3,0,2),(5,0,1),(37,0,1),(59,0,1),(10007,336,1),(138345624498089,339,1)] 73551792558686661829732,
  .minus3 2302290373783219 2 [(2,0,1),(3,0,1),(7,0,1),(13,0,1),(1511,0,1)] 464410
]
private noncomputable def certs_5 : List Cert := [
  .minus3 2008075857257575200695941505746299430046651149301460005641534022231 7 [(2,0,1),(5,0,1),(29,0,1),(73,0,1),(547,0,1),(2302290373783219,341,1)] 7198846751725621710432,
  .minus 13649 3 [(2,0,4),(853,0,1)],
  .minus 43591 11 [(2,0,1),(3,0,1),(5,0,1),(1453,0,1)],
  .minus3 53569 7 [(2,0,6)] 0,
  .minus3 189558084883 2 [(2,0,1),(3,0,1),(53569,345,1)] 268348,
  .minus3 944699809613534742479407517169271744220998804672126842607837828343 5 [(2,0,1),(31,0,1),(67,0,1),(4201,0,1),(13649,343,1),(43591,344,1),(189558084883,346,1)] 1819877448326177420142419358,
  .minus3 14479 3 [(2,0,1),(3,0,1),(19,0,1)] 12,
  .minus 144791 11 [(2,0,1),(5,0,1),(14479,348,1)],
  .minus3 117098326669 6 [(2,0,2),(3,0,1),(41,0,1),(97,0,1)] 19732,
  .minus3 1044163552213 2 [(2,0,2),(3,0,4),(11,0,1),(151,0,1)] 325740,
  .minus 11800554941104192013911 17 [(2,0,1),(3,0,1),(5,0,1),(23,0,1),(1044163552213,351,1)],
  .minus 37469830082290496734091041861 6 [(2,0,2),(3,0,1),(5,0,1),(11,0,1),(17,0,1),(283,0,1),(11800554941104192013911,352,1)],
  .minus 7194207375799775372945480037313 7 [(2,0,6),(3,0,1),(37469830082290496734091041861,353,1)],
  .minus 693123059062079686636596207081954896477472601 7 [(2,0,3),(3,0,1),(5,0,2),(31,0,1),(47,0,1),(3041,0,1),(7194207375799775372945480037313,354,1)],
  .minus 944699809613534742479407517169271744220998804672126842607837832653 6 [(2,0,2),(3,0,2),(7,0,1),(11,0,1),(29,0,1),(144791,349,1),(117098326669,350,1),(693123059062079686636596207081954896477472601,355,1)],
  .minus 81929 3 [(2,0,3),(7,0,2)],
  .minus 163859 2 [(2,0,1),(81929,357,1)],
  .minus3 6142795777 5 [(2,0,13)] 4380,
  .minus 1474270986481 7 [(2,0,4),(3,0,1),(5,0,1),(6142795777,359,1)],
  .plus3 11043464997379825777616765979141877014972598668235196453354673409 11 6393584998483057029146548724766349850773609755294061104573758291 4068644999034672654911440097578586268674115298823493430183300730 [(2,0,1),(5,0,1),(19,0,1),(83,0,1),(149,0,1),(163859,358,1),(1474270986481,360,1)] 322735102177120535744713 244895211727501461556957,
  .minus 1023016171 2 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(367,0,1)],
  .minus3 4037308213 2 [(2,0,2),(3,0,1),(7,0,1),(41,0,1)] 1312,
  .minus3 2101024212769 19 [(2,0,5),(3,0,6)] 18400,
  .minus 2359768033882494694321 26 [(2,0,4),(3,0,1),(5,0,1),(37,0,1),(2101024212769,364,1)],
  .minus 12780503671507591264442537 3 [(2,0,3),(677,0,1),(2359768033882494694321,365,1)],
  .plus 160472004099449315916340494571 2 160472004099449315916340494568 160472004099449315916340494569 [(2,0,2),(43,0,1),(73,0,1),(12780503671507591264442537,366,1)],
  .plus 320944008198898631832680989141 2 3 2 [(2,0,1),(160472004099449315916340494571,367,1)],
  .minus 159273825759304416847511337629825839547 2 [(2,0,1),(13,0,1),(41,0,1),(320944008198898631832680989141,368,1)],
  .minus 27852213910529563374124307611327644561583891 2 [(2,0,1),(3,0,2),(5,0,1),(29,0,1),(67,0,1),(159273825759304416847511337629825839547,369,1)],
  .minus 11043464997379825777616765979141877014972598668235196453354677729 7 [(2,0,5),(3,0,1),(1023016171,362,1),(4037308213,363,1),(27852213910529563374124307611327644561583891,370,1)],
  .minus 110161 22 [(2,0,4),(3,0,4)],
  .minus 5067407 5 [(2,0,1),(23,0,1),(110161,372,1)],
  .minus 8659037 2 [(2,0,2),(37,0,1),(41,0,1)],
  .minus3 10081303 3 [(2,0,1),(3,0,1),(7,0,1),(11,0,1)] 106,
  .minus 3790569929 3 [(2,0,3),(47,0,1),(10081303,375,1)],
  .minus3 3573422417 3 [(2,0,4),(19,0,1),(23,0,1)] 656,
  .minus 213319024605233 3 [(2,0,4),(7,0,1),(13,0,1),(41,0,1),(3573422417,377,1)],
  .plus 67155203345538273673124274371388811273632227086083333017287 3 67155203345538273673124274371388811273632227086083333017285 67155203345538273673124274371388811273632227086083333017286 [(2,0,3),(8659037,374,1),(3790569929,376,1),(213319024605233,378,1)],
  .plus 3403027475196040667791056598194962619696828629616082843151312648089 13 1923450312067327333968858077240631045915598790652568563520307148922 887746297877228000293319112572598944268737903378108567778603299502 [(2,0,1),(5,0,1),(5067407,373,1),(67155203345538273673124274371388811273632227086083333017287,379,1)],
  .minus3 930077348759599 15 [(2,0,1),(3,0,1),(13,0,1),(3947,0,1)] 264810,
  .plus3 3403027475196040667791056598194962619696828629616082843151312652419 2 3403027475196040667791056598194962619696828629616082843151312652416 3403027475196040667791056598194962619696828629616082843151312652417 [(2,0,2),(3,0,4),(5,0,1),(317,0,1),(743,0,1),(930077348759599,381,1)] 233378118049178181399049 121502399760551140152731,
  .minus3 7366357951 6 [(2,0,1),(3,0,1),(5,0,2),(7,0,1),(19,0,1)] 10140,
  .minus 343023240187 2 [(2,0,1),(3,0,2),(11,0,1),(17,0,1),(2971,0,1)],
  .minus 7178790370633537 5 [(2,0,6),(3,0,1),(109,0,1),(343023240187,384,1)],
  .minus3 2163419281750260933028514624993141654059319955253732691999508315907 3 [(2,0,1),(3,0,1),(167,0,1),(7366357951,383,1),(7178790370633537,385,1)] 48576775937483842450379115310,
  .ecpp 2163419281750260933028514624993141713507939100037953176974363034619 323005905822278984816433258400355596218879435614511679093888690797 430674541096371979755244344533807461625172580819348905458518254396 658799963 1880702876014235585341799705941047262166008022422624001345673279197 1 2163419281750260933028514624993141654059319955253732691999508315907 386 451586328520074326099904559692836925142453561721511854709820827263 1555000237462027342233653597715991671936820121580142393470056959452,
  .minus3 268016168250497 3 [(2,0,7),(29,0,1),(113,0,1)] 129852,
  .plus3 2234383295206003607606083848005806115743967508095052029429029 2 1276790454403430632917762198860460637567981433197172588245161 1915185681605145949376643298290690956351972149795758882367740 [(2,0,1),(5,0,1),(7,0,1),(11,0,2),(13,0,1),(17,0,1),(607,0,1),(268016168250497,388,1)] 103371243967129166354281 201155450924746930015449,
  .plus 2163419281750260933028514624993141713507939100037953176974363038959 3 2069357573848075675070753119558657291181506965253694343192868993788 1222802202728408353450899570648297490243617752195364839159422587238 [(2,0,4),(5,0,1),(7,0,2),(13,0,1),(19,0,1),(2234383295206003607606083848005806115743967508095052029429029,389,1)],
  .minus3 923107 2 [(2,0,1),(3,0,1),(137,0,1)] 300,
  .minus3 27248621 2 [(2,0,2),(5,0,1),(7,0,1),(17,0,1)] 1928,
  .minus3 33138133921 19 [(2,0,5),(3,0,2),(5,0,1),(73,0,1)] 105000,
  .minus 1723182963893 2 [(2,0,2),(13,0,1),(33138133921,393,1)],
  .minus 425994953235844103 10 [(2,0,1),(11,0,1),(17,0,1),(661,0,1),(1723182963893,394,1)],
  .minus 347472602671075127507265274423453 2 [(2,0,2),(3,0,1),(13,0,1),(1913,0,1),(4229,0,1),(425994953235844103,395,1)],
  .minus 18445320093407431273405410468319527672251651 2 [(2,0,1),(5,0,2),(347472602671075127507265274423453,396,1)],
  .plus 1341779206901145490697358296829047848249726629513282240507323 2 191682743843020784385336899547006835464246661359040320072476 383365487686041568770673799094013670928493322718080640144950 [(2,0,2),(3,0,1),(241,0,1),(923107,391,1),(27248621,392,1),(18445320093407431273405410468319527672251651,397,1)],
  .minus3 16287211 2 [(2,0,1),(3,0,3),(5,0,1)] 108,
  .minus3 11168903461 10 [(2,0,2),(3,0,1),(5,0,1),(11,0,1),(13,0,1)] 6156,
  .minus3 8306922480415464012031960749131992357154027 2 [(2,0,1),(241,0,1),(16287211,399,1),(11168903461,400,1)] 45321685013760661522,
  .minus 37271644636142930297148841578542882862770257983251969137457 3 [(2,0,4),(13,0,1),(433,0,1),(8306922480415464012031960749131992357154027,401,1)]
]
private noncomputable def certs_6 : List Cert := [
  .ecpp 1341779206901145490697358296829047848249726629513282240511673 26057570306239960504661785562417884356348154396964211530741 52115140612479921009323571124835768712696308793928423061482 745799840 309344519132382661142310486601008379134900275797501578018650 36 37271644636142930297148841578542882862770257983251969137457 402 272214523998008973528617889797335557364317234329153875116520 661886380582944849278872092406960512644207319466353063818288,
  .minus3 2361849097 5 [(2,0,3),(3,0,1),(79,0,1)] 0,
  .minus3 318185179315011667 2 [(2,0,1),(3,0,4),(7,0,1),(19,0,1),(2213,0,1)] 45464794,
  .minus 123455849574224526797 2 [(2,0,2),(97,0,1),(318185179315011667,405,1)],
  .minus 34073814482485969395973 5 [(2,0,2),(3,0,1),(23,0,1),(123455849574224526797,406,1)],
  .plus 218038672796809646527331307535399 3 218038672796809646527331307535397 218038672796809646527331307535398 [(2,0,3),(5,0,2),(61,0,1),(34073814482485969395973,407,1)],
  .minus 1361592425854254479579597781676991404222354733 2 [(2,0,2),(661,0,1),(2361849097,404,1),(218038672796809646527331307535399,408,1)],
  .minus 15869811343693571870087383692924873950052861790006991597165846161 11 [(2,0,4),(3,0,1),(5,0,1),(29,0,1),(47,0,1),(1601,0,1),(1361592425854254479579597781676991404222354733,409,1)],
  .minus 37889 3 [(2,0,10)],
  .minus3 20876293 6 [(2,0,2),(3,0,4)] 279,
  .minus 42211864447 3 [(2,0,1),(3,0,1),(337,0,1),(20876293,412,1)],
  .minus 422118644471 17 [(2,0,1),(5,0,1),(42211864447,413,1)],
  .minus3 22353052562303 5 [(2,0,1),(7,0,1),(11,0,1),(101,0,1),(199,0,1)] 1031244,
  .minus 1351778500652711623 3 [(2,0,1),(3,0,1),(22353052562303,415,1)],
  .minus3 5512537805470039387836776342051072483986275949 2 [(2,0,2),(3,0,2),(31,0,1),(1351778500652711623,416,1)] 319571712140782682914,
  .minus 55125378054700393878367763420510724839862759491 2 [(2,0,1),(5,0,1),(5512537805470039387836776342051072483986275949,417,1)],
  .plus 15869811343693571870087383692924873950052861790006991597165850521 3 2 1 [(2,0,1),(3,0,2),(37889,411,1),(422118644471,414,1),(55125378054700393878367763420510724839862759491,418,1)],
  .minus3 193841 11 [(2,0,4),(5,0,1)] 20,
  .minus3 236377 10 [(2,0,3),(3,0,2)] 40,
  .minus 18313 10 [(2,0,3),(3,0,1),(7,0,1)],
  .minus 30971 2 [(2,0,1),(5,0,1),(19,0,1)],
  .minus 49969851923 2 [(2,0,1),(1579,0,1),(3943,0,1)],
  .plus3 9844579060903390800539073113571102872519384726357804503 3 9844579060903390800539073113571102872519384726357804501 9844579060903390800539073113571102872519384726357804502 [(2,0,3),(31,0,1),(18313,422,1),(30971,423,1),(49969851923,424,1)] 7006297277616508481949 22393980167394684443,
  .plus 13532226673484196301196896958038393451415297847491947284471395560129 3 2 1 [(2,0,1),(3,0,1),(5,0,1),(193841,420,1),(236377,421,1),(9844579060903390800539073113571102872519384726357804503,425,1)],
  .minus 556957 2 [(2,0,2),(3,0,6)],
  .minus 8911313 3 [(2,0,4),(556957,427,1)],
  .minus 213871513 5 [(2,0,3),(3,0,1),(8911313,428,1)],
  .minus 1083895937 3 [(2,0,7),(271,0,1)],
  .minus 8773053714079 3 [(2,0,1),(3,0,1),(19,0,1),(71,0,1),(1083895937,430,1)],
  .minus3 522105239269727611093396760599539525376989602015123755889 6 [(2,0,4),(11,0,1),(213871513,429,1),(8773053714079,431,1)] 197903181308458022931730,
  .plus 13532226673484196301196896958038393451415297847491947284471395564499 2 7732700956276683600683941118879081972237313055709684162555083179715 1933175239069170900170985279719770493059328263927421040638770794929 [(2,0,2),(5,0,3),(41,0,1),(157,0,1),(8053,0,1),(522105239269727611093396760599539525376989602015123755889,432,1)],
  .minus3 2819221 7 [(2,0,2),(3,0,1),(5,0,1),(19,0,1)] 192,
  .minus 1353226081 34 [(2,0,5),(3,0,1),(5,0,1),(2819221,434,1)],
  .minus3 36283531 2 [(2,0,1),(3,0,1),(5,0,1),(47,0,1)] 352,
  .minus 116179866263 5 [(2,0,1),(1601,0,1),(36283531,436,1)],
  .minus3 4799179572108120370963359438894501045773968995499761989061238475191 3 [(2,0,1),(3,0,1),(5,0,1),(17,0,1),(19,0,1),(1353226081,435,1),(116179866263,437,1)] 992555620004455136443486,
  .minus3 31249 23 [(2,0,4),(3,0,2)] 72,
  .minus 1812443 2 [(2,0,1),(29,0,1),(31249,439,1)],
  .minus 1783443913 7 [(2,0,3),(3,0,1),(41,0,1),(1812443,440,1)],
  .minus 149809288693 2 [(2,0,2),(3,0,1),(7,0,1),(1783443913,441,1)],
  .minus 280143369855911 7 [(2,0,1),(5,0,1),(11,0,1),(17,0,1),(149809288693,442,1)],
  .minus 31425644629 6 [(2,0,2),(3,0,3),(7,0,1),(1597,0,1)],
  .plus3 935230105240524806659381 2 3 2 [(2,0,1),(31425644629,444,1)] 47142211191 15709078067,
  .plus 6819793797851995096358136905146309 2 3897025027343997197918935374369321 5845537541015995796878403061553980 [(2,0,1),(5,0,1),(7,0,1),(11,0,2),(127,0,1),(6779,0,1),(935230105240524806659381,445,1)],
  .minus 122756288361335911734446464292633563 2 [(2,0,1),(3,0,2),(6819793797851995096358136905146309,446,1)]
]
private noncomputable def certs_7 : List Cert := [
  .ecpp 349684851476104118748495143362842592692072881 17841063850821638711657915477696050647554735 128455659725915798723936991439411564662394117 864593453 174805760550886523219578609058431315560725122 2848610496 122756288361335911734446464292633563 447 51625050060230707052807737364603529453085199 303418247081486792795897909559102024582120590,
  .minus 4799179572108120370963359438894501045773968995499761989061238479571 10 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(79,0,1),(2953,0,1),(280143369855911,443,1),(349684851476104118748495143362842592692072881,448,1)],
  .minus 35715749 2 [(2,0,2),(2917,0,1)],
  .minus 71431499 2 [(2,0,1),(35715749,450,1)],
  .minus 10083756533906772389 2 [(2,0,2),(7,0,1),(6823,0,1),(71431499,451,1)],
  .plus3 13563610311186800616923512818580759048725779065251361078736521784119 3 13563610311186800616923512818580759048725779065251361078736521784117 13563610311186800616923512818580759048725779065251361078736521784118 [(2,0,3),(5,0,1),(179,0,1),(10083756533906772389,452,1)] 56110703436262865452453 16088993346509624852787,
  .minus 1808920609 13 [(2,0,5),(3,0,1),(11,0,1),(103,0,1)],
  .minus 528272566639 3 [(2,0,1),(3,0,1),(907,0,1),(5569,0,1)],
  .minus 163764495658091 2 [(2,0,1),(5,0,1),(31,0,1),(528272566639,455,1)],
  .minus 273058504661071225188428617 10 [(2,0,3),(3,0,4),(7,0,2),(163764495658091,456,1)],
  .minus3 1874544720716762066715376896148342661831791185211069851703 3 [(2,0,1),(3,0,1),(273058504661071225188428617,457,1)] 596481031661390149136592004,
  .minus 13563610311186800616923512818580759048725779065251361078736521788509 2 [(2,0,2),(1808920609,454,1),(1874544720716762066715376896148342661831791185211069851703,458,1)],
  .minus 400429 6 [(2,0,2),(3,0,2),(7,0,2)],
  .minus3 718349 2 [(2,0,2),(47,0,1)] 60,
  .minus 7928939 2 [(2,0,1),(1607,0,1)],
  .minus3 13578959391206647044738099055418025427768182505216544830311771394757 2 [(2,0,2),(7,0,2),(97,0,1),(400429,460,1),(718349,461,1),(7928939,462,1)] 30963040196893888947782,
  .minus 11549 2 [(2,0,2),(2887,0,1)],
  .minus 23099 2 [(2,0,1),(11549,464,1)],
  .minus 12379 2 [(2,0,1),(3,0,1),(2063,0,1)],
  .minus 148549 6 [(2,0,2),(3,0,1),(12379,466,1)],
  .minus 874241763193 5 [(2,0,3),(3,0,2),(7,0,1),(148549,467,1)],
  .minus3 1635064830647 5 [(2,0,1),(13,0,1),(47,0,1),(61,0,1)] 19464,
  .minus 23713561987782738453269117857653644005662392143 3 [(2,0,1),(3,0,1),(17,0,1),(73,0,1),(401,0,1),(631,0,1),(719,0,1),(1635064830647,469,1)],
  .minus 13578959391206647044738099055418025427768182505216544830311771399157 6 [(2,0,2),(3,0,1),(17,0,1),(139,0,1),(23099,465,1),(874241763193,468,1),(23713561987782738453269117857653644005662392143,470,1)],
  .minus 92413 2 [(2,0,2),(3,0,2),(17,0,1)],
  .minus 1108957 13 [(2,0,2),(3,0,1),(92413,472,1)],
  .minus 20743 5 [(2,0,1),(3,0,1),(3457,0,1)],
  .minus 1866871 3 [(2,0,1),(3,0,2),(5,0,1),(20743,474,1)],
  .minus 111496519 3 [(2,0,1),(3,0,2),(7,0,1),(877,0,1)],
  .minus 148513363309 2 [(2,0,2),(3,0,2),(37,0,1),(111496519,476,1)],
  .minus3 16829470402607736477751142454232274968773640991872836139 2 [(2,0,1),(3,0,1),(7,0,1),(1866871,475,1),(148513363309,477,1)] 1112930674072062576,
  .minus 13495591563825410862205665424532676527639572838453437164521514089623 3 [(2,0,1),(3,0,3),(7,0,1),(1913,0,1),(1108957,473,1),(16829470402607736477751142454232274968773640991872836139,478,1)],
  .minus 23887 3 [(2,0,1),(3,0,2),(1327,0,1)],
  .minus 228469 6 [(2,0,2),(3,0,1),(79,0,1)],
  .minus 6397133 2 [(2,0,2),(7,0,1),(228469,481,1)],
  .minus 71823197 2 [(2,0,2),(67,0,1),(263,0,1)],
  .minus 521867349403 26 [(2,0,1),(3,0,1),(7,0,1),(173,0,1),(71823197,483,1)],
  .plus3 17033694267520662766829316390671922997242887483406838377612073 5 3097035321367393230332602980122167817680524996983061523202197 9291105964102179690997808940366503453041574990949184569606586 [(2,0,1),(271,0,1),(6199,0,1),(23887,480,1),(6397133,482,1),(521867349403,484,1)] 73797343723270049883397158083 194136786355146676252779947471,
  .minus 13388483694271240934727842683068131475832909561957774964803089379 2 [(2,0,1),(3,0,1),(131,0,1),(17033694267520662766829316390671922997242887483406838377612073,485,1)],
  .minus 13495591563825410862205665424532676527639572838453437164521514094033 15 [(2,0,4),(3,0,2),(7,0,1),(13388483694271240934727842683068131475832909561957774964803089379,486,1)],
  .minus3 8773413301 2 [(2,0,2),(3,0,2),(5,0,2),(53,0,1)] 40828,
  .minus3 314941772220377834395936022700331759813112051223216192182287 5 [(2,0,1),(3,0,2),(131,0,1),(491,0,1),(8419,0,1),(8773413301,488,1)] 20978262043131689610,
  .minus 12941 2 [(2,0,2),(5,0,1),(647,0,1)],
  .minus3 335896147 2 [(2,0,1),(3,0,4),(89,0,1)] 8878,
  .plus3 314941772220377834395936022700331759813112051223216192186707 2 314941772220377834395936022700331759813112051223216192186704 314941772220377834395936022700331759813112051223216192186705 [(2,0,2),(3,0,1),(31,0,1),(37,0,2),(569,0,1),(12941,490,1),(335896147,491,1)] 997240353011377868827 262356345872114759057,
  .minus3 82723 2 [(2,0,1),(3,0,1),(17,0,1)] 96,
  .minus 3805259 2 [(2,0,1),(23,0,1),(82723,493,1)],
  .minus 1489659307261453 5 [(2,0,2),(3,0,2),(31,0,1),(3805259,494,1)],
  .minus 10595231595727353395432540739948493 5 [(2,0,2),(3,0,2),(19,0,1),(1489659307261453,495,1)],
  .minus 324023401462149885158712392560061648916446613263702479 6 [(2,0,1),(3,0,1),(7573,0,1),(10595231595727353395432540739948493,496,1)],
  .minus 12687042317464054729922687704095371445445281372822424091526091 2 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(324023401462149885158712392560061648916446613263702479,497,1)],
  .minus 126870423174640547299226877040953714454452813728224240915260911 7 [(2,0,1),(5,0,1),(12687042317464054729922687704095371445445281372822424091526091,498,1)],
  .minus3 23021471173 2 [(2,0,2),(3,0,1),(7,0,1),(379,0,1)] 22734,
  .minus 98130371 2 [(2,0,1),(5,0,1),(13,0,1),(151,0,1)],
  .minus 89973787094709680411 2 [(2,0,1),(5,0,1),(3373,0,1),(98130371,501,1)],
  .minus 90873524965656777215111 7 [(2,0,1),(5,0,1),(101,0,1),(89973787094709680411,502,1)],
  .minus 1884626683099724157453576344892541 6 [(2,0,2),(3,0,1),(5,0,1),(67,0,1),(577,0,1),(8941,0,1),(90873524965656777215111,503,1)],
  .minus 131373556825515571567773899849769248029 2 [(2,0,2),(3,0,1),(37,0,1),(157,0,1),(1884626683099724157453576344892541,504,1)],
  .minus 1733006513314051410876321175786227911007379946681 3 [(2,0,3),(5,0,1),(7,0,2),(131373556825515571567773899849769248029,505,1)],
  .minus 126870423174640547299226877040953714454452813728224240915265341 2 [(2,0,2),(3,0,1),(5,0,1),(53,0,1),(23021471173,500,1),(1733006513314051410876321175786227911007379946681,506,1)],
  .minus 5481583 5 [(2,0,1),(3,0,1),(17,0,1),(61,0,1)]
]
private noncomputable def certs_8 : List Cert := [
  .minus3 25129691 2 [(2,0,1),(5,0,1),(67,0,1)] 656,
  .minus 50812235203 5 [(2,0,1),(3,0,1),(337,0,1),(25129691,509,1)],
  .plus3 3000923858472729929675927136633952365418116464310935756629 2 3 2 [(2,0,1),(5,0,1),(11,0,1),(103,0,1),(5481583,508,1),(50812235203,510,1)] 3146899444360347496569 8862277072735237601,
  .minus 544301567602066809184760312188393012134807128063788905665854763 2 [(2,0,1),(23,0,1),(3943,0,1),(3000923858472729929675927136633952365418116464310935756629,511,1)],
  .minus3 695743140504467591 7 [(2,0,1),(5,0,1),(53,0,1),(8221,0,1)] 3481632,
  .minus 544301567602066809184760312188393012134807128063788905665859203 7 [(2,0,1),(7,0,1),(131,0,1),(151,0,1),(541,0,1),(557,0,1),(1889,0,1),(695743140504467591,513,1)],
  .minus3 209021 3 [(2,0,2),(5,0,1),(7,0,1)] 92,
  .minus 91551199 3 [(2,0,1),(3,0,1),(73,0,1),(209021,515,1)],
  .minus3 327407 5 [(2,0,1),(127,0,1)] 18,
  .minus 140825567 5 [(2,0,1),(7,0,1),(29,0,1),(59,0,1)],
  .minus3 18259825682711345620016290400610553319884451 2 [(2,0,1),(5,0,2),(11,0,1),(17,0,1),(149,0,1),(327407,517,1),(140825567,518,1)] 31845998650732579536,
  .minus 31048499591924563725296703559875576622919484765919103569591 3 [(2,0,1),(3,0,1),(5,0,1),(83,0,1),(7459,0,1),(91551199,516,1),(18259825682711345620016290400610553319884451,519,1)],
  .minus 112457665521950769813024660293869338528214373822158993129058603 2 [(2,0,1),(1811,0,1),(31048499591924563725296703559875576622919484765919103569591,520,1)],
  .ecpp 13480975112109370482106144177387879808484153734669864460368192050327 1854762646600925359268835635648630407653596851434566069561810528861 3709525293201850718537671271297260815307193702869132139123621057722 190150444 11033571907926337035314102485333520031716750471974792732333598382779 119876 112457665521950769813024660293869338528214373822158993129058603 521 290430494515483826703812908655116052893347387852259349354256498590 3623735683667308562025771063974748550820903966096301589650553785604,
  .minus3 215503 5 [(2,0,1),(3,0,1),(7,0,2)] 144,
  .minus3 1621537 10 [(2,0,5),(3,0,1),(7,0,1)] 396,
  .minus 6486149 2 [(2,0,2),(1621537,524,1)],
  .minus 126218797 2 [(2,0,2),(3,0,1),(11,0,1),(503,0,1)],
  .minus 2235869557694093 2 [(2,0,2),(126218797,526,1)],
  .minus 4471739115388187 2 [(2,0,1),(2235869557694093,527,1)],
  .minus3 13480975112109370482106144177387879808484153734669864460368192054777 3 [(2,0,3),(647,0,1),(215503,523,1),(6486149,525,1),(4471739115388187,528,1)] 16529707654150150389958206222552,
  .minus3 993367 11 [(2,0,1),(3,0,2),(11,0,1)] 66,
  .minus3 872479913 3 [(2,0,3),(131,0,1)] 403,
  .minus3 12018571751917 2 [(2,0,2),(3,0,6),(89,0,1)] 114786,
  .plus3 546924747099367421174675641645299249847377099605138905520622279173663 5 273462373549683710587337820822649624923688549802569452760311139586830 273462373549683710587337820822649624923688549802569452760311139586831 [(2,0,5),(3,0,3),(11,0,1),(993367,530,1),(872479913,531,1),(12018571751917,532,1)] 70660472353013076407237002197923 28337079235904971010545074179005,
  .minus3 482243 2 [(2,0,1),(41,0,1)] 56,
  .minus3 20552423 5 [(2,0,1),(11,0,1),(17,0,1)] 348,
  .minus3 645463099189 2 [(2,0,2),(3,0,2),(467,0,1)] 11202,
  .minus3 79011326429215193995129883179 2 [(2,0,1),(3,0,2),(645463099189,536,1)] 3845341791118,
  .minus 53885724624724762304678580328079 11 [(2,0,1),(11,0,1),(31,0,1),(79011326429215193995129883179,537,1)],
  .minus 41996289000994062956118397207405465485019 3 [(2,0,1),(3,0,1),(7,0,1),(353,0,1),(53885724624724762304678580328079,538,1)],
  .minus 1415386145506774553899897787405369396517744630313 5 [(2,0,3),(3,0,1),(7,0,1),(83,0,1),(2417,0,1),(41996289000994062956118397207405465485019,539,1)],
  .minus 546924747099367421174675641645299249847377099605138905520622279178123 2 [(2,0,1),(3,0,1),(23,0,1),(47,0,1),(6011,0,1),(482243,534,1),(20552423,535,1),(1415386145506774553899897787405369396517744630313,540,1)],
  .minus3 366881 6 [(2,0,5),(5,0,1)] 52,
  .minus3 21913519 6 [(2,0,1),(3,0,1),(11,0,1),(61,0,1)] 1416,
  .minus 9422813171 2 [(2,0,1),(5,0,1),(43,0,1),(21913519,543,1)],
  .minus 56536879027 2 [(2,0,1),(3,0,1),(9422813171,544,1)],
  .minus3 561695725818558295841 11 [(2,0,5),(5,0,1),(43,0,1),(4049,0,1)] 23685886,
  .minus 3370174354911349775047 3 [(2,0,1),(3,0,1),(561695725818558295841,546,1)],
  .minus 466551203391113250458817612055521121 13 [(2,0,5),(3,0,1),(5,0,1),(7,0,2),(17,0,1),(757,0,1),(3370174354911349775047,547,1)],
  .minus 17518010050692458347782064067187669105555208553 3 [(2,0,3),(43,0,1),(487,0,1),(466551203391113250458817612055521121,548,1)],
  .plus 13513504835466456086994849576840153927749454571281113293312335017089 11 4978659676224483821524418265151635657591904315735147002799281322087 711237096603497688789202609307376522513129187962163857542754474584 [(2,0,1),(5,0,1),(3719,0,1),(366881,542,1),(56536879027,545,1),(17518010050692458347782064067187669105555208553,549,1)],
  .minus3 6027732979 7 [(2,0,1),(3,0,1),(4397,0,1)] 17422,
  .minus 45449106661661 3 [(2,0,2),(5,0,1),(13,0,1),(29,0,1),(6027732979,551,1)],
  .minus 986383539721 11 [(2,0,3),(3,0,2),(5,0,1),(17,0,1),(59,0,2)],
  .minus 9863835397211 2 [(2,0,1),(5,0,1),(986383539721,553,1)],
  .minus 473464099066129 7 [(2,0,4),(3,0,1),(9863835397211,554,1)],
  .minus 576186547545135868971083779436588058979 2 [(2,0,1),(3,0,3),(11,0,1),(3877,0,1),(473464099066129,555,1)],
  .minus 501844253408835167198393862004251233392004454617 3 [(2,0,3),(709,0,1),(576186547545135868971083779436588058979,556,1)]
]
private noncomputable def certs_9 : List Cert := [
  .ecpp 1061902440213095213791801360191847777073198001486457 337111885781934988505333765140269135578793016344905 932676217330020134864756750221411275101327345220908 928118262 99449053658152794662976185723043928305177871149261 2116 501844253408835167198393862004251233392004454617 557 324179966228744186330592150792427721042404300589289 689473477634447698438213518714277482879634259297402,
  .plus 13513504835466456086994849576840153927749454571281113293312335021559 3 13513504835466456086994849576840153927749454571281113293312335021557 13513504835466456086994849576840153927749454571281113293312335021558 [(2,0,3),(5,0,1),(7,0,1),(45449106661661,552,1),(1061902440213095213791801360191847777073198001486457,558,1)],
  .minus 380441 3 [(2,0,3),(5,0,1),(9511,0,1)],
  .minus 2282647 3 [(2,0,1),(3,0,1),(380441,560,1)],
  .minus 82175293 2 [(2,0,2),(3,0,2),(2282647,561,1)],
  .minus3 130986301037 3 [(2,0,2),(19,0,1),(167,0,1)] 1786,
  .minus3 14359687028616908069669992123165319837763348605103733084895813998423 3 [(2,0,1),(3,0,1),(2503,0,1),(82175293,562,1),(130986301037,563,1)] 44170437928053722627184,
  .minus3 272407 3 [(2,0,1),(3,0,1),(83,0,1)] 48,
  .minus3 11673514935647 5 [(2,0,1),(73,0,1),(1291,0,1)] 109652,
  .minus 6163615886021617 10 [(2,0,4),(3,0,1),(11,0,1),(11673514935647,566,1)],
  .plus3 14359687028616908069669992123165319837763348605103733084895814002903 5 7179843514308454034834996061582659918881674302551866542447907001450 7179843514308454034834996061582659918881674302551866542447907001451 [(2,0,3),(3,0,1),(23,0,2),(97,0,1),(541,0,1),(272407,565,1),(6163615886021617,567,1)] 103766081765776567444837107899 1014872366839951831252777427149,
  .minus3 20233 5 [(2,0,3),(3,0,2)] 64,
  .minus3 267260944451 2 [(2,0,1),(5,0,2),(311,0,1)] 4448,
  .minus3 14535851835981303734964782396021578931877339779086031030041905615143 5 [(2,0,1),(2333,0,1),(5569,0,1),(20233,569,1),(267260944451,570,1)] 103840143320683679053362,
  .minus 1664909 2 [(2,0,2),(7,0,1),(97,0,1)],
  .minus 97125401 6 [(2,0,3),(5,0,2),(179,0,1)],
  .minus 22067 2 [(2,0,1),(11,0,1),(17,0,1)],
  .minus 132403 3 [(2,0,1),(3,0,1),(22067,574,1)],
  .minus 190400280509 2 [(2,0,2),(132403,575,1)],
  .minus 380800561019 2 [(2,0,1),(190400280509,576,1)],
  .minus 13025679669509858378306709930115552100950307122243 2 [(2,0,1),(3,0,1),(19,0,2),(1759,0,1),(97125401,573,1),(380800561019,577,1)],
  .minus 134833186887465499386267865541162598622442548325530366649 3 [(2,0,3),(13025679669509858378306709930115552100950307122243,578,1)],
  .minus 14535851835981303734964782396021578931877339779086031030041905619633 5 [(2,0,4),(3,0,1),(19,0,1),(71,0,1),(1664909,572,1),(134833186887465499386267865541162598622442548325530366649,579,1)],
  .minus 65963 2 [(2,0,1),(13,0,1),(43,0,1)],
  .minus 131927 5 [(2,0,1),(65963,581,1)],
  .minus 8328378059 6 [(2,0,1),(7,0,1),(11,0,1),(13,0,1),(157,0,1)],
  .minus 94309745454011838181 2 [(2,0,2),(3,0,1),(5,0,1),(271,0,1),(8328378059,583,1)],
  .minus 91669072581299506711933 2 [(2,0,2),(3,0,5),(94309745454011838181,584,1)],
  .minus 1506008920603604517429201458638991 7 [(2,0,1),(5,0,1),(7,0,1),(4159,0,1),(91669072581299506711933,585,1)],
  .minus 39156231935693717453159237924613767 5 [(2,0,1),(13,0,1),(1506008920603604517429201458638991,586,1)],
  .minus 34306572238750665808188131311235246614960244764817 3 [(2,0,4),(39156231935693717453159237924613767,587,1)],
  .minus 94621282958754749482093933564922229253402929465738695980446456073 10 [(2,0,3),(3,0,1),(11,0,1),(31,0,1),(431,0,1),(5927,0,1),(131927,582,1),(34306572238750665808188131311235246614960244764817,588,1)],
  .minus3 36577927 6 [(2,0,1),(3,0,3),(7,0,1)] 375,
  .minus3 248299 3 [(2,0,1),(3,0,1),(29,0,1)] 34,
  .minus 993197 2 [(2,0,2),(248299,591,1)],
  .minus 6320087939467 5 [(2,0,1),(3,0,2),(7,0,1),(993197,592,1)],
  .minus 236992055003844951196059329 3 [(2,0,6),(823,0,1),(3019,0,1),(6320087939467,593,1)],
  .minus 4219418870875315711032102488601109 2 [(2,0,2),(3,0,2),(7,0,2),(236992055003844951196059329,594,1)],
  .ecpp 27409344985206050860979425539152063837 23928793241052901545299498486561325570 15952528827368601030199665657707550380 440578619 16233676733325588263832467325740505202 6496 4219418870875315711032102488601109 595 1642292575814837250950019484885758997 17980891286617307512890270705490385815,
  .minus 1290838845548979990337476395219553766767446262936254909 2 [(2,0,2),(1511,0,1),(27409344985206050860979425539152063837,596,1)],
  .minus 94621282958754749482093933564922229253402929465738695980446460573 2 [(2,0,2),(3,0,1),(167,0,1),(36577927,590,1),(1290838845548979990337476395219553766767446262936254909,597,1)],
  .minus 66000451799 7 [(2,0,1),(967,0,2)]
]
private noncomputable def certs_10 : List Cert := [
  .minus3 93146269 6 [(2,0,2),(3,0,1),(61,0,1)] 612,
  .minus 233051965039 3 [(2,0,1),(3,0,2),(139,0,1),(93146269,600,1)],
  .minus3 4019396940595783108621670339545567265965407565828701520476170423521 17 [(2,0,5),(3,0,1),(5,0,1),(66000451799,599,1),(233051965039,601,1)] 5802974828774699605097808,
  .minus 59981 2 [(2,0,2),(5,0,1),(2999,0,1)],
  .minus 4078709 2 [(2,0,2),(17,0,1),(59981,603,1)],
  .minus 318139303 3 [(2,0,1),(3,0,1),(13,0,1),(4078709,604,1)],
  .minus 248148656341 6 [(2,0,2),(3,0,1),(5,0,1),(13,0,1),(318139303,605,1)],
  .minus3 376141651283528872699781669 2 [(2,0,2),(13,0,1),(248148656341,606,1)] 3342378391984,
  .minus 752283302567057745399563339 2 [(2,0,1),(376141651283528872699781669,607,1)],
  .minus 25565595754438890419658760512577 10 [(2,0,6),(3,0,2),(59,0,1),(752283302567057745399563339,608,1)],
  .minus 3063265886099361578002809435928177179334186577703319737461719 3 [(2,0,1),(3,0,2),(673,0,1),(1039,0,1),(3359,0,1),(25565595754438890419658760512577,609,1)],
  .plus 4019396940595783108621670339545567265965407565828701520476170428031 7 1833409130798076505687077698740083314300010468623618237410183002261 3243723846796596894677137467001685863761556982949478420033400696306 [(2,0,7),(3,0,2),(17,0,1),(67,0,1),(3063265886099361578002809435928177179334186577703319737461719,610,1)],
  .minus 13523 2 [(2,0,1),(6761,0,1)],
  .minus3 61909 6 [(2,0,2),(3,0,1),(7,0,1)] 64,
  .minus3 3619594189 2 [(2,0,2),(3,0,4),(7,0,1)] 1536,
  .minus3 111899514269 2 [(2,0,2),(67,0,1),(1033,0,1)] 127352,
  .minus 223799028539 2 [(2,0,1),(111899514269,615,1)],
  .minus 447598057079 19 [(2,0,1),(223799028539,616,1)],
  .minus 830008059347666536279 3 [(2,0,1),(3,0,1),(29,0,1),(131,0,1),(447598057079,617,1)],
  .minus 512944980676857919420423 3 [(2,0,1),(3,0,1),(103,0,1),(830008059347666536279,618,1)],
  .plus 714219730176927284565549160867399169373764587 2 714219730176927284565549160867399169373764584 714219730176927284565549160867399169373764585 [(2,0,2),(7,0,1),(512944980676857919420423,619,1)],
  .minus 13938127407244318879622778415814650227933286941078365769681929798441 6 [(2,0,3),(5,0,1),(7,0,1),(23,0,1),(13523,612,1),(61909,613,1),(3619594189,614,1),(714219730176927284565549160867399169373764587,620,1)],
  .minus3 406171 2 [(2,0,1),(3,0,2),(5,0,1)] 0,
  .minus3 120209 3 [(2,0,4),(11,0,1)] 154,
  .minus 1442509 6 [(2,0,2),(3,0,1),(120209,623,1)],
  .minus3 218004931 2 [(2,0,1),(3,0,2),(5,0,1),(11,0,1)] 425,
  .minus3 13938127407244318879622778415814650227933286941078365769681929802961 7 [(2,0,4),(3,0,8),(5,0,1),(11,0,1),(406171,622,1),(1442509,624,1),(218004931,625,1)] 327768589660352835993137782,
  .minus3 12428234229391 6 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(107,0,2)] 360610,
  .minus3 226864753 5 [(2,0,4),(3,0,1),(109,0,1)] 1504,
  .minus3 4047750769 11 [(2,0,4),(3,0,1),(53,0,1)] 1095,
  .minus3 60995332465332405811134199248938393608882357649 3 [(2,0,4),(13,0,1),(37,0,1),(226864753,628,1),(4047750769,629,1)] 1773288395263106548296,
  .minus 48064321982681935779173749008163454163799297827413 2 [(2,0,2),(197,0,1),(60995332465332405811134199248938393608882357649,630,1)],
  .minus 145907457800173130075205968270955880874929023930208939470385242295649 3 [(2,0,5),(17,0,1),(449,0,1),(12428234229391,627,1),(48064321982681935779173749008163454163799297827413,631,1)],
  .minus 2019077594123 2 [(2,0,1),(37,0,1),(131,0,1),(967,0,1)],
  .minus3 72000155390862106686121962603048007345969 13 [(2,0,4),(3,0,1),(11,0,1),(2019077594123,633,1)] 125963037052360,
  .minus 17136036983025181391297027099525425748340622001 6 [(2,0,4),(5,0,3),(7,0,1),(17,0,1),(72000155390862106686121962603048007345969,634,1)],
  .ecpp 12218480148470484662707436994594992235402654957714666068639 9226199295783835357554595281632953320610168029294747847403 2493567377238874420960701427468365762327072440349931848214 60244336 11221460071508591892791197822297567766572254339849581162719 713028348420 17136036983025181391297027099525425748340622001 635 262603694389468536681814049073593553809333433202575231961 10038744810475659451610556345428357434388335795741849536370,
  .plus 5837232269169992401792525534923822400556793574188689138299458581 2 3 2 [(2,0,1),(3,0,5),(983,0,1),(12218480148470484662707436994594992235402654957714666068639,636,1)],
  .ecpp 145907457800173130075205968270955880874929023930208939470385242300179 107489525165296912060966448047254187894409619319263497247221458871285 94683547620338172722886607972686956900903151115615016506166864394987 828163685 116191696368249773549390458133199991948839929315256451716019870711937 24996 5837232269169992401792525534923822400556793574188689138299458581 637 82778692431548116541113781339770254935050364918832438289924461241053 78554851247423898052362461431777345831791182879383502906318655415765,
  .minus3 8238781 6 [(2,0,2),(3,0,3),(5,0,1)] 136,
  .minus 296596117 5 [(2,0,2),(3,0,2),(8238781,639,1)],
  .minus3 215857 7 [(2,0,4),(3,0,2)] 58
]
private noncomputable def certs_11 : List Cert := [
  .minus 73721075232947 2 [(2,0,1),(7517,0,1),(215857,641,1)],
  .plus3 251320337113084284052969627890272722882635951360630587 2 251320337113084284052969627890272722882635951360630584 251320337113084284052969627890272722882635951360630585 [(2,0,2),(3,0,1),(107,0,1),(127,0,1),(73721075232947,642,1)] 2481418337409932779 9540129958676268617,
  .minus 14039877892754923115808563229334499642135949959058966662187589651009 7 [(2,0,6),(3,0,3),(109,0,1),(296596117,640,1),(251320337113084284052969627890272722882635951360630587,643,1)],
  .minus 1479208103 5 [(2,0,1),(19,0,1),(1613,0,1)],
  .minus 144828463127501 2 [(2,0,2),(5,0,4),(83,0,2)],
  .minus3 14039877892754923115808563229334499642135949959058966662187589655549 2 [(2,0,2),(11,0,1),(1031,0,1),(1479208103,645,1),(144828463127501,646,1)] 66876041167440379479549016,
  .minus 38100473 3 [(2,0,3),(19,0,1),(367,0,1)],
  .minus3 196516997 2 [(2,0,2),(13,0,1),(103,0,1)] 4554,
  .minus 121447504147 2 [(2,0,1),(3,0,1),(103,0,1),(196516997,649,1)],
  .plus3 27228936821951052986802482687640522802315698611004527487058913339537 3 2 1 [(2,0,1),(3,0,1),(47,0,1),(379,0,1),(2543,0,1),(38100473,648,1),(121447504147,650,1)] 783079195274157140294361929 474552980022409975517922445,
  .plus 361055702259070962605000920438113332358706163581920034478401190882260619 2 361055702259070962605000920438113332358706163581920034478401190882260616 361055702259070962605000920438113332358706163581920034478401190882260617 [(2,0,2),(3,0,1),(5,0,1),(13,0,1),(17,0,1),(27228936821951052986802482687640522802315698611004527487058913339537,651,1)],
  .minus3 433759 6 [(2,0,1),(3,0,1),(13,0,1)] 15,
  .minus3 559051 2 [(2,0,1),(3,0,1),(5,0,2)] 126,
  .minus 17623 3 [(2,0,1),(3,0,2),(11,0,1)],
  .minus 810659 2 [(2,0,1),(23,0,1),(17623,655,1)],
  .minus3 361055702259070962605000920438113332358706163581920034478401190882265169 7 [(2,0,4),(3,0,3),(67,0,1),(997,0,1),(433759,653,1),(559051,654,1),(810659,656,1)] 5601994981680714478559070,
  .minus 16433 3 [(2,0,4),(13,0,1)],
  .minus 19427 2 [(2,0,1),(11,0,1),(883,0,1)],
  .minus 388541 2 [(2,0,2),(5,0,1),(19427,659,1)],
  .minus3 2992037 2 [(2,0,2),(197,0,1)] 644,
  .minus3 216628828189 6 [(2,0,2),(3,0,1),(47,0,1),(113,0,1)] 21262,
  .minus3 3655673067847822535059623246239829067733868529 13 [(2,0,4),(3,0,2),(7,0,1),(2992037,661,1),(216628828189,662,1)] 41302692298259597520,
  .minus 61396340136386201523382841554307324467058708752117838575719149773 5 [(2,0,2),(3,0,1),(7,0,1),(67,0,1),(191,0,1),(2447,0,1),(16433,658,1),(388541,660,1),(3655673067847822535059623246239829067733868529,663,1)],
  .minus 1333027 2 [(2,0,1),(3,0,2),(103,0,1)],
  .minus 119972431 3 [(2,0,1),(3,0,2),(5,0,1),(1333027,665,1)],
  .minus 244553321 3 [(2,0,3),(5,0,1),(11,0,1),(101,0,1)],
  .minus 13694985977 3 [(2,0,3),(7,0,1),(244553321,667,1)],
  .plus3 61396340136386201523382841554307324467058708752117838575719154333 2 3 2 [(2,0,1),(367,0,1),(1103,0,1),(119972431,666,1),(13694985977,668,1)] 303749947068795101250039 1026442946407652672385335,
  .minus 23487329 3 [(2,0,5),(193,0,1)],
  .minus 26822529719 13 [(2,0,1),(571,0,1),(23487329,670,1)],
  .minus3 14522769749739894051422419989442240241800772743513041122863657249621 6 [(2,0,2),(3,0,2),(5,0,1),(787,0,1),(953,0,1),(1979,0,1),(3491,0,1),(26822529719,671,1)] 356351323771009174742628,
  .minus 30103 3 [(2,0,1),(3,0,1),(29,0,1)],
  .minus 21679010520203 2 [(2,0,1),(7,0,1),(547,0,1),(8419,0,1)],
  .minus 43358021040407 5 [(2,0,1),(21679010520203,674,1)],
  .minus 21345526297 10 [(2,0,3),(3,0,5),(1109,0,1)],
  .minus 36666200824703923019 6 [(2,0,1),(7,0,1),(13,0,1),(31,0,1),(21345526297,676,1)],
  .minus 85903839302605534693080939613513074731413438407485209629179 7 [(2,0,1),(11,0,1),(389,0,1),(43358021040407,675,1),(36666200824703923019,677,1)],
  .plus 14522769749739894051422419989442240241800772743513041122863657254191 7 9681846499826596034281613326294826827867181829008694081909104836126 9681846499826596034281613326294826827867181829008694081909104836127 [(2,0,4),(3,0,3),(13,0,1),(30103,673,1),(85903839302605534693080939613513074731413438407485209629179,678,1)],
  .minus3 3741497 3 [(2,0,3),(11,0,1),(17,0,1)] 1004,
  .minus 1421768861 2 [(2,0,2),(5,0,1),(19,0,1),(3741497,680,1)],
  .minus3 18881380629615790320751224845153256538789 2 [(2,0,2),(3,0,1),(17,0,1),(109,0,1),(1421768861,681,1)] 15660653197832,
  .minus 190688958765116986498257435564165536270197374020407 3 [(2,0,1),(3,0,3),(367,0,1),(18881380629615790320751224845153256538789,682,1)],
  .minus 3794947093374073007389217342660517211058104193342132007167603 2 [(2,0,1),(190688958765116986498257435564165536270197374020407,683,1)],
  .minus 796938889608555331551735641958708614322201880601847721505196631 6 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(3794947093374073007389217342660517211058104193342132007167603,684,1)],
  .minus 13568681534475263074999851039988972867449809219127059306347477839407 5 [(2,0,1),(8513,0,1),(796938889608555331551735641958708614322201880601847721505196631,685,1)],
  .minus3 206299543 3 [(2,0,1),(3,0,1),(239,0,1)] 462,
  .minus3 680177 3 [(2,0,4),(7,0,1)] 20,
  .minus 254386199 7 [(2,0,1),(11,0,1),(17,0,1),(680177,688,1)],
  .minus 78350949293 2 [(2,0,2),(7,0,1),(11,0,1),(254386199,689,1)],
  .minus 2350528478791 3 [(2,0,1),(3,0,1),(5,0,1),(78350949293,690,1)],
  .minus3 13568681534475263074999851039988972867449809219127059306347477843987 3 [(2,0,1),(3,0,1),(17,0,1),(139,0,1),(206299543,687,1),(2350528478791,691,1)] 4881202241308814469358770,
  .minus3 3089960947 2 [(2,0,1),(3,0,4),(37,0,1)] 16,
  .minus 642711876977 3 [(2,0,4),(13,0,1),(3089960947,693,1)],
  .minus3 46040949433 5 [(2,0,3),(3,0,2),(179,0,1)] 2412,
  .minus 67979903184511051131041029 6 [(2,0,2),(3,0,1),(7,0,1),(11,0,1),(46040949433,695,1)],
  .minus 52990170747937742495063925781562584127 5 [(2,0,1),(313,0,1),(67979903184511051131041029,696,1)],
  .plus 576652589517355887662352602338079996525690097927284809 7 397691441046452336318863863681434480362544895122265387 258499436680194018607261511392932412235654181829472501 [(2,0,1),(5,0,1),(52990170747937742495063925781562584127,697,1)],
  .minus 5188700554412862439086016370156310226051654902946954195951085193503 5 [(2,0,1),(7,0,1),(642711876977,694,1),(576652589517355887662352602338079996525690097927284809,698,1)],
  .minus 733823 5 [(2,0,1),(17,0,1),(113,0,1)],
  .minus 23291 6 [(2,0,1),(5,0,1),(17,0,1)],
  .minus 2794921 21 [(2,0,3),(3,0,1),(5,0,1),(23291,701,1)],
  .minus 447187361 3 [(2,0,5),(5,0,1),(2794921,702,1)],
  .minus 630113863 3 [(2,0,1),(3,0,1),(7,0,1),(1291,0,1)],
  .plus3 5188700554412862439086016370156310226051654902946954195951085198093 2 3 2 [(2,0,1),(3,0,1),(7,0,1),(19,0,1),(97,0,1),(733823,700,1),(447187361,703,1),(630113863,704,1)] 4137001285255027707106080029 11868692364355819887878453905,
  .minus3 62011 2 [(2,0,1),(3,0,2),(5,0,1)] 58,
  .minus 18587 2 [(2,0,1),(9293,0,1)],
  .minus3 339863 5 [(2,0,1),(109,0,1)] 32,
  .minus3 99481439 7 [(2,0,1),(7,0,1),(487,0,1)] 954,
  .minus3 4994460715986626117883293551595907788245196760618304831772985913 5 [(2,0,3),(3,0,1),(37,0,1),(829,0,1),(18587,707,1),(339863,708,1),(99481439,709,1)] 21137652354170812287862,
  .minus 14999947535528548427799622304441566195084068114701088779106350453572914577 5 [(2,0,4),(3,0,1),(1009,0,1),(62011,706,1),(4994460715986626117883293551595907788245196760618304831772985913,710,1)],
  .minus 90917 2 [(2,0,2),(7,0,1),(17,0,1)],
  .minus 2228077 2 [(2,0,2),(3,0,2),(59,0,1)],
  .minus 374316937 5 [(2,0,3),(3,0,1),(7,0,1),(2228077,713,1)],
  .minus 6077409789133 13 [(2,0,2),(3,0,2),(11,0,1),(41,0,1),(374316937,714,1)],
  .minus3 5798264429 2 [(2,0,2),(11,0,1),(19,0,1),(31,0,1)] 16404,
  .minus 243527106019 7 [(2,0,1),(3,0,1),(7,0,1),(5798264429,716,1)],
  .minus 87669758166841 26 [(2,0,3),(3,0,2),(5,0,1),(243527106019,717,1)],
  .plus3 14999947535528548427799622304441566195084068114701088779106350453572919177 3 2 1 [(2,0,1),(3,0,1),(90917,712,1),(6077409789133,715,1),(87669758166841,718,1)] 12350813948185523013798780733853 278295404524429341495248149055353,
  .minus3 40487 5 [(2,0,1),(31,0,1)] 32,
  .minus 96589 6 [(2,0,2),(3,0,2),(2683,0,1)]
]
private noncomputable def certs_12 : List Cert := [
  .minus3 1748790859008703 3 [(2,0,1),(3,0,1),(37,0,1),(619,0,1)] 62192,
  .plus3 149580262852577885095664462904881094570648171356859078475059918178511 7 99720175235051923397109641936587396380432114237906052316706612119006 99720175235051923397109641936587396380432114237906052316706612119007 [(2,0,4),(3,0,1),(739,0,1),(40487,720,1),(96589,721,1),(1748790859008703,722,1)] 240543093074367848079824866753 2043512580393834232908005135,
  .minus3 375163 2 [(2,0,1),(3,0,1),(31,0,1)] 156,
  .minus3 256801 7 [(2,0,5),(3,0,1)] 82,
  .minus 35438539 3 [(2,0,1),(3,0,1),(23,0,1),(256801,725,1)],
  .minus 30137 3 [(2,0,3),(3767,0,1)],
  .minus3 189949 14 [(2,0,2),(3,0,1),(11,0,1)] 118,
  .minus 3136272287 5 [(2,0,1),(7,0,1),(41,0,1),(113,0,1)],
  .minus3 5540456456492284551334797059117240613298514016919 3 [(2,0,1),(3,0,1),(13,0,1),(43,0,1),(30137,727,1),(189949,728,1),(3136272287,729,1)] 59049964739015407867858,
  .minus 149580262852577885095664462904881094570648171356859078475059918183121 11 [(2,0,4),(3,0,1),(5,0,1),(8461,0,1),(375163,724,1),(35438539,726,1),(5540456456492284551334797059117240613298514016919,730,1)],
  .minus3 762401 3 [(2,0,5),(5,0,2)] 152,
  .minus3 161141 3 [(2,0,2),(5,0,1),(7,0,1)] 30,
  .minus 1289129 3 [(2,0,3),(161141,733,1)],
  .minus 2578259 2 [(2,0,1),(1289129,734,1)],
  .minus3 88469 2 [(2,0,2),(17,0,1)] 2,
  .minus3 2836688449949 2 [(2,0,2),(37,0,1),(43,0,1),(89,0,1)] 477144,
  .comb 1569252727556791591767924336617027117502323273481117701429311093 11 [(2,0,2),(3,0,3),(157,0,1),(762401,732,1),(2578259,735,1)] 2 3 2 [(2,0,1),(11,0,1),(88469,736,1),(2836688449949,737,1)],
  .minus 2137322214932350147987912946472390934038164298481282309346721708667 2 [(2,0,1),(3,0,1),(227,0,1),(1569252727556791591767924336617027117502323273481117701429311093,738,1)],
  .minus 1053539 2 [(2,0,1),(23,0,1),(37,0,1)],
  .minus 18029009 3 [(2,0,4),(853,0,1)],
  .minus3 10468561 14 [(2,0,4),(3,0,1),(5,0,1)] 176,
  .minus3 2231020750229 2 [(2,0,2),(71,0,1),(733,0,1)] 100426,
  .minus3 258324524238640393420701742844285182509883443869 2 [(2,0,2),(10468561,742,1),(2231020750229,743,1)] 69762978249347998850,
  .minus 2137322214932350147987912946472390934038164298481282309346721713287 3 [(2,0,1),(3,0,1),(19,0,1),(3821,0,1),(1053539,740,1),(18029009,741,1),(258324524238640393420701742844285182509883443869,744,1)],
  .minus3 34511 7 [(2,0,1),(5,0,1),(7,0,1)] 0,
  .minus 1104353 3 [(2,0,5),(34511,746,1)],
  .minus3 19344096426043091 10 [(2,0,1),(5,0,1),(13,0,1),(41,0,1),(1759,0,1)] 663446,
  .minus 334196966505976490731313 3 [(2,0,4),(19344096426043091,748,1)],
  .minus 184232073279998657733880011005221 2 [(2,0,2),(3,0,1),(5,0,1),(1783,0,1),(5153,0,1),(334196966505976490731313,749,1)],
  .minus 14239916332041463611738887355190530643003 2 [(2,0,1),(3,0,1),(184232073279998657733880011005221,750,1)],
  .minus 11609422326634702555923483599372368789305481135637 2 [(2,0,2),(13,0,1),(101,0,1),(14239916332041463611738887355190530643003,751,1)],
  .ecpp 78117927914219161994346339497037927986140405251110607600461 1 0 641170087 48628190602282105574368342821598505534550122033918631515855 6728838500 11609422326634702555923483599372368789305481135637 752 58588445935664371495759754622778445989605303938332955700346 69599866866871111692215385608366725803012395090613173484283,
  .minus 13975702423427971221362662816136716955415054623565319959333488890747 2 [(2,0,1),(3,0,4),(1104353,747,1),(78117927914219161994346339497037927986140405251110607600461,753,1)],
  .minus3 4278607 5 [(2,0,1),(3,0,1),(37,0,1)] 180,
  .minus 17114429 2 [(2,0,2),(4278607,755,1)],
  .minus 342288581 2 [(2,0,2),(5,0,1),(17114429,756,1)],
  .minus3 23827 2 [(2,0,1),(3,0,1),(11,0,1)] 30,
  .minus 4783235462581 6 [(2,0,2),(3,0,1),(5,0,1),(73,0,1),(23827,758,1)],
  .minus3 13975702423427971221362662816136716955415054623565319959333488895377 3 [(2,0,4),(342288581,757,1),(4783235462581,759,1)] 9201241352064016179500,
  .minus 60449 3 [(2,0,5),(1889,0,1)],
  .minus 120899 2 [(2,0,1),(60449,761,1)],
  .minus3 20650589 2 [(2,0,2),(7,0,1),(31,0,1)] 354,
  .minus3 12810041 3 [(2,0,3),(5,0,1),(41,0,1)] 1250,
  .minus 1793405741 2 [(2,0,2),(5,0,1),(7,0,1),(12810041,764,1)],
  .plus3 355002647518725319535759512023807222520481671886016922264318079184719 13 295835539598937766279799593353172685433734726571680768553598399320598 295835539598937766279799593353172685433734726571680768553598399320599 [(2,0,4),(3,0,2),(5,0,1),(541,0,1),(5689,0,1),(120899,762,1),(20650589,763,1),(1793405741,765,1)] 6473442046536399902732023310959 3448562069142387429973861760321,
  .minus 6055793 3 [(2,0,4),(311,0,1)],
  .minus3 208314131 2 [(2,0,1),(5,0,1),(167,0,1)] 1158,
  .minus 2252292384373 13 [(2,0,2),(3,0,1),(17,0,1),(53,0,1),(208314131,768,1)],
  .minus 219881 3 [(2,0,3),(5,0,1),(23,0,1)],
  .minus 439763 2 [(2,0,1),(219881,770,1)],
  .minus 2638579 2 [(2,0,1),(3,0,1),(439763,771,1)],
  .minus3 69810435719977 17 [(2,0,3),(3,0,1),(7,0,1),(97,0,1),(251,0,1)] 706146,
  .minus 1047903317221902025377403097073534894593 3 [(2,0,9),(2638579,772,1),(69810435719977,773,1)],
  .minus 27630255387786990645490555393095367802014657741 19 [(2,0,2),(3,0,1),(5,0,1),(7,0,1),(67,0,1),(937,0,1),(1047903317221902025377403097073534894593,774,1)],
  .minus 355002647518725319535759512023807222520481671886016922264318079189359 6 [(2,0,1),(3,0,1),(157,0,1),(6055793,767,1),(2252292384373,769,1),(27630255387786990645490555393095367802014657741,775,1)],
  .minus3 20021 3 [(2,0,2),(5,0,1),(7,0,1)] 2,
  .minus3 3336451 2 [(2,0,1),(3,0,1),(5,0,2)] 35,
  .minus 223302077 2 [(2,0,2),(47,0,1),(131,0,1)],
  .minus 8038874773 2 [(2,0,2),(3,0,2),(223302077,779,1)],
  .minus 48233248639 3 [(2,0,1),(3,0,1),(8038874773,780,1)]
]
private noncomputable def certs_13 : List Cert := [
  .minus 14952307078091 2 [(2,0,1),(5,0,1),(31,0,1),(48233248639,781,1)],
  .minus 50628511766416127 5 [(2,0,1),(1693,0,1),(14952307078091,782,1)],
  .minus 11749898623373338841428191189704646278019040371117402016578817 7 [(2,0,8),(3,0,1),(4357,0,1),(20021,777,1),(3336451,778,1),(50628511766416127,783,1)],
  .minus 14207812916802314100311188791914202414332731350189966874818873412963 5 [(2,0,1),(3,0,2),(11,0,1),(31,0,1),(197,0,1),(11749898623373338841428191189704646278019040371117402016578817,784,1)],
  .minus3 19489 11 [(2,0,5)] 0,
  .minus 194891 2 [(2,0,1),(5,0,1),(19489,786,1)],
  .minus3 136261 2 [(2,0,2),(3,0,2),(5,0,1)] 36,
  .minus 919556268413 2 [(2,0,2),(151,0,1),(136261,788,1)],
  .minus 4456433 3 [(2,0,4),(223,0,1)],
  .minus 5171941718801425949 2 [(2,0,2),(43,0,1),(4003,0,1),(4456433,790,1)],
  .minus 74393209683239710850417 5 [(2,0,4),(29,0,1),(31,0,1),(5171941718801425949,791,1)],
  .minus 95520881233279788731935429 2 [(2,0,2),(3,0,1),(107,0,1),(74393209683239710850417,792,1)],
  .minus 3247709961931512816885804587 2 [(2,0,1),(17,0,1),(95520881233279788731935429,793,1)],
  .minus 3000884004824717842802483438389 2 [(2,0,2),(3,0,1),(7,0,1),(11,0,1),(3247709961931512816885804587,794,1)],
  .minus 328398740183988172409246972596661827 2 [(2,0,1),(3,0,1),(13,0,1),(23,0,1),(61,0,1),(3000884004824717842802483438389,795,1)],
  .minus 43994901526986297133050658989989243478363977029 2 [(2,0,2),(3,0,1),(328398740183988172409246972596661827,796,1)],
  .plus 14207812916802314100311188791914202414332731350189966874818873417613 2 3 2 [(2,0,1),(17,0,1),(53,0,1),(194891,787,1),(919556268413,789,1),(43994901526986297133050658989989243478363977029,797,1)],
  .minus3 25471 6 [(2,0,1),(3,0,2),(5,0,1)] 12,
  .minus3 1897729 13 [(2,0,8)] 244,
  .minus 22772749 6 [(2,0,2),(3,0,1),(1897729,800,1)],
  .minus 47276195971 2 [(2,0,1),(3,0,1),(5,0,1),(47,0,1),(1801,0,1)],
  .minus3 810131175361612581430950413927461634081691126232091801216388104044896623383 3 [(2,0,1),(3,0,2),(17,0,1),(151,0,1),(25471,799,1),(22772749,801,1),(47276195971,802,1)] 87870377799922736840780442,
  .minus 176895414467 2 [(2,0,1),(521,0,1),(4519,0,1)],
  .minus3 3982134568091 2 [(2,0,1),(5,0,1),(7,0,2),(1213,0,1)] 161686,
  .minus3 810131175361612581430950413927461634081691126232091801216388104044896628043 2 [(2,0,1),(7,0,1),(13,0,1),(23,0,1),(176895414467,804,1),(3982134568091,805,1)] 2336978144297760117171382166,
  .minus3 220537 5 [(2,0,3),(3,0,3)] 156,
  .minus 3528593 3 [(2,0,4),(220537,807,1)],
  .minus3 173651833 5 [(2,0,3),(3,0,2),(31,0,1)] 1912,
  .minus3 435706387411 10 [(2,0,1),(3,0,1),(5,0,1),(7,0,2),(181,0,1)] 41142,
  .minus 44247517453554176294369 3 [(2,0,5),(11,0,1),(61,0,1),(435706387411,810,1)],
  .minus 36722253665193310423633075433 3 [(2,0,3),(11,0,1),(9431,0,1),(44247517453554176294369,811,1)],
  .minus 73444507330386620847266150867 2 [(2,0,1),(36722253665193310423633075433,812,1)],
  .minus 358828380962582495115840080391527188612796354533 2 [(2,0,2),(3,0,1),(11,0,1),(103,0,1),(73444507330386620847266150867,813,1)],
  .plus 35535972275456654049482121599980366637548557303364408836184951577693 2 3 2 [(2,0,1),(3,0,3),(41,0,1),(73,0,1),(3528593,808,1),(173651833,809,1),(358828380962582495115840080391527188612796354533,814,1)],
  .minus 71071944550913308098964243199960733275097114606728817672369903155387 2 [(2,0,1),(35535972275456654049482121599980366637548557303364408836184951577693,815,1)],
  .minus 13723 2 [(2,0,1),(3,0,1),(2287,0,1)],
  .minus 293071 7 [(2,0,1),(3,0,1),(5,0,1),(9769,0,1)],
  .minus 197751329 3 [(2,0,5),(887,0,1)],
  .minus 2373015949 7 [(2,0,2),(3,0,1),(197751329,819,1)],
  .minus3 71071944550913308098964243199960733275097114606728817672369903160057 5 [(2,0,3),(3,0,1),(67,0,1),(359,0,1),(13723,817,1),(293071,818,1),(2373015949,820,1)] 129811158477587525144464,
  .minus3 1747257013 2 [(2,0,2),(3,0,2),(43,0,1)] 220,
  .minus 157253131171 2 [(2,0,1),(3,0,2),(5,0,1),(1747257013,822,1)],
  .minus 7548150296209 7 [(2,0,4),(3,0,1),(157253131171,823,1)],
  .minus3 32373141287 7 [(2,0,1),(23,0,1),(239,0,1)] 9220,
  .minus 258985130297 3 [(2,0,3),(32373141287,825,1)],
  .minus 99810564406267115920577 3 [(2,0,6),(258985130297,826,1)],
  .minus 2931150054647424433879842615524797 2 [(2,0,2),(3,0,1),(2897,0,1),(99810564406267115920577,827,1)],
  .minus 13230800985670823255112866388512760186421 10 [(2,0,2),(3,0,3),(5,0,1),(13,0,1),(643,0,1),(2931150054647424433879842615524797,828,1)],
  .minus 4240180638285814095152061194457792359023829239 3 [(2,0,1),(3,0,1),(31,0,1),(1723,0,1),(13230800985670823255112866388512760186421,829,1)],
  .minus 419743961745189308907292841761765781204486904027089 3 [(2,0,4),(23,0,1),(269,0,1),(4240180638285814095152061194457792359023829239,830,1)],
  .minus 373072544036832637217945649056911808442315553941828997025383779528953 3 [(2,0,3),(41,0,1),(359,0,1),(7548150296209,824,1),(419743961745189308907292841761765781204486904027089,831,1)],
  .minus3 10901888111 7 [(2,0,1),(5,0,1),(31,0,1),(41,0,1)] 6170,
  .minus3 9865252444097 3 [(2,0,6),(7,0,1),(59,0,1)] 11560,
  .minus 981618437194451187003566417897 3 [(2,0,3),(43,0,2),(67,0,1),(9109,0,1),(9865252444097,834,1)],
  .minus 23558842492666828488085594029529 11 [(2,0,3),(3,0,1),(981618437194451187003566417897,835,1)],
  .minus 524731831382243089729879295938318217939638721968756057 5 [(2,0,3),(3,0,1),(31,0,1),(4373,0,1),(23558842492666828488085594029529,836,1)],
  .minus 373072544036832637217945649056911808442315553941828997025383779533633 3 [(2,0,6),(1019,0,1),(10901888111,833,1),(524731831382243089729879295938318217939638721968756057,837,1)],
  .minus 221461 2 [(2,0,2),(3,0,1),(5,0,1),(3691,0,1)],
  .minus 38091293 2 [(2,0,2),(43,0,1),(221461,839,1)],
  .minus3 7113335791 3 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(47,0,1)] 8838,
  .minus3 25081982147437 6 [(2,0,2),(3,0,1),(23,0,1),(151,0,1)] 31320,
  .plus 286672161030726040391840290780781810801302056594749097904181436814663 3 286672161030726040391840290780781810801302056594749097904181436814661 286672161030726040391840290780781810801302056594749097904181436814662 [(2,0,3),(7,0,1),(2347,0,1),(38091293,840,1),(7113335791,841,1),(25081982147437,842,1)],
  .minus3 3067637 2 [(2,0,2),(11,0,1),(13,0,1)] 214,
  .minus3 15503029 2 [(2,0,2),(3,0,1),(61,0,1)] 682,
  .minus 34087649 3 [(2,0,5),(7,0,1),(43,0,1)],
  .minus3 286672161030726040391840290780781810801302056594749097904181436819353 3 [(2,0,3),(31,0,1),(6947,0,1),(3067637,844,1),(15503029,845,1),(34087649,846,1)] 956194423475003039007819198,
  .minus 176087 5 [(2,0,1),(17,0,1),(5179,0,1)],
  .minus3 28182283714755408694108625042843418337 5 [(2,0,5),(3,0,2),(127,0,1),(727,0,1),(176087,848,1)] 2853001501200,
  .minus 28840340152224082346137696214028312326542623349 7 [(2,0,2),(3,0,3),(28182283714755408694108625042843418337,849,1)],
  .minus 890229741212684240283223633660178437763203294042638747523 2 [(2,0,1),(3,0,1),(61,0,1),(28840340152224082346137696214028312326542623349,850,1)],
  .minus 224337894785596428551372355682364966316327230098744964375797 2 [(2,0,2),(3,0,2),(7,0,1),(890229741212684240283223633660178437763203294042638747523,851,1)],
  .minus 422864985677951934809516529883317875571820484311131499679024333809751 7 [(2,0,1),(5,0,3),(47,0,1),(59,0,1),(2719,0,1),(224337894785596428551372355682364966316327230098744964375797,852,1)],
  .minus 104149 6 [(2,0,2),(3,0,2),(11,0,1)],
  .minus3 296499496823 5 [(2,0,1),(104149,854,1)] 173650,
  .minus3 422864985677951934809516529883317875571820484311131499679024333814451 17 [(2,0,1),(3,0,7),(5,0,2),(41,0,1),(47,0,1),(1039,0,1),(4177,0,1),(296499496823,855,1)] 202989348236143601336440668,
  .minus3 2320237973 2 [(2,0,2),(13,0,1),(19,0,2)] 10968,
  .minus3 1271336527 3 [(2,0,1),(3,0,3),(457,0,1)] 2160,
  .minus 12713365271 23 [(2,0,1),(5,0,1),(1271336527,858,1)],
  .minus3 669901 2 [(2,0,2),(3,0,1),(5,0,2)] 132,
  .minus3 61417 5 [(2,0,3),(3,0,2)] 60
]
private noncomputable def certs_14 : List Cert := [
  .minus 8475547 2 [(2,0,1),(3,0,1),(23,0,1),(61417,861,1)],
  .minus 84755471 11 [(2,0,1),(5,0,1),(8475547,862,1)],
  .minus3 325219 2 [(2,0,1),(3,0,1),(67,0,1)] 4,
  .minus 16039150643 2 [(2,0,1),(325219,864,1)],
  .minus 1058583942439 3 [(2,0,1),(3,0,1),(11,0,1),(16039150643,865,1)],
  .minus 177842102329753 5 [(2,0,3),(3,0,1),(7,0,1),(1058583942439,866,1)],
  .minus 14487639956691003536413314604464412341313987807 3 [(2,0,1),(3,0,1),(669901,860,1),(84755471,863,1),(177842102329753,867,1)],
  .plus 13675420147166364511137674737904015873154503864242432818235587749791 3 13675420147166364511137674737904015873154503864242432818235587749789 13675420147166364511137674737904015873154503864242432818235587749790 [(2,0,5),(2320237973,857,1),(12713365271,859,1),(14487639956691003536413314604464412341313987807,868,1)],
  .minus3 25117 2 [(2,0,2),(3,0,1),(7,0,1)] 46,
  .minus3 135690767 5 [(2,0,1),(37,0,1),(107,0,1)] 1300,
  .minus3 6104635109 2 [(2,0,2),(11,0,1),(13,0,1),(131,0,1)] 6536,
  .minus 12209270219 2 [(2,0,1),(6104635109,872,1)],
  .plus3 13675420147166364511137674737904015873154503864242432818235587754501 2 3 2 [(2,0,1),(3389,0,1),(25117,870,1),(135690767,871,1),(12209270219,873,1)] 95682170997105434187222911 186356937479641282325783387,
  .minus 3464497 10 [(2,0,4),(3,0,2),(7,0,2)],
  .minus 83147929 11 [(2,0,3),(3,0,1),(3464497,875,1)],
  .minus3 33179 2 [(2,0,1),(53,0,1)] 100,
  .minus3 3305011 3 [(2,0,1),(3,0,1),(5,0,1),(41,0,1)] 226,
  .minus3 395858212235979460700148608438147708637007346371 3 [(2,0,1),(3,0,1),(5,0,1),(23,0,1),(431,0,1),(33179,877,1),(3305011,878,1)] 16765859634140746,
  .minus 3487868694578396252816955221147963223196321505197124420249101 2 [(2,0,2),(3,0,1),(5,0,2),(29,0,1),(395858212235979460700148608438147708637007346371,879,1)],
  .plus 6410940248928079365103672905660947336017811181375662095602543141459991873 5 3205470124464039682551836452830473668008905590687831047801271570729995938 3205470124464039682551836452830473668008905590687831047801271570729995937 [(2,0,1),(7,0,1),(1579,0,1),(83147929,876,1),(3487868694578396252816955221147963223196321505197124420249101,880,1)],
  .minus 18854761 22 [(2,0,3),(3,0,1),(5,0,1),(71,0,1)],
  .minus 6222071131 3 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(18854761,882,1)],
  .minus3 192792436117 11 [(2,0,2),(3,0,1),(7,0,1),(2819,0,1)] 103782,
  .minus 10410791550319 3 [(2,0,1),(3,0,3),(192792436117,884,1)],
  .minus3 6410940248928079365103672905660947336017811181375662095602543141459996593 3 [(2,0,4),(7,0,1),(71,0,1),(6222071131,883,1),(10410791550319,885,1)] 183797712046231061047624126,
  .minus 2588567254963 2 [(2,0,1),(3,0,1),(13,0,1),(101,0,1),(1187,0,1)],
  .minus 25595027373763 7 [(2,0,1),(3,0,3),(7,0,1),(11,0,1),(3593,0,1)],
  .plus3 229536460048419765817871625312465460427031289977422668731866463923609 3 2 1 [(2,0,1),(3,0,1),(5,0,1),(2588567254963,887,1),(25595027373763,888,1)] 1395900440866597264194049183 591733051621538693338023887,
  .minus 1435521021142817215424969144704158989510653687518801370249092865378250687 5 [(2,0,1),(53,0,1),(59,0,1),(229536460048419765817871625312465460427031289977422668731866463923609,889,1)],
  .minus 572233 10 [(2,0,3),(3,0,1),(113,0,1)],
  .minus 19455923 2 [(2,0,1),(17,0,1),(572233,891,1)],
  .minus 856060613 2 [(2,0,2),(11,0,1),(19455923,892,1)],
  .minus3 1138986227 5 [(2,0,1),(7,0,1),(331,0,1)] 186,
  .minus3 332807433833782603 3 [(2,0,1),(3,0,2),(53,0,1),(1097,0,1)] 662620,
  .minus 2260651874988067196629055714031764788715549911 6 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(61,0,1),(701,0,1),(332807433833782603,895,1)],
  .minus 9981498801876263422511667801173274969893244215420892069647599 3 [(2,0,1),(3,0,2),(283,0,1),(761,0,1),(1138986227,894,1),(2260651874988067196629055714031764788715549911,896,1)],
  .minus 1435521021142817215424969144704158989510653687518801370249092865378255417 10 [(2,0,3),(3,0,1),(7,0,1),(856060613,893,1),(9981498801876263422511667801173274969893244215420892069647599,897,1)],
  .minus 33533 2 [(2,0,2),(83,0,1)],
  .minus 356432651 2 [(2,0,1),(5,0,2),(7,0,1),(239,0,1)],
  .minus3 5963149333 2 [(2,0,2),(3,0,2),(7,0,1),(281,0,1)] 13398,
  .minus3 90687837725130833233177813508797758337792683169486195097003899510391 13 [(2,0,1),(5,0,1),(33533,899,1),(356432651,900,1),(5963149333,901,1)] 276391181798817249478760,
  .minus 305033 3 [(2,0,3),(7,0,1),(13,0,1)],
  .minus 13421453 2 [(2,0,2),(11,0,1),(305033,903,1)],
  .minus 12025621889 3 [(2,0,7),(7,0,1),(13421453,904,1)],
  .minus3 1000179835017203596876273118483603045194107703 3 [(2,0,1),(3,0,1),(179,0,1),(271,0,1),(12025621889,905,1)] 2241456790900132,
  .minus 824650344343942851235932720075085971820845352926445211 2 [(2,0,1),(5,0,1),(7,0,1),(1187,0,1),(9923,0,1),(1000179835017203596876273118483603045194107703,906,1)],
  .minus 5561760237288467350675707334216328777144903906442176110835447 10 [(2,0,1),(11,0,1),(824650344343942851235932720075085971820845352926445211,907,1)],
  .minus 5272548704949467048440570552837079680733368903307182953072003757 5 [(2,0,2),(3,0,1),(79,0,1),(5561760237288467350675707334216328777144903906442176110835447,908,1)],
  .ecpp 90687837725130833233177813508797758337792683169486195097003899515131 54188052231862736449368259267217203441519075755117688787059162637021 66354647396285435377304777347744055073610278226573857557040741596391 836861932 23568157754732476209470652347731643807066111377731924219687114348800 17200 5272548704949467048440570552837079680733368903307182953072003757 909 51495766216919024139863407154505137589478575571851239651862023080548 41841139169783850775099746307754687082859354987397635451719797708417,
  .minus 33037 2 [(2,0,2),(3,0,1),(2753,0,1)],
  .minus 210839 13 [(2,0,1),(271,0,1)],
  .minus 171029 2 [(2,0,2),(11,0,1),(13,0,2)],
  .minus 342059 2 [(2,0,1),(171029,913,1)],
  .minus 86198869 10 [(2,0,2),(3,0,2),(7,0,1),(342059,914,1)],
  .minus3 35576736835577401 11 [(2,0,3),(3,0,3),(5,0,2),(17,0,1),(31,0,1)] 2735202,
  .comb 18393067858631714003885997333569069952248609153433456085099504270961817120163 2 [(2,0,1),(3,0,1),(331,0,1),(659,0,1),(33037,911,1),(210839,912,1),(86198869,915,1)] 2 18393067858631714003885997333569069952248609153433456085099504270961817120160 18393067858631714003885997333569069952248609153433456085099504270961817120161 [(2,0,2),(7,0,1),(35576736835577401,916,1)],
  .minus3 4658497 5 [(2,0,6),(3,0,1)] 67,
  .minus3 26130015577 5 [(2,0,3),(3,0,2),(7,0,2)] 1191,
  .minus 4024022398859 2 [(2,0,1),(7,0,1),(11,0,1),(26130015577,919,1)],
  .minus3 524637233 3 [(2,0,4),(7,0,1),(199,0,1)] 1250
]
private noncomputable def certs_15 : List Cert := [
  .minus 8722711424629189477159 3 [(2,0,1),(3,0,1),(103,0,1),(439,0,1),(524637233,921,1)],
  .minus 1542974149169976958426212434452219357607 5 [(2,0,1),(37,0,1),(8722711424629189477159,922,1)],
  .minus 7242720656203871842852641167318717664607259 2 [(2,0,1),(2347,0,1),(1542974149169976958426212434452219357607,923,1)],
  .minus 39794709813462066883052908411299270501379475666926549 2 [(2,0,2),(3,0,1),(443,0,1),(7242720656203871842852641167318717664607259,924,1)],
  .minus 18393067858631714003885997333569069952248609153433456085099504270961817124913 3 [(2,0,4),(23,0,1),(67,0,1),(4658497,918,1),(4024022398859,920,1),(39794709813462066883052908411299270501379475666926549,925,1)],
  .minus3 881813 2 [(2,0,2),(89,0,1)] 340,
  .minus3 84089 3 [(2,0,3),(23,0,1)] 88,
  .minus 2522671 3 [(2,0,1),(3,0,1),(5,0,1),(84089,928,1)],
  .minus3 19793858797 2 [(2,0,2),(3,0,2),(113,0,1)] 413,
  .minus3 104924555751546999431067080715083656508093509372801529882076429121419984341 3 [(2,0,2),(5,0,1),(4159,0,1),(881813,927,1),(2522671,929,1),(19793858797,930,1)] 2550448029781551319124337592,
  .minus3 4764211 17 [(2,0,1),(3,0,1),(5,0,1),(11,0,1)] 246,
  .minus 96362872861 6 [(2,0,2),(3,0,1),(5,0,1),(5843,0,1)],
  .minus3 56921 3 [(2,0,3),(5,0,1)] 19,
  .minus 113843 2 [(2,0,1),(56921,934,1)],
  .minus3 228457 5 [(2,0,3),(3,0,2)] 0,
  .minus 20459238179 2 [(2,0,1),(228457,936,1)],
  .minus3 658448479001265558646432658683610310957576641709851 2 [(2,0,1),(5,0,2),(113843,935,1),(20459238179,937,1)] 77821357517262899,
  .minus 104924555751546999431067080715083656508093509372801529882076429121419989101 2 [(2,0,2),(3,0,1),(5,0,2),(13,0,1),(89,0,1),(4764211,932,1),(96362872861,933,1),(658448479001265558646432658683610310957576641709851,938,1)],
  .minus3 37571 2 [(2,0,1),(5,0,1),(13,0,1)] 28,
  .minus 225427 2 [(2,0,1),(3,0,1),(37571,940,1)],
  .minus3 2771959 6 [(2,0,1),(3,0,1),(7,0,1),(31,0,1)] 826,
  .minus3 81100163 5 [(2,0,1),(11,0,1),(13,0,1),(23,0,1)] 5750,
  .minus 178744759253 2 [(2,0,2),(19,0,1),(29,0,1),(81100163,943,1)],
  .plus3 421622455043972677304805445239541076590461653102853985193700944796193 5 229975884569439642166257515585204223594797265328829446469291424434289 268305198664346249193967101516071594193930142883634354214173328506669 [(2,0,1),(225427,941,1),(2771959,942,1),(178744759253,944,1)] 78247426486702013290063 145138622429755484239395,
  .minus3 2477131823 5 [(2,0,1),(11,0,1),(1021,0,1)] 20432,
  .minus3 1190036869121 15 [(2,0,12),(5,0,1)] 5507,
  .plus3 421622455043972677304805445239541076590461653102853985193700944800963 2 421622455043972677304805445239541076590461653102853985193700944800960 421622455043972677304805445239541076590461653102853985193700944800961 [(2,0,2),(23,0,1),(137,0,1),(2477131823,946,1),(1190036869121,947,1)] 15387390503017777655093893 21767666317719124739002239,
  .minus 3937035871 3 [(2,0,1),(3,0,2),(5,0,1),(773,0,1)],
  .minus 11850477971711 11 [(2,0,1),(5,0,1),(7,0,1),(43,0,1),(3937035871,949,1)],
  .minus 543457218398033590892613060893 2 [(2,0,2),(7,0,1),(79,0,1),(167,0,1),(5333,0,1),(11850477971711,950,1)],
  .minus 1345984993150144225716819882933132354039161889503614610942251 7 [(2,0,1),(3,0,1),(5,0,3),(1163,0,1),(5119,0,1),(543457218398033590892613060893,951,1)],
  .minus 12113243093284462664819097775612276079204890912739580828530003680039 21 [(2,0,1),(3,0,1),(191,0,1),(7853,0,1),(1345984993150144225716819882933132354039161889503614610942251,952,1)],
  .minus3 33073 5 [(2,0,4),(3,0,1)] 15,
  .minus 124799 11 [(2,0,1),(23,0,1),(2713,0,1)],
  .minus3 5585119 7 [(2,0,1),(3,0,1),(7,0,2)] 180,
  .minus 1697876177 3 [(2,0,4),(19,0,1),(5585119,956,1)],
  .minus3 18773 2 [(2,0,2),(13,0,1)] 48,
  .minus3 594953155343 7 [(2,0,1),(7,0,1),(13,0,1),(467,0,1)] 30434,
  .comb 12113243093284462664819097775612276079204890912739580828530003684819 2 [(2,0,1),(33073,954,1),(124799,955,1),(1697876177,957,1)] 2 12113243093284462664819097775612276079204890912739580828530003684816 12113243093284462664819097775612276079204890912739580828530003684817 [(2,0,2),(3,0,4),(5,0,1),(1153,0,1),(18773,958,1),(594953155343,959,1)],
  .minus 39623 5 [(2,0,1),(11,0,1),(1801,0,1)],
  .minus 4120793 3 [(2,0,3),(13,0,1),(39623,961,1)],
  .minus 13105654435990007 5 [(2,0,1),(11,0,1),(29,0,1),(191,0,1),(4120793,962,1)],
  .minus3 164767591 6 [(2,0,1),(3,0,2),(5,0,1),(13,0,1)] 426,
  .minus3 1251241377799474982233491229 6 [(2,0,2),(3,0,3),(919,0,1),(164767591,964,1)] 11098033570900,
  .minus 611574701930147638363377879001147219163740417 5 [(2,0,8),(3,0,1),(13,0,1),(1251241377799474982233491229,965,1)],
  .plus 3714704739523716755419157237052968209200559292857 5 2701603446926339458486659808765795061236770394807 675400861731584864621664952191448765309192598702 [(2,0,1),(3037,0,1),(611574701930147638363377879001147219163740417,966,1)],
  .minus 13826152808012716961866890661182304498048222030058582008797328319717 2 [(2,0,2),(71,0,1),(13105654435990007,963,1),(3714704739523716755419157237052968209200559292857,967,1)],
  .minus3 278030811433 10 [(2,0,3),(3,0,1),(11,0,1),(43,0,1)] 5526,
  .minus 371449164074489 3 [(2,0,3),(167,0,1),(278030811433,969,1)],
  .minus3 1102441 13 [(2,0,3),(3,0,1),(5,0,1)] 64,
  .minus 16184324177405459 2 [(2,0,1),(23,0,1),(101,0,1),(1102441,971,1)],
  .plus 13826152808012716961866890661182304498048222030058582008797328324507 2 13826152808012716961866890661182304498048222030058582008797328324504 13826152808012716961866890661182304498048222030058582008797328324505 [(2,0,2),(23,0,1),(3079,0,1),(371449164074489,970,1),(16184324177405459,972,1)],
  .minus3 264301 10 [(2,0,2),(3,0,1),(5,0,2)] 280,
  .minus3 31247 5 [(2,0,1),(17,0,1)] 0,
  .minus 16229 2 [(2,0,2),(4057,0,1)],
  .minus3 2763701327 5 [(2,0,1),(16229,976,1)] 20230,
  .minus3 10589942078096065450965588662078463419409702825761 3 [(2,0,5),(5,0,1),(11,0,1),(31247,975,1),(2763701327,977,1)] 29288544878998478,
  .minus 325883759512748254166949966737578350007372220393975878726494162836471 29 [(2,0,1),(5,0,1),(31,0,1),(67,0,1),(173,0,1),(4663,0,1),(6949,0,1),(264301,974,1),(10589942078096065450965588662078463419409702825761,978,1)],
  .minus3 10593097 10 [(2,0,3),(3,0,1),(59,0,1)] 400,
  .minus3 5741516704037 2 [(2,0,2),(17,0,1),(971,0,1)] 62938,
  .plus3 325883759512748254166949966737578350007372220393975878726494162841271 13 271569799593956878472458305614648625006143516994979898938745135701058 271569799593956878472458305614648625006143516994979898938745135701059 [(2,0,3),(3,0,1),(11,0,1),(109,0,1),(10593097,980,1),(5741516704037,981,1)] 244207557453829011512375 1505961521047165265468689,
  .minus3 414107399369 3 [(2,0,3),(13,0,1),(127,0,1)] 10186,
  .minus3 3202429 2 [(2,0,2),(3,0,1),(23,0,1)] 0,
  .minus3 6593371 2 [(2,0,1),(3,0,1),(5,0,1),(7,0,1)] 104,
  .minus 65933711 7 [(2,0,1),(5,0,1),(6593371,985,1)],
  .minus 131867423 5 [(2,0,1),(65933711,986,1)],
  .comb 261659352163650203563407387849338496649222169305301 3 [(2,0,2),(5,0,2),(83,0,1),(1187,0,1),(3202429,984,1)] 2 3 2 [(2,0,1),(3,0,2),(53,0,1),(89,0,1),(103,0,1),(131867423,987,1)],
  .minus 75357893423131258626261327700609487034975984759926689 11 [(2,0,5),(3,0,2),(261659352163650203563407387849338496649222169305301,988,1)]
]
private noncomputable def certs_16 : List Cert := [
  .ecpp 16578736553088876897777492087044839911079856096367859703 10088401991898718430600795380208199156867636149346471322 1199355810236186654474699557790519467551805400775027647 901181429 16222896848867155810425105066552584861659459318380858821 220 75357893423131258626261327700609487034975984759926689 989 5503442037685394033986424472139426932521053513756683025 9950622493987724685520354584686174335603308755101170691,
  .plus 13730754957646828032119243408378229664136432833099309256731965454813 2 3 2 [(2,0,1),(414107399369,983,1),(16578736553088876897777492087044839911079856096367859703,990,1)],
  .minus3 316209263 5 [(2,0,1),(3041,0,1)] 3334,
  .minus3 898134979981 2 [(2,0,2),(3,0,1),(5,0,1),(7,0,1),(1879,0,1)] 348880,
  .plus3 13730754957646828032119243408378229664136432833099309256731965459623 5 6865377478823414016059621704189114832068216416549654628365982729810 6865377478823414016059621704189114832068216416549654628365982729811 [(2,0,3),(3,0,2),(821,0,1),(316209263,992,1),(898134979981,993,1)] 10869158223102215058143875 5918567025672741935601461,
  .minus 93563 5 [(2,0,1),(7,0,1),(41,0,1)],
  .minus 26315169679 3 [(2,0,1),(3,0,4),(7,0,1),(2417,0,1)],
  .minus 616564425578971 11 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(71,0,1),(26315169679,996,1)],
  .minus3 82796871362615351579658021024458608973977371846471331743556909267 2 [(2,0,1),(3,0,1),(53,0,1),(103,0,1),(1973,0,1),(93563,995,1),(616564425578971,997,1)] 3410952598362331414592173336,
  .minus 305851642813501108735256729664350101549872411600865099460699222832299 2 [(2,0,1),(1847,0,1),(82796871362615351579658021024458608973977371846471331743556909267,998,1)],
  .minus 335823382983473782589 2 [(2,0,2),(37,0,1),(61,0,1),(617,0,1),(3329,0,1)],
  .minus3 305851642813501108735256729664350101549872411600865099460699222837119 3 [(2,0,1),(3,0,1),(13,0,1),(47,0,1),(335823382983473782589,1000,1)] 124254852772913649228456,
  .minus3 10663111 3 [(2,0,1),(3,0,3),(5,0,1)] 68,
  .minus 3177607079 11 [(2,0,1),(149,0,1),(10663111,1002,1)],
  .minus3 340973649559 7 [(2,0,1),(3,0,2),(53,0,1),(181,0,1)] 75252,
  .minus3 66574148137910049023887894340998648680666384771202781329602960282101789 2 [(2,0,2),(41,0,2),(53,0,1),(3177607079,1003,1),(340973649559,1004,1)] 65653717075797464692516106,
  .minus3 563512591 3 [(2,0,1),(3,0,2),(5,0,1),(37,0,1)] 2722,
  .minus 5635125911 7 [(2,0,1),(5,0,1),(563512591,1006,1)],
  .minus 45081007289 3 [(2,0,3),(5635125911,1007,1)],
  .minus3 75209 3 [(2,0,3),(7,0,1)] 54,
  .minus3 214651 3 [(2,0,1),(3,0,4)] 28,
  .minus 1481014196339 2 [(2,0,1),(71,0,1),(214651,1010,1)],
  .plus3 137786958436787508956641695168163236250755775146569 3 12526087130617046268785608651651203295523252286053 112734784175553416419070477864860829659709270574466 [(2,0,1),(3,0,1),(5,0,1),(31,0,1),(269,0,1),(75209,1009,1),(1481014196339,1011,1)] 12909448627371151332401 14955886097181529592269,
  .minus 3072373599223487874715196518859703841919352274218195563 2 [(2,0,1),(137786958436787508956641695168163236250755775146569,1012,1)],
  .plus 66574148137910049023887894340998648680666384771202781329602960282106619 2 14472640899545662831279977030651880147970953211131039419478904409153614 2894528179909132566255995406130376029594190642226207883895780881830723 [(2,0,2),(3,0,1),(5,0,1),(8011,0,1),(45081007289,1008,1),(3072373599223487874715196518859703841919352274218195563,1013,1)],
  .minus3 298801 7 [(2,0,4),(3,0,2)] 58,
  .minus3 12743 5 [(2,0,1),(23,0,1)] 0,
  .minus3 1524452638337 3 [(2,0,7),(17,0,2)] 1243,
  .minus3 305446081 7 [(2,0,6),(3,0,1),(5,0,1)] 411,
  .minus 3054460811 6 [(2,0,1),(5,0,1),(305446081,1018,1)],
  .minus 132076339 2 [(2,0,1),(3,0,1),(59,0,1),(509,0,1)],
  .minus 1192649341171 2 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(43,0,1),(132076339,1020,1)],
  .minus3 837753406581387506629974724040519321398028407 3 [(2,0,1),(3,0,1),(3054460811,1019,1),(1192649341171,1021,1)] 16470725176709318462034,
  .minus 488228442801996009721307856374220440933911505272652032098094111 6 [(2,0,1),(3,0,1),(5,0,1),(12743,1016,1),(1524452638337,1017,1),(837753406581387506629974724040519321398028407,1022,1)],
  .plus 291766293875358419401473017584946883942987383373947399685885236921821 2 3 2 [(2,0,1),(298801,1015,1),(488228442801996009721307856374220440933911505272652032098094111,1023,1)],
  .minus3 320843 2 [(2,0,1),(59,0,1)] 0,
  .minus 96252901 6 [(2,0,2),(3,0,1),(5,0,2),(320843,1025,1)],
  .minus 88910615402803 2 [(2,0,1),(3,0,2),(613,0,1),(4783,0,1)],
  .plus3 291766293875358419401473017584946883942987383373947399685885236926661 2 3 2 [(2,0,1),(3,0,1),(179,0,1),(449,0,1),(7151,0,1),(96252901,1026,1),(88910615402803,1027,1)] 26803767287996325040311646938509 2707295111672793224177842724869,
  .minus3 221093 2 [(2,0,2),(31,0,1)] 46,
  .minus 665319320797 5 [(2,0,2),(3,0,1),(13,0,1),(53,0,1),(337,0,1)],
  .minus 2761075181307551 11 [(2,0,1),(5,0,2),(83,0,1),(665319320797,1030,1)],
  .minus 14196121 23 [(2,0,3),(3,0,1),(5,0,1),(281,0,1)],
  .minus 312314663 5 [(2,0,1),(11,0,1),(14196121,1032,1)],
  .minus 4104854679647791 11 [(2,0,1),(3,0,3),(5,0,1),(312314663,1033,1)],
  .minus 11255511531594242923 5 [(2,0,1),(3,0,1),(457,0,1),(4104854679647791,1034,1)],
  .plus 7039893985178185960571706012802517483186481227367843733345535763235775464601 3 1624590919656504452439624464492888649966111052469502400002815945362102030294 2166121226208672603252832619323851533288148069959336533337087927149469373724 [(2,0,1),(3,0,1),(221093,1029,1),(2761075181307551,1031,1),(11255511531594242923,1035,1)],
  .minus3 16141 6 [(2,0,2),(3,0,1),(5,0,1)] 28,
  .minus3 1797032438731 2 [(2,0,1),(3,0,3),(5,0,1),(19,0,1),(37,0,1)] 166842,
  .minus3 7039893985178185960571706012802517483186481227367843733345535763235775469451 3 [(2,0,1),(3,0,1),(5,0,2),(43,0,1),(71,0,1),(1979,0,1),(16141,1037,1),(1797032438731,1038,1)] 18388636761102828799728117,
  .minus3 6164762113 5 [(2,0,9),(3,0,2)] 1518,
  .minus 73977145357 2 [(2,0,2),(3,0,1),(6164762113,1040,1)],
  .minus3 1259329 17 [(2,0,6),(3,0,1)] 28,
  .minus 27705239 7 [(2,0,1),(11,0,1),(1259329,1042,1)],
  .minus 60010982916201157 5 [(2,0,2),(3,0,1),(7,0,1),(17,0,1),(27705239,1043,1)],
  .minus3 253308616418304625375210224410766459668981807702054677118562114566383 3 [(2,0,1),(3,0,1),(41,0,1),(79,0,1),(73977145357,1041,1),(60010982916201157,1044,1)] 47318282896891016675432458531246,
  .minus 56023000277 2 [(2,0,2),(577,0,1),(617,0,1)],
  .minus 867443 2 [(2,0,1),(17,0,1),(31,0,1)],
  .minus 93023051945891 2 [(2,0,1),(5,0,1),(11,0,1),(29,0,1),(867443,1047,1)],
  .minus3 501429956749223368135447313064782729335795566488100617 3 [(2,0,3),(56023000277,1046,1),(93023051945891,1048,1)] 20031224728425766683782782,
  .minus 225004811206958856853850644178290866697883919449791649846529569 6 [(2,0,5),(13,0,1),(41,0,1),(501429956749223368135447313064782729335795566488100617,1049,1)]
]
private noncomputable def certs_17 : List Cert := [
  .minus 7036350456064017371533617344743511983376225929033884474000672681769 11 [(2,0,3),(3,0,1),(1303,0,1),(225004811206958856853850644178290866697883919449791649846529569,1050,1)],
  .ecpp 253308616418304625375210224410766459668981807702054677118562114571243 105234090351463953787960696521545124025927989106080640952742770020373 224748325941386813509017670165648985257564588042125746976511064884245 940074104 41672222354954347089665790519236181770712735087312793375298508622628 36 7036350456064017371533617344743511983376225929033884474000672681769 1051 138962688174905054961497579937821922833538115755187646365054149385138 96219456080970377775059884835216597038723016881267234391354732970970,
  .minus3 45281 3 [(2,0,5),(5,0,1)] 122,
  .minus 12149 2 [(2,0,2),(3037,0,1)],
  .minus 1117709 2 [(2,0,2),(23,0,1),(12149,1054,1)],
  .minus 6100379 2 [(2,0,1),(1321,0,1)],
  .minus 477523112615707 2 [(2,0,1),(3,0,1),(6100379,1056,1)],
  .plus3 10588425291780008258695654093301760360793111148359961520815693 2 3 2 [(2,0,1),(3,0,1),(251,0,1),(5261,0,1),(1117709,1055,1),(477523112615707,1057,1)] 3142226081130497156071689661 1086566835790090300267906697,
  .minus 445892671642494215184658059088881220134277765295265298390371517101691 3 [(2,0,1),(3,0,1),(5,0,1),(31,0,1),(45281,1053,1),(10588425291780008258695654093301760360793111148359961520815693,1058,1)],
  .minus3 600414151331 2 [(2,0,1),(5,0,1),(7,0,1),(17,0,1),(31,0,1)] 7306,
  .minus3 22637533553 3 [(2,0,4),(3851,0,1)] 59316,
  .minus3 5411797537 5 [(2,0,5),(3,0,1),(157,0,1)] 12406,
  .minus 2630133602983 3 [(2,0,1),(3,0,5),(5411797537,1062,1)],
  .plus 1160377878997245908146391809026368563508558967579228509 2 3 2 [(2,0,1),(3,0,1),(5,0,1),(23,0,1),(41,0,1),(22637533553,1061,1),(2630133602983,1063,1)],
  .minus 445892671642494215184658059088881220134277765295265298390371517106561 3 [(2,0,7),(5,0,1),(600414151331,1060,1),(1160377878997245908146391809026368563508558967579228509,1064,1)],
  .minus3 189517 2 [(2,0,2),(3,0,1),(17,0,1)] 112,
  .minus 10991987 2 [(2,0,1),(29,0,1),(189517,1066,1)],
  .minus3 10968943 5 [(2,0,1),(3,0,1),(151,0,1)] 328,
  .minus 43875773 2 [(2,0,2),(10968943,1068,1)],
  .minus 6318111313 5 [(2,0,4),(3,0,2),(43875773,1069,1)],
  .minus3 292283053441 13 [(2,0,7),(3,0,1),(5,0,1),(7,0,1)] 1328,
  .plus3 1637298965394655683640373574212429323996812534462480286903783995999163289567 5 818649482697327841820186787106214661998406267231240143451891997999581644782 818649482697327841820186787106214661998406267231240143451891997999581644783 [(2,0,5),(3,0,2),(10991987,1067,1),(6318111313,1070,1),(292283053441,1071,1)] 5045875640535481986479004869485 800135015216462505548652542963,
  .minus3 259159 6 [(2,0,1),(3,0,1),(47,0,1)] 72,
  .minus 34549811 6 [(2,0,1),(5,0,1),(31,0,1),(59,0,1)],
  .minus 69099623 5 [(2,0,1),(34549811,1074,1)],
  .minus3 313378889 3 [(2,0,3),(211,0,1)] 1658,
  .minus 3399534187873 5 [(2,0,5),(3,0,1),(113,0,1),(313378889,1076,1)],
  .minus 57301392429163411181 2 [(2,0,2),(5,0,1),(19,0,1),(3399534187873,1077,1)],
  .minus 1637298965394655683640373574212429323996812534462480286903783995999163294447 3 [(2,0,1),(3,0,3),(11,0,1),(911,0,1),(259159,1073,1),(69099623,1075,1),(57301392429163411181,1078,1)],
  .minus3 1145843 2 [(2,0,1),(199,0,1)] 92,
  .minus3 9552094501586911 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(13,0,1),(293,0,1)] 202308,
  .minus3 441526378154944043135238644574194584473084409120700874891414738715429 2 [(2,0,2),(3,0,2),(41,0,1),(2957,0,1),(1145843,1080,1),(9552094501586911,1081,1)] 20110187191615487094210367348,
  .minus3 609421 6 [(2,0,2),(3,0,1),(5,0,1),(7,0,1)] 190,
  .minus3 776569 11 [(2,0,3),(3,0,1),(13,0,1)] 304,
  .minus 65696184263 5 [(2,0,1),(776569,1084,1)],
  .minus 1269041 3 [(2,0,4),(5,0,1),(29,0,1)],
  .minus 36931631183 5 [(2,0,1),(1269041,1086,1)],
  .minus 4210205954863 3 [(2,0,1),(3,0,1),(19,0,1),(36931631183,1087,1)],
  .plus3 538733516656565874105889920737901847 3 538733516656565874105889920737901845 538733516656565874105889920737901846 [(2,0,3),(31,0,1),(4210205954863,1088,1)] 899896081266107 144234995539917,
  .minus 212356418273542388124349227638349988011120202567 6 [(2,0,1),(3,0,1),(65696184263,1085,1),(538733516656565874105889920737901847,1089,1)],
  .minus 1066446975348754395364762091270397752169538436971397499947 2 [(2,0,1),(383,0,1),(419,0,1),(212356418273542388124349227638349988011120202567,1090,1)],
  .plus 441526378154944043135238644574194584473084409120700874891414738720319 3 441526378154944043135238644574194584473084409120700874891414738720317 441526378154944043135238644574194584473084409120700874891414738720318 [(2,0,6),(5,0,1),(11,0,1),(193,0,1),(609421,1083,1),(1066446975348754395364762091270397752169538436971397499947,1091,1)],
  .minus 13331 2 [(2,0,1),(5,0,1),(31,0,1)],
  .minus 360806554469 2 [(2,0,2),(439,0,1),(13331,1093,1)],
  .minus3 44266105016282361317375643359287121920118460817 5 [(2,0,4),(3,0,2),(17,0,1),(6949,0,1),(360806554469,1094,1)] 5329661413583732760
]
private noncomputable def certs_18 : List Cert := [
  .ecpp 259930568655610025655629752063200910360998597495997 0 125 953143657 26488709930743894464578665675029786029200507091017 5872 44266105016282361317375643359287121920118460817 1095 116320739360307977395147027322111588192885682295619 109546528971728472068536644274076764499073866409809,
  .minus 4022552812342492901565109488629097946647373698470223966040040980867 3 [(2,0,1),(3,0,1),(7,0,1),(17,0,1),(761,0,1),(259930568655610025655629752063200910360998597495997,1096,1)],
  .ecpp 374097411547851839845555182442506144684520744645643238504091830007339 0 81 48275717 57250609746983862478297617216338002040480348522307156423394510349027 93 4022552812342492901565109488629097946647373698470223966040040980867 1097 140459432205291207707765676498139786139516016460177271302275261773827 49689444903602789077188753567855933723091523471077191553317110821298,
  .minus3 41113 5 [(2,0,3),(3,0,2)] 66,
  .minus 427151 29 [(2,0,1),(5,0,2),(8543,0,1)],
  .minus 15377437 2 [(2,0,2),(3,0,2),(427151,1100,1)],
  .minus3 238347866893 2 [(2,0,2),(3,0,1),(53,0,1),(677,0,1)] 122988,
  .minus 2383478668931 2 [(2,0,1),(5,0,1),(238347866893,1102,1)],
  .minus 19067829351449 3 [(2,0,3),(2383478668931,1103,1)],
  .minus3 10480257745747127359840785894290871458217653141287605321690721 7 [(2,0,5),(3,0,1),(5,0,1),(41113,1099,1),(15377437,1101,1),(19067829351449,1104,1)] 4697568722377673274990234160,
  .plus 374097411547851839845555182442506144684520744645643238504091830012239 7 249398274365234559897036788295004096456347163097095492336061220008158 249398274365234559897036788295004096456347163097095492336061220008159 [(2,0,4),(3,0,2),(5,0,1),(11,0,1),(4507,0,1),(10480257745747127359840785894290871458217653141287605321690721,1105,1)],
  .minus3 87856429 2 [(2,0,2),(3,0,1),(11,0,1),(29,0,1)] 3810,
  .minus 66243747467 2 [(2,0,1),(13,0,1),(29,0,1),(87856429,1107,1)],
  .minus3 24710227907 2 [(2,0,1),(7,0,1),(13,0,1),(17,0,1)] 879,
  .minus3 41132292781 7 [(2,0,2),(3,0,1),(5,0,1),(2083,0,1)] 79150,
  .plus 1788926333899483525186933267217795009908751 7 1192617555932989016791288844811863339939166 1192617555932989016791288844811863339939167 [(2,0,4),(3,0,1),(23,0,1),(24710227907,1109,1),(41132292781,1110,1)],
  .minus 9533639597252114536849636128258186975193325142324907301839 33 [(2,0,1),(3,0,1),(139,0,1),(1788926333899483525186933267217795009908751,1111,1)],
  .plus 205623152404758210585575128718453393058801213307311252063971812476526011043 2 205623152404758210585575128718453393058801213307311252063971812476526011040 205623152404758210585575128718453393058801213307311252063971812476526011041 [(2,0,2),(23,0,1),(3539,0,1),(66243747467,1108,1),(9533639597252114536849636128258186975193325142324907301839,1112,1)],
  .minus 74846827475331988653149346853517035073403641643861295751285739741455468019653 2 [(2,0,2),(7,0,1),(13,0,1),(205623152404758210585575128718453393058801213307311252063971812476526011043,1113,1)],
  .minus 10061 3 [(2,0,2),(5,0,1),(503,0,1)],
  .minus3 84829918484653 2 [(2,0,2),(3,0,1),(11,0,1),(7877,0,1)] 484150,
  .minus 14207 5 [(2,0,1),(7103,0,1)],
  .minus 16808699497 11 [(2,0,3),(3,0,1),(14207,1117,1)],
  .minus 375069320576059 3 [(2,0,1),(3,0,1),(3719,0,1),(16808699497,1118,1)],
  .plus3 74846827475331988653149346853517035073403641643861295751285739741455468024563 2 74846827475331988653149346853517035073403641643861295751285739741455468024560 74846827475331988653149346853517035073403641643861295751285739741455468024561 [(2,0,2),(10061,1115,1),(84829918484653,1116,1),(375069320576059,1119,1)] 690551041488919106150441414455439 589896326506828609856615302921149,
  .minus3 22619 2 [(2,0,1),(43,0,1)] 3,
  .minus3 236017 5 [(2,0,4),(3,0,2)] 54,
  .minus 44053 2 [(2,0,2),(3,0,1),(3671,0,1)],
  .minus 176213 2 [(2,0,2),(44053,1123,1)],
  .minus 46520233 10 [(2,0,3),(3,0,1),(11,0,1),(176213,1124,1)],
  .minus3 1467829837 2 [(2,0,2),(3,0,6)] 1818,
  .minus 10266001879979 2 [(2,0,1),(13,0,1),(269,0,1),(1467829837,1126,1)],
  .minus3 13367792872417395805739623589241423229879062498988158615799 3 [(2,0,1),(3,0,5),(46520233,1125,1),(10266001879979,1127,1)] 127145407728576844759212,
  .plus 428181248828304134559439219590201716162582209485588024721045271969261 2 3 2 [(2,0,1),(3,0,1),(22619,1121,1),(236017,1122,1),(13367792872417395805739623589241423229879062498988158615799,1128,1)],
  .minus 17921 3 [(2,0,9)],
  .minus 204301 6 [(2,0,2),(3,0,2),(5,0,2)],
  .minus 37999987 2 [(2,0,1),(3,0,1),(31,0,1),(204301,1131,1)],
  .minus 673649 3 [(2,0,4),(71,0,1)],
  .minus 70059497 5 [(2,0,3),(13,0,1),(673649,1133,1)],
  .minus3 81452325516193 5 [(2,0,5),(3,0,4),(137,0,1)] 333892,
  .minus 498588705902544619024494099831298516083365839921 19 [(2,0,4),(3,0,2),(5,0,1),(11,0,1),(13,0,3),(37,0,1),(479,0,1),(1481,0,1),(81452325516193,1135,1)],
  .plus 428181248828304134559439219590201716162582209485588024721045271974181 2 3 2 [(2,0,1),(3,0,2),(17921,1130,1),(37999987,1132,1),(70059497,1134,1),(498588705902544619024494099831298516083365839921,1136,1)]
]
private noncomputable def certs_19 : List Cert := [
  .minus3 2446781 3 [(2,0,2),(5,0,1),(7,0,1)] 114,
  .minus 45337 5 [(2,0,3),(3,0,1),(1889,0,1)],
  .minus 69907205803 2 [(2,0,1),(3,0,1),(7,0,1),(45337,1139,1)],
  .minus 19713832036447 21 [(2,0,1),(3,0,1),(47,0,1),(69907205803,1140,1)],
  .plus3 140509442358837960396579017141182965370163882808513874646410243861697 3 79670302368413276513524184976959413354216634582147042325284158890654 78221751416260307849641927068287424020503604862471641555733537819914 [(2,0,1),(3,0,1),(3659,0,1),(2446781,1138,1),(19713832036447,1141,1)] 367767662142155302748305 691192960700638281558773,
  .plus 83462608761149748475567936181862681429877346388257241539967684853848017 3 2 1 [(2,0,1),(3,0,3),(11,0,1),(140509442358837960396579017141182965370163882808513874646410243861697,1142,1)],
  .ecpp 110462261919729125208923310129078167696275440626431220881482664296800319902827 104826432229947026983978243285757853017894040594470444305896814077575813785332 69884288153298017989318828857171902011929360396313629537264542718383875856888 183275715 40739533208395073874301632209136930149873834527550870395741930602220160825195 1323494 83462608761149748475567936181862681429877346388257241539967684853848017 1143 23928934612865378038860295973240296271046755860216486021955563691166243516919 83128088632848933935388504240343937841865389314075589065303829839680931841917,
  .minus 160567361 3 [(2,0,6),(5,0,1),(151,0,1)],
  .minus 171807076271 19 [(2,0,1),(5,0,1),(107,0,1),(160567361,1145,1)],
  .minus 1374456610169 3 [(2,0,3),(171807076271,1146,1)],
  .minus 15307 3 [(2,0,1),(3,0,1),(2551,0,1)],
  .minus 6013010089 17 [(2,0,3),(3,0,2),(1741,0,1)],
  .minus3 156253 2 [(2,0,2),(3,0,1),(29,0,1)] 100,
  .minus 45119 7 [(2,0,1),(17,0,1),(1327,0,1)],
  .minus 90239 7 [(2,0,1),(45119,1151,1)],
  .minus 25086443 2 [(2,0,1),(139,0,1),(90239,1152,1)],
  .minus 351210203 2 [(2,0,1),(7,0,1),(25086443,1153,1)],
  .minus3 135110010855331680444531773638479305083 2 [(2,0,1),(3,0,4),(156253,1150,1),(351210203,1154,1)] 7426287782988516,
  .ecpp 30805082475015623141141694504539838335537 9115789711994419092786827965629135833951 18231579423988838185573655931258271667902 591359925 9986019672727625255774185958134064482088 228 135110010855331680444531773638479305083 1155 25361932318734425645761755180572029094503 19940352827415830130177235996578990449582,
  .plus 935660575125413780822967946186332219895285745537789608829 2 801994778678926097848258239588284759910244924746676807569 668328982232438414873548532990237299925204103955564006307 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(15307,1148,1),(6013010089,1149,1),(30805082475015623141141694504539838335537,1156,1)],
  .minus 1871321150250827561645935892372664439790571491075579217659 2 [(2,0,1),(935660575125413780822967946186332219895285745537789608829,1157,1)],
  .minus 110462261919729125208923310129078167695824337012167601324113005363654080528813 2 [(2,0,2),(3,0,4),(41,0,1),(53,0,1),(61,0,1),(1374456610169,1147,1),(1871321150250827561645935892372664439790571491075579217659,1158,1)],
  .ecpp 110462261919729125208923310129078167696275440626431220881482664296800319907757 84338839363846350708708810745539325162322759702262512472142974659441258262374 93046646882473942208780310540052272673640320010318748608589537871894278810835 223688730 92779841714376186699808396224972236882144579913092231004457059141400667747407 1 110462261919729125208923310129078167695824337012167601324113005363654080528813 1159 102364545017608235720622971072976507375133130954258533592100445087690459904448 82244560816482037008799899766437867969691574900504801432434425522409015593919
]
private noncomputable def certs_20 : List Cert := [
  .minus3 610578301 22 [(2,0,2),(3,0,1),(5,0,2),(19,0,1)] 4518,
  .minus3 53117 2 [(2,0,2),(7,0,2)] 74,
  .minus 14683 3 [(2,0,1),(3,0,1),(2447,0,1)],
  .minus3 2396588627 2 [(2,0,1),(14683,1163,1)] 22878,
  .minus3 3803385748986436511313866317576008742916251 11 [(2,0,1),(3,0,1),(5,0,4),(17,0,1),(23,0,1),(53117,1162,1),(2396588627,1164,1)] 31587877158897343168,
  .plus 1021796515812050385933850620527741776908818141182602439 3 185781184693100070169791021914134868528876025669564081 371562369386200140339582043828269737057752051339128160 [(2,0,3),(5,0,1),(11,0,1),(610578301,1161,1),(3803385748986436511313866317576008742916251,1165,1)],
  .minus 24557857461026818975534165813763745866226535205182667018927 5 [(2,0,1),(61,0,1),(197,0,1),(1021796515812050385933850620527741776908818141182602439,1166,1)],
  .minus 6842639026386980530015773730442769542277694279721321670359490134677 6 [(2,0,2),(3,0,1),(11,0,1),(24557857461026818975534165813763745866226535205182667018927,1167,1)],
  .minus 7047918197178589945916246942356052628546025108112961320470274838717311 17 [(2,0,1),(5,0,1),(103,0,1),(6842639026386980530015773730442769542277694279721321670359490134677,1168,1)],
  .minus 18443 2 [(2,0,1),(9221,0,1)],
  .minus3 99241 11 [(2,0,3),(3,0,1),(5,0,1)] 106,
  .minus 411743 10 [(2,0,1),(29,0,1),(31,0,1)],
  .minus 17293207 3 [(2,0,1),(3,0,1),(7,0,1),(411743,1172,1)],
  .minus 4323301751 13 [(2,0,1),(5,0,3),(17293207,1173,1)],
  .minus 1072178834249 3 [(2,0,3),(31,0,1),(4323301751,1174,1)],
  .minus3 32292866882834318194347065027977331631367812637401884629875256993 5 [(2,0,5),(3,0,1),(18443,1170,1),(99241,1171,1),(1072178834249,1175,1)] 148933084435417156433188,
  .minus 7047918197178589945916246942356052628546025108112961320470274838722251 3 [(2,0,1),(3,0,2),(5,0,3),(97,0,1),(32292866882834318194347065027977331631367812637401884629875256993,1176,1)],
  .minus3 22381 10 [(2,0,2),(3,0,1),(5,0,1)] 12,
  .minus 268573 6 [(2,0,2),(3,0,1),(22381,1178,1)],
  .minus 1611439 7 [(2,0,1),(3,0,1),(268573,1179,1)],
  .minus3 240111117899 2 [(2,0,1),(43,0,1),(2179,0,1)] 156952,
  .minus 92936725363 3 [(2,0,1),(3,0,2),(13,0,1),(19,0,1),(709,0,1)],
  .minus 17572104284734589 2 [(2,0,2),(92936725363,1182,1)],
  .minus 133407415729704999689 3 [(2,0,3),(13,0,1),(73,0,1),(17572104284734589,1183,1)],
  .minus 1867703820215869995647 5 [(2,0,1),(7,0,1),(133407415729704999689,1184,1)],
  .minus 257743127189790059399287 3 [(2,0,1),(3,0,1),(23,0,1),(1867703820215869995647,1185,1)],
  .plus 6214123453465222170456276526127043917114891563 2 6214123453465222170456276526127043917114891560 6214123453465222170456276526127043917114891561 [(2,0,2),(257743127189790059399287,1186,1)],
  .minus 166326505393622140896047301639708380879763159494338204043077385788169 3 [(2,0,3),(8647,0,1),(1611439,1180,1),(240111117899,1181,1),(6214123453465222170456276526127043917114891563,1187,1)],
  .minus 36209 3 [(2,0,4),(31,0,1)],
  .minus 869017 10 [(2,0,3),(3,0,1),(36209,1189,1)],
  .minus3 6278315307449 3 [(2,0,3),(17,0,1),(2063,0,1)] 212288,
  .minus 1097712079 7 [(2,0,1),(3,0,1),(37,0,1),(739,0,1)],
  .minus 320531927069 2 [(2,0,2),(73,0,1),(1097712079,1192,1)],
  .minus 25642554165521 3 [(2,0,4),(5,0,1),(320531927069,1193,1)],
  .minus3 1363891731216053728751310019373201595895331 2 [(2,0,1),(5,0,1),(25642554165521,1194,1)] 55645928504792,
  .minus 132913990905194973247588384378643069698102024962254769248119 6 [(2,0,1),(3,0,1),(13,0,1),(199,0,1),(6278315307449,1191,1),(1363891731216053728751310019373201595895331,1195,1)],
  .plus 166326505393622140896047301639708380879763159494338204043077385793119 7 110884336929081427264031534426472253919842106329558802695384923862078 110884336929081427264031534426472253919842106329558802695384923862079 [(2,0,5),(3,0,2),(5,0,1),(869017,1190,1),(132913990905194973247588384378643069698102024962254769248119,1196,1)],
  .minus 49919 7 [(2,0,1),(11,0,1),(2269,0,1)],
  .minus 99839 11 [(2,0,1),(49919,1198,1)],
  .minus 11381647 3 [(2,0,1),(3,0,1),(19,0,1),(99839,1199,1)],
  .minus3 196841459197 6 [(2,0,2),(3,0,2),(29,0,1),(191,0,1)] 189532,
  .minus 44909 2 [(2,0,2),(103,0,1)],
  .minus 179033 3 [(2,0,3),(7,0,1),(23,0,1)],
  .minus3 183810920327 5 [(2,0,1),(11,0,1),(17,0,1),(103,0,1)] 33376,
  .minus 3686060824938257452549422611530902181253340847 6 [(2,0,1),(3,0,1),(7,0,1),(11,0,1),(13,0,1),(44909,1202,1),(179033,1203,1),(183810920327,1204,1)],
  .minus 862538233035552243896564891098231110413281758199 6 [(2,0,1),(3,0,2),(13,0,1),(3686060824938257452549422611530902181253340847,1205,1)],
  .minus 550561604299525139488152956247565310701239399385454497 11 [(2,0,5),(3,0,1),(61,0,1),(109,0,1),(862538233035552243896564891098231110413281758199,1206,1)],
  .minus 666072292855894763469085514807475083511911750205361398563037374118107286421 2 [(2,0,2),(3,0,3),(5,0,1),(11381647,1200,1),(196841459197,1201,1),(550561604299525139488152956247565310701239399385454497,1207,1)],
  .minus3 9655237 2 [(2,0,2),(3,0,2),(67,0,1)] 1590,
  .minus3 39918360562001 6 [(2,0,4),(5,0,3),(23,0,1)] 352,
  .minus 67433 3 [(2,0,3),(8429,0,1)],
  .minus 948395244581 2 [(2,0,2),(5,0,1),(7,0,1),(67433,1211,1)],
  .minus 585436917724443397519755715175611 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(401,0,1),(5927,0,1),(948395244581,1212,1)],
  .plus 31509530709503101391822461322669515534151827 2 31509530709503101391822461322669515534151824 31509530709503101391822461322669515534151825 [(2,0,2),(241,0,1),(585436917724443397519755715175611,1213,1)],
  .minus 86408355036791192870055330842870194636416658780904437 2 [(2,0,2),(3,0,1),(23,0,1),(431,0,1),(31509530709503101391822461322669515534151827,1214,1)],
  .minus 666072292855894763469085514807475083511911750205361398563037374118107291381 2 [(2,0,2),(5,0,1),(9655237,1209,1),(39918360562001,1210,1),(86408355036791192870055330842870194636416658780904437,1215,1)],
  .minus3 95383 3 [(2,0,1),(3,0,2),(7,0,1)] 0,
  .minus 2289193 10 [(2,0,3),(3,0,1),(95383,1217,1)],
  .minus3 10663139 2 [(2,0,1),(131,0,1)] 85,
  .minus 255915337 7 [(2,0,3),(3,0,1),(10663139,1219,1)],
  .minus3 2575546918520569109 2 [(2,0,2),(255915337,1220,1)] 468691924,
  .plus3 5003008567435382849012711135856393012784807673064916271450080703 5 2501504283717691424506355567928196506392403836532458135725040350 2501504283717691424506355567928196506392403836532458135725040351 [(2,0,6),(3,0,2),(2289193,1218,1),(2575546918520569109,1221,1)] 213039046165264788725132587 3183013164614876935630152725,
  .minus3 298606328686621 2 [(2,0,2),(3,0,5),(5,0,1),(23,0,1)] 56838,
  .minus3 2976529757 2 [(2,0,2),(4159,0,1)] 12560,
  .minus 41671416599 7 [(2,0,1),(7,0,1),(2976529757,1224,1)],
  .minus 8803634235610027663 3 [(2,0,1),(3,0,2),(41671416599,1225,1)],
  .plus 10928169551813555947677623868581 2 3 2 [(2,0,1),(3,0,4),(53,0,1),(8803634235610027663,1226,1)],
  .minus 72470196123905143305647315330511533265607171 2 [(2,0,1),(3,0,1),(5,0,1),(17,0,1),(61,0,1),(71,0,1),(113,0,1),(163,0,2),(10928169551813555947677623868581,1227,1)],
  .minus 5003008567435382849012711135856393012784807673064916271450085673 5 [(2,0,3),(3,0,2),(13,0,2),(19,0,1),(298606328686621,1223,1),(72470196123905143305647315330511533265607171,1228,1)],
  .minus 229194941 2 [(2,0,2),(5,0,1),(13,0,1),(59,0,1)],
  .minus 9536903 5 [(2,0,1),(31,0,1),(193,0,1)],
  .minus 19073807 5 [(2,0,1),(9536903,1231,1)],
  .minus3 84421 2 [(2,0,2),(3,0,2),(5,0,1)] 108,
  .minus 19079147 2 [(2,0,1),(113,0,1),(84421,1233,1)],
  .minus3 3848185377679 3 [(2,0,1),(3,0,1),(4903,0,1)] 18142,
  .minus 337374469223764273079703533348226432180420213286678752313 5 [(2,0,3),(3,0,1),(23,0,1),(19073807,1232,1),(19079147,1234,1),(3848185377679,1235,1)],
  .plus 885174880759962225887300584254089448058797033718714289724656250117453285833 3 2 1 [(2,0,1),(3,0,2),(7,0,1),(17,0,1),(1619,0,1),(3301,0,1),(229194941,1230,1),(337374469223764273079703533348226432180420213286678752313,1236,1)],
  .minus 159246171743 5 [(2,0,1),(7,0,1),(31,0,1),(2531,0,1)],
  .minus 361857349811 2 [(2,0,1),(5,0,1),(11,0,2),(7621,0,1)],
  .minus3 553913197 2 [(2,0,2),(3,0,1),(73,0,1)] 723
]
private noncomputable def certs_21 : List Cert := [
  .minus 49852187731 2 [(2,0,1),(3,0,2),(5,0,1),(553913197,1240,1)],
  .minus 1096748130083 2 [(2,0,1),(11,0,1),(49852187731,1241,1)],
  .minus3 885174880759962225887300584254089448058797033718714289724656250117453290813 2 [(2,0,2),(37,0,1),(159246171743,1238,1),(361857349811,1239,1),(1096748130083,1242,1)] 1100309749590394266533290396527240620,
  .minus 52903 3 [(2,0,1),(3,0,2),(2939,0,1)],
  .minus3 3657084840321551 11 [(2,0,1),(5,0,2),(11,0,2),(31,0,2)] 1090750,
  .minus 7314169680643103 5 [(2,0,1),(3657084840321551,1245,1)],
  .plus3 1103601913734665274846621460207403304831436979831 13 490489739437629011042942871203290357702860879923 245244869718814505521471435601645178851430439962 [(2,0,3),(3,0,1),(7,0,2),(19,0,2),(137,0,1),(7314169680643103,1246,1)] 41837476292709393367691 383565106224476158035805,
  .minus 35159944707334703978155089310653699120608386581821260626029 2 [(2,0,2),(43,0,1),(71,0,1),(863,0,1),(3023,0,1),(1103601913734665274846621460207403304831436979831,1247,1)],
  .minus 365480757229784895921185876481719616507752755358230657569805808999257 5 [(2,0,3),(3,0,2),(2729,0,1),(52903,1244,1),(35159944707334703978155089310653699120608386581821260626029,1248,1)],
  .minus3 77849015123101 6 [(2,0,2),(3,0,1),(5,0,2),(13,0,2)] 34031,
  .minus3 180361 7 [(2,0,3),(3,0,3)] 186,
  .minus3 295281797809903 6 [(2,0,1),(3,0,1),(107,0,1),(199,0,1)] 116548,
  .minus 6415769709042021931334584045721129051699080001 3 [(2,0,6),(5,0,4),(13,0,1),(180361,1251,1),(295281797809903,1252,1)],
  .minus 15228364884574370663382744853404984021156364806592944065408575375177 5 [(2,0,3),(3,0,1),(13,0,1),(79,0,1),(1237,0,1),(77849015123101,1250,1),(6415769709042021931334584045721129051699080001,1253,1)],
  .plus 365480757229784895921185876481719616507752755358230657569805809004247 5 182740378614892447960592938240859808253876377679115328784902904502122 182740378614892447960592938240859808253876377679115328784902904502123 [(2,0,3),(3,0,1),(15228364884574370663382744853404984021156364806592944065408575375177,1254,1)],
  .minus3 1479265232346887 5 [(2,0,1),(17,0,1),(53,0,1),(491,0,1)] 544774,
  .minus3 3979013 2 [(2,0,2),(89,0,1)] 140,
  .minus 1619843403752219 2 [(2,0,1),(379,0,1),(3979013,1257,1)],
  .minus 24375403539663391513 10 [(2,0,3),(3,0,2),(11,0,1),(19,0,1),(1619843403752219,1258,1)],
  .minus 5850096849519213963121 22 [(2,0,4),(3,0,1),(5,0,1),(24375403539663391513,1259,1)],
  .plus 36860712698557245364514157437491424698072421810839 3 36860712698557245364514157437491424698072421810837 36860712698557245364514157437491424698072421810838 [(2,0,3),(5,0,1),(241,0,1),(307,0,1),(1259,0,1),(5850096849519213963121,1260,1)],
  .minus 14504121015377833025625380899922923102416309211986061194735639179339 2 [(2,0,1),(7,0,1),(19,0,1),(1479265232346887,1256,1),(36860712698557245364514157437491424698072421810839,1261,1)],
  .minus3 54779 2 [(2,0,1),(61,0,1)] 82,
  .minus3 357509 2 [(2,0,2),(139,0,1)] 86,
  .minus3 764611 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1)] 70,
  .minus3 3258803967807923 2 [(2,0,1),(764611,1265,1)] 814604,
  .plus3 269703615147045874253884132915372886727217620811225058476247521 13 152441173778765059360891031647819457715383872632431554790922514 70357464820968488935795860760532057407100248907276102211195006 [(2,0,1),(8009,0,1),(54779,1263,1),(357509,1264,1),(3258803967807923,1266,1)] 80085863553253216647271256161 942188818120978888901121257593,
  .minus 14504121015377833025625380899922923102416309211986061194735639184339 2 [(2,0,1),(3,0,1),(8963,0,1),(269703615147045874253884132915372886727217620811225058476247521,1267,1)],
  .minus3 4065010657 13 [(2,0,5),(3,0,1),(7,0,1),(31,0,1)] 7644,
  .minus 865247 5 [(2,0,1),(43,0,1),(10061,1115,1)],
  .minus 20765929 22 [(2,0,3),(3,0,1),(865247,1270,1)],
  .minus3 3087971 2 [(2,0,1),(5,0,1),(109,0,1)] 652,
  .minus 24703769 3 [(2,0,3),(3087971,1272,1)],
  .minus 592890457 5 [(2,0,3),(3,0,1),(24703769,1273,1)],
  .minus3 26767225824965888567788104399743038176398083136908801 7 [(2,0,9),(3,0,1),(5,0,2),(6679,0,1),(20765929,1271,1),(592890457,1274,1)] 1636794448719857299719810,
  .plus 571747943621271379807953909978511295447863055804371989359 7 190582647873757126602651303326170431815954351934790663116 381165295747514253205302606652340863631908703869581326238 [(2,0,4),(3,0,1),(5,0,1),(89,0,1),(26767225824965888567788104399743038176398083136908801,1275,1)],
  .plus 13944968903629819984850563544564802341942633458328147063619753593177 3 3200484666406843930949309665965692340773719154370394408043877873845 3886302809208310487581304594386912128082373258878336066910423132525 [(2,0,1),(3,0,1),(4065010657,1269,1),(571747943621271379807953909978511295447863055804371989359,1276,1)],
  .minus3 66863 5 [(2,0,1),(101,0,1)] 128,
  .minus 36067 5 [(2,0,1),(3,0,1),(6011,0,1)],
  .minus 5480268851 2 [(2,0,1),(5,0,2),(7,0,1),(2083,0,1)],
  .minus3 69091961985957298352532458795211406154221 2 [(2,0,2),(3,0,2),(5,0,1),(11,0,1),(36067,1279,1),(5480268851,1280,1)] 223108865593472716,
  .minus 302659246279452833882788368943221394902952134691159 3 [(2,0,1),(3,0,1),(17,0,1),(137,0,1),(69091961985957298352532458795211406154221,1281,1)],
  .ecpp 478825995146609988731105815347674255461944663411609440317 209268113135030017878665052673265677964921296351876901843 458729405521093337739847245347293288951243973175657561440 94318973 75702618405196705185715907948551933315412573626702368471 1582063 302659246279452833882788368943221394902952134691159 1282 443198877750116707817598501508555954106869149528503802154 350310067570738819622654014919726022496928014617092578601,
  .minus 13944968903629819984850563544564802341942633458328147063619753598187 2 [(2,0,1),(89,0,1),(2447,0,1),(66863,1278,1),(478825995146609988731105815347674255461944663411609440317,1283,1)],
  .minus3 7756387 3 [(2,0,1),(3,0,1),(11,0,1),(17,0,1)] 180,
  .minus 12100894486441 7 [(2,0,3),(3,0,1),(5,0,1),(7756387,1285,1)],
  .minus3 74365061 2 [(2,0,2),(5,0,1),(7,0,1),(11,0,1)] 548,
  .minus 1338571099 10 [(2,0,1),(3,0,2),(74365061,1287,1)],
  .minus3 7359114437453350547354114314725942098308191966669823 3 [(2,0,1),(3,0,1),(37,0,1),(541,0,1),(1483,0,1),(1338571099,1288,1)] 42126370755057280,
  .plus 5887833406493518508907333861054731959524557500723114064033398248784336699 2 5887833406493518508907333861054731959524557500723114064033398248784336696 5887833406493518508907333861054731959524557500723114064033398248784336697 [(2,0,2),(5,0,2),(353,0,1),(1873,0,1),(12100894486441,1286,1),(7359114437453350547354114314725942098308191966669823,1289,1)],
  .minus 37633 5 [(2,0,8)],
  .minus3 11634080449 7 [(2,0,6),(3,0,1),(71,0,1)] 8254,
  .minus 1291641764860829353 7 [(2,0,3),(3,0,1),(11634080449,1292,1)],
  .minus3 20435155228869471480087955564171424449098421389179269846240157 2 [(2,0,2),(11,0,1),(1759,0,1),(1291641764860829353,1293,1)] 57317457613968132453186,
  .plus 5887833406493518508907333861054731959524557500723114064033398248784341719 19 2747655589696975304156755801825541581111460167004119896548919182766026134 4317744498095246906532044831440136770318008833863616980291158715775183927 [(2,0,3),(3,0,4),(5,0,1),(17,0,1),(139,0,1),(37633,1291,1),(20435155228869471480087955564171424449098421389179269846240157,1294,1)],
  .minus 69233 3 [(2,0,4),(4327,0,1)],
  .minus 509959 6 [(2,0,1),(3,0,2),(41,0,1)],
  .minus3 6272239892467048379550906348648701342568923532654463 3 [(2,0,1),(3,0,3),(23,0,1),(31,0,1),(1483,0,1),(69233,1296,1),(509959,1297,1)] 907583775312965284,
  .minus 9394055935960015574182921770052161049403523176242298762211173527013 5 [(2,0,2),(13,0,1),(19,0,1),(31,0,2),(137,0,1),(509,0,1),(6272239892467048379550906348648701342568923532654463,1298,1)],
  .minus 794699555958473477513578450059332616135340446617393506088016435691191749 2 [(2,0,2),(9394055935960015574182921770052161049403523176242298762211173527013,1299,1)],
  .minus 1823040781368738157416148964436109021414470984540300702965909703475593872207 5 [(2,0,1),(31,0,1),(37,0,1),(794699555958473477513578450059332616135340446617393506088016435691191749,1300,1)]
]
private noncomputable def certs_22 : List Cert := [
  .minus3 308249 3 [(2,0,3),(53,0,1)] 302,
  .minus3 31071097 11 [(2,0,3),(3,0,2),(7,0,2)] 1750,
  .minus3 345887 5 [(2,0,1),(163,0,1)] 82,
  .minus 85088203 2 [(2,0,1),(3,0,1),(41,0,1),(345887,1304,1)],
  .minus3 1823040781368738157416148964436109021414470984540300702965909703475593877237 5 [(2,0,2),(3,0,1),(11,0,1),(353,0,1),(308249,1302,1),(31071097,1303,1),(85088203,1305,1)] 34550307406990969335690226,
  .minus3 2192437195609 14 [(2,0,3),(3,0,1),(11,0,1),(109,0,1)] 19710,
  .minus3 5764095730742551 6 [(2,0,1),(3,0,1),(5,0,2),(37,0,1),(47,0,1)] 232402,
  .plus3 14807582026416442316276921293391043873065396494895523284830957679256774157 2 3 2 [(2,0,1),(53,0,1),(2192437195609,1307,1),(5764095730742551,1308,1)] 571854497836072419198929193831 767711797351814437451376613423,
  .minus3 26737 10 [(2,0,4),(3,0,1)] 28,
  .minus3 144271 3 [(2,0,1),(3,0,2),(5,0,1)] 72,
  .minus3 280009 13 [(2,0,3),(3,0,2)] 0,
  .minus3 522979159 15 [(2,0,1),(3,0,1),(13,0,1),(43,0,1)] 1642,
  .comb 411321722956012286563247813705306774251816569302653424578637713312688311 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(8329,0,1),(26737,1310,1),(144271,1311,1)] 3 411321722956012286563247813705306774251816569302653424578637713312688309 411321722956012286563247813705306774251816569302653424578637713312688310 [(2,0,3),(11,0,1),(3253,0,1),(5897,0,1),(280009,1312,1),(522979159,1313,1)],
  .minus 14807582026416442316276921293391043873065396494895523284830957679256779197 2 [(2,0,2),(3,0,2),(411321722956012286563247813705306774251816569302653424578637713312688311,1314,1)],
  .minus 159631 6 [(2,0,1),(3,0,1),(5,0,1),(17,0,1)],
  .minus3 32869 6 [(2,0,2),(3,0,2)] 8,
  .minus 131477 2 [(2,0,2),(32869,1317,1)],
  .minus 788863 5 [(2,0,1),(3,0,1),(131477,1318,1)],
  .minus3 33793375493164710559 6 [(2,0,1),(3,0,1),(17,0,2),(1907,0,1)] 508404,
  .minus 16700375945534972706214868381 2 [(2,0,2),(5,0,1),(79,0,1),(33793375493164710559,1320,1)],
  .minus 91468915072791344740220037476740099656861348486043 3 [(2,0,1),(3,0,1),(67,0,1),(1051,0,1),(2459,0,1),(16700375945534972706214868381,1321,1)],
  .plus 17480990235221445058682412242329707405821399754561621901 2 3 2 [(2,0,1),(7,0,1),(11,0,1),(17,0,1),(73,0,1),(91468915072791344740220037476740099656861348486043,1322,1)],
  .minus 3145524221275713859709460581715821198261318175634043962828117565648956982641 14 [(2,0,4),(3,0,1),(5,0,1),(863,0,1),(6899,0,1),(159631,1316,1),(788863,1319,1),(17480990235221445058682412242329707405821399754561621901,1323,1)],
  .minus 161569 13 [(2,0,5),(3,0,3)],
  .minus 6021517 2 [(2,0,2),(3,0,1),(337,0,1)],
  .minus 12404653 6 [(2,0,2),(3,0,1),(13,0,1),(131,0,1)],
  .minus3 13107517 2 [(2,0,2),(3,0,1),(23,0,1)] 0,
  .plus3 356833302350064443728725216563198478204881869427714823468474817 5 64878782245466262496131857556945177855433067168675422448813605 194636346736398787488395572670835533566299201506026267346440810 [(2,0,1),(6021517,1326,1),(12404653,1327,1),(13107517,1328,1)] 1164256142517728499413 793871337207579948021,
  .plus 3145524221275713859709460581715821198261318175634043962828117565648956987691 2 1871387827847576600080311991653716409092176636136709699404069944120265549640 557434672124810051087752508152170845261499423530083740248020834418802504148 [(2,0,2),(3,0,2),(23,0,1),(131,0,1),(503,0,1),(161569,1325,1),(356833302350064443728725216563198478204881869427714823468474817,1329,1)],
  .minus 328897 10 [(2,0,6),(3,0,2)],
  .minus 110509393 5 [(2,0,4),(3,0,1),(7,0,1),(328897,1331,1)],
  .minus 1105093931 2 [(2,0,1),(5,0,1),(110509393,1332,1)],
  .minus 9615501193327 5 [(2,0,1),(3,0,1),(7,0,1),(199,0,1),(571,0,1)],
  .minus 96155011933271 7 [(2,0,1),(5,0,1),(9615501193327,1334,1)],
  .plus3 766674489197795863139020779798947049277865438426153783690358919 3 487883765853142821997558678053875394995005278998461498712046586 209093042508489780856096576308803740712145119570769213733734251 [(2,0,3),(5,0,1),(19,0,1),(277,0,1),(6679,0,1),(96155011933271,1335,1)] 78201072180011325410819 56998940056320451323861,
  .minus 106922612423204169486798015297484417584632671014291868339247485984345918331801 3 [(2,0,3),(5,0,2),(631,0,1),(1105093931,1333,1),(766674489197795863139020779798947049277865438426153783690358919,1336,1)],
  .minus3 610733 2 [(2,0,2),(61,0,1)] 62,
  .minus 294373307 2 [(2,0,1),(241,0,1),(610733,1338,1)],
  .minus 2354986457 3 [(2,0,3),(294373307,1339,1)],
  .minus 2543385373561 11 [(2,0,3),(3,0,3),(5,0,1),(2354986457,1340,1)],
  .minus3 61031 22 [(2,0,1),(5,0,1),(17,0,1)] 18,
  .minus 88658203 2 [(2,0,1),(3,0,1),(31,0,1),(109,0,1)],
  .minus 159052816183 3 [(2,0,1),(3,0,1),(13,0,1),(23,0,1),(88658203,1343,1)],
  .minus 119747717 2 [(2,0,2),(11,0,1),(41,0,2)],
  .minus 718486303 3 [(2,0,1),(3,0,1),(119747717,1345,1)],
  .minus3 376749634299539 2 [(2,0,1),(257,0,1),(2999,0,1)] 851994,
  .plus 3417980772397553041168135856227 2 3417980772397553041168135856224 3417980772397553041168135856225 [(2,0,2),(29,0,1),(43,0,1),(239,0,1),(2689,0,1),(376749634299539,1347,1)],
  .minus 879166508060830834424717662321735079643599 11 [(2,0,1),(179,0,1),(718486303,1346,1),(3417980772397553041168135856227,1348,1)],
  .minus 853420330023083451263999114764668097655222269359720607812701 2 [(2,0,2),(5,0,2),(61031,1342,1),(159052816183,1344,1),(879166508060830834424717662321735079643599,1349,1)],
  .minus 106922612423204169486798015297484417584632671014291868339247485984345918336861 10 [(2,0,2),(3,0,1),(5,0,1),(821,0,1),(2543385373561,1341,1),(853420330023083451263999114764668097655222269359720607812701,1350,1)],
  .minus3 17788695919 7 [(2,0,1),(3,0,1),(7,0,1),(73,0,1)] 1047,
  .minus3 11933 2 [(2,0,2),(19,0,1)] 4,
  .minus 8306169023 5 [(2,0,1),(641,0,1),(2287,0,1)],
  .plus3 16758254436993470871388792461776963766558999092676308927 5 7056107131365671945847912615485037375393262775863709023 14112214262731343891695825230970074750786525551727418044 [(2,0,6),(3,0,1),(17,0,1),(47,0,1),(103,0,1),(11933,1353,1),(8306169023,1354,1)] 676247898231176735839 889910334337185758177,
  .plus 5118288024543265938417663180231143913541634777022854779354288933272903509 2 3 2 [(2,0,1),(3,0,1),(5,0,1),(23,0,1),(149,0,1),(167,0,1),(17788695919,1352,1),(16758254436993470871388792461776963766558999092676308927,1355,1)],
  .minus 13093 6 [(2,0,2),(3,0,1),(1091,0,1)],
  .minus 51673 7 [(2,0,3),(3,0,1),(2153,0,1)],
  .minus 72738217 5 [(2,0,3),(3,0,3),(239,0,1)],
  .minus3 1030281883285735857812645827933547125338868216242071693 2 [(2,0,2),(233,0,1),(1451,0,1),(51673,1358,1),(72738217,1359,1)] 1834351552645975644,
  .minus 5118288024543265938417663180231143913541634777022854779354288933272908579 2 [(2,0,1),(13093,1357,1),(1030281883285735857812645827933547125338868216242071693,1360,1)],
  .minus3 220505093052593 3 [(2,0,4),(71,0,1),(313,0,1)] 38276,
  .minus 169788921650496611 2 [(2,0,1),(5,0,1),(7,0,1),(11,0,1),(220505093052593,1362,1)],
  .minus3 396674862625104437977 5 [(2,0,3),(3,0,1),(7,0,1),(103,0,1),(2671,0,1)] 13779510,
  .minus 59271989474684895555488386867518970882850624861140101224642979475135427110171 3 [(2,0,1),(3,0,1),(5,0,1),(29,0,1),(131,0,1),(169788921650496611,1363,1),(396674862625104437977,1364,1)],
  .minus3 2738243 2 [(2,0,1),(13,0,1),(19,0,1)] 108,
  .minus 16429459 2 [(2,0,1),(3,0,1),(2738243,1366,1)],
  .minus3 615493 2 [(2,0,2),(3,0,3)] 81,
  .minus 456695807 5 [(2,0,1),(7,0,1),(53,0,1),(615493,1368,1)],
  .minus3 253151014789 11 [(2,0,2),(3,0,2),(7,0,1),(17,0,1),(47,0,1)] 49192,
  .plus3 59271989474684895555488386867518970882850624861140101224642979475135427115251 2 53535990493263776630763704267436489829671532132642672073871078235606192233131 36327993549000419856589656467189046670134253947150384621555374517018487586767 [(2,0,2),(3,0,1),(16429459,1367,1),(456695807,1369,1),(253151014789,1370,1)] 21864609254394452432361876707 928900644493329031491921577,
  .minus 31321 7 [(2,0,3),(3,0,3)],
  .minus3 50359 3 [(2,0,1),(3,0,1),(7,0,1)] 20,
  .minus3 201557 2 [(2,0,2),(41,0,1)] 80,
  .minus3 1876093 2 [(2,0,2),(3,0,1),(79,0,1)] 82,
  .minus3 102118408827066197626478269355327222870066223305578641687275077102337528942723 2 [(2,0,1),(13,0,1),(43,0,1),(421,0,1),(7193,0,1),(31321,1372,1),(50359,1373,1),(201557,1374,1),(1876093,1375,1)] 267932713285434440031361049832,
  .minus 17837 2 [(2,0,2),(7,0,3)],
  .minus 573473 3 [(2,0,5),(17921,1130,1)],
  .minus 1146947 2 [(2,0,1),(573473,1378,1)],
  .minus3 356571570373 2 [(2,0,2),(3,0,1),(4457,0,1)] 34866
]
private noncomputable def certs_23 : List Cert := [
  .minus 14976005955667 5 [(2,0,1),(3,0,1),(7,0,1),(356571570373,1380,1)],
  .plus3 51059204413533098813239134677663611435033111652789320843637538551168764473907 2 51059204413533098813239134677663611435033111652789320843637538551168764473904 51059204413533098813239134677663611435033111652789320843637538551168764473905 [(2,0,2),(17,0,1),(67,0,1),(17837,1377,1),(1146947,1379,1),(14976005955667,1381,1)] 397791274888005470472211883 998078429720690190135070545,
  .plus 102118408827066197626478269355327222870066223305578641687275077102337528947813 2 3 2 [(2,0,1),(51059204413533098813239134677663611435033111652789320843637538551168764473907,1382,1)],
  .minus3 15641 3 [(2,0,3),(5,0,1)] 30,
  .minus 26141 2 [(2,0,2),(5,0,1),(1307,0,1)],
  .minus 9132025013 2 [(2,0,2),(11,0,1),(31,0,1),(1109,0,1)],
  .minus 20694353 3 [(2,0,4),(7,0,1),(43,0,1)],
  .minus 11174950621 6 [(2,0,2),(3,0,3),(5,0,1),(20694353,1387,1)],
  .minus3 1059738365152629650865711017441256875808728069120968136077328823493666213 5 [(2,0,2),(3,0,2),(167,0,1),(15641,1384,1),(26141,1385,1),(9132025013,1386,1),(11174950621,1388,1)] 92827180920723353559589711819974,
  .minus 81931 3 [(2,0,1),(3,0,1),(5,0,1),(2731,0,1)],
  .minus 819311 11 [(2,0,1),(5,0,1),(81931,1390,1)],
  .minus 254741 2 [(2,0,2),(5,0,1),(47,0,1)],
  .minus3 174061 2 [(2,0,2),(3,0,2),(5,0,1)] 66,
  .minus 6962441 3 [(2,0,3),(5,0,1),(174061,1393,1)],
  .minus 181023467 2 [(2,0,1),(13,0,1),(6962441,1394,1)],
  .minus3 1142335238732595554714486140968406235354552509 2 [(2,0,2),(3,0,1),(29,0,1),(293,0,1),(1171,0,1),(254741,1392,1),(181023467,1395,1)] 3747772257535826524164,
  .minus 4535749712394630925607296251321443097737066320725695430460969 7 [(2,0,3),(3,0,1),(199,0,1),(1142335238732595554714486140968406235354552509,1396,1)],
  .minus 1059738365152629650865711017441256875808728069120968136077328823493671313 11 [(2,0,4),(3,0,1),(13,0,1),(457,0,1),(819311,1391,1),(4535749712394630925607296251321443097737066320725695430460969,1397,1)],
  .minus 797593 5 [(2,0,3),(3,0,1),(167,0,1)],
  .minus3 367089991 6 [(2,0,1),(3,0,1),(5,0,1),(73,0,1)] 1180,
  .minus3 386153881 17 [(2,0,3),(3,0,1),(5,0,1),(7,0,1)] 222,
  .minus3 5154842868677507506616542833626955311090142622442576441981254884119609299 2 [(2,0,1),(3,0,1),(347,0,1),(797593,1399,1),(367089991,1400,1),(386153881,1401,1)] 21779078735521745674941702,
  .minus3 1824989 2 [(2,0,2),(11,0,1),(19,0,1)] 510,
  .minus3 1142021 7 [(2,0,2),(5,0,1),(11,0,1)] 130,
  .minus 2284043 2 [(2,0,1),(1142021,1404,1)],
  .minus 43899726723913 13 [(2,0,3),(3,0,2),(2284043,1405,1)],
  .plus3 80185730225327445633112920826204941855097930256318911 3 80185730225327445633112920826204941855097930256318909 80185730225327445633112920826204941855097930256318910 [(2,0,6),(991,0,1),(1824989,1403,1),(43899726723913,1406,1)] 3055246064141533754756869 2026063997220382187603899,
  .minus 139584155664162131237924257612427709479830561127608352070979011213637 2 [(2,0,2),(3,0,1),(17,0,1),(31,0,1),(67,0,1),(4517,0,1),(80185730225327445633112920826204941855097930256318911,1407,1)],
  .plus 5154842868677507506616542833626955311090142622442576441981254884119614409 3 2 1 [(2,0,1),(3,0,1),(5,0,1),(1231,0,1),(139584155664162131237924257612427709479830561127608352070979011213637,1408,1)],
  .minus3 593146181 7 [(2,0,2),(5,0,1),(11,0,1),(19,0,1)] 3960,
  .minus 19661 2 [(2,0,2),(5,0,1),(983,0,1)],
  .minus3 459658789 2 [(2,0,2),(3,0,1),(283,0,1)] 2908,
  .minus 118591967563 5 [(2,0,1),(3,0,1),(43,0,1),(459658789,1412,1)],
  .minus3 14005470425055385684222309953679792690687669973811931846480117 2 [(2,0,2),(3,0,2),(67,0,1),(113,0,1),(19661,1411,1),(118591967563,1413,1)] 341584720864108213000,
  .plus 15949999287801693565590787399725035388197962960809441382986162606687699839 11 12759999430241354852472629919780028310558370368647553106388930085350159870 12759999430241354852472629919780028310558370368647553106388930085350159871 [(2,0,7),(3,0,1),(5,0,1),(593146181,1410,1),(14005470425055385684222309953679792690687669973811931846480117,1414,1)],
  .minus3 82129 13 [(2,0,4),(3,0,1)] 28,
  .minus3 82601 3 [(2,0,3),(5,0,2)] 12,
  .minus 20168957576813 2 [(2,0,2),(11,0,1),(149,0,1),(3863,0,1)],
  .minus3 15949999287801693565590787399725035388197962960809441382986162606687704959 3 [(2,0,1),(3,0,1),(7,0,1),(97,0,1),(82129,1416,1),(82601,1417,1),(20168957576813,1418,1)] 332367132251508373280922916,
  .minus 182716823 5 [(2,0,1),(89,0,1),(367,0,1)],
  .minus 365433647 5 [(2,0,1),(182716823,1420,1)],
  .minus 2923469177 3 [(2,0,3),(365433647,1421,1)],
  .minus3 126446556317 2 [(2,0,2),(8147,0,1)] 2184,
  .minus3 506708884152217284900205200940567 3 [(2,0,1),(3,0,3),(19,0,1),(173,0,1),(126446556317,1423,1)] 132563693501584,
  .minus 16884796566635099796779657682429031420594581241 29 [(2,0,3),(3,0,1),(5,0,1),(7,0,1),(13,0,1),(506708884152217284900205200940567,1424,1)],
  .minus 12136956702790172625580032885826229751902301363900362089 7 [(2,0,3),(3,0,3),(67,0,1),(16884796566635099796779657682429031420594581241,1425,1)],
  .minus 1087222427375993674008514262153496419752351363658326171193495466454305432481 13 [(2,0,5),(3,0,1),(5,0,1),(41,0,1),(43,0,1),(36209,1189,1),(2923469177,1422,1),(12136956702790172625580032885826229751902301363900362089,1426,1)],
  .minus3 1581240607 3 [(2,0,1),(3,0,1),(11,0,1),(449,0,1)] 23724,
  .minus3 3592177613 2 [(2,0,2),(3637,0,1)] 14150,
  .minus3 1087222427375993674008514262153496419752351363658326171193495466454305437611 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,2),(13,0,1),(37,0,1),(317,0,1),(1581240607,1428,1),(3592177613,1429,1)] 189513127197385159888107328,
  .minus 34219508475002707 2 [(2,0,1),(3,0,4),(1489,0,1),(3217,0,1)],
  .minus3 13717183477826075190536686205243717094357179411932981370533968947911 3 [(2,0,1),(3,0,1),(5,0,1),(29,0,1),(47,0,1),(2593,0,1),(34219508475002707,1431,1)] 2633562791274831009265758,
  .minus3 317485589 2 [(2,0,2),(7,0,1),(71,0,1)] 660,
  .minus 634971179 2 [(2,0,1),(317485589,1433,1)],
  .minus3 1178753 3 [(2,0,7)] 119,
  .minus 2357507 2 [(2,0,1),(1178753,1435,1)],
  .minus3 3044473306147124609 3 [(2,0,7),(2357507,1436,1)] 130915704,
  .plus 13717183477826075190536686205243717094357179411932981370533968953051 2 1959597639689439312933812315034816727765311344561854481504852707580 3919195279378878625867624630069633455530622689123708963009705415158 [(2,0,2),(3,0,1),(181,0,1),(2239,0,1),(634971179,1434,1),(3044473306147124609,1437,1)],
  .minus 217144177541 10 [(2,0,2),(5,0,1),(29,0,1),(9901,0,1)],
  .minus3 186303041 3 [(2,0,6),(5,0,1),(7,0,1)] 290,
  .minus 1490424329 3 [(2,0,3),(186303041,1440,1)],
  .minus3 21575237729 3 [(2,0,5),(11,0,1),(241,0,1)] 84664,
  .minus3 459030050380741670497806169454935175749005636624640492530294318937 10 [(2,0,3),(3,0,1),(11,0,1),(13,0,1),(23,0,1),(1490424329,1441,1),(21575237729,1442,1)] 1671470895914153561292024,
  .minus 63593098358666104237441163525699392850949419037368765600418793076008868879319047 5 [(2,0,1),(11,0,1),(29,0,1),(217144177541,1439,1),(459030050380741670497806169454935175749005636624640492530294318937,1443,1)],
  .minus 22079 7 [(2,0,1),(7,0,1),(19,0,1)],
  .minus 44159 11 [(2,0,1),(22079,1445,1)],
  .minus 618227 2 [(2,0,1),(7,0,1),(44159,1446,1)],
  .minus 70477879 3 [(2,0,1),(3,0,1),(19,0,1),(618227,1447,1)],
  .minus 281911517 2 [(2,0,2),(70477879,1448,1)],
  .minus3 111187 3 [(2,0,1),(3,0,3)] 0,
  .minus 10246326799 3 [(2,0,1),(3,0,1),(111187,1450,1)],
  .minus3 70409440393 5 [(2,0,3),(3,0,1),(6133,0,1)] 36774,
  .minus 100403862000419 2 [(2,0,1),(23,0,1),(31,0,1),(70409440393,1452,1)],
  .minus3 63593098358666104237441163525699392850949419037368765600418793076008868879324197 2 [(2,0,2),(3,0,2),(7,0,1),(281911517,1449,1),(10246326799,1451,1),(100403862000419,1453,1)] 26506558736954441871665721278528178,
  .minus 52387 2 [(2,0,1),(3,0,1),(8731,0,1)],
  .minus3 334511 13 [(2,0,1),(5,0,1),(11,0,1)] 70,
  .minus3 644649493 5 [(2,0,2),(3,0,1),(461,0,1)] 358,
  .minus 10728127 3 [(2,0,1),(3,0,4),(47,0,1)],
  .minus 7240400772008186737 10 [(2,0,4),(3,0,3),(19,0,1),(10728127,1458,1)],
  .plus 1071113756964745036577671673583602402606163166191387645182471548260286590749 2 3 2 [(2,0,1),(3,0,2),(5,0,3),(52387,1455,1),(334511,1456,1),(644649493,1457,1),(7240400772008186737,1459,1)]
]
private noncomputable def certs_24 : List Cert := [
  .plus 83546873043250112853058390539520987403280726962928236324232780764302354078421 2 3 2 [(2,0,1),(3,0,1),(13,0,1),(1071113756964745036577671673583602402606163166191387645182471548260286590749,1460,1)],
  .minus3 38821 2 [(2,0,2),(3,0,1),(5,0,1)] 46,
  .minus 3990210331 26 [(2,0,1),(3,0,1),(5,0,1),(19,0,1),(2113,0,1)],
  .minus 61327855583 5 [(2,0,1),(7,0,1),(31,0,1),(4421,0,1)],
  .minus 33239697725987 2 [(2,0,1),(271,0,1),(61327855583,1464,1)],
  .minus 1804782627730190153 3 [(2,0,3),(11,0,1),(617,0,1),(33239697725987,1465,1)],
  .minus 22144682842249433177311 12 [(2,0,1),(3,0,1),(5,0,1),(409,0,1),(1804782627730190153,1466,1)],
  .ecpp 7188319063374181488482452093 0 32 121472092 2954469339746863075867332895 324607 22144682842249433177311 1467 4071248850310196322632621431 1581261355498758433300222815,
  .minus 3324734493319341325871488732300649756083 2 [(2,0,1),(3,0,2),(7,0,1),(29,0,1),(7188319063374181488482452093,1468,1)],
  .minus 8991082814267236420428139024136990308361667862878409937 3 [(2,0,4),(7,0,1),(13,0,1),(137,0,1),(3324734493319341325871488732300649756083,1469,1)],
  .ecpp 15770359256224732681430955848196058367760857268664532591533 2 0 985784105 10305918820331737425685147665521247349240274762677307383858 1754 8991082814267236420428139024136990308361667862878409937 1470 13306240622439618199957368996915424247798223320435699374106 1415662269616007745038500890058715152948924942591997253199,
  .plus 26967314328144292885246934500415259808871065929416350731521429 2 3 2 [(2,0,1),(3,0,2),(5,0,1),(19,0,1),(15770359256224732681430955848196058367760857268664532591533,1471,1)],
  .minus 83546873043250112853058390539520987403280726962928236324232780764302354083581 2 [(2,0,2),(5,0,1),(38821,1462,1),(3990210331,1463,1),(26967314328144292885246934500415259808871065929416350731521429,1472,1)],
  .minus3 3920299 2 [(2,0,1),(3,0,1),(37,0,1)] 119,
  .minus3 243179107 3 [(2,0,1),(3,0,1),(1613,0,1)] 5770,
  .minus 4377223927 3 [(2,0,1),(3,0,2),(243179107,1475,1)],
  .minus3 1753049518838227 2 [(2,0,1),(3,0,2),(7,0,1),(61,0,1),(3323,0,1)] 17556660,
  .minus 475072194247573940327771983994777185403 5 [(2,0,1),(41,0,1),(151,0,1),(5171,0,1),(1753049518838227,1477,1)],
  .minus 14656302707254432554299938892324589551062216281571 3 [(2,0,1),(3,0,3),(5,0,1),(13,0,1),(475072194247573940327771983994777185403,1478,1)],
  .minus 126757282214616767011013142073505834672285784822239511272410051234633 5 [(2,0,3),(3,0,2),(7,0,1),(3920299,1474,1),(4377223927,1476,1),(14656302707254432554299938892324589551062216281571,1479,1)],
  .minus3 1262436432381389 3 [(2,0,2),(11,0,1),(29,0,1),(1741,0,1)] 1790412,
  .minus3 3620331654246823842101 3 [(2,0,2),(5,0,2),(29,0,1),(181,0,1),(5449,0,1)] 1570916420,
  .minus 329371255590361184758438697044127 5 [(2,0,1),(29,0,1),(43,0,1),(3620331654246823842101,1482,1)],
  .minus 50203431619724791753705783765434632332939155403186609 7 [(2,0,4),(3,0,2),(3797,0,1),(4549,0,1),(329371255590361184758438697044127,1483,1)],
  .minus 126757282214616767011013142073505834672285784822239511272410051239803 2 [(2,0,1),(1262436432381389,1481,1),(50203431619724791753705783765434632332939155403186609,1484,1)],
  .minus 136781521 19 [(2,0,4),(3,0,1),(5,0,1),(61,0,1)],
  .minus3 625343951 11 [(2,0,1),(5,0,2),(7,0,1),(11,0,1)] 726,
  .minus3 19515577 5 [(2,0,3),(3,0,1),(37,0,1)] 664,
  .minus 74849448413 2 [(2,0,2),(23,0,1),(6091,0,1)],
  .comb 5179062202164502282769706564477566727703110299913013718650519996348413008808914891 2 [(2,0,1),(5,0,1),(89,0,1),(6299,0,1),(136781521,1486,1),(625343951,1487,1)] 2 1479732057761286366505630446993590493629460085689432491043005713242403716802547113 2959464115522572733011260893987180987258920171378864982086011426484807433605094224 [(2,0,2),(3,0,2),(7,0,1),(2053,0,1),(19515577,1488,1),(74849448413,1489,1)],
  .minus3 2011111 7 [(2,0,1),(3,0,1),(5,0,1),(43,0,1)] 268,
  .minus3 981463649 3 [(2,0,5),(11,0,1),(43,0,1)] 4298,
  .minus3 13223589151 6 [(2,0,1),(3,0,1),(5,0,2),(61,0,1)] 8650,
  .plus3 172635406738816742758990218815918890923437009997100457288350666544947100293630669 2 3 2 [(2,0,1),(5,0,1),(7,0,2),(2011111,1491,1),(981463649,1492,1),(13223589151,1493,1)] 10455717874338800880861429307 2333844608962407503657206303,
  .minus 5179062202164502282769706564477566727703110299913013718650519996348413008808920071 6 [(2,0,1),(3,0,1),(5,0,1),(172635406738816742758990218815918890923437009997100457288350666544947100293630669,1494,1)],
  .minus3 3208501493 3 [(2,0,2),(7,0,1),(53,0,1)] 1356,
  .minus 56993 3 [(2,0,5),(13,0,1)],
  .minus 189997 2 [(2,0,2),(3,0,1),(71,0,1)],
  .minus3 27407 5 [(2,0,1),(71,0,1)] 50,
  .minus 164443 2 [(2,0,1),(3,0,1),(27407,1499,1)],
  .minus 1973317 2 [(2,0,2),(3,0,1),(164443,1500,1)]
]
private noncomputable def certs_25 : List Cert := [
  .minus3 33001662176185935257832421575676895096149 10 [(2,0,2),(3,0,1),(7,0,1),(11,0,1),(113,0,1),(359,0,1),(1973317,1501,1)] 37195875921780,
  .minus 5847036494403566893371201460248978211765102927 11 [(2,0,1),(3,0,3),(17,0,1),(193,0,1),(33001662176185935257832421575676895096149,1502,1)],
  .ecpp 52623328449632102040340949305605159242908402937 46139993645857622791057052182325267934759865805 48301105247115782540818351223418565037476044849 906133099 39039378461259644407619820359595542724793904907 9 5847036494403566893371201460248978211765102927 1503 18347151852484917354662772892693302780450188853 7368879270042480409964808993195576138130299555,
  .plus 7644861558590853350339718630783202992983518871984441179066631 7 5096574372393902233559812420522135328655679247989627452711086 5096574372393902233559812420522135328655679247989627452711087 [(2,0,3),(3,0,1),(13,0,1),(43,0,1),(56993,1497,1),(189997,1498,1),(52623328449632102040340949305605159242908402937,1504,1)],
  .minus 91699296345714742148047123510387600750163027001557687186069520987415060853177 3 [(2,0,3),(313,0,1),(1493,0,1),(3208501493,1496,1),(7644861558590853350339718630783202992983518871984441179066631,1505,1)],
  .minus 6935921 3 [(2,0,4),(5,0,1),(181,0,1)],
  .minus 82644165431 7 [(2,0,1),(5,0,1),(71,0,1),(499,0,1)],
  .minus 7603263219653 2 [(2,0,2),(23,0,1),(82644165431,1508,1)],
  .minus 2706761706196469 2 [(2,0,2),(89,0,1),(7603263219653,1509,1)],
  .plus3 91699296345714742148047123510387600750163027001557687186069520987415060858367 5 45849648172857371074023561755193800375081513500778843593034760493707530429182 45849648172857371074023561755193800375081513500778843593034760493707530429183 [(2,0,9),(3,0,2),(6935921,1507,1),(2706761706196469,1510,1)] 82535724072196717253432687 3974339666701343631836311,
  .minus3 6289937111 17 [(2,0,1),(5,0,1),(2861,0,1)] 19580,
  .minus 490615094659 2 [(2,0,1),(3,0,1),(13,0,1),(6289937111,1512,1)],
  .minus3 526602809 3 [(2,0,3),(691,0,1)] 1284,
  .minus3 542843456014581520002491902891208236188745454015689 13 [(2,0,3),(3,0,3),(7,0,2),(151,0,1),(367,0,2),(526602809,1514,1)] 8958323830228983652,
  .minus 143701519676180019975059656533360644283884696587033192081 13 [(2,0,4),(3,0,1),(5,0,1),(1103,0,1),(542843456014581520002491902891208236188745454015689,1515,1)],
  .minus 10828185414092154950681878084758976634629188678995953613811104932269810573529 17 [(2,0,3),(3,0,1),(71,0,1),(173,0,1),(521,0,1),(490615094659,1513,1),(143701519676180019975059656533360644283884696587033192081,1516,1)],
  .minus3 346004999 7 [(2,0,1),(3469,0,1)] 1304,
  .minus3 10055767241293 2 [(2,0,2),(3,0,1),(17,0,1),(173,0,1)] 18184,
  .plus3 10828185414092154950681878084758976634629188678995953613811104932269810578729 3 3937521968760783618429773849003264230774250428725801314113129066279931119539 7875043937521567236859547698006528461548500857451602628226258132559862239076 [(2,0,1),(3,0,1),(5,0,1),(23,0,1),(149,0,1),(8867,0,1),(346004999,1518,1),(10055767241293,1519,1)] 607689484113004720832817003937 2564138696200633997684713908953,
  .minus3 119771 6 [(2,0,1),(5,0,1),(7,0,1)] 29,
  .minus 239543 5 [(2,0,1),(119771,1521,1)],
  .minus3 17493227 2 [(2,0,1),(241,0,1)] 141,
  .minus 9236423857 5 [(2,0,4),(3,0,1),(11,0,1),(17493227,1523,1)],
  .minus 150738437346241 11 [(2,0,6),(3,0,1),(5,0,1),(17,0,1),(9236423857,1524,1)],
  .minus3 13508112988526448523197814743672932558934577628198054092754384336867 2 [(2,0,1),(397,0,1),(239543,1522,1),(150738437346241,1525,1)] 461964083070160469639,
  .minus3 10719853 2 [(2,0,2),(3,0,1),(11,0,1),(13,0,1)] 1098,
  .minus3 6579907 2 [(2,0,1),(3,0,1),(47,0,1)] 208,
  .minus 184237397 3 [(2,0,2),(7,0,1),(6579907,1528,1)],
  .minus3 62790420452239 6 [(2,0,1),(3,0,2),(83,0,1),(103,0,1)] 101476,
  .minus 518648872935494141 2 [(2,0,2),(5,0,1),(7,0,1),(59,0,1),(62790420452239,1530,1)],
  .minus 15146982457421236199511383955511 6 [(2,0,1),(3,0,2),(5,0,1),(47,0,1),(518648872935494141,1531,1)],
  .minus 3647040935981753865782883827848393223126367613 5 [(2,0,2),(3,0,1),(641,0,1),(2549,0,1),(15146982457421236199511383955511,1532,1)],
  .minus 13508112988526448523197814743672932558934577628198054092754384342077 5 [(2,0,2),(3,0,1),(17,0,1),(29,0,1),(317,0,1),(10719853,1527,1),(184237397,1529,1),(3647040935981753865782883827848393223126367613,1533,1)],
  .minus3 98713 5 [(2,0,3),(3,0,3)] 24,
  .minus 3948521 3 [(2,0,3),(5,0,1),(98713,1535,1)],
  .minus 415937 3 [(2,0,6),(67,0,1)],
  .minus 205472879 19 [(2,0,1),(13,0,1),(19,0,1),(415937,1537,1)],
  .minus 325541 2 [(2,0,2),(5,0,1),(41,0,1)],
  .minus3 55511 11 [(2,0,1),(5,0,1),(7,0,1)] 22,
  .minus 2040473339 2 [(2,0,1),(55511,1540,1)],
  .minus3 150220800149704179888895680716865458446377979 2 [(2,0,1),(3,0,3),(325541,1539,1),(2040473339,1541,1)] 12045289956035836,
  .minus 3807913734478151059706110113448074700817523138853757550089 3 [(2,0,3),(7,0,1),(2203,0,1),(205472879,1538,1),(150220800149704179888895680716865458446377979,1542,1)],
  .plus 6856246070129583996192354302735520046780498520477989792638345576263 5 3428123035064791998096177151367760023390249260238994896319172788130 3428123035064791998096177151367760023390249260238994896319172788131 [(2,0,3),(3,0,1),(19,0,1),(3948521,1536,1),(3807913734478151059706110113448074700817523138853757550089,1543,1)],
  .minus 370237287786997535794387132347718082526146920105811448802470661118203 2 [(2,0,1),(3,0,3),(6856246070129583996192354302735520046780498520477989792638345576263,1544,1)],
  .minus 90337898220027398733830460292843212136379848505817993507802841312841533 2 [(2,0,2),(61,0,1),(370237287786997535794387132347718082526146920105811448802470661118203,1545,1)]
]
private noncomputable def certs_26 : List Cert := [
  .ecpp 8853114025562685075915385108698634789237890876987009376177099194750464411 7696146251886746030911260206351064249803931854400949992143523584578956337 4359452318807204657271423536002329140246648554543260405406631982938298842 580204786 2395085742046085281773199000402806310981802329013984273318186038874752232 98 90337898220027398733830460292843212136379848505817993507802841312841533 1546 6480381560547778138080564369090900488914124433556256726783509124363586156 2261473800996445948842294323051678427991427583706530656808361925314307521,
  .minus 1003369 17 [(2,0,3),(3,0,1),(97,0,1)],
  .minus3 20745157283 2 [(2,0,1),(31,0,1),(83,0,1)] 1998,
  .minus3 447571506571883484838346484914769869565511 3 [(2,0,1),(3,0,2),(5,0,1),(1003369,1548,1),(20745157283,1549,1)] 7787691482173366,
  .minus 5370858078862601818060157818977238434786133 2 [(2,0,2),(3,0,1),(447571506571883484838346484914769869565511,1550,1)],
  .minus 1062162377108183585946849050912214581817044806613 2 [(2,0,2),(7,0,2),(1009,0,1),(5370858078862601818060157818977238434786133,1551,1)],
  .minus 67518375982372457838626274615525958574193396419756749379 2 [(2,0,1),(13,0,1),(1062162377108183585946849050912214581817044806613,1552,1)],
  .plus 59551207616452507813668374210893895462438575642225452952277 2 3 2 [(2,0,1),(3,0,2),(7,0,2),(67518375982372457838626274615525958574193396419756749379,1553,1)],
  .minus 239785676823196379527095137505377971198700196997900328683179145243 2 [(2,0,1),(3,0,2),(59551207616452507813668374210893895462438575642225452952277,1554,1)],
  .ecpp 8853114025562685075915385108698634789237890876987009376177099194750469631 8727475773728464813916272653092025769494694788897177409005671637836783901 5818317182485643209277515102061350512996463192598118272670447758557855934 862404187 5721731440582137548874004714406963272723131538420176732881176277910642199 36920946 239785676823196379527095137505377971198700196997900328683179145243 1555 5585480834644164945557674605851944856721161142607394297852659940445413022 2323522939728968245499007036502721303975367495674006533904416882328367023,
  .minus3 551693 2 [(2,0,2),(107,0,1)] 3,
  .minus 27584651 2 [(2,0,1),(5,0,2),(551693,1557,1)],
  .minus 514429 2 [(2,0,2),(3,0,1),(163,0,1)],
  .minus 264416507 2 [(2,0,1),(257,0,1),(514429,1559,1)],
  .minus 6874829183 5 [(2,0,1),(13,0,1),(264416507,1560,1)],
  .minus 13749658367 5 [(2,0,1),(6874829183,1561,1)],
  .minus3 1283297 3 [(2,0,5),(7,0,1)] 128,
  .minus 16462028685647 5 [(2,0,1),(29,0,1),(1283297,1563,1)],
  .minus3 109688894539417262299397589851651584859752534646629676398585654367210936266531 3 [(2,0,1),(3,0,1),(5,0,1),(27584651,1558,1),(13749658367,1562,1),(16462028685647,1564,1)] 51606898466661447126994498812598,
  .minus 17609 3 [(2,0,3),(31,0,1)],
  .minus 1056541 2 [(2,0,2),(3,0,1),(5,0,1),(17609,1566,1)],
  .minus 12678493 2 [(2,0,2),(3,0,1),(1056541,1567,1)],
  .minus 912851497 10 [(2,0,3),(3,0,2),(12678493,1568,1)],
  .minus3 128173 5 [(2,0,2),(3,0,1),(11,0,1)] 46,
  .minus3 10292387125995504665475694915458686492159 7 [(2,0,1),(7,0,1),(13,0,1),(991,0,1),(2141,0,1),(7451,0,1),(128173,1570,1)] 52792514550149164,
  .plus 27284302571421393838731519619288843179085047632514791 7 20698436433492091877658394193943260342754174066045705 21639274453196277872097412111849772176515727432684145 [(2,0,3),(3,0,1),(11,0,2),(912851497,1569,1),(10292387125995504665475694915458686492159,1571,1)],
  .minus 764885285850722665234721454907864073862015330540810352829718142037407 5 [(2,0,1),(3,0,2),(73,0,1),(353,0,1),(27284302571421393838731519619288843179085047632514791,1572,1)],
  .minus 109688894539417262299397589851651584859752534646629676398585654367210936271761 3 [(2,0,4),(5,0,1),(11,0,1),(107,0,1),(1523,0,1),(764885285850722665234721454907864073862015330540810352829718142037407,1573,1)],
  .minus 31754873 3 [(2,0,3),(1307,0,1)],
  .minus3 65356229881 7 [(2,0,3),(3,0,2),(5,0,1),(31,0,1)] 8452,
  .minus 159629 3 [(2,0,2),(7,0,1),(5701,0,1)],
  .minus 111435408611 2 [(2,0,1),(5,0,1),(159629,1577,1)],
  .minus3 3211643234479 6 [(2,0,1),(3,0,1),(7,0,1),(43,0,1),(283,0,1)] 150634,
  .plus3 7864337119239327325555816250455923700497270027478012601 3 2 1 [(2,0,1),(3,0,4),(47,0,1),(111435408611,1578,1),(3211643234479,1579,1)] 161035693881237488965991881 2563944675701419375825673885,
  .plus 60482926765728908317238427151822642833354521761374919624997275148163982042385837 2 43202090546949220226598876537016173452396086972410656874998053677259987173132742 25921254328169532135959325922209704071437652183446394124998832206355992303879645 [(2,0,1),(3,0,1),(719,0,1),(859,0,1),(31754873,1575,1),(65356229881,1576,1),(7864337119239327325555816250455923700497270027478012601,1580,1)],
  .minus 10607 5 [(2,0,1),(5303,0,1)],
  .minus 11093 2 [(2,0,2),(47,0,1)],
  .minus3 14809573 2 [(2,0,2),(3,0,2),(97,0,1)] 748,
  .minus3 351220957 2 [(2,0,2),(3,0,1),(131,0,1)] 197,
  .minus3 2291180335870818090495062955612295998346949504699227416562995589545964507 3 [(2,0,1),(3,0,1),(541,0,1),(10607,1582,1),(11093,1583,1),(14809573,1584,1),(351220957,1585,1)] 1675895581610086777375992718,
  .minus 5040243897144075693103202262651886902779543480114576635416439595680331836865923 2 [(2,0,1),(3,0,1),(11,0,1),(2291180335870818090495062955612295998346949504699227416562995589545964507,1586,1)],
  .minus 60482926765728908317238427151822642833354521761374919624997275148163982042391077 2 [(2,0,2),(3,0,1),(5040243897144075693103202262651886902779543480114576635416439595680331836865923,1587,1)]
]
private noncomputable def certs_27 : List Cert := [
  .minus 76873 10 [(2,0,3),(3,0,1),(3203,0,1)],
  .minus3 2478547 2 [(2,0,1),(3,0,3),(7,0,1)] 130,
  .minus3 6363761 3 [(2,0,4),(5,0,1),(13,0,1)] 918,
  .plus3 681007112497645236984909493393337134871966272492909408593097 5 371458424998715583809950632760002073566527057723405131959873 433368162498501514444942404886669085827614900677305987286517 [(2,0,1),(7,0,1),(101,0,1),(4007,0,1),(2478547,1590,1),(6363761,1591,1)] 46501917898522772394 42865615513665052378,
  .minus 38456790354070675430508748029564656087999055487890120984855409159397 2 [(2,0,2),(31,0,1),(681007112497645236984909493393337134871966272492909408593097,1592,1)],
  .minus 114106836835005359299397921910906985520061298248509241485554351337041946775439 3 [(2,0,1),(3,0,1),(7,0,1),(919,0,1),(76873,1589,1),(38456790354070675430508748029564656087999055487890120984855409159397,1593,1)],
  .minus3 12994097 3 [(2,0,4),(113,0,1)] 1762,
  .minus 11564746331 6 [(2,0,1),(5,0,1),(89,0,1),(12994097,1595,1)],
  .minus 44431755403703 5 [(2,0,1),(17,0,1),(113,0,1),(11564746331,1596,1)],
  .minus 47308449722120445337835261707 2 [(2,0,1),(3,0,2),(17,0,1),(41,0,1),(73,0,1),(44431755403703,1597,1)],
  .minus 7157510193314524583401807887032482682442091 10 [(2,0,1),(3,0,2),(5,0,1),(47308449722120445337835261707,1598,1)],
  .minus 42945061159887147500410847322194896094652547 2 [(2,0,1),(3,0,1),(7157510193314524583401807887032482682442091,1599,1)],
  .minus 2448327688197164184974647376800067409102196245941041116823 5 [(2,0,1),(3,0,1),(109,0,1),(173,0,1),(1321,0,1),(42945061159887147500410847322194896094652547,1600,1)],
  .minus 3145543673465239505716757071169105302949426697219316930168570141237 2 [(2,0,2),(3,0,1),(1531,0,1),(2448327688197164184974647376800067409102196245941041116823,1601,1)],
  .ecpp 48514811579509081334778028023344806768733545173685901992157462303164093019 27654425667680189485118066562593388511234061467024841711217246637643061316 2264679918617099211819368367280656751244859253454593810092343657374009871 758127055 1532012618187443611788356441320067088917297172154713238702336999962647989 15423347 3145543673465239505716757071169105302949426697219316930168570141237 1602 35728048073571097968052770372009302009957825975296499642048939806729286681 29975888841089807259468383824098975624707676744952769032749429467264249262,
  .minus 114106836835005359299397921910906985520061298248509241485554351337041946780689 13 [(2,0,4),(3,0,1),(7,0,2),(48514811579509081334778028023344806768733545173685901992157462303164093019,1603,1)],
  .minus3 435401 3 [(2,0,3),(5,0,2)] 176,
  .minus 3483209 3 [(2,0,3),(435401,1605,1)],
  .minus 15671 13 [(2,0,1),(5,0,1),(1567,0,1)],
  .minus 341141 2 [(2,0,2),(5,0,1),(37,0,1)],
  .minus3 35884522214384676598567029678292998661799467542105878160383541767 5 [(2,0,1),(7,0,1),(47,0,1),(263,0,1),(383,0,1),(761,0,1),(977,0,1),(15671,1607,1),(341141,1608,1)] 215158144144927522493770,
  .minus 466405214777404460477169276447095926831878380792596715217458287895621053606927 5 [(2,0,1),(3,0,1),(11,0,1),(13,0,1),(4349,0,1),(3483209,1606,1),(35884522214384676598567029678292998661799467542105878160383541767,1609,1)],
  .minus3 28088659 2 [(2,0,1),(3,0,2),(13,0,1),(17,0,1)] 3082,
  .minus 8914334479 3 [(2,0,1),(3,0,1),(7,0,1),(3911,0,1)],
  .minus3 137692524797995879 6 [(2,0,1),(3,0,3),(227,0,1),(1979,0,1)] 23783922,
  .minus 1449421444549348532541108941 2 [(2,0,2),(5,0,1),(11,0,1),(137692524797995879,1613,1)],
  .minus 385004020629865253304764603562067 3 [(2,0,1),(3,0,3),(4919,0,1),(1449421444549348532541108941,1614,1)],
  .minus 227483651359003443217941789938756832031114522621 6 [(2,0,2),(3,0,1),(5,0,1),(13,0,1),(71,0,1),(385004020629865253304764603562067,1615,1)],
  .minus 1702652985983295217207669133917535838284004277890666349979 2 [(2,0,1),(37,0,1),(227483651359003443217941789938756832031114522621,1616,1)],
  .minus 466405214777404460477169276447095926831878380792596715217458287895621053612187 2 [(2,0,1),(547,0,1),(28088659,1611,1),(8914334479,1612,1),(1702652985983295217207669133917535838284004277890666349979,1617,1)],
  .minus3 14717 2 [(2,0,2),(13,0,1)] 22,
  .minus3 1553971 3 [(2,0,1),(3,0,1),(5,0,1),(11,0,1)] 88,
  .minus 197641 13 [(2,0,3),(3,0,4)],
  .minus 744137338537 7 [(2,0,3),(3,0,3),(197641,1621,1)],
  .minus3 14783 5 [(2,0,1),(19,0,1)] 6,
  .minus3 23777813 2 [(2,0,2),(173,0,1)] 452,
  .minus3 118923929 3 [(2,0,3),(67,0,1)] 503,
  .minus 112264188977 3 [(2,0,4),(59,0,1),(118923929,1625,1)],
  .minus 2119866438254563288330351146343012268003 2 [(2,0,1),(14783,1623,1),(23777813,1624,1),(112264188977,1626,1)],
  .minus 4937026642576554132514394210193152027265175798628740345501 6 [(2,0,2),(3,0,2),(5,0,3),(2543,0,1),(2119866438254563288330351146343012268003,1627,1)],
  .plus 1008235565861122994262367511626103447915044495062674465461939248838566086181343907 2 1008235565861122994262367511626103447915044495062674465461939248838566086181343904 1008235565861122994262367511626103447915044495062674465461939248838566086181343905 [(2,0,2),(3,0,1),(14717,1619,1),(1553971,1620,1),(744137338537,1622,1),(4937026642576554132514394210193152027265175798628740345501,1628,1)],
  .minus3 52745236204079 11 [(2,0,1),(11,0,1),(53,0,1),(113,0,1)] 38236,
  .minus3 6412264641163 2 [(2,0,1),(3,0,5),(1097,0,1)] 298186,
  .minus 294964173493499 2 [(2,0,1),(23,0,1),(6412264641163,1631,1)],
  .plus3 1008235565861122994262367511626103447915044495062674465461939248838566086181349177 5 641604451002532814530597507398429466855028315039883750748506794715451145751767660 916577787146475449329425010569184952650040450056976786783581135307787351073953798 [(2,0,1),(52745236204079,1630,1),(294964173493499,1632,1)] 516733708719971844656171695 30599176296591113721631393147,
  .minus3 31771294141860693181 2 [(2,0,2),(3,0,5),(5,0,1),(67,0,1),(9839,0,1)] 305504560,
  .minus 70573 2 [(2,0,2),(3,0,1),(5881,0,1)],
  .plus3 21327553316748338463788401112363663 5 10663776658374169231894200556181830 10663776658374169231894200556181831 [(2,0,4),(3,0,2),(227,0,1),(691,0,1),(70573,1635,1)] 1323945681901 270115462883,
  .minus 431243128064651403737801470491993265861 2 [(2,0,2),(3,0,1),(5,0,1),(337,0,1),(21327553316748338463788401112363663,1636,1)],
  .minus 93050192228765962687312898890998370961359693 2 [(2,0,2),(3,0,1),(431243128064651403737801470491993265861,1637,1)],
  .minus 5234763745294422844604490424328429574489016020172061 7 [(2,0,2),(5,0,1),(17,0,1),(93050192228765962687312898890998370961359693,1638,1)],
  .minus 1609931317160207202768007664793041252794966888348771937616634458742347276881 3 [(2,0,4),(5,0,1),(11,0,2),(31771294141860693181,1634,1),(5234763745294422844604490424328429574489016020172061,1639,1)],
  .minus3 88117 5 [(2,0,2),(3,0,1),(7,0,1)] 40,
  .minus 881171 6 [(2,0,1),(5,0,1),(88117,1641,1)],
  .minus 58157287 5 [(2,0,1),(3,0,1),(11,0,1),(881171,1642,1)],
  .minus3 26790672301 6 [(2,0,2),(3,0,1),(5,0,2),(7,0,1),(17,0,1)] 738,
  .minus3 10009 11 [(2,0,3),(3,0,2)] 66,
  .minus3 17417 3 [(2,0,3),(7,0,1)] 30,
  .minus 418009 13 [(2,0,3),(3,0,1),(17417,1646,1)],
  .minus 120386593 7 [(2,0,5),(3,0,2),(418009,1647,1)],
  .minus3 1606679839 6 [(2,0,1),(3,0,2),(109,0,1)] 743
]
private noncomputable def certs_28 : List Cert := [
  .minus 772999390713732367234317569994713785287100190939269 2 [(2,0,2),(3,0,3),(317,0,1),(10009,1645,1),(120386593,1648,1),(1606679839,1649,1)],
  .minus 1609931317160207202768007664793041252794966888348771937616634458742347282161 6 [(2,0,4),(5,0,1),(7,0,2),(11,0,1),(31,0,1),(58157287,1643,1),(26790672301,1644,1),(772999390713732367234317569994713785287100190939269,1650,1)],
  .minus 3068137 5 [(2,0,3),(3,0,2),(43,0,1)],
  .minus3 404429119 3 [(2,0,1),(3,0,1),(139,0,1)] 369,
  .minus3 199002880012361450547699856097703256980414633627673 5 [(2,0,3),(3,0,2),(3068137,1652,1),(404429119,1653,1)] 7380219521026038,
  .minus 166537027049152911728937635000930866168605623464532520738084703969 13 [(2,0,5),(3,0,1),(7,0,1),(11,0,1),(23,0,1),(31,0,1),(653,0,1),(199002880012361450547699856097703256980414633627673,1654,1)],
  .ecpp 6494944054916963557428567765036304975429194149376370097074599542491 0 4 824392785 578666628490923748436753128103351260602891891413530793222165120463 39 166537027049152911728937635000930866168605623464532520738084703969 1655 3322644991057057745814151564983850461967249784750411554290478006691 4639497910186306904533055182060789174027129254530888366716293465340,
  .minus3 52583 5 [(2,0,1),(61,0,1)] 64,
  .minus3 392904079 6 [(2,0,1),(3,0,1),(7,0,1),(19,0,1)] 791,
  .minus 14064191 11 [(2,0,1),(5,0,1),(7,0,1),(331,0,1)],
  .minus 28128383 5 [(2,0,1),(14064191,1659,1)],
  .minus 39210965903 5 [(2,0,1),(17,0,1),(41,0,1),(28128383,1660,1)],
  .plus3 6494944054916963557428567765036304975429194149376370097074599547781 2 3 2 [(2,0,1),(3,0,1),(67,0,1),(73,0,1),(52583,1657,1),(392904079,1658,1),(39210965903,1661,1)] 10750200517761175006008863329 13023038209053018329583802637,
  .minus 11251 13 [(2,0,1),(3,0,2),(5,0,4)],
  .minus3 6884495866035517 2 [(2,0,2),(3,0,1),(643,0,1),(5021,0,1)] 22732786,
  .minus3 210996528658785173289865832758316056383841092143544403254861043201945613441 3 [(2,0,7),(5,0,1),(347,0,1),(787,0,1),(11251,1663,1),(6884495866035517,1664,1)] 10770826543852976464453298786,
  .minus 421993057317570346579731665516632112767682184287088806509722086403891226883 2 [(2,0,1),(210996528658785173289865832758316056383841092143544403254861043201945613441,1665,1)],
  .minus3 28652053 6 [(2,0,2),(3,0,1),(11,0,1),(13,0,1)] 1252,
  .minus3 39776921 3 [(2,0,3),(5,0,1),(83,0,1)] 2020,
  .minus 20763552763 2 [(2,0,1),(3,0,2),(29,0,1),(39776921,1668,1)],
  .minus3 59833 5 [(2,0,3),(3,0,3)] 60,
  .minus 358999 3 [(2,0,1),(3,0,1),(59833,1670,1)],
  .minus 143599601 3 [(2,0,4),(5,0,2),(358999,1671,1)],
  .minus 539647300559 11 [(2,0,1),(1879,0,1),(143599601,1672,1)],
  .plus3 36637303910710758035899046635760928295606978204469345135784033847 3 36637303910710758035899046635760928295606978204469345135784033845 36637303910710758035899046635760928295606978204469345135784033846 [(2,0,3),(41,0,1),(349,0,1),(20763552763,1669,1),(539647300559,1673,1)] 616132887138071617803190695 666525323232326167273959329,
  .minus 421993057317570346579731665516632112767682184287088806509722086403891232183 3 [(2,0,1),(3,0,1),(67,0,1),(28652053,1667,1),(36637303910710758035899046635760928295606978204469345135784033847,1674,1)],
  .minus3 331314945751 3 [(2,0,1),(3,0,2),(5,0,3),(193,0,1)] 328708,
  .minus3 274615524219897018031034192111789 2 [(2,0,2),(29,0,1),(331314945751,1676,1)] 15471840405872,
  .minus 800572906982054781814972428553892882251 3 [(2,0,1),(3,0,1),(5,0,3),(13,0,2),(23,0,1),(274615524219897018031034192111789,1677,1)],
  .minus 528995322115506173954026273729393353564120191463649759 3 [(2,0,1),(3,0,1),(41,0,1),(800572906982054781814972428553892882251,1678,1)],
  .plus 3406729874423859760263929202817293196952934033025904447959 3 3406729874423859760263929202817293196952934033025904447957 3406729874423859760263929202817293196952934033025904447958 [(2,0,3),(5,0,1),(7,0,1),(23,0,1),(528995322115506173954026273729393353564120191463649759,1679,1)],
  .ecpp 369015772843301866383625920287439794359476506596808469368719930935163 265751085414927476205995622916019678928117869976222979952289520204859 54162132662184362009455108514866521165586411118545830178619703158185 970488690 260479118008357143551416944704176344588329978453477334620296622730567 108319645656 3406729874423859760263929202817293196952934033025904447959 1680 26832696861337412482097610855071718144123826742532983834539025102305 224272729503701543232265813223402217636561937635772875685490980742888,
  .minus 4911895829 2 [(2,0,2),(7,0,3),(131,0,1)],
  .minus 11279 7 [(2,0,1),(5639,0,1)],
  .minus3 3813087961 13 [(2,0,3),(3,0,5)] 1911,
  .plus3 1083520165167842824157734049044964664869390288097168113 3 2 1 [(2,0,1),(3,0,1),(17,0,1),(101,0,1),(769,0,1),(11279,1683,1),(3813087961,1684,1)] 200895369097330529197 139822809769824873125,
  .minus 369015772843301866383625920287439794359476506596808469368719930940473 5 [(2,0,3),(3,0,4),(107,0,1),(4911895829,1682,1),(1083520165167842824157734049044964664869390288097168113,1685,1)],
  .minus3 5410647369148883 2 [(2,0,1),(7,0,1),(61,0,1),(541,0,1)] 334204,
  .minus 22518997 2 [(2,0,2),(3,0,1),(907,0,1)],
  .minus 4188533443 2 [(2,0,1),(3,0,1),(31,0,1),(22518997,1688,1)],
  .minus3 37873930579 3 [(2,0,1),(3,0,1),(11,0,1),(347,0,1)] 4794,
  .minus 4999358836429 6 [(2,0,2),(3,0,1),(11,0,1),(37873930579,1690,1)]
]
private noncomputable def certs_29 : List Cert := [
  .minus3 701559186053418842633658012394047201605230664795949344491181 2 [(2,0,2),(5,0,1),(4188533443,1689,1),(4999358836429,1691,1)] 202308531890274633929976,
  .minus 318854706603061640814433504704889614232859011421164927174405069599128238069133 2 [(2,0,2),(3,0,1),(7,0,1),(5410647369148883,1687,1),(701559186053418842633658012394047201605230664795949344491181,1692,1)],
  .minus3 22323188267 2 [(2,0,1),(61,0,1),(101,0,1)] 318,
  .minus 611573416747 2 [(2,0,1),(3,0,1),(229,0,1),(3299,0,1)],
  .minus 7523281394434721947 2 [(2,0,1),(3,0,1),(611573416747,1695,1)],
  .minus 30093125577738887789 2 [(2,0,2),(7523281394434721947,1696,1)],
  .minus 23008700178189484565443363297 5 [(2,0,5),(3,0,2),(30093125577738887789,1697,1)],
  .minus 8237114663791835474428724060327 5 [(2,0,1),(179,0,1),(23008700178189484565443363297,1698,1)],
  .minus 19148377127953783264870020866257675531012215349 6 [(2,0,2),(3,0,1),(23,0,1),(467,0,1),(9613,0,1),(8237114663791835474428724060327,1699,1)],
  .minus 4952692378676559103380041215833261133673416863664913598213254159 7 [(2,0,1),(163,0,2),(281,0,1),(3539,0,1),(19148377127953783264870020866257675531012215349,1700,1)],
  .minus 318854706603061640814433504704889614232859011421164927174405069599128238074453 2 [(2,0,2),(7,0,1),(103,0,1),(22323188267,1694,1),(4952692378676559103380041215833261133673416863664913598213254159,1701,1)],
  .minus 10903 3 [(2,0,1),(3,0,1),(23,0,1)],
  .minus 105167 5 [(2,0,1),(52583,1657,1)],
  .minus3 268707343 6 [(2,0,1),(3,0,1),(167,0,1)] 636,
  .minus3 4408691981 2 [(2,0,2),(5,0,1),(7,0,1),(11,0,1),(19,0,1)] 4372,
  .minus 934642699973 2 [(2,0,2),(53,0,1),(4408691981,1706,1)],
  .minus3 4245568274237555506197560561353860020305697565198068174642131881189385773383735903 5 [(2,0,1),(59,0,1),(10903,1703,1),(105167,1704,1),(268707343,1705,1),(934642699973,1707,1)] 20301795797162902699306858887618,
  .minus3 25409 3 [(2,0,6)] 12,
  .minus 515777 3 [(2,0,6),(8059,0,1)],
  .minus3 3116862488251 2 [(2,0,1),(3,0,2),(5,0,3),(7,0,1)] 13029,
  .minus3 4245568274237555506197560561353860020305697565198068174642131881189385773383741233 5 [(2,0,4),(3,0,2),(31,0,1),(151,0,1),(25409,1709,1),(515777,1710,1),(3116862488251,1711,1)] 14487876370799534941346493112,
  .minus3 2781169 7 [(2,0,4),(3,0,1),(13,0,1)] 88,
  .minus3 874999686721 7 [(2,0,6),(3,0,1),(5,0,1),(23,0,2)] 199462,
  .minus3 24421121 6 [(2,0,8),(5,0,1)] 1158,
  .minus3 123551813390119 3 [(2,0,1),(3,0,1),(9791,0,1)] 45981,
  .plus3 158085802176592728677100778736013412980914462985107520934907 2 135502116151365196008943524630868639697926682558663589372779 45167372050455065336314508210289546565975560852887863124260 [(2,0,2),(3,0,1),(61,0,1),(607,0,1),(24421121,1715,1),(123551813390119,1716,1)] 909909239464817106327714253 430737917590248655663743023,
  .plus 848659843427216061000498484365593456766530169052594155710291533721494971573062857 5 424329921713608030500249242182796728383265084526297077855145766860747485786531430 424329921713608030500249242182796728383265084526297077855145766860747485786531429 [(2,0,1),(1103,0,1),(2781169,1713,1),(874999686721,1714,1),(158085802176592728677100778736013412980914462985107520934907,1717,1)],
  .minus 78422681251 13 [(2,0,1),(3,0,4),(5,0,5)],
  .minus 1100850031 7 [(2,0,1),(3,0,2),(5,0,1),(7,0,1),(71,0,1)],
  .minus 744174620957 2 [(2,0,2),(13,0,2),(1100850031,1720,1)],
  .minus3 22096916521 23 [(2,0,3),(3,0,1),(5,0,1),(7,0,2)] 657,
  .minus 13717861028592752066637724741 2 [(2,0,2),(3,0,3),(5,0,1),(43,0,1),(3727,0,1),(22096916521,1722,1)],
  .minus 69139508083692461502198364710205477891741 7 [(2,0,2),(3,0,2),(5,0,1),(13717861028592752066637724741,1723,1)],
  .minus 8438106224298985095302512392392554692186109953553846469 2 [(2,0,2),(41,0,1),(744174620957,1721,1),(69139508083692461502198364710205477891741,1724,1)],
  .minus 1275715595807015519572416054194611924691438564494635491646553141 6 [(2,0,2),(3,0,2),(5,0,1),(13,0,1),(8438106224298985095302512392392554692186109953553846469,1725,1)],
  .plus 848659843427216061000498484365593456766530169052594155710291533721494971573068197 2 3 2 [(2,0,1),(19,0,2),(31,0,1),(379,0,1),(78422681251,1719,1),(1275715595807015519572416054194611924691438564494635491646553141,1726,1)],
  .minus3 73529 3 [(2,0,3),(7,0,1)] 23,
  .minus 31387 2 [(2,0,1),(3,0,1),(5231,0,1)],
  .minus 188323 2 [(2,0,1),(3,0,1),(31387,1729,1)],
  .minus 6779629 7 [(2,0,2),(3,0,2),(188323,1730,1)],
  .minus3 554765521 11 [(2,0,4),(3,0,1),(5,0,1),(23,0,1)] 1140,
  .minus3 1250384976403841 3 [(2,0,7),(5,0,1),(17,0,1),(59,0,1)] 297596,
  .minus 302725814658226043662929744045202601320027283768167 3 [(2,0,1),(3,0,2),(7,0,1),(11,0,1),(23,0,1),(281,0,1),(5741,0,1),(1250384976403841,1733,1)],
  .minus 1210903258632904174651718976180810405280109135072669 2 [(2,0,2),(302725814658226043662929744045202601320027283768167,1734,1)],
  .minus 14510106822268271792203326067295837078594301970421728130654921010128707 2 [(2,0,1),(3,0,3),(59,0,1),(6779629,1731,1),(554765521,1732,1),(1210903258632904174651718976180810405280109135072669,1735,1)],
  .minus 863604714259346356277036097099558014539747954042635398952102645899220300009502327 5 [(2,0,1),(3,0,2),(193,0,1),(233,0,1),(73529,1728,1),(14510106822268271792203326067295837078594301970421728130654921010128707,1736,1)],
  .minus3 84551 11 [(2,0,1),(5,0,2)] 39,
  .minus3 224491 2 [(2,0,1),(3,0,1),(5,0,1),(7,0,1)] 18,
  .minus3 152747741171 2 [(2,0,1),(5,0,1),(1237,0,1)] 2980,
  .minus 94306520572091 2 [(2,0,1),(5,0,1),(4481,0,1),(9833,0,1)],
  .minus3 333190718665280078721327797627344496471433474777452068317529792127 5 [(2,0,1),(152747741171,1740,1),(94306520572091,1741,1)] 23133767494546889854326256,
  .plus 863604714259346356277036097099558014539747954042635398952102645899220300009507677 2 616860510185247397340740069356827153242677110030453856394359032785157357149648342 370116306111148438404444041614096291945606266018272313836615419671094414289789005 [(2,0,1),(3,0,1),(11,0,1),(2069,0,1),(84551,1738,1),(224491,1739,1),(333190718665280078721327797627344496471433474777452068317529792127,1742,1)],
  .minus 57107 2 [(2,0,1),(7,0,1),(4079,0,1)],
  .minus3 43966231 11 [(2,0,1),(3,0,1),(5,0,1),(7,0,2)] 508,
  .minus3 573999047 5 [(2,0,1),(1087,0,1)] 974,
  .minus 890645621277551 23 [(2,0,1),(5,0,2),(573999047,1746,1)],
  .minus 60115448721135941855762482340776082063186282932727350273327 3 [(2,0,1),(3,0,5),(2297,0,1),(57107,1744,1),(43966231,1745,1),(890645621277551,1747,1)],
  .minus 4401005698332640168887283593798731078906508491723824887721450696164771001 13 [(2,0,3),(3,0,1),(5,0,3),(4003,0,1),(60115448721135941855762482340776082063186282932727350273327,1748,1)],
  .ecpp 17604022793330560675549134375194924312834492706869602525960804404411310649 7671405059006745306521691481566466664229648404171051567971405781984880733 15342810118013490613043382963132933328459296808342103135942811563969761466 234455823 6623590351951081781016847888673500735682327995145847989664672708630964913 4 4401005698332640168887283593798731078906508491723824887721450696164771001 1749 4309020667967860750910030927481740100382646217536910469895844612199799886 9767013981579366922835958002739086925649013604125315876326828460921552893,
  .minus 175218828373 2 [(2,0,2),(3,0,4),(7,0,1),(3877,0,1)],
  .minus3 16845641 3 [(2,0,3),(5,0,1),(7,0,1)] 241
]
private noncomputable def certs_30 : List Cert := [
  .minus 33691283 2 [(2,0,1),(16845641,1752,1)],
  .minus 948041 6 [(2,0,3),(5,0,1),(137,0,1)],
  .minus 64466789 2 [(2,0,2),(17,0,1),(948041,1754,1)],
  .minus 229114968107 2 [(2,0,1),(1777,0,1),(64466789,1755,1)],
  .minus 1028267976864217 10 [(2,0,3),(3,0,1),(11,0,1),(17,0,1),(229114968107,1756,1)],
  .minus3 68412011152335491723593146147544499795852644559083713869 2 [(2,0,2),(31,0,1),(33691283,1753,1),(1028267976864217,1757,1)] 1946406499914329999208810,
  .minus 17604022793330560675549134375194924312834492706869602525960804404411316009 43 [(2,0,3),(3,0,3),(13,0,1),(523,0,1),(175218828373,1751,1),(68412011152335491723593146147544499795852644559083713869,1758,1)],
  .minus 11423 5 [(2,0,1),(5711,0,1)],
  .minus 254833 7 [(2,0,4),(3,0,1),(5309,0,1)],
  .minus 1528999 3 [(2,0,1),(3,0,1),(254833,1761,1)],
  .minus 22016382397 2 [(2,0,2),(3,0,1),(47,0,1),(1667,0,1)],
  .minus3 104257329072712186594327300624409712803455319578217142908869538634854197618156907 2 [(2,0,1),(47,0,1),(691,0,1),(3671,0,1),(11423,1760,1),(1528999,1762,1),(22016382397,1763,1)] 74667964397825697929392763606,
  .ecpp 5421381111781033702905019632469305065779797011411409114346989437430484168771623509 2118756221424200907128765547931288063565932712464508802055075744745085066347669130 2825008295232267876171687397241717418087910283286011736073434326326780088463558840 695322877 2358137536825119160790448021704523041522788365357033664140630148681592351418457118 52 104257329072712186594327300624409712803455319578217142908869538634854197618156907 1764 4619054504252822886350410765342051936261614856840585416695580505053589703219435536 1908420960312129076802595631413401835952188886679441295428120194150378662000283118,
  .minus3 928099 3 [(2,0,1),(3,0,4)] 57,
  .minus3 32442299 6 [(2,0,1),(7,0,1),(79,0,1)] 576,
  .minus 8451931 3 [(2,0,1),(3,0,1),(5,0,1),(107,0,1)],
  .minus 12914550569 3 [(2,0,3),(191,0,1),(8451931,1768,1)],
  .minus 25829101139 2 [(2,0,1),(12914550569,1769,1)],
  .plus3 142667923994237729023816306117613291204731500300300239851236564142907478125569181 2 3 2 [(2,0,1),(3,0,2),(19,0,1),(137,0,1),(457,0,1),(928099,1766,1),(32442299,1767,1),(25829101139,1770,1)] 8374374493052878833949345932973 8278073786157668040458315514869,
  .minus 5421381111781033702905019632469305065779797011411409114346989437430484168771628879 7 [(2,0,1),(19,0,1),(142667923994237729023816306117613291204731500300300239851236564142907478125569181,1771,1)],
  .minus 10937 3 [(2,0,3),(1367,0,1)],
  .minus 42727622291 2 [(2,0,1),(5,0,1),(83,0,1),(607,0,1)],
  .minus3 1122692041463 5 [(2,0,1),(179,0,1),(2837,0,1)] 89750,
  .minus3 1887432445919242527630309511498747254509799381382508930200343965664996842373029 6 [(2,0,2),(3,0,1),(53,0,1),(269,0,1),(859,0,1),(10937,1773,1),(42727622291,1774,1),(1122692041463,1775,1)] 40349182334928400008492045444655936,
  .minus3 53457631895669 2 [(2,0,2),(7,0,1),(11,0,2),(13,0,1)] 11934,
  .minus 965010341 3 [(2,0,2),(5,0,1),(7,0,1),(457,0,1)],
  .minus3 14517785463536211895399767092597 12 [(2,0,2),(7,0,1),(13,0,1),(7297,0,1),(965010341,1778,1)] 537649225164450,
  .minus 72871252804278337930021128331665011821391 11 [(2,0,1),(5,0,1),(151,0,1),(14517785463536211895399767092597,1779,1)],
  .minus 184717985871027702473256980977697516139141088792749134645023 3 [(2,0,1),(3,0,1),(7,0,1),(1129,0,1),(53457631895669,1777,1),(72871252804278337930021128331665011821391,1780,1)],
  .minus 1396207054227258971421359036401080718850224674867595391152210284241903 6 [(2,0,1),(3,0,1),(23,0,1),(53,0,1),(184717985871027702473256980977697516139141088792749134645023,1781,1)],
  .plus 1887432445919242527630309511498747254509799381382508930200343965664996842378409 3 1113894558247421819585100695310736084628734061143775762085448897769506333206931 1082953042740548991263292342663215637833491448334226435360853095053686712840071 [(2,0,1),(3,0,1),(5,0,1),(31,0,1),(83,0,2),(211,0,1),(1396207054227258971421359036401080718850224674867595391152210284241903,1782,1)],
  .minus3 368928900237820579 3 [(2,0,1),(3,0,1),(19,0,1),(277,0,1),(599,0,1)] 2745016,
  .minus3 19231 6 [(2,0,1),(3,0,1),(5,0,1)] 6,
  .minus3 235877 2 [(2,0,2),(109,0,1)] 104,
  .minus3 5945419289537116302337229671924294894342852153563646343 5 [(2,0,1),(7,0,1),(13,0,1),(41,0,1),(97,0,1),(281,0,1),(941,0,1),(19231,1785,1),(235877,1786,1)] 723714268669951799678,
  .ecpp 28264523302459450901311189860179149213694895696004778844643 21011295997170651097211152512580257651185319238318494458573 9172045794587900862074076776654244059117161853754806715002 224684842 1192446417323614661774629914005059744499324846380522985880 4754 5945419289537116302337229671924294894342852153563646343 1787 15571679259380868757560719715418547050450959326344762608477 26857908370679157967746755260499135738832432271647111309077,
  .plus 113312021687187099312142139170420446331315417726952022311712272711 11 22662404337437419862428427834084089266263083545390404462342454541 22662404337437419862428427834084089266263083545390404462342454542 [(2,0,3),(3,0,1),(7,0,3),(487,0,1),(28264523302459450901311189860179149213694895696004778844643,1788,1)],
  .plus 2006595818149344539938883946601645107375801736079844884144930867479755795721724144111 11 401319163629868907987776789320329021475160347215968976828986173495951159144344828821 401319163629868907987776789320329021475160347215968976828986173495951159144344828822 [(2,0,4),(3,0,1),(368928900237820579,1784,1),(113312021687187099312142139170420446331315417726952022311712272711,1789,1)],
  .minus 15971 2 [(2,0,1),(5,0,1),(1597,0,1)],
  .minus 34607 5 [(2,0,1),(11,0,3)],
  .minus3 4683037 13 [(2,0,2),(3,0,1),(29,0,1)] 232,
  .minus3 49124861926127694936610404313 5 [(2,0,3),(3,0,1),(53,0,1),(79,0,1),(1093,0,1),(2953,0,1)] 323943595806
]
private noncomputable def certs_31 : List Cert := [
  .minus 1912922123403412440831609143948221 6 [(2,0,2),(3,0,1),(5,0,1),(11,0,1),(59,0,1),(49124861926127694936610404313,1794,1)],
  .plus 438669683006754141644579665348870259525033 3 39879062091523103785870878668079114502277 358911558823707934072837908012712030520482 [(2,0,1),(3,0,3),(17,0,1),(23,0,1),(1912922123403412440831609143948221,1795,1)],
  .minus 6373016348065604102917430410404453455848041031544777 3 [(2,0,3),(811,0,1),(438669683006754141644579665348870259525033,1796,1)],
  .ecpp 9678403740470393005575585574060960063569851148426776491318624847 4162543734041027055241704885535393525818590942479530902001809573 6001163736184149038686331781710582371735677677795279431774081331 19789971 2534917971268706340431720604587543397088912804664770190587097883 1518653524780 6373016348065604102917430410404453455848041031544777 1797 4804078661874855602165966830407831202113556025890939941141188231 1441057719216207975517662789521142513828900002895058777987542257,
  .plus 100204535238419202993202693962628969157343540041985842720932983448540098133146331 2 100204535238419202993202693962628969157343540041985842720932983448540098133146328 100204535238419202993202693962628969157343540041985842720932983448540098133146329 [(2,0,2),(15971,1791,1),(34607,1792,1),(4683037,1793,1),(9678403740470393005575585574060960063569851148426776491318624847,1798,1)],
  .ecpp 2006595818149344539938883946601645107375801736079844884144930867479755795721724149501 383011090125414900377120121785373271171886703881492240215360412725390096317414059955 255340726750276600251413414523582180781257802587661493476906941816926730878276039970 329986390 1482152698960216015972412175927840719183647905569144731628888364541447456124845969320 20025 100204535238419202993202693962628969157343540041985842720932983448540098133146331 1799 200753426728109517818113068050968775647156398874778526528979134626346559176954968955 1883909761256141479298415725136094724685326452138663154220091363499964877538637170010,
  .minus 17939 2 [(2,0,1),(8969,0,1)],
  .minus3 287482271 13 [(2,0,1),(5,0,1),(103,0,1)] 1008,
  .minus3 6473285023 3 [(2,0,1),(3,0,1),(983,0,1)] 510,
  .minus 6588896505015602686537610569511082391007 5 [(2,0,1),(17939,1801,1),(287482271,1802,1),(6473285023,1803,1)],
  .minus 1682270993875799063572311116005845605876107513561 7 [(2,0,3),(3,0,1),(5,0,1),(6588896505015602686537610569511082391007,1804,1)],
  .minus 1440023970757683998417898315301003838629948031608217 3 [(2,0,3),(107,0,1),(1682270993875799063572311116005845605876107513561,1805,1)],
  .minus 85501374168891305910810511069005534846586881219504255407778467734649 3 [(2,0,3),(73,0,1),(9221,0,1),(1440023970757683998417898315301003838629948031608217,1806,1)],
  .minus 31806511190827565798821510117670058962930319813655583011693589997289429 2 [(2,0,2),(3,0,1),(31,0,1),(85501374168891305910810511069005534846586881219504255407778467734649,1807,1)],
  .plus 15839642573032127767813112038599689363539299267200480339823407818650135641 3 2 1 [(2,0,1),(3,0,1),(83,0,1),(31806511190827565798821510117670058962930319813655583011693589997289429,1808,1)],
  .minus 167942521973 2 [(2,0,2),(743,0,1),(1201,0,1)],
  .minus 335885043947 2 [(2,0,1),(167942521973,1810,1)],
  .minus 85640609655166591 3 [(2,0,1),(3,0,2),(5,0,1),(2833,0,1),(335885043947,1811,1)],
  .minus 13487 5 [(2,0,1),(11,0,1),(613,0,1)],
  .minus3 1539443930461 2 [(2,0,2),(3,0,1),(5,0,1),(47,0,1),(73,0,1)] 67150,
  .comb 15839642573032127767813112038599689363539299267200480339823407818650141041 6 [(2,0,4),(5,0,1),(373,0,1),(85640609655166591,1812,1)] 3 2 1 [(2,0,1),(3,0,1),(7,0,1),(19,0,1),(6481,0,1),(13487,1813,1),(1539443930461,1814,1)],
  .minus3 5090881 7 [(2,0,6),(3,0,1)] 0,
  .minus 620401 7 [(2,0,4),(3,0,1),(5,0,2)],
  .minus3 6855133172431 3 [(2,0,1),(3,0,1),(5,0,1),(17,0,1),(151,0,1)] 69592,
  .minus3 3117108441971290635137 3 [(2,0,7),(19,0,1),(37,0,1),(43,0,1),(9187,0,1)] 16594125480,
  .plus 2306333873465981466401277569185753171 2 2306333873465981466401277569185753168 2306333873465981466401277569185753169 [(2,0,2),(257,0,1),(2677,0,1),(3117108441971290635137,1819,1)],
  .plus 1203515274637770234787784644200610408656675392699 2 343861507039362924225081326914460116759050112201 687723014078725848450162653828920233518100224400 [(2,0,2),(3,0,1),(5,0,2),(7,0,2),(13,0,1),(283,0,1),(9649,0,1),(2306333873465981466401277569185753171,1820,1)],
  .minus 40947743940180540439130733069955244308048833725107804967273478150953 3 [(2,0,3),(620401,1817,1),(6855133172431,1818,1),(1203515274637770234787784644200610408656675392699,1821,1)],
  .minus 5054086987624442105961138962384793694746525721966936654695624887259468832696499539 3 [(2,0,1),(3,0,3),(257,0,1),(1747,0,1),(5090881,1816,1),(40947743940180540439130733069955244308048833725107804967273478150953,1822,1)],
  .minus 15439 3 [(2,0,1),(3,0,1),(31,0,1)],
  .minus 916501 2 [(2,0,2),(3,0,1),(5,0,3)],
  .minus 19697994891607 5 [(2,0,1),(3,0,1),(916501,1825,1)],
  .minus 315991520104951 3 [(2,0,1),(3,0,2),(5,0,2),(67,0,1),(2927,0,1)],
  .minus 3791898241259413 5 [(2,0,2),(3,0,1),(315991520104951,1827,1)],
  .plus3 5054086987624442105961138962384793694746525721966936654695624887259468832696504949 2 3 2 [(2,0,1),(3,0,1),(5,0,2),(6569,0,1),(15439,1824,1),(19697994891607,1826,1),(3791898241259413,1828,1)] 462136141963256916287515092450349060993 674151760021782434954025832099776526157,
  .minus 26479 3 [(2,0,1),(3,0,2),(1471,0,1)],
  .minus 188830661 2 [(2,0,2),(5,0,1),(1669,0,1)],
  .minus3 18046147781 2 [(2,0,2),(5,0,1),(5821,0,1)] 38588,
  .minus3 1078589 3 [(2,0,2),(7,0,2)] 10,
  .minus 57357972818009189 3 [(2,0,2),(13,0,1),(17,0,1),(101,0,1),(1078589,1833,1)],
  .plus 110272867573813473308259087623297482199 17 42412641374543643580099649085883646998 76342754474178558444179368354590564599 [(2,0,3),(3,0,2),(5,0,2),(7,0,1),(11,0,1),(13,0,1),(57357972818009189,1834,1)]
]
private noncomputable def certs_32 : List Cert := [
  .minus 664660155133541408926613982670808977044315864039947 2 [(2,0,1),(167,0,1),(18046147781,1832,1),(110272867573813473308259087623297482199,1835,1)],
  .minus 937609723083774889854661951549613430315622720011248864761769 3 [(2,0,3),(67,0,1),(359,0,1),(7331,0,1),(664660155133541408926613982670808977044315864039947,1836,1)],
  .plus 114708253435484174273433609490876517393496842278976876029533991931683730873147 2 114708253435484174273433609490876517393496842278976876029533991931683730873144 114708253435484174273433609490876517393496842278976876029533991931683730873145 [(2,0,2),(3,0,1),(2039,0,1),(26479,1830,1),(188830661,1831,1),(937609723083774889854661951549613430315622720011248864761769,1837,1)],
  .minus3 37021 6 [(2,0,2),(3,0,1),(5,0,1)] 15,
  .minus3 133327 3 [(2,0,1),(3,0,4)] 12,
  .minus3 849731801 3 [(2,0,3),(5,0,2),(47,0,1)] 5796,
  .minus3 114708253435484174273433609490876517393496842278976876029533991931683730878567 3 [(2,0,1),(3,0,1),(13,0,1),(59,0,1),(4783,0,1),(37021,1839,1),(133327,1840,1),(849731801,1841,1)] 59987894001427702759915038,
  .minus 87163887533 2 [(2,0,2),(19,0,2),(3623,0,1)],
  .minus3 1793641996163393 3 [(2,0,6),(2677,0,1)] 56046,
  .minus 78920247831189293 3 [(2,0,2),(11,0,1),(1793641996163393,1844,1)],
  .minus 157840495662378587 2 [(2,0,1),(78920247831189293,1845,1)],
  .minus3 33570635935186904528126726580780011173218268878925764500855186358758373007133 2 [(2,0,2),(87163887533,1843,1),(157840495662378587,1846,1)] 11663558538128168903432216012,
  .plus 5360223439771293046005994433153144384027760991898076817851547605902949418048926109 2 3 2 [(2,0,1),(5,0,1),(7,0,1),(2281,0,1),(33570635935186904528126726580780011173218268878925764500855186358758373007133,1847,1)],
  .minus 274061 2 [(2,0,2),(5,0,1),(71,0,1)],
  .minus 1644367 3 [(2,0,1),(3,0,1),(274061,1849,1)],
  .minus3 27691483 2 [(2,0,1),(3,0,1),(7,0,1),(13,0,1)] 484,
  .minus3 5360223439771293046005994433153144384027760991898076817851547605902949418048931539 2 [(2,0,1),(3,0,3),(11,0,1),(53,0,1),(191,0,1),(3413,0,1),(7487,0,1),(1644367,1850,1),(27691483,1851,1)] 514822417933103336907714694,
  .minus3 95774326649 3 [(2,0,3),(7,0,1),(11,0,1),(13,0,2)] 87154,
  .minus 1816163287 5 [(2,0,1),(3,0,1),(7,0,1),(1559,0,1)],
  .minus 3661385186593 5 [(2,0,5),(3,0,2),(7,0,1),(1816163287,1854,1)],
  .minus3 118476075330790864605462683763912522329468313472655309563647643947507182160811 23 [(2,0,1),(3,0,1),(5,0,1),(23,0,1),(463,0,1),(6719,0,1),(95774326649,1853,1),(3661385186593,1855,1)] 537305189387427714892306208347440,
  .minus 1994855846367682862443418226173031347700236241103331329346922224569289565537607474687 6 [(2,0,1),(3,0,1),(13,0,1),(139,0,1),(1553,0,1),(118476075330790864605462683763912522329468313472655309563647643947507182160811,1856,1)],
  .minus3 1476511 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1)] 100,
  .minus 44295331 2 [(2,0,1),(3,0,1),(5,0,1),(1476511,1858,1)],
  .minus 44561102987 2 [(2,0,1),(503,0,1),(44295331,1859,1)],
  .minus 21211085021813 2 [(2,0,2),(7,0,1),(17,0,1),(44561102987,1860,1)],
  .minus3 39971 2 [(2,0,1),(5,0,1),(7,0,1)] 9,
  .plus3 3054385689886541944572934980446719 3 3054385689886541944572934980446717 3054385689886541944572934980446718 [(2,0,9),(5,0,1),(7,0,1),(541,0,1),(39971,1862,1)] 276297582481 111210070639,
  .minus 17547644034873196868677557546024095473714420171153 10 [(2,0,4),(3,0,1),(4241,0,1),(3054385689886541944572934980446719,1863,1)],
  .ecpp 841093673879542072309452687413965689628747010682639719 273214170568718889965454670547554100121431277102097187 462507338338993284080120676169691296623869854962278031 232101062 45732811735113556514500904899204079637917270969743412 47932 17547644034873196868677557546024095473714420171153 1864 663109016261324896479321463279594625737792289255286593 806796669586271682793105555463590267829600160178819386,
  .minus 261301951334022226573472160152875077749675693298250386755823325369 11 [(2,0,3),(3,0,1),(31,0,1),(1123,0,1),(841093673879542072309452687413965689628747010682639719,1865,1)],
  .minus 4274899923824603626742004540101036271984694342359376327325269603036841 3 [(2,0,3),(5,0,1),(409,0,1),(261301951334022226573472160152875077749675693298250386755823325369,1866,1)],
  .minus 1994855846367682862443418226173031347700236241103331329346922224569289565537607480127 5 [(2,0,1),(11,0,1),(21211085021813,1861,1),(4274899923824603626742004540101036271984694342359376327325269603036841,1867,1)],
  .minus 1457497 7 [(2,0,3),(3,0,2),(31,0,1)],
  .minus 40809917 2 [(2,0,2),(7,0,1),(1457497,1869,1)],
  .minus 126918841871 17 [(2,0,1),(5,0,1),(311,0,1),(40809917,1870,1)],
  .minus3 1251128071 6 [(2,0,1),(3,0,2),(5,0,1),(31,0,1)] 2032,
  .minus 6439995041 6 [(2,0,5),(5,0,1),(37,0,2)],
  .minus3 942573538049570568100907217111011959721 3 [(2,0,3),(5,0,1),(41,0,1),(61,0,1),(149,0,1),(6439995041,1873,1)] 86662043574256656,
  .plus 94509874785014201994185972021071246041108514604083121 3 2 1 [(2,0,1),(3,0,1),(19,0,2),(37,0,1),(1251128071,1872,1),(942573538049570568100907217111011959721,1874,1)],
  .minus 1019560242897011159267019021986953863029493311441950178542271 7 [(2,0,1),(5,0,1),(94509874785014201994185972021071246041108514604083121,1875,1)],
  .minus 4208916226430488983359002594981809678122092723434575674622805829813969682417348891 2 [(2,0,1),(5,0,1),(11,0,1),(61,0,1),(457,0,1),(10607,1582,1),(126918841871,1871,1),(1019560242897011159267019021986953863029493311441950178542271,1876,1)],
  .minus 38959 3 [(2,0,1),(3,0,1),(43,0,1)],
  .minus3 1305971 2 [(2,0,1),(5,0,1),(73,0,1)] 328,
  .minus 180223999 6 [(2,0,1),(3,0,1),(23,0,1),(1305971,1879,1)],
  .minus3 264247211 2 [(2,0,1),(5,0,1),(1217,0,1)] 9542,
  .minus3 2005811210666860027424051315708056356596582021785369265898326228075179853 2 [(2,0,2),(53,0,1),(3221,0,1),(38959,1878,1),(180223999,1880,1),(264247211,1881,1)] 22925503567629401035968080,
  .minus 68602755027227946657957403099846943508316298309103199632254553652627301332307 2 [(2,0,1),(7,0,2),(349,0,1),(2005811210666860027424051315708056356596582021785369265898326228075179853,1882,1)]
]
private noncomputable def certs_33 : List Cert := [
  .ecpp 4208916226430488983359002594981809678122092723434575674622805829813969682417354341 2238927534528242752717108333180731544437605192772761360250792155810246998476693220 2895590431828991496264406420447757588999101036326699465041463380478154559790246927 416009287 619567310513112011329025596452145704359868782891037530808220016049841983272793741 61352 68602755027227946657957403099846943508316298309103199632254553652627301332307 1883 1872635196272132174522955889849457464008727489151883208915052864203585152171057502 3239691139653917196529966126761361860456398625001334441354385660283743210784488742,
  .minus3 9128681 3 [(2,0,3),(5,0,1),(11,0,1)] 65,
  .minus3 142889069 2 [(2,0,2),(7,0,1),(293,0,1)] 1008,
  .minus3 370159 3 [(2,0,1),(3,0,1),(17,0,1)] 57,
  .minus 34390732373 2 [(2,0,2),(370159,1887,1)],
  .minus 3989324955269 2 [(2,0,2),(29,0,1),(34390732373,1888,1)],
  .minus3 5917414588801 41 [(2,0,7),(3,0,1),(5,0,2),(11,0,2)] 447792,
  .minus 992480609662881323 2 [(2,0,1),(17,0,1),(4933,0,1),(5917414588801,1890,1)],
  .minus 27194895681652373381355683 2 [(2,0,1),(11,0,2),(992480609662881323,1891,1)],
  .plus 417189155870246836239221054116526971379747357 2 3 2 [(2,0,1),(3,0,1),(53,0,1),(3719,0,1),(27194895681652373381355683,1892,1)],
  .minus 30443432498743706941458769033712576352053205686285378957011637 2 [(2,0,2),(17,0,1),(269,0,1),(3989324955269,1889,1),(417189155870246836239221054116526971379747357,1893,1)],
  .minus 79420140464401943351997165128305350108839977313121617682814789650180394655987 2 [(2,0,1),(9128681,1885,1),(142889069,1886,1),(30443432498743706941458769033712576352053205686285378957011637,1894,1)],
  .minus 663001 19 [(2,0,3),(3,0,1),(5,0,3)],
  .minus 26520041 6 [(2,0,3),(5,0,1),(663001,1896,1)],
  .minus3 66914038651 3 [(2,0,1),(3,0,1),(5,0,2),(47,0,1)] 2051,
  .minus3 23853021473 3 [(2,0,5),(7,0,1),(37,0,1)] 2082,
  .minus 134578747150667 2 [(2,0,1),(7,0,1),(13,0,1),(31,0,1),(23853021473,1899,1)],
  .plus3 20652772192364721611110996602239971983064202294262250964119 3 6354699136112222034187998954535375994788985321311461835115 1588674784028055508546999738633843998697246330327865458779 [(2,0,3),(5,0,1),(383,0,1),(66914038651,1898,1),(134578747150667,1900,1)] 11741622537202217970782542633 126218156185742822488368381807,
  .plus 79420140464401943351997165128305350108839977313121617682814789650180394661447 5 56362680329575572701417342994281216206273532286731470613610495880773183308125 35867160209729909900901945541815319403992247818829117663206679196855662105170 [(2,0,3),(3,0,1),(13,0,1),(263,0,1),(443,0,1),(3989,0,1),(26520041,1897,1),(20652772192364721611110996602239971983064202294262250964119,1901,1)],
  .minus3 224929 7 [(2,0,5),(3,0,2)] 204,
  .minus 5398297 35 [(2,0,3),(3,0,1),(224929,1903,1)],
  .minus 2536777339 3 [(2,0,1),(3,0,1),(41,0,1),(2221,0,1)],
  .minus 6605768190757 5 [(2,0,2),(3,0,1),(7,0,1),(31,0,1),(2536777339,1905,1)],
  .minus 200153 3 [(2,0,3),(127,0,1)],
  .minus 400307 2 [(2,0,1),(200153,1907,1)],
  .minus 25540143026731 3 [(2,0,1),(3,0,1),(5,0,1),(199,0,1),(400307,1908,1)],
  .minus3 584641368372506047469872060118704046916053638548191323729884456426290257 5 [(2,0,4),(3,0,1),(5398297,1904,1),(6605768190757,1906,1),(25540143026731,1909,1)] 39983194959383550535072369607033592,
  .minus 64581783191004721952288624357908315529251665004832708011105295502761777108930011 2 [(2,0,1),(3,0,2),(5,0,1),(59,0,1),(71,0,1),(293,0,1),(584641368372506047469872060118704046916053638548191323729884456426290257,1910,1)],
  .minus3 80833 5 [(2,0,6)] 46,
  .minus 484999 3 [(2,0,1),(3,0,1),(80833,1912,1)],
  .minus 468522613973 2 [(2,0,2),(7,0,1),(484999,1913,1)],
  .minus 937045227947 2 [(2,0,1),(468522613973,1914,1)],
  .minus3 4099645621987 3 [(2,0,1),(3,0,1),(7121,0,1)] 32140,
  .minus3 4035167924106203249992354105755116732447411992334798242888151123 2 [(2,0,1),(59,0,1),(1637,0,1),(69233,1296,1),(4099645621987,1916,1)] 29490170947200190301996,
  .minus 64581783191004721952288624357908315529251665004832708011105295502761777108935481 6 [(2,0,3),(5,0,1),(7,0,1),(61,0,1),(937045227947,1915,1),(4035167924106203249992354105755116732447411992334798242888151123,1917,1)],
  .minus 10531 3 [(2,0,1),(3,0,4)],
  .minus 421241 3 [(2,0,3),(5,0,1),(10531,1919,1)],
  .minus 842483 2 [(2,0,1),(421241,1920,1)],
  .minus3 283045922491 3 [(2,0,1),(3,0,1),(5,0,1),(47,0,1),(61,0,1)] 22468,
  .minus3 14771 2 [(2,0,1),(5,0,1),(7,0,1)] 0,
  .minus 23090204453 2 [(2,0,2),(7,0,1),(14771,1923,1)],
  .minus 184306011943847 5 [(2,0,1),(13,0,1),(307,0,1),(23090204453,1924,1)],
  .minus3 2055580943038490053595294939961319901504485325929145503406559803733641284839537024347 2 [(2,0,1),(842483,1921,1),(283045922491,1922,1),(184306011943847,1925,1)] 6645663859743684096952522857718,
  .minus3 552217 10 [(2,0,3),(3,0,1),(7,0,1)] 94,
  .minus3 76852383146818117 2 [(2,0,2),(3,0,1),(19,0,1),(149,0,1),(211,0,1)] 5158482,
  .minus3 122010776080069 6 [(2,0,2),(3,0,1),(29,0,2),(67,0,1)] 585912,
  .minus 83455370838767197 5 [(2,0,2),(3,0,2),(19,0,1),(122010776080069,1929,1)],
  .minus 402934381906780840445645971 2 [(2,0,1),(3,0,1),(5,0,1),(167,0,1),(83455370838767197,1930,1)],
  .minus 1876763646959994871472814680994740775271 6 [(2,0,1),(3,0,4),(5,0,1),(19,0,1),(79,0,1),(402934381906780840445645971,1931,1)],
  .plus 6225212444826914187183281479909657516764611983614359 19 5533522173179479277496250204364140014901877318768318 5533522173179479277496250204364140014901877318768319 [(2,0,3),(3,0,2),(5,0,1),(7,0,2),(11,0,1),(1069,0,1),(1876763646959994871472814680994740775271,1932,1)],
  .minus 19981811409654325696304640559843616890461386837245041805381 2 [(2,0,2),(3,0,1),(5,0,1),(61,0,1),(877,0,1),(6225212444826914187183281479909657516764611983614359,1933,1)]
]
private noncomputable def certs_34 : List Cert := [
  .ecpp 79927245638617302785218562239772808033692125521654550909339 1242132340462796085412070450313583003004422537607773439616 1656176453950394780549427267084777337339230050143697919488 584613217 11259012749320270972907621827226381535298791264994202465138 4 19981811409654325696304640559843616890461386837245041805381 1934 54538172521796352433135499502098716395512390149863519168998 55324070582874946049167647434958647842036920934348139669761,
  .minus 2055580943038490053595294939961319901504485325929145503406559803733641284839537029827 2 [(2,0,1),(3,0,1),(101,0,1),(552217,1927,1),(76852383146818117,1928,1),(79927245638617302785218562239772808033692125521654550909339,1935,1)],
  .minus3 46687 3 [(2,0,1),(3,0,1),(31,0,1)] 64,
  .minus 2321932938733 5 [(2,0,2),(3,0,2),(11,0,1),(46687,1937,1)],
  .minus 18493 2 [(2,0,2),(3,0,1),(23,0,1)],
  .comb 38256142769307114270289202914499625432444997612207601072877879129509207147303197 2 [(2,0,2),(3,0,1),(11,0,1),(59,0,1),(1093,0,1),(1109,0,1),(2321932938733,1938,1)] 2 3 2 [(2,0,1),(23,0,1),(47,0,1),(2309,0,1),(4817,0,1),(4889,0,1),(18493,1939,1)],
  .minus 17798918251 2 [(2,0,1),(3,0,1),(5,0,3),(4091,0,1)],
  .minus3 4400600928853 17 [(2,0,2),(3,0,1),(41,0,1),(433,0,1)] 205150,
  .minus3 38256142769307114270289202914499625432444997612207601072877879129509207147308687 5 [(2,0,1),(3,0,1),(9173,0,1),(17798918251,1941,1),(4400600928853,1942,1)] 2515477967663481935619436224,
  .minus 16640621 3 [(2,0,2),(5,0,1),(17,0,2)],
  .minus 532499873 3 [(2,0,5),(16640621,1944,1)],
  .minus 32432437264939 2 [(2,0,1),(3,0,1),(532499873,1945,1)],
  .minus3 225775103380758846121552801 17 [(2,0,5),(3,0,1),(5,0,2),(7,0,2),(13,0,1),(6329,0,1)] 7285750138,
  .ecpp 2159657350611212587127001408455955233 1 0 324894855 1955881955986742897372236129809970479 9565524800 225775103380758846121552801 1947 1619743012958409440345251056341966425 302204263362787178737697147286081334,
  .minus 3006243032050807921280785960570689684337 5 [(2,0,4),(3,0,1),(29,0,1),(2159657350611212587127001408455955233,1948,1)],
  .minus 34284951183438131206112111073349118442954800809 7 [(2,0,3),(3,0,3),(37,0,1),(1427,0,1),(3006243032050807921280785960570689684337,1949,1)],
  .ecpp 1074970359405519165836439195831837565926291800511697 125 0 689923892 541660511319046684240136542290721012209749625233337 31354 34284951183438131206112111073349118442954800809 1950 884119881003302786297544633641473258140123186759487 802809500941795754167202748391786109308172568071430,
  .minus 4299881437622076663345756783327350263705167202046789 2 [(2,0,2),(1074970359405519165836439195831837565926291800511697,1951,1)],
  .minus 2603622201547806816323188103404451434301375948158069802335922862169559417 3 [(2,0,3),(7,0,1),(73,0,1),(4567,0,1),(32432437264939,1946,1),(4299881437622076663345756783327350263705167202046789,1952,1)]
]
private noncomputable def certs_35 : List Cert := [
  .ecpp 4147830071048303566670471294652525380802115646664051378822504855199497887383477717 1685552481143065822414454010949057732236778153238871464319125761896243135379285611 2247403308190754429885938681265410309649037537651828619092167682528324180505714148 299952739 1784075826542877607337816505467502769107033281049469645121945819613958946434240239 1593099824 2603622201547806816323188103404451434301375948158069802335922862169559417 1953 4003945650595726679493588481355018361564620122976101810636803511968562566827820856 2847865060051637273858695703599847298474011896811757607892885067369345308507577345,
  .minus3 254171779 2 [(2,0,1),(3,0,1),(7,0,1),(19,0,1)] 101,
  .minus3 2430229897 5 [(2,0,3),(3,0,2),(67,0,1)] 2082,
  .minus3 93812401 13 [(2,0,4),(3,0,2),(5,0,2)] 858,
  .minus 4878244853 2 [(2,0,2),(13,0,1),(93812401,1957,1)],
  .minus3 18854322469 2 [(2,0,2),(3,0,1),(383,0,1)] 2700,
  .minus 80734208812259 2 [(2,0,1),(2141,0,1),(18854322469,1959,1)],
  .plus3 373055771051516397405068647912494596185298841572236065722704627 2 373055771051516397405068647912494596185298841572236065722704624 373055771051516397405068647912494596185298841572236065722704625 [(2,0,2),(7,0,1),(127,0,1),(3067,0,1),(4878244853,1958,1),(80734208812259,1960,1)] 944808564850154408296801269777 3350523231307353065827353929827,
  .plus 4147830071048303566670471294652525380802115646664051378822504855199497887383483217 3 957191554857300823077801067996736626338949764614781087420578043507576435550034590 1276255406476401097437068090662315501785266352819708116560770724676768580733379452 [(2,0,1),(3,0,2),(254171779,1955,1),(2430229897,1956,1),(373055771051516397405068647912494596185298841572236065722704627,1961,1)]
]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_0_ok : checkCerts 1 certs_0 = true := by decide +kernel
private lemma certs_0_len : certs_0.length = 80 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_1_ok : checkCerts 81 certs_1 = true := by decide +kernel
private lemma certs_1_len : certs_1.length = 79 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_2_ok : checkCerts 160 certs_2 = true := by decide +kernel
private lemma certs_2_len : certs_2.length = 61 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_3_ok : checkCerts 221 certs_3 = true := by decide +kernel
private lemma certs_3_len : certs_3.length = 79 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_4_ok : checkCerts 300 certs_4 = true := by decide +kernel
private lemma certs_4_len : certs_4.length = 42 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_5_ok : checkCerts 342 certs_5 = true := by decide +kernel
private lemma certs_5_len : certs_5.length = 61 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_6_ok : checkCerts 403 certs_6 = true := by decide +kernel
private lemma certs_6_len : certs_6.length = 45 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_7_ok : checkCerts 448 certs_7 = true := by decide +kernel
private lemma certs_7_len : certs_7.length = 61 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_8_ok : checkCerts 509 certs_8 = true := by decide +kernel
private lemma certs_8_len : certs_8.length = 49 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_9_ok : checkCerts 558 certs_9 = true := by decide +kernel
private lemma certs_9_len : certs_9.length = 42 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_10_ok : checkCerts 600 certs_10 = true := by decide +kernel
private lemma certs_10_len : certs_10.length = 42 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_11_ok : checkCerts 642 certs_11 = true := by decide +kernel
private lemma certs_11_len : certs_11.length = 80 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_12_ok : checkCerts 722 certs_12 = true := by decide +kernel
private lemma certs_12_len : certs_12.length = 60 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_13_ok : checkCerts 782 certs_13 = true := by decide +kernel
private lemma certs_13_len : certs_13.length = 80 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_14_ok : checkCerts 862 certs_14 = true := by decide +kernel
private lemma certs_14_len : certs_14.length = 60 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_15_ok : checkCerts 922 certs_15 = true := by decide +kernel
private lemma certs_15_len : certs_15.length = 68 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_16_ok : checkCerts 990 certs_16 = true := by decide +kernel
private lemma certs_16_len : certs_16.length = 61 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_17_ok : checkCerts 1051 certs_17 = true := by decide +kernel
private lemma certs_17_len : certs_17.length = 45 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_18_ok : checkCerts 1096 certs_18 = true := by decide +kernel
private lemma certs_18_len : certs_18.length = 42 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_19_ok : checkCerts 1138 certs_19 = true := by decide +kernel
private lemma certs_19_len : certs_19.length = 23 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_20_ok : checkCerts 1161 certs_20 = true := by decide +kernel
private lemma certs_20_len : certs_20.length = 80 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_21_ok : checkCerts 1241 certs_21 = true := by decide +kernel
private lemma certs_21_len : certs_21.length = 61 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_22_ok : checkCerts 1302 certs_22 = true := by decide +kernel
private lemma certs_22_len : certs_22.length = 79 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_23_ok : checkCerts 1381 certs_23 = true := by decide +kernel
private lemma certs_23_len : certs_23.length = 80 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_24_ok : checkCerts 1461 certs_24 = true := by decide +kernel
private lemma certs_24_len : certs_24.length = 41 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_25_ok : checkCerts 1502 certs_25 = true := by decide +kernel
private lemma certs_25_len : certs_25.length = 45 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_26_ok : checkCerts 1547 certs_26 = true := by decide +kernel
private lemma certs_26_len : certs_26.length = 42 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_27_ok : checkCerts 1589 certs_27 = true := by decide +kernel
private lemma certs_27_len : certs_27.length = 61 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_28_ok : checkCerts 1650 certs_28 = true := by decide +kernel
private lemma certs_28_len : certs_28.length = 42 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_29_ok : checkCerts 1692 certs_29 = true := by decide +kernel
private lemma certs_29_len : certs_29.length = 61 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_30_ok : checkCerts 1753 certs_30 = true := by decide +kernel
private lemma certs_30_len : certs_30.length = 42 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_31_ok : checkCerts 1795 certs_31 = true := by decide +kernel
private lemma certs_31_len : certs_31.length = 41 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_32_ok : checkCerts 1836 certs_32 = true := by decide +kernel
private lemma certs_32_len : certs_32.length = 48 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_33_ok : checkCerts 1884 certs_33 = true := by decide +kernel
private lemma certs_33_len : certs_33.length = 51 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_34_ok : checkCerts 1935 certs_34 = true := by decide +kernel
private lemma certs_34_len : certs_34.length = 19 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma certs_35_ok : checkCerts 1954 certs_35 = true := by decide +kernel
private lemma certs_35_len : certs_35.length = 9 := by rfl

private lemma cert_exists_grp_0 (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx ≤ 989) :
    ∃ c : Cert, checkCert idx c = true := by
  if h_0_16 : idx < 509 then
    if h_0_8 : idx < 300 then
      if h_0_4 : idx < 160 then
        if h_0_2 : idx < 81 then
          have hi' : idx - 1 < certs_0.length := by rw [certs_0_len]; omega
          have hc := checkCerts_get 1 certs_0 (idx - 1) hi' certs_0_ok
          exact ⟨certs_0[idx - 1], by simpa [show 1 + (idx - 1) = idx by omega] using hc⟩
        else
          have hi' : idx - 81 < certs_1.length := by rw [certs_1_len]; omega
          have hc := checkCerts_get 81 certs_1 (idx - 81) hi' certs_1_ok
          exact ⟨certs_1[idx - 81], by simpa [show 81 + (idx - 81) = idx by omega] using hc⟩
      else
        if h_2_4 : idx < 221 then
          have hi' : idx - 160 < certs_2.length := by rw [certs_2_len]; omega
          have hc := checkCerts_get 160 certs_2 (idx - 160) hi' certs_2_ok
          exact ⟨certs_2[idx - 160], by simpa [show 160 + (idx - 160) = idx by omega] using hc⟩
        else
          have hi' : idx - 221 < certs_3.length := by rw [certs_3_len]; omega
          have hc := checkCerts_get 221 certs_3 (idx - 221) hi' certs_3_ok
          exact ⟨certs_3[idx - 221], by simpa [show 221 + (idx - 221) = idx by omega] using hc⟩
    else
      if h_4_8 : idx < 403 then
        if h_4_6 : idx < 342 then
          have hi' : idx - 300 < certs_4.length := by rw [certs_4_len]; omega
          have hc := checkCerts_get 300 certs_4 (idx - 300) hi' certs_4_ok
          exact ⟨certs_4[idx - 300], by simpa [show 300 + (idx - 300) = idx by omega] using hc⟩
        else
          have hi' : idx - 342 < certs_5.length := by rw [certs_5_len]; omega
          have hc := checkCerts_get 342 certs_5 (idx - 342) hi' certs_5_ok
          exact ⟨certs_5[idx - 342], by simpa [show 342 + (idx - 342) = idx by omega] using hc⟩
      else
        if h_6_8 : idx < 448 then
          have hi' : idx - 403 < certs_6.length := by rw [certs_6_len]; omega
          have hc := checkCerts_get 403 certs_6 (idx - 403) hi' certs_6_ok
          exact ⟨certs_6[idx - 403], by simpa [show 403 + (idx - 403) = idx by omega] using hc⟩
        else
          have hi' : idx - 448 < certs_7.length := by rw [certs_7_len]; omega
          have hc := checkCerts_get 448 certs_7 (idx - 448) hi' certs_7_ok
          exact ⟨certs_7[idx - 448], by simpa [show 448 + (idx - 448) = idx by omega] using hc⟩
  else
    if h_8_16 : idx < 722 then
      if h_8_12 : idx < 600 then
        if h_8_10 : idx < 558 then
          have hi' : idx - 509 < certs_8.length := by rw [certs_8_len]; omega
          have hc := checkCerts_get 509 certs_8 (idx - 509) hi' certs_8_ok
          exact ⟨certs_8[idx - 509], by simpa [show 509 + (idx - 509) = idx by omega] using hc⟩
        else
          have hi' : idx - 558 < certs_9.length := by rw [certs_9_len]; omega
          have hc := checkCerts_get 558 certs_9 (idx - 558) hi' certs_9_ok
          exact ⟨certs_9[idx - 558], by simpa [show 558 + (idx - 558) = idx by omega] using hc⟩
      else
        if h_10_12 : idx < 642 then
          have hi' : idx - 600 < certs_10.length := by rw [certs_10_len]; omega
          have hc := checkCerts_get 600 certs_10 (idx - 600) hi' certs_10_ok
          exact ⟨certs_10[idx - 600], by simpa [show 600 + (idx - 600) = idx by omega] using hc⟩
        else
          have hi' : idx - 642 < certs_11.length := by rw [certs_11_len]; omega
          have hc := checkCerts_get 642 certs_11 (idx - 642) hi' certs_11_ok
          exact ⟨certs_11[idx - 642], by simpa [show 642 + (idx - 642) = idx by omega] using hc⟩
    else
      if h_12_16 : idx < 862 then
        if h_12_14 : idx < 782 then
          have hi' : idx - 722 < certs_12.length := by rw [certs_12_len]; omega
          have hc := checkCerts_get 722 certs_12 (idx - 722) hi' certs_12_ok
          exact ⟨certs_12[idx - 722], by simpa [show 722 + (idx - 722) = idx by omega] using hc⟩
        else
          have hi' : idx - 782 < certs_13.length := by rw [certs_13_len]; omega
          have hc := checkCerts_get 782 certs_13 (idx - 782) hi' certs_13_ok
          exact ⟨certs_13[idx - 782], by simpa [show 782 + (idx - 782) = idx by omega] using hc⟩
      else
        if h_14_16 : idx < 922 then
          have hi' : idx - 862 < certs_14.length := by rw [certs_14_len]; omega
          have hc := checkCerts_get 862 certs_14 (idx - 862) hi' certs_14_ok
          exact ⟨certs_14[idx - 862], by simpa [show 862 + (idx - 862) = idx by omega] using hc⟩
        else
          have hi' : idx - 922 < certs_15.length := by rw [certs_15_len]; omega
          have hc := checkCerts_get 922 certs_15 (idx - 922) hi' certs_15_ok
          exact ⟨certs_15[idx - 922], by simpa [show 922 + (idx - 922) = idx by omega] using hc⟩
private lemma cert_exists_grp_1 (idx : ℕ) (h1 : 990 ≤ idx) (h2 : idx ≤ 1835) :
    ∃ c : Cert, checkCert idx c = true := by
  if h_16_32 : idx < 1461 then
    if h_16_24 : idx < 1161 then
      if h_16_20 : idx < 1096 then
        if h_16_18 : idx < 1051 then
          have hi' : idx - 990 < certs_16.length := by rw [certs_16_len]; omega
          have hc := checkCerts_get 990 certs_16 (idx - 990) hi' certs_16_ok
          exact ⟨certs_16[idx - 990], by simpa [show 990 + (idx - 990) = idx by omega] using hc⟩
        else
          have hi' : idx - 1051 < certs_17.length := by rw [certs_17_len]; omega
          have hc := checkCerts_get 1051 certs_17 (idx - 1051) hi' certs_17_ok
          exact ⟨certs_17[idx - 1051], by simpa [show 1051 + (idx - 1051) = idx by omega] using hc⟩
      else
        if h_18_20 : idx < 1138 then
          have hi' : idx - 1096 < certs_18.length := by rw [certs_18_len]; omega
          have hc := checkCerts_get 1096 certs_18 (idx - 1096) hi' certs_18_ok
          exact ⟨certs_18[idx - 1096], by simpa [show 1096 + (idx - 1096) = idx by omega] using hc⟩
        else
          have hi' : idx - 1138 < certs_19.length := by rw [certs_19_len]; omega
          have hc := checkCerts_get 1138 certs_19 (idx - 1138) hi' certs_19_ok
          exact ⟨certs_19[idx - 1138], by simpa [show 1138 + (idx - 1138) = idx by omega] using hc⟩
    else
      if h_20_24 : idx < 1302 then
        if h_20_22 : idx < 1241 then
          have hi' : idx - 1161 < certs_20.length := by rw [certs_20_len]; omega
          have hc := checkCerts_get 1161 certs_20 (idx - 1161) hi' certs_20_ok
          exact ⟨certs_20[idx - 1161], by simpa [show 1161 + (idx - 1161) = idx by omega] using hc⟩
        else
          have hi' : idx - 1241 < certs_21.length := by rw [certs_21_len]; omega
          have hc := checkCerts_get 1241 certs_21 (idx - 1241) hi' certs_21_ok
          exact ⟨certs_21[idx - 1241], by simpa [show 1241 + (idx - 1241) = idx by omega] using hc⟩
      else
        if h_22_24 : idx < 1381 then
          have hi' : idx - 1302 < certs_22.length := by rw [certs_22_len]; omega
          have hc := checkCerts_get 1302 certs_22 (idx - 1302) hi' certs_22_ok
          exact ⟨certs_22[idx - 1302], by simpa [show 1302 + (idx - 1302) = idx by omega] using hc⟩
        else
          have hi' : idx - 1381 < certs_23.length := by rw [certs_23_len]; omega
          have hc := checkCerts_get 1381 certs_23 (idx - 1381) hi' certs_23_ok
          exact ⟨certs_23[idx - 1381], by simpa [show 1381 + (idx - 1381) = idx by omega] using hc⟩
  else
    if h_24_32 : idx < 1650 then
      if h_24_28 : idx < 1547 then
        if h_24_26 : idx < 1502 then
          have hi' : idx - 1461 < certs_24.length := by rw [certs_24_len]; omega
          have hc := checkCerts_get 1461 certs_24 (idx - 1461) hi' certs_24_ok
          exact ⟨certs_24[idx - 1461], by simpa [show 1461 + (idx - 1461) = idx by omega] using hc⟩
        else
          have hi' : idx - 1502 < certs_25.length := by rw [certs_25_len]; omega
          have hc := checkCerts_get 1502 certs_25 (idx - 1502) hi' certs_25_ok
          exact ⟨certs_25[idx - 1502], by simpa [show 1502 + (idx - 1502) = idx by omega] using hc⟩
      else
        if h_26_28 : idx < 1589 then
          have hi' : idx - 1547 < certs_26.length := by rw [certs_26_len]; omega
          have hc := checkCerts_get 1547 certs_26 (idx - 1547) hi' certs_26_ok
          exact ⟨certs_26[idx - 1547], by simpa [show 1547 + (idx - 1547) = idx by omega] using hc⟩
        else
          have hi' : idx - 1589 < certs_27.length := by rw [certs_27_len]; omega
          have hc := checkCerts_get 1589 certs_27 (idx - 1589) hi' certs_27_ok
          exact ⟨certs_27[idx - 1589], by simpa [show 1589 + (idx - 1589) = idx by omega] using hc⟩
    else
      if h_28_32 : idx < 1753 then
        if h_28_30 : idx < 1692 then
          have hi' : idx - 1650 < certs_28.length := by rw [certs_28_len]; omega
          have hc := checkCerts_get 1650 certs_28 (idx - 1650) hi' certs_28_ok
          exact ⟨certs_28[idx - 1650], by simpa [show 1650 + (idx - 1650) = idx by omega] using hc⟩
        else
          have hi' : idx - 1692 < certs_29.length := by rw [certs_29_len]; omega
          have hc := checkCerts_get 1692 certs_29 (idx - 1692) hi' certs_29_ok
          exact ⟨certs_29[idx - 1692], by simpa [show 1692 + (idx - 1692) = idx by omega] using hc⟩
      else
        if h_30_32 : idx < 1795 then
          have hi' : idx - 1753 < certs_30.length := by rw [certs_30_len]; omega
          have hc := checkCerts_get 1753 certs_30 (idx - 1753) hi' certs_30_ok
          exact ⟨certs_30[idx - 1753], by simpa [show 1753 + (idx - 1753) = idx by omega] using hc⟩
        else
          have hi' : idx - 1795 < certs_31.length := by rw [certs_31_len]; omega
          have hc := checkCerts_get 1795 certs_31 (idx - 1795) hi' certs_31_ok
          exact ⟨certs_31[idx - 1795], by simpa [show 1795 + (idx - 1795) = idx by omega] using hc⟩
private lemma cert_exists_grp_2 (idx : ℕ) (h1 : 1836 ≤ idx) (h2 : idx ≤ 1962) :
    ∃ c : Cert, checkCert idx c = true := by
  if h_32_36 : idx < 1935 then
    if h_32_34 : idx < 1884 then
      have hi' : idx - 1836 < certs_32.length := by rw [certs_32_len]; omega
      have hc := checkCerts_get 1836 certs_32 (idx - 1836) hi' certs_32_ok
      exact ⟨certs_32[idx - 1836], by simpa [show 1836 + (idx - 1836) = idx by omega] using hc⟩
    else
      have hi' : idx - 1884 < certs_33.length := by rw [certs_33_len]; omega
      have hc := checkCerts_get 1884 certs_33 (idx - 1884) hi' certs_33_ok
      exact ⟨certs_33[idx - 1884], by simpa [show 1884 + (idx - 1884) = idx by omega] using hc⟩
  else
    if h_34_36 : idx < 1954 then
      have hi' : idx - 1935 < certs_34.length := by rw [certs_34_len]; omega
      have hc := checkCerts_get 1935 certs_34 (idx - 1935) hi' certs_34_ok
      exact ⟨certs_34[idx - 1935], by simpa [show 1935 + (idx - 1935) = idx by omega] using hc⟩
    else
      have hi' : idx - 1954 < certs_35.length := by rw [certs_35_len]; omega
      have hc := checkCerts_get 1954 certs_35 (idx - 1954) hi' certs_35_ok
      exact ⟨certs_35[idx - 1954], by simpa [show 1954 + (idx - 1954) = idx by omega] using hc⟩

private lemma cert_exists (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx ≤ 1962) :
    ∃ c : Cert, checkCert idx c = true := by
  if hg_0_3 : idx < 990 then
    exact cert_exists_grp_0 idx (by omega) (by omega)
  else
    if hg_1_3 : idx < 1836 then
      exact cert_exists_grp_1 idx (by omega) (by omega)
    else
      exact cert_exists_grp_2 idx (by omega) (by omega)

private lemma tree_prime (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx ≤ 1962) :
    (certTree.getAux 13 idx).Prime := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    obtain ⟨c, hc⟩ := cert_exists idx h1 h2
    have href_sound : ∀ q j : ℕ, checkRef idx q j = true → q.Prime := by
      intro q j hcr
      unfold checkRef at hcr
      cases hj : Nat.beq j 0 with
      | true =>
        simp only [hj, Bool.and_eq_true, Nat.blt_eq] at hcr
        exact smallPrime_sound q hcr.1 hcr.2
      | false =>
        simp only [hj, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hcr
        rw [← hcr.2]
        exact ih j hcr.1.2 hcr.1.1 (by omega)
    have hfac_sound : ∀ fac : List (ℕ × ℕ × ℕ), checkFac idx fac = true →
        ∀ x ∈ fac, x.1.Prime := by
      intro fac hcf x hx
      simp only [checkFac, List.all_eq_true] at hcf
      exact href_sound x.1 x.2.1 (hcf x hx)
    cases c with
    | minus p a fac =>
      simp only [checkCert, Bool.and_eq_true,
        Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hplt⟩, hcf⟩, hFdvd⟩, hFsq⟩, hrad_dvd⟩, hrad_lt⟩, ⟨hpow, htree⟩⟩
      have ⟨hpow', hcop'⟩ := pocklington_checks_of_tree p a fac hplt (hfac_sound fac hcf) hrad_dvd hrad_lt hpow htree
      rw [hget]
      exact pocklington_prime p a fac hp3 (hfac_sound fac hcf) hFdvd hFsq hpow' hcop'
    | minus3 p a fac t =>
      simp only [checkCert, Bool.and_eq_true, Bool.or_eq_true,
        Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hplt⟩, hcf⟩, hFdvd⟩, hFge2⟩, hFcube⟩, hrad_dvd⟩, hrad_lt⟩, ⟨hpow, htree⟩⟩, hnsq⟩
      have ⟨hpow', hcop'⟩ := pocklington_checks_of_tree p a fac hplt (hfac_sound fac hcf) hrad_dvd hrad_lt hpow htree
      rw [hget]
      exact pocklington3_prime p a fac t hp3 (hfac_sound fac hcf) hFdvd hFge2 hFcube hpow' hcop'
        (by rcases hnsq with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3))
    | plus p D a b fac =>
      simp only [checkCert, Bool.and_eq_true,
        Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hodd⟩, hplt⟩, hcf⟩, hFdvd⟩, hFsq⟩, hDcop⟩, hnorm⟩, hrad_dvd⟩, hrad_lt⟩, ⟨hpow, htree⟩⟩
      have ⟨hpow', hcop'⟩ := morrison_checks_of_vtree p D a b fac hp3 hplt (hfac_sound fac hcf) hnorm hrad_dvd hrad_lt hpow htree
      rw [hget]
      exact morrison_prime p D a b fac hp3 hodd (hfac_sound fac hcf) hFdvd hFsq hDcop hnorm hpow' hcop'
    | plus3 p D a b fac t1 t2 =>
      simp only [checkCert, Bool.and_eq_true,
        Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hodd⟩, hplt⟩, hcf⟩, hFdvd⟩, hFge3⟩, hFcube⟩, hDcop⟩, hnorm⟩, hrad_dvd⟩, hrad_lt⟩, ⟨hpow, htree⟩⟩, hnsq1⟩, hnsq2⟩
      have ⟨hpow', hcop'⟩ := morrison_checks_of_vtree p D a b fac hp3 hplt (hfac_sound fac hcf) hnorm hrad_dvd hrad_lt hpow htree
      rw [hget]
      exact morrison3_prime p D a b fac t1 t2 hp3 hodd (hfac_sound fac hcf) hFdvd hFge3 hFcube hDcop hnorm hpow' hcop' hnsq1 hnsq2
    | comb p a1 fac1 D a2 b2 fac2 =>
      simp only [checkCert, Bool.and_eq_true,
        Nat.beq_eq, not_beq_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hodd⟩, hplt⟩, hcf1⟩, hcf2⟩, hF1dvd⟩, hF2dvd⟩, hF1e⟩, hF2e⟩, hF1p⟩, hF2g⟩, hMsq⟩, hpmod⟩, hrad1_dvd⟩, hrad1_lt⟩, ⟨hpow1, htree1⟩⟩, hDcop⟩, hnorm⟩, hrad2_dvd⟩, hrad2_lt⟩, ⟨hpow2, htree2⟩⟩
      have ⟨hpow1', hcop1'⟩ := pocklington_checks_of_tree p a1 fac1 hplt (hfac_sound fac1 hcf1) hrad1_dvd hrad1_lt hpow1 htree1
      have ⟨hpow2', hcop2'⟩ := morrison_checks_of_vtree p D a2 b2 fac2 hp3 hplt (hfac_sound fac2 hcf2) hnorm hrad2_dvd hrad2_lt hpow2 htree2
      rw [hget]
      exact combined_prime p a1 fac1 D a2 b2 fac2 hp3 hodd (hfac_sound fac1 hcf1) (hfac_sound fac2 hcf2)
        hF1dvd hF2dvd hF1e hF2e hF1p hF2g hMsq hpmod hpow1' hcop1' hDcop hnorm hpow2' hcop2'
    | ecpp p a b x y s q jq invD invA =>
      simp only [checkCert, Bool.and_eq_true,
        Nat.beq_eq, not_beq_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp5⟩, hodd⟩, h3⟩, hcr⟩, hslt⟩, hqlt⟩, hqb⟩, hdisc⟩, hon⟩, hQnz⟩, hR0⟩, hacc⟩
      rw [hget]
      exact ecpp_prime p a b x y s q invD invA hp5 hodd h3 (href_sound q jq hcr) hslt hqlt hqb hdisc hon hQnz hR0 hacc

-- =========================================================================
-- 3-stage short-circuit GCD small prime filter (3..4999) and interior checker
-- =========================================================================

private def M1 : ℕ := 83294951893662609690425847675448128125490254797437431023480841994855
private def M2 : ℕ := 1737047896566240185718540403651841279659722502793193657174194457360753138998257514799053069615413661186018479623623603824153998268181146917243786037665075924096121637641776918443254708096010670131518220875527733429253418424862754324809201363547025280759075430892590179018430138014640455064434668187903544979451032229626770762097286964166041772127355024873080703650636907075796996257176981555637910057335042475211261233743863135709732224626782630769985578905090603529967302634539616501922181681784447475017176425262989814882702987687399757744041717591688353835980461476249603945026045609153952317657740251811235994212634191494338899068179962612735510607873435899632435275823710542745229017875560258366530758554555436934135217183391951636218289472225831420641871238686251865777
private def M3 : ℕ := 4578545823770814398934937608218976157998901601889121923259516027710691454885174039977621661740571728143260980487320173193767209741485674286365148046429583759185615960652383290937061182544044992962094889433789268358858435415352880606479176128551638725700640450831846387569929227309539014922100607453647183976663017922123810162055600223917658478874188858758779717786608460739569084230303485989628282531999039072753071606600701889905549764524254465482262943469254469756812073835994854325251734780685748388480249410417232962779923646862776248600048606820325556485895968225607332304879236198677440538413932712600350706026088103016617589483680365565935591432489767091266440999823510258998959010574978387010989865881207436657222725488365445131681181054592723454393570284327178354794130113675904967031564120435881658277163032820354996805578964152266721782295240312770424658207902926607294925868524673995589417877923412134435151497024876764256901847668387327384018755516636725179355124800773821275886068495237814185050176483563156577181437574516635113848628278843316811542039889684243582385669030058415307978663076965144734104393947274374985147062221901623165122319180127988208769707753954823295785948784217924511454301604480251316008104384744093238160468446725135938115100307918703612242911093843609
private def P1 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173]
private def P2 : List ℕ := [179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999]
private def P3 : List ℕ := [2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999]

private lemma P1_prod : P1.prod = M1 := by decide +kernel
private lemma P2_prod : P2.prod = M2 := by decide +kernel
private lemma P3_prod : P3.prod = M3 := by decide +kernel
private lemma P1_pos : P1.all (fun x => Nat.ble 1 x) = true := by decide +kernel
private lemma P2_pos : P2.all (fun x => Nat.ble 1 x) = true := by decide +kernel
private lemma P3_pos : P3.all (fun x => Nat.ble 1 x) = true := by decide +kernel
private lemma P1_le : P1.all (fun x => Nat.ble x 4999) = true := by decide +kernel
private lemma P2_le : P2.all (fun x => Nat.ble x 4999) = true := by decide +kernel
private lemma P3_le : P3.all (fun x => Nat.ble x 4999) = true := by decide +kernel

private def isSmallDiv (q : ℕ) : Bool :=
  match Nat.beq (Nat.gcd q M1) 1 with
  | false => true
  | true =>
    match Nat.beq (Nat.gcd q M2) 1 with
    | false => true
    | true => !(Nat.beq (Nat.gcd q M3) 1)

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, q ∣ L.prod → ∃ r ∈ L, q ∣ r := by
  intro L
  induction L with
  | nil => intro h; simp only [List.prod_nil, Nat.dvd_one] at h; exact (hq.ne_one h).elim
  | cons a rest ih =>
    intro h
    simp only [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | hrest
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨r, hr, hqr⟩ := ih hrest
      exact ⟨r, List.mem_cons_of_mem _ hr, hqr⟩

private lemma not_prime_of_gcd_ne_one {q M : ℕ} (hq : 4999 < q)
    (L : List ℕ) (hprod : L.prod = M)
    (hpos : L.all (fun x => Nat.ble 1 x) = true)
    (hle : L.all (fun x => Nat.ble x 4999) = true)
    (h : Nat.gcd q M ≠ 1) : ¬ q.Prime := by
  intro hqp
  have hgd : Nat.gcd q M ∣ q := Nat.gcd_dvd_left _ _
  have hgm : Nat.gcd q M ∣ M := Nat.gcd_dvd_right _ _
  rcases hqp.eq_one_or_self_of_dvd _ hgd with h1 | hself
  · exact h h1
  · rw [hself, ← hprod] at hgm
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hqp L hgm
    rw [List.all_eq_true] at hpos hle
    have hr_pos : 0 < r := by have := Nat.le_of_ble_eq_true (hpos r hr); omega
    have hr_le : r ≤ 4999 := Nat.le_of_ble_eq_true (hle r hr)
    have hq_le : q ≤ r := Nat.le_of_dvd hr_pos hqr
    omega

private lemma isSmallDiv_sound (q : ℕ) (hq : 4999 < q) (h : isSmallDiv q = true) : ¬ q.Prime := by
  unfold isSmallDiv at h
  cases h1 : Nat.beq (Nat.gcd q M1) 1 with
  | false => exact not_prime_of_gcd_ne_one hq P1 P1_prod P1_pos P1_le (ne_of_beq_eq_false h1)
  | true =>
    simp only [h1] at h
    cases h2 : Nat.beq (Nat.gcd q M2) 1 with
    | false => exact not_prime_of_gcd_ne_one hq P2 P2_prod P2_pos P2_le (ne_of_beq_eq_false h2)
    | true =>
      simp only [h2, not_beq_eq_true] at h
      exact not_prime_of_gcd_ne_one hq P3 P3_prod P3_pos P3_le h

private def checkWit (q d : ℕ) : Bool :=
  match Nat.beq d 0 with
  | true => !(Nat.beq (pow2Mod q (q - 1)) 1)
  | false => Nat.ble 2 d && Nat.blt d q && Nat.beq (q % d) 0

private lemma checkWit_sound (q d : ℕ) (hq3 : 3 ≤ q) (hqlt : q < 2 ^ 290)
    (h : checkWit q d = true) : ¬ q.Prime := by
  unfold checkWit at h
  cases hd0 : Nat.beq d 0 with
  | true =>
    simp only [hd0, not_beq_eq_true] at h
    intro hqp
    have : Fact q.Prime := ⟨hqp⟩
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
      have := Nat.le_of_dvd (by decide : 0 < 2) hq2
      omega
    have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have hpm : ((pow2Mod q (q - 1) : ℕ) : ZMod q) = 1 := by
      unfold pow2Mod
      have h65536 : 2 ^ 290 ≤ 65536 ^ 19 := by decide
      rw [pow2ModAux_zmod q q (dvd_refl q) 19 (q - 1) (by omega)]
      exact hf
    have hpm_lt : pow2Mod q (q - 1) < q := pow2ModAux_lt q (by omega) 19 (q - 1)
    have hmod : pow2Mod q (q - 1) % q = 1 % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa using hpm)
    rw [Nat.mod_eq_of_lt hpm_lt, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
    exact h hmod
  | false =>
    simp only [hd0, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    rcases h with ⟨⟨hd2, hdq⟩, hmod⟩
    intro hqp
    rcases hqp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def checkOddRange : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | q, fuel + 1, ds =>
    match isSmallDiv q with
    | true => checkOddRange (q + 2) fuel ds
    | false => match ds with
      | [] => false
      | d :: rest =>
        match checkWit q d with
        | true => checkOddRange (q + 2) fuel rest
        | false => false

private lemma checkOddRange_sound :
    ∀ (fuel q : ℕ) (ds : List ℕ) (j : ℕ),
      4999 < q → j < fuel → q + 2 * j < 2 ^ 290 →
      checkOddRange q fuel ds = true → ¬ (q + 2 * j).Prime := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hj; omega
  | succ fuel ih =>
    intro q ds j hq hj hlt h
    simp only [checkOddRange] at h
    cases hsd : isSmallDiv q with
    | true =>
      simp only [hsd] at h
      cases j with
      | zero => simpa using isSmallDiv_sound q hq hsd
      | succ j =>
        have hrec := ih (q + 2) ds j (by omega) (by omega) (by omega) h
        simpa [Nat.add_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using hrec
    | false =>
      simp only [hsd] at h
      cases ds with
      | nil => exact Bool.noConfusion h
      | cons d rest =>
        cases hw : checkWit q d with
        | true =>
          simp only [hw] at h
          cases j with
          | zero => simpa using checkWit_sound q d (by omega) (by omega) hw
          | succ j =>
            have hrec := ih (q + 2) rest j (by omega) (by omega) (by omega) h
            simpa [Nat.add_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using hrec
        | false =>
          simp only [hw] at h
          exact Bool.noConfusion h

private noncomputable def checkGap (k : ℕ) (item : ℕ × ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (k0, p, il, ih, ds) := item
  Nat.beq k0 k &&
  Nat.ble 1 il && Nat.ble il 1962 &&
  Nat.ble 1 ih && Nat.ble ih 1962 &&
  Nat.beq (certTree.getAux 13 il) p &&
  Nat.beq (certTree.getAux 13 ih) (p + 10 * k) &&
  Nat.ble 5000 p && Nat.beq (p % 2) 1 &&
  Nat.blt (p + 10 * k) (2 ^ 290) &&
  checkOddRange (p + 2) (5 * k - 1) ds

private noncomputable def checkGaps : ℕ → List (ℕ × ℕ × ℕ × ℕ × List ℕ) → Bool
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
  simp only [checkGap, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hil1⟩, hil2⟩, hih1⟩, hih2⟩, hgetl⟩, hgeth⟩, hp5000⟩, hpodd⟩, hplt⟩, hodd⟩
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
      have hcomp := checkOddRange_sound (5 * k0 - 1) (p + 2) ds j (by omega) hj (by omega) hodd
      rwa [hq_eq] at hcomp

private noncomputable def gaps_0 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (401,4431132362423427229142780012157014443841071678064799523217928863,4,6,[0,0,0,0,0,10391,0,62233,0,89671,0,126397,0,0,435641,138449,0,7669,0,16651,0,198418807,40427,0,0,0,8446201,0,100207,526829,0,20029,104179,0,0,162853,0,0,65824963,0,0,0,0,0,5876957,0,0,887399,22397,0,18301,12155909,29207,195127,1652137,12007,4403309,137941,2095237,0,62683,0,0,37693,262049,0,89387,154669,0,5321737,33623,47339,208001,0,0,0,0,3512459,8713,94824061,20220247,29327,7550909,241693429,429223,1593167,0,53231,0,0,0,18149,0,7396783,7963,198031,0,72139,6221,2717201,9521,0,322073,20485109,306503,557449,915631,218627,17321,0,0,285377,286255183,0,0,0,0,207947,148763,37364381,0,0,6113,1642187,18358757,30197,686293,2613227,3347341,0,89269,0,301013,0,11701,1943861,542323,483499,0,44269,0,4267447,15359,0,0,0,0,115321649,0,85303,6967,1960703,313739,0,0,7475623,86993,0,28087,6959,8167,6095071,307687441,0,280591,28591,39019,0,19087,12161,0,0,0,34159,0,402299,8623,8887,0,0,33757,582961,80627,2226923,88589,292801,293467,18287281,55487,104513,0,0,925279,16741,27941,5907773,0,214499,110789201,0,50423,0,20731,0,0,9137,173297,0,0,0,6815233,0,5216797,0,9433,0,7457,11041769,49747,20411,78401,0,63299,0,0,639257,0,6257,164299,0,0,0,0,0,0,0,18917,12451,3002431,0,0,0,6287,0,47741,115249,0,0,332581471,6599,0,0,2504819,0,0]),
  (402,432318054167241014588012855010314774837673060006365006075321,14,19,[13290731,1137919,10522207,30779039,0,298589,0,16828237,62483,69220289,476869,0,76081,0,19381,137117,0,4030344757,441563,0,0,279761,11443,57287,10331,85523,0,385261,0,14303,10271,5039,1731449,0,241079,0,0,5484797,6317,0,5591,0,0,5573,5881,0,0,32693,0,236429,96175481,0,1476989,7867,0,348839,0,40151,15731,0,5209,0,0,6529,0,42221,0,0,558479,5507,5651,0,0,0,81031,5407,0,0,30839,4653713,24748219,0,386432209,66584017,0,0,9437,0,0,9239,12162349,85829347,0,0,369961,27043,62780059,97573009,27883,119083,189767,559939,0,5849,10792343,0,0,0,0,0,5441,146011,11831,6780989,0,61007,45779,250092629,12043,0,0,0,0,2350951,115421,0,0,130681,235063397,0,0,0,33533,0,110471351,0,0,202529,5581,0,30763429,0,0,11597,0,71821,5119,30937,5021,0,1917887,49031,59453,19469159,13759,0,4555891,88747,6287,0,59779,1450487,8629,12149,7949,0,0,511711,102983,36899,0,68207,10067,2225819,56241973,0,142543,0,0,17099,23910361,0,0,154699,0,35418899,0,19478903,0,2757151,15010909,0,9419,280097683,8141153,0,9851,30610087,0,9371,328359701,147089,42331,116533,32687,8009,12959,0,743000641,419417,33484771,0,2144707,0,0,2066293,0,83663,0,51961457,1573207,0,10141,0,63179,0,15467,45264313,1971377,129127,0,0,4503637,0,37132217,26539,0,26431,7841,44263,11299,13442701,0,35617,273181,141833,21157,121727,18443,48497,46573,18481]),
  (403,165343154388239131979976070177502681204753618499991757259109,26,28,[49155781,0,20509,0,8237,37591,0,93871,108011,24001,10771,38833,0,37360007,79861,0,146977,75269,66067,47051023,63853,0,2808607,822881,52609,0,963143,0,0,367739,1477913,0,8652407,0,0,6337,0,0,7550947,4207933,12647,485588827,382567,0,7879343,164051,13406929,0,6143,9412433,86860607,107791,9613,40853,0,28296629,55960657,0,0,16829,22783,49081,2427281,27517741,0,10973,0,2613539,11013397,0,0,335261,0,0,57667,46327,17419,32302597,113567,0,16903,0,26322683,0,0,13163,44879,2256017,0,12323,105653,9133,93383,181213,0,118583,178403,18999787,0,5643241,6353,0,0,0,6807869,1002721,36923801,2174999,0,0,0,0,111773,12552581,0,0,46187,79087,0,89123,0,0,0,10900583,1261549,11689,5335531,7681,8287,20533,0,0,0,4328147,50957,798937,0,0,255709,28307,0,0,0,0,63054367,17300693,10443677,17329933,1417067,13049,0,0,0,46261,0,0,0,0,35141,135719,7669,0,26407,0,10893643,0,3155963,4010977,0,0,5676889,5950709,0,0,0,19852213,3601141,9802889,0,221891,706128263,0,0,0,0,824753,0,0,0,0,0,620999,21041807,6827,101681,0,16673,8101,434509,122963,0,0,26641,6571,0,0,0,0,0,494093,746294261,112621,13009,0,8171,0,310019,128683,0,144931,0,25643,11329,495563]),
  (404,7832132362423327229014780012157010443841071678064155030066464319,36,44,[0,15077,43003,0,0,5563,6871,0,464291,0,4362719,6141977,720101,1686781091,4703077,27103,17359,0,1544167,0,0,67103,6389,202529,0,77339,38209921,1208777,45841,33931,0,0,0,19949,1754567,72817,0,32507,177917,0,0,0,5470411,0,16759,134293,1387403,0,0,0,250867,5647,9811609,0,19670303,15259,0,132833,6673,0,0,6607,0,44587,25370557,5558687,2856253,33667223,0,0,150211141,16209359,0,2304053,0,0,9311,0,42773,0,0,0,539351,0,39373,0,46601,25841,1360241,0,0,87251,0,0,20627839,1506587,0,18217669,181081,0,29537,5717,5827589,0,19207,0,0,0,0,12239,121013,0,0,79943,5387,23431,0,5171,0,0,0,0,1060993,0,15073,14753,26423269,0,39971,148725329,3674969,78909959,17387,6599,0,927374011,0,13999,318761923,11839,0,5927,6869,13697,0,14633,5881,0,21973351,0,11827,0,17029,0,44729,121744529,0,0,8834711,326203,0,83609,0,14401,0,678721,0,3121627,589759,0,106277,22079,0,6721381,1360441,345187571,16423399,0,25111,825997,8643137,8807,5689,30169,34039,1468513,137519,0,11897,10369,141413,54217,0,3820111,254593,0,1870961,1175437,76834127,0,586813,12032173,72419791,181283,6051587,56745797,471179,0,18600359,1306889,0,11426627,7270009,10837,40639,0,10753,0,0,0,0,15648701,7200283,4947013,6451,6781,8929,5437,10859,0,0,0,12637,825191,154487,0,10973657,179657,0,27941,84389,0,0,0,0,23719,6451723,0,39769,0,0,78367,11383,1104343,1937729,7537,218131,9749,71261,155773,8447,0,433386299,10532177,0]),
  (405,9815076914501107580473780376104325147611649838310187132971,51,56,[0,0,13807,0,7793,0,0,6837653,10303,7487,397057,78941,1939879,494568083,6203,9337,0,16903,75679,24733,0,0,10723,0,62814613,1951793,8753,13679,417379,328063,4668637,5153,8838013,0,0,7771487,0,81338161,0,105449,0,215077,0,20717,4196077,117841,126433,774919,186247,37013183,0,43048307,0,0,133499,7829,0,10253,0,0,1578517,35573,21662453,205069,23283079,0,61027,0,295495913,33533,98011,0,156229,348001,0,0,51431,0,0,20809,3182189,66791,9547,0,0,0,7939769,857953,758299,26459,0,471281,260549,0,5953,0,10651,8317,130223,21570827,9436289,0,0,0,0,8461231,0,2579627,879797,0,11021903,153067,17117,4010543,13451,14969,310927,6007,23008589,991723,17627,0,0,857369,0,0,62466193,0,0,0,9419,10909,13463,0,0,260959,0,14029,7109,0,23396501,30839,25639,51419,0,345463,0,18959,67759,12721,9049,0,0,7759,0,0,0,14270149,0,181301327,0,0,39176209,0,0,0,5441,0,0,17723411,0,14419,127637,60737,0,0,159571,0,962789,20312983,0,0,84732139,0,12959,0,11681,0,45959,11863,1251259,70949,0,88903,0,38219,449473,15554447,239531,74719,180547,58207,18671,191071,15241,296287,32486849,0,6481,0]),
  (406,1610087246527385307465312781525731431748989069787111435919,60,67,[8937151,56210351,0,0,0,5153,147547,0,44763283,126493,89381,0,136949,70627,36467,4942687,0,231053,44740357,0,28211,156899,0,0,0,0,1028939,0,31883,0,18311,0,509543,168719,5869,675923,9717317,33751,0,0,36857,147311,78173,158633,0,66587,12704113,0,91573,0,0,0,19603783,26447353,9767,299419,46051,0,0,0,0,0,0,0,211213,0,28909,111191,7856411,0,125457881,1912387,5657,8831,2591783,6827,1156783,28460851,266343899,15461,1212773,27479,0,19991,28549,5503,21859,1211719,191899,7723,0,1552121,5167,59445427,15233,0,0,3250913,1740691,0,0,205957,0,45289,0,0,1582079,0,0,0,0,531287,281207,6353,167339,8296649,8837,5108119,13807,0,0,6000427,412211,23110853,120391,128086061,0,0,1510995119,1087250897,0,179281,0,297889,30323,5477,152123,6373,2409431,0,103643,33637,1294273,81299,0,6983,50707,0,0,24979,56671,0,0,102481,76367,130121,89567,47869,259967,0,1715683,9890899,0,0,0,0,0,81712019,1984123,54617,60089,1067159,9127,0,80309,0,16103,19311289,594094181,536791,0,0,4363459,88339,0,23577859,65695909,46471,10891,8537,0,0,78487,0,0,0,6689,0,15601,21019,0,9703691,190297,0,0,0,421847,0,9118721,89290951,0,43151,6878981,8139407,0,7304821,23131,116041,0,0,138059,0,0,199669]),
  (407,4082248474868236414790185763293958072631813963421894081943,71,76,[1024087,12141223,0,48751,6917,65171,29339,0,0,1254317,0,0,1523491,5387,85469,30491,29628143,550831,548221,25717,5443,54713,0,15050323,0,59123,209687,0,0,19984519,0,6389,629203,0,0,14470711,0,7459,164471,237701,0,8629169,18922483,0,12870511,15443,14149,52313,13367,12757,0,5734439,0,0,0,0,24919,52571,0,6203,18427,64591,5059,31177,19523737,15031,5574883,49119487,0,0,4017397,89657,0,27793,119513,4720697,0,0,15511,0,79691,0,13411,14593,0,267479,14843,0,4453067,0,7069,0,15331,93941,0,16673,7109,0,44109991,448859,660097,0,894731,15739,0,17077,1540177,21317,0,10246609,188753,0,0,0,7687,0,0,31809047,23131783,3071927,140423,1358537,14939,0,0,5801,13963,0,0,6781,313037,5879,0,5470489,0,26177,1649359,18713,0,56740279,52115281,237571,2819473,62299,0,0,10287029,163327,26317,156488933,7211,4364093,25913,8105561,127377989,2894603,0,0,47609,404713,0,168747091,0,0,0,0,8543,0,53401,0,6869,859801,0,73369,0,77359,0,0,371299,0,0,36251801,102293,0,61211,10226539,0,0,158551,0,8597,0,0,0,0,610541,58693,25237,7106299,0,377699083,629003,0,0,0,79817,0,0,17729,11057,0,0,11771687,5107,5179,67579]),
  (408,1619086561322773022367305619652233577736446610794384973684581,78,81,[23831,154247,0,0,0,7078301,19559,0,6163,27367,0,4286981,0,45659,0,0,0,711577,9157,0,7489,0,420341,0,5237,23289061,0,17520593,0,0,69191,3036739,0,141649,12839903,7600391,0,0,3357349,549623,0,0,0,5231,0,2101789,0,16651,0,737531,45541,144817,1603057,315127,225599819,33479,15643,0,58889,0,0,0,26107,5039,8681,107713,5153,12413,2232569,0,272737,0,723414931,5441,706999,14057,105951931,0,0,43201,0,19176583,0,0,233021,77543,19949,16693,0,0,238789,77586791,13159,0,36721,56807,0,3060151,0,0,25541,89189,8513,9437,406993,0,0,0,0,1861567,1597391,107473,0,5256547,106427,60167,0,211879,1090889,0,10688131,559469,7949,14489,108276899,24733,83537,0,0,0,358441,8179,138959,6242413,255487,0,148927,9923,21419,46099,37223,6863,8831,0,23857,6569,44683,0,0,63463,68371,19079,5683,14563,0,10618981,0,5637263,34511,0,6313141,24517,650519,6449,177284749,22093,32257261,0,234259,66463,0,25301,9103,6469,132919471,17393,0,5167,0,80503123,97931,27253,0,246689,0,123091,171203,0,0,494484733,0,0,8783,120047,36571,5591,2269441,36877,0,2125147,7039,0,0,0]),
  (409,1517433056465727201372713011821364259612630430840379090711221962743,88,97,[0,133653887,23689,22109,0,32203,0,257141,58147,0,95136689,244367,451331,2773037,54894659,0,12143,6203,10680521,546054193,0,0,0,313727,82210537,11353,0,0,8869061,84697,589027,90647,19413257,14091569,0,654301,0,349337,73277,3795563,1998807653,91309,74449,0,17431,40699,9881569,189773791,5184857,0,7573,0,0,11257,26972339,9733,365213,11833,0,36455401,299359,0,3948809,0,359027,684017,0,0,0,21395249,0,0,0,388295767,5197,0,0,0,4604303941,12967,24821,127931,17929157,0,10753,814469,113947,0,0,1208336287,56543,32297,10333,33459029,230063,69809,24043,35117,0,53633,0,80147,0,9975367,0,290249,0,21313,3563503,497741,0,488567,0,272381,0,0,17107,0,5527,2939269,51419,0,0,1864873,4453499,0,13159,0,8429,12979,0,120851,14867,238313,143719,12491,0,0,39113,0,0,0,0,0,0,0,4906873,0,0,0,5869,0,0,0,2328539,4019623,8965213,0,0,0,389227,6397,71387,0,190966381,0,0,1800091,56825687,111431,2129887,10399,0,94723,3175987,239489,0,34693,57283,0,8065511,0,0,78134437,100829,13997,7213,12247931,22907,49871,193513,27397,89633,0,0,16886789,30689,12743,2440517]),
  (410,1522187663566802000497705091084701474666635155153975014773827,101,105,[2850623,0,0,0,0,0,451689457,9833,0,36901,189901,8191,20771,446123,15124853,0,0,36997,13877,0,10103,5987,600367,71837,78005399,5039,5059,0,226508683,3252289,0,0,5743,101951347,6823,414313,38747,0,1917581,0,0,0,27919,3306131,0,140884687,327433,6122359,0,0,7001,35311,85643,1750319,0,20479,29605207,36523,9151,9601721,70457,8541751,0,12157,22973,0,24895313,11239,110167411,1201729,6607,13383259,0,0,64231,15489203,13103,75193,0,0,6121,0,15583,0,0,19843,89101,5261,0,729649,460063,0,1733929,0,0,0,0,0,3089899,40616027,4120547,28961,6067,0,206249,0,0,7109,81031,34539259,653209,0,0,9601,0,0,24989,640109,66587867,395113,46751,18181,4837073,33301,0,0,0,29863,0,6287,0,9679,16979,88337,5477,0,7129,23887,0,662143,0,10529,0,113989,799427,0,0,0,1410217,5471,25819,0,20663,0,0,0,0,7013,79868923,13499,0,0,0,0,0,485363,0,0,5171,0,26267,0,0,3249263,6388021,6359,0,3065737,0,0,44589179,93997,31069,5849,0,59723,41911,869707,0,185063,0,0,0,32717,0,0,6131,0,0,0,1902991,5869,2011526093,76679,0])
]
private noncomputable def gaps_1 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (411,25125194705192577363668280714555812555482704393870719880993949,114,117,[26339,0,5717,14249,2099467,0,6091,12308141,6311,0,8038991,89657,0,0,363889,14621,0,419087,20233,0,722287,6451,0,0,15643,0,0,0,1973317,0,0,0,0,5352833,0,0,0,15329,0,148627,0,338279,7577,178603,0,0,7127,89671,0,140797,2563733,0,0,0,0,5592581,0,0,9257,5843,19889,72953,50733409,0,12143,5237,17444891,0,22921,7297,12049,45538301,0,37313,0,0,7411,159073,0,17293,120708053,193559,56687,0,0,208501,5503,1205179,0,7727,325487,7253,280933,0,0,18797,14479,7309,5394847,40242079,0,333323,39769,0,0,0,5238853,0,611953,8329,5849,0,9091,0,0,5701,5659,34729,13219,0,47777,456037,124427,26783,124067,0,0,203309,0,37831,0,8867,10507477,0,0,646027,0,0,15031,0,0,131591,0,33329,11959,0,25261,13596403,0,47507,789389,0,0,0,15361,0,0,12011,32561,0,0,62189,27763,24821,6217,6986977,0,355073,1471703,16413563,2721437,43516159,0,0,359231,0,0,282917,15601,7756057,0,0,0,117431,21601,273656597,23369,24671,213091,34613,12329,0,0,22629059,4016261,54917,0,6060151,0,4336357,0,85643,6323,16916519,0,2401381,0,6636127,6838633,1878593,0,43651,0,0,17384153,0,0]),
  (412,1176454840936446489519031249908951962634739461510029371048531687,120,125,[0,302459,0,1996879,141041,15823,0,99929,0,264331,28901,0,23688851,0,0,54181,1960969,112087,12341191,132647,0,6581,221455001,2137857289,0,19437059,29671,23011,7457,2497661,448187,278611,11887,17539,0,17167,13577,0,553351,19483,7757,6769799,4935127,16427,20117,440339,0,0,0,44953,0,132619,46273,0,75211,27739,0,12983,0,11503,0,16987,0,17393,0,9929,28573,102230797,0,24943,101873,0,335527,0,0,7841,552691259,20241523,46769,0,14173,7853,13548037,1824583,0,9721,44819,0,0,109321,12269,45119,0,3092039,205019,0,206081,0,180053,0,0,6977,0,12346657,0,0,414769,55837,214507,0,5507,0,0,0,0,282767,0,102013,44041,0,175277,9467,716857,0,42839,13723,227533,24203,0,25657,11027,6793,49877,6901547,108799,0,0,7857589,7967317,0,11657,60901,0,19134679,0,0,23989591,0,20341,6043,12257563,7537,0,0,15505687,71815529,8819,17883223,0,39581,5569,0,0,11149,151667,0,0,42857411,5968909,0,3157703,0,18047,180779,213383,7193,76441,0,0,138412363,24007,30881,374603,348769,0,0,4128049,0,0,3401963,5879,0,18899,376573,0,49499,52391,163307,19763,0,0,0,0,9010913,0,0,7432651,123551,11579,737717,18309019,0,36109,1827731,9551,31888471,0,17293,24659,0,0,0,17209,10739,0]),
  (413,66967524502065139558876401231196873216575501005545455881,130,133,[0,78577,14237519,0,132421,169327,67003,5087653,12511,0,0,147618113,0,6599,436147,17609,76579,218641,0,0,0,318743,0,0,369893,0,48915859,0,27367,22807,427541,19181,12739,0,0,22483,45649027,649567,0,0,10308989,0,31957,0,212411,297533,97550639,13259,0,1012631,7517,10403597,86351,0,5717,4591579,0,0,0,69623,389891,11239,0,40055473,58142377,159773,32377,0,43223,1947997,10803659,7553977,105691,8124887,27427,0,337021,0,0,0,0,0,61626077,2751505219,6619,0,2333839,27733,0,3335201,126173,75797,80440027,142667209,157523,9241,0,41597,8524993,39139,173191,0,8484397,0,1712771,59567,36151,0,0,7927,0,5323,67454501,9767,9649,0,0,0,7459,0,0,0,0,0,0,0,0,30893,18770603,12763,6019267,19211,0,5278131259,0,23227,29723,0,26097131,0,7499,2702083,0,909637,0,0,103423,13693,82837,0,0,183452791,0,6377957,118529,9237929,0,56081,0,0,1272409,11177,0,0,4264991,10004801,1722988717,680640479,17929,0,0,0,373019,570937,0,59419,0,0,753793,0,0,0,0,15739,0,53951,10735027,34351,0,329617,21523,676979,547121,7013,0,12329,0,0,22283,8167,0,0,1453961,0,6007,0,12246901,400291,0,5260363,715777,111779,84349711,8362463]),
  (414,4431132362423427229142780012157014443841071678064691693431686079,141,147,[147419,81629,0,0,885919,56023819,0,503621,78121,28559,23609,17231,0,183564137,54469,6841,104473,18743,0,300809,0,13751,576313,6871,0,1192781,476423,41023,10139,0,9821893,551059,10333,17579,0,10957,1557341,0,296011,92033,18397,0,101424541,63809,577867,0,19861,7219,0,32345737,88321,99548203,12889,263729,271043,0,0,16843,0,800080871,0,0,11315441,0,57588341,0,87534137,0,0,0,1153457,0,0,0,18443,17209,0,9769,0,14323,176448659,1439393,7243,414457031,706049,0,0,5791,9859,32969,10739,0,122509573,0,9997201,57271,5227,11251,112571,584691979,5743,203141,0,14177,0,1110817,52627,0,0,66429877,5471,115469,0,0,44389,6827,0,0,13591,46441,9857,486869,0,7691,0,6247,11528977,0,0,16111,12917,0,16091,64554907,0,0,14071,0,329471,14731,0,0,277421,177677,22679,0,0,283497629,0,0,513481,0,0,0,25184791,17370953,1202523313,8469119,0,1166927,0,0,28123,0,19471,18787,35999,0,9511,0,0,0,0,15377,14821,8807,36482881,0,7065403,0,0,0,0,381439,0,1834639,0,454451,9719,0,7121,30264761,0,19267141,1030019,350588311,241739,0,0,0,27586673,158489,55871,85730653,62627,121727,0,0,0,45377,42901,27827,8537,0,0,786890501,0,28603279,476143,0,0,0,0,182711,395449,0,0,42453119,2381521,0,0,5861,106219,251287,0,286987,0,50993,0,0,35381,0,1119817,0,32083,0,20644223,19577,0,16427,1092601,29017,0,0,31607,0,10386539,672508391,23711659,0,0,2989429,65119,102059,936779,154991]),
  (415,2851850113048367731330763402094799105035406107577865413429453621717,154,161,[7681,76831,0,238877,0,36067,1877917,0,4981303,58771,0,489019,4547383,238519,5347,111127,118619,162143,5067401,19009,41624977,13469,85103,108557,659419,635877871,24010407637,0,0,83737,0,9390847,36343,27739,2762533,4129171,12437,111191,5839,277183,273697,12618091,1408661,5333,0,0,165229,0,20214001,267139,0,16141889,187651,0,0,0,22794689,0,33479,0,1222643,331651,5252839,0,8651437,0,0,155723,24318209,20743,49232983,42209,0,0,24029,33409,0,39359071,97499,24932527,6547,190529,0,5689,6468509,23971,94649,16661,41479463,30773,3565411,0,13577,138041,0,5953,269539,0,0,38603,0,0,0,10903,440987,0,0,17431,0,22853,0,0,6997,818219,0,0,0,0,0,6029,5689127,230827,0,5484403,0,1896227,5916367,0,21523,4575563,24137,4626239,0,19801,0,375059,0,17584943,0,67901,0,94331,15020491,11821,29599,10639,0,0,15601,0,14050511,111337,175013,0,30019169,0,0,0,13553,0,20981,11443,34042873,0,0,0,0,0,0,777787,57467,0,32411,41669,0,43201,7517,97198657,0,0,0,518983,0,0,0,5237,0,0,15679,13397,0,0,0,5693,0,56711,0,165547433,2407753,0,47653,0,0,0,1356547,0,2290069,0,18211]),
  (416,13546431134140378750224587687305366893547250189876149923002863151,166,174,[0,0,0,80447,1866091,0,7741,0,0,12409,0,0,0,1686661,102593,16223,612229,0,0,1389989,56531,58831,0,0,177791,1125539,2985511,0,42349,0,0,1386234257,17891,0,18138587,5471,0,13795021,129733,0,0,1657937,0,0,0,6173,13995529,16112843,16249,1363979,25123771,2304539353,1559851,0,64489,0,9473,0,0,0,23251,42451,0,56046581,0,201893,0,34303,0,11321,55921,6011,0,0,14543,8641,0,15761,0,18264479,146513,0,11161,0,3971879,13171,0,4919249,1279667,0,0,20123,0,284131,14903621,0,9091,11813,23581,0,4343569,60923,33717311,2758247,48541,1934501,18973,61060897,0,1494247,1490329,0,0,5153117,5059,9173,0,70937,19141,0,0,0,7675489,127946257,0,0,53759,0,0,0,19781987,5119,7219,0,11681,42307,17299,0,69109,0,16937,173891,0,4212071,1350847,2676053,20477,666329,152941,0,0,0,10657,0,14586469,0,1211281,6637,35401,0,137303,6577,0,22807,9679,0,461407,20051,2650663,5003,206953,22741,13553,0,443159,336419,0,335029,0,435427,1163993,39107,3459829,162677,0,8017,2082341,255179,6091,15671,40849,0,360390997,0,1255759979,0,50683]),
  (417,4431132362423427229142780012157014443841071678066002171729123917,184,191,[0,21555817,20717,1243147,126555943,8387,5273,1604593,0,2207357,121993,5147,209983,44651,0,79601,0,0,163859,1782689,0,10859,0,6808312151,29000507,0,175433,10463,46567,8268037,29682361,32080667,253543,125933,265141,122789,26839,0,399031,0,658649,5303,0,0,1905653,1554227,21193,3361471,496439,547490347,0,0,94819,0,0,0,22469,10139,13121,0,28219,9859,0,0,12917,0,5021,0,37993,9029,1552981,24418679,260781589,2068817,0,7229,5527,0,523450607,252709,170741773,0,15329,5879,92623,1344829,11833,0,0,99581,8971,487843,0,26293,0,66977,0,1371949,14341,0,0,83003,26099,52608553,3042899,0,0,65293,43063,200731,20696953,0,81966611,0,225499,11447,577919,14759,0,22993,16937,27823,0,402559,229253,0,12781,170615083,26260771,50886113,0,22421561,0,0,0,0,21519541,140527,6917,20983,837203,0,2950589,10987313,8794997,0,5813,0,10667,7757,0,0,2541899,12791,4026301,1763423,0,12041,37633,0,124919,0,18061,2370343,0,3701263,1257589,5347,0,302791,0,106109,33023,94781,0,0,0,71109107,188143,0,31259,0,16451,1092361,6602831,46854679,16787,0,334393,0,0,0,25981,0,0,1211813,0,0,0,0,880861,0,68539,0,13163,537941,101333,37357,65966113,15679,19267,0,0,6047,0,0,227869,0,142049,148331,12037,0,16603,0,46115021,12203,0,12413,2648213,84809,0,0,1024183,6805109,100537,0,0,0,111269597,44617,42403,0,262261,139627,0,0,602341,474347,20044723,0]),
  (418,55434341567667012711722856393012784043807113673065068002014110589,196,204,[60821,9439957,961201,85733,0,9839,54213407,0,837931,2948611,26591,0,11321,26431,0,478651,94747,77689,56041,0,15679,66337,40717297,0,141580921,55339,408479,0,102139,8095547,158761,0,0,15649,0,9613,6361,32059,0,24781,0,0,5573,0,1299343,8597,56101,27830951,0,17137,0,8926933,154181,58542779,2190581,0,233021,16987,7830989,6101,0,21701,833897,224662219,5689,13463,403681,12969037,0,0,134219,14669,1602553,0,5659,0,6833,0,0,11491,203459,43913,175309,1244333,0,185491,58727,783641,11833,61682833,0,0,46877,22455451,0,0,12203,0,11223673,9419,1343597,0,5778763,0,178571,6397,4489061,0,186377,0,85514797,0,91129,43089887,208552571,42089,633209,0,5981,0,13933,127277,128790863,0,0,14168039,0,10939,0,311041,9949,196117,0,0,0,14957,0,52883,5872253,5669,0,0,0,5821,11467,0,395575099,0,15324767,0,0,0,0,0,7481,260003,0,5437,0,0,0,0,3017423,0,0,0,33403,228521,8311,0,133657,0,6581,0,110833741,0,24691,16603,5872903,334177,0,0,608903,8093,1686828841,0,5147339,0,41394037,364891,574439,1348331,10723,65129,0,0,0,10631,0,68111,0,38680021,0,144737,117779,247433,14723,0,0,531833,73453,0,5413,0,608743,19121,0,867121,33244429,8317,5051,737017,1904741,0,0,228593,64373,23561,67231,0,6961,62827,0,754861,605333,0,328373,0,0,2370833,0,335417,0,238093,784171,39199,0,256021,22877,13337,17183,1081291,0,1626707,0]),
  (419,132363750690282340048851652703979472072217795480294212171035173,209,215,[236293,0,133963,0,0,154897,41777,5309,0,0,25928681,0,0,59467,16193,5743,27791,10939,1294169,21828299,7283,54799,0,18757,57781,9802249,1451959,1306243,0,50557433,0,0,0,0,411449,29094209,246289,4588007,13313,0,158161,1625719,112069,113117,85133,11081597,341233,0,28711,3502619,20051,5179,19379,0,266479,89533,8039,0,30427,9013,80513,0,1026811,30763,86729,35555521,17729,0,1503637,973787,11719,156319,1987003,23917,0,0,32912773,980593,85229,0,0,115153,14143,128053,64929493,0,11633,27943,11503,1763459,1231127,0,11327159,6113,0,0,3345509,0,42307,1514713,0,59771,0,0,0,0,7559,11939,134861393,0,0,4019219,10853,451181,57143,0,1629211,214883,668929,48311,49223,7517,22483933,13451,0,0,0,0,0,0,16187,12515563,15991,40699,455827,86481133,0,18269,38501933,329401,461843,230611,83969,4253869,0,135019,20071,1782167,57377989,973331,0,5501,308027,0,5827,1512361,6791,0,0,22093,155581,2113873,340665113,0,5413,18503,1268221,48119,48649,11959,505844167,6917,20359,0,0,1206713,1757267,0,0,77023,0,34155307,9001,253614703,0,0,0,0,5581,439217,6121,79863983,0,0,9636997,0,5573,57527,34129,9629,0,164093,9472901,61319437,17077,0,20149,0,0,59497,26923499,508243,0]),
  (420,711312412644919163014235288156010343408071673063212817631863237,221,226,[22344167,106086763,5197,0,20809,0,9749,47251,0,13109,0,3652547,20663,9161,6053,0,0,5939,0,0,18229,0,23071,0,0,9431,0,381673,0,0,16361,0,9791,696083,5737321,0,54617,0,110904791,25997,0,14249,0,0,7669,0,7001,42355717,0,191671,247639541,15473,5901341,29837,9467,0,3791719,0,24979,0,0,0,125299,0,0,8861,0,2801921,5479,21863,0,5937917,54499,390647,43047157,0,0,0,0,0,0,92647,0,0,205409213,32271851,65099,0,8167,0,0,5827,691151,26687,0,3996763,0,853217,95617259,0,24859,0,375992761,115067,0,0,0,0,637079,0,0,1021541,37847,0,38737,257731,0,0,31459291,12766669,11919071,0,0,2795047,0,0,0,158843,0,9833,96911,0,22076641,814337,0,0,107873,6199,0,57881,6947,76243,154573,0,0,40343,30401977,0,83987,0,0,0,838039,3588493,13093,265339,171169,0,0,477571,4900001,9419,43543,0,0,0,0,0,20123,921989,0,0,0,41333,0,0,0,1212047,2023621,87211,15859,86837,155783,2724263,0,7193,0,0,7369,0,0,15091,448687,0,0,0,71471,659569,0,1025021,0,2736203,125349659,0,15683,54098497,135617,32363,39161,0,6311,9103,41539,20731,20219,19748621,6613567,13691,0,74561,7013,12178909,0,0,2719361849,0,1143053,164702557,7583,0,5741707,628160419,0,647359,21701,15373,429469,10667,16333,5179,6481,0,0,0,5153,0,0,0,88261,713183,0,16831,0,12113])
]
private noncomputable def gaps_2 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (421,18933976633096432848989010911329535721261882714017577909761554747,230,237,[6040663,119813,43407523,1604123,2225393,19687,522061,2196611,79657,0,0,0,11119,0,0,6833,0,32159,770449,115633061,0,117529,0,0,28687231,269177,75931,0,24669497,12697,3083467,432432041,0,164447,261602333,163409,0,0,0,0,76741277,0,0,0,28621,135721,66499,0,0,11411,0,7333,0,0,0,0,0,158443,1306420781,167191,707801,51383,42407,392957,9601,124285361,42533,0,26293,0,0,18803,1850687,19571,0,0,1012663,0,179407,6961,3613607,47711,341171,0,583769,0,67057,0,0,0,13679,33223,0,30817,5807,10781,0,35281,0,657581,0,6899,40483,0,7451,0,15749,0,2800873,256889,0,4657429019,0,177763,2571059,241679,7919,9281,5517727,0,2582501,0,8031797,11057,0,51307,0,5099,6269,0,0,0,29879,26833,0,0,5039,1417253,25873,0,20897,1041317,380558911,30911,332623,0,0,0,0,0,0,5960797,0,0,0,39047,0,88471,0,499183,3919411,0,257791,2809643,0,0,8011,0,0,13859,0,0,9901,0,13417,16699,0,6890699,57467,278111,5471,7547,13907,0,9817,0,0,582499,0,0,12263,21419,0,0,255679,0,1454863,0,11860133,0,13229,9643,938309,0,8059,126323,0,0,10459,444167,347143,0,0,0,124298483,3979543,397127,0,0,24113,0,0,0,62897,139483,58049,28680031,112543,0]),
  (422,40097191995235068136178209877231683120507360377722635915267108669787,241,249,[0,0,0,0,24877,0,0,0,0,6192937,0,0,0,0,0,513899,0,8935517,340211,96337,27653,16349,0,0,0,0,0,19571,0,56179,100493,191441,157321,377599,5333,9371,180259,0,305867,17359,18171089,7243,10069,15091,26489989,18169,1214407,331349,56681,0,0,41827567,144241,0,40251269,0,38077309,316246423,0,13421,0,6761,1798987,15532897,0,0,14629,0,1308173,584359,6961,0,32183,9817,29501,6818407,0,42013,865771,0,1274149,0,4448383,1484737,0,4255369,19417,0,3379177,92350771,8573,0,176459,29633,0,12953,0,0,2172229,0,97729,797143,270553,0,16067,0,269561,332161,2344301,0,111919,239929,0,0,0,2471947,19073,12062209,0,0,0,0,0,151531,0,0,0,0,5113,8508473,0,0,541549,3547213,0,0,94439767,0,20533,0,107228929,0,0,17467,0,11549,14061547,6277,195511,95239,242161,65984753,0,95478049,7541,0,1770911,0,137301133,254982593,273157,131566231,3042401,6211,0,0,83112893,273997,0,11197,0,6131,5003,197779,0,131771,251057,16427,5783,191537,7027,161323,63607,10739,5431,7841,0,5813,10837,602297,9043,499943,0,2154109,0,92910463,10166657,140759,6299,16361,188137783,0,0,225383,154213,6708749,347644963,9403,29759,2667193,0,0,14523683,30449,5683,0,5785669,82811,0,3501467,424001,863711,0,15823,0,24847,32421379,10061,18947,0,87187,0,0,1456099,0,0,312029,0,90353]),
  (423,43074202244504717941446348148366680920982929406860868339575587,254,260,[0,0,169313,0,6143387,109621,0,0,0,0,0,121349,6967,47317,5693,37361,5407,345673,13553,1493981,3819059,0,6417013,0,0,1591189,13997,0,24877,16555277,45631,23663,5653,24107,0,0,0,1174549,0,0,80621491,138141733,689107,14887,0,0,205487,26099,0,38917,0,0,8863,2262031,0,105691,740591,0,0,12601,2827241,1078247,0,25321,9227,0,0,316907,0,14249,37309,0,0,10709,344037053,4131371,5754373,0,175361,5014237,0,79319,1133837,0,0,2625811,0,15913,1519703,34351,0,319433,0,12161,4239493,64997,0,0,4814867,6427,6563779,30391,0,0,0,8998771,0,5857,0,230779,0,340481,0,0,0,7121,6569,0,0,7489,6481,33029,39563,0,2859617,46956947,3480871,0,13733581,0,0,0,0,0,0,14969,129509,4347481,12953,0,15817,0,28573,0,66724123,0,38053,865457,10831,78307,17417,66449,0,10567,131477,29629,0,150377,0,380641,0,59250731,696691,0,38214607,7283,7213,0,8887,43607,0,0,25630379,608873,0,9109,5107,33659839,0,523387,0,73268597,1584219467,18079907,0,418813,118127,144311,118868111,0,1587109,12281,2365201,0,11494537,0,1504669,0,16547,0,0,63659,0,336463,16673,0,9337,5657,27919121,7753,15803,0,16108999,0,0,0,0,103838711,18797,0]),
  (424,1148753781198761472654450120623918034605361834523644338326191685531,266,271,[21221,309289,14461,210774413,8389,1660247,0,0,0,0,0,0,2808667,0,4418221,4793897,17283251,0,42589,0,53923,446426879,0,206699,71341,0,228451,245285771,7590839,2120579,19069,0,12659,59747,0,0,13421,40786397,321847,25032647,0,15727,12301,0,0,0,538771,9259571,23857,0,15737107,586073,1111577,0,3764053,429901,0,22511,0,0,2536643,0,21893,0,309251,168991,1690229,0,0,979757,228337,10651,36653,1932331,0,0,0,20509,15761,4640479,0,104107,1044149,0,4860937,19681,0,291839057,46174021,0,29297,321193,0,0,605849,0,48479,117281,0,93811,0,0,4471921,14163661,31357,0,15889,19333,14228653,0,0,0,0,0,37549,14401,17354983,9091,0,34358497,1539331,90876229,0,36527,0,0,0,7951,0,7033891,225163,0,325543,0,78908861,0,1443571,6983,438143,17909,0,115668811,0,0,5647,61403,192263,0,285871,0,21031627,0,8887,101489,866279,0,105557,63419,78577,0,0,0,31657,0,18637,0,74827,137467537,15013,58391,0,77302391,6691,0,109519,0,0,0,0,172741,81761,22963,8719,160001,31253,3943301,35791559,38237,0,8039,8861989,0,11015461,1208023,11677,688867,5323,9733,85217569,9241,37589,0,73973,0,306703,0,276503,9643,0,129293,0,74077,496193,0,37907,9973,29221,0,101987,0,0]),
  (425,13839038551858866803374003953871259030065395808580736563207820297173,275,280,[81511571,769259,0,1559749,46945663,0,10667,295961,742579,0,115831,0,0,6761,0,435349,3100843,5563,41243,0,0,418997,0,60103,0,0,89519,0,44549,22911851,0,0,9239,9199,0,26821,0,0,33751,16433,198127597,13647079,0,0,0,25423,13183,0,0,0,7079,9157,0,9941,12757,3221707,0,0,544889,6863,0,2833343,37418743,53791,7669,22381,0,0,5393,5901541,0,299671,0,3434161,673121,2149813,0,5651,406577,303269101,0,889247,0,432163,34038439,0,20563,0,56101,9077347,22764293,289967,0,0,78301,109621,26927,66107,3519227,47161,7561,101274863,0,0,0,0,101183,0,20411003,101149,10627,0,0,165006823,604859,5009,158407,0,6967,0,26647,10718821,6733,180811,646339,0,0,82219,0,5309,1352207,0,58417,309677,0,94273,1249873,20913181,0,0,17383,13023882959,8812543,0,2822447,55823,443291,341191,7342457,75109,9649,16197491,0,8893,1188839,25931,0,247651,0,605009,0,10875827,77003431,24203,7459,0,8317,0,179143,60242639,563933,0,331613,2213473,3408719,46451,768541,0,0,0,0,1771337,14323,15099467,0,9859,7541,2561063,46511,546211619,0,0,22441,31891,814723321,0,16348939,0,112543,0,0,459463,6427,0,142203643,0,0,0,0,6301,0,0,0,13212443,69001,7159,0,5698501,96079,395581,53623,0]),
  (426,8062345567043382849012711722856393012784807673064007533167016229,288,295,[8249567,59796533,21139,0,58028491,20639,59621,570697,16417,0,624973,64553,0,813871,0,42089,1062511,0,5227,1087453,292037,6547,0,672097,182666999,9949,1239223,9127,50683,0,5024893,17579,5023,18443,78311,0,0,59513,9137,0,0,568267801,0,1549157,7151,0,7375997,0,0,688861,2145163,8888939,60364219,45841,9187,5381,37060553,0,0,0,0,222403,0,22787,0,21416183,4155521,0,0,7547,1926913,0,0,0,0,0,175699,79613,0,16831,150677509,6870707,0,5779,7549,0,11833,53681,0,86269,0,0,15077,17387,0,571589,0,249199,2400271,457399,1346909,0,0,45584009,0,0,183973,11789,292091,0,493793,0,66278159,82708853,38557,1183471,8737,69109,44797,0,0,0,0,2174321,132541,5147,0,0,0,11047,0,0,37019,0,35275979,1274423,0,0,5051,0,647503,0,169009,0,0,56818241,0,12809,0,34757,0,12714473,120917,22739,0,865261,0,370207,0,0,252253,5333,28780361,0,209829733,5167,420499,14071,0,5701,22374797,0,316611397,0,12041,203363,5441,0,0,200297,0,1710097,0,2571599,2676143,9060761,0,0,108761,0,128873,0,9059,0,0,6359,0,26693,1023697,5548859,0,0,197359,0,71479,7179923,0,90239,372523,0,0,0,243919603,47834771,724187,27583,0,0,6737,5806513,0,432983,0,41617,20960789,0,52154587,252169,0,49019,2625149,378407,58979,1357333,5104327,0,0,0,0,0,66179401,0,18637,0,9693389,0,0,58549,0,9439,0,42382693,16631,109387,174121,0,9283,0,14879923,0,54727,883613,5651623,19163,0,0,0,279146173,6464179,11408027,0,0,310169,0,50459,94543,0]),
  (427,2375581912859479898700727928256083042747329199146178757512096287321,303,310,[0,87874277,0,8219,55705231,27817,46523,0,0,0,17230753,42113681,0,3118987,2097593,9343,90731,302261,10034293,0,0,547021,18326333,246167,429509,6835447,26153,0,0,0,76771,887581,0,123677,0,0,0,2223383,438833,0,0,0,25873,1119047,4601939,204487,10459,21163,0,0,10529,0,0,0,185539,3520789,3208811,0,228409,218677967,0,0,1036183,3496099,354169,12569,1859617,40841,5688541,0,32950727,0,9839,0,84871,5333,447617,2739613,114610361,673943,2403083,50014369,7671791,1148099,2216197,439903,0,3529869779341,29389,24373,22271,191123,10133,0,10592381,70823,47699,0,0,51614239,390113,71171,0,109819,7517,6829,143669,0,0,7451,7577,7489,19237,10691,5923,1377121,6581,0,59083,36041477,1284329,5171,0,0,0,0,716959,18420247,0,2098277,86017,2519947,6991,0,0,235003,0,0,33751,0,50221,0,28164329,0,50147,0,9467,4178177,0,1668889,0,0,985003,0,4573519,0,0,0,0,46807,0,8907287,0,62913077,0,342481,8053,0,0,5009,0,4048267,45841,9485173,33769,0,49549,14035423,254281,0,0,151423,0,493301,0,8443,5659,0,5623,38117323,0]),
  (428,3188008774901395874403676113009852829026382215726628173612593490287,317,323,[0,107227,0,0,7013,0,143821,0,285661,17383,0,161047,0,1272043,19981967,10067,4290161,299699,51072809,0,7673,0,8461,2658707,0,0,1417991,10957,15307,7841,0,0,0,33377,54323,0,38461,19471,0,0,0,5387,0,0,9949,1486907,4028807,0,68791993,1600061,0,0,12211,382843,383023,14393779,2352289,76883,0,0,7904291,0,9833,119881,15513229,830017,5062313,6571,0,1293931,148061,1792277,0,7793,0,22129,15625121,234043,0,884651,9719,0,0,6229,219707,111641,1588183,72558289,5087,28219,8779,3107561,3542083,26107,2116799,244471,64189,42349,141221,44293,0,70581593,0,0,0,0,0,0,35729,0,0,1196597,0,0,384133,0,0,0,0,0,0,0,17107,51239,19183,0,0,4289057,0,22367,0,2018623,82473739,151799,0,0,10525043,29945831,9209,8095547,0,1338851,0,9421,5581,16477,16648363,0,0,0,482753,12751127,43952683,0,9091,16889,0,0,57383,313249,0,32939,8327831,0,8837,62987,0,13037,0,0,14461,9817,0,6209419,0,121501,8101,39979,0,84719,9973,0,92951,383623,0,0,28403,0,292837,175291,15058867,63719,0,98389,22937,0,16224293,0,48731,0,1484257,89983,0,278479,0,46386019,217387,13183,0,18307099,0,0,1613407,106103,0,8686409,70493609,0,9576751]),
  (429,201012262345567143382849812760746856393784113673066028015181736051,329,335,[38393,374291,0,20051,6607,0,6961,5281,5410759,0,0,54254413,601411,0,219467,0,87359,69847,7243,63541,0,391613,0,747576707,15641,0,3056561,0,0,0,0,24473329,17209,0,178301,0,33107,992609,0,57271,0,19381,55682537,283979,1093363,123979,60649,0,175048333,0,0,65543,459029,1595149,0,22739,0,8807,37118371,92809,8135983,28949,26737,1221631,0,0,258143,565057,14537,262897,1142909,92461,91939,946291,92667853,0,0,5197,37591,707653,366697,0,21019,0,47363,0,0,13921,0,0,697457,13633,7177,1038691,0,701399,11903,192767,280725139,13597,12973,0,55337,4626653,51713,8629,403649,1597597,182924843,0,87523,13033,54101,0,0,0,0,0,0,6188929,590399,8699981,0,0,0,188189587,2535751,19813,204623,0,0,789709,0,0,5689,7561,0,4973329,0,0,0,0,15787,0,7499,13381,177347,11801,5003,951553,716479,0,104399,1056569,0,0,5717,20249,13523,0,0,102437,0,8504449,59693,13903,8291,6839663,196303,3964399,35221,5897,1996391,230929,19477,72055211,164019983,346453,683149,0,47353,0,49669,50915339,23857,0,1621583,0,0,0,248737,54419,7489,0,0,0,289863659,509572961,3326417,0,0,0,0,37957,15272197,8713,0,23311,0,0,0,0,2446471,577327,0,10391,28793,0,0,0,0,0,276293,234520691,0,53889089,0,0,0,64747,6659,0,0,9537097,13309,24033941,106273,1833701,3096200099,526937,26183,10159,18166483,0,38869267,289397,40949,0,0,10712921,0,0,29741,12659,79151,0,0,0,0,0,0,6577,11161,19841,47368747,39119,0,10427,0,0,23747,0]),
  (430,2008075857257575200695941505746299430046651149301460005641534017931,340,342,[24007,0,11027,61409,333019,5039,559561,166843,37379,10501,51043,0,33613,1304981,4336901,202519,5657,15581,33563,0,9377,20509,1301033,14721041,0,48397,35455229,55633,0,321094519,62731,25409,0,4087019,97369,1154537,0,24697,0,0,2571269,0,0,95063,68763731,4613467,0,6871,5087,0,709913,6581,0,0,0,6037,960983,5581,0,0,13840217,173297,0,0,16673,81769,53612539,0,213737,129281,136003811,18181,0,6067,0,40087,120349,0,392963,9521,0,25373,61643,8887,0,8681,15380083,0,29717,0,40867,52951,6380237,79229,11279,17581,165623459,460841,0,2016857,0,0,61519,5051,0,7247,0,41539,0,0,18287389,13003,0,22391297,271299487,0,0,0,7346113,152791,105529,6337,11699,5531,13851493,70997,0,0,21817,0,199753,0,6779,7933,588167,279353,23633,0,0,12907,37485589,43313,0,20759,12637,0,73849,92681,39397,1622471,194069,0,103841,18047,44917,0,553153,46199,161009,462618713,30292979,992263,37991,19861,2204687,0,5227,280233827,17167,371491,50033,1411987,0,0,16319,593407,0,0,9790843,3714331,134507,0,10723,9248639,8629,0,534073,15413,0,1015919,11519,0,8819,0,86923,2223119,40393103,0,8081,0,0,892237,953023,35375789,111301,8243,5147,32843,550993,0,0,22567,28163,0,0,325753,0,0,5437,0,81611])
]
private noncomputable def gaps_3 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (431,944699809613534742479407517169271744220998804672126842607837828343,347,356,[514733,11719,6653,10169,780601,0,5519,1921919,0,0,7793,4195621,0,50789,6610991,0,21491,0,0,50951419,20563,0,41231,0,144737149,63313,6854297,7127,0,0,1347337,46181,0,5237,5008193,6791,0,34060531,0,638063,15541,0,0,0,42013,1667051,50875313,0,51133,0,0,18199,0,94903,246643,23761867,383657,0,57615689,2898683,72229873,9109577,0,0,31247,10083979,21419,91453,10459,4101733,0,2181071,87589,2325007,0,2206937,33941,249811,0,0,58090339,1983689,53451191,0,913039,12043,0,103813,0,24551,306964949,5827,7187,0,8059,266821,0,108778357,0,10627,0,1698449,0,6301,0,1678151,12511,7937,81163,0,24113,102763,0,8207569,0,46752163,14195539,11833,68477,8069,16651,87257,48029671,106739,0,0,128654363,24419,6473659,173137,0,397597,0,0,6431461,456007,34303,74780089,1143371,0,0,0,40860973,5323,30259,402133,0,0,332191,0,0,18743,13587281,0,189653,0,0,22937,7253,6689,15101,0,26699,1259047,4101689,228331,33331,13687,25391,69677,0,20458699,0,25411,59391109,55897,0,7523,110807,0,0,256219,20407,0,10007,0,6496559,24213557,0,60793,0,0,0,25168333,599629,0,0,1348637,30449,34242961]),
  (432,11043464997379825777616765979141877014972598668235196453354673409,361,371,[12101,0,116964091,30140909,0,0,164716207,1810271,0,5483977,0,10194389,474779,83383,3090233,55518473,149717,10434763,4269899,0,0,10072949,28921,0,11414297,58453,0,0,0,358447,8447,195353,0,0,346079,0,3668971,59233,0,187123,86959,0,2931307,177283,24543499,5889739,0,0,0,0,0,0,10530367,43261,20173,0,0,0,1413521,36523,0,0,5471,0,7213,9433,19753,62047,0,0,0,0,1467229,0,0,23205961,391268257,48809,1901131,5521981,0,0,9227,0,99654383,44558029,0,214913,16097,0,9661,27737,3116609,5261,0,20447423,221197,0,0,16787,15739,2200987,23743,181927,24091,4450657,11273,0,31859,0,6598679,326663,0,3947479,0,0,34207057,38639053,89867,33911,0,0,128117921,348209,62653,0,5569,0,45350281,0,62617,0,14741,131779,55631,638669,9232919,0,8011,20431,0,0,0,13577,0,0,0,11489,0,703819,0,1940597,1073113,0,0,0,0,6917,0,827129,0,0,17351,41669,6421,35027033,3896323,0,0,67021,85865321,360817,2069687,543187,19157,0,0,0,66264269,0,0,0,0,0,78121,0,517073,0,1741469,42697,17851,705977807,225943,23399,6563,541799,0,2643671,0,8461,148693,0,33331,0,0,0,14939,13712449,0,5393,20231,1348231,0,0,0,0,0,0,9859,1647361,21529,30211,0,298013,0,9787,0]),
  (433,3403027475196040667791056598194962619696828629616082843151312648089,380,382,[1756319,30502943,0,0,0,0,175979,140831,15959,983789,381541,134207,0,8101,9661,0,83813,0,0,17317,30821803,5821,101533,0,125753,238691,0,150488621,8597,12641,0,112361,19207,128467,31481,236129,0,711499,23539,0,91997,556037,15816869,0,241589,12635509,11027,105211,159403,3549307,26479,50047,2488219,3269753,0,411409,0,56239,0,1235363,3108961,0,9293,21727,19891,7121,0,23173,0,11607199,8713,5632597,11819429,276869,12637,0,55579,9809893,27733,0,317351,167677,51521,7689667,456727,44367149,212923,2741989,30707,82891,0,0,32792567,0,155895353,661939,2181922277,517670911,99349,0,20294543,585587,0,19309,6133,0,25219,0,1448039,0,579757,0,0,215753,26573,2890189,0,547909,0,0,149213,0,7487,0,68285507,9923,21787,301489,8293,0,100907,52567,6299,27773,83025619,29077,0,5200493,61297,0,5651,0,359069,79841,0,0,5006611,0,0,0,0,66072341,0,12947471,0,5179,0,0,7932577,544771,0,0,0,5399,0,0,127607,41539,189017,70717,93287,0,0,29538599,8431,457817,16073,0,29517277,10631,10867,5087227,21821,0,26416279,829187,165667,0,0,621227,0,8839,25793,31741,0,0,0,1672849,183697,7759,5209,0,0,0,3267029,10163,435191,0,16977901,0,50363,44909,930859,5760877,0,0,2329513,0,0,0,19081,0,0,0,0,42299]),
  (434,2163419281750260933028514624993141713507939100037953176974363034619,387,390,[9887,0,5171,1522459,0,683843,0,0,41879,0,10883,0,47147,3388439,0,26966351,62017,8951,104803,765503,0,6807571,0,8234773,11442097,82003,0,2187851,44797,0,0,524453,0,0,0,45737,0,7541,9330091,41809,14303,569729,884171,555941,8369,746596441,0,0,0,42357389,68903,6659,65719,0,0,24979,0,118051697,176159,41290441,0,0,1527133,18143,0,6833,0,8423,0,95783,0,0,1141909,102983,0,0,8671633,8269,58814207,9491,31817,45833,0,13249,83311733,16235039,0,0,0,3660011,25558051,5689,413228287,0,0,0,84499,12343,117721,0,11171,94447,90939521,0,1186049,22109,266353,8831,12637,4665721,343153,3052619,0,0,0,7577,2749499,0,0,23357,0,0,0,0,0,0,5419,30727,0,0,96059,2035493,0,0,1302313,28044347,0,0,2110153,93086789,42083,3212029,11272397,266921,0,0,0,21513587,740989,59453,60027491,0,0,0,11699749,0,0,70849,0,0,6389,9857,0,5564347,11383,8867,0,485603,0,479421179,7853,10559,8273,0,43783,0,6632467,0,0,189316009,707723,7391093,57397,0,0,64553,644311379,84947,1187107,71719,0,0,15199,877411,0,0,8443,8689,409657,611453,0,809239,0,301759,0,16196651,0,20759]),
  (435,1341779206901145490697358296829047848249726629513282240507323,398,403,[288359,0,21587,0,5861,3009203,12119,16214507,0,0,12841,0,211639,1133623,0,21683,0,0,36377563,18593,0,66509,1749493,32896691,41177,0,1645967,0,18379,79461751,0,0,0,27437,0,0,0,432287,0,6203,23173,0,0,0,0,6763,1010291,1560997,471617,811188383,108821,294803,145391,0,74034403,317257,694409,6703,0,0,9209,21149,0,290119,0,0,0,0,48259,0,0,43481,22307,10477,5413,0,207511,0,22090459,15091,9941,1461797,0,18973,0,11243,20551,6229,2298953,12071,0,134755723,251527,184577,0,14047079,0,0,367883,926671,430303,0,0,53173,21655759,24113,0,5791,9377297,0,1569479,611603,241061,18127,5003,0,6333907,171251,65543,0,5717,6317,0,0,0,5641,0,31003361,20443,0,0,532307,233231,368737,49807,12601,0,82633,0,38039,0,16607,6202367,4287809,0,168127,93427,0,27230491,0,67842371,0,5923,38855521,0,318403,9473,5683,22717081,108907,0,33317,0,6406447,5897,28151,17959,6947,239137,84629,0,0,19489,15737,601543,5197,34913383,0,0,0,0,20083199,4240421,7483913,76785887,0,36626441,0,41647,0,99223,17891,0,665279,6551,46161893,0,11311,135029,0,164837,2356691,110813,578131,57139,0,220709,8861,8713,4215599,7753,10589,0,0,0,1506697,174457,0,0,46831,0]),
  (436,15869811343693571870087383692924873950052861790006991597165846161,410,419,[10067,37021,0,5227,192529,2318867,14759,0,903311,18041,0,9976003,12641,100469,16043537,374347,0,130523,0,9811,6823,17033,0,0,928559,422567,0,0,0,0,0,1256393,0,18211,72940129,0,0,8069,35281,7547,0,0,20261,17657,0,34481339,0,341773,580711,5476421,0,0,281609,0,64679,6553,25411,0,382643,3106153,12105133,24733,0,314189,11743,0,40073381,7019,7013,0,77366573,0,24659,11437,47623,0,0,680387,16693,0,40637,293459,18553,847663,0,0,36902233,11689,0,0,0,2813509,0,4495919,88497379,0,0,0,6917,0,69341,0,0,131321,1394777,28429,7517,0,0,34129,32491,0,20879,29129,5623,19609,46027,5417,8053,0,10223,46171,276091,0,0,323581,171251,0,0,18353,23952667,308801,0,62137,8387,929749,55477193,15607,0,0,0,170363,94207559,0,0,49999,0,0,347167,0,7177879,9594989,221159,335089,0,28057,0,4189553,0,18493,3042257,225167,366703,3952337,156257,1246697,0,0,0,0,0,7043,875929,10667,38447351,14923,92413,0,0,783121,1788767,2665057,843113,174821,14321,0,1419533,6009397,0,5471,18911,884251,6899,0,2822207,83371627,178247,0,76157,0,11461183,0,1149007,0,5231,0,66107,1044139,5557,0,11717,0,0,0,0,11258759,90931,0,8513,215133539,0,0,0,8344927,22691,201937,0,653207,9613,0,267803]),
  (437,13532226673484196301196896958038393451415297847491947284471395560129,426,433,[0,2810011,70877,79939,6803,13691,0,105953,118453,0,32173,0,25219,0,38873,68138387,6203,15791,2108669,0,5481431,0,0,0,1550327,33791,6823,0,66373,695269,0,0,141829,0,0,0,9989729,61651,12141011,6833,6143,110477,11971,0,8821,13163,29443,660973,13159,0,5719661,21821071,90529,64679,24533,6318149,0,0,33381977,11161,55379497,3995447,0,0,20485121,9613,0,415729,0,0,0,5779,48623,0,258803,145679,0,0,163061,967763,0,84269923,240371,15289,15647,0,12413,4084037,14519,184369,83495983,0,0,6722239,254993,9391,66701,12841,735169,0,11149,1500353,0,10691,56737,189743,0,568669,9677,51481,52711,1592243,6521,7054199,33241309,5851,0,0,6781,0,0,0,19421,0,0,276821,0,277429,5333,13999,29747891,0,37307,0,0,10243,1549205321,2000767,113021,0,0,0,129313,6217,1526561,13003,0,106798759,21683,7650199,0,0,0,49139,35837,0,1226593,0,0,89283049,53783341,0,59614531,89017,0,451177,52006067,0,60351409,5449,7949,0,0,147031,0,41981,22861,0,48731,0,0,0,0,8157553,22044599,0,37223,8863,0,0,3232247,53270587,0,0,5021,0,1107619,2459657,59971,62327,30631,5462783,0,593977,47339,175013,0,6491,39499,11251,0,35027,0,60901,0,7043,5419,251261,1364009,1515391,6778183,0,0,0,6869039,3927109,0,523669,51343,30649,0,7573,0,320741,0,0,31727,16487,15660181,1447153,0,18749]),
  (438,4799179572108120370963359438894501045773968995499761989061238475191,438,449,[5897,9931,61519,3960029,54631949,36833,34457,8972863,0,36437893,33941,15277,16673,9043,5987,327673,3081391,16315477,0,7109,0,289847,8452931,3019361,5193203,19427,15401,53121217,16573,0,50683,1277041,7993,1205753,0,0,0,0,0,0,23531,0,457307,0,29147,0,5458457,242973103,30082883,14060537,0,57224389,0,520609,0,553062997,216877,0,103703,1025749,0,27917,2552406833,0,445091,3197893,0,5839,0,0,26849,5521,0,6073,338773,0,6373,15193,165551,0,0,41324053,24677,0,42181,4182083,799999,68993,0,0,12831407,1557443,624851,61657,24492067,5081,70921,47903,142319,200867,66239,0,0,142007,205289011,16057,610667,0,0,0,0,93948209,96097,0,0,50023,52258519,5569,0,7043,0,22481,142601,0,40693,0,0,0,5711,0,33349,75174167,19181,35049013,0,22567,8123,851153,234089,15101,35521,218149,22182431,0,595339,348917,34897,585273721,478711,0,0,3702571,1197389,32999,0,0,30188399,0,0,5879,209147,0,43457,0,0,0,12011,2120297,53623,0,95191,26653819,4944169,101429,0,819101,6277,0,0,0,51749,0,53820149,22501,24169,3266831,0,0,0,0,3932813,160663,663161,12589,57426137,54251,390743,0,0,0,109849,0,0,0,20951003,8747,0,13259,0,19481041,171473,135820793,23371,9551,0,5522611,610457,0,0,0,0,144889,365327,0,0,62804249,9824123,0,353921,0,0,0,206758943,5011,47543,74296363,547639,2524429,6299749,0,5431,80747,60340297,15727,336103,136841,12841]),
  (439,13563610311186800616923512818580759048725779065251361078736521784119,453,459,[0,16333,0,0,0,11953,0,0,12163,0,196303,94057,415253,0,2572613,0,0,1268119,0,10450841,38566097,864407,6563,728173,524969,0,0,30593,615887,0,0,0,56533,480017,18894377,6299,112771,0,67433,328633,1536023,51971,33827,28319,818353,148763,310463,32029,498881,0,0,2553337,0,110909,499027,0,68672959,39294509,0,0,0,6353,22717,88591,8731,0,0,1110943,26029,0,24029,12911,0,0,4819271,0,0,727733,29824853,0,0,1113373,6553,5441,144800477,0,0,14791279,41953,59009,120047,13997,0,16319,0,448421,0,11831,0,0,190159,0,14159,1805579,372353,41183,0,65699,30059,0,19471,0,10691,83023,0,1401203,0,710503,111091,54647,48313,0,66763,122817857,0,0,123394829,177719557,482051,0,1477757,3134707,0,0,63289393,58207,0,0,0,3795521,0,0,0,516437,23899,0,0,92333,254207,30203,0,8171,0,0,0,1453267,0,2623529,0,61673,27011,35993179,705437,1432351,0,1456099,104789,0,0,0,0,65929,39139,70549,45259,0,271539119,49363,55100569,8963,0,19541,14006429,580639,9356591,0,28867613,4151683,20327,1974493,8287,3020833,15727,13553,0,20650601,0,517411,6529087,294169,120763039,573119,0,22531,18961843,0,1001237,52486363,1478663,0,0,0,17939,688089923,19087,0,75941]),
  (440,13578959391206647044738099055418025427768182505216544830311771394757,463,471,[11831,38148401,46703297,101681,399731,0,19751,0,4490989,8089,60727,83591,0,4833641,26699,203809,19313023,11734727,0,0,0,8369,39780893,0,27017,7841,0,19213,75353,0,29279011,6696091,30271,432661,246343,5443,250867,405799,125737,1888279,0,291300467,0,0,12853,15649,112397,85616819,0,0,24190739,2349776909,0,10069,19687,133277,2528077,154043,29819,8263,3626563,145601,0,4899599,0,0,468067,128620033,5861,14957,73847,0,29389,0,103577,190717,11279,0,0,5003,0,0,2880223,0,0,0,5059,0,0,6421,0,0,2390737,0,21969533,221957,348247,73197923,30481483,9137,73681,134269,18257,11519,15666529,0,907481,0,12911,0,38971,18979,0,0,144511,18719,12049,0,217201,90971,0,5279,0,5477,414259,29231,6588119,0,90847,0,0,0,79901,294821,22381,10159,8066771,0,38237,0,96959,252979,62983,13309,0,0,19073,28123,55691,119929,5047423,8359541,1850767,5051,45557,0,11311,258691,0,22791823,63574183,30493,3110227,5261,71011,17759669,10163,6563,120619,14009,0,111953,0,910099,28411679,0,24709,0,0,8607427,0,9811,11367817,0,294053,597660473,0,0,455977,0,0,0,0,8431,9227,0,0,41941,67957,119217151,4065331,0,0,16520653,7027,0,9199,0,0,70237,17839,5807])
]
private noncomputable def gaps_4 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (441,13495591563825410862205665424532676527639572838453437164521514089623,479,487,[0,0,52561,0,0,692269,117041,0,62039,42923,23833,0,0,28097,695663,0,0,10559,2327579,0,0,8039,37019,576469,5279,0,0,1614913,1261363,74219,0,11557907,0,0,0,6863117,157279021,299239,0,5914393,0,53597,0,50773,0,12109,0,917317,0,8779,21313,432833,4562627,449153,0,0,0,103291,417863,0,0,0,11489,8647,0,32299,37628879,47743,0,27689,0,89521567,0,0,0,5147,2346137,0,6709,10369,18439,158233,22189,8115407,102251,23669,16388023,0,6961,90969121,38791,0,5407,0,210316607,18403663,0,484439,98519,28513,199967,17189,46829,0,1345129,12251,1855523,0,324161,0,0,0,47807,430753,37917241,0,199373,0,923849,0,140603,9173,0,6679,0,220021,10141,214771,0,27337,0,321799,0,0,0,0,0,21143,624787,26099,31873,7561,209621,63073,2026721,0,0,440333,6091,0,32213,151699531,0,0,7121,15319,0,0,1145359,20921,34123,11617,465133,2185697,0,772001,54230213,47737,0,0,0,0,53697317,229553201,21994487,29538347,14831,0,0,439307359,23206637,0,0,0,0,1079809,36857,28478699,0,11473247,0,9029,14449,323251,0,60331,0,9677,0,119447,0,0,0,0,0,0,280183,734443,294947,273797,0,788569,194819,248753,6701,1128731,0,1773949,137147,0,0,0,5547001,21493,0,32256173,368042579,0,8689,0,660119,0,0,176200933,0,0,87973,87361553,1293419,36743983,0,5683]),
  (442,314941772220377834395936022700331759813112051223216192182287,489,492,[5531,12410759,2184053,0,75323,0,0,0,6337,0,0,0,171091,12413,0,32189,5848781,0,0,0,372224981,21649,0,7937981,924139,5869,390503,0,44178721,0,0,0,17190119,0,440527,71785729,17911,84521,0,5693,0,1385777,40773433,9091,0,24373,6287,0,7782979,81971,191783,0,28762193,0,0,0,61441,7583,351289,95629,699113,0,0,9629,0,0,0,0,0,37549,1584721,8325773,362629,665287697,50273,0,4025911,0,0,7177,142979,0,512506051,165219347,0,10425487,9157,9109,0,48639359,23567,7920433,6737,0,26565043,2971459,3140317,6917,5807,0,0,236070553,178301,635777,0,384941,137922779,1442299,123824839,631531,0,7907,0,233308729,17852111,24781,270461,0,0,152713577,0,0,0,398357,6841,3489287,16955641,0,15889,0,0,5197,0,34549,41149,6473,5791081,0,15091,246151,0,0,245957897,7487,1630253,290393,0,261389,14591,21803,212419,0,14557,0,5347,23977,7331,0,0,51851287,198349,0,0,7517,13074749,0,162359,0,62047,0,0,0,0,75437,0,10382809,33119,144695839,21149,431659,50929,0,2157721,0,0,0,209549,6708413,1286707,27393461,13033,0,76561,1966793,28591,90197,20707,27617,41338691,253511977,0,0,0,0,22504483,6263,5009,5838409,0,0,0,10007,4203217,4357513,1633447,0,0,243167,12347,9281,51767,0]),
  (443,126870423174640547299226877040953714454452813728224240915260911,499,507,[0,0,250169,262153,75289,81707,0,0,578430371,0,15497,144379,3157061,14741,79907,67074853,49254391,22160311,0,2898809,0,27031,0,2644799,6779,9833,0,4313899,31059943,0,0,0,712289,721843,21347,0,8747,17299,3760171,0,5717,979471,28661,11801,38011,3992531,45251303,0,233417,0,10091,0,0,438611,25247,0,0,0,0,65581,0,8629,447019,0,13709,33547,0,1376509,9787,0,5641,0,0,0,0,0,22811,0,459397,0,0,5113,0,51607,5939,0,105918929,236143,0,144731,0,1882921,161921,0,1268753,850027,139273,1664053,5477,6160423,40461167,431369,242479,240197,0,0,15817,952151,0,15233,23893,31957,53623,15638629,18439,8083633,0,66198709,36269,723467,0,0,0,217069,0,6781,0,316430011,3881597,5743,0,6793,0,0,0,20492477,0,3734293,0,127125709,776719,12161,468253,101483,1326691,0,15307,0,0,6871,2470781,10095949,32069,2060101,0,7559,0,466303,0,0,485777,35839,0,16451,905581,12041,6985841,0,66173,15187,0,6625349,0,8117,0,0,0,6373,0,0,73747489,0,2118527,16619,42641,0,483443,40949,5647,12491,899687,0,19403,6361,9944317,0,180541,0,12953,6277,0,5581,0,71437,4341853,0,6577,3517889,44701,69379,60923,0,0,0,0,6841,0,0,88657,15667]),
  (444,544301567602066809184760312188393012134807128063788905665854763,512,514,[0,0,5052391,18713,934067,21252347,487827611,0,0,0,60889,5477,0,8332409,35257,0,470791,43189,0,34171,0,0,4290109,5861,122393,3166781,0,9489631,0,0,6763,58121711,24734299,5323,567489941,0,61987,96706933,0,0,0,0,0,1585007,10589,1241813,0,0,0,0,1134113,0,0,30241,60383,5419,965851,0,0,0,57382427,70951,2043191,8461,51347,8419,17117,0,637570333,11971,28591753,31907,217411,0,0,895210907,52171607,1628507,0,370471,0,175891,0,11941,0,38639,58789883,0,0,31307,141073,0,44519,0,11696117,530303,0,17747,0,82217,0,0,0,381323,33590633,0,7069,0,0,8387,0,6379,0,0,27059,0,47317,0,350061787,0,0,9450941,0,15261647,0,0,7331,45077,0,3174793,6991,0,0,699437,18307,10044277,30677,7841,0,0,88241,0,18205063,0,21347,5527,5099,21517,0,353389,11549,0,379913,37657,82602911,233683,359129,39887,247787011,112869313,663997,0,5237,0,7499,7451,0,854771,41039,113028413,0,0,12011,7753,57089359,1300307,0,293861,0,0,14011,383441899,11243,0,0,0,11632501,761863,13427461,0,0,74551,14033,0,6911,0,0,0,884087,771227,13241,0,0,0,0,6761,39719,7127,8623,0,0,0,7433,13887737,5059,0,0,38119,353819,17157317,24407,0,338929447,15331,12028573,0,21737,14759,5407,0,12474101,2836759,0,330103,0,672967,0,25693,0,0,77743,0,3853081,3346457,309541,7948513,67339501,219959,533959,105953,0,0,0,378733,126716041,10593071,29147,29021,22853,6036559,0,0,17921,115883,3804553,0,0,0,0,0]),
  (445,13480975112109370482106144177387879808484153734669864460368192050327,522,529,[171923,129937,472993,0,0,0,468137,0,875851,0,17257,1690019,12985803371693,97501,41942191,58043,397237,120587,187793,0,10433,187877,0,890609609,21313,0,80491,152533,0,15461,103913,0,0,53367757,0,20887,0,25453,9901,0,0,18567217,39709,12413,0,52529,53099201,6072151,77267,76289,50849,9629,1583749,3436933,0,0,0,20641,232079,0,0,0,10163,0,844847,24439,1288531,0,605933,0,140333,284641949,0,27043,60293641,3482627,569659,0,0,0,0,166723,11517487,30677657,0,0,0,0,0,6220829,12097,0,54443,5981,0,25184759,209071,30649481,10151,13397,0,249037,15497,283377443,0,0,0,0,0,672443,7583,32561,15749299,0,13381,0,3305299,308219,122449,0,95203,448013,0,32051,0,30223,0,0,14107,645409,0,0,0,1163081,42409,70957,38458787,16529,0,9547,38148281,0,0,439081,27107,0,32783,0,772393,20129,0,50087,13877,10313,184133,3181681,0,6361,11071057,7907,0,29601697,176666249,184458511,338659,0,13537,0,0,0,311817827,1535153,0,8011,834523,5801,204489079,0,0,0,5381,5779,30803,5147,49891,0,0,5353259,59497,0,2012839,690119,11071,0,7883,0,192251,20731,0,0,44406041,85049,0,159079,28483991,0,30611927,0,155353447,585953,731363,0,66486061,0,10987,193057,37571,2579989,0,90281,7991891,0,209311,0,43717,361561,38653,0,6869,13177,0,1405247,0,28199407,0,0,1213666241,5237,8231,16492843,658391,5413,22171]),
  (446,546924747099367421174675641645299249847377099605138905520622279173663,533,541,[32029,3490171,105557,724747,0,229459,0,76316431,0,6197,0,0,13711,0,60611,9787,0,16223,6379,781619,89423219,0,0,0,22963,0,0,14419,0,0,2790421,32717,236219,17706569,178169,141301,0,14061029,2348429,0,0,267569,21101,112927,0,0,0,3173263,0,7309,0,0,5923,0,0,110419,5669,359767,0,235099,0,136403,11701,0,171892507,0,145757,0,5693,0,8737,0,855131,42223,8999,0,115873,0,313207,222679,3021419,360163,0,37447,469657,13658287,163991,0,34963,11161,0,472369,43891,6366917,54601,192859,57163,0,84067,0,63029,21649,0,0,0,11447,0,10608161,160434041,34297,0,1255147,62533,533887,9781,0,0,14011,1945309,6389,0,2309029,11069,80897,4540919,0,27659941,0,212843,15727,0,51787,0,4246987,18133,83243,0,0,472907,11384291,0,5623,49661441,0,2561857,21683,6217,0,11719,0,7883,896661823,70061,0,22853,39694357,25153,899179,160217,0,10891,27589927,3294913,27281,0,0,0,34259,21221,0,6133,0,0,122048911,135799,666727,0,0,40379663,19763,30221537,4717351,0,0,35437,97571,0,65213,142159,20631577,202613,0,0,7923857,0,12553,0,0,484607,30727,0,0,0,265711,80287,9697,12413,192791,68748829,5037229,0,236143,0,0,0,0,0,11039173,433859,0,0,0,1102201,148913,6608993,39229,244033,6991,8423,19697,0,0,0]),
  (447,13513504835466456086994849576840153927749454571281113293312335017089,550,559,[7497181,0,0,141767,1916543,0,10253,26927,2387201,9011531,64577,0,920783,5839,21526117,0,16035142223,9091,323767,27481,130531,270799,0,1097189,0,96719683,0,10769053,47903,8235049,17491,46507,0,49433,2256959,0,0,0,0,116027,26693,52103,0,0,15137,0,0,1328167,7307,21193,20021,549247,0,32363,59387,0,8147,133669,0,929416237,0,43943441,681940219,0,0,15161,294887,65802791,0,0,106871,78989,0,676279,417437,0,0,14173,5791,0,0,3284737,79650647,8089931,7591,0,65539,2647429,52163,68813,0,0,6051587,1163329,0,805687,4280257,0,0,20341,31751,0,0,0,32203,0,0,0,14057,977149,0,9221,0,0,6043,0,56779,0,349603,7727,0,524313887,8863973,2518231,0,0,0,2904989,0,8443,1039667,24055237,16033,5869,0,10831,0,0,0,0,411589,0,20509,0,0,233423,53946173,1661851,0,0,128749,0,0,0,0,31741,26307023,22619,0,0,0,0,5323,0,11471,0,0,502261,0,60167,0,102627479,828701,47339,0,23555533,68743,0,0,84391,27956777,3135317,0,0,0,0,0,788971,30829,5170577,0,220807,1287973,22200443,0,7867,5849,0,13099,0,0,3063253,42457,0,0,0,6217,122777,0,0,21559,0,0,0,0,35449,89563,49993,25589,0,216255373,20331721,0,0,0,0,0,0]),
  (448,14359687028616908069669992123165319837763348605103733084895813998423,564,568,[0,9343,55998827,10883,0,31531,32797,30141721,550519,67528079,0,0,61261,22717,1267451,17737,66883,0,5557,0,96221,0,7753,0,26699,110717017,662951,669920597,0,6423407,0,0,3037297,39841,51307,0,17837,16460123,0,0,3853589,33547,5347,3877571,386153,64937,9689,412627,0,61345589,531637,2334187,17373427,15509551,1329733,42438113,0,0,98047,0,4919729,526117,19301,0,10610399,1223633,507193,0,0,0,12007,821971,60737,0,2184641,0,0,0,0,19697,101749,6221,0,20183,23857,7547,60091,16607,5881,12073,655111,5333,2651707,81373,0,20051,66107,13537,9911087,0,0,0,0,0,34919,12011,0,53819,0,0,27408163,6271,5209,229257863,0,0,13553,0,963880447,1699879,411613,31177,0,0,25411,0,13416619,0,5717,0,25717,228197,6197,24861511,0,16529,33923,0,0,249133,0,8147,30643,45779,18740713,0,0,0,558469,0,73153649,36073,0,4502759,44687,0,13219,5087,6073,148147,0,18397,0,5730931,0,13381,0,0,10242073,36493,0,60899,42953,17996093,44819,1814693,109199,4767019,15277,146933,0,201037,0,0,0,270343,0,8826073,62081,77239,86579,14823647,0,19759,3789287,0,0,0,10753,53089,6667127,0,0,0,76537,5396009,51184139,0,0,0,8226719,8167,0,0,105733,0,34511,0,0]),
  (449,14535851835981303734964782396021578931877339779086031030041905615143,571,580,[9677,0,177761,0,89501,0,101207,0,0,0,0,0,0,0,0,0,31723,0,2193353,0,220889,110459,0,6323,122833,0,1254667,52369,15569,4541347,572659,0,625397,102761,85669,0,40420529,0,923551,656321,23719,560771,0,0,0,77351,0,36137,0,2304343,110821157,0,451663,7517,0,6691,75079,0,19219,1137427,8363,591841,7577,182641,13841,9689,235091,42817661,9547,1689763,1114273,0,1509632911,0,82914497,25903,57529,24251,20639,58310047,67807,284159,19234583,0,0,280597,57679,31727,0,0,6571,9421,17164249,1820303,0,0,0,39067621,106591,0,0,0,179981,2713635091,0,0,251087,10531,20047,9511,53173,1211599,0,5113,90239,33091,0,0,0,186023,0,92791,21318659,5807,367547,82827649,0,177961807,5281,6551,36075353,7867,0,89449,9338279,34603,16854437,10044893,1360631,7643,179947,5046703,412949,7039,0,153521,5407,14831,89194717,0,24415973,174091,760649,0,0,0,0,61968241,35747,13879,102559,0,40099,113933,8083367,3954007,0,0,193943,13763,54898511,0,594499,2515153,0,17093,5519,227363,63938761,0,0,0,7109,0,25303,67801,0,34141,0,137443,6977,63761,467641,7333,0,0,48677,1412053,0,53171,0,51479,32588239,0,0,0,0,99923,92699,0,2511811,0,0,16845733,33092947,63782897,55711,0,0,6257]),
  (450,94621282958754749482093933564922229253402929465738695980446456073,589,598,[9677,2938987,0,6709,0,0,6841,0,96979,0,27407,33521623,0,0,11467,1663009,17327,0,0,174631,25153,0,0,62869,0,62819,0,130183,13327,0,0,0,0,0,0,33091,0,1040563,0,103813,122152343,15132701,56876749,5011,124183,333533,5813,633797,0,10552343,12637,182561,2254067,8171,129443,5981,2563849,0,2495869,0,2558287,32341,14753,0,0,8387339,6307507,216553,0,0,0,0,10698613,26759,0,407565881,9439,0,4163671,117657511,209639,11939,0,0,199811,0,73859,90173,8940541,0,939487,0,0,0,0,340583,1151593,0,0,130699,77023,1021087,2350559,0,21690883,0,42293,0,348253,13870333,0,0,0,49261181,6073,483221,0,13451,443873,0,5857,0,0,0,0,0,0,0,13997,0,11274007,198073,12211,11827,19603,0,0,0,0,13644937,532028309,6079,122099,0,665761,0,0,32933,0,121271,46179403,0,11807,95514271,0,10666141,40973,363491,0,0,201137609,1822187,1883971,0,247281131,138641,0,9403,57677089,0,67651,1072919,87383,0,17499059,18749,0,20047,44119,0,0,0,131213,246011,10151,224361419,0,1395487,77942869,0,2355347,0,139609,646189,0,45533,15994273,512927,5167399,39248663,7760273,0,0,6473,0,0,207517,41333,0])
]
private noncomputable def gaps_5 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (451,4019396940595783108621670339545567265965407565828701520476170423521,602,611,[0,0,6563,1185647,71693,0,0,0,5741,0,0,0,25833373,0,15101,22013,18043,5669,0,0,130279,0,0,0,41467,5827,9304487,0,11123621,0,0,40557739,25596541,2843689,13099,1052813,8951,0,0,0,37441,0,0,0,2158097,13103,7108487,0,0,18679,0,1292729,20331419,71341,38013401,6853937,14029,472907,0,0,43442801,0,117124691,0,0,12670597,0,0,856649,8012941,0,111031,0,5449,32009,575249,5171,3936509,19751,5091467,8017,26783,0,12118037,22003,0,0,7963,235811,178261,0,10369,24821,0,13241,0,0,0,37087,0,0,17927179,13901,0,1482821,76817759,0,260959,13331,1694327,11699,0,26739781,61652849,0,165349,8941,0,45833,0,5521,0,168293,0,0,15259,3370001,15629,44017,49037,5909021,70022417,0,19991,0,0,0,18917,0,92597047,0,0,10736917,149899,20921377,181003,0,970573,10909,0,24659,28250357,2418907,0,0,0,0,2740141,8059,0,14766337,43933,0,14657527,13397,0,0,9104983,86677,0,0,27808751,65123,0,10226077,0,173839,903017,591659,1273421,0,14657,19841,7949,14745727,0,24049,28993399,0,83983583,0,0,0,0,0,0,8650141,0,6744229,461871281,0,95267,14243,0,0,0,9271061,172321,0,71807,1416199,55787,0,89202143,234925277,18401,0,0,8231,0,145987,288733,0,8737,6353,0,0,22277,0,51803,0,0,0,0,19477,34057,83897497,0,2970677,17383,6719,1153001]),
  (452,13938127407244318879622778415814650227933286941078365769681929798441,621,626,[15088273,227581,10111,0,23984353,212660533,12821,0,0,2421073,12941,207433,0,0,70271,293087,0,8429,12967,56479,0,2000423,55127,165079,0,0,0,0,348839,6577,58199,6991,28597,0,31333,0,24571,0,12689,864631711,0,1351697,143711,0,27011,54421,0,1200869,0,0,525927001,5639,32350117,0,0,0,0,0,0,0,29531,0,172321,0,5437,0,8537,0,23981,6301,0,9439,239711,0,2824807,0,42139,8101,0,28463,18379421,5927,34019,8753,180137,41387,23506201,1890103,0,0,0,143257,6653,0,9858731,79181,77267,0,165316043,0,7520417,16229,7253,0,61519,0,23189,0,65340229,26267,698371,0,31177,331213,0,0,0,7883,0,0,1118113,14251,335633,5387,54889223,8513,0,137341,0,0,0,0,9209,0,7951,0,98500111,3551057,0,0,5627681,833884319,317839,0,16699,96907,0,188891,177433,22409,0,5531,12043,0,8289869971,3627079,0,0,23333,37379,6689,8681,213943,0,0,0,2668277,8543413,0,11678129,5154911,6226427,2595683,0,174091,8627,0,3797077,149341,1937833,0,14250751,916300641761,10389293,0,35149181,0,0,42193,27751,55639,472939,115981,122207,0,0,0,0,0,0,899123,0,23773,0,141677,0,0,6912463,940477,6113,11827,0,0,533879,120749,14423,0,114493,26879,44525233,6151,2007617,0,0,10903,10709,0,1643773,0,0,248621,0,0,7213,147151,10911697,14869,140687059,0,0,18077,8443,0,0,0,32191,0,0,12739,30449,893657,0,8689,25727389,2275633]),
  (453,145907457800173130075205968270955880874929023930208939470385242295649,632,638,[12154781,56311,12227,0,16087,1221221,29251,0,0,0,0,150413,321847,3484561,2178653,5717,9377,0,0,0,0,820753,29243,148531,555361,1945369,17383,5297,2287507,0,6947,7489,27103,82903,11981,0,10067,0,0,0,5527,0,0,0,0,1596871,11170589,0,0,15647,0,0,11660599,38723,0,0,29017,5923,0,0,10987,8677,5623,0,57962951,13630117,0,51437,0,11251,0,137577677,72101,38653,10939,43890571,0,1439077,0,1161137,567493,18731,0,28769557,0,2057569,6043,197286763,354173497,0,832771,21536261,0,36899,19942709,103289,0,0,25679,0,47843,14281,0,109756099,37663,9733,0,28771,3176177,53089,0,0,633649,398318359,222601,0,4341563,1692871,3870631,99411841,6361,0,0,0,185831,8515769,0,53003,60169,19256851,5987,332881,284777,314555671,24958169,0,0,405086527,10343,14455141,0,0,0,13835599,7481,317743,0,62011,486091,30427,1699939,0,0,0,5737,116298797,17989,0,20149,15331601,12433,79087,0,8237,0,84673,1260881,0,0,177647,33349,0,0,0,0,233293,28181,13711,66701,0,222389,6577,0,0,657506237,34721,46447,0,0,27329,794749,0,245653,0,0,0,1222187,67153,0,0,54163,0,0,203977,606666821,783197,9397,1429097,64109,0,5903,10799,5351,27827,0,9803,0,16033,0,0,0,14653,2039057,0,6024371,0,59557,0,420271,7377443,72783353,15101,9032731,0,0,820991,263491,0,0,14173,0,0,0,2899037,156437,36109,2745031,300049103,2241409]),
  (454,14039877892754923115808563229334499642135949959058966662187589651009,644,647,[24371,0,156733,338473,29131,0,2385863,0,10687,0,2654149,21647173,0,156217,10213579,0,35731,0,8669,0,21683,14391593,0,34841,43159,51973,4834861,943589,26276647,0,0,0,7841347,72139,250703,431707,78714287,0,53523377,54767,1183471,50849,0,0,9661,69735761,100548347,1518061,477577,0,1438939,0,8101,27107,0,125310617,28603,0,405917,158342791,6337,25621,1222913,14827,38711,2512217,0,50459,0,0,12157,0,0,22585007,453641,10399,0,0,34129,0,581683,8011,39873481,0,13326217,0,0,505051,38351,514177,0,2896963,20333,0,21227,11307817,0,20463463,0,7187,2673449,854509531,64783,108499,0,0,19274369,0,5968609,208687,12721,8389,133813,10528169,44706341,180097,33347,20177,234749,38011,2420687,0,186247,0,0,0,30091,1002713,55439,0,0,517211,36210571,22741,6249346711,35227,265451,0,2581613,0,8863,0,0,0,186301,294023,5791,33997,32689781,5417,354877,510827,20231,9676903,17401,214849,226427,4830011,0,21247,0,3064967,9283,0,0,268439,9377,0,811627,40471,124529,26767343,10050191,25033,334897,0,1177201,9829,40577,8597,0,9431,0,5949127,5869,0,0,434081,126257,0,0,16691,0,0,0,1279937,417181,0,29671,0,0,3920561,93187,15737,0,0,10444601,1806869,13151,0,0,56053,0,101999,7937,93407,1417639,6673,0,0,275389,7237,5044891,194507,133109,466441,160290217,6287,46889,18313,137359,19961]),
  (455,361055702259070962605000920438113332358706163581920034478401190882260619,652,657,[138053,0,0,0,183527,0,0,0,19541,26297,173651,0,10657,0,0,672937,0,27197,6359,0,9059,0,2773957327,0,6977,21419,0,0,5347,0,1416577,0,0,239531,12251,0,5734607,45863,6277,5717,88339,42467,82307,134894833,18911,0,339589,0,161339,0,0,10799,0,0,8423,0,0,8129183,0,519611,0,16619,2212183,9721,6389,90971,0,0,1516589,8951,0,68713,3791063,0,0,448859,18493,0,215563,77011537,166619,0,19157,23509,61463333,0,13601407,0,0,0,0,12619,0,343303,9803,27397,0,32381,9157,0,0,0,227533,384827,12613,0,8867,18077,22734667,0,0,34123,17991247,310729,23017,249973,21841,441461,0,0,21247,8807,0,0,22157,47977,0,65843,0,0,60799477,299539,0,97687,0,7621,0,0,53651467,0,3075053,0,0,248051,36151,12037,6857,0,186743903,0,0,10009,0,0,13751,120689,0,2028183617,0,5741,7669,13241,0,8663509,7307,12971521,104913997,132113,21929,5848859,0,9929,0,0,8317,1039007,0,0,0,7417,0,0,944123,971783,5531,3125831,58067,286129,0,0,0,96457,21911,5413,0,0,35171,0,0,26267,0,574969,36137,0,59887,0,0,6510019,9587,0,214913,26691073,0,376949,10343,0,17287913,0,17027,10993,14833271,0,10331,0,0,0]),
  (456,61396340136386201523382841554307324467058708752117838575719149773,664,669,[111229,0,11038793,202339,69463,0,27456313,0,0,10331,0,24062677,39839,78709927,0,5119,0,25793,112097,0,91303,17203,0,0,6793,0,0,11533843,10159,0,414941573,140237,0,248723,201973,6827333,9156793,3230141,0,78891209,87083,7816009,4821563,5881,0,412397,90439,148403669,0,0,32537,0,0,11087,0,0,0,0,24847,0,81400003,0,5404917109,14197,37171,0,0,481433,0,6961,0,3976633,0,118717,0,0,329677,0,0,0,172681,7951,7687,1581623,0,87917,0,170393,5197,147097,0,1918687,10337,0,7559,87179,0,125687,0,0,2773123,6287,138469,176797,0,0,2320859,62423,0,250267,10663,0,0,0,284153,19543,20221921,5861,261089,0,497551,10391,7829,0,61757,37062919,129063401,5209,0,0,498367,0,11903,13890839,34141,379007,927671,134857,0,5939,608941,0,694039,0,72251,0,4305863,0,15269,13709,11119,6959,0,0,0,12601,112921,0,0,19237,185567,0,0,2449691,25589,11306573,94366117,0,199501,329951,209977,0,0,59617,183047,69248519,37139,104701,0,69709,0,138113,0,0,0,131613331,1469197,27874603,98434051,0,0,972683,0,0,0,8681,214817,7451,224303,291691,7363921,316663,0,0,0,5693,39110329,0,7243,2637931,10009,47014951,9413,0,15418079,0,1900253,227147,12354049,6271,6967,46889,4474849,47652097,0,3290687,0,0,457117,110337853,5501,5651,46447,0,0,385267]),
  (457,14522769749739894051422419989442240241800772743513041122863657249621,672,679,[45263,146891,12157,47716813,0,17203,0,0,0,0,384821,5393,48731,115303,0,0,177811,0,4739213,0,0,0,6269,0,12379,13127,159017,0,1461809,0,0,3555053,15331,0,64523964323183,0,26083,184291,20389,187513,0,15427,18119,5281,122741,1739687,389507,220421,87509,19763,12589,0,0,0,8750347,136813,0,545397431,16657,1984069,0,14431,5581,7207,0,0,344177,5113,49980041,1886657,217859,7478831,0,1125259,18583,241069,0,19964863,19975363,1240363,0,0,0,570677,0,24103,236153,0,4735733,15269,6449,0,10289,0,35141,10466297,23339,0,55411,6421,0,5821,0,0,44711,427969,159283841,0,5308829,0,16667347,178469,0,0,0,10331,0,0,7129,795589,0,0,53861,0,0,0,42934747,0,0,49391,525157,0,0,7817,6271,8677,133835671,40009,5197,9649,0,227859767,144539,11311,0,357703,0,10303,431617,0,515651,21859,0,0,41681,2568817,0,25073,0,68099,44647,0,47501,0,0,0,62696041,322013,414077,1218221,0,245269,5479,21817,0,68699,31511,50329,101741,0,79039,1801747,0,0,715823,350429,495983,0,17393,69532241,9973,40529,0,0,6299,57493,0,33181,114206023,0,0,5527,56891,381114751,22915261,0,6170123,0,0,71023,5981,28319281,33619,25463,0,2375837,1548306121,852569,0,31387,60779,7062571,0,0,32029,14537,0,0,0,12829,0,30113,9413,0,1490059,0,0]),
  (458,13568681534475263074999851039988972867449809219127059306347477839407,686,692,[0,0,21868081,0,55457,10874021,0,0,0,0,8117,0,436523,5179,26520887,0,0,0,0,0,3904031,5783,0,865847,0,0,8693,439723,14797,10139,0,13109,0,0,33964363,603956503,3124013,10463,3551173,0,2780873,21977,0,0,0,52747,1602551,101771,16673,40213,8819,0,0,7043,0,50599,590657,0,8386193,15052039,213383,0,48869,248597,13873,0,0,0,106349,0,0,0,0,0,617983,11261,30661,1235177,134047,9887,0,25183,6296599,1177243,2640497,39847,6133,17903,2271257,5903,0,0,0,0,15629,0,0,0,44533,0,117571,12829,8321983,0,106627,34897,333029,33851,58411,0,29207,10118123,0,3082697,0,8779,0,8171,0,5009,10657,0,7899719,6899,7952869,46648523,116663,10459,37772039,0,20162911,891889,0,23057,128993,14251,18709949,6551,89399,0,13997,0,0,5110741,0,0,0,0,77684683,1411061,360949,0,7177,0,7423343,40609,0,0,92399,18287,0,330329,0,931597,0,10457,0,246923,23327,18169,0,13151,218585369,33049,0,5233,0,1260473,6703,13417,0,0,19386823,49212599,0,14851,0,8093,0,38993,0,1828667,1270051,30851,102011333,99469,13219,0,64621,0,12689,8623,56893,886999,93913,12979,0,33487,0,0,0,9293,234167,46061,192341,5521,0,0,7219,0,0,0,7229,131497,22291,0,0,25847,83260601,14831459,0,19813897,9463,0,29243,0,6451,0,6016789,0,0,0]),
  (459,5188700554412862439086016370156310226051654902946954195951085193503,699,705,[0,0,0,114143,121553,0,0,1020853,142553,0,0,0,1830047,596803,0,0,118873,1961759,5003,58549,1076417,0,9161,0,0,102643,0,53832403,0,21773,15749,532307,0,165217861,1547597,0,6994411,0,0,9521653,61471,0,200591,0,26431,61141,0,39844003,1297201,97499,11243,0,0,0,0,0,0,0,36551,284369,48325591,408341,0,43717,0,352853,41843,0,39616453,37799,19771783,0,122555963,689321,88423,240173,0,0,0,9086983,22073,125101,21839689,5051,0,0,0,0,0,50849,0,0,0,0,10433,5077957,0,1101211,0,70336991,12279359,46047143,0,28619,0,23563,5927,0,529813,63809,0,0,8431,96337,31100917,2245861,445103,1022701,1392277,8467,11025853,7691,0,0,251437,106801,0,87011,594299,101299663,20551,459427,5501,0,0,414871,0,0,296071,0,75193,22769,0,0,0,24884641,47129,0,0,1069199,2969597,2196767,16481,0,30977,0,0,0,182473,1127227,0,0,0,0,8783,10847453,291547,13619579,8383787,1026413,1133971,69061,6451,0,11149,0,15091,0,0,0,0,337973,0,15233,2586769,22777,365201,1960943,0,57298187,0,570329,5783,6067,244115093,0,0,24197,9181,185737,0,15913,28429,7260427,26981,0,0,1033537,0,6143,81677,0,0,0,0,172853,0,19333,0,1053571,190783,6299,0,0,21997,0,0,34118767,516701,0,0,0,0,120443567,0]),
  (460,14999947535528548427799622304441566195084068114701088779106350453572914577,711,719,[226649,277657,10259,115133,6607,0,17317,0,0,0,0,26261,40361,0,0,0,120503,359719,13159,129127,0,305113,329947,22841479,645751,16729,9283,141179,63079,12379,2561963,5639,65948527,1060453,48903403,18959,6143,16223,0,212461,0,648341,658841,188389,0,0,4397077,9433,266971,0,2576081,158583749,490921759,194867,6379,399691219,23087,8340623,1333981111,26539,3011011,0,17483,934537,24919,50321,11059,0,6241511,1719059,92693,0,51791833,6263,11299,13417,170641,117643,128431,43793,16703,295411,787357,52067,13877,7591,0,5981,0,19403,4953527,28966194031,0,5273,26833,0,8609,0,141636827,14917901,28398899,0,190284709,0,23957,121283,17989,189433,161201,605329,18168901,55001,9462029,4408073,0,0,10331,0,0,224239217,0,0,922601,6373,14561,279523,38917,0,0,41249099,115067209,115429,3691223,6073,26947,767513,204641,12389693,411641,0,23369,887479,0,3722171,0,0,0,7127,0,2608303,6091,0,19259,0,0,38090123,1423181,281423,0,0,1628131,23539,0,0,595806557,4422071,219053,437890729,519269,26717,0,69239,2253341,1754849,230233,12427369,0,0,46720763,388169,19249913,160711,24746147,603793,0,0,0,251791,182828593,59951,0,5741,8263,7258169,0,0,0,1366483,46820269,117319,73719551,719239,43117,9811,0,28123,840277,1198297,0,10859,344017,0,0,0,0,0,0,11597,0,21587089,0,0,12239,0,201504229,15139,983239,866969,13619869])
]
private noncomputable def gaps_6 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (461,149580262852577885095664462904881094570648171356859078475059918178511,723,731,[0,0,79039,0,146117,6791,1090249,56993,460969,143573,0,11191573,62761,16787,43777,0,0,17393,10393991,52211461,0,1215499,0,0,93083,12043,87629,0,0,1395209,0,7477,0,0,16067,112331,120077,0,0,0,6822043,15727,132533,38404621,0,16921,0,17439119,39293,7307,16061,52196167,9413,198997481,12253,63467,122971,876677,129197,645091,14009,7079,0,102924253,1230869,0,20071,1461283,11358469,29389,0,0,0,0,7031333,207029,17569,6737,0,0,513839,15843833,13723,2297137,54220753,0,5791,0,46051,0,0,0,444529,4898797,0,42169,6503473,248441,6841,331451,96757,6269,0,427993,0,0,104879377,4028177,0,15823,41143,58741,0,11490161,315551,0,2402663,0,91079,1549617437,9654263,21787,0,2725181,1342571,156109,0,0,14153,0,0,0,2817539,129263,51059,66431,15083,7577,163811,24925223,0,0,0,11311,25745537,48221,19583,0,32611,45293,0,265117,11243,28163,0,14713,0,3243221,0,46183,7877,527063,32994173,5471,0,1046459,36529,0,0,10947437,1193989,0,0,18851473,50341,0,0,0,3833153,32693,0,10529,0,0,1553191,347003,0,0,606131,0,2545013,82883,16249,0,24871771,9239,453119,30431,970561,122777,353797,0,879493,9887,76123,10181,0,0,0,1455253,31945237,0,21851,8689,0,0,382229,0,0,0,0,0,0,0,9539,0,24697,0,0,71809,39883,59929,0,0,110169407,2917799,116177,18583,29587,0,865003]),
  (462,2137322214932350147987912946472390934038164298481282309346721708667,739,745,[183761,0,6343,1174049,0,13841,10531,20947,174329,1199999,0,52555201,859751,22901,0,869779,81901,106357,81360473,482767,530293,0,6521,0,0,0,11423,0,0,0,50857,24421,0,0,0,941723,38153,0,102650819,0,0,34843,0,18311,11213,0,0,0,0,253447,0,15733,0,3392443,49344833,4859651,23003593,7318973,0,0,0,0,2985253,27271,0,1627763,16253,6053809,321751,0,16182937,17509,137537,0,11981,10301,10771,449797,57809,0,0,11597,0,10867,45546307,7507,0,0,0,91708087,13873,134639,24791531,0,353673571,55837,0,0,31873,0,0,17623,0,0,28463,0,819607,0,10499,39840599,0,0,5419,0,0,5179,0,0,35117,612847,0,1387601,284831,77137,0,0,0,8513,8641,0,19319,11528879,0,5441,38603,8227229,0,9281,75997,544007,0,174989,0,69808097,401381,5903,317076913,0,0,0,23677,30225043,0,15287,0,5051,0,0,212669,19423,11789,211557037,8627,0,0,0,0,166984619,0,8699,10093,0,75731,17971,21838643,24103,0,29873,0,8431,629449,5581,0,142057,0,123931,0,0,1159517,0,175303,281170433,0,94677533,20047,568231,0,0,21601,96211,878593,0,47809,14627,0,154663963,0,35797,0,16693,24061,0,109793,23603849,17239,236287,0,0,6257,0,144983,464291,92041,0,357892751,5003,0,802573,1614191,248291,358903,0,947377,867253,1239619,0,0,741061,0,106081219,255469,0,17909,0,0,0,0,4068839,721621,835139,240047,0]),
  (463,13975702423427971221362662816136716955415054623565319959333488890747,754,760,[0,5009,8147,2724031,0,4528177,0,55243,1436387,205427,7121,5407,7703,103843,414697,0,0,36383,280207,2410613,30703,0,832679,0,0,0,106921,6173,0,17957,0,13183,5449,0,0,8114021,0,0,0,6826933,11701,5081,16927,13313,15401,0,0,5659001,13687,18587,0,108421,0,5054173,0,7669,0,0,15620443,7537,0,186527381,113453,12785327,5993761,13399,11664967,200729777,8233811,3966863,0,53681,0,0,452453,74177,0,14779123,0,12671,0,14759,55719997,0,0,0,0,14241481,12196001,10061,3274811,0,0,23689,92357,11351,393863,4899841,5584297,0,654491,78229,182387,11117,74903,9995659,0,7549,205151,5437,17327,15383,0,0,16361,0,2595283,257219,0,116579,0,0,24223,6450413,63059197,136511,11174411,0,123953,13121,0,0,2993527,0,0,399059,29021,0,77137,0,0,0,0,0,57107,155294311,0,12891761,0,32633,246119,11549,7229,0,0,14410687,0,0,9283,0,205463,23387017,0,86905993,0,425291,861797,6217,81943,568541,0,13163,0,0,106649,0,0,16411,67477,13457,6976127,200779,0,35531,696497,112397,261009407,24623,194543,8447977,0,1175969,9011,25073,9756211,98867,258697,37567,3812381,2628359,300017,0,0,0,0,0,0,59399,0,0,0,12379,26152393,1150243,114814559,10223,0,585853,0,0,0,0,0,29789,0,0,0,22859,0,254109721,0,528509,6199,817337,100537,0,0,588521,265459,19843,0,0,216779]),
  (464,355002647518725319535759512023807222520481671886016922264318079184719,766,776,[0,76099,1547437,31319,0,52813,988501,789977,0,67607,95702029,12503,0,0,10691,0,157523,200639,6863,0,4991407,28057,43787,0,4800113,0,21174301,0,0,70289,0,0,0,0,23099381,136303,0,18047,0,325187,17567299,146539,0,85847,58901,317003,59107,0,0,108929,0,0,80831119,5309,276817,134857,1001353,22699,83137,148273693,8669,1568449,6520747,0,339943,8067209,0,31585159,32917,315449,1822837,197539,0,8117,0,11311,0,87185867,0,0,12053227,85190227,17041,107201,6389,27673,25771,0,10009,32843,0,1089863,7053229,110335781,0,0,0,7177,195413,66889,28447,0,95618629,6842701,13469,0,6733,0,0,21937,0,60521,86689,342527,8699,0,84731,240421,0,0,40829,303267533,111533,9697,80071,24469,12983,63277,10627,11941,71453,120563,314542237,8821,25741,0,128813,0,0,44543,5581,270269,1394993,48157,513731,0,0,8334929,0,0,1776623,113759,8089,23719,0,111317,2155463,0,589189,6163,19788193,2247829589,14563,14321,0,11974003,377467991,343237,25391,0,102251,1812137,5827,20458267,5813,6786049,0,0,13219,48525311,0,508610393,5407,0,1410571,5087,720019,32377,105563,22643,84692833,0,3638771,21149,5527,0,98011,0,10247,10303,33623,7369,0,17021,12641,181607,147779,242509,3372781,24998137,0,0,79687,126473,800483,1906969,0,5059,0,27798787,5741,0,187787,1217477,702017,5326159,7823,12853,30577,497093,510031097,0,8147,0,13109,16699,21481,71983]),
  (465,14207812916802314100311188791914202414332731350189966874818873412963,785,798,[0,0,11423,2645647,0,0,6659,0,64853,0,0,0,14479,0,31319,0,237233,32507,0,0,0,0,0,0,111779,22637,5145263,0,0,98867,3281063,0,0,22367,0,0,5381,0,0,197677,545843,157351,1423073,0,13757,0,0,0,0,114299,3623401,0,0,6661,0,56629,2403689,0,0,0,0,8389,6197,8887,81494137,10920311,41051,158141,54413,1136483,10061,7687,15749,0,14207,142061,0,45523,18677129,123731,46857959,0,0,0,620813,0,43403,0,5479,405241,1448789,0,16763,0,102273607,30971,0,0,6545053,0,0,0,0,0,0,13381,1164343,49537,15289,0,10163,18859,8180593,23081,0,0,2561959,72924239,117427,0,788387,95731,0,409081,0,0,0,6584087,0,416491,5323,35809,0,0,47977,211693,0,42051697,0,0,11329,30557,20233,0,7426963,0,49481,9413,290903021,100403131,9613,99079,0,0,0,0,42683,0,241148197,1994687,0,56267,0,0,9311,35801,0,435577,6434669,708131,0,0,0,1700651,7283,28607,215681,0,191677,348191,0,77191,8929,6062807,8537,53783,113093,28843,8097343,31031353,0,15375839,0,0,0,0,71711,8165813,16921309,15739,230089,0,0,1394251,241903,0,14591,453991,0,7121,5861,0,3603857,4501319,5851,0,0,10831,349477,0,8501,7156631,24061,383171,0,35447,0,2640881,0,6959,43907203,0,41623151,11681]),
  (466,810131175361612581430950413927461634081691126232091801216388104044896623383,803,806,[3256727,134550179,0,152267,7057,0,7489,101499019,2998403,5471,0,0,0,7470389,12002369,0,34549,6619,8669,0,15295711,0,6959,27017,299059,0,0,11069,6143,0,384277,8467,0,67028617,77611,495343,0,0,0,0,0,0,163819,103230013,0,3779921,0,0,499099,0,17033,0,0,0,0,10607,2104273,0,0,0,146849,5720471,393637,0,106026211,32251,0,325256851,649421,15227,19841,0,172243,110152997,0,0,35591,0,40531,0,1694177,0,0,2100559,249703,0,8887,0,0,54983,0,9733,0,0,37897,0,0,17299,144779,0,0,79319,288109,52757,0,44302151,10753,75367,474797731,0,0,28179643,31883,305351,0,682009,0,0,32143,30324529,5279,57793,1275737,135211,169691,537661,7219,23539,2474827,14644579,116347919,0,0,57859,0,143827,0,5087,34403,0,3186569,31663,5309,1308583,35801,0,0,0,8117,12511,0,0,7193,0,202879,249037,0,0,708473,105490789,0,0,138181,0,5039,0,211801,8924089,29473,0,22459139,7537,0,117133,0,5503,0,0,139697,869069,0,0,6113,218149,29947,0,13295083,0,0,254899,476603,8028557,37409,34429,61091,7283,1218583,0,328961,0,256436491,311609,31265761,0,0,0,305861,10253,6317,0,0,1529189,0,48903319,10513,0]),
  (467,71071944550913308098964243199960733275097114606728817672369903155387,816,821,[13205131,0,0,0,0,0,191717,53633,22751,511061,965851,0,16481,0,356497093,5879,0,1312471483,7170019,14503,1959401,0,41039,10789,14447,0,0,0,408923,102043,1077233,0,4281413,113921,7643,0,732923,0,6089,0,75773,0,0,0,624299183,0,39229,42643,0,0,4419293,84314777,8467,15581,19541,46757,0,0,270371,6521,3742121,12253,0,802759,227603,545143,18269,5881,105379,0,0,13475251,66587,42773,1802653,0,8059,0,16633,0,2088721,23417,5231,0,69722969,5023,5503,0,5477,26879,0,163483,91159,0,1671209,120277,38543,0,0,0,14479,21319,0,0,46691,14737571,15767,1484947,749167,1377191,5623,0,0,13537,0,24738011,1006762809823,1746697,5683,0,0,0,5428747,425977,25087,237361,0,64680277,76733,0,14929,0,11355689,1740121,13051547,3262891,31337,374047,0,40471,6564967,1749467,99109,0,102181,146108243,6209521,0,0,196039,0,108587099,6947,100747,0,198833,0,0,41227,27509,94720189,35363,2121131,7331,16834451,2346559,0,5857,184879,7603,0,9967,13397,0,0,0,0,27581,62131,172993,0,0,1287761,68111,0,1137233,32575313,16253,0,0,0,45161,72689,0,18149,24469,51776437,0,7335943,13928989,13343303,29097073,0,12569,72367,28111,70186843,0,6659,0,78367703,0,18427,27011,0,0,5689247,231079,0,284587,19308217,0,0,29983,81967,129263]),
  (468,373072544036832637217945649056911808442315553941828997025383779528953,832,838,[0,97387,262967371,7332811,5107,48817,0,0,0,0,8117,41047,11903,1961249,56099,0,18534991,185567,467773,81919,0,0,0,0,210403,0,6211,0,9896717,0,7043,4591997,3881987,50387,9601,0,10753,0,306701,0,0,33889,46103,17077,0,1975021,118423,0,1402061,10009,479327,0,282991,9391,0,381377,13729,625591,49308541,21551743,0,11133271,53819,0,16979,0,11779,21017,0,0,0,0,670363,0,458039,0,99469,34351,0,0,1465081,2605439,0,8539,0,785143,88714319,0,0,10344547,0,0,0,52237,20627,181361,95093,11159,0,0,27091817,0,46032823,0,1950517,0,263609,0,1070231,5011,0,63029,0,240571,0,37991,815933,0,77801,72719,5087,0,0,258211,46624433,7559,439511,0,156727,60383,0,0,9803,9377,0,53910481,40597,44237771,269389,130119443,0,41077,0,0,77480903,0,30661,0,29207,188311,0,16487,127087867,0,5593043,640121,30971,56681,1145323,8831033,0,19309,18374947,0,22639,951659,0,0,10937,0,0,874799,10037,166643,7879,407489,14639,8329,10867,108190391,0,417649,87049,7927,736679,0,1048507,0,0,460907,367613,0,0,47189,0,94321,44587,341701,0,30839,0,0,0,0,446085089,0,2190479,0,0,0,29738437,274939363,26449,6569,3530587,15991,0,96859649,36343,0,7591,0,72421,0,6221,0,0,63649,7529,51817,0,0,0,167381,120181,0,0,226340383,19793,16518083,93941,56993,58439,0,5114357,205297,0,0,0,6911,16493221,0]),
  (469,286672161030726040391840290780781810801302056594749097904181436814663,843,847,[0,0,3612019,1851407,232558891,910787,4009781,0,0,4418009,0,4142939,125897,0,0,20477,0,111121,215689,477823,737129,165961,68567,0,0,1760881,24229,85382747,46133,0,5483,0,535229,0,86857,238423,0,0,5701,95071,0,0,0,66487177,14347,27791,50383,71339,25799,680861,195436691,135571,6269,14947,86837,0,914429,0,140741,0,0,101863,4376802097,573863,571037,103929083,171697,0,127819,0,77479,12757,0,67924739,729271,33454831,331027,15263,0,0,0,22133,0,28463,15773,723739,0,0,294431,0,0,0,0,0,105253,14197,0,22051,31847,4232651,19463,200467,0,21673,0,0,2088217,0,15527,0,0,21433,8737,0,0,787357,853543,382442497,0,69151,0,248749,0,9414857,6983,0,1510273,24709,0,78301,5557,11439101,40609,1292383,42281,0,0,73477,0,19891,52888169,13367,0,6367,0,0,526829,298819,11746249,11149,8142319,13477,0,44843,0,0,6529,1865411,6257,9883,94399,1989571,18649109,0,9561983,9643,0,2596969,90073,0,6791,23071,44887,67943,0,0,10839869,61051,10264147,11467,7398887,9013,66179,0,307817,9539,5179,31729,0,0,1882367,1930373,0,1603799,0,13669,1479713,0,58391,0,0,0,0,357563,15042047,25759,2010431,43867,27767,120947,39359,4631629,60623,0,42451,0,32707,18082217,0,33923,563813,226753,195229,2386757,0,84967,0,54343447,647659,0,0,0,74507,633401,0,0,10115333,16107577,18691,21187,73724309,0,0,0,7603,0,7523,0,46457,0,38830991,0,0,46319029,0,68372243]),
  (470,422864985677951934809516529883317875571820484311131499679024333809751,853,856,[10402243,0,0,0,0,0,0,624329,0,12289,0,0,57107,26227,6737347,37799,0,0,135647,0,0,0,0,0,24859,0,0,86753,67103,13693,1011001,0,4038767,4123633,13993073,0,0,6301,58057,0,2408201,0,12241,0,0,10912907,11617453,1324667,0,7963,0,5323,430343,429389,340868041,147859,2212123,477797,18251,188459,240463337,8009,9629,0,0,33251293,2815993,0,0,0,0,0,2089751,0,0,0,56543,265417,140167,26713,1131883,34843,0,983581,9151,5119,0,0,14891,0,34319,0,10631,87751,26981,0,0,1250839,0,0,0,278705953,43271,38949277,2157361,30911,0,20353,18433,35163119,46812499,0,16057,2430749,52882091,2860789,0,17657,497741,8377,0,56611,0,0,0,0,265163,1255993,589601,0,7481,0,584001137,175919,935197,32987,8827367,11777,20479,125029,36791,0,0,0,0,16747469,1464917,7993,491591,8084383,55511,19302629,21661,0,151631,18047,6007,178581017,32563,391823,0,0,116041,0,0,0,0,25741,296363,0,0,3077927,2576699,0,0,6659,1615067,0,5822917,0,8209,0,33311,153623,0,208283,0,113444087,8861,0,5923,18587,5881,0,0,0,1187413,0,100447,91183,0,16229,0,11251,64300697,0,0,122344753,350963,866123,15307,961399,7949,4888739,0,952297,63841,78427,0,69491881,0,7557833,0,687213623,7790719,48131,0,214189,84691,12425053,0,0,19927,253103,5443,2486567,0,0,867151,3594197,16189,0,6961,0,0,0,0,7243,0,0,0,0,1466657])
]
private noncomputable def gaps_7 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (471,13675420147166364511137674737904015873154503864242432818235587749791,869,874,[0,1706317,18413,5195923,75431,27791,1867609,34511303,10856861,6199,24902281,48571,574859,0,0,0,11176073,10211,7481,0,0,0,0,0,134921,24637957,790051,15643,3406181,0,7757,0,0,6251263,52583,8387,44149727,4632337,7877,0,0,0,48163,0,164599,0,3921413,0,161627,0,10251649,61519,102149,9300451,0,0,0,10243,1423663,424496047,90833,0,47938757,813209,7499,14731,17053,0,0,0,0,1745561,746671,65633,0,19759,0,5839,5431,1019353,0,5791,0,578701,213149,0,17737,0,13136447,2504581,7784747,456571,0,18481,5581,36587,1792579,8669,0,0,0,48271,18059,7741,43291,0,0,2506253,11140021,0,2830097,5471,0,47407,10091,10178741,132169,25087,0,0,883193,0,0,107279,0,9150347,55381,0,7927,6558649,41674889,16139,0,0,0,158003,0,50377,36187,1505369,12809,0,121412209,72551,0,0,0,218381,0,104113,7175561,6473,0,0,0,0,0,0,114769,573197,0,0,0,20941703,930653,70647107,0,0,6221,261329,0,0,0,0,0,38281,6067,59942299,0,58937,0,0,874009,337097,0,41949463,18899,1407041,59921,24091,0,6835363,6791,0,0,742720597,76519,1769023,0,16493,0,4397483,2621947,43056229,0,0,111134671,428563,0,0,0,24121,0,32401,4683527,1389643,0,36013,0,32496689,397723,7213,175691,9521,16794109,8597,3876617,86077,5153,0,0,31153,294859,0,821641,0,15272657,0,0,8191,216757,0,477317,219332129,0,5208407,9769,0,22567,6247,0,0,30109,0,0,0]),
  (472,6410940248928079365103672905660947336017811181375662095602543141459991873,881,886,[132450739,0,673193,36803699,0,0,29297,0,140587,2456749,50077,269543,0,29244289,0,5081,0,104047,0,14479,74707,20521,0,0,49367,0,6761,10567,0,6203,0,1189403,6208087,106427,6031472957,0,0,30113,261637,0,573317,184859,0,0,0,0,0,0,134327,175649,171023,769691173,5491777,0,9559427,0,5615479,386609,33647,1033987,5483,99241,87917,59273,1155239,0,0,0,11003,49279,7361423,0,0,0,1139321,5025791,0,0,322213,46649,18593,0,783569,0,0,79589,1764089,10163,15358159,36137,48486439,62740787,719597,0,25391,14633,1491649762919,12497,0,0,0,96672581,0,19687,54581,0,0,0,0,42719,0,5303,0,10499,2225269,12301,92475811,0,4928537,0,31177,0,0,0,1213657,23627,0,0,17449,690293,176521,34469,0,0,19889,0,31337,6113,0,0,0,0,11251,277829,0,1398659,169220969,398171,0,12030323,905011,0,0,0,642557,0,0,51593,5021,0,12377,0,349313,0,0,0,9643,0,0,0,123065113,334247,0,0,0,38459,0,0,77761,103333,0,30337511,0,0,17683,0,0,5395387,47454863,8807,0,32573,0,10847,14153,56767,75883,17351,507371,713497,48582059,5281,12742043,7451,0,10445207,2032109,7333,0,22013,172147,29191,0,16339,1521563,13127,66587,0,0,0,10501,302483,0,0,27947761,115849,1832819,7013,7069,49261,95063,257591,1286107,0,0,40730149,0,15319,0,1689931,0,1050449,15509749,14329811,9721,1884593,0,204859,178567,19961,20177,22679]),
  (473,1435521021142817215424969144704158989510653687518801370249092865378250687,890,898,[0,0,0,458786231,0,164371,183917,27299,0,25358057,0,0,1125991,0,0,1335239,373231,74509,0,5843,607769,0,0,13518851,3285197,0,0,48304799,0,1288823,0,226483,0,2551421,0,9601,106386307,7740221,0,20639,0,0,42979,22035677,6547,0,1608661,0,0,107377,150001,43037,0,0,0,6163,0,4002017,0,0,39901,27361441,39581,16349,11299,78539,2058677,0,0,562417,0,0,56827,0,1167157,141870383,0,1842619,0,0,39789661,0,0,319351,0,11273,0,0,0,61057,203873,0,26107,13768747,0,651839,238729,21450959,0,0,0,0,0,11467,104498839,106703413,0,61673,0,0,0,19727,0,0,343333,151813,1637684767,0,5051,79427807,326171,0,21863,66617,47857,5056559,0,0,135977,1498417,0,25321,1826047,5501,0,314909027,1556837,22741,0,0,0,5107,0,20183,298384679,22343,462887,22514227,0,0,43261,252420211,0,42533,31183,7316857,0,0,0,0,79039,35963,1570927,0,0,53611,0,411707,0,47743,206909,0,2204149,1248211,32251,8997007,120519013,4518023,0,0,28961,0,0,0,267961,212411,0,583397,7639,0,563551,412073,0,10771,24337,0,0,272299,0,40898863,0,0,12126467,9769,0,17191,0,0,0,13587037,1437251,13001,15373,467629,6977171,201821,9151349,1314563,71867,91499,0,10937,1854653,6719,0,168089,18056543,3869683,0,0,11686711,180181,578827,0,0,12892381,83689,20507,0]),
  (474,90687837725130833233177813508797758337792683169486195097003899510391,902,910,[0,15241,0,10343,0,34763,5483,19949,0,63809,0,5176943,16462709,10457,0,2366831,10433,10331,1253741,0,633178709,68344637,0,9524633,0,0,0,12601,1982069,1460171,6653,22259,122453,6959,0,38431,665051,0,253633,0,23029,0,151651,51733711,25171,0,0,178187,2283301,0,0,7309,597269,2498819,32322761,872057,2270173,129449,91969,42773,20270641,0,0,12882011,0,8017,12689,719063,468439,0,5647,0,0,0,0,1914439,171469,94307,0,337529,0,0,0,38177,48353,5551837,5417,8863,0,2447521,0,0,20549,0,0,31263091,21751,8897513,12101,11092981,7057,0,9127,164663,0,0,0,0,0,105034117,74167,5399,35401,1270337,57529,0,16193,0,74437901,202664471,70655027,0,162563,9173,4130713,0,5791,0,336211,0,1034479,2876509,19801,0,0,0,0,7723,5233,36631783,8969,187573,6086719,275521,240727,8315689,11657,141587,0,0,49783,532601,0,0,0,73471,212411,478518179,31321,3471529,15206497,6103939,0,139591,731737,0,10667,52667,463387,0,108860681,105349241,4608959,24709,31279907,1927879,0,0,380729,9234413,11437,584081,14323,2583499,176201,204151,0,59130839,0,7927,6967,10986049,36626767,140167,37199249,61637,990001657,21067,0,6709,191142163,0,1450711,183949,288527,16276201,0,0,0,82037,128477,9860713,0,113227,3627529,72467,9547,0,0,329533,5279,0,0,0,0,538309,13259,8293,45119,1787033,80347,14057,0,6703,0,8550169,9817,0,0,0,0,12721,151730297,1384087,47123,0,6514259,0,0,0,390527]),
  (475,18393067858631714003885997333569069952248609153433456085099504270961817120163,917,926,[0,918149,0,325747,1184173,40816759,0,48761,0,0,0,46389457,0,34147,121196297,54541,123407,9629,8608091,9293,16451,0,11551,489061,152003,5261,20639,0,517457,0,80060647,0,0,6911,0,0,47237,0,379837,0,87407,477149,0,0,6971,14389,0,0,0,1360159,33427,50128009,0,0,1359661,488207,157007,37410143,0,28517,1778971,0,0,0,46441663,14141233,0,0,254773,0,8296367,0,10823837,46511,0,0,731389,19232641,22501,0,16829,47857,5310293,0,104917,0,397543,5383039,53197,6657773,39847,819317,8581,137941,10733,0,4187597,3141659,0,13756807,119267957,3216221,0,130619,18127,50773,26513,52121,0,50153,0,0,0,50137771,11579,20641,749297,1266751,938027,30481907,8941,23251,0,0,7526297,0,697351,58997,2413111,1825383787,5647,5101,7753,0,0,129061,438521,26501,37517,0,0,332399,57793,0,26561,123259,21841,0,0,53911603,56737,0,9680003,15361,29167,148549,5938841,0,9109,0,2153773,0,0,12923,0,0,9103,0,0,35983,0,30047,696823,0,0,0,41863,0,48889453,5683,18595483,83146339,3766739,42859,0,121749149,14347,38905183,0,0,150203,94321,72760033,0,0,0,255869,7541,63426919,63737,213827,8101,107897,0,0,0,10531,181387,0,158449,0,26251,0,13399,0,33623,6949,386471,0,20177,0,1064681,5417,0,60266653,0,8291,32323,4585943,23099,16139,33317,0,381467,4878529,0,5147,21279253,7388209,20421697,49297,6699269,18380617,0]),
  (476,104924555751546999431067080715083656508093509372801529882076429121419984341,931,939,[2516573,2884811,15731,0,0,19249,6693439,76720603,264829,1235281,7485707,134647831,11131,54694747,6098623,0,25919,38197073,11657,89101,74597,0,43876697,14083039,5683,6247,8573,226843,0,0,0,0,19666091,416491,27077,5441,12364943,112249,116269,0,82021349,28319,0,58687,61223,1537933,0,5009,383029,0,0,71059,0,100537,0,11087,233510161,0,3426229,0,111641,0,91577,76207,159179,53077,12451,0,0,0,13009,44257,23741,0,67567,26267,80167,63311,0,26717,0,68539,0,0,21613,29129,872419,2664353,0,0,0,0,34384061,36389,0,12357571,562973,5163997,0,2075111,185396581,2793013,99859,0,2002159,0,0,0,102107,8761,8747,8837,0,14907329,0,0,0,0,449131,28219,0,14055313,0,0,15960293,150833,9151,0,0,10909,132053011,820657,87743,58828787,2022401,46206481,27827,0,125621,435623,9463,13007,0,0,0,0,22727,0,0,1307479,0,0,6016013,0,13099799,165931,2420423,42491,144349,290719463,6253211,164023033,0,219679,1216109,959131,67338353,0,0,9311,312979,0,0,0,13421,16736051,1343263,0,0,6977,844523,1216177,0,0,0,0,651097,6553,5557,0,0,0,0,147197,7019,215153,9431,482203,0,420968861,0,0,320039,0,5879,0,230221,22513033,0,0,358109,185925853,0,297797,254873111,1823837,708583,41351099,2145289,86690081,187907,0,9689,7315687,4077629,136849,52903,753439,15427,19141,22073,0,57530413,0,271879,5953,557273,6211,11959,0,0,2229263]),
  (477,421622455043972677304805445239541076590461653102853985193700944796193,945,948,[0,3372547,17943769,134149361,0,42349,24379,5407,0,0,30559,0,387077,5419,14795789,0,24117661,24107,20775103,104076961,30671,130055207,6997,0,0,0,12049,0,267774797,0,0,2185987,12829,0,42285029,195611771,0,5167427,4589483,3561133,172171,64747,710693,30203,28729,0,0,0,127643,1002208099,2711629,17231,37309,104761673,6160589,5077,97001,0,70141,0,25033,0,0,74201,0,14033,220361,161507,172801,0,0,11113,107745853,1062599,36677,352867,0,50047,73013,12889,11015933,5737,72533,27541,137537,0,0,0,54647,465119,1149679,6257,13592507,0,0,0,91453,36919,0,0,66336679,0,0,25447,0,11987,32587,1142017,0,116447,12374393,203653,949789,74489,0,60647,0,0,62723,0,19751,43207,21269,44997767,15391,0,1400387,6037,180799,0,444304373,0,241951,17983507,1432091,17497,12203,0,647109637,389819,0,13367,0,0,22947427,110095471,26804831,962653,135893,8371331,11418437,945227,192601,982931,0,6029,111611,9601,10369,0,295751,6133,95507,12641,0,0,72211,12941,0,0,6521,0,678101,7507,119773,0,108131,0,0,0,108869,37021,101411,244401919,1507969423,0,0,0,0,203531,1970677,0,6143,0,0,0,10061,0,0,313273,115237,37493,0,105304757,0,0,13411,2602793,0,642066739,5927017,7134949,0,0,0,0,145637,56963,2217049,12197,0,15913,0,7417,340337,25391,0,2587829,122131,7229,0,16087,8147,4535371,392423,0,0,0,0,0,210407,0,0,0,300413,0,8053,42677,0,0,977209,220009,0,8933,46273,0,12007,0,0]),
  (478,12113243093284462664819097775612276079204890912739580828530003680039,953,960,[161563,81005699,17489,5701,0,19124251,11471,0,20443,0,0,0,0,87917,20477,0,0,0,29191,34231,1543777,96293,0,0,5843,0,163109,1143647,458057,68613329,7699,119591,442713487,42120157,0,0,0,0,43457,270551,0,12899,0,0,0,0,0,0,0,37813,0,0,0,0,170741,0,71237,0,0,0,0,175873,109583,6263,0,0,0,14891,0,131479,191599,0,345803,0,3413639,46055767,11171,0,22741,0,0,13499,106297,0,34483,884369,16525637,8156779,1207903,16445027,0,27886283,0,178223,37139,6030481,0,0,276247,0,6173,0,30271,735359,9293,44633,5333,0,39989,25463,5189,9173,0,43651,30047,188364797,0,0,9029,0,0,0,6983,5657,302971,2308897,427711,113759,201911,5651,16417,0,40093,27281,76423,0,6823,0,10321,0,6011,0,4645231,22720261,100109,133993,41143,6373,9629,8779,0,0,2466491,0,292057,0,542083,0,91367,89959,0,0,53323,0,0,5179,5521,0,4106423,0,273611119,0,1551647,0,52723087,0,1275737,985993,118061,0,70639,0,7793,0,0,0,8171,0,58073,15359,1659407,2342269,48407,0,10133801,4250957,318107,0,388013233,56437,511541,0,0,0,0,0,6120173,1810253,46885739,280561,0,0,0,2808811,0,21424079,0,30109,862399,0,0,152753,1412837,0,9883,5392799,19571,69899,0,0,0,5531,0,0,0,82940281,0]),
  (479,13826152808012716961866890661182304498048222030058582008797328319717,968,973,[17497,11087,160453,7417,0,50227,126127,430709,622481,0,0,966211,0,5443,0,18400489,52321,18859,429217,15210847,0,0,0,95881,15091,0,0,34066247,0,0,0,38250547,0,0,21741553,0,19420913,0,0,43583959,0,0,9419,0,633257,0,0,21401,57259,9319,8609,0,0,3603869,21023,0,35201,58379,309667,0,65053,67181,5101,382621,8999,132667,66635183,0,0,0,342593,9007,47059,92767,8017,12619,25537,0,0,600367,6857,0,18521,0,0,10847,16273,37003,392153,0,869563,5039,76369,13921,0,22369,0,0,742393,26012407,0,0,93949,0,134751803,24979,0,0,0,55949,36107,0,0,0,21317,0,1009747,0,79433,485819,0,167694349,26393,211552967,24378863,0,26267,40897,25601,80897,8467,8144671,6421,336317,0,9704731,0,0,26321,0,0,0,0,15031,46619,955657,3437591,0,160627,0,0,729139,12157,22587283,80282557,0,151673,0,0,5743,107358059,10651,231803939,11447,0,26951,9480703,0,16703,2754907,0,37957,0,0,3382657,0,5783,0,0,41263,0,0,19051,0,0,35065573,74197,0,0,68777,0,25117,3549877,0,7151,984083,11149,39251,0,6829,45427,12973,0,7669,28393,19423471,218081,0,49009,51683,0,0,31177,0,0,22027,6229,0,23561,0,5075897,239431,37307,0,8971,5881,29443,0,0,1638089,3482159,2037493,2046371,0,0,0,0,0,0,0,198259,0,0,17239,0,60167,5167,0,19759,0,795877,134047,613337,11057203,0,422551,0,7541]),
  (480,325883759512748254166949966737578350007372220393975878726494162836471,979,982,[348017,121559,0,0,0,9781,0,16141,0,469705037,315148157,5209,50273,4286351,6733,7963,9601,981913,8599,0,0,0,0,0,64406231,0,8803,0,52315163,2584679,0,0,0,13933,0,2006021,5483,11383,44017,12071,0,0,0,11154191,195581,0,225225733,6912943,11909083,0,7993,0,0,0,118801,133121,2445721,1266929,0,0,0,43207,4801691,5849,16097,22164503,0,0,10671887,0,0,8747,50873,0,6917,0,0,28411,19949,0,2384077,251677,7211,56263,29599,1322579,0,6932603,2280401,33587,7699,0,0,36551,0,27799,0,0,24470813,14783,0,163561,0,38449,5413,0,68699,0,0,908381,0,45821,11551,824477,4908109,53069,2268587,28671733,10631,36809,0,39317,0,209639,0,26813,0,0,15460787,0,7507,909239,17510243,0,0,67098697,64591,0,0,23068127,92051,0,22601419,0,408209,5003,0,6311,0,18733153,1409231,4544143,0,0,0,15733,179324543,0,0,12739,0,23229197,35677,227597,18583,0,9343043,6043,1174549,2989849,5815721,0,109583,17257,5009,0,0,795931,1985407,14652697,122091311,0,12553,0,0,5212937,0,18149,19141,16673,25391,1184129,9923,0,119489,16108583,601791133,0,0,0,2925631,598613,0,0,38516069,1553653,2408431,1023644863,0,6211,0,0,0,91139,5059,7559,0,11783,26041,391159,0,0,0,0,10343,0,29680297,2975339,0,39209,1302737,451330067,20641,162749,218137,0,0,0,0,5923,689581,1068037,56807,0,0,0,0,0,6531709,0,10114207,0,15401,9187])
]
private noncomputable def gaps_8 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (481,13730754957646828032119243408378229664136432833099309256731965454813,991,994,[0,141829,7877,1484114171,3401929,391627,81054773,1328843,0,15473,48449,4181953,0,0,1289677,21863,0,0,12611,6551,126857,648073,0,223361,0,34840313,81409,0,0,0,0,333031,0,55057,0,80599,0,255133,0,881269,7327909,148841921,7681,17469329,0,5867,0,468557,50981111,4823003,13327,13217,7069,75533,0,37813,8093,5647,0,0,118207801,6907,984163451,53663053,0,178819,13249,48121,0,6581,6569,0,0,17341,1777483,1347127,5107,57004301,0,12609643,0,0,86959,14947,19751,0,12263,7031533,1027799,0,11287,917573,24077,0,0,0,136943,0,0,24083,0,0,20663,9829,354587,0,106649,0,3582989,15602453,0,15149,78893,0,766321,2603401,257489,31063,2315123,9539,9343,5114143,2893637,16141,0,5849,0,4580299,275969,11276827,413867,51767,10531093,0,0,0,27901,183301,0,125941,53381,0,11448167,26959,66020993,62946629,4248631,26729,4060249,21961,5147,26057783,130139197,36191,61511,1715569,7057,0,0,47491,0,0,0,0,1430543,0,0,0,308327,0,5437,0,34953223,0,0,7649,0,93683,728537,66890627,72871,51283,6898483,5693,0,0,0,0,2399213,0,1749911,32831,17483,0,104033,0,79841,0,2871613,8887,20959,7499,0,0,15131,0,0,1029247,0,0,0,73165717,0,0,100534349,25189,0,43691,15172039,24107,790651,20939,0,3801857,2738381,33757,0,158551,30431,2826661,14887,0,14343367,0,14779,59467,13687,0,34471,181061,0,165463,0,0,2135723,0,17492687,154667,0,0,4695233,0]),
  (482,305851642813501108735256729664350101549872411600865099460699222832299,999,1001,[91369,5437,0,0,12073,0,5655527,0,0,13451,4806743,1147021,0,23094893,19759,15061,0,0,17838647,9193361,17257,10091,0,14297809,72869,18211,0,25915793,6258727,29605417,18949729,7417,0,7919,34631,0,59797,0,5822239,44249,5273,0,0,6221,58266841,0,2634433,0,430841,0,0,106243,0,835831,422459,687083,0,0,0,379039,71647,0,0,35327,4027889,38237,0,11257,0,0,14461,80681,0,114319,6491,19795873,0,0,9421,62659,0,356167619,0,16223,167802449,9767,6659,16229,0,1486411,0,26881,0,10429,22501,11437,60013,139990289,21803,5960909,0,670849,125101,0,5107,154619,0,20707,0,24593,20995621,166979,0,6474317,3290887,0,2183539,491467687,0,663191,12387007,8455453,102841,0,112577,33587,0,9494777,3191611,1063351,0,751139,0,0,15225239,266821,0,16044811,31153,0,0,23665633,1108633,427849,0,47303021,37857667,6803,0,157523,591827,2010089,0,116797,600169,0,3903271,41263,5843881,522553,3748049,694207,616411,0,31327,0,537773,0,0,282059,0,9091,111816137,557319779,397385299,45863,170711,0,2012743,9377617,0,0,10570643,0,0,10099,6841,0,0,33191,1856147,5801,0,0,21701,89880943,7129,130079,1057393,322013,389773,184489,8849,3141239,15668533,6619,29101,10788857,0,119668651,135727,4274009,6079,2402089,0,12101,9319,0,21143,0,0,0,98213,0,0,0,14118649,0,0,0,0,0,0,11399,116830913,44053,14731,197741,7213,0,0,0,0,8573,0,2336489,0,0,33149,9973,0,479387,11981,75207809,0]),
  (483,66574148137910049023887894340998648680666384771202781329602960282101789,1005,1014,[168281,0,0,0,18229,0,0,6029,2654083,0,198841,0,101161,20809,34361,0,9232763,0,2747021,8501351,0,0,10707197,200990551,0,1159259,78139,0,652081,0,0,10664273,0,0,5483,0,330247,1987231,0,46153,0,11797213,0,0,0,238276747,0,0,6163,2092991,0,1204279,0,7937,10601,10111,0,632629,29825489,567323,0,297083,13009,0,0,358667,42773,373349,0,26557,4486037,1958029,11813,0,8999,36781,11987,17825183,115717339,0,0,0,0,220279,0,0,368633,29669,108041,4869863,0,0,318313,0,19207,11827,363061,0,20983,0,0,319057,10448731,0,0,0,61031,0,0,15958871,0,0,12841,2016923,0,1556189,13963,150299,86069,29833,339613,24281357,8158279,64325609,36629,0,9204677,0,0,0,10206451,12991393,30649,0,1268831242771,0,58288309,0,402943,27355597,0,76023223,0,0,10903,202753,110441,0,0,5683,16447,5591,0,5623,0,5287823,25847,0,4342277,943372763,0,371141,0,0,492967,25439,2955107,6469,75773,13381,0,12796547,0,0,0,26106601,0,21499,36011,0,0,0,15881,24686213,102911381,226263599,0,1617247,3992453,6473,12323237,0,8315327,0,0,4715201,13567,118621,43013,0,0,0,19541623,17331179,0,0,53056499,240371,0,35589427,23159,276869,0,0,0,48179,291559,11026349,0,0,23499811,16921,184577,0,13241,118581457,0,0]),
  (484,291766293875358419401473017584946883942987383373947399685885236921821,1024,1028,[96779,63743,57653,0,0,0,6637,372049,0,13462357,0,5801,0,62743,0,11443,0,0,16185833,769663,26951,15233,8227049,164933233,5645257,5399,0,12841,75209,119120629,2645011,286541,90971,0,0,82903,0,0,12611,0,196303,49607027,0,0,30977,0,0,10770101,0,35461,3027749,0,0,8669,0,15735007,5003,11551,7790273,71909,0,8527,6121,0,8483897,14939,71411,0,10883,3213349,0,0,17704991,41057,43649,12743,17839,6217,0,12899,0,0,112031,123381887,1335563,0,0,0,28069,0,0,1012189,0,25303,11959,1765891,0,38953,2676727,59693,32843,0,51713,56044151,0,0,0,90213451,0,169003,7487,147934301,126411331,11069,0,104593,0,600217,8831,121291,0,597221,0,154333,0,0,0,783721,32057,0,13567,0,370471,1969069,22679,35153,7187,0,126225773,0,4459157,277279,0,0,137993,5179,0,338159,31723,50235347,3010703,0,1204823,0,505237,0,29251333,0,822839,121611691,107441,19463,71347777,0,0,421517,141707,810671,38707,18541,0,6106421,0,161947,0,8677,3133297,0,6949,0,0,5897,7297,8613001,0,0,14831,2544629,15263,78853,1026043,10831,105767,3688667,573031,28201,36313,9349,83983,58003331,56993,48437,68311,12826243,0,0,52153,15349,0,7019291,0,0,0,0,378089,0,7873,111090589,0,0,19559,0,837043,0,15587291,10273,0,6397,216899,38048209,712067,52697,0,5051,125627,26633,0,1946033,3827221,0,0,117101,0,235744727,0,337517,0,0,19937,0,23663,10303,1097237,10259,391967,0,30449,16901,1666421,0,38447,0,6101,5867,762809,0,112241,0,9917483,7591,6571151,0]),
  (485,7039893985178185960571706012802517483186481227367843733345535763235775464601,1036,1039,[0,452549,6353,0,0,0,0,2988144463,289189,76463,0,13619,2668829,19183,42727,13933,12721,48017,0,3335021,0,0,37039,80621,4920647,0,1419317,0,0,52181,0,0,0,0,9551,0,33577,0,3884203,30497,0,0,5664671,0,0,0,64693,2423087,0,7309,0,0,0,394327,88397,85121,0,74288143,17319283,57223,313211,11971,7877,0,0,0,0,0,0,0,20117,6323,0,0,270493,4869959,15427,0,384733,0,43543,5331731,8664223,5806301,0,56747,0,147347,0,0,291661,0,32674517,10733,0,40087,9689,0,0,7433,0,111973,0,4578901,0,1336009,0,0,20641,124021,28619,26939707,18158237,14867,43151,8467,25105601,8297329,0,0,0,17231,0,0,1392619,14493169,0,26993,16937,0,0,19954169,0,14029,79268957,0,0,700319,0,0,0,3178943,0,163733,47200859,18493,7993,0,45631,1568389,0,0,0,1007047,6961,0,0,0,0,2003557,0,0,0,0,6426631,12569,213349,24184267,8389,8432537,6599,1191559,3390017,0,10273,27239,0,75767,0,0,6581,0,32278231,0,0,17144969,81199,1063729,16229,13071131,156913,0,13691,0,5128661,2382943,51893,546239,40213,0,0,0,9413,4458983,49936099,59105533,155199641,269617,299261,68737,19009,329999,0,0,38593,1219949,0,0,5023609,0,862651,0,5483,5881,30931,6618713,0,194324327]),
  (486,253308616418304625375210224410766459668981807702054677118562114566383,1045,1052,[9421,29693491,173909,0,17839,0,5103083,25097,8197471,337189,0,0,184081,127930567,724781,5953,0,81971,0,0,6134003,0,0,149393,2689499,169019,210011,60917,572813,12323,0,6607,0,7507,0,0,7489,63821981,24709,0,164701,21319,370061,0,288929,0,13567,9452321,109913,0,0,0,31104419,0,768953,11497,0,40637,22067,0,155977637,0,90749,25357,3313241,0,0,20551,6247,0,525163,665783,74381,33647,53819,9311,11057,45230971,0,0,105437,0,1749749,0,29347,268757,1565437,9649,0,0,21623479,321889,1979387,5113,37277,0,2009789,235181,0,8377,4490237,0,6871,0,55146193,0,0,0,652733,37537,39181,9323,0,0,18913201,8627,223681,6037,10771,429211,2155451,9661,55967,29299271,39667,365933,89402801,2612719,0,17011,10889,55096493,0,25673,48989,0,164413,92791709,0,64187,0,151337,0,0,1073263,0,0,92381,0,73801807,0,0,816077,194167,11489,0,92467,13907,12377,225461,0,40786693,33626293,0,0,398423,0,4647611,0,0,28619,11579,0,0,0,0,7253,315739,0,0,113190101,0,5209,247439,0,21893,15791,0,0,11824049,21799,7723,11024051,0,241667,7841651,6337,0,9011,3653467,265231,18287,0,0,37337,9497,28859,5334757,0,3303623,28393,72367,0,15733,112069,0,0,13367,9203,5503,11903,0,334331,691897,537067,209327,57239383,0,0,0,103917629,0,0,255587,11173,218479,0,8893,151707461,10193,0]),
  (487,445892671642494215184658059088881220134277765295265298390371517101691,1059,1065,[21101,612331,15053,10404209,8293,0,98027353,39019,3830441,0,0,0,0,16831,22943,0,276833,230561,0,13997,0,3848233,0,0,0,22741,1286783,6679,164321,0,0,6011,0,6421,52091309,2249609,1012201,0,8711359,0,66882251,0,0,7237,271517,0,0,20147,2439013,0,1149593,0,670669,0,9677,2057203,0,47497,0,7207,76733,18089,0,0,1243811,18671,0,0,0,0,12109,0,0,0,0,197160529,24794417,0,0,0,12241,0,97987,471389,0,14708399,194908657,0,1572887,11047,0,26627,28183,0,1728959,0,0,0,20097419,0,0,0,55464589,3817739,328127,0,7477,185711,0,0,427043,0,1082381,1944563,0,232711,0,6075343,25583,0,15149,0,171077,9497,0,14521193,0,4182271,0,0,0,0,16139,0,0,105341,288539,0,753127,0,89633,21559,0,0,15427,45523,0,0,69029,15711977,15559,0,20507,955693,0,0,115061,17737,245783,0,7411,22111,0,0,83341,55673,59369,0,0,108501713,0,0,0,0,0,0,18041,660563,10380967,36541,0,0,12007,20019173,20533,3837013,0,13789,9833,1278479,6143,0,0,0,0,18217,0,117127,0,0,192133,380881883,0,654539,19073,0,0,1907981,45413,1880497,0,224359,0,0,106787,0,536441,0,6883,0,880751,17959,34031,38189,0,1550321,87547,0,0,130651,22171,85206937,1346533,0,6113,1513949,0,5607361,287783,981913,0,2180587,0,0,40699,1594793,77359,0,1523453,0,0,0,0,2091343,85843,324587,0,2969251,0,15551,15139,0,110051,11909,0,0,14717,0,10427281,37181,58429669,0,20749,23497,18597301,0,2678623,0,752359,6829,0,0]),
  (488,1637298965394655683640373574212429323996812534462480286903783995999163289567,1072,1079,[1812763,0,7717,35509,0,0,7941343,0,67213,0,342337,6189251,0,5942113,22964789,0,0,5384339,18869,0,0,47797,4345147,52813,321991,17837,10639,11489,8291,6373,19507,237545611,0,8501,0,0,11591221,0,8627,69709,0,379663,83312347,23719,0,85517,121493,584053,0,5647,50153,0,419147,0,0,0,6871,5651,11527,0,0,0,3805853,5689,7243,17471219,6823,14557,0,0,10993,86121263,217663003,0,79039,0,481667,0,7523,0,32717,0,11027,9067117,0,5531,0,0,0,21467,96484813,897877,43783,0,9241223,41983,10103,19813,0,11699,0,0,0,60859,54974149,0,404497,20639,391228913,0,0,0,66337,123394067,60077,0,1305431,0,0,159911,327799,5843,36721,6047,16787,32359,443964083,32203,137437,11907107,0,105517,2869553,0,50741,0,0,9172243,0,58439,4099591,5351,0,8171,34123,848143,9151,257591,0,0,242057,869989,24232171,0,69737,0,154571,48776807,63611,121001,53453,450512239,0,48366317,4822319,2685097,0,0,11377489,0,75591613,19477,54503,5669,10163,0,0,0,80109751,125119,121309,24413,94327,8440331,8941,1225331,0,719237,16903,11834479,38603,129491,0,0,0,1038043,29380579,316649,0,0,0,3644231,765229,0,0,0,0,0,0,83267,3919211,107071,0,0,0,0,19219,62761,28663,26950751]),
  (489,441526378154944043135238644574194584473084409120700874891414738715429,1082,1092,[8629,0,1125361,0,0,0,0,17623,77003,14251,0,3934289,18797,0,34807,137483,990733,65713,134947,0,1405147,0,86011,457277,269237,514639,6709,0,70039,14419,0,520369,176123,0,26387,0,156172073,0,10499,10106909,19843,376931,0,2284211,0,0,0,3363839,0,6725861,27211,6755249,0,20177,121931,0,0,0,34667,58549,123593,72823,22621,38393,10193,74623,45503,5268031,1276271,0,252391,228419,26370809,22271,34337,0,236707,311299,33647,330997,28687,23447,4746457,5827709,0,10627,16603,27779,8387,335821,172307,2594027,0,0,2982289,0,12277,41999,1443709,0,4954471,7127,0,0,238463,84991,30050789,0,6197,8191,279949,139883,0,11273,0,0,11935463,0,0,0,15937,0,49613,3602959,80630489,0,0,109897,154439,98275907,128669,1049281,6257,1243511,0,0,63029,0,0,0,496789,13631383,1677887,48465533,0,0,29501,23087,10433,28163,0,9311,0,0,7573,72598481,0,16189,483761,22613,0,26171,40483,6521,0,0,5167,5087,0,26021,22852483,41357,0,0,126229,0,0,73369,3803047,1414597,20743,0,0,5407,0,0,0,0,1053593,113797,21401,8311,59359,0,4872793,53881,0,2825479,5857,6217,20491631,14364851,0,210961,0,5436479,26501,39443,0,51676483,0,0,7879,0,0,5179,0,13871513,92009,0,7873,4527473,30618689,48649,0,0,44519,0,24329,0,5635219,0,7537,95239,0,31541,455419,8861,0,17306453,2671573,192597763,5573237,47588777,0,411743,0,12809,8527,10459637,0,11579,72431,817483,0,496259,137573,159701,2232493,6553,5231,126757,2364953,0,8221,0]),
  (490,374097411547851839845555182442506144684520744645643238504091830007339,1098,1106,[0,963899,0,147623731,21841,0,7547,0,357593,7589,2641153,5557,2636597,0,110183,0,0,1367543,15173,9503489,0,8295163,0,8329,14077561,14851,0,0,0,6091,21912521,0,147551,0,0,0,275897,1472927,2298661,6263069,400837,47507,0,26422829,324773,4118467,0,15473,0,0,0,88352053,9547,0,700229,104759,10091,0,0,0,0,6451,1732327,0,2462827,6551,0,0,0,10069,0,8627,20955929,0,0,0,1029120023,0,606077,0,118623503,58391,0,0,5849,0,0,0,0,0,0,32413,95947,154694359,227407,113147,0,14297021,208283,0,23977,109408363,583511,5791,6688151,439799,45481,265381,0,0,0,6642151,0,0,0,51913,3055187,0,0,0,15401,451699,11681,700654729,1038409,56893,38953,0,998009,12391201,0,7681,422339,496511,45127321,58913,17509,24820199,2538509,35107,456763,124987,505027,499129,160921903,1105787,60077,9802759,8526779,58237,9739,56533,6311,27974867,0,290039,0,5737,3050083,318077,66082949,0,4938217,120780713,0,626443,71153,303692047,0,0,0,24551,0,129529,0,97231,0,48989,16829,9627323,11551,7901,85751,5167,9629,196991,0,18548681,0,21221,0,23670893,12343,8255323,7207,0,8161,22123,814019,103069,235997,0,0,12409,725827,282571,123097609,0,0,0,586111,71947,1121651,0,9511,0,85847,20129,76597,0,2259085589,192461,634679,20019271,7951,0,42023,0,0,89449,696833,55918441,0,25331701,0,7757653,278261,221447,5519,53309,148471,0,5653,6521,0,2860817,0,0,14813,0,117993517,0,0,31307,136099,68198399,28537,0,9391,0,0,8543,154127,48907,0,25801,4071061,0,0,0])
]
private noncomputable def gaps_9 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (491,74846827475331988653149346853517035073403641643861295751285739741455468019653,1114,1120,[44179,2397869,8480167,723739,13591,6151,41849,0,27107,2477281,4153543,51427,197137,133109,65779573,398903,11897,40973,5273,0,0,0,33223,135221,0,5387,555053,0,0,0,504851,660817,0,35107,173183,1242217,6563,0,0,17251307,168737,265891,26393,6857,551407,19187437,29917,0,7477,1639511,0,116371,3494399,6113,207479,0,21499453,387763,450259,4992569,289837,168643,0,120209,0,36067,16931,0,232439,37583341,0,8597,26557,4248287,129497,144203,0,101921,97771,107563,12277,5483623,0,0,0,366221,121229,0,0,0,17959,16321579,8623,0,0,6823,62761,221713,69942161,35064499,0,0,458863,0,1090241,88231147,120501943,375593,704183,0,0,0,0,0,42821,74929,0,8363,0,39821,0,1763231,0,0,1691093,89573521,50147,0,0,0,0,0,32099,5851,225749,2443643,789169,989743,30248527,61357,14737,0,38833,282493,7523,76907,453107,110909,0,110587,187339,0,7039187,0,0,4579871,1416007,773021,5966243,165816817,115301,151253,0,314933,13313,44299691,0,18371,103619,30013,0,0,0,0,448111,0,17207,1100279,0,52673,0,46327,1653193,9631,162731,9362833,0,9719,103778767,0,8837,7410259,67287739,18439,0,0,6581,0,0,20021,0,0,68863,0,1885243,0,31601,603901,0,3131263,11093,239069,0,0,12593813,30109,12451,13859,1372879,421381,10763303,56527,92337779,7039,88867,25561,19259,0,3744371,6121,0,0,177929,0,108233,28900177,0,276553,0,144577,290869,0,14557,27893]),
  (492,428181248828304134559439219590201716162582209485588024721045271969261,1129,1137,[40853,0,5119,0,16417,47779,0,407657,0,1072009,0,8061839,56269,195121,56299,0,1919503,10007,0,1449599,0,8461,12323,28309,0,0,0,0,0,1761601,0,7883,0,0,148933,12781,109297,41897,304763,2371877,0,0,0,0,0,163981,860701,6181277,22310059,0,6469,4057633,42703,10177,452443,629011,572479,0,0,475721,371353,6203,0,7547,0,4991663,0,0,15679,26562127,0,10262257,8608799,960493,0,0,480287,1300133,0,16487,34147,15733,501409,15199,0,67607,33427931,0,0,0,9421,0,12473,0,0,5167,0,94689181,43117,94121,0,11993519,50341751,7839289,0,6491,3039493,11983277,117431,522079,0,0,11261,64763,7919,0,99259,0,5420983,98491,10313,19471,0,110235049,0,16253,10193797,0,20107,5651,149608243,6857,49789,32503,270841,0,9187,317371,0,943073,0,40709,89867,41399,0,0,9464099,0,85326793,7349369,106725733,653879,24419,1432841,5051,0,113177,294703,0,13147,365400677,290837,0,37974109,0,0,19891,1030115621,463511,0,862249,86869,27767,60719,15433463,362904863,2684093,4101287,9967,0,58451,305297,165089,0,6944243,35573,0,0,20161,0,10490213,5189,13967,0,2399027,2049973,0,0,0,1332691,2759257,252233,15287,177677,0,115151,0,69073,14763373,7591,0,8237,8609,10628159,25339,23819,809342503,0,5029033,6053,92413,0,83508577,0,0,61261,3008077,176989177,2350969,670037,306157,24904199,0,104879,8111,0,6661,11393,0,46727089,683087,0,0,0]),
  (493,110462261919729125208923310129078167696275440626431220881482664296800319902827,1144,1160,[0,2853883,4320607,190823,0,598321679,1421471,9137,1519951,0,319279,0,0,0,6997,6337,18013,0,359243,7883,63719,9803,0,14347,0,93463,28418717,61445539,0,154247,0,2065429,0,11149,0,20687573,1364773,0,21797701,0,325487,351217,25916183,0,0,668533,63419,15139,5573,13619,108150557,62473,0,150287,13469,122453,9277,6829,0,0,0,0,0,551981,635339,0,6833,0,0,17891,0,9227,0,205957,16236401,0,0,197773,6703,432577,63599,0,17401,0,5813,25301,0,13963,23971,0,5303,2702233,0,0,100913,0,269513,0,5209,68963,0,5059,0,65647,0,0,0,46441709,0,0,41081,0,6367,12703,0,0,10267,0,2050241,86263,0,6833137,74717,6967,73121,9209,48860167,6911,0,14879,10159,37413097,2231371,102761,0,15053837,227561,0,0,701417,0,16401757,5909737,0,43613,27883,0,395597,38825069,0,26833,0,44497129,0,74759,714677,32069,29389,14173,562417,163411,0,17581,0,0,20275181,0,47497,72091,11177,6491,10723,130957,0,0,4117511,201497,0,0,0,0,0,0,0,0,1341881,95279,0,53866963,0,19784431,0,2307517,0,14771,29231,1079077,798293,11369,11701,13558219,685109,370075883,16519,0,0,1909451,1445723,8647,23189,0,6079,105437,8689,0,16895927,0,7159,361637,0,121951,4864147,6011,71089,62987,0,151667,266479,5197,9829,0,211291,47059,0]),
  (494,7047918197178589945916246942356052628546025108112961320470274838717311,1169,1177,[0,16267,15443,35831,12517,70423,0,275083,0,101873,30071,0,7151,20611,155777,45221537,0,28771,65323,82223173,0,47839553,263537,5669,2129753,281777,42272803,12197,0,162007,31013,0,0,413597,0,0,0,6133,0,26891,4750159,13267,25117,0,0,658601,0,31723,98663,58453,0,5927,216263,78367,26879,6067,11311,4935487,48487,2034581,0,0,0,6529,172673,0,13669,0,0,0,0,121021,0,0,1148177,149729,18973,0,5507,9535873,0,0,133209959,0,0,0,14303,365021,175129,0,0,49043,19545947,77977,292841,2851391,88890041,6599309,5713439,0,0,0,0,0,174631,168737,0,0,5167,0,0,0,0,0,73361,0,12647,0,13147,16127,1112911,47293,3975089,0,27739,28151,42587443,14051,13037,10687,0,16651,11503,5843,0,636241,39953,5119649,64630147,0,32803,0,0,497291,82891,11351,51613,13923479,0,0,6792307,52267,4193359,119227,16481,0,0,0,0,21269,0,0,0,12979,0,88069,204630341,9177523,131731,7187,786371,0,23353829,804520063,0,0,3153401,19571,133337,0,5231,26249,56893,279883,8521,0,0,0,0,12418433,0,83663,16993,0,110729,34367,37070977,45341,0,82723,0,197959,205619,0,0,0,9439,0,0,201413,0,458747,1737517,0,1627333,263503,2394257,0,0,0,0,142711,11483,0,0,0,142565471,1948171,283519,191237,0,0,447221,0,19600759,0,22479319,19577,0,30381149,70937,2140157,14747,20693,4543321,132863,18049,8629,9257,1161443,0,12917,0,41905847,0,17033,12809,17149021,0,0,10949,0,34211,0,70099,252541,0]),
  (495,166326505393622140896047301639708380879763159494338204043077385788169,1188,1197,[0,0,0,468796723,7559,0,0,0,0,27961,0,49807,1177387,0,0,7523,0,0,3488659,442935949,0,9088384147,5077,155689,0,0,0,0,15919,20844037,13967,11963269,19819,0,5171,26783447,5387,28517,298687,15761,49677479,0,39839383,445001,133631,94781,35543,0,80777,0,40177,287789,96697,0,0,0,1162423,0,357563,56891,7439561,0,17959,0,0,0,0,0,724469,58631,196277981,7717,9813593,0,48479,0,1003111,5881,0,1622077,0,5039,48079,559547,246151,5657,0,0,20333,72271,0,249583,72612103,379927,10037,472127,0,7312961,6091,0,110017,72124687,0,0,398033,7477,35759,0,31741,0,5827,0,0,112979,7649,3443591,0,25717,0,256682513,132406129,2555281,45833,3259111,4219823,8162899,19379,12491,4228309,10771,0,0,15253099,15061,5683,265247,0,26119,5741,7905449,0,18739447,53153687,169489,5009,7632221,0,0,0,4270031,9239,0,0,0,0,0,23339,0,0,0,0,372158623,134669,14947,1571807,5242927,90163,0,0,6869,15373,6133,0,0,7127,8599,0,0,84191,0,0,5801,0,26597,0,39323,29328083,0,0,0,1028773,0,19949,13913,0,0,0,254941,0,0,0,91921,5818013,36319,2722067,7949,0,17989,7877,43313,0,0,2938543,8053,10362601,3398971,225583,15031,86297,0,331523,73331,0,0,177269,791887,233423,227189,18251,1113337,0,798319,0,262783,0,0,0,0,236917,66541,0,59221,799661,7963,6829,0,0,19687,41651,0,0,15727,28264391,7417,0,118717,24546097,128489,13339,0,8221,719143,0]),
  (496,666072292855894763469085514807475083511911750205361398563037374118107286421,1208,1216,[308137,153073,110561917,32132599,36097,11551,0,237857,55354729,58909,354317,0,8106463,0,26537689,2701403,20357,17839,242591,0,0,0,0,0,0,7596221,0,0,0,0,370121,0,0,32507,18191,44959,89303,0,1959619,0,21587,11243,9323,0,29967019,89753,0,0,3801043,0,78137,29167,105031,177042433,15413,127157,8123,0,0,122599261,0,0,0,0,16829,86201,0,6572843,0,0,68207,9489671,14033,0,0,23189,564097,26171,0,176603753,32749,40627,5122379,17573,2969479,708857,0,0,7062767,19867,8207971,10067,0,0,12356147,1177447,0,6389,58049,1296794846959,0,4429813,0,7459,0,121189,12889,0,25621,0,0,0,51797,14149,0,28351,196709,15767,0,0,0,0,0,0,356693,819101,296981,13807,0,0,0,7444357,0,1082023,5821,5507,0,0,0,0,0,6469,0,30763,0,98407,0,0,13183,52247599,13840501,0,12007,0,23119963,57856135739,382457,21757,0,17687513,10891,0,0,151279,0,2227151789,0,149623,2195900101,0,4671113,12979,141353,68261,19121,0,44491,0,3222953,0,16127,0,2367809,0,141677,28837,0,82553011,39869,72367,116403271,7643,0,77587,104543,5897,32261,0,25183,1826459,0,0,16100297,0,0,0,0,1792771,143879,0,5749,50362489,0,10604653,0,31379,8963,107171,21023,1115237,243533,2186467,0,3390371,3475453,151725701,12773129,6959,269754341,4186123,0,47701,0,0,0,0,5281,44983,9733,28319,0,40423,15165587,0,25181747,0,0,1192253,0,0,0,0,11801,0,0]),
  (497,5003008567435382849012711135856393012784807673064916271450080703,1222,1229,[164363,0,0,6841,0,32251,31873,15671,0,29027,20089,35913763,0,152041,627947,0,18313,279586441,231019,492059,9421,0,0,13972367,7297,386569,59558209,0,0,50651,0,0,0,0,19183,5779,0,162907,0,415325219,0,0,17955149,607253,213708179,0,63907,164431,0,69785329,958333,1239311,208379,36671,0,0,0,15277,0,107609,62131,305231,0,564391,0,1920143,0,0,0,0,19937,0,66877,154423,0,9323,21227,61403,21839,7772711,41597,13666463,0,16706881,4820719,29473,35812057,10067,5413,17863,134369,69697,0,0,260179,0,7321,0,0,359297,11443,110633689,33493,12841,137993,10106399,5861,74897,251057,0,64817,629701,0,0,5449,0,6990337,0,1455613,3564787,0,5417,0,0,0,0,36793,57899,0,23917,12823411,7348283,79159,15629,19583,46817,0,0,31327559,90583,3322213,170921,0,39827,46993,0,5717,20021,194507,27427,0,0,0,16937,0,6149263,0,2839349,33798101,17718293,900931,0,8609,0,46088597,0,16396141,12149,0,9733,317923,40529,11783,893743,423887,32027,47586779,246539,16417,0,121893487,3987287,0,334993,158425747,57301,248309,0,0,6977,743203,0,0,0,58243,0,0,517729,551842691,2226509,11317,0,407893,13529651,173699,33705229,5473271,0,20731,0,80239,215497,0,10069,0,56527,0,0,0,0,8429,154753,63689,22039,12105883,0,22871,0,0,1097599,0,10453,6547,9142711,0,0,62497,0,12577,313507,928597,2973952508629,478739,0,11549,0,2290003,0,176167153,0,12534637,4702403,15797,7362457,118409,0,0,0,196177,0,0,0,0,6353,0,0,209179,0,0,0,0,0,0,1734713,7884649,35509,11320433,0,0,160621,19813,126031,0,10099,31271,0,754297,5960173,33211,9343,19267,301991,1131437,0,5158381,228359,10340783,8192784659,0,0,6984797,0,0,373301,29863,68634409,0,509521,0,12611,12547,0,2685401,33739,0,11243,0,0,0,0,141689,2848919]),
  (498,885174880759962225887300584254089448058797033718714289724656250117453285833,1237,1243,[0,0,0,86044697,0,13958291,9377,18461,0,90961891,100747,0,1443073,0,1112651,0,0,7433,31727,7502461,0,15649,6997,58687,35569,0,10163,0,0,0,0,214789,120473,12886337,551099,16981,1348937,36599,49991,15094697,42677,5867,65374823,0,542111,59513,612193,3839221,117959,64067,56041,79777,226903,28109,0,205837,0,6353,0,0,20431,23993,40771,16436687,3019057,0,20899951,0,14449,5953,224891167,5303,0,431423,99607,7963,95177,0,58711,4946581,0,17729,0,0,0,0,151339,476243,0,376511,0,0,19081,21569,0,0,3174361,23892919,24160139,3993091,11743,29173,0,711019,129229,0,0,7681,0,985031149,93629,23473,0,178603,33614963,108271,549511,0,11699,10559,2254757,11971,140557,0,52289,0,0,19588691,762409,10667,245083,19853,19699,956107,43063,24499,12781,680623,526037,27481,6029,6451,0,13591,162493,0,6145429,0,2850037,9491,0,5273,12823,5323823,82011751,0,0,5407,149503,0,0,16787,26347,0,92369,4455707,553411,6569,16067,2515321,75013,470731,5655757,0,33526859,0,17627,34059497,0,2876143,12342049,1249319,0,0,30577,2090173,0,62303,0,7229,12749857,15439,62396041,0,0,0,0,767203,0,0,0,1100591,12437,7901,2954033,152267,0,0,0,258871,0,0,396733,0,0,0,2109421,0,0,69239,0,599719,7481,0,0,0,13831,22993,4702597,0,31267,0,10321,3426667,0,0,96931,17209,0,5413,180407959,1330331369,0,2388479,0,18979,238691,9431,10337,0,649321,0,230471,116384231,0,83260103,67631,53897,33073,14249,34589,40111,14900797,0,0,0,70986889,8287,0,9689,0,1486951,0,17321,0,29611]),
  (499,365480757229784895921185876481719616507752755358230657569805808999257,1249,1255,[86423,48781,1556083,0,1305527,0,51440447,0,69263,6803,611827,0,40429,49018379,191231,155627,13913,0,16705333,52919,0,6151,0,0,0,0,3764399,52801103,62549,8681,437743,0,0,101908031,0,51803,1684307,270379,0,53773169,0,0,363833,0,63823,0,129031681,0,0,23673341,1147067,13709,342233,0,0,0,0,5927,7577,481133,8209,15299,0,14030563,1745921,16007,2553611,15443,0,6421,0,0,48788737,76819,0,163117,994183,1779857,0,31357,611213,21089,0,0,305521,9690497,0,0,23974943,0,228773,1244667433,0,0,28933,24077303,0,21871,237343,0,45842267,395719,9103,0,0,702179,6983,286981,0,0,32292311,25321,4443431,50363,0,110261,0,13119577,29573,281297,0,13127,0,0,4302373,6007,0,0,35327,0,0,0,0,0,0,6113,6811873,1549441259,0,21588233,369143,46457,2352403,1181023,9923,63541,0,0,0,0,5153,0,852889,11566267,63073,34267,2420699,5563,33151213,0,0,38562119,3702313,38189,51203,47419,19379,0,0,13337,55711,50735987,0,21397,9573913,0,0,0,0,0,14815751,27809,637531,42337,0,76907,0,29123,922517,104651,0,0,7677811,1642441,23671,8314679,0,0,12041,0,7526201,271079,89513,5479,26922319,645603449,0,0,10223,2408239,0,81677,18713,15650941,52321,13049,0,76603,91129,15973,39367,16729,898763,14950079,32633,142357,25537,7229,2977883,31541,0,170047,0,0,0,141769,6053,0,20483,1673489,13451,65772061,0,0,9613,60719,0,157999,28661,0,1080773,0,54833,479231,102301,0,4221941,21683,0,281783,33997,33923,592357,300961,43867,0,0,375523,0,0,10883,0,0,17875589,0,0,0,2213053,114643,6006697,5297,59797,11971,12157,0,0,30869,0,54367,0]),
  (500,14504121015377833025625380899922923102416309211986061194735639179339,1262,1268,[0,0,17807,11467,61409,0,500852731,354979,0,5563,0,79520219,18603833,259667,0,0,0,17093,6353,6904207,0,0,0,5904149,0,0,0,0,0,82114547,339673,79433869,46431107,0,4677481,0,1257206971,40609,5897,169957,0,1536539,37217,6379,35381,0,182711,3040591,362099,22085309,66187711,0,6427,5303,0,0,0,47947,81101,6857,120851,84719,0,710527,125621,12391,217409,92227739,8191,890843,164627,77899,0,0,0,89611,615449,12751841,202343,0,38693,57847,14208989,13417,0,16821173,82549,0,265207,35053,73553,71821,0,18370301,0,0,11399,36433,0,0,846059,482659,0,0,1913903,0,0,25931,297833,5443051,0,0,0,6272219,39089,0,10957,7079,17761,15919,0,0,10357,18803,0,0,46663,0,860701,0,15957833,8009,501701,0,10061,787807,0,0,36451,34106659,20177,180043,72808963,0,4115437,0,123795563,1741603,9679,0,0,19559,34351,17863,52697,23753,0,0,7307633,5237,164683,0,44041,9091,44131,0,0,16519,15391,0,146297,0,36479,0,21089,145361,41139611,0,654718931,1760923,37493,6011,0,195277,7621,110597,0,0,0,8830583,20627,16613431,70001,0,70639,0,6367,23339,1305233,19469,0,17669,228773,9221,0,0,1777093,0,0,51137,12211,0,0,538529,5779,0,78191,233239,67169,55813,8807,0,0,587149,10139,14321,17597,5443,1749257,0,0,5441,237379,0,6197,0,0,7481,0,4919101013,0,67157,0,15523429,31222957,0,112087,1267593829,0,24659,0,0,8416627,227653,0,0,0,39715229,22669,0,210869,14851,45833,0,656483,0,37657,12421,0,40538423,0])
]
private noncomputable def gaps_10 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (501,13944968903629819984850563544564802341942633458328147063619753593177,1277,1284,[8719,0,0,680569,27851,27673,228427,1273543,0,33343,4437593,252181,139591,8429,5573,561097,160403,0,0,0,17909,0,0,197507,144061,0,60733,32531,2934059,7937,7643,0,43543,1408873,2448071,5803079,152531,0,0,8233,0,0,616871,7883,22247,239717729,668929,15583,0,4056893,0,0,423853,0,0,0,29076499,0,0,0,6337,0,0,0,0,18077,0,0,0,0,603859,0,491251,0,0,322781,7229,7529,0,312289,305497,0,0,0,9829,37861,42120251,160753,5939,42281,8537,0,0,4105711,0,0,11779,0,1923107,59879,611147,0,77153,419423,1080259,0,8329,6607,9511,0,251609,0,112087,23716699,3648989,36037,0,4528583,1642843,13463,8166061,0,0,0,1603183,0,0,0,2720269,627481,8863,0,4886333,0,0,340393,266953,0,19249,6389,852569,0,50957,44587,47407,4702283,0,1973737,404021,21529007,0,27537175277,112741,625283,0,107713,119168977,5623,0,197273,0,66553,0,9604229,38156543,30796319,0,0,9236921,0,0,1304659,0,623680511,24767,27799,0,17299,0,0,0,4788961,0,2446535257,949238137,0,0,0,0,9613433,8663,0,0,89273,0,5197,13697,68136487,0,987097,0,95233,0,1822501,7489,0,5843,1249499,539921,0,0,6079,0,0,51679,0,0,312527,0,130423,18503,0,0,0,6247,6379,21569,9743,0,102407,0,581401229,525949,0,71339,2195443,0,72271279,12269,0,0,0,146823247,9341,296201,13607567,5479,10589,31601,11182397,0,136069,0,244333,3962323,148303,0,33377,4676741,0,11116031,15787]),
  (502,5887833406493518508907333861054731959524557500723114064033398248784336699,1290,1295,[530249,0,218423,119881,15217,97334729,0,18211,0,84353993,0,0,88951,7963,52836151,6521821,5081,0,0,21800039,0,1270667,0,0,14788427,46403173,0,0,0,0,0,27283,305639,6917,0,173087,5591,3703279,10501,22811,0,0,0,29170277,0,478627,2007767,8419,1889311,0,11197,382649,165703,31817,138197,0,67003,0,4525187,0,13392391,144012863,19813,114113,7781561,3413129,0,20357,12781,44044607,0,4762523,0,7433,47087,0,0,0,0,30241,2835691,40200731,0,64375741,21139,1090927,264827,7529,2574703,14597257,76829573,0,24137,0,2694428153,6991,0,21283,6153107,84503,11287,6997,0,7229,18916721,10313,6551,1833701,0,422827,0,87853,5813,0,65537,197832367,20347,6047,0,18235963,37847,0,6089,57904943,0,0,1511179,0,0,0,542831,0,8169391,9377,0,16367293,0,192557,1274773,841081,33773,0,0,90439,0,62473,88427,5527,105227,5531,0,18379,765103,13093,325999,0,0,17768369,0,7589,0,307843,0,0,0,0,0,21881851,3795289,0,0,73043,334058497,10813813,0,0,97151,12473,52273873,19768103,76673,63629,14867,57066259,0,0,173429,15641,0,54409,12241,371071,1196843,0,18253,24019531,79357,5563,293147,61057,1277593,1207343,40591,72617,269473,476911,5361779,0,3108023,251527,9497,21977,85297,18217,4542449,0,0,1109347,0,0,0,0,22859,12437,6451,0,0,540541,0,6883,8923,33587,0,17449,0,0,0,0,27509,0,8111,48189629,25609,0,25693,10103,0,0,40703479,512797,11261,0,392233]),
  (503,1823040781368738157416148964436109021414470984540300702965909703475593872207,1301,1306,[31473781,0,0,11355301,415141,14843,6521,10723,15941113,693437,5101,0,1118339,0,665599663,0,0,601831,0,8208113,426997,31883,163169,44874023,0,31667,0,0,176808811,0,6353,12893,0,0,301703,0,9749,2849617,115469,0,20743,0,0,0,330607,219491,5039,152821,1899659,10663,18793,0,6828617,9212429,78173,79702219,1145191,361901,5623,1713521,0,261169,0,2419412881,10271,89783,63311,0,0,7963,48479,16497413,28513,70229,5380549,0,312971,50873,35569,8317,2369261,8831,170383,0,43177,8874317,131497,0,92297,0,0,0,9491,16033,0,13831,7307,0,5743,0,49927,11489369,0,196993,0,0,0,21751,0,732439,5897,0,0,8081,0,0,92221,14419,0,13975103,65069293,32621,834151,0,0,178159433,1663777,0,17203,65269,0,5936813,66977,0,42607121,127404493,0,0,0,20123,12619,0,7885453,0,0,0,28200941,161281,0,25132301,0,0,0,66797,21617,0,17418859,8017,10163,0,12703,0,21943,0,0,28307,0,0,89041,26701,20998459,18414157,73951,44268379,250307,15053,55009,15040999,5261,0,189509,340447,18757,112331,0,0,114689,17191,38377,100459,138216271,0,0,1586371,0,797207,12713,0,0,0,0,338717,0,8669,0,0,22147,9439,0,0,6899,6317,0,1158643,0,45893,9007,976253,41603,500009,8719,0,139482121,0,5507,713021,105400507,14143,5821,40699,680039,252829,15361,0,8563,815063,317209,40031,0,17449,7349,0,356093,0,0,0,5501,0,30059,0,0,7207]),
  (504,14807582026416442316276921293391043873065396494895523284830957679256774157,1309,1315,[19139,0,11503,277787,8867,71491271,0,35407,16091,49844551,0,0,26729,11939,0,73189,17449,0,0,0,8117743,0,56209,0,1234187,0,952297,676463,18979,549019,662647721,0,0,0,37203109,0,0,662527,111493,8840141,0,0,106291,64633,11427881,0,0,3065059,2350631,0,1175509,117692303,9739,333871,0,0,11321,51563,128621,42821,0,23869,0,12973,120511,1488199,1628323,5309,0,587417,0,15661,6763,8087383,31327,8237,14831,0,3048139,702731,0,0,1907599,0,731587,330064321,13163,13229,0,0,0,317227,41283797,62066957,266003,0,136421,7669,0,6992191,75083,0,617429,0,73092431,8663,22271,0,34649,0,0,229139,0,0,48661,1355329,8444809,0,29527,0,0,66041,45411901,59693,20353,5477,44248741,16070759,0,151769,0,799853,138727,23417,0,0,94117,0,866011,6899,0,108869,28961,112571,9931,1768423,800587,9419,0,0,48730273,23131,0,6287969,0,0,132173,3348223,21517,873629453,0,26071471,174929,6469,40739,6949,5449,0,19141,10979,6607,7867823,64788931,0,0,0,0,0,4317239,13589743,8863,285949,18525601,138731,0,260987,12149,0,0,404959,43573,0,527063,0,668869,6221,4669111,0,57163,6053,0,0,0,0,0,0,11311,21589,793517,0,0,6238147,188801,17257,9403,77141,75541,0,0,0,17159,0,0,204546047,151609,508931,117979,0,0,80599,0,0,0,12511,0,2122259,0,15047321,237791,55633,434977,72089,50831089,765991,1589851,8629,530669,7243,0,0,118017583,4118993,0,29851,0,9379387,0,0,49783,0,74231,314777,0,16411,0,98101]),
  (505,3145524221275713859709460581715821198261318175634043962828117565648956982641,1324,1330,[0,12671,0,0,35201,0,107351,0,15511,0,0,1377293,0,42359,0,0,251831,458531,0,164729,10133,21391,1293119,16889,35451937,0,0,16787,325447,231067,68161,7247,0,6151,20389,41547487,5393,566077,56911,0,28123,123007,17981,0,1849513,0,1832137,0,38569,470234273,0,31066687,6547,0,77201,0,0,5829167,367357,0,43627,0,0,2733431,0,0,8419,501341,0,3505169,0,13045657,0,7789,0,448073,394699,2909369,0,34415207,180533,23917,0,0,125086499,19301,183509,12391,0,114319,0,0,972683,12953,0,0,74873,25771,390113,50377,0,0,0,110543,14591,0,0,64217,0,105341,23080703,349801,190837,0,0,42680797,30113,4671077,0,0,8219,0,8923,5076703,0,2712883,0,79943,394729,0,8291,0,54983,164093,0,1110077,0,5333,479209,4209767,0,0,0,0,1144877,1057897,394327,13001,46770023,0,0,0,0,0,55163,13241,0,861979,55711,2167703,0,7901,0,0,131519,0,0,0,0,22739,0,0,16651,70879,0,0,26177,6287,0,33713,0,0,8976449,15215237,0,72677453,13219,0,0,0,0,0,0,29131,4642621,25913,0,138683,0,2176087,0,0,245771,20611,2260501,133387,0,0,0,543097,0,0,0,5297,208783291,0,19232867,26861,14779,0,0,0,0,1181171,2589101,8779,232363,273517,0,16871,0,0,0,17085533,0,847727,4150009,238019,15091,228311,156155789,0,217027,0,410323,0,0,0,40155499,0,0,50333,7823,5021117,153071,0,0]),
  (506,106922612423204169486798015297484417584632671014291868339247485984345918331801,1337,1351,[0,37027897,0,126013,25013,0,18803,276499,14149,131297,0,9151,0,0,21059,414923,47449459,43772567,0,0,0,43451,0,11933,8045861,0,0,2281151,0,0,0,5689,6361,322261,18955169,10273,907457,9990263,5113,0,22586723,0,6173,0,2143541,0,852037,0,30525497,21767,15671,0,11189989,2778863,0,65988401,113233,94951,0,78228071,0,0,6211,171823,1589017,0,43457,170441,0,0,61613,0,61939861,89414911,0,196171,63901,103099,0,5939,10557791,3223873,0,0,0,17203,21599,28837,0,0,290557,155027,22669,0,72421,0,8419,0,0,12109,0,9791,20399,25763,0,3932947,29581,389490449,0,0,0,0,22428433,91253,280703,19249,45887,5021,8963,20627,62639,92581,75060883,47797,3513701,60383,0,5503843,41177,0,0,26983871,0,3213083,22464019,101279,0,1399721,0,1208461,0,0,40819,10607,43064059,27877049,20269,29221,8171,4655737,3096757,24359,0,20857,0,0,48397,23629,50051,0,13241,43669,8208649,294647,8527,1854379,233669,10453007,7879,0,8147,0,7703,0,0,3748991,633257,9716251,130599569,99901,33967,16330427,0,0,0,0,0,169633,57131,0,9283,0,20088437,0,22943957,0,9587827,171637,594989,0,13373447,0,358153,18526327,8819,331043,0,0,0,2047933,7867,3407351,0,26269513,458879,47119,208631,99137,97373,83843,0,73361,193871,22571,112559,0,7741,33529,8662769,0,49943,0,6143,29437,101399,0,9419,0,16753333,0,5903,400837,0,5953,17997097]),
  (507,5118288024543265938417663180231143913541634777022854779354288933272903509,1356,1361,[0,0,0,0,0,63179,30631,161947,0,0,0,0,198097,15887,0,4142689,32467,0,0,2590433,49939,0,0,12329,19429,11069,13314643,395287,1345471,18481,0,7232761,57656399,0,823201,0,398339,0,66994033,998497,1650743,739463,0,0,0,0,0,30795899,326437,234529,37318013,0,0,88241,0,845303,8179,0,0,5233,19289,16823,49787,12239,1367857,0,20089,196681,156719,14073487,0,1560683,0,0,0,0,881311,6089,0,0,73432591,0,4439473,558611,0,0,0,1065433,1786553,7207,0,0,0,658319,9568693,0,351301,64613,9767,0,6043781,1766117,9337,0,1997503,12781,5417,14159,0,9349,11450137,337201,0,10723,16619,6689,456611,0,0,40980899,9781,0,0,0,6709,30809,13799,997627,31663,0,13109,0,10733,11923,203569,10973,55383257,92331721,11399,27179,39839,2444653,15583,66161,259949,46237,0,47803003,644593,0,0,0,13499,244243,92179,0,6373,4025981,27997,0,0,0,13067167,5407,162413,5009,8291,91842953,13567,32126389,15121,0,1510573,902477,154747,790697,0,7727,0,10301,737291,0,0,0,15149,504197,0,0,9661,0,0,0,210440177,0,136133,6367,489296267,8317,5087,10198403,7933,0,784961,3839201,2271439,225461,0,2361563,38993,0,4138340669,31770391,0,0,0,0,5023,46633,5867,61027,0,52583309,0,28176037,124758421,2058767,0,12757,20749,0,0,12577,15923,19069,72291031,696721,254612287,0,6203,65761,0,8779,58549,8229863,3348113,660391,0,17317,0,88327,5780987,24677,0,34487,13345403,0,0,877771,25999,6703,101833,6442127,139439,0,148861,0,3071143]),
  (508,59271989474684895555488386867518970882850624861140101224642979475135427110171,1365,1371,[0,0,1886743,14657,14011,0,0,0,139759,801701,0,28031,6053,0,6229,0,0,92506213,10513,83649271,385493,329627,56929,0,512591,0,6306913,0,0,1677001,11626777,0,0,0,1250023,0,0,0,111863,0,0,62603,0,56527,0,10883,14741,64709,0,8148841,779377,12853991,5573,10531,387017,0,0,27722147,37307,685459,0,0,20183,0,9562099,229393,2114627,495343,4727243,231823,0,0,1171969,5183881,0,0,0,129037,0,244639,16453,32069,204458027,0,0,10313,347813,0,0,5827,0,0,0,0,96084589,63331,3475177,0,0,2371627,214663,48733,25349,17203,0,66491,100363,0,0,1080451,0,0,0,38449,87641,6959,0,9013,0,0,133873,56003,22193,119513,0,56443,382373,149489,14191393,0,255007,0,599003,5569,0,0,541543,577879,0,6151,178618477,0,55903,0,11093,0,86579,0,98717,0,1434161,0,485437,0,13859,32563,19777,0,1378703,0,68521,0,0,10133,35230187,0,532159,0,0,23962507,45959,0,16447,18957689,48533,113039,0,5890663,0,847817,75017,1153177,5449,286459,0,7919,6869,40759343,0,15313,0,0,138939391,100811,3705463,2473631,376021,399433,9029,3229741,311603,608419057,0,0,147727,0,0,0,294581227,0,16501249,2192669,0,87323,11299,38800889,3966563,0,0,0,6269,0,3046607,1855123,111143,39719,48571,0,0,0,13907,0,57269,87879641,1128247,0,4804567,7993,102593,0,19508759,45301859,218819,12713,0,0,0,22349,71899,234599,322351,0,0,53653,0,0,8969,0,68329,9587,118717]),
  (509,102118408827066197626478269355327222870066223305578641687275077102337528942723,1376,1383,[0,389173,0,19237,17939,40112377,12104189,7789,0,13649,45293461,10301,2549431,60209,0,0,10267,161582249,96017,2005789,5077,0,0,0,0,0,0,3615587,126857,53209727,0,38713,35803,147221,0,0,0,0,1683169,46371119,3346517,0,2287099,6007,51769,0,10867,0,8111693,7457,4579213,0,17903,2460989,0,0,7127,26083,119816369,0,6469,166827449,230761,694235029,51517,8298163,59467,0,468213709,249257,0,0,0,0,78915007,167879,963607,0,17242399,61687,37693657,0,0,32789,29221,5273,3303347,91283,0,9210121,93529,38783,172027,20389513,0,63781,8527,0,0,79657,0,0,11933,0,111509,0,0,419423,160669,372157459,124309,214091,0,0,0,17317,36887,302236549,0,5393,465739,0,4716823,0,0,0,6203,804523,0,63277,39902833,0,5651,0,35797,0,35636933,7487,4215217,0,6311,1033007,18493,354391,72270241,0,0,0,3165599,451903,148891,16464157,0,2207017,106363,160163,59700691,0,35311,0,25463,17489,599759,0,66406969,0,8179,7589,0,4309939,33461,37201,10457,0,7307,0,0,18979,259459,23203,0,0,17761,12757,24799,0,0,0,31249,0,5693,6529,7211,0,0,32869,21937,0,0,0,161531,0,0,55901,205141,0,0,0,0,10463,0,0,177244729,19501,0,8053,46021,52561409,0,628139,6535847,8893,0,0,0,0,6329,0,0,4871747,0,7297,17077,0,5861,8167637,54362729,0,13567,0,0,13679,235241,0,0,0,5881]),
  (510,1059738365152629650865711017441256875808728069120968136077328823493666213,1389,1398,[0,0,0,51450169,798503,117353,0,52051,142673,68958401,80137769,79939,12918023,0,0,0,0,0,5093527,0,4998869,40823,19853,0,117763,340391047,107377,7949,3338989,11657,0,4974491,7003933,0,37039,89611,35533,141587,0,0,5867,546323,90035867,0,0,3491669,5189,51349,498857,6354479,12421,1911653,875521,3948311,0,17887703,31629107,24877,3189029,0,9109,0,280639,312427,31356223,0,0,19753,164239,0,5521,13624601,174649,0,40993,163481,98869,0,0,335653,0,91297,42499,0,0,0,16333,447877,13875677,0,0,39367,0,6619,0,125269,2501131,51449,103591,0,0,0,20747,19031,16139,54982619,19963,0,10103,23118463,0,26041,0,349837,0,0,1451677,0,726221,27712073,0,0,6009911,0,0,4654099,66083,0,0,0,0,5653,9157,0,0,0,0,374753,95651,0,0,3733021,0,251467,20057887,0,0,0,0,0,289563929,0,2020471,0,6518227,0,1025513,0,0,0,6469,37438057,0,34141,0,59441,25633,16114741,0,76035811,959779,58679,0,13177,5519,0,9439,154619,47309,207469,40439807,4196149,0,0,1081723,13887127,0,4031267,0,0,24329,14591,9547,61233607,53773,93911,112067,60443,0,159727369,6320099,0,23117,6857,127679,26347,0,5334523,0,25121581,7355497,16631,57143,0,0,0,83437,596899,3891037,0,0,0,86693,0,0,13691,150517,15683,19477,14867,6053,38993,0,0,0,28279,0,0,0,0,7331,0,1234603,9907,0,10303,5410703,0,0,0,93263,0,0,0,0,0,0,0,17939,498931,41999,159631,168183683,235273,0,964793,0,4044869,203249,0,26249,8798087,0])
]
private noncomputable def gaps_11 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (511,5154842868677507506616542833626955311090142622442576441981254884119609299,1402,1409,[118088983,9967,0,0,0,52616441,0,0,17329901,2492657,6051797,14146973,0,307589,13219,0,41051,0,18457,15031363,29863,0,8233,36424603,7253,16243933,0,232621,20693,0,0,9749,143513,18223,6449,0,55511,46559,0,7673,26449,0,0,7669,5113,209932357,10151,0,69991,79801,19121,101917,390781,26203,9091,53539559,100937,2394193,0,5487451,97241,0,0,1069591,0,0,0,0,6491,17117,7489,0,463453,57853,7883,0,23917,0,17419,382171,0,0,36257623,0,1369763,37897,21568039,0,100237,14071,2468341,0,0,1106099,0,0,23827,809993,95531,2149057,11736143,0,64153,0,230059,0,67271,6619211,87133,7681,0,0,5227,5315987,3858017,393245497,3862289,674239,50273,1423319,140731,367831,7621,7369,15361547,5569,0,0,5903,0,5119,285049361,0,0,0,25301,124199,11197,5101,6151,0,72617,19666079,0,0,164531,0,97651,0,924683,0,0,10009,0,172709,108961,0,4336481,75787,9001,1767203,14957,71569,0,0,79561,5333,0,2214367,0,0,0,0,72421,118913,14731,0,164239,0,310507,939551,0,143401,0,0,178441,5745251,28859,0,35159,0,856549,646643,328439,444113,0,69019,0,0,0,0,15031,3222059,1033271,7879,0,8059,2756821,224591,0,0,8369,16453,0,177791,9043,112687,950753,16553,0,0,3500383,0,309031,0,132547,93179,74761,78427,0,28109,18121,108347,0,0,15581,30203,5399,9353579,0,20681,34819,0,5233,5581,47591,6133,0,0,0,0,86113]),
  (512,15949999287801693565590787399725035388197962960809441382986162606687699839,1415,1419,[0,0,10739,68633,590201,8447,857897,0,0,38948353,0,167654611,6577,210157,19927,0,0,0,0,9450481,0,49739,45503,1649419,729761,59113,7883,6547,0,110503,0,20878631,8353529,807573941,242273,34637987,76830371,25237,0,5235359,169199,6217,28669,423749,6077833,7331,0,16229,45083,7404829,6791,5857,100799,11549,466517,10247,347211547,0,12659,0,98779,0,41771,0,0,0,1686049,0,163193,0,0,0,43597,104087497,20029,182057,6991,1586737,406739,9157,165161,0,0,3305759,37537,11369,28906117,24229,726371,20849,10114697,0,12149,5409059,0,5443,0,0,1502771,2795423,21587,0,0,0,0,11779,2354311,11503,0,61463,0,0,3320873,26240089,132589,9203,0,0,12953,6569,4603763,323647,0,70549,0,1371647,39623,0,6337,0,0,0,614639,12979,6763,152093,26813,0,489871,0,0,0,0,267749,16363,8539,7937,8171,44171,7477,3765761,0,2765209,95569849,181889,0,54559,0,22133,50723567,8563,0,0,438877,108211,24851,151897,0,0,0,8969,0,17694779,0,12253,192193,0,36017,5821,0,0,231443,0,0,6007,866717,154937,596117,6949,0,5147,0,400381,226649,34319,14051,0,5021,494353,0,0,7812313,0,0,0,0,0,0,103307063,15299,11470421,28961,0,0,303676229,0,553649,0,67829,45307,1438721,0,0,0,134067701,39619,24695129,9666851,165696341,0,37379,41547791,0,0,34833401,11117,40151,371617,0,0,0,189983,12197,0,14243,941741,0,319427,0,16729,0,0,7237,464950363,19597,0,250853,17383,9967,1973471,0,4078325029,10064177,0,75604231,0]),
  (513,1087222427375993674008514262153496419752351363658326171193495466454305432481,1427,1430,[61603,0,31277,8629,54269,0,0,83609,0,282773,29347,0,80231,0,0,0,139759,109885337,65993,0,22721,1240081,2925211,1360753,0,100411,11677,8053,52714099,0,0,41132059,13499,0,0,23893,6101,0,0,123076159,391340113,6917,0,0,192053,0,0,215189089,0,8150017,213835399,84827,0,36253853,0,0,7150729,0,5188969,104597,0,232643,0,4506017,0,4783157,1819157,69564637,31307,7243,708091,0,0,0,10267,74857,5749,431947,0,10937,0,0,76253,34871,0,12451,64118039,11710081,0,0,55579,630169,0,10753,139903949,19237381,65657,547007,0,41887,349753,0,3578383,4041941,83830441,0,132210587,0,13121,259866181,330793,10589,6953341,0,25643,19716293,0,49877,0,0,2924983,0,10259,50753,573511,0,14551,70297,0,621779,0,74257727,0,222285653,11789,0,98737,0,3109541,521831,46811,23825621,0,0,0,0,0,5233,563695547,0,183151,1208791,34501,0,15737,2054999,0,0,5737,0,0,0,559297,0,12459563,272203,8087,0,0,0,616481,3578221,1013477,8141753,0,0,0,19597,0,1244261,126491,0,62501,33071,17231,107282029,0,0,0,5548559,0,9497,83443,1291489,0,320329,171719,0,8760673,23201,170213,9533,1521547,16661,0,0,5113,0,0,0,0,0,10639,14629,6863,0,0,13128721,29059,0,0,0,0,186583,53791,24329,4913539,71353,0,0,8539,11022757,0,0,0,0,373721,0,0,0,0,0,19379,60763,8455861,76123,0,7457,2465543,0,40847,58439,40781509,825439]),
  (514,13717183477826075190536686205243717094357179411932981370533968947911,1432,1438,[0,7388837,0,8951,4686163,0,6449,7349,0,29851,6367,4094879,0,13893973,58073,61845803,0,11801,5557,0,28099,99349,0,41659,0,0,0,28229413,22308613,0,1226063,185363,29243,0,71052847,218227,0,112573843,13590047,0,65203,825332399629,0,84089,6599,0,0,25044233,699719,0,0,0,0,0,41543,0,0,23431,1068203,25537,20362057,658650383,1464733,0,64381,44887,64811,0,145679,1240979,0,39926309,0,3251909,58909,0,26417,28807,0,0,43607,0,156681797,2177297,0,8713,41771,6287,0,63493,5639,145807,2372437,102149,0,3848707,237091,0,38060779,25253,0,0,0,0,7310011,89119,1934299,0,0,1138679,0,10247,0,8219,295541,7121,7499,0,5279,0,71143,9679,0,0,453217,10733,17881,0,0,124021,24691,7079,0,0,0,14891,0,1604651,0,328893823,29867,1260283,97813,10039,14535659,14423,75277,11171,10739,0,88323623,5507,0,39239,0,47497,0,44633,769243,120383,0,16529,7643,692760443,6397,6719,15377,260201,0,491369869,51657989,21773,0,0,0,9689293,11939,1690081,0,3208657,15373,0,907723,214930523,20903,281549,10513,89113,0,8179,0,7566133,411821,25997,0,17569,0,97687,0,27839107,21559,83299,76831,0,886007,0,6863,0,169307,0,0,0,1264387,10583269,0,429899,56962777,6311,38287,0,0,0,0,94953997,0,0,28289,0,1135363,0,369827,0,155423,0,23599,724751,192583,9811,151243,0,8663,0,17903,0,2109979,83311,0,42666667,14579483,14197,17203,2290543,0,0,1520543,0,61099,716731,0,0,8537,806077309,7151,0,0,0,27646921,4331983,0,6679,0,28112393,245407,20249,27961,5261,2054629,61051,5749,0,0,518239,285611,0,0,1682867,2224661,27428353,16083229,0]),
  (515,63593098358666104237441163525699392850949419037368765600418793076008868879319047,1444,1454,[0,20023,2493121,5981,13789,35426221,0,74713,0,126131,0,22751,0,5791,534647,62119,0,85627,39199,8329,826069,169941617,0,0,143489,5749,0,7351,145307,0,0,0,945431,0,0,378149,165599183,4810307,6343,1438643,13729,251768177,19913,0,1127701,0,13136803,0,0,2696279,0,32141,0,5827,522661,0,331141,37189,243101,1097141,2203771,0,213181,1057663,185131,41887,87691,13499,5471,0,0,49103,0,0,9949,16082141,0,0,23893,0,757096099,426804331,0,0,4753877,39439,12547,49331,11933,0,0,0,40849,0,23417,66953927,0,55711,44159,0,0,48859,17288137,5501,7703,105437,0,0,37217,11813,285631,16829471,9037663,853481,0,9629,11411,6469,7283,70423,563413,0,0,516493,0,16573,4401043,18427,574703,3882911,49549,27322793,8221,106273,440731,50441141,61363,30983,0,0,0,0,0,11789983,1769093,0,44730401,19181,0,0,0,1082023,0,0,2489761,0,11617,0,95021,0,9371,0,110437,0,207523,880687,17579,0,0,5813,0,269333,68311,129221,5442361,451621,0,0,37097,258127,0,257281,0,19484813,22907,23279,136714241,6487837,19972691,0,147139,0,236917,196561,9437,0,17659,625409,0,0,4742321,22643,2446529,33667321,10180813,2407903,202747,20089,0,0,0,823447,0,40128289,166877041,147040249,1353397,14797,137230361,18517,12540371,244739197,460813,0,4043173,17623,5281,515929,30451283,0,8520481,433877,495527,5479,0,35051,11329,30032741,2315132128037,0,8941,284131,8423,0,0,862541,7177,9567643,0,0,9137,0,501817,253751,241589,0,18223,22157,44053,0,0,105239]),
  (516,83546873043250112853058390539520987403280726962928236324232780764302354078421,1461,1473,[8839,24527,90067,20347,0,0,75659,37181,12553,0,73237,0,0,0,0,0,0,0,9199,5261,0,6215533,0,0,110651,19973,0,12828331,0,0,949513,127703,9454733,0,14591,0,5897,6553,0,0,56611,5689,0,0,5629079,17325043,0,0,0,72923,48799,5417,0,5035369,14256509,0,54709267,0,0,0,0,26540027,0,0,33997,11287,9877243,9137,8867,104327,15391,0,16937,0,0,107335867,11149,0,0,7549,0,9067,202471,865057,0,0,0,0,0,21125123,0,249521,19612763,468899,254003,1757687,0,0,0,0,102559,7309,0,0,9743,76977323,74941,29033,12841,0,36609373,0,446111,7691,0,0,240655229,92593,20983,0,0,17130433,0,45613,0,1780483,113189,1105519,0,0,73907,0,0,0,182481109,0,977507,0,0,5281,2365271,0,0,0,0,10228321,0,10103,0,19231,8669,80190787,12049,56911,924173,0,0,278343181,28859,0,17240563,86501,55018673,43397,0,11717,0,227603,66949,0,0,994303,0,0,387743,22133,0,16529,5303,28771,50513,167560171,256661,0,243238027,67979,41411,3131483,253769,22799789,7487,38261,5113,138241,189249883,0,22802953,5693,0,12323,0,15077,415159,0,134683,0,0,53897,1225963,40361081,0,5639,8501,273913,23497,28697,13241,0,0,6607,0,0,214964527,34369,0,0,0,89069,0,892237,18313,8861,0,45503,7057,53623,0,0,326354363,33469547,448351,862669,0,0,0,480287,139339,0,1299211,8293,0,20507]),
  (517,126757282214616767011013142073505834672285784822239511272410051234633,1480,1485,[0,6781,9049,0,966677,0,0,0,0,29027,58921,2721811,0,48912839,81883,0,4964621,0,0,0,140339,114797,14539157,191299,5903,112429,0,0,23509,7207,177222121642831,29879,239779,28608421,0,51551,10473403,5202887,0,44171,0,21701,4744837,37363,0,108949,0,0,149215519,148531,720611,0,0,10880273,2224231,89963,605497,2006087,0,0,40459,0,89653,0,1302757,0,61057,5689,14676377,2758247,6911,631181,0,0,332113,0,5142461,0,0,8167,26687,2421641,0,0,148153,1661251,7309,0,372353,0,169987,0,11527,0,54001,759313,0,0,12637,21028897,12501721,14243,0,0,5407,49831,0,20641,0,29207,4524827,0,349369,1952413,74832677,0,9377,0,0,18973,0,0,19333,0,759691,5003,99469,64952221,0,0,3291341,62047,0,1143679,0,0,21739,3156971,0,0,15541,42061,0,0,0,31364969,0,18517,0,0,0,0,0,0,0,0,53062333,0,0,114229,0,0,2411641,22567,0,424729,0,11579,5743,6827,201389,0,7721711,0,0,59140313,7380271,0,5081,0,61933,0,13931,69439,0,11087,28302187,0,51151,29881,916367,10529,3472387,66883,7919,0,94314527,607517,45833,2536813,0,0,0,7993,34721,0,0,3182159,0,0,10316071,3457087,5969651,397337,0,873787,0,0,0,0,104003441,31513,0,0,454109,67883,0,0,0,19901419,0,61366373,0,16231,0,0,11895889,1508459,20023,0,157181,0,52189,406481,39791,0,130099,96557,0,1107793,5749,34141,0,472846223,9203,1473041,0,0,0,0,0,0,6663907,0,965969,566551,0,3900473,12781,67189,0,0,1681091,5763553,8747,11833,2977753,280160123,0,9413,0]),
  (518,5179062202164502282769706564477566727703110299913013718650519996348413008808914891,1490,1495,[0,47137,0,0,403831,0,25163,34301,0,449381,1867709,0,0,12739,0,551689,0,0,122267,0,170057,73291,2920579,195527,0,0,7193,173249,1322689,262833887,6793,1334407,0,0,871993,118259,0,35677,11059,0,0,17977,0,12259613,12973,0,59557,14447,53777,29473,0,1876327,13275953,0,35533,32983,241663,0,6521,33519539,6827,0,508531,63377,0,2243669,271079,0,297019,363959,100390541,6833257,0,42953,0,0,7159,0,0,0,756881,0,0,211801,0,0,13471013,9774899,0,0,5932363,7405677857,159857,41959,22725341,3112267,9241,78901,35923,190633,0,0,0,14009,87299,6221,0,0,54163,804073,307071491,238103,0,166667,0,0,139609,0,10939,0,6748309,0,0,60720119,7649,138470401,0,198426793,44159,1194923,71713,0,2449901,0,25733,0,20006717,0,29101,1351751,0,104789,0,480815297,0,0,629819,1909927,71027401,7681,15172067,0,0,0,0,681407,138797,0,0,63901,440983,3781829,0,516127,0,8513,291901,25368883,174017,0,142789,0,0,49297,719683,7793,39671,13789,0,0,2670797,0,186311,135787,2938927,296503,7457,1065073,0,26669,0,0,0,129671,16333,3647921,1038497,38959,32138573,5843,6151,5197,0,5227,0,16693,0,0,27073,0,61681,224909,0,19582097,0,81527,147927019,215531,0,0,105967,183775307,5021,21587,3955447,96281,11519,20656873,77687,9508991,0,180949,0,9377,0,111697,143159,5483,237523861,29633,77137,0,0,106441,0,0,0,0,258299,0,23669,8111,13873,0,1837097,3500941,5531,36290789,10937,0,15737]),
  (519,91699296345714742148047123510387600750163027001557687186069520987415060853177,1506,1511,[68113,205151,682733,0,105537281,68087,281737,880211,0,46237,68443,230729,12674969,46829,451663,787999,424727,19163,72889,13780817,0,38351,2152433,17987,0,3676091,8713,0,142799,22643,174079,13883,0,12413,1463503,0,13933,0,30727,0,2352073,1860509947,0,0,0,0,0,21991,7543181,51487,271363,122489,550721,6053941,48420299,214351,16551767,6763,0,0,1151123551,23773,0,0,4827989,0,65119,64667,21250589,47491,33427,0,0,664949,311827,31153,1118837,476381,760079,28351,152077,0,44797,295187,25583,92699,0,35317,44111,0,0,0,0,0,5839,241597,143687,135007,1233721,0,0,39113,39859793,0,0,0,12239,0,57503,0,0,0,0,5419,0,0,0,0,0,0,1332251,79901,87721,0,5107,10079,0,15603319,16144861,0,26930987,11779,87210619,34949,0,0,204913,9467,145589,1627147,147097,29221,0,59113,0,5531,0,16682543,389231,741563,3202687,0,28031,144731,34209629,55219,0,22027,9677,0,1981212577,13001,562427,69233,238531,0,601763,2697697,4882697,191689,2013019,57313843,0,0,21988999,0,1719967,0,0,273281,19423,0,8263,0,0,0,349483,10067,100169,1738549,1701647,0,99469,26881,35879,0,1036913,13339429,6173,0,22271,0,0,0,467853731,562021,4846811,0,0,0,98323,7489,26000773,306707,148171,0,17981,0,245844073,7757,5323,0,5023,1563409,88223053,408117019,120823,0,439577,777011,17567261,0,64591,19079,5647,0,0,0,0,0,5457931,479239,330469,25873,0,561983,8002259,0,36749,0,159779,3212593,0,0,2719117,11483,33672577]),
  (520,10828185414092154950681878084758976634629188678995953613811104932269810573529,1517,1520,[0,61295327,421331,17903,6671377,0,39233,16418371,0,0,13807,10687,8923,7145239,21863,0,0,6791,0,0,0,16033,96661,12109,50909,11633,63419,0,0,0,3791339,58956803,0,0,15289,0,15121,11311,30259,0,7541,32479,0,0,16617131,13477,29753,0,1883393,0,216751,23327,0,0,7079,0,0,6247547,0,0,0,0,0,11689,0,380978077,0,30931,152203,0,13879,0,165079,0,20219,0,26305547,4353301,0,1457161,121439,597539,0,0,12479,25229,0,0,0,103577,0,922881083,6521,0,0,56186903,0,7649,24469,0,0,0,39079,131832847,0,0,0,0,0,0,12253,0,4705049,9343,1429837,0,31276283,3146879,0,0,5222671,4000159,9733,10937,91253,0,0,0,1258667,225479,351749,17569,0,0,7789,106621,0,0,0,0,12379,18913,17201713,0,19553,76049447,937627,99901,6199,0,337369,39278839,0,0,47309,22189,90197,14608807,10987,8387,535607,0,125117,0,228587,0,28439,36107,0,6464111,86733739,2861161,0,29542351,0,2551823,5099,16421,69067169,400711,9015359,128477,0,134683,20357,20513071,139273,0,12289,5153,0,831967,252887819,7643,90971,15889,536633,25999,0,0,0,1420847,122161183,52110931,42047417,3102661,0,8820473,8140043,0,0,18719,0,0,1189901,54617,0,10223777,10931861,10667,57527,0,0,160639,223367,0,439409,0,0,10859,52433,19489,1701017,3275479,10060423,426499133,12497,0,1696801,182687,5927,105449,6361,284153,22578293,140963731,50021,10739,0,10429249,23857,0,0,73529,9679,56333,79087,5119,0,0,47507,0,31421969,95239931,63106951,28666571])
]
private noncomputable def gaps_12 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (521,13508112988526448523197814743672932558934577628198054092754384336867,1526,1534,[0,0,0,0,275773,0,17033,26209,1100773,62398723,0,155177623,24359,0,159977,6883,165290579,1103629,11351,5733919,25037,47653,0,204023,6221,0,55468913,93343661,0,7548157,5839363,8669,36529,31051,0,46061,0,75175967,5333,941055527,10145999,0,142369,28530583,17019161,0,0,74383,15629,6133,24933653,27767,0,34261,1333181,0,202613,450581,6131,5291423,0,0,497257,601031,0,0,99991,59719967,0,0,26054989,2164609,99259,4268477,0,56311,7681,0,5514007,0,485137,5179,0,46229,0,937229,146681,17293,26399,6268663,0,0,0,8807599,10382263,11403383,8453737,39317,0,166157,0,0,0,0,353526391,53917,6220927,0,0,0,0,7965403,0,0,36257381,165449,0,23063,0,43189,0,10169,17539,0,1476109,392911,6705227,31337,12379,6961,5669,5501,49943,442699,56222717,0,27618509,750857,991817,23394689,0,1991797,1019873,336551,29007877,32059,53556803,0,767909,89064083,0,1897099,0,124447,0,0,0,1027969,0,96643,0,263063,382511,16466741,0,301333,383573,6287,121553,15817,827779,33827,0,8329,0,91784941,9221,6547,6073,0,73869527,1117943,71849,158815693,6865351,0,18859,1224703,106669,0,0,9467,332567,8009,35963,242731,962431,0,0,2676407,0,8171,0,7177,10711,0,7103,36319,0,0,0,0,0,0,0,173429,112481,0,0,936557,14633573,139981,0,0,187597,0,0,156727,1263187,5297,6756851,116911,0,0,13751,0,0,0,3409529,932447,44289043,0,0,286687,2998663,0,9323,6079,0,0,0,15313,0,0,5639,0,153733,2852249,113273087,0,7213,0,0,0,0,70351,1745813,0,0,0,0,7367911,0,0,577627,1321363,0,29867,23424077,1070417,29077,206369,0]),
  (522,8853114025562685075915385108698634789237890876987009376177099194750464411,1547,1556,[0,14831,86179,373211,4774267,0,5897,5387,0,373621,0,13271459,4653827,486643,6301,105229,0,225921497,0,72467,177677,0,0,22877,85884023,591067,63361,2335321,1439017,7309,0,0,1615777,71411,43517,77922811,149077,882289,11863381,340297,0,0,5059,0,0,145088533,20357,0,0,0,13591,0,0,0,0,6427,7681,92077,14947,1062847,11251,20490983,0,8737,29033063,90511,0,28411,0,647033,2384689,0,0,0,0,0,16361,63697,0,2373691,7019,0,0,190207,7753,0,14779,0,14321,1019467,8445677,42569,25583,0,0,204009277,0,0,1535939,118873,0,1278209,6823,12071,7873787,0,0,0,6719,7717,120349,8179,2664127,2186791,0,158077,605953,0,22669,0,716404589,195367387,0,1744927,2015269,5153,23369,442829,0,0,0,336397,1025459,1874441,0,265567,56311,0,0,28933,0,0,1791563,81553,8093537,0,0,318127,0,0,6449,131245183,5737,412081,0,0,0,21701089,50207,5021,20029,6101,642853,3653057,323567,399863029,0,114473,0,434141,0,1032901,30853,645973,5087,34337,0,16091,460951,227207,130483,227153,0,1162897,346943,31407511,1124551,12831619,10337,880427,5167,48821,0,98323,0,0,13723,0,50033,0,277297,49057,0,124847,0,38651,11407159,0,0,30984973,13799,1332127,0,9479,2501003,673441,19531,28275967,3424711,0,0,0,0,128629,0,247193,0,0,449249,60623,158621,2274463,57367,13787429,118931,73613,68787293,17761,0,7549,7937,0,67433,537709,0,324619,10657,50651,14177003,3235751,6302081,1427143,58404139,0,0,0,465151,1412419,91423,0,0,0,2636279,0,46997,1365373,0,0,0,121951,0,9843877,980599,0,0,893029,35423,5227,6376969,216703,49627]),
  (523,109688894539417262299397589851651584859752534646629676398585654367210936266531,1565,1574,[5471,26003,43789,1390757,0,0,0,7591,682069,54163,0,0,1218454283509,14887,33623,55260103,7219,190670999,28362317,0,199037,23833,0,21019,2041079,0,0,0,17491,0,0,840979,12011,731243,13859,0,0,6540557,4045721,0,664133,17099167,0,1916179,71329,0,363529,61609,6287,0,47333003,28387,13297,40279361,2884351,38567,175261,52813,10891,1434991,1603051,0,0,489133,0,0,0,0,976849,0,319237,291521,0,0,0,0,9721,41047969,438877,0,132623,8543,23593,19783007,12689,15817,10061,0,51304511,9929,0,2472061,601457,95189,0,34949,0,0,0,4741991,967139,0,425857,0,0,9293,0,285722783,9551,0,0,0,0,113171,8573,0,7529,136421,54217,108351899,0,237233,0,0,27809,18049,0,17203,0,19681,5281,19259,22769,47137,23081,0,35573,5393,16979,0,0,53113,41020277,7129,0,8999,33211,0,10867,576473,0,1442657,95107,23431,66733,0,43451,0,0,0,12301,0,77081,91499,270342131,0,812363,9241,273971,0,0,320713,0,5807,8225207,0,15218857,1053082099,0,0,121291,0,0,0,6698501,0,0,2659637,21017,0,0,0,393181,0,522191,0,353011,11234243,236449,0,104383,0,12157633,2785873,2346821,5987,0,30841,0,894709,117331,6886937,110753,11587,0,0,0,0,9011,0,0,20997139,0,8093,0,11047,19387,0,0,8627,35262853,1468277,53327,0,9151,48487,2080927,16103,47269,24709411,0,6782683,5507,0,0,39129791,0,3927073,26539,22817,17657,0,0,240763,914269,1663397,554207,822347,0,1558387,935071,4536047,0,137273,94343,959467,0,0]),
  (524,60482926765728908317238427151822642833354521761374919624997275148163982042385837,1581,1588,[0,206951,32646763,0,0,75289,0,455003,222568501,0,0,5021,1434691,15683,0,171341,21497269,3561253,17837,6373,394733,31699,7349,0,32783,0,97879,0,21407,9887,5639,0,0,0,2307637,3692737,839227,5941283,2754949,0,43511627,0,0,156941,6577,64333,0,981527,228883,49886383,4438111,1095067,0,185831,7151,22825909,0,0,0,0,0,223831,2334107,7901,0,794953,39341,34794083,0,109211,7741,0,0,0,0,0,33923,144779,8699,6083381,6653,0,0,57331,0,36887,820223,51031,376667671,0,18593,0,0,0,0,0,11161,6089,707341,0,0,6257,2226227,337213,114221,12659,15121,0,0,0,8629,110219341,0,18793,45863,0,6054229,15991,6053,795097,10753,18749954507437,39103,5410511,0,0,0,5857,7477,0,0,0,135433,73910297,0,828277,0,0,0,155327,0,0,7219483,0,9319,0,29153,26237,0,0,43787,17666491,0,0,1190011,11887,0,0,22717,9810007,17023003,5333,0,2241299,0,98911,6092693,125527,283501,146389,100779709,1230373,0,0,214657,0,772349,0,0,42863,0,6949,6646247,0,59390557,159023,1280023,0,183437,0,0,0,0,0,412627,116841563,35317,5233,5563,5608451,330793,77351,384277,0,337361,0,0,0,0,695687,0,5663467,17729,0,19081,0,0,0,0,6469,0,21961,759923,0,37663,8209,0,0,21419,7348379,155009,0,129061,0,0,0,47111,14983,116381,238967,23775211,0,25732979,52609,22817,0,17747,0,46309,5521,0,342155189,812359,29717057]),
  (525,114106836835005359299397921910906985520061298248509241485554351337041946775439,1594,1604,[50147,0,2215943,1650563,1172257,38729,0,20842673,3652163,8627,7933,9043,42857093,0,0,877411,31241849,30661,175389791,9103,5563,0,14561,0,15199,53323,0,122393,8467,1080173,0,16349,0,0,0,108571,30971,0,0,513829,17239,112481,0,0,0,73727,7789,20090341,11273,0,44053,25667,3297907,691463,13100561,4207043,0,6053,10333,0,21683,0,12503,1698799,815351,1651571,0,0,0,238086103,24100799,14621,0,10831,5333,7309,0,488417,0,11213,0,55364711,0,0,0,16673,5261,5779,6101,2844067,0,0,15797,0,114407,2472961,84319,3713159,41903,8101,11362157,0,17749,1547521,36832451,0,0,9323,301363,23593,0,0,0,0,129919,5323,5189,0,0,0,0,31751,328519,15083,29167,185309,0,10223,37987,340903,8623,0,26683,25663867,7129,10781,68947,88411,0,0,52177,249600887,0,0,1076359,0,108643,0,0,10513,2187727,0,1579783,29917,11351477,0,58313,0,11423,0,0,9170649199,126713,0,46099,48947,26513,843763,0,0,27803,146849,0,0,11789,4040119,16419511,9533,24806833,103333,184087,16410893,0,0,14772467,0,11279,67932077,21059369,7817,51401993,56501,383983,84317,0,0,0,16411,77557813,12269,42983767,0,5827,17469679,0,0,5147,4064107,58699,34301,0,17449129,12037,0,37781,0,0,0,8199571,0,458879,664973317,6521,23159,63583687,0,0,0,0,115987,0,581263,42197,0,0,26617649,214211,231809,14879,0,38476519,0,0,2909279,70937,0,0,0,5441,77339,0,244429,0,78190991,0,2520779,1843607,0,1133897,0,0,0,0,0,0,15737,0,0,22573,10837,0,0]),
  (526,466405214777404460477169276447095926831878380792596715217458287895621053606927,1610,1618,[11717,5399,0,0,5021,8011477,21174677,0,138239,7243,17489,62627,0,138144577,0,122234831,10487,29647531,17987,2714389,7703,0,0,175103,37195793,29927,555361,0,0,60077,61673,74047,2941711,0,14009,8821,1783373,65183,13597,12821,305803,5011,0,13829,113021,97651,0,11351,5641,184571,0,0,8383649,0,208001,3240581,11511767,0,400723,994447,796853,0,0,0,241067,37049,0,87511,13297,0,1090589,2255119,14741,0,167249,97050073,532951,2834921,0,0,0,0,19571,6781,5039,19031,0,1686511,0,13109,480047,0,0,0,26881,0,6279859,15299,410117,0,11863,3763027,0,32323,14831,0,0,108223,0,777589,0,6199,20636327,2095987,0,740461,0,0,0,0,0,29827709,0,65801327,377287,12739,17657147,121271,533453,68111,51151,19819,415069,0,570373,2533429,5413,0,58687,426761,0,0,0,11633,1396687,6481,0,1732597,9221,1072937,0,856799,0,11489,42923,19231,0,4754669,0,138836377,0,39047,5387,0,70271,0,0,0,0,4151347,0,0,12269351,128021,0,172283,33209411,9091,0,0,0,0,5189,577517,0,32257,56501,41941,0,1019717,0,30409807,10273,0,68917,0,350257,60139,433259,1262411,414643,0,44701,0,0,10936669,2930999,2500339,43207,0,1095461,466573,11059,2504251,628057,150883,8443,9547,157279,4000993,0,0,165857,5527,12791,0,11093,0,8539,0,486539,23789,22271,11104273,0,0,6287,0,5279,0,0,408763,10231873,0,0,6871,1717627,24029147,0,0,0,54833,3292769,2112013,0,188061287,2818729,0,27779,1874177,18077,3919543,13721,864449,120997,0,0,55331,0,0,0,0,36217,0,0,6189419,0,0,47791,0,0]),
  (527,1008235565861122994262367511626103447915044495062674465461939248838566086181343907,1629,1633,[7349,272911,135427,0,4909183,15077,25261,0,58153,0,0,5519,81352741,2570599,545497,3708301,352483,0,7723,5081,0,14449,0,5023,0,53034599,24851,376891,0,105263,0,1414943,9137,3638513,0,3243739,5022067,0,0,3401317,6733283,590669,27449,4241411,9431,0,5147,0,0,0,1180987,0,0,0,65647,17033,4991159,51047,255019,0,42227,16902289,0,16189,1036531,10193,2592901,15889,0,0,45131,37201,605257,0,25376959,1643501,0,13649,0,89477,0,0,58147,688729,0,1338781,24427957,24049,252223,0,0,94477,1001721527,3600361,18311,255869,6212561,123989,0,0,15803,44353811,148139,8011,32603,1102429,0,0,43331,64663,0,4105531,14767,0,6779,27457,5801,0,0,8297,0,32887,0,0,36013,46023547,21601,7121,6317,10259,53857,10313,173099,0,0,0,0,11098457,0,0,10939,30271,2737061,45656293,20063,0,75587123,0,0,5202793,9646649,10567,0,45827,2290091,0,13999,0,844243,19207,0,0,0,7477,0,18713,62499187,0,0,0,246317,5507,0,1179907,1964659,0,2706097,7753,0,17981,201889,26723,0,134677,25373,57529,119232661,43840187,42643,16103,0,0,0,0,0,14627,586951,14653,110073071,336225941,60317,5021,9024209,201281,19139629,0,58169,0,0,11489,47279,1952123,0,9209,0,35531,0,15683,0,10847,241739,0,0,20389,97861,8147,16063,8269,1024633,665527,15307,0,0,14897,15919,0,28797547,2705761,39227,642373,0,18993937,105229,0,0,10391,0,294793,274347107,2064929,113706083,0,1313579,61837,0,6563,1016783,977849,0,0,0,0,0,57977,1205459]),
  (528,1609931317160207202768007664793041252794966888348771937616634458742347276881,1640,1651,[0,0,0,0,0,0,0,0,22549,2227033,8630311,79039,0,5953,39157,7577,32051,0,0,0,693103,1231073,0,326593,13907,6553,0,18367,2292737,0,33414107,1969069,0,13001,404779,0,1032319,7114039,3132119,0,112967,0,115553237,495371,102293,197033,0,0,403097,365773,28879,0,0,251491,32194517,2525647,0,10840433,1227847,5493738251,7937,0,382777,649471,0,0,45427,0,218983799,0,13709,29429,0,0,0,0,475681,0,65213,151483,141529,10463603,111191,16427,5527,0,0,20047,7369,0,8821,0,17509,7243,3471997,276443,378901,0,0,0,86771,1193399,0,0,2013391,940031,0,5323,8387,0,924139,142123,0,8893,1162943,116381,70079,32191,0,279551,0,32475137,21193,0,0,471353,71241979,0,0,922973,220301,0,0,1219793,0,45511019,10253,0,261787,0,7877,13009,71191,0,321031,0,5563,112181,52183,13183,12241,60662779,0,418601,0,14867,9518407,0,172031,8269,1618891,12611,0,4340299,0,68477,38569,87643,44017,15541,3773411,13921,0,0,134089,0,6337,0,0,12637,154247,136460957,2691659,0,595873,0,9127,65203,8641,0,0,4453781,10937,6475897,0,0,1966583,0,28088729,63127,167611,0,0,13904281,0,86501,112069,0,179317,0,0,0,467417,0,1868107,73371799,0,16007,32253503,1224239,5471,0,0,32537,9311,759959,92237,585269,24733,373463,0,631583,0,18371,15787,10667,0,0,5273,4870427,0,442097,304751,0,223229,0,40343,0,7237,1427221,0,259829,307187]),
  (529,6494944054916963557428567765036304975429194149376370097074599542491,1656,1662,[0,13163,0,2619973,0,0,9859,0,29017,81031,5197,45747827,0,27409,14753,58217801,0,20411,42641,12569,0,0,21139,55907977,1647871,221797,7829,0,0,17539,1161037,0,0,9221,0,0,0,0,0,5783,7807291,17207,33997,4169603,1192517,72715333,28493,0,170697427,0,15527,59243,83937457,1801691,0,0,48799,84947,0,0,9241,0,190027,19531,7499,0,20849,2772697,70036201,0,48163,30697,6579379,108883469,94651,0,0,13417,0,117539,139991,6047,132233,0,0,0,0,54394799,1155107,801701,0,0,63419,0,0,486203,12829,160387,218509,1093177,0,34583,0,22021621,2892887,0,6830297,142575089,42491,401407,28499,0,4996709,2589443,0,1012399,0,8747,10061,1512547,2978299,0,57527,0,0,0,437290459,95170013,9677,62273,0,0,9295207,17471,21467,0,0,0,16599113,0,136026859,2278093,25601,0,39301,0,41377339,1420831,34511,0,25247,0,0,4043527,0,5099,118211,0,420319,0,3455141,0,6229,0,82763,0,0,0,20963,19259,855693547,0,44927,0,4717547,0,7039,12043,0,0,0,12391,3872807,12601,206351,0,200351,24684701,16879,109169,140518517,37377187,51599,50662237,38567,2823254507,0,6263,913739,43591,0,16703,663581,1273033,0,0,0,9803,0,230387,0,44203,0,5119,0,3908893,9587,2108077,159013,0,117017,215653,0,20233,0,45017537,1143943,129737,0,0,0,0,87359,0,12959,105997,192239,0,5613929,24179,0,0,9513139,0,0,0,25849,0,0,605893,0,0,10259,9836707,185167,74713,3764759,0,178301,0,17359,17403731,6607,1057033,49807,193393,65986559,0,6841,0,0,0,619279,3585941,2948009,0,0,0,0,0,41399,0,408607,9063547,2961053,1070843,0,12619,60493,0,0,10861,152837,47718809,0,0,319729,0,398627,11813,0,0,743373901,44189,3786829,8900293,8893,30881,0,17609,8338667,22877]),
  (530,421993057317570346579731665516632112767682184287088806509722086403891226883,1666,1675,[71363,85177537,311299,0,149801383,21613,0,95076467,634573,0,0,0,0,0,0,0,0,14797,6007,0,9949,0,0,108739,24133,0,0,23401013,12451,0,2303251,448537847,0,0,37643,1095349,9547679,13613,0,220206031,7190423,100823,0,7669,0,0,0,0,452611,285289,0,28484221,10223,19973,9907,0,0,0,0,0,24017971,0,996847,59393,0,39461,34781,651853,298261,36683,0,0,1122133,631583,0,1384433,24631,8513,89658043,2701009,25667,0,27917,0,9257,0,0,14951,2426279,44537,505313,45677,35543,9553253,3586399,33391,15348173,107171,184553,3939379,0,0,999959,10343,331031,102420169,1484001565687,629137,2830837,299011,5375977,0,3047483,0,0,7759,0,56951,0,164429,0,0,0,8291,6912497,0,0,0,0,980431,0,0,11719,7097213,9474571,20211007,33417731,16001,0,0,23178919,983783,0,9439,0,0,882139,145463,5839,162499,26489,0,69739,410899,0,5813,5471,5147,11491,0,5511299,0,0,150265001,29411,0,2262367,0,194683,0,0,0,1085809,8837,0,20719,53902697,0,0,53642441,0,0,0,42558223,16149869,59699,3518329,0,0,9929,0,90731,6067,258697,30949,134478367,0,0,221807,25847,0,38921,63377,0,0,510457,0,0,0,0,0,21587,31249,0,12113,20019221,0,0,5099,0,14551981,8484689,218397013,0,9601,23021,100193,0,0,2765053,222601,0,12541,111031,0,0,17909,945457,45823,0,0,63353,0,6703,0,0,644143,1004677,4092343,0,11131,3240099679,49669,24733,0,1150717,0,0,112067,0,0,10853,0,369361,0,10127219,5629081,0,0,0,0,0,187133,0,18541,122509,21023,8616373,8389,16427,0,26157617,0,7817,2779277,11617,0,83833,0,0])
]
private noncomputable def gaps_13 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (531,369015772843301866383625920287439794359476506596808469368719930935163,1681,1686,[0,0,20903,0,172541,0,34883,230819,0,26945929,0,0,0,5247889,24180487,50377,1282627,5717,1831877,0,18367,0,20183,0,0,0,12791,3198581,0,218809,0,0,0,36943,23358551,834893,0,0,14327,0,1648837,0,11443,0,0,375251,18061,55381,0,0,102433,0,0,115309,655273,0,0,7793,17333,0,0,0,1570637,112568503,0,0,0,0,0,0,0,0,39901,0,17291,0,109961,55808009,15923,9941,563657,0,0,0,1003049,0,0,0,142057,14033,0,22901,60449,0,0,507883,0,0,0,5969870929637341,13685093,8969,1082491,58391,0,59447,10091,0,187890041,13999,4308749,0,0,497267977,0,114769,7901,0,0,123059,5653,0,39227,0,0,29421593,0,0,0,979177,0,21017,46523,145897,8757127,0,24317039,642359,0,0,0,28697,0,0,103811,24441083,0,5861,1095461,301927,10459,24593,5393,0,435531227,15155839,321821,72661,0,0,494407783,0,26209,26203,0,46021,0,0,39603661,5419,0,0,7349,519919,28927,347297,16574017,29339,77417,49477,43600133,0,80713,21503,0,0,286711,0,0,1410757,0,16561,11321,0,7079,3586757,0,0,8999,396413,57123643,3587429,5867,11047,5099,141353,192971,31859,0,10949,0,1735771,6211,1102169,10319531,782393,0,5623,89209,0,20873,647641,5023,0,0,886019,0,8879581,31159,108803,36787,212161,16091,0,0,0,1020137,182579,83003,0,10101167,46098889,0,1484051,8693,19087,841327,7717,11279,9571753,0,7177,1839953,82939,29243,0,55636811,0,1625303,23376767,0,6889451,7213,0,0,30838351,827501,403667437,3411143,240453443,29130727,0,6187343,0,2529473,0,45659,26672279,0]),
  (532,318854706603061640814433504704889614232859011421164927174405069599128238069133,1693,1702,[0,13759,20183,0,61651,0,0,2329031,0,0,0,5021,40872053,0,9539,7514449,279334897,2064527,624089,0,0,0,1575677,0,0,2666051,0,5039,29782013,355913,0,0,0,0,0,23869933,0,23311,8819,17449,0,265871,105953,79153,0,0,0,0,0,0,125509,7591,9479,0,0,0,0,0,0,28879,53451487,0,0,109814099,0,799543,0,8702843,193387,12149,0,90481,0,2467783,154211,0,276293,29479601,11069,240473,17839,26539,81782203,64633,0,0,14424539,4790827,0,6252461,6373,38351,11227471,0,0,0,6211091,0,9043,13948939,4516573,71039,7559,0,28418693,6494021,0,69911,0,20023,304771,38299,62351,385223,0,13177,5827,0,9547,0,0,0,0,13127,66449,17151217,1709863,0,0,6173,0,0,268547,364193,0,0,0,6091,105277,0,8963,5273,62914231,288649,52391,19289,25347169,6709,0,0,577483,69997,8287,65053,0,472691,2392811,0,0,0,0,0,0,239581429,6537169,0,450809,0,14947,18679,2224457,7411,119057,0,71987,0,107379829,0,2702081,22573,0,6803,0,46349,0,46567,285559003,0,0,4487177,5456791,0,35393,0,0,0,0,5879,0,0,104309,798319,11173,0,256876589,0,0,5569,0,0,0,6975379,0,9486167,0,210523,7719773,1055609,467897,0,0,15241,0,454921,216071,1051499,4671193,19553,0,5521,420731,28187729,25326127,1077707,5717,50387,1617043,0,132137,218149,1263803,0,225779,0,0,0,36433,2295971,0,7019,116731,5581,237250103,0,0,0,0,0,0,0,39313,125243,849301,18289,7481,11897,0,40099,0,21011,12729839,0,0,0,24133,33203,11811953,0,0,11654381,0,27795451]),
  (533,4245568274237555506197560561353860020305697565198068174642131881189385773383735903,1708,1712,[15287227,21839,0,13518473,133079747,34031,45503,0,14401,2153887,11657609,12119,957520841,0,5689,25733,0,0,12107,631529,0,0,0,1619239,0,0,0,10567,0,17203,4862581,0,12161213,16547,55473347,9311,0,0,0,0,0,146359,5849,608749,0,0,1534121,2970629,396031,5227,71861,0,365557,41017,278687,293502683,0,0,10301,25849,4063369,5119,27681421,130657,0,0,873139,60110207,89273,0,36341,439919,219787,0,0,6337,0,0,6067,770641,7823,0,195359,4907333,0,46663,0,534283,0,4346647,0,37897,0,0,0,0,2801891,0,0,450391,8147,0,20407,0,79531,832265969,28603,0,8819,4957399,46301,0,0,6277,0,3181727,0,77003,28163,3336941,25014091,5893243,21859,0,0,35291,0,54713,8527,0,25349,126019,0,54773,0,0,1530149,0,11099171,0,15349,79968059,10719853,0,352637,0,0,0,0,16110287,51785497,1219913,63299,0,0,13421,0,57457,0,7013,7283,15101,0,14633,0,41579,25338353,0,0,1096553,1783699,0,0,3786661,0,0,0,5438177,0,0,0,5581,0,5659,11483,14364859,0,6833,0,14519,672209,5197,35317,31123,0,2549359,0,0,88379,0,1646719,5323343,17669,43997461,7937,16787,2822917,746503,13799,0,0,31319,0,109121,0,0,0,0,59723,0,0,685093,0,0,29023439,246428087,0,21795517,1372849,192271,0,552493,7883,31727,0,0,5081,11527,28693271,35117,51853,16699,0,22777,5572081,1174441,118673,0,10559,0,159541,0,89849,779993,0,1207606319,75689,31181,13297,0,12278537,3379127,0,0,0,0,47149,38039,0,0,0,3348999671,148013,4578179,40672859,84509,9791,863017,9239,19199231,5879,1333841,870283,8293,594989,0,0,528401,3475403,0,30839,14897,212579,106979,22271,234343,87103]),
  (534,848659843427216061000498484365593456766530169052594155710291533721494971573062857,1718,1727,[22381,3464827,11519,0,14537,0,2919757,151603,15077,2800139,10571179,5871461,1783883,9013,0,68927,30197,12583,0,20089,95383,0,0,0,380197,0,22091,0,26029,0,2108983,0,5591,0,37159,2876761,9133,0,142873,14249,0,13751,420593,349963,15568313,5231,886367,45677,74827,0,0,135559,0,0,7589,0,47947,0,215059627,0,0,5282729,0,37549,0,0,57737,0,0,152617,5641,3594623,27581,1156079,0,1296689,0,0,47501,0,1169149,0,372023,5147,18347051,0,48413,14867,81976981,0,0,0,120577,268823,12409,10427,84563041,7411,0,2718337,54647,0,0,0,21739,21499,0,0,8693,0,0,732097,0,79967,14411,32141,809143,29437,0,17509,418423,111465461,0,272971,1819757,456557,9689,252583,98227,445967,773693,0,10247,91550957,114689,0,21061,122501,9421,964219,0,88771,6269,752201,52529,753569,0,0,0,0,8737,0,0,6582551,153469,0,0,93559,0,21139,45926827,0,0,0,0,0,530599,6569,6257,40849,0,688661,35447,20359,0,134047,83987,23767,78677737,6599,2392183,6091,0,0,23053,42979,803447,25537,0,0,0,363611,0,95632501,0,355321,0,5281,1762297,0,0,0,3521633,0,70199,0,302022199,0,750983,0,41077,0,13883,16280029,0,61121,0,7879,0,9923,853547,183259,7741,0,90017,33119,325133,6353,0,14011,0,0,45697,8420413,14765063,3325327,0,1333271,27437,0,1127249,180811,9059,0,39733,61333,91193,1727771,0,27739,49891,0,62698169,759673,10895939,23761,202183,0,0,0,0,8025679,781043,970457,55049,0,0,0]),
  (535,863604714259346356277036097099558014539747954042635398952102645899220300009502327,1737,1743,[0,33331,0,1639613,0,0,9551,6055849,0,92863,14029,0,831037,5450101,8363,0,0,0,143291,16172539,1160161,34723019,60209,1427749,0,23011,1213151,82471,89779,40933,0,1948867,121357,0,0,0,0,672043,71081,0,27337,0,5741,98981,0,0,43103,7321,0,128981,0,29063,67607,48239,11499647,6007,276629,11047,0,8011,38201,5717,69661,22097431,901717,13367,362059,0,0,87803,0,14334143,0,10333,9521,0,0,0,0,138093433,0,335347,147027103,632393,6143,0,27222137,1793237,7901,0,257407,5659,59743,0,6763,0,0,20963,40031,32869,3933257,0,17093,135469,6131,2839757,14207,17981,0,61565837,81239,0,15031,0,25087,6301,0,35203573,0,40175521,0,48731,0,16759,426691,168769,139313,140443,349093,7349,76231,30971,119389,56167,0,0,14143,0,0,0,19624177,10007,0,0,13553,0,121621,0,0,16692211,23929,1422937,1000931,9401207,13907,0,770179,536593,0,0,5843,0,106637,0,25500911,15446287,201329,128599,6705617,0,0,11681,0,0,15737,237379,0,0,385261,0,0,18401,578407,299711,521929,65111,0,0,0,0,0,952547,42773,4002389,35313253,203311,323243,5651,0,48661,11941,17483,48869,38891,266417,639833,193009,0,6089,36968093,0,0,8431,0,530533,0,1995311,9829,0,56993,0,4010371,21341,224940281,8971,843781,20347,6173,0,65563,1118565043,8641,0,0,0,0,5569,0,6553,5021,0,0,0,0,337291,0,0,30389,465089,1481377,63014459,7873,0,0,16862509,2396243,10477,370169,124703,4706917,213791,3227963,233267,81001201,0,187325647,1991653,370477,67837067,1861187,15473,0,56326397,214740401,374009,17267249,10139,0,115001,870731,13567,0,99767,0,0,8429,0,1754387,0,49501453,82361,0,0,69193,334511,374741,0,10463,18587,17657,25673,0,0]),
  (536,17604022793330560675549134375194924312834492706869602525960804404411310649,1750,1759,[209809,454547,0,9151633,0,0,54101951,0,5118017,0,1249489,6053,225931,37695583,0,0,36466561,4263803,5072939,0,374089,0,1240831,0,0,0,1120481,0,208739,23929,0,0,0,0,0,0,16928833,1485877,5437,0,8489357,8317,0,292021,0,0,31247,0,250049,60679,10597,92957,425035733,0,0,0,108883,53069,0,164587,10015393,3797951,11273,634493,0,0,2419981,7253,9967,0,4213679,0,0,26321,0,33343,0,18229,0,0,7577,0,0,0,511519,172973,9151,130927,7759,0,8543,32323,0,0,7699,11551,11057951,0,0,0,0,5464579,5569,185710451,1303613,0,55849,0,0,0,16981,11677,6016303,9371,11882707,7589,5923,18523,0,5479,16963,122719,0,22541,0,0,6007,0,1008043,59621,0,0,82561,6491,0,0,525137,2749717,11807,59333,0,0,0,0,1253336879,0,0,146021,21661597,9101377,520073,101398873,8925487,48776899,1189109,0,41233,793493,1225559,37579,0,0,0,0,0,100769,0,6581,0,0,0,10957,74858243,0,14173,0,0,0,3948151,16267,3169277,70627,195581,6592961,0,0,478897,0,0,5813,0,0,124981,0,0,27253,47374031,0,113111,0,83449,206597,5753843,66853,0,14071,261593,0,523349,0,6959,16683221,21071461,8539813,0,22129,0,235663,0,132054701,0,0,167891,18143,0,0,18553,77356599030679,12641,160403,166393,61856713,1528697,0,0,63337,820759,286777,0,0,67547,472063,0,46658459,97883,372689,0,269539,0,21031,39123517,13656119,221371369,0,34499,276323,0,9929,0,0,9539,177038341,14825617]),
  (537,5421381111781033702905019632469305065779797011411409114346989437430484168771623509,1765,1772,[1343327,8369,2443109,82981,8237,0,273919,0,0,0,0,8580977,0,596749,181421,0,0,12553,21569,0,977107,366169,19142567,0,6097969,13729,203341,0,0,0,0,0,0,8368579,192069877,0,11106779,0,0,0,0,448907,390359,12386441,247099,0,29694773,0,1697057,13692691,190097,260849,5081,27796789,3532183,6737,166601,7583,0,84319,86754821,0,502121,0,101693,0,0,0,6073,16490603,27449,134958379,12289,1272989,257093,608033,0,0,9787,0,6733,796819,42829,29671,629701,98873,270619,47627729,0,62890687,6163,485657,0,59281,0,0,0,0,346877,1129489,86783,0,97825489,0,27043,7907,8345602207,0,29093497,16349,27257471,0,176989,30469,0,0,24137,0,43997,89858371,189019,0,1489057,8821,0,17302933,0,32971,55106867,12322019,53516189,127271,136849,0,41826913,7243,47563,0,0,4874687,0,210127,0,267637,0,0,0,1116371,11775529,6411187,223133,0,33563,5499181,45266411,44968837,0,0,19744729,59217451,5167,0,1783723,149873,0,16313903,62981,0,808187,224299,0,10723,0,17497,0,10168271,21487,11743,0,0,0,0,0,6221,0,25577,1398011,0,0,115873,82241,232013,16657,605239,10271,62053,0,0,1571329,44879521,27437,5923,13219,0,11113,0,9491,7481,82339,465187,12772537,0,0,0,16182833,0,106618661,0,0,5927,0,0,86919863,154807,557885501,168154991,0,0,4603411,16649,27067,0,28109,5503,415141,0,0,249533,0,0,223903,370133,0,714619,9649,0,42821,0,13037,0,31321,17491,0,34589]),
  (538,1887432445919242527630309511498747254509799381382508930200343965664996842373029,1776,1783,[127163,156319,0,757811,197273,182233,0,35437,40975387,0,0,12763,127051,8263,0,0,84143,31081,0,6709,19333,0,60705077,327419,0,0,0,5483,291299,0,18864787,22109,1136633,120223,64459781,14901659,259159,0,2011391,0,176159,186379,64451,6305029,0,25523,22907,0,22031,0,30223,5519,0,6833,393977,163249,53519567,26261,16339,12547,38519587,0,575303,4822919,4462963,0,0,0,0,0,0,0,25471,0,0,6977,61011787,0,30941947,99833,0,41729,86244563,3467239,0,36067,119987909,6101,431441,4304623,0,3483624153827,85159,45599,0,10407503,0,106136809,43204643,58189,1929899,2871061,0,39619,92567,9311,31334311,631753,0,0,313507,751867,1972423,8363,138179,94819,346141,5479,0,0,0,189881,3631841,0,224047,72221,14561,17827,0,0,7703749,161753,195971,0,223207,12112029310099,0,8387,3097261,0,0,0,5807,114259,1011749,0,36904697,14897,0,51241,577043,0,0,0,24684701,373297,0,8320393,891481,0,0,0,42089,0,67651,152939,0,3196231,18290639,319591,18666647,0,0,41747521,11579,0,92857619,0,0,0,6863,5779,0,224351,444623,0,229939,0,0,0,0,22637,0,728047,0,80363,6089,0,0,14627,0,13931,10657,12514987,156419,0,0,902053703,52691,50287,6359,109541,61543,0,22073,0,40510667,133919,0,0,21911,0,0,0,7207,20606309,0,0,0,0,258569,131969,0,36653,757819,203209,55889,78341,0,258737,7907,5113,6323,602831,37277,24097,0,0,72883,0,0,36541,0,0,421339,395873,27767,0,187123,0,16253,0,0,0,19478659,84349,43961,0,0,11527,0,0,1513949,0,0,10529,160967,380629,0,133213,22963,0,19603,0,28001,120154609,0]),
  (539,2006595818149344539938883946601645107375801736079844884144930867479755795721724144111,1790,1800,[0,0,1734431,104009,7307,9350987,0,249763,5843,1593227,0,624643,7039,0,35863,16519,0,480349,3569297,262597,151817,35141,0,0,0,0,0,126337,0,0,359663,8537,0,715151,0,20172457,5351,0,22855223,25633,9791,0,18079493,0,420967,387659,0,0,15892589,0,0,0,0,0,0,0,26339,0,0,2727733,388313,0,0,44267,8293,0,1456667,336738407,0,471683,24916183,0,66919,9479,0,48973,0,45763,21401,52981,0,30559,0,1151399,1176061,2547073,0,24201059,0,7233559,12641,12979,20912653,9486413,1124107,11069,0,3400211,4516219,7937,25683677,402221,23378863,8623,0,11003,36027137,7639,62297,0,0,12703,0,0,2975171,19778273,0,32377,0,10771,4748039,781619,0,0,0,0,13799,3882649,0,11923,0,0,23371553,0,53917,0,2717287,38851,0,0,1113701,0,0,4447871,68714771,4253273,22003,55457,121507,0,0,0,80173,19291333,378120719,15935371,11335063,0,3725783,13999,8209,2279339,832987,3441967,0,0,166823,588517,356400101,37387379,0,0,0,0,24138503,1699297,127807,397589,7229,0,6469,12043,14838919,27673,25657,7321,37699,0,52673,0,16661,1165511,72727,155685163,7701471047,16689367,498599,868739,0,0,18461,0,0,747109487,50461,52153,0,0,0,0,1049809,0,7338521,68575601,24971,0,44497,59342929,0,0,0,0,8087,469939,0,5021,38609,12829,36587,31151,0,78049,24380861,1480781,0,94079,12254329,1668971,6299,6053,0,33641,0,1881461,0,0,0,0,0,0,21019,0,0,0,29723,0,493897,7817,0,0,0,460937,0,4129987,1081939,0,4606783,24551357,0,0,0,6481,45259,0,362969,34877,46279,25889,279863,0,0,0,0,32334037,43852547,0,0,0,0,0,543661,129719,0,44893,5218987,47015491,0,22937,0,248597,45139,0,0,3072263,0,0,0,13883,829121,0,221435069,5783,1232327,0,0,10030597,0,0,109111,0,0,115981,45989,130259867,19739,19037,0,388109,0]),
  (540,15839642573032127767813112038599689363539299267200480339823407818650135641,1809,1815,[580379,15907,0,0,0,0,0,1065017,0,0,91021423,218941,16223,0,75743,5879,49597,0,0,888157,1104307,6197,54413,94121,12161,501889,5431,0,47963,6967,193475129,0,0,95327,32533,8681,0,0,5147,0,761161,0,21577,10030351,54647,7919,16006147,5099,65497,0,27741937,0,17422507,0,57168791,16005617,130693,5261,847129,0,0,167483,30259,11939453,0,5651161,7583,0,0,160637,5323,0,0,0,0,297161,0,0,0,0,7621,0,7623127,0,5573,14011,0,31181,0,0,0,63667,14197,0,115399,533927,233159,0,289759,3873631,22977377,142057,0,0,80677,3440377,21617,62483,5119,189473,1178213,0,339517,78593,3148003,0,6446183,35826727,24671,947083,4545691,513001,649291,0,9337,31147,58997,0,6163,0,0,0,196523,73699,13325021,35423,132589,8471653,0,0,33301,0,12413,37643,20393,5659,20616749,0,1874729,38453,5807,0,46147,0,170350021,87264629,41351,466717,4729873,10771,51269551,675865079,46191029,13001,0,0,0,2793523,0,935447,0,300247,27691,0,0,0,0,0,18456701,1265899,14419,15737,92893,421081,19874521,118903,723791,0,5067253,51899,84578911,415861,320563,6269,694987,7174171,175873,0,0,21821,0,123547,1559879,0,365807777,991105657,0,0,27583,5741,0,0,73672433,27211,0,0,0,0,0,145410079,0,0,27847,5209,0,94309,84629,44729,45557,37087,0,54713,0,46933,750097,5417,824477,18679,0,0,0,2169361,0,11329,0,65063,66239,583903,32131861,4378939,0,180541,0,184489,62071,0,11933,6469,628493,8539,1808839,0,8389,0,0,70783,34384949,0,73566943,2310677,3113281,7643])
]
private noncomputable def gaps_14 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (541,5054086987624442105961138962384793694746525721966936654695624887259468832696499539,1823,1829,[61091,55997,349493,2564407,38820917,20443,0,0,15643,0,393013,0,0,139133,14916101,5381,14561,118071451,0,438631,0,0,2135057,0,33943571,0,8236729,7718093,991703,18701,3901829,0,0,34583,440455621,0,5417,8581,0,0,3115201,18457,192553,16903,570419,0,0,0,0,0,27241,21517,295993,0,1575551,65354659,258677,23054711,32573,67433,1504859,0,0,138433,649141,0,0,0,7477,0,0,0,0,0,398863,727886659,307664341,1153309,0,454057711,0,8573,2248451,9941,0,155083,0,42787,0,407263,0,0,6311,49913231,19417,314693,5520721,78163,354421,18133,57839,18553,0,0,27876883,40616227,33354203,4377887,0,11467,6619,13785169,0,0,1466893,7927,1894369,35537,5581,0,41879,0,0,2143859,315062219,0,2786209,60493,0,0,427403,9871,1701911,819583,58991,0,1446427,0,53161,26722211,0,325148333,0,0,946507,236909,0,0,6833,0,0,0,11119,0,89031013,6258697,0,191599,308849,0,0,5737,17659,136093,7219,185519,7307,39829,0,24781,173543,0,18461,0,14519,0,0,43819423,0,1782791987,787838869,10987,0,5857,0,40754059,20287,100279,7963,13037,1661827,6299,18396449,873569,0,0,0,7497467,222269,0,7507,0,0,18583,22531,140442541,39413489,355171,415409,8397353,0,0,22697,0,0,0,244553,34841,15289,0,11903,0,0,1110533,12041,150833,6131,328789,6599,52967,0,76651,0,29917,20807,0,0,0,0,0,94777,0,107981,809231,30529,118189,0,12113,25339,12721,13337,0,0,162713,18041,0,0,2398699,1199309,90407,5347,26683,0,7962583,2244733,413160607]),
  (542,114708253435484174273433609490876517393496842278976876029533991931683730873147,1838,1842,[23981,0,5059,0,0,41849,0,496681,32441,172049,0,7324619,0,88843,1212851,0,0,0,0,0,543637,29221,0,171529,601801,152871919,0,0,51817,0,116447,6437671,79201,16548977,0,0,0,3171739,18617,21191,0,0,365839,6149851,0,0,0,0,194431,192053,746773,32693081,30089,0,0,0,8261171,66977,4313819,29777173,0,5717,108898441,1276007,2748113,0,274679,21727,20270753,36011,0,6907,0,0,0,7902269,71011,168120107,11349553,0,119173,0,1047197,201673,13866353,67589,188417,12749447,13284809,19835657,0,75833,0,36497,0,31687,835039,0,1987841,0,1537199,33558373,0,182249567,0,5864197,6829,0,5237,0,32401,27437,0,0,0,0,224113,3848599,17333,0,3937789,47819,0,0,58831,5413,0,0,1120369,0,159319,0,0,0,193703,14579009,706633,351001199,0,164041531,2193337,348637,0,0,155333,2161919,0,8731,0,2466587,165852649,0,8281981,11069,0,0,24763,13666607,6469,2038031,1209931,5039147,418910399,0,0,169969027,0,5099,11831,0,0,0,0,0,5889383,113287,0,0,6883,6949,0,41627,17299,44687,33123113,13093,0,0,19081,34759,0,0,0,34620263,439511,944969,116239,14741,8779,458027,666229,32009,0,0,63299,6997,20235167,24121,0,5431627,141499,89989,27773,0,0,12941,986929,0,0,5279,0,366555359,0,629987,242161,150889,15359,15887,23166203,254249,0,324589,8887,18679,89819,0,1127381,1475561,0,467353,0,0,0,515323,20147,0,543997,1460993,541447,0,0,10988959,2117041,0,7477,126079,123311,0,23567,43063,0,14419,0,28933,84793,0,3523485991,0,42923,0,6421,0,54541,0,0,7507,0,5471,0,9721,0,0,6301,0,15170279,0,0,0,0,0,0,2657399,0,134951,0,0,21121,12659,0,90424907,48882359,8963,19841,4001303]),
  (543,5360223439771293046005994433153144384027760991898076817851547605902949418048926109,1848,1852,[25413679,0,69457,223460509,108055561,0,56473,0,9043,0,10133,17467,0,0,50461,0,0,0,0,5355431,484787,70671983,3743989,175081513,250590929,9803987,0,0,8059,5351,0,5843,14370611,0,13033,0,27917,430013,101383,27983,0,8431,76234633,0,0,503927,0,5099,41617,0,359327,0,228077,0,12097,1425791,1323307,14593,303547,150239,0,43063,0,0,26041,4751333,2486203,78386557,0,10799,0,0,0,0,22067,3529873,0,0,15107,16067,0,2959937,11261,432067,3198893,225299,225637,0,13879,108287,9001,35537,233557,0,0,0,287701,29879,0,6803,0,9241711,0,262077631,0,75071957,0,0,49891,129229,94809139,64504277,0,726379,2140069,0,18121,0,0,2237617,31153613,0,223007,0,0,3729191,0,57531787,12763,70237,187531,0,20297,0,27361,79397,0,0,187661,9944089,111637,0,10847,7879,3374467,0,0,24593,0,0,1651877,0,0,16952483,34123,8699,453983,45523,0,0,18311,224099803,9791,0,1505797,14887,0,38817659,42433,4555741,0,164279,426389,0,0,78203,649559,10333,16657,0,0,7736653,0,0,10193,0,7288927,1510199,6221,0,0,0,0,1646125381,341443,123512353,99083,6703,24509,620461,13932221,0,256967,20849,0,0,17491,3265063,0,0,282809,31638517,5801,10539481,0,0,370619,1036069,749556191,0,0,15077,97367,42299,0,8838383,2829133,0,0,8847647,579533,0,1606139,0,80831,70663,0,239122217,0,18661,0,0,2799151,97771,7452491,70423,5737,13356391,0,9683171,0,0,0,13299133,1083838127,0,558947,69073,0,0,0,0,233113,0,241597,88469,73470931,0]),
  (544,1994855846367682862443418226173031347700236241103331329346922224569289565537607474687,1857,1868,[0,0,3951967,0,0,5563319,0,187477,7621,796937,66239,0,40883,10729,0,0,0,52733279,59149,7177,0,294377177,277499,0,0,0,295553,1710607,5653,0,0,0,35537,0,1608133,61169747,0,256889,0,0,0,9803,0,0,0,1098479,602341,198024523,0,0,0,13695641,14723,5457701,0,122263,77975011,28493,9241777,8684003,0,1617893,25729607,31091,774593,105401,0,0,22556753,11299,233339861,0,83591,949633,82962749,0,0,0,965843,0,1099337,12347,0,9767,0,44819,2874727,0,0,0,12653,44867,0,0,6653,43051,19141,9127,10771,353047,124021,0,30403,6078353,480013,0,635969,0,6599,145547,191610007,15401,330607,12889,35117,0,0,63997,0,9472871,0,0,0,0,1664287,151637,11083,0,0,6397,0,0,494267,0,32999609,77291,169933,8101,0,19381,0,0,5657,0,4339253,0,82189,23441027,0,0,2675549507,5669,183907,0,0,0,0,0,13281523,963653,0,0,8707,28559,9203,0,58477,7187,40184161,0,0,0,41953,6521,23677,211969,143333,39041,0,31799,0,9311,0,0,0,169471,31351129,427169,162343,6823,10631,0,0,215399,17021,0,0,16369,0,28859,831191,112019,12097,0,0,43577,6582253,3608039,7002581,13367,1810097,85213,11287,29717,9811,0,0,8460239,11677619,0,6011,3803621,0,11383,21646487,29311,47189,8147,404951,0,27949267,0,0,0,3324697,0,9346999,0,32183,10867,80627,94033,0,19021573,166613,8647,0,18731,1240117,0,42089,0,864811,561191,0,1021571,0,0,0,0,0,221659,30643,0,0,11569037,0,214363,0,17638619,0,9949,0,8333987,448993,5167,6309161,1250273,0,7669,27271,13963,39631,12659,118897,65141,0,64667,0,46059821,0,3218081,0,0,6091,0,35753,72287,0,0,2671681,298731133,5413,570071,7039,263074663,0,6218057,44507,0,6871,5189,41333,0,0,45708307,24611,0,0,544199891,6326599,58537,0,6857,13399,0,0,0,0,130531,0,1729033,50857,166050959,140773,0,96527,5641,673318189,0,11701,49121,0,0,5527,100417,19583,0,0,0,797569]),
  (545,4208916226430488983359002594981809678122092723434575674622805829813969682417348891,1877,1884,[0,0,0,259733,0,375997,123527,8227759,0,30893,94603,0,97547,1194671,65029,0,366973,7039841,0,0,22073,0,79147,83071,9851,658139,0,82397531,28448603,0,0,27879011,0,16183,18287,0,0,208141,0,0,0,0,22279,125351827,1802293,0,202967,384577,283873,0,0,0,0,44281,0,678037,7873,6833,6863,4879997,3135709,11897,0,425713,0,5364199,437159,0,927653,0,0,0,23633,881317,0,0,165343,0,0,43651,0,1807357,361013,0,0,23678147,0,0,16511423,1524701,15083,16592557,56667911,198179,6991,360337,0,0,0,0,9311,5167,0,0,15017,34543,49333,0,0,0,0,39241,0,179573,0,41947,0,485161,0,0,4662773,24809,6709,10711,0,51577,135367,41491,644599,0,0,13931,0,112097,207241,13669,1393817,0,9439,7057,0,2836303,0,285251,58313,86501,265417,38299727,6719,108089,30497,0,0,22839127,0,1064689,18233,0,32069,18181,0,45433,6689147,0,0,39619,9161,0,13378381,31327,6343,34367,325301,10978823,0,3304003,0,50683,423461,0,0,6449,0,127271,3091009,0,543203,0,0,113189,0,0,3565213,2038879,0,0,0,725653,83243,13567,483719,74891,362340547,56671529,8443,0,0,0,0,0,69383,8689,25933,0,0,0,3363419,0,0,29833,10559,0,8609,47431,5918401,26371,0,0,34154611,6619,6917593,50993,12841,0,0,0,10370039,7727,11178247,0,0,386299,0,0,11302601,0,206857811,328962253,5897,0,10993,2090863,0,414053,78571,0,24479387,35407,175783,672377,0,17509,44071,0,0,255053147]),
  (546,79420140464401943351997165128305350108839977313121617682814789650180394655987,1895,1902,[0,0,0,0,8573,14797,0,8101,63311,10305271,67271,2472179,0,0,0,12917,0,0,0,1357453,1794731,0,0,0,12347,0,0,83401,27241,92369,5849,10321,55807,2809837,0,26556043,0,6616777,500140513,1284427,415061,0,0,35083,4374743,0,1103581,0,11093,6197,0,182659,9227,397181,0,24809,406717,0,71249,0,0,1082381,71011,84979,655489,27405401,0,24889,0,0,7649,5449,0,26906713,5693,0,73883,34253,397303,324391,660067,22741,0,18301,18334567,14276489,5297,0,172782047,8933,58826687,26717351,478259,0,0,0,25577,6763,0,0,151787,96474181,0,151507,0,71329,0,11699,407191,0,0,0,0,0,0,380803,0,2394611,22679,24020797,0,65407,8839,6709,5519,418209053,0,1515973,6581,67181,26309,0,18457,0,79181,14479,79112227,41243,2981533,0,0,3007423,18068891,0,13842359,38339453,0,11743,0,0,6661,0,0,32173,129293,1703963,22303,309037,19973,0,0,0,17747,57835913,0,17449,0,0,55411,305306581,40841,0,0,5261519,351129563,8287,5733821,201953,0,958021,44053,0,258977,282684013,0,64667,0,0,0,59123,40387,4260107,203989,25518497,23034463,382331111,0,0,328303,20269,304843267,807907,31687,0,0,0,30493,0,11171,0,25349,0,0,7681,53047,10597,129529,5683,26237,120689,0,147613,46027,16045037,0,0,0,0,17401,0,0,202567,8509901,0,0,0,9491,0,0,15473,9826207,76847,25799,0,0,11443,0,10007,0,7459,0,31319,0,188029,115450567,12950029,0,2014499,203999,0,0,517577,0,0,0,0,85931,487438843]),
  (547,64581783191004721952288624357908315529251665004832708011105295502761777108930011,1911,1918,[12216583,0,8161,33493,63863,36061,36250729,37379,0,1176827,12899,6029,166436957,0,0,0,0,329761,0,17609,4725089,153607,19997,0,1917313,7378121,0,34589,0,0,126851,0,0,35969,6133,6488719,0,465977,9547,29261993,0,481721,1411411,59369,7799167,0,40193,31799,11933,0,0,183952253,0,38851,53093,0,47843,5303,0,0,0,0,0,67139,0,8167,15715897,3729457,0,0,0,74489,1991573,0,24749,6679,5113,0,7901,95009,13901,25205281,243851,1160141,0,0,111373,159199,6791,103993,5231,27007621,53177401,0,850229,140417,20551,6317,455093,0,7699,0,6961,60756973,2479991,28582531,41609,41453,0,83597,23003,16782347,1095781,20963,11579,0,0,0,38037229,15121,887191,9493909,83207,198941,11939,91529,6737,0,0,25183,0,93637,0,0,78651827,62137,0,289669,41443,31247,0,9929,20693,0,25111,5449,0,8009,0,988541,5297,95801,54541,2368181,0,6869,0,0,118589,2241427,0,368491,45569,0,0,0,4408123,14281,0,5471,17957,0,1212227,0,0,0,1279307,12263,376469,124303,42397,11394697,0,0,0,0,0,1705181,0,20753,0,0,11149,41131,15601,0,0,0,145565831,484303,0,13649,0,19489237,0,3125921,2160113,130073,0,0,0,13634707,20600669,0,0,3370517,11483,0,52837,844957,196453,54581,778769,0,7499,11093,4832809,32118197,12227,215161,315028097,0,7307,81737,0,7013522713,0,41389,0,35759,8969,0,0,0,80111,19597,9239,27853757,13818169,13757,0,21799,8783,16193,7151,15887,0,0,808747,334987,0,36155527,33113,1179973,0,0,0,0,121994629,0,696427,0,0,9013,12197,0,0,28513,0,0,13693,1963207,0,2798513,0,11506283,51113827,9173]),
  (548,2055580943038490053595294939961319901504485325929145503406559803733641284839537024347,1926,1936,[0,1248893,0,5953,1534609,106321,0,0,2082037,9923,0,0,0,0,0,1991617,122273,0,0,13613,0,472631,0,0,2039837,0,4746431,57679,17827,0,0,223051,20011,6869,0,0,99277,377537,9221,75217,5763649,5351,7507,0,9680221,20477,6007,57269,7564301,0,0,0,60017,16193,47147,2624927,0,0,0,0,2455679,9786043,5503,0,763627,0,185951,95617,23909,0,34429,0,45779,28277,34667,103087,321569,121763,0,0,0,0,28591,42337,95819,27283,0,0,14011,5480543,10859,3940411,510241,990967,2209993,213133,65851,0,0,14519171,197734129,0,0,0,0,0,0,23371,0,15427,22840123,0,87359,14779,41467,0,109329427,629402233,13883,1315019,0,0,50833,0,0,0,0,0,0,3806027,0,0,13367,5431,0,6607,38321,15530297,10949,5813,246793,6101,0,2592269,284691059,0,767111,0,0,1413541,0,0,19387,0,49934369,7523516513,2208757,0,167113,3973469,130981,0,22689697,0,11867,7559,3343279,0,1791541,22063,5279683,0,0,5861,29062393,283937,196523,13877,50261,0,0,115831,0,0,0,278363,290897,0,42502489,50849,86988481,0,211129,15629,0,0,0,129533,105373,136429,0,0,0,0,59513,49003,13381,249257,1497253,273697,0,6047,0,0,0,14503,251287,24527,5330471,0,49084949,0,12887587,13477,0,0,0,399761,147761,0,0,23615513,0,0,0,4910651,1725071,68791,10587839,26760653,36109,899917,0,41351,21613,7351,505639,17159,0,0,0,45756281,314423,0,0,810059,2239709,26119,1214567,0,382061,0,3811589,127285523,566896529,102769,25411,0,38891,96610279,0,0,53831,134263,6029,0,2154731,0,13901,174583,14461,0,878953,13619,0,0,0,0,998819,83891,0,43313,0,463613,121461227,58151,0,10601,0,69809,744493,5218271,0,1674683,0,908003,289855939,80088269,1777609,625283,19301,0,7789,31393,470333,6373,0,0,443869,831751,9127,223747,0,0,0,668791,0,7853,2906401,99713,53003,9941,0,1214047,65413,0,23321,0,0,0,0,0,86441,0,60773,5113,14537,0,0,17327,0,0,578503,0]),
  (549,38256142769307114270289202914499625432444997612207601072877879129509207147303197,1940,1943,[0,0,0,24989,33066316889,114941,12413,2013119,20593,0,15443,0,0,236917,10243,0,73661713,90022937,42187,0,0,0,5381,6073,1441459,1149037619,5843,31687223,0,0,1792031,16381,61837,103349,26539,2548891,43399,6203,0,25601,0,0,0,70039,0,0,543287,0,1230227,10789,0,5869,34963,46621177,61781,0,0,0,123017,0,0,7901,11195381,438969029,10723,0,4012639,936379,13037,0,99859,611071,0,19549273,28429903,172633,38712263,372773,26849,117241,0,0,350443,30968153,814783,0,166399,0,6197,0,474116399,2563147,13121,170801,73019,12979,24097,270461,15797,0,16534457,0,0,186608489,141551,0,0,9371,2881379,19457,0,0,2865739,60413,33331,73133,61331,0,0,136453,0,7283,0,0,1949113,12241,7967521,1058339,0,570168829,0,6974479,704281,0,0,0,0,0,18547691,0,0,0,31429427,0,57675847,11230391,0,11131,13681,565441,36877,0,23929,0,0,0,103049,32003,0,9377419,0,330041,88289,0,2100541,1286071,104664691,42801487,0,130633,0,11717,0,0,0,0,0,136057,0,0,27959623,0,0,0,112741,13092883,0,40507,0,0,0,0,18399481,65599,13669,66403,0,0,61091,14349131,0,0,0,35401,0,74903,12743,0,84793,2578657,6547,0,43913,0,0,13513,61879,0,263489,0,0,48869,2885226433,0,65424197,0,0,10047043,10067,170081,1493221,0,9312287,15289,42071,0,33589,15161,0,0,0,15809,0,3985879,2589281,5639,24016679,484613,0,0,37663,0,0,81239,445156087,0,7577,125371,0,47394769,2323837,0,6491]),
  (550,4147830071048303566670471294652525380802115646664051378822504855199497887383477717,1954,1962,[13576757,0,8768579,5449,0,124987,617587,0,11903,2331871,0,86857,10249517,42013,0,471209,2754113,68863,0,0,39887,0,0,31883,0,1749703,10799,47389,3040517,1953629,2370217,0,42611533,0,0,0,1564117,11261,0,20123,1949383,383683,0,33713,0,22853,1995359,15889,0,18133,0,68611,9767,675083,0,0,0,9623,182353,0,0,7240187,3300071,0,0,22037,0,31319,0,187921,0,22783,0,15959,0,25759,178681,24757319,0,21467,0,0,130483,18233,12619,9473,897049,12031571,48311,70885649,1118309,6917,249607,0,0,11681,0,0,83251937,0,0,0,20965423,214499,1398329,25450571,0,0,79973,0,55201,0,1528061,13567,57829,38071273,12107,0,728647,0,0,50697851,87103,634651,24251,3655079,0,0,0,208391,0,0,0,0,9000059,1083337,18429427,11434331,1804399,424103,12743,8513,7500917,72173,0,0,10853,14553587,19541,67853,9829,31079,0,1930811,0,83211599,197891,1990433,20113,2471201,31891,73749539,41903,11425459,0,185539,0,0,0,102461,0,21023,75833,9887,5857,2936077,139987,0,0,0,28871,1230491,0,1344901,0,4153867,0,330557,116803,0,0,15067141,12527,0,56873,156421,1441673,5215183,504197,212903,0,0,2400719,0,243271519,3767063,0,0,9491,21001,19457,1105109,1093400089,0,114883871,346391,0,181409,12163,1877801,68227,402859,24197,0,0,12241,0,23375081,7937,0,0,82609,11395939,92647,44417,0,0,48757,0,0,0,0,0,7723,2588281,0,0,2610787,7871597,120941,358695011,12583,25339,0,0,0,586979,0,44651,0,11171,0,54707533,12799,59107,1744543,0,0,5897,0,22273,0,3901229])
]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_0_ok : checkGaps 401 gaps_0 = true := by decide +kernel
private lemma gaps_0_len : gaps_0.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_1_ok : checkGaps 411 gaps_1 = true := by decide +kernel
private lemma gaps_1_len : gaps_1.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_2_ok : checkGaps 421 gaps_2 = true := by decide +kernel
private lemma gaps_2_len : gaps_2.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_3_ok : checkGaps 431 gaps_3 = true := by decide +kernel
private lemma gaps_3_len : gaps_3.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_4_ok : checkGaps 441 gaps_4 = true := by decide +kernel
private lemma gaps_4_len : gaps_4.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_5_ok : checkGaps 451 gaps_5 = true := by decide +kernel
private lemma gaps_5_len : gaps_5.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_6_ok : checkGaps 461 gaps_6 = true := by decide +kernel
private lemma gaps_6_len : gaps_6.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_7_ok : checkGaps 471 gaps_7 = true := by decide +kernel
private lemma gaps_7_len : gaps_7.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_8_ok : checkGaps 481 gaps_8 = true := by decide +kernel
private lemma gaps_8_len : gaps_8.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_9_ok : checkGaps 491 gaps_9 = true := by decide +kernel
private lemma gaps_9_len : gaps_9.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_10_ok : checkGaps 501 gaps_10 = true := by decide +kernel
private lemma gaps_10_len : gaps_10.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_11_ok : checkGaps 511 gaps_11 = true := by decide +kernel
private lemma gaps_11_len : gaps_11.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_12_ok : checkGaps 521 gaps_12 = true := by decide +kernel
private lemma gaps_12_len : gaps_12.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_13_ok : checkGaps 531 gaps_13 = true := by decide +kernel
private lemma gaps_13_len : gaps_13.length = 10 := by rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 200000 in
private lemma gaps_14_ok : checkGaps 541 gaps_14 = true := by decide +kernel
private lemma gaps_14_len : gaps_14.length = 10 := by rfl

private lemma gap_grp_0 (k : ℕ) (hlo : 401 ≤ k) (hhi : k ≤ 500) :
    ∃ p' : ℕ, p'.Prime ∧ (p' + 10 * k).Prime ∧ ∀ q : ℕ, p' < q → q < p' + 10 * k → ¬ q.Prime := by
  if h_0_10 : k < 451 then
    if h_0_5 : k < 421 then
      if h_0_2 : k < 411 then
        have hi' : k - 401 < gaps_0.length := by rw [gaps_0_len]; omega
        have hg := checkGaps_get 401 gaps_0 (k - 401) hi' gaps_0_ok
        exact gap_of_checkGap (by omega) (by simpa [show 401 + (k - 401) = k by omega] using hg)
      else
        have hi' : k - 411 < gaps_1.length := by rw [gaps_1_len]; omega
        have hg := checkGaps_get 411 gaps_1 (k - 411) hi' gaps_1_ok
        exact gap_of_checkGap (by omega) (by simpa [show 411 + (k - 411) = k by omega] using hg)
    else
      if h_2_5 : k < 431 then
        have hi' : k - 421 < gaps_2.length := by rw [gaps_2_len]; omega
        have hg := checkGaps_get 421 gaps_2 (k - 421) hi' gaps_2_ok
        exact gap_of_checkGap (by omega) (by simpa [show 421 + (k - 421) = k by omega] using hg)
      else
        if h_3_5 : k < 441 then
          have hi' : k - 431 < gaps_3.length := by rw [gaps_3_len]; omega
          have hg := checkGaps_get 431 gaps_3 (k - 431) hi' gaps_3_ok
          exact gap_of_checkGap (by omega) (by simpa [show 431 + (k - 431) = k by omega] using hg)
        else
          have hi' : k - 441 < gaps_4.length := by rw [gaps_4_len]; omega
          have hg := checkGaps_get 441 gaps_4 (k - 441) hi' gaps_4_ok
          exact gap_of_checkGap (by omega) (by simpa [show 441 + (k - 441) = k by omega] using hg)
  else
    if h_5_10 : k < 471 then
      if h_5_7 : k < 461 then
        have hi' : k - 451 < gaps_5.length := by rw [gaps_5_len]; omega
        have hg := checkGaps_get 451 gaps_5 (k - 451) hi' gaps_5_ok
        exact gap_of_checkGap (by omega) (by simpa [show 451 + (k - 451) = k by omega] using hg)
      else
        have hi' : k - 461 < gaps_6.length := by rw [gaps_6_len]; omega
        have hg := checkGaps_get 461 gaps_6 (k - 461) hi' gaps_6_ok
        exact gap_of_checkGap (by omega) (by simpa [show 461 + (k - 461) = k by omega] using hg)
    else
      if h_7_10 : k < 481 then
        have hi' : k - 471 < gaps_7.length := by rw [gaps_7_len]; omega
        have hg := checkGaps_get 471 gaps_7 (k - 471) hi' gaps_7_ok
        exact gap_of_checkGap (by omega) (by simpa [show 471 + (k - 471) = k by omega] using hg)
      else
        if h_8_10 : k < 491 then
          have hi' : k - 481 < gaps_8.length := by rw [gaps_8_len]; omega
          have hg := checkGaps_get 481 gaps_8 (k - 481) hi' gaps_8_ok
          exact gap_of_checkGap (by omega) (by simpa [show 481 + (k - 481) = k by omega] using hg)
        else
          have hi' : k - 491 < gaps_9.length := by rw [gaps_9_len]; omega
          have hg := checkGaps_get 491 gaps_9 (k - 491) hi' gaps_9_ok
          exact gap_of_checkGap (by omega) (by simpa [show 491 + (k - 491) = k by omega] using hg)
private lemma gap_grp_1 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 550) :
    ∃ p' : ℕ, p'.Prime ∧ (p' + 10 * k).Prime ∧ ∀ q : ℕ, p' < q → q < p' + 10 * k → ¬ q.Prime := by
  if h_10_15 : k < 521 then
    if h_10_12 : k < 511 then
      have hi' : k - 501 < gaps_10.length := by rw [gaps_10_len]; omega
      have hg := checkGaps_get 501 gaps_10 (k - 501) hi' gaps_10_ok
      exact gap_of_checkGap (by omega) (by simpa [show 501 + (k - 501) = k by omega] using hg)
    else
      have hi' : k - 511 < gaps_11.length := by rw [gaps_11_len]; omega
      have hg := checkGaps_get 511 gaps_11 (k - 511) hi' gaps_11_ok
      exact gap_of_checkGap (by omega) (by simpa [show 511 + (k - 511) = k by omega] using hg)
  else
    if h_12_15 : k < 531 then
      have hi' : k - 521 < gaps_12.length := by rw [gaps_12_len]; omega
      have hg := checkGaps_get 521 gaps_12 (k - 521) hi' gaps_12_ok
      exact gap_of_checkGap (by omega) (by simpa [show 521 + (k - 521) = k by omega] using hg)
    else
      if h_13_15 : k < 541 then
        have hi' : k - 531 < gaps_13.length := by rw [gaps_13_len]; omega
        have hg := checkGaps_get 531 gaps_13 (k - 531) hi' gaps_13_ok
        exact gap_of_checkGap (by omega) (by simpa [show 531 + (k - 531) = k by omega] using hg)
      else
        have hi' : k - 541 < gaps_14.length := by rw [gaps_14_len]; omega
        have hg := checkGaps_get 541 gaps_14 (k - 541) hi' gaps_14_ok
        exact gap_of_checkGap (by omega) (by simpa [show 541 + (k - 541) = k by omega] using hg)

end OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  open OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2 in
  intro k hlo hhi
  if hg_0_2 : k < 501 then
    exact gap_grp_0 k (by omega) (by omega)
  else
    exact gap_grp_1 k (by omega) (by omega)
