import OMAReductions.R_OeisA69923_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of `OeisA69923.conjecture.R1.H2.R1.H1.R1.H1`.

For `n = 251`, we exhibit the prime `p = 2^251 + 671` in the interval
`(2^251, 2^251 + Nat.nth Nat.Prime 250]`.

1. Using the elementary residue-mod-6 bound on primes, we show
   `Nat.count Nat.Prime 671 < 250`, whence `671 ≤ Nat.nth Nat.Prime 250`.
2. We prove `Nat.Prime (2^251 + 671)` via a 10-step deterministic primality
   certificate combining single-prime Pocklington (`q ∣ p - 1`, `p < q^2`) and
   single-prime Morrison (`q ∣ p + 1`, `p < (q - 1)^2`) steps, anchored at the
   small prime `59467`.
3. Since `ArithmeticFunction.vonMangoldt p = Real.log p > 0` and all terms of
   the sum are nonnegative, the sum over `Finset.Ioc` is strictly positive.
-/

namespace OeisA69923H1Proof

/-- Structurally recursive binary modular exponentiation. -/
private def powModAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp = 0 then acc
    else
      powModAux p fuel ((base * base) % p) (exp / 2)
        (if exp % 2 = 1 then (acc * base) % p else acc)

private lemma powModAux_spec (p : ℕ) (hp : 1 < p) :
    ∀ fuel base exp acc : ℕ, exp < 2 ^ fuel → acc < p →
      powModAux p fuel base exp acc = (acc * base ^ exp) % p := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp acc hexp hacc
    have he0 : exp = 0 := by omega
    subst he0
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | succ fuel ih =>
    intro base exp acc hexp hacc
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · rw [if_neg h0]
      have hexp' : exp / 2 < 2 ^ fuel := by
        rw [pow_succ] at hexp
        omega
      have hacc' : (if exp % 2 = 1 then (acc * base) % p else acc) < p := by
        by_cases hodd : exp % 2 = 1
        · rw [if_pos hodd]
          exact Nat.mod_lt _ (by omega)
        · rw [if_neg hodd]
          exact hacc
      rw [ih ((base * base) % p) (exp / 2) _ hexp' hacc']
      have hdecomp : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      by_cases hodd : exp % 2 = 1
      · rw [if_pos hodd]
        conv_rhs => rw [hdecomp, hodd, pow_add, pow_one, pow_mul, sq]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod (acc * base),
          Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        congr 1
        ring
      · rw [if_neg hodd]
        have heven : exp % 2 = 0 := by omega
        conv_rhs => rw [hdecomp, heven, add_zero, pow_mul, sq]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private lemma zmod_natCast_mod_of_dvd {r p a : ℕ} (hrp : r ∣ p) :
    ((a % p : ℕ) : ZMod r) = (a : ZMod r) := by
  rw [ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd a hrp

/-- Single-prime Pocklington primality criterion. -/
private lemma prime_of_pocklington (p q a fuel : ℕ) (hq : q.Prime) (hp1 : 1 < p)
    (hdvd : q ∣ p - 1) (hsq : p < q ^ 2) (hfuel : p - 1 < 2 ^ fuel)
    (hpow : powModAux p fuel (a % p) (p - 1) 1 = 1)
    (hb : 1 < powModAux p fuel (a % p) ((p - 1) / q) 1)
    (hgcd : Nat.gcd (powModAux p fuel (a % p) ((p - 1) / q) 1 - 1) p = 1) :
    p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrprime : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hrprime⟩
  have h1lt : 1 < p := hp1
  have hpow_eq : a ^ (p - 1) % p = 1 := by
    have h1 := powModAux_spec p h1lt fuel (a % p) (p - 1) 1 hfuel h1lt
    rw [one_mul, ← Nat.pow_mod] at h1
    rw [← h1, hpow]
  set b := powModAux p fuel (a % p) ((p - 1) / q) 1
  have hb_eq : b = a ^ ((p - 1) / q) % p := by
    have hdivlt : (p - 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    have h1 := powModAux_spec p h1lt fuel (a % p) ((p - 1) / q) 1 hdivlt h1lt
    rw [one_mul, ← Nat.pow_mod] at h1
    exact h1
  let x : ZMod r := (a : ZMod r)
  have hxpow : x ^ (p - 1) = 1 := by
    have hcast : ((a ^ (p - 1) % p : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
      rw [hpow_eq]
    rw [zmod_natCast_mod_of_dvd hrp, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  have hxdiv : x ^ ((p - 1) / q) ≠ 1 := by
    intro heq
    have hbcast : (b : ZMod r) = 1 := by
      rw [hb_eq, zmod_natCast_mod_of_dvd hrp, Nat.cast_pow]
      exact heq
    have hbm1 : ((b - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, hbcast, sub_self]
    have hrdvd : r ∣ b - 1 := (ZMod.natCast_eq_zero_iff (b - 1) r).mp hbm1
    have hrdvd1 : r ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_gcd hrdvd hrp
    exact hrprime.not_dvd_one hrdvd1
  have hx0 : x ≠ 0 := by
    intro h0
    have hpm1 : 0 < p - 1 := by omega
    rw [h0, zero_pow (Nat.ne_of_gt hpm1)] at hxpow
    exact zero_ne_one hxpow
  have hord1 : orderOf x ∣ p - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hord2 : ¬ orderOf x ∣ (p - 1) / q := by
    intro hd
    exact hxdiv (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hq_dvd_ord : q ∣ orderOf x := by
    by_contra hnd
    have hcop : Nat.Coprime (orderOf x) q := (hq.coprime_iff_not_dvd.mpr hnd).symm
    have hmul : orderOf x ∣ q * ((p - 1) / q) := by
      rwa [Nat.mul_div_cancel' hdvd]
    exact hord2 (hcop.dvd_of_dvd_mul_left hmul)
  have hord_r : orderOf x ∣ r - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have hqr : q ∣ r - 1 := dvd_trans hq_dvd_ord hord_r
  have hr2 : 2 ≤ r := hrprime.two_le
  have hqlt : q < r := by
    have hle : q ≤ r - 1 := Nat.le_of_dvd (by omega) hqr
    omega
  have hrsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hqsq : q ^ 2 < r ^ 2 := Nat.pow_lt_pow_left hqlt (by decide)
  omega

/-- Commutative quadratic extension ring `R[√d]` represented as pairs `(re, im)`. -/
private structure QExt (R : Type) (d : R) where
  re : R
  im : R

namespace QExt

private lemma mk_eq {R : Type} {d : R} {a b : QExt R d}
    (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a
  cases b
  simp only [QExt.mk.injEq]
  exact ⟨h1, h2⟩

section Ops

variable {R : Type} [CommRing R] {d : R}

private instance : Zero (QExt R d) := ⟨⟨0, 0⟩⟩
private instance : One (QExt R d) := ⟨⟨1, 0⟩⟩
private instance : Add (QExt R d) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
private instance : Neg (QExt R d) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
private instance : Sub (QExt R d) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
private instance : Mul (QExt R d) :=
  ⟨fun a b => ⟨a.re * b.re + d * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
private instance : NatCast (QExt R d) := ⟨fun n => ⟨(n : R), 0⟩⟩
private instance : IntCast (QExt R d) := ⟨fun n => ⟨(n : R), 0⟩⟩

@[simp] private lemma zero_re : (0 : QExt R d).re = 0 := rfl
@[simp] private lemma zero_im : (0 : QExt R d).im = 0 := rfl
@[simp] private lemma one_re : (1 : QExt R d).re = 1 := rfl
@[simp] private lemma one_im : (1 : QExt R d).im = 0 := rfl
@[simp] private lemma add_re (a b : QExt R d) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma add_im (a b : QExt R d) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma neg_re (a : QExt R d) : (-a).re = -a.re := rfl
@[simp] private lemma neg_im (a : QExt R d) : (-a).im = -a.im := rfl
@[simp] private lemma sub_re (a b : QExt R d) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma sub_im (a b : QExt R d) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma mul_re (a b : QExt R d) : (a * b).re = a.re * b.re + d * a.im * b.im := rfl
@[simp] private lemma mul_im (a b : QExt R d) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] private lemma natCast_re (n : ℕ) : ((n : QExt R d)).re = (n : R) := rfl
@[simp] private lemma natCast_im (n : ℕ) : ((n : QExt R d)).im = 0 := rfl
@[simp] private lemma intCast_re (n : ℤ) : ((n : QExt R d)).re = (n : R) := rfl
@[simp] private lemma intCast_im (n : ℤ) : ((n : QExt R d)).im = 0 := rfl

private instance : CommRing (QExt R d) where
  add_assoc a b c := by apply QExt.mk_eq <;> simp [add_assoc]
  zero_add a := by apply QExt.mk_eq <;> simp
  add_zero a := by apply QExt.mk_eq <;> simp
  nsmul := nsmulRec
  add_comm a b := by apply QExt.mk_eq <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by apply QExt.mk_eq <;> simp
  sub_eq_add_neg a b := by apply QExt.mk_eq <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply QExt.mk_eq <;> simp <;> ring
  one_mul a := by apply QExt.mk_eq <;> simp
  mul_one a := by apply QExt.mk_eq <;> simp
  mul_comm a b := by apply QExt.mk_eq <;> simp <;> ring
  left_distrib a b c := by apply QExt.mk_eq <;> simp <;> ring
  right_distrib a b c := by apply QExt.mk_eq <;> simp <;> ring
  zero_mul a := by apply QExt.mk_eq <;> simp
  mul_zero a := by apply QExt.mk_eq <;> simp
  natCast_zero := by apply QExt.mk_eq <;> simp
  natCast_succ n := by apply QExt.mk_eq <;> simp
  intCast_ofNat n := by apply QExt.mk_eq <;> simp
  intCast_negSucc n := by apply QExt.mk_eq <;> simp

end Ops

end QExt

private lemma qext_charP {r : ℕ} [Fact r.Prime] (d : ZMod r) :
    CharP (QExt (ZMod r) d) r := by
  constructor
  intro n
  constructor
  · intro h
    have hre : (n : ZMod r) = 0 := by
      simpa using congrArg QExt.re h
    exact (ZMod.natCast_eq_zero_iff n r).mp hre
  · intro hd
    apply QExt.mk_eq
    · simpa using (ZMod.natCast_eq_zero_iff n r).mpr hd
    · simp

private lemma qext_re_pow {R : Type} [CommRing R] {d : R} (x : R) :
    ∀ n : ℕ, (⟨x, 0⟩ : QExt R d) ^ n = ⟨x ^ n, 0⟩ := by
  intro n
  induction n with
  | zero =>
    apply QExt.mk_eq <;> simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    apply QExt.mk_eq <;> simp

private def qmulMod (d p : ℕ) (u v : ℕ × ℕ) : ℕ × ℕ :=
  ((u.1 * v.1 + d * (u.2 * v.2)) % p, (u.1 * v.2 + u.2 * v.1) % p)

private def qpowModAux (d p : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
    if exp = 0 then acc
    else
      qpowModAux d p fuel (qmulMod d p base base) (exp / 2)
        (if exp % 2 = 1 then qmulMod d p acc base else acc)

private def pairToQExt {r : ℕ} (d : ℕ) (u : ℕ × ℕ) : QExt (ZMod r) (d : ZMod r) :=
  ⟨(u.1 : ZMod r), (u.2 : ZMod r)⟩

private lemma pairToQExt_one {r d : ℕ} :
    pairToQExt (r := r) d (1, 0) = 1 := by
  apply QExt.mk_eq <;> simp [pairToQExt]

private lemma pairToQExt_qmulMod {r d p : ℕ} (hrp : r ∣ p) (u v : ℕ × ℕ) :
    pairToQExt (r := r) d (qmulMod d p u v) =
      pairToQExt (r := r) d u * pairToQExt (r := r) d v := by
  apply QExt.mk_eq
  · simp only [pairToQExt, qmulMod, QExt.mul_re]
    rw [zmod_natCast_mod_of_dvd hrp]
    push_cast
    ring
  · simp only [pairToQExt, qmulMod, QExt.mul_im]
    rw [zmod_natCast_mod_of_dvd hrp]
    push_cast
    ring

private lemma qpowModAux_spec {r d p : ℕ} (hrp : r ∣ p) :
    ∀ fuel base exp acc, exp < 2 ^ fuel →
      pairToQExt (r := r) d (qpowModAux d p fuel base exp acc) =
        pairToQExt (r := r) d acc * pairToQExt (r := r) d base ^ exp := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp acc hexp
    have he0 : exp = 0 := by omega
    subst he0
    simp [qpowModAux]
  | succ fuel ih =>
    intro base exp acc hexp
    unfold qpowModAux
    by_cases h0 : exp = 0
    · subst h0
      simp
    · rw [if_neg h0]
      have hexp' : exp / 2 < 2 ^ fuel := by
        rw [pow_succ] at hexp
        omega
      rw [ih (qmulMod d p base base) (exp / 2) _ hexp', pairToQExt_qmulMod hrp]
      have hdecomp : exp = 2 * (exp / 2) + exp % 2 := (Nat.div_add_mod exp 2).symm
      by_cases hodd : exp % 2 = 1
      · rw [if_pos hodd, pairToQExt_qmulMod hrp]
        conv_rhs => rw [hdecomp, hodd, pow_add, pow_one, pow_mul, sq]
        ring
      · rw [if_neg hodd]
        have heven : exp % 2 = 0 := by omega
        conv_rhs => rw [hdecomp, heven, add_zero, pow_mul, sq]

/-- Single-prime Morrison (`p + 1`) primality criterion. -/
private lemma prime_of_morrison (p q d x y fuel : ℕ) (hq : q.Prime) (hp1 : 1 < p)
    (hodd : p % 2 = 1) (hdvd : q ∣ p + 1) (hsq : p < (q - 1) ^ 2)
    (hfuel : p + 1 < 2 ^ fuel) (hgd : Nat.gcd d p = 1)
    (hnorm : (x * x) % p = (1 + d * (y * y)) % p)
    (hpow : qpowModAux d p fuel (x, y) (p + 1) (1, 0) = (1, 0))
    (hgy : Nat.gcd (qpowModAux d p fuel (x, y) ((p + 1) / q) (1, 0)).2 p = 1) :
    p.Prime := by
  by_contra hnp
  set r := p.minFac
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrprime : r.Prime := Nat.minFac_prime (by omega)
  have hr2le : 2 ≤ r := hrprime.two_le
  have : Fact r.Prime := ⟨hrprime⟩
  have : CharP (QExt (ZMod r) (d : ZMod r)) r := qext_charP (d : ZMod r)
  have hr2 : r ≠ 2 := by
    intro h2
    rw [h2] at hrp
    omega
  have hrodd : r % 2 = 1 := by
    have := hrprime.eq_two_or_odd
    omega
  let z : QExt (ZMod r) (d : ZMod r) := pairToQExt d (x, y)
  have hzpow : z ^ (p + 1) = 1 := by
    have h1 := qpowModAux_spec (r := r) (d := d) hrp fuel (x, y) (p + 1) (1, 0) hfuel
    rw [hpow, pairToQExt_one, one_mul] at h1
    exact h1.symm
  have hzdiv : z ^ ((p + 1) / q) ≠ 1 := by
    intro heq
    set w := qpowModAux d p fuel (x, y) ((p + 1) / q) (1, 0)
    have hdivlt : (p + 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    have h1 := qpowModAux_spec (r := r) (d := d) hrp fuel (x, y) ((p + 1) / q) (1, 0) hdivlt
    rw [pairToQExt_one, one_mul] at h1
    change pairToQExt (r := r) d w = z ^ ((p + 1) / q) at h1
    rw [heq] at h1
    have him0 : (w.2 : ZMod r) = 0 := by
      simpa [pairToQExt] using congrArg QExt.im h1
    have hrdvd : r ∣ w.2 := (ZMod.natCast_eq_zero_iff w.2 r).mp him0
    have hrdvd1 : r ∣ 1 := by
      rw [← hgy]
      exact Nat.dvd_gcd hrdvd hrp
    exact hrprime.not_dvd_one hrdvd1
  have hd0 : (d : ZMod r) ≠ 0 := by
    intro h0
    have hrdvd : r ∣ d := (ZMod.natCast_eq_zero_iff d r).mp h0
    have hrdvd1 : r ∣ 1 := by
      rw [← hgd]
      exact Nat.dvd_gcd hrdvd hrp
    exact hrprime.not_dvd_one hrdvd1
  have hnorm_r : (x : ZMod r) * (x : ZMod r) - (d : ZMod r) * (y : ZMod r) * (y : ZMod r) = 1 := by
    have h1 : (((x * x) % p : ℕ) : ZMod r) = (((1 + d * (y * y)) % p : ℕ) : ZMod r) := by
      rw [hnorm]
    rw [zmod_natCast_mod_of_dvd hrp, zmod_natCast_mod_of_dvd hrp] at h1
    push_cast at h1
    linear_combination h1
  let zbar : QExt (ZMod r) (d : ZMod r) := ⟨(x : ZMod r), -(y : ZMod r)⟩
  have hzzbar : z * zbar = 1 := by
    apply QExt.mk_eq
    · simp only [z, zbar, pairToQExt, QExt.mul_re, QExt.one_re]
      linear_combination hnorm_r
    · simp only [z, zbar, pairToQExt, QExt.mul_im, QExt.one_im]
      ring
  have hhalf : r = 1 + 2 * ((r - 1) / 2) := by omega
  have hfroby : (⟨0, (y : ZMod r)⟩ : QExt (ZMod r) (d : ZMod r)) ^ r =
      ⟨0, (d : ZMod r) ^ ((r - 1) / 2) * (y : ZMod r)⟩ := by
    have hsqy : (⟨0, (y : ZMod r)⟩ : QExt (ZMod r) (d : ZMod r)) ^ 2 =
        ⟨(d : ZMod r) * (y : ZMod r) ^ 2, 0⟩ := by
      rw [sq]
      apply QExt.mk_eq
      · simp
        ring
      · simp
    have hpow_step : (⟨0, (y : ZMod r)⟩ : QExt (ZMod r) (d : ZMod r)) ^ r =
        (⟨0, (y : ZMod r)⟩ : QExt (ZMod r) (d : ZMod r)) ^ (1 + 2 * ((r - 1) / 2)) :=
      congrArg (HPow.hPow (⟨0, (y : ZMod r)⟩ : QExt (ZMod r) (d : ZMod r))) hhalf
    rw [hpow_step, pow_add, pow_one, pow_mul, hsqy, qext_re_pow]
    apply QExt.mk_eq
    · simp
    · simp only [QExt.mul_im, zero_mul, zero_add]
      rw [mul_pow, ← pow_mul]
      have hyr : (y : ZMod r) * ((y : ZMod r) ^ (2 * ((r - 1) / 2))) = (y : ZMod r) ^ r := by
        rw [← pow_succ', show 2 * ((r - 1) / 2) + 1 = r by omega]
      calc
        (y : ZMod r) * ((d : ZMod r) ^ ((r - 1) / 2) * (y : ZMod r) ^ (2 * ((r - 1) / 2)))
            = (d : ZMod r) ^ ((r - 1) / 2) * ((y : ZMod r) * (y : ZMod r) ^ (2 * ((r - 1) / 2))) := by
              ring
        _ = (d : ZMod r) ^ ((r - 1) / 2) * (y : ZMod r) ^ r := by rw [hyr]
        _ = (d : ZMod r) ^ ((r - 1) / 2) * (y : ZMod r) := by rw [ZMod.pow_card]
  have hzfrob : z ^ r = ⟨(x : ZMod r), (d : ZMod r) ^ ((r - 1) / 2) * (y : ZMod r)⟩ := by
    have hsplit : z = ⟨(x : ZMod r), 0⟩ + ⟨0, (y : ZMod r)⟩ := by
      apply QExt.mk_eq <;> simp [z, pairToQExt]
    rw [hsplit, add_pow_char, qext_re_pow, ZMod.pow_card, hfroby]
    apply QExt.mk_eq <;> simp
  have hdleg : (d : ZMod r) ^ ((r - 1) / 2) = 1 ∨ (d : ZMod r) ^ ((r - 1) / 2) = -1 := by
    apply sq_eq_one_iff.mp
    rw [← pow_mul, show (r - 1) / 2 * 2 = r - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hd0
  have hzrm : z ^ ((r - 1) * (r + 1)) = 1 := by
    rcases hdleg with h1 | hm1
    · rw [h1, one_mul] at hzfrob
      have hzr1 : z ^ (r - 1) = 1 := by
        calc
          z ^ (r - 1) = z ^ (r - 1) * (z * zbar) := by rw [hzzbar, mul_one]
          _ = (z ^ (r - 1) * z) * zbar := by ring
          _ = z ^ r * zbar := by rw [← pow_succ, Nat.sub_add_cancel hrprime.one_lt.le]
          _ = z * zbar := by rw [hzfrob]; rfl
          _ = 1 := hzzbar
      rw [pow_mul, hzr1, one_pow]
    · rw [hm1, neg_one_mul] at hzfrob
      have hzr2 : z ^ (r + 1) = 1 := by
        rw [pow_succ, hzfrob, mul_comm]
        exact hzzbar
      rw [mul_comm, pow_mul, hzr2, one_pow]
  have hord1 : orderOf z ∣ p + 1 := orderOf_dvd_of_pow_eq_one hzpow
  have hord2 : ¬ orderOf z ∣ (p + 1) / q := by
    intro hd
    exact hzdiv (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hq_dvd_ord : q ∣ orderOf z := by
    by_contra hnd
    have hcop : Nat.Coprime (orderOf z) q := (hq.coprime_iff_not_dvd.mpr hnd).symm
    have hmul : orderOf z ∣ q * ((p + 1) / q) := by
      rwa [Nat.mul_div_cancel' hdvd]
    exact hord2 (hcop.dvd_of_dvd_mul_left hmul)
  have hord_r : orderOf z ∣ (r - 1) * (r + 1) := orderOf_dvd_of_pow_eq_one hzrm
  have hqr : q ∣ (r - 1) * (r + 1) := dvd_trans hq_dvd_ord hord_r
  have hqle : q - 1 ≤ r := by
    rcases hq.dvd_mul.mp hqr with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · have := Nat.le_of_dvd (by omega) h2
      omega
  have hrsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hqsq : (q - 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hqle 2
  omega

private lemma prime_59467 : Nat.Prime 59467 := by norm_num

private lemma prime_356803 : Nat.Prime 356803 :=
  prime_of_pocklington 356803 59467 2 20 prime_59467
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_128449081 : Nat.Prime 128449081 :=
  prime_of_pocklington 128449081 356803 2 28 prime_356803
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_84776393461 : Nat.Prime 84776393461 :=
  prime_of_pocklington 84776393461 128449081 2 38 prime_128449081
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_950004265123967 : Nat.Prime 950004265123967 :=
  prime_of_pocklington 950004265123967 84776393461 2 52 prime_84776393461
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_152000682419834719 : Nat.Prime 152000682419834719 :=
  prime_of_morrison 152000682419834719 950004265123967 3
    152000682419834717 152000682419834718 60 prime_950004265123967
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_7516059556156871637392485123 :
    Nat.Prime 7516059556156871637392485123 :=
  prime_of_pocklington 7516059556156871637392485123 152000682419834719 2 96
    prime_152000682419834719
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_820182874317236709619281527633142333975795559 :
    Nat.Prime 820182874317236709619281527633142333975795559 :=
  prime_of_pocklington 820182874317236709619281527633142333975795559
    7516059556156871637392485123 2 152 prime_7516059556156871637392485123
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_367478320848621250336717351139591903412799584432543947 :
    Nat.Prime 367478320848621250336717351139591903412799584432543947 :=
  prime_of_morrison 367478320848621250336717351139591903412799584432543947
    820182874317236709619281527633142333975795559 2
    367478320848621250336717351139591903412799584432543944
    367478320848621250336717351139591903412799584432543945 182
    prime_820182874317236709619281527633142333975795559
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_197926028478992497158857985627891036729554332972874765117881 :
    Nat.Prime 197926028478992497158857985627891036729554332972874765117881 :=
  prime_of_morrison 197926028478992497158857985627891036729554332972874765117881
    367478320848621250336717351139591903412799584432543947 17
    24740753559874062144857248203486379591194291621609345639734
    24740753559874062144857248203486379591194291621609345639735 200
    prime_367478320848621250336717351139591903412799584432543947
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_target : Nat.Prime (2 ^ 251 + 671) := by
  have heq : (2 : ℕ) ^ 251 + 671 =
      3618502788666131106986593281521497120414687020801267626233049500247285301919 := by
    decide +kernel
  rw [heq]
  exact prime_of_pocklington
    3618502788666131106986593281521497120414687020801267626233049500247285301919
    197926028478992497158857985627891036729554332972874765117881 2 256
    prime_197926028478992497158857985627891036729554332972874765117881
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma prime_mod6 (m : ℕ) (hm : m.Prime) :
    m = 2 ∨ m = 3 ∨ m % 6 = 1 ∨ m % 6 = 5 := by
  by_cases h2 : m = 2
  · exact Or.inl h2
  · by_cases h3 : m = 3
    · exact Or.inr (Or.inl h3)
    · have hnd2 : ¬ 2 ∣ m :=
        fun hd => h2 ((hm.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
      have hnd3 : ¬ 3 ∣ m :=
        fun hd => h3 ((hm.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
      omega

private lemma le_nth_prime_250 : 671 ≤ Nat.nth Nat.Prime 250 := by
  by_contra hlt
  push Not at hlt
  have hle : Nat.nth Nat.Prime 250 ≤ 671 := le_of_lt hlt
  have h1 : 250 = Nat.count Nat.Prime (Nat.nth Nat.Prime 250) :=
    (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 250).symm
  have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime 250) ≤ Nat.count Nat.Prime 671 :=
    Nat.count_monotone Nat.Prime hle
  have h3 : Nat.count Nat.Prime 671 ≤
      Nat.count (fun m : ℕ => m = 2 ∨ m = 3 ∨ m % 6 = 1 ∨ m % 6 = 5) 671 := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    exact Finset.card_le_card (Finset.monotone_filter_right _ fun m _ hm => prime_mod6 m hm)
  have h4 : Nat.count (fun m : ℕ => m = 2 ∨ m = 3 ∨ m % 6 = 1 ∨ m % 6 = 5) 671 < 250 := by
    decide +kernel
  omega

end OeisA69923H1Proof

theorem OMA.solution : OMA.R_OeisA69923_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hp : Nat.Prime (2 ^ 251 + 671) := OeisA69923H1Proof.prime_target
  have hle250 : 671 ≤ Nat.nth Nat.Prime (251 - 1) := OeisA69923H1Proof.le_nth_prime_250
  generalize (2 : ℕ) ^ 251 = N at hp ⊢
  have hmem : N + 671 ∈ Finset.Ioc N (N + Nat.nth Nat.Prime (251 - 1)) := by
    rw [Finset.mem_Ioc]
    exact ⟨Nat.lt_add_of_pos_right (by decide), Nat.add_le_add_left hle250 N⟩
  have hterm : 0 < ArithmeticFunction.vonMangoldt (N + 671) := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hle : ArithmeticFunction.vonMangoldt (N + 671) ≤
      ∑ m ∈ Finset.Ioc N (N + Nat.nth Nat.Prime (251 - 1)),
        ArithmeticFunction.vonMangoldt m :=
    Finset.single_le_sum (f := fun m => ArithmeticFunction.vonMangoldt m)
      (fun m _ => ArithmeticFunction.vonMangoldt_nonneg) hmem
  exact lt_of_lt_of_le hterm hle
