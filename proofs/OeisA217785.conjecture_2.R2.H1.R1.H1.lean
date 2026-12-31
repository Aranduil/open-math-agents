import OMAReductions.R_OeisA217785_conjecture_2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- ECPP verifier adapted from OeisA231577.conjecture.R1.H2.R1.H2.R1.H3.R1.H2
-- (credits: @mjkang-estrella, @irreg, @Falcury, @bigdegenenergy, @sashaMSU, Lean FRO HexECPP).

namespace OMA.P_OeisA217785_conjecture_2_R2_H1_R1_H1

namespace ECPP

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]

open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)
open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

end ECPP
namespace JacECPP

open WeierstrassCurve ECPP

/-- Jacobian doubling on `y^2 = x^3 + a x + b` modulo `n`; no division. -/
def jdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := Y*Y % n
  let S := X*(4*YY) % n
  let ZZ := Z*Z % n
  let M := (3*(X*X % n) + a*(ZZ*ZZ % n)) % n
  let X3 := (M*M + 2*(n - S)) % n
  (X3, (M*(S + n - X3) + 8*(n - YY*YY % n)) % n, Y*(2*Z) % n)

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def jadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := Z*Z % n
  let H := x*ZZ % n + (n - X)
  let r := (y*Z % n)*ZZ % n + (n - Y)
  let HH := H*H % n
  let HHH := H*HH % n
  let V := X*HH % n
  let X3 := (r*r + (n - HHH) + 2*(n - V)) % n
  (X3, (r*(V + n - X3) + (n - Y*HHH % n)) % n, Z*H % n)

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def jstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := jdbl n a s.1 s.2.1 s.2.2
  cond (q.testBit k) (jadd n x y d.1 d.2.1 d.2.2) d

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def lad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := jstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (lad n a x y q k t)

section field

variable {p n a b : ℕ} [Fact p.Prime]

theorem cast_n (hp : p ∣ n) : ((n : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr hp

theorem cast_nsub (hp : p ∣ n) {t : ℕ} (h : t ≤ n) : (((n - t : ℕ)) : ZMod p) = -(t : ZMod p) := by
  rw [Nat.cast_sub h, cast_n hp, zero_sub]

theorem cast_addnsub (hp : p ∣ n) {t : ℕ} (u : ℕ) (h : t ≤ n) :
    (((u + n - t : ℕ)) : ZMod p) = (u : ZMod p) - t := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, cast_n hp, add_zero]

/-- The Jacobian triple `s` represents the affine point `V` over `ZMod p`; coordinates are reduced. -/
def Inv (p n a b : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point) : Prop :=
  s.1 < n ∧ s.2.1 < n ∧
  ∃ (x y : ZMod p) (h : (shortCurve p a b).toAffine.Nonsingular x y),
    V = .some _ _ h ∧ (s.2.2 : ZMod p) ≠ 0 ∧
      (s.1 : ZMod p) = x * (s.2.2 : ZMod p)^2 ∧ (s.2.1 : ZMod p) = y * (s.2.2 : ZMod p)^3

theorem jdbl_Z (hp : p ∣ n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.2 : ZMod p) = 2 * (Y : ZMod p) * Z := by
  simp only [jdbl, cast_mod hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem jdbl_X (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1]
  ring

theorem jdbl_Y (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4) *
        (4 * X * (Y : ZMod p)^2 - ((3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2))
        - 8 * (Y : ZMod p)^4 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1,
    cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem two_ne (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

theorem jdbl_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hz : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jdbl n a X Y Z) (V + V) := by
  obtain ⟨-, -, x, y, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY
  have h2 := two_ne (p := p) hp3
  rw [jdbl_Z hp] at hz
  have hYne : (Y : ZMod p) ≠ 0 := by
    intro h0; apply hz; rw [h0]; ring
  have hy : y ≠ 0 := by
    intro h0; apply hYne; rw [hY, h0]; ring
  have hneg : y ≠ (shortCurve p a b).toAffine.negY x y := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero] at e
    have : (2 : ZMod p) * y = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact hy h
  have hxy' : ¬(x = x ∧ y = (shortCurve p a b).toAffine.negY x y) := fun e => hneg e.2
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x x y y := ⟨_, rfl⟩
  have hℓ : ℓ * (2 * y) = 3 * x^2 + a := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero, mul_zero, add_zero]
    have hd : y - -y = 2 * y := by ring
    rw [hd, div_mul_cancel₀ _ (mul_ne_zero h2 hy)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hxy hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jdbl_Z hp]; exact hz
  · rw [jdbl_X hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^8) * (3 * x^2 + a + 2 * y * ℓ)) * hℓ
  · rw [jdbl_Y hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^12) *
      (12 * x * y^2 - (3 * x^2 + a)^2 - (3 * x^2 + a) * (2 * y * ℓ) - (2 * y * ℓ)^2)) * hℓ

theorem jdbl_X_lt (hn : 0 < n) (X Y Z : ℕ) : (jdbl n a X Y Z).1 < n := Nat.mod_lt _ hn

theorem jadd_Z (hp : p ∣ n) (x y : ℕ) {X : ℕ} (Y Z : ℕ) (hX : X ≤ n) :
    ((jadd n x y X Y Z).2.2 : ZMod p) = (Z : ZMod p) * ((x : ZMod p) * (Z : ZMod p)^2 - X) := by
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, cast_nsub hp hX]
  ring

theorem jadd_X (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
        - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _)]
  ring

theorem jadd_Y (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).2.1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y) *
        (X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 -
          (((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
            - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2))
        - Y * ((x : ZMod p) * (Z : ZMod p)^2 - X)^3 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem jadd_inv (hp : p ∣ n) (hn : 0 < n) {x y X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jadd n x y X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jadd n x y X Y Z) (V + .some _ _ hW) := by
  obtain ⟨hXn, hYn, x₁, y₁, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY hXn hYn
  rw [jadd_Z hp x y Y Z hXn.le] at hz
  have hne : x₁ ≠ (x : ZMod p) := by
    intro e
    apply hz
    rw [hX, e]; ring
  have hxy' : ¬(x₁ = (x : ZMod p) ∧ y₁ = (shortCurve p a b).toAffine.negY x y) := fun e => hne e.1
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x₁ x y₁ y := ⟨_, rfl⟩
  have hℓ : ℓ * (x₁ - x) = y₁ - y := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_neg hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hW hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jadd_Z hp x y Y Z hXn.le]; exact hz
  · rw [jadd_X hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^6) * ((y₁ - y) + ℓ * (x₁ - x))) * hℓ
  · rw [jadd_Y hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^9) *
      ((y₁ - y)^2 + (y₁ - y) * (ℓ * (x₁ - x)) + (ℓ * (x₁ - x))^2 - 3 * x₁ * (x₁ - x)^2
        + (x₁ - x)^3)) * hℓ

theorem jstep_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b s V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jstep n a x y q k s)
      (V + V + (if q.testBit k then .some _ _ hW else 0)) := by
  obtain ⟨X, Y, Z⟩ := s
  unfold jstep at hz ⊢
  cases hb : q.testBit k
  · simp only [hb, cond_false, Bool.false_eq_true, if_false, add_zero] at hz ⊢
    exact jdbl_inv hp hn hp3 h hz
  · simp only [hb, cond_true, if_true] at hz ⊢
    have hd : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0 := by
      intro h0
      apply hz
      rw [jadd_Z hp x y _ _ (jdbl_X_lt hn X Y Z).le, h0, zero_mul]
    exact jadd_inv hp hn (jdbl_inv hp hn hp3 h hd) hW hz

theorem jstep_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    (h0 : (s.2.2 : ZMod p) = 0) : ((jstep n a x y q k s).2.2 : ZMod p) = 0 := by
  have hd : ((jdbl n a s.1 s.2.1 s.2.2).2.2 : ZMod p) = 0 := by
    rw [jdbl_Z hp, h0, mul_zero]
  unfold jstep
  cases hb : q.testBit k
  · simpa only [hb, cond_false] using hd
  · simp only [cond_true]
    rw [jadd_Z hp x y _ _ (jdbl_X_lt hn _ _ _).le, hd, zero_mul]

theorem lad_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q : ℕ} :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ), (s.2.2 : ZMod p) = 0 →
      ((lad n a x y q k s).2.2 : ZMod p) = 0
  | 0, s, h0 => by simpa only [lad] using h0
  | k+1, s, h0 => by
    have ht := jstep_Z0 (a := a) (x := x) (y := y) (q := q) (k := k) hp hn h0
    unfold lad
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false]
      exact lad_Z0 hp hn k _ ht
    · simpa only [hb, cond_true] using ht

theorem lad_rep (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q : ℕ}
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p)) :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point),
      Inv p n a b s V → ((lad n a x y q k s).2.2 : ZMod p) ≠ 0 →
      Inv p n a b (lad n a x y q k s)
        ((2^k) • V + (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point))
  | 0, s, V, h, _ => by
    simpa only [lad, pow_zero, one_nsmul, Nat.mod_one, zero_nsmul, add_zero] using h
  | k+1, s, V, h, hz => by
    unfold lad at hz ⊢
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false] at hz ⊢
      have ht : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0 := fun h0 => hz (lad_Z0 hp hn k _ h0)
      have hstep := jstep_inv hp hn hp3 h hW ht
      have hrec := lad_rep hp hn hp3 hW k _ _ hstep hz
      have hscalar : (2^k) • (V + V + (if q.testBit k then
            (.some _ _ hW : (shortCurve p a b).toAffine.Point) else 0)) +
          (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) =
          (2^(k+1)) • V + (q % 2^(k+1)) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) := by
        rw [bit_mod_succ]
        cases hbit : q.testBit k
        · simp [pow_succ, mul_nsmul, nsmul_add, two_nsmul]
        · simp [pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
          abel
      rw [← hscalar]
      exact hrec
    · simp only [hb, cond_true] at hz
      exact absurd (by rw [Nat.eq_of_beq_eq_true hb, Nat.cast_zero]) hz

end field

/-- One ECPP link: `(x, y)` lies on `y^2 = x^3 + a x + b` modulo `n` (with `b` recovered from the
point), the curve is nonsingular, and `(q - 1) • (x, y) = -(x, y)` modulo every prime factor of `n`. -/
def jcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)

theorem cast_ne_zero_of_gcd {p n t : ℕ} (hpp : p.Prime) (hp : p ∣ n) (h : Nat.gcd t n = 1) :
    (t : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
  have := Nat.dvd_gcd hd hp
  rw [h] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

theorem log2_split {e : ℕ} (he : e ≠ 0) : 2 ^ Nat.log2 e + e % 2 ^ Nat.log2 e = e := by
  have h1 := Nat.log2_self_le he
  have h2 := Nat.lt_log2_self (n := e)
  have h3 : e - 2 ^ Nat.log2 e < 2 ^ Nat.log2 e := by
    rw [pow_succ] at h2; omega
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h3]
  omega

theorem jsound (n a x y q : ℕ) (hq : q.Prime) (h : jcheck n a x y q = true) : n.Prime := by
  simp only [jcheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hm⟩, hxn⟩, hyn⟩, hq2⟩, hdisc⟩, hsize⟩, hgZ⟩, hH⟩, hgr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hpp⟩
  have hn : 0 < n := by omega
  have hp3 := prime_divisor_gt_three hpp hp hm
  set b := (y*y + (n - (x*x*x + a*x) % n)) % n with hb
  set s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1) with hs
  have hbcast : (b : ZMod p) = (y : ZMod p)^2 - ((x : ZMod p)^3 + a * x) := by
    rw [hb, cast_mod hp, Nat.cast_add, cast_nsub hp (Nat.mod_lt _ hn).le, cast_mod hp]
    push_cast
    ring
  -- the curve is elliptic modulo p
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    have := cast_ne_zero_of_gcd hpp hp hdisc
    rw [cast_mod hp] at this
    intro h0
    apply this
    push_cast
    linear_combination h0
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz'
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  have : (shortCurve p a b).toAffine.IsElliptic := by
    apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
    rw [WeierstrassCurve.Δ_of_isShortNF]
    dsimp [shortCurve]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h16) hD)
  -- the base point
  have heq : (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [shortCurve]
    simp only [zero_mul, add_zero]
    rw [hbcast]
    ring
  have hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  let W : (shortCurve p a b).toAffine.Point := .some _ _ hW
  have hW0 : W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hW
  have hinit : Inv p n a b (x, y, 1) W :=
    ⟨hxn, hyn, _, _, hW, rfl, by simp, by simp, by simp⟩
  have hZ : (s.2.2 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd hpp hp hgZ
  have hrep := lad_rep hp hn hp3 hW (Nat.log2 (q-1)) _ _ hinit hZ
  have he : q - 1 ≠ 0 := by omega
  have hscal : (2 ^ Nat.log2 (q-1)) • W + ((q-1) % 2 ^ Nat.log2 (q-1)) • W = (q-1) • W := by
    rw [← add_nsmul, log2_split he]
  rw [hscal] at hrep
  obtain ⟨hXn, hYn, x₁, y₁, h₁, hV, -, hX, hY⟩ := hrep
  -- the final point has the abscissa of the base point and a different ordinate
  have hHc := congrArg (fun t : ℕ => (t : ZMod p)) hH
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hHc
  rw [cast_nsub hp hXn.le, hX] at hHc
  have hx : x₁ = (x : ZMod p) := by
    have h0 : ((x : ZMod p) - x₁) * (s.2.2 : ZMod p)^2 = 0 := by linear_combination hHc
    rcases mul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hZ
  have hrc := cast_ne_zero_of_gcd hpp hp hgr
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul] at hrc
  rw [cast_nsub hp hYn.le, hY] at hrc
  have hy : y₁ ≠ (y : ZMod p) := by
    intro e
    apply hrc
    rw [e]; ring
  have hneg : y₁ = (shortCurve p a b).toAffine.negY x y :=
    (WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hW.left hx).resolve_left hy
  have hsum : (q - 1) • W + W = 0 := by
    rw [hV]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hneg
  have hzero : q • W = 0 := by
    have e : q = (q - 1) + 1 := by omega
    rw [e, succ_nsmul]
    exact hsum
  have hl := prime_order_le_card hq hW0 hzero
  have hu := card_short_le p a b
  have hpn : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [pow_two] using this
  have hq1 : q - 1 ≤ 2 * p := by omega
  have : (q - 1) * (q - 1) ≤ 4 * n := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hq1 hq1
      _ = 4 * (p * p) := by ring
      _ ≤ 4 * n := by omega
  omega


/- The following variant of the ladder uses the Nat primitives directly for
kernel evaluation. It computes the same predicate as jcheck. -/
def fastjdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := (Nat.mod (Nat.mul Y Y) n)
  let S := (Nat.mod (Nat.mul X (Nat.mul 4 YY)) n)
  let ZZ := (Nat.mod (Nat.mul Z Z) n)
  let M := (Nat.mod (Nat.add (Nat.mul 3 (Nat.mod (Nat.mul X X) n)) (Nat.mul a (Nat.mod (Nat.mul ZZ ZZ) n))) n)
  let X3 := (Nat.mod (Nat.add (Nat.mul M M) (Nat.mul 2 (Nat.sub n S))) n)
  (X3, (Nat.mod (Nat.add (Nat.mul M (Nat.sub (Nat.add S n) X3)) (Nat.mul 8 (Nat.sub n (Nat.mod (Nat.mul YY YY) n)))) n), (Nat.mod (Nat.mul Y (Nat.mul 2 Z)) n))

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def fastjadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := (Nat.mod (Nat.mul Z Z) n)
  let H := (Nat.add (Nat.mod (Nat.mul x ZZ) n) (Nat.sub n X))
  let r := (Nat.add (Nat.mod (Nat.mul (Nat.mod (Nat.mul y Z) n) ZZ) n) (Nat.sub n Y))
  let HH := (Nat.mod (Nat.mul H H) n)
  let HHH := (Nat.mod (Nat.mul H HH) n)
  let V := (Nat.mod (Nat.mul X HH) n)
  let X3 := (Nat.mod (Nat.add (Nat.add (Nat.mul r r) (Nat.sub n HHH)) (Nat.mul 2 (Nat.sub n V))) n)
  (X3, (Nat.mod (Nat.add (Nat.mul r (Nat.sub (Nat.add V n) X3)) (Nat.sub n (Nat.mod (Nat.mul Y HHH) n))) n), (Nat.mod (Nat.mul Z H) n))

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def fastjstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := fastjdbl n a s.1 s.2.1 s.2.2
  cond (Nat.beq (Nat.land 1 (Nat.shiftRight q k)) 0) d (fastjadd n x y d.1 d.2.1 d.2.2)

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def fastlad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := fastjstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (fastlad n a x y q k t)

def fastjcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := fastlad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)


private theorem step_eq (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) :
    fastjstep n a x y q k s = jstep n a x y q k s := by
  unfold jstep fastjstep
  have ht : q.testBit k = !(Nat.beq (Nat.land 1 (Nat.shiftRight q k)) 0) := by
    unfold Nat.testBit
    change (Nat.land 1 (Nat.shiftRight q k) != 0) = _
    generalize Nat.land 1 (Nat.shiftRight q k) = x
    cases x <;> rfl
  rw [ht]
  cases Nat.beq (Nat.land 1 (Nat.shiftRight q k)) 0 <;> rfl

private theorem ladder_eq (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) :
    fastlad n a x y q k s = lad n a x y q k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [fastlad, lad, step_eq, ih]

theorem check_eq (n a x y q : ℕ) : fastjcheck n a x y q = jcheck n a x y q := by
  simp only [fastjcheck, jcheck, ladder_eq]

end JacECPP


private structure Link where
  tAbs : ℕ
  cofactor : ℕ
  seed : ℕ
  k : ℕ

private abbrev L := Link.mk

private def next (n : ℕ) (l : Link) : ℕ :=
  (if l.seed % 2 = 1 then n + 1 + l.tAbs else n + 1 - l.tAbs) / l.cofactor

private def verifyLink (n : ℕ) (l : Link) : Bool :=
  let x := l.seed / 8
  let a := if l.seed / 2 % 4 = 1 then 0 else l.k
  let b := if l.seed / 2 % 4 = 2 then 0 else l.k
  let t := (x * (x * x + a) + b) % n
  let Y := t * t % n
  let X := x * t % n
  let A := a * Y % n
  let P := JacECPP.fastlad n A X Y l.cofactor (Nat.log2 l.cofactor) (X, Y, 1)
  let Z := P.2.2 * P.2.2 % n
  JacECPP.fastjcheck n (A * (Z * Z % n) % n) P.1 P.2.1 (next n l)

private theorem link_sound (n : ℕ) (l : Link) (hp : Nat.Prime (next n l))
    (h : verifyLink n l = true) : Nat.Prime n := by
  unfold verifyLink at h
  dsimp only at h
  rw [JacECPP.check_eq] at h
  exact JacECPP.jsound n _ _ _ _ hp h

private def verifyBlock (q : ℕ) : List Link → ℕ → Bool
  | [], n => n == q
  | l :: ls, n => verifyLink n l && verifyBlock q ls (next n l)

private theorem block_sound (q : ℕ) (ls : List Link) (n : ℕ)
    (hp : Nat.Prime q) (h : verifyBlock q ls n = true) : Nat.Prime n := by
  induction ls generalizing n with
  | nil =>
    simp only [verifyBlock, beq_iff_eq] at h
    exact h.symm ▸ hp
  | cons l ls ih =>
    rw [verifyBlock, Bool.and_eq_true] at h
    exact link_sound n l (ih _ h.2) h.1

namespace Terminal

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr


theorem certifiedPrimes (cs : List Certificate) (good : checkAll cs [] = true)
    {factors : List ℕ} (h : factors.all (fun p => (cs.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound cs [] (by simp) good
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)

end Terminal


private def polyPAcc : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, s, acc => polyPAcc k s (acc * s + (k + 1))

private theorem polyPAcc_eq (n s acc : ℕ) :
    polyPAcc n s acc = OeisA217785.polyP n s + acc * s ^ n := by
  induction n generalizing acc with
  | zero => simp [polyPAcc, OeisA217785.polyP]
  | succ k ih =>
    simp only [polyPAcc, ih, OeisA217785.polyP, Finset.sum_range_succ]
    ring

private theorem polyPAcc_zero (n s : ℕ) : polyPAcc n s 0 = OeisA217785.polyP n s := by
  simp [polyPAcc_eq]

private theorem witness_of {n s : ℕ} (h1 : n < s) (h2 : s < 12 * n ^ 2)
    (hp : Nat.Prime (polyPAcc n s 0)) :
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (OeisA217785.polyP n s).Prime :=
  ⟨s, h1, h2, by rwa [← polyPAcc_zero]⟩

private inductive RangeProof (P : ℕ → Prop) : ℕ → ℕ → Type
  | nil (lo : ℕ) : RangeProof P lo lo
  | cons {lo hi : ℕ} : P lo → RangeProof P (lo + 1) hi → RangeProof P lo hi

private theorem RangeProof.get {P : ℕ → Prop} {lo hi : ℕ} :
    RangeProof P lo hi → ∀ n, lo ≤ n → n < hi → P n
  | .nil _, _, h1, h2 => by omega
  | .cons hp rest, n, h1, h2 =>
    if h : n = lo then h ▸ hp else rest.get n (by omega) h2

private def termCerts : List Terminal.Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨313, 10, [2, 2, 2, 3, 13]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨383, 5, [2, 191]⟩,
  ⟨389, 2, [2, 2, 97]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨439, 15, [2, 3, 73]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨619, 2, [2, 3, 103]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨691, 3, [2, 3, 5, 23]⟩,
  ⟨709, 2, [2, 2, 3, 59]⟩,
  ⟨743, 5, [2, 7, 53]⟩,
  ⟨751, 3, [2, 3, 5, 5, 5]⟩,
  ⟨761, 6, [2, 2, 2, 5, 19]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨839, 11, [2, 419]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨883, 2, [2, 3, 3, 7, 7]⟩,
  ⟨907, 2, [2, 3, 151]⟩,
  ⟨929, 3, [2, 2, 2, 2, 2, 29]⟩,
  ⟨953, 3, [2, 2, 2, 7, 17]⟩,
  ⟨971, 6, [2, 5, 97]⟩,
  ⟨991, 6, [2, 3, 3, 5, 11]⟩,
  ⟨1049, 3, [2, 2, 2, 131]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨1091, 2, [2, 5, 109]⟩,
  ⟨1093, 5, [2, 2, 3, 7, 13]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨1109, 2, [2, 2, 277]⟩,
  ⟨1129, 11, [2, 2, 2, 3, 47]⟩,
  ⟨1163, 5, [2, 7, 83]⟩,
  ⟨1187, 2, [2, 593]⟩,
  ⟨1223, 5, [2, 13, 47]⟩,
  ⟨1229, 2, [2, 2, 307]⟩,
  ⟨1301, 2, [2, 2, 5, 5, 13]⟩,
  ⟨1303, 6, [2, 3, 7, 31]⟩,
  ⟨1307, 2, [2, 653]⟩,
  ⟨1319, 13, [2, 659]⟩,
  ⟨1373, 2, [2, 2, 7, 7, 7]⟩,
  ⟨1399, 13, [2, 3, 233]⟩,
  ⟨1451, 2, [2, 5, 5, 29]⟩,
  ⟨1481, 3, [2, 2, 2, 5, 37]⟩,
  ⟨1483, 2, [2, 3, 13, 19]⟩,
  ⟨1487, 5, [2, 743]⟩,
  ⟨1511, 11, [2, 5, 151]⟩,
  ⟨1531, 2, [2, 3, 3, 5, 17]⟩,
  ⟨1559, 19, [2, 19, 41]⟩,
  ⟨1609, 7, [2, 2, 2, 3, 67]⟩,
  ⟨1627, 3, [2, 3, 271]⟩,
  ⟨1667, 2, [2, 7, 7, 17]⟩,
  ⟨1699, 3, [2, 3, 283]⟩,
  ⟨1721, 3, [2, 2, 2, 5, 43]⟩,
  ⟨1733, 2, [2, 2, 433]⟩,
  ⟨1753, 7, [2, 2, 2, 3, 73]⟩,
  ⟨1861, 2, [2, 2, 3, 5, 31]⟩,
  ⟨1871, 14, [2, 5, 11, 17]⟩,
  ⟨1873, 10, [2, 2, 2, 2, 3, 3, 13]⟩,
  ⟨1951, 3, [2, 3, 5, 5, 13]⟩,
  ⟨1979, 2, [2, 23, 43]⟩,
  ⟨1999, 3, [2, 3, 3, 3, 37]⟩,
  ⟨2003, 5, [2, 7, 11, 13]⟩,
  ⟨2011, 3, [2, 3, 5, 67]⟩,
  ⟨2029, 2, [2, 2, 3, 13, 13]⟩,
  ⟨2081, 3, [2, 2, 2, 2, 2, 5, 13]⟩,
  ⟨2153, 3, [2, 2, 2, 269]⟩,
  ⟨2237, 2, [2, 2, 13, 43]⟩,
  ⟨2251, 7, [2, 3, 3, 5, 5, 5]⟩,
  ⟨2441, 6, [2, 2, 2, 5, 61]⟩,
  ⟨2447, 5, [2, 1223]⟩,
  ⟨2459, 2, [2, 1229]⟩,
  ⟨2477, 2, [2, 2, 619]⟩,
  ⟨2531, 2, [2, 5, 11, 23]⟩,
  ⟨2647, 3, [2, 3, 3, 3, 7, 7]⟩,
  ⟨2689, 19, [2, 2, 2, 2, 2, 2, 2, 3, 7]⟩,
  ⟨2837, 2, [2, 2, 709]⟩,
  ⟨2963, 2, [2, 1481]⟩,
  ⟨2971, 10, [2, 3, 3, 3, 5, 11]⟩,
  ⟨3037, 2, [2, 2, 3, 11, 23]⟩,
  ⟨3407, 5, [2, 13, 131]⟩,
  ⟨3467, 2, [2, 1733]⟩,
  ⟨3631, 15, [2, 3, 5, 11, 11]⟩,
  ⟨4013, 2, [2, 2, 17, 59]⟩,
  ⟨4093, 2, [2, 2, 3, 11, 31]⟩,
  ⟨4211, 6, [2, 5, 421]⟩,
  ⟨4231, 3, [2, 3, 3, 5, 47]⟩,
  ⟨4271, 7, [2, 5, 7, 61]⟩,
  ⟨4397, 2, [2, 2, 7, 157]⟩,
  ⟨4507, 2, [2, 3, 751]⟩,
  ⟨4603, 2, [2, 3, 13, 59]⟩,
  ⟨4651, 3, [2, 3, 5, 5, 31]⟩,
  ⟨4789, 2, [2, 2, 3, 3, 7, 19]⟩,
  ⟨5009, 3, [2, 2, 2, 2, 313]⟩,
  ⟨5167, 6, [2, 3, 3, 7, 41]⟩,
  ⟨5351, 11, [2, 5, 5, 107]⟩,
  ⟨5431, 3, [2, 3, 5, 181]⟩,
  ⟨5441, 3, [2, 2, 2, 2, 2, 2, 5, 17]⟩,
  ⟨5869, 2, [2, 2, 3, 3, 163]⟩,
  ⟨6067, 2, [2, 3, 3, 337]⟩,
  ⟨6247, 5, [2, 3, 3, 347]⟩,
  ⟨6271, 11, [2, 3, 5, 11, 19]⟩,
  ⟨6449, 3, [2, 2, 2, 2, 13, 31]⟩,
  ⟨7039, 3, [2, 3, 3, 17, 23]⟩,
  ⟨7433, 3, [2, 2, 2, 929]⟩,
  ⟨7541, 2, [2, 2, 5, 13, 29]⟩,
  ⟨8087, 5, [2, 13, 311]⟩,
  ⟨8123, 2, [2, 31, 131]⟩,
  ⟨8161, 7, [2, 2, 2, 2, 2, 3, 5, 17]⟩,
  ⟨8233, 10, [2, 2, 2, 3, 7, 7, 7]⟩,
  ⟨8243, 2, [2, 13, 317]⟩,
  ⟨8353, 5, [2, 2, 2, 2, 2, 3, 3, 29]⟩,
  ⟨8623, 3, [2, 3, 3, 479]⟩,
  ⟨9029, 2, [2, 2, 37, 61]⟩,
  ⟨9133, 6, [2, 2, 3, 761]⟩,
  ⟨9629, 2, [2, 2, 29, 83]⟩,
  ⟨10453, 5, [2, 2, 3, 13, 67]⟩,
  ⟨10589, 2, [2, 2, 2647]⟩,
  ⟨11953, 5, [2, 2, 2, 2, 3, 3, 83]⟩,
  ⟨13171, 11, [2, 3, 5, 439]⟩,
  ⟨13841, 6, [2, 2, 2, 2, 5, 173]⟩,
  ⟨13907, 2, [2, 17, 409]⟩,
  ⟨14771, 2, [2, 5, 7, 211]⟩,
  ⟨16361, 3, [2, 2, 2, 5, 409]⟩,
  ⟨16901, 2, [2, 2, 5, 5, 13, 13]⟩,
  ⟨17333, 2, [2, 2, 7, 619]⟩,
  ⟨19603, 2, [2, 3, 3, 3, 3, 11, 11]⟩,
  ⟨21179, 2, [2, 10589]⟩,
  ⟨23563, 2, [2, 3, 3, 7, 11, 17]⟩,
  ⟨27551, 17, [2, 5, 5, 19, 29]⟩,
  ⟨28663, 3, [2, 3, 17, 281]⟩,
  ⟨31513, 7, [2, 2, 2, 3, 13, 101]⟩,
  ⟨34511, 7, [2, 5, 7, 17, 29]⟩,
  ⟨34667, 2, [2, 17333]⟩,
  ⟨35381, 3, [2, 2, 5, 29, 61]⟩,
  ⟨35731, 2, [2, 3, 3, 5, 397]⟩,
  ⟨36821, 2, [2, 2, 5, 7, 263]⟩,
  ⟨37379, 2, [2, 11, 1699]⟩,
  ⟨45557, 3, [2, 2, 7, 1627]⟩,
  ⟨45697, 10, [2, 2, 2, 2, 2, 2, 2, 3, 7, 17]⟩,
  ⟨48523, 3, [2, 3, 8087]⟩,
  ⟨50773, 11, [2, 2, 3, 4231]⟩,
  ⟨52369, 13, [2, 2, 2, 2, 3, 1091]⟩,
  ⟨55103, 5, [2, 27551]⟩,
  ⟨56131, 2, [2, 3, 5, 1871]⟩,
  ⟨59887, 3, [2, 3, 3, 3, 1109]⟩,
  ⟨61363, 3, [2, 3, 3, 7, 487]⟩,
  ⟨64171, 7, [2, 3, 3, 5, 23, 31]⟩,
  ⟨64381, 2, [2, 2, 3, 5, 29, 37]⟩,
  ⟨66089, 3, [2, 2, 2, 11, 751]⟩,
  ⟨69739, 2, [2, 3, 59, 197]⟩,
  ⟨70379, 6, [2, 7, 11, 457]⟩,
  ⟨73643, 2, [2, 36821]⟩,
  ⟨88093, 2, [2, 2, 3, 3, 2447]⟩,
  ⟨93323, 2, [2, 29, 1609]⟩,
  ⟨98123, 2, [2, 71, 691]⟩,
  ⟨108401, 3, [2, 2, 2, 2, 5, 5, 271]⟩,
  ⟨108821, 2, [2, 2, 5, 5441]⟩,
  ⟨115859, 2, [2, 53, 1093]⟩,
  ⟨120671, 13, [2, 5, 11, 1097]⟩,
  ⟨128981, 2, [2, 2, 5, 6449]⟩,
  ⟨134753, 3, [2, 2, 2, 2, 2, 4211]⟩,
  ⟨134789, 2, [2, 2, 31, 1087]⟩,
  ⟨143243, 5, [2, 11, 17, 383]⟩,
  ⟨144271, 12, [2, 3, 3, 5, 7, 229]⟩,
  ⟨152533, 2, [2, 2, 3, 3, 19, 223]⟩,
  ⟨155653, 2, [2, 2, 3, 7, 17, 109]⟩,
  ⟨176641, 14, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 23]⟩,
  ⟨208003, 2, [2, 3, 34667]⟩,
  ⟨209477, 2, [2, 2, 52369]⟩,
  ⟨216803, 2, [2, 108401]⟩,
  ⟨231719, 11, [2, 115859]⟩,
  ⟨263561, 3, [2, 2, 2, 5, 11, 599]⟩,
  ⟨279977, 3, [2, 2, 2, 79, 443]⟩,
  ⟨286487, 5, [2, 143243]⟩,
  ⟨296507, 5, [2, 7, 21179]⟩,
  ⟨372061, 11, [2, 2, 3, 3, 3, 5, 13, 53]⟩,
  ⟨380291, 2, [2, 5, 17, 2237]⟩,
  ⟨385013, 2, [2, 2, 101, 953]⟩,
  ⟨431267, 2, [2, 11, 19603]⟩,
  ⟨444271, 3, [2, 3, 5, 59, 251]⟩,
  ⟨465643, 3, [2, 3, 3, 3, 8623]⟩,
  ⟨493817, 3, [2, 2, 2, 17, 3631]⟩,
  ⟨499439, 13, [2, 29, 79, 109]⟩,
  ⟨527123, 2, [2, 263561]⟩,
  ⟨567401, 11, [2, 2, 2, 5, 5, 2837]⟩,
  ⟨581527, 3, [2, 3, 3, 3, 11, 11, 89]⟩,
  ⟨584303, 5, [2, 197, 1483]⟩,
  ⟨592483, 5, [2, 3, 11, 47, 191]⟩,
  ⟨600751, 3, [2, 3, 3, 3, 5, 5, 5, 89]⟩,
  ⟨673247, 5, [2, 7, 19, 2531]⟩,
  ⟨696763, 2, [2, 3, 3, 3, 3, 11, 17, 23]⟩,
  ⟨777877, 5, [2, 2, 3, 11, 71, 83]⟩,
  ⟨815231, 7, [2, 5, 13, 6271]⟩,
  ⟨937747, 2, [2, 3, 3, 59, 883]⟩,
  ⟨1162621, 6, [2, 2, 3, 3, 3, 5, 2153]⟩,
  ⟨1336481, 3, [2, 2, 2, 2, 2, 5, 8353]⟩,
  ⟨1482121, 31, [2, 2, 2, 3, 3, 5, 23, 179]⟩,
  ⟨1595101, 6, [2, 2, 3, 5, 5, 13, 409]⟩,
  ⟨1731253, 2, [2, 2, 3, 144271]⟩,
  ⟨2124401, 3, [2, 2, 2, 2, 5, 5, 47, 113]⟩,
  ⟨2134763, 2, [2, 7, 139, 1097]⟩,
  ⟨2167367, 5, [2, 233, 4651]⟩,
  ⟨2343641, 3, [2, 2, 2, 5, 13, 4507]⟩,
  ⟨2631283, 5, [2, 3, 59, 7433]⟩,
  ⟨2794537, 5, [2, 2, 2, 3, 3, 37, 1049]⟩,
  ⟨3328049, 3, [2, 2, 2, 2, 208003]⟩,
  ⟨3450137, 3, [2, 2, 2, 431267]⟩,
  ⟨3601523, 2, [2, 41, 167, 263]⟩,
  ⟨3604507, 2, [2, 3, 600751]⟩,
  ⟨3866147, 2, [2, 139, 13907]⟩,
  ⟨4148009, 3, [2, 2, 2, 83, 6247]⟩,
  ⟨4453637, 2, [2, 2, 11, 127, 797]⟩,
  ⟨4584161, 11, [2, 2, 2, 2, 2, 5, 7, 4093]⟩,
  ⟨4687283, 2, [2, 2343641]⟩,
  ⟨4744741, 2, [2, 2, 3, 5, 7, 11, 13, 79]⟩,
  ⟨5307151, 11, [2, 3, 5, 5, 35381]⟩,
  ⟨6279673, 19, [2, 2, 2, 3, 7, 37379]⟩,
  ⟨6806797, 6, [2, 2, 3, 229, 2477]⟩,
  ⟨7017613, 2, [2, 2, 3, 7, 19, 4397]⟩,
  ⟨8317297, 5, [2, 2, 2, 2, 3, 3, 3, 13, 1481]⟩,
  ⟨11727563, 2, [2, 7, 7, 11, 11, 23, 43]⟩,
  ⟨16156339, 2, [2, 3, 11, 61, 4013]⟩,
  ⟨16967539, 7, [2, 3, 3, 7, 311, 433]⟩,
  ⟨19613933, 2, [2, 2, 13, 73, 5167]⟩,
  ⟨21238097, 3, [2, 2, 2, 2, 11, 120671]⟩,
  ⟨22505929, 7, [2, 2, 2, 3, 937747]⟩,
  ⟨24023177, 3, [2, 2, 2, 17, 176641]⟩,
  ⟨28976201, 3, [2, 2, 2, 5, 5, 11, 13171]⟩,
  ⟨33304301, 3, [2, 2, 5, 5, 41, 8123]⟩,
  ⟨44592833, 3, [2, 2, 2, 2, 2, 2, 696763]⟩,
  ⟨49903783, 3, [2, 3, 8317297]⟩,
  ⟨51514297, 5, [2, 2, 2, 3, 23, 93323]⟩,
  ⟨63719287, 5, [2, 3, 337, 31513]⟩,
  ⟨69711263, 5, [2, 4271, 8161]⟩,
  ⟨92787529, 11, [2, 2, 2, 3, 3866147]⟩,
  ⟨189789641, 7, [2, 2, 2, 5, 4744741]⟩,
  ⟨199031813, 2, [2, 2, 7, 101, 70379]⟩,
  ⟨199742177, 3, [2, 2, 2, 2, 2, 31, 271, 743]⟩,
  ⟨279941923, 2, [2, 3, 3, 13, 907, 1319]⟩,
  ⟨371464759, 3, [2, 3, 3, 3, 7, 71, 13841]⟩,
  ⟨380369629, 2, [2, 2, 3, 3, 3, 17, 31, 41, 163]⟩,
  ⟨429008897, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 209477]⟩,
  ⟨432392197, 6, [2, 2, 3, 19, 1307, 1451]⟩,
  ⟨506182379, 10, [2, 13, 13, 17, 88093]⟩,
  ⟨666094981, 2, [2, 2, 3, 5, 173, 64171]⟩,
  ⟨693557441, 3, [2, 2, 2, 2, 2, 2, 5, 2167367]⟩,
  ⟨706491833, 3, [2, 2, 2, 103, 883, 971]⟩,
  ⟨781323259, 22, [2, 3, 61, 2134763]⟩,
  ⟨1497113491, 15, [2, 3, 5, 49903783]⟩,
  ⟨1502459377, 7, [2, 2, 2, 2, 3, 11, 29, 98123]⟩,
  ⟨1591536343, 13, [2, 3, 11, 31, 777877]⟩,
  ⟨1663460131, 2, [2, 3, 5, 839, 66089]⟩,
  ⟨1826476343, 5, [2, 43, 21238097]⟩,
  ⟨1828664377, 5, [2, 2, 2, 3, 7, 11, 907, 1091]⟩,
  ⟨2046341047, 3, [2, 3, 197, 1731253]⟩,
  ⟨3550357561, 17, [2, 2, 2, 3, 5, 2003, 14771]⟩,
  ⟨3693777097, 5, [2, 2, 2, 3, 29, 5307151]⟩,
  ⟨3772698541, 2, [2, 2, 3, 5, 13, 13, 372061]⟩,
  ⟨4088675527, 10, [2, 3, 13, 389, 134753]⟩,
  ⟨4238950999, 6, [2, 3, 706491833]⟩,
  ⟨4573660349, 2, [2, 2, 17, 499, 134789]⟩,
  ⟨4885207069, 2, [2, 2, 3, 7, 2029, 28663]⟩,
  ⟨5111435731, 2, [2, 3, 5, 17, 1873, 5351]⟩,
  ⟨7288815991, 3, [2, 3, 5, 53, 4584161]⟩,
  ⟨7759152943, 3, [2, 3, 29, 44592833]⟩,
  ⟨8318517913, 5, [2, 2, 2, 3, 3, 3, 3, 3, 1753, 2441]⟩,
  ⟨9014756263, 6, [2, 3, 1502459377]⟩,
  ⟨10958858059, 3, [2, 3, 1826476343]⟩,
  ⟨12722494987, 2, [2, 3, 3, 3, 17, 17, 815231]⟩,
  ⟨13289888041, 19, [2, 2, 2, 3, 5, 11, 13, 17, 45557]⟩,
  ⟨15954200203, 2, [2, 3, 1667, 1595101]⟩,
  ⟨18289778267, 2, [2, 1951, 4687283]⟩,
  ⟨22937750989, 10, [2, 2, 3, 19, 173, 581527]⟩,
  ⟨23515121533, 5, [2, 2, 3, 7, 279941923]⟩,
  ⟨23851016689, 13, [2, 2, 2, 2, 3, 73, 6806797]⟩,
  ⟨25212131629, 2, [2, 2, 3, 23, 1999, 45697]⟩,
  ⟨28340085463, 3, [2, 3, 13, 6067, 59887]⟩,
  ⟨29129412523, 2, [2, 3, 7, 693557441]⟩,
  ⟨31972559089, 23, [2, 2, 2, 2, 3, 666094981]⟩,
  ⟨46775381137, 5, [2, 2, 2, 2, 3, 11, 17, 151, 34511]⟩,
  ⟨50905764703, 3, [2, 3, 3, 13, 31, 7017613]⟩,
  ⟨54692628131, 2, [2, 5, 7, 781323259]⟩,
  ⟨54883924189, 6, [2, 2, 3, 4573660349]⟩,
  ⟨66490537361, 3, [2, 2, 2, 2, 5, 13, 17, 67, 56131]⟩,
  ⟨69575595599, 11, [2, 17, 2046341047]⟩,
  ⟨76085348093, 2, [2, 2, 13, 2963, 493817]⟩,
  ⟨85102232227, 2, [2, 3, 11, 19, 8233, 8243]⟩,
  ⟨100024956263, 5, [2, 7, 7, 11, 92787529]⟩,
  ⟨104340813301, 2, [2, 2, 3, 3, 5, 5, 17, 23, 296507]⟩,
  ⟨107132538193, 5, [2, 2, 2, 2, 3, 5869, 380291]⟩,
  ⟨109419760441, 11, [2, 2, 2, 3, 3, 3, 3, 3, 5, 19, 592483]⟩,
  ⟨122154385181, 2, [2, 2, 5, 10453, 584303]⟩,
  ⟨150038768779, 3, [2, 3, 863, 28976201]⟩,
  ⟨179871371899, 2, [2, 3, 64381, 465643]⟩,
  ⟨181365896717, 2, [2, 2, 227, 199742177]⟩,
  ⟨199731279439, 3, [2, 3, 3, 3, 19, 31, 6279673]⟩,
  ⟨212590115723, 2, [2, 71, 1497113491]⟩,
  ⟨229941278311, 3, [2, 3, 5, 1721, 4453637]⟩,
  ⟨305793572003, 2, [2, 599, 1979, 128981]⟩,
  ⟨307778257951, 3, [2, 3, 5, 5, 127, 16156339]⟩,
  ⟨349552950277, 2, [2, 2, 3, 29129412523]⟩,
  ⟨353172856651, 2, [2, 3, 5, 5, 257, 2689, 3407]⟩,
  ⟨412270749703, 5, [2, 3, 3, 3, 3, 7, 31, 11727563]⟩,
  ⟨430793904637, 2, [2, 2, 3, 3, 59, 139, 317, 4603]⟩,
  ⟨516588053029, 6, [2, 2, 3, 11953, 3601523]⟩,
  ⟨529338049189, 7, [2, 2, 3, 13, 313, 1187, 9133]⟩,
  ⟨529798739051, 2, [2, 5, 5, 7, 227, 283, 23563]⟩,
  ⟨656311537573, 2, [2, 2, 3, 54692628131]⟩,
  ⟨680162051113, 5, [2, 2, 2, 3, 28340085463]⟩,
  ⟨733113789893, 2, [2, 2, 11, 11, 23, 31, 2124401]⟩,
  ⟨771550174231, 7, [2, 3, 5, 11, 2011, 1162621]⟩,
  ⟨864822018037, 6, [2, 2, 3, 1399, 51514297]⟩,
  ⟨1022433562753, 5, [2, 2, 2, 2, 2, 2, 2, 3, 7, 380369629]⟩,
  ⟨1089989769433, 5, [2, 2, 2, 3, 1861, 3467, 7039]⟩,
  ⟨1157535869929, 7, [2, 2, 2, 3, 2459, 19613933]⟩,
  ⟨1192060421197, 6, [2, 2, 3, 1559, 63719287]⟩,
  ⟨1583497104229, 2, [2, 2, 3, 3, 13, 17, 199031813]⟩,
  ⟨1705508530489, 23, [2, 2, 2, 3, 3, 7, 48523, 69739]⟩,
  ⟨1821349719493, 2, [2, 2, 3, 83, 1828664377]⟩,
  ⟨1861290722101, 7, [2, 2, 3, 5, 5, 89, 69711263]⟩,
  ⟨2644195116793, 5, [2, 2, 2, 3, 677, 9629, 16901]⟩,
  ⟨2690147784679, 3, [2, 3, 17, 71, 371464759]⟩,
  ⟨3118471145173, 2, [2, 2, 3, 3, 23, 7541, 499439]⟩,
  ⟨4309966120601, 3, [2, 2, 2, 5, 5, 7, 29, 2971, 35731]⟩,
  ⟨4573481553929, 3, [2, 2, 2, 7, 55103, 1482121]⟩,
  ⟨4733083295231, 7, [2, 5, 61, 7759152943]⟩,
  ⟨5552490180511, 6, [2, 3, 3, 5, 7, 13, 19, 53, 673247]⟩,
  ⟨6199056636349, 6, [2, 2, 3, 516588053029]⟩,
  ⟨6409823927827, 2, [2, 3, 11, 23, 1511, 2794537]⟩,
  ⟨6704207751349, 2, [2, 2, 3, 3, 17, 41, 41, 1301, 5009]⟩,
  ⟨8455734884719, 3, [2, 3, 3, 11, 152533, 279977]⟩,
  ⟨9536377302919, 3, [2, 3, 3, 529798739051]⟩,
  ⟨9927673546207, 3, [2, 3, 13, 286487, 444271]⟩,
  ⟨10129619394049, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 1163, 73643]⟩,
  ⟨10436339339851, 10, [2, 3, 5, 5, 69575595599]⟩,
  ⟨11505213104809, 17, [2, 2, 2, 3, 19, 1487, 16967539]⟩,
  ⟨12239706041089, 17, [2, 2, 2, 2, 2, 2, 2, 2, 3, 193, 251, 269, 1223]⟩,
  ⟨17009493788311, 3, [2, 3, 5, 31, 18289778267]⟩,
  ⟨18444170191589, 2, [2, 2, 1336481, 3450137]⟩,
  ⟨26113948932611, 6, [2, 5, 7, 11, 67, 506182379]⟩,
  ⟨26764448204101, 2, [2, 2, 3, 5, 5, 231719, 385013]⟩,
  ⟨28398499771387, 2, [2, 3, 4733083295231]⟩,
  ⟨34201916377771, 7, [2, 3, 5, 283, 1531, 2631283]⟩,
  ⟨34640707563829, 6, [2, 2, 3, 3, 227, 4238950999]⟩,
  ⟨35690174531593, 5, [2, 2, 2, 3, 7, 7, 31, 53, 1129, 16361]⟩,
  ⟨36807608259109, 2, [2, 2, 3, 3, 1022433562753]⟩,
  ⟨38942576970403, 3, [2, 3, 7, 29, 31972559089]⟩,
  ⟨39373644509971, 3, [2, 3, 5, 23, 2081, 3037, 9029]⟩,
  ⟨40748331659797, 2, [2, 2, 3, 3, 241, 1303, 3604507]⟩,
  ⟨63441965757691, 2, [2, 3, 3, 3, 5, 13, 5431, 3328049]⟩,
  ⟨69585483296041, 7, [2, 2, 2, 3, 5, 23, 25212131629]⟩,
  ⟨76610866065343, 3, [2, 3, 7, 7, 1373, 189789641]⟩,
  ⟨97710157448971, 7, [2, 3, 5, 11, 31, 61363, 155653]⟩,
  ⟨101468818616629, 2, [2, 2, 3, 8455734884719]⟩,
  ⟨141009706871273, 3, [2, 2, 2, 47, 67, 233, 24023177]⟩,
  ⟨174043423897621, 2, [2, 2, 3, 5, 29, 100024956263]⟩,
  ⟨202915112960761, 7, [2, 2, 2, 3, 5, 50773, 33304301]⟩,
  ⟨205040581311757, 6, [2, 2, 3, 19, 216803, 4148009]⟩,
  ⟨208673658890779, 3, [2, 3, 113, 307778257951]⟩,
  ⟨219926107302823, 5, [2, 3, 3, 3, 71, 108821, 527123]⟩,
  ⟨283170034143037, 5, [2, 2, 3, 3, 37, 212590115723]⟩,
  ⟨366996294518341, 7, [2, 2, 3, 5, 2251, 4789, 567401]⟩,
  ⟨452403479760979, 2, [2, 3, 991, 76085348093]⟩
]

private def termPrimes : List ℕ := termCerts.map Terminal.Certificate.prime

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term_ok : ∀ q ∈ termPrimes, Nat.Prime q := by
  have h : Terminal.checkAll termCerts [] = true := by decide +kernel
  exact Terminal.checkAll_sound termCerts [] (by simp) h

private def bl_11_0 : List Link := [L 0x32e7495 87141 10 4]
private def bl_12_0 : List Link := [L 0x294d1a9af4e 3436 26 1, L 0xe38b68fe0 9652 10 1, L 0x228f5bb8 73828 11 1]
private def bl_13_0 : List Link := [L 0x1f5f29a7d 0x5c83dbf 19 4]
private def bl_14_0 : List Link := [L 0x48e6de19cf6 168900 24 0x177f50019d6d7f91190bb8, L 0x22bf159ea 0x59dd6902 17 0x16405da1c64ba856dc]
private def bl_15_0 : List Link := [L 0x33d6418e72 2900 21 1, L 0x110bd51e0 0x14fc4a 36 3]
private def bl_16_0 : List Link := [L 0x47231c91cf17 0x8fdcb49 10 2, L 0x176c02835 36901 19 2]
private def bl_17_0 : List Link := [L 0xa82c9634405c1e68 0x3ad371da 28 5, L 0x9848b36859ae 18820 28 1, L 0x2dd633c48f7 1327 11 4, L 0x16a3ca4e1f 17829 11 2, L 0x2b646bab 0x5608a7 19 2]
private def bl_18_0 : List Link := [L 0x5d4ba4ddfc3a9 0x18e9103 10 3, L 0x4beec5b1cd 247 18 2, L 0x44b71708e 105636 10 1, L 0x3d108e2 0x243cc0 10 1]
private def bl_19_0 : List Link := [L 0x4d0cd5e53abee 2044 26 1, L 0x2bf2ca4de83d 3675 26 3, L 0x80c8b0bc6f 0xfc0bd 10 2, L 0x2b3a7424 0x1189bc 11 1]
private def bl_20_0 : List Link := [L 0x575cd18ed8e412a7896c7876c2514f 0x2d6f7833 11 4, L 0x9a5d5b002bd92a7b4e3f8b810c 0x625bcec0 33 0x24db17d970213b1d45d0581fe4ad1c5a45bef21c41ebab949720, L 0xc269a2ed8ac0f616190c4f 0x57f8d48d1f 16 0x67c0408ae04f3f0d86bbfa3929c11f43422beda2f792, L 0x2a460daf414f840f6 0x2d7fb6 16 0x5f1e8a8753a8729b80c5c949882825a6d5, L 0x3c2931a71693628 0x14d895a 45 3, L 0x499cd4dc26ec 10 29 2, L 0x49320aa5180 9250 12 3, L 0xcd94b07b6 0x69d70780 16 0x1e657db7bc1c142dda5]
private def bl_21_0 : List Link := [L 0x82a6c72b9eaa20d 0x1a1c03 10 2, L 0x1a002372503d4 0xe376444 10 1, L 0x4a0eed465 19831 18 3, L 0x7c2e5c1 31923 34 2]
private def bl_22_0 : List Link := [L 0x53c184ee2cdd8740 0x10659a3a2 21 13, L 0x23b3cd8aaaf0 0x378a7d2 21 3, L 0x301f56608 0x2283e2 13 3]
private def bl_23_0 : List Link := [L 0x619db48a36aba40938d5ae 420460 8 0x3508eacd5c78e16f7105fb96c4b93152da2e590cf95, L 0x2029428921c983ee0d24 127900 8 0x9df992d8125bfeff44ba7e945e3faa022e974, L 0xe079c1cbd1f8cd701 193129 9 0x62e52b8f2a5a1ff3dfc3c73a5dbb0dbc6d, L 0xbebe0d37f62fb39 0x11bd91 26 4, L 0x3dbf597d9a471 0xaf4de8c5 10 9, L 0x4e74e08b5 15013 18 9, L 0x56a106f 73 18 4]
private def bl_24_0 : List Link := [L 0x77afdb8c2999796 0x7fe764bf0 27 1, L 0x4b9c07d0cdf 225877 25 0x595eff35df792891f8d89, L 0x27d837eaf 0x1195d9 9 0x18badb26e173cd642]
private def bl_25_0 : List Link := [L 0x1c43cc01cb95d4632f932 0xbccf1c 11 1, L 0x16bb1ecc1f74612375 0x117e7a701 16 0x8f4dc315dceb1785b5d909d7c7fe241c39, L 0x1e2c5a096716b6 0x511a89b6 8 0x87810d52e42c2819bd3939586, L 0x208f5012f8 6890 13 3, L 0xaa8297d2 816172 10 1]
private def bl_26_0 : List Link := [L 0xa0c7925828cc1422 0x25257d1fb764 57 0xacde17abab364e2a8bd0f699ab22d21c, L 0x9227aada35f 215649 10 2, L 0x2cba27dfb 74413 19 4, L 0x4f48b65 25 27 2]
private def bl_27_0 : List Link := [L 0xf273fb6277ff0a13a8785de 0x943800 9 0x16da2dabf7cc0e2b2ccd01de64ff242cac6481476bd12a, L 0x138ae06551bf0cedc8a8e 0x4cbeee90 8 0x57d63a70c84e28a0c195eec7e786dea433a3fd6, L 0x2750ffb6644daaf74 30436 51 1, L 0x3547a798a61aec7 517741 19 4, L 0x1672f730eec3d 11037 27 4, L 0x2aeeb887531 49 11 4, L 0x190c4a1fa8 0x14bf90041c 9 0x56dba4d4ea6238d935d]
private def bl_28_0 : List Link := [L 0x13f42a768c71ff7856fd76df809 0x2690c07 10 2, L 0x5b8c05cadca99e24f396f61 0x1dffb015c29 8 0x267f130b7c559703275244bf738b7bb2cc512054356e1b, L 0xfec072b1f14e44537 345285 16 0x12699d36b748a2466637becbb3f67ac285e3, L 0x3aaed705865d1155 939 11 3, L 0x140a5a3e723dbe7 351 10 2, L 0x43f9fb7cd267e 0x25c455550 10 1, L 0xeeb6ba782 0xbe3f8c00 10 1]
private def bl_29_0 : List Link := [L 0xe66a9c77890e7bca6973 0x1e84ed 18 4, L 0x698b5fb5f09aa3fd0a 0x786597a2 8 0xab4b3183015086261a37e4a604c361e224, L 0x907f254847c669 19003 42 17, L 0x16fc3ba725020 87196 11 1, L 0x121597df191 39877 10 2, L 0x19d16b939 931 27 4, L 0xda707df 18333 10 2]
private def bl_30_0 : List Link := [L 0x36d07d4b92340482bf9b0 13514 13 13, L 0xcd1058d27fb339745d6 0x15cd00c0 27 1, L 0x3dfb6416a510837d 139071 43 7, L 0x527e4ea67ab71 0xd9250f3bb39 26 9, L 0xb6f46ceb 0x2190cd 10 4]
private def bl_31_0 : List Link := [L 0x144f97c6bbfa5941792532 0x2229a140 10 1, L 0x1af2a532365b435608 0x5fc6c6a2 13 5, L 0x11f86e11a7a0d2 141904 11 1, L 0x235563a93c69 643 10 2, L 0x25f1362317d 184219 10 2, L 0x1576cb6c2 0x5aeb2c0 10 1]
private def bl_32_0 : List Link := [L 0xfd9eb0e9d8fd48a9f7bbfaaf9cef73e72 0x3919908 16 0x6d689a15888cfade1a14483bbe5a2c18ae9d9862f788046b8c7b018f8997d569aac, L 0x303bb3cbaa14290d3e558e6446b1862 139532 25 0x1c09dad86fee8731e44fabf70168826119a0a675a2853424c0a76d075d378, L 0xc096c62b2eaa8f7a286d35c3a71d 0x3b8b93 17 0x2a7e49b5f0cdf542926e57ff67f9a962d967dbe1ac92b49c0674b9dc, L 0x57e004fbedb8e92f8d909d1931 21609 19 2, L 0x99c5c902bc44fd24b0c77c1a 0x2e42264 21 1, L 0x5904a5b7ccf3566cc8030 197930 12 3, L 0x2e832279d758e77f236 120492 16 0x246851e67c8b43f410db073a9b353825f499d, L 0xa4fa5d8a457e91d9 0x6654d81 11 4]
private def bl_32_1 : List Link := [L 0xf14ce9dc1b287 97 10 9, L 0x16e148192beef 0x18d187e1f317 10 4, L 0x4d250c8 108124 11 1]
private def bl_33_0 : List Link := [L 0x263553878de30e8128119db 362767 17 0xad5486bed60c49060c18b6cf8d56378bcacb13a34b9f, L 0x833cb54fa10809fdd7c0 0x650aca964 25 0x1d2771a2f097ce3ffc79391c91f5fe556e5a477d, L 0xd692fe78645661e 52 20 1, L 0xe35e8cacbe037ff 0x1a97ab 10 4, L 0x1c8416db45219 322657 27 4, L 0x14188c541ef 28575 19 2, L 0x1a6e96f75 0x14d5dd 10 4]
private def bl_34_0 : List Link := [L 0xb75ce458c5a0198aa523aa87 0x866b90e773631 16 0x431704f0fab8937ebc024799a7a58c9cc2e6d4695582af0ba, L 0x7c48bf2a5e7aa012a 0x431e5602050 11 1, L 0xb1d20d93a1974 0x31290fe58 16 0x1325fad33e2bf72ab28fa0f7af, L 0x58eb50ab2 236898 65 0x8303cbebe6b5bc76a, L 0xa591dc 0x1cc520 40 0x1f3356c95d66f]
private def bl_35_0 : List Link := [L 0x14cd4ca2acebc38c2297b90766aa4f5d 0x1d832f 11 2, L 0x353ca5d6ee7a8b06dd731900161de 1948 58 1, L 0x13377dc2be86fd2f64df96d839ab 0x4468478f7 18 2, L 0xadb2640fc67e2f277df52a7 0x5b9731de81 18 5, L 0x10a7857ba86b34f6001 0x23d2594b 27 3, L 0x25bfdb71a203e33 553 10 2, L 0x1a7551849082e0 196 11 1, L 0x1e3cef72ee4c7 927127 19 4]
private def bl_35_1 : List Link := [L 0x91133ae42f 81 42 2, L 0x101e94c405 463567 11 4, L 0x6a688d1 297063 11 2]
private def bl_36_0 : List Link := [L 0x224e19e014924efb585948ca3741f106e6 0x1e7a8fc0 27 1, L 0x3c16d59acdbcb45746afc5443c2a04 261212 49 0x13d8664ab4fa4e0d853b46d2db98a97e3ab708082b5d95ab232fcfc0f276, L 0x3a7567937da42b8abbeec5bc9ea2 0x480a27c010 8 0x555ad3c6596efdac8abf2e64542801d6b28ef756690080f84e35425, L 0x976cd17b45f01df0ad40435 7561 11 4, L 0x113a5e6f272d8cc9343458 0x16be1ab02 28 5, L 0x156de0d31c8ccb0253 1087 26 3, L 0x5b5ffd7f9886da24 0x81c2ff82 12 2, L 0x8106b5276a02 0x482beeb4 28 1]
private def bl_36_1 : List Link := [L 0x1bfdf89cd 991 10 11, L 0xf7b096d 87853 10 4]
private def bl_37_0 : List Link := [L 0x571631628c3a1fea6a59a1eec23 0xadb32c79 18 2, L 0x151d7974b08f2fc20bd3b2683 44823 19 9, L 0x1d032086648a0cd81bc7831 2793 10 4, L 0x9681cbebf9643d0850f53 0x17fe6c0f 33 0xb5ef030c11220d10d0a2b6d39fe04ce2c11ba0a96, L 0x1423dbb319ac375c5f 0x1f518292299 27 9, L 0x16209b3a5621f 0x313b51 58 3, L 0x26d2e9cb1 0x32ea1d5 19 4]
private def bl_38_0 : List Link := [L 0x11e9e955d581bc5d87fe7a5d4f8 7466 37 3, L 0x4472e0f4aeff8064fb3fdc0cc 0x46c4b12 53 2, L 0x1cf0e98b5e365b5c2074ca 0x40089be24bb1c004 20 1, L 0x22e58e5cacdc19 0x2546b0d509f 8 0x48f8ce03db0bcfce7bbea0a31be, L 0x766215c7 3217 18 4, L 0xaa4fc49 931327 10 4]
private def bl_39_0 : List Link := [L 0x8241e8190d8aba733d470971fe7c58f20f61afb8052770b3 0x152df9 16 0x1ce839dd1bf3a4954c4def4f3d41b0e75164936e633e169290b2071e5e4ca2ce0081b01cd95d613c94cc21ee1f938dbe, L 0x2b64223b3c45d96d66daf5dea0d371747dbe68216fbc2 0x1210ad5e 9 0x67028929d46805484e323a7c123d3e497d087b474a6dd862723affdb8a96f209de4affa58472a5620f34f7daeb6, L 0xf20de67441a6e78cb8a30f90e41fcb83eba8bcc313 25 8 0x3d29cc4fe40bba4e7cd35993ef51443f6550b5378f3443a2983a84890108f02d8d48d42b7b31c68ba45b, L 0x31973e292ae586db3757bb28da1f012d6cb2c6466d 184149 19 2, L 0x1c21cb28761b40766b6d9a253b7ff91da76647a9 0x95827ffb 17 0x14d420d3f190af0a39d3be0aab344ec2f62251413f11b9a2baf0d774420a49715e2345a0c35f933, L 0xcc69a410c9467007157091bb01aa05f3040 56244 16 0x268c62e892eb3badb3bdf290294ea0e2af30bb15987e5df0cb54bb42735b3623f752f55, L 0x39ef430f7c10a23dddb2d83abc23462286 0x16feee28 24 0x15115a164425b8997825ebeaeca9a4daebf156d38f5c31b6b0cb929dd1fade6afad, L 0xa8646f6c4a18d1728e20a303592519 0x145feefcf1 11 4]
private def bl_39_1 : List Link := [L 0x2ab730e698f66144bbf7a209eb 1497 11 3, L 0x109a0b4b1caa2623885dda822 0x4ac8bcc 8 0x3e1f31796c5b9bb0e47141302ac9b9b97f229810077e4ad4, L 0x50621a0380d0c5a215189 961527 10 4, L 0x20d470bb42005437879 0xa715347 10 9, L 0x28dc81bf6d1447e 0xcbc24eb9e4 8 0x50601b9283d4b4c5daf23671cd022, L 0xa6000915c3 0x7fa3b33 10 9, L 0x42c729e 36 10 1]
private def bl_40_0 : List Link := [L 0x405133a0ed117740821b8103557f2108197 479115 24 0x5e25e11cd44ea27bba0ec58c39c1fb30344a2637c68249211f0f1657a08f0e178b6d6, L 0x1c7ffd8e5d934b03e781cd3d75e87e55a 0x5405e08 24 0x6f0e37ed63d9efe9f570e9126148e81dcf378e3e6e45ead58d98617fbf8f3d3c, L 0x979671d7e20001996454d2c5d7c96 0x6a77366 8 0x5de4238acc76919115d806a9e5f63e6660fb3398374b92d1349681763, L 0x253f8da8a567b874b0015bccbc 492210 8 0x3bd8f270ba4856ebefce56bfca90d96aedd791fcabeb0bade03, L 0xfbe976d00119f34e31916e1 898591 10 4, L 0x7b1788ff8a6c3982331a6 2740 20 1, L 0x27380c0e5c91d82b4b59 0x15074b 32 0xc15f6d15f5d36699eabd248ae4231483eb8d2e, L 0x4349aa25c5fc1551c 464632 32 0x993f85f57aa432edc708a253d9b9e8c6f]
private def bl_40_1 : List Link := [L 0x2906c46e3ce20b0 18226 52 3, L 0x60dc6e1ee4b45 0xd6b7591a1 26 2, L 0x1814a40db 202671 11 2]
private def bl_41_0 : List Link := [L 0xb71cdcfd1e5f3f6137f6575f746b643ba891284d48789ce3a 0x2989eee93892b5487e86d6e4 8 0x57ef507582f87d277d26f079c7e998d4caceb27e0aac96ef3cc011165986687bddeafb2641d60043a43455fd32e8747073, L 0x1c07871e73e3fec4a112f1c746a79fa46e36ec 36 40 0x3a04f4a29905570079df8737c89a810a3bdf5fde50343802e395794bb81d5577dae6619b0d8, L 0xf5e7674e7f7e3a86e0e126c3ae8b17ad8d14c 0x23a3c55e6a 13 2, L 0xb9f87f983f2333173bc41cb62876d32 1300 29 1, L 0xef2304b8212074dd75d51e5b37a793 0x31c5708d 18 3, L 0xa0f7d05cd4c176567fca36716b3 0x26fc5aa3a919efa53f 27 7, L 0x57a91c17355a810624b 426643 27 3, L 0x28c336ffb91714ae3 1603 18 25]
private def bl_41_1 : List Link := [L 0x107654a2dde2f951 0x10ef6f 26 2, L 0x41349833472fb 227361 18 4, L 0x232d1aeb3c3 399 10 4, L 0x17b3e86890 106396 10 1, L 0x1581bddf 736203 27 4]
private def bl_42_0 : List Link := [L 0x61c29ce0e2e1383c8d3997f0fd203d0b8d5cb3cf2e46b29cc1c51ac34fb1 4593 11 3, L 0x292fd83e60718bbe9ba140910f5ec5332e84b262f18229896aa6606adfb 263475 10 2, L 0x83a793893a478b1a84b849abda067e03c4bd58bf3fbe8d5c220d2130 0x1627054 40 0x162f7415cc1439131aa8b7b7bd8ec57d0da9dd9d767007d96e370bde86974b795743b946bf21d22613a5f3e45af691333c6a68f4e33a58a, L 0xf1976ab01899fdd236e79e22e7d64b8d399b020c9ec792aaf2660 0x1c5b52388e 8 0x124d91f61978267d0e1c8260dd4bef41cdd99286f3da7ddc4d4e2115ce7dc25ed7d182e05a46989793512b1e33fccb088bfc5de648, L 0x1d39641ae3d4c6a9f4b474a6f4edba390e3efdd25f55b4f47 17755 24 0x18bd9de116f8e48eed79bde5dfeb92f046637722010867bdd22e7cfed661f2aca6eb1c4b3c71e528a5f704963c5034c89, L 0x57b1ae03cf7b9c9afe1b0857ef4930937783e14dcbd4e23 1359 27 2, L 0x2b9383d4d9bc81f6425124643b40ff7addd6da5177f4e4 32556 11 1, L 0x193b6e691bcc97cd75ff2040562b1b98d943326beda 0x443b3fc 10 1]
private def bl_42_1 : List Link := [L 0x83a6248f3384c3ec5b2b52a7b6cc23713613ce3b 0x8fafd7711 9 0x3c8d8dc1d323adeddcefe8e775eb799e4d5aa9670dd4f6c5d5c34f6a2ab5c6e6a1f5608437dccb58, L 0x9fbd83335cd5ed092ad9b717ea23f781fda0 226926 8 0xc5330d0878dd99066a008cb725594d1020d00e767c5f4306d5f819747709263e0ceb2f5, L 0x2abc470192ab551772de1c950fdd08b49b 21891 11 4, L 0x90e3115718c2f3ded97a2e1d028a9b4e 0xdcd07ba 9 0x8f581dafc8b68630311c359ed7118a41a40664c785a7eb66517950cbb3ccbf6, L 0x28486fc042361496e8203a9da7f2d 7807 10 4, L 0x3f3277f62290b6fcda686e68acc 1746 13 2, L 0x1cdc7cf3aced0dd8567846bb12 0x971520 16 0xb952a4de67afbbf4d83fe213773efc21aa106bbb55e9d0f29e, L 0x2c3cbb1c40108aff73d4166 12650 16 0x2b4639538fc5738e484015f5df4c2c80e49b9434696dc]
private def bl_42_2 : List Link := [L 0x57e1c010a3d0d38b44d18 0xb4c02ac 16 0xe49f664986886f4bbceaf256846bf47ba0006c860, L 0x26da06f9b6381c7d54 0x3963ac 9 0x13744bb756cccea5b6b8556c6a0dc595e54, L 0x4fa2cd525f3b5e9 0x3f83ef15efd 19 2, L 0x299000813b 3781 34 3, L 0x9dff22e9 27 11 2, L 0x21a7f6d4 11956 26 1]
private def bl_43_0 : List Link := [L 0x5cf4f237b021eceded10d23a4978c3cf72622 0x2ac6c0 10 1, L 0x4f25994369e17265860532f3145d836eff 0xdcdf21983 11 2, L 0x39b4ef758a5403a258cdc01ed87546 240930 16 0x8e94a40796cf0dda7fc404a64dd4ddd32aee12622de017a4dac81bece6, L 0x1e1e521fd68321e1b14edef7024d 0xc7a5e3 11 25, L 0x27b1a8ec903211dd8adcdfa7a 0xfc9f7466d9c4 10 1, L 0x26f25080e041d1e4161 2881 18 4, L 0x9ab6c902582c9f7b4 0x1d0b1c 8 0xb0c01fd7cb64b5efc7fe671a5ff2d9fc3, L 0x21a21d4d3051124 232788 10 1]
private def bl_43_1 : List Link := [L 0xb5e639f2d292 251472 9 0x4fdfc4dc3a54206b7725bf9b, L 0x86eed431dc 9796 26 1, L 0x18c2a47f5 169 10 4, L 0x1e7967ff 0x29e179 10 4]
private def bl_44_0 : List Link := [L 0x4ec755cfd6e9a1b71135b0b121c3d35314fed0937a3b7df84989703 0x1dab2f2f 9 0x172a10b3e06f43289df2fa6b68616b1839c297c75662ae36bed4cac843797f96e0d2dc84d481c8ab35252a9a157fbd8668486bae9a7ee9, L 0x229efd6467324a6c5e6afb87ffc0e5eb6e4d34c17901b59f6739 12901 11 3, L 0x4be116ad3a7c8353efbfac69ebe600c2562639dc8c25baf180 82730 53 11, L 0x1d9fdb7f91fd283858886df79513331c49d7caf39bf00361 6597 10 2, L 0xd7a021e7686a69dbcab3f51dc7a09f5d9f4155486513ac 0x2a7c202a 13 2, L 0x21856293e7a1372ce58018cd792fbae3b57f1191546 738272 24 0x6f31a18b1039916b9c8d67bfc064f000a1e7d2e1adee063864e2d997f84385eb1895e0c9c3b736a0be36, L 0x90715ef09fef5209fce6f1f8a435a639c7627267 449271 40 0x139c33e25222816599d2d334a4a445ed29100e462f6521b58d42a7c747d2d209d471bff454f8c5ca, L 0x176992e32f282a1a1fc719564838cd331d00d8 0x45dc1c 40 0x43fc94a4af7c1b92807731f4ab19fe70b382a60a1a8e60b03096b6661756cde373040f25e3]
private def bl_44_1 : List Link := [L 0x70fe7b3fb0d392031fed5e7fbf58cec0c99 0x9ba13ca28575f5f 10 2, L 0x6b7b5cbadb68da11ca631bed0f7 0x1bd80c97 8 0x6234beecb2f1c8b0e62dfa51841aa8c817c19a654d6587f501ddab, L 0x556d30f8b9f8f25f725ac75f 0x1841ec2e3d 8 0x84f621f76dfdc9ca59e13b1ebe22f741f8771602f9934c2, L 0x791d42184c138e1ce36 0x3a190c 40 0x45bd446281c367595fa74eb6f97dfa0a49f8e6, L 0x116e77447e3d91c1 19 11 2, L 0x4acb76468a541d71 0x2fb8fa3 10 9, L 0x5ac5d8f71505f 3141 10 2, L 0x1ba693c7d08c 532 27 1]
private def bl_44_2 : List Link := [L 0x1293bce0d4e 4300 11 1, L 0x4c652ac71 140439 10 3, L 0x36bb46f 91407 18 25]
private def bl_45_0 : List Link := [L 0x123a65011a466a436b6ebeb44338833ff535d950 0x21757a 21 3, L 0x2e409c980e6c45da28f5eca67bc1157778735 0x2a2ae5087 19 3, L 0x1fed9c69145970b173789c1e4881d54bc 0xacfdd2 36 2, L 0x20aa74e06b00b69fc271c0168af8de 50900 20 1, L 0xa059b5d6b21fc0b5e29afa16d3e 107300 9 0x56b654eb3329f8d9fd7b0dc76d463ccfc9e8bac5cf3c1ebca2c47b, L 0x1d0828078e0869165a5459da6d 0x159e9a29d67eb 9 0x8193babaf3e3c966cb49121129d4fa472b8db7785d9c4df3e9, L 0x138e1a2bee3aa171a905 0x38c9a7 11 4, L 0x3ede64258055da58d 7081 19 2]
private def bl_45_1 : List Link := [L 0xbdd1f8b8c15026d 21 10 3, L 0x27aa77f59bf8226 0x8bc8774 10 1, L 0xd2540af329b 157 35 3, L 0x11340a67333 0x114d3f 11 7, L 0x43494b65 182119 10 3]
private def bl_46_0 : List Link := [L 0x23d444eb8dcf0f97595c568958796366f6c190b0226 0x580594 20 1, L 0x350957527b50c46f505e8bbcdd2255f903eb0086 0x400a808 9 0x1b888d7905ba875bd1012f59a34e4723967ec96fb19be18b67ff65c511950940b0ce3e1cc17731c, L 0x21cc8947a9c8e9168d58b445ca8c25f9e107c 0x12de8c 8 0x2d3409afee58874ffa8f260f23e1cc87e7cca6838dcd27251bd0699b2bafad683d43b55f, L 0x2bc2a6ebc3eef73a1a8c32b8d46dfb67bf 104377 11 4, L 0x566066ed82c534fd463866019d28cafc 28 27 1, L 0xbf91dd7fe4ea22951fafa138d484d94 517692 11 1, L 0x6a3a48389bdaa2e249c7b49fe946b 0x2291b5 9 0x3505ae2e52207aa38d918502340e8d4dd8a7876333b62991c587bc9f2, L 0x120ee7503b5cdab0abbe5e08208 0xc0e0c4 8 0x2a75671dda8ca3471772ce935ee0da4a16673043db60cb3100b8]
private def bl_46_1 : List Link := [L 0xa0d46a6123a9a855ea9b4fb 11403 34 2, L 0x2c6e930470175f1c26bf07 265233 11 4, L 0x18a902d2d8cbe79c6317 0x845ea9d 27 2, L 0x86ee4a3e7154b98d 213807 10 4, L 0x43abb373b188ba 1344 10 1, L 0x7a0501dbdd87 2973 35 4, L 0x762002d526 0xcb4c216 41 0x2bf94c7e890b6dc5bf4fc, L 0x2a88ee1b 189 10 2]
private def bl_46_2 : List Link := [L 0x2e3311a 147052 10 1]
private def bl_47_0 : List Link := [L 0xe6d1a87869a6c6527884c8d89516bdacc17f9cab0 32170 13 7, L 0x19fa08d921611574ceb6b543de2b646a22fb76f9 0x183f97 8 0x239a00159e9aca6dfbd81517290c04b01df899a5a49c8bde1b8637d35f57695b1726ebc2e0e21b5, L 0x7162c59b92b331891a2aede6b66b26f51ca25 0x139c35 8 0x285b6318aae6ea1ac8bced0a1ad0216d89cd7c1701d5c0d956969078996bf96289e5d3cb2a, L 0x16eaf01a388b45945d7eb1fd0a53ed072dd 0xd5e43f 9 0x31b28785a80b5de9659d06f19491c8d8dc70963f5fc5b8a4230441042d015ca546071, L 0x37f525d0f08408fcf2c7e7623c7960a6 0x180eb21e 16 0x1881d71809b6be6b50f15ba8b8948a00124b7c65a459b624f64e8289f5b7176, L 0xbf60f3ad1d4c99d988051db1192a 0x13ccb0 40 0x11439e60b5aa0f59ce5c156def584ee826a5f2dbf560c9c29e86a817, L 0x14c47e3559998f0bd8e33889e6 0x10c47589a 32 0x1e37c50c2ac073f2564da201e430ffbd73f7c29932f5bceb69f, L 0x2167f5c34c82322ff66b18 0x19f18c9d824 11 1]
private def bl_47_1 : List Link := [L 0x21ebef257e8fb6136 222656 41 0x772711f4a49c29f9f2039d14c45c9b08, L 0x1305e782fa60f27 0x2fb55d 18 4, L 0x2698146e94c8 709272 16 0x36cdf14579c3eb30db7410, L 0x710321e15 0x1559d09 19 2]
private def bl_48_0 : List Link := [L 0x5cc314340a219f96bb4aef040f359ee3ce2cf4796 0xe11d706e24 52 1, L 0x55ec7ac235aac272e15d173505f3b1db8b53 1533 11 9, L 0x1cbed14358badc69e8f008b607f4f6b1386 0x147d3136274 9 0xe41ad903515e1744132308d60b97da78cc91d9d66cc968172926ddee56fdc446f214, L 0x392f50564675a023ca909f7084a93 304375 25 0xb40f26bc49ccb306c8970f29e53a886a30ff48b4dff160d89f5e520995, L 0xa1828536030fa1edb30204d35cf 5851 11 3, L 0x33e141b2255916da7d384e82a1 0xf2aa6ed 16 0x24077f061fe1c4f91e94950e216b0e8b84fff07d0a45b8b9bf2, L 0xc7ec2a45edda436c625498 0x46a63434aa 37 7, L 0xe2108f13c81ac33c1 0x2b285c30b4f 18 25]
private def bl_48_1 : List Link := [L 0xb74ae66ddb90 32452 11 1, L 0x177f780b3dd 23707 10 4, L 0x24f5d0d69 0x43ccc9 26 3]
private def bl_49_0 : List Link := [L 0x4a7b8695da90db50f7572d9f45bdd565c89718a 0xbdfc00 40 0x2847e20519741c043d02fb7d28e35ffe7ae0d8a1ab0ab1129ed03c354bce11b0761089457cdb2, L 0x1f7c6123bd76a13f655e323ab5f46b7b0de3 0x2dc0c5 9 0x1f8e516a81601c85cb47eb4bacab68eedcff88a102aac1f60fa88efad34a7af5ed31d95, L 0x5b3c94c82b6c92b0bfd80de651d2e56a 4684 10 1, L 0x2f683f24b32f02825ac593cde6b5a03d 0x7b375643 26 4, L 0x3f1d0835ed956ce743b84c89562f 0x6a22cb71 10 2, L 0x632181fecc4d3af3cb809e23 0x4eb60c122d01 19 2, L 0xc113afc122b6f67e36 0x18a8f0 33 0x680ce94f7731971b755b25225f3cd0f46e0, L 0x24fcb063292d7ec7 291 26 4]
private def bl_49_1 : List Link := [L 0x2068aa316601869 0xa729e13 10 2, L 0x72e79935561 31 35 4, L 0x67ac20649e 224688 11 1, L 0x1183535de 206436 10 1]
private def bl_50_0 : List Link := [L 0x2a3cc79c8052b2870cb060ae002e1f16e96be4257fbee554164231026 0x20399c 16 0x12d2a4a37d01f83d2c9c52527106c206344a4a3fecece3f67e892623710892f7dbd8a76a8d1d690e19a36183742c7755111c9b7b89444ec9, L 0x5ea289504cbf8daed32e69c5af58114e72f7da2ef839e29919f07b 0x12b335e967d6df 17 0x102b216f1cc538150efff15e312b658076841b94d5d2cb0d6fc2da35ff052c980a169631d3998b14ec4974fc3279c7dc3f61b5271c99, L 0xa0ef2638539dd0c860529fb98b8528b24dc61d9a22dcaea 302056 25 0x21006dbfafe803eccd5bb057baf68de915612041988b79a1319cb81a9b6f4508c428a74b04245ae79df41eeea8c1885, L 0x85acf202c74b70228d2dea38b1613637501c8eb4b177e 0x146f4620 16 0x4c29a6f9fb4c5480f09854c1105d30f6419a239b611b5fe81e3af6124deaff2264f9c0d4cb969018d2c52d2044, L 0x4e07a7984fca8a32d0a604a5daf27f668a041d23fe 3860 45 1, L 0x14627ea2cf0f800cd875e8d4166471e762827ce9f 6763 10 2, L 0x33d15e47b56ae0d124b11fb1d61eab2b26cf1d1 517527 9 0x2fc39b72df90aa0e04092b3bc60a59a4ea83b46a488e8fd0eb59803bfdb1ec0e1ab536218f7ca, L 0x12311ca2ae5824d0b0b9375c79c97ce2b01f0 0x7267e2 20 3]
private def bl_50_1 : List Link := [L 0x13977730f84c42b4e59b7ad61692d7bcf6 40292 9 0xfdf115f5331eb65c5d6e964c23ee35dc83bc1c2f72826ecfdf2f7e3d2fcdfe9477, L 0x255773512a456184248391958a1358e5 0x1ffa967 16 0xd8cacffb296b0b2e89f2ab30409231e9c754de04c6d30fdf78a0a821b6fe83, L 0x1ceca17e4f15ea6d320dfc52d0d60 0x2a5a08fa 9 0xb3496b317f737d34fe7d1b71459da03c5c58c9d047d546b47b79a966, L 0x3456882144879cb6e2229b85 5983 26 7, L 0x3ddf37d2661623e2d279b97 368823 10 4, L 0x5a0beda82adb4c10b37bd 0x478511 8 0x66140244519ee5635c15cbae5aaa43629bc64ab6d, L 0xbb2c143f3b018e2684 0xde01ca 13 2, L 0xb2e77ec33f1701e 3812 20 1]
private def bl_50_2 : List Link := [L 0x3576e8d231f186 208 35 1, L 0x33d7422769b33 139 26 2, L 0x501114356cd1 146341 10 4, L 0x37112d38cf 8103 18 4, L 0x9c7e678c 0x93abb2 13 2]
private def bl_51_0 : List Link := [L 0x5a0f4df9315c0c3ad7090ce34320372cc20a63768aa9a7fb0 0x8e9f09e 9 0x454573a945458c8748b9d94c93d5c8ccfb3199417954aff96c291f1d0912a324d25cafd89798cd1de89ea4927b7fa4036, L 0x1fde02f30b0346ab74b760536bb35f2e2abb51f21a200b 0x113fa05 24 0x184b2396e7ea26a21e81f9a2a165196c5177f702c6d937b4933af954f70a6cb68327917ae7197cd937a0b873de, L 0x1e3a87449179f0e93a95ce4adcb38cb3e296fea8893 0x165e5d 9 0xe94b38f2298ee01192658ac087d11f4deef6cccee56f00b598f2c088716e216c37faf2ac083ad0acce91, L 0x67c6d63d1828334d63821640934db67c6abffd61 159821 8 0x9ce34d4aeda62695b8fce625881cd031f2a7a12b169c1bfb22adc63475b79d38b056b007a165ee6, L 0x42586f8f04337044b4db59b8dab9ec145d80b1 0x564668d1 17 0x1d809003461adb060f07fdae53d6392ae23ca9c33af4a140740d4749a64ed3e950cf92602a9, L 0x62a72c59dcf9c1d5b5bac00471f2c4141e 0xd5f1ea 33 0x29cf4f7f89c348f8285e4c8cdea8db2a04985d20c16a32d569e4c245979e61fc96c, L 0x1e9d4c0cabe12c70af5cdaa5316098d 18013 11 2, L 0x270584575fe839aa1c0332bf14492 0x15be82 9 0xaf7142b68af4116f7ef408dd710b43815988b8ec20e8c6d8ee4411976]
private def bl_51_1 : List Link := [L 0x27d7aebbd76eb833b5161d37afd 0x9f7eb76ab 41 0xe5952909041a3a911bfd8fa48425ed0ff023b80c417806b90f60, L 0x7bbcc6ed59fa02a3b9c4ae 0x1da54f10 17 0x41aed70fd32a60e6e08bc912a21b3bf7c328cdf3ef5c, L 0x2d7521e62e5f8a1eeee 0x29adddc3cd2a94 21 1, L 0x74a5084b3142 0x35dafb9d0 11 1, L 0x3ac285f7 7437 34 49]
private def bl_52_0 : List Link := [L 0x43cf3381c0c5caeaf568cc594de462d78facc812fafd 0x16c2959e05 32 0xa84607814d819d820963c3bff2cd09aef9365deff63b735827ec47fbacc64dccefd281b30247d51153686ea, L 0xabb3931f7f8c5ac21bc3c059dfc73d7e90cc32d 0xd6c544d 43 25, L 0x25a62cb7d4c53772aa94918623bf82713e05 0x149edaa9 33 0x371e8fe988d78252885bf983df43f03a3e59deef69fda01c049f6daa10c5393b9bb311d, L 0x88129543c1dd661c59f3feac64433f3a 0xf13492959eec0 34 1, L 0x8a329d59dad1f622a2f527347b 12901 34 4, L 0xb53a55f5f05b8cb9a748fbcc 0x11adcbc 8 0x594595db425de60e58dca1d5b4480136c8512773f432da6, L 0x114b2f1e8aae8fd1677733 0x235b79e21e1cb1 16 0xb0062489c2f3e2bbda8826ac87731a675fe8d80c7, L 0x333e9afcb75827c 0x4ed8f2 12 2]
private def bl_52_1 : List Link := [L 0x4bc8a3824899 0x3f18177 19 4, L 0x2d7a33c93 0x693c5cd 10 4]
private def bl_53_0 : List Link := [L 0xdaa4e3662d4c68f6826385a2fc700f3e402d2a0f139ae0c 0x5d933438 17 0x1cde3d7f4ac58051911f8a89730db07b205cf321401fea2b529b77554d4f55ba754e301710a69cff7750cb777e64c0, L 0x15fbb5bd51600357710bc3de424d742b8c1cd56f9ebc 0x5dd8e70f184 26 1, L 0x9e5021c007a98d3d34493828aac26316604ec9 24997 19 2, L 0xbcd3ef1166eba14191d2b6cf86f0b5b661ce 0x5e3fb40 35 1, L 0x97bf0332cbb8b3728b787114df4462c9 0x54278139 26 9, L 0x639a128ac5280ac80436e8359939a 445520 8 0x19dfb0c7abd4af6001b5927662b3907ef2108b5ec2d46cccb8bdc1c82f, L 0x108f3e3839ad5ec85c6914ce265 1971 27 2, L 0x181250bb1b759c877e556d6a46 0x2a4463cb18e04 16 0x6941cb5d5109f6be7f8dcc86abc22c7fcdce9484acd7f7574c]
private def bl_53_1 : List Link := [L 0xfaf1f1a66e06436a5b2 0x6597e3284 51 1, L 0x58bc001737b403b 129751 27 3, L 0x4253148ab3ed1 0x7c55e3 10 4, L 0x2b8edd6e08 178 13 11, L 0x4384bc2ad 637 10 4, L 0x4a1a92cb 0x23fb7b 11 25]
private def bl_54_0 : List Link := [L 0xc7ca92182ca9e85a1b12eaeceb84a51084eb1627382b1c7505867 103 11 4, L 0x2cefbaca78cd45de4124f208f035b9b0d841b4aad06bd85e0ec9f 13059 25 0x17dbe78c4cb39d6b0f131f6b92dd765b777f7c74e7f28efa9c18ab6d097d8fcc9fb2616fa2f1d46851ea99090dc638f409b8039c2, L 0x3b1a8be1a2e99d838f6361b0634172d148741c44860037da11a 822668 9 0x545646f70c74313ba4bd9fe7f79fd926f5a630e37990bba1e0bd649630ba5725f142d474679385f19f90ef5ae0cde7f45a0de, L 0x3d25d81b8cf68b3a829fd095f5d36f7563267c15473f212c 0x22de670f2c 27 1, L 0x27e487ec1342d9036604c2f8618fd4c80946b35c85fe 6100 61 1, L 0x8eb371a227feb9a480320493facd0055b9e79c5aac 293210 29 2, L 0x69c79fbc9e9d3e074543c3c77bb5a12b703e533e 0x12af03f0 17 0x448610b1880934f3388237675033e3bac5da77de6dccb5e3654c9ca48887774d1fb1026525679fd, L 0x79fb4b0aa4dd575080c02a5c60c4a9b18c8a 108752 9 0x2f50c81e53cb1575a908a0a847c4b1c5ae52b74ae02e3e81508fdd1902efb12516806f71]
private def bl_54_1 : List Link := [L 0x11d07116bac971a9af535dbbb5fc20ff1fe 38812 8 0x116b65246c17047aaf08ffd8ce2c728092589051cb442819ed42bd4796ab0cbf96, L 0x171e25e9508969be114ce0e432387043c 0x756e8a602 13 2, L 0x77300a3b38511864957dc5f4004e 645456 8 0x1dda84a2869e9643ab1acb1ce3eae8a334dde9b55fa0bca5543250fa, L 0x74e6a6c648181fa5552ed108e 0x19c062e 16 0x12903ba36ac8e742bd179d51640c7ed87b4509f646aa4a8ebf2, L 0x23b9cbb3fcdd08edbb639d6 0x1462e4 28 1, L 0x829417d1b6fbfaf60909 0x245ee6d 27 4, L 0x9973a237ed31c20c 756 10 1, L 0x3c6a60d2b91bffc3 0x18fce93 8 0x85dc19f828a2bae95533a725acee0e]
private def bl_54_2 : List Link := [L 0x2e13a514d6245 0x187f7b06dcd 11 5, L 0x25dc1dff 10321 34 2]
private def bl_55_0 : List Link := [L 0x50cb8aa755f46ab68c0d2254dd8fdeaa206ab2349c5f90 7402 12 11, L 0xba1c5927fc01888a08825d07a740f7f63ec5db5256c4 425498 12 2, L 0x2d72a743e8b72480426a8527e50ae5e311c5f0c2b2 0x2ebfe0 9 0x6942ef295ca09ba1de6f1a5a78e3510fdd60fe68b97c09d53690ad6f6c5de9dbf8d0a1e96a0374ab5e0, L 0x5d0f7615387e353165e44cb175eadf7d680496c 0x2946dc29a3e 17 0x2d650c36165236d46943f26a47933e7520d9b4fa6b73355ee11566dc3f8a0f5d39ec3e530765ff, L 0x1f1515d1f1adadc8b87ac1478ff9478f15 40721 9 0x218afcf91938f58ce830b1d5b0f842d1241be45c39201c0eb1545909251a7a98adc, L 0x221e1a18f5974dc504f6fcc1d8f5c00f 103909 8 0xfb9f16acc1b4cecf065ffd737e8adb4e40431b5d4ae2b3987dfdf718fbc4fa, L 0x999677e3350e804e857e33b83a7d0e 0x4691bc0 51 1, L 0x1808f3f4b32ad7e17e1bb664670 0x55aa7dc4 8 0xf4bd4d316b9e61721de15e99767e81d2a32ce92ffd7a6bb69eab]
private def bl_55_1 : List Link := [L 0x644353918059f0ef48163af 331 9 0xba3de1c880a8f656ea00de15e14fb11c28d0587ed49ee, L 0x6af1f84067158031c71cb7 0x3d39a85 8 0xb40e1bb87980cde2a0c9a769a14a0808a0068c596cd, L 0x1bcb73907046d206636 0x56e7d64 21 1, L 0x12104f334cfe93c 34 12 2, L 0x3e92ff14a6aed89 0x352011cc3d 10 5, L 0x93e1b013cb 0x50e07f1 18 4, L 0x41c197c 1812 11 1]
private def bl_56_0 : List Link := [L 0x5171e1cc49a132422423c62dbe2e3e866969817bf53867d18dce193 6267 19 4, L 0x17635bb59d746739d09319625649ebf8574b68ec5b912f4d608955 0x483e36be7 10 2, L 0x1e31471fabf20b6a7b605aa5bebb8ed5cffd4612905e252d04 40050 12 2, L 0x769ff3123635258f5310bb6191620d21e6b519e44dcda75 0x334556021a6736a35 8 0x1484d8071fce177b6e6b872dac2fe0aad6896ef490810729658406903bacfa903887aeb9f4ad5935c199ee2ebb5e9e2, L 0x6187e265eaf9bf3a395266724a52bcbfb906252 435204 16 0x5ab2b9103a30359e862a733c65b22dac8ec3cd545ce84387e6cdeb5c3d742ae9518c4606ba366a, L 0x8854ffefbe6cce1042974c4684f1847137d50 52 11 1, L 0x42b04bd75508eef53739ed47c33cf4884b48 2570 21 19, L 0x50d5a0bc13348b483f8bfbd39a58e76a33e 0x2854f80 8 0x1bd50ca4fa85232fa38ed8f770c169f57a0cf1d80b6dcc299638c75df3a1d9555884]
private def bl_56_1 : List Link := [L 0x3aab5910427068c4d38cf64fa407683f 322645 9 0x254f4345b4212af086a50020d5df2d12216f667963eb4b5e9667f0c7f28b595, L 0x16150f9867ed304c493782561b2190 0x106014862902165c 9 0x20f732da1078f8b2aa26dd3b7e4c7c9002f10303a78395db1a14915b3c, L 0x2346af8e3901be28e71b46 0x8aa6b85b318 25 0x120059b4aff0e8f85dddb37ab37bf9173da7f371aad, L 0x16a9a7e856f64e23a 0x59629fe87c 11 1, L 0x3165b14a6f39 19627 11 2, L 0x665c6f1628 555100 10 1, L 0x2699269f 0x13cef1f 10 3]
private def bl_57_0 : List Link := [L 0xe9ef9b29baee75d692f0635f7dc570d91d90cf20ced650e086c2 0xd7c400 32 0xab79e4233f393569ef0ddce76fde50551c8edda40928cdc96fb406354e4c4991ce12f47002afbc920d108f4ab0780e45a0968ea, L 0x1dc3f9dd09e536bb2b11a6c0ece6a360e7cc46376b4a3800e7 0x1525eff 10 2, L 0x2612023cce95092aa88b23d297113f503effb0537e32f55 0x347b8f 17 0x13474cf1a28a8f67071d64e4945b754cc6b6b1cb67fb0a6fa223ba85151cbc30c8ffeb90a6d68ea018f116163c22c, L 0x27984bde358101a8b12c9de63eae5ab5a43a8fd7aaab 0x1bbd8e9f5 33 0x386040b8bff2c01d379d53343232e2a4972e96cbbc167808fda98321825305772045704ae05c7b0ac14a0b3, L 0xdc22f7a80c9e70b193eefca26809ad8f904946a 0x90d92845d76133c 8 0x4146ccace376d2ac6f6f7572ec009e93eb0234732f8e90c72198a125c53431a62dbade58c21f229, L 0xc1e139bfb2f650c13e7fff64d740db41 0x2750974c3 8 0xa4ca591d20887671f0940ccd7f5cfbea8da96bb64e275d148401cb04e9a9b62, L 0x7c66c147eda7c1294778ebd9a415 0x13daba5a9 41 0x1c274d203c7274623e8e3101e4895f9972a1703c552cb032184dd87f, L 0x711296cc73801ee0ac360cd6 0x14fda56c78 8 0x2a6b3489824483211b206898f4bfd6727544b98d5c5278fb]
private def bl_57_1 : List Link := [L 0x2bad6808640795610c9e 0x2afc9e 8 0xb34760bdbf7d94fe17d68201d5d28b880f5831, L 0x6f90d6f392286a61b 0x1346c9beded 9 0x7b0073a1afb2b114288b720b640a7cfd4, L 0x61fe02048554 0x4f8f8808752 44 2, L 0x2c60d95 139873 19 2]
private def bl_58_0 : List Link := [L 0x1683f11d4e5f19b0441ce0d69f945182e4312ee6c91d875 0x1f87a3 8 0xe8e8ed06e636cefe4a2f49343f555cebcc5e1e8d039323b3596780630b152edfd8de5f715886f915ddda423a1931, L 0x4caf1c54919f6ce4096fa1cc079e6a46aad2cdab8867 15141 19 4, L 0x123d356c2226b1aa2fe08ee4117fb2497382dc5c600 0x2a461967ee2 12 5, L 0xafd9e1b52bd154698ad75fc2661956bc37482 0x2504e7c 9 0xed3d7c70017495aea09778d2032c5e3bfa7bc8a0106b984b20aeffba04ba33c31c312ce53, L 0x74b6e62fafa62d2e680e03e76aa63067d3 3 11 9, L 0x1abf9cd1c12a190aa80ca6c51fe8c52470 0xca9c23f48a 37 13, L 0x279dccedecb807711ca1d72305a11 0x1425dd1238295fb 10 2, L 0x42380be872090f000521c3 0x113eda1 10 2]
private def bl_58_1 : List Link := [L 0x1f9f99dc4d2d50b1ef6 0x552c8ddc 25 0xc1c837a255c4bb3f06a505c8fa85f9145fa, L 0x5cd02d6b8bd443e 84 10 1, L 0x11e147858c789a 0x338217c0 10 1, L 0x1bc6a42ea7f 13 19 2, L 0x75fc504011 0xe232e8ea5 10 3]
private def bl_59_0 : List Link := [L 0x89285d35de8a5224061e3fc992177e6673ee1bbfb45d0c1e50946a2e269b092756293a 488264 8 0x9b07c032eb7f507e9afd9c5586d8a387dc6f04f3e3883b2d172d4a72a8d07d4875b5c76ebfd8b2eaaab95e0ced165a429308f826a55ff00f17f391e7bf387f4d9743b36a5c6, L 0x358e783b154670715ccbd8725f3d23e807647b76a363dd53f34e296d821edfdc7eee 175096 8 0xa4671c39e9552e064600d2219f461cf74f539da4698e02b5220236a13f684ce428c31cb61cbc205bed5339b7740861d56704d1ca579adb17f7dc58f7635e8e865d847a, L 0xc57290ffd0b2e0a3c9639211077ffd8e6586d8634e78578ea99aeee3a9662cc12 0x1b505d0 16 0x1a8ad5eeb9a8820dc0b7056c9fc0e0c8dfd808da3f80b6a64e7edecf86529ad6d721ddc9e3ec3b5d25215f52c7ace2f9cb972b8a0a0f8a2e056f43d513a911c140, L 0x137c457398d02478bd6a11d81dac193cfd936b9657f57a9ed8d7e4564a1c876 0x281290 17 0x1ca41ddd1efc32fec50e62f4686e391d31747d6e18adb7077eb0f0361a3c9f856aab22af316a725706251110598b8ce26950faedef33b52a6e27ef6179f0, L 0x24bd94d29a5ffe3b6fa2cba5d4ecb432f509014c38c502309dcf9dc7f86a 0x161b6521c 16 0x29f575ece80200e559c5ba7980639e42283e659ebe57b611168ba3513d6c5771523721fa9b6d8f0ba0ce73296ad3ff09a8a86fb39dd013373729c3f, L 0x227045ebd78a38e6df635b83ff2d18bb24ad6a42c41372aa57101762 0x199b790 25 0x17a9f2a4c782c196fa04a19f16c6b606269f3f5ef4f22fc096513cc23ebca485f5030555a63d6150597469a10d23e6fd8f6a4db3c5bafc7, L 0x2865e07ecc0f25f15605d410bc1792068f259f8c6d85545094a5e 465680 9 0x52934f3714e53f55a2141fd63477562037a970c56efa188c87a33cc9b29a52108bdd2ddb1360008ed695face2e6fce80b26d8f56, L 0x9d5dea684859d7e7b7f66bef5009cc24759c070024c2c699d5 29547 11 2]
private def bl_59_1 : List Link := [L 0x179540e87d0badaac17bb752c6e0ebe13b2b2c07be665b89 175 27 2, L 0xed6d16345ce1744fa64c55f24fe20c0e9b9b094429672c8 0x34f5c346c 16 0x25e81fb5d6482355fc65b86a3303592b4f17939645942acb7f49e32873dfa4369a037e9bd3ac98f7575ffe5e012d3b, L 0x842543a41175c674d75d63582f1b39e91c1eb9e7980 9410 44 3, L 0x4ad19aa473e25c426a384f441dbfe46ddac6e0d14 0x1d8c12 13 2, L 0x6cfdd729c0c9144174fb4082e327ac75fc5006 0x2d6d5110 9 0x457d2d1bf512a408ee4b2bf526964991ec8bfbf6a5693b40e2e7beef0e1ae9e0907a44dbd39ef, L 0x11f6f3b64a22b06bbbf8053889e38f93b68e 302288 9 0x276bf3b7eb60d80582f30329ea4d09cce776422b94ac6ba5af7c72e83d6643b874cdf4, L 0x648a0b28a6bb5c6195ec0b146df988140 0x40b25790 24 0x1f8e86759e450946ab132f6a52d4cae92c4593875f4aaba961c068a2bde394c7c, L 0x3ed540af11ed5da406f6e4259cb8c 0x768b3939508c 11 1]
private def bl_59_2 : List Link := [L 0x4729d94cdaeca23241e3982 0x137cf4 20 1, L 0x53efa5a8a088600941069 160265 49 0x6bfae366cf51b7b21bfaa668ac1aaad19dc84c75f, L 0x29412c99e4e87b6e023 150287 25 0x17bf7a067834e6a02286c4dc4240456422e89, L 0x1930594b61e0fdf46 183436 11 1, L 0x13b325f5c2864b1 0x425d423 26 9, L 0xb373a2920f3 0x471a3e1e3 50 3, L 0x4f908a1 151263 18 2]
private def bl_60_0 : List Link := [L 0xa2766b21471bf60962cfe8729215f24a9ef1e8f68ec36131217b78c61b20c46953e6670b54edb3d1538cfbfd4 875966 8 0xdda31c17c2b525abf83612064834aa200984dec27eecedc349c3c427555132dca707ccc99159b3e4a3b2073c3d3514de79b5ef57c2e4964787572783f82b175ee02d672c6ee5bf23f0e58a06362f768f95153d164e361be22, L 0x2f42e75c2044bc749ed6ca2469eed339acef33afb45fd30723dfef64440cf9af53ae6255c16e7ce6219a0a2 0x1443cac 48 0xbc38e2eef65cfa0bc8c827d31749cd6a7851f3a3f4671a6c6e3ba4369f59efdc12142abb5d52b935f10ab922c789055ac048e503837640474937b2720140803702df029603012a0b8a9e7919206cc0b8202b0f979eec, L 0x2d28ee4abdb63fdd0affd7bd34d3d45d2dd5b03b845961d661e8e666f15a2c4e4c08a3524b3ee5e2c92b 0xef400891 25 0xf8ecd0f66d48a5f3070a364bcda2df5d8e5fcc53b74bac5f95cd22489dc74634a28c511741da086adc84ea8ef102d921f1ebd263cdbb1e4106f0e23538259ca02ae27859bee471f2daf56e20e2c9e56dc5c125, L 0x28788d2e5b991893e952db5db8748c35c748eddeff7ce4935093f975a433d8f933ea8d414a2576f4 3650 13 2, L 0x9d5ae4beee0ea0f8d330f1ba416adbbc55497bfee84ee4336acc47d093b3a39e660a9fbb7843e 0x26dbd80b2fcd8 33 0x1ec2d8751d778430034b1565a77d462b647647e7c08f7cac141de41904e9da56998dd39a15111c3efaf079c772636b1913634a7d638623e9e4088c923ab26493105818d0f727bff2784829ba2045, L 0x7f07fa3f9d911af77e7e33ea7dbd9cf960b1a6ea0c79beb0471cb3199a05f2f61ff6aed4 186282 8 0xa9856621a31769d15f6982c6d08fbc898124283dac21db50036d0a311fb48aa1e7332071d4699828a11c5c32f0adb22cac7bf81894bdcb0d87477042a63d8d1a06d8a32d0450ea4]
private def bl_60_1 : List Link := [L 0x4a618ec4a4077ba2ddb6ac68be02bb1678392012dd090ed53be479caa137f4a9da86f2 2450 24 0x53886bc045e3d8c2d9823f42d1f065071cff6657ebd4b427ce9dcbd165a2b0f208e1813512376501994c8a5813fbc8d8c31422a795396890ab88d390219807aadad8226f3fe, L 0x183f209caee87adf2204d53aaf069b23fd59cd2063332aafb518ffe654a85b6ea7b04 0x254342 60 2, L 0xe4460e3f5e472df07b55d94a87f5a99b3ce542a4e012ec23a23e5c289f2a52fe6 0x30b576bb8ba50 24 0xeea3d1a5e1df028700ce95ec6ebfd89a355a52dc99569ffef5ff69eb1e0ac927df9a5b2764a9540a9b8cbaf800ff6ad13493e35f1512832180865c7bca00911fa5, L 0x1087200f3a0458893fab68ff6a390a47cbf7369733ea412b7713d85bb6c4 0x35dcfe 16 0x78a1ef59de6f7466ac4e05e60f19c66afddbfb35b0e1013bcd7a81fee35fa5e220b527b78784dd7125ba44e36f9cc1de842d8a6e259de0e8f30d25, L 0x4fa6e8c69a28c5887b3149653e393835a6078a31135e16bb7cb75215e 0x1b5637800 17 0x3c6108ee4f62e470cc436aff0b2bf314fcd9fc7bda2ec8587ebef2075207bfc0d425f714f9d0a569dda8d7cd7f9813c95551e0bf0ca36ca4b, L 0x3cb7b9393399342aea76574f44cf2e6ffc0e829667fc37f733ef6 0xd07a62c0 8 0x1b0633729767a8391d2ac890402fb0059a9ac8b76e688967b10550867dd1b30f850402630e51e5cf9ed09ab031c3d6cc30f0e094b, L 0x399d630638eb547d00e8f4ac54bb0a8d7f92b66b6e4e37bd8 0x278bd00 9 0x30800991691315b674cc1446e360d7d4dee61526fe42568cf2ce83d1f64abcc0fd06b7fee5808f679d2e413e355cb65d6, L 0x2930071522edfcb07cbbeefd9001edeaf487ec5754e843 58099 42 2]
private def bl_60_2 : List Link := [L 0x1f39ebcbe85e324d250a6b08a883f7ed25079c6e69af 0x354d3d 8 0x4d28b77098e32c7ddfe712a0d4ec6955c1255ff474ded6c2eeebc7080ed3c7dc1cdcb52025fd9a6433f383, L 0x5e9af6fe21d0d5839632eadaa63460ef6d4a718e2 452764 27 1, L 0x2617e5b525fed9fb500a61cff7de46915c274fe 82478 16 0xd01b4a93ace79980c7a390aecf7f0801eb3be4b9130e3d7311290ef3e91cce70c9291add504e, L 0x1bd0c4f94ac6e6bea631ef58af12e74f2e57d 0x2003af6f 25 0x10728ea104ec33a8f71ba4cbde6601e388b460d70ca7e140ed9aeef33672705ea1739f8e4, L 0x41d55f0428600e5d5cac7c7dd6f7347d6 751504 9 0x4fd30b18a48da622a2befd75bb413238058abebe6f47972a6ed05550e224060c7, L 0x1a2da7ae6dd41242428578247998101 25011 11 2, L 0x2190d31883451b51f3202175841df 0x4f6689 9 0x3d1eb22b2e4ee9e9031d9e19196aad40c768c04ab592cf4c75718c9d, L 0x22cf468a3ab01b4c85fe40a39e 52100 20 1]
private def bl_60_3 : List Link := [L 0x8a7fb063a7388823ac6e6b5 0x5a09c07 35 2, L 0x5de8742a9e8d77b17d49 0x1e1887c85a7d 26 2, L 0x706cfd9909db609 0x15c6c21 18 9, L 0x35cff942d239 196963 27 4, L 0x20c18e4c56 0x8e25110 10 1]
private def bl_61_0 : List Link := [L 0x198b419720c8f52bd60718b6b4cb5528e74fea96b691615afed6af 0x2e0121ab 17 0x17441f77cd1b4b64f452ab0324bc0f3abf5dc12bb7c2e57c54db30646c70e6e193cb2a731c39e7d3de65011a8871337d26ade2eb4384, L 0x27772786ffebf9265e084e0e69821c143ad4255f565fe5f17d2 0x6c497e0 25 0x5d1ffbf369dabaf79f7d45a6ef7b0b11c87a306fdb53527806fdd52c3d4287d898dd50046413449db55b93c6827499b34e77, L 0x106d17afe6f9ffa273981387886a71dc5ccbf94ff99204da 261202 8 0x8658edf073eddfe884888e421a3062fddba3a1b7d46a5efece38071108870e82e3164416d9aaf8a3918e1c69f11c, L 0x82a65a68d9151b99891c130753f600ed89f7d8bd29759 0x64e3cd 19 4, L 0x357c57226bc6959703e93752b368882908777c49fa 0x254ab8c 17 0x16c6abf608dd085e35ff1753deb7239c77193ed3e7207a554d51a6ca3b7397117ef3f5a5c51333cdf3a6, L 0x86985602a17b707336f1308e9f6ee611fb41a7c 7396 9 0xe1829ac7dcb0a643a15453b9a5c263f9397f447954c2e0c280cf79e18ddf1167bbbcbbdbe18f8, L 0x190a7b2a29f33e98697a44919aaf6c4ac9893d 0x48e28c5d8f 16 0x2b75bd44bdf0ab5731ab1bbb9391422f3681751404a8108796adb362ef018320ac75c07899, L 0x1444e0143aebc7e743adbd6ee2a0f5328 0x8345b2 97 0x14b3fc86f2c8800acc4462bcae4b0c3c60cab2571c1020f3b0a749c4a5b5c361e]
private def bl_61_1 : List Link := [L 0x476caa200a19a13264858588a9374e 0xb20c348f9c6 8 0x98ee741adae7f2b9823d24037aae74a847b13e6302441bc42a6baccbb1, L 0x1156bcd79b2bb4efd7f4c857a 0x7617ed2eb8 17 0x149f449023fe5417792f2e780ae6524be45a7a94a731cde, L 0xba472a7d71f58ea3a2e 0x88c72d04 8 0xa1e2380b8276180c21731ae34bc05be27b473f, L 0x15b1ec1dbace14e3 59299 18 2, L 0x2d5f55c3069965 0x2e334415 26 5, L 0x6a98637c78 9436 10 1, L 0xc737f963 91 27 4, L 0x6285491 0x1075a7d 11 4]
private def bl_62_0 : List Link := [L 0x1f5f5f3f1e884cafdf49e3913aa6c8cc780cc59c027adcece2aab46670f 0x5cb2d269 17 0x25a81b7008ee88348bf4d6f6272fa720a84220be8eee6d4be12e738aa7eb4bc760dd672bbc048ec54ead18b0249cfc1cf87a86dcbcc16970ca11, L 0x4933251b7d3c370813d5aebb2a3991d46262bdfb60f91b324aa153b 1677 27 9, L 0x346dca85793486f5dcb82ec6a08b2daf4ca1710be74b18dfa6ff82 0x1281e35b97f644c91c 9 0x4fde01113dbf0d315d8d3f0055940c4418cb0f0136b79365d616cc1ce8d56e3cdf35293a9e03e00978cf3f68cd2afbd863a1c76f9d, L 0xc8872130ed63735b4ac0a9a2c7aed20ef10b2cf945d84 0x2e496bbc 11 1, L 0x1b1acad00f89e3251f413611f42a5a194da9b4aece 12340 20 1, L 0x441ec525248525cef785844a996f182b94e67d62 0x81d110 9 0x376126a82b81c8b85dc30a09319784b948af59844af2c4bc92dcd305ec116353982ec76f95e1470, L 0x6091990d00bc0258585dc926a3b634e20d57e 0x29dfaa 33 0x4646b569bfc39c2d1ad98cb52a9fca1ad1d2f8f60d471ea77c7b020f83462dff7ba033430, L 0x3d150241f82ca596c0ec96c53d8f05fcb9 0x14fe7da3 27 2]
private def bl_62_1 : List Link := [L 0x2e1d5e65ef5197fbda57b8ac6defa60 357320 8 0x283bf63bf542c0b3a0e96582ecb637a99b1a74c8e52edb785b0b7658cb3c9, L 0x77237a63eef3b187510e94cd65ba 0x222076b40 8 0x12df0cf3704aedf3c245c091d30a912be8d73db7958eee9419946c90, L 0xc0ad168188beb7804e7e2134 0x2db37fc4 17 0x12100791ba68d62fae53bef807388ef089781781a9c50273, L 0x4c42d82855977b81f6fa 0x176f9c 16 0xf1bca6feb3c0bcdfc55c0de32912003d3e39aa82, L 0x3e367cf15d3d44639e 0x61e4ec 16 0x888edd82769055b18d5e5e3978827e194c8, L 0x52186ddf38e20c6 0x3c6ed6 9 0x1cdb375abad4234a4033aee6904af5, L 0xadfe24f2941b 0xae75d5 11 2, L 0x15902691d 0x17002ad 11 4]
private def bl_63_0 : List Link := [L 0x2ec1a9bacf0e47a968c113e3004db16dc1f8c94367707b783bb9f2577cd85e0b75cf9b727ab94cf 0x2d6a39 40 0xd509922d6e4d370cc88de3f11d55e88841a5503c2a66a449bf6821b6f22db58435980c399871359da9cc0dce0acb0afb7c2e7f619d3bffe2f44ddc0f586f550540d526337d5b8a97b9cfd2e8da62, L 0x6efa4d197af05d08a447d053034dfbe2e6010970d30a0dee9d67912eb9a7e4c9ee7ef8624fbc 0x5d06b8 16 0x83444f586a41585d85d70209cd21a9015b61ea5896361877f6f2a23f7e5633a590a8cdb5c135d95d34ad3434ef1bd7c18fe544e1fa6123ea16ad09baa4416aa0965baafa7cbd37e51e00d1d, L 0x8cc597f2e3b598fb64786b1d3a0fa38cbcb8551de05c9ba74f6db38371cea7ea90fb81782 0x636b64 40 0xff57d55025ec4f98968e80fb45e31889fdf5b2b81b507831e55ce8342b88879cae6cf903efa99ff74ac35e7fc0c554855ec828fcff0de754a499462c96995fea37023fb2f4c1bdd6b, L 0x65453a764ac6a40db71b0a56edba40435d3e5c9ef7cbf7e89cbafc5f8dd5f8ffb4298e 3388 17 0x4db3d4fe5d7737ec81e50099d4dbb182fb73ef7c0e5754cd494eb486071b080cf60d3d6c2287fab941ad2943b807c6b3bc6518a0bf638e2a587d6490c6e60353c54aca79c19b, L 0x1881973207a449a3d1e9c7cd441858563cba26650a5e4145dec98cac5a6b0a8b7e25f 10511 9 0x16da42cedd786c85b3e0227ea3de3ebd4229e4f4486d562db9758358f76a85e25c8996fcb36a84fd53bd0ffdd6ea7f2c0315f7c7d701b404d650a43559ecb9fe49ba9c69d, L 0x76eb0abaf311159a28be6db3ab2784e0f1b56e809028815f93c1fecbdea031e094c 0x16611149e488c 32 0x3ffe8f9473d7e865de3faf23e6edc696ecafc0e27bee1056358c92c3c7f1c2160ea38f1e9dd9c85347cb2acad4d26be0704f3665ad741dae794daa3298d20b112c624, L 0x2aa711f84b9305fb92f2aaf5f725cf227dd284b7bdf4cf837335fd1813909 0x732638f 16 0x18e005c68259bb81d17583a52c34f50ce1e35b375a1f7a011deb81fc0b09b12368f085c633587afa1befdb41fc6f03f361a50fb28bf78e6cfe8b11f692, L 0x441dd306b9700204dae5686f3979bfbfd49922e18f5b6decf7ac4545f 0x168ce447 9 0x213bd2bea7aee60dbd43facf9a96c204f66b0aac725869e8a872687cd465226f7a5c6d81236564ef35030a2caee568b97b1a2500426da08b112]
private def bl_63_1 : List Link := [L 0xd6d3b6e8197d5342a4a247fcbcecda107f21da3f91eb99a5a57512 0x5fed5a0 41 0x13f547a7ce58c533c61d7f1288e786cb2c6fcbe5609aa10a93512647170ffeccdc1b15aeb20f8c66982354bf172c422b7b338ff288, L 0x1460d66278955aa6227e1339e1780bdff62c3b936f0214ce0e 0x50dcca4 20 1, L 0x17c7c7f1999497652ce230627aa6e6dcfee18227d8ff2c05 176669 25 0x593daabc8cd94100fe3232aa7944558ba8c9157e6b428759123f986a15066c7aa9b6cdd52e47ccff6f7b691c488790, L 0x123f77374a37f1245f87a54aa1f53fed4d2bc2dcd16a98 0x932ab59470 8 0xf4900c0e565d904ee6d4e0377e5f06530cdc89be609582a65c442acb871034dc79bc47871ab977c6fa5c534aa, L 0x77243cc4a2ec70a172d11f6d95f00d40cf69af0e 0x9f6226acc 16 0xcbcc3c57c00436d6877bc574ffd98417f880dd742cee92b14e3f21d63ef3af5635970f9bf56c22ec, L 0x6f172bd67dcc0b978119ce5df0503bb73cd5 0x647b05 17 0x88e4c1ef5b78748de963413c0aeb52cba6dc1aa1d419c25775bde0b2f9951bc0c89039c, L 0x4210ca292909c576e8b478ebe8804e2d6 15808 27 1, L 0x1266eaf73c6a679ee6600c7d70b82aae 0x28fcdba4073654 53 1]
private def bl_63_2 : List Link := [L 0x3f66be2c15b940d658fa9ed95 802767 18 4, L 0xf4adfaa476d3f528350847 2743 11 3, L 0x701d0802b2731bf107442 0x1253d14 21 1, L 0x6232ced4c0a55558b7 0x4759914db8b 10 7, L 0x2d2b56ee1be43 2359 10 4, L 0xbccf618fcb1 0x170175 18 4, L 0x370d83543 0x2fc717d 11 9]
private def bl_64_0 : List Link := [L 0x365c81c0e720625f8a3331cdc291eb2c45d2a9381b2a8e4000217 3601 10 25, L 0xbed65a56963e1049ee3fce5090189e74397acdaf7fea5833270 0x121dde1a4ec 11 1, L 0x13ff05d5715bb43d9d5578529ca83e736136bb1401b1480 1052 9 0x575bcbcd1958ae82e81bf419c36b8f5e0152ab2de39c9d4269ac7d5c37e23fb9790c79013d3f8eacf1091e604178, L 0xadc928c5a8de649b8d6e869e18df7fb1b712ad24fd1c3 56061 26 2, L 0xbe32951307a18a60e490de62a804cb10ebdb11685a9 13153 19 4, L 0x19730fdd36029e61ead1529a9a2654e15c3aedb332 201648 10 1, L 0xf20e35f3e761d3cd7886928d73c960aaff104a2 168464 9 0x270e40021daf64a4e90be2a3d0a4f5facafb8443f599c77814ec9d17bb4734835f7df53e8d8f2e, L 0x2c9c6b452f258ae89f78bd51aa3561a6c131a 0x82d137598 17 0x7a817e931a93880d860937e9d7e23fadbf7b751a447a428acab61c8ead3ec2c3091e3b84]
private def bl_64_1 : List Link := [L 0x1ad066f9c84fb6f13d7464d5b0d59e98c 0x42568a 12 2, L 0x3eea159c55511c3f2c264d5abffe4e 0x471ce8cf3410 16 0x11c3cc5d5e10c425fbcb67f7e07051d38f031f320121f7c4c9c80872956, L 0xbe1da22b9feff88654555883 42237 26 2, L 0x4dffb881f86caa273003d5 736459 8 0x28d913f2996aa9568d8a9f8eed7b8475bd785e2594b2, L 0x2b2fac1c45403470499a 0xb010f8d10 34 1, L 0xbbf22ecadf961cf 91 50 2, L 0xc7edc319422998 15170 13 13, L 0x47f977b7d51f9 84727 59 9]
private def bl_64_2 : List Link := [L 0x43364b34c7e 0x1a1eb900 27 1, L 0xd1594dd 2223 11 2]
private def bl_65_0 : List Link := [L 0x328e8f4c2eea2046d43487aff93ab7d989bdff2353ddd8aed6feb82bbe7ca8ba96fda8762 638208 32 0x17dcc3c3c69709a218b1b8d0f9206514c776fe469ccb5cb27a022d57a924c1deb135378a95b20c963bd4954b2dfbeb3caebf35826f01eece4535424fda1a69a311ccf1215c56d8500, L 0x1296c21121cf62da09f42b8371b46bd3af88600e854667da16d77c1ad55afa281677ad2 0xb4f23b2235a0 17 0x385bb058629edb6d507e69476a5ef224e0ed2e27ef865e6397b216a1cfa0763d0e560a09b9c7e23ba5e38ac61a2951dabe4504af0303f5eaff35954409d0c41eb36249148050, L 0x115d3303f1a273540f0b18357c2596ba4565be67d94a60d62b5da847f6dfc76e1 0x1c56cd45 32 0x7a4a2ed26ff9c9198e66deef63479b228bb1dd903489e4b562df1fd891ee15405edcd52a2c6d1a73f4ba2438bfae816544a64abd33a09fa70ff2a7b1da4877f1, L 0x41caa08800564753fd64e63da48f31e57ce79e88b23122f3f0e44dd52bf5f 0xc1ef8c65 32 0x4432e03b13129ba2a1cd66721181c78297e14d47560729752b0083d6ea6aebf833a4ffa4734256371cc17565f8be2627890ec7bbd38f0f4bea313128d, L 0x485c7df9c36e00f166b3ddcaa55050acf2f0bfd544810ee053a49a07d 75289 26 2, L 0x13fb030833cf0d19da53ecbf366b7567f90923237eccbabd347b263 3627 27 2, L 0xf79255eb49fd1fb18447b73b1c65473de9b02cc1900d9945c21ab 0x13279b67 35 2, L 0x9b4e8e9b00037bb9afe6f917571071b2a0cf69f2a8960c2b0 0x38cd9c 8 0x12579f5cbb1e9b2f39e3f395439b96037d9939c2dc6bb593fafcde572a1e25934a2faabd38ced0ea6314bd3096a7f697d86]
private def bl_65_1 : List Link := [L 0x544daf9ec069a68f80c00be578a11185224761c0f509622 0x1280e2256 8 0x75e1b8f1feb7b59ccde5c7555b338ea6051ab73605f220c74d17fd6448658cfa5e6716632a61361c47e429475ca29, L 0x7b63dc0e5b64794815ed563a39455541eae3c81929a 1828 17 0xb404b6be7ec21040bc9d8cb34f8f7f7650fcd1ccf99f70f47d427962bd5ebf6733f0a991e9b478c28209, L 0x255d84bdf350c09b0d8608843b3317ddcedb095f8 16850 28 5, L 0x66192d121828a33e487e9b0e6014a6694a944844 0x1e99f9803e 25 0x4b785076e82cdd71ee98a2ef3413064651500f1e6eb11ce0f2f26fe1d616cbad3b987c64ab1f356, L 0x9470611d80fcf0d311b6e51bb282e5500dc 44642 12 2, L 0x158752119afb00fc4be7f38b6fc2945c7d 7077 18 4, L 0x442d27b65f36339d698095c6aedec1a2 0x1f27a50 65 0x45e61c2fc55a16c5a97b5acb553f5cc05d081190367c3e8cca0347b57b1c56e, L 0x9c70555404edb1a82f214e6709ac 182066 12 2]
private def bl_65_2 : List Link := [L 0x18bf7f087bcfaaf03c7d8e9c976 330544 9 0x926a49f3c43d44e52398cc88343650aec3fb8e8e998474d067fc, L 0xcfa04e2eb6075bc009ae0301 285291 11 2, L 0x49cba5a947d421d0da73b9 0xcf855d 19 7, L 0x37634573e7f9f82d2b5 0x50de2dc8d65 10 4, L 0x1fc990b8090de8 0xae2028 17 0x1f16a61886ee3dd0a916fa65d9d, L 0x1fe184e6734 52 27 1, L 0x81106dbc19 0x72d3565d7 35 9]
private def bl_66_0 : List Link := [L 0xb3da8a3d0b14478c141fc50bad210a41a3e8ef94b92e2dc5a6ad9dec953d7e 20412 8 0x1c5e13aa3a73d5635a02b8c4198c69e5a3ffa5ea22ff55c73a26c8572eeac07c7f53b1039123d3fe0c8ff2aa1e275435de06908728f56b4b263edfe5475d, L 0x8fab1f9bd8ecf7d464bf63a7403217002f6b6742018a6b582b7384f588fa 0x2f1c2c 17 0x34fc793549275c1373ec88621f432fd3f03fd02b2333b7b59e85885e130d02b5dd548cf1f032af265f18e1f60a1062301255d031b35e5e1fd2fcb07a, L 0x8ef8ba2d53350f5c90ebcbe09172690f5764eeb6573288ea624226600 0x1673b225c 40 0x8c8ec895f12c4b4ab73fc225a59708b6e9f299202dfd494bc174c03805924e43b9551628d64a159add971c320c31b06db3c2a195974b8e85a4, L 0x1f04e6694b7bcea0f349bcec3be1c2a5e8c250a70f53675a290841 202901 49 0xe528ac4cfd8c9f14f727b9c85cc37e1678d53f1539c923dd80b29988e108ec2de1ef9d30cf2485401d2edb26fef16b9b62e8ce6e70, L 0xc999da1b26d058400418af682247d85762b30329c7276dd5b6a 392 9 0x6500a95ca77a119794d32730e1c94e41b20d3c26671bc17b514673ab077e0e673fdc6d7df5ad8e7a074c36570ecbfde8cf991d, L 0x887810db837939e2d66aad0df951fd5a6372ceba49149cf656 0x17696044cc00 16 0x33c39f69efa78b3b03dbdb1a6bf53c945c4d2e1aa0806ff7f9a676b7d4fc5e78bd04f4e12d74c03b1b30ecef77b81480db66, L 0x12cf75ecbfece8fa7b714a6d111bc2266dfc98b44bd71 16589 8 0x2b85c0c7dfa66c26127f979d13afb7b1ed765526e69db6b490b2d4a220a4c5a02a241c88ed11fbf027787a618, L 0x64b5f7af2f75678450d2ba38554814ce4a16966ae44 0x53552b6c 8 0xb9bbde8418e73c3db0a8c494a31dbc28c873d0fd603043d9ef49bc8635e74175216910ac866c9851e1083]
private def bl_66_1 : List Link := [L 0x5240153cd00b04ef73e2b79b7d7570e7362d11a 15732 8 0x3c8c6bb6c06cf5f224fad8db58605c4453714c9ec95773b9a1b68850b46edba9eff55163158fd, L 0x12b6b8e1d0b814119f83f910e9400ea5fc66a8 0x2ac8c4 16 0x4b6d9b769a95dfdb07184dc239f489f1e40dd94a16be1fa6064e7f9e7c98fa5d66faffad72, L 0x36b4284f724ab1fc7594ac366051fcd754c 1066 29 2, L 0x24d038a87a8f93724cfdeaf2a11300652 0x3323c04 57 0x65e8f3ec410ea89ce3c30df77b503b0267ba22b78870492196c5a85425737f783b, L 0x1f2d6217bc92072b5f87c1ba070a96 207908 20 1, L 0x1989d02bc87a655d6a97ffed68d 0x2326ad 11 3, L 0x11a6011558af5a1b99396303a0 0x1133f47924 10 1, L 0x24c194d2b820cce4711ec 0x12a350f0 25 0x77ecdeb8cb2ca547bcf9e890cece285b55272c759]
private def bl_66_2 : List Link := [L 0x2c41a3cfc8006178 0x30d68f8bea 12 3, L 0x38089bacf8c1f 15789 19 9, L 0x59ce4c0ecdb 11911 10 2, L 0x109b9604f7 5817 10 4, L 0x2cec5e8c 108 11 1, L 0x34de23b 5053 11 2]
private def bl_67_0 : List Link := [L 0x75ffbf65b8d57f5b3377be91e4dd1612693a45031427ee248eef244e6 0x8bb2cda5743fc2c0 9 0x2424dcb670c04b4e91b58d9ef69b8f24fe5992a3b52b467cbf9a8381a06bc59ef44b8ba779dbc7c14fa13122deee93e49326e58601d7937277, L 0xf67a126911447715b6a78452b10145c556ceaed856227dff2 0x98b3a4 9 0x2965fdbbaa1c7b8562660b6d2fd45a6800eeae6cc6b49bd7b6e48f03fc2a81774f0a7292e0911fcf023b494b3ac738d25c, L 0x14903d2ae67c776b74352fd33f6cfb279338ecb3ec43b17 0x8bb478d5e9f76b66a9 8 0x103991b7255088d538bdc0a76a68b77d3963fbf416ca70fe569c0d8b2fc4d35d790480b509e6a1c119bf5725a1f6, L 0xa881caebbda67dd67a1a45369be67ed200004 0xf35853ff9cc9f8 9 0x1e430cf326486898a1e0af8c23f69070a4d92e6c3e51e3386ee78b72fe1716f4a6e23501e9, L 0x51384e59a7dde2b6407eab57d4ae59 0x177cbbf 10 2, L 0x1bbb82665e2ae41f0ad32d050d88 246388 10 1, L 0xc0dc9d5e8a2ab8c91ac234e3f 1447 19 2, L 0x6d35143b6bd26490387b692 0x8132be54 8 0x1b36f1d9d658e57679c5c77dee0cc901775e1eec42cd067]
private def bl_67_1 : List Link := [L 0x397f325caccc9970c195 0x661282d9 8 0x6d4190533df469a13eff885f3f2b511aae61cc9, L 0xd030e2f019c50a55 0x1ed9e33 35 3, L 0x2da0969cfbebc 0x359a1294 26 1, L 0x1278e1ade1 466473 10 9, L 0x4f14002 2928 10 1]
private def bl_68_0 : List Link := [L 0x161fefee3a551469a42a3b939e8783858db8ed5366023042d1fa8c4da48976ed2d 0x32ed6b 25 0x33b0fc30b27db18b765cecb1b072b72912a8438525bf9e7d68fef3e064d844d4b087a40c72643f0ba2e92dac70449ceba7873b58264143fe7eac5d438a1d2103c8, L 0x3581951eebc77e98382741e9a2c8263182cdfec57df83467d6256597e57475d 0x3acc9b 49 0x213d63a7c66cce94241f61cf7c0e36a610212cba780556925976c2135424a7a48c66bf5657af04b91581879a417856779ae04614d75eb8846549dc7f56003, L 0x30b656de65caffd9a812c1974d405af917f447a0545d8c977031092f1e20 114714 53 5, L 0x14cf8960b174b7e7b6fbfbaa9d14a82707f153549d12f1863b4624fc5c 0xbe8c06 16 0xd25be1c3f922cbeb7db50ab8e572ae48c07819dd5652a9c6f9460fc2d1ddd6028ac3fe4737c954dda3c6fef44335bae3cdaae0d9f3593a985dc, L 0x62428e50e853d04d2ed5bd161c8903c4552d2ad51fda0df595b135 0x7108add737 17 0xba78cbebfca9a16b12b230064eb50009db0e37842efd9f57f67667609a64e22b2581b7473f75610e4240f3ecf24cdb6b1ed169bfafa64, L 0x4051e098d73705917faf1718cdb3c1bf4878e5af9f34cc2e53 5085 16 0x4c468abe8d0d570b6f66be4fdac3e6c0dc586215c543832e864746d2963bdc4c5dcc679e752dc8e307b2fe948e5baaad1a7, L 0x198185d771c65679f5bcfbb44089c4d937a02bc1a1c9945e9 0x4bdc28d 11 9, L 0x8c02064060877c338612ac74ebe9d8af47ebf7cdd018f 0xe7ef3ef 24 0x545f0f5fd40890c7a3fb10c59277fc245a5bb06b449f789b54eea86ac6a47e967ebc72a4bc9a43fa697fb70b6a]
private def bl_68_1 : List Link := [L 0x2a28cbe1c386221ca9d06fe53f1c932c682f372376 0x1151f8c2c 17 0x2fd57e9aac5ef308eb7d414e8a5c6cc52078ff1fe26a945e03a76f2241954951bfd8641deb04ea86bb4, L 0x35e0c3f56e341e1748f49b772b0350913619fa 0x12a4b810 41 0x7412f9c321aa1adf91bbdfc0264be44281bdd039d6d635de76c4078bee31d5b2ae8c3bcf033, L 0x1253de5ed4f4ce650bbd0c40c05e592eac3 0x14f0c9 9 0x5596997af88bd9282e983f9ae69bbb5bc0da6992ee0e68e161d51e53da0856371295, L 0x3dea0a582106f2eb65e64d4162a17682 0xabe340 16 0x157ba3a5d8a958a4070cbe20675e2f2d5e363e8e2f171f7b9a00cf920e36761, L 0x27211de4ba3ecf54564b08246074a 4816 11 1, L 0x1336e408ae37fee26536c84a8b3a 0x731f02 8 0x31d297b2d12736d4a5b500ef2bbd8c98bf8cb442d193558f22a8b3, L 0x1a8374aab45e05b0963ed3d32 0x19978234 8 0x5337c683a13375d937e66811fb44f37aecd41331cc44d88e, L 0x5a90056b23b3e7d47f4da 363812 24 0x66eec147ad15d443447c5a87bd2c562d6791524ca]
private def bl_68_2 : List Link := [L 0xc5bc06bf8c53770194 396250 13 2, L 0xbf866caf169e5f64 0x1dd2ba 44 2, L 0x267b28a06da862 0x291c38b96c 33 0x62833a1ee2f45b989471862b16, L 0x752d1dbd8 0x5cb21c 10 1]
private def bl_69_0 : List Link := [L 0x299fe5cf636b60addc076a4965611fa650dd245e1e75b7ef9e6223aa3761ca30a 0x1c12c3c 17 0x59171a53ad642263959d23dda3c88beb2d0a6e3722eeb6b17dc30e21414d6ae78050f1c61e8e6c4e63aca8ecb67d96295b9cd1594ac084dada7a584cc4795f83b, L 0x4850872203f28b550f6cf42c23ecdc081f174f7f098329b8c200fd3c5e8a3d 38025 8 0x69cb288bb7933c80ec5b36531fef11eedaa14ad2908126ec302e6f6bd1d85a0156667a759e809483ec0617d70a16c5e622c39ef8bffc7c798ae74610126, L 0x3c2271443e5295f5ef95068f9cd1d7ee69133ed4da6d8b1138212acd8cbf 709 11 3, L 0x3e7df896bef63d60d3fa8b4b6d37c0d2ffc7645bf859101d7f9dbec27f7 0x141a9e2135 8 0x303f519fb238909a6b8ba8b5189b6f9e1c10821ca9fa5884d3317cd8bbf56562f56ffe7c0c3f1b5cd4909d8f5e0432d3cb965272fe59700d31409, L 0x562501da85b442c3f221a603a934e5aa528f0f809120807d33e34d 17517 19 4, L 0x16d7b1be3a60df2d2b23f04d204da38f09453e340d9ac6f2ec587 0x19ad2d 10 4, L 0x4f807134debf46bc164abab569a98d0c6c234744b60ae7d3ab 729831 18 4, L 0x15b77fe899f2b5a7782ce1887d1db803d6bec77e2db7540e 34084 11 1]
private def bl_69_1 : List Link := [L 0x18e84fa10f3faadc63769712eb178cf99cb19e7a87da0e 165154 24 0xf2d438da2700e60cc3abf7d1d25489f4a0ee7e7889e6ef7cc07747e50b44433de2877ca664a5990d056efd8224, L 0x132a3d0c321b7cd0257714e2aa2a8106534d2cf2f322 0x3e9b72 25 0x632447f7694982ad522076fe2412faec0e5ed08e97bc713a6ea915b05e142443a66eb7adf6c2b8690671b3, L 0x1fc81d262b297556d407e53ca76341636c6f748c3 5 9 0x1e042630328e3c49b10cb148a3e7a9e1ebf7a906040a92ebdfae38f2519cd92680b9ddf55bcd04e47, L 0x149358456cdcbb7c0e4ad42529edc03a97fff14d6 0x697d72 33 0x610247a06e61e37fc21c848a94182e8efa0546cfa529c493513ea60dcf4261b50b02602c0efa4509, L 0x1b800129751cdd30848dd2eb56fbdeff221bb1 0x1072d0b 8 0x675b0e782a88851a0040090a324e403ca1bbc7e0ce4314b170b0c715314a67d670d0010272, L 0x12a11626ce4573406458e41a039a0e6e188 0x1cbfd38f4764 8 0x391c12c4388531c5b6341d8f2f5887f3755ec549273ea910a1d667ad4cf1881bd7ef, L 0x4f83125dfade2f5dae94ab678de00 0xd6105c 8 0x4e482f3237d2eaeea4bb7325a792442142432e2826caa2781eb306f2, L 0x20813816e9968403615d919b7a 0x151f5e644 20 1]
private def bl_69_2 : List Link := [L 0x3eaf2fec41d8ac6055814e 0x2f0734 25 0x5bce3287504af341a91765343c7d4c13467634528b5, L 0xd208ecfeb3f48ea7c9a 0x1156c2 9 0x2483ae501e01be5246aa9d5f38adf59873b9ca, L 0x2ec6581ce43e01679 0xd8f151 10 4, L 0x75f4f2836cef3 83001 83 4, L 0x2fd0d760dec9 9513 26 2, L 0x7e71472d99 1677 19 3, L 0x27f6ad3b6 16 10 1, L 0xbe5635f8 1924 10 1]
private def bl_69_3 : List Link := [L 0x4a94496 413956 26 1]
private def bl_70_0 : List Link := [L 0x14f81a8fe4ead65ba6c77ab4042f575a639cdd1fba7222aecd17e039b5cf 0x1e8e556107dc0a65 8 0x1363aaa051df6f6a21f50f4478d4f9bf218aa7a28f2cff7824c485ef1a3d83233a1ab35baa24da3b5f644fd6417676550cf70ce6c9b34d25fd37ae, L 0x3dad0f48bc495e73312f4d1e8a0943111061eb94b90ca91028e5 124273 11 9, L 0x9da7869f5c5b8dba6b74cc8a4a596f4737e42780b1f7a1572 0x5ff9e50 16 0x22198dd1e131116fcc8fee629b821a33f1f9d51a061b13e42573b1b61ed33d50fa138b53ec023799843e5aaca4fc5462e09, L 0xc86cf4001b50563f90bf19de50c6601906c519023190 0x167f24 8 0x5e10639e5f1a882ac31dfc6ab525305a7076e0ca1ef7bcac9b4cf4ac06ebca62e909be6982696c83bb1038682a1a, L 0x289204eff341e7c759cf1323286d3df28599b4a79e1 277 17 0xc73703c58bca37851cf159b1c33858e50d4327610751b8f89a2181eb6bb4dd5476fa4207db87ed3d6e1f5f, L 0x206bc105fd1b387967141ed1e64d127e7ad4986e594 4 58 1, L 0x22895bd5b70f2c5a1c84f75580f573958e250b5df41 0x31b2dd39 8 0x113e6af5be407197a5d2c0abb7fa6382b2355d4457771282981091e647225065f270c7223760d2f38c1ee, L 0x3e6111997822a7274419ad13b7b7a464b3cdf8c 0x20d52c 48 0x908ab4e13398ea516295dee7da1ad38ce0050dfe3db3189e00ed780f9b4927eeb831ddc7ba4f]
private def bl_70_1 : List Link := [L 0xddabf0ea451dcc18a9b2c5e93d16ec4b8ef2 0x1863c0 10 1, L 0x2fd2d482267e47c2c73eef844e7bcb266 0x630cba34785646 17 0x192c7a1bdfe4037f3851e833920a037aba49b9f3f5484260b5268e71b8cea1485b1, L 0x48255689afa198480827185155f 0x9791c247bcd 11 3, L 0x50ce18d473e6e888004d6 154288 10 1, L 0xf2c41e96d2f82aa73b2 0x55287510 10 1, L 0x18af6adbd4f3e685 324363 11 4, L 0xbcc15b971004c 0x7f515c 25 0x204840a22c8a30f61ae70956cc, L 0x10d96216bf7 0x1898d5 9 0x56c605ad65104f2e018]
private def bl_70_2 : List Link := [L 0x36377833 0x3a158f 11 5]
private def bl_71_0 : List Link := [L 0x5764ed4baffef23c99e508db932a53cd1bf78c87bfc83e77cae7b800a0ca21a37a8f190574acec6 0x15cd6dd1a993a0 17 0x30f43eaa353c59495979884064ef529e3646d86986f82fa663b464c1a9519a63782f6bfdbc0b9ed25e5eafb95362344b5726ec55072a807c42d366181a2b7f2ffb8fd5f2a65850bd3b24d01740d0f, L 0x26909b9aac318ecea8d6c2402db29d6c2804c3620e197f5ff3df70ea678ea720a7ca491d 0x28d3d2e73 17 0x25126d87ae3453b0b0a22b17d27400b89d6e3a50a653b3cba29d9cac51dabcdad35cf1fbc08630f3b5e10b55f43cf2fa954f4f06546a65f5d378ec66587de5742472a5ecf9683f5d, L 0xc2fc647d0842544e1ebd5e967c9d635f9b2a2c2b55643bd1dd24a716805ae394e646 0xcc4de14c 24 0xc977e1127f25086cafec1437d9bb54fb7282b7285968c1df921633e1bc0929f3dcf0468a1a2b43c2e30070d4eab5f31781b00a62eb96c79b07c0fcddc9eb6ead7e90351, L 0xd773a8861817f8748ebc8ce715672139d38ad83820f05b352c728fcce7552e46 0x2fd899c9de 8 0x399495cccdb42c9eda0eaddf2345d56ffb3cac783e8fbfa1f75a6fc833f312ac51a4798107eb0a2ae812f3ce45b6b09c8e23e31ed14e5f1fceae3561a95e8fc, L 0x1bda978de035ab4bcc5b893aaef9f5655808371d48976feb0d4843724ca 12 16 0x3c189b8913a8f505bd54c31c644f5e0f7ae0ad7f3d549cfbbed6ae4922718049c34e3f66c7cdc0db2f1f72dd057c71b1af0f246a9e26d08954e9ba, L 0x77ff496fd5b6bda5bbdff31fbea62889ff767fcc89175618330693b47b6 113296 24 0xd1c7e7adfa87f757bd1b9e3fe4a78bb4eab3b33d19b44c28752306c24ff289dc5b83dce58d89450959d159109769ec560c1903974665752d889a0, L 0x4c2cefa1989a5c2b00bea11ea49702d9a7825d6bb9a8b784fbe97182e 0x16a57290 9 0x73db15d8753b1c0ccecf4bfe1fe382e917b52d3a0a49b6ada24ccd343063bd988d99b9e6d40b8dfc476de926189e89190862cd23436404667, L 0x110e550402da4a33fcb5be12fcec6700ae3ab65ad19fffb210454b 0xab2c751 9 0x27403c44fe3181d603afddec43dbadbb6aaf13bba343ccfb2dad906845a0898f8dc2f9074a6fa6c2af50caac8a06ccf04ded6db695]
private def bl_71_1 : List Link := [L 0x748f0e309b7849a3a744d7ed07eaaf252bcfb6d7d539e96dd1 13 9 0x1b89502f20e2cb6f1257ec2af259ff1b85997de33e778275a4fb11bf5a43492b82cfe33a38d857ff6f1165f84d87c70969f, L 0x1faa5c7534cab03455a1396033130988a04430e2cf3055dd0e 1568 16 0x80e7de605281f3659cecbddedfd5c95c36c24037a485f60ac7fce88bcecf4e0c17677eca458f08bd1264cc01855f55aaee, L 0x97bf486bb223e697aa5b3b3f9af7bfff7e7d5cf2ceea4b24 512 8 0x276a53a0ce8493360899990423d7e92d61da1db223d1bd119ab43d0190a89f3a3ebce8b3b14712385e553bcf8ef28a2d, L 0x93cda3f3f69c1556756fb744b0270f70a37e7e7d24d6c86 0x399c936 17 0x4a051aef1db46c13f300c8b1c1123fb1a26b7f4a75a9d61e14a4ec2b4c12e3658cdd37df24a8cbb5a6a485464b2cf, L 0x32df14bef7568a6c47d1596df9d4428580564c9a1710 0x4029d24 10 1, L 0x11d4675879f628727b6f25bfda2afdf5210cd544 300500 8 0x5078cf33c2d7f37057f8baf0432196922ef670d0fdf7e56774b484121765e349e0d45f5e930e96d7, L 0x117daa0edf43aa19c7e925a2e804c424f80c051 861285 9 0x2fac20532a870bf0e4926fdbd2b82d38c71e9771cf279d3cf12bf4db2ef48254ff4874ea0f7b, L 0x49749f822216c5ed81cdbdc70c3ee06cf1e2 750656 9 0x11ef1fb53b96a1445b014fbc7113a3318f6733046006e65ba9375fc7ec56ba7bc90f183]
private def bl_71_2 : List Link := [L 0x84cb6bc4f60d0b1b598e633650a550259 339551 8 0x69c282c03bf1edf64e5411ca50d91f4e2db33dd4bfdbc429022ad94129e653808, L 0x728a7e0df1d331f6187e289ccb8af45 0x33227d7 8 0xf120ee70829995294da2eaf2d6c21d9116d669158f9b5e7d27080044150dc, L 0x5532ff51e397f94eb1f2e915cfae 0x1268d60 9 0x81addd0c54dc59a8fe0af514547f89ff8821e2bbe186e9a29629253, L 0x29274767293c65fbfa4f4378e 0x1796e9de4 8 0x4787e6db6e2e32c541a3c2fa1057772249eb381bfad50bc67, L 0x4783719692b51ece7cbd7 0x3bf72cd9 11 4, L 0x8da1c7dcbaec526ab 0x14804b 18 9, L 0x1baebb8b7b5c2da 0x102ae673f0 11 1, L 0x25206fd412 0x52e840 10 1]
private def bl_71_3 : List Link := [L 0x9d8a91f 39 18 5]
private def bl_72_0 : List Link := [L 0xf961e87cba4b99208b3eba15ae08f826920bf6403e8b34f0d1b47efb61a5d2741e61ce6780cabbdfead7e74f2f1299e 6408 25 0x1a78063afbe62318b87d7ab2d47128737cac76ca5a655c21353350d0da9c13fcecdfbc1c13796e18ef64b787fdc04aa26418460fedc700f4c7d6801c0e78bdfc22ee8edcc5a81582e714a47f3d111fae21c31c70e0cebcb21093ac39f85360, L 0x21888b1f5969947151109c2202f4e49982a7bdcaae034f1922692fee8afaa9df54aed998a3a46224dce4faf8d34da6 64 17 0xd957c55635ffa2ef7f6724013b51c41c5502caa8342edd7459c72f31ef1be2de6e422fcc01e92cd02d1cbd5d04b2dd3d441452e63803619c049759f003f7614828f36359ba85fc9362e84afa8ade65dbb668b325e8fc2bf1f5ac7e2347, L 0x611a3ef5393e3bc20ba3f791432db63bd72967f8f21d03a8b08d59732f52be0de174c86fc46936367260aacc02cf9 0x374b4557 8 0x7128ecdfdabf68fe2fb419c19c6de281136fec89ac6c5119ff7845a187e39e9e2c78145aa1c5637ff871553e949dbbf91c5eea3dad7b86e76e8594cd7a09ffc171010a0e2599881949b7afc7bb6a90cc4ceef4eab71238cb7bde2a016, L 0x9bbab89e92f172a06e89b642c931448598dafee01ffb62b1b366c8fdf8790724230d86fce68b1de0afd728113 572499 16 0xd89f54df4bb8e65ce33d0e7ef4d5aca9dcecb293f8fdf1c2a9871ced42016b51d20604b3e0912ab20a778bb53e027c873cbdb347813fe47b048247ede4839112375ab694b897c750878374ba46bdc47ffa38da4aee02b856a, L 0xb0f66ea220b05f6759ea1faa2d88cb2dfaade60e13cb0ae7e11e74b8a58b744923c6088c5a46116479cb7b 12337 27 3, L 0xafcca1c72af63701398a753d52e0b430648d189e9b0d5b66abf7742a67654268d14410933580bb9ffffe2 0x9ff6e14 20 1]
private def bl_72_1 : List Link := [L 0x30f260e89c125846a1d091c1a4ef84ffccb6b0a5e7d884bc8948d0c47f3bd13032626e2823678bd466 0x6c19b108 8 0x25c3850a746d149b77a54f92e84a7279aee15db017fe584fd5cff13df27579fcf2a5bc8a4ad96bec7ca7fca6da3dde63c5c641eabe17fcfee4d4db6dce9227e4a68c2307c5931afed7e0680ef07a615eeb4, L 0x1c3cbc1a1e65037413191a929f06b731a3df4b4340a6d2a93cef8943a1958315238eb641ec28b1 0x3827ff 16 0x6a23c7b967bb418fe84213d087096bce7b7bc789d22c690ad2e0dbee33ad8712b8dcc9c304fc8723784a5f424c481b9af79aca32dec72a0e13bd5ac5c6316b5876ff53cde9c281f216b6d49b659, L 0x9a402282cabe98aeabe23714f6163536eff3990dc5ad82c8486468864f821fe0415fccf8cfa 0x24816c 25 0x1508b26414d6821a4f65bf4d4573e7566db3662fb744f6e32cced1d14f6a8e1d39c1c9a820212c79f70f4de92ede7ed301d7c72d1ef23a6c74a754207ab5ea48492cae15c2749bb42e808c, L 0x1d3256b813c116947c9bebfc9874d6d8fab2e7e9c4181e5ab942e0d0818943eff47105c60 0x501b9c 9 0x4e93cc4c7632b4ccdfc84fddd3d4bfc13237c95e7b918edec6ecf97ef92b0e22fbf276c0430bb673cf52dcd1fa0c2b65f18b7b563caf48d55fd1fed8de9e8a698592b638e62a781e, L 0x235782a611839aaa13f45e5beaa1feb809a39fab51ce944ae6e7a83cfe882e54cb85ba 0xe0f051dee0 9 0x15b54587ecb28d28e11db14a3ba5bb3530836b820b965eb31e59a2cdf7b0d31c6f4224a296df75d569bb56edd37c690cba17696cf5f010bb4fa4fe71a981858e9be8bc7e97f, L 0x1656c64962ef882aa60b75834e558c937717cec875d57a2727b802ae8a3a242c8 0x1cc8ce 16 0xfb4c7f75f9ea9cfd3d15fac200780c8a073049f396b7041bddb885a806afaf59de0d1dcb56cd0de5ee9f3ae122c0d3cb28290474326b85d6591a28e34dea95db, L 0x5b8a496aabf2960f0192b05bcf5a263ffcde996c359766715630f6745b6810 0x2bb442 13 3, L 0x132898ad0d5a4944180a3e32892adda8b281f7e023fc7a2f40c668f12cf6 0x408094 20 1]
private def bl_72_2 : List Link := [L 0x30d212cfbbe8386266a727551753ed8dc901a742242a1d7c301a5848c 84330 13 2, L 0x1ad63ddbc0cb0127fbdcac49200b14bd31420d4e8f13c2c8c51aa1a 0x39e7c1fa5b50fd4 8 0x14db2bf011adb241272e1bdbb0b2d8926685190c2d5a230b03a629da0c4bc5d504e2afa9863d528881c3c6cc740c5c85c43899cd8c9cf, L 0x114666dfc290ef83e425d8039a1c9be687ddfe1a63de6b19 0x840f53a3d 8 0x88dff06fac0f2fdea51a589170616b27155a8c50a27b5f78c25b8fdb0f3c5fdbc726fae39bcde273c68b75c9da69f, L 0x2fde9653121389efd41ceee7d0aa37d67cc92e10316 0x24958a 16 0xf41b9a2495b82f3341814eb2227ed4ec524f4f9bd1dc05f1a35db28fd917ba53fc5016d4b6a4856059673, L 0x15874382d64e2b5244dfcbdf17341350d8f52d185 0x14311e9 8 0x4bdc9eb2c0d3be3548f778c4e48d745382c4f0f49a75def49e903da381c645217c326600c30470a2, L 0xc762aab790809a48979af8d513ef1d9a8b403 0x1956f1b 18 9, L 0xc647ad03204c43a748721a9c2eb4e093aa 0x1257994 27 1, L 0xdf2d2a9bf4c57fd016a3623ff71709a 857588 8 0x129b0d1ad14bfa0effa49459ec896a49f7e0806938c3d8b5552f2b186b6638]
private def bl_72_3 : List Link := [L 0x28b160cfa04c0f0d367ed98ca95e 499506 8 0x4f132a733ce1d1dd2374faf9c206f1a7b272e9de79106e89665a1c53, L 0xbaaf174141839ed279c68d66f8 10692 16 0x1b9f4a022a42db47bc26d8602825c2ae1f4ee88733037faa7cca, L 0x24a8cccb039bc585c5dae54b7 0xfb8da61 18 2, L 0x721e364a868c9b6449f4e 0x121dd24 45 1, L 0xc40fe0e24a2ff2630f 572211 11 2, L 0x43884b1bc2cee46b 351 10 2, L 0x3a0187476b2d770 0x25c08b0 9 0x20d9dde8156436402be0fff812b5e, L 0x19b03dd228cc 0x26c0d4 8 0x4437a793b077fe6a98481c]
private def bl_72_4 : List Link := [L 0x6892d4755 62391 26 3, L 0x6e29f22 16 11 1]
private def bl_73_0 : List Link := [L 0x8fe3308a2ce38cfd535b928d4f523ea47e16070fba215863bbd52cab4be04869ad8c4a5ac98db6d09a 16 8 0x134986c05ae10ee9990998cda003a2b4dad9855af6108198b571c8eb66c1471dc2ec6057db4720ce9a8691a52d26cd05e3a2cdf2e22bb945f561af0d553a63f83204502a587349fb80cf146e5557207e85d0, L 0x2b4b62bcfd128a698546e896e8a68af83c4083ee3ce16e4cc00e8c6907906fcb18dc8e9b8529dd3847 105419 16 0x1bbdbd1cdea878c926329764e04c92daf72e9a1b90f7020b041d6a778ba8c2fb952ace35c927736e2b511ddbf98d68f7f08ec7c5cf60161c37d3dfc6250500cbfffd8a600b2b59df6d333b01228437ec0a5, L 0x27621ce01b057c741473fa4c1a2e20d1b5ae1bacf22e2baf279ced2e44f6175b75a913b939878d7a 15788 17 0x12394f24bc5415c93842465cc1e7df116195bb41be03e29b858f909f66235ea45852a65bdae39910dabe879b25fccf81735e3d794c79833cbab6a2b79a0eeeb7d91152e588697b78a1ee3dcea7a84e0, L 0x1eb82b714f0a65aca148b72c1d10e76d4af4f9c5cf0bf535cec788851f1807f774de5628bdb31a 3146 17 0x1407c9c7ff796831f5a6b612772b1214362078714ad600a48a5f7b522e5193d5005756ba4729b26668d8066b9c1f5b575823956de1eb925f0e8553f4b714c4a7d8cf3db404acd60e12b30f986f7, L 0xb457dfd88a6ea358d9d3bab879fc645a058d197c588d3fdc37a1a9dcffbd8252ac3dd66d041b 7 10 2, L 0x663e79487e6cbe832ea189ac314f21000348f9c0baab627c70305b0c64acad742d64a5304f46 0x461a0c 17 0xa16203dc628c5ea106e3ee4800d8218408acd6b408ff1021921a20654343c327ab8b2d3c6343e1ea304e272ff783e30f0ef8ad40a6369c6a5e9654d5fb7940729e25c8d3b624d7ac9a25585, L 0x10e7b35e4fc9d73ff45d932b87dec5bb272d4d6ef299456cd879cd1db184b4e56ee176d997 0x3813f5660c3 8 0x3378841119c43d151c1313e768b3f490850d90baa0ec13925521d1ec81138f5efc1bfe18e1271b647fcec5942c07519bc295cc9fe7d9cf27a262c9c8eca53dc0f447b35180a2c63e0e, L 0x7b98175223df068a1a5fa45c58d7b237443e554cea76efe241ef5df07eb0297a70c2 0x12ffee90 9 0x106aea07190e9a76a272567dccd6de1f1d5fe35fb76c65354698150589d823770c91458956ba5ffdb8843a3248c51c451f9061e7e890ccef8979be7063ca846331ae6171]
private def bl_73_1 : List Link := [L 0x21685594b7638d5c85fed575a492e15072af5d533691f9b8d2d0e72bdafa2bc06 0x17eefa9e6 8 0x3cc294c254e408a90d488c4f26057cd849e10400809b2ffe219ed8c34100eceda4f426aaa4b0f322874006fbba32be3081968e204533f0e9aec4f48382b24f9, L 0x113f673e026e3c9abc14c6d1b5025a1e96e7ae23342ac739c8bdb2b4d26a7 0x95618c79dfa53 33 0x3312ed9b9c0b469f98164678a379e6531401c287f38c8128baafa4f83f47b1379fce57e5ab2f4c88281bdeccd404f3ad750f8be3842062f14570b7de, L 0x8b33c567bcc353698ee52fc729e794e7f5a451c8d0ef77c0066fef 1197 58 2, L 0x16cd2a911a9cc7c0e8059117ab030e3020c039e75db8c68b23a6a 172 24 0xc427e1d0344479cc389cc1526af5284a872d859138fe0d41f20575f30bce7437d7ad87fc843cdaa0682e78a1c396ad7095b35735, L 0x50d36f533358610cd32e2c5f2fd2e3d5666908ecf94abf71dac7 0x2b0dfd73fa3 16 0x5c581a25bcb0a2ab7c4e23740f0eae75ada01fcb213afb468500d7b797b59dee36690d1edabc94a5e5eae69a20d092c7f8da093, L 0x2b3502acd6587c875e6c2a2469706fe8354e30df5b46ba0 8874 12 7, L 0x856cf0ab6401737447ef845b32216ee4fad26a5518e11 657547 9 0xec7c8a4d7efad5512089e2fbcd970a3f8e7ce44d105be8736699898a07c6f7ceb46ce8ec18950823bd34f1c8d, L 0x2451f51eaedf1956cf6e6dfcb6e0af9bf431e50c6c0 0xef3bf6 8 0x3b0d7251cfb8e90702fb3a3e9557b0d49137a0890cf3c33bcfdcb18fd558dd993fa56ac93780d9f60155]
private def bl_73_2 : List Link := [L 0x2b4a3b7769944bc92970e0ef2ca36199d660ef74 0x5ebbb495a 12 2, L 0x100a160b6a7b5f4f28ead0e185fa55260022 0x879215d3c 24 0x1e65e0b0157974df2d8ba1a12fce53a1eca833f4f78fe857611e62c814cc06b0107cbe, L 0x1a6b59a51b0d34705c51efdb080ff58 0x1fac52c4004 9 0x58f94d29a6ba26ae3e281ef93c021e2d88a2a2d70e41521dbbf52da25358b, L 0x2202676548fd36eeebfed59d36 0x1d4d26c 8 0x111c832b71cde0cc5f9f59536c97a6748f704857964f66e0ace, L 0x27b6d2b1a56768edb9a20d5 0x5bf0e1 24 0x26cae28e68a37e4253c4aaf8ccda8ae2c6ce5bfce8132, L 0x16cae60b9e8ecd2abb06 0x5186a4cba 41 0x5195b601667f9007a0fb687326703abf5819c81, L 0x1f4353bd5f41b909 0x14c383 9 0x90615dcc53597d161041eb34bcb3b6, L 0x4674da217e9b3 0x890685d 10 3]
private def bl_73_3 : List Link := [L 0x2840b7be4f 0x358a499d5 11 4]
private def bl_74_0 : List Link := [L 0xbf019458f1c8f002bd6931923d8d94cdca100217d96a353e5e0a031f41e3304043737329 135493 9 0x26908de6c1b5260df051d74cbc7f5ee1dda2e780a23c949434e13998631dfea3b7b23d9d9514aa31637aec64e4f29b275e2d6e7978e3c782e0e2ac70a338b2130488415a97a1d54d, L 0x31fa21ce08740bd53563d9f7abb890235bd808e54f5c63833afb5567a3a54d4a4389c 0x1333a64 17 0xff151552b93deeedd5eef564f0e9e273b19317e4fbb47ac450ce0024460e7752954aa790821fc02d30a0afb2e534fb353743c0bae5f2c20f65e57226ae4a0af8d65ebd56661, L 0x572af8b86b84aec34d4a80da329df604ba8bbc3e816dac162059669e9c4f4b59770 0x26cfb0 8 0x1b18b47449cc6f146a3cfc255a288c85af5d185de2f12732d50856f44069143343183cf1e653f4589135d8b7a3644b409ce597cef163555d28835b256af701eaa0d28, L 0x1131fe7c69e1d092478baf74f3bfe71610d1ed3f726b9fbde26e834e1c577b096 151316 24 0x3e19c0999a452bbb88f9f10099f0cc05e997755feb90e3df73dac45c091bfed2ec6685399b90830b006ad5abe9fc10e935d5b2da18224b5a4c11876bdd608e5a, L 0x5a4fc5e6019b62333885e04873d6b3821159ea11ccee8710a02ade951db500 0xe57a54019a0102 9 0x6a45d9fa119308d4dab9344ffd4b5daac0557f7399e6418c06b809f09fa48f051966890b992652c3be581a7cadc83fd5e9d8823d237e824f326adbe0d3, L 0xe1c8da0eb554b3f3e2ce3d2ca87ee4aa4fda07fd4574da76595af3a 0x39031b8c2c2 16 0xa47c8ac4a695a2ec301ac4bbcf214104634661c820c64c9aeb5ab10d64d1a210666e763f3b08decba887f8732dad3b34d9a5f7104ad9, L 0x3e184d20b7170b5b47047fce9f29da5263dcd3302e1ce5249a 0x11cc03890 16 0xd330b80fb5681363c7c69c0dec26b9cbab1a4e5ee5af4e037ebc82fd323fe069738071e3a65fc9d6263dd9ffbb10ff246b7, L 0xbd294af69d68173bbf73e18f8fb014dec2a1623985d9e 100 28 1]
private def bl_74_1 : List Link := [L 0x6387d5c7300561e2d3fe3ef8997ecd3b9a1995de9e11b 0x1c49e61dd 18 17, L 0x86b366072498bfbd7e59cedaa2379a608a44974ec 1756 35 1, L 0x27945e893191a9a758cfbdc3ce3c68d5f1202ed2 0xa92bccc8 65 0x24930bc759f8c9ae33162e6631b068bd06f0ef7b13e6c1d406af57bef3504a1a5ec7bafd63ee860, L 0x28a207557fcf4d19c77336deea682751f81c 20530 12 2, L 0x72eddb02f2ca08d11b64154ebd17d5ea01 0x337115d 17 0x8a1c559303065bef912b771b0e307099beb9c67d67cc6eea87e81571c6f2f5118b1, L 0x403ebd79a534f6c15761348042179a5 0x61cd6f1140b 32 0x1b13b8fcef0718776455357d8d04837ad6886f787f4e7421f7eb7c98a2e38, L 0xd45c0a4a16515ba6c65a3b56e 0xd7550028 48 0x440b2710c7fe2e72e755dc506703a9a556807330bb870ff53a, L 0x18fdacfa2f570ee163b4e 0xdf6110 8 0x27d794c96810a946961f8eedf1f97d42ea82927ced]
private def bl_74_2 : List Link := [L 0xa01e4772ca633cd955 0x3a3f545 24 0x95c87e6a7d6604ef761c72bc53746543c123, L 0xe20818ac4456f9c 252 10 1, L 0xf92f11fd8b0457 3117 35 4, L 0xcf91ff9ccb49 0x2372ec2af 10 4, L 0x306679706 0x437584 11 1]
private def bl_75_0 : List Link := [L 0x169106cc37268843666bbcc495832675ec415fd1b680a1846704fe5bf499180c4dcdd3505abe269031bebc2 0x500a7d900 8 0x3232f5b077a0ae7f5ec7fe122ccce872a296298469669f40d2e5c32a6ecb2cde76ddc7eb15cd027f2e7913d70fbe606c9443cdb5beb8739c6cbda1dfe6d6597a50be1b03d29b9359dc6c6254a1ea72650cfd59de7a5ad, L 0xfd1ac106c98121628dc2f2b8d50524fca79cd1adce55ecd31571126b58b2d1a8bfa2127bb1aef3bf1b 0x5c105dfb3 8 0xf245b8981c58f802e8831c96b7b8b315efa5cc3dc8647e0595de6be415eedf647b372670ef67efe1c3916183ee2d41fc2d4035d65f8c83fa5f43030d2a6508afddc169a54a47fc5837fd561ccb129782704b, L 0x34ed7f3741fb032e7f0f67847c5f6fbc1b81e12f45bc69609ab82642bb86b98efcdc7dbadf1afc 0x13b62a 24 0x6da4058639b878a2b2a3ab94753d9ed80d9ec7288c71bb8abd20298ee24a649e5c7dd3f3be3627b36861efd0fecafdd1b5aa27b5358e542398a9533f42837364a9a87b819538bf1e9d632ab1a15, L 0x343efd4d76db59e31c421d7644ff7fda6c57342ade08621e13863d925215f7b643dd0713e59f 30303 42 2, L 0x1500d1b1ea97518c7974dbe203efbb9897145bedf4392f3b5e0f813d061adabe1a5c85f9ff 3 18 5, L 0x26b1b5a12fe4398ac32186cd2a3be6dc98077d28ba4796fb71b1f7768ae71ab67aa99c467f 0x55cbd5 8 0xeddc602988717c4d60fdf011907e5003cc4e905b143ecc2a6a5adf5b73444716b49d548712200d87e8a945eb7d8626cfb8754ca5429a08c5abe7993b6a2ac1cb0848fb15ca7c12af5a]
private def bl_75_1 : List Link := [L 0x2d75d96be12e0923ba025f743e1a45b20f6cd9a82da11c39eb771f8f045bb4887905fbb 0x56c1d54b45 11 4, L 0x142010244fa51821d8188a7307a6938a1a618ce6db495444035e8dc2063114bd63 173799 33 0xb3045213403ab1c4fd4690ff6cfdd91cd635c82a3f7406e25d4687bcaed249fa1333a5222272a95b6b6945f2f5ea41a3c63657ee4b22a2823ebb4c00b09cd3c025a, L 0x7870413fd6d5ed4695c352c52801ba83f809121ef513e7d7c1f76dec093fb93 0x1dc515 8 0x49a065569150600e00c9cef8d5a02d2a4f1149c2de287cb070a343039ab440c749d5ae08f29456c2d01db9d7ec0e00282ebefd2b67ac58391fc47ffd23d8517, L 0xedeea7fafcf7127600e7eda9763749181282e974fca1b6aec9966e387b96a 0x1846451d4 8 0x9e66b55faf6b071656fa196cd04f924e2d70584195bd86ebcea70d2fd6ca0ceec360a5f20efcbcc4468f246cf3d71c06905f845ec61923beae249aa85, L 0xa7eecaa93399f3dc5712997eacbe456324c29c203ae8be5d9ef968edc 0x4370465410e125c 25 0xf697aa757b52c23c774c5e85234370975621eb1c4ec7627966d79007a5c9c33752edaaba19fbe1e7d6af49276efc2bdddcfe1bc9196cf4c71, L 0x4eadebd0b496ec78834ebd22c9823d63238717eb92dee21538 0x336a2bc808 17 0x856f71ef6033c8f1757bcd361b1e0af7b250af423aebab8add51d74e0ad639cd5d5a3d60bec341f2ca546f8836ff85da270, L 0x4e2febcc7b3e1b1c7fc11df0ae80032fb54037ed30012 0x6c1210 11 1, L 0x137e3453e513391d579d39ff5b7f1c5e38faa04595a 0x171c88c4ba40 8 0x385dac8f206ca79571d24c8302c8e8c12f6c65472464fe565c1f168c829cdf42f016242e84bafc146cbe]
private def bl_75_2 : List Link := [L 0x2a493588dfab405e31ce214ac2899928a1935 13867 40 0x23965374abbc570930fc64b4fffd031fdb0947c918150e98edac86fa355a52643c155e94f, L 0x60e1e05f9d74744a775655abf4530ed0f06 0x3b412ea4 29 1, L 0x7b43bd1ff37be6652c6422471112785 0x237e0af 19 2, L 0x285334649de39065bdd9b0f23dc6 0x1824fb38bc698 16 0x1a98f61d06ba6844fd1c1af65f203edaf199d022c94f414cf2b0678, L 0x72ef9d21edcf27a464fd76 0x16ee5b243562 8 0x867c6e4cd56fcbf1efde4d29f8db49cdb7e5c482185, L 0xeff48239bee8362e 1108 26 1, L 0x3c42a7c6141d4b2 0x263142c70c 51 1, L 0x285ff7d8f63 31657 18 2]
private def bl_75_3 : List Link := [L 0x3da6c5b3d 0x27c2f0eb 11 2]
private def bl_76_0 : List Link := [L 0x4f4b71d4e407ef8b5c750481733697fe44e7e5ecad201e465dceb0c8d982db 0x17365f 10 4, L 0xffb0e4a5a2cec2ce541983cbbaca672fb1c3352e758e308aac5c679e08a 1516 9 0x1466c90efd4b630ee9878e3ffc079ac2f1e98d4ce08d661818396b100478b7133e79319f89d797405a2e42c8629e8ba101d8327a0b653a6475e91f, L 0x32678988e9f0896dc2f96a14ae815d8f4afad994275a30d2177be8f7cb 0x29bfa56669f 9 0x6d407ba124bdbca313e856a3cf96faa67561ea6e46a529d0eab2e497e08a511549d1fd052261dd68bc974e3f6d1ca7b53d24ec3fb8e77b6abba, L 0x21c8d79b889c12a7aa25476ace4ccc3594144702d063ea80409c0 22 8 0x48650050a758ae1143d5b4e9eb28befb64cc3ab204d1e25a18cc8ade090e274cbae5b342401bb5d4eb634fbebf802907d3d78d278, L 0xda0c76ae6a9f4895a833833891827b046313b9a77daedf0cc778 2 17 0x27699b31bb10db85403daf82a4f0e59947937c5b9fe060a4ba90f79d5d96e83bfd2470183cdd4d8b5328d18c5a866173928bc092, L 0x5dfa8747bc1ae0459cc706aa3accbfad2f00829c9096e2629feb 381441 16 0x451c88e5cf1f0a332228c379b959116f5a60b216fb9302fb00aa09513e975c9267ccb5f7d0468ea7284da2fd6e4733b0fb369c7, L 0x442bf8b58f9c11d31845e4b26c4edb231aeb25f058acc39e3d 0x576e868a3 43 25, L 0x1ac85113a5399cec42e51f515096d07fd6f9a904eeac9b 0x245d8cfc99e9 11 2]
private def bl_76_1 : List Link := [L 0x68aa30a9fc92f9cd9d87f36077839d5832028b8 0x543d774 10 1, L 0x21d2549358bd7dd70a848eb4a6494649165b3 1197 19 2, L 0x86291fbff79b3bee38c2abae91c90963a55 166175 17 0x1a8b718dabd35cd4a6858b19e98c7e8407f92ebeef706281020f430b950ffa83480168, L 0x228024f79d2ed388449c61b3f4d9837a0 0xa3b4cce4 8 0x1346da324e1545532c6fbcd95fc062c4672a3251d8b2a1357a6d258a3d08bc193e, L 0x6252cba601dd376dc32322d094328 0x271432d85a 21 3, L 0x3d469c099b0044f7833a60dc 0x4b83074a 61 2, L 0x21b2f2ce96af4cd680dda 0x3bba439b4 11 1, L 0x1e0527a1bfa6b189d 0x26e5b2769bb 27 9]
private def bl_76_2 : List Link := [L 0x557233704a9 0x245349 27 2, L 0x338d4cee3 1407 34 4, L 0x150e20e8 28 11 1, L 0x3d5c2d1 2847 11 3]
private def bl_77_0 : List Link := [L 0x3380c03bf4fb5fbf5fa9a8d8b8fee71429439d3c88cfb2cfe1de4c15c43f5bfb5 522801 40 0x27b2b91ed5492b959f48fab3778278cc429b7c4fb561e39383522f2e890e9ae627b20d820455c8d5cdbcfc2194b955ce83e7ce671d8b256adbb516300d63f8e0, L 0x94f35e8917aab3ae27a05fd094c395873327e750f68f0bffad08c55c79b37e 0x794df754 21 1, L 0x1858615d035cfbaa708de740c63b7627aef17409fc2fa316b9ca0c3bbe2 0xc9f750 33 0x6f1b87703ec73b2b710dd9a514124250b2e80406cb8474bf54e1b66ecede85ec2afd30a77a7d37282d2165a413490d1067a053ac4490fd56aa2, L 0x6ded15cccd4433e612096817a80edf237dae4fd9a990f21e01e45f 104661 9 0x414e59e0036ec75b0b98c0691a013186753435a439e5ff8afccb10b17d94d704194e57b2bd71ff624a3166768e9347e37fd222e84856ae, L 0x1040edb98ca0881211664ece9aa2bf10c180a23f290dc7c8e01e87 33 32 0xfcab2b92a46bf07f87ab73127a85a9411775db6bdb7dd64f3c98ffeaa2a2b61a9f4ee995b6aecd90beec31ec5f5c3acb2084a1f31, L 0x27e9c2d32062b6b9aeaab3a8e19b9c62ef0f9c353b21e9d9376d6 0x8fcd84 20 1, L 0x3e51dc14666b344e0a42cdfaed47a540aefcc766ccc6d0c80e 748848 16 0x38d645103c0e33f12ede3b5efc7cf696189459fb61869027bdf57c02e2f6c287fd121b0c4c1407efdcee7737553582f79f2, L 0x17ff0f1177692eecc7ce0671d415fadc2241bf37443730d4 0x24bf0b8 16 0x9dc125230ffd7597bca8f99db4bb4ef7b3fc00cf3d1e9a450e731d3ba7f10ae36fcb5e142d98207581eb01620a89d3]
private def bl_77_1 : List Link := [L 0x1634c90d6292e8255a82aa5d5d1b1133baafa36c875a 0xcd4611c 24 0x1dca67d285e080ca12bb6c21307ed68a3079f84606afd9c13bcf719fe0b11fde7c7623adbaef1eee06027c8a, L 0x164411532e97f7a08571a5e8834d5e74bb35a5129 11133 19 2, L 0x475298705e2e61f2cc3048a633e5aee34c44679 0x4ca01d35168f 11 4, L 0x14a2372ca2d4808f6e3a860c01abe9a4af 0x14fe3ce9 19 3, L 0x3d3907b21cc7b13297e8f90c357308 0x35822ac 24 0x30c5a19f0ce5e17cc8a3d3c7b41dcad70820f23e9b4fd0046062c90bfb0, L 0x288242e1379099db02d19447199 193 32 0x7ee80734c22597bfb45930d80766afda913a1e2c8c09a25b24b3, L 0x1029d1ef35870dce82a080a339 267243 16 0x13b80703003127e7a3bc64c8385a664f27305ba69e4f02bb845, L 0x152e1403eb2539c1947ee711 0x12e501c3 25 0x28731e606483f5a0bfbec3904a67e5f2748a14724e9080]
private def bl_77_2 : List Link := [L 0x11cff6b88de77c0d94a3 0xa285adbbbe438e21f 10 4, L 0x19c2c640a91d 168349 18 2, L 0xa676e0e6e 0x2b668c 10 1]
private def bl_78_0 : List Link := [L 0x1dbb6f552b44a4735bc008b8656c3172e6174c984077f3beec6eb8b324dbaba7049d54d4533a6 0xb8b560 9 0x228569eb3629f07206b7d7176800af51b75b6343a98020fbb46a9a8982f08a9789f1247941a690141dc844da3c98282355df7e6d7e2b6622d6560720b2edffbcb38d0432a2ad48cf28db8944b, L 0x2b1b90643fe13f0f6f73c1fdbc8d11763afce3623a0eaaceee49c225dd24f8103383c11fac 72572 9 0x23d1a754bb847ec65090fbf7ea570528d1f2d34ed905c24025cb6a5a0547bc88340854324a4ba7ec689398fc615a732f8fca2deb39785718688e79b6f7d76352bb401717b81a6448609, L 0x25262b1b5814f8062f964f37566df329348e02d448e977f546b8eb7d96a78cd87132f086 0x1b4b1b0 9 0x16e519d8fe69502611c14a5965054508360d671050e9c86605fa6475d1122fff88c0eae78e798da59f9e5393174e0709cb2b0aac37395c9de582c81b3289c2f46c11c97265fa762, L 0xba3f9ad1cf81815cd3be39ed8e428c6331b438905993139a00fa466fae5b5e551416 0x18f154cc 8 0x3522555e652debdaade00782498f608d087570596fe8113a11c63df2db04b5a0e9b4b212d36c93b66e2699d540e1ea78172f05060ba9ec37dddc404928fbbd3a066f765c, L 0x8f90b97c75011aa028ac0fbd9b28678ad78c9f061da4614acd95400f502de0a4a 0x343ead2 16 0xbed5b9ebd2daf25d6d16b0e62f372c3cb6b90cb310aaa377366bfdb9f06f29d0ea516e52534d5c644ff635b176273f00bd1f443e77312a4dccd441e02e1b6144, L 0xbef19f5955fa521016492083520900744fcc182993ab69b59a4970ac1545d 0x16ec5393 17 0x48f73bc725753f3d81a34b396dd4539770b86e6634f6ccd743f9dfacf399628cb381f24e823ee9849f253a32eabf85014ff41575e81384e58634cd4af82, L 0x109b96a31d4082c34661e5cbfd79423893ef6f2b7496872b2056741535e 0x650523a4 20 1, L 0x306a9824ab861b2d7a46e80f891ef316a219d9b4b945d8eaea2e9a 0x1938a130 8 0x750f2c34676795e0211ec6db55682671dbedfd07c9aec242b281b68a990a26fa6330b8fda6f3d6f5116d443ce6a9b4a35135bf9ba7c]
private def bl_78_1 : List Link := [L 0x4a2318412cc75c27874a7707c18eadfe2d606c30a0767af8d3c 0x1766e5149070 24 0x30e3961e3130ab0e3115f4b4cca722a5b7f2e4f36aa1f890dd34855702d94df5bf589242f5e2f559ae4c345c1e4ef4154dcd4, L 0x53a2ba1ced2f646d44fba0e443baee69f1ba12769ed9c 130 12 2, L 0xefc13eb50c23d6694dfc98b74b88f1e024230a6e8fa 0x20ff5648 9 0x8ebbdfd047c02746f8ba1088fffd8630b4c0c32557aba30e49223c40b41071d6df1715f84b2b4dcbd818971b, L 0x34958ef1c34df08c2daa03fc26f017e16b6cb746e 0x4f4946ff0 8 0x4098e103cee2f98a010f5cb21336afd68df196911faf4aeb9bd3e926cf07c20a41f7de12161aac261, L 0x1e92f78e6312f85e521516ba845d259e616f2 162980 45 1, L 0xcf33bda422f22185492908b6b623953e6d 0x11fe63 8 0x5ddc75405eadd23c0119dfc3eab308145702be69b36daab07e255329161e499d3317, L 0x35ef8514540e91fca6979874af212355 0xcda6a3c7 9 0x69c454ed2a34d77e5075b79fe76af1a1c8bd9d47c8a3365c929d73c966706c, L 0x51aad192c8648af0a4f721a17b9f 0x5dc78d9 11 9]
private def bl_78_2 : List Link := [L 0x6c5662b6dae992b65faab2ff 0x148d39e9 10 9, L 0x737a80ec0ce448ae786d2 120276 21 1, L 0x547f6a7ea7f1e437f08 3986 13 3, L 0xfa4493b8281f2b8ae 276560 33 0x32003b8e65440d4e22e6b635cfbd1bbe2f, L 0xa232946f6495ed1 0x3bead26a19b 11 4, L 0x4f9700f16d 0x409a722f 26 3]
private def bl_79_0 : List Link := [L 0x2ef5ce8279ef2e22dd58995f11621f9707df2e844accc225340ee77c39242b473cab97a 0xc9a03f90 24 0xef6d01ed28b7eab63a507913aea2fee8e540d0ec7cee5c551ca552615497ffee29485fcc8e2b7b32e9097a8ec28fac2233a4d5744dae6cb5d396852762d81a3240d53fff5147, L 0x4ea08e480539503e07dd3cff78f918ef198251a13e1d6f2c53edb585087fa111abc 74 29 2, L 0x99a48426debce0882a3b4b372e03b0603e8fa3de1129f8ff8dd16f1059ed90077d 0x31743a213 8 0x8f25cc71e980c478b71407089cf2df8f3ffd02e3b74efd0cb31f5a62ee56763e12a6fefd72a1d183f112e64766e192e6ae1d15ad186273395d852c31cccb4210816, L 0x30447abdaea7a626490dba677335fbed01d9c1c7e03622eb8fb8e2ef787345 0x43df7b 41 0x474ae254ded1c2089fc5f4b9f791e12d881f8e4f87fb5e09f5cb70dddef6d42d5b0c76b9cd828d80d9ed20b88a3408400351b7be8d6a62a7c5c9d9bd249, L 0x9f7af0ace63dc98691a9499610abac645bd47111f0080a82a0f50f28444 63588 10 1, L 0x68950ac61eadcf724a748ff9f6d3f503314281eb1a25f32a7b2ac2dc4 104 32 0x1b700a11bf5afca3a294fff3da31c33ed8abc514db81620b15b97a8bdf35d5516bf63927b79d548070025cb7010c8f2afb9796a421159fade4, L 0x109d26a4ffafe5752fa0a1582a771a1e76f0cdbb164c503e6745dfb30 0x2149a0 32 0x451d5cd36cbbea33dba1120d8b61cc6e019ee0d66ad111c30edf5c50cc80aee07da4dd64fee97a317a260a72101ad407389ad8bfa818a1ea, L 0xa1b58391f64ae7a2253432ca2501919d1cde6e1d579f2f78470fc 0xfa698855aa4 8 0x152a9a640a3a5da25ff3844e6539fe390dc02c3a63c1f5264ee3c2a5578bb73486a3187fecf6836e59e127a10da6e90a3cfb4c4178c]
private def bl_79_1 : List Link := [L 0xafd99cb7faf4d5f2fb20300639a2afcb84be379b82880fd5 0x99cac3 8 0xed4524a4fe5c81462c2b76111ea57cb70559418bfe9cc7fae55c7a7389f32ff137334fe85ba99e58e48186590b32658, L 0xf29daacffff2ec5bad548ddd828d768ef2f759c6c7b84 0xb2f460c 9 0x941bcf71c81950745e76ff09447517cee64190a802e11e628c4d4e26e54c598b80a61406c5e5a31c7fa675bdf, L 0x373145beb069ca23cae44a7b8435cb84eadb159484 0x3f614bac 25 0x29a4906de6b315679d9f9ddfab984d176e4ffc9cad8b9e8be7652fc1e74c94001266a8699e885af0636, L 0x35e30e18fe57ad1ec8f5930b4a8e857e6722f6 0x1f80010d4fa2b0e6a 8 0x3d06d56c4c1140a56f74e08e496df8ba9c286feaad9533b62213d4c65463eb609407d01e55d, L 0x4aab122fb3277497c64c7fccc823cd 0x88a23f 18 9, L 0x44407ddfb6a59235c4f621e654e 0x13948c186 9 0xb014642534216d42b42595d79526952b3425efa0340b985ecb1f4, L 0x7dd116c44355b29c322d80a 0xebd34c0 10 1, L 0x20d65bef65a0e89f45d5 0x74670a61f 16 0x9a245d5284e8567fc3c9c0128a57713ac61a27]
private def bl_79_2 : List Link := [L 0xc7bb9bc74e118f4 33058 28 2, L 0x8ff778360acfc 74 29 2, L 0x2cda43acbb70 50 20 3, L 0x4a2f6b626294 26 44 2, L 0xe89c4fb744a 0x978610 8 0x5968b68ee2bb3256133c6, L 0x1130a6b59 133 10 5, L 0x189c411b 7581 10 25]
private def bl_80_0 : List Link := [L 0x1a4561af515be1da77e90ba5e0911d39ffc34cc67fde3765d577f853367bb4e64a2cf73a67f4f9ef15bf68870b6fc7ce5c783b93d9f45f6f7d885cc24c 5922 16 0x23dfd660593dd9cb462c3286ef6d5a3f1127c0806dfce4b991069cc5cff7be289083b93bb65ff8330ba170bea7ab5fb40368a736165799ee50a2d277e955e8630f9c7a963d25d953fb06fd9dac963378b31d3f7e49d69b69fe20252df3ebcab41e7b394f46c3ca78f120b716628f289621ccfe4ae98e4b9e418, L 0xa3c574b5891d39d50f85b7dca8c4cbad86029587f4bfba5b475056845673d705c1b975ec10cb9540bc928020c2abf83cfd94e27111d32c71c350aeb7 6671 9 0x1089c17d3da3791911163418453675a868c7d789cfa20684bac6cfaf7c498026e38cd3f1246648f06d1c68cfa0ee7bd5274bfc260fb4269a539528ee61a305d3deeee4f63db8c0ee9b10ae21300b43ff3b59eae4d445a1feb1fa21bc2e1162f493d81e98f52eea39b269b794e743bc27985621281a173d30, L 0xc4b556dd32e8a8a41a07ecfc4f060af7c42c463d62e5f3a599acab3149bc4e575b44f30a7b74776937ada65db7c157e89552cb3ad163977b164652 39616 8 0x3f1a9d91f8678541c72dd72f9061f11f41b7e4c8093f74d79985d3b4c6ff70816a7391c0ba271072267d68a16d0a444e222a0f3156c77fffd03eec36187ff3f028239b7beacb093b48fb940d7c63b05a57d487fca1173988fd861f23d9f9a5f644712aed5a4f268c1aa2613b87e65eedb253aa8fd2f1, L 0x18cec43f8359464e03606258af36d482ebbaa739652a27985c403d0f503a0162fef94167b5f945bb55b235563587bfef191e02a95e4d46584e677 23 9 0x50c363efb04ff87b8854544b4d0512c627b6d2623561e39ec2333a94ae6bd7552fe5fc1fa1cebf7a2b4b83376eaa9af640d5c9d22b3d8c4c0ef16cd3f8195d0e1c63c8f8ed4eaeae05604caab5de39fb57533384c08b7ad951333451465763699a89be2fc2733144222f68e8c1933abb32b5673a, L 0x4ffad65b8aa81a812ff334c8f2dae634e2727c5fb3f31efc7ba771cf2823815afcf32113453450b65b7160d3399484a358e6002e9de81e80f96f 0x151cd9 17 0xee21ff55f87ce9f1d62d2d54be9df30e4fe6129a80d52bdbdb858e1a41f29a4a8e06e0e23e5938c4698b896840a227a7e7954b8d2c4e62342b61bfa784daeb1262f5cfa0b56fc80cfafbbf9a6ceb98e6e1a8c15f27a56403dd61990625080d1240d9f0236e0da269f96ee692d72a8a525bb1209, L 0x1b2a656c9bfdcb5cc46890007b065da75140254f2bca60cdae1b9178eadb5db440583dd16cf18601dda11b561a26fbd50b1d721aae28f1ace7 0xc5720aad 16 0xca8ff5c3e9885463f1940762bbece51c48426950c2a427f6333eda0dcd93678f0f62f78a6dd0424a8f7b7e6201b65e32029510f3c3c83d1d7371bd48291be97309c3be2fdde7385aed6bf172d28bd669021106a4f1796cea826d74792e278224e0ad99cadd99cee1114e9cd05fd13341cf]
private def bl_80_1 : List Link := [L 0x21381207d5820ff70b038bd04487636d1d568ecf8dbb57fa21d299f932c8df0211d578d42e0525c859510d959428ebf68ea9c8d0d22d6f 0xcca43825a9 25 0x4bb4150cfd583d3551e06adbf1b9babb00484f83d60eafc166cf35f86c02e63118c11102045d4f7b6b76a0f89dfea33ee98ef40893bec6891f61dd188a8f527031e6bf96d4bf20bdac010990765b1f598698e46d80b6ec2f350db504500987f14132d89b2ee8baa1ecd4f6ba60, L 0x267a9e5e8e5547c73f6257bbb94704f449681d0d12772c51e14efd3f479b0e4fc234724ff8dd5807f51957811087cf250aa2aa433 0x92c671 26 2, L 0x31857cdebf2e1d160937b94ce8aab81cb48c8215cfd929bf14fcb79751708d710e2c3fa6c853259159650d84ea91bbcffde9fa 992816 40 0x1fd319d72a012e587f5229e01b81c68e59b57915ac28514660c34a012ebfc2612521d1b6741b10d871b40f4a98df0524becce338ac280fd076bb702d246f97a88f537f2082e45f5a0cbd66d38e08933fa7671154780bc1449a3ca518559c03bd2480d1367c8, L 0xbebef6d2a34f5419d163c211d7ddd50f6da40c86c49a93bb788189429afbd5c4188372060e09dccbbe078d0a2d52c3d3248 0x3baeea4 9 0x16a0a20fdfbab61b467778de6e43e1aa298ee1a13ec4de7d9b2248b44f9b24e85e6e48aa4ea1e3fff59805737db3c1efc56a690bab92508ba275e42f44d536bf118c8ced73f57a0e519a7141c43eabdf49b328fdb92e7fd21fab2484656c0f9aff76cb, L 0x1008248a3554c054dc97c1044b448897fa714737a558f2825f1500581d5ef944e16a46f6cdc79ae91790f8fcf854b177 0x2b236d05 17 0x7872254f6e818f35a06c66b889171018d4cad19a07f50c5df958f92060b23898f0041065baa27aaa12de0595307eefa44162302568d09d20f8deff5e5208166070131865804ce707c757c27930be0aefd46afe77393f2587726a8e0a5b0c85a, L 0x177e417b0358d1838d310589810f47bbe33da6cab907934414f1e9dd0af1fb31d6d1784c4fc7159ebca81bd5b3e7 0x15f52d19f5d3f3 8 0x2d3b5e5fca71cc239802cd22cfec0d4c718fa256dc391e71a9bc334bb8ca22df3bca0801de984600b23bf5fb875ad564ee70697aee4de65d768274a9bd44cbf786788a2adf7df805496c7a274b9fa0c059347234a664dc3c98d27f15]
private def bl_80_2 : List Link := [L 0x34c3ada89a9f5ab168214581fcda8b994f4e0bbe28ec933edc8c792e506505d6634238cc1459661af931a0 0xa69fbfea 13 7, L 0x117c9d1c784c3cad8096057ae7f84e288a2b54490f9eb61139870dd5014e0270020564af9a00b60994 366030 17 0x2e6d92cb673844e4d13c247cde87fba29f21aac0b5b274a705b41d427d98d15f6f89b04d862dd3a6787cb8cf425d329f967ce0747723c9093ae6f55c1f6fcdf881174f8433ed4515b79e90a31952789ae5c, L 0x1485579195efeaaee1404775f0ae86ceaf5851ac7c507706c5e097b3c14f48fdc36ee77e8dd57c53 0x912bf5edbf 10 4, L 0x26fdb3ba70172ea729763b6f7650da6adf1bda744a6975622de47f77e07fb9e89c7151d0f3a 0xa35d330 11 1, L 0x2861a906cdf308a54b318237c7a2355bd51c29bb2fffcb296fc7d8eb74c40679b1d2b90 0x5c2574ca0 17 0xb043ec8f194d80171d2bc6b805a1bae290971056a31b721fbd0c7447bbeeb4b977e07b58b49e2c7d33fddf83c5e3434306cc8f327e118b1016589f5be8ef266b5c89cd6743ddf, L 0x419af23d6a3e07c4cff6e648b2aa7e18bd87138bc3fed0ce13195ca89537c3599b0 2800 17 0x64c6099b4707ad2474685b7eade5a19450c7fe157021cfc2cfbcf2e5df9b7eda03b52ef2eefdb4f8f2eb924a3d1727df3ed92ae4f95c9430c99203380fe644044a426]
private def bl_80_3 : List Link := [L 0x11b8522c18a9fbde6b4a5133a1b1522156f39a000d4b090b492fd744225a460f5d 0x178551f3 25 0x46572ec1cd39033ecf303b81ccd6508c090c4b2a197bcabe1449321f6077d14550b8421389880091da50316e25ef7d7e40b1aaac234920ce74d20d0e0bf7530768, L 0x45c2807e4063a7176e83ccac0c36f96554fb7a7f5d4172aaa54b063a021a99 0xfb743ab0a1 9 0x1285b1bf1c88ea0da26203fbe37c41a8b1e914486037d1e36bcca165f0ef3e6f5a19874f954fb1f7a9303f4476aa1656e16b7089907ad1a6ddce52901a, L 0x4c10cdca8e234c7d00db3b8412360f6be671433584f0c34b41b79f023 0x86092f397f 9 0x1a0cde5d9d5991128cdc1ef48f78804122fe7b2cb83f2d16630118ded69b7e274c6d8949ce4c005ae331276b5cc570caf88f7296845445263, L 0x293ea903cf1d5cb526088b72b969ec2227a70754a713d6b0fb93 0x3848d8a31 16 0x8163153d193bb8bd1f2da399e62acb09518d24fdddda94533ea4c4e9e7233254ae09a6b2324306efd7d02bf432440b017db741a, L 0x2d238eb3693b4e8c99396668e5dc2d2548de308c7b33fb41 0x795824b33 9 0x3b5844efb3f14c208eeaad6564722c0a8acd15ca179d4c4de56499b9684aa3769a3f09a556b583830ca7d7a149f246, L 0x15f0fd1e7b958496224c03e7e00c94bda4ee4b7c4c88 0xdd6c98 8 0x524ac892c32fce1b791aa1eff0bee75e7514a30fbc113603bdd1b8cb5e83a7cf0d5ed5193f17b9a79ec6b4, L 0x1a08783e8f7f5b7c68fa5e116b4a2be1ed631866 0xa2da88dba28 24 0x67838458265d5abdceec0a351d1675405cc296ad9b8f42801e9eb9c92dfb4fe94b7f3afaf0d19ff5, L 0x1f6f56393b1fc55fab28ba8a99edc2e460d 0x184bb94b5477 9 0x5f4e8b1631ae169c969b7b5f79200a9142d6eb8afebeba28c5125388d610660e61773]
private def bl_80_4 : List Link := [L 0x17e8561a955726e6271a582ec0844b 0x1013e439687b 9 0x2ae5d4feee5cff45b925517d15247a2b24ff4001755b94a7403cccfd28, L 0x553ca35deaaf14bfc867bc3e 0x3dbeeff46504 17 0x8c54173509c69878026960a4744eccb9b1ff411460f3d77, L 0xb6cbb98bbf4148d007 1291 10 4, L 0x52febbb8a8404c973 0xa863da8305 34 2, L 0x46f23dff125b 0x1b67ed3c5 10 3, L 0x4826e517 0x13bc681 10 4]
private def bl_81_0 : List Link := [L 0x8b0396655420577c8f601583395ceb490bed44b7dc9436aa12822b4963907c8a51 55447 27 2, L 0xeb002f0fd95729a8c1d925bbd09c629f99da635759b1453a2e8907955e6b58dc 0xe0584218f1e 8 0x11fdde2c9c5a70b025c87ff0a0c4bcd96de226adae81d9b296a1e95bf699fdc0fd2ceb0c22c342ba2a3ae32f00af7c28b5e78315342b532d285f9235e7908a423, L 0x27cc4b0b0dbc37e27c380269df9bd9789c79c9b4f2721d4610ec76588c6 0xed8006 17 0x70a9a8ea077b7c9242ee38fa2e80386f89f2dcc0a1157da88c8ad89eb693c638a72c2febe334b90dc6c2b164342f98d95ce77d19da2a467ee93f5, L 0x35144f7f592cb1201211082dcde88d99b1febfd6d1e1842b596e90c6 0x31283dc68 8 0x28f1af72a3f8f402a3bee0e37103ed61def59e363b3f423b79abd3275478083ef7e17a45c0ab9345b90c89ad519007faedb665709efa038b, L 0x8db0b613ce5bb303d163069a55c9a758c800bf514213b3dabb79 28327 18 3, L 0xd0684d2d5210da80833b27b3de8162813ffcbbc0644b3214d3 120159 18 2, L 0x3d1206043e2a3342a3e05c51017cbfedcf3d8123d7773159 0x11816ea81 25 0xd85c4e5a52d093eeeaecf9be241f3036870a468020551c9a02c705ab5966171666e03bc03dd1c0869b9ff1c964a3010, L 0x5d31e6583035502406f7588f3c53c70541765fd42e24 0x24f142 13 2]
private def bl_81_1 : List Link := [L 0x18d9efd2aa91c3fad00f8e3dfc67ddf60e57cd9227 0xc67c27 8 0x9c03635dc916505aec24641aede5b291a61adb62447dff5626456689231c41cd11a1c981f4f1c3f2a9, L 0x16a33e9dee5e0ee3508b84fe950c59e40f174c9 282191 24 0xb72f690827f962091de11991e744ce06b1399338c4d8717ced58767556b773d3753b3dfe2572, L 0x264cd3b1db083eefb1fd2b72e9093b46fe80 0x2326b24 41 0x29b04f1c2876d77d43b89b6d1fb77b1d1b0172233bed4788caa5eda0222faf3476c8c0da, L 0x2116f2b2552e985a74d3fcd5714c4c4b3 0x8b4ac7dd 32 0x105b5f00c76b47c7653ee18ffb2585ddb0af906e127911bf9ba5667a326315a41d, L 0x1caa4dad5c7b5261e6cc0cf61e27 95587 58 9, L 0xabb17f42aa2f93a6e3cf1ed31a3 0x17cfb8706f 9 0xedf63703d73b7c8d3ea9f330da9faa32167cde943c1c4c6329e52, L 0x1a7af8afb46792f8ca15685 0xea21cc057 42 2, L 0x3528905fb0e537745 0xbdc4479 19 2]
private def bl_81_2 : List Link := [L 0x2859c0344af1105 63511 18 4, L 0x246fed6d64220 250 12 13, L 0x1b44696125c4 0x4ed22e132 28 2, L 0x13ea9762 328036 10 1]
private def bl_82_0 : List Link := [L 0xe8ba80e9b7bc2636fc3f3a95520fa3e54f7505cc108041185ac3a087c751b96d3b9b121d3c9f0866e91f09e 2 25 0x1a16343d5645ce1cce91926e0ee45d6bfca22159f170dd3d97938de981495efef8389377fbf355dec033a2f9e20c2a28a6d844da4bbe5a87a7ddc17fee4e50863388115b2a937a4b8531a5b033cb6fd33744fce4bd68c1, L 0xaff52ba42b61b6653c67651af85cb31ad781087be6712e28d86471c355bb456993b7d0bfbe847f45c5e3d7f 0x1c6ca37 24 0x19ef20af828758ce020340e52d88463e777274d9e80ac09e791175a94c633a629de0e2726a1ef49910a83f3331eb4eadb8c0bdd963340635d8158a9c516a508cc62ce0ecdd64a1d330e1b20c6e5fb02bdd61bcff81c53a, L 0x50665c7889de8bf3c1c5c5b7aadd032af872fb23b8f1e75cc6496174a7228d1f13a9b32d9b9b7c0d9136 0x62e28c 16 0x124c04d03f1d79272e3694a6f87643866adf18dc0db4e38ea32f48631c46148089832793df08a4942de6252c76bdd96cc2b10c4b552b198f347c9af770803bcf4f42915fb602940b080a149c58f5ce319ebaf658, L 0x32e8812a2106fa70d5fa4d359ae70b96e586e08ed9f0d71e01e5ae495d856f30a5859faa29fe8c620 0x2094be32c 9 0x17e725ab04e249571ee0de9b4468e14769d6ba1adb893adf9edeb92cf009707354afb0cff9db338b2ff2971daafa85a74916019aaa47dd637d0249992dc790767558e93284eff99bff4edadf61be7928bb, L 0x51fc5dd90c801cf30f20dce2bb31bc532889776bfbf37b8f844aecc8967ea32ee9d351376294b 0x1023387684a785 17 0x12382635c268c19699d4104ce95c34f50d4f84e6294b4321e018a4309fe26a9f0db07b1db30eb93146885aae1406c9de287e4c5967d401bee2585b898d37de4726225d808d2a8a42118dd0c948, L 0x1788feeb87fce54e487a0ad970e81f8750e480b863e3f81435ad03e15b4b4af2e356256 4422 17 0x166e8395cfc1698df521cfbdb71a2fad40f29a0e0d6903ad76fe1e46a36b07aec6b06a85c9a0f9200d9d78c38c6a0bdcc89494b8123927ac203d3467c50f0537202ec80e945ae]
private def bl_82_1 : List Link := [L 0x386a292fe31a9a02fac25a18c3ce515b3b20f6c0baa529717dee6793aab595c56a3d7 167 8 0xe689c1a301d2f7be4f5d3744512f5d9967d6d949a3decc6f16fd68c502e02ed0f7598f1134d6dc24ef996372843ac36f1bacea6fadbe8e50b27ab28ff4f88d51bda397edf, L 0xc6af11c98e41df5d215ead62b2d6c7d3e6e890c1f0e7d56bc2c8b0875169279f8431 0x88b8c9 25 0x20267539a8ff00b6e51ada71a9a83468a1db9b897d58a3324f683fb38a60775fb3421bd187e4b2340aa1204bbe439a3477d673f59b19bd4174902e27147fcda96f1d0536, L 0x3b717603f5b19c0ad486f961a22e98b25799b43fc28c8968a19188b7d1601f2f3 0x339217d 9 0x29abca21b79461b7c0585b2bb5c33566c060446d4f2c6e44bbc032fa3e6b753d44b428d6e6340b5e87f9d4380a619147bf645dc781bd6b472fb565a8e4d3d45ca6, L 0xa4a2df9900b7ac2d17ab73cf31e2657e6e492fca50bca9c626de0c13c9d7be 0x79cd30 8 0x124f206a07cfd77dd2ef4f2fc125f49b2ff81a5b4ac5f96ba17d29ac5e9c7c5bb469f37a956053bc9ec6b1e8d011bc385b8f2c72d2daac4a27a07b1f8fa, L 0x4e23633fae857dea465a4c25b2e23dd1b6287bea67891904c99b5b98c9e 0x19086c 9 0x2701dba846f0d3edc5f21909c4e98686abf2e9cad277d85f2777d8813b15b0db01858a228fbbf97d2916f86ee242836f1599240117a5a37aa1d6cb, L 0x2775647beacb2eb0b035d07693c9ca0ba7b34eaad8d4d8ffb498ca2a 0x4be4f4 9 0x43b0f07e2cf0039f4d1a5dd7b10368ad1a04c816ed0ce8d1f9be039bbf88d00a061aabb44ae14b1d423e86cebd9c65b7b46cca89849ed186, L 0x575da8827de700cad5ca1030ef28fbc5ca8de4542041a700f2f9a2 0x1b771e0124 9 0x636db670f9c3dfb45baafd6b0cbc09be701a64bd1a0d988b409055fb1992fae87e594f78cb5df66bd3d6ee2898ac7c8c0fa5e1d4c3d, L 0xc96d13c198bae0438465d5d2194976641a86554d83db3216f 0x374e75 25 0x29a2447a818c910c7c013b074eb1b78cfab116acbf3f0ff5108808ef86720c174bbabc6ba6745b5bd5d50e99962f45c0cd]
private def bl_82_2 : List Link := [L 0xd04ecba4126153114f28cda672e0f63d2b77111369349b 0x1a2d6f021f5 17 0x7ea3e81098164cd2c8832565ec20a22c46573810b72d0227e678109e6222e9319956c8c18ddd36cbb283639edbca, L 0x2edb01962aae2a6bc8512edf3ec99004b918564c 284636 40 0x118a2ab55b2d5f813704b94c2a8a793b9bdbde56ab56e536d82ec6a473ef5f2d39096267f4cae68548, L 0xb2b9832b6e69e0f5ae2c9d1f3cac3ae755c3896 0x1464bf2 9 0x235c198123ad08eefa59d080820db2d035bf231aeca8b5a34b0d4b9ed7673b05de0a93da862fff, L 0xbed8229d36d985fac2dc77ce1bf4a8bab5f1 0x3201fd 32 0x2459389c9b60bdb24887c6baeeea9726ca04900a09d5e611be3d7b473727d82156cc4403, L 0x6fdba00485b90a68ae2c5c09f1970ddb7 0x148a21 8 0x4d9f58ffc7c6164d56018d9879b5880ef90279cccbe18f0a02d0b401738ae173b6, L 0x4005e3dd85095e8971cc3a446640fb2 0xf04810 8 0x4359648e3e71c64bc3544b7e95b20fac2024110ee8cfbe07c4ca7222028e4, L 0x66034ab7c9225993aa6c4c6c9f3 0x28d287 16 0x86e619e1ef9a861a035026b63c552302c73c0d45dd859d84904417b, L 0xb830394a311460e3314641e2c 0x238ac34 11 1]
private def bl_82_3 : List Link := [L 0x25b5c819efa42ddeb51677 20989 10 2, L 0x123128148c14010c58319 0x85d2adfd 11 3, L 0xe18f118ea6653a9a 147352 16 0x595575ada812dba1c9e4ee8c2ba0a87f, L 0x425be1310d6d2e 16212 10 1, L 0x223882b932fdb 0x2845c71 10 3, L 0x14f479d1ac 0xe83cc8 9 0x3b1e4b1e4aa9224641]
private def bl_83_0 : List Link := [L 0x20bf12ac95859854b047771208198fbb25c0c0cc18ddd8280bc00352779d4c26bf448321d63bc9e00ab11b7059d421b723349d86f1bc33b1 798997 8 0x10bfd69742081bf191aad5ed5c65e46b604bcd9157c773c848beda1cc703b289e48aa728e3e15addf6501700e441802e497ef7fba5b788af8b9cea2d6928a5ec37458c7a1297de5cf1d118ca2a0f325c840fe2bcda5d0ece753eda63bd9d0b8b96d4007231fff3cdea7ec2618aa1f2a68, L 0x868b745773d5debb341a8e7eff72d80679bb56574b9d97510c3a109c2f77cc9df492898e4268189db602be0e654a181d741532a7c5099 6823 9 0x195d52c2c200d16e856ede144e3e5002b8d1ce9d2b2d80120fc4dc005cfeaeebf4d5c6d75523bb28cbc7bf3f214a34bce848c7773ef947ccdbf7e258cf3b3eaeed314313c738569a72fe1d5ddeecc264045a8041982dcf60cd76c046df993385a738a1b27ba338811b9c55559fc, L 0xf5b3d909d81d5c97c694d9ee83b0f448e1df308474de36744019763ffe7d4db4d2f66ae5fc58f8cb01f5c2ddff3856bdd3b9b7c1559d 604043 32 0xc9950c6d7f8a5daccf322cd3284a5277ba74cef778b5cbdf4c7bcb1dd55a32edf4b385b4572f0e4b141f7ebc222c90f39031aee067e05b8629a41262893ba289e4fb08088d760c7a505e1ed1287d0657c04db97e3457899f7b51e155b2a171a4b88db75de76935a70134e9c0, L 0x325a0fa9455f40fb04048fc180be68ee922c203c6add93a857872c710105b4fd3d4de64abd9ad49f743083c58d671de4811a26b0d2 0x724741a32 8 0x154a6279e3de438547438829e7b89817a0ec2fdcae0bb4a0e3bb8b9f2f74ab558e7af3801c4443991f2e6b3d2200f768e5bb7ae83e2625f6d24fd6414957bbaf403c2b6f6fb018b8169f73faebe8a2f1a42eced5f3673faf9ed5843d126d1e1d9e69034abff5d3d75ab1, L 0x14a2516fdba8403a27efd6523cee7542698d3e0c63d5fc7736c48f659612c3f25e695addab80130f6ab11ca356893d57382c03 24733 9 0x2165db64f222d16cda39b33b56fc0f72795353b62e627523921d65e832856a7d117f84e27753cfb4849db2d9046dd8b21e28552fcc53738c6d2c3e131d47dbfe47d974f37b05817461f6f7c9165f0a09eaa8694118722d41a1d91786ff2b2ad91318541ca88, L 0x4569b5416fb5fc65775777b59f373449fdff769bb15e0689180a1d9497f2db9a4b31572c0988a3cf64b25988497b49415a4 0x12e53fc 32 0x55a5349f84f149a9f28db6bf7af803558ef92a0b7aa173f19366465909621ede890c58daf6d2e9b1d8a05ffba543112933e382ede7288ba83611e13e21d1ef630e251b9ad8321d65fb2d43bc016932fdcd4797f20aec33e2cd67a2f441ff32f204cb5f9]
private def bl_83_1 : List Link := [L 0x437c19d8016d8a18f1c60d03d2b79c243754a66bac0c6099dcfba8af74988b59ccc029ad23c91a9fc15366007b98f97f2 4 8 0x4c68a15fb2b62d5b41580f010a32ad76c061e98ea17518e845a1e83776565e9d2bf10908b9f95fd7580f6c665fb976050f0febd2d41978a75b1b0ad7bc8d3d15b5589423ddc8c429254adc5f8dd9473851063ed5e709bd60d55f3e68e5f0d0f43, L 0x2ace5bc455be3efdb028fc51f66672681df0a0fb7743d33c5a595fe77e2bf2659752b3a5b99527795c553db333ca0dd56 2 8 0x163062859fa85c74d4e214dffa97930018fcd1988b1db021a375e4a83d68a8172faed0b52e615d0c70709e1bc9b44567e304ffd47aab85f177f5cf06db1ebbbde080d8f9d8e68e589f60aae11c09a6b18fe79027ffdc60a6ea32ad1ecb2996be6, L 0x1f163b7a46d27ee66217c65bbff103eed41cb101ec88dbbb3c18a4bd356b1fb446ecfb466917b9c01bace36346f21d785 0x1a97991 11 2, L 0xb41d048f297b8635e271081b69ace276a06ffb8325322bcb86222fe97fd316121fb3ac25b834637523d3dcd8cd5a9 0x60337fbb91 11 4, L 0x176d3a861abb800a697ac46a940a8f2b4a613846efbec9d265254efb8a35522a3c165119f0a78c95fd2f4524d 0x97f1123d 32 0x1950bc8a5a65f7ee55f24545e88ebed8493fd7285879f4ff4b73086cfddd335f28e79c05a42d8043d44efa7546f8f4913b959ea8917c1f1963a7c6112dd3295dd5bb3b5b208cfede2bfd8e418bb0737f2b15d00004eda49a7, L 0x25e55222cabc9eca41428fee7dc964e7868b384556093617764792c08764ca5f5f1a3ea9023a75d60dcfc 1404 24 0x92e1d0f6be77ad024ee4db9c1b66d67e7255f85e72d81406508cddcb9e8d74dd8a5f675653b0f10736ab426908e38dc5713e7d8f3059cf8c0fe5337d7bc28ea23a15803ceab92f78ad5fc22e432ac5844054b424]
private def bl_83_2 : List Link := [L 0x137e4f584feec6531b83b3efa9ed218d9a441bd60b5c92d770f69bb2f2fa008f650ba81df5afc1b2db5a 209500 17 0x6b484cb0fbf13b516be5a0c0e92287fbeeffa9df7a43b0189ff753eff62cf8ce9b5e36115a75f2b4221b2a37112c632ccf3b865cba6f812166a90f87cf48ed111f842f5fe3c7d4a4812c8f6eca4293b16d3d30, L 0x4a64b3dd34b820ebce29f2fe95d81f6ce0522b850227dba4834592457c7c105e279f6b10aaffb02d8 0x843574326e 8 0x234d45942f6dbec60b47af5530c20534255d5c990cf590e0276c29833af791f446bf523c661c35eed7d75e8b4f564a5bb1a624ff1a46d7abb119a14cbad725cbc4fef95ccb0a537042b24460de36f537d1, L 0x1076647f5e15b10eec1b1dcfd4b891572372edcdb9cb447f683ef535b20c9a02449e7cdcc6fdd 0xe1d02ba9 9 0x1b70c85fab68edfcbf5f0cb40782fcdf0a83e89913770b1786de4b3f036abd3e522237afc1e82332de334b639096c20c02edafa711e67b9bb3664b73a7574f27cdeb1681ff7c9fb3c82687ca, L 0x5035f344990c2fa128f9a1a9154e55f4af2833de247187c812f8c8f9bcbe5ff4c5c8870b 94739 9 0x4c925823e0787dd13af73cacc0524209b66e0d86694900d9aa2f3218637b4502239041244eb95df339d3ee08af21f0c8c8c4d7645367dd0c0269e54b6ea0125fba42d838167fe9f, L 0x8e64a278ca8d242ef286d073194c87b795168b8fe4544064dfc4abcfd9624230d636ed 0x1704ee023 16 0x1ba7b66d10906de1fe5d3cdcdaf24725836fbaab8366e42c242d45e2a907e891150221745e769b33ce2f80fe1caa7aee55fdcfde00753435bf299042d438b8c7fa46da9fadbe, L 0xaac77688095462e36f9938767d278a3f59e757ed1d5d6c504a322bc09ab7e37f7d 0x8d37155ff 19 2, L 0x412904544175ad44b659a3acc36bc34073d9d957faac5e243bc0ad7dae9014 907426 12 2, L 0xb91277e269c83986f345b7cd02613236078ded6f52d8face12bf132faa2 227088 8 0x56ee4204920b7af5ba5b487534ec6fa8e2900d86803233c35d14a8386ae86521920f95b413e4fdea99bce0bf88ea3422bddeef3c9da8151ce314f1]
private def bl_83_3 : List Link := [L 0x2853f9eff83acd432464e77fa3c57970227844067cf2134990d9bcdd5 17 9 0x30a7a57c21162bfe792364d1bf391b5df4719d793205981cd101ec859ed8321bc91169cf6c4cc17a3cb0f4bcbde5ca3ae53c666662c842b5, L 0x1f0c203af540647303a18f5334a33b783b1a5e58bc21a4333aa2e32f1 0x65ad2b 8 0xe88a0b3fd9f06cbe6b4d7530d1591bcc92fab765b610085e2cd79e9217562d8a3d0104207cbe513d5e9d3ae90148c1f207d87f084a889875, L 0x14b897ec911dcac78b43afecf8b16cbc43b73a355e537ec6fbed3d 624477 8 0x1a86bba43539604378ce2466e4fbbec5ea2e3fbf7b0bf80497ac2a615a3f302042b59f38032054d27c32a82062ce65ef1ba043bdd38, L 0xfaa43addcf4cb57ad106c5681feeccbd1d61d52738627c61550 0x1e574cc 16 0xa87ce6e3d788a1173735ea407697d19e49e485dcef4f906e9829f334a4977f7d7e5cf35dde9d113435d7bfc7418bf48f48a82, L 0x8f8f7c8391e429910a1889c85e03cf256355f5af51befdf3 0x156ffe57eb27 24 0x108ad34f05cd83def3d409dd8f6721381e86e25ff282f2bb52c193fa711db6b69448584f5787d389143697c030ab9b6, L 0xbfe03127eb82c976e845615c00e77670472301c4d5 660553 11 2, L 0xfae3682d240932d3bd8e7ee7fb2017b00f17b186 0xfa7bc6a08 24 0x9e2bbc2b5c5adec3a0179dadc88e0bfc53bb138e08da60ee621347761448b94ecff3e5932c42740, L 0x214cecff9835f4f22fd0da18c5380947f10e 0x13655d0 24 0x35dbd17443fe358e228950ab8f017a35f777c1053ce345481d0f21b1a1415fb3e74d429]
private def bl_83_4 : List Link := [L 0x24b383aaef2cd39a5512e3d278a73acd0 0x945c9ce132fadc 24 0x38bb988b04a58e48a0997fc773981b4d81ec79da77906c5c4fe21d788605c35c, L 0x3aece4f52fb53e0253770706eb 0x127e87 9 0x578d5de9b55e20769dcdd149203c73da8bf3484a59ce302795d, L 0x2e87af79ab79780ce8cc1a9 0x89ab9233 8 0x39bc3e8afcfd89320c1a9c5fd4b9e00bcb6bfb3324989e, L 0x16826fb9a8faced200d3 237229 8 0x44f72ec198765883d97e756b39dcbaa58cda91, L 0x2b221c85184b0a038 436212 33 0x16cb01777a54f32ccd380b27607b51c195, L 0x4dac3af2f90d267 0x20f96b 18 4, L 0xcd17a527123b 1191 10 9, L 0x5ff8bcc38a7 0xf5d27 11 9]
private def bl_83_5 : List Link := [L 0x17fbd959d 5547 18 25, L 0x3634aec 1204 26 1]
private def bl_84_0 : List Link := [L 0x5214fa3f5bc97c75becad78ebf22a1c6566f6b9b1065bfecff74f44af686eb26897f6b75a67981b8858ce7696f152 0x1fe35d88 40 0x19a45b6a08fcfb304cbfca81b07d05acfa0022dc1ec78adaac4e1a70f1140ea7ef7fb722d9fa46b4aa36c9fefad5832cb0509246881f64b88187d03aa8dce97d5a41de60b008762474ecd68a187e19071c9da6a58162c8d8781535da74, L 0x2039ceac913861dafb5e543d533edf2bfac7d94635c85eddd3457813da603d201187d25f68a18310188de47f1a 0xfa0bea4 9 0xb7b746599495e08adbfb00ca3188c077a31a8203946fb5f11f5c92cfa99e1ceea0e2d9b337c57d0a2c3d811e6c167aae2ad5933704775e3586e685b95b372ad1d6fafe99fb056f95e6df7b0aa8701205946f511fcb01f7188e, L 0x765ed24f183864b755be56763578a1fe7efeab247249532cf460508f5cb6b45c36c95400e19ba1b186ae56 0x1dea5c 16 0x1595cdfbce55a457fbeff312fd8145101028af083146e12598128d96f866fd562db51a93560aafcfe82d5637c601541847dbe976913d06afdb2b465af3a7514d96cd05860cd29f9356e9f7de2b41b8f2470e3462832, L 0x1433fffa5b4014b0cad218ac4aba2389aac4272d3af6d8b71b47d0ff9e55195859d375a5b74ebfb5b981 0xb63a35d8a9 11 4, L 0x471570f8f9e194ffcb13ca205efbeb49bf862940f6328f9c6cb7cbfd6fd3840893742bf6403b5a 0x2e871a580 16 0xb05a1f331b5ba04a17fda10e1b75626ae85da4e05a01558bf6e89ab3e99a29a16c2835cc8109f5d20ae64f0108876f2bfd40b933fd48305fd1887d9e43c31e1b74b33888d5189030690ac1ccbc6f, L 0x1077062795c25073e3f0d3a26b3a8b16d439600f665e85267ec0fd02a90895a788659c58d76 4032 11 1]
private def bl_84_1 : List Link := [L 0xdb5dee7afa2c7623ba3ed98392a0ef9d833dd52551b0b5bffd6360ed0494e5b3daf01454 662 48 0x1f7729dfc59e7c0199fbaee789d0717036e995d693f4d8d41041acf8097908c61660275b2b1fc9020a0c4876c7e0bde00c565e2d05e0186f142d6d42dc2dcf4c18682dd4e4a743c47, L 0x1a4d5836c01971425c6742965828cf8c07969016bda88a0de238a5e97579e5c9b864ce12 423744 8 0x1215ce6cec5108553c6f5ec9656dd74aa7fb1036951b1d06435f7ec6add5a523f7b267cc6fac5474a50c2273e1ad3658dc0d5c7626eed449dc0e5d7dad91346160eeb2648740fbd, L 0x10a6c658f75bc9d2b69f6efeb8c927ce7eeca142541e1bfc06f382a9dcd5546c05fb0a 0x1430482d0 33 0x43b5c3920afa75caee3e81d516a03e018c482657c1e0d264d8511853c187ea2da33380ac5b9391d9a79afcaa8d8d8c92106aab32ec487716a2d13678bf5cb7c5814363f377, L 0x1639f2b352a044a24f38744902b900248887a1ccbf7c57d721e6249d93b6cc00b 0x1956ffb5 9 0x2c0adce4deea06f7a9cdd1f0e110ebde1516714455b19106e415229cdb0c79406c1a0c88c3278944f8c7cfd56325dbbd4b2b4e4d57071c9c76f62026a5ecb32489, L 0x1577cb1c74544ad2f5580dac7130ace6a2f7d673ebd3a6f3185a2f0ea257ab 130429 9 0x1e1358454f9f5d85f5eaf6c31e839ee61a07a57658986397f55061b3d0735a5c4e806abb61a658811325f8bb4d6af68bae8178743f331e0757096ddb9a2, L 0x1680c3f5300f8f77726f776758331c1c3338758b2b37385ed30ea50c2d14 0x1ff4dc 33 0xeb0f3ecc7359bfc6dea59644a8fa7cb7cc47817f7892c0ef885496a5eaf6fc714d81e5a13fc93d97bd4d08021f709d4d4bd01247ccadd1e19831a7, L 0x55e35b62d3acd2fcb701971acf6cda6ab68fe49cf74bc8f7c6b2b4f85 0x7820d45caebe1f59 8 0x12ef5bfb115725cc9a626ba82895a3f3f0c74aa84e0a2e69b6427b5eaa246e43efbec2317cf1508242c030f40a2faa0ff62e3aed725a4c53d, L 0x88dcef851708f0ef63a10af5f47c86e5fac82e1f1672c0a08 0x2ea02804 9 0xed0071b26df122f1d67047da621fcfbc097187d96207b13fe0fd11b1dbde18c9b6c895a668da29a06e324503779f00895]
private def bl_84_2 : List Link := [L 0x74a4f69e1205f78db7362ad946653dadfba09af9b9b20 1802 20 3, L 0x35ad867306e89bbdbd6c25870adb09572ad5cb18b504 0x448ac9b202 13 2, L 0x776c33d3bd7bd994b44475c4d2cd9e15480effc 0x1a4dc5ffad2 12 2, L 0x94da43eca41a9219d07a58fad1e68530a8 557362 13 3, L 0x1863d2b88a7df696060034f50023654 64282 13 2, L 0x22fd1d2b69f96274e3b909a3d45bca 0x13e9bc70 9 0x2b02d6af8dcde641303552e2c2aed3347b739feacda978989a63a8a0d2, L 0x17a72ed43dbd03cfc551797756 0x13b9546 9 0x1f28efee0ef741b4455d7d517c43c77b312040fae70c1fc8929e, L 0x8b37716da0966b56da6c263 0xe5941cae96c949 9 0x50b6c3787b4adc9304ac783e1a3e022b4df8cbaa33b73]
private def bl_84_3 : List Link := [L 0xcfb49ff35c85efbf 0x683a5ab 8 0x2b5396d660af3324e99c9b8d74aae0b8, L 0x392fd63b5969 521701 24 0x1afad77416f5f11c7943a8777, L 0x1d44ac9e925 81 26 2, L 0x34084f52cb 38857 10 9, L 0x3b386481 0xc5f7ea3 10 5]
private def bl_85_0 : List Link := [L 0xc0391b29aebf4e4e343f06990deeee6c8cb156a93bfacf6227cc5ceaa8a527c8b587e4 0x5eacb6adf48 8 0x96e3d598a8f67b0a2112c3db7bba829cef210653efd48ec314ddb68c6feb4baac7dbbcb04ca3dfaf4536dd02d93f79af04681550d8a128614005c3b079db536b5e803897ee10d, L 0x1fbde3eb2c2810c767a87e6a2561a0d0929e09e35ce97bd362c52d8e8377b901a 0x3fc90a0 17 0x4b8e823903f52e359e83ec05b4cb0a2258892eb5a8734faebffd4536627d1e4f39288260bb10d9adf905c781fec7f62493d5245b2dfbdc45304af8baf25e5b9571, L 0x882105780db6fc270f4e1ee731e7f528e892ad4de88a5f38054c0b88a58612 54 41 0x5a29323e9b58388e3e61887b9458f69540f943d6f02999ca67d7bd33f74ff56ed148a121357faf4ce2802f2fcf6d05a31335fb0bfdede0b3d727af4bc7f7, L 0x2082cf3db3eb13fcfdebfc200362c702106f3f386cb592b26cd515f067986e 807808 25 0x5cf7684307a492b4a8e76fb9a9dd2ed30777f784ec736a85120e3afd2d6d11fe0606b305998617a9e314b05488c5bb58c794d76f7586eaf62d1ee38972, L 0xcbc5d83e0fa1d4bebb8f6ec0bfb3b1828f1596ceff41ed9503c8517234e 0x5dc8ce 16 0x57b73b5d5d9361be29fd32a6fb943c7fa28078d043cce44cff24d5a356b208a36603a20e12ef179a02e1771fe62e98d705d9c56e2ee8efaf0c4c8, L 0x125f34c9a84b3cb7e550a04e47212170e2c44c4d97e73fafed55c35b2 0x3601c800 9 0x2e91373ae60495b56593a56f82e5f5ab3595712f9acbafafd48f8f686876d439e4d8bf7b505b0b00b35e0ebd7696e2793d49edb85feaa1d2, L 0x2bafe3da973c97831a7ebd53dcbe23a5b67a3491f31b57db11a3b 16739 24 0x1e1aa06b1c518c3ad086c1800c6321e1badc6f4ddb8f24d9995de81d2d085890981bf6d395c38283623174902f3294915ed066e95, L 0x8599416411a3124f3f69aed64eb28f149fc9aa7883aef83732 740 21 1]
private def bl_85_1 : List Link := [L 0x1564e5b571e5f478f43736d862dcb4af77d43cf73e63c4e8ae 12 33 0x5e522594f2b9ca13507711a43da59a4317a3ce5640a306f0e55b0c9d8d1bfc657a6a16cc532195479894e38197e0db0ff0, L 0x249f0c565380f403d2f9021e55b28bb4351aa92a5ce6a1fe0 0xee0db3c 9 0x9d0105e26851e183c1901162aafa2c359c0a944f5f92fa11f6a70a42b7e6df26add87298b7b30f6cc902d6cf8303f9607, L 0x20fbdadcaee96dbbef48cbb47d774c69b7270bbd39a60c 0x13d22535aa 24 0x230b2ea04b5fefbf0e9f362a52808727b3a2cc1ff4d2badf81905356c34633d8f9e2a33d76158a1279a9b75bc35, L 0x8c6ffb223f37b828929c3cb21fe0590c61c4bce59 0x3672b1e7f3fbb 9 0x15ca32db365b5fc8f2d49eb814ed7d955ddeecaa880260cc6955d0d985a1ad5dd45865d1dde5b1f9f8, L 0x59d6d73451f5f1c7ea2e8a154e76701116 180800 16 0x2b7323b13af0987e8161151aced8f92335f6a2ae798d16006367a823afa9fbe4f285d, L 0xd0073ebbc79867a302979ef032ceabf6 0x295590be5c0 11 1, L 0x151cafcd70ad645ff06bded94662 0x643295e27f6c 48 0x2057ea1244cdee69671df3e59d2f9cfe15d11d6e666569496590c6e, L 0x466718f459fa02251a18ee 0x17b2e88 9 0x1c427a8b72f124c302525c0a2950d438c96fa361eef]
private def bl_85_2 : List Link := [L 0x3c34090a000d6ba0d46 0x56a5b7c4c 10 1, L 0x1881a6e367a4fa4 19308 10 1, L 0x30206984fe5cb 99937 27 4, L 0x270c038140d 0x66c813 18 4, L 0xf81a2ac 84 11 1, L 0x61192a3 443457 10 2]
private def bl_86_0 : List Link := [L 0x101dc04cf879584bc429335dafb5f835b1019dfa9713e55e3753222387240504bb0bcc0542c9 0x7d9af2ddde015 8 0x199f20c167bdbd665a7e58989fe623bd4c2ecabf46f4a243d641f02bbb8d29ba79b872f5d0a9cddfdb8d29a7e428cfe6cc480a0b80169d53ff3940d88414fdaaa5a4c17f97ee1cb5bd2a30, L 0x3cdcc408c68282a5245ad5fe5299bd93260a82d850895900a1179190ddaf4d6fb7939 0x31790e9 9 0x2120d4fb3069fd3b67ec717854a9097ecb96796bf9a309dcf44a5efaa49634d20b01b51bae8ae10aa4d82b796d1da75acfbc60f0626ae109e1607892d418513aeb290da3e, L 0xa206c3ac854b5659feac8995468e1c2dd4dd39572e339c2dfaa16d7553fc62838 0xe452ed95cda9c 9 0x311a58638ebc20f347362f09ce0795d38611dfbc1725442f5432964d3fc5c4934b7b7eeac093455af9b3abae6b593d545b49512c9c02554dc03a89a8857a9711386, L 0xda0ec14b0222959e74c45c9e6de7fb9d46521a5f295b993c34f91262c5c 0x21cc04b8 8 0x2b39d324cff58160d0b2db13a15b0cffe0141fa3c8f6ec8c26c360af46afcc6dacac730cbe0175feb2643470512555783462ac2b3d41b3cad83d40, L 0x2601ef8ef3767982092d448bb1436b0f05b17444b92c23fd9818c221 607 16 0x1e1d917d45f3679e37867726549e83aa33545051d9c40279064b5f40871256e674ad909df4be0355280fbf52e9b6def2d73b3c92caffb3, L 0x14e241069ba1a81447e1220e910e2496829c4f50a63c1a26afa4d04 4346 12 2, L 0x400e6f63801d0ba58e2a862861bc4a04d1b1cd9bfc681006954a7 218547 8 0x6c2ddc8b8727f9794ed7d087e9d95fa6c025b9e8a49fb08da8d26cac92b7871f1c7a6cd8b8beb6e50dda0a4949270f0c5e9f4fade, L 0x53691144131e059a966f445eeb58a7adf07b94ef68d0792f42 0x354d00 16 0x1653c436acce88a9b96a1b8779331bb56d5597304863d912d566440cb46e300a0a7452ae298012570b2524c1fcfe579324545]
private def bl_86_1 : List Link := [L 0x6c89e7dead2bc1dbb537df302098fd94b056b3ed7d43fa66 0x9d48444 8 0x12708496ba467e5e280bbc0f866d4dc0d0b97f7fc078257ae84db302e8949d0a2c54b481a18b8bf03e72b14e2b587a10, L 0x1f5b5446ed2760cdc09e2e138094b27bd9bad19a49b60 0xb22dceba 13 5, L 0x218dad63baeb0777afd6a0d7ac065362864ac5143 0x5f77d5 9 0x28cd1229bc715384408eab389d2de58eade47464b733aeecadbb2efb18fe1bd245bb2a98e8daff9ee, L 0x22d3216206e14a281d64196f7c6845875172c8 0x2142d99a 12 3, L 0x8e81938495d5ca5feafbefca5f8399be22 0x8d95e4d247bc 32 0x1cc39dc1187189f99af3410c3ac128b16d7f925da2c8715bcaadb64b0d06cbadad1a, L 0x70f045e485028b5808142e889e06 316 11 1, L 0x11bfb1fe2470862a335e59beb973 0x3581ad5e7 9 0x3b9bd62d928ebbb910989b510cd9c0e09dad64b721b0dcf546c7c0, L 0x9d7efad4231999a2ad225f7 8301 35 4]
private def bl_86_2 : List Link := [L 0x126a7311ef6bcdaf06d3d5 0x161b5180f33 8 0x536e7f62f722c8aaee942bc9f55940b61acfa069ad, L 0x12c717a5289e55989 0x1ca85e9d 32 0x1f1971ac8c7ead09c6fb73ba39047568, L 0x27c1c426e6bbd 0xb55d483c1 32 0x3db274b9fc96fda7cb331d030, L 0x136ba5878 3874 20 3, L 0x533b13b 0x13a19f 19 2]
private def bl_87_0 : List Link := [L 0x40dbcfbe85c5a914b4a424b013b01d6c14287b41bf2637380872c4c018c3c3241763fecd13cc9a4e552fcdf2be0bba 0x1a5b26f0 24 0xd11c3706f14f6794cac40ff8af41f611faed503f5fd320d45c110eec500c6d1de2ecaafc9e24585e4611cf9265dff551efb2e3cc43994d9a87c4bc7912c011f07eeab4d2574a02f5fac99d9bae52f846a8b412301774c0addc4adbd09a, L 0xe0e37d815be5fd1a829ac16d137976a5b50ff830bb3138fadcd64743422d6d3285eab2a6f5937e4327b14055d7 34779 48 0x3a4c9b9dd8ca5511216af18d5c2b2b0c8b944038d03aa77a050fc7fd4cc79cb39da236df3e75446b00bb1d1ce2b57b23b40225a25c970bee6f108063fadbd16a02e7061b608737b7c9fbacb77683240955d182632f77ea81cf, L 0x1af8b2ce4fc3f68c13c436e99fb98bed54b4ac10aada3f63dbcf274fd12e103534ba1c856d589a919fafa4d6 0xb78304 20 1, L 0x153c9f282330b236d1c6f05ce5db10a290a36b1fbc959e61a475bf2688fe4bc8b6f356eb19b6b7e57e9592 281676 17 0x64cdf4008970d699d19563edd615aeb7c35c74282717ef6064c901e46fc7ff276ad321d36cf9ab0fb3697ed8f1813f3d680c1abc9b87c2cdfd84bbd17c1c46e7d2ad20dc4b7a62780d0d9c8542df5970173192e265, L 0x41616f54300815047f15e4178cf5d2ca79e9f5482b302e7638e72c00f9a0bea03d4950e14382810382e 0x2ed4c0 8 0xe8a2657d40f221e9b622f26913dca16207d903b52d70975f5a05bc0e78581517984d3b0d3e629fc391851a69ce46fa1ce72240e4b9de10d28732e417316a0ba5b28ff65b05891f07e0444cf5d85a125a1180b, L 0x1c98bcaa06586333dea272854aa47776578e511d2188af500617ee6d84f68cdf897bea8adc0a4a8f0 0x306bcb2f4 17 0x1812e0c3b1009c68158b05bebef28c972db77dd77710df5e8f0cd75c4adec2c524092572f37bb4d28d9f7f220cf9d149ca0d8e721a09b8c8426301d39e9281e06d5bc62859182b6d7695a968e76dfdef]
private def bl_87_1 : List Link := [L 0xf09b8f17d3a619b8447c63a48c4bbda0ed491006c290755e62a89b7ea84dd5ffeb4cc7a1d2a6 0xb860462 8 0x1d9802354f64e15e353f17b203dcec0db85e0492a7c2a860f9d31f58a38bf20b105cc2358b786b1e57ad2739e4ef1225130f7728e7ae19b72e5683f4f41ad3070c26c4cffc23796546986bf4, L 0x48392a2b212e52c5e3aa46e60206a2df8adaaacc4be6d523b77c058c9903805589eb4d826 0xf845c0df1064 20 1, L 0x4645dadf44c944d472eb7e8b206714d04738d156b987dd678b292cc7ca4f243173c 0xa3764cdf6 24 0x52ad41eb29b716b8ab0b9b0daeaa96924d4c6f347a764e6f414ad1b3520eaf26136ed898575f70f09f3c988e43d548dbad3e03c7e63dbe298783b78b4cf60dc07f01a, L 0x16451edc642472a6b3ca27ffc772b28ce02c2f40e4266a2c1e8c41f2fa04d62 2500 16 0x67e2d58b54eba73acbd2ebaec46546f801ba29001236cc7cdea930fbad34c184e7811f1d60ffff154fb7c9e5f6ed23318b5e31a96fec5cca5cfe15e472f9, L 0x7d44e3a3c3bfdfb7e9399d7fd698f3cc0f8627aefaef2164bb72c45d480aa 0x4fe90e 8 0xe3c9cae94923aefd9eefc607d6374f88a2241537f2f69194725c76588c6f125e7de7227c3100d1469fe3207f2f26d13f7326567100516f48a40cf95b3, L 0x344281f2eeda4ef6a43119954cb4e1c9d8725430ddec20112c6439651c 0x26aa00dd4 24 0x2d055c649feb7d9e4b23fff49c2c222d80109782e5ac36f5978c72dec7eb231d5b85981a95e9929a38b55004ff9a588182bda1dd857a0b8a9988, L 0x7e5786bf89ca9aba7c8eb695e58fdfee5f928d5790944a71788b80 8 16 0xdcf6cbbffe0ff80150a5e9be0abc5dd4ed884b9c872ce981ea73d1d9052d75dcc1c9e6abef9a09144211756eb1eccfdecca089c43c5, L 0xf01f16526e06bb677461ef8c274d628912ee58bf3aff2fa854bc2 0x8235a404126c4 16 0x10da283443d1a7bbd45bb95815873562490b58cbb55e64a621263d6d74c9e14b33d712313a4fd600f576a7e49298d44362d70082a59]
private def bl_87_2 : List Link := [L 0x8dcfa437e26bfff8fbe72f04d54ae5ac4f7efb00ecc164 0x42ec984 25 0x22a7e1a07e250d04a658047aaad70a8bae09d6036b621588183ac94cf66c7ffb3937d33db30ebff614ada3c9a06c57, L 0x483825da455802c051684a9478f83d37e69603b1311d 2169 11 2, L 0x2cab253913d98afa18576bfb39bbe98f053b0677f3b 165307 9 0x6288ae3137e835e4adbb32d1c5f34dae5d6896dacae24bfa2a4b43410eba87315d32a1ac381dc20d1425, L 0x212fb9447e0fa461aa73335b70e9244494f2204d 197617 10 4, L 0x85362d92f8e908f281166d768c4f8909965515 10881 18 2, L 0x2b0042618b1fbccdaabc660b691fd13726b22 8388 21 1, L 0x44d0129e355925dfb186953075933146e8a 0x132c9197150 17 0x6bd3cd44af61d5da0ee002bb35799369fdafc0e9a6c106f3891061cd5e4da247652e6, L 0x68c5a7d33f8ed5ee5606f359e49452 0x3c06d2546 17 0x73bf22de2e1654fb96909f1217ae97924b767f7b0f7b96ad67badd6e5ff]
private def bl_87_3 : List Link := [L 0x1d43007b60e7dbf77c41188c0b 0x6e645a2506854351 18 7, L 0x11f13175bb44cecce4 0xc4292c74 8 0x43b3571b71e47b56a901962782f1aa00243, L 0x634e2157f09bef 0xe2277c5fff 8 0x4cb9f96e747fefa13c03a658eee, L 0x6689e7d5f 0x6258a6ab 17 0x10acbdc653f7c8daf]
private def bl_88_0 : List Link := [L 0x101bfb46bc395145fda90ccf3ac266a2770500fb3820abdf14f36132dff4a55303928ea06 872912 33 0xef91efcf2a557004fa59ec229a939603ff5ef55bdc4c36d8ae73c01ab0064f7b18c2b0d780af3a6d4a6540b8cb237bf2b045751ee934eb371b0905f127a8e2d8dad236509d0a035, L 0x2011c35b7b889fb4a84b084d6dfc82693382e32364c694c3e7dfe7f11b6ee8af4d6fba 77622 9 0x341435efc20d3857d1677b9e2de5b5bda71c620e4bd09079231438c7fde7de679cc50a6e43c0668a16e8804f7ecc6a9bbab563debc8904e18de40959c2c02dbfbece911c54d, L 0x847d81bff8f8296d60538cd372bc0c9de3a9964ad3592b7b2994a4620a58e99ce03 0x47905f 17 0x1de536efcec31ae72423ca914231f7f0050094f63622ba8191224906129eda4f0c518fdd6492685b57b4943e3a6d8745bfef07ff6e253dbcbce6e0d06402672566846fc, L 0x69f0373302243cb748a60beb92789d1f974a1c8d43aca4a6d813318df54c5e2a0 0x580c51bc 8 0x254cf62d01b2661230a02927fb4c62430a85c02e64e0f814cf6a9e7f3969b6acf552902ed7040a48de9143a2ddd8aa76b99c208bedba8eecdea7ac3c661b523a3, L 0xb3ba51789e6beba680b0318fc18f408bae5204de54f58388687d84eecef88 219884 8 0x1d5f4ffb48dc177a395a7f07241894bccc46d5a914ac47f605e1ae00b3920f67ce47238eb3fd8d754911324393629d5c16fef168bdbad82c48630c91f5, L 0x18075f5e46213fe5fe010f5d531095bd859f7f6d9d61211a0dc4535ce2d 0x4755fe9be7 8 0x9a4135e792907616ca7c868b4debd931e57a14b25ab1ef867cb58f37744497d14676077f839283ac09ef542df1efd4041256bc4943249a4d196ca, L 0xb4334f45c2d5e444f94aa4a7a04e5295067faf1cd25001b0109b95 6751 34 4, L 0x221bec963f4922b3df934d8e82f74518d7316ceabb0d7316158ee 0x1a96be 8 0x7f0f89049b802de200a301410cc6792819e03d810bde5a1117510806fc5b8738c0a7f724ac4a4f068c19915e64a410f7618d170]
private def bl_88_1 : List Link := [L 0xd447295fba14ba498d24cd706c8dbacc95692c2607ed4aade 3136 75 1, L 0xa4d774ba3fc6f68f5bebdf8e1002f9affcf3eb39888234c3 0x17a11500d3f1 26 9, L 0x76ca0b010a87c8811341130114c44155f74862d05c3 817057 10 2, L 0x773b4cd71ff8d615892f136e67c582202e42e094 0x15b8f0 8 0xd53ee816d9e17e1de44f183232e255124ae639cacb1d55fbc70d45ff93eccbe0fd5ed8c79675b333, L 0x21717be72b65c3a6d2d4f8885c8d58f14f0632 0xbfd0392f4b6 8 0xd3222b61de8afb6eb517f6bbe509e0029afed655441a8840b18c3ef752d5f27aed376fda26c, L 0x42a224d9625fc6093c95b7ecd4fdec95 0x5edd74d 17 0x71d34948ca50338b2c5bfb6cbdb964a1d0408c38b471fa54f8070492d8e5ee03, L 0x3886ccc38285f029914e623b9e73 68683 9 0x1a983754dae11f41cccab56092a20a7e194b8c5f39da6793fff8d4422b, L 0xdda02d7217812138a7e82013f8e 0x2269935c 32 0x28179e57becf2112e80aedaf32e780c48dd4bfedd8769be93c5637]
private def bl_88_2 : List Link := [L 0x229fab560b901e3915b47f8e 0x75e3b6 57 0x7f5afccde7ad6938bbc1fcc36e63258a9d8709037e0b5f, L 0x32608a210544596ae2ac3 26377 11 3, L 0xfae1819720d469e527 19201 10 11, L 0x5a7d708e7db66397b 0xe7a916aa5 34 2, L 0x2a9a9c3a26211 0x31c581 18 2, L 0x5cdbf993f9 0x7c826b 11 2, L 0x894beb1 48427 26 2]
private def bl_89_0 : List Link := [L 0xa05a590628eab8e31e2ebc3366950b3657daa5c8f2d2a1c207cf3e294816597da74201940edab01ac81fca4c 0x1c3e27a 13 2, L 0x5b9fca9a70af8e7cd1ecf84bfdce83d8264f1f56ba4cb0e58ce84c296ffbe9b13e26d15f3dc561f2d43b2 0xb541c1d0 17 0x7d1d03b77276aa930a97032630927b35b757edbcebdb4166f930aea64419edc925c59fa3794944923f1dce11459b307966557940f21bb81c7dc14fee041784824a144957f8d05550f315b6d76af2cb2eab3feefac, L 0x3779fc858cfa54a6d13fc1d67bcd7188f00f3aad0378c4c8e0a61b061e6848aa0a4699d4b7fb26431 0x6cb42c474b 9 0xc3b908786b1ccc23b5f0569952214fff265b5b0e53bad05fc6caebdde382f9050202971ff99ae025e3fc32ec2310ec6245bbc1ee8fba5d85c8f70e3766721cd572f4626902d006395a04a3083a3455720, L 0xcd2ca73cf67b209dd06915365b68d502daa57886b6e327e077edd4a5afd76650d3945bc1c78 0x134e0d8a 12 3, L 0xcb37b082d049bd605f3aa47c1135359c97faaca2338fe69d9168b1593018191920fdb6b2 0x1599824c 17 0x20ac3113af1976127595ae3564d36aa4837bfa7d5e22b5c3e9fdf5e7140578919e8d0b187b68be5229d0c32876551f4ba8456b77dceeb046aeef6b8c89b774e89eab3888ea7b5fc12, L 0xac214f52745c0d010a980c93eeb86612fc382028a5cfa07a4bee133c602c849092ba1 0xac8d09 25 0x119165e6fe06281db4245ff52b18d319a19d6ec995732141c7a930eebe9edeebc06a94aab4360e0cea4194dc4c077580a97eaa64321046d8618bc3846c41fa4381f39afee8]
private def bl_89_1 : List Link := [L 0xc72f027a9458a1e002d4c885ce149c9f014c5c42de8e151bd3955be7d1c6e764a4 0x7b7ebf5774 8 0x12754b0d77464614e36582e931cd7d1612fbb25978f312a6c6309a96fcd1975d8b270f165ed84fb587f9dc6cd58316034da4716692deda307df01a7299a3fae4c47b, L 0x132095adc66dd2389af73101310736597d246d6e6be0007f29fa25b2e1794f 743437 11 4, L 0x4bb46817178d41ea0efdb01092a69914367574686483970d67eaf3fbd3c 0x12ba68 9 0x57f7e505ad60e09d5117a66a8436785f433ed22e8731bb5fb77f1f75a0fb8ec11b229b71017d07367ba7405575896b996840f5684dce383b10d67, L 0xd9f214ff2efa0ad6612b084bbb8968833b434b1b8e05e248d003272a 0x3e95d788d0936 17 0x61d32c86d24380bb9a781b20e5472554942253974bed088d6172e0fb9fcffe1db8334babf7d8aee922e98a6a44760a97f4d8da11b01c4204, L 0x7f333b3ef5687b4a2da8dc71983ab20c5c38d06b7d2a037651 0x77d76f 16 0x826cb0b7ee5a99739ad64481b40b91f9de6b13047590a4136c84a57e369b49395d2c9aeacab6b2edea85e535810de118ccd, L 0x4a04e04f6e64863e28877d9aca0cc8a897ce3c144837581 13741 17 0x38113f507c6d97b20951c10b3d6b054f9ff3aeb02f95017eaf17206cb6a2df3afe3d037a44af27b2cbab835d971436, L 0x13a2303490fb2bd3797db78e0a68843a463685f6c38396 650882 8 0xe40c8d68252aaa199688cf5bf45a28b563c65764bd2b07fca4efdb2572732e5eae3d89e39e92e6268e69e9e1d2, L 0xa1335dc33d8edd276cc08f7fc8bf03ce4b05638c5ca 0x22ace68 9 0x1a14da885c7037fd60fb37a2f261b12573694951d7d5167c95c9bfc87052aaab94c4a66f76354a271ba43]
private def bl_89_2 : List Link := [L 0x67e389a5d81c80b84ab08b018ef0077b173e7906 0xfcdfc 8 0x771bfee4a219f2d24eb15d4917a41cc8d8fb619b241ac8438e83f5442936f25bf9f848c3c4f53d8, L 0x624946e2dbc03fb0d0db07f4eccfe1d5c3dfc 20 17 0x594c3fced7e7f516a60d357700f051ef52b225c50964b96977c8b67d4adbe470e56463e061, L 0x44a35e49e6d139e0c83028f249db664c73c9d 0x969517f87 9 0x748e9bf67f6f1672098ca7c94c8f4e3840f0a128ede5bb30fa6b2068d83556b0bb90d09c3, L 0x1dac1686ba34b65f13f2ec85a65381fe9 0x998bd5 9 0xbd8653ecca75968606fcf8cb209ae2fdf1eb40c18c3c755922b177820bf9f720, L 0x1c877ffdbbdea3652395e8e6e673ff 0x11bbfb7 10 25, L 0x23680aeeb49458c1404a5941bf9 0x260e65215 8 0xadde8b0e8fbb89f32822b964275fb583506c8d66095a95a73b, L 0x1a18b79c7451ddd80f9460f 0x2f12dd8b5b1 26 2, L 0xfeb0c73e7c6a438a0 0x4e886fc 10 1]
private def bl_89_3 : List Link := [L 0x46a8c4c145e546 0x1ae96c 11 1, L 0x15fe8494d9c3 0x68a08d7 26 4, L 0x5accaff7 434617 11 2]
private def bl_90_0 : List Link := [L 0x1d618281d7612b03dbba67fe7f80c917baeaa0cced247a2f0a3fcec12bc2d66f31115454d41da64a555a8bc924630ab81e8449d2c90e424 0x22efa884 10 1, L 0x6322071689341018c2741c00c162eb43ca6cfdf33dfef71465e4390218ca929a11bc8d37febb040ea0214bff77f8192b11d9ee1f00a 28192 8 0x1807c615f50b8eaf4083ae5275e73f19d42902da49b61871d813039f9db7a3c18a5b976dd3c5686c0c3a4ff502a3cdeeec69cfbf1d9435c006378302d3e9623ada0cb20ec378ae1589b645537afadf3b59a83d3c93f1a2a9f744684d4a0a298a9cf805a721f28752c13249, L 0x194594e66b45a835d53f84877de52adb62d5b8a202618e953e87b0ddeb546006b0fe78fc09486b260f714eb3e371fd53363b3d010a 0x9728b92 17 0x171e98b1f587e752d76166c6167a67464663d075d7bb3cd538451eb6311e865c472dab4834258ca05d02b48ac111edab9dedda4edb7667e3fca53678d561dc4386fc8ac4553c05a0899c94dcda27362429031459023a80b8288a17e693842474ff1c7d148ba80acc2b4, L 0xcf571df12339760071753bb43023c08911e64678af13c2748ad16e27c8ec1b300de507ee95e1b96100cf0880e2d066f39a2b0d 975 9 0x862e915d5c053c2326d0a536346a54b4a705c6e126c440c17ded7d53b5077236b032be260302babd422959c042a582f8cb437184310192f370d1a3a4b8827f7d512a274a6fcd4d2a9615eb4d021a3b5b37ab84fdceb2d52794313faa6edd2a87e67448a1c08, L 0x6a53725dce9be6fa99bc0400def6690f3f8634f818f7671fbb4539156752c2e291b868aa9d322ce6f3aea315ea5be18e5e8a4 0x161357edd4 9 0x2191b33bda6f9ca1a3d207768326110a01bd185e07e67a65c1779ad9b913bdddd8c3a93f400298f40d1073f5a6f57b07f4c0ce353a98ec54f7279fbd7ded2f180353c8095d8f359549f281fce37812cf78773a371b82a4e0e3dfa0877441f95346f863064, L 0x62cf03bfc0544c97adc9caaa17966b8a3f0be4627989aea3583f38ff00921f13494933e9d1e2fcec16b0127418b1fa3e 0x7d6b10 8 0x2f8ca1e331898c3e70d03ec6fd317e3146de20dd2d64bbd1c920f35fe0e053de05bdb5fa884925040e1dc44b46050af377ee6d9541057d6c8f66941d11e37045a3e75dce48a2a7833f25fbdcd2e5186a70d96c659830b41b762ee1aa4a3da21f]
private def bl_90_1 : List Link := [L 0x1aad03618f1bca0f518d6447c19896b2529d627ab7f44d2967eb35f4331c353e1408583d154ffa46ccd3362749adb1 0x1b7595c31cb 9 0x1a363457742c480a00f62117fbdb8ad2f842113c30502bc0718af26cc52311fed136a7826a5096e5bbe59b253010e26c5bd8984807b1315681b13ce3b56fc24d6b52ce559e0272a6ba187a8dda6bf702b93ee19391fb8e60e1bf920e78, L 0x14a1a0379f83ef3e93a6a8df8cf1dc72f6c5faabd393b3e39a182096e4175ff5067deb7ac346f84729c568870 0x317435fb6e 33 0x979e0fb1e518c9e864985eb815cc67eabe4b38fbdd4c9a292a02d89e3bd1c86e710c5c09ce95687a4c25a645162408136a955e8780de19aedbf33ac9bcc17bd05ff730ff5617855a552604a1af7f9f6d1f22a371ee98aabf, L 0x38137f9913e25796cb45be98569b053ca40a2aa995f14e61646cd5b2da50b73cbf3af4606942a38400bc 0x548635c2f66 8 0x27da281f3ee51a8877d963b77a259b401aad354c1e5fde5d0792b3f1358049c22a1f87b24764beb454a78bccf997395645f09e40593ab843d21ed104d04c15e6ce083aa24d896326a975c83aeca1585bd12f937, L 0x123e62d9916ece2887c2251374bfbbcc6d276ec902e412b938e32cebfdea64c62cf29deec99b1d4 0x8453c32 24 0x228322878c378cd4d17d44b8801c724a1cdbda59206e1ed96c9649c7443a173d6d1a03e45225f5afaecd49ff20f5f2fbebe03bfed0c336136deffb720a2837e2bdbb7ee98d1f584212ee170064d5, L 0x82dd02a5f43b0aa48b35a09277049d10931eedf6654fe05226d7531f02c06dfc0edc8382b6f 428259 11 13, L 0x10e56e22435a3a0b22f837b73798beae174128728fdc48bfed9bc389667b6034a2d3a9101 0x9a474561 9 0x13e8b1cddf7944315239a91a05a5822f5e434ed999262b53d95e834c1a78e76356282417d249c615506ecf5af2c02b9d85ec7e8fcd162795a278d3d39d2828bbdb4f7778996783506]
private def bl_90_2 : List Link := [L 0x40b0276f7690da23f35279cd3953cbf63018802ed082986e36f4282f4397bcb46694e 0xdcb4e7eb2 9 0x299d63ebc6bf881e4a687ba63563fd0f407a3ac0d48f8312773c7e342449b16c7498cf3f70e585dd841ecb376b8dbfc8d0d60aee063492c981d7fc855879c6fef799cb34b, L 0x11e239b355b94d79dfe0e9c9142ecf25c941fed174723d0064e2e861cb0af3dae 8 8 0x14f29fb80783835d957d6c728e16248ff653462bfdcf559efa4e2885586a79096a20dc52b7b4a42c0e78da5d52c464c53ef6fc5d2d35c5a75119f50fed9e9431, L 0x67bff4e9aecbf7ecd6ee49ddbf469085f737b83dc95758420ad6aabac36439f0 2416 24 0x73647d2e5e3259afc5734623e450df6b12f6d66e237077758643c4c90ede11d7e157e581f252da06eff6274c82a9b4070330ae4005ecefec2afde1301f4778c, L 0x2104bab712d25fa4c959efdfbb179fa48e626ca4a612da0d2c8e827d8521ef4 5650 52 2, L 0x53fdfaa1bf0d2f60b16ed5034c318ee15ea40586e516dd48e7f409651d1be 5860 29 1, L 0x376cbfc4b35cfd50033cb4114df5fef99aef5102c91ec5d6f5e50f0a18a 0xce1fc0 10 1, L 0xb90a49e6f3e88f10892ce8974b3b28d8a37a91f69195485c25088294 0x21a39f82ce54 25 0x2390b184ab617b2010552aaba07d0ab918200b652f99d269a1cb96f90db337ce9ee16d05c115585b271972e2c00eaa5bfd68dcc1a058469a, L 0x2f00c48df47af4bcb9ffd5f77636899cd88aa8d50d94c7b6945 67 8 0x680cfd91d8e7ca155c8afff862469eeb7bd18222896895c2569907cddaf746c8f920500d8235ecd51b200661531267dc49ea]
private def bl_90_3 : List Link := [L 0x5b75c7bc6c0b8acb4255c3902cbbf9753054a66722ee5a1024 0x1e3f8ef526 9 0x46eb148361728d59641ee6b510fb60168782abd67767d8e006bb249ed0c4be5f80baae49a377de156ccdee81a13b7649045, L 0x18ce2aad4bb5c72327a2218e6845b205304e25ea01296d 0x814e5f5 8 0x58ee7d6c80ec80841d2a3547918447289223a2706ccd9e934870977779d683e9a8384f987f23462469b1b0942, L 0x701c19f03a4f6bbcdba4c85fa5e665f6d8fca1127f 801433 24 0x146a6db0ac80ca919444ff090d0a68afe60d01404e62a418e319692f4908e0bd63e14fd9d948058f30e1, L 0x2a6b0942e0f76a3a71e4834cf05daec9d9f20246 19626 32 0x1b2e13bcbd1e75db852dc11cb0510d4ef8f09ca56e69b4554bcb2022a9107907a1ad2a97b86a4ef, L 0x46db11fa07e28c3420777c4a4c8f5cd902503b 0x69e2b4b 17 0x575e6a5c6642f690aed823d0e3898f10239e44ea854c9d7e3c6979c86f7a2e31fe30909df7, L 0x1dea18e1d86e19d2a263e67cdc01ae7a1e4 29402 52 2, L 0x2c0d69f82a899af94ac26eaabc69230ee 0x149b64 21 1, L 0x611fddc844cc1a42db4fa6c421da7a 0x545233d70 8 0x13b175b5e80b572c71c16f4c3c236eac510b2eec9d1c596a1c8a2e3fce01]
private def bl_90_4 : List Link := [L 0x212ff1a13038c1d8a4595f5744 0xa524cc 9 0x38fbc4517f508f5f18ddf11610c18a3fed56b6c9ae4c435de8a, L 0x55f9cb54a3469415696ea52 0x21aa52 9 0x605c7d1c5d60c47f8c291146371bdf88869df41266696, L 0xaf1142f81f1ea01b4f8a 0xe962fa8 9 0x283d88616a7ed8377084428f3d458c3197bddf68, L 0x3b5b502d8ccc5ffca 116 28 1, L 0x5b6fc271ab39ab6e 0x52bd440 11 1, L 0x289c2c42b5982 16 11 1, L 0xa270b10ad661 0x3ff9fa2e41f 34 25, L 0x51404aa 64 26 1]
private def bl_91_0 : List Link := [L 0x38850c5ddf2fba983dd050a98cbedcb232871d45f16f3a6d41dee4f73e9aef2fd75e2885622bc7009ecca 0x25d7840 10 1, L 0x36146b00021c039a9c8653dbc4e81b69132310c4f3853b96e32f7aa545b639ed7ac7c6e29200cecd32 0x1ebe4c050 11 1, L 0x180ed61ec8083ca6ac493e0d93be95e42e818053d7bf45741d8397facd52950b20b8827155cd9 0xbb6c6bcfb 9 0x194f5cb3fed6d0c5618c04858db557abcac58e1681a42e3f7dbee9ebe2c0decb83ca8fc51a13e7a37cc61342d9eb8cb9561e3b5dbbb434179cbe0ae422e5d59b9af7a56386bca4fd02c4dd1fc71, L 0xb499f9dc6b79ecb72a8cb3fa5402bad4889012476e4e24a01dbdcdfe3930ff256f4972b94 4250 44 2, L 0x2eadabd80595b859046d86782a85b9fac497b4d8c635c0d1f88f9cd118f9f58403d7e4ac 54638 17 0x5b20e3a6cee8a09305c9a9fd1d475dc2b4143a756dfb88db9eb3e8c655545f30a7c8bea6e40a9ab342f4fb6bbf8c3d0926780ef72542714aae9e72e07adbe975971447b3160cea, L 0x318ec3774bd9c90aafd391d96d0d7125fc9e49c69ed276e12873beb5dd0a70f19b1abe 188648 16 0x122a149dd13d88c4c8f120c6b1a58a26d049884056972e12be71677f5e91e5b9e6102dd1e72b7fbc17b0eb681c2bfd02f2da6b22e2ff60bf49c4f4f61c06d8c610b3907a798]
private def bl_91_1 : List Link := [L 0x11a685bc8c4a2f1268cdd5aaa72cd0264f05a0cfe9d16fe8c1d192730e831bb8c37e 686480 17 0xa10614c4c8b776232f10b7e4e3ff23c4edec68c9fd4e17ac734da6cafb612a2c1b90475fccfbf6b9c0b03b11f8b7c0fee5c8f441f9920626209b37e87c6a76f96409b1, L 0x4c2c4724b27be8466b8a9c1a4dfeafdc447b836ccc23a11244fccb31b2a5c73a7 7249 9 0x50b90d2497b3e8bb5f2e918bc8701cc712782ec6d6bbfe015aac6ab5680458d3db4a05256fd93753c7742ee8442f4703339b6723dd58b608497fe06da444e245e, L 0x17408f93077a9f021305c584f7774227908b317a6538151b85a2864382eb394 0x25ac9b0 17 0xb9bf600d468fce57f06c9ace60aa36da8a2ad36109d020b48e2e8c4992d1858069f504d0e95cbbc69bb9c1dacfeefe1852c633111f0341a1bb01b12922cceb, L 0x102f1150762a72c378b46d7ca1b20e3a6968fa0edd15a01ecfb516d13493e 788 29 1, L 0x9f937b4b39093de573d812e67cb025a2fae2e165251d8cf1b88b717ddbe 84 9 0x1122a1fb8210ba0b3b0244a4dee83ccc37d47744682819b978ad8f3197cbe25124572c5f3dd3be6b1b1038de2d5c3bdac5c9165c60e5371c88050e, L 0x117800ef9d08885e75c61ec6242865710fbbef8c41dde2bf91c88501fb8 8 25 0x3803d76db309f73ddde855e0f2c7715ab44be6d7a7aba3124ccf09c34ce208f8f73e92497a28f48399b1b6cb38999575935a479e6d88a23490a4, L 0x5a326e14e5f077d5fb24e0a1e2d85222b336373fbb9ff0a49a6dcdeee7 117 27 2, L 0x96acde123748d25db0834992e69c7fddc5cdf091559ccfe2d265480d9 0x1e97d49 32 0xcaf936d0a1f5871ea5d8a1b4a6afd231a85af56233ac271b74dae18e12128f41583111747c19b1ef80ec2f9d2f0d9cb5d32f7a33f318f763f]
private def bl_91_2 : List Link := [L 0x5e03cfc3d0a63a4ef089787a939daf3734f774198726c4fbd16354 0x1976f90 8 0x143df1dea49ccce75af3f78127708e79a20b8f1c6125de4b77950d0627c61f8d8a3eb05bd3a197cee56d02bbc2cb3cdbfb74b713925, L 0x45199b223f88be6b75441311721de55abb9a46ea69f93c9c896 3846 9 0x19bd5c0c789f0e90abfd2c4560fff7744ac269efdb2bcda46b9de3ee66cd37347fed92ee73d486b520027c10413961308a4f5, L 0xf606a173b1994895c77688095084196f60e6b63e92524bcb3 0x29c989 10 4, L 0x321666ff37168f0a28e4f848c7025f75aff961688fe7f22 0x1ed3f4c 25 0x1f01028a46dafb9eb1fa5b5a47a6b4628a46a0f16b654c731d8fda87acb5370c8e27428eba03d43e0afe05a0915b, L 0x265c8d9f175ec12357c650bb45121d93c0afc4a99758 0x352c5a 52 3, L 0x4f7515cfc333775a2ababcae9bfac767dbc8b04a6 0x320dc0d74d0 10 1, L 0x31b0c434dc9e7ea17b905360d07939b4f9de 5392 35 1, L 0xf9e77120fd5bcb762a1f944d31d9000a9 3 11 4]
private def bl_91_3 : List Link := [L 0x2d25a93c4069ef326de5236ea06a1c6c15 520083 9 0x880265ae6460336cce547e2662874f1ee89d1b3dce323f4b8982efb267a439cc664, L 0x23831ecc372ec62516076a1260f7e1f1 0x166c6c197762b7 9 0x9b8229612b3a5bb4e36551e327e087b7fec1a7dc72d6537a6c8d616114d97c, L 0x1183ca3935c9bb0c239c2ae34 0x8af96bc 9 0x1a24b9dad1edcdc305f99403a76ec93c1ee2dcf69ce4d0a6c, L 0x288068ebeaafb8d6747bfc 92266 53 2, L 0x11e9b8854d9eceda832e 0x12abe444 20 1, L 0x5a8ff1a4b133d37a 0x847a23c834 9 0x754ebc591b30ae6a15db0459c9c8146, L 0x9637079f575 0x14293f3d 16 0xcec36fa17b98d2f526b91, L 0x2671796e 6412 26 1]
private def bl_92_0 : List Link := [L 0x11535671500cdf7af51a8ccd7aff82a79d43bb831cfca4d9086dcc4c7719647fd6ac1db6eedf49e2206584ed0aecc2426529832fa32 36 9 0x3d3123f8407508ec7740e71062fb6ee3eaa2642fded665304f0f3553820ee92ab2a83b3334fa727dcba436cd77077c74ab93e5eb1ebf63d28f298b2888fa50628eed4d0d6ccd12aa7e7f4521d4d09eb80bf2444638501d072c924e849ad6a96e66befa33c7d514c8d0e, L 0x35aa5a0abade9c2a7b8622c7487dc0a78ea0d9ea608c82e44d0d4c7c66206f8998680506b32f52b7a0398554d752dea106f6ad94c1 0x1dc99c9041 8 0x30c2b6c5594b50d802c2ebaa5cb40a5fc397096122f0ec3ed80e375d0cbe771ce791bebb9d5c95ee20963e856782d854c34f19a915a51bf79ba51145c0c7f9045c08cec94ef1d24c2aac5c1478174767172248ef8833b0250d47097e25263330e7c79c923ad1058ecbe, L 0xb9fb220ff0e438502e17cc42feed208d9914999d45a02b9a5b7d877c949eb83c07e0e736e18938364ce4afd8cc1fa81bf9b6f 0x872b7f 8 0x20d7ab84b21c7bdd0dc7cdf484c2847fa26ed1ab439b551225a2204e96d68cede46cde8ca08a97b28a1bb119da5cda8647d49cfe344f3d2334015503de6bae8f8525ec6ad7c93e87bf4deedb58d3b6a1db772b7ab66fa8cf89f8b31f37ae0632cf20dc7267, L 0x7624bd9f372a24b2aed46f206beac8accef20b7ec5763bd9e1751b922483c1ead9e22b999508c57588eb34a42ebe09bb31 3343 11 7, L 0x50cd5d4d151dda90080d5f2a49791a7dd6393228a473b5cc3a20fd3ce53a564247b73c7ebd9205d205319035450e59b3c 0x75a458 24 0x3be52272d54a98f44698307bfa90821011c51e43c11daf92f8e75bdab869e114413ffbb8ce8a97fd8c58203a2a495afa4a6e9e070638fa88c012938b299f59fe16dc26e52200636d4f7ab11cfbd9b474a9bfa4527ca5595c6aafe4c83e9b39bcb, L 0x6b5af99e13d7ad25e76ac381e4af40cf0bef64db4ad906bb976924c98df1b00bfe312acc46a4f83cd01e744c07f6e0 33496 8 0xa4d7af56f8716ab6054fe20ef3fcd356788b4eb96d43e655266c3fd2c565e9c826af86394bfa8679a14101a0724cfc3ee42c4527005e04349aa112a3a6dcd412063b85b7ef5335aa60748003bc79da026bf6d631af0472b41c138dc9a8e]
private def bl_92_1 : List Link := [L 0x4f26160831a8dba3fead3f1c71d96042354faa31856aa7dc2c7fcf3420e9b553981bcbb328aae961ba8157e319f3 0x1069d5 9 0x22ac7641cf9e3d4582218f7649a60b19c5fc34ceb5edb2a26baa1054b4fd6199fd80cda154d3efb1ff48b277fe3978a2152cdefa04e22872ab3e79435652dbd3ab59ac96a4ad403175738e68db249e9971de9c62445c28e3a2d3d4e, L 0x13eb2101871606c4babed1106e8144321ff43baf976a2baf1943382a074a6576add85d87ebde8c99f3f795b1bc 628 27 1, L 0x1616f869189d860ed5de6572c5870e046dc21bbb5e8f84d0e3f266a0dd6e8ab251736090533f93cd9347207b1 1559 16 0x2c880c2cb5e6d74ce0505a029741d6a337111623d9c4b3555cdb0cfe9419a7b0799c25f4f64dd78ca81dd615647a2fdeb5b5e52afc363ee9be121a0f8c2b613c19366a625c2377981b65dd5d23c7e40709e9722275ef46b4, L 0xa996d6f3b66924eef262573738875f739d7b67b43361ef743239a50108fa271b3d5f09e5a6ae2996c4970f4 0x2330dc4 9 0x112294379f1a3964603f8b2ae0a2aedb72e3dd30fadbcfb3b612443b6f7176a7ebd04434e1d3e9f92fa04279b03218dbe3a175e6e97dfb4a5bf46cbdc13888f717e24130ef53c1dce9ad46b6df77086197a2843837e8f1, L 0x6a4b0a4bfaf80864d8c7c0699bcd879377e00cdd511b93c172b6aa8912da67db85d5cf9b44475cec232e 0x690d80 49 0x3581db94e996e9efdb7a203a7177bbd3bc9965c2a6f1375724c3aac14a7e24b64f3a9c9840b1ecd479c585cf1263b13bd1185377f0937b83af64ecfcd5eaac94ec2400476b08803b7f21e7feebc661ed85b5207, L 0xb6d2ccf8d3bfd74cfd5c90db2cfbadec383d68a7c2e007414d4d9b6d0d98695b765422a4cd797e7f9 3 8 0x6574e7a07f4670b8019aed8cac7c089bd7e4fc47e64e7255feeb1601029fc55bf9a69a012584aed16bdbaa083b14c632bbd201f2f69d7da8d02b657d1fc7b32ddbdb8bfcba9d269136ab89a6e919563f9]
private def bl_92_2 : List Link := [L 0x77bdf22cf2f22fa53ff18d879a850b6e5616a9fb77c95a1e81c711d61c150118b46b0918b4789b9a 0x316eba 8 0x5ed96e95513c28c06797d1026b43b666c08cfacce1af7cd34d22a307c14319950d768db4b2db65bee669441618cea492cc29571785795185fe22877ae2c3372076f2bd40fd1eb5636460c4741cba620ae, L 0xf24ba75ce03331bfdd226466ae30050cafdb3bdbdd15a390c1de65f8bac30ef3880d3b59d5c905 0x6fefc0b 19 4, L 0x39d33f040f0c454a05e904024f772f4702dfd1564610700652abaf4baf474bb72642899fc5b 0x28d23761d9d3d3 8 0x7ad8551116fcde967c3f395fa2ea75122b7a7a7a0a0aed7fc2a74e5734aad87f0472b1af96ff65d885d916509d4ae06f2841661dd157a90597a5dec341fe3a0d069225117e4177a07b96a, L 0xf7c371179606863d547f15d18acbbbb22f3c46ee611b7786a2be5feaa4f382806a6 8202 8 0xb255803506c21a72f94d0dbc744ba3bf8db6ff0a25cda3051cab58294930e286fde28dad0a71c3a78fd724ffa396cd2ad06792dad15762a5841b01cc3d7ef5b1e5c5862, L 0x28c08b434b45be6a79b33be1007ca2e6b4c7da423a78a6f5e5e77cccbbbb3a8615e 0xd80794 49 0x157df5f99215f325d74dc7f7cbe96d7b51a69dd0d0fc738f5346b822740960d1fcb0a66da265641766c6dc8ff8474d5af78eb66578ebe2b4a3967c1dd8f6361013214, L 0x2bf9efa00deecc953a88e9f0a22a39e8b687605a00cedf153b7d1f1b9ab02108 0x2df6a6 40 0x6676287fa06bb9df4f00f9dffcecefa26d72fa2826f23f9b8965e2b2a83235facd531215547302b703e603b95897aab86bc26847c839b883073c07175be798, L 0x478e037c7b949258ff71f557f44411025f493513904ceb69b1aa9e2eeae40 0x5bb93c7172 9 0x2faee19ba431fca57d2223f906230451f8e2d616a37b8fb5d9eb3b75a5b133ad6656f24b17e90303ed8a84ee04c46e8cf8ddef52c7ab7497a0077ea8f, L 0xa464441e682bd9da7a6cebc1ffd0c5e8ce9c64c8afa37be42a511b02 0x90bd3144e 8 0x20597477e57b7dd849c046d09e010cb93ee5392829a3804bd406caa1e1fbe8f14f255e3d6e3c8a82be38efc8b30f4d678f31993198eebf8]
private def bl_92_3 : List Link := [L 0x3a5cfe5793832b26e5fedd36714b4c2077f998592725a09b0308 10 12 3, L 0xba2d0791554922f5be3803ed020f33db9e06ceedfc093a0954a 0xe45ca4 8 0x43ef26298b0b5970f395b497c03f079f65e9c3a290b1cd6dda18f9a50eb0a9c8f135a76f5d5f6fca30f40c2f2ac95a62c4da0e, L 0x1360dbbc45d07abfb388aa1a50fc70d776503edb6d71a3ea9 0x32ff6f475b5 17 0x24707f76c20db357e7e3396338258ba32aa1e4b76aea2752f23ac635782c9192a9c77e1270cc767315e239dafc35d4f1, L 0xa54804f56e52227a933afd774f08591dec975778515 1 16 0x18ee31623a70b2c492ec84c75a9ac0a87d0a2c1e232d065596f1ac280998424ea47b0f6d35ab7fec135c3, L 0x4113c9269b552610d1403cd9a9dc6d0a0241e97405a 0x4a1e044f62fa2 32 0x1088a8a42fbb25811d368f637e1e5620af59cbc6b901ec903176421700a6039377bc565f76e54f33d97ea7, L 0x4aa266586d6c2c97ad89f5aff9bbd9ecaa266 0xe2c150 25 0x12c48bbc8dc5efcfdedbcbd35b4dc281c6f6405802cbbb8cb72bbb91e7e39e6e1ccbedd9c, L 0x11df820f0f625cb684c3301f9dd5932832 0x490880 8 0x2afb5d4a1851aadfa0f402dd8f360a60cf450ca4c22b3d778a26b99a4ffc20400c9, L 0x7c017a9dbdc09d422a181128f522a16 0x4aa7fb260d0 16 0x244699f9396062d2d74168210095618a077f0ece02d65cae1e879a7b6783a]
private def bl_92_4 : List Link := [L 0x97c26b3f75395e81d4a30a2bf 0x36b10b17 41 0x2eea035242f3c116b7804442a99601d25edbab7d72b1d702b56, L 0xa0d3f3576ac5d86cbb9a86 0x4ae7eb66 8 0x2fe57c0c0d23f08d07687c274003dbcb4c6167b04a0, L 0x12c26d646a824b2f21e 17904 11 1, L 0x19f72c13c4c43b6e7 0xd61f7b 8 0x47d23b4f3bf8aa4ef433532c42cfd242, L 0xc4f46ac52692d 91 10 4, L 0x3dc7a4de18ce8 176428 11 1, L 0x1d9934ee7ef 109 34 3, L 0x3abb068810 0x1d7d3a5c 10 1]
private def bl_93_0 : List Link := [L 0x408f1ffd66557aca8dbb162e30b850508a0b4cad0b7af6c192e9ebbe2f7f9d31c0db8f8bba64358c397588794ecfe00a 24814 17 0x8390d361af1a889453459dcd8a2fdd4e85487e04373fcf103fab8f9e260fbf0ffd198b5b000da4858b0da79cbffb07d99e74f7531875d0aea67cdcc94d6ed119729844f1c09060c1b2f269651eed2063253d2a4f517822f83d90207692816c0, L 0xecacc44ce039102a5c0d3081fc6fffb32bcec50a898d1a4a3b8c38405fc40a14c85d3ef1c6630a2ab2fea0b5dc20df 0x3e88401231b 8 0x3362f65372609e16e3e41a3448c1bb4e219e05f5f708cda0bd0607e9e0c0706417a51c92e35f0d5225b5b0915ce92acf1a8c9cbd3c46c4ed288fb7c7c9e0315acff47ffad95ba4f8d01bea1eab042bce8bf850379b2770bda80033b2d6a3, L 0x15c47df10f6f0befd341b9641e8f14ffe4884f7d128e76cee56a272809a84c9588b9655622221a003a06c489c 4 27 1, L 0x4833790e920db5fbfa5bbf680049fdcd777fc135e81edaeacabdd28079e31d55450c9880c01f4860e6f428205 61163 16 0x4dd092c6d4e200847d6acf90093a6abcab19eb7a08a6f99f8edecf995ffccffb6f1a9503897f89b54ea54e8e329a41a14032d0aa44c9a8e92db244b07c5a342a6cb412c4ac25b8f0db8199c4eb4ae5d981851a313f100217e, L 0x3171df0b3c9d455b343cd934b71836efa28fba3cade3c39eb6c9a59f1983d1f3c6c448a56f9c8f52d9f37df 23 16 0x44fcecbfa46b47ce513023f24c9502fee10202413b8dcad424c7385ca48221c084133f9d4fa192c694a352b12ce1272b8bae56433eabad61cef2c6ae0c25d11e2eb240a4b1a1cd094e17c2827693940090e2abf11f11a, L 0x96f999a98ddb94c6cf8cacffdc5a711d133f9a473d8631d64bd7c01421174cf03e78649461baf55105f9c4 634824 25 0x2d0230777ce07999a137ecd1eb48e6fe09723e12157977fa30743dffb38ec7c6fe254d39b09069167aeaca6ebd25fcefe9ed21a5182ecae88a6f01a19a186962b3b9e280ffa7c4ff51b45841ae8d90a0cf7129d40ac8]
private def bl_93_1 : List Link := [L 0x185a45ed7088367e3f7f45982dfec5c3e8a954d66809cc0c4579df999da81942c6f34ca9ea1564e2ce0d 109009 8 0x2763f6c2103a24a7a7ceaefa59b57253a37357c1f35508a6270848e248d8ea522967e756304ca6516653aafab53c3442cc0dc9e98f96d460f43f8549c2d978929d73b8b77101c68f4c3e8a23aecceeae92cf641, L 0x3d884f6ca1d6b994e6e89077c5f39c78eebae6bbf0daed8716fd2152d2192ab6ed1ba4f5cf51c05a84 0x112ceb02 16 0xd9fc21fff12933b819a1ccfc90a0dfa0c876d3c789dcae168f06a08bc3d71507dd090d01c3dd95390eb90aa772f61046fff97e765ebf740a36fc57b4db368f335175f1e060ed51346667a297d9e4023a49, L 0xeffb65a40c346c0082d74a87a9875d24b10af86faceedf4fa0a45e99a7abc4cce3066cea8bd263 7 9 0x5ec38ee999f13995f924764d5ade2917de69d45a4cbef78212f64bd19d31b8360e4beb595ed034d1a9afa019cb45d578359662ebe7a28b4925863c1cc0e39dabf40fbc45b5ea793f1f3edb8569e, L 0x2c7f8d4ac9938dc16ddf66a0eaf01edaf4c150537cb5eca46950ae080cdecb46e5dcdac965087d 0x9111097 10 4, L 0x1a24eb12514db0cc7ca1b9e2e8921bbeb3fda6f876dd104eb60dd9851fa642d3cb9de23fbd2 0x38e8337d4c 8 0x8a549919388320b8b2631b0d8cc594ed284bf56221a18fc7af30ac6d04c95e4ff626291cdc4e73827ef5a744326ad2f7d7f9468e9353ad74f7b07f69b0751f50424723a45284a635982f, L 0x33b795971b806ed92dfdfac27319dbf6ef3d4e93ec68b692269cd71faf22f2e949b00a 0x26720096d40 58 1]
private def bl_93_2 : List Link := [L 0x19e85eb04167b631af58884dfb0a888e60aaf6d76136ced7bb09ee947ff35596a 0x644f84 33 0x17499ca628ed18e90269d381a136220a08d06bde2e5cf61e219a212ce7b49a5aef7c08d057953130c4d854a1d34870f34d381e8a8b630989aeec5e027da75fd5e, L 0x32777cabb1417d59717f399a71861d16643790e3c87d6f28f36e13451ab93a 200128 24 0x23df5c3ae94d8af4757f900ec76938bc5f1348b2009c925ebe8cf88be4b5470c5e022b8e1251ba27058b1423fba8ce9f82fa5f0e8372f05d7bc59fea1df, L 0xe96857909f7733c2bf65ca81fad4b458165362e63e84b0aa40d3cf23a0e 0x3925370 8 0xffffbb8faf72ddeb6b029f974f708284b4454af2d945ff7ed6cbc337136bd54714e7cbb22a6fd2bbdf9878831a0eef8307f462b57b58f97846a742, L 0x13464dcb5abfeb7db0c36d99281b7d0f6a6f5530f2a3118381b6fb359 0x540e52b7 18 2, L 0x47997856162b456ca05ef1b0a24b7f822a08a08a05fa70ed5860 0x653d9cbc 8 0x1509b2ce5a445af0b4d87fd64fe1fd199c36ac544c937a9fa5946b882e06733ff82d9cc462003fea273c27bb52cb9958b8235e9e, L 0x2a8dc4996369db58c60af6f888dc25babf4bedd0b47544a0b 97321 26 4, L 0x63a4163d50ecc3cbfb3f01b4912550c75c51d31e94558 0xa656dc 10 1, L 0x22d7ab9a5370c79b9fd9ba8a38bc2e1f3bfea095fd69 8821 66 9]
private def bl_93_3 : List Link := [L 0x8a5eba0dc22fc954e25942a17a55f3850fad0b521a 0x41405cffee 17 0x9ef2bf8fee181f7424086909cd037951ead03289e710b2226e31b32ae16a299fa5b498bc1c5eb172c0f, L 0x693d0921790b69ae168411c1e0f61a0481bdd 0xc4d2e1 11 2, L 0x1b6a122ff24ab2d72ad0be4d7fb5680092 0x153e933a339c 16 0xfcf049a12a887c0bcd656931ab2a8589184b6eb36bb5f2d5a4efa26d4e88a10c574, L 0x3bed9c755b29b3ccbd62589654d3f 0x41f9e8b5 17 0x21eb3389368a6b7961c48c3ef44c71723fa300935622e336a538ead6f, L 0x8ff4323507ff46d2dbb8d33d2 0x141cd330 32 0x3d5375880a60a9c33e066ddf9282ae389c012688511d3db0e, L 0x208d3488a8444889727dff 0x203c4f 19 4, L 0x5963fecbf8abe025339 0x1dabe9d1 26 2, L 0xf61683b8c27a6c3 0x1a5689882f 26 9]
private def bl_93_4 : List Link := [L 0x300b1abbf63 298737 10 2, L 0x18d66c43b 49 26 3, L 0x38c589bf 19929 26 3]
private def bl_94_0 : List Link := [L 0x121ccbd173a4936be9dd5efe88fb03d11380e922c091812055df79edec5d3c2744d282843d200da186778162e3e 0x16888b64 16 0x607baeb6b82c8314a32a8d3f9dcbd273d90b890297d661a927a5e3a71626790baa00c7248c572cf2465231d45fc776c161af54d6600d562ca5ccd6890f7aa2a9afe54c08ed04dd7b2f29d73200e7b98bab5da06f608f9e5d2f451, L 0x2095bc280aec2b1987dbc2947065b2c31d790823826b5619637c143ace8ea9e08c3a2ca9a1a0bfc10c8f8fd 4851 8 0x13fe866aef5435653f6ef798de86ed728a6232804fed3c28796f9e4fc0e486485e7c640a9d8006d23cd621226dbce63280e81d77a875257472e1fa76c7910c3451dd5d2f90f869a79b91d988df92008fc23cc59b97db6d, L 0x2420f68ebb813d6c5d9844150ca0e3cd8b45a95827995e32b33b000e1db44e7aa6d3b014324343d8dd0efe 61226 24 0xd197747ed3f0249b3635283b6db5a3cf95a220bb7b1f3e40e0cea05ae4a030fbb44a02cfb8b9e10f61e085b01e1e9483223719150cbb5447b35c53120636073608583df2e6f519c0ce4ff19f0cd4485466e14a5433, L 0x1c114da9c53dfd693f0c849e5d4f8aef85599e9c97b357a375005588465dc2cfc1ff79fb28ac2fee1530 98 9 0xb04fe96537386fa13e1af60c241ececb29ab89da076c4bb59f27611f978f4e7f5b1de8df25168790183942b3c1d54aaa8a0e210e0fb532ee673e7190ce272c7e756a4ef0416d38a20dabb4d45f5c81c3c83cc3, L 0x68ba6b33ccc7e5ce463c52f4727d35d7bf3db663f3557305f57550a9faee037ef8dfe733840a6c8c772 2120 8 0x6b0058ac88d9f86b8da23014644396d0ea7b6ad9fa16980fbf2e37edcb797937c623cfa6ff087e549041cc8de45b609cf26bd52eee17cf747ac94cc33c25aee786e125677b029f1b42c0a415015cf7e80c3da, L 0x3b9bc72f6f31a1bd71c24d5d57a9a28f54ae1b4d9b708a8c05cfbb9f345e77fde3c33bfee9d7fde92 0x27e5930 24 0x11ce107eaec3622701e7857ca9e166b0edc443fea6900f3379545b7e2355c6433a1fa76f42ed49afde9f26b703ad2e1701f9570c512aac19c904f739e9b955c73f42d746d11f988819506a76698e97cb9db]
private def bl_94_1 : List Link := [L 0x16ae21515443343533fc853176e2bef0718f5fb0de810e72b40e6db7e41befa60ea720af518d97b 0xd3a1f7 9 0x691685c14081722ca46e774038cca81f0a5aa382d215010ebd9420164aa82facffd5185c4799a024f7c0ed605f4f36565cd6449410cbb4730d4c8dc3bb8fb3ae249196ae8a8e1f4903ad159850ec, L 0x84c6f9e94d463c7b5a463aa0bc4402d5f86e0c4015355b076ce4f60c6dc8088e5afd93239e6 217976 17 0x507ab477bc9d133546e77729aee64b091f15bc272490f3ee65de33d66e6a975c142171066a73666659753820eec6d002f47c09b759ba927292e1bd555a9ca9d62ac4d6674a7eac9533ede5, L 0x5adf23fd655f5569e327a9e42e6d48c60ca8aebfe922411d8b8e4f789d9456aefe56a243e 212 28 1, L 0x9c2f48c8cfb191221bd6c07cf95433f87dfa67fb12c1350864cd95a937e4adb6299e9f14 0x35970a3812 9 0xe371f36084b2655f1f87606c4fd9e9212df74fa20540e185fb2f897ba030acbd0268fed590e53747571f08b0bdea6145b2af606dbc7c27ef43436406a47435ceba89e11c551234e, L 0x21b00699a965f494b83bea8f7595f33016fa2c0029676992902d4cae172439524900 155682 53 5, L 0xf366e6bf29611169b8d197c7c408301e17808a18c03c57d34429a73028a1deb70 0x1fa894c902 36 3, L 0x36605d9c38b6b511cd9e5cdf06b29f4c6e106c9294e2f8eb2020bf4c6017e 0x3f72df8 9 0x37f5f6a5cbfe5e5e43c480089754625c5b61c34b9763bb58b0163d578295e483f1ddd1c628435d57e03b5a2d68c4b639c1e8da44cf7a49382a2188c96, L 0x17ab976c52f310721b8fa23cf2c07cfa27136990f062886ee79c0d0b84 0x1cda0e5042efbdef2 17 0x9bcffa5ed3a306f6e6fcf248e64257ec0fe1bb1bc66324de4e7fbdd7645f38f026f5e9fcec1b08c894eb2111aa07bb827c4ed61a6e1b0aa622]
private def bl_94_2 : List Link := [L 0x195863d278aca52d6857c7dbdb29a80fc993bfcd5847c038a 1098 32 0x3462680906a5e878fa7cc7a0faaebc5c12cc13b8a82b7819fd9dcd0fb9b70462b75cca36094d2932202e8c9b6b6a25bbd7, L 0xa84a6c452e61edbad9c2ef2c4bb0db7c4164b9a833e89166 0x1831dad0a4 24 0x11eae5695ba66ea909e8be7259f0c52cea688cec3537f63d50545ba323b7958ab6e4c863af752ea68d8ca60b97d2dcc1, L 0x1fed93fefbdad9e8ea5fbfed651f1d8a1a62a9c05424 114746 8 0x11d8c7d85236902c695ff2f78ba1c0ba129d58e3f4e61a1d9c9308531a2fec023e6933099dfaab4edee955f, L 0xceea4d2e8d0be08d90609b321c40f8dab1c540948 102824 16 0x89544e033b6f033d2df3dccb7869efa65c425f339860ee847b3ee0103e9e7800c3021fea0545fc1a02, L 0x12c20a62c4953cfcd5e3fcafc2a086c420574775 753095 9 0xcc5100392b4334d2a5ecb67ea3c8104420fd6dc7ef91844f9c11ae7317d6bc4f58c13d978f15e, L 0x5e66b89ecdc18d9bd638cb5051a61484c5954 589914 12 2, L 0x1289c676ef6fd757ce2f3f6198a21401af4 0x9d83afca 13 2, L 0x22ad47b91f2ef1112f7e1d9b98d21f2 0x22f0ac 9 0x20c04f30659efbdc97d91c1b1e3d2d7f7b33e9531e3f266436122ed17c92]
private def bl_94_3 : List Link := [L 0x69ab2de817f1c0692ad01d8bd41f 19189 11 2, L 0xc2b60fadf88fa79d46186063b 10101 27 3, L 0x141cfe554f640052b78b1a668 0xbc73f4 11 1, L 0x188f90383358a50e80b6a0 0x875db3b580 24 0x11d4248ee921b7cbfe56ca44bb49c994eb4368754ec, L 0x30d3cea0b2282a887 147 18 4, L 0x4a6b0524a2d67ac1 11401 10 4, L 0x404705307a6406 5124 10 1, L 0x3f26c796f8f9 0x1469ef 35 4]
private def bl_94_4 : List Link := [L 0x7d0591d7cf 46911 11 3, L 0xa20f3f9d 0x1efa5ecd 11 4]
private def bl_95_0 : List Link := [L 0x68dd86ee183e23ae45e295b9a4cde44d106ce1ec71e094f0212ec50a6b9a26e8ec5a179fbbc982b45e4cf90ddad6982118cc4f2c80ccec0f6dcf 0x34096eb 16 0x8aea96c4e09ab1f548cae49e9011950d73fdaaed562ae3e582decc1fa2f9f313e13723a131f640b2a90c3b4405db84a5c631c2c9645760d6b52b2fad5fec028ab247b45bb968ac1a5558539f4f3d09e9906e65ec648d86dc5f2bad5c4e7d3856cc68c9b9d5d3bafb6e70cd231f47ee406b74e1e1, L 0x156a46189edbeacdb950b3bf1a354497b76abd1b48c38c4669195c29fad47520a7938a0f9397fdcecb47b5e92d876a7c3cc60f207d2921cf9a 0x311e8be5358 32 0x57b95a26a5694c534a286b29502968c9a1d1b393e160bdd4a5d5e448e19aa1a98cd78b404237af30ed592ef7afd700c3da0e1a5b950109f65630bd58bb84e52af6486b6875b1b1759b31f9156d5d922f76dabadd0e3a1e5ad5a38052265cd5473f3298379663fa60a07dce47cae4923f632, L 0x1ceeb6f81eaca625ecee157fde60411cf8706bd9591fae2e1a63832dcad9440effffb55de4e40e8f8fefa86f71d92cf54c88ee2233e62 0x3730186c 16 0x1005b5b67a27b3c856b357d201ab59aa12d0180b32a93e5c8f565e85ad2a2869be66d7d7b9417616666003375a9c31a907b5fd98b247b385f0886815d5cb44e8feaf222c07dc2a977b8c33ab48fe3c70084b47aca7d5dc899127cf2519feffafafd65261e1f880b835087114b, L 0x6be420ab4983bffc3671db90fc24e26bab7b40ed489d899842489dc07ea423f09766e0904aabc5b1d70d47614dcb90c4f698217be 0x16ea04 28 1, L 0x16b2ca3132202d6b6814618749fac19f7d19f9355affd63908bf0ef91bb97790d29dff8838016f5a4e0fe6d01900f9d0db2e44c 2186 12 2, L 0x4e6a41010892e511e5b340ec39da16925816ef774fe6028b95ca240971059563e2bbcbf940699f5f81bcc609b7cf67ba9fa98 10330 12 3]
private def bl_95_1 : List Link := [L 0x1199f4fb3aa0a458ad6b18031ef8660d63c5310c76ae448850bb87b8b589bb6d31b1fadb6772c2cc881083ed5515eed0d6e6 0xab7688 8 0xf29e3211eac58d1c78064555805e1b0195870287d0e6de38717a12b5932fcf7e5e0dadddd7d64a900128fff72caf2e47eebfd59c197a77d34fb487b420bb7a5707390b4d9d5946d29f6fc51d7e4ed8f9d71d402302b1c156e31b11c23300158ea3160, L 0x177298327d878c626ec402c0c88b3a1094a75b1baaca6e56ffc8eb5e2ea24ace8fe16855e7488ea547469644b8a38f802 7696 26 1, L 0x18aaebea993349ad2de9c92f04f405a4107034f7afac209567522c533df05950cff0e1a6a86e5d96b947d4d8ac8b349 0x25d3ef87 50 2, L 0xa10f7191f2f928d454e62262952b3778f814d766846904b43251b5a1a27d9679ce3794748103bd5a2c16ff77055 0x3c4d2a1 19 2, L 0x4caf3175efdc291afe8b3662bf9926c80faca22e2e847b91195243a4291b2b640a0572e03e8f15dc69e43b8a 0x104c22 9 0x5ddfea0c09f9e342f8f8d862773af3c9279ad1dafaa5ca914b3df6ccea52ba1d1a42f1bc69729afd58d743e1de6f8b682ae440d10d8a05c48b848f526bd81c9555d95c975659e486ab2339d696559f06dc9b5da69d5feb2, L 0xf4ff0fd8ab47c984acd88f056b1e11e15bd1d4a872b1f7c7ad423d498b435bf135ba8daf0d65ebe69992d 9 8 0x9cd61d5aad3d1828c4402bdaf4654118c5ad235b0f936b236024f574ebf4a82ef42ea6a2f180a67f86e6053ed4ac0bcf3a65e57a794a016e3dcb1562a0c65f91a1c44f5b6dae28557b9f4c5611da82c184b049e52]
private def bl_95_2 : List Link := [L 0x7a722907091d14f3fb63a50354bcd6c22c4220f9e637258f65edfc4d1cd0bbdd6c7a54f4f10e4cfa66b67 2417 8 0xbc7ea49ba9a521f6300b287d471c3455ff7e3120229396e6f0233cfef559052223371ef12fd0b7853e9404c05ff903596368daa6aa497173c2f6b34be54e76c0ad3210870d3635d4d218b74941ff6ba35852c451b, L 0xd1715e99b3486bbf151cfc8a10e03e9f6f5565a2df29c100ff2862aaa6d0aaa36fb3184753cc1afa6c3 0x17f252b 24 0xb855d7f6e8e1e9a903b1d28de7c9f278809fb8d163cb55052528248d0f531fb1283758200ca9e11a298d2a90e8aab4c17df155340457fde707a344066f2f45ea2f0bdd10e3472ff9004dd96e005c3b4d43fd27, L 0x1f5e84256d7a503a6f596a67d645e0761174a0ed5cd499ff94901464ae9c295e50a5d36ebe52f2859 8977 32 0x8410a0ed4ff9d90e6c62f07fa95378a26ce0fddfe0dd2b2b31fde15473190ca353abdd46b623344117fc0a97a7798b1c87f5b341ddbee0b61a55ce0e60fe5da76a5f5ecfb3b387ba784660af83c29682, L 0x52e87a3c5900f9982a5326ecbfb27524b361029464d6d808302dc2a0ccf19faef244a5fe90a0441 25389 34 2, L 0x194f2e9309e7d48a37f64b69688c62bb47af83dd70cf3d4dd1103efaee82b959cd11b4d731237 361891 24 0x124d6946aafffe3a14359cbc04baa84e78b77c1d611ff4419608c9f33cd2becebdc8b08ec8f57956d8776f22443f34609826ae6595d3459806fab5f3648869bb9d9d3d7d6545e08003f0b592b, L 0x2663ecfa39005cf1bafd55a381e66ee1fe07989b6900b6b3b964fd43b534d784c75d03dfb7a 116 9 0x3908dc09654df8e379e693ec2a4f69b8bb5fcd8acdff07a7de5e8e07780d0a0de60b6cd5da107308650b24b5d5fb912ea46c0f3665956201ea19cde963ee46978d1526cb65b32f1e107ec]
private def bl_95_3 : List Link := [L 0x1b5e14fa12a6d3cdc69b7576139b41d28c69788ac10b0134521a4088169a59e4bdb8964002 36 44 1, L 0x428534bd60010617aad13561c52368a42f0d207d8c45d39034a5880bb3410b0e26b232d02 582480 56 0x2ca6756d51a4d752010bf2b56d9675ad6965d27ce8f2aeda6ad035cd3347134f4566d4215e38c0307886489fe257ea6fb158464866adeb30219e007394e19e7e68dd87c8739923a585, L 0x50abca59b7cad40063d2598353e02a1124625011a716ccccbd0ca0c363717d574000f09 52215 9 0x5ff52c8523ccf595849466bbc0dad9135ea3c82e39710c080943a4a2fa84e8c23aec889cfca429de1a82216aa9611a907e48ee80690f467147865c9fa84d6e458244ad52a0bcc, L 0x3b4337f14332a45cc87eb29fbd99783a88113e4b239bf98dbe3d7f6390d6f7d9d26f4 0x5bde579b84 10 1, L 0x332468f92b8928019df4a363e9a11da32cde7cec85953cf225064a0d74a81448 0x3db984 24 0x7c568c39ee64fd71421ad897cb374affa4de59fc1265ae52fb6fca83f4490ea0a34ec4ff9e1b16b30eb536341b72d49e89f1aa580742b5224db9cf86a912a1b, L 0x12475e38e6e80c81149b17a7f2f6a3f21890591fb77256590a808187093b87 0x1001c5 9 0x43507a1356cdcfc01e467388b8313253cac7925d84fdcfd71e5158054e727b0ad25c36c73a7db8dc83f392fcc638585cbe91a4b07491700ab6128bc819, L 0x4fd7158260be1cf566fd73b5069d0651e5648e4afc1c39e298e852c159 1603 9 0x54cf2bca49a1a11118b97c9e335f5af079adc259b338cd13c64eb642f5f6f7f159f7709f362a93eb32e54f91a4295f0e8a512c3cc7c99a6aec53c, L 0x1ba3b6e32ef4766b553086c80b7c5cf1276f1a938f8df778333e27e33c 137868 9 0xa84605f4f43c9729f9e72403436edc985ec128c25d4cabb74b5e79df32308125f2f1488a3a4ae44f93f2892c38a572dcc76a2f6c3e447a8547]
private def bl_95_4 : List Link := [L 0x5820c3022b48d0d10cad3ebb985c57c22fb065d7b56fa9d6f7f8a6f 0x5f9ce519 24 0xf13be99811bd1ef751b137c1d53771c53617f4a0f8a321575afab72fbf53d2555c463dea936a513555e91dfaea18a79d4aa427874298d, L 0x40da490ed9d03385cd8760e66ef397f30374845f85cb75229a9 4951 8 0xeff15cd3d27bbebe77b249202cc205472c7aef084224f520f17e42dbbb708217c8a401887e31b83060614a550b842b35c99dbd, L 0x73a4ac31dc02d27d09f0ada060351a579eeb6d4ed1acc85eaf 71 16 0x7722cdda9a443b02fd05ff6a38733ceb3834968f48d9248e86fef658b82448f92103d1293ddbb713d7d239eeec78c7ab520, L 0xee2275acf84cf643bd7b37023ee438565ac81e083fe3d8b4b 0x1905df 9 0x2b5704206bfde3ec7a0df26b9af52ca96e5ae40bd9f3302ccda31bb6e9d093ede9cad79a38e771e0e35c231b880d2c783, L 0x1ffb7214ae5fd8648ba4e5e2c76b0a2e6df077449e46900 0x61db52 12 3, L 0x25ce76abf56a334377275f9f0a5cf09117b78099611d 0x3b1216c0c89 16 0x9d99dc2165de1aec3ac69f19988798be7e54740dfc52fce8f99b75e2bfe76ae8a2fdadbbb016ea6e9dadce, L 0x281b3a7d23f5df1e14ed29313847a564021d4e6 0x65c294 8 0x1877565902c32078cd5d90427490774f9579b5d305d5c06c29f52a6d2c862143a22afb03a5a5f, L 0x1d1630eadd01913f2e3ae36e287fa4bd954f 0xee618f 9 0x308ba7ddaac9c80644be02377b44e944a7ae81ed75808ee49f38ad5ed17ef1de259341d]
private def bl_95_5 : List Link := [L 0x2246a1f1cc4c8e200e63717bc6ab8c0f2 0xf7a08 17 0x26c7b1c3df0e0d325466599ceb2d92b69941e633e630c41fda06602a14037fb8a, L 0x1005f141472cc4c7a38abb83541cb1a 0x7af664 9 0x210c5ac7737a396aa527109ff8c6085fc0d6a75cb3bfcc60f8e9043c78c4, L 0x1721cd0f613d51314d13e03f48df 0xaec4d9d 8 0x19cece4624e43a1a49bb57a55f29ff9e006ed2f39b1b02e860e486, L 0x45377d03af1f3b0bfaef5d1d 0x7fb487 24 0x5ca4ff7ff4f49fe77c5f55ad75d90388cc5bd47880540d3, L 0x89fbcb77827dc3f2d992d 0x3cfb517332b 19 3, L 0x419516008101cede 0x215019af0 27 1, L 0x320aab35d0fb 0x3433599939 18 4, L 0x72169f0 92428 10 1]
private def bl_96_0 : List Link := [L 0x127ded55c21379e797133b3ba45c1c3bdd8d16b3f196eae05503a15ffe1bf8bc270d69e40c98486fde 8180 20 1, L 0x3406d5e2e473e9efe3c097a09b5dd681aba0bf8700ce3f5e1ae70c0dbb667270f215d87adf10cecaa 0x2d09b0 17 0x2c844f942997a8c784f1df0a63fda8089f891371ee1d5aacd62785574a9ab8be44d7048d7031ff89ee283546e0bab46edb7fd00cd28e661aaf379cc82a5f6d5df7139a60effcb1b456fc51a997e1ad9b8, L 0xb97d34e4bf607a2db93a4bdb0767c786148db19d9611247d7492486b4446689362a047533a0403 53 32 0x95ba034394ba0abb2f4318b6471b7e80c97d47c39e7a48212630d0f6fcd6b25fcb3af7ccdd03a91aa97de3d3073051685747e449b55ecde1e84e33f7f4194686204be272dbf2f5c77893111308d, L 0x143909ff6f18ebedf026728b92ea52a685aaf532295807732cb6dac35227ab95faed9272b5c0a2 0x1cd32a90 24 0x6a729b5689a098135d1a490ac0f5e51a61cda616afd0909356bba08ed2aa361ccc56f10b9d396fecaa5a16d3e39a9df0b3ff572e7ba9610322eb8cd4fce9ddb35d99bbc06f60729917c445a054, L 0x2a8893b0864bdbf0942d60ca4bb5456927e88efdb90cba7c5902c8b55ee03b7f626141fe88 0x154fbc52 44 3, L 0xf08f6142635dc000baefeb4d9f0b889ce539900ca0c87ddcf899f6a3d94651a979ca0c 0x4fff59e 17 0x45d2934277fe11058c992ae985b23d116d887a4f75dc812ff5de6867e0fb7b1656c15ce0ef31ad4f975e8cf35dcbeafd573ed6079b5b0de1658974a7ef437b4ec92ce782786f, L 0x1fb6aeeab46f6c2ef40bc3a0c0904f4d478a6b50da4a7b715b0c8a3770a8183c242 248132 29 1, L 0x3f62565a78e881a3b167908f3f184964048c7888fd866bd8ff69119033eef52e2 0x39ec5e3549f29c 16 0x3efafc9708fc9203afdb014a4d8c87370661d5c469f27046b26de7816ccf3303c70a33836aa45116dc05898538ff735775a88d2808f66f1df451bd294ff62cbc2]
private def bl_96_1 : List Link := [L 0x859194f12bd2104c0e2f7ec14f29db601da86c7b4f89044cea2710c50f 0xf7a55d 10 3, L 0x1b0f422744b8df51084f96c2603b2fc2c0f575ed7e609f2d8e9a492 0x1416b4 11 1, L 0x192977de26152b8413405ce83072c5b9966882890836de7ccf6ba 0x542388 9 0xc1611904017fa38b3deb33a20fa1b814fbf681455bf06e4b5f40d34ea0ecb2ebf91df6fbbfc6e13f394adf481d7cae5d867bb725, L 0x3521a37ab83b0db4b644826df76279352477087221931e1487 0x37be7661 57 0x129e44a7c03cee0bbb61cafd965c0df0593ffd51427704737f0cd3386b2cccda090c824e2ef0e3fb77cf84c2b3668fd0258, L 0x70b802f29dbd84587bb816308b27e5883f9c82ddb7397a 354672 16 0x10df4e4c37ea7187c41183dc43772f2d25cf29383fb179507d8d3c50769c71bc45b85c575c0b0dc013aa24401f, L 0x19f9a0281fe203ce85fe02aaf09376b6bad4e0e09eb8 44 9 0x1083e2bc449528dc973412108a507b225b0605e887e68765b0af06562eeb3f2f5617c1a348883eb1fea0719, L 0x43dbeeb1e9e6603df7be0244544021b188e4221fde 281124 8 0xccf2fa12d965d96bf60f26cec3f3f06287cd2dd2e734cf5f6a23ae11d17dc5f13230d1d577977d471180, L 0x29cf0b7cc06be042b3538dbff1ae82a3ce3895f80 152572 25 0x2c33d09f01f13b6788082cdce31c6de31bc5c738c5bf81342aef33660196777238afe141d866a7e26]
private def bl_96_2 : List Link := [L 0x6a868854f24cf38c01d80971351904e224bfa 0x271c48d0 8 0x13129a67ca535640a3ddcab3a87325a02896bd3e5d9a55b0068c295171f582e168648474daca4, L 0x1f540847bc2be2e1b68e75a2c28d3407f70 2 21 3, L 0x4112c2f4f6c60756a04dee6c1432ea73a86 27628 11 1, L 0x45f0f18bdaf5330031d4745c034d21dc2 0x2810b3f0 17 0x47756caf743cfc30b4c8041eb8d4c79db1fbcf43f6f25a31a332be0a6ac83d578, L 0xfc7fba9882cc993c3df2182d62432 126642 33 0xbee08a03a461919d7888f76df27093df8e70aea3bc520c328db70c8f2, L 0x70dd0659dabe26141690d4caa48 0x311cdc 8 0x99b7421b68184e2a106ff7fd425f05e871e2ccfafdb4ad1fd77dd, L 0x17d8ab2ecf9fbee5c2eebfa87 4303 8 0x344a85ddf2472d37ff1f56a016bf2e030363eeed6be10f83, L 0xc849afb4fca65fd880c21d 0x167415 35 2]
private def bl_96_3 : List Link := [L 0xff7cfb493141def22842 0x2676efa558400 26 1, L 0xa449409de3bb1e 0x160900 9 0x29fa069b791bbdc37daf988ee366, L 0x2ffc0a3d4b49 5239 19 4, L 0xa981a2d7d1 0x2833065f 26 3]
private def bl_97_0 : List Link := [L 0x78801625ba82e06ddb8b574fb02e869287b42548ff9cd96507f07e51043532ae2b7821efb6c8e7b259cb768e2ea44fe1b2 293632 50 1, L 0x31e9123a8fb1bf3c752ff738c6f3d65f5874cb58579041f448b69f79adcdd1c74695e08abab1f36a6db978dc01dd1cb5 141759 9 0x300b5a0a5561cad387937ba287d56e5c762f1fffb82a6184cfb7de819bc260f0022849ef8990e809d0f7c014c4e85bae39c1defaff9f00acd1a03f44187fc17d01f71bdc453fb07c0d13a2285785cbad2337d1755cb164b3f5226ad9e6ad0d, L 0x11c2bcc8c4be3dd92c08b86e3bf26ceea9b67e5384b09b04845db440d01754b1efd465cc7153d8b367d66f6b33bf98 0x1dd1f1664049bc0deb44 8 0x284ab6a8d9fd0cc0d321b140b8fb0e593ac77803511a764943fbdcb6264a6cd182241f38350bb77ba3dc5dd6fd7c380c4e2f095c7cdefc0b9936e15265c34cb6e8d060e79ce44a645e4c8f34218799a935331e3ba7aa649f841842d819, L 0x5a938738d2c0fb32946ca592c032c3bab5dc80a468fe35e35e060c809509392d2ba546f443a070742d3b 0x610cd3857 8 0xd0526ff1a4e30aff4da4ccb326f6d5b1bf6a781be8195fc6c1e30b376ca6c261dcdd37301c5e1df214d03d429c7cbfd5dee8d62a16fd76379fbfe2981c04630c6d7f43cf11726bc95d5a1a8510062fc0521d990, L 0x2c27f23e9a8fd11abefe038221c7087dceca8ce002967043153155712d8bb6591d238e9b2dcd143a 0x7365eaf65c 17 0x16ce22caf4e6d18f4865d7b7775c012e4e45bfd283e75ea1da16fc1dabe2cc92dff99fb63cd9aaf84ff7d49b1229f2b4a75adff399fd5233b367f3d88e6f6f7b48ef405a8be7ba45c68049700f4d8af, L 0xacc4a969af187134b9a2438503a9b4905e5e6304b915578aea1766eb1bdf562ebfeda046a8 966706 8 0x477f18a66e8005faf7c94a9073c21071a6b3087cae98df02f6b627739a85a4ba41cf06856fadddc57810ee688f031ebce14283f26aa69b4f4c86065b4e4b162a821fc074720de1610543c]
private def bl_97_1 : List Link := [L 0x946ed10d988c69f068237ad172f4849c060eda2a90f9a507a67f7a842403de24e2d7a70b 777153 10 4, L 0x86f71c1fc358a77b7b8f32262ae23d673cb0588de2da6d1e1117043e0928f908b9057 150679 8 0x470d510b31edb9e269b634d169c160810490c606ec3aadc48d059e24f9b45419f81d58acac8416597e193b656146f38cedfad13822156ce97cf3d4ea9a82cd338408dca1708, L 0xd29c11e7db8e0711ac9beeaeba999d0aaff77b24428a482e6445fe5104e46940741 0xe84d2ae355d 17 0x30069a728a107782bb0cb68f61a9a3ce4976d4e7220d1d82d6d22aef32ab796d008ed26db0acc1cbaa1d622a7d4e0d6995f8a7791b69b15ca2ed467c0311c24d332725b, L 0xecb17910a82825560be297ef9b3b71039b91ea7f1265a8e7a909e00147c6da 0x15cdb2 8 0x6f274d36bc545e7c294e7a571cff9ae859e912b53e47dc55a3bf4aede76e9b0cbe5adb73335c315dcb704e91c9885b34a55ab509cbc20fea853868c351c, L 0x25308ed8b9d752498f09937c77a2145461383a1b0fca2fb9842aec4f911d 170177 16 0x165867f0f33804d5e2e0ab258691c059a0245f3a302fe6796d7643bac068599a7d4282b9aeaec5bf99f75b17663c522d75ab3a1c67ed253beed5bfe, L 0x1e9a0914ba7eb24b13dadbede96213774adb23865c58fdf533a5f47592 7936 17 0x83df56bbe7b0175804eda47fa3c9e791ec8873aaba48eabf5193b16e10781fa28b0e2cb97a9e65d66c3691f1f7f97e45cbfeb2f27b4669f2c9, L 0x320ff4eef6b09a376cf602b7a2b385b319a4271b81d84c178b3eed56 368712 24 0x73a4230279934f036760bd5e33d7d7dc97b83c061154400dd8b04df43aed3465c249ad6e1fdfcc0c6625eaf9425917a1403526b10987526, L 0x25ef25ce1230a806c0a2f2bcde59a25fe049f058a6268fb3facc7b 5261 9 0x2b6be1d8214034a4523edbafda9b1e88d6b17e3938bf7c4d7f5f1b7196dac11b0175c478922aedf545504f75f1e7a97f1c63afa322]
private def bl_97_2 : List Link := [L 0x86600dd1f7993f8c5086314feb3851558298b41452d84a4b6831 178713 26 2, L 0x51283d98894f810a4ce9ec9138bb5dd908021d6e66cb2af1b4 43524 10 1, L 0x56c0d96bfa6908a833b033d7ade59afff7818fe9af9b8830 168796 10 1, L 0x144c0c9ad5ed3be3cac7bcb430ab34106f3aaa2e94710b 1603 43 9, L 0x18e4fb7dff8da17d64e1719173191d9ba422d3804e554 0x2221a3f21a 12 2, L 0x43ac41fb69ddcaff595634adca618329e3342df2 0xf7cfe4 52 1, L 0x4160bbe634d0501736499fef1b17ae3d94cee 0x2bd974 16 0x30f7cffedb5228eeb54989b7eac4f33b7bfe32d09107acf1738f4fe7c46e583c864a8dfcd, L 0x63d6f1c2b45129de77bbaf423c646faef0 346 13 3]
private def bl_97_3 : List Link := [L 0x8f156501cdc6dd311b4e38083dee099c2 249212 9 0x4ebebc54ad541ee7e81d63a0237816a1611797d27e48f3afae2610eb5ffcb8d9a, L 0xd1380d0944e5303cb132319247f559 0x1d05e9ad7 9 0x530a5329d94aa2fb03af3dc3803222232cb7681e8c018bd0875450575e8c2, L 0x328f7dabe7511e8ff660a2085e 2 8 0xdafe716c811539021668140985e215517b86d9ad83a7a1a6b70b, L 0x268ff0a6162b613c79693c0b8e2 673700 29 1, L 0x515cd327fdd2c6a5c4ad7d06 0xdf25d74 21 1, L 0x58a5d64613ce72f86975 0x17cc07 18 4, L 0xa8b3af3cbc215d34e0 993676 9 0x14444a12d773c8b042f021c9f9512af63e09, L 0x17a12b4d39a157aa 0xb1963eb330 11 1]
private def bl_97_4 : List Link := [L 0x336e42d736d 17521 11 2, L 0x477d836a5 0x28f3291 17 0x5dfa257a96dd5b12b]
private def bl_98_0 : List Link := [L 0x30ab8b0b0d5ca1b66447b9cc522978a8c4a04844499632974915e40c31d21332bdd64b7ad687da194b731c7920 202050 53 11, L 0x849ba1e3cba74338f08d08e70e9f4e1b12597579959c3918438e3e18b6e71e528175b639fc8ba4987d48ec0 2 17 0x67366a44ad30d5fdb43ca31c4ad6765a73269f133653e7668970476bbcd4c15e7aed0c97dd0bcd22dd75fad52fc1319b9e085bc746f47d9dcddbc0129edd388350c867ebb527faa5dc79dd59419720a010977941c34e4e, L 0x1920ba534d6843729bb8b99b76e2fbca6732b5c3b343db8541037b5cd8d371d6fa042230bce0e4a715dddeb 0x2068073dbb8bf5e5f19ce49 32 0x31e3054af6fcdf4dd31de74a7a0b5afa1c5ad1c9f940144ef9880e4c105c6813b5c04fa7fa83c5447e5bb27852382d3f6d98269b622723a602a2bdd0bbf7e285713148593f39fbd377098d97c32ef98c40cf2803f2c0f1, L 0x2617e471cde0b4900c960dc497019bb340cabbc06ea7be01d7d10f8d55846d99c37e5f536eae 0x33cf50 33 0x1ed013b06946b29213f3eb5c6752e732fff278800c192f3e16df467a068cc94f1abdf0495d5473610ad1d51802dc298fabdf0c19a041f599b3b89618f7d8f4f8b8e8517f64d013ef55520f53, L 0x1d81691e3c7a768e0eaaefd621f56fefda840fb08e406b380cf1676189a0c8359accf63ce0 0x35d10eaf8 17 0x3000b3d1cec2c39f0153a03ee5cb894ba6d20897755b8dc97c0fed4c535ba6f8c3dc23913e18e003c8ee5203a3be493ec74c465ed8902b534b3572fbd2b73f3857d0eca243ea34f01d, L 0xec29b4c378eef19c2e042679131301944e750b71de7b7a9822ad73caa48d0d2e3224d 0x10f04f7 24 0x244242904cb0844e5d370444da51d679ebfaaa11a42f0fbf05eba203e4afa5a3e75d161218cb48d19a210d89d1218804a820b7d849b69c5564255b3d3bbfbbca172a89d6d8]
private def bl_98_1 : List Link := [L 0x15a5048bab6ec83bab3f0f3ee732e1463cff3f6dbaa83ad23717da5fb93346fbc7 0x4559a3 9 0x86573d2121662ff8da96988d0d0a87519bd938458ea5628b69def459097b7f62077226f9531861e92eebbb7e1f22d1308f0f7f2808cb5d43fa68a0ce8f4aa1ded16, L 0x172bfa047eb756686c1f28d3caf3ceb65717092d1fb8ba8be03857e8a98b5c2e 953744 9 0x9dd4f73d3e858b3212b650e060c3abe504c395b8ff5f20dc41869991c4160dccd7691152ae7e990724a789218b77b5e9ca35fd3f0e7f527f785aacf795cfb3, L 0x824c2a36f927997f1a349a68073b14fc80d2b89382aa6bb867d747133da06 146 9 0x36af411c1fdcc468fe75bcdac806b29fd07c798c8c731354d0123762ebb84b1512e4d494ab8142291a90edbe4a01cc58296b759e97e7d7a3a4ee5e9b2, L 0xb2f68eb933e86a22c545e3a4dbf61a76a2009f4b3c68c991c2c42782887a 0xe213d74 25 0x1eda7af57369468c2248bd07e84a34e8b5a59f86480977c01a9f313d852b6f60b721ae6285a17cbf7987da7e563026d8047c8e173b895531cbbf9c70, L 0x51cd94b0aace71e2bc6297de99f5df0f3177a97c84b2df4c574ea83e 0x1a2b9970 51 1, L 0x6062ff22952df51db55e21cee5690f6e17db6b8b3bcdffb76941d 385 41 0x2485162db439a70abd8cc389bb426a4f4ba1cef6a9b0ac1d47806648b63bcfdb12cc979a42aa49a82be6185e01b7681832911108e, L 0x5b96ef20576f7ba29350c9be0da213e55721c092f73e0b0261fd 0x87698f 8 0x5055cb371d8a1339b09baaa3551d7e9a726257d67feea0eca53c85b6502b5f48b4ebf8b3e0635bb45857fae9d4db6ae6a8533a0, L 0x9f59e8f0dd43d6337068cd87d547266cb5b69e1416eeba2aa 237376 26 1]
private def bl_98_2 : List Link := [L 0x57a6d78f0765fb74a3029fe2e7e8a88a61f5049f6763e0c 38018 13 2, L 0x71f3489faa539237914074060b164e1cea1c1c6be917c 0x13474e 65 0x1bf33615052321f3dfddff35a7292933986e835785c60fe7ef35eae6dfa7a8a9692a00c1dc3739ce44378fe67, L 0x14f4d22b145b6e99919fd64f14bb5f08d5aa3b86ef2 186534 16 0x79ba22dd6d3713145166f6ca45d2909904f7fd35443a4a45b775b440ce07713d19251af9c8231edf791c, L 0x72b31f62faf19cd5a6f3df2a830a01608f15cc38 0x80f68510c 11 1, L 0x53d7a72bf4a3fa8977ec7ca047de2ca88b18 0x4ff8f86a730c 11 1, L 0x6312b308d07e64a8aeced7241fcde8 0x31042474 8 0xaee4bbcdf6137662cfd023d411f853781df28fef19eb155211638ca2f64, L 0x125c1e64b6b03bf20e7e9f5060e 403726 25 0x5455ebd592cf9f20286bdc9d9b51a94f0b412cb1bf93efc66ff9, L 0x72a797db36d065691a212e60 0x1205aa39c 49 0x117d08dd27383cd93a091109abfe782dab081b74086c1a72]
private def bl_98_3 : List Link := [L 0x5cb9ff4283c6894b3b01 654443 9 0x33ee27dbd003302873ac2cb67e68a16d894792a, L 0x1d7c8ee1831ba658ba 0x34d1af62 8 0xfc02b36fb35a728184dd9f647d143305b1, L 0x5eb12a42a00f1d 0x62873b 10 4, L 0x4f7fd93f0ef 777913 11 3, L 0x284ea35ab 0x38bb15 27 2]
private def bl_99_0 : List Link := [L 0x2c4f1779afbd154f1dcffb9004d14b1c8c0413d170775ad4bffb0f1ca3f480fddc63428acbaa87f8c64c7d981f33e973c028effdebc6 0x257bb74 8 0xa9f26c6bf51e387d4abbf2fc9d5f39b7c6d10d8414da228df492c036a05349124142a4e314732afb8304b735b0fb36f628242bfb88c9cbcda5ffbe2857bd3b1a071d82e779ebe4a3d29a1877d9e1ac44f4b1b3ce65746e7f5bb139c1b74ae24bd41c4f0ca7b0b69fb26f76, L 0x195d518316d454564106146d4639b4bd8318ddb5a0a6cd98e1540e8ddfae15b797166e1831f8d5e8fb6778ab8427cc59d990ee69d 29757 43 4, L 0x1e556c0e264a3ef2211db6319425b29811ff848289d7d1a542aa4c479ae75fe05a5d5dffaef4b25e6478af0b26e960bef54585b 25 32 0x1263a6d98ab1b753dca30130889fd0be8da6c247d6af5dd8430b1e91aa131d6f58f22a73ac47a76ec439cbfd144421f27c22a3199953d1dc8c86f17fd5f21f7e6a64cdec519c0411720f2ebb9fc5166dcbab5d5bd830e86c599deb37833cecdd0671182ba6704, L 0x49312f20f8d21b4d72cb22a7e5c592b5468c15aca33794a5612fdc935cc86df48791419df787146ba67a9fa6d4f21832a593ab 27177 9 0x590b8b091458d251a0965db73c6dba8702434f1a2179387435f2bd9de9b76ba4990b4ff9bf632fab11efd369bf9b79978209592683c76db6b0cadfb73fe3e7a5957663f873907e94fd200b7b431131c12675d0bcc2ddd91e8a79a8b1aabb0c448b1983def55, L 0xe21f0f06c67af68f351cba2b558c600f53ed7e52cfb329da058d5a79a566c0eceec62fe2ec082de4fe0c005bd9afd4865b4e 0x23363c22 17 0x10294fa30bf8888c5b178bcab5fb4f72d49236099ac71694a1e6466fad6834147b4c41f942a5b531250e868b09a199eba0531cea68d9b959863ec4b66770f93865dceb5a679327a65c4b0357b1bc1a242d1de1da61bed5e35050f51fa0bfb937d856052a, L 0x1d803651e16d037638412e4c5e264de8de08a0316375592b292cda4161cec60334a2ab61504a23890873f6520cee108ca 0x1bfe9eb5ceab4 29 1]
private def bl_99_1 : List Link := [L 0x161e133323b2af3e9fb68bb4a657accdc3ba80764c3335abd938601b074e64d598a56703431b722fdd38ed3e72e 789936 25 0xad8148ac1eecc9bf9890aa348ead3fbd4ad3283da8db12f6c568db9c5bf0b1b257d78f81ef7e5c25382e8fdf3c42c3c459ede7433916452061a38b92a831958e603261e7a221d32f377bca9b71e5fd63efa77e582c122edbb3aa, L 0x66c1cbe9bf139d5f7daa4c9753ea9d7d0d08229fa7f6bab55020cea4e44c674562be24edc31eef53109da7c 2258 12 2, L 0x27739f0f05b9c3c9063d9110dad616867e9cd4899ef06697982bc39f7a4e8d0bf42cbdf193c7f17ed6e1412 0x1f7484 33 0x19ea18eb854748cef482cd9ef4b17b65c109fb1505ab88d9c946ebda1a6912c86d46cf1ad0cb0e15241270640cec6fd59f9d20f28cafb23ac3340392e4f9108a716d35a6b5d560cf2f9cf9a8f4ad3a0d93a6f64232484, L 0x23caaec7ddce670316c946b9ab526bfcdbd0e07e50b8c51331f9874f259674d3b4552d18245455690679 0x25d479 10 5, L 0x9cd05c63bd5ec7008e2a69788019ac5a5af7f336e509270a8c3ced7548c3ec11131e41fbb58679166 0x787710 8 0x5595bba702f0378991aba802675db03b45338059e5170a2982dc255ff37c58dc05c4a485dc90016c8d4426da0e8006959fc2a7ed54246d8e385917ff21866535ad07c81ff673c3cf74c15ab01ad5510e37, L 0x9ad785afe2519602048a928016bc8dbd1537ab9c2c4397ca1f9a28ec08205ff8cd15050247fdb8 0x177358 9 0x3c3ef6803a084ebaf00bafd759b1b7f34db66d0d6c3013d8294cda3cc4be8c1cf309dcd1a83de3b4829a29c6b69cd377d12c12ac5175c252104c4b799033fdf583b7ff5061f6898098a054fb2013]
private def bl_99_2 : List Link := [L 0x6743b5032110f2b012a58dda44869b073cfeb3ed6e5809007fa4bf439eb9a4ec3258a3537fb5 554337 9 0x677f11ef41d4da161be4142bb913e6f3a0f34fb2f922008bdb3e63f54f503360b55ff4a2f0147d6e9377efbaf462b3188bfcdddb82c2fd3d5453d0a54198cde4c2a4e192c3bceb1733e2968, L 0x228400647baa578a2971ab1abe23895a119f35c3e9c786370dbd40466518c1be24d8a8708e 0x29a279a464840 25 0xae839fb9ebce28137facb9919be62513ff5a798cf797f78932d7992b58a6342efc438cdb730c19733c29c0f2c9304e264ca12897ea4a729cc2b214c42c7ee118a66c654a664bd44912, L 0x14b2ba606cbd1fadc714c3f72cce98a4d893a422815570e7d3595b4872c48c1a95ea 0x9f416193c 9 0x726d3f845a055fb5d0ea9de69f94f37567889210165099f10e7727090f50605614ba3b15256db61aeba955dd5cbbb1566ae93ce7b6ae9851d91992522726508d539a4c, L 0x6fde33e04cdcf9800ce1e9eb3e800dd736ba2e6d4d728a83640a31a601ff436 0x82fef59d6c 9 0x4dedf0cca8ac4e27282bbda8fff78c513b986d46822e08520a57bd28b083b946fa7c6a7b8732b2a04d8c4b8947fac39b28f65dbbfd2539a519ffeee8e9e53, L 0x98cebed13dabb6fab7a3fb2052405dc2cd66434317fdc0fe1844a6eff7 5793 9 0xc3cd31453b4087934a6377896128c63fabef628c4a1e3dfe06d0d73c9a37bc749d54f0e90c734783d2d004ab9a6d12c65ac4eb4fd8e21600718, L 0x4ad57ea0cd564e8d828368fb30225bdd2ceb373cd8a1ba65c542d1b9 0x3c5a4e40edb 9 0x83ff36ad3b886be0288f0cd64891d935f37cfc32b4c14b0bb560230731fdefe08bdaf6b83b4c2ac2991b933d6e5a3d253b13f2e8eb7434a4, L 0x34aad0330a91f7c66565730d9c20afa48a277ea37b632a004ea 0x29efecf06d0 9 0xa1e1e2cd8aa15fe53c23ab202a845d2a97593f861ddbf64ffab71a71437652a5612d9125d37621860a36efe0e2edec51c68de, L 0xa757a784300cea789b5df67fdb3473aa604a8e0d0b652a 219748 8 0x7b82dc3dfd109ef8a75103220bf38cd3b0c653c5188ceac0bff31ce4e2ddd322f1438a97ff01c44501f90478547]
private def bl_99_3 : List Link := [L 0x2f6a631d794f20067c007341d7c80ca0443fd4a0b393 0x7609e3 9 0x3ba688941f04cd7e783d58e5530b72357aeb9c1995b30b962c0eb56402fadfeb4ac6dd7c0e6a8ad74a8b99f, L 0x79c68061ad892b8e2198c76ab94f4dd8c8a6815aa 0x12cbf5b44 21 1, L 0x7bf86180ac8dee0ad770706be08addb1bd4ba 879424 34 1, L 0x21e74956d8a0c53759641ca9db27b6b1924 167580 8 0xd5997c91aecf286d617999b380de05687d60f7aa6c33ec6e2e47d48062ad78a36976, L 0x8e66da2d29bdf78294eb62dfef522fde 0x824f5f263708a 9 0x5ebc755192d01ae82c5d6cbb0e1a21478aad4814111e82089aeffcacd1b09eef, L 0x3ccceb79c5910559d0261c7386 221708 8 0x8737f9dc925c76028e021d8c80aed6bd5b1dcc8cf27e7a975e5, L 0x1fc54b8daab833be7a228498 0x18f344a8128 8 0x3f7b5ed6a58e13a20da6de509e3cda14c0eb2d73061930e, L 0x2076001ed139a0ead1e 265480 8 0xafc2e26e430eb25241374519bd8809f18e13]
private def bl_99_4 : List Link := [L 0x18e1126b1f6230462 332612 28 1, L 0xb4a3c34a1cf4a8 14450 13 3, L 0xff6e55cc08c5 64233 11 2, L 0x185c649f074 0x48a9cf404 10 1]
private def bl_100_0 : List Link := [L 0x8a5a807db21786d9bddf7e61a8081a6a04384b8f1dc775b5e34ed3b27f42b38f930c0341d7a73699b02b81a7b25b1fe9fecfab199e934ce710950f859831aa44e 0x1cea444 16 0x2ecad6a00e6fe2747d1971f1fbe50ffab8747b79e174975b466c8858031fa806060e15cf363d74ade6a9a9068c7e2155e6084a161e26ae3a79e5ebd421f3b54d56df0f2a93a8a695e6c56917baf4b90ac90799561b24586c24a674bd50e87b446899bc5d0543dd5d5ea4a5fe145a1e0792e51a893f5b6da9f743d7c000025fecc3a, L 0x1113198c68ab8a90b8a50a666de96410c0ee866dd0b874a13777728bdd0e85d8ef1530861f6cb2c35b299a51bd4eb690a6236c4d1cd461107e92cf209c4704d 0xa8961447f 8 0xee9b1d6260d4d718113f608e8971e00f66194b7a0d71ef0fcd10248d836e6440a2d1be546836a1ee0c817f60a43c5e86d0fa090ff168c5b41fa7525588145fe2e0502ee0a6d1527d15e46eb7ef961bb2d05c02ad92fa1ff34a06f5428e553a564d6c4ec91c76c4d4d8b7a4fb1e7bca8d63b1e48dd997d3aca5f84840ec4a, L 0xe1fa45dd5e59bee3e254b89d17f28bc659bf8b6cbc5b3d965d19aace1767306d0c8a065e188489aa218a574c9cdea14afe3cf21806cef9e776a978c2ca 0x2033aa4e1876932e4c49a 16 0x1d43643d8b488c5986c36ee29437faac62d115d189ce5eaa2fd144c88c523740536cfd8da47dc9ae56ae8024f3e43f8f9dab39daabd6b364011d64f14f380d6f1e884e92526426a2a603521064ecdae1271a3e123036d8dfc0f8cacce6866f977793a69a395e674eddd689d57b5361ce793c5bf3fe18c98370d3, L 0xa4573c9003aea11af8ce5b71248a3f5c20af43badf2e80a146d53b34100bd64dc2a3147bb4117f4198ce6a9aeb70d71993d528f9a17ac23f 13319 17 0x16543e94118a9346336ec25762ba6c779295ee2e9979e89d405fd7390b3485397598ed64c9fe77ac0cfaefd3521306a5b27cc3b389c4680c231b9978471c276ce9421e2f81e282a7cd93c6492485d8be7223d921892f8c49a5c097bca8342c8edcae40b9fb52076c4d12d520f9b1bc79, L 0x121751600d1a2a62b2dfbdd6a768dc64e9e6d92300acc1e3d7896f9e483a13d4996da81a12ee38a6d51c46d8588b5e877b3451afa3ca7fd 4867 58 4, L 0x4ebbca29748fa654ab8168198ef03f8d33642b4b23e3b7af91984ffdc3f066c4fe18876cd707a67b8d75c0a07429c4aae5fac8ff1d7b5 0x10df51 16 0x25b96ffdf9bab89d1cb9fe20d394c8a708e18049ba7b1026f45d63a2c7f227e8640403aea5b88f28b53e0d7402a28d685210cf2672942bf8f7add5f8679a2588330d04eb0ff1058c411bdf2be4ddae9efcdbea4079ff8fce7695c23a80e17f0239bdeb93c5775f84a20cc103]
private def bl_100_1 : List Link := [L 0x2ce97bd3719377da1a28cfe27e331d1d3ac71ed6fd761228b9d20809c4e94c056df473fba01585e9e6db8333a7c1b58aed81e89538 0x76f9cd0 9 0x494ecfc6bd09dbd928bbc91e81ffd3b888bcc3db1d6e80f4f7d958fae19846904944791bfe72985856a522c45b9d6ce4bb36e268e564f801c46bfa112bc3a45ec11c0648c0f56261a6377c73157dbc3b676427a50e43f8888b0dc4632aefb131f9a44202027830c359b8, L 0x770daad6f96af0fe5af6479a96ccd50f64ac642b9dada2b969a4027667332c2ad6b47f00a897d55123b4eb397b6e652a10ba517 0x229a65a880fca5 32 0x1cff88098e44fb1b8e64b3d18b6c3ff7e54bfb1453a461beaa4c5e76dbf44a5d730ecfb89f24ca4fece05239cd696f005cfb03698a78073057573c5af99ce77a54fe52f6e794091420687bca54ef2d62d31065817595e69a855b337c45dc964bd118e7f8ef379, L 0xb0fb735e96240ce012901bbdb828fd85c78e1b6856b53148cec74c7a232346e9fa4291b3d41b22e00de5db7ad62acc95 209 25 0x633b5c156709322aea3b055435db29df6d4c12a06fd36596cde8e2244c64aa23c8c5c1e7324fd4a48fa708f042905faa403d664f053258900fde84a2d9af560220e67592a7d1ca1e53069c89a0ade0a0fa9207b6256c0ed918c9b8400ebddabc, L 0x15888bd2f02fcd891c49b797dbbac8d4cd2892eaf0a3700b62a062c294912bf60eb05b214dd7a95a076b283f0ecc8af0 0x24c38484b4 25 0xc3d91918f0271a6d7f8db96f72c415db7b5f4ad1e3b2bc8e5c219a1087697d47e8a5ac2b2a28a93a2eadda15be4fba9db2f0255b8d42afea885033eff893183eb95cfacd762831ad8f32abaa0639865ee5cb776ac4e2fa6aac76d708503b4, L 0x3a746616135142d121f1f5deadec873b9517ea146789790919aed3643419a9db61ad6ec8bf971434978830d3e38 431608 16 0x5ea90d774a418ee32d25bd540a307e86e3b4d537078def2bcad9fcb4aee0c244cffdce2aa33b687510a7f18edf0edb192a4ed238b1dafcf5aa156661d4434f6ad1585585bfa3b528452ce3e258b16c663f63e6dba79a320564cc, L 0x16e1d2142317860b1fd3005686bc8d4e7957a7aa4cfd3f5cd5af07d9cc377e0d73d7343c738407f4156aa98fe 712 17 0x7ce86ce3903baee0cb93169519a4b109520cfccd7ee3e26d38e4df6c458076d29e641412a7b96b1712fbd41718a516167de31005ae5af7d9f5a2b4c4d378128a8dcb1a2cf2b9bcb16421de8554a8e2faba9b0ab8e86abfdd]
private def bl_100_2 : List Link := [L 0x1811a39e50c6160c427af0addc0972eb49c5a5b8d6ee378b704cc87997f1663fecb05e4ab835f8ad019ef75 6329 32 0x2b8e03048d1f2e57e434a1c3b71e9d5845a4461069941b081f17f95f5d4acd893faf283765ad52eb6a4603ce7c4196a0fcafe6123db8d9ac050f411ca86d3777a36c1e77732dde7c00874e11a3d6760255b84de4159521, L 0x201132233f16b79d390bf6569fb0ac25a8bdad674ff8c155f88f023a36baa0bcae6a4526cb59792577c788 5426 13 3, L 0x7404f807aa6eb6e0474f677c4635952a81083524901807a59da9d906c727a13e547633642a5885dd0bf2 0xbe19eb5b78 8 0x12bdb96c53fe9e76d1fa1293265ff1076d84633d4827d8eedfbd70c57432e5c093fa61993d3b99c32e305df03ac5431f74c2b62696a3e8a0d36a471c3648e2b37b476f3c4db9059c7af4028ffec377c2ea4ef988, L 0x45e451496f46b9deb8c9f22099ce974cbc2511f25da59333a09bf3b89550b3bdba996dd4c15e26b 0x27c90935f 8 0x1a0a51f050718051089c96099017dc1dbc9c594dac09710e6d41f23b6aa9a3c046d741614002713db470d56d9459c965ba368912f6e168b13fd6ee3648874525770f386756460c3e6f2c1523ab87ae, L 0x104eb4558a0677e6d8125af4238c343b78fcf7bde20e8e5168ffb0058f9eee8e50889dbd8ae 18 17 0xad0b8b6c603a11c35372832e620f3093348749e8877c22ecad607df385c1298d13fb81cbe839dfccb5785145dcdd93b303a96525fe81efa787a51561c58bab42dddba0fe33d541a6672b, L 0x16c780ab7e2d3f3813f122ad0020448e176e86c66914c96354f39f3a24ef3a9ee05d163070c 0x58248c4 16 0x837442b0dca6775392ad3e7baf817df3652c55c05a907e7e6e3059a10de595f2431e1e41084f9c9e4d8ebe42f0968f44e7915eae31faa90fbee86d825cea65b580d597988fabe9fb05db]
private def bl_100_3 : List Link := [L 0xafc86b29effe1db1c974f746bf60f4d07fc17402d5a94c863d939c56b0804b3c22aefb6 0x9217f4 8 0x92ce80811553eeb42d56e512f85849eb14f7c802ffc964f087bbb9572e88d9b544e51acd58fce0b7aba10ca79f4d9476de8a182fac810a714b677494571a03b739bd99fea24b2, L 0xed4e13951e45b2e3252531fe56afb180511a6f65b7b60dc4d4dab67c0ce4b6374296 0x341e94 8 0x1993ce02e2d7c9b9d088d3a5df9df9106043f75e4b4682e83bf9842a540010436ee7b56638d8c8805a2dec4c291e8c8dcde4174762cc823ebb89860c0111339c83fb1bd, L 0x21ada960e43ff8de39b026a467748b17bed52bd4e37d603fbbf11b460a25b98066 629292 9 0xec64d22813a21b03a486e530863b3328a525c13acb7f1b1cb7da613e2fb976ead1c20594c4905b2776df145376ba3745168fd725f9caffe54e1c63086fb9d41dcd, L 0x6e5eaee4d72b7aeedf9032176cec4177eedd8771ea7d018f4fbb7db5b0d1392 0x55b310 25 0x1a61585e48d14e58879d6e6855b01fc625c821c879db5948680d6c4c86b8be93910f79038ac2d04aa210803e36d666fcf97d8f2c3ed20ef30f6a88790d61e8, L 0x4b5b070f647ece9efbc17bd31f3289a3f60a47793dae836b2da5ca460026 6 9 0x1991667cf0a20547e73e78c2615313bbc637b6766dcafb11e583a07f6f837878958f9828b7b813a36cfd53538fa63665ce69b97c28e029c486ba9e4, L 0x24810c87a4d0032481b272c9134934b66331a6d80acf2b3e05abb81dfc76 0x217dbf0 9 0xe3680c19a466a00d7cc9a2e0c61b8faf0f43ccd5de2725f204ef0d82c110fdf9e5f79cd8b2b89262b63b3233307006af5a63b5c4ce83c851c3c0893, L 0x251bbfd3e617327264fc83bd49603897d4bac0d70a14613fce80652cf 607875 9 0x26c849aa037236aa077b3abfbec9bbbd910db9dcfdab232b3ee664f8b8f2d8e99db0a109107e38295ba13ef27543ee45b284515056e9c815e, L 0x32714f39d5c08762639aa610e63bf884980969f6577d0d549726a1 0xe1a5c5b 17 0xb7a8fa5e882a6c26c7fbfa8dda7715c076c3314c91f74a28ac01fa99fc2acdf8a5b05a54f30eae6b1fa711ab0d6d6fb7ffb267b81c32]
private def bl_100_4 : List Link := [L 0x6de9a955195dd30c7ea34ff1da00e326e06a2176a9857b67154 0x67b0e4 8 0xc236c8f1e7558923ee3a2049580b3e71525ec869e58747158d8176b3922391add1d7b610277a989ca1290cad09a00f582ee47, L 0x989151729b6df7063dc6dc69c9dbabd9e46e55a5923c890c 0xa73c648 24 0xe857a761d052f5d31f481ae3da573ccb5aea5ea7130ab4aad83abe35990d8f1699b975f007a25223d795adcc22eab7c, L 0x295c3b51e72ea2963d82dde6d13f31f1782af6c7c9f0c 257700 17 0x2ba97bbb5985473d4a20f8547d23e480d8b6f8625698d9bfa9b5fcedaf2b9d6a7242d32f70e07cda8c673e9b1, L 0x1d11755ee1f92b8c329fb7528a5821f7a21fee8ff33 0x1a220fb4897 10 4, L 0x13cb40258ad7b00979969d5dcc1be9f3163cfb 0x459e6f5 16 0x7bf0fc2ab3743f0e00c6e3354fe93feb70774021a0515ce7f72b4cddeb22af0635235d44ea, L 0x4c773ef75d1358bde2c9b592c14100c179 5547 10 9, L 0x1ed7010be1a040046e5cec6d38cbadc53 0x200d28def259 17 0xa7614300df84ae6a00d404100e55ebf8a021fa2ae35b8b44f1c39b704c604f8c, L 0x65689feb6c4308c5a79ad47afa8 0x101f0cc 9 0xa31d44271be59b41fa3a7aa63e23587fb035e9c9a6c05e16bc4e0]
private def bl_100_5 : List Link := [L 0x641d2ce08a16a4d60a672c89 7533 42 2, L 0xa5daf1d447dc7ec4975b86 0x228e451d4 8 0x2bf4236f114fd6f555438b692f9fb749218f3150ec42, L 0x7369820bc6c1da5292 0x154b5c 8 0x1459f718e4d9488a6ab61770d8096f25e8cd, L 0x276946c75bae5ba8 52154 76 5, L 0x9f53d9dbf820c 0x4a59278fa 53 2, L 0x1668b4e671 0x20b922b 18 3]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem solved_range : ∀ n : ℕ, 7 ≤ n → n ≤ 100 →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (OeisA217785.polyP n s).Prime := by
  have hterm_7 : polyPAcc 7 12 0 ∈ termPrimes := by decide +kernel
  have hp_7 : Nat.Prime (polyPAcc 7 12 0) := term_ok _ hterm_7
  have hterm_8 : polyPAcc 8 26 0 ∈ termPrimes := by decide +kernel
  have hp_8 : Nat.Prime (polyPAcc 8 26 0) := term_ok _ hterm_8
  have hterm_9 : polyPAcc 9 23 0 ∈ termPrimes := by decide +kernel
  have hp_9 : Nat.Prime (polyPAcc 9 23 0) := term_ok _ hterm_9
  have hterm_10 : polyPAcc 10 30 0 ∈ termPrimes := by decide +kernel
  have hp_10 : Nat.Prime (polyPAcc 10 30 0) := term_ok _ hterm_10
  have hterm_11 : 8318517913 ∈ termPrimes := by decide +kernel
  have hq_11_1 : Nat.Prime 8318517913 := term_ok _ hterm_11
  have hb_11_0 : verifyBlock 0x1efd28299 bl_11_0 (polyPAcc 11 24 0) = true := by decide +kernel
  have hq_11_0 : Nat.Prime (polyPAcc 11 24 0) := block_sound 0x1efd28299 bl_11_0 (polyPAcc 11 24 0) hq_11_1 hb_11_0
  have hp_11 : Nat.Prime (polyPAcc 11 24 0) := hq_11_0
  have hterm_12 : 1705508530489 ∈ termPrimes := by decide +kernel
  have hq_12_1 : Nat.Prime 1705508530489 := term_ok _ hterm_12
  have hb_12_0 : verifyBlock 0x18d183ae939 bl_12_0 (polyPAcc 12 138 0) = true := by decide +kernel
  have hq_12_0 : Nat.Prime (polyPAcc 12 138 0) := block_sound 0x18d183ae939 bl_12_0 (polyPAcc 12 138 0) hq_12_1 hb_12_0
  have hp_12 : Nat.Prime (polyPAcc 12 138 0) := hq_12_0
  have hterm_13 : 229941278311 ∈ termPrimes := by decide +kernel
  have hq_13_1 : Nat.Prime 229941278311 := term_ok _ hterm_13
  have hb_13_0 : verifyBlock 0x3589917667 bl_13_0 (polyPAcc 13 33 0) = true := by decide +kernel
  have hq_13_0 : Nat.Prime (polyPAcc 13 33 0) := block_sound 0x3589917667 bl_13_0 (polyPAcc 13 33 0) hq_13_1 hb_13_0
  have hp_13 : Nat.Prime (polyPAcc 13 33 0) := hq_13_0
  have hterm_14 : 305793572003 ∈ termPrimes := by decide +kernel
  have hq_14_1 : Nat.Prime 305793572003 := term_ok _ hterm_14
  have hb_14_0 : verifyBlock 0x4732b79ca3 bl_14_0 (polyPAcc 14 80 0) = true := by decide +kernel
  have hq_14_0 : Nat.Prime (polyPAcc 14 80 0) := block_sound 0x4732b79ca3 bl_14_0 (polyPAcc 14 80 0) hq_14_1 hb_14_0
  have hp_14 : Nat.Prime (polyPAcc 14 80 0) := hq_14_0
  have hterm_15 : 4573481553929 ∈ termPrimes := by decide +kernel
  have hq_15_1 : Nat.Prime 4573481553929 := term_ok _ hterm_15
  have hb_15_0 : verifyBlock 0x428d8be5009 bl_15_0 (polyPAcc 15 32 0) = true := by decide +kernel
  have hq_15_0 : Nat.Prime (polyPAcc 15 32 0) := block_sound 0x428d8be5009 bl_15_0 (polyPAcc 15 32 0) hq_15_1 hb_15_0
  have hp_15 : Nat.Prime (polyPAcc 15 32 0) := hq_15_0
  have hterm_16 : 283170034143037 ∈ termPrimes := by decide +kernel
  have hq_16_1 : Nat.Prime 283170034143037 := term_ok _ hterm_16
  have hb_16_0 : verifyBlock 0x1018aa94bcf3d bl_16_0 (polyPAcc 16 54 0) = true := by decide +kernel
  have hq_16_0 : Nat.Prime (polyPAcc 16 54 0) := block_sound 0x1018aa94bcf3d bl_16_0 (polyPAcc 16 54 0) hq_16_1 hb_16_0
  have hp_16 : Nat.Prime (polyPAcc 16 54 0) := hq_16_0
  have hterm_17 : 23515121533 ∈ termPrimes := by decide +kernel
  have hq_17_1 : Nat.Prime 23515121533 := term_ok _ hterm_17
  have hb_17_0 : verifyBlock 0x5799c477d bl_17_0 (polyPAcc 17 192 0) = true := by decide +kernel
  have hq_17_0 : Nat.Prime (polyPAcc 17 192 0) := block_sound 0x5799c477d bl_17_0 (polyPAcc 17 192 0) hq_17_1 hb_17_0
  have hp_17 : Nat.Prime (polyPAcc 17 192 0) := hq_17_0
  have hterm_18 : 432392197 ∈ termPrimes := by decide +kernel
  have hq_18_1 : Nat.Prime 432392197 := term_ok _ hterm_18
  have hb_18_0 : verifyBlock 0x19c5c805 bl_18_0 (polyPAcc 18 48 0) = true := by decide +kernel
  have hq_18_0 : Nat.Prime (polyPAcc 18 48 0) := block_sound 0x19c5c805 bl_18_0 (polyPAcc 18 48 0) hq_18_1 hb_18_0
  have hp_18 : Nat.Prime (polyPAcc 18 48 0) := hq_18_0
  have hterm_19 : 150038768779 ∈ termPrimes := by decide +kernel
  have hq_19_1 : Nat.Prime 150038768779 := term_ok _ hterm_19
  have hb_19_0 : verifyBlock 0x22ef01ec8b bl_19_0 (polyPAcc 19 40 0) = true := by decide +kernel
  have hq_19_0 : Nat.Prime (polyPAcc 19 40 0) := block_sound 0x22ef01ec8b bl_19_0 (polyPAcc 19 40 0) hq_19_1 hb_19_0
  have hp_19 : Nat.Prime (polyPAcc 19 40 0) := hq_19_0
  have hterm_20 : 10129619394049 ∈ termPrimes := by decide +kernel
  have hq_20_1 : Nat.Prime 10129619394049 := term_ok _ hterm_20
  have hb_20_0 : verifyBlock 0x9367c5d9e01 bl_20_0 (polyPAcc 20 4500 0) = true := by decide +kernel
  have hq_20_0 : Nat.Prime (polyPAcc 20 4500 0) := block_sound 0x9367c5d9e01 bl_20_0 (polyPAcc 20 4500 0) hq_20_1 hb_20_0
  have hp_20 : Nat.Prime (polyPAcc 20 4500 0) := hq_20_0
  have hterm_21 : 349552950277 ∈ termPrimes := by decide +kernel
  have hq_21_1 : Nat.Prime 349552950277 := term_ok _ hterm_21
  have hb_21_0 : verifyBlock 0x5162fabc05 bl_21_0 (polyPAcc 21 48 0) = true := by decide +kernel
  have hq_21_0 : Nat.Prime (polyPAcc 21 48 0) := block_sound 0x5162fabc05 bl_21_0 (polyPAcc 21 48 0) hq_21_1 hb_21_0
  have hp_21 : Nat.Prime (polyPAcc 21 48 0) := hq_21_0
  have hterm_22 : 18444170191589 ∈ termPrimes := by decide +kernel
  have hq_22_1 : Nat.Prime 18444170191589 := term_ok _ hterm_22
  have hb_22_0 : verifyBlock 0x10c65e3662e5 bl_22_0 (polyPAcc 22 50 0) = true := by decide +kernel
  have hq_22_0 : Nat.Prime (polyPAcc 22 50 0) := block_sound 0x10c65e3662e5 bl_22_0 (polyPAcc 22 50 0) hq_22_1 hb_22_0
  have hp_22 : Nat.Prime (polyPAcc 22 50 0) := hq_22_0
  have hterm_23 : 101468818616629 ∈ termPrimes := by decide +kernel
  have hq_23_1 : Nat.Prime 101468818616629 := term_ok _ hterm_23
  have hb_23_0 : verifyBlock 0x5c490ce3b135 bl_23_0 (polyPAcc 23 192 0) = true := by decide +kernel
  have hq_23_0 : Nat.Prime (polyPAcc 23 192 0) := block_sound 0x5c490ce3b135 bl_23_0 (polyPAcc 23 192 0) hq_23_1 hb_23_0
  have hp_23 : Nat.Prime (polyPAcc 23 192 0) := hq_23_0
  have hterm_24 : 26113948932611 ∈ termPrimes := by decide +kernel
  have hq_24_1 : Nat.Prime 26113948932611 := term_ok _ hterm_24
  have hb_24_0 : verifyBlock 0x17c020a65a03 bl_24_0 (polyPAcc 24 30 0) = true := by decide +kernel
  have hq_24_0 : Nat.Prime (polyPAcc 24 30 0) := block_sound 0x17c020a65a03 bl_24_0 (polyPAcc 24 30 0) hq_24_1 hb_24_0
  have hp_24 : Nat.Prime (polyPAcc 24 30 0) := hq_24_0
  have hterm_25 : 2644195116793 ∈ termPrimes := by decide +kernel
  have hq_25_1 : Nat.Prime 2644195116793 := term_ok _ hterm_25
  have hb_25_0 : verifyBlock 0x267a64f86f9 bl_25_0 (polyPAcc 25 88 0) = true := by decide +kernel
  have hq_25_0 : Nat.Prime (polyPAcc 25 88 0) := block_sound 0x267a64f86f9 bl_25_0 (polyPAcc 25 88 0) hq_25_1 hb_25_0
  have hp_25 : Nat.Prime (polyPAcc 25 88 0) := hq_25_0
  have hterm_26 : 69585483296041 ∈ termPrimes := by decide +kernel
  have hq_26_1 : Nat.Prime 69585483296041 := term_ok _ hterm_26
  have hb_26_0 : verifyBlock 0x3f49a2036d29 bl_26_0 (polyPAcc 26 32 0) = true := by decide +kernel
  have hq_26_0 : Nat.Prime (polyPAcc 26 32 0) := block_sound 0x3f49a2036d29 bl_26_0 (polyPAcc 26 32 0) hq_26_1 hb_26_0
  have hp_26 : Nat.Prime (polyPAcc 26 32 0) := hq_26_0
  have hterm_27 : 864822018037 ∈ termPrimes := by decide +kernel
  have hq_27_1 : Nat.Prime 864822018037 := term_ok _ hterm_27
  have hb_27_0 : verifyBlock 0xc95b68bff5 bl_27_0 (polyPAcc 27 114 0) = true := by decide +kernel
  have hq_27_0 : Nat.Prime (polyPAcc 27 114 0) := block_sound 0xc95b68bff5 bl_27_0 (polyPAcc 27 114 0) hq_27_1 hb_27_0
  have hp_27 : Nat.Prime (polyPAcc 27 114 0) := hq_27_0
  have hterm_28 : 529338049189 ∈ termPrimes := by decide +kernel
  have hq_28_1 : Nat.Prime 529338049189 := term_ok _ hterm_28
  have hb_28_0 : verifyBlock 0x7b3f01a2a5 bl_28_0 (polyPAcc 28 178 0) = true := by decide +kernel
  have hq_28_0 : Nat.Prime (polyPAcc 28 178 0) := block_sound 0x7b3f01a2a5 bl_28_0 (polyPAcc 28 178 0) hq_28_1 hb_28_0
  have hp_28 : Nat.Prime (polyPAcc 28 178 0) := hq_28_0
  have hterm_29 : 771550174231 ∈ termPrimes := by decide +kernel
  have hq_29_1 : Nat.Prime 771550174231 := term_ok _ hterm_29
  have hb_29_0 : verifyBlock 0xb3a3f95c17 bl_29_0 (polyPAcc 29 48 0) = true := by decide +kernel
  have hq_29_0 : Nat.Prime (polyPAcc 29 48 0) := block_sound 0xb3a3f95c17 bl_29_0 (polyPAcc 29 48 0) hq_29_1 hb_29_0
  have hp_29 : Nat.Prime (polyPAcc 29 48 0) := hq_29_0
  have hterm_30 : 1192060421197 ∈ termPrimes := by decide +kernel
  have hq_30_1 : Nat.Prime 1192060421197 := term_ok _ hterm_30
  have hb_30_0 : verifyBlock 0x1158c56844d bl_30_0 (polyPAcc 30 45 0) = true := by decide +kernel
  have hq_30_0 : Nat.Prime (polyPAcc 30 45 0) := block_sound 0x1158c56844d bl_30_0 (polyPAcc 30 45 0) hq_30_1 hb_30_0
  have hp_30 : Nat.Prime (polyPAcc 30 45 0) := hq_30_0
  have hterm_31 : 107132538193 ∈ termPrimes := by decide +kernel
  have hq_31_1 : Nat.Prime 107132538193 := term_ok _ hterm_31
  have hb_31_0 : verifyBlock 0x18f198cd51 bl_31_0 (polyPAcc 31 42 0) = true := by decide +kernel
  have hq_31_0 : Nat.Prime (polyPAcc 31 42 0) := block_sound 0x18f198cd51 bl_31_0 (polyPAcc 31 42 0) hq_31_1 hb_31_0
  have hp_31 : Nat.Prime (polyPAcc 31 42 0) := hq_31_0
  have hterm_32 : 15954200203 ∈ termPrimes := by decide +kernel
  have hq_32_2 : Nat.Prime 15954200203 := term_ok _ hterm_32
  have hb_32_1 : verifyBlock 0x3b6f1c68b bl_32_1 0x39a1cfcd500691692687bd6f71 = true := by decide +kernel
  have hq_32_1 : Nat.Prime 0x39a1cfcd500691692687bd6f71 := block_sound 0x3b6f1c68b bl_32_1 0x39a1cfcd500691692687bd6f71 hq_32_2 hb_32_1
  have hb_32_0 : verifyBlock 0x39a1cfcd500691692687bd6f71 bl_32_0 (polyPAcc 32 356 0) = true := by decide +kernel
  have hq_32_0 : Nat.Prime (polyPAcc 32 356 0) := block_sound 0x39a1cfcd500691692687bd6f71 bl_32_0 (polyPAcc 32 356 0) hq_32_1 hb_32_0
  have hp_32 : Nat.Prime (polyPAcc 32 356 0) := hq_32_0
  have hterm_33 : 12239706041089 ∈ termPrimes := by decide +kernel
  have hq_33_1 : Nat.Prime 12239706041089 := term_ok _ hterm_33
  have hb_33_0 : verifyBlock 0xb21c754ab01 bl_33_0 (polyPAcc 33 41 0) = true := by decide +kernel
  have hq_33_0 : Nat.Prime (polyPAcc 33 41 0) := block_sound 0xb21c754ab01 bl_33_0 (polyPAcc 33 41 0) hq_33_1 hb_33_0
  have hp_33 : Nat.Prime (polyPAcc 33 41 0) := hq_33_0
  have hterm_34 : 429008897 ∈ termPrimes := by decide +kernel
  have hq_34_1 : Nat.Prime 429008897 := term_ok _ hterm_34
  have hb_34_0 : verifyBlock 0x19922801 bl_34_0 (polyPAcc 34 53 0) = true := by decide +kernel
  have hq_34_0 : Nat.Prime (polyPAcc 34 53 0) := block_sound 0x19922801 bl_34_0 (polyPAcc 34 53 0) hq_34_1 hb_34_0
  have hp_34 : Nat.Prime (polyPAcc 34 53 0) := hq_34_0
  have hterm_35 : 10958858059 ∈ termPrimes := by decide +kernel
  have hq_35_2 : Nat.Prime 10958858059 := term_ok _ hterm_35
  have hb_35_1 : verifyBlock 0x28d32e74b bl_35_1 0x19e29d1fa4d2325c0e6d = true := by decide +kernel
  have hq_35_1 : Nat.Prime 0x19e29d1fa4d2325c0e6d := block_sound 0x28d32e74b bl_35_1 0x19e29d1fa4d2325c0e6d hq_35_2 hb_35_1
  have hb_35_0 : verifyBlock 0x19e29d1fa4d2325c0e6d bl_35_0 (polyPAcc 35 138 0) = true := by decide +kernel
  have hq_35_0 : Nat.Prime (polyPAcc 35 138 0) := block_sound 0x19e29d1fa4d2325c0e6d bl_35_0 (polyPAcc 35 138 0) hq_35_1 hb_35_0
  have hp_35 : Nat.Prime (polyPAcc 35 138 0) := hq_35_0
  have hterm_36 : 199731279439 ∈ termPrimes := by decide +kernel
  have hq_36_2 : Nat.Prime 199731279439 := term_ok _ hterm_36
  have hb_36_1 : verifyBlock 0x2e80e9764f bl_36_1 0xf15262839b7a4d9d = true := by decide +kernel
  have hq_36_1 : Nat.Prime 0xf15262839b7a4d9d := block_sound 0x2e80e9764f bl_36_1 0xf15262839b7a4d9d hq_36_2 hb_36_1
  have hb_36_0 : verifyBlock 0xf15262839b7a4d9d bl_36_0 (polyPAcc 36 174 0) = true := by decide +kernel
  have hq_36_0 : Nat.Prime (polyPAcc 36 174 0) := block_sound 0xf15262839b7a4d9d bl_36_0 (polyPAcc 36 174 0) hq_36_1 hb_36_0
  have hp_36 : Nat.Prime (polyPAcc 36 174 0) := hq_36_0
  have hterm_37 : 219926107302823 ∈ termPrimes := by decide +kernel
  have hq_37_1 : Nat.Prime 219926107302823 := term_ok _ hterm_37
  have hb_37_0 : verifyBlock 0xc8058980aba7 bl_37_0 (polyPAcc 37 66 0) = true := by decide +kernel
  have hq_37_0 : Nat.Prime (polyPAcc 37 66 0) := block_sound 0xc8058980aba7 bl_37_0 (polyPAcc 37 66 0) hq_37_1 hb_37_0
  have hp_37 : Nat.Prime (polyPAcc 37 66 0) := hq_37_0
  have hterm_38 : 12722494987 ∈ termPrimes := by decide +kernel
  have hq_38_1 : Nat.Prime 12722494987 := term_ok _ hterm_38
  have hb_38_0 : verifyBlock 0x2f651de0b bl_38_0 (polyPAcc 38 44 0) = true := by decide +kernel
  have hq_38_0 : Nat.Prime (polyPAcc 38 44 0) := block_sound 0x2f651de0b bl_38_0 (polyPAcc 38 44 0) hq_38_1 hb_38_0
  have hp_38 : Nat.Prime (polyPAcc 38 44 0) := hq_38_0
  have hterm_39 : 34640707563829 ∈ termPrimes := by decide +kernel
  have hq_39_2 : Nat.Prime 34640707563829 := term_ok _ hterm_39
  have hb_39_1 : verifyBlock 0x1f816b11b135 bl_39_1 0x1cc2ae7981f97310a1a0c6ce4f49729867ab21c9d2aea1cfdf9 = true := by decide +kernel
  have hq_39_1 : Nat.Prime 0x1cc2ae7981f97310a1a0c6ce4f49729867ab21c9d2aea1cfdf9 := block_sound 0x1f816b11b135 bl_39_1 0x1cc2ae7981f97310a1a0c6ce4f49729867ab21c9d2aea1cfdf9 hq_39_2 hb_39_1
  have hb_39_0 : verifyBlock 0x1cc2ae7981f97310a1a0c6ce4f49729867ab21c9d2aea1cfdf9 bl_39_0 (polyPAcc 39 990 0) = true := by decide +kernel
  have hq_39_0 : Nat.Prime (polyPAcc 39 990 0) := block_sound 0x1cc2ae7981f97310a1a0c6ce4f49729867ab21c9d2aea1cfdf9 bl_39_0 (polyPAcc 39 990 0) hq_39_1 hb_39_0
  have hp_39 : Nat.Prime (polyPAcc 39 990 0) := hq_39_0
  have hterm_40 : 63441965757691 ∈ termPrimes := by decide +kernel
  have hq_40_2 : Nat.Prime 63441965757691 := term_ok _ hterm_40
  have hb_40_1 : verifyBlock 0x39b33bd534fb bl_40_1 0x299f46e06e12335692e07b8a6b059 = true := by decide +kernel
  have hq_40_1 : Nat.Prime 0x299f46e06e12335692e07b8a6b059 := block_sound 0x39b33bd534fb bl_40_1 0x299f46e06e12335692e07b8a6b059 hq_40_2 hb_40_1
  have hb_40_0 : verifyBlock 0x299f46e06e12335692e07b8a6b059 bl_40_0 (polyPAcc 40 120 0) = true := by decide +kernel
  have hq_40_0 : Nat.Prime (polyPAcc 40 120 0) := block_sound 0x299f46e06e12335692e07b8a6b059 bl_40_0 (polyPAcc 40 120 0) hq_40_1 hb_40_0
  have hp_40 : Nat.Prime (polyPAcc 40 120 0) := hq_40_0
  have hterm_41 : 46775381137 ∈ termPrimes := by decide +kernel
  have hq_41_2 : Nat.Prime 46775381137 := term_ok _ hterm_41
  have hb_41_1 : verifyBlock 0xae407ac91 bl_41_1 0x470be0cc45d4dd24cd0c859fd1dcf7 = true := by decide +kernel
  have hq_41_1 : Nat.Prime 0x470be0cc45d4dd24cd0c859fd1dcf7 := block_sound 0xae407ac91 bl_41_1 0x470be0cc45d4dd24cd0c859fd1dcf7 hq_41_2 hb_41_1
  have hb_41_0 : verifyBlock 0x470be0cc45d4dd24cd0c859fd1dcf7 bl_41_0 (polyPAcc 41 819 0) = true := by decide +kernel
  have hq_41_0 : Nat.Prime (polyPAcc 41 819 0) := block_sound 0x470be0cc45d4dd24cd0c859fd1dcf7 bl_41_0 (polyPAcc 41 819 0) hq_41_1 hb_41_0
  have hp_41 : Nat.Prime (polyPAcc 41 819 0) := hq_41_0
  have hterm_42 : 6704207751349 ∈ termPrimes := by decide +kernel
  have hq_42_3 : Nat.Prime 6704207751349 := term_ok _ hterm_42
  have hb_42_2 : verifyBlock 0x618f1ebe8b5 bl_42_2 0x116b94da13709a369e083ac47f20bac5113065202b = true := by decide +kernel
  have hq_42_2 : Nat.Prime 0x116b94da13709a369e083ac47f20bac5113065202b := block_sound 0x618f1ebe8b5 bl_42_2 0x116b94da13709a369e083ac47f20bac5113065202b hq_42_3 hb_42_2
  have hb_42_1 : verifyBlock 0x116b94da13709a369e083ac47f20bac5113065202b bl_42_1 0xe71f5503ce5d8b5df092f373dfd68f13e44da16d1e5f87edc3870125e3dd3a41a2ec2b2ebd7705b1 = true := by decide +kernel
  have hq_42_1 : Nat.Prime 0xe71f5503ce5d8b5df092f373dfd68f13e44da16d1e5f87edc3870125e3dd3a41a2ec2b2ebd7705b1 := block_sound 0x116b94da13709a369e083ac47f20bac5113065202b bl_42_1 0xe71f5503ce5d8b5df092f373dfd68f13e44da16d1e5f87edc3870125e3dd3a41a2ec2b2ebd7705b1 hq_42_2 hb_42_1
  have hb_42_0 : verifyBlock 0xe71f5503ce5d8b5df092f373dfd68f13e44da16d1e5f87edc3870125e3dd3a41a2ec2b2ebd7705b1 bl_42_0 (polyPAcc 42 2898 0) = true := by decide +kernel
  have hq_42_0 : Nat.Prime (polyPAcc 42 2898 0) := block_sound 0xe71f5503ce5d8b5df092f373dfd68f13e44da16d1e5f87edc3870125e3dd3a41a2ec2b2ebd7705b1 bl_42_0 (polyPAcc 42 2898 0) hq_42_1 hb_42_0
  have hp_42 : Nat.Prime (polyPAcc 42 2898 0) := hq_42_0
  have hterm_43 : 23851016689 ∈ termPrimes := by decide +kernel
  have hq_43_2 : Nat.Prime 23851016689 := term_ok _ hterm_43
  have hb_43_1 : verifyBlock 0x58da1a1f1 bl_43_1 0x580fc820deec34122e38c79d = true := by decide +kernel
  have hq_43_1 : Nat.Prime 0x580fc820deec34122e38c79d := block_sound 0x58da1a1f1 bl_43_1 0x580fc820deec34122e38c79d hq_43_2 hb_43_1
  have hb_43_0 : verifyBlock 0x580fc820deec34122e38c79d bl_43_0 (polyPAcc 43 112 0) = true := by decide +kernel
  have hq_43_0 : Nat.Prime (polyPAcc 43 112 0) := block_sound 0x580fc820deec34122e38c79d bl_43_0 (polyPAcc 43 112 0) hq_43_1 hb_43_0
  have hp_43 : Nat.Prime (polyPAcc 43 112 0) := hq_43_0
  have hterm_44 : 9014756263 ∈ termPrimes := by decide +kernel
  have hq_44_3 : Nat.Prime 9014756263 := term_ok _ hterm_44
  have hb_44_2 : verifyBlock 0x2195243a7 bl_44_2 0x695f86e2d95da1efadfd = true := by decide +kernel
  have hq_44_2 : Nat.Prime 0x695f86e2d95da1efadfd := block_sound 0x2195243a7 bl_44_2 0x695f86e2d95da1efadfd hq_44_3 hb_44_2
  have hb_44_1 : verifyBlock 0x695f86e2d95da1efadfd bl_44_1 0xd87fe0920cda581eb70081ffcc29f5b01762222d593aed6d0f3e6d44a7c7fa22796bd = true := by decide +kernel
  have hq_44_1 : Nat.Prime 0xd87fe0920cda581eb70081ffcc29f5b01762222d593aed6d0f3e6d44a7c7fa22796bd := block_sound 0x695f86e2d95da1efadfd bl_44_1 0xd87fe0920cda581eb70081ffcc29f5b01762222d593aed6d0f3e6d44a7c7fa22796bd hq_44_2 hb_44_1
  have hb_44_0 : verifyBlock 0xd87fe0920cda581eb70081ffcc29f5b01762222d593aed6d0f3e6d44a7c7fa22796bd bl_44_0 (polyPAcc 44 1052 0) = true := by decide +kernel
  have hq_44_0 : Nat.Prime (polyPAcc 44 1052 0) := block_sound 0xd87fe0920cda581eb70081ffcc29f5b01762222d593aed6d0f3e6d44a7c7fa22796bd bl_44_0 (polyPAcc 44 1052 0) hq_44_1 hb_44_0
  have hp_44 : Nat.Prime (polyPAcc 44 1052 0) := hq_44_0
  have hterm_45 : 1861290722101 ∈ termPrimes := by decide +kernel
  have hq_45_2 : Nat.Prime 1861290722101 := term_ok _ hterm_45
  have hb_45_1 : verifyBlock 0x1b15d928335 bl_45_1 0x23c5d7791142e98ba8a9047cb5ae09 = true := by decide +kernel
  have hq_45_1 : Nat.Prime 0x23c5d7791142e98ba8a9047cb5ae09 := block_sound 0x1b15d928335 bl_45_1 0x23c5d7791142e98ba8a9047cb5ae09 hq_45_2 hb_45_1
  have hb_45_0 : verifyBlock 0x23c5d7791142e98ba8a9047cb5ae09 bl_45_0 (polyPAcc 45 122 0) = true := by decide +kernel
  have hq_45_0 : Nat.Prime (polyPAcc 45 122 0) := block_sound 0x23c5d7791142e98ba8a9047cb5ae09 bl_45_0 (polyPAcc 45 122 0) hq_45_1 hb_45_0
  have hp_45 : Nat.Prime (polyPAcc 45 122 0) := hq_45_0
  have hterm_46 : 4885207069 ∈ termPrimes := by decide +kernel
  have hq_46_3 : Nat.Prime 4885207069 := term_ok _ hterm_46
  have hb_46_2 : verifyBlock 0x1232e581d bl_46_2 0x28d5cc4016355 = true := by decide +kernel
  have hq_46_2 : Nat.Prime 0x28d5cc4016355 := block_sound 0x1232e581d bl_46_2 0x28d5cc4016355 hq_46_3 hb_46_2
  have hb_46_1 : verifyBlock 0x28d5cc4016355 bl_46_1 0x6c5f66ef0f1b090b609a05a9e3fd5d2d8b810122693ce7 = true := by decide +kernel
  have hq_46_1 : Nat.Prime 0x6c5f66ef0f1b090b609a05a9e3fd5d2d8b810122693ce7 := block_sound 0x28d5cc4016355 bl_46_1 0x6c5f66ef0f1b090b609a05a9e3fd5d2d8b810122693ce7 hq_46_2 hb_46_1
  have hb_46_0 : verifyBlock 0x6c5f66ef0f1b090b609a05a9e3fd5d2d8b810122693ce7 bl_46_0 (polyPAcc 46 164 0) = true := by decide +kernel
  have hq_46_0 : Nat.Prime (polyPAcc 46 164 0) := block_sound 0x6c5f66ef0f1b090b609a05a9e3fd5d2d8b810122693ce7 bl_46_0 (polyPAcc 46 164 0) hq_46_1 hb_46_0
  have hp_46 : Nat.Prime (polyPAcc 46 164 0) := hq_46_0
  have hterm_47 : 38942576970403 ∈ termPrimes := by decide +kernel
  have hq_47_2 : Nat.Prime 38942576970403 := term_ok _ hterm_47
  have hb_47_1 : verifyBlock 0x236b06778aa3 bl_47_1 0x143dd27693db840f4394d3a22d4a45289 = true := by decide +kernel
  have hq_47_1 : Nat.Prime 0x143dd27693db840f4394d3a22d4a45289 := block_sound 0x236b06778aa3 bl_47_1 0x143dd27693db840f4394d3a22d4a45289 hq_47_2 hb_47_1
  have hb_47_0 : verifyBlock 0x143dd27693db840f4394d3a22d4a45289 bl_47_0 (polyPAcc 47 132 0) = true := by decide +kernel
  have hq_47_0 : Nat.Prime (polyPAcc 47 132 0) := block_sound 0x143dd27693db840f4394d3a22d4a45289 bl_47_0 (polyPAcc 47 132 0) hq_47_1 hb_47_0
  have hp_47 : Nat.Prime (polyPAcc 47 132 0) := hq_47_0
  have hterm_48 : 6199056636349 ∈ termPrimes := by decide +kernel
  have hq_48_2 : Nat.Prime 6199056636349 := term_ok _ hterm_48
  have hb_48_1 : verifyBlock 0x5a3549199bd bl_48_1 0x4478d8040e385c01b5e7429b = true := by decide +kernel
  have hq_48_1 : Nat.Prime 0x4478d8040e385c01b5e7429b := block_sound 0x5a3549199bd bl_48_1 0x4478d8040e385c01b5e7429b hq_48_2 hb_48_1
  have hb_48_0 : verifyBlock 0x4478d8040e385c01b5e7429b bl_48_0 (polyPAcc 48 108 0) = true := by decide +kernel
  have hq_48_0 : Nat.Prime (polyPAcc 48 108 0) := block_sound 0x4478d8040e385c01b5e7429b bl_48_0 (polyPAcc 48 108 0) hq_48_1 hb_48_0
  have hp_48 : Nat.Prime (polyPAcc 48 108 0) := hq_48_0
  have hterm_49 : 26764448204101 ∈ termPrimes := by decide +kernel
  have hq_49_2 : Nat.Prime 26764448204101 := term_ok _ hterm_49
  have hb_49_1 : verifyBlock 0x1857956d8545 bl_49_1 0x14c96aea2e98286afded830a9973f = true := by decide +kernel
  have hq_49_1 : Nat.Prime 0x14c96aea2e98286afded830a9973f := block_sound 0x1857956d8545 bl_49_1 0x14c96aea2e98286afded830a9973f hq_49_2 hb_49_1
  have hb_49_0 : verifyBlock 0x14c96aea2e98286afded830a9973f bl_49_0 (polyPAcc 49 77 0) = true := by decide +kernel
  have hq_49_0 : Nat.Prime (polyPAcc 49 77 0) := block_sound 0x14c96aea2e98286afded830a9973f bl_49_0 (polyPAcc 49 77 0) hq_49_1 hb_49_0
  have hp_49 : Nat.Prime (polyPAcc 49 77 0) := hq_49_0
  have hterm_50 : 181365896717 ∈ termPrimes := by decide +kernel
  have hq_50_3 : Nat.Prime 181365896717 := term_ok _ hterm_50
  have hb_50_2 : verifyBlock 0x2a3a3ff60d bl_50_2 0x2f7859601a609f0cc5c180a2149 = true := by decide +kernel
  have hq_50_2 : Nat.Prime 0x2f7859601a609f0cc5c180a2149 := block_sound 0x2a3a3ff60d bl_50_2 0x2f7859601a609f0cc5c180a2149 hq_50_3 hb_50_2
  have hb_50_1 : verifyBlock 0x2f7859601a609f0cc5c180a2149 bl_50_1 0x11e30e6f21c092b8408659bda01933d8dc18dad7f98ea659cd4f5abcc2544cff585 = true := by decide +kernel
  have hq_50_1 : Nat.Prime 0x11e30e6f21c092b8408659bda01933d8dc18dad7f98ea659cd4f5abcc2544cff585 := block_sound 0x2f7859601a609f0cc5c180a2149 bl_50_1 0x11e30e6f21c092b8408659bda01933d8dc18dad7f98ea659cd4f5abcc2544cff585 hq_50_2 hb_50_1
  have hb_50_0 : verifyBlock 0x11e30e6f21c092b8408659bda01933d8dc18dad7f98ea659cd4f5abcc2544cff585 bl_50_0 (polyPAcc 50 540 0) = true := by decide +kernel
  have hq_50_0 : Nat.Prime (polyPAcc 50 540 0) := block_sound 0x11e30e6f21c092b8408659bda01933d8dc18dad7f98ea659cd4f5abcc2544cff585 bl_50_0 (polyPAcc 50 540 0) hq_50_1 hb_50_0
  have hp_50 : Nat.Prime (polyPAcc 50 540 0) := hq_50_0
  have hterm_51 : 39373644509971 ∈ termPrimes := by decide +kernel
  have hq_51_2 : Nat.Prime 39373644509971 := term_ok _ hterm_51
  have hb_51_1 : verifyBlock 0x23cf64183313 bl_51_1 0x2921d3eea4309df652dcaec25ccbe782dec23b4a04735a9b28b8d = true := by decide +kernel
  have hq_51_1 : Nat.Prime 0x2921d3eea4309df652dcaec25ccbe782dec23b4a04735a9b28b8d := block_sound 0x23cf64183313 bl_51_1 0x2921d3eea4309df652dcaec25ccbe782dec23b4a04735a9b28b8d hq_51_2 hb_51_1
  have hb_51_0 : verifyBlock 0x2921d3eea4309df652dcaec25ccbe782dec23b4a04735a9b28b8d bl_51_0 (polyPAcc 51 198 0) = true := by decide +kernel
  have hq_51_0 : Nat.Prime (polyPAcc 51 198 0) := block_sound 0x2921d3eea4309df652dcaec25ccbe782dec23b4a04735a9b28b8d bl_51_0 (polyPAcc 51 198 0) hq_51_1 hb_51_0
  have hp_51 : Nat.Prime (polyPAcc 51 198 0) := hq_51_0
  have hterm_52 : 353172856651 ∈ termPrimes := by decide +kernel
  have hq_52_2 : Nat.Prime 353172856651 := term_ok _ hterm_52
  have hb_52_1 : verifyBlock 0x523abe1f4b bl_52_1 0x854bfc4259d05f58c1b113d = true := by decide +kernel
  have hq_52_1 : Nat.Prime 0x854bfc4259d05f58c1b113d := block_sound 0x523abe1f4b bl_52_1 0x854bfc4259d05f58c1b113d hq_52_2 hb_52_1
  have hb_52_0 : verifyBlock 0x854bfc4259d05f58c1b113d bl_52_0 (polyPAcc 52 106 0) = true := by decide +kernel
  have hq_52_0 : Nat.Prime (polyPAcc 52 106 0) := block_sound 0x854bfc4259d05f58c1b113d bl_52_0 (polyPAcc 52 106 0) hq_52_1 hb_52_0
  have hp_52 : Nat.Prime (polyPAcc 52 106 0) := hq_52_0
  have hterm_53 : 179871371899 ∈ termPrimes := by decide +kernel
  have hq_53_2 : Nat.Prime 179871371899 := term_ok _ hterm_53
  have hb_53_1 : verifyBlock 0x29e12b527b bl_53_1 0x3e2e80d76fafc4be65b5fa35a165a2e7e947f1 = true := by decide +kernel
  have hq_53_1 : Nat.Prime 0x3e2e80d76fafc4be65b5fa35a165a2e7e947f1 := block_sound 0x29e12b527b bl_53_1 0x3e2e80d76fafc4be65b5fa35a165a2e7e947f1 hq_53_2 hb_53_1
  have hb_53_0 : verifyBlock 0x3e2e80d76fafc4be65b5fa35a165a2e7e947f1 bl_53_0 (polyPAcc 53 135 0) = true := by decide +kernel
  have hq_53_0 : Nat.Prime (polyPAcc 53 135 0) := block_sound 0x3e2e80d76fafc4be65b5fa35a165a2e7e947f1 bl_53_0 (polyPAcc 53 135 0) hq_53_1 hb_53_0
  have hp_53 : Nat.Prime (polyPAcc 53 135 0) := hq_53_0
  have hterm_54 : 10436339339851 ∈ termPrimes := by decide +kernel
  have hq_54_3 : Nat.Prime 10436339339851 := term_ok _ hterm_54
  have hb_54_2 : verifyBlock 0x97de64c924b bl_54_2 0x249ec352fd34d81650847c9df = true := by decide +kernel
  have hq_54_2 : Nat.Prime 0x249ec352fd34d81650847c9df := block_sound 0x97de64c924b bl_54_2 0x249ec352fd34d81650847c9df hq_54_3 hb_54_2
  have hb_54_1 : verifyBlock 0x249ec352fd34d81650847c9df bl_54_1 0x83a82e66fb8c008d34e7ec94764b07e6b70dba3e3275daf9a43413102147453c3629 = true := by decide +kernel
  have hq_54_1 : Nat.Prime 0x83a82e66fb8c008d34e7ec94764b07e6b70dba3e3275daf9a43413102147453c3629 := block_sound 0x249ec352fd34d81650847c9df bl_54_1 0x83a82e66fb8c008d34e7ec94764b07e6b70dba3e3275daf9a43413102147453c3629 hq_54_2 hb_54_1
  have hb_54_0 : verifyBlock 0x83a82e66fb8c008d34e7ec94764b07e6b70dba3e3275daf9a43413102147453c3629 bl_54_0 (polyPAcc 54 237 0) = true := by decide +kernel
  have hq_54_0 : Nat.Prime (polyPAcc 54 237 0) := block_sound 0x83a82e66fb8c008d34e7ec94764b07e6b70dba3e3275daf9a43413102147453c3629 bl_54_0 (polyPAcc 54 237 0) hq_54_1 hb_54_0
  have hp_54 : Nat.Prime (polyPAcc 54 237 0) := hq_54_0
  have hterm_55 : 656311537573 ∈ termPrimes := by decide +kernel
  have hq_55_2 : Nat.Prime 656311537573 := term_ok _ hterm_55
  have hb_55_1 : verifyBlock 0x98cf374fa5 bl_55_1 0xfd17b8684c93f2fb14f18bdde957c4e94b5437eca7f7d = true := by decide +kernel
  have hq_55_1 : Nat.Prime 0xfd17b8684c93f2fb14f18bdde957c4e94b5437eca7f7d := block_sound 0x98cf374fa5 bl_55_1 0xfd17b8684c93f2fb14f18bdde957c4e94b5437eca7f7d hq_55_2 hb_55_1
  have hb_55_0 : verifyBlock 0xfd17b8684c93f2fb14f18bdde957c4e94b5437eca7f7d bl_55_0 (polyPAcc 55 98 0) = true := by decide +kernel
  have hq_55_0 : Nat.Prime (polyPAcc 55 98 0) := block_sound 0xfd17b8684c93f2fb14f18bdde957c4e94b5437eca7f7d bl_55_0 (polyPAcc 55 98 0) hq_55_1 hb_55_0
  have hp_55 : Nat.Prime (polyPAcc 55 98 0) := hq_55_0
  have hterm_56 : 5111435731 ∈ termPrimes := by decide +kernel
  have hq_56_2 : Nat.Prime 5111435731 := term_ok _ hterm_56
  have hb_56_1 : verifyBlock 0x130aa51d3 bl_56_1 0x38fada6c337d04c2779f55899d92d45f39e398c7eb29e2b480ee960189951e7 = true := by decide +kernel
  have hq_56_1 : Nat.Prime 0x38fada6c337d04c2779f55899d92d45f39e398c7eb29e2b480ee960189951e7 := block_sound 0x130aa51d3 bl_56_1 0x38fada6c337d04c2779f55899d92d45f39e398c7eb29e2b480ee960189951e7 hq_56_2 hb_56_1
  have hb_56_0 : verifyBlock 0x38fada6c337d04c2779f55899d92d45f39e398c7eb29e2b480ee960189951e7 bl_56_0 (polyPAcc 56 234 0) = true := by decide +kernel
  have hq_56_0 : Nat.Prime (polyPAcc 56 234 0) := block_sound 0x38fada6c337d04c2779f55899d92d45f39e398c7eb29e2b480ee960189951e7 bl_56_0 (polyPAcc 56 234 0) hq_56_1 hb_56_0
  have hp_56 : Nat.Prime (polyPAcc 56 234 0) := hq_56_0
  have hterm_57 : 4088675527 ∈ termPrimes := by decide +kernel
  have hq_57_2 : Nat.Prime 4088675527 := term_ok _ hterm_57
  have hb_57_1 : verifyBlock 0xf3b43cc7 bl_57_1 0x20b3cbf0aa23edb38456ad96cfb607e24a5ec33 = true := by decide +kernel
  have hq_57_1 : Nat.Prime 0x20b3cbf0aa23edb38456ad96cfb607e24a5ec33 := block_sound 0xf3b43cc7 bl_57_1 0x20b3cbf0aa23edb38456ad96cfb607e24a5ec33 hq_57_2 hb_57_1
  have hb_57_0 : verifyBlock 0x20b3cbf0aa23edb38456ad96cfb607e24a5ec33 bl_57_0 (polyPAcc 57 162 0) = true := by decide +kernel
  have hq_57_0 : Nat.Prime (polyPAcc 57 162 0) := block_sound 0x20b3cbf0aa23edb38456ad96cfb607e24a5ec33 bl_57_0 (polyPAcc 57 162 0) hq_57_1 hb_57_0
  have hp_57 : Nat.Prime (polyPAcc 57 162 0) := hq_57_0
  have hterm_58 : 1157535869929 ∈ termPrimes := by decide +kernel
  have hq_58_2 : Nat.Prime 1157535869929 := term_ok _ hterm_58
  have hb_58_1 : verifyBlock 0x10d8283abe9 bl_58_1 0x44001785cc6e33b4f32a3ddd0694033cfbb25 = true := by decide +kernel
  have hq_58_1 : Nat.Prime 0x44001785cc6e33b4f32a3ddd0694033cfbb25 := block_sound 0x10d8283abe9 bl_58_1 0x44001785cc6e33b4f32a3ddd0694033cfbb25 hq_58_2 hb_58_1
  have hb_58_0 : verifyBlock 0x44001785cc6e33b4f32a3ddd0694033cfbb25 bl_58_0 (polyPAcc 58 83 0) = true := by decide +kernel
  have hq_58_0 : Nat.Prime (polyPAcc 58 83 0) := block_sound 0x44001785cc6e33b4f32a3ddd0694033cfbb25 bl_58_0 (polyPAcc 58 83 0) hq_58_1 hb_58_0
  have hp_58 : Nat.Prime (polyPAcc 58 83 0) := hq_58_0
  have hterm_59 : 13289888041 ∈ termPrimes := by decide +kernel
  have hq_59_3 : Nat.Prime 13289888041 := term_ok _ hterm_59
  have hb_59_2 : verifyBlock 0x318239929 bl_59_2 0x9d4cbd22f7672ffa7d24ed1dca740d9f5b51c8d51f2f45 = true := by decide +kernel
  have hq_59_2 : Nat.Prime 0x9d4cbd22f7672ffa7d24ed1dca740d9f5b51c8d51f2f45 := block_sound 0x318239929 bl_59_2 0x9d4cbd22f7672ffa7d24ed1dca740d9f5b51c8d51f2f45 hq_59_3 hb_59_2
  have hb_59_1 : verifyBlock 0x9d4cbd22f7672ffa7d24ed1dca740d9f5b51c8d51f2f45 bl_59_1 0x90a2bf8c9fc1ffa6a7c97e95b121c9390f28c4a7d3d2a38f6f9ee3159780bc773b256b7bdc9398f270e4184c39431933 = true := by decide +kernel
  have hq_59_1 : Nat.Prime 0x90a2bf8c9fc1ffa6a7c97e95b121c9390f28c4a7d3d2a38f6f9ee3159780bc773b256b7bdc9398f270e4184c39431933 := block_sound 0x9d4cbd22f7672ffa7d24ed1dca740d9f5b51c8d51f2f45 bl_59_1 0x90a2bf8c9fc1ffa6a7c97e95b121c9390f28c4a7d3d2a38f6f9ee3159780bc773b256b7bdc9398f270e4184c39431933 hq_59_2 hb_59_1
  have hb_59_0 : verifyBlock 0x90a2bf8c9fc1ffa6a7c97e95b121c9390f28c4a7d3d2a38f6f9ee3159780bc773b256b7bdc9398f270e4184c39431933 bl_59_0 (polyPAcc 59 720 0) = true := by decide +kernel
  have hq_59_0 : Nat.Prime (polyPAcc 59 720 0) := block_sound 0x90a2bf8c9fc1ffa6a7c97e95b121c9390f28c4a7d3d2a38f6f9ee3159780bc773b256b7bdc9398f270e4184c39431933 bl_59_0 (polyPAcc 59 720 0) hq_59_1 hb_59_0
  have hp_59 : Nat.Prime (polyPAcc 59 720 0) := hq_59_0
  have hterm_60 : 97710157448971 ∈ termPrimes := by decide +kernel
  have hq_60_4 : Nat.Prime 97710157448971 := term_ok _ hterm_60
  have hb_60_3 : verifyBlock 0x58ddeb39c70b bl_60_3 0x858750a19112f03f89176b87cf75ed1e89dee3681421521 = true := by decide +kernel
  have hq_60_3 : Nat.Prime 0x858750a19112f03f89176b87cf75ed1e89dee3681421521 := block_sound 0x58ddeb39c70b bl_60_3 0x858750a19112f03f89176b87cf75ed1e89dee3681421521 hq_60_4 hb_60_3
  have hb_60_2 : verifyBlock 0x858750a19112f03f89176b87cf75ed1e89dee3681421521 bl_60_2 0x209e8a48d1758ba77f59384c265fb7eabe09be8ca44aa1462d2d824ebdc11201211ed6310b9035de45f5dbb = true := by decide +kernel
  have hq_60_2 : Nat.Prime 0x209e8a48d1758ba77f59384c265fb7eabe09be8ca44aa1462d2d824ebdc11201211ed6310b9035de45f5dbb := block_sound 0x858750a19112f03f89176b87cf75ed1e89dee3681421521 bl_60_2 0x209e8a48d1758ba77f59384c265fb7eabe09be8ca44aa1462d2d824ebdc11201211ed6310b9035de45f5dbb hq_60_3 hb_60_2
  have hb_60_1 : verifyBlock 0x209e8a48d1758ba77f59384c265fb7eabe09be8ca44aa1462d2d824ebdc11201211ed6310b9035de45f5dbb bl_60_1 0x58bc3e193953ad0fd84cf6b087e554db7af9e5ff103fd3333fcbad9f33a5068b5a2e2322bd4fd46847a22f761893896a864de857c80e62bdd50c61db2efb3ac8f7c83e1c49b = true := by decide +kernel
  have hq_60_1 : Nat.Prime 0x58bc3e193953ad0fd84cf6b087e554db7af9e5ff103fd3333fcbad9f33a5068b5a2e2322bd4fd46847a22f761893896a864de857c80e62bdd50c61db2efb3ac8f7c83e1c49b := block_sound 0x209e8a48d1758ba77f59384c265fb7eabe09be8ca44aa1462d2d824ebdc11201211ed6310b9035de45f5dbb bl_60_1 0x58bc3e193953ad0fd84cf6b087e554db7af9e5ff103fd3333fcbad9f33a5068b5a2e2322bd4fd46847a22f761893896a864de857c80e62bdd50c61db2efb3ac8f7c83e1c49b hq_60_2 hb_60_1
  have hb_60_0 : verifyBlock 0x58bc3e193953ad0fd84cf6b087e554db7af9e5ff103fd3333fcbad9f33a5068b5a2e2322bd4fd46847a22f761893896a864de857c80e62bdd50c61db2efb3ac8f7c83e1c49b bl_60_0 (polyPAcc 60 3870 0) = true := by decide +kernel
  have hq_60_0 : Nat.Prime (polyPAcc 60 3870 0) := block_sound 0x58bc3e193953ad0fd84cf6b087e554db7af9e5ff103fd3333fcbad9f33a5068b5a2e2322bd4fd46847a22f761893896a864de857c80e62bdd50c61db2efb3ac8f7c83e1c49b bl_60_0 (polyPAcc 60 3870 0) hq_60_1 hb_60_0
  have hp_60 : Nat.Prime (polyPAcc 60 3870 0) := hq_60_0
  have hterm_61 : 3550357561 ∈ termPrimes := by decide +kernel
  have hq_61_2 : Nat.Prime 3550357561 := term_ok _ hterm_61
  have hb_61_1 : verifyBlock 0xd39e2839 bl_61_1 0x4fd78a578d54e8f589afc1ad727400379428e54b644315f69fbe65f6cfb = true := by decide +kernel
  have hq_61_1 : Nat.Prime 0x4fd78a578d54e8f589afc1ad727400379428e54b644315f69fbe65f6cfb := block_sound 0xd39e2839 bl_61_1 0x4fd78a578d54e8f589afc1ad727400379428e54b644315f69fbe65f6cfb hq_61_2 hb_61_1
  have hb_61_0 : verifyBlock 0x4fd78a578d54e8f589afc1ad727400379428e54b644315f69fbe65f6cfb bl_61_0 (polyPAcc 61 135 0) = true := by decide +kernel
  have hq_61_0 : Nat.Prime (polyPAcc 61 135 0) := block_sound 0x4fd78a578d54e8f589afc1ad727400379428e54b644315f69fbe65f6cfb bl_61_0 (polyPAcc 61 135 0) hq_61_1 hb_61_0
  have hp_61 : Nat.Prime (polyPAcc 61 135 0) := hq_61_0
  have hterm_62 : 174043423897621 ∈ termPrimes := by decide +kernel
  have hq_62_2 : Nat.Prime 174043423897621 := term_ok _ hterm_62
  have hb_62_1 : verifyBlock 0x9e4aa474f815 bl_62_1 0x2a918d9e787a7bbe21f5a32f674b9db2711ab5fdee64b004584111412c3e7 = true := by decide +kernel
  have hq_62_1 : Nat.Prime 0x2a918d9e787a7bbe21f5a32f674b9db2711ab5fdee64b004584111412c3e7 := block_sound 0x9e4aa474f815 bl_62_1 0x2a918d9e787a7bbe21f5a32f674b9db2711ab5fdee64b004584111412c3e7 hq_62_2 hb_62_1
  have hb_62_0 : verifyBlock 0x2a918d9e787a7bbe21f5a32f674b9db2711ab5fdee64b004584111412c3e7 bl_62_0 (polyPAcc 62 188 0) = true := by decide +kernel
  have hq_62_0 : Nat.Prime (polyPAcc 62 188 0) := block_sound 0x2a918d9e787a7bbe21f5a32f674b9db2711ab5fdee64b004584111412c3e7 bl_62_0 (polyPAcc 62 188 0) hq_62_1 hb_62_0
  have hp_62 : Nat.Prime (polyPAcc 62 188 0) := hq_62_0
  have hterm_63 : 1089989769433 ∈ termPrimes := by decide +kernel
  have hq_63_3 : Nat.Prime 1089989769433 := term_ok _ hterm_63
  have hb_63_2 : verifyBlock 0xfdc873f8d9 bl_63_2 0x66b7794abb2feace1f8468894116bf013503f336f70961095 = true := by decide +kernel
  have hq_63_2 : Nat.Prime 0x66b7794abb2feace1f8468894116bf013503f336f70961095 := block_sound 0xfdc873f8d9 bl_63_2 0x66b7794abb2feace1f8468894116bf013503f336f70961095 hq_63_3 hb_63_2
  have hb_63_1 : verifyBlock 0x66b7794abb2feace1f8468894116bf013503f336f70961095 bl_63_1 0x2d84f3b7811273b7827be9cd0585f9a75626f577377412cf9d0efe43e4467d895ab1e734a9f7189d7d924aac375068b88fd71a51488d = true := by decide +kernel
  have hq_63_1 : Nat.Prime 0x2d84f3b7811273b7827be9cd0585f9a75626f577377412cf9d0efe43e4467d895ab1e734a9f7189d7d924aac375068b88fd71a51488d := block_sound 0x66b7794abb2feace1f8468894116bf013503f336f70961095 bl_63_1 0x2d84f3b7811273b7827be9cd0585f9a75626f577377412cf9d0efe43e4467d895ab1e734a9f7189d7d924aac375068b88fd71a51488d hq_63_2 hb_63_1
  have hb_63_0 : verifyBlock 0x2d84f3b7811273b7827be9cd0585f9a75626f577377412cf9d0efe43e4467d895ab1e734a9f7189d7d924aac375068b88fd71a51488d bl_63_0 (polyPAcc 63 1014 0) = true := by decide +kernel
  have hq_63_0 : Nat.Prime (polyPAcc 63 1014 0) := block_sound 0x2d84f3b7811273b7827be9cd0585f9a75626f577377412cf9d0efe43e4467d895ab1e734a9f7189d7d924aac375068b88fd71a51488d bl_63_0 (polyPAcc 63 1014 0) hq_63_1 hb_63_0
  have hp_63 : Nat.Prime (polyPAcc 63 1014 0) := hq_63_0
  have hterm_64 : 5552490180511 ∈ termPrimes := by decide +kernel
  have hq_64_3 : Nat.Prime 5552490180511 := term_ok _ hterm_64
  have hb_64_2 : verifyBlock 0x50cca346f9f bl_64_2 0x47968d99648b6c8cf2e81 = true := by decide +kernel
  have hq_64_2 : Nat.Prime 0x47968d99648b6c8cf2e81 := block_sound 0x50cca346f9f bl_64_2 0x47968d99648b6c8cf2e81 hq_64_3 hb_64_2
  have hb_64_1 : verifyBlock 0x47968d99648b6c8cf2e81 bl_64_1 0x2bb00c9db96267fff8b2083f63d26ff7ca097d1cbab821487262ab4553d2dbb2d = true := by decide +kernel
  have hq_64_1 : Nat.Prime 0x2bb00c9db96267fff8b2083f63d26ff7ca097d1cbab821487262ab4553d2dbb2d := block_sound 0x47968d99648b6c8cf2e81 bl_64_1 0x2bb00c9db96267fff8b2083f63d26ff7ca097d1cbab821487262ab4553d2dbb2d hq_64_2 hb_64_1
  have hb_64_0 : verifyBlock 0x2bb00c9db96267fff8b2083f63d26ff7ca097d1cbab821487262ab4553d2dbb2d bl_64_0 (polyPAcc 64 94 0) = true := by decide +kernel
  have hq_64_0 : Nat.Prime (polyPAcc 64 94 0) := block_sound 0x2bb00c9db96267fff8b2083f63d26ff7ca097d1cbab821487262ab4553d2dbb2d bl_64_0 (polyPAcc 64 94 0) hq_64_1 hb_64_0
  have hp_64 : Nat.Prime (polyPAcc 64 94 0) := hq_64_0
  have hterm_65 : 2690147784679 ∈ termPrimes := by decide +kernel
  have hq_65_3 : Nat.Prime 2690147784679 := term_ok _ hterm_65
  have hb_65_2 : verifyBlock 0x272594d97e7 bl_65_2 0xda3b234658153cd50b33903ed80adf6f8f2ee9e5176ecb4fefb9 = true := by decide +kernel
  have hq_65_2 : Nat.Prime 0xda3b234658153cd50b33903ed80adf6f8f2ee9e5176ecb4fefb9 := block_sound 0x272594d97e7 bl_65_2 0xda3b234658153cd50b33903ed80adf6f8f2ee9e5176ecb4fefb9 hq_65_3 hb_65_2
  have hb_65_1 : verifyBlock 0xda3b234658153cd50b33903ed80adf6f8f2ee9e5176ecb4fefb9 bl_65_1 0x160a077f50dbc0bb85ae4e286d4f42901970d1d084073321ac302ef65cfa269f8347ea5a8e641c1098c532b61fcbe7 = true := by decide +kernel
  have hq_65_1 : Nat.Prime 0x160a077f50dbc0bb85ae4e286d4f42901970d1d084073321ac302ef65cfa269f8347ea5a8e641c1098c532b61fcbe7 := block_sound 0xda3b234658153cd50b33903ed80adf6f8f2ee9e5176ecb4fefb9 bl_65_1 0x160a077f50dbc0bb85ae4e286d4f42901970d1d084073321ac302ef65cfa269f8347ea5a8e641c1098c532b61fcbe7 hq_65_2 hb_65_1
  have hb_65_0 : verifyBlock 0x160a077f50dbc0bb85ae4e286d4f42901970d1d084073321ac302ef65cfa269f8347ea5a8e641c1098c532b61fcbe7 bl_65_0 (polyPAcc 65 489 0) = true := by decide +kernel
  have hq_65_0 : Nat.Prime (polyPAcc 65 489 0) := block_sound 0x160a077f50dbc0bb85ae4e286d4f42901970d1d084073321ac302ef65cfa269f8347ea5a8e641c1098c532b61fcbe7 bl_65_0 (polyPAcc 65 489 0) hq_65_1 hb_65_0
  have hp_65 : Nat.Prime (polyPAcc 65 489 0) := hq_65_0
  have hterm_66 : 412270749703 ∈ termPrimes := by decide +kernel
  have hq_66_3 : Nat.Prime 412270749703 := term_ok _ hterm_66
  have hb_66_2 : verifyBlock 0x5ffd406807 bl_66_2 0x97b7ca13798c66a576bd87cc6355f11d51 = true := by decide +kernel
  have hq_66_2 : Nat.Prime 0x97b7ca13798c66a576bd87cc6355f11d51 := block_sound 0x5ffd406807 bl_66_2 0x97b7ca13798c66a576bd87cc6355f11d51 hq_66_3 hb_66_2
  have hb_66_1 : verifyBlock 0x97b7ca13798c66a576bd87cc6355f11d51 bl_66_1 0x2c32620f130787b0c5b3a003b97504dab12e09d635e318d952e0effaa1daffb916db38388f2155 = true := by decide +kernel
  have hq_66_1 : Nat.Prime 0x2c32620f130787b0c5b3a003b97504dab12e09d635e318d952e0effaa1daffb916db38388f2155 := block_sound 0x97b7ca13798c66a576bd87cc6355f11d51 bl_66_1 0x2c32620f130787b0c5b3a003b97504dab12e09d635e318d952e0effaa1daffb916db38388f2155 hq_66_2 hb_66_1
  have hb_66_0 : verifyBlock 0x2c32620f130787b0c5b3a003b97504dab12e09d635e318d952e0effaa1daffb916db38388f2155 bl_66_0 (polyPAcc 66 180 0) = true := by decide +kernel
  have hq_66_0 : Nat.Prime (polyPAcc 66 180 0) := block_sound 0x2c32620f130787b0c5b3a003b97504dab12e09d635e318d952e0effaa1daffb916db38388f2155 bl_66_0 (polyPAcc 66 180 0) hq_66_1 hb_66_0
  have hp_66 : Nat.Prime (polyPAcc 66 180 0) := hq_66_0
  have hterm_67 : 1583497104229 ∈ termPrimes := by decide +kernel
  have hq_67_2 : Nat.Prime 1583497104229 := term_ok _ hterm_67
  have hb_67_1 : verifyBlock 0x170afc84b65 bl_67_1 0x12dfa1cfb7530cd8a35eafd0088b4fed530f7d03 = true := by decide +kernel
  have hq_67_1 : Nat.Prime 0x12dfa1cfb7530cd8a35eafd0088b4fed530f7d03 := block_sound 0x170afc84b65 bl_67_1 0x12dfa1cfb7530cd8a35eafd0088b4fed530f7d03 hq_67_2 hb_67_1
  have hb_67_0 : verifyBlock 0x12dfa1cfb7530cd8a35eafd0088b4fed530f7d03 bl_67_0 (polyPAcc 67 110 0) = true := by decide +kernel
  have hq_67_0 : Nat.Prime (polyPAcc 67 110 0) := block_sound 0x12dfa1cfb7530cd8a35eafd0088b4fed530f7d03 bl_67_0 (polyPAcc 67 110 0) hq_67_1 hb_67_0
  have hp_67 : Nat.Prime (polyPAcc 67 110 0) := hq_67_0
  have hterm_68 : 40748331659797 ∈ termPrimes := by decide +kernel
  have hq_68_3 : Nat.Prime 40748331659797 := term_ok _ hterm_68
  have hb_68_2 : verifyBlock 0x250f75d57215 bl_68_2 0x184950131022401bce2ca8d6a02ff1759339d = true := by decide +kernel
  have hq_68_2 : Nat.Prime 0x184950131022401bce2ca8d6a02ff1759339d := block_sound 0x250f75d57215 bl_68_2 0x184950131022401bce2ca8d6a02ff1759339d hq_68_3 hb_68_2
  have hb_68_1 : verifyBlock 0x184950131022401bce2ca8d6a02ff1759339d bl_68_1 0x7e6284780b321636f0b59c3cb1561559275dcf416b8f8f89f815febb233de39a8128ea68256d9dd9f25 = true := by decide +kernel
  have hq_68_1 : Nat.Prime 0x7e6284780b321636f0b59c3cb1561559275dcf416b8f8f89f815febb233de39a8128ea68256d9dd9f25 := block_sound 0x184950131022401bce2ca8d6a02ff1759339d bl_68_1 0x7e6284780b321636f0b59c3cb1561559275dcf416b8f8f89f815febb233de39a8128ea68256d9dd9f25 hq_68_2 hb_68_1
  have hb_68_0 : verifyBlock 0x7e6284780b321636f0b59c3cb1561559275dcf416b8f8f89f815febb233de39a8128ea68256d9dd9f25 bl_68_0 (polyPAcc 68 204 0) = true := by decide +kernel
  have hq_68_0 : Nat.Prime (polyPAcc 68 204 0) := block_sound 0x7e6284780b321636f0b59c3cb1561559275dcf416b8f8f89f815febb233de39a8128ea68256d9dd9f25 bl_68_0 (polyPAcc 68 204 0) hq_68_1 hb_68_0
  have hp_68 : Nat.Prime (polyPAcc 68 204 0) := hq_68_0
  have hterm_69 : 3693777097 ∈ termPrimes := by decide +kernel
  have hq_69_4 : Nat.Prime 3693777097 := term_ok _ hterm_69
  have hb_69_3 : verifyBlock 0xdc2a90c9 bl_69_3 0x56eac51d920b9 = true := by decide +kernel
  have hq_69_3 : Nat.Prime 0x56eac51d920b9 := block_sound 0xdc2a90c9 bl_69_3 0x56eac51d920b9 hq_69_4 hb_69_3
  have hb_69_2 : verifyBlock 0x56eac51d920b9 bl_69_2 0x84b7b47df3fc7d3b90a8245519da53f5054a93e196d = true := by decide +kernel
  have hq_69_2 : Nat.Prime 0x84b7b47df3fc7d3b90a8245519da53f5054a93e196d := block_sound 0x56eac51d920b9 bl_69_2 0x84b7b47df3fc7d3b90a8245519da53f5054a93e196d hq_69_3 hb_69_2
  have hb_69_1 : verifyBlock 0x84b7b47df3fc7d3b90a8245519da53f5054a93e196d bl_69_1 0x157a4791e8a5f89f2a4280a9a9b5397caf0aed9caedaa9f9efc09d76af34b58b04c97125d25ff9aabd7a1b0b0d3 = true := by decide +kernel
  have hq_69_1 : Nat.Prime 0x157a4791e8a5f89f2a4280a9a9b5397caf0aed9caedaa9f9efc09d76af34b58b04c97125d25ff9aabd7a1b0b0d3 := block_sound 0x84b7b47df3fc7d3b90a8245519da53f5054a93e196d bl_69_1 0x157a4791e8a5f89f2a4280a9a9b5397caf0aed9caedaa9f9efc09d76af34b58b04c97125d25ff9aabd7a1b0b0d3 hq_69_2 hb_69_1
  have hb_69_0 : verifyBlock 0x157a4791e8a5f89f2a4280a9a9b5397caf0aed9caedaa9f9efc09d76af34b58b04c97125d25ff9aabd7a1b0b0d3 bl_69_0 (polyPAcc 69 180 0) = true := by decide +kernel
  have hq_69_0 : Nat.Prime (polyPAcc 69 180 0) := block_sound 0x157a4791e8a5f89f2a4280a9a9b5397caf0aed9caedaa9f9efc09d76af34b58b04c97125d25ff9aabd7a1b0b0d3 bl_69_0 (polyPAcc 69 180 0) hq_69_1 hb_69_0
  have hp_69 : Nat.Prime (polyPAcc 69 180 0) := hq_69_0
  have hterm_70 : 54883924189 ∈ termPrimes := by decide +kernel
  have hq_70_3 : Nat.Prime 54883924189 := term_ok _ hterm_70
  have hb_70_2 : verifyBlock 0xcc75638dd bl_70_2 0x2e63d0617ae6c3f = true := by decide +kernel
  have hq_70_2 : Nat.Prime 0x2e63d0617ae6c3f := block_sound 0xcc75638dd bl_70_2 0x2e63d0617ae6c3f hq_70_3 hb_70_2
  have hb_70_1 : verifyBlock 0x2e63d0617ae6c3f bl_70_1 0x300180c756aef17248771987d3813bcbe1e3915c1446012c45ff146df3db221714b30331 = true := by decide +kernel
  have hq_70_1 : Nat.Prime 0x300180c756aef17248771987d3813bcbe1e3915c1446012c45ff146df3db221714b30331 := block_sound 0x2e63d0617ae6c3f bl_70_1 0x300180c756aef17248771987d3813bcbe1e3915c1446012c45ff146df3db221714b30331 hq_70_2 hb_70_1
  have hb_70_0 : verifyBlock 0x300180c756aef17248771987d3813bcbe1e3915c1446012c45ff146df3db221714b30331 bl_70_0 (polyPAcc 70 107 0) = true := by decide +kernel
  have hq_70_0 : Nat.Prime (polyPAcc 70 107 0) := block_sound 0x300180c756aef17248771987d3813bcbe1e3915c1446012c45ff146df3db221714b30331 bl_70_0 (polyPAcc 70 107 0) hq_70_1 hb_70_0
  have hp_70 : Nat.Prime (polyPAcc 70 107 0) := hq_70_0
  have hterm_71 : 366996294518341 ∈ termPrimes := by decide +kernel
  have hq_71_4 : Nat.Prime 366996294518341 := term_ok _ hterm_71
  have hb_71_3 : verifyBlock 0x14dc7fbc4c645 bl_71_3 0x32d97764d2dda1 = true := by decide +kernel
  have hq_71_3 : Nat.Prime 0x32d97764d2dda1 := block_sound 0x14dc7fbc4c645 bl_71_3 0x32d97764d2dda1 hq_71_4 hb_71_3
  have hb_71_2 : verifyBlock 0x32d97764d2dda1 bl_71_2 0x8c4a2ece93c1b86df4d6bea4d6a785b748735b689f9b3e19b50e6df4010352c08d = true := by decide +kernel
  have hq_71_2 : Nat.Prime 0x8c4a2ece93c1b86df4d6bea4d6a785b748735b689f9b3e19b50e6df4010352c08d := block_sound 0x32d97764d2dda1 bl_71_2 0x8c4a2ece93c1b86df4d6bea4d6a785b748735b689f9b3e19b50e6df4010352c08d hq_71_3 hb_71_2
  have hb_71_1 : verifyBlock 0x8c4a2ece93c1b86df4d6bea4d6a785b748735b689f9b3e19b50e6df4010352c08d bl_71_1 0xd459fcba74e994452f232aad927aaeae3d8e9ab4ee377211bdfa253b5f2b6d8592fa991c2ff7d3b042a8369685c73894eb7 = true := by decide +kernel
  have hq_71_1 : Nat.Prime 0xd459fcba74e994452f232aad927aaeae3d8e9ab4ee377211bdfa253b5f2b6d8592fa991c2ff7d3b042a8369685c73894eb7 := block_sound 0x8c4a2ece93c1b86df4d6bea4d6a785b748735b689f9b3e19b50e6df4010352c08d bl_71_1 0xd459fcba74e994452f232aad927aaeae3d8e9ab4ee377211bdfa253b5f2b6d8592fa991c2ff7d3b042a8369685c73894eb7 hq_71_2 hb_71_1
  have hb_71_0 : verifyBlock 0xd459fcba74e994452f232aad927aaeae3d8e9ab4ee377211bdfa253b5f2b6d8592fa991c2ff7d3b042a8369685c73894eb7 bl_71_0 (polyPAcc 71 468 0) = true := by decide +kernel
  have hq_71_0 : Nat.Prime (polyPAcc 71 468 0) := block_sound 0xd459fcba74e994452f232aad927aaeae3d8e9ab4ee377211bdfa253b5f2b6d8592fa991c2ff7d3b042a8369685c73894eb7 bl_71_0 (polyPAcc 71 468 0) hq_71_1 hb_71_0
  have hp_71 : Nat.Prime (polyPAcc 71 468 0) := hq_71_0
  have hterm_72 : 208673658890779 ∈ termPrimes := by decide +kernel
  have hq_72_5 : Nat.Prime 208673658890779 := term_ok _ hterm_72
  have hb_72_4 : verifyBlock 0xbdc99f4fea1b bl_72_4 0xb4ae0cf14559ef11f = true := by decide +kernel
  have hq_72_4 : Nat.Prime 0xb4ae0cf14559ef11f := block_sound 0xbdc99f4fea1b bl_72_4 0xb4ae0cf14559ef11f hq_72_5 hb_72_4
  have hb_72_3 : verifyBlock 0xb4ae0cf14559ef11f bl_72_3 0x42cdfc23901fe1d9b87011d3009bef779b2c1ddad90977de029b938b3 = true := by decide +kernel
  have hq_72_3 : Nat.Prime 0x42cdfc23901fe1d9b87011d3009bef779b2c1ddad90977de029b938b3 := block_sound 0xb4ae0cf14559ef11f bl_72_3 0x42cdfc23901fe1d9b87011d3009bef779b2c1ddad90977de029b938b3 hq_72_4 hb_72_3
  have hb_72_2 : verifyBlock 0x42cdfc23901fe1d9b87011d3009bef779b2c1ddad90977de029b938b3 bl_72_2 0x2afa257de0dd4b5f28e065f187f90c9cad2fad773d2a252581b938f10b5c4e109e6be2b47ff29b7416a249f5db08eece823048d8d50e176e5 = true := by decide +kernel
  have hq_72_2 : Nat.Prime 0x2afa257de0dd4b5f28e065f187f90c9cad2fad773d2a252581b938f10b5c4e109e6be2b47ff29b7416a249f5db08eece823048d8d50e176e5 := block_sound 0x42cdfc23901fe1d9b87011d3009bef779b2c1ddad90977de029b938b3 bl_72_2 0x2afa257de0dd4b5f28e065f187f90c9cad2fad773d2a252581b938f10b5c4e109e6be2b47ff29b7416a249f5db08eece823048d8d50e176e5 hq_72_3 hb_72_2
  have hb_72_1 : verifyBlock 0x2afa257de0dd4b5f28e065f187f90c9cad2fad773d2a252581b938f10b5c4e109e6be2b47ff29b7416a249f5db08eece823048d8d50e176e5 bl_72_1 0x31794d3225eb7c463720cc1f5b8e66c03718c47f743efe657d16c3364361d2c8acada9470862c803b2a7c9d8d5fe030908559873031d2009461393450add3f671cbc43abdc7b37be0eca31ec99318278f9d = true := by decide +kernel
  have hq_72_1 : Nat.Prime 0x31794d3225eb7c463720cc1f5b8e66c03718c47f743efe657d16c3364361d2c8acada9470862c803b2a7c9d8d5fe030908559873031d2009461393450add3f671cbc43abdc7b37be0eca31ec99318278f9d := block_sound 0x2afa257de0dd4b5f28e065f187f90c9cad2fad773d2a252581b938f10b5c4e109e6be2b47ff29b7416a249f5db08eece823048d8d50e176e5 bl_72_1 0x31794d3225eb7c463720cc1f5b8e66c03718c47f743efe657d16c3364361d2c8acada9470862c803b2a7c9d8d5fe030908559873031d2009461393450add3f671cbc43abdc7b37be0eca31ec99318278f9d hq_72_2 hb_72_1
  have hb_72_0 : verifyBlock 0x31794d3225eb7c463720cc1f5b8e66c03718c47f743efe657d16c3364361d2c8acada9470862c803b2a7c9d8d5fe030908559873031d2009461393450add3f671cbc43abdc7b37be0eca31ec99318278f9d bl_72_0 (polyPAcc 72 1542 0) = true := by decide +kernel
  have hq_72_0 : Nat.Prime (polyPAcc 72 1542 0) := block_sound 0x31794d3225eb7c463720cc1f5b8e66c03718c47f743efe657d16c3364361d2c8acada9470862c803b2a7c9d8d5fe030908559873031d2009461393450add3f671cbc43abdc7b37be0eca31ec99318278f9d bl_72_0 (polyPAcc 72 1542 0) hq_72_1 hb_72_0
  have hp_72 : Nat.Prime (polyPAcc 72 1542 0) := hq_72_0
  have hterm_73 : 680162051113 ∈ termPrimes := by decide +kernel
  have hq_73_4 : Nat.Prime 680162051113 := term_ok _ hterm_73
  have hb_73_3 : verifyBlock 0x9e5cd14429 bl_73_3 0x211ec2e5b0ccd6678cd = true := by decide +kernel
  have hq_73_3 : Nat.Prime 0x211ec2e5b0ccd6678cd := block_sound 0x9e5cd14429 bl_73_3 0x211ec2e5b0ccd6678cd hq_73_4 hb_73_3
  have hb_73_2 : verifyBlock 0x211ec2e5b0ccd6678cd bl_73_2 0x1de8dcfaa224b7fb969a782de5ea771fb886f7a0f8f955ba66fa37636e3f13dc0bb182cec259215 = true := by decide +kernel
  have hq_73_2 : Nat.Prime 0x1de8dcfaa224b7fb969a782de5ea771fb886f7a0f8f955ba66fa37636e3f13dc0bb182cec259215 := block_sound 0x211ec2e5b0ccd6678cd bl_73_2 0x1de8dcfaa224b7fb969a782de5ea771fb886f7a0f8f955ba66fa37636e3f13dc0bb182cec259215 hq_73_3 hb_73_2
  have hb_73_1 : verifyBlock 0x1de8dcfaa224b7fb969a782de5ea771fb886f7a0f8f955ba66fa37636e3f13dc0bb182cec259215 bl_73_1 0x11832bd5cb35ddbe85312d838b82213b5e47f04d490183395fa27f50e15e15000db465012b631b680ab81fb1f75d57469b6fb157407828670c81c638c80134d83 = true := by decide +kernel
  have hq_73_1 : Nat.Prime 0x11832bd5cb35ddbe85312d838b82213b5e47f04d490183395fa27f50e15e15000db465012b631b680ab81fb1f75d57469b6fb157407828670c81c638c80134d83 := block_sound 0x1de8dcfaa224b7fb969a782de5ea771fb886f7a0f8f955ba66fa37636e3f13dc0bb182cec259215 bl_73_1 0x11832bd5cb35ddbe85312d838b82213b5e47f04d490183395fa27f50e15e15000db465012b631b680ab81fb1f75d57469b6fb157407828670c81c638c80134d83 hq_73_2 hb_73_1
  have hb_73_0 : verifyBlock 0x11832bd5cb35ddbe85312d838b82213b5e47f04d490183395fa27f50e15e15000db465012b631b680ab81fb1f75d57469b6fb157407828670c81c638c80134d83 bl_73_0 (polyPAcc 73 508 0) = true := by decide +kernel
  have hq_73_0 : Nat.Prime (polyPAcc 73 508 0) := block_sound 0x11832bd5cb35ddbe85312d838b82213b5e47f04d490183395fa27f50e15e15000db465012b631b680ab81fb1f75d57469b6fb157407828670c81c638c80134d83 bl_73_0 (polyPAcc 73 508 0) hq_73_1 hb_73_0
  have hp_73 : Nat.Prime (polyPAcc 73 508 0) := hq_73_0
  have hterm_74 : 9927673546207 ∈ termPrimes := by decide +kernel
  have hq_74_3 : Nat.Prime 9927673546207 := term_ok _ hterm_74
  have hb_74_2 : verifyBlock 0x907777485df bl_74_2 0xe602490e02ef13fa4b9e31489493606d266f = true := by decide +kernel
  have hq_74_2 : Nat.Prime 0xe602490e02ef13fa4b9e31489493606d266f := block_sound 0x907777485df bl_74_2 0xe602490e02ef13fa4b9e31489493606d266f hq_74_3 hb_74_2
  have hb_74_1 : verifyBlock 0xe602490e02ef13fa4b9e31489493606d266f bl_74_1 0x208966f31d4c779f8175f557ef778cbb840200a7b084464e3eaed433d26462e57f39bf51b6c8b6e069b310bddd = true := by decide +kernel
  have hq_74_1 : Nat.Prime 0x208966f31d4c779f8175f557ef778cbb840200a7b084464e3eaed433d26462e57f39bf51b6c8b6e069b310bddd := block_sound 0xe602490e02ef13fa4b9e31489493606d266f bl_74_1 0x208966f31d4c779f8175f557ef778cbb840200a7b084464e3eaed433d26462e57f39bf51b6c8b6e069b310bddd hq_74_2 hb_74_1
  have hb_74_0 : verifyBlock 0x208966f31d4c779f8175f557ef778cbb840200a7b084464e3eaed433d26462e57f39bf51b6c8b6e069b310bddd bl_74_0 (polyPAcc 74 218 0) = true := by decide +kernel
  have hq_74_0 : Nat.Prime (polyPAcc 74 218 0) := block_sound 0x208966f31d4c779f8175f557ef778cbb840200a7b084464e3eaed433d26462e57f39bf51b6c8b6e069b310bddd bl_74_0 (polyPAcc 74 218 0) hq_74_1 hb_74_0
  have hp_74 : Nat.Prime (polyPAcc 74 218 0) := hq_74_0
  have hterm_75 : 104340813301 ∈ termPrimes := by decide +kernel
  have hq_75_4 : Nat.Prime 104340813301 := term_ok _ hterm_75
  have hb_75_3 : verifyBlock 0x184b3275f5 bl_75_3 0x3c5f488fe32259ca9 = true := by decide +kernel
  have hq_75_3 : Nat.Prime 0x3c5f488fe32259ca9 := block_sound 0x184b3275f5 bl_75_3 0x3c5f488fe32259ca9 hq_75_4 hb_75_3
  have hb_75_2 : verifyBlock 0x3c5f488fe32259ca9 bl_75_2 0x46caceb03662f0467b931bc18998d4e1be403521ce0609453d72fb2099eb3b676fc9c9063 = true := by decide +kernel
  have hq_75_2 : Nat.Prime 0x46caceb03662f0467b931bc18998d4e1be403521ce0609453d72fb2099eb3b676fc9c9063 := block_sound 0x3c5f488fe32259ca9 bl_75_2 0x46caceb03662f0467b931bc18998d4e1be403521ce0609453d72fb2099eb3b676fc9c9063 hq_75_3 hb_75_2
  have hb_75_1 : verifyBlock 0x46caceb03662f0467b931bc18998d4e1be403521ce0609453d72fb2099eb3b676fc9c9063 bl_75_1 0x5cb52d7213fb7acee0e2ebd034c42dde8d40328976ddc7aadb995d99705c3941af7c62f8be2d6c80e46cc45c0329517cb8a9d653d40cad54c3af762438ade570ce37805fe12d1 = true := by decide +kernel
  have hq_75_1 : Nat.Prime 0x5cb52d7213fb7acee0e2ebd034c42dde8d40328976ddc7aadb995d99705c3941af7c62f8be2d6c80e46cc45c0329517cb8a9d653d40cad54c3af762438ade570ce37805fe12d1 := block_sound 0x46caceb03662f0467b931bc18998d4e1be403521ce0609453d72fb2099eb3b676fc9c9063 bl_75_1 0x5cb52d7213fb7acee0e2ebd034c42dde8d40328976ddc7aadb995d99705c3941af7c62f8be2d6c80e46cc45c0329517cb8a9d653d40cad54c3af762438ade570ce37805fe12d1 hq_75_2 hb_75_1
  have hb_75_0 : verifyBlock 0x5cb52d7213fb7acee0e2ebd034c42dde8d40328976ddc7aadb995d99705c3941af7c62f8be2d6c80e46cc45c0329517cb8a9d653d40cad54c3af762438ade570ce37805fe12d1 bl_75_0 (polyPAcc 75 608 0) = true := by decide +kernel
  have hq_75_0 : Nat.Prime (polyPAcc 75 608 0) := block_sound 0x5cb52d7213fb7acee0e2ebd034c42dde8d40328976ddc7aadb995d99705c3941af7c62f8be2d6c80e46cc45c0329517cb8a9d653d40cad54c3af762438ade570ce37805fe12d1 bl_75_0 (polyPAcc 75 608 0) hq_75_1 hb_75_0
  have hp_75 : Nat.Prime (polyPAcc 75 608 0) := hq_75_0
  have hterm_76 : 430793904637 ∈ termPrimes := by decide +kernel
  have hq_76_3 : Nat.Prime 430793904637 := term_ok _ hterm_76
  have hb_76_2 : verifyBlock 0x644d5151fd bl_76_2 0x5f25d9bd1a926364da94fd = true := by decide +kernel
  have hq_76_2 : Nat.Prime 0x5f25d9bd1a926364da94fd := block_sound 0x644d5151fd bl_76_2 0x5f25d9bd1a926364da94fd hq_76_3 hb_76_2
  have hb_76_1 : verifyBlock 0x5f25d9bd1a926364da94fd bl_76_1 0x61002950e0581cbfef77fea507edf86e6985a84840825e675e6e2f03f116c1cbaefba370c247a63 = true := by decide +kernel
  have hq_76_1 : Nat.Prime 0x61002950e0581cbfef77fea507edf86e6985a84840825e675e6e2f03f116c1cbaefba370c247a63 := block_sound 0x5f25d9bd1a926364da94fd bl_76_1 0x61002950e0581cbfef77fea507edf86e6985a84840825e675e6e2f03f116c1cbaefba370c247a63 hq_76_2 hb_76_1
  have hb_76_0 : verifyBlock 0x61002950e0581cbfef77fea507edf86e6985a84840825e675e6e2f03f116c1cbaefba370c247a63 bl_76_0 (polyPAcc 76 88 0) = true := by decide +kernel
  have hq_76_0 : Nat.Prime (polyPAcc 76 88 0) := block_sound 0x61002950e0581cbfef77fea507edf86e6985a84840825e675e6e2f03f116c1cbaefba370c247a63 bl_76_0 (polyPAcc 76 88 0) hq_76_1 hb_76_0
  have hp_76 : Nat.Prime (polyPAcc 76 88 0) := hq_76_0
  have hterm_77 : 452403479760979 ∈ termPrimes := by decide +kernel
  have hq_77_3 : Nat.Prime 452403479760979 := term_ok _ hterm_77
  have hb_77_2 : verifyBlock 0x19b7564b4d053 bl_77_2 0x71c23f0f3fb1f5dcaac75913c298329b7c3ec79 = true := by decide +kernel
  have hq_77_2 : Nat.Prime 0x71c23f0f3fb1f5dcaac75913c298329b7c3ec79 := block_sound 0x19b7564b4d053 bl_77_2 0x71c23f0f3fb1f5dcaac75913c298329b7c3ec79 hq_77_3 hb_77_2
  have hb_77_1 : verifyBlock 0x71c23f0f3fb1f5dcaac75913c298329b7c3ec79 bl_77_1 0x49e2e07cac70fae555a2135d9361471a1bd2d96c2e9414ec3e5b1def1292c0fd2112ce0fe007fede11af1b45 = true := by decide +kernel
  have hq_77_1 : Nat.Prime 0x49e2e07cac70fae555a2135d9361471a1bd2d96c2e9414ec3e5b1def1292c0fd2112ce0fe007fede11af1b45 := block_sound 0x71c23f0f3fb1f5dcaac75913c298329b7c3ec79 bl_77_1 0x49e2e07cac70fae555a2135d9361471a1bd2d96c2e9414ec3e5b1def1292c0fd2112ce0fe007fede11af1b45 hq_77_2 hb_77_1
  have hb_77_0 : verifyBlock 0x49e2e07cac70fae555a2135d9361471a1bd2d96c2e9414ec3e5b1def1292c0fd2112ce0fe007fede11af1b45 bl_77_0 (polyPAcc 77 102 0) = true := by decide +kernel
  have hq_77_0 : Nat.Prime (polyPAcc 77 102 0) := block_sound 0x49e2e07cac70fae555a2135d9361471a1bd2d96c2e9414ec3e5b1def1292c0fd2112ce0fe007fede11af1b45 bl_77_0 (polyPAcc 77 102 0) hq_77_1 hb_77_0
  have hp_77 : Nat.Prime (polyPAcc 77 102 0) := hq_77_0
  have hterm_78 : 34201916377771 ∈ termPrimes := by decide +kernel
  have hq_78_3 : Nat.Prime 34201916377771 := term_ok _ hterm_78
  have hb_78_2 : verifyBlock 0x1f1b41138aab bl_78_2 0x11c957931872126e5f616f75256383e8dadad1bc1ecdcaa87 = true := by decide +kernel
  have hq_78_2 : Nat.Prime 0x11c957931872126e5f616f75256383e8dadad1bc1ecdcaa87 := block_sound 0x1f1b41138aab bl_78_2 0x11c957931872126e5f616f75256383e8dadad1bc1ecdcaa87 hq_78_3 hb_78_2
  have hb_78_1 : verifyBlock 0x11c957931872126e5f616f75256383e8dadad1bc1ecdcaa87 bl_78_1 0x6f1db3993607252b0f3a11c95510daa44a3679d23ced83c92b99090e974c9ccb0cb4db7e98df815f9f341c116259a0fd0706b = true := by decide +kernel
  have hq_78_1 : Nat.Prime 0x6f1db3993607252b0f3a11c95510daa44a3679d23ced83c92b99090e974c9ccb0cb4db7e98df815f9f341c116259a0fd0706b := block_sound 0x11c957931872126e5f616f75256383e8dadad1bc1ecdcaa87 bl_78_1 0x6f1db3993607252b0f3a11c95510daa44a3679d23ced83c92b99090e974c9ccb0cb4db7e98df815f9f341c116259a0fd0706b hq_78_2 hb_78_1
  have hb_78_0 : verifyBlock 0x6f1db3993607252b0f3a11c95510daa44a3679d23ced83c92b99090e974c9ccb0cb4db7e98df815f9f341c116259a0fd0706b bl_78_0 (polyPAcc 78 228 0) = true := by decide +kernel
  have hq_78_0 : Nat.Prime (polyPAcc 78 228 0) := block_sound 0x6f1db3993607252b0f3a11c95510daa44a3679d23ced83c92b99090e974c9ccb0cb4db7e98df815f9f341c116259a0fd0706b bl_78_0 (polyPAcc 78 228 0) hq_78_1 hb_78_0
  have hp_78 : Nat.Prime (polyPAcc 78 228 0) := hq_78_0
  have hterm_79 : 6409823927827 ∈ termPrimes := by decide +kernel
  have hq_79_3 : Nat.Prime 6409823927827 := term_ok _ hterm_79
  have hb_79_2 : verifyBlock 0x5d467473e13 bl_79_2 0x274ec09a00fe1fccc1a0ecac476e0d = true := by decide +kernel
  have hq_79_2 : Nat.Prime 0x274ec09a00fe1fccc1a0ecac476e0d := block_sound 0x5d467473e13 bl_79_2 0x274ec09a00fe1fccc1a0ecac476e0d hq_79_3 hb_79_2
  have hb_79_1 : verifyBlock 0x274ec09a00fe1fccc1a0ecac476e0d bl_79_1 0x233843707dc1bb306a8e73868a8c90832acb3fbac7cb45af3e0bba2d267a191dce319ddc7d9b2d8131eb39f137a97b21 = true := by decide +kernel
  have hq_79_1 : Nat.Prime 0x233843707dc1bb306a8e73868a8c90832acb3fbac7cb45af3e0bba2d267a191dce319ddc7d9b2d8131eb39f137a97b21 := block_sound 0x274ec09a00fe1fccc1a0ecac476e0d bl_79_1 0x233843707dc1bb306a8e73868a8c90832acb3fbac7cb45af3e0bba2d267a191dce319ddc7d9b2d8131eb39f137a97b21 hq_79_2 hb_79_1
  have hb_79_0 : verifyBlock 0x233843707dc1bb306a8e73868a8c90832acb3fbac7cb45af3e0bba2d267a191dce319ddc7d9b2d8131eb39f137a97b21 bl_79_0 (polyPAcc 79 140 0) = true := by decide +kernel
  have hq_79_0 : Nat.Prime (polyPAcc 79 140 0) := block_sound 0x233843707dc1bb306a8e73868a8c90832acb3fbac7cb45af3e0bba2d267a191dce319ddc7d9b2d8131eb39f137a97b21 bl_79_0 (polyPAcc 79 140 0) hq_79_1 hb_79_0
  have hp_79 : Nat.Prime (polyPAcc 79 140 0) := hq_79_0
  have hterm_80 : 22937750989 ∈ termPrimes := by decide +kernel
  have hq_80_5 : Nat.Prime 22937750989 := term_ok _ hterm_80
  have hb_80_4 : verifyBlock 0x557324dcd bl_80_4 0x9125b42ff251ef6837f7cc0cd9a4f3a75b1240e867092c90bd567bd153 = true := by decide +kernel
  have hq_80_4 : Nat.Prime 0x9125b42ff251ef6837f7cc0cd9a4f3a75b1240e867092c90bd567bd153 := block_sound 0x557324dcd bl_80_4 0x9125b42ff251ef6837f7cc0cd9a4f3a75b1240e867092c90bd567bd153 hq_80_5 hb_80_4
  have hb_80_3 : verifyBlock 0x9125b42ff251ef6837f7cc0cd9a4f3a75b1240e867092c90bd567bd153 bl_80_3 0x98e09412a017c815eda7cba7867b14389bec4464c9f75ed4db92b218d6d2dc80f8b9c12865bf53d1a3c50013860fbb115d1f0aaddd349cfa8416f946c97da91971 = true := by decide +kernel
  have hq_80_3 : Nat.Prime 0x98e09412a017c815eda7cba7867b14389bec4464c9f75ed4db92b218d6d2dc80f8b9c12865bf53d1a3c50013860fbb115d1f0aaddd349cfa8416f946c97da91971 := block_sound 0x9125b42ff251ef6837f7cc0cd9a4f3a75b1240e867092c90bd567bd153 bl_80_3 0x98e09412a017c815eda7cba7867b14389bec4464c9f75ed4db92b218d6d2dc80f8b9c12865bf53d1a3c50013860fbb115d1f0aaddd349cfa8416f946c97da91971 hq_80_4 hb_80_3
  have hb_80_2 : verifyBlock 0x98e09412a017c815eda7cba7867b14389bec4464c9f75ed4db92b218d6d2dc80f8b9c12865bf53d1a3c50013860fbb115d1f0aaddd349cfa8416f946c97da91971 bl_80_2 0x317c1d12f3a701eceac4f5dbcaca0028a1f82d1bf310dce10ef704a641281f1d46693795b9508416bfce1eb604fb5ba702a73adb36b7489eecb35558e4b1c4e9ef37c5c3ce42d5d06fef97d5fe3e71da87f78824649 = true := by decide +kernel
  have hq_80_2 : Nat.Prime 0x317c1d12f3a701eceac4f5dbcaca0028a1f82d1bf310dce10ef704a641281f1d46693795b9508416bfce1eb604fb5ba702a73adb36b7489eecb35558e4b1c4e9ef37c5c3ce42d5d06fef97d5fe3e71da87f78824649 := block_sound 0x98e09412a017c815eda7cba7867b14389bec4464c9f75ed4db92b218d6d2dc80f8b9c12865bf53d1a3c50013860fbb115d1f0aaddd349cfa8416f946c97da91971 bl_80_2 0x317c1d12f3a701eceac4f5dbcaca0028a1f82d1bf310dce10ef704a641281f1d46693795b9508416bfce1eb604fb5ba702a73adb36b7489eecb35558e4b1c4e9ef37c5c3ce42d5d06fef97d5fe3e71da87f78824649 hq_80_3 hb_80_2
  have hb_80_1 : verifyBlock 0x317c1d12f3a701eceac4f5dbcaca0028a1f82d1bf310dce10ef704a641281f1d46693795b9508416bfce1eb604fb5ba702a73adb36b7489eecb35558e4b1c4e9ef37c5c3ce42d5d06fef97d5fe3e71da87f78824649 bl_80_1 0x128619e7dff8d5c93eefb42f3b1517f949368e52f5be27e8decec825bc1de4463c2c0b313998129d5833d2858524573321bcca25483addb036078b1515e797b5fd5c4e2c1560f03485ef5121170a840fd4e3b2fc686ad859d79cb89d5e00676fcbe78b9bb8e39d0d639fb08e5f3 = true := by decide +kernel
  have hq_80_1 : Nat.Prime 0x128619e7dff8d5c93eefb42f3b1517f949368e52f5be27e8decec825bc1de4463c2c0b313998129d5833d2858524573321bcca25483addb036078b1515e797b5fd5c4e2c1560f03485ef5121170a840fd4e3b2fc686ad859d79cb89d5e00676fcbe78b9bb8e39d0d639fb08e5f3 := block_sound 0x317c1d12f3a701eceac4f5dbcaca0028a1f82d1bf310dce10ef704a641281f1d46693795b9508416bfce1eb604fb5ba702a73adb36b7489eecb35558e4b1c4e9ef37c5c3ce42d5d06fef97d5fe3e71da87f78824649 bl_80_1 0x128619e7dff8d5c93eefb42f3b1517f949368e52f5be27e8decec825bc1de4463c2c0b313998129d5833d2858524573321bcca25483addb036078b1515e797b5fd5c4e2c1560f03485ef5121170a840fd4e3b2fc686ad859d79cb89d5e00676fcbe78b9bb8e39d0d639fb08e5f3 hq_80_2 hb_80_1
  have hb_80_0 : verifyBlock 0x128619e7dff8d5c93eefb42f3b1517f949368e52f5be27e8decec825bc1de4463c2c0b313998129d5833d2858524573321bcca25483addb036078b1515e797b5fd5c4e2c1560f03485ef5121170a840fd4e3b2fc686ad859d79cb89d5e00676fcbe78b9bb8e39d0d639fb08e5f3 bl_80_0 (polyPAcc 80 4670 0) = true := by decide +kernel
  have hq_80_0 : Nat.Prime (polyPAcc 80 4670 0) := block_sound 0x128619e7dff8d5c93eefb42f3b1517f949368e52f5be27e8decec825bc1de4463c2c0b313998129d5833d2858524573321bcca25483addb036078b1515e797b5fd5c4e2c1560f03485ef5121170a840fd4e3b2fc686ad859d79cb89d5e00676fcbe78b9bb8e39d0d639fb08e5f3 bl_80_0 (polyPAcc 80 4670 0) hq_80_1 hb_80_0
  have hp_80 : Nat.Prime (polyPAcc 80 4670 0) := hq_80_0
  have hterm_81 : 85102232227 ∈ termPrimes := by decide +kernel
  have hq_81_3 : Nat.Prime 85102232227 := term_ok _ hterm_81
  have hb_81_2 : verifyBlock 0x13d07d02a3 bl_81_2 0x1ce654c1a8e70c7e3cf3dace4014b = true := by decide +kernel
  have hq_81_2 : Nat.Prime 0x1ce654c1a8e70c7e3cf3dace4014b := block_sound 0x13d07d02a3 bl_81_2 0x1ce654c1a8e70c7e3cf3dace4014b hq_81_3 hb_81_2
  have hb_81_1 : verifyBlock 0x1ce654c1a8e70c7e3cf3dace4014b bl_81_1 0xa9b89954c38a7acb64cb3f0b90131469b13d5a5b017ce209870e7b79fcc05070a961b58fedf9f072c1 = true := by decide +kernel
  have hq_81_1 : Nat.Prime 0xa9b89954c38a7acb64cb3f0b90131469b13d5a5b017ce209870e7b79fcc05070a961b58fedf9f072c1 := block_sound 0x1ce654c1a8e70c7e3cf3dace4014b bl_81_1 0xa9b89954c38a7acb64cb3f0b90131469b13d5a5b017ce209870e7b79fcc05070a961b58fedf9f072c1 hq_81_2 hb_81_1
  have hb_81_0 : verifyBlock 0xa9b89954c38a7acb64cb3f0b90131469b13d5a5b017ce209870e7b79fcc05070a961b58fedf9f072c1 bl_81_0 (polyPAcc 81 93 0) = true := by decide +kernel
  have hq_81_0 : Nat.Prime (polyPAcc 81 93 0) := block_sound 0xa9b89954c38a7acb64cb3f0b90131469b13d5a5b017ce209870e7b79fcc05070a961b58fedf9f072c1 bl_81_0 (polyPAcc 81 93 0) hq_81_1 hb_81_0
  have hp_81 : Nat.Prime (polyPAcc 81 93 0) := hq_81_0
  have hterm_82 : 141009706871273 ∈ termPrimes := by decide +kernel
  have hq_82_4 : Nat.Prime 141009706871273 := term_ok _ hterm_82
  have hb_82_3 : verifyBlock 0x803f617ce9e9 bl_82_3 0x1b44d02f5fb15570bdba7f6de0d0f80c1ec616d636fd = true := by decide +kernel
  have hq_82_3 : Nat.Prime 0x1b44d02f5fb15570bdba7f6de0d0f80c1ec616d636fd := block_sound 0x803f617ce9e9 bl_82_3 0x1b44d02f5fb15570bdba7f6de0d0f80c1ec616d636fd hq_82_4 hb_82_3
  have hb_82_2 : verifyBlock 0x1b44d02f5fb15570bdba7f6de0d0f80c1ec616d636fd bl_82_2 0x149766f5cd5f7ec7f16b06510515453d65f8de93785d6aae12210fae76524e7a7638e0b79bd85218e10411d631e5f = true := by decide +kernel
  have hq_82_2 : Nat.Prime 0x149766f5cd5f7ec7f16b06510515453d65f8de93785d6aae12210fae76524e7a7638e0b79bd85218e10411d631e5f := block_sound 0x1b44d02f5fb15570bdba7f6de0d0f80c1ec616d636fd bl_82_2 0x149766f5cd5f7ec7f16b06510515453d65f8de93785d6aae12210fae76524e7a7638e0b79bd85218e10411d631e5f hq_82_3 hb_82_2
  have hb_82_1 : verifyBlock 0x149766f5cd5f7ec7f16b06510515453d65f8de93785d6aae12210fae76524e7a7638e0b79bd85218e10411d631e5f bl_82_1 0x1e4758495cc0b27bcf5956d851a92cdd9b8300888a3d0fc58b9cbb9c1402d14f8fb0ae86437b1c2a34c9020ee4fc3a19f6dfe576ef26726dd15dcb320933b1334f021da1d3 = true := by decide +kernel
  have hq_82_1 : Nat.Prime 0x1e4758495cc0b27bcf5956d851a92cdd9b8300888a3d0fc58b9cbb9c1402d14f8fb0ae86437b1c2a34c9020ee4fc3a19f6dfe576ef26726dd15dcb320933b1334f021da1d3 := block_sound 0x149766f5cd5f7ec7f16b06510515453d65f8de93785d6aae12210fae76524e7a7638e0b79bd85218e10411d631e5f bl_82_1 0x1e4758495cc0b27bcf5956d851a92cdd9b8300888a3d0fc58b9cbb9c1402d14f8fb0ae86437b1c2a34c9020ee4fc3a19f6dfe576ef26726dd15dcb320933b1334f021da1d3 hq_82_2 hb_82_1
  have hb_82_0 : verifyBlock 0x1e4758495cc0b27bcf5956d851a92cdd9b8300888a3d0fc58b9cbb9c1402d14f8fb0ae86437b1c2a34c9020ee4fc3a19f6dfe576ef26726dd15dcb320933b1334f021da1d3 bl_82_0 (polyPAcc 82 361 0) = true := by decide +kernel
  have hq_82_0 : Nat.Prime (polyPAcc 82 361 0) := block_sound 0x1e4758495cc0b27bcf5956d851a92cdd9b8300888a3d0fc58b9cbb9c1402d14f8fb0ae86437b1c2a34c9020ee4fc3a19f6dfe576ef26726dd15dcb320933b1334f021da1d3 bl_82_0 (polyPAcc 82 361 0) hq_82_1 hb_82_0
  have hp_82 : Nat.Prime (polyPAcc 82 361 0) := hq_82_0
  have hterm_83 : 1821349719493 ∈ termPrimes := by decide +kernel
  have hq_83_6 : Nat.Prime 1821349719493 := term_ok _ hterm_83
  have hb_83_5 : verifyBlock 0x1a810e72dc5 bl_83_5 0xa8cf5e356e9829c1 = true := by decide +kernel
  have hq_83_5 : Nat.Prime 0xa8cf5e356e9829c1 := block_sound 0x1a810e72dc5 bl_83_5 0xa8cf5e356e9829c1 hq_83_6 hb_83_5
  have hb_83_4 : verifyBlock 0xa8cf5e356e9829c1 bl_83_4 0x34b1f4d24723270dd0db36d2b2da6f540a9ee4cadb2aec1261b8b4ba4401f7acb = true := by decide +kernel
  have hq_83_4 : Nat.Prime 0x34b1f4d24723270dd0db36d2b2da6f540a9ee4cadb2aec1261b8b4ba4401f7acb := block_sound 0xa8cf5e356e9829c1 bl_83_4 0x34b1f4d24723270dd0db36d2b2da6f540a9ee4cadb2aec1261b8b4ba4401f7acb hq_83_5 hb_83_4
  have hb_83_3 : verifyBlock 0x34b1f4d24723270dd0db36d2b2da6f540a9ee4cadb2aec1261b8b4ba4401f7acb bl_83_3 0x192453d1c0e2a4ff405342a272b87ff7c3fb326f283382863d214d81d8cb8c4c4511374a7bfb56d3ebb9ebcc31b3e988f4273cf71ee4002e0b = true := by decide +kernel
  have hq_83_3 : Nat.Prime 0x192453d1c0e2a4ff405342a272b87ff7c3fb326f283382863d214d81d8cb8c4c4511374a7bfb56d3ebb9ebcc31b3e988f4273cf71ee4002e0b := block_sound 0x34b1f4d24723270dd0db36d2b2da6f540a9ee4cadb2aec1261b8b4ba4401f7acb bl_83_3 0x192453d1c0e2a4ff405342a272b87ff7c3fb326f283382863d214d81d8cb8c4c4511374a7bfb56d3ebb9ebcc31b3e988f4273cf71ee4002e0b hq_83_4 hb_83_3
  have hb_83_2 : verifyBlock 0x192453d1c0e2a4ff405342a272b87ff7c3fb326f283382863d214d81d8cb8c4c4511374a7bfb56d3ebb9ebcc31b3e988f4273cf71ee4002e0b bl_83_2 0x7df4c0dd9e7b427872b0dd85bbfab4c2c881dff2fd9305745861b1bec96e816bfc5e16ccdc42cbd9a627999e55199c1d0206482a3bff9b510c83a1864777bd4593df0898a75b46c5ac43bb742753b20f141ca1 = true := by decide +kernel
  have hq_83_2 : Nat.Prime 0x7df4c0dd9e7b427872b0dd85bbfab4c2c881dff2fd9305745861b1bec96e816bfc5e16ccdc42cbd9a627999e55199c1d0206482a3bff9b510c83a1864777bd4593df0898a75b46c5ac43bb742753b20f141ca1 := block_sound 0x192453d1c0e2a4ff405342a272b87ff7c3fb326f283382863d214d81d8cb8c4c4511374a7bfb56d3ebb9ebcc31b3e988f4273cf71ee4002e0b bl_83_2 0x7df4c0dd9e7b427872b0dd85bbfab4c2c881dff2fd9305745861b1bec96e816bfc5e16ccdc42cbd9a627999e55199c1d0206482a3bff9b510c83a1864777bd4593df0898a75b46c5ac43bb742753b20f141ca1 hq_83_3 hb_83_2
  have hb_83_1 : verifyBlock 0x7df4c0dd9e7b427872b0dd85bbfab4c2c881dff2fd9305745861b1bec96e816bfc5e16ccdc42cbd9a627999e55199c1d0206482a3bff9b510c83a1864777bd4593df0898a75b46c5ac43bb742753b20f141ca1 bl_83_1 0x8008df38c39ac0fb89cfd93bfb200bf337544646077627476b8f6cde466064c632da12835045044cc66695af5be1826ea5ce3d2eca304843ce5870f5d0d1ef14eb2ffa343dcd37d5500a5eae67b91f35a6fa1eb384145864839c45ea9aa813efd = true := by decide +kernel
  have hq_83_1 : Nat.Prime 0x8008df38c39ac0fb89cfd93bfb200bf337544646077627476b8f6cde466064c632da12835045044cc66695af5be1826ea5ce3d2eca304843ce5870f5d0d1ef14eb2ffa343dcd37d5500a5eae67b91f35a6fa1eb384145864839c45ea9aa813efd := block_sound 0x7df4c0dd9e7b427872b0dd85bbfab4c2c881dff2fd9305745861b1bec96e816bfc5e16ccdc42cbd9a627999e55199c1d0206482a3bff9b510c83a1864777bd4593df0898a75b46c5ac43bb742753b20f141ca1 bl_83_1 0x8008df38c39ac0fb89cfd93bfb200bf337544646077627476b8f6cde466064c632da12835045044cc66695af5be1826ea5ce3d2eca304843ce5870f5d0d1ef14eb2ffa343dcd37d5500a5eae67b91f35a6fa1eb384145864839c45ea9aa813efd hq_83_2 hb_83_1
  have hb_83_0 : verifyBlock 0x8008df38c39ac0fb89cfd93bfb200bf337544646077627476b8f6cde466064c632da12835045044cc66695af5be1826ea5ce3d2eca304843ce5870f5d0d1ef14eb2ffa343dcd37d5500a5eae67b91f35a6fa1eb384145864839c45ea9aa813efd bl_83_0 (polyPAcc 83 1848 0) = true := by decide +kernel
  have hq_83_0 : Nat.Prime (polyPAcc 83 1848 0) := block_sound 0x8008df38c39ac0fb89cfd93bfb200bf337544646077627476b8f6cde466064c632da12835045044cc66695af5be1826ea5ce3d2eca304843ce5870f5d0d1ef14eb2ffa343dcd37d5500a5eae67b91f35a6fa1eb384145864839c45ea9aa813efd bl_83_0 (polyPAcc 83 1848 0) hq_83_1 hb_83_0
  have hp_83 : Nat.Prime (polyPAcc 83 1848 0) := hq_83_0
  have hterm_84 : 1663460131 ∈ termPrimes := by decide +kernel
  have hq_84_4 : Nat.Prime 1663460131 := term_ok _ hterm_84
  have hb_84_3 : verifyBlock 0x63266323 bl_84_3 0x2e9e9fda0dc67e12c5d85f003afa578f = true := by decide +kernel
  have hq_84_3 : Nat.Prime 0x2e9e9fda0dc67e12c5d85f003afa578f := block_sound 0x63266323 bl_84_3 0x2e9e9fda0dc67e12c5d85f003afa578f hq_84_4 hb_84_3
  have hb_84_2 : verifyBlock 0x2e9e9fda0dc67e12c5d85f003afa578f bl_84_2 0x679dd8c433c11040052b822ce746ec6028930f34fdecdf4eac331cc959333c8a7f9235250259cda9ee899e7cf1 = true := by decide +kernel
  have hq_84_2 : Nat.Prime 0x679dd8c433c11040052b822ce746ec6028930f34fdecdf4eac331cc959333c8a7f9235250259cda9ee899e7cf1 := block_sound 0x2e9e9fda0dc67e12c5d85f003afa578f bl_84_2 0x679dd8c433c11040052b822ce746ec6028930f34fdecdf4eac331cc959333c8a7f9235250259cda9ee899e7cf1 hq_84_3 hb_84_2
  have hb_84_1 : verifyBlock 0x679dd8c433c11040052b822ce746ec6028930f34fdecdf4eac331cc959333c8a7f9235250259cda9ee899e7cf1 bl_84_1 0x498274aaf3827b726e15aa33c3f9d35535dd3c5fb92a16a4a643ff2d1433c52794acc5bdedde6937dbfa5e31a317c435e7bf84975cb335b7bdfbecf389d73dc54a91384123bd381c9 = true := by decide +kernel
  have hq_84_1 : Nat.Prime 0x498274aaf3827b726e15aa33c3f9d35535dd3c5fb92a16a4a643ff2d1433c52794acc5bdedde6937dbfa5e31a317c435e7bf84975cb335b7bdfbecf389d73dc54a91384123bd381c9 := block_sound 0x679dd8c433c11040052b822ce746ec6028930f34fdecdf4eac331cc959333c8a7f9235250259cda9ee899e7cf1 bl_84_1 0x498274aaf3827b726e15aa33c3f9d35535dd3c5fb92a16a4a643ff2d1433c52794acc5bdedde6937dbfa5e31a317c435e7bf84975cb335b7bdfbecf389d73dc54a91384123bd381c9 hq_84_2 hb_84_1
  have hb_84_0 : verifyBlock 0x498274aaf3827b726e15aa33c3f9d35535dd3c5fb92a16a4a643ff2d1433c52794acc5bdedde6937dbfa5e31a317c435e7bf84975cb335b7bdfbecf389d73dc54a91384123bd381c9 bl_84_0 (polyPAcc 84 462 0) = true := by decide +kernel
  have hq_84_0 : Nat.Prime (polyPAcc 84 462 0) := block_sound 0x498274aaf3827b726e15aa33c3f9d35535dd3c5fb92a16a4a643ff2d1433c52794acc5bdedde6937dbfa5e31a317c435e7bf84975cb335b7bdfbecf389d73dc54a91384123bd381c9 bl_84_0 (polyPAcc 84 462 0) hq_84_1 hb_84_0
  have hp_84 : Nat.Prime (polyPAcc 84 462 0) := hq_84_0
  have hterm_85 : 7288815991 ∈ termPrimes := by decide +kernel
  have hq_85_3 : Nat.Prime 7288815991 := term_ok _ hterm_85
  have hb_85_2 : verifyBlock 0x1b2728177 bl_85_2 0x3ae3dc4dce73c5bf9a0542da78dbbc1dcf3f9 = true := by decide +kernel
  have hq_85_2 : Nat.Prime 0x3ae3dc4dce73c5bf9a0542da78dbbc1dcf3f9 := block_sound 0x1b2728177 bl_85_2 0x3ae3dc4dce73c5bf9a0542da78dbbc1dcf3f9 hq_85_3 hb_85_2
  have hb_85_1 : verifyBlock 0x3ae3dc4dce73c5bf9a0542da78dbbc1dcf3f9 bl_85_1 0x2cb61256381ad5f0833119d8eadf6cedd05dd27fa3263a220acc95b1b9863fa9dab455a6c2202ad965d580867fa6ce5f955 = true := by decide +kernel
  have hq_85_1 : Nat.Prime 0x2cb61256381ad5f0833119d8eadf6cedd05dd27fa3263a220acc95b1b9863fa9dab455a6c2202ad965d580867fa6ce5f955 := block_sound 0x3ae3dc4dce73c5bf9a0542da78dbbc1dcf3f9 bl_85_1 0x2cb61256381ad5f0833119d8eadf6cedd05dd27fa3263a220acc95b1b9863fa9dab455a6c2202ad965d580867fa6ce5f955 hq_85_2 hb_85_1
  have hb_85_0 : verifyBlock 0x2cb61256381ad5f0833119d8eadf6cedd05dd27fa3263a220acc95b1b9863fa9dab455a6c2202ad965d580867fa6ce5f955 bl_85_0 (polyPAcc 85 99 0) = true := by decide +kernel
  have hq_85_0 : Nat.Prime (polyPAcc 85 99 0) := block_sound 0x2cb61256381ad5f0833119d8eadf6cedd05dd27fa3263a220acc95b1b9863fa9dab455a6c2202ad965d580867fa6ce5f955 bl_85_0 (polyPAcc 85 99 0) hq_85_1 hb_85_0
  have hp_85 : Nat.Prime (polyPAcc 85 99 0) := hq_85_0
  have hterm_86 : 1591536343 ∈ termPrimes := by decide +kernel
  have hq_86_3 : Nat.Prime 1591536343 := term_ok _ hterm_86
  have hb_86_2 : verifyBlock 0x5edcead7 bl_86_2 0xc100b69d85507735b7d63726b185f42fb395975767 = true := by decide +kernel
  have hq_86_2 : Nat.Prime 0xc100b69d85507735b7d63726b185f42fb395975767 := block_sound 0x5edcead7 bl_86_2 0xc100b69d85507735b7d63726b185f42fb395975767 hq_86_3 hb_86_2
  have hb_86_1 : verifyBlock 0xc100b69d85507735b7d63726b185f42fb395975767 bl_86_1 0x128082f8e9291384f37d1bdb602f02e3e3113c68edf80dccb4a755834715ccbf07bb5d62ffb855d25a376cac00c96d49 = true := by decide +kernel
  have hq_86_1 : Nat.Prime 0x128082f8e9291384f37d1bdb602f02e3e3113c68edf80dccb4a755834715ccbf07bb5d62ffb855d25a376cac00c96d49 := block_sound 0xc100b69d85507735b7d63726b185f42fb395975767 bl_86_1 0x128082f8e9291384f37d1bdb602f02e3e3113c68edf80dccb4a755834715ccbf07bb5d62ffb855d25a376cac00c96d49 hq_86_2 hb_86_1
  have hb_86_0 : verifyBlock 0x128082f8e9291384f37d1bdb602f02e3e3113c68edf80dccb4a755834715ccbf07bb5d62ffb855d25a376cac00c96d49 bl_86_0 (polyPAcc 86 125 0) = true := by decide +kernel
  have hq_86_0 : Nat.Prime (polyPAcc 86 125 0) := block_sound 0x128082f8e9291384f37d1bdb602f02e3e3113c68edf80dccb4a755834715ccbf07bb5d62ffb855d25a376cac00c96d49 bl_86_0 (polyPAcc 86 125 0) hq_86_1 hb_86_0
  have hp_86 : Nat.Prime (polyPAcc 86 125 0) := hq_86_0
  have hterm_87 : 122154385181 ∈ termPrimes := by decide +kernel
  have hq_87_4 : Nat.Prime 122154385181 := term_ok _ hterm_87
  have hb_87_3 : verifyBlock 0x1c70f7ff1d bl_87_3 0x3307924964bacb9ef2a6e9d992b06d019e3a083c858e5a9ace9 = true := by decide +kernel
  have hq_87_3 : Nat.Prime 0x3307924964bacb9ef2a6e9d992b06d019e3a083c858e5a9ace9 := block_sound 0x1c70f7ff1d bl_87_3 0x3307924964bacb9ef2a6e9d992b06d019e3a083c858e5a9ace9 hq_87_4 hb_87_3
  have hb_87_2 : verifyBlock 0x3307924964bacb9ef2a6e9d992b06d019e3a083c858e5a9ace9 bl_87_2 0x52227dc138f30330a88343e2d3e812e010620ada5bacd557fe7af90fc5c37e22cdf03a59d28bf372f7565a284eecbf = true := by decide +kernel
  have hq_87_2 : Nat.Prime 0x52227dc138f30330a88343e2d3e812e010620ada5bacd557fe7af90fc5c37e22cdf03a59d28bf372f7565a284eecbf := block_sound 0x3307924964bacb9ef2a6e9d992b06d019e3a083c858e5a9ace9 bl_87_2 0x52227dc138f30330a88343e2d3e812e010620ada5bacd557fe7af90fc5c37e22cdf03a59d28bf372f7565a284eecbf hq_87_3 hb_87_2
  have hb_87_1 : verifyBlock 0x52227dc138f30330a88343e2d3e812e010620ada5bacd557fe7af90fc5c37e22cdf03a59d28bf372f7565a284eecbf bl_87_1 0x449ff08b84ff83552f886777299e7b730d38f20b6040da86da1238de546397a9a0e9d1e752fb8a75bfce5c1d74104d5008c6af9e7a958edb4752c864a36d8b0bded42f1322536a95c6ee32d7 = true := by decide +kernel
  have hq_87_1 : Nat.Prime 0x449ff08b84ff83552f886777299e7b730d38f20b6040da86da1238de546397a9a0e9d1e752fb8a75bfce5c1d74104d5008c6af9e7a958edb4752c864a36d8b0bded42f1322536a95c6ee32d7 := block_sound 0x52227dc138f30330a88343e2d3e812e010620ada5bacd557fe7af90fc5c37e22cdf03a59d28bf372f7565a284eecbf bl_87_1 0x449ff08b84ff83552f886777299e7b730d38f20b6040da86da1238de546397a9a0e9d1e752fb8a75bfce5c1d74104d5008c6af9e7a958edb4752c864a36d8b0bded42f1322536a95c6ee32d7 hq_87_2 hb_87_1
  have hb_87_0 : verifyBlock 0x449ff08b84ff83552f886777299e7b730d38f20b6040da86da1238de546397a9a0e9d1e752fb8a75bfce5c1d74104d5008c6af9e7a958edb4752c864a36d8b0bded42f1322536a95c6ee32d7 bl_87_0 (polyPAcc 87 390 0) = true := by decide +kernel
  have hq_87_0 : Nat.Prime (polyPAcc 87 390 0) := block_sound 0x449ff08b84ff83552f886777299e7b730d38f20b6040da86da1238de546397a9a0e9d1e752fb8a75bfce5c1d74104d5008c6af9e7a958edb4752c864a36d8b0bded42f1322536a95c6ee32d7 bl_87_0 (polyPAcc 87 390 0) hq_87_1 hb_87_0
  have hp_87 : Nat.Prime (polyPAcc 87 390 0) := hq_87_0
  have hterm_88 : 109419760441 ∈ termPrimes := by decide +kernel
  have hq_88_3 : Nat.Prime 109419760441 := term_ok _ hterm_88
  have hb_88_2 : verifyBlock 0x1979ed0b39 bl_88_2 0x1664c06c91d111ee08ba843cdc248d25999daf25e9dd6eb = true := by decide +kernel
  have hq_88_2 : Nat.Prime 0x1664c06c91d111ee08ba843cdc248d25999daf25e9dd6eb := block_sound 0x1979ed0b39 bl_88_2 0x1664c06c91d111ee08ba843cdc248d25999daf25e9dd6eb hq_88_3 hb_88_2
  have hb_88_1 : verifyBlock 0x1664c06c91d111ee08ba843cdc248d25999daf25e9dd6eb bl_88_1 0x10c398b81c8ad0c4b7303ef30b73fb4296415d78f1c1e0a8e72cd1451f7e9dfc438dd7bccf4aeaa892f229b82965f21296e1 = true := by decide +kernel
  have hq_88_1 : Nat.Prime 0x10c398b81c8ad0c4b7303ef30b73fb4296415d78f1c1e0a8e72cd1451f7e9dfc438dd7bccf4aeaa892f229b82965f21296e1 := block_sound 0x1664c06c91d111ee08ba843cdc248d25999daf25e9dd6eb bl_88_1 0x10c398b81c8ad0c4b7303ef30b73fb4296415d78f1c1e0a8e72cd1451f7e9dfc438dd7bccf4aeaa892f229b82965f21296e1 hq_88_2 hb_88_1
  have hb_88_0 : verifyBlock 0x10c398b81c8ad0c4b7303ef30b73fb4296415d78f1c1e0a8e72cd1451f7e9dfc438dd7bccf4aeaa892f229b82965f21296e1 bl_88_0 (polyPAcc 88 92 0) = true := by decide +kernel
  have hq_88_0 : Nat.Prime (polyPAcc 88 92 0) := block_sound 0x10c398b81c8ad0c4b7303ef30b73fb4296415d78f1c1e0a8e72cd1451f7e9dfc438dd7bccf4aeaa892f229b82965f21296e1 bl_88_0 (polyPAcc 88 92 0) hq_88_1 hb_88_0
  have hp_88 : Nat.Prime (polyPAcc 88 92 0) := hq_88_0
  have hterm_89 : 3118471145173 ∈ termPrimes := by decide +kernel
  have hq_89_4 : Nat.Prime 3118471145173 := term_ok _ hterm_89
  have hb_89_3 : verifyBlock 0x2d6135d66d5 bl_89_3 0xcee0f8295274ec3e7a9b95dc3d5 = true := by decide +kernel
  have hq_89_3 : Nat.Prime 0xcee0f8295274ec3e7a9b95dc3d5 := block_sound 0x2d6135d66d5 bl_89_3 0xcee0f8295274ec3e7a9b95dc3d5 hq_89_4 hb_89_3
  have hb_89_2 : verifyBlock 0xcee0f8295274ec3e7a9b95dc3d5 bl_89_2 0xd66f2221304b5311be0cbb4e80957e654dd85c271920fcfb045b501eba2334437c25b045cdc6a49 = true := by decide +kernel
  have hq_89_2 : Nat.Prime 0xd66f2221304b5311be0cbb4e80957e654dd85c271920fcfb045b501eba2334437c25b045cdc6a49 := block_sound 0xcee0f8295274ec3e7a9b95dc3d5 bl_89_2 0xd66f2221304b5311be0cbb4e80957e654dd85c271920fcfb045b501eba2334437c25b045cdc6a49 hq_89_3 hb_89_2
  have hb_89_1 : verifyBlock 0xd66f2221304b5311be0cbb4e80957e654dd85c271920fcfb045b501eba2334437c25b045cdc6a49 bl_89_1 0x2c56c1ceaec2a1578e1d082346c4f37bd1c2604580e37f680464a60dcc9b4fe5ac73d8c153af75a30a5edbda606799d75d9a305ab0492fb3b01e57a4dd6aab11496f = true := by decide +kernel
  have hq_89_1 : Nat.Prime 0x2c56c1ceaec2a1578e1d082346c4f37bd1c2604580e37f680464a60dcc9b4fe5ac73d8c153af75a30a5edbda606799d75d9a305ab0492fb3b01e57a4dd6aab11496f := block_sound 0xd66f2221304b5311be0cbb4e80957e654dd85c271920fcfb045b501eba2334437c25b045cdc6a49 bl_89_1 0x2c56c1ceaec2a1578e1d082346c4f37bd1c2604580e37f680464a60dcc9b4fe5ac73d8c153af75a30a5edbda606799d75d9a305ab0492fb3b01e57a4dd6aab11496f hq_89_2 hb_89_1
  have hb_89_0 : verifyBlock 0x2c56c1ceaec2a1578e1d082346c4f37bd1c2604580e37f680464a60dcc9b4fe5ac73d8c153af75a30a5edbda606799d75d9a305ab0492fb3b01e57a4dd6aab11496f bl_89_0 (polyPAcc 89 237 0) = true := by decide +kernel
  have hq_89_0 : Nat.Prime (polyPAcc 89 237 0) := block_sound 0x2c56c1ceaec2a1578e1d082346c4f37bd1c2604580e37f680464a60dcc9b4fe5ac73d8c153af75a30a5edbda606799d75d9a305ab0492fb3b01e57a4dd6aab11496f bl_89_0 (polyPAcc 89 237 0) hq_89_1 hb_89_0
  have hp_89 : Nat.Prime (polyPAcc 89 237 0) := hq_89_0
  have hterm_90 : 28398499771387 ∈ termPrimes := by decide +kernel
  have hq_90_5 : Nat.Prime 28398499771387 := term_ok _ hterm_90
  have hb_90_4 : verifyBlock 0x19d40a7db3fb bl_90_4 0x4adce81c158b7a74654c667e1751c3fa7fecfcea80be64ee28f = true := by decide +kernel
  have hq_90_4 : Nat.Prime 0x4adce81c158b7a74654c667e1751c3fa7fecfcea80be64ee28f := block_sound 0x19d40a7db3fb bl_90_4 0x4adce81c158b7a74654c667e1751c3fa7fecfcea80be64ee28f hq_90_5 hb_90_4
  have hb_90_3 : verifyBlock 0x4adce81c158b7a74654c667e1751c3fa7fecfcea80be64ee28f bl_90_3 0x149bd3591d7c84815644a917527325d4f670ea2f07e9da79c6a6c15a22e215f15a79c9593d71418560ff8e654e507dddc8d1 = true := by decide +kernel
  have hq_90_3 : Nat.Prime 0x149bd3591d7c84815644a917527325d4f670ea2f07e9da79c6a6c15a22e215f15a79c9593d71418560ff8e654e507dddc8d1 := block_sound 0x4adce81c158b7a74654c667e1751c3fa7fecfcea80be64ee28f bl_90_3 0x149bd3591d7c84815644a917527325d4f670ea2f07e9da79c6a6c15a22e215f15a79c9593d71418560ff8e654e507dddc8d1 hq_90_4 hb_90_3
  have hb_90_2 : verifyBlock 0x149bd3591d7c84815644a917527325d4f670ea2f07e9da79c6a6c15a22e215f15a79c9593d71418560ff8e654e507dddc8d1 bl_90_2 0x494dd27698c371592024ef33c554caa6bf2141e90369bd684168681e2d77c569c4098ac92da6ec1141933f77f68fe43d126e8642069b4508cdf24b7b4392b27de1c4aa36b = true := by decide +kernel
  have hq_90_2 : Nat.Prime 0x494dd27698c371592024ef33c554caa6bf2141e90369bd684168681e2d77c569c4098ac92da6ec1141933f77f68fe43d126e8642069b4508cdf24b7b4392b27de1c4aa36b := block_sound 0x149bd3591d7c84815644a917527325d4f670ea2f07e9da79c6a6c15a22e215f15a79c9593d71418560ff8e654e507dddc8d1 bl_90_2 0x494dd27698c371592024ef33c554caa6bf2141e90369bd684168681e2d77c569c4098ac92da6ec1141933f77f68fe43d126e8642069b4508cdf24b7b4392b27de1c4aa36b hq_90_3 hb_90_2
  have hb_90_1 : verifyBlock 0x494dd27698c371592024ef33c554caa6bf2141e90369bd684168681e2d77c569c4098ac92da6ec1141933f77f68fe43d126e8642069b4508cdf24b7b4392b27de1c4aa36b bl_90_1 0x1055950273db3a95b78fe287ca457b4f24d55db8845ce795126aeda5f921958770487243697696122bbf2d66b4cb3fca452860edf5c19a775361afb8fadbf9fb838766035d88345e5364263be518284cd1c4ca284ed41232c691b4c244d = true := by decide +kernel
  have hq_90_1 : Nat.Prime 0x1055950273db3a95b78fe287ca457b4f24d55db8845ce795126aeda5f921958770487243697696122bbf2d66b4cb3fca452860edf5c19a775361afb8fadbf9fb838766035d88345e5364263be518284cd1c4ca284ed41232c691b4c244d := block_sound 0x494dd27698c371592024ef33c554caa6bf2141e90369bd684168681e2d77c569c4098ac92da6ec1141933f77f68fe43d126e8642069b4508cdf24b7b4392b27de1c4aa36b bl_90_1 0x1055950273db3a95b78fe287ca457b4f24d55db8845ce795126aeda5f921958770487243697696122bbf2d66b4cb3fca452860edf5c19a775361afb8fadbf9fb838766035d88345e5364263be518284cd1c4ca284ed41232c691b4c244d hq_90_2 hb_90_1
  have hb_90_0 : verifyBlock 0x1055950273db3a95b78fe287ca457b4f24d55db8845ce795126aeda5f921958770487243697696122bbf2d66b4cb3fca452860edf5c19a775361afb8fadbf9fb838766035d88345e5364263be518284cd1c4ca284ed41232c691b4c244d bl_90_0 (polyPAcc 90 933 0) = true := by decide +kernel
  have hq_90_0 : Nat.Prime (polyPAcc 90 933 0) := block_sound 0x1055950273db3a95b78fe287ca457b4f24d55db8845ce795126aeda5f921958770487243697696122bbf2d66b4cb3fca452860edf5c19a775361afb8fadbf9fb838766035d88345e5364263be518284cd1c4ca284ed41232c691b4c244d bl_90_0 (polyPAcc 90 933 0) hq_90_1 hb_90_0
  have hp_90 : Nat.Prime (polyPAcc 90 933 0) := hq_90_0
  have hterm_91 : 17009493788311 ∈ termPrimes := by decide +kernel
  have hq_91_4 : Nat.Prime 17009493788311 := term_ok _ hterm_91
  have hb_91_3 : verifyBlock 0xf7854d5c697 bl_91_3 0x9ca4ace6ef3a485ad9f0a09ab43617d790478a0a76c6ff992f549cd034a13e30e17 = true := by decide +kernel
  have hq_91_3 : Nat.Prime 0x9ca4ace6ef3a485ad9f0a09ab43617d790478a0a76c6ff992f549cd034a13e30e17 := block_sound 0xf7854d5c697 bl_91_3 0x9ca4ace6ef3a485ad9f0a09ab43617d790478a0a76c6ff992f549cd034a13e30e17 hq_91_4 hb_91_3
  have hb_91_2 : verifyBlock 0x9ca4ace6ef3a485ad9f0a09ab43617d790478a0a76c6ff992f549cd034a13e30e17 bl_91_2 0xbcecd17355b7786f50e5060ac56fdc6f3dc137b38ab6c56b06c4798ec88e7bd3b4f3c3590c8ede35b2a419831a138d5a80415761583 = true := by decide +kernel
  have hq_91_2 : Nat.Prime 0xbcecd17355b7786f50e5060ac56fdc6f3dc137b38ab6c56b06c4798ec88e7bd3b4f3c3590c8ede35b2a419831a138d5a80415761583 := block_sound 0x9ca4ace6ef3a485ad9f0a09ab43617d790478a0a76c6ff992f549cd034a13e30e17 bl_91_2 0xbcecd17355b7786f50e5060ac56fdc6f3dc137b38ab6c56b06c4798ec88e7bd3b4f3c3590c8ede35b2a419831a138d5a80415761583 hq_91_3 hb_91_2
  have hb_91_1 : verifyBlock 0xbcecd17355b7786f50e5060ac56fdc6f3dc137b38ab6c56b06c4798ec88e7bd3b4f3c3590c8ede35b2a419831a138d5a80415761583 bl_91_1 0xe375c297d8d78d24f656d14263699aba3e673b76435330fe544816478e455c77cfa3a6d91bfe0f8d6358ba65e0c1fa349b6d1a293d4a7e6b1722b7e698d8e8a4a0f331 = true := by decide +kernel
  have hq_91_1 : Nat.Prime 0xe375c297d8d78d24f656d14263699aba3e673b76435330fe544816478e455c77cfa3a6d91bfe0f8d6358ba65e0c1fa349b6d1a293d4a7e6b1722b7e698d8e8a4a0f331 := block_sound 0xbcecd17355b7786f50e5060ac56fdc6f3dc137b38ab6c56b06c4798ec88e7bd3b4f3c3590c8ede35b2a419831a138d5a80415761583 bl_91_1 0xe375c297d8d78d24f656d14263699aba3e673b76435330fe544816478e455c77cfa3a6d91bfe0f8d6358ba65e0c1fa349b6d1a293d4a7e6b1722b7e698d8e8a4a0f331 hq_91_2 hb_91_1
  have hb_91_0 : verifyBlock 0xe375c297d8d78d24f656d14263699aba3e673b76435330fe544816478e455c77cfa3a6d91bfe0f8d6358ba65e0c1fa349b6d1a293d4a7e6b1722b7e698d8e8a4a0f331 bl_91_0 (polyPAcc 91 172 0) = true := by decide +kernel
  have hq_91_0 : Nat.Prime (polyPAcc 91 172 0) := block_sound 0xe375c297d8d78d24f656d14263699aba3e673b76435330fe544816478e455c77cfa3a6d91bfe0f8d6358ba65e0c1fa349b6d1a293d4a7e6b1722b7e698d8e8a4a0f331 bl_91_0 (polyPAcc 91 172 0) hq_91_1 hb_91_0
  have hp_91 : Nat.Prime (polyPAcc 91 172 0) := hq_91_0
  have hterm_92 : 35690174531593 ∈ termPrimes := by decide +kernel
  have hq_92_5 : Nat.Prime 35690174531593 := term_ok _ hterm_92
  have hb_92_4 : verifyBlock 0x2075c42cc809 bl_92_4 0x5923064f7f358877f64081b1dbd036a94dd492a18d1eb21ebfd = true := by decide +kernel
  have hq_92_4 : Nat.Prime 0x5923064f7f358877f64081b1dbd036a94dd492a18d1eb21ebfd := block_sound 0x2075c42cc809 bl_92_4 0x5923064f7f358877f64081b1dbd036a94dd492a18d1eb21ebfd hq_92_5 hb_92_4
  have hb_92_3 : verifyBlock 0x5923064f7f358877f64081b1dbd036a94dd492a18d1eb21ebfd bl_92_3 0x361281e669965ecbff05ea377d3ecd1530a9baf5517d9b3ede9cfb76ee567948bd8c926f737a80b1b880920713e900a0e864e49 = true := by decide +kernel
  have hq_92_3 : Nat.Prime 0x361281e669965ecbff05ea377d3ecd1530a9baf5517d9b3ede9cfb76ee567948bd8c926f737a80b1b880920713e900a0e864e49 := block_sound 0x5923064f7f358877f64081b1dbd036a94dd492a18d1eb21ebfd bl_92_3 0x361281e669965ecbff05ea377d3ecd1530a9baf5517d9b3ede9cfb76ee567948bd8c926f737a80b1b880920713e900a0e864e49 hq_92_4 hb_92_3
  have hb_92_2 : verifyBlock 0x361281e669965ecbff05ea377d3ecd1530a9baf5517d9b3ede9cfb76ee567948bd8c926f737a80b1b880920713e900a0e864e49 bl_92_2 0xb7439f3f8fa7fcdadc044c793e0ba036f687876ae2727758d552daefac46754b2f436fe150315cb98fe7ca7bf9d27d1483a81e96a8229125ad711248ab1ad14ebdbf98c11094b207ab20d2b409ced631f = true := by decide +kernel
  have hq_92_2 : Nat.Prime 0xb7439f3f8fa7fcdadc044c793e0ba036f687876ae2727758d552daefac46754b2f436fe150315cb98fe7ca7bf9d27d1483a81e96a8229125ad711248ab1ad14ebdbf98c11094b207ab20d2b409ced631f := block_sound 0x361281e669965ecbff05ea377d3ecd1530a9baf5517d9b3ede9cfb76ee567948bd8c926f737a80b1b880920713e900a0e864e49 bl_92_2 0xb7439f3f8fa7fcdadc044c793e0ba036f687876ae2727758d552daefac46754b2f436fe150315cb98fe7ca7bf9d27d1483a81e96a8229125ad711248ab1ad14ebdbf98c11094b207ab20d2b409ced631f hq_92_3 hb_92_2
  have hb_92_1 : verifyBlock 0xb7439f3f8fa7fcdadc044c793e0ba036f687876ae2727758d552daefac46754b2f436fe150315cb98fe7ca7bf9d27d1483a81e96a8229125ad711248ab1ad14ebdbf98c11094b207ab20d2b409ced631f bl_92_1 0x1db4acb659e8134eaad2534fa8b9e3fe5f75aea85ef089f1a7d1e2df05d0da93d0f2adc0dbd93bfd02e9b91ae067c4808836a0a075fd0440278d48b9ada8d8a8ad1e87c64905e97fb2776286211d617dca54e6f88859b194d734b56f = true := by decide +kernel
  have hq_92_1 : Nat.Prime 0x1db4acb659e8134eaad2534fa8b9e3fe5f75aea85ef089f1a7d1e2df05d0da93d0f2adc0dbd93bfd02e9b91ae067c4808836a0a075fd0440278d48b9ada8d8a8ad1e87c64905e97fb2776286211d617dca54e6f88859b194d734b56f := block_sound 0xb7439f3f8fa7fcdadc044c793e0ba036f687876ae2727758d552daefac46754b2f436fe150315cb98fe7ca7bf9d27d1483a81e96a8229125ad711248ab1ad14ebdbf98c11094b207ab20d2b409ced631f bl_92_1 0x1db4acb659e8134eaad2534fa8b9e3fe5f75aea85ef089f1a7d1e2df05d0da93d0f2adc0dbd93bfd02e9b91ae067c4808836a0a075fd0440278d48b9ada8d8a8ad1e87c64905e97fb2776286211d617dca54e6f88859b194d734b56f hq_92_2 hb_92_1
  have hb_92_0 : verifyBlock 0x1db4acb659e8134eaad2534fa8b9e3fe5f75aea85ef089f1a7d1e2df05d0da93d0f2adc0dbd93bfd02e9b91ae067c4808836a0a075fd0440278d48b9ada8d8a8ad1e87c64905e97fb2776286211d617dca54e6f88859b194d734b56f bl_92_0 (polyPAcc 92 606 0) = true := by decide +kernel
  have hq_92_0 : Nat.Prime (polyPAcc 92 606 0) := block_sound 0x1db4acb659e8134eaad2534fa8b9e3fe5f75aea85ef089f1a7d1e2df05d0da93d0f2adc0dbd93bfd02e9b91ae067c4808836a0a075fd0440278d48b9ada8d8a8ad1e87c64905e97fb2776286211d617dca54e6f88859b194d734b56f bl_92_0 (polyPAcc 92 606 0) hq_92_1 hb_92_0
  have hp_92 : Nat.Prime (polyPAcc 92 606 0) := hq_92_0
  have hterm_93 : 11505213104809 ∈ termPrimes := by decide +kernel
  have hq_93_5 : Nat.Prime 11505213104809 := term_ok _ hterm_93
  have hb_93_4 : verifyBlock 0xa76c423e2a9 bl_93_4 0x2c6bb45bc7c510c58c9db = true := by decide +kernel
  have hq_93_4 : Nat.Prime 0x2c6bb45bc7c510c58c9db := block_sound 0xa76c423e2a9 bl_93_4 0x2c6bb45bc7c510c58c9db hq_93_5 hb_93_4
  have hb_93_3 : verifyBlock 0x2c6bb45bc7c510c58c9db bl_93_3 0x1707aa407f77f8e910645d023b0ca6971085657f88d3fdee203e54d5c75396625298b31ddd7f67d54337 = true := by decide +kernel
  have hq_93_3 : Nat.Prime 0x1707aa407f77f8e910645d023b0ca6971085657f88d3fdee203e54d5c75396625298b31ddd7f67d54337 := block_sound 0x2c6bb45bc7c510c58c9db bl_93_3 0x1707aa407f77f8e910645d023b0ca6971085657f88d3fdee203e54d5c75396625298b31ddd7f67d54337 hq_93_4 hb_93_3
  have hb_93_2 : verifyBlock 0x1707aa407f77f8e910645d023b0ca6971085657f88d3fdee203e54d5c75396625298b31ddd7f67d54337 bl_93_2 0x1a8e7a24bbf75defc019601b88293f4b38c886cf1cfd397262e8a40e732e8788fb7173dc90a13968a3ac871e6b45bef569d0e607cc5093152ddba8bb146a279f9 = true := by decide +kernel
  have hq_93_2 : Nat.Prime 0x1a8e7a24bbf75defc019601b88293f4b38c886cf1cfd397262e8a40e732e8788fb7173dc90a13968a3ac871e6b45bef569d0e607cc5093152ddba8bb146a279f9 := block_sound 0x1707aa407f77f8e910645d023b0ca6971085657f88d3fdee203e54d5c75396625298b31ddd7f67d54337 bl_93_2 0x1a8e7a24bbf75defc019601b88293f4b38c886cf1cfd397262e8a40e732e8788fb7173dc90a13968a3ac871e6b45bef569d0e607cc5093152ddba8bb146a279f9 hq_93_3 hb_93_2
  have hb_93_1 : verifyBlock 0x1a8e7a24bbf75defc019601b88293f4b38c886cf1cfd397262e8a40e732e8788fb7173dc90a13968a3ac871e6b45bef569d0e607cc5093152ddba8bb146a279f9 bl_93_1 0x647731aa2a36b57efb87dd688499afc32cbe3b9f07f0fb33e0178186a84e5c629d6425c64532ea9d10850818d33bd3e63e38ff775e8ef241234f338d3b67ea2e7f179e9e306858aacdfefc9c5c519c391124459 = true := by decide +kernel
  have hq_93_1 : Nat.Prime 0x647731aa2a36b57efb87dd688499afc32cbe3b9f07f0fb33e0178186a84e5c629d6425c64532ea9d10850818d33bd3e63e38ff775e8ef241234f338d3b67ea2e7f179e9e306858aacdfefc9c5c519c391124459 := block_sound 0x1a8e7a24bbf75defc019601b88293f4b38c886cf1cfd397262e8a40e732e8788fb7173dc90a13968a3ac871e6b45bef569d0e607cc5093152ddba8bb146a279f9 bl_93_1 0x647731aa2a36b57efb87dd688499afc32cbe3b9f07f0fb33e0178186a84e5c629d6425c64532ea9d10850818d33bd3e63e38ff775e8ef241234f338d3b67ea2e7f179e9e306858aacdfefc9c5c519c391124459 hq_93_2 hb_93_1
  have hb_93_0 : verifyBlock 0x647731aa2a36b57efb87dd688499afc32cbe3b9f07f0fb33e0178186a84e5c629d6425c64532ea9d10850818d33bd3e63e38ff775e8ef241234f338d3b67ea2e7f179e9e306858aacdfefc9c5c519c391124459 bl_93_0 (polyPAcc 93 303 0) = true := by decide +kernel
  have hq_93_0 : Nat.Prime (polyPAcc 93 303 0) := block_sound 0x647731aa2a36b57efb87dd688499afc32cbe3b9f07f0fb33e0178186a84e5c629d6425c64532ea9d10850818d33bd3e63e38ff775e8ef241234f338d3b67ea2e7f179e9e306858aacdfefc9c5c519c391124459 bl_93_0 (polyPAcc 93 303 0) hq_93_1 hb_93_0
  have hp_93 : Nat.Prime (polyPAcc 93 303 0) := hq_93_0
  have hterm_94 : 3772698541 ∈ termPrimes := by decide +kernel
  have hq_94_5 : Nat.Prime 3772698541 := term_ok _ hterm_94
  have hb_94_4 : verifyBlock 0xe0decfad bl_94_4 0x137a52df3e1062bf8c05 = true := by decide +kernel
  have hq_94_4 : Nat.Prime 0x137a52df3e1062bf8c05 := block_sound 0xe0decfad bl_94_4 0x137a52df3e1062bf8c05 hq_94_5 hb_94_4
  have hb_94_3 : verifyBlock 0x137a52df3e1062bf8c05 bl_94_3 0xdf739be3984cc0a3ee703a893ff5a89804446616983f9a396395e7f = true := by decide +kernel
  have hq_94_3 : Nat.Prime 0xdf739be3984cc0a3ee703a893ff5a89804446616983f9a396395e7f := block_sound 0x137a52df3e1062bf8c05 bl_94_3 0xdf739be3984cc0a3ee703a893ff5a89804446616983f9a396395e7f hq_94_4 hb_94_3
  have hb_94_2 : verifyBlock 0xdf739be3984cc0a3ee703a893ff5a89804446616983f9a396395e7f bl_94_2 0x8716fc57d65eb620c8c5e5ebc943d8f08fcaeecfdf04b4b04aa35620504fd7525d2ebd29040b56b60f8fcf3e48f50c4963 = true := by decide +kernel
  have hq_94_2 : Nat.Prime 0x8716fc57d65eb620c8c5e5ebc943d8f08fcaeecfdf04b4b04aa35620504fd7525d2ebd29040b56b60f8fcf3e48f50c4963 := block_sound 0xdf739be3984cc0a3ee703a893ff5a89804446616983f9a396395e7f bl_94_2 0x8716fc57d65eb620c8c5e5ebc943d8f08fcaeecfdf04b4b04aa35620504fd7525d2ebd29040b56b60f8fcf3e48f50c4963 hq_94_3 hb_94_2
  have hb_94_1 : verifyBlock 0x8716fc57d65eb620c8c5e5ebc943d8f08fcaeecfdf04b4b04aa35620504fd7525d2ebd29040b56b60f8fcf3e48f50c4963 bl_94_1 0x8744df158340cae6ec0dab8974d53fa022af29526d668eb96dfa5b6b07a60f7e15bb49cf20aa07ac5a4b589d420859e8c56247c402ebef2c3fb4e3de3fc83666f365e7e43fb18d70a12da247586b = true := by decide +kernel
  have hq_94_1 : Nat.Prime 0x8744df158340cae6ec0dab8974d53fa022af29526d668eb96dfa5b6b07a60f7e15bb49cf20aa07ac5a4b589d420859e8c56247c402ebef2c3fb4e3de3fc83666f365e7e43fb18d70a12da247586b := block_sound 0x8716fc57d65eb620c8c5e5ebc943d8f08fcaeecfdf04b4b04aa35620504fd7525d2ebd29040b56b60f8fcf3e48f50c4963 bl_94_1 0x8744df158340cae6ec0dab8974d53fa022af29526d668eb96dfa5b6b07a60f7e15bb49cf20aa07ac5a4b589d420859e8c56247c402ebef2c3fb4e3de3fc83666f365e7e43fb18d70a12da247586b hq_94_2 hb_94_1
  have hb_94_0 : verifyBlock 0x8744df158340cae6ec0dab8974d53fa022af29526d668eb96dfa5b6b07a60f7e15bb49cf20aa07ac5a4b589d420859e8c56247c402ebef2c3fb4e3de3fc83666f365e7e43fb18d70a12da247586b bl_94_0 (polyPAcc 94 208 0) = true := by decide +kernel
  have hq_94_0 : Nat.Prime (polyPAcc 94 208 0) := block_sound 0x8744df158340cae6ec0dab8974d53fa022af29526d668eb96dfa5b6b07a60f7e15bb49cf20aa07ac5a4b589d420859e8c56247c402ebef2c3fb4e3de3fc83666f365e7e43fb18d70a12da247586b bl_94_0 (polyPAcc 94 208 0) hq_94_1 hb_94_0
  have hp_94 : Nat.Prime (polyPAcc 94 208 0) := hq_94_0
  have hterm_95 : 50905764703 ∈ termPrimes := by decide +kernel
  have hq_95_6 : Nat.Prime 50905764703 := term_ok _ hterm_95
  have hb_95_5 : verifyBlock 0xbda38535f bl_95_5 0x4479fb9f0d52782abe8b3673a3e1c4ca7fa02eb3480c4ec73bcaae6a96a79ea55 = true := by decide +kernel
  have hq_95_5 : Nat.Prime 0x4479fb9f0d52782abe8b3673a3e1c4ca7fa02eb3480c4ec73bcaae6a96a79ea55 := block_sound 0xbda38535f bl_95_5 0x4479fb9f0d52782abe8b3673a3e1c4ca7fa02eb3480c4ec73bcaae6a96a79ea55 hq_95_6 hb_95_5
  have hb_95_4 : verifyBlock 0x4479fb9f0d52782abe8b3673a3e1c4ca7fa02eb3480c4ec73bcaae6a96a79ea55 bl_95_4 0x7011414df31eb95e3e330fe2b033cafa1fd224c7d47fc74d8b523680615d0bea1a40ea4044a3795904491596f02a153760aefb01133d4b = true := by decide +kernel
  have hq_95_4 : Nat.Prime 0x7011414df31eb95e3e330fe2b033cafa1fd224c7d47fc74d8b523680615d0bea1a40ea4044a3795904491596f02a153760aefb01133d4b := block_sound 0x4479fb9f0d52782abe8b3673a3e1c4ca7fa02eb3480c4ec73bcaae6a96a79ea55 bl_95_4 0x7011414df31eb95e3e330fe2b033cafa1fd224c7d47fc74d8b523680615d0bea1a40ea4044a3795904491596f02a153760aefb01133d4b hq_95_5 hb_95_4
  have hb_95_3 : verifyBlock 0x7011414df31eb95e3e330fe2b033cafa1fd224c7d47fc74d8b523680615d0bea1a40ea4044a3795904491596f02a153760aefb01133d4b bl_95_3 0x7f40ceaac248ff434fc873b8452002949f9564b0cb1a0bee7d37cc88d2242a3b85cb762be7d79ea69242bc37bb1779e2810ee2d1e7030f6b7246315cad71748a5f7a9bccc8832efbce5 = true := by decide +kernel
  have hq_95_3 : Nat.Prime 0x7f40ceaac248ff434fc873b8452002949f9564b0cb1a0bee7d37cc88d2242a3b85cb762be7d79ea69242bc37bb1779e2810ee2d1e7030f6b7246315cad71748a5f7a9bccc8832efbce5 := block_sound 0x7011414df31eb95e3e330fe2b033cafa1fd224c7d47fc74d8b523680615d0bea1a40ea4044a3795904491596f02a153760aefb01133d4b bl_95_3 0x7f40ceaac248ff434fc873b8452002949f9564b0cb1a0bee7d37cc88d2242a3b85cb762be7d79ea69242bc37bb1779e2810ee2d1e7030f6b7246315cad71748a5f7a9bccc8832efbce5 hq_95_4 hb_95_3
  have hb_95_2 : verifyBlock 0x7f40ceaac248ff434fc873b8452002949f9564b0cb1a0bee7d37cc88d2242a3b85cb762be7d79ea69242bc37bb1779e2810ee2d1e7030f6b7246315cad71748a5f7a9bccc8832efbce5 bl_95_2 0xeec28c3ca3af08e2811f33495a12a8b1328ec6c24dee258aebe85e540392e45e70df6b75c51970fe1c10d2d18aa1d10ad3408c6cb5903a5f6e6bafe8aafcfcd1ec729d77dd88eeda5f74a3e55398ddacc535a356f = true := by decide +kernel
  have hq_95_2 : Nat.Prime 0xeec28c3ca3af08e2811f33495a12a8b1328ec6c24dee258aebe85e540392e45e70df6b75c51970fe1c10d2d18aa1d10ad3408c6cb5903a5f6e6bafe8aafcfcd1ec729d77dd88eeda5f74a3e55398ddacc535a356f := block_sound 0x7f40ceaac248ff434fc873b8452002949f9564b0cb1a0bee7d37cc88d2242a3b85cb762be7d79ea69242bc37bb1779e2810ee2d1e7030f6b7246315cad71748a5f7a9bccc8832efbce5 bl_95_2 0xeec28c3ca3af08e2811f33495a12a8b1328ec6c24dee258aebe85e540392e45e70df6b75c51970fe1c10d2d18aa1d10ad3408c6cb5903a5f6e6bafe8aafcfcd1ec729d77dd88eeda5f74a3e55398ddacc535a356f hq_95_3 hb_95_2
  have hb_95_1 : verifyBlock 0xeec28c3ca3af08e2811f33495a12a8b1328ec6c24dee258aebe85e540392e45e70df6b75c51970fe1c10d2d18aa1d10ad3408c6cb5903a5f6e6bafe8aafcfcd1ec729d77dd88eeda5f74a3e55398ddacc535a356f bl_95_1 0x5fdf8b871483bdf48a448ae1c96f8269ea9240fffde79e01a8b66e9e760891fe5295ebee5f9cf00b7c5454a1ac7f07f743817ba2d8850a3067c1251bd320cb2ec6fbb3f350c23f154b63e8bb2375ddffa164553720084e76fac6915710063a11238aed = true := by decide +kernel
  have hq_95_1 : Nat.Prime 0x5fdf8b871483bdf48a448ae1c96f8269ea9240fffde79e01a8b66e9e760891fe5295ebee5f9cf00b7c5454a1ac7f07f743817ba2d8850a3067c1251bd320cb2ec6fbb3f350c23f154b63e8bb2375ddffa164553720084e76fac6915710063a11238aed := block_sound 0xeec28c3ca3af08e2811f33495a12a8b1328ec6c24dee258aebe85e540392e45e70df6b75c51970fe1c10d2d18aa1d10ad3408c6cb5903a5f6e6bafe8aafcfcd1ec729d77dd88eeda5f74a3e55398ddacc535a356f bl_95_1 0x5fdf8b871483bdf48a448ae1c96f8269ea9240fffde79e01a8b66e9e760891fe5295ebee5f9cf00b7c5454a1ac7f07f743817ba2d8850a3067c1251bd320cb2ec6fbb3f350c23f154b63e8bb2375ddffa164553720084e76fac6915710063a11238aed hq_95_2 hb_95_1
  have hb_95_0 : verifyBlock 0x5fdf8b871483bdf48a448ae1c96f8269ea9240fffde79e01a8b66e9e760891fe5295ebee5f9cf00b7c5454a1ac7f07f743817ba2d8850a3067c1251bd320cb2ec6fbb3f350c23f154b63e8bb2375ddffa164553720084e76fac6915710063a11238aed bl_95_0 (polyPAcc 95 924 0) = true := by decide +kernel
  have hq_95_0 : Nat.Prime (polyPAcc 95 924 0) := block_sound 0x5fdf8b871483bdf48a448ae1c96f8269ea9240fffde79e01a8b66e9e760891fe5295ebee5f9cf00b7c5454a1ac7f07f743817ba2d8850a3067c1251bd320cb2ec6fbb3f350c23f154b63e8bb2375ddffa164553720084e76fac6915710063a11238aed bl_95_0 (polyPAcc 95 924 0) hq_95_1 hb_95_0
  have hp_95 : Nat.Prime (polyPAcc 95 924 0) := hq_95_0
  have hterm_96 : 205040581311757 ∈ termPrimes := by decide +kernel
  have hq_96_4 : Nat.Prime 205040581311757 := term_ok _ hterm_96
  have hb_96_3 : verifyBlock 0xba7bbb037d0d bl_96_3 0x7c01aa5d9679d8cba01fd3ebf8d4f3de98f72c41 = true := by decide +kernel
  have hq_96_3 : Nat.Prime 0x7c01aa5d9679d8cba01fd3ebf8d4f3de98f72c41 := block_sound 0xba7bbb037d0d bl_96_3 0x7c01aa5d9679d8cba01fd3ebf8d4f3de98f72c41 hq_96_4 hb_96_3
  have hb_96_2 : verifyBlock 0x7c01aa5d9679d8cba01fd3ebf8d4f3de98f72c41 bl_96_2 0x15dc6f1ba4897056112822b8f6f8c0d583db2fbdc09eeef0af2d60c3274c4e27c9fe70e5c0649 = true := by decide +kernel
  have hq_96_2 : Nat.Prime 0x15dc6f1ba4897056112822b8f6f8c0d583db2fbdc09eeef0af2d60c3274c4e27c9fe70e5c0649 := block_sound 0x7c01aa5d9679d8cba01fd3ebf8d4f3de98f72c41 bl_96_2 0x15dc6f1ba4897056112822b8f6f8c0d583db2fbdc09eeef0af2d60c3274c4e27c9fe70e5c0649 hq_96_3 hb_96_2
  have hb_96_1 : verifyBlock 0x15dc6f1ba4897056112822b8f6f8c0d583db2fbdc09eeef0af2d60c3274c4e27c9fe70e5c0649 bl_96_1 0x11a6c7a0763312c0329c3e88c89be72203ee89a4e622137e1a2f4ceb3aba5c613ff1d8ed8865297e18108e26af832951d29d2074ea349d06b7bb = true := by decide +kernel
  have hq_96_1 : Nat.Prime 0x11a6c7a0763312c0329c3e88c89be72203ee89a4e622137e1a2f4ceb3aba5c613ff1d8ed8865297e18108e26af832951d29d2074ea349d06b7bb := block_sound 0x15dc6f1ba4897056112822b8f6f8c0d583db2fbdc09eeef0af2d60c3274c4e27c9fe70e5c0649 bl_96_1 0x11a6c7a0763312c0329c3e88c89be72203ee89a4e622137e1a2f4ceb3aba5c613ff1d8ed8865297e18108e26af832951d29d2074ea349d06b7bb hq_96_2 hb_96_1
  have hb_96_0 : verifyBlock 0x11a6c7a0763312c0329c3e88c89be72203ee89a4e622137e1a2f4ceb3aba5c613ff1d8ed8865297e18108e26af832951d29d2074ea349d06b7bb bl_96_0 (polyPAcc 96 114 0) = true := by decide +kernel
  have hq_96_0 : Nat.Prime (polyPAcc 96 114 0) := block_sound 0x11a6c7a0763312c0329c3e88c89be72203ee89a4e622137e1a2f4ceb3aba5c613ff1d8ed8865297e18108e26af832951d29d2074ea349d06b7bb bl_96_0 (polyPAcc 96 114 0) hq_96_1 hb_96_0
  have hp_96 : Nat.Prime (polyPAcc 96 114 0) := hq_96_0
  have hterm_97 : 4309966120601 ∈ termPrimes := by decide +kernel
  have hq_97_5 : Nat.Prime 4309966120601 := term_ok _ hterm_97
  have hb_97_4 : verifyBlock 0x3eb7dffe699 bl_97_4 0x2aea246d182961d0d21e5 = true := by decide +kernel
  have hq_97_4 : Nat.Prime 0x2aea246d182961d0d21e5 := block_sound 0x3eb7dffe699 bl_97_4 0x2aea246d182961d0d21e5 hq_97_5 hb_97_4
  have hb_97_3 : verifyBlock 0x2aea246d182961d0d21e5 bl_97_3 0x1442ddcb2bfb1afbb630f350e13564f8e27b741ab1eab8de62e618f9c238fd5281 = true := by decide +kernel
  have hq_97_3 : Nat.Prime 0x1442ddcb2bfb1afbb630f350e13564f8e27b741ab1eab8de62e618f9c238fd5281 := block_sound 0x2aea246d182961d0d21e5 bl_97_3 0x1442ddcb2bfb1afbb630f350e13564f8e27b741ab1eab8de62e618f9c238fd5281 hq_97_4 hb_97_3
  have hb_97_2 : verifyBlock 0x1442ddcb2bfb1afbb630f350e13564f8e27b741ab1eab8de62e618f9c238fd5281 bl_97_2 0x11ae809250a39602c479ab446a5bbe8a2cb0d487988075661eca10fea3ee74a7d54cdc25b37bd6d8cffb9ce7200e3999e72b47d7 = true := by decide +kernel
  have hq_97_2 : Nat.Prime 0x11ae809250a39602c479ab446a5bbe8a2cb0d487988075661eca10fea3ee74a7d54cdc25b37bd6d8cffb9ce7200e3999e72b47d7 := block_sound 0x1442ddcb2bfb1afbb630f350e13564f8e27b741ab1eab8de62e618f9c238fd5281 bl_97_2 0x11ae809250a39602c479ab446a5bbe8a2cb0d487988075661eca10fea3ee74a7d54cdc25b37bd6d8cffb9ce7200e3999e72b47d7 hq_97_3 hb_97_2
  have hb_97_1 : verifyBlock 0x11ae809250a39602c479ab446a5bbe8a2cb0d487988075661eca10fea3ee74a7d54cdc25b37bd6d8cffb9ce7200e3999e72b47d7 bl_97_1 0x54a8fab0cec53f14c998138415cb24d14fba7e88af871ae164fcac3b44778858d8d72eb360d8492d8a873c19c7dd6a2913c0253e0130ad9261d3e407be3c38ba4be3daf6f290d8cb = true := by decide +kernel
  have hq_97_1 : Nat.Prime 0x54a8fab0cec53f14c998138415cb24d14fba7e88af871ae164fcac3b44778858d8d72eb360d8492d8a873c19c7dd6a2913c0253e0130ad9261d3e407be3c38ba4be3daf6f290d8cb := block_sound 0x11ae809250a39602c479ab446a5bbe8a2cb0d487988075661eca10fea3ee74a7d54cdc25b37bd6d8cffb9ce7200e3999e72b47d7 bl_97_1 0x54a8fab0cec53f14c998138415cb24d14fba7e88af871ae164fcac3b44778858d8d72eb360d8492d8a873c19c7dd6a2913c0253e0130ad9261d3e407be3c38ba4be3daf6f290d8cb hq_97_2 hb_97_1
  have hb_97_0 : verifyBlock 0x54a8fab0cec53f14c998138415cb24d14fba7e88af871ae164fcac3b44778858d8d72eb360d8492d8a873c19c7dd6a2913c0253e0130ad9261d3e407be3c38ba4be3daf6f290d8cb bl_97_0 (polyPAcc 97 266 0) = true := by decide +kernel
  have hq_97_0 : Nat.Prime (polyPAcc 97 266 0) := block_sound 0x54a8fab0cec53f14c998138415cb24d14fba7e88af871ae164fcac3b44778858d8d72eb360d8492d8a873c19c7dd6a2913c0253e0130ad9261d3e407be3c38ba4be3daf6f290d8cb bl_97_0 (polyPAcc 97 266 0) hq_97_1 hb_97_0
  have hp_97 : Nat.Prime (polyPAcc 97 266 0) := hq_97_0
  have hterm_98 : 9536377302919 ∈ termPrimes := by decide +kernel
  have hq_98_4 : Nat.Prime 9536377302919 := term_ok _ hterm_98
  have hb_98_3 : verifyBlock 0x8ac5c61af87 bl_98_3 0x1217737b1b850d1397989e12e504b1da76532687 = true := by decide +kernel
  have hq_98_3 : Nat.Prime 0x1217737b1b850d1397989e12e504b1da76532687 := block_sound 0x8ac5c61af87 bl_98_3 0x1217737b1b850d1397989e12e504b1da76532687 hq_98_4 hb_98_3
  have hb_98_2 : verifyBlock 0x1217737b1b850d1397989e12e504b1da76532687 bl_98_2 0x78688f300cec4d8e05f9462274397293bbbe7454e65e5a7ecee561c0e7402b3033bb8eff747d6e7c4d5d9f359d90d = true := by decide +kernel
  have hq_98_2 : Nat.Prime 0x78688f300cec4d8e05f9462274397293bbbe7454e65e5a7ecee561c0e7402b3033bb8eff747d6e7c4d5d9f359d90d := block_sound 0x1217737b1b850d1397989e12e504b1da76532687 bl_98_2 0x78688f300cec4d8e05f9462274397293bbbe7454e65e5a7ecee561c0e7402b3033bb8eff747d6e7c4d5d9f359d90d hq_98_3 hb_98_2
  have hb_98_1 : verifyBlock 0x78688f300cec4d8e05f9462274397293bbbe7454e65e5a7ecee561c0e7402b3033bb8eff747d6e7c4d5d9f359d90d bl_98_1 0x466c2757a12a9b5bdd8b38dd5a22fe4d4d0d060b8f5fe1576a9cbae827cd4a82ac041b178f11fbb2630ee7038334fbfb0b3befeae6a1b4f95ab8b299e888ad4705db = true := by decide +kernel
  have hq_98_1 : Nat.Prime 0x466c2757a12a9b5bdd8b38dd5a22fe4d4d0d060b8f5fe1576a9cbae827cd4a82ac041b178f11fbb2630ee7038334fbfb0b3befeae6a1b4f95ab8b299e888ad4705db := block_sound 0x78688f300cec4d8e05f9462274397293bbbe7454e65e5a7ecee561c0e7402b3033bb8eff747d6e7c4d5d9f359d90d bl_98_1 0x466c2757a12a9b5bdd8b38dd5a22fe4d4d0d060b8f5fe1576a9cbae827cd4a82ac041b178f11fbb2630ee7038334fbfb0b3befeae6a1b4f95ab8b299e888ad4705db hq_98_2 hb_98_1
  have hb_98_0 : verifyBlock 0x466c2757a12a9b5bdd8b38dd5a22fe4d4d0d060b8f5fe1576a9cbae827cd4a82ac041b178f11fbb2630ee7038334fbfb0b3befeae6a1b4f95ab8b299e888ad4705db bl_98_0 (polyPAcc 98 156 0) = true := by decide +kernel
  have hq_98_0 : Nat.Prime (polyPAcc 98 156 0) := block_sound 0x466c2757a12a9b5bdd8b38dd5a22fe4d4d0d060b8f5fe1576a9cbae827cd4a82ac041b178f11fbb2630ee7038334fbfb0b3befeae6a1b4f95ab8b299e888ad4705db bl_98_0 (polyPAcc 98 156 0) hq_98_1 hb_98_0
  have hp_98 : Nat.Prime (polyPAcc 98 156 0) := hq_98_0
  have hterm_99 : 36807608259109 ∈ termPrimes := by decide +kernel
  have hq_99_5 : Nat.Prime 36807608259109 := term_ok _ hterm_99
  have hb_99_4 : verifyBlock 0x2179f06a5225 bl_99_4 0xa6bf2659aaa9db2549a7bc36a75dbb85 = true := by decide +kernel
  have hq_99_4 : Nat.Prime 0xa6bf2659aaa9db2549a7bc36a75dbb85 := block_sound 0x2179f06a5225 bl_99_4 0xa6bf2659aaa9db2549a7bc36a75dbb85 hq_99_5 hb_99_4
  have hb_99_3 : verifyBlock 0xa6bf2659aaa9db2549a7bc36a75dbb85 bl_99_3 0x83b203e0d4c6ff382a47598bd4c1c10e10a53aa5f9fe2b7d3b7a455164e8c968dcb22979e8fe5f585a453b7 = true := by decide +kernel
  have hq_99_3 : Nat.Prime 0x83b203e0d4c6ff382a47598bd4c1c10e10a53aa5f9fe2b7d3b7a455164e8c968dcb22979e8fe5f585a453b7 := block_sound 0xa6bf2659aaa9db2549a7bc36a75dbb85 bl_99_3 0x83b203e0d4c6ff382a47598bd4c1c10e10a53aa5f9fe2b7d3b7a455164e8c968dcb22979e8fe5f585a453b7 hq_99_4 hb_99_3
  have hb_99_2 : verifyBlock 0x83b203e0d4c6ff382a47598bd4c1c10e10a53aa5f9fe2b7d3b7a455164e8c968dcb22979e8fe5f585a453b7 bl_99_2 0xa8ff062eef64ac620d4cfe0784bb4ae9d3e37e5c8aa28281cde0e6b6147f20d060830f98e6299a1740b7a8ac078a4ac305a4a6d16bf5ab17b7fa055904d9823ca327f1fa819e8a9b6118f5b = true := by decide +kernel
  have hq_99_2 : Nat.Prime 0xa8ff062eef64ac620d4cfe0784bb4ae9d3e37e5c8aa28281cde0e6b6147f20d060830f98e6299a1740b7a8ac078a4ac305a4a6d16bf5ab17b7fa055904d9823ca327f1fa819e8a9b6118f5b := block_sound 0x83b203e0d4c6ff382a47598bd4c1c10e10a53aa5f9fe2b7d3b7a455164e8c968dcb22979e8fe5f585a453b7 bl_99_2 0xa8ff062eef64ac620d4cfe0784bb4ae9d3e37e5c8aa28281cde0e6b6147f20d060830f98e6299a1740b7a8ac078a4ac305a4a6d16bf5ab17b7fa055904d9823ca327f1fa819e8a9b6118f5b hq_99_3 hb_99_2
  have hb_99_1 : verifyBlock 0xa8ff062eef64ac620d4cfe0784bb4ae9d3e37e5c8aa28281cde0e6b6147f20d060830f98e6299a1740b7a8ac078a4ac305a4a6d16bf5ab17b7fa055904d9823ca327f1fa819e8a9b6118f5b bl_99_1 0xe0ff026a0e8a24a65b7ed33c476ed70a149bbc3891032938aa8fc35d3c3400d1885d6002cafcf63cb4a09c091c5b968798b3ff701e7386a32073e545c7db451df3098b32f11d3680a45f7e5af65e4feb79f6fff9e5d20b3ea6c1 = true := by decide +kernel
  have hq_99_1 : Nat.Prime 0xe0ff026a0e8a24a65b7ed33c476ed70a149bbc3891032938aa8fc35d3c3400d1885d6002cafcf63cb4a09c091c5b968798b3ff701e7386a32073e545c7db451df3098b32f11d3680a45f7e5af65e4feb79f6fff9e5d20b3ea6c1 := block_sound 0xa8ff062eef64ac620d4cfe0784bb4ae9d3e37e5c8aa28281cde0e6b6147f20d060830f98e6299a1740b7a8ac078a4ac305a4a6d16bf5ab17b7fa055904d9823ca327f1fa819e8a9b6118f5b bl_99_1 0xe0ff026a0e8a24a65b7ed33c476ed70a149bbc3891032938aa8fc35d3c3400d1885d6002cafcf63cb4a09c091c5b968798b3ff701e7386a32073e545c7db451df3098b32f11d3680a45f7e5af65e4feb79f6fff9e5d20b3ea6c1 hq_99_2 hb_99_1
  have hb_99_0 : verifyBlock 0xe0ff026a0e8a24a65b7ed33c476ed70a149bbc3891032938aa8fc35d3c3400d1885d6002cafcf63cb4a09c091c5b968798b3ff701e7386a32073e545c7db451df3098b32f11d3680a45f7e5af65e4feb79f6fff9e5d20b3ea6c1 bl_99_0 (polyPAcc 99 410 0) = true := by decide +kernel
  have hq_99_0 : Nat.Prime (polyPAcc 99 410 0) := block_sound 0xe0ff026a0e8a24a65b7ed33c476ed70a149bbc3891032938aa8fc35d3c3400d1885d6002cafcf63cb4a09c091c5b968798b3ff701e7386a32073e545c7db451df3098b32f11d3680a45f7e5af65e4feb79f6fff9e5d20b3ea6c1 bl_99_0 (polyPAcc 99 410 0) hq_99_1 hb_99_0
  have hp_99 : Nat.Prime (polyPAcc 99 410 0) := hq_99_0
  have hterm_100 : 76610866065343 ∈ termPrimes := by decide +kernel
  have hq_100_6 : Nat.Prime 76610866065343 := term_ok _ hterm_100
  have hb_100_5 : verifyBlock 0x45ad5b752fbf bl_100_5 0xae1b8d835c5d15bc267e7580ef734113cba342fa06ae49d = true := by decide +kernel
  have hq_100_5 : Nat.Prime 0xae1b8d835c5d15bc267e7580ef734113cba342fa06ae49d := block_sound 0x45ad5b752fbf bl_100_5 0xae1b8d835c5d15bc267e7580ef734113cba342fa06ae49d hq_100_6 hb_100_5
  have hb_100_4 : verifyBlock 0xae1b8d835c5d15bc267e7580ef734113cba342fa06ae49d bl_100_4 0xdbf0c3fd314586ab88055fc966d711064c7e3f9eff50942b3e218401f6d0a9b1458c487be73d326e50db4d8ea36f2f66ebcff = true := by decide +kernel
  have hq_100_4 : Nat.Prime 0xdbf0c3fd314586ab88055fc966d711064c7e3f9eff50942b3e218401f6d0a9b1458c487be73d326e50db4d8ea36f2f66ebcff := block_sound 0xae1b8d835c5d15bc267e7580ef734113cba342fa06ae49d bl_100_4 0xdbf0c3fd314586ab88055fc966d711064c7e3f9eff50942b3e218401f6d0a9b1458c487be73d326e50db4d8ea36f2f66ebcff hq_100_5 hb_100_4
  have hb_100_3 : verifyBlock 0xdbf0c3fd314586ab88055fc966d711064c7e3f9eff50942b3e218401f6d0a9b1458c487be73d326e50db4d8ea36f2f66ebcff bl_100_3 0x20f262dac6d74d3b1bc80a60aca512ae41dd403b7b5095675636079431c03b293f1f171d483c1f22656b0871444e2b20b50138b5389c524d59ca6410dff69d8d8046f2ade5a709 = true := by decide +kernel
  have hq_100_3 : Nat.Prime 0x20f262dac6d74d3b1bc80a60aca512ae41dd403b7b5095675636079431c03b293f1f171d483c1f22656b0871444e2b20b50138b5389c524d59ca6410dff69d8d8046f2ade5a709 := block_sound 0xdbf0c3fd314586ab88055fc966d711064c7e3f9eff50942b3e218401f6d0a9b1458c487be73d326e50db4d8ea36f2f66ebcff bl_100_3 0x20f262dac6d74d3b1bc80a60aca512ae41dd403b7b5095675636079431c03b293f1f171d483c1f22656b0871444e2b20b50138b5389c524d59ca6410dff69d8d8046f2ade5a709 hq_100_4 hb_100_3
  have hb_100_2 : verifyBlock 0x20f262dac6d74d3b1bc80a60aca512ae41dd403b7b5095675636079431c03b293f1f171d483c1f22656b0871444e2b20b50138b5389c524d59ca6410dff69d8d8046f2ade5a709 bl_100_2 0x303bf68485a515cc481220064712b4caa838a29a772c0da99cc08fabfdb4acc14c7f23b60bf8a74837e72b3e7d992d52f8f95b012aceaf671d3d2fd0567841ba56377ee7ad9e4a5c336e96e215763c6f37d62fb34467c5 = true := by decide +kernel
  have hq_100_2 : Nat.Prime 0x303bf68485a515cc481220064712b4caa838a29a772c0da99cc08fabfdb4acc14c7f23b60bf8a74837e72b3e7d992d52f8f95b012aceaf671d3d2fd0567841ba56377ee7ad9e4a5c336e96e215763c6f37d62fb34467c5 := block_sound 0x20f262dac6d74d3b1bc80a60aca512ae41dd403b7b5095675636079431c03b293f1f171d483c1f22656b0871444e2b20b50138b5389c524d59ca6410dff69d8d8046f2ade5a709 bl_100_2 0x303bf68485a515cc481220064712b4caa838a29a772c0da99cc08fabfdb4acc14c7f23b60bf8a74837e72b3e7d992d52f8f95b012aceaf671d3d2fd0567841ba56377ee7ad9e4a5c336e96e215763c6f37d62fb34467c5 hq_100_3 hb_100_2
  have hb_100_1 : verifyBlock 0x303bf68485a515cc481220064712b4caa838a29a772c0da99cc08fabfdb4acc14c7f23b60bf8a74837e72b3e7d992d52f8f95b012aceaf671d3d2fd0567841ba56377ee7ad9e4a5c336e96e215763c6f37d62fb34467c5 bl_100_1 0x681ceaf89b4033f45894195ecad8f5e21c7dec94d1d9d403fab80fe0a2f2af7cd5b0e74a36b5ccf7fb03e173103e632c4b5909a48577a01e4468e51e631f47597b16d8b09775ccc1aa6ddf66f3dfdbf0cda335c681cc15c7a02cd9cc5b2b72e4bd026add18c9b93f15f7 = true := by decide +kernel
  have hq_100_1 : Nat.Prime 0x681ceaf89b4033f45894195ecad8f5e21c7dec94d1d9d403fab80fe0a2f2af7cd5b0e74a36b5ccf7fb03e173103e632c4b5909a48577a01e4468e51e631f47597b16d8b09775ccc1aa6ddf66f3dfdbf0cda335c681cc15c7a02cd9cc5b2b72e4bd026add18c9b93f15f7 := block_sound 0x303bf68485a515cc481220064712b4caa838a29a772c0da99cc08fabfdb4acc14c7f23b60bf8a74837e72b3e7d992d52f8f95b012aceaf671d3d2fd0567841ba56377ee7ad9e4a5c336e96e215763c6f37d62fb34467c5 bl_100_1 0x681ceaf89b4033f45894195ecad8f5e21c7dec94d1d9d403fab80fe0a2f2af7cd5b0e74a36b5ccf7fb03e173103e632c4b5909a48577a01e4468e51e631f47597b16d8b09775ccc1aa6ddf66f3dfdbf0cda335c681cc15c7a02cd9cc5b2b72e4bd026add18c9b93f15f7 hq_100_2 hb_100_1
  have hb_100_0 : verifyBlock 0x681ceaf89b4033f45894195ecad8f5e21c7dec94d1d9d403fab80fe0a2f2af7cd5b0e74a36b5ccf7fb03e173103e632c4b5909a48577a01e4468e51e631f47597b16d8b09775ccc1aa6ddf66f3dfdbf0cda335c681cc15c7a02cd9cc5b2b72e4bd026add18c9b93f15f7 bl_100_0 (polyPAcc 100 1330 0) = true := by decide +kernel
  have hq_100_0 : Nat.Prime (polyPAcc 100 1330 0) := block_sound 0x681ceaf89b4033f45894195ecad8f5e21c7dec94d1d9d403fab80fe0a2f2af7cd5b0e74a36b5ccf7fb03e173103e632c4b5909a48577a01e4468e51e631f47597b16d8b09775ccc1aa6ddf66f3dfdbf0cda335c681cc15c7a02cd9cc5b2b72e4bd026add18c9b93f15f7 bl_100_0 (polyPAcc 100 1330 0) hq_100_1 hb_100_0
  have hp_100 : Nat.Prime (polyPAcc 100 1330 0) := hq_100_0
  intro n hlo hhi
  let rp : RangeProof (fun k => ∃ s : ℕ, k < s ∧ s < 12 * k ^ 2 ∧ (OeisA217785.polyP k s).Prime) 7 101 :=
    RangeProof.cons (witness_of (n := 7) (s := 12) (by decide) (by decide) hp_7) <|
    RangeProof.cons (witness_of (n := 8) (s := 26) (by decide) (by decide) hp_8) <|
    RangeProof.cons (witness_of (n := 9) (s := 23) (by decide) (by decide) hp_9) <|
    RangeProof.cons (witness_of (n := 10) (s := 30) (by decide) (by decide) hp_10) <|
    RangeProof.cons (witness_of (n := 11) (s := 24) (by decide) (by decide) hp_11) <|
    RangeProof.cons (witness_of (n := 12) (s := 138) (by decide) (by decide) hp_12) <|
    RangeProof.cons (witness_of (n := 13) (s := 33) (by decide) (by decide) hp_13) <|
    RangeProof.cons (witness_of (n := 14) (s := 80) (by decide) (by decide) hp_14) <|
    RangeProof.cons (witness_of (n := 15) (s := 32) (by decide) (by decide) hp_15) <|
    RangeProof.cons (witness_of (n := 16) (s := 54) (by decide) (by decide) hp_16) <|
    RangeProof.cons (witness_of (n := 17) (s := 192) (by decide) (by decide) hp_17) <|
    RangeProof.cons (witness_of (n := 18) (s := 48) (by decide) (by decide) hp_18) <|
    RangeProof.cons (witness_of (n := 19) (s := 40) (by decide) (by decide) hp_19) <|
    RangeProof.cons (witness_of (n := 20) (s := 4500) (by decide) (by decide) hp_20) <|
    RangeProof.cons (witness_of (n := 21) (s := 48) (by decide) (by decide) hp_21) <|
    RangeProof.cons (witness_of (n := 22) (s := 50) (by decide) (by decide) hp_22) <|
    RangeProof.cons (witness_of (n := 23) (s := 192) (by decide) (by decide) hp_23) <|
    RangeProof.cons (witness_of (n := 24) (s := 30) (by decide) (by decide) hp_24) <|
    RangeProof.cons (witness_of (n := 25) (s := 88) (by decide) (by decide) hp_25) <|
    RangeProof.cons (witness_of (n := 26) (s := 32) (by decide) (by decide) hp_26) <|
    RangeProof.cons (witness_of (n := 27) (s := 114) (by decide) (by decide) hp_27) <|
    RangeProof.cons (witness_of (n := 28) (s := 178) (by decide) (by decide) hp_28) <|
    RangeProof.cons (witness_of (n := 29) (s := 48) (by decide) (by decide) hp_29) <|
    RangeProof.cons (witness_of (n := 30) (s := 45) (by decide) (by decide) hp_30) <|
    RangeProof.cons (witness_of (n := 31) (s := 42) (by decide) (by decide) hp_31) <|
    RangeProof.cons (witness_of (n := 32) (s := 356) (by decide) (by decide) hp_32) <|
    RangeProof.cons (witness_of (n := 33) (s := 41) (by decide) (by decide) hp_33) <|
    RangeProof.cons (witness_of (n := 34) (s := 53) (by decide) (by decide) hp_34) <|
    RangeProof.cons (witness_of (n := 35) (s := 138) (by decide) (by decide) hp_35) <|
    RangeProof.cons (witness_of (n := 36) (s := 174) (by decide) (by decide) hp_36) <|
    RangeProof.cons (witness_of (n := 37) (s := 66) (by decide) (by decide) hp_37) <|
    RangeProof.cons (witness_of (n := 38) (s := 44) (by decide) (by decide) hp_38) <|
    RangeProof.cons (witness_of (n := 39) (s := 990) (by decide) (by decide) hp_39) <|
    RangeProof.cons (witness_of (n := 40) (s := 120) (by decide) (by decide) hp_40) <|
    RangeProof.cons (witness_of (n := 41) (s := 819) (by decide) (by decide) hp_41) <|
    RangeProof.cons (witness_of (n := 42) (s := 2898) (by decide) (by decide) hp_42) <|
    RangeProof.cons (witness_of (n := 43) (s := 112) (by decide) (by decide) hp_43) <|
    RangeProof.cons (witness_of (n := 44) (s := 1052) (by decide) (by decide) hp_44) <|
    RangeProof.cons (witness_of (n := 45) (s := 122) (by decide) (by decide) hp_45) <|
    RangeProof.cons (witness_of (n := 46) (s := 164) (by decide) (by decide) hp_46) <|
    RangeProof.cons (witness_of (n := 47) (s := 132) (by decide) (by decide) hp_47) <|
    RangeProof.cons (witness_of (n := 48) (s := 108) (by decide) (by decide) hp_48) <|
    RangeProof.cons (witness_of (n := 49) (s := 77) (by decide) (by decide) hp_49) <|
    RangeProof.cons (witness_of (n := 50) (s := 540) (by decide) (by decide) hp_50) <|
    RangeProof.cons (witness_of (n := 51) (s := 198) (by decide) (by decide) hp_51) <|
    RangeProof.cons (witness_of (n := 52) (s := 106) (by decide) (by decide) hp_52) <|
    RangeProof.cons (witness_of (n := 53) (s := 135) (by decide) (by decide) hp_53) <|
    RangeProof.cons (witness_of (n := 54) (s := 237) (by decide) (by decide) hp_54) <|
    RangeProof.cons (witness_of (n := 55) (s := 98) (by decide) (by decide) hp_55) <|
    RangeProof.cons (witness_of (n := 56) (s := 234) (by decide) (by decide) hp_56) <|
    RangeProof.cons (witness_of (n := 57) (s := 162) (by decide) (by decide) hp_57) <|
    RangeProof.cons (witness_of (n := 58) (s := 83) (by decide) (by decide) hp_58) <|
    RangeProof.cons (witness_of (n := 59) (s := 720) (by decide) (by decide) hp_59) <|
    RangeProof.cons (witness_of (n := 60) (s := 3870) (by decide) (by decide) hp_60) <|
    RangeProof.cons (witness_of (n := 61) (s := 135) (by decide) (by decide) hp_61) <|
    RangeProof.cons (witness_of (n := 62) (s := 188) (by decide) (by decide) hp_62) <|
    RangeProof.cons (witness_of (n := 63) (s := 1014) (by decide) (by decide) hp_63) <|
    RangeProof.cons (witness_of (n := 64) (s := 94) (by decide) (by decide) hp_64) <|
    RangeProof.cons (witness_of (n := 65) (s := 489) (by decide) (by decide) hp_65) <|
    RangeProof.cons (witness_of (n := 66) (s := 180) (by decide) (by decide) hp_66) <|
    RangeProof.cons (witness_of (n := 67) (s := 110) (by decide) (by decide) hp_67) <|
    RangeProof.cons (witness_of (n := 68) (s := 204) (by decide) (by decide) hp_68) <|
    RangeProof.cons (witness_of (n := 69) (s := 180) (by decide) (by decide) hp_69) <|
    RangeProof.cons (witness_of (n := 70) (s := 107) (by decide) (by decide) hp_70) <|
    RangeProof.cons (witness_of (n := 71) (s := 468) (by decide) (by decide) hp_71) <|
    RangeProof.cons (witness_of (n := 72) (s := 1542) (by decide) (by decide) hp_72) <|
    RangeProof.cons (witness_of (n := 73) (s := 508) (by decide) (by decide) hp_73) <|
    RangeProof.cons (witness_of (n := 74) (s := 218) (by decide) (by decide) hp_74) <|
    RangeProof.cons (witness_of (n := 75) (s := 608) (by decide) (by decide) hp_75) <|
    RangeProof.cons (witness_of (n := 76) (s := 88) (by decide) (by decide) hp_76) <|
    RangeProof.cons (witness_of (n := 77) (s := 102) (by decide) (by decide) hp_77) <|
    RangeProof.cons (witness_of (n := 78) (s := 228) (by decide) (by decide) hp_78) <|
    RangeProof.cons (witness_of (n := 79) (s := 140) (by decide) (by decide) hp_79) <|
    RangeProof.cons (witness_of (n := 80) (s := 4670) (by decide) (by decide) hp_80) <|
    RangeProof.cons (witness_of (n := 81) (s := 93) (by decide) (by decide) hp_81) <|
    RangeProof.cons (witness_of (n := 82) (s := 361) (by decide) (by decide) hp_82) <|
    RangeProof.cons (witness_of (n := 83) (s := 1848) (by decide) (by decide) hp_83) <|
    RangeProof.cons (witness_of (n := 84) (s := 462) (by decide) (by decide) hp_84) <|
    RangeProof.cons (witness_of (n := 85) (s := 99) (by decide) (by decide) hp_85) <|
    RangeProof.cons (witness_of (n := 86) (s := 125) (by decide) (by decide) hp_86) <|
    RangeProof.cons (witness_of (n := 87) (s := 390) (by decide) (by decide) hp_87) <|
    RangeProof.cons (witness_of (n := 88) (s := 92) (by decide) (by decide) hp_88) <|
    RangeProof.cons (witness_of (n := 89) (s := 237) (by decide) (by decide) hp_89) <|
    RangeProof.cons (witness_of (n := 90) (s := 933) (by decide) (by decide) hp_90) <|
    RangeProof.cons (witness_of (n := 91) (s := 172) (by decide) (by decide) hp_91) <|
    RangeProof.cons (witness_of (n := 92) (s := 606) (by decide) (by decide) hp_92) <|
    RangeProof.cons (witness_of (n := 93) (s := 303) (by decide) (by decide) hp_93) <|
    RangeProof.cons (witness_of (n := 94) (s := 208) (by decide) (by decide) hp_94) <|
    RangeProof.cons (witness_of (n := 95) (s := 924) (by decide) (by decide) hp_95) <|
    RangeProof.cons (witness_of (n := 96) (s := 114) (by decide) (by decide) hp_96) <|
    RangeProof.cons (witness_of (n := 97) (s := 266) (by decide) (by decide) hp_97) <|
    RangeProof.cons (witness_of (n := 98) (s := 156) (by decide) (by decide) hp_98) <|
    RangeProof.cons (witness_of (n := 99) (s := 410) (by decide) (by decide) hp_99) <|
    RangeProof.cons (witness_of (n := 100) (s := 1330) (by decide) (by decide) hp_100) <|
    RangeProof.nil 101
  exact rp.get n hlo (by omega)

end OMA.P_OeisA217785_conjecture_2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA217785_conjecture_2_R2_H1_R1.H1 :=
  OMA.P_OeisA217785_conjecture_2_R2_H1_R1_H1.solved_range
