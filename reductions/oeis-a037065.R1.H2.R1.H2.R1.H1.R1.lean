import OMAReductions.R_oeis_a037065_R1_H2_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A037065 and https://oeis.org/A037065/b037065.txt
-- Finite digit replacements. For each n use one explicit lower prime, so
-- the larger prime in the premise is unnecessary. We do not require
-- a proof of leastness. The chosen values agree with the OEIS table
-- for 1 through 200. Values through 300 were found by a local search.
-- Read each decimal entry from the right as d, e, three digits for j,
-- then n. For instance 100201 means n=1, j=2, e=0, d=1, yielding 61.
-- H1 through H4 are primality tests for the four remaining lists.
-- Every digit condition, every index and the early prime certificates
-- are checked here. The public lists contain no private definitions.

namespace OMA.R_oeis_a037065_R1_H2_R1_H2_R1_H1_R1


private def correct (x : ℕ) : Bool :=
  decide ((x%10=1 ∨ x%10=3 ∨ x%10=7 ∨ x%10=9) ∧
    x/10%10 < 6 ∧ (x%10+x/10%10)%3 ≠ 0 ∧
    1 ≤ x/100%1000 ∧ x/100%1000 ≤ x/100000 + 1)

private def lower (n : ℕ) : Prop :=
  ∃ d e j : ℕ, (d=1 ∨ d=3 ∨ d=7 ∨ d=9) ∧ e < 6 ∧ (d+e)%3 ≠ 0 ∧
    1 ≤ j ∧ j ≤ n+1 ∧ Nat.Prime ((10^(n+1)/9)*60 + d - (6-e)*10^j)

private theorem decode (n lo len : ℕ) (xs : List ℕ)
    (indices : xs.map (fun x => x/100000) = (List.range len).map (fun i => lo+i))
    (valid : xs.all correct = true)
    (primes : ∀ x ∈ xs,
      Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)))
    (hn : lo ≤ n ∧ n < lo+len) : lower n := by
  have hm : n ∈ xs.map (fun x => x/100000) := by
    rw [indices]
    exact List.mem_map.mpr ⟨n-lo,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  have hc := List.all_eq_true.mp valid x hx
  unfold correct at hc
  obtain ⟨hd,he,hs,hj,hj'⟩ := of_decide_eq_true hc
  exact ⟨x%10,x/10%10,x/100%1000,hd,he,hs,hj,hj',primes x hx⟩

private theorem no_small (u p : ℕ) (hu : u.Prime) (hp : p.Prime) (hs : p^2 ≤ u) : ¬ p ∣ u := by
  intro hd
  rcases (Nat.dvd_prime hu).mp hd with h | h
  · exact hp.ne_one h
  · subst u
    nlinarith [hp.two_le]

-- The numerical hints come from PARI/GP. The Lean kernel checks all of them.
-- Verifier reused from our PR #389634 with the original credits below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/mo-239499.R2.H1.R1.H2.R2.H4.R1.H3.lean (via LTS Wiki)
-- Projective ECPP verifier by @sashaMSU, with minor style changes and the outer namespace renamed.
-- It adapts proofs/oeis-a113890.R1.H1.R1.H4.R1.H3.lean. The point-count
-- lemmas derive from HexECPP and HexECPPTheory (Copyright (c) 2026 Lean
-- FRO, LLC. Apache 2.0). The new hexadecimal numerical hints are checked below.
namespace Certificates
namespace ECPP

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
private def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
scoped instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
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
noncomputable scoped instance pointFintype {F : Type*} [CommRing F] [Fintype F]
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

open WeierstrassCurve Certificates.ECPP

/-- Jacobian doubling on `y^2 = x^3 + a x + b` modulo `n`; no division. -/
private def jdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := Y*Y % n
  let S := X*(4*YY) % n
  let ZZ := Z*Z % n
  let M := (3*(X*X % n) + a*(ZZ*ZZ % n)) % n
  let X3 := (M*M + 2*(n - S)) % n
  (X3, (M*(S + n - X3) + 8*(n - YY*YY % n)) % n, Y*(2*Z) % n)

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
private def jadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := Z*Z % n
  let H := x*ZZ % n + (n - X)
  let r := (y*Z % n)*ZZ % n + (n - Y)
  let HH := H*H % n
  let HHH := H*HH % n
  let V := X*HH % n
  let X3 := (r*r + (n - HHH) + 2*(n - V)) % n
  (X3, (r*(V + n - X3) + (n - Y*HHH % n)) % n, Z*H % n)

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
private def jstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := jdbl n a s.1 s.2.1 s.2.2
  cond (q.testBit k) (jadd n x y d.1 d.2.1 d.2.2) d

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
private def lad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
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
private def Inv (p n a b : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point) : Prop :=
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
private def jcheck (n a x y q : ℕ) : Bool :=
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

end JacECPP


-- Terminal Lucas checker adapted from my proof in PR #388025.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388025
/-- Evaluate a power modulo n in base 64. The explicit fuel bound
is checked along with each use, so running out cannot prove a false fact. -/
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | t+1, k =>
    if k = 0 then 1 % n else
    ((mpow n a t (k/64))^64 * a^(k%64)) % n

private theorem mpow_eq (n a t k : ℕ) (hk : k < 64^t) :
    mpow n a t k = a^k % n := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, mpow]
  | succ t ih =>
    rw [mpow]
    split
    · rename_i he
      simp [he]
    · rw [pow_succ] at hk
      rw [ih (k/64) (by omega), Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [← pow_mul, ← pow_add, show k/64 * 64 + k%64 = k by omega]

private theorem pow_test {n a k b : ℕ} (hk : k < 64^22) :
    (a : ZMod n)^k = (b : ZMod n) ↔ mpow n a 22 k = b % n := by
  rw [mpow_eq n a 22 k hk, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow]

/-- Above 128, a single gcd with 128! suffices up to 129² - 1. -/
private def small (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime else decide (p < 129 ^ 2 ∧ Nat.gcd p (Nat.factorial 128) = 1)

private theorem small_prime {p : ℕ} (h : small p = true) : p.Prime := by
  unfold small at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hp
    obtain ⟨hlt, hg⟩ := of_decide_eq_true h
    by_contra hn
    have hu : p.minFac ≤ 128 := by
      by_contra! hx
      exact (not_le.mpr hlt) ((Nat.pow_le_pow_left hx 2).trans
        (Nat.minFac_sq_le_self (by omega) hn))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hu)
    rw [hg] at hd
    exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.dvd_one.mp hd)

/-- Factors are triples (prime, multiplicity, certificate). Read up to sixteen
from the low bits: 7 bits for the prime width, the prime itself, 6 for
the exponent, then (only for primes >= 16384) 12 for the certificate
width followed by the certificate. Malformed data cannot compromise the
test: only the decoded product and the Lucas conditions matter. -/
private def unpack : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | r+1, z =>
    if z = 0 then [] else
    let u := 2^(z%128)
    let q := z / 128 % u
    let v := z / 128 / u
    let e := v % 64
    let w := v / 64
    if q < 16384 then (q,e,0) :: unpack r w else
    let b := 2^(w%4096)
    (q,e,w / 4096 % b) :: unpack r (w / 4096 / b)

private def value (r : ℕ × ℕ × ℕ) := r.1 ^ r.2.1

private theorem cover {q : ℕ} (hq : q.Prime) {L : List (ℕ × ℕ × ℕ)}
    (hp : ∀ r ∈ L, Nat.Prime r.1) (hd : q ∣ (L.map value).prod) :
    ∃ r ∈ L, r.1 = q := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hd
    exact (hq.not_dvd_one hd).elim
  | cons r L ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · have hq' : q ∣ r.1 := hq.dvd_of_dvd_pow (show q ∣ r.1 ^ r.2.1 from h)
      exact ⟨r, List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hq
        (hp r List.mem_cons_self)).mp hq').symm⟩
    · obtain ⟨s, hs, he⟩ := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs)) h
      exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

/-- The low 7 bits of a non-leaf certificate give the Lucas base. -/
private def valid : ℕ → ℕ → ℕ → Bool
  | 0, n, _ => small n
  | t+1, n, z =>
    if z = 0 then small n else
    let a := z % 128
    let L := unpack 16 (z/128)
    decide (n < 64^22 ∧ (L.map value).prod = n-1 ∧ mpow n a 22 (n-1) = 1 % n ∧
      ∀ r ∈ L, valid t r.1 r.2.2 = true ∧ mpow n a 22 ((n-1)/r.1) ≠ 1 % n)

private theorem valid_prime (t n z : ℕ) (ok : valid t n z) : n.Prime := by
  induction t generalizing n z with
  | zero => exact small_prime ok
  | succ t ih =>
    rw [valid] at ok
    split at ok
    · exact small_prime ok
    dsimp only at ok
    obtain ⟨hn, he, hb, hs⟩ := of_decide_eq_true ok
    apply lucas_primality n ((z%128 : ℕ) : ZMod n)
    · simpa only [Nat.cast_one] using
        (pow_test (n:=n) (a:=z%128) (k:=n-1) (b:=1) (by omega)).mpr hb
    · intro q hq hd
      rw [← he] at hd
      obtain ⟨r, hr, rfl⟩ := cover hq (fun r hr => ih _ _ (hs r hr).1) hd
      have hlt : (n-1)/r.1 < 64^22 :=
        (Nat.div_le_self _ _).trans_lt (by omega)
      simpa only [Nat.cast_one] using mt
        (pow_test (n:=n) (a:=z%128) (b:=1) hlt).mp (hs r hr).2


/-- Each row contains a curve coefficient, two coordinates and the next prime. -/
private def chain (t z : ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | n, [] => valid t n z
  | n, (a,x,y,q) :: rest => JacECPP.jcheck n a x y q && chain t z q rest

private theorem checked (t z : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) {n : ℕ}
    (h : chain t z n l = true) : Nat.Prime n := by
  induction l generalizing n with
  | nil => exact valid_prime t n z h
  | cons u l ih =>
    rcases u with ⟨a,x,y,q⟩
    rw [chain, Bool.and_eq_true] at h
    exact JacECPP.jsound n a x y q (ih h.2) h.1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a0 : ∀ x ∈ ([100201,200301,300401,400517,500607,600719,700807,800907,901001,1001107,1101211,1201331,1301417,1401537,1501611,1601611,1701801,1801931,1902007] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 0 0 [] (by decide +kernel)
  · exact checked 0 0 [] (by decide +kernel)
  · exact checked 0 0 [] (by decide +kernel)
  · exact checked 1 0xfcc4834e2018102 [] (by decide +kernel)
  · exact checked 1 0x194303a101b080f0616081811d [] (by decide +kernel)
  · exact checked 2 0x683140d060e0848107047065ad1241e0828102 [] (by decide +kernel)
  · exact checked 1 0x312201ca1c1921c1b080e0818103 [] (by decide +kernel)
  · exact checked 2 0xd3880650c1e0818102048068bb1930650c1e0818103 [] (by decide +kernel)
  · exact checked 2 0xd3880650c1e0818102048068bb1930650c0d061e0828102 [] (by decide +kernel)
  · exact checked 2 0x18e450348606c20302160980fd4d727a43036101c109021c0880d4911e0e0818103 [] (by decide +kernel)
  · exact checked 2 0x7e6241a7100c08101e034585920bf8707e141a0c28102 [] (by decide +kernel)
  · exact checked 2 0x1dbe2c1ef100e081810504d0667d272de21c1861c5810303907b261240d060e0828102 [] (by decide +kernel)
  · exact checked 4 0x73c8b0f041c08581c035d864983d3120f428502041440c83aa923d460f060c08388203f99a9ffaba606662418102 [] (by decide +kernel)
  · exact checked 4 0xcc29502060460cc011e0f060c083838830a03c9ee3140f060d060e0818106057065e37241c08189a833af703a72538316201d080e0818102 [] (by decide +kernel)
  · exact checked 2 0x33911a0fc283020e07a0cbd1f260ca3160dc6281b85066141e0c1a0c2810d [] (by decide +kernel)
  · exact checked 4 0x3a8607831b042c08982183081ec2601e3e2c1e0c1a0c2c10302061a20c8525d51c05ac06f0c0e081810314e067d55d6606f07da036101a0c28103 [] (by decide +kernel)
  · exact checked 3 0x6c205822e04280c41c600490385120c428502061340cfeb11d550e168b06614188507040c08102e03f9cab2a0d060e0828102 [] (by decide +kernel)
  · exact checked 4 0x1a21180d8406041c0ec1ded7200c42834183020e1380c9fd6398dc2854189821204341081b5ef1280f060d06240818b903cc19ebf0c1ca2d0197100d060e0828102 [] (by decide +kernel)
  · exact checked 2 0xf488068307041c08682283b4e47831c18e077546030f120e50e0d2181b080e0818102 [] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a1 : ∀ x ∈ ([2002101,2102201,2202307,2302441,2402559,2502401,2602217,2702801,2802959,2903023,3003007,3103217,3203223,3303459,3402947,3503611,3603519,3703759,3803929] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 3 0x3e86301e0c2810203a0756aa441a0c1c10302061320e427ee5b9850a04080901d65a3c1d080f060e0818103 [(0,0x11420f67d6febf3fee,0x1e793f902eb2d8e659,0x2cb71e824237)] (by decide +kernel)
  · exact checked 2 0x75e6341fe8907040c08102803417eeb33f430370a0e8406041c11c18e7f200d06160818103 [(0,0x1622cb77feb055e6d79,0x10c31312298523b1951,0x3ee9be445463)] (by decide +kernel)
  · exact checked 3 0x39438370a0d060e08181020560620764418850b041408105b834566869a07bc31c0d060e0818102 [(0,0x77d46f4df34c3bf95be,0xdf9b7d4b397f32157b6,0x11cdc58d9d13)] (by decide +kernel)
  · exact checked 5 0x3d8606c2034185820604081501e42b200e08281020a206ac814a03820604183d0180583e5c1a3a8d0604145501a418d2c57480d0f8c0722241e0c38103 [(0x21a860dac98b95e6b1dcd,0xfd067b5d7b999d4490fe,0x1d48a6f67a0472c1ba2bb,0x23916e0837ffd179)] (by decide +kernel)
  · exact checked 4 0x1e3c505820a04080dc1801d200c4285a101c10302061500c365417e781885078306040845c1faa08b8c9a5061a241b08160828102 [(0x2edfa227c6b1eef8aaaaac,0xb4a7016c668b868cf2bbf,0x6629d3694af18936b6d9e,0x32ec098a774c15)] (by decide +kernel)
  · exact checked 2 0x37a8a06c203c1834185820a04081a01a0187531ec3181e0818102039071d23240d060e0828107 [(0,0x5ef8e0dee6b2d891547855,0x139c55c5078f4ebbc9aacb,0xbe65e612489a9f78d),
    (0,0x7085d05e50f946f14,0x5a0a039e8b2d03d16,0x74d679c7dbc5)] (by decide +kernel)
  · exact checked 2 0x18128d16040c0ac18128496fc403a860a04080e419e2d21e21c1f8507040c08102303486c78370a0e0818106 [(0x158a7efda80a10f08c564708,0x7bb20165c559fa3964a2c12,0x1158fc6db239439311866b61,0x158a7efda8099a8d101db3f),
    (0,0xcc691d4f8a40ae75638844,0x155933b813d45dba14f606f,0x37304cfd3988b7)] (by decide +kernel)
  · exact checked 2 0x1cc1c703786068307040c08382f03190c8f320c12281d080e0818103 [(0,0x10fb5e6ef1de44a2805aa8db,0xefc6aa27bc1e4094f5dcae8,0x17bc83d105243754d7f),
    (0,0x9242a59ffd1d410ba7,0x16d24a1e8cd913e78a1,0xae46579423)] (by decide +kernel)
  · exact checked 5 0x6cc40330a0e0828102047067db480361018107097076cd7ca03bf4583020a1e40dfbe7ee3a007a142c10502042c40e19d375df1aab5dc583820e04140e018329200e0828102 [(1,0x6e8532a0b909a04002fc5fa59,0x42b03c7bbfb69a50fb9f65c51,0x7ed0583ffa907b5a5c4cd),
    (0,0x50c4feba3a71c4e8e33d8,0x1228a1070b1a6f7b9f749,0x12c128111a4236fd)] (by decide +kernel)
  · exact checked 2 0x7887066141d080c08282403b41e401b03c703fc38361038103 [(0x21a876e9bcfbeb2c96dd0aaaa7,0x10e170a879c6d165c2fa5f6dc,0xf12ce14ed1b071f9684da2788,0x103677126d72f845e93),
    (0x103677126d7268b7e93,0x50bcdc01d0e475c7a6,0x5f115088494daf1ab,0x6665d176ea9)] (by decide +kernel)
  · exact checked 5 0x6c87078316040c0d419bc23c1c21c1810208707b04832c0ff0e0c08107003d473cfd9e062440502042840fd58fd1d4d4e0e083810e [(0,0x1bcb2c47d23582156c67a69aec5,0x28bde9c18d013285dfbd3f2a54e,0x47969b3c209444ce59),
    (0,0x2b4e4e5026f34a97a5,0xc0479e693233ca19d,0xbc057babf39)] (by decide +kernel)
  · exact checked 2 0xb42036101e0c1a0c1c10302160c60df4f7260fe2281bf100d06160818102 [(0x837a10b6ceddecae481a1b1caab,0x7325a114cc6ebd8fe35394cc718,0x2aa8b5bf91b1fc1484da164124a,0x1e267edf582d9de159),
    (0,0x1908475bddd0d5a963,0x88b01753e284e3583,0x6288c158f0b)] (by decide +kernel)
  · exact checked 2 0xc2e8c07a141b8507040c08102e83057bb663f0a0e8406c205820a040815019bd949037b120e0818103 [(0x134f87413ffbcb8fff41ad94aaaa7,0x809a9a9813b1c5e0f80d29cdef0d,0x6935c32a8af3300ebab4aa413891,0x8f7c94deb77cc6b3bfb9389f),
    (0,0x624be9e049c6f3be97f53b05,0xa77d7634b818859eede1f1c,0xdf52b351f819bcfb5),
    (0,0x13234e9759f4a9aac,0x1dfe121255554851d,0xb0c0d4f5dcaef)] (by decide +kernel)
  · exact checked 2 0x65f91c0e444838206040c1441b2711b99f478c06818b060408108191ed5b300d061e081810f [(0x8c6424aab05617a56bc487c285304,0x5221b479c6aae5dc40187002a861a,0x4450a6f85499d2d44628915387290,0x1761a08e840f6402e6e1),
    (0,0x15e92d9e3ac5343375b,0x137d2621bff13ea510e3,0xd68f17bc792cb7)] (by decide +kernel)
  · exact checked 3 0x690c0fc28370a0e083810505706ad264a033c31a0d840e040c3141917241ef929c2b080d060e081810b [(0x806531cc49e55c474e3a74a08aaaab,0x3a85d989a3ddd6298078617461c959,0x103f07ea7ceadb4bb09681e8e5b7b0,0x5a2c1f42903bf325410f767),
    (0,0x59047f704316cc2a5defb38,0x330e502ac779680845b3d6b,0x407311179841f)] (by decide +kernel)
  · exact checked 3 0x3b64583604583c1834183820604081c01f7554819df78806c203c185020408e0c7e34883c1834185020414e0cea08e9807a142a0c28102 [(0x140fd02ce4f0bced57e091aaaaaaaa4,0xd8738d171b8ceb613f36cbecc09eb6,0x139ec6fe013cb733dc9d91c77a4c633,0xd722cf4d7d2bf98d)] (by decide +kernel)
  · exact checked 2 0xe9448348606830b041408302c837b4529606fc403d0a0dc283a101b0816081810c [(0,0x3035588acbcaace58909ede7ba750745,0x241e1712bf47ea1bb186a80690214e8c,0x2a947c6c4f43a78f830a0521),
    (0,0x11bd97a2e73b679d9b38dd28,0x47ae8e285af9b3465901f76,0x39ea15dc860df)] (by decide +kernel)
  · exact checked 2 0x6f0c0fc2856107810304706b0a902671518e0e040c0b018a8c91060e31c160828102 [(0x31463a3,0x3dfad2bea2397f6657f87e2cb326f077,0x1ffee357ded87e319e4e25248c5c5794,0x2b010664a6f936e1852fa186ce1),
    (0x7d40e0c06e0337aff5c464845e,0xfd64b32f9d70d82a4dd65bb0b6,0xc53dbb3b5f3c70ff021e3b8da,0xf34896e925582f9089),
    (0xa8fce23da20858af39,0x38eb1aeca6a04b09d7,0xb5b7cca382ba4471e,0x6bba84b16a6f00d)] (by decide +kernel)
  · exact checked 3 0x1f7c5030c38341838206041816c1f3273950669140f063c0818630300642a9c81520d95160e083810b [(0x4420f0b6e0c7bcdfc23386630cc39f987,0x4a46fd4636cfa364cff0b3ce9088f2a09,0x42e257bc4b44a77e6e4ae89fc47e04b4e,0x57acaf8e81dad5740d29429),
    (0,0x1abb3342d51405c8834bdc,0x4faec1be0af72326ee887fa,0x862c6b2c96a1f9)] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a2 : ∀ x ∈ ([3903901,4004107,4104043,4204301,4304347,4404541,4504647,4604631,4704141,4804941,4904947,5005137,5105211,5205117,5305417,5405517,5505343,5605553,5705511] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 2 0xe8407830b042c085820839984783d98a0750c0d060e0848107 [(0,0x50fe320e4281e042165457ff890ca209b5,0x2e6a9f36f4fed761846d230b4d0406f4f,0x8eddc0dca71941c3bbd9eed),
    (0,0x81890aacf7fcc486128f2ff,0x4be950742976f22c5d83f44,0x102f63f354ab2a5e0f),
    (0,0x2b266db9668a1beb3,0xd5d301bd52f2bf72f,0x4981bf7411)] (by decide +kernel)
  · exact checked 2 0xcbe281c7100dc283021609e0d4c8ff2fe9c8d0b041408101d03070149830c383a101b080e0818102 [(0,0x48ed1b514df1534c675b66d5fc1f9cc254,0xb2d2476f1752c5ae57cb1679295194d9f7,0x255f7df45c533045c851d1c36377),
    (0,0xc81f29463089afb1ce884f6a4eb,0x1320a8bdbf6f2c82e09d127f6ba1,0x1319f6f89818b3b)] (by decide +kernel)
  · exact checked 5 0xd66281a4303020a0760eeab9007420302161160d9eb5ca83020e19e0d9eb5e582c10702262460e528c9c9ccf78c07041408101c83dcd4783f0a0e0818102 [(0,0x6a1074fe2dd75894e4929ed6921509173ff,0x1290101c73dd4678137517f4d4e9d35497fe,0x2df86736eb8290f2e4ac7b12815f0e7),
    (0x2df86736eb8290f2e4ac7b05df5f0e7,0x18d3ecd7f88330a70133ad907f4b9fe,0x1e91f67c58a7fcc2d909b4459d9bfa2,0x3bf7650c9d334951c12b73fd12c9),
    (0x3977890a78aa71c265f9190d0645,0x8df29d78397fcf84aa2dbe193dc,0x2a08e9a4640a21d9ebc5adf57930,0x4bff3ba0761d839c1c07fe1609),
    (0,0x2eb9603b571f24e3b7098da8c7,0x3ca349c0b04d013f1ef9ab207c,0x86be948c99d73bd3b),
    (0,0x1a017283ad2dfad94,0x53a27efaa96177118,0x44731805b8af3)] (by decide +kernel)
  · exact checked 2 0x678706b0c0ca181d080e081810306b06565f7cc03ebb1a0d2dc683286062141d08160818103 [(0,0x3cd301cd2c7fd0cb7b071584b943d9f624bc,0x391b3a5250b1f838b2ad95168884a585e7d5,0x4cd29086855e187966725d1f70fb),
    (0,0x130428f6aae7164bdc9cf84108b4,0x139188ee8c1559d22fc335d323b8,0x3436dc599d5fa7f37)] (by decide +kernel)
  · exact checked 3 0x1bf8906b0c0c08101d030156401ce1c1985078306830a04082fc1867a388551033b98e06b3140e0848105 [(0x1cff5e88a90a8f7ae0ca5f7a6f4cd0dd0aaaab,0xc0444c6bd2f889dc225cce82c27b9916ffd96,0x1bfc52a08823b7da20f67fae0b5e2cc02fd4a4,0x6ec54e24111bddc843954898e98fd764a5),
    (0,0x3ae55bb895553db0110dab1817bb42ad80,0xdfcec58509cecceb50ea520c4e140ac6a,0x1901e4487005924a68e5c8e7590a11),
    (0,0xbf7f37092a079157f3e0f743add67,0x15b6c4bc8e8a64d02e7aa02611d758,0x17a1e5e35c93aea9dc5e77c6bf),
    (0,0xc7e8d6e6d8a99ad9845b1355f,0xbd5b4090e5dc1fbd2d2124279,0x11e342b2c50d1f8a182cbf),
    (0,0xba07f8d7e4a796f8506b0,0xa01abe228a9d2a560a4be,0x29f3937658474d71)] (by decide +kernel)
  · exact checked 2 0xd378c06614188506c203c183821204681f81be0f1bb141c04503821204140dc19031200d2181e0c38103 [(0x9823d1f6938518c16217d77179a1d17b5ae728,0xf68742ad68e90e3e7d66e4444e305b7f7cf4,0x557c33a31ded29e1530e58d13ba291de41b7a6,0x68a15a613a5ae366ebfb081895362d4eb903a5),
    (0x50fdffd1706f71927086cf2f933545925dc6e7,0x2887931f266e599a2e3cb4afc3dc7a3da09655,0x4093de5866c1d524e78a9f9e52a2ad20457993,0x135fe5a3d1cb49106a8a358764017d3b9),
    (0xb77e872aac4bdaba6bbdcf74a4ca7426,0x506a5dfe6d2dac2a034e34cfd571fbc7,0x897c75350824993392997f917631cd21,0x1bdd55c6365b046843cf9c68465c961),
    (0x1bdd55c6365b046843cf9c67b6ce961,0x156bbb9100fb6cf5f94cf2384ec2ad4,0x10d6520c76425a2a8e5142256d23fa4,0x4a4e3a1090f2b66483114fb5ca08b),
    (0x4a4e3a1090f2b66483114f263c08b,0x43ef1ce49582170696782887f5cca,0x21bf53c6113c09d47dc8d11cd3fc,0xe191ad5484940da7403),
    (0xe191ad5484937e19403,0x6a57736aa323c12525e,0x4dc8dafc1802dc31d76,0x3c01b7d330501f9)] (by decide +kernel)
  · exact checked 2 0x1ac1180e84068307041c08582d03062064b833a98e0650c0e0838105 [(0x82c9b0f988f19c40a6f128207a52886d94aaaab,0x33bdead0132b9a08559333186ee2b031a4400c1,0x7b16363b376247c1f4d5c78ade9ce54d156047,0x256ac46e6d5dc592d82b3f69a53e79b705f),
    (0,0x55495d72930bad99b8ac8f1c6f4c9c24fe,0x8347e546068e85c8cb37d183d5f508fe1c,0x1384e326025b0772d83d4b),
    (0,0x36290cbbb33e248e11a74,0x10bfa9e80b877486f2a9e2,0x22eae66d65a9)] (by decide +kernel)
  · exact checked 2 0x1b9c5037f120dc283c183020c0c00d762e73360d6d468370a0e083810a [(0,0x6b80f0843eaa9bd6d0c7e4e0daf6c08ee02572b9,0x4c3df2ec070ec87f86c3f6e33cfe92978a6d2391,0x7126b525d8c571a1dff6a2c471d2f7b),
    (0,0x3ad5142b4a9e6e1e1b86473a9600675,0x4ce795265866205f9fe9946b0b6a7d2,0x3266e1d8c1b7e8020ed80f2f9),
    (0,0x5889f8df288450877ff93309,0x18c8f2bb487cb60d49bf0098e,0x1689ff75ef20e0a86247),
    (0,0x164f594cfa7ddccfeb65,0x16573bbe491f893b2417,0xffa2fb479a59)] (by decide +kernel)
  · exact checked 4 0x6dd140ed0e0d30e0d060e081810306f06f6e8cace034183021a1940f6945faf3e0eb0e0d060c08509e03efa027ed73520d39c68330a0e0848105 [(0x37d1d9fc00401e596c223ec46108e96bf0a7ba726,0x45c5ef5f31035b95d59d0d91d24dedb74fad1c902,0x2d5197d17a9581bb95cb77d5a41b9cdcb5db6215a,0xa4b2bb3b603d9d623004add467e6de351dd),
    (0xa4b2bb3b603d9d6153c8ae5f8a4a04351dd,0x91a4fb82ab5dd3e580dae2b6092e0a271ed,0x2dff71ff345ba7434f4fb8e0e9b0b10a652,0x3072c2bb74a0f9f32f87f1b3),
    (0x3072c2bb74a0f9f3268f11b3,0x1aac632d2a42594eeb43228b,0x28c03eb4ced42b5c762005b3,0x902a9003301f9dd1)] (by decide +kernel)
  · exact checked 4 0x1b21c1d08160848117045068ad12414081043034568a5375120f060d060c0838238397fc783020a10a0e5ff90063b140d060c0810cf03697b809f55f6c32c08e06e141810503e075e97930668a341b080d06260838107 [(0x1fee3db4ebeefca5c8c1e04beddd2ea886d94aaaa5,0x6a7a4393ecea6c5cca095408bb03210c614098c24,0x201d4b65d14bf084d9162fb9db4a1e981f4a54e4a,0x2945f1bc13f626712feabb57e30b91d),
    (0,0xe7417351a2ffa7cefe4c4881eb1195,0x28521ec2d857603d061f6affdfc7497,0x32cc3d363ff3e0876008867f19a5c5),
    (0,0x163c6c5e7be67ed16dac500d82fa67,0xdaa68c9671b3f8df720c886f42553,0x31dbd7eac2db3ec043830ff9)] (by decide +kernel)
  · exact checked 2 0x33a20183100f4283418702060ba0db028e4cfa1140f060e08181020470661ac8031a4583d0a0d060e081810f [(0x1ba77a038c55d63d4b959ff89e01d86aaa9e08aaaab,0x1a1c9444ff53bd9c52c472c3356076a37c87e58e8c7,0x11dcbc243321e4990d3181b5f265c772ead2194c805,0x4a23679c417b7c0de1ed098ccace4773d64d),
    (0x26e3c3c12552b3b0b4710be70b09b1ba29a4,0x6d4de2abfb5917d28727fd1226411628620,0x230e3b5cad8684f16d8de021c53ff0637ae,0x2511b3ce20bdbe06f076be5c1371363209c9),
    (0,0x24bd4fc45b90fce8750f20c4135129f9b7be,0x41c7e251f283b0348e705451129df210279,0x12c7ea7a16496e039c57),
    (0,0x726b9a2ff2b19906aa3,0x6bb4c1d3a3a3cce0a86,0xcb0779ddb7aa263)] (by decide +kernel)
  · exact checked 2 0x3a968e0650c0d840a830f040c08103783bdd29903420e0828102 [(0,0x91c412b14cd0fab3bb097bff9aff9d4b577c17cb48b,0x43bfe9bc0a0d6f7ee30dc36d95c8f269b2f8a88ac20,0x79e07064cd30a41c9be9c66e6a9069b2b8d),
    (0,0x17351afb6040f3c6d632cf0544747336ae,0x5cb07b518bf3b844d8e5aa57d650aa9512b,0x7287701b1e7bd913b50988b9),
    (0,0x485cef5465b1568d2bd0b1a3,0xf9effe15cfa8124777f2ef6,0x105c7dbabb366b4f9ae573f7),
    (0,0x65ca3942785a50baca3873d,0x874472c23f7239678946878,0x3599e0247ee1122f37),
    (0,0x3205a107a7b3131122,0x1bb2f22593c1949a02,0x14e5df2c25)] (by decide +kernel)
  · exact checked 2 0xf1e281c68906c203c1898206040c1b81867382d7a106ffe341b081e0868105 [(1,0x17d92730faa7a05ca313d06f1b91c4df4724408c447f,0x1bd7ff9782e3f977691b1c5e5feaf01eed512c051bf7,0x365928616b250d8e54f1a3d04da76a3c211556ed),
    (0,0x7674356f1569cb50438acd1b198db822e65b828,0x1429f64b3edab2284595909d3a3c531c94979b7e,0x11bf1268f3f7337264e17c81c53d4a6dd335a99),
    (0,0x502db82808cbfb7a3080d0a4e3ab93d160d324,0x8dbbe9de7fc8c1a25985924ffaee2c215e113c,0xc7b20a3d5c72c9f38e1144655701142bc587),
    (0,0x3bfae446432df4e66b2bb4ea97c8bfe85c32,0x68b5c5f8e32987bda147e022fd52844982ee,0x2eb802dd0ce9e69ae2e57c2473a10176f),
    (0,0x26b3412383acb97fee6b8f41026f0e9f8,0x1bb2344353174a8b789c1e73ea363df9a,0x154bba17c5fbb2ad71922d2d),
    (0,0x945eef4874c637701c0fc49,0x77b912781926a21a58a249c,0x74f82238ec3fe41)] (by decide +kernel)
  · exact checked 3 0xf57160fae28198516040c148185df90c27c1e0c181070b007a91cf54f45c91180d840e040c0ec18a3b24c1e0c1810708d07c79df2c0e0858105 [(0x6e87ab47ca330960a8986693fa01b9ea2aaaaa1b1caab,0x3c75047ee7a6c2ca449c83dca87fb9a43421c9fe42bad,0x4f8ab63320c7b92c74ba3a853bc1a13abd85c3155dc4e,0x137760f00e529bcbd07e0f969a885a48c2f4c4f3b),
    (0,0xc66a81bdb8ec1fea48e8f16c32b7366c4797cba4,0x1faf43f08616cb7010de3b7edf2b6aca5857c2d4,0x560354817d6be7e6e0c21489c71e0d7e3261a9),
    (0,0x475aaba1ebdbb0d6b7828e459d4f521988715c,0x48ffd717840423b4e1fb21363a3bbda1e0c60d,0x1c9afa7e1071a53aedf4c88383fd7ffad7),
    (0x1c9afa7e1071a53aedf4c88383fa6b9734,0x16eca9c7f2770e461f542a163ab90fa34b,0x71bade2aece0ea7afb1c4b9dd5f0cc61d,0x797de38c24747cc0f57c1),
    (0x32a86417e68a6e4b3be7d,0x57c9daeb87cb6d80c729a,0x320503418f78aff8e18c,0x5304572f82028e61)] (by decide +kernel)
  · exact checked 3 0xe26283c103020406e0d30190069c403d86074203820604082f81f359ae4868f30a17060d06160818103052068e9e4428102 [(0x11669b9c1152d5f32aa9b9bda9f0269e6aaaaaa7964708,0xe1f2592d7ebed6c5e7ffba5c0e947a2cb431915621ed8,0xb678bd8b1aa2f0f86e6b745cc74cd86e96ce267c1f5a4,0x194f6dfa47be4e78f83cb11bf3230f13e8cddeb148f3),
    (0x194f6dfa47be4e78f83cb11bf3230f13e8cdd5b868f3,0xdc8ec0de13490f5b45e45d30293b1937f5e2ef2acdf,0x8faeeeda5892cdb761143aa01991632377f1cfcedc5,0x8f580ddd055e9f153cb06aa4a63903e9739e9),
    (0x5bdd22f4e23299e6967705544f3203a4cec4,0x282f5c3458ea4244c48a3449fba0a055ca367,0x1f40cc88dd651f62aa8f57b0f93a5c7080cb4,0x23d75f53ee5f6ed60c9dcac2a5c65),
    (1,0x22148db3a6b1f033bb4ffb8b8ebd1,0x3a2cd4d72dbfcf6e4faa485768b,0x4bd551e9d5af00f5596d),
    (0x4bd551e9d5af00f5596c,0x371f1c10c6745d21b55f,0x26301361c709cb4ed503,0x26e454c9675eb5)] (by decide +kernel)
  · exact checked 3 0x330a0f0615060e0838117052066f724418e1c181050a606b3a27cc7a1c60702060540f4391e0e0828102 [(0xad3ac6e69b65014112dc4a7a644414ddd99e984ddfd38a,0x406b66fe8f96a2dfefd58cb43c34d324b5a7d2e744170c,0x11d48f9551954f402bafc1146a4c97904ef59b9afc7c61,0x6f249dc3b3b9fab5c606b5ac680fe4586d6197c47),
    (0x6f249dc3b3b77d86f24883c02e68c19c799197c47,0x5d963284124f2827a970c52ea4fc4a5bb9dc384b4,0x41519aeac5633bc401d888456cf1314b7bd7a7f7,0x106ebf94cd092de6b8dc36185334b947441bb),
    (0,0x4612894ae8e8bb7f840edb48644cf756dabc,0x4443d8b604ccf0b015421ff2bb613ba280a7,0xbb2b91db81faae1b2f1be8921f72b73),
    (0,0x140341daa0e392a918260120c4eca0e,0x8c0407cc1bd6e79dee87a592ef95be,0x1c0d5bff98eaf90ff11),
    (0,0xcccd9110cab65603ff,0x2b9f6b1b18ed9726,0x3adfede18d5)] (by decide +kernel)
  · exact checked 3 0x1b3100fc2838212041411c1820e24c1e48907b0c1608181030c107c32346aee97c58a068307041408102383a92a401b080c08284b83244cf2a0f060d060e0818103 [(0,0x1a4b5675d650ba7f8f889331224b0ad3f5ffc4ffd12e9c94,0x2eba6db24679adcbdb9a9b3d78fa82bab0222f4547bc2c7,0x1e44c42077261ca2bcfc468a415d124ddf7471f),
    (0,0x18d71a3a6b4802539cffb15e8ebd04814b8642d,0x98836ae0576b8077e77254182d7beda491c1ea,0xc6afb2102eed0abca3fb539dc656c37fd69e9),
    (0,0x943ad1140371cee302fc3502b90d837429c9a,0x8731a9359a7978af3a615ae93b1984e95c09e,0x4b552ba67e8fdb805f8de2ae80e5528945),
    (0,0x28605710b25f60593c4fdd0955c5f0dc65,0xe96a05ab16444e5084f9d5e2998a40554,0x10d0467346e07f8dd307643236948207),
    (0,0xd5ed2fc3150dd1eb9a12e2500c98a90,0x6c7ca96605ff226eb2f51659da6ccfd,0x69a2f2690ff0acbc4ef00136dc57),
    (0,0x101b1097782c258dd669a4b61a80,0x51bf4f95555f2bbf6443069bbd99,0x1c30d8605e7d48cc3)] (by decide +kernel)
  · exact checked 1 0x7698b075c8b067870650c0f060d060e082810a [(0x7950327f3b631113cd18d7b4297437f27d994c5c21923d08,0xe4352dda32557fe092744325318819517ec2a8f7455080c4,0x7ce8bc789d6656ae43003052ada1378d1212b52fbb8120d1,0x1fedbcc02a0c6338d8275b5e76900005faaafb68c42b),
    (0,0x9a53aea17aa49e6d1e1a49bceae9d3370a133dc95dc,0x9ed0b77f9bcc8f93252ff341803bd56b7460bba4ad0,0x1cb9e461dfb91366dd9d00c39c02a4b46c260d1),
    (0,0x907f9ea2b012228e6ddcd7435bb8ebbe1d7132,0x6b72fcb480f5ef57e3badf49be1470186b59ff,0x2e7ce24881736988b9e85d757bcfebd),
    (0,0x26caead202eefe9530af16f1c58c46d,0x136c44cdff6fc7fad420006584d0bc3,0x6a9092d30dc2bbc3758f),
    (0,0x2d10125e1ea52533a7b5,0x20cf9752185fcb46ccfe,0x35b64b69c45)] (by decide +kernel)
  · exact checked 4 0x1cb5181f061408101d03106834b834860a040824c1ae82c154f6e142b080e08181030430609d8f06c203820a04445ac1b76c9a4aa5bbacc1b08260818105 [(0xa9cd673c548c760984b17ba3ebee96daa0a2aaaaaaaaaaaa4,0x8b4e6237ddd920a4c29d12fd5d070920785c8ffb8b2821460,0x94f106e4e1c28da15e50d23fabe2ad81f737011bd9b068dd7,0x32a2568bf3a3b27b02bdcbb583431efafa903178b4a525),
    (0x1744bcc38f7925b71712654ffcfe79760475f9106bf613,0x22d0935358049729427119efdc4175f35b5bdf5399ae18,0xaa6dc9aea96bc91c4039a3f08b985db4367aae0530324,0x2d67b89a4d621bd672da92877dbe9bcb2d),
    (1,0x9af1ff88fbfb608eb34743bf77f07900b,0x2a8587a6d4e538185438fb384600be7dfe,0x17f0e9380956d832b5014109),
    (0x99d0f4f80155306be15f676,0x42c47ea30d19a2e053c9122,0x3ec81cea36bd311cfe24516,0x122203f3e8c6c87072b741),
    (0,0xcc1ad7df85a8916e44b71,0x3ae1a08419a38a2b6a599,0x27e66fd01ced405f)] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a3 : ∀ x ∈ ([5805943,5906017,6006147,6105729,6206307,6305317,6405841,6506601,6606731,6706823,6806731,6906753,7006617,7107211,7207323,7307441,7407543,7507659,7607759] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 3 0x33c31a0d060c08381d838b3e430911a0e081810303a071b38f07b0c0d060e084810d10e06128bd7cf9a2b41d080d060e082810a [(0,0x4600831d520c6b6221c980eaac73b554c65b006807b38dd10d,0xef93d519e67cc67036f3b63dcd359ff0b8d1566f9dfdee3c,0x216434981c0108214543827a0754dfb52d47e33cf),
    (0,0x215c2054e3e7ef15e74131ce40ad80ce8fbd88f5c,0x12ce3236c8020e0ffb0b4708fb60cb81b026e849e,0x88c31fe2774d764166e158eb58825ac50ad7),
    (0,0x392dbefcf35e1eac751f49f2419b133f320a,0x2c49171328668bec5d6bdcd29b2f28d919e9,0x4d80487866bdd164ac7c13025619eca2b),
    (0,0x3bc052ca31733c0f0734ea4de5555af4e,0x3bbdd0404e106710eec8d1d88e31534f9,0x232b1b2f89879704eb8a647ec617),
    (0,0x19cb3280f9c42c44d28d0b771f10,0x9ed4de5398fa7ba6462e209f402,0x3398c793168c6c2a1954c9),
    (0,0x2a23b37eadf60a87954f4c,0x2940dfdb5c959e839b57ea,0x328410ac644ccd)] (by decide +kernel)
  · exact checked 3 0x7f44603820a04280e41bdcd200d9880a8306042c2741cf5ce7f9d0690c17060d060e082810d [(0x10983ebea2756391dadbc4e6e4a4ca946bf1aaaaaaaa1b1caab,0xb2b6b54ecf15db4601ff38e011bb60e68ec032890f391ac089,0x7135295dfda5fb41433e7a9fdad788499472f717dc08a3c77a,0x496c4a21345aed83ed1d3b06d27cead200ccf18260892b),
    (0x496c4a21345aed83ed1d3b06d27cead200ccf17967a92b,0x1712e5001722578f4c8f4a378c0b493f8e6e577c24213d,0x25c309db83582b1978a1ed9d7f2dd87b0a6fd4188825de,0x3566075df787f28e7de6b68a39b69f9392ec74dccf753),
    (0,0xd8c0c7779383e60c88b81d59a898ba6df50518f93979,0xfda7404104ccd6eb3f4311be12e6fa14b240a11a62f2,0x2069738024ce3ba169eb733684e0e504fdb6bf),
    (0,0x12a240a8840d56b5a4f8e96257ab3b53b4bf2a,0x119225ad35ebdd7d449fad8a6c6b21e4291b8d,0x318897278ad6e56cdb87a862f8501ea62b),
    (0,0x24295ef8dff94b72bd278be0c0839ed6c7,0x90fdfb45bcf579ecc8efe5ff6ba750ac7,0x10362cc75b3b1163b310d9d7d77067),
    (0,0x70df0a8b17a1db0b74d0dd826d155,0x464a55802106756809152a516247e,0x95cc578082d5281b59f5),
    (0,0x67dadbe46b6c666a9b2a,0x47fdc50a92b921aef2e3,0x2facd8b71525)] (by decide +kernel)
  · exact checked 3 0xdab8c07551416081810305006a81ff7340ca8806830a040c2f81f768a0b9ea5c46281ac305820a04181281ceba5281e0828102 [(0x1d0a6dcd9c4d6e3f3f00989410206283bce6eaaaaaa9e08aaaab,0xc650c3de562557f29f3909464a2decf25dde1f0ad529eecdc34,0xd2fa5428e6a6ccf42a125511eb33e0ccc2d86fd6d581fdb3d36,0x137e4152ef7e26a4713cac76bf08312bbe41fee29),
    (0x46c9672d04a3e7ffe0e5c6591543316cb1104b5,0x48a2784c10d3c237538eafa75dd4234b9d9057ba,0x9262188335c132bf49c78145c0eec28fe8a2283c,0x9bf20a977bf1352389e5dec092538e31716e7189),
    (0,0x6612e32fffeae817e16ab106b6d1250e1d2197bb,0x121ee7ec57f97b9b60d61914dfee41feedb12c27,0x1a5015cb5c7f22e0e4a0c0317d),
    (0,0x12804d04375f484e041a838cfa,0x191a5c0e34798241179a7a794c,0xa892a690572d2e2d)] (by decide +kernel)
  · exact checked 3 0x3b438330a0e8407041408282b833b814983a101a0c3c10502041920c397788ea006fc4032e201b080d061e0878107 [(0x3cfb73ed42bbaeb34df781d2b9ba0dac58fae59beb1887149422,0x4be68743641d20d3127bb972192dc4e7c3d99563129590e8cecf,0x1668743e736feeeed8b7a4d3e5692a6512975ed6788234f2e3201,0x1d38c58fa34df6c8cb2152789403344af8a61359faaa065),
    (0,0xb781861457599533f2a005da0beff7d050fdf2cbce88a4,0x1cc4c53224777ca6dbfce3c9f7466b3f37aaaeb450ecd7a,0x9bd972fe119fced990b1b7dda31c146f5c271cd4ba905b),
    (0x9bd972fe119fced990b1b7dda31c146f5c271ccbc1b05b,0x8aa639c6b1e62426dacfa8d9c5f7aa27d89798cc94e85f,0x3b517f230bde77d71bad79367ee35d033e9f215f3ef36c,0x2e249f82e7584bab9299647238e36e0d99e5a629),
    (0x24284c05c1462053cbe5272a0ef072c2ef151dde,0x2c2884c209da7102829dd110f72109b76932404,0x138ad35e58e1f67025d770b490a83a33c7197613,0xd1c5af82ef0d8f333e0ad4c683d1645ef),
    (0,0x3b65931fb70a85b008000d56ee14f9878,0xb34cb69b712f022bd75b89905f0520200,0x29ab8b6f69308f039de69b572e8b7),
    (0,0x13246580c01eda7c1227bd18b56b0,0x992e2770bdf05b05ffbc5734cdcb,0x144c8e3854cefe4ae2969f993),
    (0,0x1139a5e59a3aa6bab51e9bae3,0xcabe13bafd413ad61a54ce60,0xac8c4f0ef1015081)] (by decide +kernel)
  · exact checked 4 0x78c403d0a0cc283418702060b40cc57492e0c08105003315d26601c5cc7038206040c4441b0f4035a37500d06160818103 [(0,0xf3b6a9a330a17d5f556cd1a3b02a3d552e7a02c238435035ffc0,0x56a69129abb5a94a33c7ecbfa656e6e84c7aa3bdaf5d4d3eefda,0x9e76f66708aecedab014e7262622ad4990fbf9272ff13e5),
    (0x54ab32c4c775e46ce1ed8e7accadd07ccaf91f9d353111a,0x158710ab3386466691a33ec926eff1bf2ddfc654196e07b,0x37861d5870ff545f0e263fb2a1b93282104fd6fd5c27437,0x1c2be789c8a79c3da225d972abbaf72d970c4468ae0b69),
    (0,0x23735c29b46d48b0248dc19c26828251fca987fcea6c7,0x2a70b2a4b6a197c82a39b69a53dca513adf26c2b920c,0x73398ed0b3d4cd4c8c5f2e8e1cfafcc54ab04db847),
    (0x73398ed0b3d4cd4c8c5f2e8e1cfafcc549e62db847,0x23fccc306eec3e6abd2d2de293faaabc5c4e0cc152,0x2facc61527c502506c125cef11d723992b69d17591,0x68c1d64f590cc186463de274fc62f),
    (0x68c1d64f590cc186463dd5d2fc62f,0x700c6aa584decd3bf175eed63b11,0x26695812b88338fcf6f2fd767b53e,0x16845f128f611a488ae358fdb93),
    (0x16845f128f611a488ae2c96fb93,0x2cab0b654bc1b556b012c579dc,0x692ff63b0f772fb8eead03e95,0x1bf44be6131069ad21),
    (0,0x1476fc6593d2a1d0f3,0x112d7a79dc6d704dc9,0x3e35c92db757)] (by decide +kernel)
  · exact checked 2 0x63870650c0e084810504707d9224418c8907bc40310a0e0818102 [(0xa20ec4bda549fe7a5817bb7c440cc5cbbb28c7e18aaaa9e08aaaab,0x547d6740f358ad91a48a3c041cbb275fdc3ed02c327e1486581dfd,0x61fa84795c95e8cbe982bcb17deef90c2bea51e509278cebc4245d,0x246c5339db55751d9b55723e75d9a958ded1551f86b6d),
    (0,0x1868baafe41ff2946da22c62aa72f1d415c385277ede,0x181d9c81c6f181e602b271085dc53dd360e1ae106d64,0x5340be3b19e7e71f19e7e08598c5157ca29d6c2d367),
    (0,0x1c9fcf036ff04cf0be6734ae387e186f5fe3f5e0713,0x2792c134404223a8632c1131f68c9608c0e8fd4130,0xc50a70ca60f1bd5fd6a2c06956675c8140cd),
    (0,0x8bac128e9b5f57bfe052a5bf86fd0f60e044,0x3432b094ff8bfb46da57bbb553d10aab76af,0x1480d62b0c7549ae2e23556108b9),
    (0,0x50b585ee18b5030e423393ad899,0x84f2213a2d506635078c8ea213,0x5ea2cad32e2026c545),
    (0,0x10eaf70e2661c278a0,0x43b7b2b062658fc4e9,0xc91e02fe4b)] (by decide +kernel)
  · exact checked 3 0x358606c205820a04281101850a3c1e850b830604082901b89e20cd030511a0f060e0858105 [(0x31463a3,0xe0d25a7739ef8a76797893217e77cb40556fdf8031c9b2d5cbd69,0x2e8d5bc0a3e1d70234df1d23b41ba4b1316d4cd10a322a0d2fea5fe,0xe593c8cce18f9269f3d2646151246279f68e920a896c863a7),
    (0,0x3039c263fd5e8c1ad7c198421a5ba1b290e0450bd75e5e8a1,0xd38e32533346c88e10e61e4b7bdac720f3ab7cbb964ecc1d1,0x54976dd4b8d715332bbe8518cb22fea3187fad9f),
    (0,0x37845b9423aed1c08df619db55c103cc5a93ac2f,0x10c4ac14c2b357bc5ad0abe0fa08953fb2f821e8,0x431e14d939744892307afa55a566451),
    (0,0x1c166da5be07e822eea653647b03fd3,0x219b5e047c655935a70d59e86420efc,0xde6bf8dec6aeeb856d63cb2130d),
    (0,0xa96d9668f63c181b751be7ec47d,0x915ced5cbc515d9b975a456cd69,0x1715e4868879eb35ecb),
    (0,0x24277fc0a7d9f31051,0x144b4974e0167b30c9b,0x7b8d1ed5cde1)] (by decide +kernel)
  · exact checked 2 0x3e863019022c1ac3054183820a04181d01d87b7d22d48160818103 [(0x1103a6b25455e511fa74697876dc877b53696a655a40abb373d64d4,0x45e397798bf8417ca00d5f29db805bec5944568212b54c6a872ed81,0x2b0e931d9e3ae3da30eb50fc0e3c7dcb70c6e5df2a0ca68ee6524cf,0x6ecf056dfe6f06cf90bec1f67030e71c048d0fd6d95eb35681b4d),
    (0xdc3bff74dd9cda00000,0x3ea9f4a3cbe88888daa91a7f404e3c0806c940e02200b06f3e6b4,0x2aa975b3246e51eeb737af51ed36aedf53177b67c6a7e4f167c87,0x1bb3c15b7f9bc1b3e42fb07d9bfd0935904c000f1cffa427f3883),
    (0x1bb3c15b7f9bc1b3e42fb07d9bfd0935904c000f1cffa3f6ad4e0,0xa86f8c71b4fab15885896e896e3bb41a17ac79fe0ffb92922fbe,0x112e48e9f361130df9aa33adc0bb6fca51a6cdd7049e415794607,0x9281447e41b060442d46e8fa776ce86803d86cd60730af01f),
    (0x9281447e41b060442d46e8fa776ce86803d86cd606ff68c7c,0x8c2cb756d0a43b3e1146a572001b00b11a97b7f491a9c616e,0x489249178e58ab2ec01f4a6b471b9c29bd1ccdeaeb6faa308,0x10dd3ce9226e91aa7e7e6cad392ecca6ccbb9b50c9b),
    (0,0x321c7fa467f3e9943eea4627a9d5b4285bd62004ff,0x5d418b23fa0e59f99083c21b5a86a9a4b755d96b42,0x4b159eaa37d097cda609331b18401952799),
    (0,0x37b285624eb08f3073d28d56dfac930119,0x197b63b6d85fa7cb7ec3ccbc5ca9db9b147,0x6c711336e6de29ae52ac1fd049b5),
    (0,0x9746311e1ef4c8ea8a86cf3b397,0x25a6edcd05d8519fc3c3aa86030,0x1975018f03bc65cffb5dff),
    (0,0x171c6e5f47ad13d9cef18d,0x234bcea68c3ecff1de6e2,0x32ec00560ad3fc9ef3),
    (0,0x259bd78589183a1f95,0x2a5f137e729e3250f7,0xf38aecc72b)] (by decide +kernel)
  · exact checked 3 0x696241ac305820a04181241fa30a4c1885060408274184e9d599d188065c403820a040812819037a4fc78a074203020a0720dc871e0e0858107 [(0,0x1553d05ca0bef9cb3f0934e01628af375807629c2539711a843c3b7d,0x1930586566866e09f11ba3ce48a0c0de1a32d9aa5d7c57efac794032,0xe08f401ec9bd5bed49711b115cee0fd454c1584022f3f5fcedf3),
    (0,0x7e09aa551ae5e2d0dc25e37104ef2e1ed3cb84bf2e509a8e5145,0x5e723856ff772b07a1f373d742585f2b24ccedf1ba876adba71f,0x4a3fbb441ffc7b4e358b7bc3f0d489644964ba4184e7fa231),
    (0,0x45290bea70587b5bebd5e7b6a27d37b9970398070aa588f4b,0x41976f31b9c1e40ce95673d958fd6467cba48561967a73a61,0x2ffa02d65cf50b38f4ec5265322aee6ef91324e74e84dd),
    (0x2096c25bdf000000,0x2bcaecd6e96f7180babd9af32b25aeab742f05abc5da38,0x2b7561667b8162050eae3e4f7fe67518128358be47444a,0x1dd25850ee6b4caae9d2ddf52af8be370b),
    (0x1dd25850ee6b4caae9d2ddf52af5a9d368,0x146d7dd086dd11af9851de7d178b0a9e1d,0x16a45be26d7a830e186c0d8b3647652a34,0x3ba4b0a1dcd69955d13c99badb479c8d1),
    (0,0x304ab8d3f72e151e563af0b2391ee13f2,0x11d6dd0ddbfb5419461f401bce6942969,0x9ef74a5935fee40af726db0b53),
    (0,0x422e80b56d2f7d00a1db318d3f,0x35901f6106383249e54db0cb77,0xa260cd53a06ff561)] (by decide +kernel)
  · exact checked 2 0x68c4036101e0c1c10302060ac0c98ac8832a201ac30310a0d061e0818103 [(0x9e426c213883521a331a71c597f43293858f2e82aaaaaa886d94aaaa7,0x4b28e159c9d4b6fa55003221e9d32e3126d0a4b55b052bceb02e2a178,0x65d36c41aacbec1d38889e970614e011acd48946cc8a3671674049c9d,0x17f75cbe6fe0dae242bc2615dfe344e3adde2be7d73922a0df79),
    (0,0xa5ee139a615909deb1cc1fc7742a2dd7a8d572a679089e7577b,0xfb0a3fa07545ff8ca973c9b5df7b8d60a06892d30fbdad5e687,0x4f6ca7168c6533b7b68483bbc6f9951dfdd1794e62964bb),
    (0,0x42adeb7a32dedda68cf356acdbce0a08a2da3c407cf647c,0x2fdcc46c48b0050d9c8aece054633739815d19ce2aa11ce,0xb3705188165b1bbe65fced2f5df563365245c5e4fb97),
    (0,0x64a9005149af3bfa5390de56e1918cab20ca6aa8829,0x20c74af97ffa84dc2da2c498d9fe1f9671764480279e,0x87c12352b829f41a2ff5fd51d6b74394ee2085),
    (0x87c12352b829f41a2ff5fd51d6b51fc38e2085,0x3ad163182f1c1cc521a43c91c38494b7ee61f0,0xf4e0810370a6c989fed8887b1c1c2413c0670,0x5aea703a828c3dcfc20ddc68f55b70f),
    (0,0x56ebef1b60b05174800c6fd397b1753,0x28e39011d71172a6e38757b8807327c,0xc9834ea3d182a8169),
    (0,0xc0a54dd606b2481e5,0xda00794198ff422f,0x203a2b6cad7)] (by decide +kernel)
  · exact checked 2 0x3cb2302a0c1c107020e0920c341325b1a71a0d8407830604141301a9e77280e0818103 [(0x9bd35148371787fb6c91685089cb60ec9c63783dc5a41c1046b5f79e23,0x7dd80ff2b01caeceff632fe3503630e17d9d31477dd50bdf3e0d3f987c,0x7e8ed78f1a531f274298792bea03dfa2381bd6b82d865151df856194a1,0x1c2cad5be8938a2974abb2107064c110276154963130cd1db0a5d),
    (0,0xa426efcafac03cf8554bc65d39fd6eeea31bca890f6f3cfc3648,0xb5e9b946def8029a2f4c46a45f824f93a41eb19e4edc81846867,0x37fe5d601504ec52e2a7149f5d8cb4b373c7ff1777bc91259b),
    (0x37fe5d601504ec52e2a7149f5d8cb4b373c7ff1553eb31259b,0x89e2cfa497a587a2fa960db970eeb95f710ad092cc2c2081a,0x18c3495abe31fa653d22ef6aed7c1f00ab1a70652853218015,0x231d1919cd1cdd2e277797a159cd7ebb07748ed576da1),
    (0,0x146f775ed1c2bb193daecc09ebdc975b8381fba69fe2f,0x17ab83a2693dfdd3ca7f3b05b3db366536c7fc5c36bd9,0x84cd8c8e05a075ed332b9ac703a0739e43d15d6641),
    (0,0x78d772e7f2b3911b59826422ffbef51ee3e3dfc0b7,0x66b98046811f6bb39cc59c2a79c46bff49be4a735f,0xf33e7b317dcadeb1f69a55c9b128b46df5d),
    (0,0xbb558b8d8e408e211de171ad04b50243317,0xeb66e30e79a2afd9bc84addef4b89ac8c2b,0x16361a4ff694985a12ebba8082be91),
    (0,0x103eb95a7bc370ebf34c95ecc931fb,0xd090301449ffc7da62c5fb065e444,0x257a85da1ba8d51c883e9),
    (0,0x1e71f6d3f2da55b000fe1,0x1f12b5ff1b44f37e18f26,0x85e885c7ebb)] (by decide +kernel)
  · exact checked 2 0x7b0c156181c105020408c0cfe694a835a201b080d06160828107 [(0x3e54d3065eb057f2178fbbb33d521ee2e473e9695569b4fc15a14733234,0x95fb0d6a1f8ec910611a9fc71856e6b1818130ec503072a6d37ccecfbc3,0xca84ae035bdc1f325c73451631ae3409fd0ab7f5f24f694827946fd8b2,0x25760b39b1a2744796ea28da0f44c00d981f96d4b26f79038367ca373f),
    (0x25760b39b1a2744796ea28da0f44c00d981f96d4b26f79038364b5d39c,0xdaba174de05b5c54bb2048044656f5a64b1edfd098208b7ea4a1cd8fb,0x9a5c3fe9074a834de67d683816f87bbf941373ec3abaae8111c168893,0x25760b39b1a2744796ea28da0f44cb6bd06819220aed2e5f64f1e9cb3),
    (0xbe0296229d844d903a556e192b45bfa4a9a3ad24d1f11671474aeaa1,0x10df54e35540ba20cff933befb21502324e86a2e0a57311b1cb872e28,0x20180425ec193d16e90c4850fe91ee7e81b61e2bdf98909d26ff95a62,0x95d82ce6c689d11e5ba8a3683d137b29ddf277f81da91b8b8b6e1fc7),
    (0x95d82ce6c689d11e5ba8a3683d137b29ddf277f81da91967ba0e1fc7,0x7563854a84fa2dabb843e01a6fa9e495949cb2ed4eb6f324daac118d,0x4e05a3c1c5f39f0fa9b3d435b561ff7f72d429d5f6392fca64b0accf,0x9245f79b3c50d7d94d84296582a3df03eb6f5e0e754de73e124c3),
    (0,0xec1a7b87056b3b8a69645dda90e4ec26dbd55614e8d2bd921c56,0xfdc593eb4e2b65888e97cf8bbaa8f68e5297b8f932324683ba42,0x66490c9e673d6f3937f8749c4ae12932c0e0194f46eabb),
    (0x48b17756dada28784075d093d7650b667bc02c423de726,0x2d630590da3921dbf7c450b25b1e660cc8bfdd9bfc7e5f,0x46e63e99fbfe8c8424b68ed9431b56ebcc20983483e138,0xf2780fc7f21d6ae56d5b537773d241325bc7),
    (0,0xdca08eaf58a6a668a04912d95c55be941a18,0x7dc57a5883cb11e1efc73f38a9d49eb905af,0xa73d43f58504c4249b87f2bfb0b),
    (0,0x66fd8ed90a20feb336f49ddcc59,0x14a8e2b828cd5548c69341ee55,0x6c1be93f9059f14c1),
    (0,0x57ec4b43c12ab6ace,0x1a11897eb0faf6308,0x6867b815bd)] (by decide +kernel)
  · exact checked 3 0x6f0c0cc2854183020408c0d7359007040c08104a0305a0c98315a301b080f060e083810a [(0x6097db04f31a95e84b75d49c1e4384aee17ec8deb2b6aaaaa886d94aaaab,0x11b22d8406ebffaf70e8ba69dc6afffb1a65ff915e4ed1a7cfa4322fbd35,0x367b0dd4b3806320ee4c90975b3272cf8450654cdedfdb45b8d785c4ce2f,0x4d4648d0c27bab203c5e43b0183604ba54c9ce06bd7371f6ada36880183),
    (0,0x44dbf67c1355e4013035f8ff7e059699be113f6a6f794186d3a8423cbc9,0x1a6a1ed4296bbc743328cba3559eefab5fe2078e9984b271cfe4d26a515,0x18277938d053aab4be2957bc835917b11174da12a33a5931e99fe442b),
    (0,0x79fd75cffaa6c4e485c06f57dbcd37013d715a3daa114083b7998a51,0x121bd7f645a5dcc8cf799b9229707603c56d35c08eaff588ebb07c82,0x2034a1a115c4e39ba8371fa60476cb38de1add09337c791a5988b879),
    (0x1c0c4f9969d7a2a4f37001975412a2bfe3757cdc8e92e269720b11bb,0xd654538d50d8f751565a28a2e12019fb853ba13fb4053b75d6f0a62,0x344fa3ff317eb1d558239c740a8b966f6409dae7de0467f4cf1b380,0x2103fe97bf1a48d1c4b88e4cc4e146c93d006424b5536d067d9),
    (0x138487e0bdde15a690792a9f963864939eeecd11f89e4804566,0xf49ccbe09d5799a690fb433ff84c9ae59704385d93fa7a0a69,0xa147670306165c3515f1c4731a6912e83f76ca5c62bfc0a002,0x17f86b055b8c8492ebe1eed3b57f52cdac93a2139332e81),
    (0x700c3deaa6ef19636035da66522ca63a3aa7736d776180,0x1fb243770bda2b485c7bd262c3ccfe7d470fb438b285c7,0x8c958b5efa7611f1a4bac431864662a9108de5090bedad,0x3111ebc75a173c3a40e2b556fa31c057c91b9d),
    (0,0x2213b35f2ae170f05b6d9e5ac3dab8c98e61d7,0x1e98e55d435f26283b5ebd8a2adc505f5d05a3,0x13611194445969db5058f88774b7),
    (0,0x11b84173de90dea5373d6f517ab6,0xb3c02da9bb8715c8de1c2ed5e0d,0x876ed82f4635aa57a9),
    (0,0x67e2f924f4fc4b8f50,0x83c13ae208b3cd663f,0x100053ede89)] (by decide +kernel)
  · exact checked 3 0x705140c12281c103021e09c0c9be1e583c10302041440fc70d2b37fe1c1d61c18102039075158f0650c0e084810b [(0x9c6d712c51c9ab6c85e7328d9767059a7d3a2609784f7b3b501bc3adeded,0x84304f68f65f198b1c850c2d726493cb0f5e932c0f6194526799bc9319,0x2f2f88bea4d7123fbec30e6041f0f558026b2c1d9ee6861b29acbd1d2f83,0x44fee2ed3287d29d7e59c762e4da92230455b2790f0e8bc8355f61fdde9),
    (0,0x42308de39ed86e8e21e8e479ac1ed01b8aab01c7f4807664961f636c5bb,0x209b653f764a57d6f61df95f1d663ccf8738808b6460f61ba41982ad735,0x4b20a3ee783e3f3ccfffd3c6df2ff5da1f1b38a27f65ed4c735885d),
    (0,0x4538d626097de8f8ca735ca89828d715701407953402c2bb24335e8,0x1ad0ac7415abefd407dc9807b8bacb29cdc351110a0945e1c0d5331,0x2a74c6e2506278814e8d2ec76a5948cf3c7b2fc79e67d9230739),
    (0x129fef5c43e5b53bd8d26dcc0b57c47b20d76b709d9210b87ab9,0xc28404be60668a9c6fb9d01d8d188de959decb8b1719ea3c96e,0x645dabc8a5f09c6fdddefe48be6abd8cb137f105d5b896cbc93,0x1d991d6d651c74a5ba8bca0c731b90282d7b33ca8f287fd),
    (0x1d991d6d651c74a5ba8bca0c731b90282d7b33ca8f287fc,0x167102ad2b0225d984ad9fbb55676057de9fec102176214,0x3628a2bfd1d99c1e5ccf6a2e5bfc702ff990c6798dfa94,0x76ddf7a859816c53c868d7b3c3b419122912d),
    (0x536fa2af20671c0e59990fee6c0c878cd2f81,0x65df95917babb64f8cb1156f6aaae896b975c,0x28a823c8bf7279bed391af1e8456347a1ac24,0xc2948a283ff9a9023a921),
    (1,0x4371f452b0b8b859eb47,0x6f147b1c6a3a9f0876cd1,0x16607996ed4b71)] (by decide +kernel)
  · exact checked 3 0xc3f4683af120e08807040c0810328302c0c26683d8606c203c183820a04141501d4f5201408104983a9ea920690c1506160828102 [(0xf17c1a3e30db61273a3a39da20fcfdac59ab9a5821aaaaaaaaaa9e08aaaa7,0xd628e2e1668930c5f9becb20b758765aaf8c601696a46eb70f9569b741a27,0x71a7c325a0ea0a73fd4c7aecdeb557811d080b84ddbdb6400c06dc12164b5,0x1bc93d5130a7efec9cf48ef38d99334632025c5a9a627),
    (0x1bc93d5130a7efec9cf48ef38d99334632024fb89a627,0x60f898ac1713e06981c7cc70ebec464d0af7ab451ab4,0x1757304b8b9ee5e1585cd514027042e1ba829872da8a4,0x1da3749ade90ffeb5215edf83bc476f1053d4416714b),
    (0x1da3749ade90ffeb5215edf83bc476f1053c79f6714b,0x5db70a48ed67c6d453a472ab681e643ed101e93d188,0x21d4fd684467a7e83b1e11c1e94aab9f3ef771c9c41,0xb097817784d24647ec106414661e246b7998f21),
    (0,0x522190f99a62a2b23d834a30752dd1c655dcf5b,0xa3064b3ef8f7c0ba5420b3f93608b055db68e9a,0x1d5fe5a11aeaeb963195b00d9b14777795b),
    (0,0x1521a44c53f697ed9277d7aacfe977fa26,0x1cd8b0cf741b483891d551df04731f75c1c,0xedb18ad88a25ed22a360f84aa17),
    (0,0xdea30708e8c09d7cadfd2306871,0x23850178a48b30dcb246cfca7cf,0xf263fe88b5a11f9d)] (by decide +kernel)
  · exact checked 3 0xe0a2819430302040760efb99007040c081044834f2cc983e328e0a90c3e0848107 [(0x1081fbcb4056ff242e7afaf469414b5748213b0d064d2aaaaaaaaaaaaaaaaa4,0xab4f64cb52368f242abf0a9ccfe307937fa2fe59e90f1ba98cfa2c9baff503,0xeeabd9d07923023aa81cab0c6c053e4dcec8a063370183fb0c68b5d8168b2d,0xf9f73bd0b348593561a7afd13a47a691dccc14d1c1ba5c22280e1171651),
    (0xf9f73bd0b348593561a7afd13a47a691dccc14d1c1ba5c22280d81e3651,0x59190709afbab760489c3b8e6c9ccf6ac1bd203c5ed2903895d9461896e,0x43db0f1f11cc047d4985fc47a0178702a541d0b27d56127425ad4a11ed7,0x29129b14d18bb9371b8c45a38770a8db234525ff7dc355f2a8feee91),
    (1,0x2180163556a3532d775b345bdd5b4be02a46d5ed4d34eeffe4a444f2,0x13218451052b86cd552b2397581dfe04a95d97e7647aa12b45aa0b80,0x8788449ae99bb0ee49ecb56ea7ee3f89a74434aab801),
    (0,0x51bd729164d90b56b3ca8a959fe0098979efee6b44d,0x64912ef82623d20f0fadfb6f9d255fdf73b84458282,0x3046b62784925a926652fd5d33d28ea41cb9a465),
    (0,0x1f96896f71921e9123b56e6eef287f0f82a9bafb,0x1735739c16bc1627aafe2dc0cbb028a73ab71535,0x110973d0833d0b3700857cd9393b212c6b3),
    (0,0xd2785c25627dee9d888300e6d0f0398cd9,0x52971de3dc20589659032f62cbe1932a0,0x7d31cb1dbb57024d7840e8c851),
    (0,0x4f06b173741a4073358e28f8a0,0x435cc3a02b27edb89eb462a613,0x1cd1d9f3452443b2a76215),
    (0,0x85b9429b9b8929965aea,0x1441586e970480053207e9,0x454ef0831d5e251)] (by decide +kernel)
  · exact checked 4 0xf371616081810503806077c8034183022610e0d12b7260fc2838206040c3a81ebe63dcd6387074205820e0414114181cc9106830604082541a23fb280e08181020e707cd7e32c0e0828102 [(0,0x137482fdb1d6432bab37d2b0645fcb9db451d86566c48bcc167b6ee423ebdec,0x773c79c99634657b292890784812c97ba359f2be949c764e7660f5bc403314a,0xee8a0bfd4fd68cf2aa4318ba0921384427b12098811b8ec68abe11),
    (0xee8a0bfd4fd68cf2aa4318ba0921384427a35cd889cdb4f8eabe11,0x7ceddeecade6daf22f06409e9f2091fbdacf70b3cf31389dbc0692,0xdc701631ac2fb160566bd52bad6eeee8c66272fd0996e223da6c17,0x108c45fee082dfafb69f638c14f75d280d63e425931fe9de321),
    (0xac6882515d6d3bb61a78a5a30cf3a0d52a74347a4e6414671b,0x1013a3fc36fc687ebab171305093c0bdd90c955adfd6777e8e7,0x428277ed10f20ca7522b468fc66bab387c805f9b60a6b69ac6,0x2c98ce2b344941b12a88db25a6ceb1aa75e9315e5e41),
    (0x73c2decf699ee5b307469793609ee3af2a6cd4b07e8,0xb1afd85418320e95d1af54170c3785fe7a818fd3239,0x7123bf0473222e97fb6c113e0ac57c5e74b8fe3b719,0x3dd523a77644db3e35d138db5c26385fe8f1f639),
    (0xb2bcb6ddb788e64c4a404805988942f34fe6925,0x24516d26239a255d996d078f28147d24a7ff1145,0x17f33b6dc38c1af46cbb68c99bc487dc6f303a69,0x8fce4d0bae5131cbc24e7849),
    (1,0x8f573da91c271e3ad1358d2a,0x2bb68819169bd15dc20496cc,0x6fe4417ba06dc5b35),
    (0,0xc86d0387ae601208,0x5f11a5a27bd5d3d0f,0xa832b20c0f03d)] (by decide +kernel)
  · exact checked 3 0x18fa8d062142c109020a0980d5db68980b041408105103825b5653a0f8d160c644831c38370a0e0818103 [(0x32a00104e9e6d2b7d0e39e2df7a04cb868b492ea4a0a4d75f38ffaf9a1230ef,0x5d09d04a48ed726a5ad2644cc9592e9c4acda5a9cd68de98cc70f1d805f7e04b,0x628634618f2aac0292e9816a8cd06be44781b0f33309f7a384b374bc307e7cb2,0x1871fd56e7c028a6dc77acb5c06fda9b1db1cf84f851f3826132f045d62472d),
    (0x1871fd56e7c028a6dc77acb5c06fda9b1db1cf84f851f3826132f045d62472c,0x4de39e24a40ca45ffd3aeda693395c1f94bc5eeec2fbb386abba426c44479c,0x321ffff91e32cdec4a941ec5f9cb331d1893d0646f1241b81cc9a4a532174,0x1a693673f65b6ac97d37e060665641fc22638e72359437df600d),
    (0,0x31e87daa4ce839e2155015bcdf7ade74bab3a0b4a2fa60c647d,0x19e04144acacb544f9520b2bb65b87f96e87b3c1224098e72d39,0x1a693673f65b6ac97d37e06065b2f557c79054e61de42dcfa49),
    (0x376ef1a04c39239dd0d4075b716eb3d2aed85a1ea2ae75eb,0x50b8931a2103381a1f3edc1fa4e83096573ee9590b02b728f1,0xd5bb3ab9460a5a027c2f04bda2d48f303278b5bb0dc3d2869d,0x13f258ad8ee03ae0dab031f99932e976b1d21),
    (0xd0a8c30ef8e3d92a0fd4b07cd0e55ca925c6,0x7c6420ae95a3d813bba362ad6c2914a06666,0xea857f60fc91f0a583e11feb96dec6622310,0x43a071555a902ea10612e740e93e206d1),
    (0x212b06d36743c64934500ef60f05fcee6,0x281cf4e7875e79187ab24a523f546c069,0x1bc3087046cd9664b8b95d202eff69690,0x1dd95aa142749ac2a68c5b44420a4b5),
    (0,0x182347db0b14165949893d13d42cee,0x1c72f95343eb907c276fac0caabafb,0x8111f2e9f2b339e6b2d4920e10b),
    (0x8111f2e9f2b339e6b2d4028010b,0x2cab2f44aea7edc80b9f178fc81,0x66c8a737a0d38673909e00265ac,0x4d1f2d91a3013d29a2a93),
    (0,0x344a204af5ab10ca78a33,0x15c77859e35a065868541,0x1debebb471ccba97)] (by decide +kernel)
  · exact checked 3 0x62145c107023a0640c08c90066051c240818460332c3b7d1420e0838105 [(0x113b1eaad34966fbe247331bc635442c1b1b62bc8193a12922f35bded80790153,0xfa29b39fad41f374b550033649e0d94bd0d5bd052c1c48216eeab09f3c05c5e8,0x49c0f2513936a51d5cda9552cd3fb2e5ff3f1c0fe4fe0bb12207ae6aba5d05a3f,0x194c9cbf67c351fcd65df41409b0dd99366bb6b35cf96ed8c61c170744b79),
    (0x194c9cbf67c351fcd65df41409b0dd99366bb6b35cf96ed8c61c1677b6b79,0xe7b2a6e0c6ea676304dc32b3f1180a5808d69032c40efde2012162276c77,0x8ae37756f204d107d5e6cae1f2909b2f25fafc1f15d0c33b6a27c99cc39a,0xac673ad3f26d0e4b95dfc18d4ff077abe6ede7e7e6229e5ae6bd039),
    (0,0x3449d169ee1eae0460e394d27427e85f8a673471fe01793258146ae,0x4380a183e4710af64544de1549910632a51148150c57a9cd0453fad,0x1359329190846c0469d39308beefeb09df9c0bb8efe64be6d),
    (0x2fb19de90f5b76fe298379388ee8a7ceb061d83650317dce,0x3ef569fb1f6fd4f983b11705a9d851022fb4b7e34c80a0f6,0x43c056e535d215ebebf75240991b0bf16fdabfbcba080bca,0xa0563588d04684beb7b20d7c5024e855ffb59f2a5),
    (0,0x6464c91fa0cf3eb15aba71d1fccace140943573a1,0x6bde0c1e759891e458ba9c7280ec7902b8bc63f0,0x2744b299db37e5d9a97b176a2f241),
    (0,0x15b96611d8fcbe9e32d2ed9246ec,0x2721dc058b976480930f04fe5ed5f,0x520e6625008c209615672b),
    (0,0x27912cd113de9ea7880ce,0x7e3ecff1f8b29ddfc1a32,0xa56118b06b28eb3cb1),
    (0,0x9abfb8ca6f9a759b60,0x8a86c18dc5661aa646,0x1cc2593b99)] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a4 : ∀ x ∈ ([7707313,7807623,7907511,8007931,8108059,8208119,8308019,8407519,8507819,8608319,8708741,8808811,8909047,9008717,9109153,9208943,9308607,9408753,9508743] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 4 0x3b3b1a0f24483c18302040a20d511916685810309a06a88c8b09fe878c068307040c0818248387c3220f061408104c8356caa960e040c3781ab65549907b0c0e0818102 [(0x3992f35132c0b4230dde53022fbfe17956b2d84d510885b8aaaaaaaaaaa7964704,0x2984b20f607b9036c7b079d7b0bc4438b9e732eb51d339083730d7b6da47e47097,0x4614d8305ad34744e796b22802f1582a6e9281f905869dd8ae2469253180bb574,0x96547164c54e106ebd5b89f98095605eade6c88c18c95634f431774f294b),
    (0,0x6126e0c8e63e50e703f56a737aff3f01a11ea470666b28da9ab90164d4a2,0x59cea9a6057ceda14b7268ab9f831b3291bfff75cbdb20048842b50fd6e1,0x5816e94072e21c026b95b6d59cad042c352565366f1eaac90710253d),
    (0,0x2980e961e3a880f8bcf6e1948340bc12dfcfb4bdbe4513086c875d7f,0x481cf9e60a9ee09c2b328e49cbf9580bb45b396d47f67217fa24a756,0x9a71df8e12c76003b5537ef27309e4b2478a3353fd3476a493),
    (0,0x725e3543d6e347955eff21d84354102bbe19679f5df9f30ebc,0x5e1c76be72c912d5ab93e80a0e0f2f664554234ea994b70559,0x2bee88b3a102d5075d099a5441025e3848ec5638523),
    (0x32f7ec197eb8b21e4d6e3baa50bc75b54de976ffef,0x1016c3370bf782df1a1f6fe74a17015a3d70010fb23,0x1eaa571e5de314ca2bdf0ce63ac4950eb5f7408eb41,0xea4d83be05647027458884fc1ce58770ac5bc21d1),
    (0x6d717160f90454a05b8a3dfb609a1bf84c9c77823,0x94d6b13066e757ab76c0392411704313b11773c65,0x61eb29ff5f4941284166d5451034203b4bcad9756,0xc785d04e5c83f060751dd75d65dc5bfb445131),
    (0xc785d04e5c83f060751dd75d65dc5bf24b7131,0xbe31bc995bf3885cc485bbd00365e31f06baa9,0x8ca22e482f85a304e8884dac177bbd86a48d52,0xabae5d6f59bac2de5d82a11ab5d3fa1003),
    (0,0x977d3f1abc4f2bd8e600028799d1a75d4c,0x3a07914af5bf05c4c254be96c073479037,0x36c8f70c5ee43eb39efb08c19ab1),
    (0,0x608108cd153013500ab4d7a22c6,0x1ecc011e8ff0af3a1bada7dd3c32,0x9d83eff4355f3273)] (by decide +kernel)
  · exact checked 2 0xc93160f72281b7890604081581c34aecacf0370a0e0828102 [(0x23f662cf6ce018648cc6ba37f69a8d8bff66495827d6e2c6aaaaaaaaaa9e08aaaa7,0x23f20b008d73118fc659e36dcb24f9c01d803751a25effc2b86c07886ecfbce7845,0xa7ff8d85e3e049cec3aeba0a0c57be1b3243e0dde918e24e1e2d3d4fd8cc009972,0xd042ce75550cc5dcadce8b527a220e511ad7f78f5ad9b9e33b09bf861e18d),
    (0xd042ce75550cc5dcadce8b527a220e511ad7f78f5ad9b9e33b09bf861e18c,0x1d824ab9744a63696dff983200a2f57f572bd1747b03681ce6f30373ef0ec,0x71ae88f2153f2cdef5e496679053396e2964e68222fa69d8923cb9e32dcef,0x38f5d3d15256a3848fcf770ffe6536208699880b72c914d5697a3c00c29),
    (0x20844a2849deaf9a69cd6b977aab1a2c091526872f0693d7045e995b046,0x201ba200a6b688290a83d28781f3310fbc870b729af93b0ba4e836512f6,0x6400004acf550dbf3f8d5cdccb639ea8ea4c0a7ca16b56202278875ae2,0x263dcbae16f60c27d2c28e33892b6cef4b4f62ffe80545dcd1),
    (0x1d4705730eff7316735eea193d5e6fe387d2505cbc1872fb64,0xc4b1955df9cb2ac9b8c6abef873c9fa447a810be58b86547c,0xffdfeb9eb932c747344408704493fd0881b802bbb51eaa230,0x131ee5d70b7b0613e9614719c0eab70db54f599cbace0c3951),
    (0x652700964448f977dbaa02528d8ad3a1f276011ef521056aa,0x21947b4bfcf909621a5c631aeb97db89b6c032433972b91b0,0x881a4aa9cc0d0edfe489246bdeeb67975296854de29b89cc8,0x8b0dcca41f471aa4bbe292040d91a71508af7b),
    (0x8b0dcca41f471aa4bbe292040d91a70c0fcf7b,0x1f60aa5469dfefcea235f9fbcde7aa28407f90,0x84d24d74255bc6c1f43654380e90bf31f34397,0x13842eafbc87bbe139d0158f2a69dfd32f279),
    (0,0xed8508cd29a2799fae91b716a1361278728,0x10e6b40a06f1f79021926e89a93321d84c42,0x5ed8d21b0dcf62c1d749eadae4245d9),
    (0,0x22f4e46d62554ff635b3171b8fec10a,0x2c58911e4676d1bbfe7ffb265c228ef,0x563f4a2d3de2528655550afd),
    (0,0x49a39caa641debb119d4417a,0xd698808be41b2ed706d720b,0xd2c5bfcd00d5a589bd),
    (0,0x4f281f6f1b66c489e4,0x5992f71ee190ff12ec,0x34a331ca5d)] (by decide +kernel)
  · exact checked 2 0x1868906c2038222041c11c18ab404b0302a301c7101506160828106 [(0x223d1600000,0x80f0e887ff32b7838304bba952d000d55ce5cac24415b7e455f90da4a12c6d50d54,0x80d3bbeea3969ed7f96e69db7c3a200df6fb8aac4e12a6ce39fd5c8e2de445b375e,0x67a049bac28aa9cd1453e2ad6397caf9471fa10a3ae1ddeba7f6b121de50b),
    (0x67a049bac28aa9cd1453e2ad6397caf9471fa10a3ae1ddeba7f6b0f098168,0x928cd46f094ccf224864d3ea2ef94d4a789c21bbee5800a7f3419d80de07,0x324fd5d5e8d2e18182da1d11e699d9eeed6f59879e0c110e81faaaf929e63,0x168cd534c8db51a15def3c6f19991387feffc12cc30b2bd3c34790c5),
    (0,0xe3edf767c5293dd972f6eb96cae412cd91ff52d3a33a183bcc5f3ac,0x943bc01a9a6624eecee747a8e8b009d916501389df74a3c8d951fef,0x1cec1efc7b71e6fc8c37dfe412628d80f8a649ae89e7e566fda1),
    (0xc4853d626dc747b3240d5a3f5c471aa880f09dc26cd00961d1,0x16528c234aea1b3327414fa14555a17a88785269795fd570f22d,0xd058b6190992f8087d486deaff986df465481408dc16d16fad1,0xc2493c786031b995e3ddfd60b7bcacf1454be0c0f4225653),
    (0,0x6e05ae52aba2dc23cd1723a8d19896d1f08f9df6cbb56503,0x17e4caefa506b23ce4c4041f3e75d507e4cb0e4c9cada79f,0x17fcd89788f7dfac91e328ab9efe49e394cdb779cfcd),
    (0,0x14297923e57c37a0f1ca47b46d10069f996d7719ee94,0x5b4f2076789ec44ac96911aeefd177f86b559c9d8d5,0x704695b9406edd60854eb2b846e64d5792c0e35),
    (0,0x49d317f63e1dc84cb8616577db56cad0825cb2,0x35afd9ef99b8563d57373be47927d226dd08449,0x46392a489a361859aed9efcae97b81),
    (0,0xe118a44bc32ef702a3531ae1e92d6,0x23e83493016520ae5dca178c37b9f7,0x1449811612efe921ca25),
    (0,0x12201d2dc0f47a49c1f6,0x1234038b7ee395aba215,0x2fde222ff1fcd)] (by decide +kernel)
  · exact checked 5 0x1861c1b85062141a0c1810605907ff53240c044834185820e043433c1b495789728c1a0c581031310786eb5af3a1540e7a283c10b02143600cd185efd4ed673c2f81df100e0818102 [(0xca200000,0x82633eef0321a7830bbd66b2d2684afa518b4ab1de4d4bbf14b12f6332359e3bd36c,0x874af3171190fc94a08b9719030ba1680cb25e282433bed7fc15c822f8e7e797e7b1,0x357740c53b25b307a2b16c3258ad4cb6de13755177e60988cf40b9a3394bf4bec73),
    (0,0x73968d050fc1d65af6e6a41e3118a310cde85f1fef7f2ee43c27afcb2b247e08f7,0xbfdb2ba8423deb58965302aa38268f35e560cfaf4ce53b9f437338f5bee74c18cf,0x3cd50d6463277ae9f7afb2dad8f2b007d2b39d1b1380639ef387838894cd301c7),
    (0,0x158ae40a56e06851864a4795dfede6aa3066dbefc24e60c2207e1226962bb95b,0xdf7e7a39696f1f32ba5bd53ae78e45e26207c5ca5d352b5379349716ea88ba60,0xf082ad88f1c891f208a4dcd4e51b6dd5623bb7a7c38fe7f36f94182261b84b),
    (0,0x337a17e835a737bd87fb629845db910d2d3ef336e896a7641ffa010369936b,0x2c49fef1ae1b17821a85567665f5410569efb645f905f0ae2d63ae15d3507f,0x7d1ecbecb8fb3683c4e8a824a6d25ae610f390acd34d8ea0566ed),
    (0,0x64d3948b9839866124ba37f01b0b40ad3a7b0091553f5c66b2aff,0xd99e34b394228ed934f91bd4b25b21a159cfbfc6effd4305e61c,0x12a623da829e99c3a828dcd62b03e8ef754eb76d123e54733),
    (0,0x216cacdf6d4a35f6c2081c078f0b25212af4e6f1b99fde57,0x4bcca5b2589573d3d71679972419f9096d48377715d700bd,0x141798748d22a8d560919d80881fd67ba88b5d9d7),
    (0,0x108c43a1eb996b94b63e525a9fbe3ca308383051d,0xdad38d6ee0b6f5c73b7bc30cedd9337d6e190810,0x2377be8933e288b87159ca526f1a408d3),
    (0,0x1596a0023b9d2dbc5d817d364a1de74e7,0x2df49802421f4259afcd2b120bbee2ec,0x64b72f4cca7c43aaa4a6311ee8c1d),
    (0,0x57d8ba361e7a919fcef3129fff83,0x33cc798914f81c9e1d86074089418,0xbf3d8f48eb3e850e5b4d5),
    (0,0xa917e68c9b016c80bab9a,0x62e718971fd93942b7324,0xc978b03bf7066c81fb)] (by decide +kernel)
  · exact checked 4 0x34ce301b080e081810604a06ae8f240c4283021413a0db2eff2f9a4503d0a2408181d0317944983b43834183022e2da0ea0020c11e91f660e0818102 [(0x195d0c2a0f5af266df3d469e454c583d733e7e5a12d2adac74ebae4632eac692d1ad1,0x194805ea901841e6688216b2e80fc1de2706332e3e9934bc47f5360af14238e18751c,0x10b0f76d3971fb60d93d196314ea8bfcd2ddf3a4e609a10f99d96cb9475ee6bffc33d,0x2f6c924752a92f563df03100a81852f7c08145df9df60352a8c34cbac2fa538ad),
    (0xca200000,0x1af66d1ec28e544ec5b3f3e9475bd7c444828b070eceeb495da29524efac5ed48,0x512f69c1c718e6d47497504f38e31fa0b7bb6fa0a0698cfdecedce23e6942e02,0xfcedb6d1b8dba7214a565aae2b2c65290dbe53eaeae1cb2bd7a6c9fe66716677),
    (0,0xc44fb0cd2bc5fa45b9fcf8d10924d73fbbc2714b5e41ecc3fd619e3c10b7e6ae,0xcbfb7ae82e4c4cfdc8d6ac7db1b552917cb4f3ce9a5514b256e9e7ebaefc137b,0x9dfff5015a07a5c2075edcc2e491cafec87712489e0e60632939d1f),
    (0,0x3ac12b60697a8960fe5a55820bd0cdb52b4879a8abae4603ae8c43c,0x98ce0e008a7de17a9ac97423bde014e8fe97a6cb6e863b19f20e5cc,0x1f18ed11cb94064cbd8f775c52eb9334c5544fe7e168cd11a23d),
    (1,0x495ccae3acb80463b7f7b43304fab2aa4d45cf99322409960d4,0xb404671399d817f38c79f37abe488f6663194075ddab245380d,0xbfb1120b82cc05bb6a7e66e787346f2bf12e59621fb8e5),
    (0xbfb1120b82cc05bb6a7e66e787346f2bf12e59621fb8e4,0x35c76e2f8007966bb09acc5c71a5e6e99fcc89dd770157,0x403483e940162355480174bb8f5d7c8a0307316a9b886,0x383e84574ae817fb2253bd64f86639edf1d8d1c2e79),
    (0,0x2b6e2c4149d1e4515877f4d5832537c459dedbfc08b,0xf1585fa55bc8867624aad955e305a5d7c9c78d3fc6,0x8220ffc316401692a3d16e00600fbe802e5),
    (0,0x14d74fdb3261657942508f1dd2cb99a33cd,0x265afea0bda82e9143384853c7db9aef5dc,0x67a83347d1af5e03cf),
    (0,0x45d6aac961af758901,0x3310d3582aca9a2cdd,0x27c00c486b76bb)] (by decide +kernel)
  · exact checked 3 0x1b21c1f4303a101a0c2c107021c0d00e0ec3a4c83610181050c10615134073d9e1c18850b041c0838230379b9220e0818102 [(0,0x4438285b506be3b5c82a6fbc080ffc8088da7a49c07a97ade94f1840198307dddae31e,0xe3e9d1b1966da83f8a61926b58e1e0a54d43644aa521e0c473d2551ab18f66a79a3e3,0x12a65e048738aa01d0b797cb1e84f53d8ef44b54c5d0cb6a8395d368ba903ef76d),
    (0x133609f776591491dea535b8b40e53a1fe2e6932aeb0aa1b1c438af58bb675293,0x1d5038bd914af3ef53c21adf9750a6859a49302d4a742fe93498b1af169f5ac62,0x5b212587bde2268ac48738fb8ad97e79ee3491b372181d600e041e8bd374e3a7d,0x130a457165abc8e8a4084be3835f6d9a21cb32be27ddea0da65),
    (0x492921a581434999141957c422ecbbda74acd4ac84bb976708,0xf0b7f53a33a4b42778b6b3490ed3c740a2cd08bf71186ef6aa,0x3d0926ee71f0ecf0310ce4385d66e536382fcf28c31469bca5,0x17857e63e1225a6f7ddd19b7df5d8b7eff3422457b6353d),
    (0x17857e63e1225a6f7ddd19b7df5d8b7eff3422457b6353c,0x6122a5b818eb82ea4401d83736bff697781c0ac243f95c,0xeab37313f85ded7f29a4c82af5e0fa80121111dd4b2145,0x9662f5c6bce4bc65efe8a939c50b4b48a3bcfd),
    (0,0x899182c80d6bb3b52ae32fd74b1091af4af56a,0x64ea6ac38f0843884630c0ed489f1982c93e44,0x84804eca33eab1cf454820d006517),
    (0,0x4138d1f144b7881e933d73eacfdf4,0x74939d3239e86627d9682b9be564b,0x41fbc10bdc49ddb21bf51679),
    (0,0x27fbdf0aa6032821a5a87867,0x418291e1bca62a444b70e786,0x126f3f7cd705b)] (by decide +kernel)
  · exact checked 3 0xdc283a101e0c58105044060b4247a101c115020a0620ce0090065440902061e60dccbae92b51560eb0e0f061d060e0818103 [(0,0x1b5c0803f6f3c298f80fd2acc50a704d685acbc846894506595c1f6add9de82f3db8dfe,0x275c8267f2cf5c6e22d8db7a86a3aa1b599ef94d6951a3959d278518445e705f1f9d586,0x36e735af31e955f4672a82a7dee6f737f58f508a1662f6ca6fbf66c524fcbde4702fd9),
    (1,0x382211cda8579028ecb5c86645dd58ca2a144651cecc185460ecbecd970d317b2e576,0x11b459c638ab2f56136715e11f14a9e1a54aaa155456f84934edb0be2de18874cb5111,0x4a3a65cbb9f51c269c91903a77aa86756b71b56db619657455a036c7ab8ebbe25),
    (0,0x2b09b899672b41340de069c974990435369e3771f739aaf500db4aee3926e1550,0x2db9f43e9e6042df5fc9f59ba88b8188e80136d7f510405709a137116a109e4c9,0x4cb820589a792b5f2367dfadcc5d4e0e074be8746e7374a4853d315644cead),
    (0,0xd78e5a2a91769663380b43848240fd3c49811733e6b04701aa94ab1195c90,0x29b76e944d253dec2c91499d2b7bab8405677b977a1785c7c9982a7de0e40b,0x76201956f51c34f857bb5ce9962eaae0defddae235319c3602e76a05),
    (0,0x6b1483b5c67edc780e636f0baecbefd147ca44f5337b8f6e5435d2ab,0x4feb8faa8619f0085a6d146e7acadc9ec36b230c3f467399ce017fdc,0x4ecf34b6f5e61489807f360bed73f00a0224a4a088d2e1f415),
    (0x223d1600000,0x37ad6f498fe3f57240a441a9a177c3718b5dc070038d81f5c2,0x28e1346aeee83d7001623ec187e34a041ca7d3091548c1f640,0x3c06c157390bfdc203ad5bbf20f70efb90efb),
    (0,0xee66b40cc4110da755d14c73b397d92a628b,0x46866440fddeccafb381014751e9d6e1f84b,0x88cd6901c113be5a68a8961cc4cc23337),
    (0,0x6535efdff36977239737f89303e9e74a1,0x56f523bc93adb22c681d3ecaf172a5db,0x164712683a47536f010d91f),
    (0,0x6df773f501ffbb4cc4ce4d,0xb21704bad34698088d4e21,0x31b68ca91f90bf37)] (by decide +kernel)
  · exact checked 2 0x62c4034183821604341141825091078351c260818102 [(0,0x53e781614ecc2fb05bc2bb6ce2fd7cd5e7a5f52c9c8a341c897f6b259af06fcf197cd8a,0x6e2a98af32bf4b4452e574380035340b7ae066a7f995b29c9a381e30d86163b59ba6dfc,0x98572875fbdfc5e10dde716b167501ebfa24172c72bd68d63b4785d8206fc66b7c81),
    (0x2b8ffb2a478959866e9290088a35ab92a9ce1697b5ea7dbb27b0ab722ba02dc32b9b,0x950f95418a0d5e7a359ee8a6d3a0b4048ce8bf102c7714af021f5227fdfa7e5a2304,0x8bf6861443cf1e0e4b9f02d168ee262f12250effa1416b875133028d174c30129e1a,0x19841971a55d0679fbdb166e3b1a98a219469a2704ed7fe501595b6bd7826c1),
    (0x19841971a55d0679fbdb166e3b1a98a219469a2704ed7fe501595b6ba63c31e,0x150c39c2529e5dfe7d4ade0662cb9cfd2d727bce3b4433117d696ed89973897,0x4b4097bc9b0bdff9b6d3a8b19f8bbf4c8e36a3082737b0318f4a8d946e96ec,0x1d3841f607de5ab31e141d1aa25d2e43e0a6dd0cf3f5438429a85be05f),
    (0x1d3841f607de5ab31e141d1aa25d2e43e0a6dd0cf3f5438429a5477cbc,0xee68c4984611bf4527eb2e076cd4560ead79c0b4733e7506a2b8562a2,0x1b24e93033ed67844bb60e4e91362e860bbd9b4a53e04e11ed3df7b0dc,0x1d131e8a05913e2cb2fb7ddcdd3e8c65e6e2a0c8c33d8c2655439),
    (0,0x1757e9541fbab0efd6d1a45ace730da1ae4a8c5f79ddd1ac00f40,0xa404748295819466803420e99b47febfc90896151d73993d309d,0x36f587f7b1d87708afb155548785937b973c2566ca51),
    (0,0x132a8e10bd58efe27a810ea20405b1abd45275ef68f4,0x1b0ff09466e637ede2a73e4b43c77d763ff82aed711f,0xb6897f6f02027e9c94eaeafeffd0c308d1e9b7),
    (0,0x67d10218270aa1e363652b0e0fcbcaf9bff5a2,0xaf645067a6635e167c9f9076235b05f791e1c0,0xccf4354241223d517ebc813ba8761f3a3e63),
    (0,0x46035519b7721e0961785b0798dbec32ef3a,0x432d01d1783940dfd197f1493dcaa1adc871,0x11a0d4ce69c682964587a93481),
    (0,0x10e1858f046d5167143f791761,0x33c3e2fe25587a998c8601dce,0xa6d871dfa6a8f6c5bd),
    (0,0x2f561111de911eceaa,0x1e5962e246c3e8f674,0x24362eafcb)] (by decide +kernel)
  · exact checked 3 0xdae281e8507040c08382483ee23220f88806c203c183020a17e0c5f58f8bd0f4c403c189020a06c0dc511e160818106 [(0,0x49d5618fa6431ac8e54c50787443866d0b86b2249840527d8d34802112ac12305cfc5028,0x4d266b25048d716c86fa4929a99cc794bec40c998abf276454b085a076cbfcdb935d11be,0x23129303cacd89eea4a6d333184cb1e208c293d4595a7fb130b7ab3a96255c2e8b9),
    (0x18206fc42ff23d971485dfcd437aa3e2954961fdba95af095f357526b5fd263f61e,0xc97ce6f0f993822ddfd61acbba0cab09893f2d03e78cc9997b67c4c4a0988bd8d1,0xe080fc56bb132346ac2aee204fee6336deb02ae5da24f08217aa54e55c38e2ee97,0x43e41362cdc600d62cd0b847ce4041969382a301ca8e61e1a1ac07fde5c0845d),
    (0x2096c25bdf000000,0x1795bf273bfdc80617d5f9a016c60baa4883a23144b235e147e41e2e99b61bdc,0x428db5132bf311e2467aca9a500ef26dc475054e17c0894b4c1dd3d599d8e2de,0x5eb3ad8c00ed0d6c4880eb7d0a3f82e95943f792230d72c2c5b08a3521),
    (0,0x331cf648f452becc81269600563c3707a89a9e215c48de17ab05045863,0x58d41e168cb9ef4959c2b6a66f2f2e8ffdd90342177f8b503fa4ea4233,0x3d4761a3b572ac977c9614286ad375fd3c25b84b7aed3010452471),
    (0x3d4761a3b572ac977c9614286ad375fd3c25b84b7aed30074c4471,0x2e72e8294fe6d8d0c2708059fe19cb7956da5c681b0fbed433f5fb,0xf98873c5d3aed59ed78554d4a92fd8882a6d307683c6db35d1414,0xc02e886a15709c7bf7c1a3b4b0acf41c237e4291cce9),
    (0x2ae2a8b31b8e8aa6fa9d8370f7dc7e1cf54c1a1de943,0xb247ee085b4df4b1c32664528b78e5ed4a4ae08723a,0x896cc6a366fe0dbd71ca1f5005d1e0ce8ff19ac23bb1,0x29276544b417a3d20b33265109e8b),
    (0,0xfc47df3340bbd1960b1651cfee55,0x2096804289351dc36fcc005907058,0x49299796957f5bf26090b72038ef),
    (0,0x3c1e925e698879c14d97ca029284,0xcb8c5b09e0be73770232abea4b4,0xf19739a46326106190b04a7),
    (0,0xc150616ec5bd922b3dc3b1b,0x681db99eb51f6e0b803f88e,0x7186ba46e2faf)] (by decide +kernel)
  · exact checked 3 0x1d3d180d060e0878113049071a4c097066141c10d02161600d86d76e41460c0fa381d61c1b080d060e0818103 [(0x1ff898c901366287c07870a3c5375ed506389399d17d80f7390e25e429ee0b184b449fdc5,0x9d9dd03e5655b511dca7ccee2963bfd7af3d786faa73afda4c0c7c4501e968e52eec68e33,0x4d4dfd7d867e33ccc83790f9a9376b209b9ff99970c5ca1dc0187641fefd56b785a0000b7,0x241e9ea95ef6c8603d080b46743dfe7636e64e1a0c2f5c58f53d3b590f9c484d2695),
    (0,0xf611ef1148606b6b0106b3d7fc1ea5154fe2d374e380552cdc0204cb59ae5370b1e,0x14ba8c975cde5ba0c2280730515d9dee586c5fb1ef56737b707020400e8220143bf5,0x1b48b826348699a7430977ea47848b55361feb8350eddc3961e62accd96d6d),
    (0x1b48b826348699a7430977ea47848b55361feb8350eddc3961e62accd96d6c,0x8498cffde98a3637417ae856d9c01eb5a1b4955d5b1031d600b76e4c80209,0x4d90b1e80f03b8511b64ca934d0ee98b8415994d668286596eff2e3ef66d1,0x54e4d02f7c3141cd9d3f795265533087facb50338fa7cadb7f821),
    (0,0x2a222bc42711baefb99601b0fdcb854c813fb3b9fca52e938ef42,0x51fdc3a381349cf810fc5829f7a453704863f57dbeef769cc2ccd,0x46a955008f5315bcc758acfb134c05bfb779c9cf6b673a45),
    (0,0x3ebb8d5f222a27c2735d1dd5564a4fcdc18301b71c0457e9,0x30a66de350ea6f9dd2091dc29522565e4f04bd8cc73d19cd,0x3423aabb80fcb3e34e7f4a353ef07476f8c1e457),
    (0,0x276785145f543f70b7f8a1e674109b3a383176de,0x937956918cbd6a3d546f249d1bd34ac98b708d,0x213a9e9983cbb5d753ec599123583ae4483eb),
    (0,0x6f489cd2abc0411a4c964d5ef9c489f68e95,0xc7918a6d769bd9a8033b889738b28eb0a623,0xfa2db3c2506c7d0247d8bd0728e26393),
    (0,0x1345919874190ea10101d39a95f46ae9,0x3f7ef29ea0a8157ea05081476c2a6b2c,0xa4b6892908c36dc9def02473e50f),
    (0,0x56a0ed8ac092e74e23ec7c786e06,0x7175a5b422f7671e6a6ba301827b,0x1a2ae07429d3329ba8b61a5),
    (0,0x16b0f7eef8035ece7e65f2d,0xbaa27557f3fd80c5b99fa0,0x60bdcc365af69ab7)] (by decide +kernel)
  · exact checked 4 0x66143c10d020a0640c020900704140828400380c349838206040c344190493cb7a141b85068307042408e02a0338a892dc28330a0d06160838107054066689240f060e0818103 [(0x48983bd42473a1f135920a6d34be2b7de7a120fcdbde0227ccceb2d857fed750fa9c71fbb3,0x629fad532a615e1851d8c69e71b1eeb339f4baeccf4568bc17458cc41263f3f7d34ba804c7,0x68a96682812578bd5b2dcb93bf1ecc02286b29b36cad52e1868aa4cc63d46baaa3e74dd69,0x12e453fa57620bca6041e9b9d76599f8efb97ac3fe7a4ff7ebfe6f6e4c5f6fd4c87c19ed),
    (0xe4d815f2994338df6090439509238ef6529d0c9c8193d4f6774f32ee0956498f0863d95,0x5a37af11f7d9f645e41b9a9aa8edc98224ee5121e1ed43144d21e11db32fb88c16aee3d,0xafe9144ad10f5c1e924515f3e6704d8721fdd9d0432bfdaef49d9f053bad77c5c0a1992,0x6890aee1bf0c07ee72b62169db3a78a86306096638ccbe1697bdd4e375d),
    (0,0x8767a2391156245cce0015a3c78c990f8b425eda6076ab714a45b51258,0x5ae78f0d456d0ea4bd711f06a1b6ce979440c46db6efb94fa6f5a6459b8,0x1e35886415549963dfee710abdf64bcfdd272d0cac9ed07661b),
    (0,0x830abc3432b2dde76c8fec0076c1691e4b6e3015ea436fce57,0x1df554fe8d98f202203023a16d8196f65773ca1b7ce076e81ff,0x2430e24bb5ab3c67b33663884285c8e2e7fc1a7),
    (0,0x1935f2ee2c7a44cbf5628188c6e3c8dd049d7fb,0x164a17e3eb3a02acfa07fcc92c8ab82ec009c23,0xd7766104399049da7e5212d95a8661e3fc8f5),
    (0,0x80aeaa2d250e019a7bd1594d408521eff2707,0x9290bfddc8f9ddebb29b3820235ce8e732b62,0x83b5806122829656e68c95f6a06155),
    (0,0x6a6bc9241a5cd1d4561371b3a8637a,0x57d105064af6d8bd96f51b34f7039c,0x384ba794221762a996a1dce4d1),
    (0,0x922cadd1b8f02882fc116bf3a,0x27111e19c3710fe62276b4a02,0x22b36c3f50b83187)] (by decide +kernel)
  · exact checked 3 0x183890690c0d8407040c08782d035b7fe502810209d06b6ffd2c0c9d16260828106 [(0x2ea515f9abd58b92a4e64d04198148a553aebb26238d4492c464e8a92dfb61b3b424f2c4a96,0xc8c323d3bbfbd37a2a256684243d8f21d30b9e0ecccbd7745fad971a3bc2cb02a5a1b7019b,0x2b1c5a28ce6223c972f2dd5ffe4e2a5bc42b51e7a9a022af549402d18d0f78aa96784879a41,0x883d6df27ffe59d8fe021f06ba2e7c7fcd93b6e06a59bc8e87ed038686ebda5e5a17f7),
    (0,0xe0365c90e0b531f749daaed9c8f91ac12ba3ec91f9d94df61e4807008f0b3eed1f5bb,0x2cf69a82cf772de0d1820b63441117cc5ce3ae13462f9f9171f76c30c2ae37fa3bb130,0xa600d01a0a5a72fff7e3d00fb2c9f7fe21b7bdd30aad2e412fa7ed474424219),
    (0,0x1e1d392bfceb48aa6edfbc4878199ae4df07d2c3dd4fa88edcc8764997fbc49,0x75ead619d4796b1bdf6978a92eb22be6a60d6f3151780f1fafc1343814e9375,0x40944b86280c142fe77dc20adc0f54ea449798eae256b926cd3),
    (0,0x19c282619fe17347ae2f5fc844825c9c6a70efb6d01bc25b87,0x3d6b316175ee7a69306813c5250bfb6c4b9a6cabbd3b3842653,0x95c3c67f6640b1e14e0df7d5de09ce4c96abeca8bab4d1),
    (0,0x852345597b3b71c644f17469395dc9bb45edaa3a13f476,0x578e80265b0b1026bf33bd37d411f501fab5cd3131410a,0x2e14da9d5a8a0f590453112dd8f683d5c71cdcdbfc00d),
    (0,0x2b87a802792a4fe81e41b7f90ab80ca23b02d081636e2,0x29dbb0d0b14bbce3e7b17eb138b8d903eb8f429fba20b,0x7881b6c263e6cfc62f311dba2d0ac49d7fbb),
    (0,0x631bb2a83f08220ab428ae63eae3c2de0080,0x18df918e8e517043936c99c2c3a995eab401,0x1673da268d7a4847d451dc56f55),
    (0,0x15f28a6f57d78f98162a7a3b23e,0xcb07bad37b1360d2fa7a0e03e1,0x26558e03555929d69f),
    (0,0xef6e9983b095aece4,0x1a827cc7836f91090d,0xfd9e193be5)] (by decide +kernel)
  · exact checked 2 0xde7c68385120ea181810705407b72a0bce03a3120d060e0858107 [(0x1aca62a372d5bfa2f1613802445a4eab28c000555bdcba8364623ed220a11a298d68c1e2fbcf,0xa8d5def0dccae8214bbfdd0ac87e23574c97ec052509a95a71f30f636552524f40c5218d291,0xa001ae1ca079c59f069cb77a8185c7b2d7c340da87e611cf7d79b03cc0a42df6ebacb117771,0xa97478644427a45e1c3071afa6e3ba1331e6620affed0e04b1ce4ad5b8fb4dd1e9e5057db),
    (0x29f6c543f84e8713ee13e91a579f815819aec659a775b6c09cf88c16433083d754cc398ee,0x15757a3a0c07cca167331914d7303f0e43bb5b6024ff618840ae22486e9e3cb536139499b,0x4bf67f3eef00de524b763daa361122982a5b702777f4e61ed7a172a38226bf189ab56847,0xe68ad4b479013d57465ae18bdd1c5a3e0dfdf9fa994a2e083b75cee6644106b204d),
    (0x31463a3,0x9cb0aa040d07c0f5bfc3634a33a3df7122a2c5a3dd75bd865300a2b5552b2212d1d,0x88152b643268aa349c0a6f6784abc927a63bc45bc92b2737562afa820db0c37c0a1,0x1568aa013465fc5d13000f006dae73de7bb0247c8f4db5712508189fa0092d15),
    (0,0x538966f553301632dc37a2664b6e0121fbfc0856e0fe72abb565985503a9c09,0x1476913cf014dcd31d4601e4927ba9d78fe75b94b7bc1c4ee8b2fcbebb3f8474,0x1c6ba01a559d4ddb62f6d23ae791f6c57e0164926e753d664b87c67bf9b),
    (0x1c6ba01a559d4ddb62f6d23ae791f6c57e0164926e753d664b879535bf8,0x1067c57f7a3ca0400327068168c0684e4f49a0e60eec8c44c077c01df04,0x88a94a83c54d04798a9ebcfd89245d7e35ff38d57e2938736b88dc0b89,0x6902ea06cf1e939795c82d822fe9740c1674714c05516badb),
    (0,0x51b47343eb54f02944c42ab43da9e575b0cea959bdb30d3ba,0x3bfa17b20ae8c573b7b63106b981c4968e65e351d12072d00,0x4aeccd13d2ed5880a739cd3aec1fa681874479e69),
    (0x2c9ad411e4f0994eeb26047d599cbf6f7a8b95bea,0x404368097f3cc5ffffe84b32078b28c5a93eaf7ea,0x1277d0409c36957b1d2050e16991d8edd2344f03e,0x1fc0888b659f3d90335c51d1fde582a7725),
    (0x1fc0888b659f3d90335c51d1fde55161382,0x1eff8449fb1dfb235d45fe8fb71c60bcf78,0xc49bed1d5dae247f44bdc91305a0b94144,0x283dda68c63e0be66d792612c15a3),
    (0x283dda68c63e0be66d7925e17b200,0x11985bc41c489ac899815b51b3bb6,0xab87eceeb15aaca5c4cc5127606f,0x12b7eef4a2531b5289f19),
    (1,0xde06085298b138a6b472,0xa37b286014edc92b613,0x2d9be9a13c61)] (by decide +kernel)
  · exact checked 4 0x38d120c5880690c0e8416040c1801e0665d84f034188e06c203020a1b20e0e21a10713bb006830b040c0818ab83107be94e3e775db8330a0d060e0838122 [(0x9617a74de9889f2cdaa2fca4b696377ec63c719caafee7c22a700839dc31b0413c3c0fb84a72,0x17997abe10ed45129cce10b20d6c4358628c2b5c366915f4fdcee50de9553dbd3ef73e115f1ea,0x183800cb65e68defe8e58799d834efdac30975529979870d2e045a2b75551a260c7e5e11e628,0x9051aacf61facfdc770a631c2eda1d5cb38139a3703e5e06f5a86a61c1fec6d1f),
    (0x313dd6607754264c158f0e4de990925fe4de2b86c7b965313f4edc70b31f571ab,0x4aa91ee4eb7266d9d5b23abcfa9df92ed66616824c7d2e63463428943d4bd58aa,0x6b59adc7a697d8ea3d4237a2057268fffdf4f088e422d22ae64d429d09ce41c0e,0x51619d3b5515c262e7b11c85e9c04849a76d4b68d852891c2bc8f236aff),
    (0x28ccc62f0a0251fcd692946b3fec365a321f8b203320de4c43a3c114aea,0x905eadde722c37d950d082ac715342134e801c7affa8d80f53ed806f3e,0x16cd7d16a22780fb94c3f9e6d158b1eb4d386a4705e575f0c548bf583db,0x3039d86f030369b5dea1d8038109a3b00df5777235deca98d2ceb855a5),
    (1,0x12d4de46adfd1c0f6f5542a13bcd3d6bdaf544bd0d85a60bc3db8e9e91,0x10cf186b06081b07417b319b99b607c388ddf19d0960ae19bfab35ba8,0x1b2e5a5558f4c42a03c59b1f20793fcb98379b1add4021f3601),
    (0x14332b9a4042d4859f1bafa67003a1d3c91841851197fb44c7,0x477b67393b71f66112768149e79bf49fa646c399d6be106803,0x149240ea6ae8b68511ae0f51be502920d58a33ec10dc7c1e871,0x16e1dafeffa0b643cd46cfe5b1d8012f4fa2e6102e5),
    (0,0x6cda974ec3d1caa589bb5ff1194dc19d4e6a37ea78,0x52f9f9b9099699a6988411a033261702786b466818,0x154349a298c0dc8a851b13debf4203231361),
    (0,0x538c2fe63beab488389191ff698b7d34e06,0x103d668b0f2887e4bc06e8692536e92f2244,0xc99a6e518266fba61c8d2a3484e1d85b),
    (0,0x149ea87b7e2f53d5205ea44e00ba2a3d,0x14291b56bb3de78837e1956630373fba,0x2fa7b211d95425bd292b1e811f8d4b),
    (0,0x2b5506e86d9c8fc73bc502a85892f3,0x1c1c1c1b61cfe5bafb71374836cbab,0x6b2e224bda921393d9874533),
    (0,0x323e892e183b4326bb2dc5d1,0x5f8127cf83478378c5fa8093,0x25eb3e5783715c2d9)] (by decide +kernel)
  · exact checked 5 0x65ac603a101810503b07d37c8030511a0fc2836101e0c1a0c181020d706d79eace0d1ab0604144c41b5e7ab38347580e082810519b0621b701a89d55803be201b080e0818103 [(0x1425d224600467f87dda7ae2587ed33bdb5b48dbb284a124bea5c782aaaaaaaaaaaaaaa7964704,0x338c2dc5c06e0fc7b1565e26d0052f43d1cfda2203d8d072c7c7f43700e5290bfaed6f4e1e71a,0x8303882481f6fa7e439a703a6c6e5ec955f6a9e04418cc4a7b737f96c833511655a9609504b28,0x1a84b33088e82f582c8ec7e8c372efdaf5481b7f1228d934389294edcd6a275793a7e5dd37f),
    (0,0x707058fb9a5a6c6fb5ac11843502d75061f3c989de3e9d268d98cb4f6518df1aaa43a5e3dd,0x120ca365d83aa5325428f27a20a6c72ede254c7836ba58bfded1ac04b55106c93303b8e0a30,0x51454a752a43212e24778976340fc79708171b24e4dd60276763494e546007931ecfc1),
    (0x36c6a8a02368c98946f03174e47b555609e6063c94e6f4985454c4c738ffd51e7d0170,0x372f0ecddc7ba72e6c3cbc71690e316c9ef6babee1942d607fd3716e5ab7356de78732,0x2fea99ff5f9ede789bc27f0a662353ca927bf7c3d31b441aec292568f082274e6672b0,0x207b63c4a0a7a63dd11608b376250ef4c7d2238aa5077abd8b2e756f41e883d),
    (0,0x8ab32b5c8e793e34d46b5e45acf2d57971704c85b8af5ecc0d3d351be0703e,0x119cd89dd57758eaef4eba66cd821b35c27edf1a797e1f79d7f7ef9e0cfc549,0x74a141123ea43639f01b0023ba01dac062403932f91289923700969f),
    (0,0x7427170102e542990e06cf6fe7f0d73b370e059e0ed5cf2e76180118,0x662920eec3383290dceaf6d1d636b21993e7daf7a840e397321ad6b5,0x5bd010ad3cea7725b97a18afc320fbce09c5f10652674969),
    (0,0x430ba29559d35d40dceb124ecf671c7be6106f3b5bd47b46,0x563a346348512f5b6dbc309fe5a80cbf635a529883fc1ae,0x25cee73f2ff526003f72f5d1d764afff7a4682ae43),
    (0,0x94d09b41595d15a51e1f0d7f67a112ee89826c9ab,0x1dc53e746e876d1534df038eb2f04a6c795bcae347,0xd6b5eab876e90a7b44e06ce47a8829),
    (0,0x63dfcd1f8f2591de172bf98e9b4acc,0xaefacb51c8ab1a8610a5a4f52fe1ac,0x11793ecf482d029af9e0d68765),
    (0,0x64511a29314048a4045cc8e2d,0x10b8a589b1c98666a496c92c19,0x17472ab8528a6d11754f),
    (0,0x75c6b6a77724d53e31b,0x86fa24d1e381f70b8cb,0x1ea395dc570148d7)] (by decide +kernel)
  · exact checked 5 0x368e8e0604080b01b4763c1811106a06d1dc803021a1520da3bc8834e201861c194305020424a0c7403b6a3a981e2c503511215060e0828102 [(0,0x814be08f7cb44a6afcb2153c3964a98ed80c67a1e8cb55c68138f9f115d0512b4940327e18955f,0xa6fcd9eba93a7381e474208ef70908db6a41c98014780989be3ed9bcb9e4a435d1558d9c6958fe,0x11aa807ed55d1edbb43e2190ecc93b6fa0a43b4fa7e4bcd00ec41dd96d6d2185434b83d0c77b),
    (0,0x558b8da1695128bac59dddeaeb0b32544929f1b42f348d094aff77e0653d0cd8d7c27ef3e12,0x4f7228cee808d3699f72f8035510c49fc0cc471e462762045804f898ed8c4681cab2b26dcdb,0x28be4654f300472b2327827572d268ca188ae980747d0cc534f272fb5c31a06242b787c39d),
    (0,0x22f553c0392b2fa9aa4d5704283012782873abf5d87ff8118ea13be9277232197245bd7b04,0x91ab95514f5c5ea5d17ab9db0c3b2f4edf68b61512c66687a1dd1c5ab9ee4defb01826c0a,0xaafcf4cd6d1e8b32efdc5e40d5490fe738d582225b5f13009b7cd6f536e6666780cd5223),
    (0x8f2d964d5a7ee471eae9938ba5a0ed1cf5636be3bc71227d720ba04c3d9abf69b79d7d9d,0x92cbdce3c4a7af72d1fbfd6fa9fe5262235d5421fcef5f77542921a59ef3038b4d633571,0x603d21c58da522368ee74055cef87126c72d7ce0f2d5b1c1e43a32833cff24cea704d1af,0x83cdc43dbe2e441f41793ce643c9a4fe1abece5d4df018680af4a3c3e93841),
    (0x1d8f52cc58641454be936b1260342ac000c68c72433e9eb734536c3c803633,0x6c6efe3aa5ddbd31df95c67f53773644cccbdc66d07e87ef5eadbbed35ae6a,0x1ccd8306c4d9dd7aaee52eb9d0355e0e6e8f4ea4af46c8ec628b45b5b794ec,0x3e5c0c8e8d04d30d7707d2847a42dda6f74c40428bab84f00236b781),
    (0x3e5c0c8e8d04d30d7707d2847a42dda6f74c40428bab84eff93dd781,0x12c5a68c1654e336124a8ada7d433b1c8a0b775fe3c9c4a033458a14,0x15b0b712c8e4c91061add694950eec9511b2e7d835277efe0527bfb5,0x16a0c425f00a75963670c936c8c2372c7c3353e455bfa86af573),
    (0x16a0c425f00a75963670c936c8c2372c7c3353e455bf9f721573,0xc064ab0aac39acb34e515db50a0d7fb09632e98416167e37e0f,0xd5574a4b215766c214d230b54cd089679da21487048913572a3,0x293c83f0732012201ed7e741141e61f3e552211b0ffd3c9),
    (0,0x1b0d032e84d91b78b57bea961e77bf683317bd1ea3d0fb3,0x1011d9b4c7903b0162e517733cf6156aac15aa4fb67aa1a,0x96b77050111d776a76ca7082bea79c2319bad01),
    (0,0x18fb357876f8da9f2d74a518d052f3ccc91b864,0x54993fd8937b5bfd9ca7bbcd2dfdbeedca5c33a,0x5fc6299b0ceaf1daabe497075b1057b7),
    (0,0xf162d9867d94c1c6c949ec1f5d85956,0x447dc2b702b3905eb9d8298dc6a3ddab,0x130051fb97ebb4c0461e7da175),
    (0,0x904c33f81f919ec1c7599aa96,0x500456dc75b78bd5c4640b734,0x1b61e008f615ca24c98de5),
    (0,0xf0ef8b064be5fd3b1a5c4,0xd35a217c2bf64bd5eeb07,0xc2b6fca113082215)] (by decide +kernel)
  · exact checked 5 0x79e241e0c1c103020608c0cbf71e0d8407830b040c08285a039b4747321408107e039b47474d835431a0e082810216f0733cbabfd8aab06624603f0a0d060e083810d [(0x7fd74a1af999e3ca2c0f32ea42f63b5e0c3de0d1ca7076ffe76ec36fd2aaaaa8a13e84ecbaaaaab,0x60275f806cdce9a3061884a5b22585ab565a011ba98f094edc47be281126c49ece80971b6058cca,0x5d5bddf37ec0c0b61f0a7152fb8fba5a5ac94184da3b6ad302899f86368f09e2fa9da63b7da8098,0x7fea3ee1ab2b3180d21655197f6d8daa3aa7f215dbf121d34f4854d5b6ca5df99bd97fcd73),
    (0,0xa069045d181d5b67f3e4f501aadd5a0c6fc2415308df6cd9f34f7a4ee02db4d47e4b5d75f,0x6839a48cc824ce5f2b72c6a8e056c61ced6ea4f73b2ef2731a539d958bb3f7a33a2cb32817,0xccd04a621418ce04af9409abfadc8cb0ffc54c653cbc19e1a5f5e7d87e584c4921bd),
    (0x6feae2e3ae8a78ce0e0700f6ca0e2dbb37a06ca807246102f5c6db76b343a2988139,0x8d91ac35930ef18321705475826a9b1dc84d10605d0e35d68eadba6afed64a0fc40a,0x830bd13a007bb20707b867949460fd56020134b62698d8aadfe4cc3dd903af1d8363,0x4c5eb2e422a0a68b26068f2bc41d55f8e03cf0b815a87135525ab969),
    (0xba45fe8da9cbb6de33eebc3263f231d651daa398c0e89edcb1efa9,0x13f302df5bcc4cea49c36cd7c32aa434b19950244857048518ef2a28,0x34d7e51f5d2c69b547665bad39665edecfaf60df0fb5cbdbf57ad59a,0x4612fe10a3e6e7b97be4fc7c92eaa7638b40ede218e9442e1fcbf),
    (0,0x43a83c5a8d9d9517f47c50b691bbdc9538ba2b5af370b6135b61b,0x1a479f3d26596f7cb0e4a425807cb07acb14bb3a638adce7a758d,0x44c8997c739807ad4e5204a562af692bd90265),
    (0x19605f164f9524886db5dbc57de53bb76a6dba,0x11541ac64d3a132a5bde4f844a9d1c0560b77,0x2af9eebbe91be9b9e71d0ee77e2c1b0691caf9,0x13016c4f640ec20192de89a4a1),
    (1,0x103a6482838b8e6b35cb083e31,0x963b46ff2e5b929166612692b,0x2b5832e18866249ef6a285),
    (1,0x61ded4f165753dcace4ab,0x26cbaffaf936a356240151,0x3776a0c4e6353ce69)] (by decide +kernel)
  · exact checked 6 0xed0e0c4283c183020a08e0e5571e0c42834183821604382d81c9e352138160818102110078c7ef14d005820604145b81ff83b3dd7480fc28330a0c4283021a3ee0ce1404a4384b7660f060e0818103 [(0x1c29c07cd598855a3142ff523b16fa6975882aa8434a30ee7a9b77ab5e6a0e5281634c7a87ba9022,0x9736498e71e55225868a1b205c02c736552b56d7bbce103386f94eeaa566ff1fc38b1249a6a15fb,0x27e6d1adba504a9084bed1a0e630b475d3380741aff96812ff8ef2a897b123ca62cdb7407f821f74,0x59eeba49912cb6c2bf9f756b251fff93ae2331bb3de1a927b4a379f6ae3c1633d2d896e3),
    (0,0x562a6551f12f1aff937990ce4ae4896eebb0190544b2da5b8930816b159ab8d1dd6e0a2,0x364be678e4534bc623f0d744a71877fa30248301c4e7c5f45c00ce05d262a9a2d907083a,0x77e8f86216e64903aa29f1e4317fff6f92db2a780aa0d7d4451abef46d46dcfbf03e76b),
    (0,0x6eaa3cf4ec65bef7c051fcb1059d502193c77fd2c64391a729fd2982f5bc13f4145628f,0x214510e4dc4b618b3e61be3617c6c8e83f137af53ca5a1b5d22b4224e0aa4e8afd23da8,0x9ac9b0926303d27ec9c21404fd4ff71f864f11a6ff08be15ddf135992e9425a952d),
    (0,0x9517719eb3fd8fdbd5808773fc698f9a49f53114e0a2be09616535bfd962d43030,0x781d45da33bba88398af15bb7c1b290734aec17b780eb45175664d2c2b938912e28,0x33989030cbabf0d4edeb5c01a9c5525fd5acfc512aa9e4a6d0a6ab84db1b939451),
    (0,0x615db450ba62d8da31a1885502b520fc0ab8f8e6bbb5c3f0a3025a24c0a910703,0x1b3ec32757318b84817c2043659986ef7d1a39c9a8a3228b9123515c765307ab,0x9c37d2163306d6915e0ad1cd88d90c6f52b9dd78df92b3d4ad0cb361),
    (0,0x5e0c30da066bfcd24b5468c360af00309011571b6b22d7f2420d9ee,0x76273d27bc9052587e5b9c1872ead167ea90c413feb3614c1ba143d5,0x901cbd3c7c23cd353d28785da77fce350b6122ad3),
    (0,0x4cca5a0ec0d48a5bb3525d6e826b610cef593d7a5,0x29a3c716082c2436d5f3e61c783945f7a81c3fb7b,0xf3885f3fd567f81b06e1134545baab),
    (0,0xe82cb3492f56d6ab36aa46bc5bdeb,0x1a5c270a1223db98c07e8595fe31d0,0x13f9cbef40d5432f017902874017),
    (0,0x13aaac8e0f0d21f8a90b32652fc8,0x11fc212d8ae3d6665007ab6fe005,0x1651e823b9554203fad7c59d),
    (0,0xce51d210ba551acb24b5b95,0x117498f6384006c32af0a8f6,0x5e006e168f6f6ec2ae15),
    (0,0x46d821768d65072c7394,0x49ff8a5c86fc60a3694e,0x6de21c28677f82423),
    (0,0x330de8fce0885963c,0x3be4df5fdb639146b,0xccf48c2f13c607)] (by decide +kernel)
  · exact checked 5 0x19f68d0650c0d061c08182703ccc8a4b83418502041480c7ff59a9c079e24198507040c08189303cfe3503a61d58341838206040867c1d9728d9b5dd3600ee6281b080e0818102 [(0,0x15f90ec64306ca5dfcef35c36f626c1541f4c0f96d5ae80db42e4aaa9fdeb403ee168ef0f85f9d753,0x10c2caffef4117a70df792b1c4ca5279d9c421272e889fa7bb925a1a0028857d44e94dcdac0c6e877,0x5d639e97adee3684f5880f1be90a46a6cb14f0b47a41d51610fec30adb01eb660e2f4a31cc0c7),
    (0x8b9dbf9c6cd3d3bcb6410852a063f1cc905d8082789bc6d17ebec1793518ffc16f5f3aca4abf,0x10fa6606552f1fb0f8d8d9f7c6d3b371109abf703dc44819801308ca81ae754e9ff2563f6d137,0x1ebb1d3b9c40935480d10aa1cdb6675b7fe367b8a3104f61cc43307faf948ead419969bcf87,0x24e157ce1d64aff095173967550524e298aa2ec037d79fca5a2b24924837265e4027494d4d),
    (0,0x1b0e2e1eb014bdedbec8da6f5ad46a0e0ad2dd55f937bc2edaa51f1114a20b3ed93959f641,0x56c9cc44814e2e3032022d430f79204deab5cd5ad074f173ecfccd2cbf223f52011653a0,0xda4ab35a5db63a38cb938f55e1727981870d77467be438c54d4b6e6ae3501221),
    (0x8b6fa132b8f109e0da9f6611f99c6716f6992b91ffc8fbbbd8e32c092aeeded9,0xd46392e3be65feefede454f84faa8cabab2f9aebf4984ef2eb34ad385701f130,0xcbbbc416774a2484c461f4a6cb8d246d06c08028a7f7b19158768d955fd6654a,0x2a351d43be973f137d360dcaff81a37b99f15036e3777d0b1588f7f5bf4e07),
    (0,0x27d6559f091953ac1c0e405f12661461a13daac6460ef001c8a0b4b50bd558,0x1bac3cbc0ce5aa1d17bb81d6ab4e5cde8ffeaddf560517f5b1116f6576e352,0xab827f0b26f8dfcd297e2febacb973eb2f58bb5b8c5b69d866d0bfec6ff1),
    (1,0x3d464411d36c6819b97b98fad6ab6f458f4d2295bdd6dff63925f0ad1885,0x89e702cdcdb3eb3cb1147602479e11854fe694e9c203a88a081d43e0c7f8,0xcc93d6d31353142095913a55bd7fcc912dd0937a7bf43d9a99b94d),
    (0xcc93d6d31353142095913a55bd7fcc912dd0937a7bf43d9a99b94c,0x9960ffbb3470ae5f0499384d55d917a73fef77094291017a553c3f,0xbd456c580f8ae33218413162b4b6cedb40e85d4bf940ca32683db1,0x2cbe3e1343530482ea94c5c97c0561cacc1d3b50d074d83f859),
    (0x2cbe3e1343530482ea94c5c97c0561cacc1d3b50d07448b1859,0x23673975faed6e142867b1696b5fc06d729d30f640a75f69816,0x2774bf0e103beb94675b6df9676cf5ee1698f3ee34489f61f31,0x4ff8a446d35ee602eb40f498c6a3c3f82409d4ca4428c3),
    (0x34248a9d6a15934389411d2cb7940105ea41441d26c8c8,0x204412215599605ea61abc1ce6c3894422f703ed35fa01,0x13b4572604479254339d2d7d29400a9ebd33da833df49e,0xe8c80d7c43860746bb0670f026919a3d3f1a7393),
    (0xe8c80d7c43860746bb0670f026919a3d36219393,0xe4e2bd1cbe476a76c6367d287d5141702d5bb1c6,0x7fa47653625b5bafa3fe4c2665459ba42481b3bd,0x17f00f4ece720cd38c8cd7f612f4109d1161),
    (0x4e9f7f78bce35d0a6f047b68b2b223fa16a,0x13692cd9e07b1a163b8d70bf6aa34380f3cc,0x7a4d66db691540a33e4c014036c4e84ebd5,0x264ce54ae3e9ae1f46549b22a784b638bc9),
    (1,0x1e3936a768004e3010b3c0ae5d971f2efda,0x1e893e94905a6afcfbf4d4a5c16ec01acd,0x17cd275d69be5d08c4a652adfa95),
    (0x17cd275d69be5d08c4a652adfa94,0x131f065caf86ac931d67a1ac0b02,0x495fda2bf3e4a7bd16bfa860bf6,0x5e829fb4a0ebe4d90ae989),
    (0,0x323ae201fdf357f51d0db1,0x1fddab6cda1325f5a7d4a3,0xc15d93d896f0efd3)] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a5 : ∀ x ∈ ([9609643,9709607,9809649,9910011,10009723,10110229,10210053,10310217,10410213,10510419,10610517,10710831,10810953,10911047,11011007,11111111,11210543,11309931,11410919] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 2 0x6b0c0e840f040c08282203d7ac783ac383486066141b080e0858105 [(0x6bb9cb0eb644d587bdbcfda21b4db4f6a135ddca0883d33dc71c48b265c86706d586ef6fe6f71e2dd,0x184ea39ee915aeb2c6caa3c0bc2098bf2231917e0860bc5ed081f47d3a87f16561f29f89418a739eb8,0x1b556b9627475fa37a739faa90d3b28e5d6d1be4f8c9bc0ed751cfe368986acca697810a415b291f8d,0xf232df89acff5cd9cd34be67c674804933cf19e0dd461af0145a2efb16624937702d32238e88d15e1),
    (0,0x28db84d02bbb5bb348b20e1bfee4cce9fb18badc0b31deeadd1d7e1ba0e35978e7b2a522fcc6da960,0x397fed3e391522df6c351b75697b612a1c4767d68704d608b7525c5cbb0cd596509c5f6f1c4b08b5,0x621c34222ede66c5cc1ae6a5b8cd9f02e0b08532ca7345d33919d8dbc0bdd46f16c76537db3f),
    (0,0x5b51ba7e486681f159228f9317e3567a23fc7dd77d3a13277c14a5d4795c52487817f7125ab2,0x490b6ab1a6d29f1a445417a93b02aabf91f50190685c67f5044f0263de052f2609d56f1a4d5c,0x12b009ee214eef011aafca68b57c7fcfc94631f7dc09c4df4d478b7be56f4e895a86ac49691),
    (0x2a06f23120c038317236493606f427d16b65df729aabda81009e067d7f5d18b183c8799e7c,0x2fbe3bd759115d12cd03d4b1ba6f82079a0d35f3923a26ddee8628b169ffbce8d9fcff09d5,0x5dab99f82fc659d65595acbae972fcf68d7cde5a26904b54ee013fec3ddd6714998a20027a,0x1ea9d7f05ff4a0a03ec5dbea6079960121a939fca32f596b8c13027849befd7ed),
    (0,0xca8a6e3147460dc98131e1f5e3f340309623ac95c5eaa73bc68c571d58fa2f0d,0x11508bad91e5b4687d7f13f34d288e732e9d4966f6c9ae57279eb36a772cb6582,0x19488c795fcd67eb8a34e8131881af44d711ac9870faacd70774d1ec51),
    (0,0x15cc43b95cf714f09a56cabf9f360c1b63c9dbc70890a077a5fe162fae,0xfdb501b02c40c90b3825e65032290b3680096ac64db08d90cf5a37447,0x46456cab8d3dfd7cee80c11795ee2ef298d0076d3e89),
    (0,0x3a32f36826a0ce586107b40afbecd5e2784b82d39073,0x25194377d27ffa443f92d466f0d3e1e31a8bb9c2a699,0x35803260e11138924b0c68a866116f90d16dd01d),
    (0,0x2a0aeff5de3d50ba7f28b31a5f549366987dd973,0x29fd82276c933a6784661007935a56651e4e5ba7,0x13213af6fa2fe74a6c8d2d957ce9e05),
    (0,0x75f31c445969bb6e7ca3fb298ec53,0x22741c86c4c3dadfc46047805e9593,0x63661203b3e1a31cf),
    (0,0x104eb17661d9a53fa,0x307068a19a1f2cb2c,0x26aa67bda61)] (by decide +kernel)
  · exact checked 4 0x66142c111020a0640d580900ac205820a04082441b5dbd053997100dc283c183020a0900def7900704140810ae0394c73307a015783bb120e0818105 [(0xf56e12cbddd46d296a0c5da809c1e9baad3489a0bf12d135ff1aa4c3ec78294be88cf7bb147b46885f,0xb565cf1a80ca848b4247327ac9d07e17b71c8843a1416e5500771fba1b0c86dd07e06643b215ff17b5,0xf260e175d4691dd86926d59fce9c0529e59ab12af1b8f5c3ff8ab01082fd9145de6bd89241dcc15d4,0x16c64a8f4dc8eb4ce7b6b5332f035ee0dc08f6f114e56cc4ccd7d6250eaade475f0e08db99ed84d),
    (0x31463a3,0x9e5d206ad7b8f5cc3662a5a7bf59b551f6ba233215b83294b0541e6da1dfb84818d07af6c1afbf,0xe4ba38fa75340b88983550a421bbbfdff6e6e43b9f27d4af496cc36e5a584256bd45d30476281d,0x82f8c77702725eff8b5677f085c81595b376db2163d73b78c318b41f842cd9312fb1829bf1),
    (0,0x5da0aed1fc78f836b3d5766d4b41a1da2577c67a7f1b74ff3680996328ce5fe36f15b5ec09,0x1810b616518bb21e49b18eb7be66f4122ca883c72db625607f301d4319c6650e9e2174345b,0xec88db5d7a4296cc285788b1ee72d542bbc2463e96a1225e1c2fb96d89be442355457bb),
    (0xec88db5d7a4296cc285788b1ee72d542bbc2463e96a1225e1c2fb96d89be21e63f457bb,0xb05522934d6485d0d5c32f786e381babe0c9ec10ba85f4a1ac77037de2ee9a55f08daad,0xbc8ef49f862e3e340156a31f11865fb726f0bbafe124cea1d00764de8a055b9b76dba83,0x20cbba4bcb685baeff75f843d0422bd1b1e8d7f063f6be7d28c7c742c1ce339),
    (0,0x1860d56d79b0fbc5c6572b636e5f7c594b1b7b44c3c2ddcab7f3e2b9a61c4e0,0x10d56d45f5bfed8b858125a1fc1661b1decca1f037779ebc8562d983fc31196,0x459fd1b52f3a5eff5526a707874534f1885ee84258bd3c18df55537af9),
    (0,0xaafff273710a1e4289ad6892b8234e7c1c2d4b2bf219d785e2b3ee67f,0x150636e5a0caf4d738c33b6af23f6a541a69607cc37951e774fb80d596,0x173545e70fbe1faa71b78d02826c64474449079945f4578c5254246133),
    (0,0x156e7e333287413e46933afe4addea28383f38e45f3cc93b428805de58,0xefe137c954a7c56b47e0849b3369997bb7065bda25705e47d7d2ddc57,0x2db6e70e25e35be1d207bf92344f49d21e710f0ac39b67277f6503),
    (0x2db6e70e25e35be1d207bf92344f49d21e710f0ac39b671e868503,0x13bc429abced72d47e077a81c31e5ce0ba3ea969af878791d0c451,0x4463300b9ef025dba080ece6f1da3431d3d522b06f8193c4ef017,0x2af754fe6077b3c244dfeccc9daf8e077f4a8f924d6cd0f4c33),
    (0x2af754fe6077b3c244dfeccc9daf8e077f4a8f924d6c9fae890,0x1e5088488a86f724f40a83c9a1aab952384f2eb6e6866cf4bfd,0x1821ba2c686e483c86efd9366be1f0dd40901ba394a3a752b48,0x9cdb22f96911fa247c088cc253b8eb48b42341),
    (0,0x7e494fbdc5d149e3b3b83615e8f64b23705747,0x63ffe9f930e7dfdba4e5e73e6672e95fdad876,0x3dcd9774bd2df5ec0730f73b27f),
    (0,0x28af59b0e4831c90ae84431877,0xf93f6f44d5a83a2ccfa9d8bfc8,0x41aaf0ff54b03eb)] (by decide +kernel)
  · exact checked 2 0xc9448370a0d060c08382483073f220e4ea381b08160818102 [(0x70e0eedc7cc992675ac5476bf74e613787d556e77902145f177f126d0be491c1aab348a0bfa3ec2a4ff,0x279f0151b7af2502f7e11894703aea84919a6d186e67ab261e68fca5989e51f727a2f4f34a05bb43039,0xba03507a45974f67db74a78090e6dcbfb431e47d0856438cacac5ecc93c31a5991c72c177a2589fe927,0x700a18fe8b455e769d00fd72f7a09baf86fddef7ee5621351aff5f53107cb7b0dd98c95f25f169),
    (0x167cbb7f20d03b74dcca708a900077bc255c7077bb6c0c0167bac9be9cf3f44191326c68adc32,0x272229634ec64335ad259f4ba3e83f85a63d597308dc1af346e5e40eecd9dea069e0cfbd177eb6,0x2cb3b72ef64f4826d2ce7f0721fa4741da818406690819d4635fb7b592420bfbca370795acd31a,0x2271456a380f1c05b038598738d3501d93e7cdee24d782388d3a9d3265af12ccd4592a4e87),
    (0x2271456a380f1c05b038598738d3501d93e7cdee24d782388d3a9d24a1ef1b7efa8b8a4e87,0x94eb6c9c02e1a48855a52f13650183257edccad1c5a8b79598a08174594f7be9c325fd754,0x154a2b638a4634392d97141d22c76c0cf841ffefa243d4397682e213ebe8e9cb1e32d09fc5,0x14fa57460ff2aac81e4876c93463511d659e7b45b868d015f3990034f74802515e395c5),
    (0,0x8cadcc5c120e01c463c55c8e567b4a902510bc5a0e7ebdc3531d002f6e56dbcf633ddf,0xfc674b2bf0c80d32ef66dbb28ad0ae375297b0cac885c2fcd1ccf33869e3be7c129384,0x106c4db80638e3a5477693cbb525d3774ec6f00978bfa2deb1317dd6cd13a799b373),
    (0x106c4db80638e3a5477693cbb525d3774ec6f00978bfa2deb1317dd6cd12dd79b373,0xaabaf01c84bac2d4fbf526b3c5f5f0190a2b2e40d2b56e18ce08659ca0eda58c73e,0x97133c94412356af2bb8a22dbd49ce2e36b4cfbaa27262b111fd3a0d679e96d324d,0x358801b591591f288843ed94826d481c33464bbecda108d43cbe7d613f31b3),
    (0x358801b591591f288843ed94826d481c33464bbecda108d43cbe7d5e2ace10,0xadb7ee7f7755bf000972c62287b54e7290e10195888a8f1f7e3944b08c154,0x30480fdc04a6aea7dd2a031da670d6765c68a4ac19fe734a02e296bb659ea9,0x11d507bb3be90e35cf1eca0fd3812d2b3cf9f325d1fe9a32e2ad0e698c7),
    (0x11d507bb3be90e35cf1eca0fd3812d2b3cf9f325d1fe9a32e2a06c698c7,0x5265ae18922a8edae9bcc7430f0208b75f1f1d01b5ae27581d297b651b,0x157b2419d4501141b27fcdf5776c5a797a8586199f37eb163627802275,0x477af61e568f51d1a063124062d0ecdc5355be1a19eadb1ced),
    (0x455e731eb77a32106ebe8c3d1a543ee703c7ec76ce3e06df96,0x2b5b9f9d291a420d959da59150a9d5adab1f8a75dfc3629974,0xb1f71ccc9e3861c5aa63a42e5bd00f0bdc2eb57edec699ad6,0xaf932ee978bb2bb48281fc3cdcddf5cf16e0c8cb739),
    (0x393d912202510e8f8250f2b1b77ade665f60d52fda5,0x44329ecb905624b5e71680f221d50276dba1bf3f480,0x84fe66e672a69678dc90f225883c993ce45e8ef546e,0x142c6995535a0873363fb6442e3f782b8ec05),
    (0x142c6995535a0873363fb6442e3f782b8ec04,0x1361207c31cc68057ad1b34566b1b71205e7a,0x9caf258eeb49856a3338496d552bbbf44fcf,0x26fa08daf41efa1b75a3e7cb73eefac481),
    (0,0x23e20af29a2185de1f2b411abc006cda64,0x107ca868e8d075f3508b7b1cabd29cc30a,0x1dc8071399d023470b5884bf08ed19),
    (0x1dc8071399d023470b5884b6100d19,0x11d9fbacc87799630b3fe15f21804f,0x822d1648237d5934997205a39e75a,0x1dc8071399d0234f86c04ec3e0041),
    (0,0xd6b6e92ee1e8cc3ffb1a96554a0a,0xb76a3ac9227ffc75fdd3a232bcde,0x18fa774a67061e81f49),
    (0,0x6cb1e8f0cf0f66acc9,0x6c30adc4d7d719c5c5,0x2821460b03)] (by decide +kernel)
  · exact checked 3 0x7178b0624403486070414081030039707bd4d83a101c107020a1940fc045ba99460f060d060e0828102 [(0x1e7acb3ea29b2587bd41dd480213eb3cad1642372c251c7e6fb9184d991aaaaaaaaaaaaaaaaaaaaaaaa4,0x2efb794fb7f9a7efa2484336edcfa64c3e3dd59d7ebf55e237d047eabdc7d99a28eb4d70f411cf44080,0x194b909b51992188943abe7910882e5ad7fe887419a6c771b76161ec5837a013979cc7b3cc38df19f254,0xe321ab4052ef90ed518fec133b7e635ed9fa3f86bcc059c8daea63935df54e0e3edbc6aefece0d),
    (0,0x3f792e39f16887bb81b7b5ec908f8747f6842664ddd6265f3066376eb110beb379309edeb81570,0xc7c3b05d3c565621514a2d2696dbbf2291ba6a3bcb6c047cb60c60081da49d00ed608859898a85,0x471c649a45262d294c58c74f71fedb62433c1a4762a1a74f4e5c0a49e66069d12f2479e14f),
    (0,0x3517196523a9d09fc8a1332ed31a309770d998192593fbfde67840c561a35bb43080ab354c,0x139b4eaeb301dd15ae0b0e333da03296db07628317b2b04f13cd8655df4b99dff533393c42,0x5e5f672fb731d6920bef59dd63ff7ebcc12fda43202328e6a1b1dea9933e9b675),
    (0,0x3a801b570bb4bb8883ea79cd5ca7c01a917496a5b1a7b17e94ef76ee6ab6e9688,0x995419cedebf554ad8c28556df696f64ef1ce35212b42f9bf85ee8aeb3afdccb,0xdfa0ce80503ccec2f124ce37d6fd11eab820b85ce6e50511c6ef0b),
    (0,0x88d72c4211e9a68567fe3b91a75d8c8ea8ea3b78935e23ba2934a6,0xc62dfb2e9784c1a84056ee6ca53cd22f29fb4def085f760facb37e,0x1dc0258af3da3a384e367429ef47bffc632126dab2c83),
    (0,0x61b1f6f599a1811b1652072b0942a0ce323f5892e4c,0x15bc775f6d1b0934bec71acb98004f850c3c07a5756a5,0x103110901bd615d93d4085608a104a7eb502b33),
    (0,0x2caa1d976a9071ae86c2aea3af7da59ecb9163,0x1e7aa5129debb36c69871ad022eaccb0243dd,0x23ba6f44dabcc9a9636ac5f82082e699),
    (0,0xccb3b17288d21d253af83a7a3445831,0x23544658aa5cecd20b1c608f2674ed00,0x1ea049a48398ee13df4627d),
    (0,0x6e4422aa4e0f7c35101752,0xecdfa339e27da947402284,0x25b195b6c95be24c4d20d),
    (0,0xe012ab0b4fa7dedfada,0x366c4f52daa786416fc,0xcb772662305)] (by decide +kernel)
  · exact checked 3 0x1c28906c20502060700c2dd1e0ea181a0c2c10702161500cddd9da4e83eb120e0818102 [(0x4c31d07c00a766d17f5931f0218f1b331c91ded8e6198c0e59b90a071a802aaaaaaaaaaaaa886d94aaaa7,0x3cb7e08a4bd14fcf7e70b9e7874f1f70cff9ed8868b4cf8c608c615529e7691a7d85bcec02787b888edfb,0x3111a3cbe43814ecb2e088250057024932a4a726976b8c448c51f80d77d6e93653386f57e1118c17bd44c,0xd8991e88084af71498dd40581b809a18ddfbdbec9406c7115eaa3ec93661b3bb519cc8cbc4743d),
    (0x60827c3b771acca6333be8f12be3d7b278b0128b836327af1748cd409e69019f06766cda327d7d,0x18cfbc5c2ce47737fc969846911d519f3f5e4dd450bd6c3e511f5a497b19e9e3bb164604629117,0xc0471bfad426b607764362ba6eb377bfd421f43d1890ecdd9f99def45aa317ee0cd2890d82f90a,0x11a3410a028eccd24032b259f6a75f4c8aa128ba7c5a6cbd8b1e889bdf513666a2fc35),
    (0,0xeac8075304fab08b1efdfaf525284d6203a700144814651e76c9093ee86f5abd91ac6,0xf69d8a303ff5bc1f621b2b09224915ab50a66ac253079fdb48e3638d35adfdf0c2b4f,0x9d9f20864460b284931e37c1d71480aa121a778efb648ff3ced87d3847cf8fb),
    (0,0x14bad9893c25108682589c65b4aa4b3a0e85e19cb13ca336d1546538e6f388b,0x5a004502bdf9738fe0be6ebec3b5e9cd57d8bfdbb9fc430b1a39dbc26fa4f5e,0x6bab5cfbc94732f8f31053598140e75306ed84b31ac68d8b62d35f109f),
    (0,0x593711649df7da8845b74f585054aa3fa5ce8dd1121c3c48f1b12f3131,0x6064224b41032d111875a9b960ea0a47ee9d0238dc4c6ca365eb8b5378,0x4bbbf6ae136a43e9cddfc3c996064ac1e6aa783be75ca5f),
    (0,0x2f0adc25641543c47981b32ed4bd4afb7ac22e76f16cafb,0x4419606e2abd9d0f2ab055bb10d154f8d7914ea2f8b4334,0xb705c26fb0e09f3850fc98a590d52eb47562a49),
    (0,0x613df49b28692f808f1c8d1d78af96272008861,0x65050a0b3a939e082d71b6c002a7cd604adf957,0x3d01eb7a904adfbd70564ac20a19476c72e6a69),
    (0,0x28e617469df01424e50c8aa47d66f2422c3b614,0x29f3d51674a3dcfcfc3a9e7793f005340c8a0f0,0x36fbe12aaec5470a59a2e3d49567d4ff1),
    (0x32914571b5f21056906fa64bb3ecd30b9,0x31108d92d069ed0680a985818819ca72e,0x14cff6963b9725d8001a791417fb40318,0x497b5ae2cf9e5aad0e6f2b245),
    (0x48eafeb3fb3e89120d8ea4af0,0x46782192f4e9aa3dd293ab16f,0xd5da3efe507e22d193202db8,0xb530597386f2eb2b9),
    (0,0x189f07ef4697f7227,0xaa6e18e05e0d00ab4,0xe004140653)] (by decide +kernel)
  · exact checked 2 0x69d71c0d840783068307041c08883603798a0a4d83d0a15060e0818103 [(0x130cbf0725a0f774d6492a4d014c7305ec2de9627b9731cf05d3af307fb0aaaaaaaaaaaaaaaaaaaaaaaaac,0x43ff3d40c7e6d57de60ea275f64558addd5fe9071809b0aa2c68f9ea574662ec55f0139f344c0e0dbbac0,0x11c1516b12933caf1960c92d80e4eea0055ef2e88932d9fca6e8a2d63ac39dedb06b4bae47a90c2ede2723,0x1278ca9fe13778783a7d616047b04dca5f2f316fc8893ec075c84d92e0284f420192d9c46de3bf9),
    (0x1278ca9fe13778783a7d616047b04dca5f2f316fc8893ec075c84d92e0284f420192d9c43c9d856,0xe2a690c27b64d6cebb6d1b433c3e70f7c323f8fc1946856bda605300affb18550be776b65e2ec4,0xdfb8e16f5eee39e2cd04ba16bfb62e042232b68eefd1fe754098be277b8fbc9fe7214587500408,0x10423e532177c2d04ed9c5eb2aa4d89c68f78b8f5c98da327ca87b1bdcd3cda23b76f2d4b),
    (0,0x7189afb26b3c008b810c211ce12706517d88b896a888b32fc2c776186759f7de0fc35ce9,0x7a36a3e95dc19db4712d5a3dd762cc45473b7ca45a5624d36586ba3ddfdb15f1fc9d4520,0xe44cdf3e3eed44a6b66ce1163c432cbe20a4dcbcb32d7cd33444031ec67b5391d),
    (0,0xe373df9e8fe703c4b7bd9eaf72dfd3ca2830c70f6b8b14ea69bd5c03e544529bf,0x4fd1a71476e4406e6600d4957c3917af495054029fc5756d9f978d3c773df8cff,0xe57af61c3a15bb423899630191537ba3d864ace085963bbc50c864b3c63ef),
    (0xe57af61c3a15bb423899630191537ba3d864ace0859639b2e4a2a6c3c63ef,0x5c282d11db2959a12e9bfcf8fccdb196aa5a27b536b0234a9d48ca2f6fbdd,0x9f18714d664c94871c614be26c0d417a6e7ebabe4408d9751ea80f6501871,0x1f4008f7fd4f2d04e5deff1e4b5f83aad3b9ef5e439e2485e24af01c3),
    (0x1f4008f7fd4f2d04e5deff1e4b5f83aad3b9ef5e439e2485e219a9e20,0x19c1140d326e6e6b456d2415809f9334527685306024720f9366a2209,0x126b243e04dd26343cfa62cf1251bfb0e3b032dfcd7d2fc469516b40a,0x2547c12c0de22d1cecaa24425294d0d2386466c325eaf1d),
    (0x31463a3,0x3d2d9ed47a0a0893afd8f3de232d3591adda55ca9658d7,0x12980cfa65c8227d5b8202906946cca203fe337f43ab060,0x89d0e22351d2712b28593eebddc1ea8d1f9a63c6df3b),
    (0x89d0e22351d2712b28593eebddc1ea8d1f9a60b27b98,0x311de3d1997287c0153b0e5af9feb992198a4247d804,0x432b17f67a334d2875cdff2b38e3bfb063c0b875a378,0x35039c09bd6211c2834ec2e563b50be7ac0396eb5),
    (1,0x2caa7ce54b6f38e673ace47393a1b4b7f21378c04,0x27ae4bd7efd4f1a78d7f8cf00a7791875e936d683,0xd1f05e82ed791d515a2e14fa236affda7d7d),
    (0xdc3bff74dd9cda00000,0xbb93d5de315e26df5e2ebb3207fdbdbd64ad,0xc3d3c6eb5ad6870fe76e54a5dc11b1881ad9,0x84ca9cd67add81dfeac5979b23),
    (0x84ca9cd67add81dfeac2833780,0x4833142d2e56dd3dc511dfbdd0,0x32055ce0ec4746f68329ef83ee,0x34756ad1d7fc844fdb),
    (0,0x7f09d10591d55905f,0x1d090fee2905a34ec1,0x643cde68af)] (by decide +kernel)
  · exact checked 4 0x3cd6301b080c08101d833d33220dc283821a04342701aafd7e09d06bae341e0c1c103020e2420cc9598b863c75e160818103 [(0x811931a8d1e1ce4607d32fd1a234811d95307c77c43e4a8874269bbf5eee23ed750bb295773c86082d79ce,0x334146dd57bbe5b4e8d7610097fdb674c008f69bd59d354c289ac9e764f65320660f483d176050de7cbb6f,0x78a5d8a39dd79251e38ed1b06aea5bf89c346c8ccfad07725e203e494fc9b4942c9e8ece99429ebe1b44b7,0xa6fc9f37f1aba03c52188a2b9c495bbfa8373f2526d9025759c8a8135a25f458bdea6aaa57a5d8d302e5),
    (0x3bc08a83fed219baf9059054a0541950925b78a4f594d1f5a171483b525cfd57b3dc9b8f3cf056a0a671,0xa508ea4611ae6b2dd814166299e10b55064005aa5cfb661ff4a4eefe5a8b36c2afa3efea014e9b7e5968,0x5aab19e07e47457cc1ce36108eb4ad48858cdb7130ca63bb86916d1cba05ce73960859cbaca28e9b0a8a,0x4b165cfb430ed489422e2a3dccb164018671c6b6a34aadf4e71c398109476336d2d0665c8b4271),
    (0,0x41148ace960bc824e1025ebebdccfd8c2124c912ac8098601d5638dbfc4a37208ec6d0aa153394,0x18bd87e9063925544930bc38070e096f7d31d09181baee1772ee6668556242e660c6240a0c7150,0x595d354e9e66a5871352d47b5bb36664c255d089d6083c6d1b176df375f4be42f0b0ec1f),
    (0,0x45b8d39a0aac88b8bad05e6411a2aefbd808ba07bd2d80694f705e08dabd1287101a2f3a,0x17bda946b3eb0579af853d20d992d64ca1b2fcdda17074ef6ec5c6eee6acd7dd4302e33,0x6bf17467b89d3459c72a998865b4d69386b6d61f1c37c32936eedf35781a6e2177ab1),
    (0,0x408258e3909c2ed891ceb359611f0f15e8e19737151351b7caa9debbe4f20c7ed56c,0x52312847b8cec553dc971f80be59f4e41c9a73b20dcc6ea67fd62f72649abef28b130,0x19c708b19ae4960dcc380618ee421c5114bbf6ff4558f155f2d47c437f2d8b749cf5),
    (0,0xf8771532dcd2166c84a99e75d6df34107288d49e46377629b2a5ad18c9591b3d04d,0xdc54214d706ba48331d31d91ac1ffd95a4c86da137a9ae59172e7641439fcd75798,0xe7b0c85f7955ca3de4206f364f5df6d43943cf699720a88918764c13e15581),
    (0,0x88cf4eb749cfd93331d25530b3f6414fb14b20e4517799a0ca6cf5bd42726c,0x508faf1a750482469e1e3bcd3556d685502ced2ecf9b0d793d14e9e927b2ef,0x6b1232e6e3ee3f8737e2599e1c4316185754c8d3ab0663d9247883fb11),
    (0,0x338f667b7db6588ede004a5c1649f2ec4bd3622cdc5b2dd7968b3b537a,0x414b260fd91acaf02469b81481092ee663a85667aa30f54d228847485c,0x1ac48cb9b8fb8fe1cdf896678710c11f5683000e7aa2c5cebc973f4a49),
    (0,0x1353b8713505dd8c98e03aaf05d1ee5bb216560959a54fc40c7b5a93ee,0x13a26a4ae69d655b04db72869097cc1d81f5633abd89674dd058744517,0x1236d9979f7749690c87ae41fe75c9ea7d5300acffaa7f935add9),
    (0,0xa9029fa5abca50fe9b1d554e3c2626cf05c36d27a363af548eb4,0xb5fed1978689a711faebf1351f9a22052a58e10295dc79293c,0x4bf2ee288c74f8b427ac2f874fcf9a93793f5aa3793effe81),
    (0,0x37e7baf9054a8a0b449dc416f6554f527ae08d703198ebc01,0x4b95cf50c0a227fe63cf973a6b58d12d080e1f0c90786f5a7,0x2643cc5cae6d5bcea1f77e99fc41061efb0389b6569),
    (0,0xa93f30af28dfe3cb66cc18dd1a7b7db2fea0ae6db0,0x17700fe55b89af733b20e289fd2f311e9e97fcc6183,0x1642906886eb97e71003c80518caf68b7469159),
    (0,0xa9225b2bd08551c8163b37340459e5de013475,0x2fa52efd58ca6521094dd587bf6101edcd450d,0x2ac939205e07a0ab2ff54986158c6741967d),
    (0,0x14551b7f5d03af66841f7a790230c653a73e,0x24ff826d8f11a6c8f40e06ea66d022d6f080,0x191f401301311a3a3ce36a85015e48f157),
    (0,0x1615df2ef337f799e7960af42de8dae3d6,0x11c56457270c19cf54ac36e7e60763e68b,0x88cc3a21275d9d7097b653463b43),
    (0,0x3406aa3a5b85ea6897743f5d1c91,0x79a2a604134853d24cd20c87ba8e,0x7a7a40315ef668d0cba2d),
    (0,0x702739c86f7e3a995431e,0x5f299e61cb86007d17a43,0x56284bcf703ff)] (by decide +kernel)
  · exact checked 4 0x6942341c10302060740fbc71e0ff16381d080e08181030b306571b01fdd268d142c081814034684785820a04141d41b7aa528140810d403add2e1942760cd720e0818105 [(0x1276baa6cd58a3d81e31aa1fe2e238fc1d89ffd49409eb26c785cc2ce1c31b6aaaaaaaaaaaaaaaaaa7964708,0x369711ceb7051be6ea3056fe9a59fcdce5f4a97f5fed214f69403eed997e4fdb5a97664d12313ba0c41cf21,0x8926687b46f990890080e2d8fd60ccc6a8c6c504d9a402a2c154093032f9eacf032c44d0290c7299c7e423,0x1fb917747e04892e978727bb146ae7eb94af3f476fbf7c59129496e2cfa68304b860590b97bf5c57c0091),
    (0x842d0cf22f2fed9edc6044c92bce9cb0d07ee1e8cad97d187827183ae0a69ea7f2b396365a8797ca1757,0xaf866623ef1f164f15e8bfa5d1cadeafb95e66d49c8576fac10b19db72d34409c5875a4f31f1cd33b7a6,0xe2038ad8c778787ffb48aa1611897bc57c22e8fbc79f6f726d29c4a7b1a9a5772e1f030ca10c87748e35,0x5135fe9adc349262cb976ff3677814469b5a3b9828a2cd792d274db8ff99472d0f3de2252f278566f11),
    (0,0x43df21767933e7399dd2632c03f7758e6500c6a8b50d9cc8267f17e9b79b83720c40ec8a6e52cf55d47,0x23fe30168f3d290bdd34456b0980b42fcf372772fff930c48907758cdd336b26024a2efe99c0732d0b,0x16be25b3bbd5f4d5845033cfea2a4faeb1b4eb3beff866d466a22ec21fe7b7091de2b323250bf1),
    (0,0xff30e8d947e3761d03cb1ac0b5aa88293927816875b250e74adf0d68dd1cb3b55d3a06da16eae,0xd2f2d1f58c3e8f3eb883de970dadebe420276dd01716c6185394f075d4d90d8d16dbb82dd10aa,0x4bdbccf94654e8ee8b77eb5c4698cdbdf00310968ba86246af1ecfa64349ef1af5a5f0b2263),
    (0,0x4bf36ed2a5f214ef85859ebd36060682c866aa6e46efe7563ae19b39e78b10545615dee3d5,0x1b852c5d17207a724199ae3a04cabc3368d0ad34adc8e6a22877607d2a836fc11613dff0b0e,0x650bac85ec93f25ad2a5b33aaa7abe0b1d0124abcc17ec4b5d960a393abce8b),
    (0,0x5693d2cb06ac97cadbf53a906d79da6ded35c8899de6bc8e627a0c416b728ec,0x61c10f3a4d006a732ce6d9eaf658b61e977657ff791c7290050c06fe3061dda,0x12384a05d8b4aa197b7f05960170557a3b0938b962be25c0a329fcc14323),
    (0,0x819a86ce0917cb38490438e353bcd8ef65e8f606bca82834451d45d7fc9,0x211885f0e342dca22f16526cc8c4f3cb4a43b8e88ed861d1e22a50121bc,0x5345f78312790614f5e5f45bd5fce1884653383154caac5db7),
    (0x5345f78312790614f5e5f45bd5fce1884653382f30f94c5db7,0x3d1cae2bcce9a034c9872dfd3b30333ff90870873bf0cfcb4f,0x2ae800a7b26dcab65ab6299bdb79542f2ddc5aa13b3a384263,0x1587c853c5b1e62240d2bab3eea9060218166e8a54bd),
    (0,0x6a0f59a61fa3d84a575044f4c2f79f1a2be6496e15a,0x3395192c77836d76d5428843b0e7a0748cb54279023,0x577d15a5ad7d8ec413994ec15a712b4d215bfd4df3),
    (0,0x52741b73fbe72b8605dcc176ba96c72cbf7d2bfd94,0x1e43d5eb151ec7408772c6df6471ae9ef12330b51d,0x285d9de0207371bafbdff429dd9b006717fc9),
    (0,0x919deb9fce0653a4599437e3fc53114c2169,0x990e85485fff46631273d65802de7500cf4e,0x1ab3ac919d12d0daf1ea07e88adb8b66cd1),
    (0,0x1726e685a36196b094b910db0bc66de42d4,0x53eed14a4f14e7a1257a2a74930bdf1d98,0x38005d7939b2ccf7de6eb34a90ede71d),
    (0,0x18567cc75cfc3e2a6c9c49747283d85a,0x247bd77f8f7e87d194162abad3af2fda,0x2644a6a440235305f289997),
    (0,0x23c1c5b214a7af7df324d00,0xb54bb52e0da4b489f86f3e,0xa12f14978ec44cf)] (by decide +kernel)
  · exact checked 5 0x3a3120f2880604140f01bb67c903020a0fa0ddb3f260e08381070ce063237a4c677140f061408101c03141478302040ec0c505900604146d019795136607500d060e0838113 [(0x1bf62556e705e47dc04c3fa881e32675257db95683691c18a01c9d84bbe69b52d4f9f476eb708bfaaeaef83,0x5a8a9cbfc69f473e76d239df8dd4173f226e76239a718ce6fd50bcbf926d537a5f0b1185db4706c7997c7f10,0x6ccfc9853ff50abfd0568714c29127f8efb816ffda06c606f8b7d8146bd9a7de7784832f11addcddc339564e,0x17db46d05b602778861ea192bbf1afa906ad6a2c13ab451855756c5ceedcda572d908507b),
    (0xa2bc583a0d44ca4f1458b69ee6c670bf5a4589984c3cb5f10a3205b5605abc81b3b70968,0xa8e10b9cd28a4f2964b88836359723cda708581cef63af50c0e248a702647d1052aaaf76,0x1a1c5dcbc80d67ab7b14a42a2915c0dae4a63cb551c39d23cfb8de058e302970ffd0ec88,0x561be84d01c2394ab8cbf0aeead3f0848f13c2816ffb9e8cf615732fbded49a5e1),
    (0x4941e262a39699da06d99bcf477e81e572c5aa7ff4c963b91c7bf4aeda880f2955,0x4d6f7f53051ad3b5b2d46bfe555201675512af65b115e6e643f237725210fde178,0x1f6338551e148b9746d5d8ce1b203002091b151b0c32b79cc45f685a2770aa217,0x6b508313a59e27b7ea538fb6d5b1e598ec1b99cccfa5f90db8ac7d73953f45),
    (0,0x5e4f1587cd3e079d806390f225648266fbcd03def1364e64adc4653e7b4849,0x2949a19022e79d1f686d707506aaa12cb18e111bafee2684bc632b2d7cc9fe,0xd156299eac6643146dceeccccf5371ec570e30e9c932aabd187c808d),
    (0,0x694d9c72a7e3b53c6c97c7c15ec7b412040c88771738792d365c95b7,0x3e31b2d29c6f0746af2cae59a64ba04c4fcdd869a0b4fed90f0a00b4,0x1060da7c32e2cef8dd4894d59245f1f2ea039ddf811aefab),
    (0,0x183b6662b751581ccdcd48d00e1b9ea90e372fa097924e8,0xc6da1945f621f1b98459ba1fdecf47595b96328f044c2bf,0x892cd1507bf92b9201d4900f99d21697257827fb),
    (0,0x680ac67efcaf705c436e051ec7b855e5291e1ecf,0xece5e4d66395ad486ba3652432ef79f3dafbc21,0x1d43967791ea101f25ef98aeaa265d9d7ca936b),
    (0x1d43967791ea101f25ef98aeaa265d9d4b62fc8,0x769bc376dff6525c3880bf767d89139e071777,0xf20302f116eed0eb1a15f236bc6b2c8ae443e8,0x844ac9f858703b29533c79aa8f13449),
    (0x2767092bd3e7cafa7d8388239cddb81,0x58b4ddf848f097b3e88802f82bf0025,0x6d83e2dba340e5c07cc5d9582718804,0x2112b27e161c0ec8eceec49d9589f91),
    (0x2112b27e161c0ec8eceec49d05fbf91,0x2166ce2c759b25b430c00ffb9ea468,0x8116b57071f19833cb259eddbc8b66,0x160c76feb96809dc73be564ccf65a9),
    (0xdaaebff30ec944a94fab2d2364c98,0xba12d78f319e327ca49d0c2640807,0xd63da8956afde9f30e1f9a1e6dbe4,0x83eb8325214f9b8147cb9),
    (0,0x1ea36478455bfc73a6128,0x1029ee5c01fd0f4bd59c5,0x470de117d349)] (by decide +kernel)
  · exact checked 3 0xca880678707040c0838248313e3220c0f160d060c085058835de8f819eef88062141a0c2c103020c0ae0d34c726160868105 [(0x26836a0ef8bcd619abab68b762126de2e2a5952a059586774593e59133f84b4a175afcee0a5df2157a498eb9,0x5d2566b6d76926ba6692be60456a8f108b0e0acffc275948ea899e3880f6b6e6e78f3605072402dfdb59d666,0x1db786efece138b3c88620f19005fba8e9e28e5616529133962e1857d94039d9fcd5e4b149fcef251cc0d3892,0x15f2b28291f4f804530f4acc833cd75403292d1079330368e158c6ffd5a576e579d406601af72d19941b05d),
    (1,0x6eaa697c263e68336d649e8a2b5def82b97236f405c2816ed588d20aa14a8b0f391cd56cd88a31f185f3e4,0x4cf23e4c97800794591a6f3a238bb54d82db0046894e9998f8a5c2bcb6c3374792cc56e2b839e2863cdad6,0x2857b86adb66f08aa54042baeec6c4a25caaaefb5726f4d859c28029575b21f0fb2d05f5a1821),
    (1,0x1bb6e7e74ccb775cbc682863244347335254e3a8b5884ae42ce2a651eb1f7a6a603e0964563ec,0x24011a5f8ee976ad33323a162ca279c9080830e814eb396834e9e88bb568e3789283dfde49794,0x265522a50fd669ea2175d677270d528ab7d3519744aee71c32e1b660ccce35f7b72d5),
    (0x265522a50fd669ea2175d677270d528ab7d3519744aee71c32e1b660ccce35f7b72d4,0x1b9748f8c2241499f4df73a09350af4866d34383cf24597b0fd0b56119712bc3f3ac6,0x11b951397747d6e30c5d170b706831f4f560186f9c53303d28db2a940bcb8eaca1e05,0x14fc89695510df962da34239a2488ffdd2562cb5aef4b51459d267225ef6f0d),
    (0x14fc89695510df962da34239a2488ffdd2562cb5aef4b51459d26715bcf6f0d,0x25bbbaa7a56d305c646ec928701845ad1e64beeb1b42cda3fae8bd079553fa,0x126ded59852631dcc0ebb583f9560a3aa84a32c157be396a3edc899b3dbfd13,0x1ee4d97eecadb031548392d2055253681ef3e366b96ddfb399a7d51b41),
    (0,0x7d83ed55c89e6127d43cec3157b11f46d83cda48d6a7efe0c64c69858,0x846e30f7a6d392bd6ab03bfe3032782bac0d9717563abe7428eb7c3f0,0x87b8d483acac29b893be16b47c15dd40c5c992d4244b4aeb),
    (0x87b8d483acac29b893be16b47c15cf7d05d244fa56ab4aeb,0x2e3af02f382ed8ab07f0b098cf026d72d76cddad773b3b0c,0x7e58e7202d3ff44bd22a3d96cd96e54992a8a7a56ea3d349,0xf9b61cd430150595bb8944c49089f2c4d43),
    (0,0x45e5fbe0edb63aaadeac35c5377a3286701,0x2e8f04cf0bbe463302c0a99cd55d18cd0bf,0x13fe11921360973e7f3009a3c1251),
    (0,0x57e0deb03a2ce4f2fe1c269fb248,0xde92ae26d8f12c6fd159382c34ae,0x2e95c45af6c961a29a7),
    (0,0x1be656e8464bd606b2e,0x2c81e0b6907446cf5d2,0x200598c151c7f41)] (by decide +kernel)
  · exact checked 4 0x6fd46038206040c0e418f7e3c2b080d060c08584c03531cc7320c90e0f062c083082035273389c853e90c0cc2836101a0c18102057069d764418105097069d77240f060e0818106 [(0x481fc91b9222400435f2008c8e43ae98d3630f566246be8f7b62a58f51e22318aaaaaaaaaaaaaaaaaaa1b1caab,0x3f34c43822779390b8a1de60ed53fb064d3ad89d49935cd72f3fcf79db038ab59c68802ce27d9db282065a1314,0x7a4af392be6fe11c946f3099bceb9df5ef2e0a1c52a46494eaacbc77e4682ce60e25da8e9d5726f02b87a658c,0xc054c2f4305b55608fdaac217b5f26ecde5d7e3bb0bcc1f8572baa5d5e5a7d974c2b0ddb4f4267824fa39a699),
    (0x1b4c8454d9d2ec848cc66c36dad6ef59c99dcc60276dd54af6849f80bf0df765bada5dab051b00b52a621ca78,0x95b7b91124bc99e13d396fdb2a042a31493eb76fd7209ea21cb3e170824d51da0e4e0f66261ed1e91b2be0fd1,0x28a38c48c204d854bd71a6a24e227b47c20b28d9d89da6d4a03eac3fffdf902773900186cf1ad27805a8eace2,0xc054c2f4305b55608fdaac217b5f26ecde5d7e3bb0bd08d0d3d4ceb16dc14e088da5cbd31084f51ea514e5ed),
    (0xca200000,0x10d7c405d75789347d7f7d8a39c88fe38a3c06b92d7cad48da1c4cb576c95bf55067d0d930eb66a8e7882964,0x7e9657b956d009d0ebdb3b55977cefaaec85fc0090f051ca5a3aed093bec0fe1c3a9aae46b68c0ef89867acc,0x2907d7ab8f6fa4fcb4e024b8a2da45be7a87ff9f81dd6f4a6b654c9f35771e91591672550c0d77a35d85769),
    (0x2862fa74d28df69f594cacd6594f1617243cbc0e17fce27731a53035e4a6d015af97cd46379dad502ae7094,0x85ba1f4e99c0b3ba90111030c25cdedecbbc4d6dae3c7ea8a8d381dd8f57e8ba5ae5d789742fbdfa41ac49,0x226d316d84343359d57b413a022dc5e83fe445c8f31b418e01a29ef63bcb6f1504049f1c0a736c1ebefaf6a,0x9d9d94d14800fee62165d6cc7d21bd769984174b9b978893726de646ac9f5355b0020905b71935),
    (0xf6d5a2e78caa54f491b80bf0e1ab368ddad2f399cf501720754f365e38986864e467a10b5bac9,0x8a6f139b9211d0c8010aa758c37d40d3f820a78e5875b05fc1fa995b35ab557c2aee7bf0e084be,0x76eb99d8b49331a5e384abd56359399dbe523b689b77885ac45ad21434facb538d0b0a122e5a22,0x1f85ea904199cc946d145e28e5d38c4aeb80d17a191c018b807aee5eed7c9e4ec045d59baf6c8b),
    (0,0x16d8da979d2d7fa016732fca6ceebb09835805826537c42e0b4a2f2161a5295971e2457529fbb4,0xe94660fc7e6003fe681fa9c0fc96b35a80012498ba4a3bb3da5dd2790cc4798b7f6c515f951dd,0x23c5738c51602678b67bc0e0687315f7a7d91478b64b1b7129e528436547a2e1514541),
    (0,0x1ce60fc2988672bdc5903a0d205de616c227e892158853eddf74ba8ff40602f90442d7,0xd8a7f73e2747a6b62861e57c3af3aacf0f5085050b0072378bff53ad767b39501557,0x46df23947ae181fdb4238da0566617c3650e1d3b35ca69e29d890c65c64c43),
    (0x46df23947ae181fdb4238da0566617c3650e1d3b35ca69c206c6b086c64c43,0x40be073456e9dfd774f44076b7521e9e0fa73c13c99da3996f50b253f5bc55,0x3218b0e04706b525c670bfcb8b798c8df3797568ffdc69334ff46d06930e43,0x73c581612d1b376503567a59be68ce3a299fd834491bd74231f5),
    (0x5c8b0fd2dc5d64fa6d3683e02400c46e2b60781b08a7bdb7f44a,0x444ad166a268db67ef3cd71343933e4b181daa32de2dbe9a019e,0x136102427d8cc223d093fae14a4019ce965d61890a2220b1aa0,0x17636a0959c446b0e2dc8051bd38f9cc247d4d9b3a99f9),
    (0x16e7f80450e3ccd3db75760cf88fb6fc84ad74ad25e561,0x51e2c8aa770b0688f47cdbf7992c2ab335a37dd2bc412,0x453763843e7cc4ee106f23f2a013be1b41a937e179164,0x17636a0959c446b0e2dc804c6c8c476b618d4aca4e11),
    (0x738961f64099fb48e5b1e421deb49da96e413823d86,0x148c6330010ff71c2a1d731cde2820327c8e594bf3ef,0xb5c7b804712b93a0d09c95e6483948fe2faf70f0c9d,0x17636a0959c446b0e2dc7fb71efceed925c1862992f),
    (0x17636a0959c446b0e2dc7fb71efceed90384702992f,0xac007dd0a6226254b3160726a2a91de898684b2464,0x12a344bd336dec71a8aa6ceffe2c149c931be7e2b72,0x10b6cd944dc482fec1ca74033e4b0ee09b),
    (0x10b6cd944dc482fec1ca74033e47fa7cf8,0xffa68fbf63dfa55cd77cc57b8d7bd8ecd,0x6c550f0cfd3bc76cc4d404263da105da3,0xca0ae34805b0c3feabab51ee52f0d),
    (0,0x1f43bca7e8f7804dcf5bfc8dbc055,0x383df97df47cca15a8b414c22680c,0x188ea75720d99946e5a43),
    (0,0x140cb3e28e6ccc9719870,0xce62054b70755baeff98,0x244d56884383f047)] (by decide +kernel)
  · exact checked 4 0x6f624288507040c0818240340e46502810208b0681c8d2c0d608c066141e0c3a0c1810611b076b66b63083ed8032e201d080e0828102 [(0,0x171c607f0760cc4fc779b8501fecc12b4f08fe13785abd5c879a344a9af97e6167df4d2788c16eeb074042bf419,0xea551f50b015a55f9149e00c62cc3f68c5855fa328b86d67eab815ed13df674d2255e343af8f5ac4feb05206c0,0x2a03cf01087fde9b7e85509140739d1d9152d704eb0f3912c2a895c7c06941f65186ae3d537deae069d425),
    (0,0x11a352e70a8277f36444c6272035599ee712b937ce08baa8927ac7c960f903e4e0b7a236f05d5e28ebd348,0x108280277678a7190d0d152a5a909bd923581c9d5497ecf4154cbfdda5e2f1b9ff03f56702f19b3c4519ef,0x800b9b70dcf369785d0401baac0b03664d2d39f69b95172372c543f952b7ad7e5f24b29b1d65e609616b),
    (0,0x34862fa1fff7662c58f9c4665fbebefa40a3a340eddf60781b965051787278276d74b2617d6d4a4a880a,0x7a21da78e9733097a434a3f2d889233f3490467de1ad731b41cf466e81260a0e956958346ec7fa3fcc20,0x67959b42d807b711586e204417a581f29139dc25f3fbff058f27176386a1c67bfe51b1c0ff715357),
    (0,0x2aa5023a64b4a31f88457964010701422133e6cc931eb51375e51ae573d1fa24a7cb7b902559a3d,0x43f2c528121b6a82cca14995bdd8ea3d8d513a6defc5979f751ae126b9c32e768a516c0270aca91f,0x12be6120968e7276acf9ea6cad77bed9272be6830a953e3b2636394331544bd29cca0b6971d1d),
    (0x115f68fe53ca74d1df7923c8b2ff797a5f4450467bf5723672f0b966fe4f5393178161bdd17f6,0x3c560fbb0dbc8836028662b2cf457431555ac196823b61f4151836f46d86f1e11f326a2a0aa3,0x663b7423c49bfb3c35b1752b7afb4fe92807fbabf590491a5bcd052456f3c492cd3506820560,0x300abe8479f5dda4bf4eae455274c85a92f83ebe5e9a2634dff58f9e8dda3),
    (0,0x118522788ad5d51b53d0dd1f08e7466f5876653a69331184460be96cf7eab,0xf78beef5ceef1fd71349f73c410e43b49f38c35c471afbe25ab92873e266,0x4139c5d6284dc36cc6b537b638b955fa87a43b20260aeded1),
    (0,0x104e977b90b1204b4b379463c7de0c48bbb6c380632b0e343,0x39559cb7d78a86a617e2a3a92dca87a1e6cffdb527df6de4b,0x60482e06bf86fa0370d264d14cdd0fbaf19e5eb8adc95),
    (0x60482e06bf86fa0370d264d14cdd0fbaf19e5216adc95,0x5c221b466de53bc26d5fc043769050dff0320a5e71115,0x1ed2eba7460576ed9c34b8b0b9aeecdbe59aabed63198,0x5eafed133c3b63f6f8f1c026454d356e3f72a3),
    (0x5eafed133c3b63f6f8f1c026454d35654692a3,0x2bf617bd78495bf2495018631d10f67f85669b,0x4c2c60ce19634b389abd10d7cf195437f781ad,0xeda576263cd14b34a2d6233b55d87f24c079),
    (0xdc1d5f226300534ea0c10f1afa3fcabab031,0xb8e07a625a738a402cb66b787283fc7883cf,0x648a4347dda086d38da8a7553b7d5659df4e,0x76d2bb131e68a59a51e0b2a24df6b4184509),
    (0x25aba71d4c2159ea5236ec9965ffd6f29b41,0x5f1f0bdbb0a0e6fdf212507e7db140d8255f,0x115abec7d3c6d61c87f42d3c0e28bc69a82c,0xe9fd8025a638698e6cab9109d073417c15),
    (0,0x863c66b75c2f7e86af8f86777fe4dfbcb8,0x19de5e1c64df3b287d8602ca19c66355ac,0x9bd0e32c2c9899dcb5cceb4e7ac83cd),
    (0,0x4c84cf2adaa627b1c3454f300458b66,0x3be401d54fb71635739e93f24c8609f,0xc8495262d5e50ac11585),
    (0,0x33c42e17b9dd236cd0fa,0x80826a37e16c9a709015,0x4ea9a5c5120ab7ed)] (by decide +kernel)
  · exact checked 3 0x6744034860ac203c183020e0b40d3316b9806042c2841a662d7990759234196b180e0838105 [(0x114b0ce0a65e1d5381a68f26b4ae371f46f47e9c5562e3c5b561fc34a988a54ff565152b47a7b48ccdefd794a6a6,0x61f2af1c659429bc2f085dac49d4ec4679c52078ff18d309661ec8067db1d7f96e9725d1cb1202d2c21ae3e0ea,0xedf484975e670d9f7914f4575a1230f8921cd04de10d46f568179b3c7d3450de042bf40f1b354990f0b6f87ba0c,0xdc9a55cce9fe15b2c94b8f152d614d3619dbce5ee7229f4c500b3f0166b8015711d56c3981c0d8b23c09475079),
    (0x4bd7d759eb89b5e926a78b046c4fa4597f5c271490ea678156a56f969bf5ff053b4003de27e6e5503949d0e070,0xc4196cb8d105c3a01290a8ffe6ad360abbe4f1d1f779b7167102d1ab2a497360f0e9b5966f496f358b30a249c9,0xc4b0053809732e615eed64c9b9aa2deaf85f9b6dd4beb5d5956650a0260dc0350fa9def2b6da17b6fdcfc5a758,0xb75bb50768b89705a3fc4f07a0bb4380157e2d30f54eaf6575da04da5ecffa71feea90ecf94caff1f1f8acc7),
    (0,0x1cb2bd0e0722bd9272f5afa6cfbb90dee5bae800f0d5ce931cde7e42caae98c362ad1b291388615ca49bc2b0,0x9c85b68c481003b61f13d5fbe5f45ba6cbef15744a60237c58ee142cc68340cb3cf5fc2b933902f183536c17,0xcf0fd8093ab175c676b5004f43a43fecb3fa57a36729bfd1c628efa815fea9bf1a93c5bfd326d0bfc2d),
    (0x423889b2343c96ab80cb99a5ca23e7af6fb4690988684caefe2e41432be2e64a88abf6c9e061a95a61f,0x98d34d8f15f75a561968767da94baaeed954cef782be35362e0e0fe5b0431fe540d978f4c7a065f4ef2,0x25153467949595df9d83eca5faf5fb65481534480ea1fd2daa470e4d215c172aea6d19e52fe57a5a0f8,0x12f68618118a7a9fd57a5e4b34aa1be3418586e77f133854df8b3198085bdc090666521be177),
    (0x4784b14ff44d2f296db15e798729697286798158f9794c016fdcb20390f6716e13fe14d938a,0x1021332ccde454b5cee6b8596d7b37eed83be84dcac20976c923c8c24f20db6fcc6522f32bea,0xf76abad712b9b0046d68d6d242c801369cc81f340e646cc4245d362b99e3f7b85af526bc9b0,0x6e74279593c5a8be676a304c44afee4fa17cc8326bcaf6eaf5b314d5cc76030601),
    (1,0x36d5a9618dd7152cb62cb5c0d8cde87b872146306af99f05a80388b4d01528f02,0xad7d37e552e0eb2fbceaeee1fd9bc1cfde6b8a116d3b734b33a988d72212f7e8c,0x3c41743ba1f3733dde0402d8f90443c5c036f3c1db7f30b1cb4926c733199),
    (1,0x21d7edc4414fe033cbe57e78c39f8fcc8a87646991dcdba4f05e7d683ca3b,0x622b49fdb72980590eb4c22948bc11803740818519e528746b6381c77247,0x3c41743ba1f3733dde0402d8f90443ef1e1e043d1d6d2ab95f5b65651135),
    (1,0x2ae4fd5e6e6b0ab9c4d742f0e80aac64c9f0d4b6f361c5a6b26c6173c127,0x187d831bbcf4b96c838418b27dc73f7b1b1abc9f7342a1422b620437fb25,0x239e24b43ee545a9ad606d631fc04c32bc888cda51c563be9),
    (0,0x14e683682285547d76c02f8db34e0b3b6cdb2d65dc4b009ab,0x1c29302435209b73fe2462ae66c15274726eb125c1fa73de4,0xadd47d7d74f05d6f5c1546ac7f7d0ed44b1281277),
    (0,0x8345548bd33f54ff683e1b6c84157641f1e327043,0x590a19ab51933cacf820f3416c363346b6145721d,0x2239b519d9aa1182d970ac5a12a06e7c9),
    (0,0x8994ca0a08113a61e8c8999c3d783949,0x14cb46bd0b19f13459622b09f18e58e6c,0xf2f57e46cfeb3071817d46e16a992b),
    (0,0x215715546aedc86abfeda2e1d74f40,0xc50dae99d79651225504e0de658168,0x491092298286529e5d2a422aa3),
    (0,0x2e8cbc0da3b1bb7ca2add457d4,0xf628454670d0e9f02adc412af,0x11a2d922703eeedcb7787),
    (0,0x16b5ce1e17779e946629,0x2e68ed2b7a00ab3167ba,0x1ebde8ddaad139)] (by decide +kernel)
  · exact checked 3 0x1883180dd448502040800e336fa581c6c8d06487078306041c30c199c7069650bad07e1438103 [(0x58fdd485f0cb85bc552e76637ea10c4af0b657d8acfaf4b2acf2a05a6a99a8bc8dfa837934e6466fe81227fd5621,0xc0a1aa49463912d5ff397191efe00b7a2cc4d85184a21f2f6c9691fa440364c373c1f7c76d4941a752549dd6db06,0x86138740b502a2d2bd201d60471f512a3600a58696071e14b1c0ccd9d58a78f87c644c84efdd2fd5cab274bd6241,0x216a487edb756fce5ae991ed8c33e36aa02f5dc1d148337881327220619e592fdb3a402d431795aaced7195),
    (0x170d09809d72941109ac175e4d9c86dff0f88c10c7b3008f479727c44f33068e78e678efe8d36e6bf83c070,0x2f69342e9559b1a69f1815fd82bd608f7b28eff62340da254642424678bb327477a428e03caba157a761b7,0x14eda10db8ab84d5c7759eeab52fb2abcc060aed103f411fc1fe1ce58c9f37e9befddc8af761836a1681e84,0x2f47fedd04514c39438666349b4de47d300f246a8fa79be2cbe46cd9cdf5e9f8c6b59ccc959),
    (0x2e6d4fe71cdcb4471b2d5f98d542e4b46d2bc8905ddf88fa57dde7662fd5a97f0529e6c28d,0xbd457646e9538d1915f6e86f302f2bb7239d5de8111210bc3b50aa223d2d20e38d6990a223,0x262651e8d6e092c128088c7fa93633072843708c9d7dca65156e1ee1f9e7e6e56352289463e,0x2973b8ddd2b07aef92df08f28124ba4aaf64f5458512de8a24767a0729948c84063036251),
    (0x10ea57b4e79fc3fb6e9e0e0c2ec66cdcd14c7e65b5599af2983df39f5497c66a3ac156898,0x1ddae0d2473135a03bf79a3eebeed0da00eff6d209f3b6a8b9d0bdd4e7c997d7b55525af2,0x7db206e3713c30e4d6d9f825fb07b4d7c950ad91c2e55aafd6c8a638495a7ee07374b0be,0x52e771bba560f5df25be11e5024974955ec9ea7cfe580804a3d12c1b0c1531c31e3982eb),
    (0xc040930724cd36498f060dc0110515710914d5111b5727fb654401b2c8af886aa44f7c0,0x340855346dd7a9f9aea53fa58d042d38f897c86d725a336dd61abbb51ddf20b129a78f09,0x44cccd1e164091969c317ce5abad24778a3d01ac1fa1a3ad8d679434e5f3433e770da3f8,0x14b9dc6ee9583d77c96f847940925d2557b2a4c99737f05476c0a374827462f4e27f5bbb),
    (0,0xe5cf7aa40e07144345c90cbf07a7a7b5cbfde0726a03c5a4aafbb4c4a874730ee4e2762,0x5c72495b690c62a6b82dc493df00ef9854ed9af4a7b028bf36951042fc5cac99948495d,0x30599349c05d86fb9f415dd13ea263934f35ad45ba5ab045a32cac395f2bbff5),
    (0,0x6a13f73b8814520a2341a1f686606ceab49ad8dd4465722c27a787af75a5fbd,0x2d42faf0d8a64dcccadaaa145536edf3c5821eb69d3c038c4e53c7ea04c4bcf9,0x2cdc8f59e082c935d10f991cfbc14f08534b12627b46a4e9b26a2c1b3),
    (0,0x22a481a3f84e6de0292e93ccde2cb74e6fdc14fc906309ccf1221aa80,0x99d6900271e23e7be848e2e45986acfcadd802c07523e2a2adcc80f4,0x4d69587a3e860f3450f6e8a5cdad8a5e65c568185d6515),
    (0x3e2bd71eecf237eeaeba94a6e2850f53060b54b864670e,0x3c5842f8e72708cb797668df78bb93b61b70a35bb1d64a,0xe19a5d86e99ea8bc40ba9fbd11c4b127ccb5a4f2d7b97,0x2c9699de85decc358ed1bd6d397e158da2bdd2f5),
    (0x31463a3,0x1f1c6eaab3a48015f14d322b7fb4b4ad5be50332,0x1f1cd1d0a4aeb33d5b611901cbcf1a2b7ba9f8d3,0x78b4291126650beb68aa04ac67eeceafd9),
    (0x6909ed473750ae8de1edc0024c72bcd5bf,0x2546c4b5b5b5de5f1d1a6d62d00523fc2b,0x57de3a9c355aa2e0d629197a810e5170ed,0x1f0ca1baef3f1dff640725fbc62ec1),
    (0x1dff675dbca6df65f17acfa9b03aa7,0xa5888db5e19f6bd1969282207bf1,0x2e281b24403423499b66070f381bc,0x1ff3a241dd8154440d),
    (0x7ea511b84d2e9e80c,0x4f0db18edfd033d67,0x1221281f4ba711a4b4,0x129f19cc33c649)] (by decide +kernel)
  · exact checked 7 0x1db7180d8407041408102503c49749838206040c26c1a9b8bcb0310a0d84068306040844c19af86da9a107e1438103175065882a8f0d2a41b3a8d066141e0c2c105020c4300fb280bd70e2567f96083418302045300ccf9076668d760fbce283a101b080e0818106 [(0,0x86435e71e519636746be19bc6375fb2ab2a67d8c1b24de397a7a23a5f5482caa3f28128e948fbd44d096d7a1430d3,0x5c92cd5af6ea3589d74cf69d1683421c2a12d62da615fc8ed9c2e1c1b8f17bafd6c95a9893e6995ad67c2e79b93f4,0x1e96f512a41170a76f94be73331e7dd74649f9a10a43540d9eb3e8be8d5442a89aac85c47b036ade8090a9969),
    (0,0x19b6a562eb7bde72d83498e47e8782c174cd172fb7dda87b1eeb0035dec1eea84061235d49e77819afde09a09,0x1cc2be6099136f4c5df2a4efcef2cf734659309f69e4cfdce636027c2637d05463b4c0cfae717d8822d996eb8,0x27f4c332fc2ae31a3208622d6cb9cb464bc0e42934337138f048fedbfadf2e1bc8d98027a01cfa3cd805),
    (0,0x1c14e034a5558922bd9ac3798e0e468d7ff6a011ccaeed1657fc344ece3cdbf48437b6c45bd915ddd9cb,0x25020e4eab17311355dffadb60724d958a1db490e56b4573d0983416d1336a62c2088b5f29444ca654cb,0x92da2d0f245547f368f65e0de0c97c4415cb485f05557b7a07bce9ba7ff0cb8cabf5225e1b7465),
    (0,0x1eb014b919f73169e1fc206cafa1eb15db35bec7108a4ce2e76da20e4dcc0de17a693362f8a89f,0x3cb17d1f25477fd4a40a31feb47be2f88f532390dc26db3ca9cf3ebd2f76850604d0b8b450a3e5,0x10a35d37505f0c445a24d6b4a4870bdf318a83013e6a2e81ecba8df5405f0c5ab1bd97),
    (0x10a35d37505f0c445a24d6b4a4870bdf318a83013e6a2e81ecba8dd4a99cb07bb1bd97,0x65f531bb3913204d245980150dfd53209471f8ebd579729161ed102a4c4a502b7e2a4,0x52b907373e9ba227b55334527c390b3cc08081d1e77ba4ebed117bcf9cddb107baef7,0xfd58570989ef997a6ae00abe9a971208a7e4f21e6b19518b789e5bda16b7e901451),
    (0xcf58d48dd700f8026a81b3a925f6d86761f7d03008ba04922d2c161ea78b87852c7,0x744890b089abe270495325d09987d60f7e91cef49f5cadd9cf8e934d5a302ef937a,0x68a3d85296af607a189c8681c0a508ac4722da89331765d969198bfbf98f83fb1db,0xa511f0a45606de10429632a30f881f713118c8802d1915a18b4e8fdd17bdd5),
    (0xa511f0a45606de10429632a30f881f713118c8802d1915a18b4e8fdd17bdd4,0x73d8dc593a4ea123545c7c72e2c26122a9be7d7dfd83760f94dee7a9f9f982,0x63d1c029b2d0a66eac8f10942017562918ec951b4b57d41e2471e8d5d4ae54,0x3f5ccd7bc93e4a8cbead9c3bf067f396d87f74c3e107d8fc73ccc5),
    (0,0x2ce72a9f9d149694725fe0fc7fdce62b3d885d3ba6ad7d06cad49,0x5c3a0d3dc632477d42f7fa1c888246403655ccbdb883ed6673ff5,0x355e6ea3f577450e5df5758980ccd37b07151aeebc381068787),
    (0,0x33d080f6bade62971d34c39b61e19fe0c4787075672ca2355a2,0x1136cb21d9ad09a5fe5b78bf37492be5e8384cbf9bfd902697,0xdaf7e01f81b073498ecf7ffe4c2d653a25dc8659b9d97),
    (0xdaf7e01f81b073498ecf7ffe4c2d653a25ba4943b9d97,0x9bb3eb15ef12701b7e478aea994267971223fb5e55d0f,0x8c43308ae23aa6ff21ab919b316efdccbd20be614385f,0x24c20915e87239f6866e5f9b465d3338e0938d53245),
    (1,0x99a27fc66f981cef7dcbee6c7471c4003d6bfc1f08,0x245f6a8ee37d7f7d54200511663b56907a42d6028a9,0x1d680744b9f4fb2b9ebeb0dff041bd4053e04775a5),
    (0,0x8d24503afccfdf1e851733a9a18239a23502eacbc,0x8c39fee86f364a2e5208c7ff389ab68ccad02da04,0x4612ca5355432844800353de2fc9826c795),
    (0,0xe9db656b916c9ecb3c0085368a215ea636,0x448a71a49e79fd4d6a76d69d963fe2a21a8,0xcef1f5545cae3112288e91f1abb35),
    (0x9c90ec3bd11bd8647b3f74a32e7e3,0xaa23e5e6c66356a9915f801db4106,0xca22b1ca2de97b53a59eb4d0f59d,0x14055d8629036477bca6019e1d),
    (0,0x32edf248ce0bf58ef2a1fe68d,0x12c2c4255c19cf4e827adeaa90,0x407ea8b34ed876c2fa6f)] (by decide +kernel)
  · exact checked 2 0x5d8612040c0941d991200dc98c06a4c6030f120e083811d [(0x5949ab9767c14fd2af240068b4498b44f0fe3458ce9618b4c16b161fb726fa39034b634aa7d6092fdfbb7eebb5b4c5,0x2ed8b1a14b23176c28ffa72b6ca65f7878d0f1ec096ffa1d5168198b54b6e0b279175fb5a36c68b0a8b6ab885bb4f1,0x16af6d493175dfca9e9e8c7cd71ffae262ad316329fbe7305c6a496fe00b9d77694ab1e85a62189873f3c2f6fd6e10,0xa6b805c70c9a17f8f700d5e43b99bcd9d2201c8c56348e96f21b15954de45e335cbb9d481),
    (0x63f4179d980ed8779f8e4e2bbebc06bcff1b4ee7223cea8d91ea6b40995bd57c7f09f8e54,0x9b00364a603f441be6c6344e8af38da065e6f3146465c083ffe54a73544f4dee100026d62,0x7ae17512a4dad8c3136d3c2bb7fb46bf4e2e373e5a67cf8a568e79655f0e29514287dc0dd,0x64f99078a1bc2816e155f255d9eec75049bd05af93304d28faaaf25989dc81ab10d),
    (0x5bec3d67025deae377472570a231d41db1c5ae232a626d23da9ed54d18aa3f088da,0x4ff384c24ff962a57d4ec5a229de3f3220c6fa00ed1f4ba67c71dc9872e8ddf88f4,0xe1f711a7560e3f24c91e4e78ee8d909c1b7c5735d35327aefba34b97a988964f78,0x7ff7d80af074cae2b31e59234bf4503d34c525741a851e0795b5a93d424a09c2b),
    (0x7ff7d80af074cae2b31e59234bf4503d34c525741a851d2b59b6345fa57009c2b,0x661cd4feff644ea4a66e40a545dae78bc716fcef875df467ee3341424e209ce15,0x2ffe61463d19d640702da92f9db8d2a13c12e980401cbe08e563da348b503dfa4,0x12e75c341ea4b5183804838e18ec9d3a83035f812a9f9678711523fcd),
    (0xff508d89253a6ca346fbd4a8128971173307d4b247604f418f1473a1,0x11aca1d8366c6ee0408391a9ca7d971cde80699b1e8f20a0d473a89a9,0xeb01430ba87a25727c9300a56a1f8379cf04113110689092149564b0,0x8437a1b0bb39758abcdbc287a5da8ae5e74d31a60888649ba14c9),
    (0x6c5420fb5adc1592531d6b33490d41c424c2945d1a25c4fbf119f,0x2f48f01892cacabc7139e89df5223306f8b203cae9c122c41f0e9,0xd745773af35a660ba0e5c473ce8c9ccaa7c1857e7e7a1f41300,0x433aea305753f988e1ee03385cb1483f8ebf8614c4f3c5),
    (0x433aea305753f988e1ee03385cb1483f8ebf8614c4f3c4,0x38620c2690442ee24984bf314433a91cf461895afd5937,0x22f4a5f3e1c6e0c96c9eeacc6de245118b97f96f1d7ad3,0xec7350e38f61cb348eee1abe8ca8c804b7d35b1),
    (0x9c81bf2e4c2d15a6eb3ef3e6ab8e9c9956e832,0xc00ac14a0c3b883c74e9ebf59fc0641e2ddb7ed,0x5a2f9c8e8041d1563e188604a8d4aa575d219fb,0x2a75a16430488267aadd9f7099e690ecaec5),
    (0,0x10b434619068551a607de98e557c7c435b78,0x21bcc3382b6bfa95189bd8c42c5bc94cb525,0x59e3af2310fab68c7ba7728df06d),
    (0,0xfc5c592b4898460272af233f94e,0x27dfc6ab889f1a6421ca38378f1a,0x602419df5dd4846cf93),
    (0,0x5c121b2594caf6d1fd1,0x3532cf5d0b15acde502,0xa529b22d31a29)] (by decide +kernel)
  · exact checked 2 0x78c4031c383d860a8306042c1741b55ecfcd0330a1e0828102 [(0,0x312d3ec1ddae3c5268aa31b9a39e6facc16efcba51d17394c684cf1354ceebb380c8218e69483d44f3410e37637a639,0x1ed2ef4ca8d5628218f3fa2f9e169061adbfd9c54580abdbe7e0bfd166da2086c1bef7e8c722dc17380c17c5d4484c2,0xc6f55de534f0e98891d7056f9676160176cbb486c1b620ebc83b64b3b45a980b5b28058c4407090f97dc0d1a457),
    (0,0xc496aaa65cb46d371bd237ed2a77ce67b8b25ef509da0a005918b3afe011735313eaef34e40b2c8b0f40e238463,0x177b0b352831b20a3e7614d6d12ac1a0c5288471a5e150dd424ae9d92da5f954157bf5119a6eb663efced7cccd9,0x1c6c31fc2c226a813967dc34833570dba341ac13403e9611130d7b3f33fa87484f9f8bf80957f7ebede4746920f),
    (0,0x19dea35b40936a6f1661f9c00b5c6d3be51aec0958095f84310ec9bcf63063eaf1cc03a62a4ca25acfae12c073,0x27175663bab621f388788211a8cf2bdc21679f1ed1fe2304c83672082be895ecffbcb2fd7f8202735128220433,0x6d28e0f8fa16b15f1ff604f183275d00558337ed7d9e4839dc57c73f9955e3cf718abdd7783da4f71),
    (0x4640f6292f1338bd519fad330aaff15429a3ec0386133b8774d9a5be50dd155b01bd2dc6e287df090,0x3fbdfa784b5f46aae5d77346fac08dd60aa747834ea1dd4bddd5936cae04a6763b94c81a573640ef,0x3ac43dff819ebe1e8891ef796edbe577ad5bf53c8bd7d45db15fbd71961c7e353a3badd93b5d6827d,0x150626e02813dff4a9247710377f829e4ef1a21e4f7b58b04a7a3f6290cebf60b2c1db91a289bd),
    (0,0xdda31528d663501c8324cd927768da823021f384a43111dda67743a79c1571b6ff624e98aecde,0x12977c7126112f62f65cf1a466d1c9b7703a3bc0e49a5cae88b2593cc9c66cdb28c3bf69b84ed,0x7bf15ccc189afdab0181b6e21fd7acf2a0a378164fb6d050350682f08058c2c716f),
    (0x7bf15ccc189afdab0181b6e21fd7acf2a0a378164fb6d050350682f080589180dcc,0x4107e1d907afd3cfb617098b5baa147e782db526bad26d51fe391534a0e10929b38,0x58da2410a5580cdd6086cd018f91179012c47f638f389455db94c732078eac5c282,0x74583cebd82bafb81fc2daab0a642d4ed0ab98d99ecc4f44a32e15f),
    (0x74583cebd82bafb81fc2daab0a642d4ed0ab98d99ecc4f4471e7dbc,0x3a18b9922a15df6bf32f6ce741584cfa10c375b626bb3dbbc87ae,0x591ac88d43443b7aefbe2768f19a4ddc16a775070b68d2cc4d321e4,0x666912f9deb1c916c9184ef4d47b10f36168d8d4e80ff9848f),
    (0x666912f9deb1c916c9184ef4d47b10f36168d8d2c43e99848f,0x274a2dd17eddc8d8dae12d0c6e047a3fb91ac0a116e89d984d,0x4e6eba493919a4d4566d7b09ec2e3fc37e9d05a2f9cef183ce,0x3368727481fe27ae7636858848a49fdeeaa0ad8a4b05bd),
    (0,0x26a94175511db05d12b77a6bd96c29538f5a71992ff829,0x1d7733055824e5578cf327a26fae174c093348c4b6f064,0x1c91251a281341ea6052883da0237a90dba6fe3947),
    (0x158bd4c8652b529999d8a5fb04c2c93531b288c148,0x7a726785eddf85e798f903fb8935e9b02720f3323,0x138a6f58acb84eb87a6b53382cd17380f7c74e557d,0x429c61f3f0f23a34b8e30b304ea7044a067b29),
    (0x104cc8785e7f31c68607d702c1be46fcf074ce,0x37539c3cb26c7009c1f73845010d428758eaa5,0x1f82a8efbbccbf62084b5e26521d8a3e519154,0x20c086355db37a0dc64f8d49d1351cd),
    (0,0xbaa54cd6fcef42d3c1c7129f7f963c,0x61652ea13f0e4271dd03edc2567e36,0x69cb0f11f3807c86ff66cf1920d),
    (0,0x102d5423bc61c1ca426b4433e88,0x24b9096644902706b1ed7f6871a,0xafdbf60d5e3e395ab),
    (0,0x4f45aabf015c4405e,0x44e9232c5eebddb02,0x16b72fe4fd)] (by decide +kernel)
  · exact checked 3 0x1f6a2c1c105020a0700dc7d1e1408103b0371f5239d62c1e0c1c10302060900e7479006e141d081e0818103 [(0,0xb9f92b6baa9031dae1c1375d86073b206531e907dd58692da81b95b778eef058b902c0d709cb21bbb03dbd16102277,0x5816969c9b8d3a721f83cc0b38042a906fcf0a4cebf709d869ffb6f114cb74763d1a73550b3341bae4f23ba278f5e92,0x134031baf9b5f8bc903b4513cf03da8e64a06cf8e3a19d7a6d536303ee3290c1a4d8c168ebeead336aaeec08bccb9bf),
    (0,0xd15160c0e5b6a828fde68565b902e4fac0a2033569efa7380e59ecf795b29e47fcd0756196f02f1561528929580971,0x2f873bdc906633782c46eef80076b10b1a241615a0abc6dcaecb6c9c7bbef9da0b507e772c8c5c4c8c945e594bebf2,0xffa71eb4ad67a6edf706fe839dd6e87318bfad937d25f49b7847d5c87bf1e62593539590c00e229b2b3),
    (0xffa71eb4ad67a6edf706fe839dd6e87318bfad937d25f49b7847d5c87bf1e62593539590c00d930d2b3,0x76754e1d4ae2381369cca898f8c02667b28a4468ed15c595aa3ec2ac30d170b93ace5a254e46b43e31f,0x3a225b213c4951ebf42d8e73f893033693a14ecff7a95002d9d32e64c4d57f08aee711110f031e31ab0,0xd5e12566a1cd834997729c09b7eb020ca140fc4c87657d293ccd561eff5a8495a5506e61184e6e949),
    (0,0xddcb60ee0d8dd6bf2751265b9a71b18d3327c7458009559044afdd0c4435a8250a8c5aa7b6c60cad,0x718540a56560e0f1024c4ae7b7bed190ae89769552c5de6a3b2c6ea6c70d53f09501efa32f16655ea,0x3b2d0fcbe1bab669f27a7f3e18345c7991cc64a650c46bc422f053b3edfe41bf192f),
    (0,0x2cd433b4371455345147e7adf59dbb33e8f3a2f39b1bc8ae1d1c4c86f37bf5e423cf,0x2b871018e416c60ee79896809278bfd5f1bf37dad103b8f89657e964ae6d8ec1b705,0x2da7e5c13fdd36a72e8d1524d36133ae1856d30f8fe75156f7d66eaed1fb5),
    (0,0x445130eed629b19f521e96353fbc401abd9926319b84271871e0f9b43665,0x2adc69c994738148e84b71bed7ea6686312c75e33a3cb98d0b4ce70afb2b6,0x1c60973f814db696715a08418ff28e0113cba119d5f3eea5015),
    (0,0xc88a4f825f2c9bf4a1c194ce8b6c90dd8c16fc3fdae16bf9c3,0x9a1f5d6fd91f4a5959257357b8441664fbce9c6e66cfe6c16c,0x7717768c9c8d7c2bd34fdf803c9a7d6e480eeb1f5f6ff19d7),
    (0,0x307746ac76701801a1f6038b05fe94244243bda5edc03e023,0x2201cf678142ad8d5248bba0c75de1723ab3a716384c22aa6,0xa98c46c5a94f80a915236ab60e6954715450607b),
    (0,0x4f8600ed9eb243a1048cc09165f4e7b5eb97cdef,0x900e45e4f51b0c33fbe3617d8f9de65a4cd01580,0x328ac655ee753f25487a180becfa1),
    (0,0x1a4e312682a5e28f44d48cdc9c751,0x2f6adc809e1d21500542e12346200,0x32a8da2dca43ae5c601d),
    (0,0x7fdc4203adfc46a8190,0x1335cf05a6d770a2329e,0x498aeec95e67)] (by decide +kernel)
  · exact checked 2 0x18e1c1ec307a10281020490631b88535b85062141c10b021a0880c950900641c603bb120e0818103 [(0,0x19a50cc9f1da27ae1d300e8aeb2acaa7e307c6860233279218ddea807709b5a69de83271d5d0175af67d2f15304c665f4,0xba90cf28f733c1902588d1fa679788394876eb23ffb09e214c294db155676b2199267f47bd948ce0cd740dffa27b22db,0x31375e62083496157160115ebc5c77f6bb045bcf14a3e5a84545dcabc6e4a4e5db5a5376f8576ce04ad989e8ddbaf1),
    (0,0x1ee570f050c5e7445b72a0ab1c0207298ff610ba3f35d55e9a06a092233ca9488df910ad40f363291d9199d90fec71,0x1a3092dfa26fd37f7f8f8dd9f53de2c825caaf0882418e3d84dd765873c0227f9bfc5d932dd329e6028af1d3281c54,0x4d4bf72d98aa8a57136f9da2ec266de1bc7e35194165ec9642a9a4ab87ce26f47c2e63c641eb60fde9eaa780a24f),
    (0,0x41b8ba304a803328415d44e4af35567d1029208acfb7e39ad16608d1dbe8ff3bedf02211031f3973a21449c04b20,0x149460a545451d5a6bc6e1a3a248599918e60cd50001fdd0b12e653aa8f21d9630c0ea8d6db4e63954911f120a55,0x13a183dad17064265e553c5a2397fb66073c7f435dd0bddc13e1b724e10a5fb012c5c9fed61bfc9bba392c06345),
    (0x13a183dad17064265e553c5a2397fb66073c7f435dd0bddc13e1b724e10a5fb012c5c9fed61bfc9bba2c8a06345,0x882c3133fd65719c80c7ad746d823d94e40bbff88d9063600ad574a3734680719f19ef03349068efdb651050b2,0x12a58a417258db45c29d8cb2a8851c020df787688467c92547d6e930279d32c78bd7e12a74666a294f33365b239,0x126e266bb02dd9bceeb27dc7d76b4e4862d45f38f85fe2b9dfcdfd744a22d6b5fcc085b8b51fe1),
    (0,0x1396441013513efe6ec2821a391c545a4711271e0c0960f1835af7b8439456a69a4a065840c5c,0x4de6fc9dee61905367922f5383c6fb1fd55d78caabaaf4f03c4afd2d6a91393f6bb5c579aa991,0x88577f83d0847ee52f64ea8bec68dff6a5c106c8c7ec05827bef7fb1f53bd0ba4608113),
    (0x6a828d319fba32f5ba174f9e4a2622565019de130be5010cab099e150fa775414f5c6f9,0x15184d723fd0f10668bb6a5f0eb0979a662a01a295cb197e5d11ba92413e149a71690de,0x663279af365574f658b60383d870c70bd26948c41b0010a531b155bfd620e424496825,0x7bb17ccb7826b592fc28f0cfff7e2712cb49fc8a99730e3e604c5fdc39ebbb765),
    (0x512463a8fad46b76b251c64590f6e4f50d874d3bf0dcac8acdeb723c212b725c6,0x28b96d1060d9bf7f720efb1f67de1a1f2792308a18618410cf36372f72030356e,0x7b3a77a08c54bf7e63999bae766c680df6ddf2919eeccdddb9c82acb1629c5e47,0x22da573a93c4c3a807f845160d5f8820e246b9a6022f73645c94b2ad6956f),
    (0x22da573a93c4c3a807f845160d5f8820e246b9a601533764e7b715d36956f,0x585606d6076e88daa1d8beb825d83993e567c4a3a211b4da9105f941b452,0xabeb1aab5b090d98aebdfea692dcba6fa6e5c4539b44827e9a1374991174,0x981072e59a9d9be60787eb2d17f0a5fd1a663833369eb22c689),
    (1,0x3715d45c67cfb371b775696804aab8c2e0bf6f03f5aea8009ac,0x682ad183205f1c67fa561d359a42dab63e9002763e75dfa5e5d,0x2dc684bb4465883057910937a3ce955b8d7e548bc5),
    (0x2dc684bb4465883057910937a3ce955b8d7e548bc4,0x13ed2f8bd3878873af6f7be2baffc7cbd29706733a,0xc3429bfd4444389157d3b75a7a24a43d99ff8cf3a,0x12e8ac36c8314433f422a01b168b9fb1f2ae5),
    (0,0x11adea6fba2c2bc511f625943edc51be6eac3,0x121730607366f0a989b6a738187515bea65d,0x2bdd471d193f83c865dbdaeeeb638ca1),
    (0x1ac9a4514e3a042a0679ffe545a163d9,0x20f205e3ed89ec4411743539560dbae9,0x1705268f00204df56346307b112e6a20,0x7424de61429243efaa5b2682cd5),
    (0x2806144563d9f8dac1162a98216,0x731c075dc35e1ee033c7a0b2b1d,0x2a1b455630f6cc6045897ac45db,0x9ac2082afc43a32fbf954155),
    (0,0x3098aabe5c8464e994ce603a,0x5de4c6a40f19304c1f0b50da,0x75cc18773366f827)] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a6 : ∀ x ∈ ([11511329,11611629,11711831,11811907,11910319,12012101,12112207,12212113,12312359,12412347,12512001,12612217,12712059,12812343,12912917,13012931,13113119,13213301,13312007] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 3 0x62d140ca181c107020a0940f8c19260d38806c203820a04083041a278ee2f517e141b85068307040c08302a034e3c7830c385020414c0d779b52e0e0828105 [(0xe8e36a9eaaf36ecfdad086a1166e7f6aaebc80b8a2f421fd9b09d5344d40e743ab2508f2072cd43e0e660129a24791895,0xdb5f940b5e79cce05acb94a11d022c12a0ba116f1df1c5de9d475679803f69d486fba1397bddc96b99fb664f30742a8ee,0x964dc98035bc229fa9d8bad43000af6c3f0c523d04853c6db14740dcd240dfb8ce6b3177c1161e04083f24175706b9a69,0x29730602a028b6e3c9eed2fcb7c9718548ea5975fbdf1a07cd4e71ab75d05ab4fc71b7531c5cdc764956be174d47f),
    (0x29730602a028b6e3c9eed2fcb7c9718548ea5975fbdf1a07cd4e71ab75d05ab4fc71b7531c5cdc76493481014d47f,0x109e344ea2d9bf9c548b2dee3c2564fd10fd100b9c342277e44f62a4a2e051c5f14c9bc0d98e62799b8e21b19f605,0x1bcfc50b860df24f1f44ec94c63a9b9e37cc1429ce5b91b70e7965d08319a88f263a86127bdf3a16094c49cfc9ceb,0x53471ea3cf73767661cb94af37f130870abe10886d44d25c39a503cbd61d0b1324e2b51d9881e43397f905b),
    (0x75a1722f1333f359d5ad02f800be65f252069663e14a6729c1a90fe1782770fc9e5bc2d7bc7f0c8e559d39,0x4fc5ffa9e520de5fdeb19c7a0927b99e2135dbd05bb791e1c36bfaaf3ce9c8c8cfb48c268166ca2f12a0193,0x1cce7f3b8e733b39bf83b869225f77b7901aecbab29397b5022503bbed567c368d4a62776d1ddab083d6d37,0x1d168367bff33cf49570c7bc034dbe0efe3ed564bce7a5e039b1cdd54ecc0ab93de475269c94949),
    (0x14538f80930eaef4fcfa0897eec4191c35b4a519e05bbcfc3b6621ef0433eb72af2ccff34d9f58,0x5f5f15a7e0a5e6a950efa205ae37bf0aae1395ad9a65eca7e3021ce6442c95f9bda9778558e0ef,0x4570cc5f3453e8d346f89f721a25348c4ee42cb927a979329e2eddd614aa147d5843711620840f,0xa37002c9942546d3597bdab797780353e718414e059e5e9e6a61362ba1ed3f123ab430e05),
    (0x2096c25bdf000000,0x7e892141dcc8adcab8dd9fe67b36750c33fb2016125773b9422b8f5f3ed8453e51013fc0,0x145dbf93e4f9868b4abe3cba3d10e8e154893a83143101c46d201be6afec98b1d32691f04,0x1b39c546df92119f8cf59ef436da18b3683e894858cd7260994d2a9ca3171e51),
    (0x1b39c546df92119f8cf59ef436da18b3683e894858cd7260994d2a9c9a1e3e51,0xfa1438489641728bba51752ac28d54391010ca13832efa93e73b6a404dd69eb,0xdc50a09a551f3587f46452813f67e83ae203ba517c2033778f65ae9ddbe64f7,0xa3091b1baf949f6d96f63e99fc1e84f29d9c733acd32dee2e16bf02617e33),
    (0xa3091b1baf949f6d96f63e99fc1e84f29d9c733acd32dee2e16bef9689e33,0x2fee0b43d025ac434b34b1f1ef4d116117331f24449c7a3855fd331711ce4,0x24ff193c929b34587c8e946638cc40ca12981dfcd837ecf6399c2d3e8b129,0x4f4b879cfdc76fbd81a401552dc0a07fe4896fbb19a4bfd4af66c1cb),
    (0x177a6bcdf8f539eec88cb2a81130b8419a26a228fdda6a743980ac4d,0x627a21bb30d238717d4be3c9344c38c78c10dff27cfa17e1acb4616,0x3f816e70509ec0f971d26b22f493d9d426407c20d1b55b6e942f8534,0x735696b5ce395cb68e05d3649fa2c383c36885e91801ef7a7ebedcb),
    (0x735696b5ce395cb68e05d3649fa2c383c36885e91801ef79ef30dcb,0xf65d7eb00e2ab6bc225bb3d75252db5e92bb1b08f8666d7a09acbf,0x18043c8f768faf0ffbc5384d935390bf6ffa31851d0dc106c302211,0x5655c62548070207e6911600777f804735bc47e5cb64169fd079b),
    (0,0x41a2b557b6d6e88901c155e26a274bd8a612ba931a6f45920061b,0x3a982adbdee41e4dec668eec304a2972da89fbb65c712d8d3b431,0x332958f9a5f1309c62b4caaaf190400a8afac71ce318580aa2f9),
    (0,0x8c701d149281213bc0ebcef99d3506bf8a1180176cc8dfd33f1,0x19a1cf4b9d8dbcdba7b9f7b55069e6503d091226be624818b2db,0x2baba972ecbdf7427c338222fbbc233e7c1031b023359),
    (1,0x16d8d0456bf3d65fe97e2ac4b2ed35f72210f324139df,0x5738065d3e6d4d9d1584270ae5487c032e2b07081c25,0x1c763c3acc79e29ae72833999f752dbcae6f1),
    (0,0x1a455607aa16b29bd06bbb78f94315b2574f3,0x19b869d9936f6ebf786cd72033a3d1f9c4635,0x6ac20dfd5e9efbb49df8d386d15e7a3499),
    (0,0x58a99d4f76d2ce5db9ed7e052f0260bb41,0x326ec07761e38c2bcee6e4412109925960,0xc84f2ad0d56b8b6225c0112d3d),
    (0,0x4ab44ee52b9f7dd33fbe163ca8,0x83737ee331291e93fc7abe5d0a,0xa68d04ee6a75f8d)] (by decide +kernel)
  · exact checked 2 0x735140d061408101c03009478328f1a0e9d160e0828102 [(0x9f0b5adbbd0a7a2304551191fee7c0eff19a2f456ae71f3cb32281827f86c545705feaaaaaaaaaaaaaaaaaaaaaaaaaaaac,0x624cd53976119154ef55b2e3b59cadadd4df8ef844fde25824b8c2d5787cbd3f28951b7a4ee73553e248c275c77306ea4d,0x376bf97c98c8d354e2b44aa90a094cf1396072e47a7b9100e4dc3f8f49ff71f5f98b36cd430f2bb00f8ffc83981c35eacb,0x13e16b5b77a14f44608aa2323fdcf81dfe3345e8ad5ce3e79346379dc75d9ff10bee83adfea61c3f1586ea9c842ae5f399),
    (0x572c68c04725d4024641282e6ad747dfc9a1c6440cca2b5c92c84ee1132bd986b40a0c86d22572463b8cb063aa9230389,0x11c3c77ab8b1b65228ed4d2a68e8122abe4cf48fbdccb22fdceda7f1d0bbcc23669d1e9d8e85b139d52ced860b9a124995,0x3ed30802445b018027410fb6c18554b385e3c682606b878b0847cdc77fad8b66f849670de11710722ab63dbe06b6e15f1,0x84d6f3c550a26f33619525a4f4a52bcc2b19a1026fd72ce1cec10d056db8d466ca3990e8ce71888dea511cea6aca4ef),
    (0x7c2119dbfff2d01ca83ec200e820583c85929b838e519c6a3c86cd230cda1d741a26af477a68169a029c52d2397e57c,0x53ceea6779464b142544d6fdc29a21e1227dcda9a186165c2b7e4ee4282353d37fb0b1a308c1ffb5058b2467258d49f,0x1c7678cc47a0078cc8db8b852157e35f5bd425a5fa7cb03c9e20ab29850b86f038bb86d7fb486d398b1f8d23c94b8c4,0x2ea615b11927d594536e51587a6ead67a730ae8867e39dfda86a0d5893a7eb1f96ebdf78267f4b8e60ff3e1f5d13b),
    (0x179085dc34bcd46bf1ce53029adb48add3b8fae81d70299657d0175f78ac926f8b4c53e0f3014eeb5e071ca8833e6,0x2dcf8b92ef28183db330aa7942ddef62505d89cd9d2b879672aed938b25dcd9470ebec42224d2e016b1268c285161,0x11c86a3d8d09965a699fcd615098fe37be7795c83ead3a8a638aee7e8a77493abebd4524c76475d2ecded75bd8d1d,0x1e23096352d9f4b5d685ee16bbc964a6fd14f9903855e5d62acb19d7b09aeb388b11557c3fc9f3b686a4d4e33),
    (0x1e23096352d9f4b5d685ee16bbc964a6fd14f9903855e5d62acb19d7b09aeb388b11557c3fc9f3b67a02d4e33,0x8e7ddfca9c2afcd41f5694944a64772178b5e0ce9a6989fa5c907b080e187e5b38970c45c8c1354f5e010f74,0xe87ccc7913e8ef0ea4099e226af9529ff08667fa048f3081979c07d5dc9c75f86f560e3c5fd90ea677ba8155,0x3e9a405872a801a90bf93392fa9ae80a6b46216ee05a618a56180e681cbd33196d490cac3),
    (0x3e9a405872a801a90bf93392fa9ae80a6b46216ee05a618a56180e681cbd331960a70cac3,0x3679c80fa0fea0bffd6f9b350de54b97a559cd2aa426cc346fc1454d5534090e4591d8de3,0xe97c025dc2f47a2c7dfd0354fb79e50625b4b166ec390443e9ccca8fe1a8899b319f9951,0x6ad3e8759a369a9d0f330984c44982bd35e4b4ced45adffec081a948995cd5a2e2a87),
    (0x6ad3e8759a369a9d0f330984c44982bd35e4b4ced45adffec081a948995cd5719c6e4,0x20e8e7378379a501e465200464c3990404a050f10a8adf63681314924368618e4eee3,0x154a12deb4e4326cfac9b91c9b93a96e025f94330de9dbf87c14cdccfa2e032cffa4,0x70278f7649d1e871e9352986cce8af62aaaa3e0b18cbb5fafa1401744bb08c9),
    (0x325808413bebfe2f09c0e8b0b29aa71c1704c36ccabc463d57537642d6c03a6,0x55a45a17c86cc1591b7572cfbf59d294284296de514d749aa8aed901608abb1,0x5da885487e35ab8e949913201bf424e288ee2d0646f381116a89e2389ed0544,0xdf64f9e07dd4a61749feec4d112dc692f0fd261fd9c73994ef31ec9),
    (0,0xac13434495aeb6fb68ac5815db49784965d561126904f4bbb903e87,0x97bdf4c40829bf573c1a1a13871b3189824ca016ab5fefe20f9da42,0xa77dbe7739fcf00a7074007db161f1808c05919459e396667),
    (0xa77dbe7739fcf00a7074007db161f1808c0591721ccd96667,0x93358e6bc24e22e47e6a48c5a0f5931c28c06c5594cf9d193,0x519678b06d08c87c70376350e0c01072f8cc80175ed16f698,0xbf9adc405de2301edd011a2d46bb4576fe0ea15aa7),
    (0,0xc9b5f49a521f350dda333d1584c1a5590c0c3f340,0x8c4ee1e3a8d7521073a8914e69cb090211b7ad36fc,0x70469d195d9e81d661d51ccec9341e1),
    (0,0x683ca53bd139ed26f34f4b3e7535b7e,0x6b84927d3d29bb0b06b90711a166698,0x8a3e112a318c170af),
    (0,0x2bac28035795d3501,0x7737d670227259f2f,0x17107f68a75)] (by decide +kernel)
  · exact checked 5 0xd8448330a17062e08181020580661490cce73b140d840a040c0e418e25200d061408104403635ca50181020cb06c6b96541a0c1c105020c25c0d349b95360e0848105 [(0x26215edd34d7a3ed77468f88d55a5f60343500f9d1cacacdfd487f1d676636053244d11014f444f922cfec0409d107692d0,0x1ed8f939d8382e310d712e73c9bb434396a6ba9a331997244bf1f7455866df1c7a8d8b9575c81a13ac6a6dfbfbdeae449bb,0x1e5a5ce8b6850e6d11e6cdda49a715a8328f951d3ebfd9545fe26a22e35c7575a8b3b8dc56ed74f8377ddc948cc99544626,0x2ae4a2532313083eacbd3fc65128f3e4047d6835cdbc7cd06f964001126a70afb6fb5de53d42c4cebb88f9b84b),
    (0x2ae4a2532313083eacbd3fc65128f3e4047d6835cdbc7cd06f964001126a70afb6fb5de53d42c4cebb85e554a8,0x1e14a57b7c96bbf219b2f9c59c10870e98a27a41e4fa51f516adca44c42278fed03497d2f8d4a9e05ded1baff5,0xa279859f3c238ddc8d535c379c5e02ecd7a6754b62aca1d710fad6b8b1e737dea40e34d210e90a1ed8f29723a,0x2dd4b4e35058ae1bb923b3128965ec6cccbc857b62643a7f38321ff80d69c9c625138abe9e4c2c1),
    (0x84700f50a839ad9eec119c0169094d1e31cd1ae1f4f6c68b9fec62507deba58a2afb8b92384795,0x1231a767ba59ab13b7679db4d0fc5ef7e38a69c526ded576b15efc81edab881b0aa7f217ef23060,0x18cf63e898acdae0acf599573c9e79a67f42ecb2b394645f0b9ce749022ecd2b0c401706ae60b19,0x509d6efe7385d07ee6974120dd6545b5adaddd43f6cb00ccaac3cdfe568306e038059c8625),
    (0x4f48d22f617961de6e0a706f003f362ec2fd6c31fef2064ef64cb3ba71eb511e907475412c,0x105c5cb77b455861380afd933ed22f83614c9c6d860e0c5d215d5a6985d103d3957a665035,0x43d0d48bc5dd8cce798a906c957dba2e3bec950591d3c2dfeed785bf4c9fc819e449c87c34,0x640c95333bda88f97e2040b6edeff0e46a0bc7cb069e7d4e5d09e2cbe515b53bd199),
    (0x3ddfeba2fd629a1e4e4bb3c23fd6e0010619e0817512ce37b3600e4fd9cf4c18c911,0x4d0a0ab2292a8032a72e5b24e74d752b0c8f717bfc8752bac37614a6d898f2f326cb,0x5da99b6b7a83060e8bbbdde00d261fa77c308da9cf35ae7962e920d9f2721ff8c8e2,0x9ed141d61e6f53c8c66989b96a8cff48d543ff63cd0804b6f5ba5752981),
    (0x8702b7e1a27a228ce5ad836ff1f599b9adabf74a00e72385718a7a9d108,0x4a92ff838f1aa82589be9e2aa92c0f6dd9b509386545b7b78c1c62d015,0x94d2630c1443f30f77fa51fc3269eda7998685039ec3345de117e2c216a,0x36ca2cc1b5828789d5039259bd70007cba36c0eb91a9fc9),
    (0x2283327f63a463a326250f353695076b40a2be5ad14cd8,0x20a562ee4277567cd4b3a73e120b19e359ae64b87e9b851,0x2ffcdd882b889f4408fd28ff7ffcc59ccb45d83d31a7a3,0x3887568b3e0b1f1ee869d3c03ba195ed5ef9fa73cbc5),
    (0,0x27e9e793cf5f9a9a9a237c9e466dd0b227e488b9e225,0x38816230039a491873d5bfc96057c72043c0099e4469,0xac472022432e15b3875ae6f2f3cc3325c44a6ccadb),
    (0,0x4314a0f25bae78cf643b5cbfd3d94c65f5f3f0ae83,0x5943e1736ff22c00543bcc155c93d7f50644f2b6e2,0x2a8a8f046d0b339e67347717cac8f756cd1),
    (0,0x297545e480540ed65013d5cf279808b5887,0xd870aecef927195ebe5778d1058c95faab,0x594790e92e6fec451b42dfe9f91),
    (0,0x51da67f515f141d9aa7ea10d0c3,0x410ed2760f2b80424303fbfe409,0x94ab9c824ed80d1)] (by decide +kernel)
  · exact checked 2 0x66c91c0da880e040c1041db60e9300f4b160d060e0828102 [(0,0xa73434d4175a18aa84f6dba3f33a488b205e4d9353111663ef0cd1b7aa682ba29c92d9fee5c44d3427552ffcd6bc7dcfcc,0x4861e34b888f5a73368124227b45eb22783e2c2a3faec3f713f0db120d15ac9bda4d6642317a6ca2370165e23965ed8d9a,0x590cf3847e7c8ca0a6673edf5c8e5ffcbe512b61a2c5a2d5742d0bfb9c19ea705bb167881acc3430bd587346ac1c65decd),
    (0x2aa05c5eb39f8a1b4b7180252ad1fdbf66fe2ae8a8ba811d81f1e7a245d48c2aa9076d0f1fee50cc547e17679ce1189974,0x56465a3f180276f15ae73ee21384d44e4dd0d36ae99997480ee41df63548def816b24d205e51261c276fb8d54cb1bacec3,0xaf9b132ff9263fa3a475f4180ae13574954470e65b750d2b49af566764aaff34b1342ce92cb9175c0cc71bb6747a26f66,0x39dcf728a5d0e33835c7f7a27ac0d7e4e4f589e8ee2910b4c458f08f4cbbde641ef89d9185acbacc043b65),
    (0x2096c25bdf000000,0x11a914fd5b53c9816df8c32d2ac827adb2c6af1c6c6c8c73a1d2189567eb02fb056b0d4010b711ac8212cf,0x28b1a06cea6c1edc88e63f269e7e2dae7be564997d834fd04d3be2549b0dc4153df074515920779264fc6a,0x1d4e4c120dbad83de7d20b8247d6349e15a8d1e7fa80e244499b62c701653ec01c916dd85),
    (0x1d4e4c120dbad83de7d20b8247d6349e15a8d1e7fa80e244499b62c701653ec01c916dd84,0x801a5437f756613360a3efe71f3aa6480ff8a4633903fc3f8aa854c2f398cd5bd90b8ccb,0xbafef8ef150f82dddf7165c62d1b30e3380726c4564256136bcda28d26811bf7a1df3ec,0x1917545b16bbc31a9011c70a9c18be8f97dea0ba688a0585f6d4e31fd930dfa30f79),
    (0,0x5c5d26a31666eaa612cd8bbc117ceed9724c0dc16ffc6df0794c085a7ac12a974fd,0x2665d1a275694db1dc7d9dfc56d7a4bf862aa60a9cef3c0317714ed7e320a1ab68b,0x1204ab6e75646d3bb40d93e75f72cbf02421d62eb2f869b4b),
    (0x1204ab6e75646d3bb40d93e75f72cbf02421d60c75e269b4b,0xd29afb5d667b4711a6b8f0b3563e77243e648775d7d95b74,0x453d1b5ae0385118af31be655f9cfc59ec83c877b6eec23,0x20dda4dcc46f703dd8ab80350ffc495f055beb1d6fbf),
    (0,0xbfdb6afe3c140901f319c1287b094931fcce1120fee,0x1cc20cec8e940f0e50b36881f3a5863a919245a589ba,0x12c7cbebddf68947e986929a833b28ff032902de887),
    (0,0x9c406aa672272a057662ac8c557047f0f8db6c5c14,0x4098e00cc08e884b83a331c9aa0a95928ec575de8a,0x753f247b55f67afd5bd640be77a37187),
    (0,0x5f9f842d059377a9d1144b0afb3e0977,0x20f8753849732f05afa9208606794e25,0x12e0bf9237296205dfd42655),
    (0,0x1d366642201795cbcbd34fb,0x504980ef772fbee84f21a4b,0x131ac42b547f42ce29),
    (0,0x1310f03588d6b73574,0x821c7beb9f47cccfb,0x176fb41c3b5)] (by decide +kernel)
  · exact checked 1 0xc5b6381aa48d06f0c0f060e0818103 [(0,0x12b2eba60b234593406587f2cd8f87090b6e933db9683ef11ecaf8e7bfcf2b12d96e1fa559bcd04c71a441042a3f1ca1a65d5,0xf53e41a52c96ac22f040bcadad98f6108ce4b343d9dd9d32630bb22b26aba9fd2fd33734d9c965a031f39bacaf5ed99487fe,0x1f370d3da742287fbac31b83f7ff451bbf04dd5f0d5c3e9231b8a6689a5232d0d1e11ddf40d3054208fc31f971b1),
    (0,0x14f28c0f2d0db6c86177ed24f18bc6737f3ef13601197af5c8a26c52ced932fb36d8f0c6c4c6725afff0e5d516e3,0x1d3aae56a7ccae53c81b2c1a735d668a9c6376bd90226a7009f90a1f0494f369820e3779b245ba0f4493bc1cc5ad,0x1a17158e5f0daf7f4366ec5d16b351c042d0f3aafe40fce09f9e977349065acd36c2c82ae1248519aff7fd7),
    (0,0x37c5f1d2fc7a851be29f920a60b01459a6950c1d9474b5ebf4973eb4ad2951127b2424a1986f5b434717c,0xe7827c468397dfa704a3c458fcd98e53a43bf844ef33ffabf50b17f1009a023f2b20e68132e873c9bb2c2f,0x760ca9ef138cee9b3328c1dbfdb6281a48585c04aed9ac2f14c55f6f577462210d89539f48815e589),
    (0,0x68d9d3acc2cda07af778afdcb7ebb4e0729dcce45f464bccb7a189721f61193b4a7cf9fd722efd35b,0x53810af12e0b9fcc036f870be2395c4cb841c1c2a5335f35f4eecb18c9a8e2531b0c38b83bb54a18f,0xe640af69f6589d38774a21dbe614c9196b76379f258a2f157d78b7ab4adf06aacdeea5894fcbb),
    (0xe640af69f6589d38774a21dbe614c9196b76379f258a2f157d78b7ab4adf06aacdee98e74fcbb,0x9924bf3e0ce8dcec051da585fba52a5e7c118249d03043294763b8c160360971132e7e01b4a01,0xec9551093c286d6399d90767ad99b510e21e9d3c22140f950c9cdd855b0b6ee6fbeb121fc147,0x6b1320c537cc0575d6aaf3ac8748c726b91b03cd8ee1d2a8d3250c4b66261519ce787),
    (0x6b1320c537cc0575d6aaf3ac8748c726b91b03cd8ee1d2a8d3250c4b662614e8883e4,0x3f1a53ca4903288e7e7abea227474af2fdf5e2f80eafe3b7177f7af801cb29dc82862,0x2950d8923d546443839aba96fd499903af28e138df88b1b8b48f8d4b0c681a9dad586,0x8ceb467dd1ac533e1b3968fdf4d20da3b1312cc35ba5abb65dc098c6cc7a4b9),
    (0x37fc920e506d5c4b2c61932fb4fba3a9e8b7eaebdb814fbfb4ceaeeb5b26f4e,0x6328f4545dbc5b75bbb22ad5140cfca1a762f02aa16a21f781c366b0348b0b0,0x306ea52dec3bacd0e13cd200def814fc3a9efbc70704505fc19f4176482a27,0x6122fde6e76b8702b0159bb1da13d10e732d5338dace13b88631e44593),
    (0,0x53cdd4b1b23430eeec537f73c1ebd69aea6e6b18009e725320a924f074,0x4e0503bb9583a88b9f28de013062157001f1f1236e781ca9bce1c7c65c,0x17491b53ce0de233d1d330c8ae2a6a97491a8942d70f00fb),
    (0x17491b53ce0de233d1d330c8ae2a6a97491a8942ce1620fb,0x137f26075e7708ff5c851295cef2284b829a7f776088d785,0x13ee3718955eb2bd7b61b1d90f78cc7c9bf77bcd4a9a1c4a,0x14b2c2f528efe583652d80b21527263b1b7422a990903b9),
    (0,0x2374ecea5afaa2769af1b619614fb45c011644c0c9e3b2,0x647aa13d6bdcf71eb2584f1e56b4344dd79b2140d3774,0xe8e99fe00a8b7ebe1e21c9ee7ac8115f75a77af997b7),
    (0xe8e99fe00a8b7ebe1e21c9ee6d04516827cdad5997b7,0xd86239d0267336f53dcd031fef74033b34377a5164dc,0x1b62336102d125a431e36ba2f3c79510d4cd3c82ae3e,0x192e03722aa74bf8e0a9b4f791c8e46f68ef1df456d),
    (0x192e03722aa74bf8e0a9b4f791c8e46f68e27bf456d,0xdd57f00df66a8d10303a3a976aa1bec502122fb208,0x196ba425ed8655e0aa94d19733a853acdc584ab9cf,0x17b42d1bfaa1324c6180db59b4cc139f81),
    (0xba3a1cf0d4ded4279902f9f1a931c9ada,0xa5db64203fd179b94b29c977060a089cb,0x15a7efa2c738c4ed5736315c276b4de6f0,0x1404cb3406dda540cc11bf9ab83c9fd),
    (0,0x12649b4862b610b1445deb9e0ddeebc,0x13bbb1c5c7ef0cd995f19e978f86cd1,0x6a56fd0a27e1cea863),
    (0,0x2c26e1ff9dceade1c0,0x264c8886c700d9d47d,0x1658c6b0c3)] (by decide +kernel)
  · exact checked 3 0xa48707041408101a83f39a401c4c50310a15060e08181020bc07bc2d973b697966301c10302040720cc331e0f928c06c20302041420e32c082b3fd430310a0d060e0818106055074cb8f06b0c0d84078306040831c1aab4ff3380e0818103 [(0x83618183dd4750d749da5251f54d780e36f7ed87ee5da2d708af1a68ec1385a3daa35ecf5560e323399eed0fda7aff8bd9b3,0x1987265190b1e8de34783665fc04d532028b989bccede3f730f895e1e1e006e11d8f663a23dca3b7cc24da29d1e53b97b1fe6,0x28930006adb3b7f9878c56349dd420f8ac07b381010c5895f502a728a2efb86e9cd7b75715300846fb6d0560d84ad7111ea95,0x466af9e9799fa916f3acaff33484ba4487818e99f6d1b6229325bd334cbca0eb9cba6d96492bd992cc43096dac479f),
    (0x466af9e9799fa916f3acaff33484ba4487818e99f6d1b6229325bd334cbca0eb9cba6d96492bd992cc4308a38c479f,0x3d569a72e44b1d9e0af6c10a678ea32185ca3d3586653447d6bfc26bb5e94b4b3e3a591293eaa66d0192daacddc38f,0x5f175378eac12851006777d7f993e040094a0fa5d322c0cacd4dda8ff02958ea1510af1e3b50ed87c3fb615e82b67,0xaf1d1aff2744a1498adb4a6ce637b65ccfcf10f29c909f816bbfc5ffa5b2418946bae012e88bf8c77c9995c9),
    (0x713aa916d64bebcd17be8dd25c2fb3e38ea72f8fa01f9071ccae176bcd8eb68108eeb63559fefb6dff135125,0x85d426dbdd362ac69f6b76d80ac7cd022b163179519759857a8e6adc932bd1b34e3520764f050e8ccd438427,0x5475d720691040088a04bb516606ec2a80648a4a34da7893e512cb2bd984a9e0e8862378bfb7105643d1ca46,0x7606aaf9e04ca4401abbb7bc6e63ee9b03b86d87e7f350b24b0ee3e2ff810a170cd88bfc126631),
    (0xa923feb2b5ccdcfe4f6e8ad821821c52f746f6c56623637dafdc5e94df18114e066cbcef8726d,0x157147994dff3e89f4d8dc11973bf23992e0522d09e32028de64b084e810a1762081642d1fe5e1,0x420b259472bd02616bbb209af0714c54f02f50101a44d91a15919115fedf323b3160578d886cdb,0x4f75c30e391727628826dba2b5b38a972707305d049d5db3d619df4883dd7295766bfe24509),
    (1,0x4da5a32d96a9b60902ca13d88caf7701a39df9b9bd7a219cde6765def922788d3af4d711663,0x2718b99d612125cc2740b73133bbf9d343a679a29f809e00b1664efdfef6038a01413328cb5,0x4f75c30e391727628826dba2b5b38a9727073497ba662191f58fca039583f37f4ce8d68c55),
    (0,0x1d72a2f65473a505db302576b068a21545b4b38512b27dff7f6734fde955a281fcf4f9eb37,0x2f1aee09d543fab07ad8fc88b5d2ae7af0c51635727d8ca2e61bb2ebf20095426f0b379a0a,0x7cd0272768e10df44458263bc621c69f05c9f057f27ac8df62a8b75f139ed69638929),
    (0,0x34b7b96faf382fe1cfdaa1cfde6682f33e5eed7230722faeb1ef388a1614cf264b597,0x4ca10cb38bdb0c54f0f74bfff03bde5eb4bdc7541075a83fecae1c10bcb2076736019,0x1393fd522a5df0837ec1b0116f1b4003b383b8fef609180835367145ffc2857),
    (0,0x7a3d125e502d515c25f5c102f63356c6b6142478cb8f217ef6a6b6bdabefb5,0x84bfbc7643de26a9422facf815881d120919ed3f40f7f4fe2693f524de0d31,0x466f87e33b1266fc39d26d6bbe3743727809807bbfbf4d308670183ba3),
    (0,0x7617ad7a5460b981df4a5e075fa98f92200e4f272e2a2cc1525e4f62,0x2521166d00a484bbb490763f7eb591907a5f6cd8292b29f10bab880ef1,0x2d1d3613ecf0f314565b07610180e5ab00cf937440390079c0b),
    (0,0x1be78708f64101877457322282a43fdebe98192af09ca3e2ed7,0xf4ece923fcd374ad4656e76f2c1dac11b6f2ac0a9c5962f8e,0x2c976fc49f13b7ec90a90c3c4c7fc5a357315cc1513b2371b),
    (0,0x8e9c2d1f257fb36d595aade9e0a0705fd696564cc05c6015,0x16b12693b382d3f3af8501dc58e9c63132ab8c20cb881dde2,0x13d187020dcfdff75cbce8fe49be0854cba34d3add7b081d),
    (0,0x26d6a05734b7a1fd1b0e1da8dab0b34b730d2763f8e34bb,0x10bf3ad0480f9033b60579c4757e1fef39ead6fac072bc,0x1e4ada9a9b21b61889eb4efff74ad508ff17b72d),
    (0,0xe5c664eef6380edc078dfd1dbab0ddf7e9fdee0,0x15558c1f32b4519ed04f05e7964dd278f7c4dce7,0x792b6a6a6c86d86227afda7bcc4962eb15a9b73),
    (0,0x336d87bed1464e7ce0bbbcc39ac5a387b9c02df,0x6ab3efc3f9d7ccc79869fc283e1c192809361ad,0x3464b5d6db26f34eb08306a7f0a23672d),
    (0,0xd0a4f60b61a1781f2e9d95925cd281bb,0x7ce044bcaea89149752fe46d8215e932,0x8366cbd22488212443c2f62599ad5),
    (0,0x2034c66d59d08cd3592194da9029f,0x18c57368cd990720b29d94bebd0e3,0x2e50106f9f97f095bbfb210c3)] (by decide +kernel)
  · exact checked 3 0x1d96470302040580ecb31e0fd88062141a0c2c10702341600cf9eb21f4a40648706b0c0d060e0818107 [(0,0x188acb9d2518462c20db7b6cf2884f83184d50bf3b9dfba5ae2ae28813d8a327f2dccac6c289507cf13f288d4280bff3881646,0xbd3b921dc759cd97c0fcd66fb0d82e0181bf83dd3aa81bf38ee5627420f1ca284b204361695b46624b11bb265f16cd0f4284c,0x73f387bf2f5cd71bd8abc4882b2eb7a66d245b272146ac05ec31ac52fc5b10a3170e09674422ce13a5c2599c2c9fe639e27f),
    (0,0x44008cdb9c0621f0bd119ed736e1c85bc8913f9d4924b101bdc1dbc758fa79164f250ef8e8342fd52311f782c4bb1bb0d410,0x519aa8c5588c4307303d17a77cb7dc7666eb7f0666b54fd6c40918136d25a29d5809fe1051987506b7b1480ebde48201ca3c,0x29b38a931dd2da1e783a5bdb1b6bd07dab664a2fd5a940a1cfecd7723b678e95fbbe74f45492f357b0699ba3fc27def5d),
    (0xecf419c55b83419057f53de4af6cec0b0a3bcb3454b43b7b95fbf5ab8fff266d1931301c16c3eb83fc27e5948694225,0x20e9cfc02b8f8b04ca432912272fa10625adc6df27d042f284b9e7bf6a16209169bf82a5164c3e8b2c9664bf48a54fea6,0xff07b19b27dee0447f69a95dfcf0920faa67d5bb9fa811ce5f3c7411f21673801695408783cb1c629f1469bd111e4ecd,0x44ff057645a355858a4f925b0c15aacd6aa44093ce9436c40acfbc2c4428dd094fa051225d0935ded850274932621),
    (0x2218afd9b0d60fcefdc0d6770a192051614ac3d47bed86d443f80f744659fe2d310722512072b14dccbf857272065,0x257f48c970eef3bef5755c30ccaf6a8c72ebee8d6a9535f867f287fef17b1e4822f8e133dac28e426565ef1d6b7ba,0xc3b3a624017edc6495435f3e2bf3ad54c759e93a0ed885c88412eb712575e1441c8227c350965f08d2896ef9a7f8,0x16142ab5350111207e2df164d0aac6044b15d73989c90748ca164c704b6b1286cab773fde1760f64067ff4314df1),
    (0x91537894e9c018bbed1b39c02996675c5c2b22661e4bb734ec1975ed41090a1f5eb9a59d0d31c843df28e32b58f,0x9f5df250b9386e0565113139d547c64f9f04a5e3792ff4204b660c7163a6ceb218609dea063f3e85f590910ff1a,0x6d4dcb71b20d3f6b4b1fa76466b5de7f38638dc43b38fc1bc4ca49ba7a6f0f9105d440ef75936a8e938de464470,0x2a93d8de2b65daa3e746c2913d8cd23b62085eed457de3b1e0ed00066bb590c093f5e6177ce7a3148e1652bb),
    (0,0xd2bdb875f2621d121b196f57ab9e3053b39f67a5b4d22b02457c9d03fceccaec08fbfcf8652dbbf4724baaf,0x252ef480ce0ae90e44b7ac9d71dabdd7f712e5a15371dbdc2923fc83a8797fe9634eb3d4b87cd023ec0835b4,0xfdef91edd8dbfc7bdf7484b42fb635c8d3b6bf18747143619c8a88433ef2abe25cdb25880878b32441),
    (0xd7c4fdbcf9187191c62e3e66d726cf1486dac3fb7bbaecf654d6a4e0283a2d1a343514aa9fa1dfd7af,0x72efe1f9414b0d93d3d9980bb29702349bb732d8778c663a578bec9de8a7a8f337c3492426dce98b80,0x75dc28c4e76ab4927a60f4256b7ecb7661a379d8b5d050e625b389be9546fa14d43a577eb9d0e0304e,0x1e7dc97a37d168c3778781c3fc1f7c21b866a23b994a03e15bfbe82e57ba7f2fbf62cf346e7e35f9),
    (0x1530c240357ce4259ce0b92391c51ac83b056120bc53e44593900f62e715812e5224ad9f57a289eb,0x5ea24650ad14f51da4d58f7e306ee6a68bf30e27c5f042efce7138bfc8d4b67c0fabfb9f05098a7,0x12ba755cb9bff81be32ef76709a2e63b6b976edb6a5eb2053c8adfda5944d082c65c0c04f59d2c70,0x3176a30ae8acbcd3208dd87819516486c9495e1727788d58cce9b2e85e302055949),
    (0x77c5290a85d2bd172ee4019883583bd76f8d3fc9395730117a0bf8b47e620d4ee8,0x2b37cf9e5527a5653a3b3b17c0cd5ec1f6322a2d885dcff438870c7a3da6dca3383,0x1271326192295bfc8820d387f2507ccf0043e4c2c6480ce51f9ef954e62fd047854,0x182a44fd6d32c469c08a68f0fa07c93b32ddfbaded7562fdc31026113183f),
    (0x182a44fd6d32c469c08a68f0fa07c93b32ddfbaded7562fdc310196f3183f,0x10b2334a829b176b56c53f9199c34b67718daf43486f5d6707f68bf2d9ca4,0xa01bab01be1b4f59d6e7e3a228242fbbc8cd02363026f80135234749f639,0xd8cacf5eacc8d130f2a4852e30975ade86bbee1affb8bf445c275),
    (0x66aa0f0ad589f1cdea0b3e5c6e0add3ffa15ee983ce517bd513f3,0x5efbce91a6c992bafa28cc0b741ec515befd8f7ca0dccaaa4d053,0x6216611b51f62d9673079dcd7a262928a9cec76f618d976f2fcaa,0x15ade18977adae84e51073b7d1ae395443dfca09a46eba1843029),
    (0xb9b0d6d96463f0209d5d7ef85f620c48d7ad94194f5ead634468,0x92b242f1bbdcfa52471cf4a27536e8fccd5096115a7b054b42fb,0x1c5b53a06f3bc949d74ffb62d157727b8ebfd2e98d532529dfe7,0x110b3531cc72ecda1514b2a2669f01bfdcec4688b1e1228075),
    (0x8ca070db2605598eced741ac69152945fcb600e37a2ca3ac1,0x48e44386ec2cd47d9640696ae4d8730969a6542b4865ee024,0x9affef8139e2f14ab988c462b8d6145813f0ce677ac22a6c2,0x2ad05911b2c21f4561160f6a331eaca8015c9949),
    (0xf914bb25e45578713279eb63300ddcfc0de2ea8,0x166f1a190795b8edce58bbe41ad93ff1a46e823c,0x2166740a409634bf8a4644e4845eb982f39c7a2c,0xe457305e640b517205cf5640baf06acf108517f),
    (0xe457305e640b517205cf5640baf04891fa8517f,0x33118999f02dab26f3a3baac77f413c9a505b13,0xaa6cfca1b1ce41f618a2866047676926cc87d9f,0x1c2ff354ad4a488052ae37368b57af951f39),
    (0,0x1ab92cb8999c6bb883dc2d15533f85d3060c,0x1193e6f30edc72b6bea281c5f7355eafc30,0x110e8684f4bc9df56d20bfb031d853),
    (0,0xa8f75b7f695822cc6d8f615ba23af,0x10c8ef273fb5145ff98166b5f27c04,0x8fd0bc91d7f735dc94411),
    (0,0x2efa167f13a3ab5f9a23a,0x82109c129e720d88e762c,0xe4d09cfd0db6b)] (by decide +kernel)
  · exact checked 2 0x1db8907c4403c1838206041c16c1879b4e5f508a066141b080f060c08382d83e0c2f2a0f060d0616087810d [(0x8da86b4d2e37dcc2ed82b1cb3c449dc38e49ba7bdd1960635dd8b77ad7a0c371bd5bca4c8005679e2dd8129319c24e7aceed11d,0x83c0953a92d241f3ca9c1a4ae13c1338970e3a6d7fb1c78dda33d8f88739b66802f713f23b357411f3014c9ce65f8f01bb44b8e,0x8422f12f6ca61511e5296e6da48da06701ed220a5a0b582567a426551df464db50c53fe1205cc92a7a3f76ed8f6c85c3d359430,0x967f8d53604bca43c576eb5a4a3dc827533a227ba5effb019607416700d57510b9c2a85f96a6d2bda4d2f4999aba9fff847),
    (0,0x451c0df0a2299250c29aae06518444dd197c02f8dec120ab769d8ce345d5711ecfb42f5edce18d1a7440db8bbe12c771187,0x2365ce67c69f95daa7c17d7edcf7cbaed9fa39113653ff05c0a6f0dc77c0fcc31ba0891dec374c48aa9defb3e168a8e9005,0x33107c98f79b704727900e0a0168bba8f523bd25bcb3cf87d9ee01c355653b29a28cace90c260e71fdb07b266651),
    (0,0xd5c1b23bbc77fc6f4e83f167caa32d49cca1a61dea58ec4d20a55bb67f1cef742565d803058428e23233068a296,0x1ac915ddb975b13bf68410cd02b47f5110fd32821922a5ebbf92476549dcf91a8b6b5e7d94a70b79f9d391090b89,0xd70f7d96de831f429abe1ce3834f8102d4f9af624692c28043155233ab511974bbf796dbe47c99b0bfce9381),
    (0x8d36e98d1d59a0a687e45df15b416c46b92dbb26842cd5c876291a902a929586c23c15c51cd0a232d25e5940,0xd47ce7ac4d3fbfe40b98eb59d95addf79ad0132f4c5741385f0d9312de79058e2e3105531b6774a2a4538805,0x14a7cecef5c05156e6cfc7acca5be1c7e6144b766202544b40ac40d534c2a0935c4334efff4b22f012fcdf97,0x3e47abe630388185f786fb9fb6d2ae0c6760a1fe579fb9407550b5aa78a2804e89884fcf5b6175fb5c183f),
    (0x3e47abe630388185f786fb9fb6d2ae0c6760a1fe579fb9407550b5aa78a2804e89884fcf5b6175f847b49c,0x113f6282f086c473c4fe4236274d9f42220eefd661a1f5962a9ebbab93dd7277960ed738433efa1501ae66,0x23468625874a8ca7f73a0a14432d3d9699cd73a93f076a55ab03c29484d283e721830a27759b639842f67,0x4b8fe1f4e49f98e210a66c113cfebeeeb4fb95d8a0e668cb35f9d7ea796e204afc6b12090a52ebb),
    (0,0x13e1a353d7fef751ef2bacde2ff1d105961290b9b467415e82feb960b2ac94bc03869269dd0e97a,0x219165a97e86238ad6bf5bead5e6812bdd5ea170ac4c28f37c4fb4a617687d023b51b5cbca917a6,0xc876d72059e3d536d35f635548fcf731828314ad52c5bcf88cb6674f128743fb722c26a49),
    (0xa85299f7549aa37533a877d6a3ca5e0226daedc79d55b732b4e69b7ac60c0294daaa6bb14,0x5cf2a6206ff5b0b42fd5893b6965e00382902609c65633deccb1547bed1a2e76b41338443,0x2d9d429981744ddac1fd53ef826b48be46a37783dc3d6ac062df329d6ba6a5966b9876bc5,0x1ba675f2ce9b02ed1453c714974f079ce5dd2be9c69154377911a95818b9a7b510930741),
    (0x46d4551d2759df49af0f2f439d7b52f9c1ebb0f467837e12de7f122c3e4a9b37fbdb35,0x6150ca29712167c29354b0baf011f6e4961fe1f42719db875a320630ad38cfa37d5037f,0xcb22da52b606301970c561412560df44f1d3feb44febd0d09d6a6341710a39b9e98c4fc,0x8734227c79dabae897b84a50c186337a3aa90010b6a90d23a7264200fa2960c519),
    (0xf53927f95ce94302a874dd127bfa3391199a94eaddaecda366dbfa2a543be6817,0x5e8c4892821b85bdbff921b40191c82090453ee27a6594af2c8f72d2e28fb5b9e,0x34f2bbe8f011bc38ee214ce4be8b14a897ce23f185bc3d313ffe844e0435d7b0,0x23c19f55cfd44ad19c7ce73952ea5e02b12fab2ee26b6cde7fb69905bec4f99),
    (0x4889be90aa8000f0caf68855a759aceedaa408ecd4fe2730394e0c3158df21,0x52a273f5dcf09da17daf5f7208e181c0e9af2f5f78bdb7f0817f0364107ba5,0x171eb78d92263a7c67f33e95215c3057c23adfbece3797582c8d0b2eb7791dd,0x8abdee0333cd8391acece67ac712c04b7aa9b3a18e52b1c0d),
    (0x8abdee0333cd8391acece67ac712c04b7aa9b3a18e52b1c0c,0x7441d6d9810259b5330bd55cefd7cc9fad21bb1ba56b9a7aa,0x1082dfdf6df5287749adf17d7eb6dfa0cf114ec132f4a6ed9,0x130836fb443a19687086076698cd3b998be5c047e215),
    (0,0x7b499bed85de216ee3c626076d9513d55bef54b01a4,0x8b4ab667bc5265233feac12c873dff6ee28254d4487,0x677bebc24c61eb06f898e6793dcc635ccaefb87),
    (0,0xd9b65081ce1940847988bf6af8a13255c8386a,0x1bb697bad25f7b758a9c25b613531271a3fccfd,0x57fa02ba25012009e6573f6b4c0295c9),
    (0,0x4c76d2aff03974ec58e9e1dd8530d2a3,0x283df437a196f295294f8b9acdcb9d40,0x1bf16ed08e5f8c0bbf9a8867f),
    (0,0x103ac8f657eca9ea31c9b2ae1,0x17f9ca8308ec578383fbf69ff,0x4e56ef838137981)] (by decide +kernel)
  · exact checked 4 0xc6c48358606c203020e0960c15c7260dc283c1834183020e17e0e6c3d61cee978b0b040c08181c03753c78502040ec0dd4f4883020416c0dd4f6481ddb180d060e0818102 [(0x31463a3,0x1341f7f84b82107d66de7bbab16c3c1c9bfc26f2c2d19bce973497a37baae4023e2813ee241e1c5e178f7fa10e59555c2f14b06b,0x13c40c621e8997acb632c9f16c5e5466e10e2b4fca817ac6318df9f10f4e771253c19c5634edd6215e4905b629ab27da228db755,0x18d5814ba0409a19388a9fde6b01a838dec1a89ed4363f215fb8682ec90aac822f9fef74d3c5a8719cba23e33ab46a0b23e9221f),
    (0x18d5814ba0409a19388a9fde6b01a838dec1a89ed4363f215fb8682ec90aac822f9fef74d3c5a8719cba23e33ab467e75289221f,0xad96fc81029b31c3b61708293e81b0b347ed5c5893dcdcd52033badca8b9c546b2856e07c74b9d08d325d978508a63d5cf7461e,0x797ab19976f32cff15478c055c858f9a1bc8d9698c29dd1cfa542b28ca99309d1d9229f4ecfac77ded0e8f3483e24103a3da60d,0xb5a49bc2c004671edf63a744e2ca4ac48930b414b117bf1ffdf75a9b794acb2fbd162f86054f90d3bcebdb7b15e5dfad6b13f9),
    (0,0xb216a339b348d689f14580d2572f0910b7286d172534f765c6311ac6909cb6f9332b643c0e44a12cc71ea74b14c29cad021044,0x911919689831ff86366221e1d5f28fc4d5b1479522c0dd64dfa638af7cb7e9b7fb8a466918e14de214f4612ca07dcbbdd89af3,0x1890836a880c7f008612131ac2d86a660a2b1992031f79ba7cf6b0cd810a789b002dfbd02092ff9043fb39776528c69d68a3),
    (0x1890836a880c7f008612131ac2d86a660a2b1992031f79ba7cf6b0cd810a789b002dfbd02092ff9043fb39776528bda488a3,0x1696426997d8fa47cbe8b39a6473642da24899a1b7ac34855d931691c2c8848c2a263f14381a9967e282ef422561ea6db5dc,0x24663ac68410d73ac2988f4ca9b406bddce9a93da0f342179c5b491c70ba6b8d138cb575baf040bae10ef77d5e1e986234,0xc4841b544063f804309098d616c353305158cc9018fbcdd3ebc1a6e6b7af8144b88779e378a4c748280f25dda5ae13c861b),
    (0x33b1efa4c095b90577a228ce37f1c7007a13348228c8ae528a9fd2f0460e06fef87a9f5f51db00ec4e9de0e545a8b5f8284,0x5e8c62bac9f88f2c15ea904723ed30455aecfb70621351c356de35dbf5b895ee4a893f12e6e70129201aac8263b796a84c5,0xb4927e16cd146f9d1e573c8ab578d03ccbef138f615d38727820ac190c4507c8ad7f5b9d7228548d7ca3e06b5b9d5945bcb,0x5682613b8f8406279d6d065ff0a91804309c8c730ca0bf7d41415ecf3551df3e33e15b5e9fcdaf5dfeda3ab),
    (0,0x20dcb2def355e7f9c04cd5130793f38bca5a08f5934abe2c34c37c4d3fe8b19a31c7d1e095e839834edd9bf,0x13acaef651cabfe323d5c99b7bf2ec2659037ad5b19d30631dcc92cd4d24c913ccc8ffe39dfa3effea11de4,0x48d9953fa146c1d08491b486afb6d0db1b765b5368f38aa0d7e78ac7b4b9be96fd213f7e87cf1a583a456d),
    (0,0x4fd0133fb8b966f70ba7e4d9e85a025a1c5054805f82fdb2dbad50d7ca85131715879f7cd9b8f08263215,0x31a5679e88806f7d7034bee2d64e1ae36054b2c577821b5de0d48b5450b09581c31ceba1995f4cd9eb93e5,0x229a88cc3c92a0b7d2adee165e67581af69af77b4037ed5e0ecba4ef089e0fb0fca75b029498d69),
    (0,0xe046ab900db31e049d63b4274144f9bfdb4f9ddc734b57e1adb02a77720958154363315301a5d0,0x162bd60620450b0a9bc5d1a4bc4f6bac97510543a34d0d4189de0bfbaede41c931bce68658ecbf4,0x268cb4356bda73408a92fd339ca67dfeb41481d39bcf0dd75087362a66fff2f1d),
    (0,0x7deb5aad6e82a16d607b40bddc38588d1fbf4ea58e59d8d0c11f93f11d59a36c,0x11a52946cc04613f4b4ca447612c0f50361d34df435fa51eac9505c1d1d83609,0x67f68e7b3fc6c89e6089da625b218e61936a098f46943e91edcc5437d9),
    (0x5c8cd98cc2b05e551437c8b2ec07daa1c7c97ca3c0db1017b17f2fa520,0x61f39deee38b8b4678b63c0f4fe3af5d95714a8c205d09533d586aa497,0x43dd79ab60012e2c0671e6489ef0c09923fd00e5a2ac24d6d9abc68036,0x53f524bac0057a715d4e3739a0014d298e0938ff8a8e33173b983f77),
    (0x53f524bac0057a715d4e3739a0014d298e0938ff8a8e331671783f77,0x53d894bb4b76bd2cda251f0fb54b3e69e3e602ecdc50ed592bdd1210,0x2518d0bf32e6eea6ff0dabff58ab1ab6a0edb817e6a61447ce16cf9c,0xc849fb3c594fcf36b4abdd2a12f282301ce701697),
    (0,0x780056a5e3c4f7e96aa5caf00614a90e362c0943c,0x714555079e975fcbaf6db077cc2ac9ded7c51952c,0x2f590a35b167b15c15b702fd7c6ec0fe49051),
    (0,0x1dcb0f25f3f812fa4a3b2e7116fc47c37d20f,0xc901c2d11894a088721f191013f4b68b5731,0xab00c7321eec9acd0a95261765),
    (0,0x5ee79dd77b0a370850ab072331,0x5e79a093db6af0a03de00cab7c,0x79a31b150b1197c3)] (by decide +kernel)
  · exact checked 2 0x33a201fe1c18850604141301a5827299430310a2c08181b033a84783f0a0f0616085810d [(0x3ed7646a406518c8445ae282bce84111db4f67c34a5faf57b3319bf05a0a5301cd64e8d9a5aaaaaaaaaaaaaaaaaaaaaaaa1b1caab,0x1a2a38a7c3815168b5c94feceea050a95eddf85a4c5f43dc150b5c065bbcd342f678acbb996168206711b3ea7f5683e998f28fe82,0x124c73ffb8aff79f088b9caeb095a341895fdcd1aa2a2c5f24783c8f0d535efcbb9b5012617b25acb64c8faf937e27308510b3b41,0xa793b670abb842160b9d06b1f7c0ad84f37e6a08c6547e3f332ea77c0391b1aea3770853ce33a6e249c1677d803198e95ffc091b),
    (0xa793b670abb842160b9d06b1f7c0ad84f37e6a08c6547e3f332ea77c0391b1aea3770853ce33a6e249c1677d803198e95703291b,0x4abf477dfe0725697d98786168e242b9c0fdeee6a9361df60813911cef7846587570a560e234a3e2785250218e1e7b8c35e90007,0xa6ac762aacb5615b57617e0a7b145411f5bbd799c505a65df3ccbb898d175cf4c9e923b89852e40b52d964479708ed958c28a6ab,0x4b8cd77d323602e9028a91765d467e8c7a6ec648f03944fc0cdcc534c2418f51a679fd74f8f29a62d153be9e4c75d9f929),
    (0x2fb657226617273ef8de8c4450cb9603235c52d2d83d3d105d83e535763edefb66bd6f038c3c11364ef9dbbe471a199d8f,0x15ad2aa28fbeb6f68d12e3d2e62ec29d73f32ed8991d6b0b06a69b1ed38be7ce4b9f366db11602497903e1d1833bfaf624,0x1b264357531bc5db68a91270a589260eefb06571e417baf6618f0418f5eaefea8baef78ad39d39afccd3ad5e7fc3f4134,0x131d739b8a77648078107686b9cfc4ae61ee12f3fb706bc766733e2fe72caa913cd94fb6ecdd68daa1fa9f5479dcc23),
    (0,0x433b05d194b16872682f151ce44216306827294a1aeb6203fc45a1d3711b1db8b4a029d2da6a5ab98f17ce8c83f098,0xf0d5079577fca28044f115e3f01edb85b004ac51d27c9e83fe003af9601c4be480cc256529a1e6e80349f6ba3e181c,0x5268101792cfd06774e92be205d2995c7bafe5120d13657cadc37e0504ca8d17f5e433fe8ce3ecd3f9c43e57),
    (0,0x19c9516dfe7ff9f64d9b0257e71ebce38a2f0f8b6d6e4b26bb01d7f222f215c18a37fb6b541d0fe77b22c516,0x36956d3825af8bb3ca86a82a3252f5df7f4504691316561ad8b00024112a99cda347d1dfecf2d4ad71bb5ef3,0x28d86f6d4c40e51a3eecfab54d7419abd6f41813e27d0da97a7c22cfc27f525ff65d6f05c4225ecf5),
    (0x3d1b34c3666317afd3526f3f576aca70e95fdf4464ff7c469ea9b3a501b273c4b6f0fbc0c9f0095d,0x54fdeec5787c305080abbc624de1403d5253880ec928c005ab833d8d061c6facd7ee5509a4bc1aa3,0xa3453b0fbd5d2ec06f9d5228931421ef8978f2c11a1e84c73617ec24af88770af64fadf48ea624e,0xe04446fa15fb4e1e2ce3bf417d57b6d122bf50b95df011ee28ed65ff8bcc5c6390c5e9461b5245),
    (0x80a607b7a52e3e22646f8c799f3dafa96cc1faf78fc9b84171f6ba43c2385c6f0ea0827e91b84f,0xd1f7f28851d3d87972aa627544675aaf5f305f39fd3eff8ede401960c8faaf0139f669a50fac2e,0x65b1e32b94d40053ca2652857e23756d67c2d52f2e8fcfacf48380fe338878097fa9720bf60a5,0x1fb07d40c37cab7db575e0b268372aa61249f959603cc6f748b50da12918a34baec56e797),
    (0,0x16584c676ae6f9a3f03223c2752f2c64b480805e84ab373196e4eacf13e5091ca3dc233a2,0x60bfa5c0c8a85d6320876a0f6389cdf8e4e8cccb988f019d7fba68395ff5ed8c664b294c,0x80b544ef561019b2094a30f31aac92e4057c6a9e1356a9e9e7484feafbf),
    (0x5926e420f5da71808573368d13516504a6849932f489cc1430cfb72b591,0x7a6b79769848ed5e8c6083426cf5643dd3c939264e7b271185df07d04de,0x297a424a16921bc7dc04db027ef42787069dfdf803bae6ef5c7d2d9f01c,0x1d72fd8c1078a4682d8dce6e5eb44f493570d2c28312478f5c61),
    (0,0x91405f0fa10c0b8c063f380db2715450bf8ced2d86d971574f8,0x90294eef3f03b60ad79c3b90860c656b643ffa6dbdd5b794e0,0xccf2504e4e25949fe3ab08236b9dfb94e68ca3921041e103),
    (0,0xa623eb272918a239d9b4fddde2ffd5eebef270bda01d5509,0x802fb008fc7a2f9f806ac25a129661417c0348f0362925e0,0x1f492b3f65d7a2abdef9e6121715f910c9ef45f1cc96f7),
    (0,0x17c92e5749dd47622fe56b3b5570748527130e2a93d809,0x2eabfeaac67772baea7d81a2155203e7c0c3845df7fe0,0xcd5d01a02659811ff9478a50a1d432d5c869f9212999),
    (0,0x175250f9b1fffe10eaf95e8185e975129a9296a5123e,0xc95ef03f6135a168344b36344a1a39adea1ac053c8f7,0x9cb79c658aad879d045eb750fcc79e2b49d0bb3),
    (0,0x4074c7c89ef379f5dafb2b86537c7de11df6f66,0x8b45b9dd66f212fe6953c4f975b6f60e797af23,0x462c1a41f54d52b38806122bc14bfd4915),
    (0,0x17f72d7a89bcaa19d3c3d056d545beac5,0x58a03a35f643fe43691f00318ba5eba22,0x4d4135adc303ce6ab272bb),
    (0,0xb268218b1e532f82388b1,0x284f1f9aa76bcd1846a825,0x307a29e52fce1)] (by decide +kernel)
  · exact checked 2 0x1fc45036101e0c18102049065efb240c1cc683f0a0d060e0848113 [(0x366fd48bc696bb2e5bc754e0620f6ad65027bc83407f4afb5bcaac27b6495f53f09307794839a8b6bf7ae2b4101409f47a14fec41,0x2361ed1488617aa26b6f089a9823533a3e55ab048541e076ee5c0f7f322685633237ff2bbdfbae493db9cf29c50910669ddba3b090,0x1df9f64a1dc8f0a697d6d61a04a954c25fa4c98723724423ce5f47f684f5e3356fde0e6f990a45da625c210bf49ae8f4b6c094e8f2,0x82c28ff4d6c1c3e97b9c7097cea98ec64adafb455af0c7a715d8bf5cd6f6cea2a02ab8bddda227995a1d999da7a4c97acbc3603),
    (0x82c28ff4d6c1c3e97b9c7097cea98ec64adafb455af0c7a715d8bf5cd6f6cea2a02ab8bddda227995a1d999da7a4c97a3c35603,0x2a71bc62b7a7078a41409c7ccedcb894d7e058435f8a8ba41f01938bba24c223665ebca0123d9785d8b9381d57536371a57c3f9,0x171d17e4ce9b2249ac9977b4184617260bd22366213d39a39d0bfce6b7f24e2029c8e0b228366034b9f2f94549aee9b51745579,0x146cb7508bcd21bfdbc6399757c29e7e8e5c121e03320fc646cccac6ef6c0bb6de491f85559a1735cbab3d7ce877ebf1),
    (0x146cb7508bcd21bfdbc6399757c29e7e8e5c121e03320fc646cccac6ef6c0bb6de491f85559a1735ab147b210977ebf1,0xfb650e6709cb0f9ef2189495014a4414350c7331ded01897be20db0f12dab31382a719bec118186f3a363eab725703d,0x12a9c0586ee106cc28472c27057ed6fbeff6d73be5ef29cad0c103ba17b4d57c23380c8226316d69a6dd57734cbf78c8,0x2aed0fbc4c0c31b5ec715b5b7b2844910cff379bc7fa652893561c5ee9584372f21024aed1557b24fd6db09),
    (0x3f7cba4b18e2cb59f4ce6f587d4e39768868171313899eaa65bc72206544caaf77dd3c77d97f7b592ce78b,0xbbfa494420f655ff0504a4f8e894540fa377889e998ecffb2a82dd3356f780daad3340bcefa355b6cc91d,0x1e139461a9d7db7a65001b9c82ac35bc7f0d36cff392d78d85377a31604486c6af51c94db9dc0e319dec624,0x2cabc572c7dabd18e5676550a176e9b2010997870e8ea1d4ec690b1a6e47a5b85c59692ceb2ac5349b071),
    (0xb86bb277dc46ca99ab1d85115f55b29cb1240424db61f63e278ff97f2bb341243f53226202a72abecf9d,0x93e010f81f2ecab6893c90abc7f7819b001907a0e3e4563f901133c0da4c50a639c72e3c2a65aa6e642b,0x1ae3cfc12ad7303049662755f8470427294804b39098f6279d0d3c462bff6ebfd0f9e54a4ce0e14b965f4,0xdbeb2e83d7e619181a9a9051dfd3436c53e073d3f9733a39cd6f471bc1a7e7292116be22be0b83e23bd),
    (0,0x1f46e8008ed6faa0c97ac1e279f1bcae9cfe81e72449eb1a46d15cd40f1be6f2c67dff3ab634911c44c,0x3fff5a6bc7f5656fa25b5162717fd027346c83f134ecdeb82b2c0097b834772b936048980f4f2a73a9d,0x1ed94f53b8ba045c986c170cbf4f26c664b30d951c153a58c468e9f7e84309f70c3820eb480cb0259),
    (0,0x63a238b9919391b69eb34e298ef7b90b5bb86e0b8bdbcc936de684c728f8e11fd85f0ba59c691816,0x9f9ebe4822575d64cd012eec4232f812420d58e310721f544312416d20be4625b52e65736663c5d3,0x2921bf1a4ba2b07b75e57410ff1433b330eebcc6adc36c4b9ce54c9831af4ed7699a8f0f612cde5),
    (1,0x1686d7a6c78e124ee83f53a82ac4cd4e9d8c145210ea1104d89f52c231bdaee8b58542a471654bf,0x1fed98d6dc4240a12fcd07d3067af8b1e69c17d7cf5ed2a8d2eaa95a537035d16aad8b8c2d719db,0x4257680636196519b1b6b3184d653399bcc4525a014103f976ceb3dc53e79),
    (0x4257680636196519b1b6b3184d653399bcc4525a014101f00aa8f5ec53e79,0xa2af93b35c0b8c1783c0a0a47c4b11bac011e178760da97128ef681b9fb4,0x2a4cd3c640efc6ea80b5522c624aa623c845c8073743282b50aa96ffe39d8,0xc9257e0a02baacad9ed251d49ab9339394d0be575abf5eaa73),
    (0xc9257e0a02baacad9ed251d49ab9339394b02794fee05eaa73,0x5933437be998b6972957d983620ddff5b86e37760b40037400,0xc75e22dc0f218daee8b6da3abdb0af7282a4deb6a0095dc14c,0xe0b41a21c7857e33556cdbe0d537d87c56adb40377a7),
    (0,0x9657d1e324136ef82e409df304b6ba7920d8af1db944,0x36f87b08f0d0a6af20fd003fd194cee2e74d9e502158,0x365bf181cffc5b23271c36f573391f9d23195),
    (0x365bf181cffc5b23271c36f573391f9d23194,0x258fc04c17dac7e4de6f55b5b84a027245a7f,0x2b5b19c291e1c67438405512a578df08715e2,0x1ec5a1d804a4fc937c174ee37b209),
    (0x4f8773aa8d224cf8c642e106d3be,0x15e9ff208f09c76ba36f4df0eb077,0xb105ced61628268c7de28775d83,0x313c36266dd4c74a0c3b9b369711),
    (0,0x2a502618e226b1d18acf23cf5b28,0x2d45034da8d5ac1c69d3d7e570dd,0x1f10ec4ba7334e07c9),
    (0,0x14e94cf399af75aa53,0x6aadfb6e6e0a5eda8,0x46d7a4d8911)] (by decide +kernel)
  · exact checked 2 0x3f0c5858212042c0e018bb624c1fd450310a0e08a810b [(0x1083a4796a419571037981b5820aee7b4effe2f5fdb54589663545182a272f95b4e6952900347440baf98db29d85484b7e3f67bb695,0x5c95ec28b377e4814988b055c078aa9082f458695a030ead6868e39b0ac07bb0d6925dc9dd59099744a360a5452e79e1003157ab38,0x114e0b8e8850d070ff5724183270adf4a93dc3f56b84da580ecfb72d4d07bfdc23de8a1e9991ca2b757b04d2dda5e324c553799fd1f,0x6aa4b05962bc11a9891efcb1d5c75bfcd1a3d04cb579a733d63017214af43f13b2ed82f677e9a63edeb4e23342743a09),
    (0x6d742f6118a41ff810de6bcb3a0d4cd5b99876cc3ed7e3e406fd41c24901c490d9a5d33fe880a2181746b3810d9fe96,0x20c4a4c77cf4b7b26e5583cba29f4ff6cc943f0f7fd6a7a8b29cd5c55dfc2617a95db5dbaeb2297d2483572837208a8e,0x431a8dc5f2f01ff77cf93cb48eedc961c1bafe7d67dc733fd2dddb0626fca8b51a6bca2b54a3d852d8ed75acd63a9984,0x2612b253feb31c33091b557a045bb4448804a5511759d5477eb18d5acefbf31ea87d594bbb948b3b8eb41c7ba4d),
    (0x20854518f1375ac8d2573e963152305e585c1292e458b6fa1093c64d6b345c50fa2373df8a1ea7e8cb474880531,0x1ecaa78a2113a16ccb42e1f562889cb6691e194a95f852d5e7bfa5d699c574353afa515290b211c430898320ec0,0x23e2e55bdfa4add155dc822d974c5d77192ca84ad3cd2ac6ec4674b072bb560f326191e91f8165da12780facfff,0x29a70d7cb65f4ccc9ebfd17a8c6d13fc34885d5686f2adf6ed767877f1fed6fa095be4425f31cf0b311dab669),
    (0x212d29f8e8a4dc678661e052f7a2f000a0809130057f629e98a9aa95b49330ff5ba2cea83274adb504d888233,0xf72208b2098012d5cdb9448143d9ed7252da4ffc315c343a74803820047a023d1ad0f1ec7903f8d66faa4d6e,0x22b8535071d519d9b374c8bce7eecdd5417cce666839e1c00adeab145fc66bcbea7cbd0d3d73f4642f0e29bcf,0x460ef2c08b3dae4223f4f06b0980174791c13d9071e84a2ea3d8478e5f6fe1fb89c505ccc41610e965d),
    (0x1dfd71158c82937914b17c03b585915729fd6a6fef30a34c4101e6e61d9caf12db28687dc2685b146f,0x1080bc85f02bff07ea24d18f1ce1553bc6d96420a21c3a2f6481f72834c3837d05c130f1759ba2749f,0x2540a25dc8e1f4912fbb068decc4489f128a41d2d1d264d1b963ec8cdcf789c89ae5a256d6cd1b861a2,0xf778d0870c1fd28ce14fcd275c13cdef0d633ec641ddfcb39ddb0c457a535b0b78666a138843f19),
    (0x41b050d7a8d4fd45c66165f4ae9e3f28031fb5805401d768a38949761b5e0ab53e3e355df3ee497,0x66d3e2a8790f7571cda5e9e45e72fbd783a4fbcf2ce84df8ba52e105efefd622b3db9edf23d65b1,0x1faa115dad26e6e9ecaa6b7ed11f6e3f2b87a2a86d6775cd5bf25f8ccccd6f75f57c1c312969a08,0xe3828732caaa4448975f626ed9f35167820e978a61c7b7366b239d6bf6c6a16e507436109),
    (0xa9711297cebaa29221f634af63c8a45b81231547c4ca3ab027554b5b039e8e537dcfc95e9,0x7ac628c121895de512b095140a08ffb710ebd448957c64f95bac948309f4c91adb96a3ed2,0xad7570a2000c675c594e6c8aea1ad1f1a701880b1793f0dafe93c543d1eaa970636385bca,0x2693317559e32fcf5332dd31666bb92b822ba279f8842a2ecdd3b1f262416f4a01),
    (0x1c694f53ede94e8698181872ac1f04f3d067ad50e393cb31e87f8ca554a0cbe9e,0x2468803fd52479d47df7c5274d3ea22d7a8941511d00de84408eae5a5cacbcb1c9,0xad5da8cf42f662628b7446566844acacb5ac3a9decc3c8e3f1751ff924707d2e2,0x25460f4c9d26a66056308b542655205a5990a0db758ad7d4fb77ee05328868f),
    (0,0xc8a23f3bc67743ea808618d4c080ea55a46f3ee891b2a50092484b2d5fee97,0x187aacdfcb7406df0a486af1787315333bc212eecb9fd63dd043d32273b9683,0x156ab5d6b8b942fc8ed0860858b9dcad3d5f781343dc1ed88375e1f05),
    (0x54b3d24021b37fcf1d7c0a1558ff47f2290f1e6a086b434fabc7a46f,0x186e170d4dcd976a25179577362af36555be2cfd321bd38cb79699a9,0x155be8f891343c29851cb416598aff72dedd97ebd3fd47cadc505d29d,0x18ec043220d943b15c912ef1513a8a027eca86da24b00511),
    (0,0xd63107f96357128611111120ef7eaae61c9d2c46a71c5e5,0xc93c272c2495a07e7c6d05be040cd8c55b509451952e98f,0xe597c6a8dc53ec0c521ede8857b71ca24784159d),
    (0x31463a3,0x2f754722ea3206c228a491a6768a1df1ad72ceef,0xd5ab61a1f8879ea0e157f7a1d4020d88d1aca19c,0x2bbdd19670928828ae79f302d666341a463),
    (0x2bbdd19670928828ae79f302d665a48c463,0x185713a92455a5a122b9c3039e23d1b713,0x1666848f1b14a7ad06e9efcc2bc6daf82df,0x18106a532d827d99f5eb94e5175789),
    (0,0x12cf180d070663a155f52a2a3ac63d,0x385a97ddf7bb651d7e963dcc76e0b,0xc1442747a447c5a09c91),
    (0,0x4c0df88d3c050a812da7,0x17742aedd15e1e1c3461,0xdc45eec7c01)] (by decide +kernel)
  · exact checked 3 0x1f85074203c183418302040a80ee331e0c18807040c08185b03525897320ce4c6838ee301985062141b080e0828102 [(0xf636779ef9f939223daeccc6c717f21bb85ade35cf08f14e9ae5e45dc42c3231843c97cbdfa89aaaaaaaaaaaaaaaaaaaaaaaaaaaaac,0xce547005e2035c6e49d91b9911ce22eea136c5d6cb31a512d08ea9746f7f7d568a9a3bd3079d27de47d47c1c6334e709bc87479f1a9,0x5b39bad3b11236e936ba8e9db97ec45431d26449c13e903c1e17417fc417dfff888c2efa31b558b5e7a75eb5ef2f4118cb61c62dbfa,0xbec43dfb300aa1fd3b9568038211ec78bfd861fb592759761e2fca4dc05cdf7b613c79f82b26af73dc3c8a3c33ca064b5c42cfd),
    (0x2c948195f9c12b41bbf5a02b7bd45e1d6dbf0b41edc5e64b9292bead28773999f13541f3218ec473c25180e489c82ca269aaf50,0x1bd0ae899b1154d479625624dce8e28cf487e73710155db2e2b0da76a82b428b932bb218c0f5480d763ce5b17827316f5118ca6,0x2bb869218f37a9952e33c106a34681b708ea16ee625f576ca9a9393fa7ea136e78a31a065a92e7ace817bacdb16ef54a4e7e974,0xf9056a83999ee48f9f79b18615caab307766940dd76d265306dcd60872f793ae47c5264f6bf54ef924cd37cd1b0ed9da5),
    (0xf9056a83999ee48f9f79b18615caab307766940dd76d265306dcd60872f793ae47c5264f6bf54ef924cd37cd1add93a02,0x9b4fb4bcb7c5478726b57a18ea7f5ead966ca105908e2dacbc4d4e1948a620e15d76b36a23d5dbea3bfdd4f0027f0b055,0x2447a0c21bbd78e93b64ff293606120b3adc04c26d29e9bf534c4968260f920a0deb03c99a2eba9338c7b1e729da8ac68,0x3e415aa0e667b923e7de6c618572aacc1dd9a50375db4994a382917df08f489d448158a36506a331b59b83f2f3a7ed19),
    (0x14b0905160a349c8ba464079f831eec62cf742173f4fd646382931c8e050820361d50e4aa9af3a8328d7a3f6dcb2564,0x14c4f72a13901be291d27fb9dfe08dc0f19f7dad59ac66a868dac47641bbbf5cf50733d1c4a99c00f58f370cc70ea9b6,0xb9df7c4a379381f983716fb35152c87c06f8af75e28fbf95e88121f8948a3e184b2de22afbee94a9df3d67f44c09632,0x7c19ff525f4f0799664e86818d95df23f55c442d6569028d547b2c89cd5c066e5c4ea2262d5f29d1c6ac068cde1b),
    (0,0x6d34698c6e221bbecba41f30a4e322d1e08b4201dff96c42c9309bbf6cc8554df8f7798d1eaeb913324c707898cb,0x737431a89872343dfcd17dbd50f5ac0f739f002abfff5273a2abd0c607e226303c560696c690e41f3df4d8f3483b,0x8e051a74d5b00e3560f7d64a751a38385745eb71fdc4c9af7e6d2c17477711d7873b544783945947b),
    (0,0x740ff7abf9754ee214899061bb6be338a7a051629df91afba1762e4a0a6c4e53a0290c99e3b82153,0x4fe349fb0aa97489cc5ed9ab09a666d2b005af03c253df6f88d501e78805cb188d18e3d2223b395bf,0x1ae947e725452c91c9fd50f78f45f691369fe9ea01bc62e4926b030a7600034c82808fb73046531),
    (0,0x9336a58422140e3fb7d50b2311845502c4fbc46a40144b2949578a9e66554c5957b353dba9dcb4,0x370d9f565fe91cdffe0e8602858f381cf252b5a750966bf423872a3a6c7f4df166fbda9dd89027,0x2d9fd7258b7a5c83e17736321d48d693dbc2d21432de8187700a696fcc213b815734c341de9b5),
    (0x298ca4a808660f04daf3f84e79b15581269df47b8b3bb6a0d3df62a7a0314b05b81e2c9576371,0x9600d305150dda7b0bbd06d02c890ef267409f0545054f4103188b7e6a9965d7d374358b697a,0xed67675138694364e0c2fb2fcba80e295710a79df30a537f280d5b9eceab348f9c5743f0eae0,0xa1bdaa1ae8cae981fe7d9e993751c74956c884db00a0dad663856de890d67a33564b009),
    (0x94f0e03f3008eaaf1e3c84f394bdf90ffc4ace61c016496657765abec847672bf5fa733,0xfb1a7846b455b06593a8c00caed64090950264a23b2c7c87fc76666067a189ba7694a4,0x68e408b252641da38fc5b1e3ea140b52e0e0ba16817055d0f16d37c18ca7042dab572cf,0x27e8f9e76a63b5abee0d24c161e54268b3db7cfdfc9166225e2a8e121bcfac2d3),
    (0,0x139f39d98afc39903555fec1718ff4c1cad21442a7f9c17520d7bdb3dce23f48a,0x1d193e4ca37f3c3356b9295e25bd16b9bbe5883ef7b8ffa2116407933d433c2fd,0x9eb674a5267a45c15bec0cde4708c38673c2e922a3a17e1e4cfeef6aa5dd),
    (0,0x5b942e7eb912e7796138af6b37f72488d8fe1bbf6a53c72e7039925fc93d,0x9adff3dd047bf0beb28b3e0e0278b9502d7e7b850b31ff521261d8b43496,0xe1abdefefe8ae95b220999a8e6a8ee14ae573f33d5a41bba8b0f),
    (0xe1abdefefe8ae95b220999a8e6a8ee14ae571e9d13483cba8b0f,0x202907f01fda05079ad742c1929900d327bbeb37945c43618e96,0x589cdadc4e53f20a9897bc303d477c24b6c72ea95abd44a5953d,0x5ab194b2084178b54d94226cdf26c45c7f49105d4e889170fb),
    (0x5ab194b2084178b54d94226cdf26c45c7f49105d4dbe7170fb,0xdbb000d4ef5c623798ebffdb1a0638ee3fc4b023cfc3dd85e,0x1ced6c95ce87a3ad0631d5c675b34652ba55063fa411323925,0x8beae97314bd541c9f69049c0495c207803acd98a5b7e7b),
    (0,0x78d1db3ab6587e4b9b05bb2610737bdf2ab484476a93a15,0x4bb55693ca6925c1feb2c0724700ca67094283c7cf05b94,0x2aa2d5ad7aeedd38afe90e435e3305ba773bf50f7),
    (0x2aa2d5ad7aeedd38afe90e435e3305ba770aaed54,0x28359ab40923528d17a3b19f6a915c47813cca30c,0x6d7b1306a4c0c3b5caf79d6b2a565972d0fccf86,0x24727445fe46c91ed6d01cc96d703778bb6b),
    (0x16db5218f897855d41e70339b0ca8caff1b8,0x1112b7f26cee78cdb1f1464793b821496a45,0x13656fb01cfcb1caee8e5aab72a22698eaf5,0x62aa240db7cfa4eb9e99f1137dec249),
    (0,0x409ac978a42b63e31c2f3ec94e09059,0x19da3fa24ba81549b68e53f3d1e819d,0x743b3a31f63f670fd575),
    (0,0x46cac03a3534458ed3c6,0x132711268408b1a745b0,0xd1cac15aec9b0125)] (by decide +kernel)
  · exact checked 3 0x7a62419850604080e418aa63c1b8506830604082641f9224cb62142e0c4c103021a0840c1e46481c5e2c1b080f06160818105 [(0,0x8fe84078cb4dfc1f6d13c1b93eaa463fb1da8ed1014f9a0310b9630f5aa0fc0567288513008bfde5f2a691d2fa23c60b6d8b264d404c,0x5be3f8f28c02f1b5190f78c83ba12c9e915ed36069d9394f0a0e652de186fcbbe7bbfed500199c2c45ae15cc6606fc0eeb9ad328f240,0x1e65896ec227be5baac6e89ac051b34c8c29b2ed1aba8a59a483b9dbdc31990aed879cd1f199c5cf592e2a0f51256285259f467a535),
    (0x223d1600000,0x125e913edce3de6e5ffc62a208e9565b000899c341358211488bf05ea666ca80a316a21a4c44693d9463e9f7792f0ec4da8c61cf92,0x10a71d5ac842d47130feb1122c8acd51ab585bc1c67a8e64cb38c84944394cec94ca94d5ae2c47c954227bc84872fd8c77d9132e555,0xa21bb874483906b9f4a61faaced17c4e1a18828d465b00125b69b69d87d2a35a4d8feb5d6e2b3cfbd75747257a403f),
    (0x2ce69a37d56028a7039c669db39fca311871b350a7a6a237d6ef103dca1fa8874fc5f7a841b1746a62cfc1bc8a2b4e,0x8a0a900a673e65cfec7799af6670bfeba37fb978a1b85d80b38ae22a5ec905fb1a05bed3a3c69d76b82a7ab3876fac,0x5126601f8920c0cb1fe21d21a8cfbf048f74a15f9d54b6b8ce1d2e7b6638d742fb6ded3de56f4871206f18187e29ee,0x2c70b41dbcaadd9afafb9fd30274854da9e97484b7324d138440124bcadb0769171ad32ab9eabe99393d425),
    (0xca200000,0x1751d4b90abc06d88e6a2e04b249338580ed9205f216dc14ed4ac035829dcd6bfa6626b4f27955f249139c7,0xe3cdc8272a99ca0f71ce67426c953cac92e2d498268be5547e62c2413597f0f7159bf60d67fe4a08e83d37,0x85ab1a75ba6e517a397bcabcb75106dddd56854ffc618c071c1e423b753e1018a148799f2d808b3),
    (0x85ab1a75ba6e517a397bcabcb75106dddd56854ffc618c071c1e423b753e1018a14879928b808b3,0x22bcc5cbcc58a7da953aa55ac817a7f74abdc0955c994a3447834d1ce92c278d7ca03e026a2573c,0x6dc0528a575cdfd9a0d6a30b4c0955e0c8ab4db29f67323ff84a4e55c6a1526d3620320505b2f4a,0x60644fa7d399d45b061e23254b39b5a0b6b0549be34479b48f3cadfce023c91f85e2877b214a3),
    (0,0x18bafb54534fef615a68c84c719f478542daf67d98c616162764cc3b1f0357f632fe9eabba031,0x2e26e34fb8f9c192fdd2e98156bd7895044a91b83e757737dbd9bb0fe438620bb448f8b5ef5c7,0x2161aef2eb718c147855e6fc6af00f9c55111da8d000284f5f319f56f87200f501b8d045),
    (0,0x14b098bc6a206542d80b6ad23638e8a504c6cabace18b14be1dc01eb25ff94bf8f2ab5a1,0x1683a555f32e7e63532b61f34f537834a0c089bb696239e7e7f7df995ffb3604e226a4c7,0xe6adbe7eca4457187d5af8807c0d386c7bad20f7d3ae01827af643baba8e43),
    (0,0x801c1d6d8bdc936e3065c56f6f66a35d6c0f4506742bbbd62b66708eb1d2a1,0xa886c488eca0a5671c172af75f902eafe6301112f60a808ad2061d7477eb48,0x61615480aba4618fd6c4b2b7afc8784c9c3cb5442acb82b72633733),
    (0,0x46080aad429069b9671177eaa539d07704331d5c274fd34425ae12e,0x57d2d2f4f44cd828e519c531265ebe89ba37621d298b5e57d9498d5,0x94cdf099921bd593f8e02f3bc4cf76e87491a3c54d80e27a9),
    (0,0x266b90ecf94e9a12a18721c6852ceeb3ec26812d4206c34d9,0x10f8d31f12f4c3fbce36451e783c31b9d3599399b6c24c425,0x948ac8011767305799d2d962eaf4d47953c4b98d),
    (0,0x513c26dfa03c84e021c5f1f00220e0247c6e4890,0x51e7f1fd9b2e4a2ee0faee9cf3497fb0bedc5f33,0x2ad78324618e87093845603d1061e818ded),
    (0,0x2106feea830f1c66a0d94439045a4e63c1d,0x195a42050b81a18cc732e6a24fd4ec4b0c1,0x147b11498822e56b7b1e1e9dbc63b1),
    (0,0xc620984ad1eacfe411d1cbc937236,0x3a91329890ad0f8b9a869a675541c,0x932a2cf68936930421f82be87),
    (0,0x7c2e0b34e2db8a9e0445bb605,0x101266847aeef96ca03e71b4f,0x10c596cee7aa1b87)] (by decide +kernel)
  · exact checked 4 0x750c1561819430702060940eea7424c8302041240eea7426681d080c08287603679f97bcf8367120cf0e0cc28310a0d06160818103 [(0x15c32a979c47b02daf0e6e592b8d026f049d9c7955d5274144a894fab11f4095262569b8acfa59c3aa1b0ca739776775a2430f333bb7b,0x1564d2b5460a2d10f07b77a6cace42b2ce7501460ea2082f792600a1aef8da61cffe3f4298a68a70359ee9d9e44f81379ac728ec53183,0x249af22addd69dc4d378b3b307e0de8915e06e7fde9781ed59b02cb7c3851fe52bf2613cfb0a1005031bf0af5e9089e71866cfecea3df,0x31b9f3d50fe94224f17798daec669edf2f9a05bd32140822f22ab370e4b64ee3c8b137d924f7b44804f487405ffbef7eb3ae734c78f),
    (0x314bac22f99b4c83340ab063a1cee6665bd070be122901871f8d4855912501fc135f8d6d87fb0bae1815dc9e35d7aeb743db018d50a,0x9c8988b18f3ca00d7dc43006605301e8b5c96f580b93d285b690dc0a4f252db1c52d76b4ecdc5476cb86cf2268859115b719d5bf2d,0x1ffeb38a8c98c201d1991f7d5763ae6c63511e482f05ccef13cf6b54c811cbd7fa72256042167e38603fd666f7d42f7bc0458f90eee,0x26b15f93e3eb3122316281d524e222ea5b81f675a5ccab4aa833e916d350ca64381535a6ce7599bcf1cc18b9e25d5e21ee8a0604f),
    (0x239a96920168528305510c2d4320b32978e697edf3598539b1aab0517b18b5b6d777b44282858bfdc66970bfe525245500139edaa,0x1d1a859152258dc8a0489ff81425cd5217c95bae6ec319b4cd35fd036adca1b6456adaed99c10fe37771c34f65f7f7d01511fee7b,0x8689e7e42d852570928a2e9219109623076f44a51b50113635e137a6108bbac648d12d83e2b2e5cdbab94c3e0d2434108475e22e,0x138f15be6b90c32ff615ad344be423f93aecde044ee1b97116a0d12b9b3d5a20ac7d6772c237f1a09867b6b3d274ebb54a7e3),
    (0x5eab4026d4aac1f11166126046055f2f019a2422edee4204d7d09ffb07ef14249082ef4a48cf1c1f890c0ac969182bd374b0,0xddb3bfb8d6780718bfbdff8e15ea634e04dbda7e1499df236c9fd01ad4302b04700d668f1dadcbdd66a2ff8faecdec50d9e5,0x11171a4266cdc9cd17387cca09c1c7eac7fda3048a3b62b7b952fcee29e52cf34999ac5f65ad36dac6cdf7510e2c06a8a7dea,0x197917b3843487ddb5d12aab56736e11de06186009bdc61c0edd828cb16bc9d85f35e178e78563e62a42eba6f0b51),
    (0,0x408d89d323a0f9dbac18a08cee4be7d72ca73ac469ae6ef70e5a9c69163b3bf98bd52c661840df119359de0d0ddc,0x1958ceb92c54bbf02b47bbee260895a9508dfd2e0986efe8081e560c55c0436aac739559cab6e5146e31a2b1dd56c,0xff1a96fbc8787bd78affca9d5b849e6e158505a27e591cfaf212254d7ff7f68aceba63d8dc6ecfa1227b87d79d),
    (0,0xe8982d327219441fa2dfcd04367a136f67ba8e7152aa777b95071a669479d5919eb4dd4ca9a2ea59b47e156547,0x652a9a0f7c6943f9797b00cc476085cc665216073912b4afad85f7aa612f839c0c5e9a8d7f6641a7d94a0b1548,0x44fa0324761340e562d9f252462afe2417487df31347f53cd04d801b3ce011b44c225611f03c569f0cf1),
    (0x1ea80305357a97775416487babad9ac3ba7bfcd308d075b4748a0ef8f640dc2a4038c28ae4987218c397,0x1c1517ab04b817ee64abd880dabebd4ed87691fef02daab625daf34d633e47ba37402ab01c5e98c816c2,0x2ae6ab8b4a2b0acb4917c0908443baabc3c2c798484cd376a00eeae4cc6119a41dc71af614b66c84af80,0xeec52ec08a1f701132d4388d99a85597d65db33afb4b21b7ec70736ef756723fe2c3ea73a4b),
    (0xeec52ec08a1f701132d4388d99a85597d65db33afb4b21b7ec70736ef756723fe2c35ae5a4b,0xc33eb7516748a15a60cea1dd76e62d5698491c4f0fbdd240c5759d8f3f8ec2299f0454ac236,0x445bcf870e8f221296e3759195882151196beebcf0cb2f589406eb2bf3bf8c27833ae0eacf0,0x8ea777c40f6ecaed26ee21665e233f71492dadf10ee9a366f7a32dc8aee9d1),
    (1,0xa3d3f68cd4fc05866baf65d8cb22ff3bdbe6251f37584433aedaef4c5c45a,0x3d67df6348202fe024ab1661096685821f7405e8180aa194e930a5246e5ba2,0x7d2a5ba41a860ddefda71797800c0ff14541a2fbd5bb953cfaef6ed35),
    (0,0x7594a855a1fda2f8a177c4bd057b4da2dc3e916f29dd8244765901bff,0x4f3cbce3c334426ed0c757f5a317d5626d70e1bf7618322e78b4552c1,0x4837e2a7bed089d30feb4823c5e567aec2f758dd0a838afaf03c3b),
    (0x4837e2a7bed089d30feb4823c5e567aec2f758dd0a838a30d03c3b,0x3afb54612081f46a67dc3bd28e593a4822e61f855e02c9f4cba11a,0x2ab6f468682615e4bf47a7c140302ae708605761f9626b615f8108,0x434696cb2d0edab353b4b8eea39906de9ef552868255ab391),
    (0xcc4e508c080b136caab13bdf3d82a3239cbc9f76525268a2,0x14e2d3d752cd4656c52c214ad281493b7630125ed49b5d301,0x368970cfb48a98790710445cbbdf0c98388b9186c8c7c005e,0x423da04a04faeef775dd43df59b0a5ffedc667265690ee9),
    (0x3ce5ae449ae26d60757ec12974fc0bb21b73fa8dba00461,0x20daf942a10a686a3e3913aa693039353ba77ad64100e99,0x1ce2ff573c65bc95cefec0409294b0c1e5fd94e8a6aed47,0x23d9e96ccc081516fb0e3723d35e512e61b0954e898b),
    (0x39b24f191a76ef0736b6a73dce70e925f979562ee21,0x16ddf1990fa6515c61ee12af58a8182d31b35bb05179,0x1b2a09a5286294c381f16956bc9aa755adfbe253a824,0xa12aaf3e22d599bd1a64dcdd9b24ee59c4b),
    (0xa12aaf3e22d599bd1a64dcdd9b245ecbc4b,0x55caf399f2c54ead4fa6312a2184c65a6c9,0x8d1951e1c44a504802c209940866e1cdf73,0x147aadd91d15d836f4c9685918b09),
    (0,0xcf9661c0eebb95f65d66ebeba9db,0x112d1d8de676142559167d2cdd961,0x1521697d7f569fba214ad257),
    (0,0x10c7a1c5d6861dbeab869b2d,0x11e26cbb7586a72fa2b37ab,0x1142173f30443fa3)] (by decide +kernel)
  · exact checked 3 0x636241b080e08281060470647b4803c1858212041429418fa54c4d7c1c60310a0d0614081026033f54d2a0cd5160d060e083810b [(0,0x1ced99cb9b4e46f9e977b8572dcfa37e62b0be27713bae2820fb1209d95e739c651edf0fc8f6e96d4f6d1918fbf22d90324b673278fc9c,0x35a95c7320bdfac5a978da888443da0afdd916126c729e9703ba54c0f9f982be0e3a888a918133708b00790311a1dfb0362352535b3efc,0x42e1e3244ce56c99631fd21c9ef61a4c2d04b64bb6b82de50087a1fd0bd4c12b0cc17de67662ecb1f5f88ff9a645c0ae9bab682b),
    (0x42e1e3244ce56c99631fd21c9ef61a4c2d04b64bb6b82de50087a1fd0bd4c12b0cc17de67662ecb1f5f88235e64e72d4ce0b682b,0x1a4c79d056ce5fcea120d1946776f812c33a919551a9031a8a6b4b52da675d976b4781e4c68629a681f94950d121b0c528681d24,0x50edb2883d289d4bf128049f6663d9dcfedffbb0d6600a8ab0bdb40fdacae23a6644495743a5d97157cfdfa3070da5d120dadd,0x10b878c913395b2658c7f48727bd86930b412d92edae0b794021ef9cb2c2212c4a82730510a02da1d96a406600c73c435af5ec17),
    (0xd217510a46d2a2adbc2a398622611d30937983ea5d6af8c476812d41b1c77c9f84b6a111552c8dc6bf0f6bf8e7287824ff812e0,0x102d7733f04c926f769a22be171addd7ea575b96cc07609089dd43484cde703b96ed5cbff3a88fa9f16061798ef38cf5b5a77379,0xf86b322a191307572307b974ec39df83ae5eeb8dd4cd3d11253ba3896046dcdb550e5471cc304b8f875d67f9d6946a00c427c4b,0x1d83c0766e17e52f31edc7d2f7998c4e0e72de996d65c72dc2ca795016af97fb2cf85a9a569bbf8f9c59d5cfe833),
    (0x604a7d8dcb2187e59f15f655ea46c77254c43cbf27ee4475c7fd67795c8b9f8d28134eaf667cdae5994d3ec4534,0x1c4c294a3792c62fbfedcfbeb8f53cbc2fc17655e2858cf56b61770aab6317d029b723e65e7d77f18aab63d25172,0xcf44f0fc6497fe1c0081004270f06f36326e9851a971c087ffd1c62bba117819ce7bf661819e5adf292da791605,0xec1e03b370bf29798f6e3e97bccc62707396f4cb6b2e352b8240fc382445d18a2c77bcf38a60051ea352eb18bfd),
    (0xec1e03b370bf29798f6e3e97bccc62707396f4cb6b2e352b8240fc382445d18a2c77bcf38a60051ea352b9d285a,0x7842e16989aeed526eabed40ddd658ecab2c66b646a4d03e69457e1c68c8fc98ed4739de07405034098ece9003a,0x890f59897c51d3d1eebeb732457956632badf3ca8ff899c0a2ac8cbede32326daec0b42aca568ef622c4aa1e51e,0x7fe3d7b914b518a8020fb005f3848bad0069987c99af9b923893665f6b74126d224d67877400944c771df5),
    (0x2b9851c06b0aefa86635a316c7e71391395a6442c9f2b22d8203712c27771d16d97525ff4d3ce6a57b04e3,0x16904390f66bef1f61c21668a13a492fe0da9d4d843394ed610041394488de8327a8fedb6780ea473378a1,0x4ab204092238a7febb1c07b59046b909738deed5a4111517bd1f695259ef4117434d637d12bdcd1ecc7c34,0x3477baf698e7d59a427c96fbe09f67406931e2a9459e737131492ad3f270973d78e119c4628bb2f40875),
    (0x223d1600000,0x244188fb66ef2a0334011f38b0a729699d3755e5960d834ace3fcb7a385275b4e85165426bb8acf1c017,0x28e53b93d205a8d2e709ad0fdcc58b971049d50d5ef4979019b0584b3ca6632ad3e9a9e18a371633851d,0x3477baf698e7d59a427c96fbe09f67406931e2a946863d84df74f282fcbebb7c631a334197554c220d5),
    (0,0x1077889cc7fbe33e4668093d0460704de5f45eff1a8bbdc176b05712f931bfab82026ce715032cfe8d7,0x615ff7873bfcf1584e4734b41118d6cf29566af6a89462a2ca24f9dfeca6824693f7a10c7fd0b7c29d,0x117d3e5232f7f1de162987a94adfcd157865f6386bde72274b6e0b3adccecfbe9e5b436ea3ec6b6b2f9),
    (0x117d3e5232f7f1de162987a94adfcd157865f6386bde72274b6e0b3adccecfbe9e5b436ea3dfc96b2f9,0x11572f8913fe2346fa8af221dda2bc83b2205ba04d5416a52707c233b2a142f8d69cb964b2f703bc2ab,0xe509dd5ee6b7db1f7c7cdec9a12b9bffe708e703169b7ba2cadd0a9ad7acca52cb67408db3e6d68452,0xf0db2e42f26d551f705721769280710cc8d12b575e5ade4bae4ccaaa12361c0a8e2ab2b9e0179),
    (0,0x38753cd41287bd8aa99079d66abc37f7df12d933ffdbceca1caf0dd4a58e92c57394a0e1f7ca9,0xd68b4a8b31672476c8bcc24900d3b1a7ef5ffd7579088082103349b63ec557976a6f3aac71251,0x121dbf5c65978f11d82a823038f39277aa9c6834edadd7689f2f071a704b7d6078d356af),
    (0,0x387683c99f113e376a820517962b0aa2ced047f9f4ba09cda0e4e69591654d35e69e3dd,0x92606c6056fbfb3a8b5cce85275c01e2ea74cfed15f3296c74cb5de049bf3ad2bb2d22,0x76a99ccfa362f8e0d6380eeeae40a472b290be80d84f761c748d33d204eba9e5),
    (0,0x1355507abace844ead988d100b5b6e4409e1c55b7162dc9f38369abbc3d4f9c4,0x22d07041ae5b321b07f4b6362826356daba21db28a2fdb23e7a004d3e7dd1d20,0x1f1099bfa57a62c31eecb27751ed6c4fa5f9eb433cd9161aa4882ed),
    (0,0x1b0451d6f4dc2d9d4bc3a9df98ad7bbbbf90268d566072e84201d59,0xdbb984b1e5edceba310e327e374ed5498d9f59ddd3d0d686f95e55,0x4856646adfc90315acde41feb52c5891c1ce8943a786c1a863fb),
    (0,0x3de63661dbcf1aea99e3ad0f36703591d19f110fc6a8b5fd7619,0x20f47a74351dc1fd65a786097b9c92d8ca4a4e156615280b86f2,0x7de29869e1bab2519eedb4fbd8f744f0358d9cff227ad3b1),
    (0x41bcb8764f90c92a1e69e8b81f9fba0ca531e2ff60f7c73c,0x312422952f9bc861a9eb886be5a96d961f723ff611e769,0x2a759546afdfac57e7eefbfb96a3f06b5906435d91229420,0x1a4b28dfabae8eb2d4f3ce0508fa32c6f99e53dd75),
    (1,0xf29b7ef6f6427611c715f098e525ba0e116802bb1,0x19783059d0983ef9ab2b001a9a39db5bbf4883fe26,0x369d26aed43d64a1a9b3baec55dd1f6ff241fb5),
    (0x369d26aed43d64a1a9b3baec55dd1f635041fb5,0x1be7f7d4f9e90b900c1d0e509b55848b37e431b,0x140d3a4467cf78cfe1a21fa8da864f1281a54ed,0x330928914af004b4d0e840fc4cfa5c7),
    (0,0x13e5f31404978e891e24c8c424a0c1a,0x1e4ca7adf2d560a772b9eb0f7153a8,0x205ebee438c0cb8bfe336273b),
    (0,0x19bcb20e6f60dc4345c230de5,0x4b74ae022254ba100fdf9dc3,0x6576604a48157679)] (by decide +kernel)
  · exact checked 1 0xf912381d6450366201b08160838105 [(0,0x129b571cac13e518553e7c9acb771ef13f3dc55a429ce83f3407efa79b043be3867eb518fb7d3baaabd70697da2de3a556b1b352c72480c,0xcbe5b30a1ac26a056ed064683193d5152db17b111b79f9f2778bb807b3b9f9f9f4bbc74dfde32a1b8144bb0b883dfa54aa03e7a0dd0b25,0xa57652c219547522597acbece0485bd29558ab6b6cd1679cc2cc53c500b4a3b589ea7ae454a4bd35eff3b801bedcd1e89685094f),
    (0x450acebb6f89ddc13c07bfd303a509b91b6e539e67ad8c008088d7260e277c73036784dcabe42634338f393ff4eae8f27cc0d68b,0x321678aa19f67d1e28e8a948115c5cf798abb494fe2c2f466abe3515eca8f3b303a9fc9814fb237fc4c0ff18a0c86696476fa2bb,0xa26267b273b93c5a3bb963b94b9b2a0a389c8492fc2cbcc517a54de530aae0deb56da6a390cbc18625090ccb50f0f88288ae51c7,0x51574b76e4827fa2c4a124f4c1565438d21538dcefcf87dbfeea356f19537d6ebd6031590cc55430f118d955c415769ef6e83),
    (0x4676d539ddf7e94256398deee108f002fe0c1d383a164a948a631029417058c5cafafdbf2342bf2ea71e18c10be30f5ee9f84,0x2cb0f96a0fb169ad2dfa8c8bd8560a3df6de625fa1c43b004624ecc8287a3a3434496e9010135d64adc9b0b5f7482d46617d9,0x40cc81b961e8b3315ffb9a70cd223e71e0e53d03c44269ffe40521e332695d00fe2dc46f7956e236a70f2bd57e350d2aa328b,0xe4f68f96ea3e10498a2cb1e68193d608daa846c3e37bd2db3adf9d2b725510e62f024592099076e787379087d6e9),
    (0xa66df51cba147a6cb9eb49f9429e21d0b8260d9ec08ace36a11d4ed9624ab46777ac82f24b54af79eb0a0f7a511e,0x81f6e52e89bbdc2592943d40357eedd07e4d207d34a60d07c930a172b7efc9b8e3d1d8d407d89c0a638263059568,0x480b8b0bb5c6f4f45ab2b3a74f732fefd39ec61719a3a8edb3abdab07e0e4e35934cc32fe18db7dbd3f2ad4f187f,0x13c9a508a394aca53f304971fe8d7b65a82101f82cb948769f31b2e01cac98c715cc85fcda01ee3cf3081),
    (0xa475c43b8c79a1c636ad4cd45fc657701cc73ea8c0bcc460555e7becd9c6e4ef2191d23ed29e338297a9,0xa17a94cd0e2aa83b1811791cf12c25d84e574c74ac9c201550905bf08555c64f117bd0df8f90fbbbaec5,0x24d041df77a4b49d650ce1857652e9377a441a05c462214c45cf0ccca234141fed62176f3cf7d90f175e,0x829e8c65f510a8690de7082d51af2ab1e3cf7554bc67543f7099b6558bf3f5ab04b890616adc0c9),
    (0x72ac4d2a94e46224f02c4dda60dc04b7d600f01507da5b342c3dc6e3c9fa35e924afea5ccc1c312,0x5da23221a03ccccd5301bd534f0d051e37982549ac66db37e65ac4e90fc85a56f34822cbe28a2f3,0x7a4b43fb5d39ad66a7e54569329ce7e763ac4c217031940b7abcb71284e5a6bdcbbc83b458874dc,0x1d8a5fb477898fce9d8a87aac1ea43549e0e0b7974d51c0883736b487583251c591),
    (0x1d8a5fb477898fce9d8a87aac1ea43549e0e0b7974d51c0883736b4853460f1c591,0x17d12e16f9a201b567acd4f7d3c97aa2cb78773ffc3f08b1be4cf204531624aa136,0xf96704e60dd1ff80fcfc66b085f3cfecc8dfb54f648a7482966ccc407eb4ca3316,0x612796e5e4c14855fdd5de6aa8643f0627f90c41b3d19af80ab30ab),
    (0,0x32d75d30df4f6158ca0d30fc22128731442523b65e1e173867aee99,0x578fd6b8fe471ba359102d67b72dfd67e2ffde3c9b617e0faaca1da,0x5ede6ec210ff52cb1a854a1b350a9c3d51c36c68d36e59),
    (0,0x52f6cca47bad380d0fb93af8299178e5f2da3a6a5b99f7,0x182090667ebbdb5269d37d7be1399b1aeee60debcafa04,0x3dbcb1debc2a85472b859c000f8cc85f90f),
    (0,0x1d76b760b3508cac131373c587098c78ae3,0x1d14ca0c0107f87c2fb63fa75a58c4fda10,0x9256faf385226b535698800620c2fe1a9),
    (0,0x3335cd2b416e4d9c468a7544c9202d502,0x5ab43c7573b804d68e41bf338cb952774,0x2db5d5f863de93b29b3e932c44d33),
    (0,0xd5de1de6bfd52d0ec7f2fd3e636d,0x13e3c182133248f8e7360022ce9cd,0x687b0da5768f086a19b7cda79e13),
    (0,0x1738ec0b462733fc06abc35fb74d,0x48ea451b8a7f1c94e7a6ca73aaa,0x5d4d314bfd1c7224f94d),
    (0,0x6a32c7556fb5130336d,0x1d740d7a666c85eeeaff,0x1b66043f6c9)] (by decide +kernel)
  · exact checked 4 0x1885074203418902060880c5111e0c081041031446402e0c2c10902341c00f6fb2589c074911c0e0828117 [(0x16b64beaafaf8ba9cfff4410e78d53da6d2aed3f57d5422b824ee47bda98c785754b733917d36dc0da901995af86480bee135ea45a01dcd,0x11d89fb9344dcba78221c75bec6638aa4509722877a3908e07f6731797a150360a04c87fd6833b695a7bdcf32dbbfef15c99a1110f3e40a,0xafa5e8c2f754288669761887dac9ce4ff9e083e6bd81003a5ae930ff5ee947396c6fd3d592bf66ff25f10d9e18b76fbcf1d379cb01117a,0x485a07a0199f7efee30771e0e4ff80682cd02fae1f3852deadb86ca62a959bb1026421d003a3f5c16424ff7f79e59a925a75ad03761),
    (0,0x340c00fd5806b3be09af588fc6841fbc3deeeee850e2600fcbbdac0622d73c021203bbfde537587323744572bb38f128d605ea1ff38,0xa8c504c44a3593f84733e2394da984c71213379fa44c889c33f0762819769c6b3f53a512af3c355c524ed5182adf076947f6eea5cc,0x208cfff132ccefcccd2c49caaa15ad35722c8589e77de2f0d051230ee5be2282bce7c392da8b069c6446cb2011d3a4b4915a131),
    (1,0x7e6bb15bf4a7ea6ea15c9a6113b6d63482f30b3640f4f599e304d59614d16ae3689ef3d794af5a206211d267c1a4130143e613,0x12afe335c23eef25713a01c885ec477607e504370d88560269ea399eb162bd721d63d2dd24cd8c38ac453c2531543ebf62ff451,0x4119ffe26599df999a589395542b5a6ae4590b13cefbc5e1a09daec3eb55768cc18cdb4a189d4788ac31db1eb6ee289df3ba9),
    (0x4119ffe26599df999a589395542b5a6ae4590b13cefbc5e1a09daec3eb55768cc18cdb4a189d4788ac31db1eb6ee286cad806,0x1f99bb5fbfff273d7a059a57ef51ba2b2355dbc3901d7e4d35350eb587812753cd4c40f0bbbb20a50be1d1a20bf0280b1322f,0x401e86465f40c67670b651c5248f50ebcbd11a37d3789b02e2176df34b218e91c53a4632389377f968390459641953321239e,0x44cb2c553fdd96d20343f0c94df17c82d4e04dd96622442ccd62e139d9a606ef75b5758cb7b05c5e6ca3b8f3814d5f23),
    (0x44cb2c553fdd96d20343f0c94df17c82d4e04dd96622442ccd62e139d9a606ef75b5758cb7b05c5e6ca3b8f378547f23,0x2a4edab521289c5c433bd08cb7fbf72ec9915324d0b56ef3781ac8032628c94c94f5c8ea59947c1337de3fe1ce160aae,0x2ff477996d50fca49b32d7adbfeedf304b5318eaaac8306dc35c075ec815fc001d2962abe42fec5266f091268399c1f9,0xd42a5f5548f9c50d327b159522b04e4a4a8c2ad749c03b4cdd9de7738f5334656e09ae51f90aa35454e1d249),
    (0,0x2357ecd372451590005da9b22d14ddbdc27e1b866b7545d51bc7bf09efcba7a564317cb1522459088bd312a2,0x6397c8cb19a9ec20183f7ec73d3f830a942d3745a07c5f181f1b0aca71b328f151059027d7d931eff8d05fc,0x1792ee25eba9f9733e7f742d03dab35d96815a17ebbfe56c32cf2763a31ca83fa7ddb0d945d0220641fe9509),
    (0,0x6e883f19ebf1617b4dbb39bf11e4e4ee4f0a5daa21ac0cd46006958e37c12152feb4f9137e9e2cc638f9b72,0x15edb823cfff759900c7eff0dcd28040d2a60212f8e1a740a67a0b2daae5dc06ece796526168b1b5816a161f,0x51ec875ad7abfd9d370920ceb7af7deb4c5a8f510ae1252aff2aff0193764e97ad76efb3ef46d42f519),
    (0,0x20ff5547318d1689e30c0591e7cd30bbc5d23af294ca6865f0ece2311057e820dc79e2892c3a3b334fa,0x8716d05d527cf74a658546b650d5d09f214f4354df8619d4778fbf0326285e72719377d06c077365c3,0x72e413038ae614a8c9b0b10c13df3aac397273957df3ac3ddcf4670aca620f232c2bdc228e0036d),
    (0,0x24136384136440516c9231c459b763474fc9f5c9ea45976a532d3e5073463e1b2551ced127a20e5,0x631db77f5a3c17e96d2636a0b92f17b5e96fc095da2249f05d8631701877e137470b4d48d964b12,0xef47805d5ad3ba3bda3e3e652f6ccb679ffc1c418cd6bfee4fc0fb8e0e6357ca3b149caf),
    (0xef47805d5ad3ba3bda3e3e652f6ccb679ffc1c418cd6bfee4fc0fb8e0e6355a669b49caf,0x59e92ede6b707a9470be8a353a542e43ea94efec12e0bc42e8f773e8fb1655ca4cff6d1d,0xa40da255f6bb099de6523abf6892a8ae9024fc890420383eae3889b180840a6840411c2e,0x206e28dbd666b8706f9d6e9912b1f3e5433a27145da88c1916b42c68c9d7a37),
    (0,0x1b04d5291adf7afe7640c762fc7f11229d4cf11bfb8b919d4032598e6ec5151,0x1f01c513ddfaac46653faf51897b88b70f200f15b5bc3734043981a227b7c4b,0xcbbbe5fbd68b97f62cb29daba6224148b8a02f40cf153a371636fba63747),
    (0x1483ec4b806ab991e7390a7f2f24fbab9805f8ef891ee96ad57b109bffb0,0x288e85d8e46c532de26849e65a02c71a8a38379b257d251e432b0e672f6,0x2cff917ea1b9170bfae85aea18176d3382aced9705969f2b691fc2514581,0x45f8d28c9fafc051f8e4a02e28b4f9c01f6d3b13ef337aec40effed1),
    (0x33fde53dc805c85915feccb0b3c7097e6badab47dd939e1f82c2e47b,0x26606b5cb26dee0523b2fa21f156d59e987d5cb39a16b1f32ac53878,0x14521906bb937c767bf04e5db64075153d6a99a5a3a0855fd374cfdd,0x2bfa89228ffe5304646ea71accd75b0c3a5181),
    (0x78ce826ce9cb05b6e6711dce746aaa4968257,0x2b49fa55c740d21f3122893367a1dc8b0569fb,0x1741baa3ab9f17b9fd5ee8a0ca87faa9f84a9d,0x260e1c21cd83cfebc121367b403346bad),
    (0,0x2548543c7d90479d817e3a2d95b9eb783,0x57fc7aab09fec675fe6687d14cdee2fc,0x1074cde51a99dd5f0cf8e5a194ee955),
    (0x91f82cd4dbdc7d5073c33584ad5953,0xcf13dcc01b506dfb56e35f81a5d1d,0x7915ea3e3b6c5d314f858955d012cd,0xe7276cbc7b5dcca5f1dcb23231),
    (0xd576ee315e9a84b072aadcd5d6,0x8a87f60491316662905f425529,0xb63d72c7437f8b4202f4e9c43d,0x18e270e66e2b442f4b260301),
    (0x16a95bbd20fd2dfe598891e2,0x362726c7ef1e2fcb8fd4b2a,0x148db64239d9dc8d1e7f413b,0x17cfed1c32d59f742f1),
    (0,0x113d046ac7a06375e89,0x10c8a3b8479b421fd6c,0x24a59bcfd30d)] (by decide +kernel)
  · exact checked 5 0x7e1a341a0c2810203b066d0525ac1180e0828102039060434803a10181020ef07f970ee53697b4c583821204140e01a3c89107ee241a0c1c10302183b40caf0d49c1a95514f3c407040c08112e03c1a4fba89f7fe7db5c60750c0e0818103 [(0xeace89b241558fb1510c22dc00e4e7e4afc3511629b0ab92f2f3920bba799f0e832a5c7c7aa27d61e4aaaaaaaaaaaaaaaaaaaaa9e08aaaab,0xbfbe0802cf4e0d36259ec2012c4869db8e41d313c674375df16d17da07b28a6b8f41daa8cb1ec15534e02d5046e0eb20f0a74cf5ba640096,0x3edff6e6ed103aca0b8183454e5eeeb5306435d8616cc6bb10a8ed661559e86bcb540f1eb2ba6df235c4c2bcc89af0f6973d31272c30e6d5,0x6f74f7c6f009509f049f6de94f5a2538f3877c8a9236569f5dd0ecf8b7dd3fa5c5104c3a3fb2e3aa73798b3b6d7968edafbf3aa0b2f3),
    (0x6f74f7c6f009509f049f6de94f5a2538f3877c8a9236569f5dd0ecf8b7dd3fa5c5104c3a3fb2e3aa73798b3b5fb5a8f661e56d00b2f3,0x243c2b729bd5ce620a93528cd547433c61d4e827dccba58b0125c7ea4b0eceb2afe9466a5156176504975dfcfa60f023d7d3b2a54307,0x4a682b8f5052d9ff21f4253d5da0e7087df76164aee3023d0992a912f0efc30778910710d54a59fafae125266ce16d14a7f8c7bc7906,0x15e50e8151e2ea34deef9ebe7c7d8169a39ac7e96c57a156dcbd4e07acd3642f3310d593807bfacdd17d4b8fc88f04d834866f613),
    (0x15e50e8151e2ea34deef9ebe7c7d8169a39ac7e96c57a156dcbd4e07acd3642f3310d593807bfacdd17d4b8fc68598b276966f613,0xf5638ac2b06a2b8b566c500ce1035d3215f6f140dd28721ba8cbf62cadb9100f7464d62bbf9a578599004b0924d092173b03fb47,0x5a2b875f7eb20080a3a1b0e3ce0cf28d3e6266d41b32ba032434ef969c655bccff82f646aebb858173da8bd4896f3a34983936b2,0xa217b5c9e49426988caa5c94853cb9be56bd643e6185b17c0bc1972b0ff76b0690d1985a9160b2f3b7f4bafc5dce0074858d),
    (0xa217b5c9e49426988caa5c94853cb9be56bd643e6185b17c0bc1972b0ff76b0690d1985a9160b2f3b7f49a659b722174858d,0x3cd688b4894cf2666e5b7601611bb8451f6e17cd8cbe5e24b4d4bb843a8361459aba291a2491eccb7410f9fa7b12c8ae8d4b,0x2547108643e02a1a48218f506ac34000796da81874dc2cf5cbe18fabff95b586b8d2d261d86fb283c41e27a4930317bd7934,0xe8cb859ee756bf267d2f8df03b39698cdfabd3d4067ea9729b653a871eedf24c74223023960fe46cc3b1bd076c0a28803),
    (0,0xb0271102328e8bde5aa20e438054d9d99ca50f2149941e5c993f9ca0f3c3b451904db4903341bd16d4f77cd13e1a18eba,0x242c3e11e4d1daaf7fade0856732bc37d385f15ac0f3756e8db80ecbb0d795e1e575e4a8578f10316a51bcfa504ae6d4b,0xe1bc19c77e4766f1f93e287f7895a93d0f08b3e59eb71adaf113a111c6ff2cb1e7d1e7e16d69c5ecc139729657b5),
    (0xe1bc19c77e4766f1f93e287f7895a93d0f08b3e59eb71adaf113a111c6ff2cb1e7d1e7e16d69a555fedd939657b5,0xc9b95125ecd8a49523f4579339faaef54828a6883606e7617dfb6a57bfe68c5bec07b16d14613a3caf6834d9783,0x4866b965ce254014a97aaf167fa9f4b3e8e0f8f07b7e6d0f510a7f5470d50049f69f204c69a3d200992710aec92c,0xe1bc19c77e4766f1f93e287f7895a93d0f08b3e59eb71cbbb21b87b9b9b3d664fd813a52d2e3c24006374f52bc3),
    (0xe1bc19c77e4766f1f93e287f7895a93d0f08b3e59eb71cbbb21b87b9b9b3d664fd813a52d2e3c24006371e0c820,0xd9732c1213a6c746a0095bfd39c4535360c4c83adc64a76047054ef375bf8419a195744d00322f325c9d6dc9454,0x58dbe27992b64bd0d6c6a8d8f80611a63d506f003ad3ee98806e955f5c8a42082f348832418ae66bbffa8dfea2f,0x2d1e090059419331494af4085d43f319b42d9a314beb9a0250571b6a6280f3e3a7614e565f2f97f8ce3d),
    (0,0x89749af338585649567b2ac59f65a0d3ff67fd2b594192b387abc6a4b6370970b3201cb3a42d486dcbf,0x1d821ddbe94d8855359aec5e2d14737fec7ac89c5b7099ab8a3052cd13f2caff120e65b8839b9e0f9dae,0x1f32f90af073cf92d929b748c49241d71d4b06aeed290088b848a8e29d41fef396f5795dfafe3b),
    (0,0x10fd2eb3e33d59b18266f4746c2e538040106d2bda2bde3b026c65857b56498f4078c60bc16890,0x6e6ac668ebbfe67ec4033a6a09a0a419c8d9b3d6272d9a9be698f4ccb9886d48880626be1c804,0xa30cf81331ce595081a951d481d4cca7a44165c7cf4dd150ade5bfecaf45b58b6c605),
    (0xa30cf81331ce595081a951d481d4cca7a44165c7cf4dd150ade5bfecaf45b58b6c604,0x3b036f027192ca6dd928a2fa426ca27baafa52f8e65edba44eff13ea4980e64569b40,0x72c6bbc036b6a3ebe04e67e84a80a00313f591776cf1b0998b7e21b2f9dafbc8226ac,0x7039dc6176703897ce20a050f9177408466c9c8e720d337857d963e32e742a1),
    (0,0x57048736998ac33b3caf95bffa0ba1aa8a56a2e9c87905485de3a93101b4d26,0x20d3b74487b06b0185b207d590b6b29a85ce143330357d81cd4bb5a29addbd1,0x134a53287906e394aa0f6b9ec4c86cffdd7fefa547877541a6d01),
    (0,0x1049dbab34bd2b7aa07e98e5ecb08c7c6e0f075f6e9a54df62357,0x738faf786c26be98063bb16314c33f3159bf44ba607e4fdda9d7,0x25aea130bd1cc5154272f2b67b70bc199d6ce9aeb341fc7),
    (0,0x2548aa721630d6daec36ae91e0331b518b7304e0b3acc4c,0x6e432e8816c5fb2040cf1476c961c2b73960d95f461c37,0x2b6e30e9f1efc5a0d7f9df4788ddf129),
    (0,0x2343b33e2a0b356a4d6cae8de961cd11,0x9398b5e23d12d24204abeed7912137c,0xa2d140635135d1a37c52c9),
    (0,0x459b75f9794c27d71bcb2e,0x5acf0fac34578f216c7706,0x45d15e136ec41c404eeb)] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a7 : ∀ x ∈ ([13413243,13513543,13613613,13713631,13813749,13913317,14014037,14113047,14213723,14314443,14413441,14513947,14614623,14714423,14814907,14914807,15014749,15115019,15215317] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 4 0x1fe1c2c109021a0680c7711e0c70e0f060d060e08281020b506081cebd3c0f7880e040c45c1f2c9801399500e0828102 [(0x7f13f206f55e51098c4b2a62a74e1e657e1937cc8e141874bb21469e7c3a9e9a2ee290024ca3c05f159a1e9bdae5591581c5fcef7e4141c61,0x24936bafff3c44084cc9e88ebd2f5bb5773a1b3e35d66f0f0aa31aa30da13cef9f40d96609e3b3ff4d45413f750011694d7e290069c1a9553,0x1aafe1a202aa802c0afa02a04adcedcea4f9e5cc523c4c5180f7ca946fae8a35978fd945debd9fcc14a69333e793aa9d018a0a4768f245c6a,0x18b3975d5933a37c0772b1c896bc4f63d631366d5e7d3c7356f188ffb833d9e02d2e0343452c9a40ccb029dd94f22572dcd220c719),
    (0,0x115dd16edef19b68bc6558829c3118da90680265ce96d5cbb57ec1e294774abfcd10a4bcf24dede157ddd9713f19a8f62c5f149b86,0xed3563e7fe05e349d13704dd61c4f22126ac5ef99dfa778347caa0193c93b780ec5b295833ae9c15023c6a6d3ee3071b2cca8f028,0x2be9f0a5f3ea0631d45a1f9d7dc08d2343e5b617c46cdd3ed37492c2484a3bb767442b49e13406dc8ad791ff65f0fb61dd1db4ccb),
    (0x1df66dbd4759f8cac988b3cac875846f74fb30576f6ac593821cc97872b11670706111806223f1e3415315ad59bcad8304f158b20,0xa35c79f186ea7ad58dd9947364b9965e3d4a297096aab897bad9ab78df5dfc041f25727bb80e1b0a371bfe6a73a5aa79f1dc4152,0x3facd17796476487bd9ba9adbc4761f2b236e35be46d6b14dbd94fe4921d92f8301ae9dce5b6c0b7ffe20367bd6e64a95fdd278f,0x1de6163a85636bb4fd842b4ffe783484f25024d4445fe856598080d9176ad0073672dcd308c2d3dbe35ce0157e760100dc34bfb),
    (0x200b9a4cd72048426b916aeb7ff5428a992a5b6b1c500b74107c519e7a127236024e5d0c2a94839688b0aa7d4abe662ba61919,0x17570eee6e144f15961d0c8d43e611914274005c417fa555e440c5a683524795752548eb114d378a5279ef5a5cf35352f51a9e,0x29a0554fcd00a9b958035888f67d0de365e8bd81422e6a90f8493513f5af755a526d3abfef60179ee4f6c15eb59b61212f6c99,0x7e63aa24ed4dcdef533ceddf8cd982c7af0cf5b3c453249f5c69e7d71ffd326380cdeba93ab1aa50eae1e8d84df91b),
    (0x7e63aa24ed4dcdef533ceddf8cd982c7af0cf5b3c453249f5c69e7d71ffd326380cdeba93ab1aa50eae1e8d5399578,0x29be288d77a53528eeb6011e4e116ebb7bb4eaa38073f9610ebaa9445c0629790858e7d797fc1173ce00083eaa1f0e,0x6e67438e26d798eb1bb252e717e96c390ab61ca3d134f83a2e3f335f6e6f22c0f771ff883c5c948c07c43034cefa99,0x3e2669d18dd7d0a7ff81f544ea90695c3f75fbb580c52be738e513c91842b6c568cc86e53d596ac048ae3137),
    (0x3ac87d682db750e6a9afe0d413ff3d83b273fba0a6f1b1d4b2745e558e4b7392f5000e877acb45c829a38b3c,0x25f4ba11312dc500cb5349d67cd3cf1389531fbf61fdc979d69e3ee8a1d51ccec93b663346f714ef71e20bca,0x2b5a9b25aae0f108ea6ed1c565c730f59d7c70c97558fa2f4cf56481c85a22e0c5e253c6d4d5837c10ae5a44,0x3b33d586300bdbaa723d5fd9a1747f938bde5627da88e5a5ea367d00c86b043908ee9bf677c50cdb),
    (0,0x1e4384f8a14f1f4036101b24f4c492e67896878484e3041dd5fa4af0bb85eb44db7d2d6ccee91ce9,0x347e451ab06db92abaaf50fbf867db535c71bf56a6df7d4f3699b1b7b82b7901a1a51ff01befc538,0x27f4c0887520984d93ec82ffcafd5768da3e3beb16fd44ec07c13aa6b17387ad0a3a22137c435),
    (0x223d1600000,0x1ab9dc6913cef2dd0973787818023865eb9e493eb0565ebd88cdc24329ecbfbb98d2356bbd68e,0x1a0f466e111a9aa1320cb03c5f3174716e9645e1098b7b896f0dad7498dca4555cca4c34ee396,0x9e50b66686742ae99a08c9e80cfe7980e2915dbc6c0e5f568aa328a5de97),
    (0,0x97515d3952a1be5520cca059dac271cbb0e7dc735ed104b28bc6dfa2817a,0x24e1d417012e36798f93c726c69406feb52ea0f0c59c754c1e53e76bcff9,0xdb0dab81136bb9494500b388de3a730a5681c17ca5164ba07d7c2d),
    (0x57781f60d0b66b36f8ea5131dfbe44ffd3d3f464089adc3084e2f2,0xb3c733c790f65174c363c976b5d05587d4d3d571a5f1d44d547782,0x812f89ea8f79417a0d5906c57e72397c8ddd84885e0c6dffddc641,0x1159cbaef9ef2fa06ada0926b8e552a919b88794c77c17a77b369),
    (1,0x3fb37bf18528985feefa6d68c07f4dabbf84ecde99e9adffc59f,0x10d36e96999bc7756f119018ad4e39db80d1d00e64d6a95dec39d,0x2e698994b1464686720c83c3a74fa2bb81ed3adee98e1),
    (0,0x26c0dd800d683a896f25cc6e2da83c1ab4c454589cb53,0x1f5a86de187d70bab412c3327aafc025f6e03453f2c31,0x169078da6285c53f06219d1050ec9a5c79cbca9bbf),
    (0,0xf12d290a7008b7c662692e31673b0a1294392192e,0x120995f3506f79868022a85aeb0e664ec11f382c07,0x122bb1aeb0fc07ea60101721fdf953cc7551),
    (0,0xcdfaa786a76f5329dcdd5f1b5f444cbc210,0xc494b4f439df0aa385cfb0922b9f69d5ed0,0x3719f38b59b70e02949b0ec1af039),
    (0,0x20073bf50fbdb49203b8aa79906bf,0x19f8ad05c9804495c5bef74a30f3f,0x3ec4628fbe048d76555),
    (0,0x28eeb5c7d8160edbeb3,0x3a1b6e8ab7ce0a8a589,0xb617200eb2d)] (by decide +kernel)
  · exact checked 2 0x1cf7180f10e0d90e0d840b830b0414083041032d9aa002eaa01ac30330a0f060e0818102 [(0x44c15be0daa18954bc0b86571c4563f7b51404bbbe1dbf30ded9feed89262449eba995fd814cda1a800e996e6d1915c6a595ae7c03e64371ba,0x33ae0d97717a9cb33e27a26de3e556bf32ba34aadb65ec19404a6876b1d8758715c893222b11422bfd58cf729d9e986a3673fe78b57b26935f,0x452eb2fb2bf69711221b89ffb2faeeab582d72e553e39ac3aa6febb2ae82c592ebf032f2b0238741d231d10ae4bcc818d29475b873e86ede70,0x2ee0750f5e1e95f0f6296a008488fc42cddf2f834624b9306975c301f32762b1a6e198e1ae3969496970b4a545368045447cbef75956da3),
    (0x2ee0750f5e1e95f0f6296a008488fc42cddf2f834624b9306975c301f32762b1a6e198e1ae3969496970b4a545368045447cbef6c9c8da3,0xa3fff12a33de79b14b9368da4f175fb13c30bb9f9d3810495addad55cc6d70005aad42a71e5c3d5fb6f740ca4f4d9729548d7a8706bbb8,0x273e03b213a4ada6d93c2221fba6ca690383943224b97bb71b94b47716e6326e786a77d252dec471e865c23de0cbd12a16dfab1a62b977d,0xeaba4f2a868b61f98c63b7675d6ff74ac164733b950f83c3789a08bd44b5453064bcc144ac24ed5d9c41e302536f7e15f6d38371e87b),
    (0xeaba4f2a868b61f98c63b7675d6ff74ac164733b950f83c3789a08bd44b5453064bcc144ac24ed5d9c41e302536f7e15f6d37a79087b,0x78a63566ba0208e0ee90cc3c7ddce4ddce8bbb9c1a9e1808c5688ced4a04a70636c7bf173bc9cb2b8cc18e1b23653862cca6ab05f52b,0x8f65d180903c928eaeb3fcfb7a7905ef33b6d7a3fccd945420e6943498633bdf8f602b0f8be64ad4bd56f7f6f607c4be58a76f1e86cf,0xd0a59bb405d13aa4ee918694c4d54d97c85949fc12b8751f87a55e0e20ade5a928035413285a3ce960676edf7841ec918508c707e9b),
    (0,0x1b76e7e3d57b7c7c315d219011f08cac84af1e2948fa42c9dcac0ef723d537d92e7df57102772113048d6075f756314cf978e3a192,0xc15626b431286d540cc756be4de903dd7bdec0ecb9ff56a1f159537e8a55a5d8e023647e8413860a14e9b6437138dacce9183a67f94,0x480ca3a4598c2d19f399475a740e7251711a64baea913c20a2c43da419faacdb78c149f4b7dfeae1a6e8ecfed9078bbc413),
    (0x4124330988b00ecab19878b8e8922c51af2800b8196426b29fc8ef8dc8ca9a44072fa7385313a23514b18fbd827ade63008,0x46efbe694aa232a64d0096c2819e0264c5c7b1f9e55afbc286db4cddb4c4b84eaed852aeb87d1bab47bd42ca9ade03f7178,0x1fcb7fbbb8d92fb3b8b8a16164f9c34f0732c775a5897fd222468cfdf6edff93f4ad267246593a3fc69e9ca54f1c173cebc,0x3b4451285a88d79f721d81578b7c585beca999a9fd76a0e498491374c62a31a07306fac50dc919df50f0dc7),
    (0,0xc001d459b93184c17642649926b6499f752c775f5166b0601b3bbc58dca0d311726bfed95d9578bb2aff92,0x3ab62ac3ea149d961ffcc17730b55a95670ad2fedaee297424e6e2c3bd1983477dd29f5799db451c170f2f7,0x729708a03589fa17ee62384ff296d8adca24b4ebf5f936e11044f06eeaaa180bccf61bc5a6770190ed),
    (0,0x33ab1fd2d8b6bf05b4cbf64375f72ddd586a53dde021371c4c0bb8b41150626d95c881990abec96925,0x2f092362cb6d4ae24303e597557b00fa2398de305952767332260264bed3275d97ec6f7c422e141e16,0x7e86f64651eed9e8f82355bb98762643fe58c71d055e6b4266810512f4afab85526723dc4f8667),
    (0,0x935a983c1e076e38e7bb309ec79025032714809a5aac13936cede1b612eae43cbce1dafcfd6fd,0x5fa9b562e79b6b50c5c4b19ae6ee0c7b0e4e26689ffd270d95a645a1dcdde6db99d07f892d43ed,0x1c483505be551f042ceb634f260dc4c8ddf1fd71306f067127027549927241ebf73daaa9),
    (0,0x10a0e8961202491359c2f917310f7af5d72dc5524288b279460c725d2558056f71e61dfb,0x125d6a5620bf4c1379838e851f72f99adca0b8feef5450cee960e0e4a7b6453a436120fd,0x519f76fa6f4297d593a1b33d7106aecb8842148a0cb66e5a5b1316751b86cb2299e5),
    (0,0x4005e9dcb2eafe5c0b7597374447fa259a293c4ce3007d877dc04ca7a1eab07bd3b4,0x16f1d07a20d6f0add446a1fcf370cccb41ad13e14efff219f96e1e850cd32db06cd4,0x6c2c0d1e44ced99ba813973684557121ece4b6235fbf1f5fbd3a6bf81),
    (0,0x55d72e6459ff265d1ed35f414be388736c4f2c5221b13662179c1086b,0x1949d23cd6689247fba67679a8bcc807ed5cb028add64fa71f6d62d7f,0x92211239017758ad5652bfaea1a3dce4ede7cbce1d3b6e6164d67),
    (0x92211239017758ad5652bfaea1a3dce4ede7cbce1d3b6e301e9c4,0x1d99c4083ce79d9e54df8a89b40c34b2a893302c832fe65812be0,0x6bbeb677a360d39e99730542bfa8e0fc8ccbf5b2a36619c4ad49d,0x103c903f390d42bded25a3852e6fc40924cb74588c8da4f3f189),
    (0x103c903f390d42bded25a3852e6fc40924cb74588c8da1df8de6,0x422d61d298ebf973648b6f867229c630210f66f12917e08dd49,0x2178432c66726af7ac31d84a06cd4a800336eaece1061670ae4,0x6f5a2057412f8b5b54451a9b56c4d154563401c9beac857d),
    (0x42ddbeb84cb7a8638d9e76563b122e8f1e6294cedb4004e8,0x6ddb0bfe3dcb00fa04c0f2c5537604f01e41f3698da8d408,0x6ca9a3c3defb066baa1d9530bfb1adf9bd7323133ffcd462,0x251e0ac7c0652e73c6c1b38962d7af479fa927c6cc9de79b),
    (0x251e0ac7c0652e73c6c1b38962d7af477f12656aed9de79b,0x2072ccc14ec91e619b094e0624c4bc06371ed1e204a6b873,0x1c0f1eb537c48bc36abc73879f5d7ff9ee397872930f574d,0x95999b5471df89bb59aac7f76b0ca7710d63b),
    (0,0x9b05f158e3e82a86c570989ad34d48ebbd83,0x126fd78d46386975a61675bd0f936a028f3d6,0xdef57286ae3f0a9b41fef7b1d),
    (0,0x5e0e7236fa47492c9e5421f6,0x6eade7c2b2ee468bf8430e950,0x4ef55be5e34c93)] (by decide +kernel)
  · exact checked 2 0x1b74503258a0604140fc1d217f29bc303286078307040c08182b031d4f220cbd160e0818103 [(0x9e3ae7d530d064a6b704fbe85800fb324b80cfa204dd1e33270a3c8a1cc58e2fac4cc20589ddd6f76684fee9ca50891d0e4f570e9a9682c45f,0x1561ee71b4a2a0e29207f10bb4098d5417153fd071d87104ed641d75d7c690db16b47af024487a1deb4c9fbbbcbf1dc76e34c51ed619bfff857,0x24aa612364cbb1c7df008d0922eff12c7b1dacee9d6180e9b9d515e910882eb12f229a97ff317228fb9c92905890ff7dbbc671771d69110c47a,0x1a83623c48b0d46bec6e8b7504ac201f19be2e336652681420f3c9421b25dfb755ee0a6ca709d6353478081c324f64a82ae3f758117faf180c3),
    (0x10ee69f3e74765f9e3b340a5bf9c4521fdef7240f7a1dc5f8b610107cd6c78e34126bf9e92a07176a2462f25bf149557de33de01c1129e26ebb,0x5c5717f3085cb5dd80a3fd445d0b2eddbc00e34f7453d3370906125dc5a5c8223b5d91d7ced50b726938d0a4028474c306feb4ffaf5077c1fe,0x930249215f54131f7f031f0eab265fb3a511c2ee9c779645f14516c1ec457d6549f154f2dd58ea59e4cb9e11377c5cdf875728b2d0da05d737,0x23efd6dcacfbc6c459c6c569a864d9158a0ef9188cba9638295847fb3feab8b4b6653ebbe02d3cccaa9d07d84b8eb0dd140e32c108cc7),
    (0x23efd6dcacfbc6c459c6c569a864d9158a0ef9188cba9638295847fb3feab8b4b6653ebbe02d3cccaa9d07d84b8eaed3a7e874d108cc7,0xdca765d1e356d79cf3f7e0ffdc93bb732918980772789f3784a37dd9e7f49c65439c30877337074668e08c502d3292d7f5d2109d415b,0x196990573cd8d5ada1d2b98ff3d5745bbfecd32715edf858a349d23a45988ef3d4d2bc9bd353e8d70fa91691f4e8e007483801a3831df,0x21d2ac1afd29338b9fca23364422ae3263d1db6266554216bd8043e416c463a8263bdd85a6b49661551580c5104832c3140045b86045),
    (0,0x145a985b885cae52120a7cf384303f51f0e50da3154fc4e9b8d780571f73a58cff7537256ee155679d948b223025d69f9e316acbd05,0x1477b61ae37e049b19377eece0840aadbb7fe44590e730f38a0c115406974c7a362c83b1eac0b2988958e793d551b8b4ac586db7e66a,0x4d4f403db05e2cacdaf299a09bbcfbe0e428d0e0e9e7727d1edc097a42ea87529a895f0db748b431561269860b44df69f7cd16feb8f),
    (0,0x13d978e9a05d085be64f02e523e42963433d102ff31afa4e7b2cede38d879d8665fc9c80bd6f7a1be33d690bfaa4be783b7c5b43136,0x3eea42cd62949faaa08a651d985f98ce7dc54b9209a47e99fbe8c88e86936a939ef7a72fbd02142eccee15749c5e9620a4768e5de4b,0x1bd4f12e35915983e26245b1b42b08ef71d6877f4d5841807b2c8d40dfcca04b7ed716a77297aa36e15fd3636f909),
    (0x1bd4f12e35915983e26245b1b42b08ef71d6877f4d5841807b2c8d40dfcca04b7ed716a77297aa36e15fd2d3e1909,0x13d5d99c982ea84d3a680a00548b1587eb28d7a1842ca2bbed2926c2ac50b2012c43e9aab09d9d8c60666b1b6b54c,0x1252c9284bc5b1e461de39357b70b15cf84ed14fe0fb50f15914945b07e1f2b080e1b6a41ff98621074f3e14de024,0xf186019100968f516fce4b7294fbf6c2c62ffba32a0ae49213cd3f0e924e90325f16f0bcb59d16f0771b029073),
    (0xf186019100968f516fce4b7294fbf6c2c62ffba32a0ae49213cd3f0e924e90325f16f0bcb57c802e1b3c029073,0x99b75b1b020dd54f2406b4ab028732e78c597c4ccd87a8d8a846014f5eed97c6cf8d824c303420729e2ef991a4,0x503c564f876cbc28657e87fbe5abc78b38c087d6390b9386b7ffaae6babd0331a18e912eac258c8e4741ca2ff,0x210762acfde473df603f38442ea15cd26e3f735e84a7cb2873ef4c43ce520df12fa8c2070ce8aa5e3d3731d29),
    (0x13705ca622d500447dc218fdbf52b46fe4b81f911688b0c68c1c19621f992f2931c1fd14d2fc4a29a649bee92,0xea86c9fe0986da51237aee3d561cc361a8e816385e810fe4ad6d5c4a4bb1b56259dbd56748a2e70878a473a7,0xede8a28709e9512d2c4137dfd3af78bbcc1799d42463854a0884e61882264006f150f121b80caca98507b933,0x1fdcfcc6d46c78a5970ab75f424d0b1e19e136ae8a56bb85dc2ad0305e4b55d919eb1737659),
    (0xfe8433c2461aace4fe54e2716b772e88b415603538b3262b2ab98be20660f66bbe181cba0c,0xfb71992d08f322a37de8233033011c4ea1fa81005bf39ee2028cffb395ba19735a4f48636a,0x5978901f19b31fbec9f8f30a4fdefbd83b77c816fffe27cb1fd2321154438588a9d8ab04f6,0x376e11bb95e3ca49133d825fde001901fb7b4fad5738b84ec0a69bd5fa963dfa8fcc3),
    (0xaa61a45b54c08cc9c1898645d75d59741934ba2f49b71cfbd0a0096397ea9381d006,0x298b1408735b9d00e5eaf470ba5854cbe816be2e793f82192bdf09495b38db8198e07,0x232410bd50e9b9dac0f60a94808eef386fcbb9a40da077db8ccf2bfa5e9fb31d73079,0x115e778268db2fc18126e713f67ab753631a43f4b01b9dd84ec48feb3),
    (0x115e778268db2fc18126e713f67ab753631a43f4b01b9dd84e3501eb3,0x3d46c27c7097e1759b0b6a33da3ab15c339f1a12856c336f51388749,0x3714282d7eadb4767d9223c6da498ad03302251dc644ee9a9a904d6d,0x1f491d831a15801f87975a6d5b99e529a044747df0289702f9b571),
    (0,0x197a88f021e651de9c87ff8544a645dfa49225cff9ec053b6f70f8,0x4d054b05b4f7fa9ba099ee8dca112c7269cd70c200ace28de4bb4,0x2e8677bbcd67fb270c24f7244fb8c374d5de9a78bc211ced9),
    (0,0x265836b97d47ce46a05ea61c238967a493a2fa38edc0cdc1,0x1669015090e1012768ea982aa9987b026f78df3c9e68d8950,0x108ec3f205b6aeff447fe69add43fc1190a39c2d69e75),
    (0x31463a3,0xfcb942399292592e52437fbffddb8f21890305263c86,0xbd9d121bd1295c3d28c353accb5f6290bb555f0aab66,0xbf1df8ca89f4c63e6f1e7152e8ac767ef1ea729),
    (0,0xaf10a6389130ef5b319ae4f5a659d4346215679,0x808907069a30a773e658fe165eac4faf24623ac,0x26b50ebe1575a00ca5161705784a21753f065f),
    (0,0x66b91ea971ae7cece54b21e285026c5d9324d,0x1d8788b972c9ce698346cca3046c4cf09c2137,0x1db0959ed11c954b19ab2f72881e863),
    (0,0x611c568069310473656ba2899a88c2,0xeee8ac55066b6ddb2de25e264b5fd0,0x27f61d66cf138dbf861a29b),
    (0,0x1b157d10eea08cbc1ba2d60,0x297415c75d191f3d96a7b,0x1a00b59f2ef0f)] (by decide +kernel)
  · exact checked 3 0x330a0f060e086810a042071e08f0650c0d8406042c29019e97d79907c4403be201b0815060e0818102 [(0x132202bd9184c1614237a329ae371af9da52024f44ace9b371ac881d7899466bff94f9d93df0313fa4cca68e6097ad1e0606286e4f6382cc1aed,0x891a730b031839fc079fc7c581a5f0bc1c39f7a6583a1f2266714e35e70bb9a91b241bb5619a64c9c88826bc64bed21a56bee104c4006f899e5,0x20646c886ff2a8b5a600bad776d72a6d353e3324ff166eef366b02324ad0cd47caf4e7cb1a05ad8440bf746f6ef19d2755c6c79fd0508653127c,0x11d56eca47617e46dd0b0c555ebb6371a201e9481bbe857cef12ae8d3fc841e909ba7922823840e95a14dd6beecc5931f2301616a5076b0cc6b9),
    (0x11d56eca47617e46dd0b0c555ebb6371a201e9481bbe857cef12ae8d3fc841e909ba7922823840e95a14dd6beecc5931f2301616a5076213e6b9,0x24ce37d25730a84f86606f891249485ab7507a18ee7f399e9123608b4353b3a39f9791a2640850b47083666d16eac11cec1e9884bfdf041013,0x363f768cb0d8143034423cf01f9d1b3b2c2a2d36b7d8d777514d94d974147683d86fef2d95234cdb8e65bb6326adf10987da47f81f996c11aa9,0x245cd9319f46d1244ff0cc37221a6c752bcbd295f16ffd4c1fa330b8a635cdc941e37199f0a3b37d39397ab6f3e1ebe45ae1d3441),
    (0x183fa5f99934be6ac643155c23d1cf2fe517bcb877095314e296277a30f66fb0d4619a787aef6a3d170caf4804881f02ccd62ae5b,0x19530a5daf86ea28eaa02e59994459f71cc5477f94a84e7daf949ced5450edd62e67e8bca81145fb7d675a1f152d6552ec556e6e6,0x11c29a8372a9e82d84bd5c1f12fa7dc3b5923e052997efbfcf159a4535d84c951b3bdf5043b3e89f21383ca3169acc5dc2313d1ad,0x7cce2db7a9ebeaec4a63b3c6fbd7b254be688708f57dbd9b72356c6019c267581d3f42b88c8b5ca2206d1f52ab905247ef),
    (0,0x614067e4d7c7315fc9c83f0b5a7282276c63bb2530c0e2198aa9367429e27df87ca5644224f75dde1a8a9809f5ef5b3072,0x16291429803d8efd6aaf8049909addbfc48ea3d1345f1e66a29e402015320725cb178000819fb8314963ec4cc197cfc5fc,0x1c6198cedc73466bbde9fce1204ffa29ab9cbe928d7178f24e1b1847fd65d8b7a9af9c9003044cc2fa5143f061b6439),
    (0x1859257429f11e628b9446efb1606b1331a932e5c59cd3e22e5beb04fb8d3bc7478236e69f3e7d2c7b0d4d3c6795923,0x137de8a781bf0ebee5c3e74554b2e4eb98da15412a231f8ac195a724732b556731e46604e470db1d528cba1a9106c8,0x14551db2572a72d2e58aaa447a40d24b478d66c13bc266677459135365f119134ea4f0af32776cdaf65b02adce06b4f,0x8e7dc80534b96d89fd424ebaa5872684b8560247e9103fe3df2569b0bf74f6c22e40020fe456392fbb4f629ab9),
    (0x8e7dc80534b96d89fd424ebaa5872684b8560247e9103fe3df2569b0bf74f6c22e40020fe456392fbb4c4e3716,0x19496d7a7f2953432ba36e90f4e522ba418ef94c51494b3d145843469a51a1659870c809dbabd01ee2f1866312,0x8df8999a93a9a55bc76b26b4c699614a79a52a2b1178ccabe76039dac93ec1b736657f6794e8fc29b1761f646b,0xbfbe08b6321fbb4e96b44e91727b5e85b15a933e643b000a9569671d57d0e9280711b418602e461),
    (0x3912efa68b42cdc35beb0663f2854f934a8629551696f25def5504a8c403c3fd3e83d7fb641325f,0x5a34151e919105ecc39cb0849f69c1b44fa21352de7baa14954adde8b016e6362111947e41300ce,0xbd182d6ff841641e0069ca23dbf1fa27a88fc9350ed93c4c182acd90d4897be49f0a8f85d748001,0x1f4e0bdf0d68722c2d80b402d938b69daa0456bacbb678ce872e811a34d79d52da133d80864929),
    (1,0x1ac836ad5d0f8dbe6fdf500d680da24ff647b5df61ec8ced673b96bd9b8e7e40737bdc34ab6f7b,0x17a3b10f281c20cc43ef6309b7c0d49653a5fa0a484b344768e21c9b28a9981c9e7d9375f57e49,0x49706b9c6bb2751d72a9f866dd9fbb11198d41d5d280607b68409effe99f0c6eeeb55392d5),
    (0xca200000,0x40bad7b74ad36f2f8ee11f3af7a72c279fa5017f7cf799c23bda1348423d3bec1af956dc45,0x175bcb57abc504e5c049a764be2154703333a0ba4b82f0281e4f915650d30dcce72d6911ff,0x4bf3545b7e2b770a1924cefaeba044b6c084f6df8e76c6b09f2053a655d625533c9199),
    (0,0x1c84d0faf3e95c69313c5fcfe4e44d008974acff03ef3c16a91224b1414394f87a0e19,0xdff7b097504dcf6635c835742f77873a095d5bb4ad5f22dbd01b7e2f6a87df2d9f868,0x27358f4417f87d0c8217042dab42807910dff153b76756d4be48a4c9771b36bd),
    (0,0x4ac5b9bb4821fd7dc3e12f3332fd3eac553f5ba7bfdb4ad38a5027a2b75270f,0x23b37c1edbc61c36a5f21e52d18f3f1e179dc7c46e90201c958314d15348548f,0x10d76fe6438dfe4f0dbacbae9e3a9d4d18d87fdd2ce1da00c67c1273eb),
    (0x10d25722be8436cdf6cdaeb7cce72f0296708aa75d2433832d29de988b,0x44fcff4278002f746237858c448191de25ac1ded0ba93bc63e0bda505,0x44364abe4f5cfca0adc57fb806e028f6cb7425755e8471575d1d149ff,0x2489a053035f717bc701b9e2f7d18e6bf0d736266b3730552140866d),
    (0x17cb770ecba5936be96e4920a8e97907927f985c7643b08bf1121d4a,0xf47cd7b3b96476c691d4c0af8e37802b66a0477452e79d18989aa33,0x23e50f008b2bbfab229aeff957d946658b7d8338b2084ed5e48d72a2,0x47ae59130ce098fe4a81c249eb4fbaaa477a868c46c334d435),
    (0,0x3909eb266f223890eb6e6a5099b995815865e1b229daee22b4,0xae9faf25a54fdc231972d08c7e18e8ce9695dfed748481632,0xabae2a98d2fecd6a9ce95a40f6878029f648ef66e75a4f),
    (0,0x7f6f6029f4e23656749d927f09ed00064cfeeba788c4cf,0x62c05ac6054bbb221f03cb7da2c013a57c895169b18d5e,0x32f0260f04d653f06c90d62dc9ea784837),
    (0,0x951eaa0e2d37fb4aa2fe750f00f83d192,0x187c660000a763cde09ba4fc15b3b38950,0x746e0dd92fa0bfdc5b1143d889db0ead9),
    (0x660b0460f6e3a52b77ce385e864a2f852,0x1a9f9f0d56b78f2fee6c6ff876a8e64e,0x6e32182a93992f4520ef3cd1d3461fbc,0x259244ddbb8b3efd13986a8901),
    (0,0x21469ab3e03358d84bd2e8d06a,0x3d4405bc9e568f631d19e2a6a,0x53de7604643ff093365),
    (0,0x26ce058d210811c5865,0x42c898c87d288efe7f4,0x68c7cce4a8733)] (by decide +kernel)
  · exact checked 4 0x355c5876101c103020a0920d349ff9807420502041420c3ac1f9a7b10a0f0615060e0818102052062dd8f0b040c08184f8339c9c983821204143c01eb5751300f06160818103 [(0x165363cd242102707ff46fcf4b11ce134507475617acbe2084657fbdf0fcd6231189b1182ed40d4a076aaaaaaaaaaaaaaaaaaaaaaaaa9e08aaaad,0xdbfb0f492b6fe19f54b305fba61b0594e49c278a3382bf82252bd60b13c72458f34db5c6b05d36b7ac542740c7b958e11c78f1d2580b48ee5e0d,0x345d4f0ae3ac39d102d5783a335cc5618a0a0cdbad3f54a2373e6baa1861e48fbd63b157d7e7948056c9bfa7c6658aa1ea2620eb3a1f86bdac9a,0x4b111586b82a57fb0ded56bc6894d13f2faedc981299e3b4510211c06d75d4a4510addec7317fa173183996ec7a25e85c4bdfba949627eb9),
    (0xf1499e4e7da3f5622779ed4432a4dc3baa7488c9b7e68b2c1e80eba8ea193bcd62c31733304adaf416022c1f330eb1798cd3ecd138703dc,0x29fb59667c2c412231f9245fae3095e8dc98670255a6f0c28305ff839b7d0f5970c52b23878a31788306fcc9c369019f2fe13ebcfbc50ba3,0x2439ed761da831612d866361c0c3bfd3a4f90fe53358ba0d6a212d2bd8f0d77ce44b05f39ca73c8a0bf85611c1e517a4e2d3b708a4ce549,0xbf98351b8248153f23ad13a7abe6b048199775db325b80777d9ce548018dee3056d92ad9a4e1369f8ec156ecff365155517b71ca8417),
    (0xbe2b4ac68779cbf4deb8e99ecc08875d39a144efc85a47aa58e15f56514a7ab2e4894db8a481aea04c6df9b6e0ce2f4487649a64f96d,0x2ca02ccd3641ca55f6c4406b322ef47d47985e094c58a55d42882ed70e615ecbf922401b3425c3a004c4825c8e98ef1e3643d8ea6e4f,0x74c618d8f810ddfbbb3a9b94e639716389cc3386633c3e8bb071c04127b50c4fc6e13e480e991a87bc1ada160919b0814c472a8df11,0x167a8297fe63f82b12f7e9e716bfc9984c365ff42c63e6b67ee60f2f8644248fd17be3b525d6552ecc00b560fe3c81e7e3d02b7c19),
    (0x167a8297fe63f82b12f7e9e716bfc9984c365ff42c63e6b67ee60f2f8644248fd17be3b525d6552ecc00b560fe3c81e7e3c7329c19,0xbcc10cad7cecb4a2ba37c6b62ed2240f7c33e64a596e55896ce103b846d841872dd5ee6dfce2ffd79ab408c21e6a99319de8d7574,0x13c1b970ca042a2825861fbf96cb2a6fc45e15224cf5951e1b682ab097c5a64b93b68e63430b571bb17353ecd9c7d88f5f8592ef0,0x62c36cf2ff501e65846d301bd9d38a9c98ca1bab5c20cb0b4efbc611ad04cdfbbdf41e245a35f83e7ab99704f80b9c7e036259),
    (0x62c36cf2ff501e65846d301bd9d38a9c98ca1bab5c20cb0b4efbc611ad04cdfbbdf41e245a35f83e7ab99704f80b9bb3e36259,0x3f36e55c062063efb44ccdb652b59b0cdae5353d51a4d57d43202838f13418841a75ac7c073cca2ab40a9f47156e2f0e039aa6,0x24f9c180b28f22b07a254cb5263dc22e605d49220d202e346d53d4bdbc6d66734da2faaf9229bfc4f2ba40eec8e57d53c41805,0x32f053106aec7179b5943a6ecd0f76d9a457ee8f99bc610304671aea8c2dc6fbc1e2bdd9c411ebcab3a22d84cd7677),
    (0x2db3376cd2358fbe4c998e5568893c5d2bb6b0cf9188dd84bc5f046738afd335a1682a81105d7caf45487f3612b211,0x246b49b61b96f397e694c01089047bb52c87d0d4a7280534bc62e31324afe8358170aefc745f9fd3bfe210e887255b,0x19ade5bce45a5b6d1b5e25dd334ddf94fc2216151bbc2d0b0f32520e0485a1627fb3a0072e1631768cd0b402ba0988,0x992fe35ff72cc97abdbbec0796133d56e7e334adc3ac9fad814bd20256a48493e17357a1936d446b033),
    (0x992fe35ff72cc97abdbbec0796133d56e7e334adc3ac9fad814bd20256a48493e1714e356daf546b033,0x1f8e8d04c318f1efef794f8532fa4b5b22da176ad8af520da3d95a41cc12ccb224e01334375592a3e58,0x1b7eebc872c88cac9b9aa8cd8f4b5f03388416a60f04c1b05b89b5aa3e0fbb926d97029ccabfeecf28a,0x9ee3af39dab633737266fe47c99fa830221c9b828715cc733ac200cede285f2eb6cc4da87e51e3b9),
    (0x73bb297199673374e90e71d5a27623528f5e701798666f95a9d7ac19e5081b6e9526c44554ac0201,0x94a742137b95f04e73a9b276381916e5b86841f6f097374de462afc7c99c2120c3779f9e77863bdc,0x9c07e07e8712f50e7c00a1b62ea5c631ae923ea6e7bdebfa2131db356b96500c9b09a64361ba8d35,0x137269fd42494ead64c3663f6773d173d88abed77e44db486b20de86a9e03eb85e88def1b7321),
    (1,0x5b67e0f4d41bd608467de08dd7de7277af792bc7e2ed6e36621744aa04d50f387d523db79f32,0x3554ad24fabd74f17f57fa29aa610ac601fdbfc482bc58454bc0552d1598cfa152364b26bf90,0x58ca6472a261c4ace63b5c1a24fda3e08680638c86461ea94c9fd9245c487ebe1),
    (0,0x639c7138cf7c107230581ed2523871157f38e168fdcc8220aede2c3ce5ed64dd,0x1d97776b2f11f31c95df8d5e2dccef5dcf718612a36924bd93521604334deb29f,0xd4959cd91369b378bc51b98ec3a1c7b5814028588864ff5d690467b9cf23),
    (0,0x87d19df990eb1458b978bf4a3d3b804e324f317aa6ed2f1dfc9214974968,0x83b0d11c64b9c7aaa6738b8331848aea33f5a1afb1a77528bf2a934cd8cc,0x848a671f4a1ab958936e1812fc3aac5595790d67a07fa164c704c5),
    (0,0x3833d8b45d180a5d3f3ca489abc796146ce75f76293e6dd7bbbf6e,0x82dde1831cf40de7889b2004ce8a35b8941cce405951e01bd2153d,0x3a56b88e3c006da357b0915d908ddd39a4a6c6460f),
    (0,0x2756bd0dfc37fe83b03f817d7cf969c799f53130cd,0x1a129e4b1c9fffcdfef4debcef1e3af3db723441f,0x1c38398ad9ad557ef0bc3ef8c47e71f55b),
    (0,0x1a4437807f8bad0b85f7e305890357b2d6,0x76f9c176bd556c1956a50ccb566441c76,0xbc21f6460d59fe983e0185b),
    (0,0xb132daa318e30ae673c7df,0x1551ecd3e2ae4a0bfc4298b,0xf4f4f64b9c418c7)] (by decide +kernel)
  · exact checked 5 0xf24483d8607040c081024833bf9920a040822819dfcd2815061e08281060ec07412330e9f07f4460702062a60e6f27b310ad2b8188507420361018105 [(0xdfeddf2f7eb3b7f4ff1aabc35800236a93de7ad863133eca5791b9809061dd8cbc09194f45b83c01f098aaaaaaaaaaaaa9ce6eab35cd0dd0aaaab,0xd5e974d0b1dfd0d0c8e4b1c527fa4499ba3bc732633b1c39c5b49b1f43d0c820fe4bbf94d5f4c5e5d73e015176bfb54f0923cc68572efd5fee92,0x8430dba19ced58e5b8a2328eb81c5614e1cff2644d5987e3c0d69a145d68cf16336eb9fdfb11ceff936f03d399aa3bb23fa2d7e10fdd49a50ac47,0x32ddabc4d3691b79c0a5f921b25071717adbfdeba4ede2320d13b31c114e3bd98d747bd4fa32687202bc1ac6352895f10222c6e101cc3381273),
    (0,0x2a7d6b303b185896a3f1662cc107ee4dcdd322f327234e934f658be34ab9b93bbfec353779d0ed359f49c4dcdb89abefc4380602286199e24b2,0x1f7b82f8225220186153369e43e195de6160f8cb8fd0810af6592c624c490b1abb33b94840b67b3579cf27f04962a91c2987a21757eaeeab2ed,0x19ae3c069a00bf95da45d90092921153839ae55c0db8d15de65a89106878623f3d50fccf51762f120ad6fc1ae592a21d569abbed321e0f25),
    (0,0x16f6f14fef4a81c24eb6e445e245cc86f7b8bd54f090ec95f15c322f78be95ff3cd64667781f28c21aeb0ca635e314bde3ce3b64b245189a,0x76866d7cffb4343f99b297e1743fb8b09c38cb884316580fb12c7d433543cea1ff612db7bebfd7196064e0b72d6b2430c11035e101c0352,0x39a31a91d5152d800519e3ab6ff4ee1363b0a6e434ae178c307ca48cba7d83a9c0f6cb66bbc3ab77316377dd1123410098068d0a050d7),
    (0x39a31a91d5152d800519e3ab6ff4ee1363b0a6e434ae178c307ca48cba7d83a9c0f6cb66bbc3ab77316377dd11233ef72be0cf1a050d7,0x2adc2c21a8ab5f6fe93a41561ba6cbc9c5bea1abc9f652598a30e955ca4c4f8a801a2b0fe78f8df65843e2c9c69ed84663f3e49b20de6,0x1e3e31c6f5ca89d809268ebc1344c54630cce2968f5af5e21666f0da355a708dc6a325e979937a87046d01463d3415a9dd9774ca4608c,0x5ca77ef7e463e8d903510201e96d90f8d0df373be5750deca24f4147b3bc9a700565387c2b58b65893b479ce78dd19826115dddf),
    (0,0x45da1c7a2fb2ed1e6e3b218d9dd7bdb5e95d62fbc5b80397d5df364140d9ad04734319bb79293341c015171155ccf9dd8ae7f042,0x3b9cdec0b0b85fba9ff57c4171219ab75257fc3565dfabdcb0ad0e605d7b0b9531d72903ebecbc15138cc1b4a09112e19d5b7c5f,0x19958b86ed2639abe3469653d2a6f722d729d8f8a18ddfda2ab9951831d3e690310663f621f1304f03841f54fe97b9e92fd),
    (0,0x12b17f4245d01efe13ad0eb6c5ebd124950574fb5b83cc624e934ff643303d3d8d089c839cb2eaaecab255cbe50fc1ce47b,0x1037480468f6a67989ebb75dee83b1be38da64d37c39d7ae4ca65d89cc049bf65c0ee7c34b37a492a8672437aa349e55627,0x33d5311181e0cd3536cfacf111eee86e34ff5e7f40772ed4eaff7d24bb542868f023a138fa0dba5cba44410ab6d9e1),
    (0x2e3034d7db7f685612e2cec2092ffe0995bacfc4e3db2892c5660e04d18f600d773eb2fb457084627ba2bf3cec4f75,0x1179238d4c4839ed3664f59cc6b1e7ee8b031efac891eb3cae7acfc58664fbfb68eed2cd2374a20ac4ba0202f1bf6c,0xc361f0e3ee8b8ce6a675b2dd40698439c922a13cc1b25b5c8c3537c7674fb9428cab31973f9c6681fc653db196a63,0xba008abd3d983cf5d32264041cc30e0097b7b2efc26d41f7823a24c19476c88287e3fe948a18c7c5e38b2f69),
    (0,0xfcd636a5db73d481373dff6141910b8f405cb5a6caaa52a29e0ad4997e5413fb59c5967bf731a2b8d640180,0x8e0f43ffaaeb0a2d745bb4524aa800fe47704cc59a1d88c9eeeafe59475000b2ea1f93edf4d4ac33785c1a61,0x90c2a6419494b39dc3c847d51cb92978e0ad392500b12b59bdfdb127c4094fcde94cbe2eccb39b193821),
    (0x162bb9bd832f2443a67c95ec3829adeb7c896d44d85e776f9bd8778dcb5580f60d81e9e109239bee4142,0x6b41678dbf28808404fa2d192d32650740d1dfbe55f6d30bc4652acc219abe2c27514707acfd160ee898,0x43fe5cb80b42cf2ec6075cc4cc3cfd2d4b6ff6b48cd38b5faee85f5fe241d19039d4e21f6d7115499e6d,0x3000e0e9f98f7c8e833e6f5d37f31efef6f07d10402cb961b5cd0ba7dff2c6480b344a8cd791aa7601),
    (0xf830d4f965ff873fd4fb98908cc5bba7c6e3481c692e9c2ead5fb244c4ea96881bde2f0ea0ad9e6f2,0x1e519cf2cfc6d4e5e50a6db2e012821b2bbc0b4d84201aaadb4e1c9fc0db0f701e82b94cfe0fbd6adc,0x2a8be933389d994c6e157c36073c35b87fecfbc3f2235153c62e745909a51fe8e904ca8f7f07091a6a,0x17eadd41cf62dd8dfb84063a080f7b1c83237900082e5d14253055eb5b88944d454b9663bd9),
    (0x1fd7488e4e389525284c70f329283d1991931d253107672c24b9587b382a6d70200fd47b59,0x3233643391993651cfb43b77931d377f2f333683d408e1a075ad35c08cfbb11786a0cb729f,0x143a2ef71f0def394439f31cc3f370f13edae6802a6940b0b3ce3b775743b15f9ffa39a2507,0xe3d54c9821d2e0f9d480404cea71d6a04c7756269e02b36395797496eea5c7be3a887),
    (0xb7637a60ec266ab0ce0516fd7d698953a9528bd8460824125e524acf5e9309882eef8,0xc3a5defb40ed3c09ed52613f6507910e2884f7247be6d78c0319d5989da44ae142e2,0xd7759b55bac21f82e354e8d99956c35a95342b0fc52a2ed90185e855f770784037fcc,0xd2ba9a731a5ecf3335ca6b63bce2e1c9ecdf944a39fd635049e73281f4542d47),
    (0,0x7d7fbbc37df116172e11421bc9d9040e280014d550ffc7332eda9707750d0c73,0xba6d96fb41eb7f85f5ca02766e27624a8f5808274f182bad54696f21877231ca,0x34aea69cc697b3cccd729ad8ef38b8727c1c719037715f5d30622d2d36fc0a2b),
    (0,0x18c5b2fa76b032642d3f844af37228df6f67e4e4e7a9dfdbe5e8428d496b2c6e,0x282a5a4a44cc60938df9dc920530587e008745901e29fce1d809701c10800571,0x27eb66d191304e91f18306a2df509002176c90509e110bb),
    (0,0x257e9cd0ac6fadd84be3ca0d32664c44581810f703fa8d3,0xff1b310e49bc9791d3d253c0d2e10c70b98f3424f0b3b4,0x1060933527df4e2ebefaad64e2902479d3d4ea35b94bd5),
    (0,0xe794ec4de4159ba6f3f2a42000f7cba06910b96be46a8,0xe06899fcfe242dc06d4de81075f9b5e28769502b08eee,0x1449b74abd3e4aa3c3a9c747c59dc81df1340dd3),
    (0x1449b74abd3e4aa3c3a9c747c59dc81dee1faa30,0x7561d38c0b7f16e2c736ba73b03e3d34641d55,0x18c4a37e202189c64cef65a7e5d65ac795951b6,0x7c1d34b60a5a36a0243792077e8b57b17),
    (0x7c1d34b60a5a36a02437920771e957b17,0x74da99f9688592e937fc70d1b653e5fe3,0x146b82c34027fdf4a18ad753ee7ccd3af,0xb7cac13ff017c0a38c6c5308e7),
    (0xb7cac13ff017c0a38c693ea544,0x71b3c235508353943f51d7912a,0x981f153124c5f93cdbc4a38d44,0x5fb501260130de890b),
    (0x5fb50126012dca2568,0x2f5f40f6a56e38049d,0x56cd598e1c5e6a2aa6,0x3d1989fd6b5c02f)] (by decide +kernel)
  · exact checked 2 0x1ec30370a0c428341838206040c19c1a8f67280c12281d080f060e0818103 [(0x85a861deedcc4b6508d0160df6a2a2256e95d05d99ee3c92034eb2bd72e65216a18c386f133653ec6cfaaaaaaaaaaaaaaaaaaaaaaaaaaaa7964708,0x22b64828d7007f33d82a8f64bd38e38b63c8aafa8cc1d7e3582853e70de8f74806d24e9bd8404d9c8ff205516b1812e52aacd7840fd720c22d2bf6,0x822cf1234dafaf489090a91aa4147d5260d701e4dca4096d3227e17cf4c370d463da51c31996938cd3f95ee5120653c6075da199ab7734f772375c,0x34610310fa3693a77a61da3822028baffe7a589c0cf6c590ad7d3b9a058bef27fedfd0da59daafe195311365ecc8732f378641ba54dc49),
    (0x243bdc215e8303054835d74aada8ee094dee07e5692da053ff65eb85d4494bce1ebec59e6fa3564550263d891b582325b36489b7539e12,0x1fbfb1d761c2ea412bc228ec20dd1bc9b018bb141f668bd3839b7e7e8ebc00be58e34b8e8f77bb94d865ad7b54262ee457a56b20c81a65,0x2fd33488ff874a519833315381776be06d6b08a3b110bf5349f72093e3bc0ee10f54f3618c75b25fd8662a31cfb6d96a78ab7ba7bf8c14,0x53ce6b4e5d241f725d695d269cd0df7ffd908dc67b246f4de261f8f047c19f1af4f30937166a34386128e895e1cef03d34311acd37cdd),
    (0x39240bc6504eda3db5f089d05a335362b980ea0b21cd7a6906afc349c5e632fbbec43e0afb8558ebb71e74285d14527d6a745f741cec2,0x4ee73eabc7124e4c39d35faf105e0cc0df1d894ded952f8e355f6ea140687968d22538cc7fa799fa691d2f4873c3750a0ba4f30bd0237,0x4b274e4fd1cdb66ede5194edc23ccbd7842a9c1f96b39bb1efe76722c37f90d25a46a4fc9f677d6bbc39b5511390062e5180cb2596aee,0x53ce6b4e5d241f725d695d269cd0df7ffd908dc67b246f4de261f918c47fa45d6e6712e67786ca8ff33ccb4a0fba166c36d1fe99b1e3),
    (0x53ce6b4e5d241f725d695d269cd0df7ffd908dc67b246f4de261f918c47fa45d6e6712e67786ca8ff33ccb4a0fba166c36d1f5a0d1e3,0x4c0de6bc07690afdceee516fb0aa50f000d0595ab11682c8c78148eaa471a9778757d6c675d55ff04cb29813ea1322ad11753a152d2d,0x4e62a77b3530289a67f07aed801206c86319a2085ca3449ff34c5fe52351fc8890cc429c331e73e08193e6b01477de58deb0ae15fb5a,0x25255f62ec5b1910727b5fbd7423c6cf058b7cc593f2b72f3654bce598ce48c8e995d9c5cef6a2703500ea4159050efee04cda29),
    (0x32875cf6529c5ae0be7fd32270bb23b4fb3e647f80ab8fa8978355e95a1363b92e24d038b2ed72ba1af515b1cbb90330dd5b1cc,0xb65466e0a05764cf9db7e6e6758a7977f22e87de0dbc068606724a5ba67ee803c89dc73a207e0bf1462f77f482ed1f9f373dab1,0x20c41b7198e834f68bcfe922d1db2036e59d039734fae41c096900c5d90af063db7580db4bbb3541a47f9d09e3f9eae74d61a5eb,0x74141bf6f8aa39540fc3738add9f80d7b0105dd0e19d2a07cabf7e440ec62bbc47698a88eb062f9fa195e95d17414f54daef),
    (0,0x4749ce11848ba6469b20dad914dc3227c348bf025ce5de5af876123c6892dc1e8cbe5abf33f259668b26853fb2aa8d709a0a,0x3142cd70c93ed0e28d6db8021b9a89fb7eb2e8906ff379e58d03974eb4872eb55e849ee16f1e802f12b2826d125d342ab573,0x35d9a1a4986b48fea2a33b10feadc75e27246442f572e93de9b5f09832bfb6f69269773f625439ef2bb89d0f7),
    (0,0x2c8e859a10097aa1aee0f0dcf535fe71ae9e1aad30d30daaaa95404dcbf715777c4932eaa79baf8a08b5ef1f8,0x875ff50089ce785b789e39d5277072f1a2c445679bd87782331858cbd71b345e7f9be5003e44a9167c81e6b9,0x4703d6239ea5fe62e4771ca5b04661b08682a411d1901fa518673169211a1f452a4fb8a912aa22dd),
    (0,0x32509ece7c8b60d519149fca1bf90867c70fb234078c984d5fcd0fa975e338c906570b12e48a118f,0xb765dae1eb27c4d8f33769f75b0117615b106144ea9982fbf2173b87d1df4b4fc834c6588cd6814,0x177b42ec1c673a3791990f99f0856512c4a910b10f359e064be13cb05bceba6ca2121885),
    (0x695880c444b26d82da5db77e4f58f9d5d97b2d47309b2a225197e34594a5713f1bdf421,0xcbf96cd880040f2989e6bede941b48d57e6f45f2098dc358df9d6cd0b5cd1c5fb80d09c,0x5cdf30eaef22c3ca7db065f5c89ab74a52546c1c637b722a36d1a3bfcd6a449ce099e44,0x6baa101816ec25b352e57c74c37ea9dee2de4e6223fb26e16ab9f899),
    (0,0x32efe83369b309e56b61c17cd476d657649fb8b894ce24199ed7c2df,0x5031d23ed256ae4603862a055d60ec45f9f4bcf8b96fea5e2d1b1b75,0x859800bcb7db93fc5e7c38b6bae6689aa8a72f0042bd4b1bf0a31),
    (0,0x70e85a778ffa278076bf3f2f661b7e4b1c6be5caf3ca35a1ab8aa,0x2f6ee15ce9bb90d2e112b7d0b959e67974cb47c38708dc8c921bf,0x12c4493980e16b84d2925da8f0ea25d49c66a768859f),
    (0x12c4493980e16b84d2925da8f0ea053dda0ac868859f,0x93415f5b86e1603200425cf671b01aec94168eedd88,0x12b6dcd0315253df4fdf80677e586627bfaedff1e9c4,0xbffa769d963a6c7822fd9ade116affe712dd),
    (0x31463a3,0x25fd4e7d9f9514c54a839b53d04863db068f,0x3e5169fc18a7c83f98c4baff92e0ca1cf752,0x30076f04c76f388969a480f53dc53b4f),
    (0,0x100ab1f9f9dc14c835aa5fd1aa6e121b,0xf8c2fd9a99beba821f52859a4824867,0x1efa56f353d971ed97685fe445),
    (0,0x38c170cb388d61a0e2a949bb9,0x7df32c957bbcdcaa05dd9a176,0x1a3e31a394bec5f5ed7),
    (0,0x7fc11af0d405fc586c,0xd7ff6b57ec1d663b7f,0x2dd668031f)] (by decide +kernel)
  · exact checked 3 0xc198c06c870650c0e08381070600678d02a4e728706387068306044412418c0f9107040c08104c03a42ec98330a0e0818103 [(0x1b640a4d71bdb03a5d9945a6aea46ac8058f61a1c234055cb16cf8f9ced3a6c7365997b5d55768810c52935b3fa5044a3bb3fe181354236e9869dbf,0x4afe34706cdac05874717df13f84ea7608c36ed764388f1ca1319b8db6bb24ad38b6cacc406bfb15b060b2e9a51dbee5976012bcd3e3b3e6a415c59,0x551c65c7969764a8fecf682be3d7a41f20c297a884d3359f2c659332089455ea7c2509d32d981df3ef976f85faa972de3611310746ce0732326291d,0x75a35dfe8351d83d172a772b3b9a2b5175cf49e777b9f5144daad431bc5a86bb497ee58a5055aabacb6895b7ca8dd809af274991d52e8413d),
    (0x559fb9a7c141cba1dbdd4c1086b106c2b0c5dbab0e7a5f23b0de3ecd0936db675ba1a92bc9a15d30ebe9b59fc47dd905761e2c97a7fce8e7e,0x4f873635b41491b3dfae94552d9dd9c000967524bb140c92dee71156e7b5dcde3426fa02c146015a8db6f022a2db88735e863d6caa8830f22,0x3d778abee76ae21ca140093c675b213e10a097b9f24b5521b430c857c91887e072bedf747122ebec9d37827de853ae8cd3333c46679951b88,0x433ffb0b3735f97fffe71048ba5921712af6fbc8906fe2680aa0866d121ca728d00f3783d6d27dfa84f7c08e8a9487a59e2d43e9d),
    (0xca200000,0x4eed069f12f5b305d3d1be421b906e7e01f95a573e565b1da4726c4ba6386e71271db0e36e37605770ab853debaf8faf9a3f39fa,0x13f444d755154440f84bb22bbd9cd771607713ead91ee3572ee04644b96244ed30c018bfaf29573f654a0f7d252ec8a09b2bd27d,0x12358e9e15593512e07fa8e3585c0a3b145fa38d2ef1037b800104510e76bbfbf405f1a61d3157eb3483c61d0f6b8d),
    (0x31463a3,0xe52a4e64e1c83cec9ab7ace12bdd6468cb5ccabb3b137d8fe751fbcc1095a478aa988be2f29248e5e1465f1e518b3,0xaacc9f958c5c4342e5e3dfd2b43ab4dff4ce478f11cf2a920067bd3e50d62442188bcddd34dedd28ad1762f5618a0,0x63fad2a94b59acac475ee75d2d367073bd6b24a87878de19270fbf4a6382fa365a20f1a8cfba97295f719fa807),
    (0,0x4b0d24d4e4cfe57c00b05136f98bfa039a4671b5bcf10f4cf8cf10c2cff54295f983279a8b5384b56b2d488fb3,0x533def788491feefd87b38575fba5f76d9e442698e81163e6fd3a4e9ca9cb11063eacd724af75f9fe24bc407fb,0x12dc18d9cb4e3920391bd04fb858c56773c6777310df571f09ae6bf2db70324f2681e12d24ea94eaeb9605),
    (0xd6e0974ae1d39a91ecd1e199c0d16ff079fe5aa0d6dc0b7d8707f38c42226d27611be6d70dc566f0d1b56,0xf98173910bb6a7260717578755e01d8eff092f3e50b37a03f3f2f4b454eed9060250ad95135c21de45ae9,0xa85000634e07671a500648582e7f41dc0ed942bae34cd3d8533263c32143449952148ac4de921517aa326,0x1e2cf48fabb05b66c1c61a1926f46f0bec70bf1e815e72387fb12e2eabd831fd765c4c7dcff805537f78d),
    (0xbc594ec1361be8867a5c8b890531d454f6d485e56e79efd88ef297bcf4588eb50a54ae999eddda0b8844,0x2ac0e3fba1c2940845a96eeea1e828f89e16535c3ae113e6e0a9cf79c92680950a08a7578ccb67185c77,0x1908f8c56d69b3c5b962b9b3038db8c11a6f3ec76d1db13afd62db21a794b1b15b981842164a47d3f1834,0x9542390a4c029b912bf703bc0f458c488da670a3272d0c4ae7c006419dd9167720b6a3809eab65),
    (0x54c02b8fa49435244cd394aab2f612a9a3aa41a7441f277faeac666d956b86142fa7b5c31cdf97,0x8c670df563a674806938666ced6ac49ce1720d9e8772074509b834cfd4472d95e76bd24a5cad65,0x69c6b31ed10644c665700a9b36acf9c45a480d502f397cda10d64e5866f91e1e71abe4367d51d8,0xfff873534bdd4cb27dce45eed8eb4df28deee090d1c618c28dbc7c59ab633c570b4b9ba01),
    (0x703bd822c887402b1f729eaa89d3d0317c1c0a7a9eb56448d64e6a5bf55591faa0c5be6df,0xbcd4c3dce94050a50f948c95dc78c650c7d7e7330714ce181c98a22a395f6507b9e91ae0,0xc6856920a6a0ec948c95c4017d761635e512867ea5d68af58ea5d195ee1121af65b4920b6,0x15a906b956adde248b5c73e6ccd8d5303e1fae0e588fa54bee7245daafa8d9a9c1),
    (0,0x10ced03bf63de5216be4b000489ace2c01d0076c41dd3905231c447693af0e2390,0x35e7a990ef0d37728b6cf82a7b1d971b04785ce037efd162e2373d72e95cc2e09,0x25c320c17ec4985b1ae11c5737282fd795e79c5da19f13191c7b85),
    (0,0x24de66b18147d60af685c6f0fda7f91c5b5ff7e3ad1ef2e3130d52,0x63458f462dd364cfa2e7cb512c8dc271f8e76ff2dc9beba4ab3c7,0x385109021487d52215c7bfe1d17f88aca4c809b2ef8f6bd6d),
    (0,0x2dc9b87241d0d91dd4043361ac0450ae1548fb173da7041f1,0x5c0f4d9cf6e6cd63581cc93406e41c33bc52b05ff416336,0x12c5adab5c2d470b5c97eaa09c31be7d13739cb48414613fb),
    (0,0x117112d6dde31ba853a54c52d90462d0db6912b5264a94cd5,0x11526e7c7c578bc58e0ba87e92f0b52db82d4fef072373429,0x53044bf28eb8256e4220702ba23cf3dbe2655d74ed),
    (0,0x167839e4c506e791a8a4734bfbee7abb4decdd3e27,0x199cf3d05965830d193c3576d968c3ca17e2f4a4bd,0x6a1626bda3420fc7e87bb7175ab8c9df09137),
    (0,0x515ec7e0f38303937531d65415ad091be9d6e,0x44636ebf09c49d25b8afe3a3b404d80aebe43,0x4362b21aa9f5d30ba37dbd4fc467c1),
    (0,0x190193bf4228dcf2ea8eb630e7fb8b,0x27024e610516a240a86a95da145498,0x36a0e73713ebed2289ca349d),
    (0,0x28219a843219ebbe175cc02d,0x32472097ed9e58aa9247efb3,0x15acfbf1a5c03d56fdb51),
    (0,0x474f2d8feb6d5d810acc,0x1379cd2682e541ae0eb5e,0x1ce874b7fb9937)] (by decide +kernel)
  · exact checked 4 0x69d71c16081810303b06f11f240cc283a101c103020615c0c41f75dce83622302810211306f1e027479d540d060e0838117 [(0x5d284630069eff923f0d5012d00d39d571982bd2a7c20afd2fbc602a5d10537cb8bb186895c539d39426029b1f90cdb83ae8c4c35228b9c33472378,0xc86bd6ffa4a340b667b98e2e2bcf3eb0b2f7e3f7d68c7a7777952e2bc9585dfb8cab42d6d1d0060fd7bea5b78ee5b6b2e41a51703ab07320bbd5a5,0x11ec506e25fee6f755b1239e811042ba524c6ce257a6a25c19efcd49017dc4094396d5a5e811cc7196d30466def98b6fd27e90ff28fe5982607baa59,0x106a2b923bb474187f7d06045a25d3bcfa0bac23f8d79b03f5bc3513deabce57f9e680a97954cd198a882c16770b543596a42047228eeccad3),
    (0x106a2b923bb474187f7d06045a25d3bcfa0bac23f8d79b03f5bc3513deabce57f9e680a97954cd198a882c16770b543596a420472285f3ead3,0x2c0a2ba189daac485121bbe9501023dd32d83228457a36e6d57ffc96cb3d6be49d88f2c642cc5a5a4e138c99a8c7c5ba103851f0acb5dd27e,0xa0fb05661b99c8fd2864c4d3d12f125753733ae1abbee80797e767dbea3884b9134759755719b4a410ff6ddb6bc14f9c75dd1be6e97fc5b61,0x8f51c58cd910fcf28b75deff52aacb4e2c30b54e8a7504b48c633796a2564d92a3944dbfb67fbb27b3f020e4ecbc64ddf2430d2d38f30b),
    (0,0x71ef997d091c5dd72ff1d366009fd552e291015cba74ef45dd848a60bebd34f3fac090b8fefc5737e2b36ddba63626aea63a387135bf10,0x4276a1b76390962cd060d2fc778e3303cc4354bd52458495c4675001c9e90302c5e767892da5d2fe4939fd73362c7e98f792d18db2f858,0x409badd8120b270bf110b20705ea76c667aec1a43370f3bab33672bccf1f0d971025973b45432d4d7709c073b8ceb675bc73e3),
    (0x1ccef1eebcca3190643f5755a7b72bceb80cd6944e06b12d253783fcae7b596fafc3a51d345745e9abd8a935dd9bcca2c3c0b0,0x2f195455c16908ae41dafa111b309a5852c42a4b16dfbea06ec9f58636fd9bcec39e8396bda0004d3e65256c95cc0522ad2883,0x154ab935552ce328f8a75a646cdb4803f726e9bcf6515ea56492d6439649a24ab112b6e1fb477312cde3300c6d340945fc8161,0x204dd6ec09059385f888590382f53b6333d760d219b879dd5996f6260755100f9b88b4740d60aee363d2994c7c854aec65e455),
    (0,0x1718df900237dbae863000f4f3d22351288a8382931bcd423ae99b0f75b0a67f20df293b410a2e71b8240e45c41380720a19c7,0x1735e04af80904cd6cb4caae098932212acb7b56c2c17d22e2ffd7c8985214294bbdd8a3d2cb387ecaa07ba70d97d97d7ac37e,0x3466d24ed1cf8c5beed7d06c31f0724796a89172b85b41d017ea5e5026d99e20a772c8177ff08146f75b3497f0dde5cb9d),
    (0x2096c25bdf000000,0xeed9a15d974834225e58aff5bee1a1dbf217d4650046c33be2f6a0c9ed980fb8446b39fabda94b50495f898adfe65f64e,0x1e9594ce6c93b502ad795b7bda11b4504d068e13bee79d2e6e4c6bf29bf4220f255613be24e757c1ee6b77ae7715182d25,0x101a32f04767be9c37ce535e5d5761a695c9473c29a2f09a7698def2a05b8a8ec094d376472afb33dbdcd1715210cd),
    (0x21040728ecc7edb6e3ba0fd060d23802a98cbfd710c8176fb63cab580a02550fed54f0dfe1aa94fcc69351459a474,0x47ea5a2cbe593b18cc59d792d44dc30e1df66f203db6b9064972cbedd5ad2b3af4ae4f6f39c15a09c89cb2da2a25f,0x1db65d33ae30e05eebe26678cffcf7412ac833b658db0d7dd1cdc95f91d171e9245b4fb34a65b99ef8b3d9ff53bf7,0x8564f61312ba69d3036888e505d64f1b5658728f47413969b17ee6a68129c5fee8f1a4edd2e93faae0e4f671a1),
    (0x5116d2b4dd551728674ba757d9c25544e05c0461a558b9a73ce934bfbc60d34a93a9b51a3bbaef2e2076608e45,0x4dd7927315b3ca3a26833821d1a9d5c89fd30c3c0ede6c101ac02359a946a2c661b081ba3b539cad707a50b24a,0x20ca84ad5b1dc48d0871a8fcaa11d5588f72bbc021d7da5791cad90f8d889ed3b9983fa93205cbb5f55d5cca2c,0x10c87a1151c417aabed929250a78aa8296030ca4635f109407d55027a1265bb1c5e02ccc0a5d1712f5),
    (0,0xe70742ddddb14093e0d0e13b189fb14b9ad1880180a266eb7b4d9645654cafedd2f18bd68ccb88de6,0x89e19e6217455f4fd4acb7896118bbd08ddc9a4e42c65bec71ea664f9491ca0e2a97e8bd241a491ec,0xbdf43c4e34a5a9ef4208117e7ed1eeb760f88eea7dc07bc41662f14580f136b691b523f9ab),
    (0,0x4a4ad996d0286b12efb3c897bf50cc6b2c74bf4bfd15e8a9adfbc7aaffaac6aa5e6be0abca,0xa5bdff8667bf940645c27f73cee436cb62d35deb19346810532f92c0610ef537e6a795f052,0x9eb04d11a67153486784aa830c342e496662cfcd6630c72abfbe0c30d0e633),
    (0,0x1c97d837a979079faae991411e18ef3225697d38f8b596542b31ac050db454,0x9ada932216e69d20d1ef7696597efd4a2f9b4cfa3802497daf7ba637feefc8,0x30fd794189c0b4ff118544a3f6aa9311c7d25995e1be5c91a7483fa35d),
    (1,0x10a92a9879458323fff0cb14d322463a542d13d5e0b134fae43f3adbd3,0x274f3278c42f762081404cc2fbaea418f63dea7801309ad9635daafa05,0x986e537daf62423db7dc7b98a9b8415a76951666291809),
    (0,0x3d5d74808538683764e334281ae27fff5cedd1f540adb3,0x1037eb93ce9d65e34efafe00c5c2f43b540a1fe1d43c7a,0x28b77461a73355d1c1bd2a0d6a824cfb6165),
    (0,0x125518c878fdbaa9f2f6418dce6380a29d91,0x1fa157b51ad44b00ce75aa5b06275b2158a8,0x15e78c07ec6a8f617677e859d),
    (0,0xc5c173a5b952e2e3f21ad1ee,0x3bc4631a0497d024aaa8c7c1,0x109f72966543ba473ff1f),
    (0,0xfae4dc890a18f4ee73c8,0xb7e6b6ba6ba98820b09c,0x1616112699199)] (by decide +kernel)
  · exact checked 3 0x3882301db45056102c10702220c20d949acf69460d061e084810d0d206f15da3605f15c0d060e0818103 [(0x17eb106cd349885713333a0fd6ce4c12e86d984029e6efb7fe39b219d6dac96eeb413532c9bb32cf0d584aaaaaaaaaaaaaaaaaaaaaaaaaaa9e08aaaa7,0xda189d6b0c913448d2dc379f01bc70ae7e07c6791368463496bcd9864b3ff87440bfe6b75d940c6ddafa5c24d8797763d3ba39fc0d1d9c05d8fa16ff,0x830272bae65724b6980af3aeaf60d6e8a2ff64e24e17b1b7ffd50c689b9758b9e10be4bfd6ad90f4343f3d5cefdc706ecdef18d64a9a89c1f2912d64,0x56aefc01c2b46e2764aa417dcbcd0b975670d881609c2629cf15d7b845fc5bc6afa594a0cfe58e00cdb5c465c5cc90c542d0bfe7019c91),
    (0x56aefc01c2b46e2764aa417dcbcd0b975670d881609c2629cf15d7b845fc5bc6afa594a0cfe58e00cdb5c465c5cc90c542d0bfde08bc91,0x4518672fa610f8cdc734033f83c6278c3504cf24155be8a175a70ccd226a4efe35d4a6bca0cd58222627b16cb288e6f03994bc27d45abe,0x3ea58bfcccbaf240a7d0ba59bd1f001495eb5406e5e94e74b47b523fa940ff7ea440978fb06014d291c50689c57eb1e54839c451535eff,0x540e87c3a5882cc159db664b704ab5e815c2c26df11389daf75affbe6ffe8d392d90efc713fdb2135f3a662eb7d1f96f5411912dbea3),
    (0x75a37b9358a0392bb320c85115fdb88534d80d1aabe70b6e5d5ffa5c0cb67c79e6d26b90178c84bca60a94cf0633890f84bf481bbc4,0x4fba3c7e0dfb6aa5ad0c788a7004fe81884a71f5c93825a89957a7876a7ac032028877db3a6e9007f08c6d61c98fce0bb30f6b868eb8,0x1ee2238303a67437745469c71706fc6fa1ad5975e95552a9a6bd5a081f1490f54568a20b957187c67d7b723fd19fc907ac821b2e5d25,0x81a13411f60670336ed0cf1ae4b0e72e656a09ea51da46b7774b8ef9b72cfff527f08851896725ba00378a6c45f3733cf15f8c8e4f),
    (0x81a13411f60670336ed0cf1ae4b0e72e656a09ea51da46b7774b8ef9b72cfff527f08851896725ba00378a6c45d2dc7a95808c8e4f,0x19e198c9300239f5ccfb91949aaa3ec1a369bf7caa9c4b8a5f34f732121eaed6d9cdfc4aa7e4969f60e16a21253e70168c25f9eb6f,0x8c012af740e930916643d251e8f3d5f195fcda43ae87d65b0a140d4dbe7daa2b069e096294450a46bcbc24be78a5e9da2bcd630f0,0x2344116e2b88f5fd200d474e5258ef2ea0e513d630edd9050610b90f81c94e1650b9bf11c3139beb57916ec5752cce509ad29e31),
    (0xb33dbfe8a28bd67dd0be3d7b8494173d654f9abc0f9122778832528f655af1ccca6f5038f6db6aaa771b999d4ed24546f4b7eed,0xfbd87c1e9adcdb21bf0303bab18fea6353fc79878a4385889e978d32f7ffcf51f976aab24affba02cfa8e3c6012866c6fed70e,0x230d1ff19acde96bce2c38e2870816369695aab64a7b740c6071d463a9df38ca210a3825f583a9b56caf9a32814da986071aec0b,0x6a8cefe685220fb48ceffb532016728a750febede6ca4f1da70ed1f3f8a26583ecd0fa5855337d601c626ba2b9e642125),
    (0xb28da972ef516c6b71c7880ecc84f22cf45b2ad8d6e141308f02650a3c80c49cb8003620b7a54f41fb2d306194309562,0x88ce4019324ff438eb5589a3877faf0f6f85ecec347967f373b8e4dac767c4c0d03a440e1e4116f206c4d8a55122f4dc,0x26003a98f2c76d8f878ffc242f9404ffe376b29bb3896b3006e462286866dab0630d77e32b8e786dd3702ad8a2a9bd589,0x249794c111f015c33a91f8706a02f7c182998d57595086408be750436f841120f4b2944b48631d448f9c3abb0029),
    (0x1f8f969132f6d120258ce7807ed2bd800a2f47778d8b5ff952923aa569509917d6198d992ad44650b69b37f03c58,0x23a5bb6f06e4d804dcf16827a158b36e708da3d6d2091c0d92eeadaf44de263d9d4d96ff19fb738108afb3b3115,0xb0f37826d8ec04afade246e60aa9d3a6afe94a5f6c3c9370a843b998dbb25c957504225671ab38a5adab1c88258,0x2687a74af71db4334f2d60ad1ef15b37f2f171f26a6aa39c5f561a5f8e1d3f36a290bd49713d49748ef7dfef5),
    (0x2096c25bdf000000,0x1fdf81d5083a690b685d3069b47761fc126d6cb59a3c8344d930431612ade5185d23225cb069bdef7d009bd16,0xd0eb33964c8752f2f9bbd5e2150a9a6e5d3548c4f6d2864b53494af5f65c71ce884921eabd81f662c11bd149,0x2d1cdfb58729061d47446e69f6133af46fa7a441ca4f4e8bb79ca8c0706563902cbe6f96d8372aad6d5f),
    (0,0xa5ef1522eb59cb5d7b652dec15b753c5bdf482d05e1a16cb0ee7d9217ebd04ef85b49b15d2ae590f25d,0x143947af006480a133d1d95fb1a31ba1a0e6b037af4f787fd455c272a615160f46f568dc65e02f22451e,0x7d1b35719ae0590f286ebcaf4bf3774b90cefece603b06729231e1a2255530dc5f2bb9bb8fbc2646f),
    (0x7d1b35719ae0590f286ebcaf4bf3774b90cefece603b06729231e1a2255530dc5f2bb9bb8f8ae00cc,0x4105b813dbcabb7b4e308e5fc64b2dc302f487991eea9bd936279fcf30a85159a3ae4e64118512174,0x3fbd4f03f388b350bd50d3921383005bf0113955c5df1665ed87f378aaf3768ac888bb92856f353d1,0x9b99485077c9e71c8df44b74c789eb727896ae1ff2475db6dbef89ebfad8d37f301377a9f1d),
    (0x291caf66589ec3e10e8a7a2d69c82cdf57d81c2fe49f0d1bdb61b47b3ed80220c01c1df4bb,0x380e2dad91698298e121ded3c8a3a3b49876ac0b361ebd5262fcf761c7f43e01be8aafec7ef,0x95dbd20605268e934f20ba2f3a08268a56074b6749f8e80c16f4f8a800da88072fb20b50aa7,0x400bee4dde1d5a360e1429281787bad9b60b568ebc5527114193e08cadf4364445c309),
    (1,0x6728f82a538bc00a1e677951c52ea40847a1f7b2d8c766c262a8f96fb9c64cf0fd55c,0x2c72e4f3e64b8fe1373e24ffc1ee453d958a7a0693eca44a86f3332f1ddc0a41458b60,0x104b450cedef535677447973260d7e3f65715b56f53b4d539a9b1a618574cf9),
    (0x5b0f537c699e4617da58b4f5d18acfa023a7f1168fc9f48230017c7f986e5e,0xeb34613d25fa686bb4708d85e3cb852621e9427d9265877e5f96b4fb216457,0x2adc1e3f0dfa4d68fa14f4e2fbec2ca91b8019e0bb99089baba6058fa4fdeb,0x559a5abac0fd7ca052a73a887573f3b44736d12c41475d2f5484f4d),
    (0,0x202ce7cf5383dea659939b2abfa49090e6b4c7de7a4db88e045cd87,0x35f13976605f5fff56163df4eba0d015891eb687f3c94dac47e194f,0xe7d03b4d6702eaa3ac692771e35685f2401a20d0fc87),
    (0xe7d03b4d6702eaa3ac692771e356655b7dbe41d0fc87,0xadc9b7f7caed376f5d4e0eda1d793bbb0af75e516d24,0xcbfddf765789d595a1761562eb7835d48694b1301671,0xef1c4841e9f6c272cd4d13495421f6ea096e149fd),
    (0,0x8e9e90dfe881692289d504d1dd8d41aa9d619d903,0xd28ed59c181e3845a51d1b85eebeff5d529e26fdb,0x222c8f7d3f0781ec307c5d9d2e5b0662cc2d),
    (0,0x50fc00d066704d30b531a061e73e5af3df4,0x19ed84f3742aeeecac06a620f0a084f2e969,0x29367f3ebd2314c2eebd8a2c20c2e11f),
    (0,0x34d04e9999717a51787422a63814d61,0xe9a3b9bc58e5f7a5ee1c7ca3a951557,0x371fddc5d51a5482c7b8952d),
    (0,0x72d60f368b131ce6917d6d2,0x2cdb81633573ab1bae52a3c1,0x5848f9254b23f)] (by decide +kernel)
  · exact checked 2 0x3a8606f0c0cc2836101810b05a07f8d5ca035860690c0f06260838105 [(0x12359ff81fd64ccca69449a2ac65525d521defc35474197d25d89e6123b57cab9c56eec1aba6de9de73f3d646f6cc550358db1cc2b47e1226def6f16e7,0xffb4d7bc16b4c02fe55515d4c231002b4fffd0da8863a82c1f5f2f32674b6c93a7c11c31efa585a3c4304ec60501622886d898d2d3a01f6cfffb3ce55,0x119efb82fb9117f4c83a04e69015155077dc0b693a18f00a737f00b00247c5a8dc3cb69fbdbb91f4cba2482f6130a45b570f9a93afb1ee9c6bb62ba025,0xa66a3740c7019b7dca9b16ee92bb723b19be6d9575d25ac8f8398854d325c5ea96b25f3b2e67eef7c17e0c8dfecca89ddb1f7868edb1ee73d41),
    (1,0x93a20b2e381910c7b58892fbfd201b3e9178d9afa2331246607d6d5f263728800a6fa868a3dcc5ffd3bbd3d909150ebc07f9b2de794fc16ba6e,0x3c967a553ef801a7a9bceead1bacbf032d488c4c89dc5069c7e582e1ab59818e292c989aa6354c01b4f2c0ea86c6cd92b70e41bd50fb2a9ba1d,0x1dd8e2d495f89179c91052de399b0a0cf89c3932680a9088dba2cedd80a46973ba23c29de4da83ca663576688a350b34ca17d7c9),
    (0,0x1a61f2ed4867ae18cce12857fa172c57af0c2492fa49fbcdb7292b0ca07f60c66fd8e3a1c1a0e8a86db407f003419f2b15f64933,0x52e9fcbf356a575d1f786f98d2d63503da6f00be7debc2cb90b79006345bd960fca0715c2624386fc0a7d06822374f8080470b2,0x3cc469610807996cfca5ac1eefbd199ca9e7896a198bc2fd2aefb425eb07616828cd4451ac596d1c816d18023eb2e393),
    (0x95a722b76045b078efe4440619de4c5e70621fa67c98929b392b467844634e938f56b2fd067765ecdf254e8d0d2aa47,0x38e03a5d146947fffad20382658dad189fe96a74a8266f7105dd68e27db631b8aadbaed1e4fcf042d35651f8b9ee8793,0x35b7e57f0ae7e76d1a454e6590ccfa469f447f994be880c6e5473316de53f7aa5029f4c01a4cdb479d29de01df883190,0x36517fc15b0bf386a01d7dedf6ad9e96f782146c44832659dedec84a3ed42260689294dabfc63004620e89),
    (1,0xb5a28db6240f00cd62b03178696fb18bc30e5ffd7b4c4240e76e5747e14b085061f9893f36dac5dd3d3ed,0xfeb74de7609aaf9cd7e47338206fdd8469b4c04f1899269922d06136595f82bab42c8dc3a6b893099430b,0x360492ddf4d6f824e01a1ac13cde602926e79d3672a74ece73c9704de11ec87f5976d3c0a3fab499),
    (0x360492ddf4d6f824e01a1ac13cde602926e79d3672a74ece73c9704de11ec87f5976d3bfd9dab499,0x2d29092562b773c21ad0f26e09d9b82f11bd77f3e12853c806f10696be9a6ee44309b30e2f4db60d,0x1b20d1f7fe5126d782221bea8da2d58abe53bbf2a710e15669f5ab9b09c42cce1ff74cd05ba0d80c,0x3518f4229b45f1c40a2cf349a60d842e98247b52b29af3cb0679b569509160abbe81b12805bc1),
    (0x15ac11d317fe62ef9094e51db385c86345693b5745555b2b74e44f698fcd945eaa8a5474ae8e0,0xc3a484a9f29051268dc6e6b70a21c65d5fbd0cf034ec1ea6c06a1068bc87963af91524d54192,0x9189fc82cfe98111766771e99319a440913ab77f4531ab5a2ed5ea4a16867d4ecd2eee2a0f1b,0x7fd3af29038ca2f2c0558577eb83599c4346feb268bb1c8309c36688ba18c1dd19),
    (0,0x70bb36c2c0ed6ef17731f6d35003b8bab6743654b2f05aeb5090ab6cc9c63341eb,0x1e779b6e59b0fe0fa367b72c4d48540a42152ef15520000d162ad4b125fa1ae2d,0x1ae932597a02a90aaf3a6cf0d34412dd82cba4175e6d3ca1b1a13472af6d727b),
    (0,0xd5b6128bbba6782af51c8762e1b166e857cdb3fa35dcb5e3471715882df2d92,0xf309ac114ff9db0149fab0fcf5f283652ff384f57add15ed38b109af4eda53f,0xeed3828f95f43c6e358f0d91d3643cceebdb122bd1ab50e22c60e3),
    (0xeed3828f95f43c6e358f0d91d3643cceebdb122bd1ab50180c60e3,0xde18a047568a4b55e836a3527ad87014c43f98078de69308543bf6,0xe607c1b6dbc7ad63b7dd55685e665005f1fc515ad0282547bdf20a,0x21afc04904459f931a2d2dc54dc7b78eaea8b2bc839bcd967),
    (0x21afc04904459f931a2d2dc54dc7b78eaea8b2bc76f9cd967,0x1d741a010a47b79cb3a16556be6a061e0183945f311a95c91,0x1b935951746e97475304551efb39c7fac43856016f65afdf5,0x3cd53965996ea2d00d1d03974448987e8c6e5d),
    (1,0x3b1101e287ba1643e4b9db21e5587358376f21,0x2596b7b96405d6f967ce79f9c589f335b00f9e,0x6899bfc1a21ecb121d76fbd6767001),
    (0x658f5b4288261bf6c16b40f745de29,0x2afaa9fa30941a5eb964f7485f4704,0x4a92e1a2688ca17ebd2b98db97efc9,0x47eb81227c4a6cf625),
    (1,0x1073379dea8fdf10fe,0x1df5684a79d994f214,0x792b9458f99)] (by decide +kernel)
  · exact checked 3 0x74a241e0c6810603706e0c1241c08183c03706092a0d6de381b3100f060e0858105 [(0x8a9b26346230933d26ddedb0897ddcdac8a5966a068d94c39efcf4bffece87b59c22d9be1c59349eb9a9bbc1cb304983d84679d6c4247d749fc9f8af49,0xb6eca1c50fee44a55a08b4ad916f5f49943f998ce5d9c2145f07d8690b7fb78ca54ccd90fbd37332f1c8e4032efa5e5fb6cecec63640fe10f528923013,0xc47962eb70be66265625d78b15f65fafa6a6534df74e7a85b79e85bf5b1e7767e090d29a4110283a9e984d741b34b2e9da57e6b406890d71d87eedbc3f,0x155b057afd01dc1a87f8fafddbdf0a1ad94fe35c51e33f38539e13a5632e0f07c471ff1d33e8dc609fac25560f9907033b6bc1efaeb24095e84098dac7),
    (0x130cf2de98cd757da48015d13567af589fc064351dcd29425b627938c47051a40f301cde712f3f37335482190efbabaab7d893604aad1ee8f28a225ac4,0x262ccc48abbc2a716bb9ee46be85f396134d207ecd70379ce5dbfaf9d70ed2e07ccfb71b460dbe53cd4564f436fc8c10843993b1804259c8fde35edd0,0x78e7951746a561d0967ad207b82c04895ee4de562b9b4779def09a15914f1320f9ee9ae07044bd2a8864715a10f5133c727b58da8e661fffc894a70cc,0x3d9f37664fe9f4374686a951eb9c33e1a06a7108f2c7fe7882e8afb7897dad4412560e3d637ab9a0322b92d3919110f828dcc9b059bc7478425a5d),
    (0x3b7110bef23f7b814362bf48883a87db9db75da67547d2bb2ef5f6e9dd62f59658744a4d5906cc0089ce154f06ef00589b60c9eaaf856f9c1ff91e,0x70cca0e756ccc0a8bebbcc35bcc615f724ff9f6e7eef081ffd2299889d1327619ca95d40cd328081a6ced3344eac310a7b20511a23dc7cabc2caf,0x24737391407130ea51d17b56e5cd29ffcd6eecbe9b84117bd71a166cbdde106bba497b285f36d50d8b9db6c36dd882a748804a212ab28af42abf7d,0x4ffdd8d34407485afb3ca46c2a9d8419ae21693e0c987a8d3423faf7ae5f22a45eb114b2c895b6718a6b70f99de5df091d4f9b59f7edba88cd),
    (0xdc3bff74dd9cda00000,0x1cbfa5d54da219b3c047bb01ac6786771bd8ca4c500ff3b4a42e328a9aa7fab5767e5d33430eab489a3e1719757ca4f947fe16a602fa4708d2,0x3931a056ab99900bc547ec381da47a8ce7238ead02fe9cf01c1ac6eba4b50f8bc76c1dc0ecc9b36ae69bf69d9add56876705e6cd05423929a3,0x22250d6c5e67d9f51a57cb7cf136516d8c8e221af296efdddfa33bf5aa06769327d9e85f2582785dd8a8b93b9d067b4a0bac9d221015),
    (1,0x14b20ba727b2347969c1877ed6ef6a1a4588abf56747371e92a2524d8941a3915a49755b55773efdf9eac25f87bb22617c746554b5b3,0x18e6d970fb37a67f2d9a9c6c72266dc85d12621f678d44d11c7e111c0fae26c8c3c23400ff54995c90be8273917d76bdd72913f88ca9,0x69aa0ec184ebc88ffb5f9b2fa344c88ba6cbf68e899b01de21fd5639f5bc640abc62327b5d000d2464a991df9877bdda45),
    (0x488234a02c8d8bbf4406e99647feda99819b53711db3474983b90896bc8de0ae65a885f79e18e69e6585cac3cb8bdf8cb2,0x65d452fbff7bc6ce21551fd1fc4c44b42aecb11c15404f7b2f9bb1d64db69aa7531de7807161b3bb8603f2aa780d88bf4a,0x246418bf8e7eed2762ad29a08c2e752916f557b7a7ca04005eded03c6089dfb0b1ac6897cd5452a4e25c2f055748d40486,0x14739a99b8d1b96b3ff1100560ca51f4f7355759f6d89d2d1208a91fe69bbd96ae69088f56e6da57305f7e8de7e25),
    (1,0xaf98803782cf9c06b1e4f56dc2d96739fc8b8ed3ef77507575f82efbc3101af15889a1f9ab287cb3acfd62d23820,0x1238e222a052e7cfcaa9468fd697af6d6383d81ef5cbf53f8fc546162d53a28ed973a5d2e4556d1a3d8c30ddb89f8,0xc6fb1f778289a00069c0941383ab9733576c0dfb98c452c36868160e38fe70de6d572ca2f2c601fdb4a29),
    (0xc6fb1f778289a00069c0941383ab9733576c0dfb98c452c36868160e38fe70de6d572ca2f2c6016e26a29,0x5af2086fc30218bf15f48f6ce6456f7a765b3286f30fa01bc433c33da0e284b2962b3fe025a4a48bef56d,0x6d7032a0e4b06bc97ea56dd47454f6c8b3162b954be952c643ed87a9eb3efa6db10de7c843405a61b131f,0x32bb2c2aa8e19de014d9f9860b1a3b9249c76f4e4b87c4bc016e34b4a9ad491ab817eb9fb1),
    (0x99f3c30a614b38e23df3d1dae1c52934318ad7dd9c43ec93a693265c44e6d78038bb9d53a,0x101f1e848ec91b9edeab33f1f3b7ebd42cca2e91141fb81bd870c4a15f7c69c315aea659ca,0xfe154a20b674d918987d3f741cb086beefe009761b39d6891cfbff0f3d32999e3585ec225,0x2c305ff3c95f58a31cf1c955ac06d1b8fb2fa086f131ca50f69c95be8eff55c0773),
    (0,0x26bd9cc23f52bddb224d5232b6137661d64fdb2e9f9a39f8477eff8e0ae7cda5cd1,0x1ba18dd068cb33e8e3d2832af89e5de4945cbd452c8f75cef2b4992a9a7115c91c2,0x1afe6cf37d2927cceaf7d49d50a2af1df123fbfb45aa26a954e4fba419),
    (0,0x4c8ba750d3d72a1dc17a26b77fb8cc4394e9a23437c8e189aa009c01d,0x48e2d4eee78749c7ef1ab7092af7ae719ebed5e37daaa73fc3b4f8654,0xdfdd72e9442a063c88d9adfaf7cabb30d545161d4ad272f9ab65),
    (0xdfdd72e9442a063c88d9adfaf7cabb30d545161d4ad1a8d9ab65,0xb4fdc16ed0feb9c4f04234f5e8b4251824e34fab20e81ee01998,0xa7a61fe245b20f3cc1a587dc5e8ecd57b95eec4ba6bb7be3a48,0x2cc5e3c840d5347281c522cbcb822116d2d301920dd9866e74d),
    (0x2cc5e3c840d5347281c522cbcb822116d2d301920dd955283aa,0x182e6c1a8938b05084972fad660fa4096a341ae2689947780bc,0x120c4d3537e022d88cfccf48a692c6985506d8738b17056ba7a,0x499a6f32cee16955021ddf0c091787cdcc488ab),
    (0x499a6f32cee16955021ddf0c091787cd3cba8ab,0xffa9f76c273d9bed3f104db87fd998ca0ebbad,0x3870139a119d0ff0d813a741906486cbd35efa1,0x13abd282e18c6876a7386c781dbb),
    (0x13abd282e18c6876a738637f3dbb,0x104d42566996943c4e4ee41ee3d3,0xa41a5914525c66bf47829130320,0x117c4957e4ee9621a48a33bf4c9),
    (0,0x45797a10a92b0ca955e166463c,0x1e052d16ba60001cda7a1f9148,0x1a2d57582b503c368e90444e7),
    (0,0x8c8490b3d9ca2d52439894c9,0xa7be8cb14555d9aa7b9333d2,0x1285f1f096d8a1d59693),
    (0,0x10e861cf6f8da1be9b83,0x1f4028f987ce80b9c9a,0x72b716683fd21)] (by decide +kernel)
  · exact checked 2 0x6ea24198507042c082824034c34253472301a0c1c10302060920ccabc8834b71a0e086810b [(0x6969a785b9ed566ed037f7e2b0e292bf07117ceef0596481315bd71898270141547568d2866de1e7cbb23f73b42ef1750acb117b462459f834f8ea91cbe,0x33720562b72503552eeb766c1679aead1e616fcb7c4a91ce9561815fbd4f72d5a0855d3bcfb59981897fffc9d9daa081377306285f22ed11cad06119246,0x2160573f01f08dfffc567656e3b6cd29f941e3c91406e7a27bfd2fb2d8e60fd0929e1b23572056c8495d5c010a6556ec4177c974befbcd76164eadf6e81,0x3629ae44e4e4b9f1fbf898fe350141ef62a73030a1ff6b491466462c2fdb8aacbea8179803e99361b419eb1829362acda281ee5273b7bdc9423),
    (0xcfb65557259e91234e4798d031e8d2406c1fb9b0c4ad6a58818fc5541c8da1f0b9d3c3bd73a0f9e3b740bcc24bcecd30d03094c375acb4da5e,0x22b3fc07d81e52907cbbbee10b0d82ace72b83e1760f106b4aa96763a3796d8e28ff5cae2f0c987992aebf828f32954c2d0eb9039691b404297,0x2975d77b437f1bd724bc41be417af9815ae4ed5a3ef8c3aa10c21dc59b7790d52d7aa36cee8313f4c38e8ca9b9dc0b7c3feaa9afc43056e361d,0x1d9acf7194e74914bb36c64b13f0502f4fa59994ced65d49478483a62624cc8e09f23a70f0d20bfabf36caf1e77adde7ad8e93ea090ef3),
    (0x199fea10d87a8c3b78559fc5f71f399bbfd8e8926eb6aee62360a39aef9e7fe33f4c8d8c911e28571fd7c66bad53754fb14f7b634a3fd0,0x472086ea43471b0666814610c462a37c6919a2d436d2cbbfd3a120c932054fb0241f3a29fef506949c3434cb47585ac3f22467d793166,0xf6ad652f4e9c47195ca593d8ea1446816f95d4ab4b24b98663965709f5a013377d8eb4b01c3db7982d1c0d72430042b2581e8c26067f3,0x178963bb4b7381a789b5e205a08c2cab2dd4c0108b004a2a5bd71135cbde1b023a5286cfd38ea00edba1079058c350ebf9347325b7b7),
    (0,0x8af6a3dbacc3d3047cf43ad5cf23d2908a614475b092ddf2033c09f4ac5bdd02e1ade2f030bdb29c4ffd3bf0306dbf4679d94d48305,0xe6db385e1b5af4b1a3fd8647d66188222f965131344766be221d9a3c07df045bfd14aedc3a4add3b5f222411cafcad80c59fa4db88c,0xe758328f12bc99fafe05f5517bba310db7302d1e6ac9c4b543e71135c72975298b080bb99efdb9684a82e131d868a586e09b),
    (0,0x1e42a4406a00a0c7a56c979ad8e837644d7d165795feea842e6b85fa5b7ffe6b99b54339cebf86a6c71b115c69e53c24cfcc,0x3fbc60f02f7007943c58fe0a4b9aa53b409cc373a78085646651e2cb62e48943f0f1ef44fba2bc8cb430fd0c4203d24fc497,0x1e862faba4790e586184bf528c834001fc3ef750323975dcf49b2d4e28659dead27a172ff7b8e3868f5a7a1),
    (0x1e862faba4790e586184bf528c834001fc3ef750323975dcf49b2d4e28659dead27a172ff7b8e385ffcc7a1,0x194b3ddf5e9ef5de188bbd351a2087fe6da84bb9fcfb21caacc14743f109bbb121c71f4967f0113cf373887,0xd81133c039eec8f3994ecaf4b7175193797c2d5f44fdf0223c46868fe48600a88047f6d33e197f2b5d73ba,0x10735c15d3d5596f3054809eff1f34bd9b49a3a96ac086c996984e1de78b64dcdbcbfff684e4b),
    (0x28e9629b2d136af9f7324d72ee3cbc896c483bcb27984677a2f561b766e13d7c8ace2fc3314c,0x87d0d98825c9e4c470864bda7b0472d7a0b689341d28ff291801cc180c2b004db3104c492e70,0x1057f2095ae170de1ebd456c33a008805dd89753428c084f5408f816848dc8796304ecacebb67,0x839ae0ae9eaacb7982a404f7f8f9a5ecda4d1c51674101b2bff9d08138f262d79fe9ac5dcbdd),
    (0,0x752ae78f0a2f06b9b66d8379b985433a42e745873d6f06b0dc5b20b89d2b052a9ddca79ba765,0x505415eba3e94f2e3a5a9159ac9b8da6f543b2bde2182c36206b94af2aa597c1c2f472919d83,0x1bc65bbd0492a26532ff5ef6eb4fe99cfce5da9427a76e18e54d53adfc6f1c003d1a82f5d1),
    (0,0xa215dd7ef2b7d08fc33dd994587911a2c3c41b1a8d36b5bb6e80a9f191c65d4a1b94e178a,0x74f8dd1db268e8971a162d9c3d266ddcc9406ea30776e5acc6002c9e5cb1a66ea9c1a76af,0xd92f09d1e06ab5619730f4da767b9b0dbf52e1a9b14bd181d19ee3dea809c2ed41),
    (0,0x74554ee0e5ba5a95203e99a50a5b908abdf657846b3154b7e47505109a058b4651,0x90025894cdf7b1f5869a91a64bdf4d74caf7124041671789a620fa16f0928a68dd,0x10ae115f63a2dae5beb05175d7485e95122dff22737bb2e43fbcf815c9f6bf),
    (0,0x88a161b1312d4f5d668f7dd0746c819f14a9a5bf542c66ab4dadc7353bab5,0xe0fe7874259139ec77259d93509744e06f1392a08e475a8f0a42b8ed1c99f,0x132704bcfa4cc8bd09a2a0f093f7cf6f98eca57aebf6dd6f79259d),
    (0,0x8520c6feb3e7537cfb36a825c46466137a8de32cc5ec7f71d8f1f,0x1e8e0d6b6259cec59b7deeaef24c2ba790bbe2470510a3574bc52,0x667192d95743b6d380151a979e26d28a8516a6f681d),
    (0,0x4c004b732d1fefd832b88b8162238ef5068b4beb15,0x1c41571c0f834af0c6c49a5611da310748f94912a36,0x82ed35d80f5c2771c1bb5df521cba112d),
    (0,0x2d93c0059e28eb0f9820a82ab5e216a0e,0x2eeaf75666ab715d37c80c2dec63dd365,0x35f740f3ef3e0dbff377fbc2d81df),
    (0,0x573f211998811fe1f66d4404bed4,0x3095f70951aa00c7dd406a576de28,0x48c8b800b3e6e478db),
    (0,0xe9f4187e04e7b3829,0x2c6c52e11602ad5f12,0xc137d770dbcac1)] (by decide +kernel)
  · exact checked 5 0x1921c1b08160828102045078768f0a040820c1e1da910e040c30c1e1da9280e081810511506a58fb97c5f8c06c203c183020e0960d42e7260e0828102 [(0x766bbc79037c73412b0e423572a900a7078946ce8f2b863f82ed1acc5a7868a30f5c7b24fa07a2646ab5b224cd3070ccb0734265ad4d8da7938b8756ec0,0x695b1780c4d8de93414147434f3177e9b4a1ddf912ed8ce05f3a9c82db8f392efbd6bb1cd540b9306cac3c6eb68499e4c750f16cab05bd3f0ae274cf0c7,0x2cf70f309451836e5ea5aa59e8f5057cb5a242e1ff71a33e160626f68c3915a932622eba1832c6cc44129fd35167f64ba3dcdeb66695f118fbb3df15a9dc,0x1bce172efc74aa9efcabe0f7a9bb0c2fabc836c28aff419d56d77cfa49cc9d458360ed7e5dd0ed4c77d1f4980749bc2e9e42c263f46f6a343850c4d0a4d3),
    (0x1bce172efc74aa9efcabe0f7a9bb0c2fabc836c28aff419d56d77cfa49cc9d458360ed7e5dd0ed4c77d1f4980749bc2e9e42c263f46f6a343850bbd7c4d3,0xfc20c1333cf52b9de3f689fd959b8199961f38a42ccb6c1e6234fb115590f73f74a0f4c8828ddeae43944261937799d3fb1f8c3627fae669440ab4e9d1a,0xab398c9524282527f53eabac756435465fdebe55a33ae7b4c52d973dbe1100bdf5d09c19624e079a30567b123b4067418278ee701ff6fd842c824752454,0xb551087b66abf4c4280a36b4e659ab1de63a25ddbd3e24b6f7467b729f2b2ac06d4b4016c883e8f5fee9328e5c8816aba5c7e057a3878b80098ca0cb),
    (0x64b26acad473d6729a447c9433f7261e6ae949add75ed9413d25b430dffc5c4e33dd5627c99d424d0dbab571dbe2981e126762a3506f9246bce47f2b,0x661de66b0dba15a0dd7d1d7179c0f0c7c5ad6f22dbdc2f4d076a43990e1b1a849f1d2c78d214329008422feaaeba27c16650d60241bbc06c39793ae5,0x17586ac91eb9454b315d8d3f6e14f09898252bc3b585691746d260ffb24f9d6ce14f27b30532998cba4d6ab880d2eb6de33d5d80dfbb0685ffafab58,0xcd009ed566ace6e1232edcd0229900a4f5646321e39eb73a86539c84117f278d408cb830588dad5cc251720a00cc89720d06a68c07fe89dd76d),
    (0xcd009ed566ace6e1232edcd0229900a4f5646321e39eb73a86539c84117f278d408cb830588dad5cc251720a00cc89720d06a68c07fe58973ca,0x93835c93e3243e539b9facd6de2edd7c96354b6941389e7a5404ed2eaca8b2d36759d980351e08d21a3e0fcb91d7a9757812922194d31c5732a,0x6101ce40938b52ff5a8202bb15cb9395965807ccf64c87b8480068cb9f3de59b588075ac208e5da2d8473f881df1edb763461c3758e6df89998,0x988128b2d6906ec0f65f4e10a714ecac2f87c612b38f15d62c51e9e1614b3b22ccafd367551641bb09508e8256b4e52e09118fd9dbcb8fb),
    (0x71c4b7fd3df4647ce04fe18708acaf1d091958de8573208840a420546af9d082400fa83da8b9c6b7af76dcefaf9530d681a4bfba65a10cc,0x477bc01b62133af819d9c12d17c3606719a5a0c7a43fe160f7c57826c40b9f2c36722717934b974c5715fc78638bd7c94e69502a710ad43,0x548a1f963d4369903683109be9d29b89119712762a97851b8c9a0d99df14bb316ac07fe412a70e227367f8fa3f9065d5c2ba1875ee4777b,0x3dd1b3416a9af42749dd86ee69b74fc6307609bb74f6ea41502144764f512282de453e751f90bbf4c1ec06030425d91d8735361),
    (0x2f5afaf00919226df6a58c7dff7327a610b7a68b2b0479a49c5185a2ba36ec0ff3637805013ce8d94fb20dfea1f8ff8be8fd9d4,0xb3955c758d3639321d79ea733fdfd2838c1111ffa4a0c65479549585dd1b5674a1425acf222546c470d4e9aa9c9a2519161e4b,0x1741f87fdbb7c802118f984b3c8cf18207240edbe13827ac2b0a5a81362e283c282f61529149726e859da759215b8d2dd5212a2,0xefb2f867dfca79c62a03991b57d52f94f044b6d72443ec556865325fba228f953171c71c88da18e5ff0526190d4b71aa67),
    (0,0x567349efca3f0b4e06f0a3adc55413884138951fc3d6e89d8486271a6954a3e7b97d8d0aaea828f1303cc534031c321988,0x4775b239a6b77dec2132addd58cf0011ea8b00e6d0b4ea59b352b1b8015b7a66a795f49792917ee5046a8676274c01463c,0x871adcaf14d7b8925baba64cc74b74f78bc242c5b51d4d292453e245cb62f6cbf02b6d95d2d5301ba465a62c88c62a7),
    (0x871adcaf14d7b8925baba64cc74b74f78bc242c5b51d4d292453e245cb62f6cbf02b6d95d2d453dfa4f0c88faec62a7,0x7c150fc3a4bda39f0ba3d050b8e35ab47a444e5ceb69448e960ffc252c7b1ed34995e5af41cfb197bab770f449e4c8c,0x1b8b2ee012a25104bb3eb619426ba0c66e0a693fdc5a27f2852a942715532dacf862ffecd9d1eb530f5a6ebb3a6ca39,0x94a885fe7b6a345ea906b18629a11374a30bb96a445f144ad64c1ad3ed2674ce281b814feabb6f96aed65a36975),
    (0,0x8e7055d685ecab5c3f5db330e4d1963dbf5c626e38562e5758b234857f83ca2d00deab2a3321065daa5b5213644,0x65c747df6cdaeec194e9bc6d0d95064398a04900fb9695eb71ee29e6b685fd8edbafed10246af3cfc9605741677,0x21588056094761e809b283df61dd40a2cdc500468041052367fab4bc50570e7e168ed65c62fffdb10475),
    (0,0x3352675975d4f7ca0661296d5da82bb009a97c02b3d6bd7de4054a56bb28715053a7b7f118ed679ff32,0x1ed6873e93b78413f38cd15cffa6fa31a282529d64cddee0bacc7e04f16e0a884e31c4aa93cbeac7699f,0x6e57e9b59f4565e69699a7c798684370717dabef07c155b0f1ea13604ba32583675704b41b69f09),
    (0,0x20b25033e1a738be64770af12bc271c903ef89ba5365e829d1760b1f0a4f1084ee31e2242b20ee9,0x47c9193d560509d5f1354f6458a80fe68ec131c892e431c006ecd7b89f964235625f54cbc4a7eb8,0xf3e7100e03d45b69e762e836d61a99d4c9bb3525f3741a2c79b05359b3f9d0fa8d17f0f3),
    (0,0xa4c67399f39507b65e775ce5836825d00c66d69791334a11ec5eb4e22cd156e0a63a317,0x953418dc44ba4908b35372539dad416718efa752949519bb67997f41c7a25d3197e5f363,0x79e07cf37bded2e400117161b3c9357a09cc385bbab66defca4717642148e1477fa19),
    (0x6f5b94c1ea61715f7ab818247676dbca935ca75c56b5c7078773c0127c099849dbd9e,0x4da939cfb5ea11d766df88eb6acda1e1243e8fb70eb66db3b0791dfb93247d5b8fec9,0x6b5f73917db3e59d05ea84fbb8032a819e22803a066f921cf8d6b1f58ed1222b71081,0x7c6d3d5fdf40304f4f8732f04946963eb44d5dac0a62fc8bd9d1a75e7fb),
    (0,0x1f1fb2e5dc6eb620e7514abeccb130ac348e57d6e0d40d484968d3dfe3a,0x3b40f542881963cfe200f82b7b83e0aa0fd156cf2d4cd7f5e0a160e2978,0x4a168bc735674f0add97d7c58521de0fef7854362f43c84a8cc3a985),
    (0,0x351ada99464fe98efacded92b5277415219cc66f4abf140612e6636a,0x147adc1d8e29e93e61d78d551557c7aaaf7fd3a53fcd8ab7a61ccdf2,0x609c0dbfd66cc101679f72d1f03a1e75951e02a0217),
    (0,0x35795ab9b3111f461f8979ad9a065a89558519efe56,0x1d8acd03bc67637844774edc27738b6bca5bd7de043,0x7cf54d1d91cc287edf968427b77c50473fd),
    (0x3ffcd6346fae07523c71782a7e27ee19b91,0x2421f41c905384d0e8a128533d991e0896d,0x47b440612f639e3e2f10c95730ed2a3f2a6,0x3a63325f6cdf7e1ba61fdf09cabc61),
    (0,0x261baf4a54ea337c00c75a5ef153e7,0x24d8285b74f05200c11dfbc12557f6,0x16e1569cb3ca34575b12677),
    (0,0x131f12145e0855788708e6d,0x3a661a1734f0308e17f1e9,0xa6c2f82ef87bd7bf5b),
    (0,0x6bfbd518c741e409f6,0xf1c9396ed139024d2,0x14e3518f2e8d)] (by decide +kernel)
  · exact checked 3 0x1ff45038212044c0dc1bf71200c96281e0c1c103020a1580c804b46f3e0c90e0fa181d080e0828102 [(0x15b81a641f12fa3d8bfd6f9dc483d8848a12ff08d6244ecea8ef1881abc475c862a7e3ce2ca8c69648736e3e86a2a80fd75ae92a4a5c89f634dcb59eb2df,0x99b0679bf7faa6e6be53db117297f6d65e87c34bc7495f24827e35659a9c0b8eb4f193e35443a35e107a469b086c7bd1593c4752f51e515e54f261f14c6,0x4be26964422a1f5b1b403af8de1459d6da5696236c5d6f4c8cba79538414b841248acb0bdbba8ca176979aa53a11b538fe9ad88e3f967082170a3e850a67,0xa7a02fff5259e97035738e48a1dd91dbe3b9fcb805669a8d7f9c6c5408c2d863dc90b21301fd332e40302eb8cb1b5222360070f32141),
    (0xa30e2da5b4c5de87dd6e353d9053961daa03a9a910d8c8a4c3a0ea51fe048c8d4c338a4c005cc6c8320717d4d52d4bded144f732a567,0x8b26e42f74a2053a5734b04fb3c7a9c7349d43b8754eb903f286debe84d4c126a12dd1a2f313e9c116f8ea3a67bfe6d091d7f597cd0b,0x1ee19f9b9741eae66f50008b09bfce475d8eefe109d4b2b3ba60018b0a788a16ff3c3bda59a0cdc08df021f49ec8e437d7e38e2dbae4,0x1caa67917fdbd74d0372dfa2f4ddb373c84eeaa7e9526bb86e301b029ffa6a59aea01dc601fe2c53ce1e5a72e9159fba7879),
    (0x61666f70fefafd48b3b684a31a4f925b193b9aa6b5237f0c9fca9398f6ef949d789eaf616b2bff676756b9a6e7cf32dd373,0x1ac6188c691c350b7e2fdcc3a0ea2ebf35db2de4721e04df11cde40bd8ee32605d71a2cf99894f7fd38d166c60ca812845ff,0x1b5646b7e8ae93c5b0411ee34a27a4ffe7ec99fcedd24ecd2efcf191bb4bfd279a02fd5fd7c98f69bdfb99de589802467ba6,0xc5010feed0a3d8d523ba680692d66da1b9f51e478d616372a6bb732f13c25ae4c238581fbd21732dd1db521a432400869),
    (0,0x41fbb604052c3dc376d4f8f94dcbeb67c56aceb903607b23198c8d372a14a782a2b111b18fd23e368c41980732c690726,0x838a302f6ff212e808200f6778fc2b10fb9e1224ef58d08481aa0daab0e5f1038e7b9713e4a488bc6c95cc2993893f8ba,0x33ef9b033278eeabf4a87fff9fbb91c5a209c0a354f077473d00e434263d660d5bab69d6a355dd5a2334a46369594b),
    (0,0x55d8318db14a1a629c4daaf6ae929c5468ba6a16a11d9875823387d76f09554da8874ab81d08303020e0a1285428e,0x39c8118ac5b174ebcfd3655f21d35511956c90fc9aa08f4fcdddccd5db3fedc4ef714f623b1d9ecc5aef4c8d14338,0xc3918c5f9675c5b11bf477c96531820dcc3fc9eb3e8cf655eefc082d9347990275986de1d96ee044af9b9f342b),
    (0xa02dc51766f8be12c00b7451deaf725d9f2e64cf958c6cf78205f09814c8aae1843982c5a068dc09d109963bf0,0x6ff24db971b5e0d79f7358e147f3f07ebdd8f06ebe41667ca7d9ca27fe2f844bdcc8ed66a09caf52bf7f4e0313,0x332778133386f939c51f6c4466103e297a1dcb6162578558dde31d0422a49368783744e11191b9ecccdebf7057,0xd7af13119e0eb80eec91f1044ada6ee2c69abe9bd6bb0a6a31ef180dc428e435b36af03554906fbe0f),
    (0xd7af13119e0eb80eec91f1044ada6ee2c69abe9bd6bb0a6a31ef180dc428e435b36af035548d5b5a6c,0x7ce3d3a1e12280347558f5967b2f0c70efd3931bb8d7393b4d76d30dd1bcea443663dcea6419e56fc,0x677967d701e7f290f6698883fb2ed905e7bdd328ff0e18fc0e49494eefc3edd4e70818d9adea1cb617,0xe6ef51033cca76fa65dc006b625090f57ce20c3a79eb30ce791646828aec522f4f8dee67810eb3),
    (0xe6ef51033cca76fa65dc006b625090f57ce20c3a79eb30ce791646828aec522f4f8bca96210eb3,0x431099bba45f144ec9bc8c0a9b71003ea20d3b3913046832513b684b121bda7530a3afe375993f,0x8c5eeba52d7fe39af76e59a457f99df833d1a5a0b9781e6ef19f87440de790162f16c5d3bc83b4,0x12f3ae2bf0fff93be4a7fbf8f8e7a08eeded66c05612ec07482b804fceab4aff696c269),
    (0x11dcb7ebd0b43fec1521a8965585f8b1a418ebe09235a29e43d98df3643c640083ce8a5,0x11202f8f9bb9cd0b4a6d40346c0471db071b11d9acb64bdb2f0e2d6abea2a8e39cf056b,0x1239748250e65530df24ad4c22d84d1b0bd1efb9540b245e802cad23113ae1be8758caa,0x4bceb8afc3ffe4ef929fefe3e39e823bb7b49a4aaa89d40b93c2063af7fc3282c99dd1),
    (0,0x26b04c5cb5a0f40da79ddc59470680766eac83bf197ab3dec67c82a684a94430382093,0x3447a4e8d25a2e903e93dd1e2a83c423e40bc7ec18cc98306db50fda70809f668f9d00,0x1c28379244103429f8071e09d41574de6424c1207864574337470fe794369),
    (0x1c28379244103429f8071e09d41574de6424c1207864574337470f5806369,0x83ad83d416536193f1628ef9540e1946976a52054f258b7fa5b6cba0725b,0x54fd939dc22c7ca48cd6b7cbbcda7097fb0211ee8781df2dd98c4aa74ff8,0x16ab07e04131d0c645b425fd0f49c7186adada3e1ffd9a83b9fd62b),
    (0,0x154b4892ebc939e3b954b0f2c2233ed7c5b69df593a2c274472739e,0xa4521b863fbc25d15241470bddd88375241686d77b9a57921cd97a,0x5aac1f8104c7431916d097f43d2b0946ff3e5be98392f3ae312309),
    (0x1ee8503f6e08765ed53f9dded05dcaf0061a82fbd536a4bfdd918,0x3c97844ec84f1bde3fe4e4c674c75aa601c13e739d33e5b1afebae,0x50d9c49edfd838cd6140150a600a6956b21eccd51ac63d29921543,0x3f0a92e2343622096cf95ff59e03c9093e069),
    (0x29fd5519c5eab32ca098cf5df9e4806979a6d,0x2b65ac8f5497558b7b7269325f5e301961029,0x19c229a27ef494626d92c893195423fdf7379,0xfc2a4b88d0d88825b368c4fbbe823c7936d1),
    (1,0xaf322d65fd5def546d4cb9628d60a1f88067,0xe5205f8888a2bc0e30bc7d04e28c8f5648c5,0xa99c2184cafb1ec55657c4f6faa21),
    (1,0x74c1a09cef69dfc675bde06a521f6,0x260f92a58ce9690c4a4382c916ee6,0x1781f1119b2e4d208be6d),
    (0,0xda3bf4c7751131ae55cf,0x135cb61831d322799d0be,0x2fb613ebf03b5)] (by decide +kernel)
  · exact checked 3 0x3fc383b438502040720ec2690062141c109020e1320d62eae2681ec22c1d080e0858107 [(0xce5631dd556219f05e9401b1c2feb7af3fc86a33186502dc6709fc7e9cfb62f8cb7fa2847bd9a4a171bc902baf241de765c1d585102a84c5eaba6d3c022b9,0x293a553248b0111931fb2e117b27e8e2a2dc9730709ce84bfa45ad2b6c11f268b50d2f5a33ae7a7a84ebb56bd6979365e92339e40674aee29f34e9b7a07d5,0xd5236f069bc01579623f94706798ae60948d00932192db9bd3bd94d7700f5ebf6186c12138e2d5a81f2f3cd167415eec9b851e716afdd996b663b3c07f515,0x4448377c8ffb564946752dfe8cf1d441098191326db26d8da265183b60c63d2f67918a9de0a9c6d8c6e28720c6ba9ab949dcf99d09b9d6271854e6399d),
    (0x148d94bd378bf1dd71b6d70123b07f910412baba2e726090211715ed172d361f3f15ba6d3c20918f8402211bf2f7d9acf1f26ff755933d3c9f82ea07b9,0x3c0ba03865a2c324528842f1457f7ad4541077e3dc7f7c366131b9aea10862a680906bdb1c4a51ed682a3c341b69bd7e621f4cf77e4a04197b19c6617f,0x3e379f4a927cf98b24520778bd3baec9c42e2cd367855b508ff3cb4307937112f8a71e1886a16046c87142622ba1ca60b62855d82c0de9e657b4085dc2,0x53cb204e1c56e69b52231abd6ee6f45751b7796eae3a45e59af615e6ca6236dc1d4bd14fbff19bdd129d383fe4291c1614ced26f5dcb46e2875d),
    (0x53cb204e1c56e69b52231abd6ee6f45751b7796eae3a45e59af615e6ca6236dc1d4bd14fbff19bdd129d383fe4291c1614ceb1d89b6f67e2875d,0x2a0ea4b7da0ccfafa7d985401f3bc31216484048c78adeae3bab3439a392d08e3fce2252bdde45576f1db7e969f480ee0754d980f2cdd29a5db8,0x3a29ae8c6b8c0cd8fd0ce4775c6d6d1190da02ce95711001f383661101b1453c8c07aa648dedce60de6037c6167979dcc9c35b6f5bd70159f218,0x1518067eff5083cf8f0144ed0e46f259badbca6d142624d26a41207705037cb84e61aa5787aa03326f89689dc93e6657840909625e7370471),
    (0x1518067eff5083cf8f0144ed0e46f259badbca6d142624d26a41207705037cb84e61aa5787aa03326f89689dc93e665781ff9d3ca08370471,0x7f8854b9ddb6e5d5485c9dbf599e322bb547aeb68215deaaabbcafc9b414da8954f20562b9530589446e1ac7367da805eb16f4d635517752,0xe9d79b7c28ac1334e63dc769840cb0a2ffa9cf86db4641bb2022cd00c2bcd1f93e2a8a741e837328e12986cfb96834e5c4c1c665a0a2abfe,0x8385cf38202f57566429d5b5da1048364a55d0af426dcaa0585665195d8ddb36ac2cf960c8fa5c8bdbc7ee4d4a7344f691e8d77),
    (0,0xbe0a1f579fc6466441a703c759643ef6d6844e71be6b67f6dd5babb2632ce41df849e2efc7cb4c7558cfbeb021dbf92ad4aa64,0x81a6ce767956ebd2d2f7e4cd2b04364e30d7fc0384daa6a454e9816f22eb91120dc048aca7df669022797185c2fcbb4fa039481,0x4b27e420126431e8393c7a1ec5c0294398310988b83ebcede9590703503c74e2a20822502c387557fe909f3aabff0bed0613e7),
    (0,0x28b5b962cf7a0a4c92c689479140235f53dbd6bd3d018a84dd43f46b1b234966aa9e5ca6fb4c4882603d0094fb8122e5d95f73,0x1b3e1c7fdee3f905cfc58abe08315a4b1155d1dc8cea63a05b2b4066515fb05eaf3f8d3c17d743e54916703c12069ee66b9079,0x79bdbf5834a4b78253297370882e029eeff8f4a9ddb1495d21406eff7ece82e8e73efde9cc0f371167cc4490a5ef),
    (0,0x6e473b7a0a657df60e78e662e9957ac0cc83c52bd999addde2f56dbcb347493e8d42d9847ef83f3e12426003aa45,0x4928c77e568d30c1f95d4e72e52ec43302fee490f0de9e21fdd4fc27aac98f5111eb62028beef7f3aa528baff514,0x257575f3c16dc24f7c0cc10eeed3147fac4c9a0ce1c0652edfce0f67a6cc7c3886ad7d62cac5fbd51dd9f0978fd),
    (0,0x14932c978910f5b01f0cd20a7f65300f56d8d02731f0a608ef3beaca574c58910e5c854e1407bdf68a375fedef5,0x430f8d0fb6d3ff796186252cef0b27810bcf015940557e38cabbb56673aff99e4fd4449466673664816fa0f0a4,0x74802b64832e18ae1e16f3286ac0afb7736bcf2c25537cac8808a8523ad75559e50cbf2d73f0da68e7b1c1a9),
    (0x74802b64832e18ae1e16f3286ac0afb7736bcf2c25537cac8808a8523ad75559e50cbf2d535a180d08b1c1a9,0xe1215f2e750c6474952cd44be4fa0481c6877c37f4ee200888b555e8018c43d007a37a587a2dd8883c06642,0x389fd0a8154be1ce41baf48229f3c9397407f9fab249c9c43d8e5768e3b81c1f6d97ec030a03ebe4e2b05627,0x15fa5f57d1d07a5fdb6b25016633d1ea63e04544820b177536a5328bb8beb73586bfb1a646e67116d916d),
    (0xa4ef4eae0d7314e9ccc250a067c23426d4f60f3df9c774e0f1c354e66c1b4442d1ea4604ddf34c65940a,0x7961addb01c0adb3821b0b4d4e0862188225ae885ffaf575c9ece251bdf2df5a02932ebd3f60bc32afcf,0x265443e29573bd23c69e03805f8896fec7ab9f7b8168a928e0f6473bd97d6125c8648690cc60ccfef0d4,0xafd2fabe8e83d2fedb59280b319e8f531f022a2410b28f302a0b34a276465cf41f7698dd23ed5930786d),
    (0,0x2ad015cb4ce9c74eefe54276a16789cf3c03c6e9b7721f5956c78eedb01a93a702d772118744d15ee408,0x4401a98935f0807342f0d896e9fb3d76dba4dedb8387866397efa35f7b70600b7b9e8659f2e724979306,0x4bae357a9716a131f9e89bd5e6a7e505c1602a3e3a1700cee73938e2c553c82e99aa80b8b61bdf829),
    (0x30a219f02f85803ee73170df784f63da31ae3667841b98495fca709bc584cbdca66259421fbeb5662,0x551bd060d8fbafd9a3c50384302d661732c40802902ca1e357083222d662b2f90433758b90b8dc8d,0x14d803c2363a57f38d8c7ad6f2d57adc27f110db71adbc86ec140a853941971d2e6707c3294886bfe,0x2bb855611de6d0b8f1298baec4eeab2e8a43fa3d8c3468f2880699c5c8f71536c4a664c8f71),
    (0xd10e5ab1e5fa364ca587c2eb8aef962603a5bb0acfc3e05d5b267e1edaac1856cf8f22ef20,0x6ebba092643b95feda6efe89f6ab7b1660c21864b8476f50254dc441ff32f83c2862c45677,0x83a6edabc4bc20a03a4716bc2556ba0085fddb872e6d8865c89cb5394bd9dec9eda819c648,0x349506e7bd714f06fa27cecb7ddc64fb904952ebccb91d61ce8355ab7bf28b29d35),
    (0x31463a3,0x3173b8f579a33418fb5c05639ce75913e8a316a5e4277ece8a2f1e8c57d4db6e26e,0x2b027c085923a4018b7e8e5e96f98d9d2742a7ec773e455b9ee8c39ef4bbb055a96,0xd2541b9ef5c53c1be89f3b2df77193ee32c53d0bd8f20d4d809d1d47e824685f33),
    (0xd2541b9ef5c53c1be89f3b2df77193ee32c53d0bd8f20d4d809d1d47e81b6f7f33,0x57609124f2fe9d3cf22e6c435a192dcc78a873c870f0323243a424118b3b941c89,0x139bd82aa98b246f32c49b8c05e0482b9023572f365a390bc64f060a735c69e94c,0x98f759e7f88f7188a92dfc7e8569dff30e72a509f724bf1b3ac23bb92b6ecb161),
    (0x2405d4ac3fd33f90c7b699afcbc5153391724213bfdd72a9baeb94a897819f35c,0x45c5d44de2a1c9e686d8895f8f1e3aa93d957bdc64cb1e6e513a47a2df2696a5,0x2bfd04356f40af7b98a3d32fa4d8f911de689ae0fd679b8abc52934435378e71,0x10ce7c956bf48322927a6522c6cd720a6b9276ca4fec524c9bca2f1c3b6a01d),
    (0,0xe42636e46c1e3c677db575b03cf17619e4c40da6b0d9bb8b3c6fa19d9d4e23,0x62f6382acebacc2971bd9224a8be6555e43d085e15216810bc8d92114785b,0x5e2da40ebaf724e626b56c05281503c8f1c2e3fb7200204e0b40801),
    (0,0xb8e9e190fc9919a8f43e24eb7a2c38feaf3aef9d5abaa43f1f08eb,0x8d6aea9b654ed731d7add936ce305f43d9a7ee13cf02f142fe36f7,0x24882db143445bd1129da8e52d2cff200a277881048d84061),
    (0,0x166b4332ad31217aa949ea58fec9440e21b4de3b83920b3ca,0xea077a5cef91a55ed970acfbd87b1d87330d0b4e9ded6bff,0x91c2acd3fc61d93a244eadaef2056fc8428ace1),
    (0,0x63f2cc086c8870e535d1ab45078583476a27e5f,0x4965d43cb0698b8acd3236e6e6fa101640bfc66,0x3a82876842c9a5f96f010885da90c32d6a17),
    (0,0x58cbdeaf61864191644e50d40815720b352,0xd89d5a71fc6b8671ee464528ed9460da447,0x48031ccf171f9132fda0d0706f09e90e7ff),
    (0,0x463ccc6c8ece6167df739ee1d44b56a321a,0x1a3f6f37a4f84aa5d27d92917e9599ea3df,0x130265bbc303c8872b641d9d),
    (0,0x8762ca748c4d2e93909eaba,0xcda8faffac89dd19b0f88c9,0x16ae3919e3d5157ba7f7),
    (0,0x16a1bd4315b446fe00c9,0x78843d4b49ed8744ca7,0x60e1537f3ae1)] (by decide +kernel)
  · exact checked 4 0x1ec303c1878206041810c1ae3e3c1a0c1c10302061400d1ad19407830a04083cc18eeeea99e07161608481070380763f1240e0818103 [(0x138898443bb9154f78da8dca7ada79587886e2847767b7d456abc2540cd09a56b917752c8985d7b660219ce09e4d2730fb24f339bb442e9d8f4024637ef7f60,0x1e82411862e51c23d829bbeb710af087f19b0b1c08cd81cdf05942745cb76fefa1afc251a9832eadc39732f6d83ba37d998a4d48d03e18f3e1373b3559b46e,0x11c7328035cde34763e5b5b9b4d99bfeddef02b99ad5c539baa728c14e445ea0ed0f08623a9c876af0591135cab32cea5a8231cbcfb18f772b82d7e7900ae9,0x70d5c29167b9d8930f6c66a9f40318590324feac596f2ce796c6006d28e3dcdc57c482a11f19cca1d862ca626d320f8e0c3c725840cb7b6c3287beae5),
    (0x5473bc35fe093c12ff3bfe926752858c4b5e6f59781ea9122faf8ba3386db2f1196ee050ad313781b832c8e879cdf7cb10743166d2592e2d75d3f0977,0x91f098f1011aa3eb6f7bb2161cec189d4c04369fc8c6772a33ee2e4a7574b233d654fda11fa839117816f2e2e57ce1a88c0be8745cc68793c35bd4b1,0x6ab0d9b59f012b6c2caba7f9d0220142ba96b9d2ab68d1187725d9902f10283a001421dfd7c131fdbfb5b9d861b9bf46ef0a29c77cec9dbcea2b908b4,0x4753dd332e71998568da72bec1fb4b339d7db141699a290920cd476386707b48c3ef9018afeaa9750ac3664b23bb198f95cfe9e72f02a5ff2301),
    (0x311a6652f946dfeec5e39506be047d8e5091d20db619aab1ad7134bc6986266e9612d2d7d14429fa97193656126b8ec286526045ba1ff1aa4372,0x1837faa0b57b0a85c72784ea0879ccfda01eaa23cdd40581423bbb5ba8c653964c63da8c43ac835de4289f41204bdd9d1f2f5b9bac90513acfa3,0x360ddc8de6445b7a57f5eba8d1059a433a8391d15254b7d1048564805bfb814e3a3d256b6af999baf9d46d7992160583773343c0e12de8ba7f3,0x1cbc9d601cbbb3d4f642ba998156c58441cc79439e931a0625fd56e10b7674ccd0db06b52d8205bfe2a2815f330cdd268c858cb5213c959),
    (0x13f3076b6880f23e003d5a124f0654cb59dc820f9b50b44feaba9843f7dd99aea52bf174051eb59f80911f79223e8f89486bda5f07cc080,0x14e8add43d5066eab759282365462fdce600c2b232dab0923ab45fdf200c3ba6ad2d9156e8844566052279ad101ad63e8817bfcda281e90,0x19e1d44fcde422b2070de31e92c4ff799b8e5ef9a71d5e749815980963d17f75f9bbd71ad80a1532efbcf915584a9fd8a89850b31a77f4,0x140bb74480b9a0ca7275ceacf23de1195b9db9a2c76635ce21c56b65ceeed0065569c23fc038cce80c3357593302f874f0266a4d97),
    (0,0x1407c4cbc2c00ecbd4715a78725d4e3c3cf3c3fee6d30ca719d95182853ac31aca7dce729028e275a02a78ce8a170faa398acf0eb1,0x13006db581ac87e43ed5cff48f44e3b1ac85cf1b2554fef3353c6f479a7cbba7cb47daa8758d8ef0470cf93632f68f9a74ba917b98,0xfbbce39e142474efbcd7496fe647569bc7345f8ac75aa6de1d041ba59acd9c52cbba8dabb23ccd4341ad28286e72b499),
    (0xdfe2957b308a9c4e7a3993aafc709249e77b59dc742af1cb6eeffa183ca811a27e6b7e7fc6690c6c658ae19a3e6b588f,0x291ee59fe53a42603c43cc8922658a711c5d573b39275e4b57afcc6d744a2f5806a084e9b16db78809ea3b7eb00527f,0xe54c89364c327f76769448b1e6ad758aaf6046d86af7983288bb0e95330008066a8e81f14f24eb297208dba1f20ee252,0x21257a80746a516e024885b3f27982aa05e2e258c85131da1f9f6017b0b97d5c1177f8b83862da8ab2f0fa6102269),
    (0x8d0edccff78460862809f9f95aff336b410b9a1121d82463591b849e121c4bbbac323ecef9c2c9bd829c862b92d3,0x1174397afc3f25e69d35a0080d80d930ab2be4aa8b931b57a47c0ed38bf47f80ab26c3ca341f4d4633ba4bc61b529,0x194b4ed34d7eb247a1f327da52683595848350c975dea73a2440c590531c6fb04cd4ba8701682a4c6602a84b1900b,0xfeece2af4400daa65e7c058e688c60f2ae235afff4faf164cf52371cc5d0198d9526f89474f4d8219ed0ade9),
    (0x2a2b3da31e09612ac829aa44439d14eb07860013afc0df6ed6a72ca598daa2102554668002d21dca0853dabe,0x3e27d7ce7f8cdc9d3d7b2f3981783013b4d85dd7880281deafb2c0adf174d0b35994057910a5bb1134827eff,0xc4cac7b9dec6c755efebc7cc902d3def31cac44bcf902a73cc959fd6559d02eadc3a182c0e45858538e8186f,0x714cd686c8e3ef6662e1c994a03e63fa14817dc7178c8b7bb668f8070e9bcec4ad11e528e6c9016e8b3781b),
    (0,0x627cff23a7c5f3210a548a04eb2764619516651f1da86ef4304197523037f1be0fd0007fec4b5262388d9,0x3fae76514cf07c5aa854a8a7b7a507feffb1cbb84c42e92d5dd7194efd5f0c86c97382e77aae46100e7b86e,0x192c5cb72773b3348a1b7d86a2d508aa6c448e1b3da14127e9f44662c7464071843404c9971),
    (0x192c5cb72773b3348a1b7d86a2d508aa6c448e1b3da14127e9f44662c74640718433753b971,0x15d7a7d3da9f847a713888fa3bf6c5e3c8246c61d2c11f9b6d62c5833395419b4b054664c78,0x17ebc71c47841565a9d991d2bdc9d2d167f97a9398a61201269964fab4b247c1bdc1b4160b4,0x37d546a7ba4e24267c5fc42c3eb361ec36cb923925afa3db21814a74962561b0e4a11f9),
    (0,0x28fbf4e3a492bccf890acc5c8b65fd5dc27b72bac04d8019716ac7c1d5112e5d79555fc,0x253418bec623434492a48e38144313e10b6f2e2e15dfbf55b92026c654fcb9b497188f1,0x34a598f80287a291dc27f2bb9beab3e4ccec70c0ffdbfe602666b35c1ed),
    (0,0x164f475c5e2cf720751d2b85920e1a162bba02f3a5651d71cb3da0a80cf,0x17b6a39bbdedc9aadd5182f84076cb7f30f3d2aef9d717ebde2d6fbbb8b,0x44352ea5d73ca00d5c05f8683fa39b9f2fb5145decce9503b71b),
    (0,0x1761932beaaad33a10772dba872d5b23aabf484734538fe194d0,0x34d72823b85c6126ff0fcb2d66e9522ef849880559e86b0db33b,0x54be75b2ada605aef0729adbe44f284995a1906a351),
    (0,0x41086ae4e7fec533ba152ef37a6971c0ae58561debf,0x1bb634c0a3e2acbd273f931a9d6b03e4a057e5a43ac,0x76cccbfc6d7fa9c3f9baedd5206f7300c07),
    (0,0x1f29847a9e0daf6c671db21dab2f23117ff,0x3c38a21953f535735c52ed65f7cdffe3217,0x1e1a845a17677e42d04fa0d1),
    (0,0xf909dd93fae75ab165372f4,0x1c2c2d89beff64b5ac04ae7a,0x4476ded4005860fefb933),
    (0,0x18a14fe0236bc597e50c0,0x1e56169bf47833b2b17ca,0x16b734653b1f)] (by decide +kernel)
  · exact checked 3 0x320d1a0d2181e0c7c10502040ba0d670bde8a88281020ae06b385ef4552654403a86062141c109020a0b40e253b12e0e0818105 [(0x186f1999c6c07288d4eee4783075497750c237ff2cc4307122bcb53fc0e5e8cc13c71f94606c01ce9d5d9b4f4642609041211e115f409aa73c3709713cb7724,0x1b384d3371badeff42409bdd60d271498440c1db9494cb2f9d151df417fb7b33d96bc819aa9a810bf7b8c68af394ce7e70868e47ca5cb5b33504b7b5736f68e,0x8b5be303093822467a9d010d6b932f2f3105339f29e2a0d7041e6eb8baaba0641449aebb17c49173b56f6deaccce7deb0dce14f1ae8cda18045828efba23647,0x465c51cedc63e4a7ca3f665d624669ef82618559bbfa06a5a92ef650fcf065ec8b60f0172a0482eec2c1127cdeba5f960db5c7df7be6aaea816f63),
    (0,0xa0c97bdec13160d42204041e96f623c382a58f755aaa2bb0f2bf4b19a7775f4a762189891209c8a4ab6a2d125445fa411a697df14a7dc72cf3aeb,0x28473213d67867d756fe34748b7f5281f924a43b2fe810b0ba2b7d4d05779c0b847233840a88295a9492f1b8f1fb233998599871eb3e74fbb69f33,0x24fc7d020790809b7cb69de45767c62489ecd2fa13f68d381171863623274bce0c82a2f1578f186941caf61131ec64d6841e5f34148ed1b50cc3),
    (0x24fc7d020790809b7cb69de45767c62489ecd2fa13f68d381171863623274bce0c82a2f1578f186941caf61131ec64d6841e5f34148ec8bc2cc3,0x2461eb37669fabadd0ad4a919a89463948a1eb1b1c46b88bc5eca2834d4aa33e6e92e01c029130fbbf0c70e84ddc696f55d009fb484108518b46,0x1752c5d802d896b2e17f6a67b8eb953af33d5961ce3e62c74819a99bfcea955b2b242a9aea6c4d462c2949ca89d61576dcc3e11c6d9c13a625a1,0x4aaaa927a0c28ed8c704029652c0d2c1bc808cf8ca627c2c0c4762abecd3852812a86e8e0f4ae82648e1ef0a0f71cd406e88f956c759),
    (0x2fc00213f3f602efcbbdca43b064317a1423d91f9643c4f69d018497004c4641d69ce7e8f3943ffc451cde2cc0a797d427abf0692bc6,0x38ded1cfb2c0f470c373ae5e079d58081d438c9c2aec22d2d7f92723cd140ebc76399ca681ca50c699d5d67dac01ae3031ced4806a14,0x4792331cc244f873614161437541af7b46f49edf20923f8dfb4e70736b4358faca0bbedb35bfe4521513d9aae1b3b008dc45818d1801,0x13b2ddc335dfb38465fefc06c9bad3f21250c9c889bbed068610f4e96c1ff621129054752a8d3562e44b55c01bd82849e8327f89),
    (0x554e914a3122b1d34bcd7bbe7ce87f65181133d469685e94ed1c3c468c0a2f555d8c71c2cf97b0aed34fec19dc549ebd67b1a41,0x106652c33334fb5926e4d87e77c92794a298dacc48294536ae3b0c1400eaf791dbc11975e1381562e37f2ca7af84682e92dc69f4,0x663c533e94707eb7e5b9435dded49572885307d4e4f5ba5190c5007ea3423224529d48104698d2628538478aa4ef0b8fb15293e,0x3d955caacb9e7e59a2cf6266d25976e2768a0aae0ac523753303faca392ac4b38c8d5f5cacbc25db4fe46b18793d81aa2237),
    (0x1ff20d529c228a78a72ea7010b8f364752555f2ff4fe6e7a55add8a920cf97aeb40cb6f108702d4e39fa78eaac53b641a850,0x366a2c8149fabc18b68365887d02d4bc580436fab616e514c58ea42a3c3ab0b9bb4e13cc7c767dfdc3e438901e59e17fcd2b,0x2cbb54f247e6dbe909af8c9868b63dd3d11057157428d3eda9504f14070f894b7cab247f2ed1abfa999e0d2d8aab801770e7,0x669eeaee6f4c78f7dab5da8a62703983aaa00bbaa8d9bcc4ea68d3c842b04b479b0bb90b8c773d9f9e5929ec9e95ed),
    (0,0x107a965b294ed7f0da6b4093c6a5a0196e006ca2647d820bd1d7e59e878a0779ac00960451a45e82f23cfc8b097ffd,0xbdae7e41e876b1c93357ab595caec7f4d0e3ffbb4f63018d83b0328be145795b7f5b2d351a8bebbb54b14a809e061,0x4ae9c7ce864713c7526739a97d92d173e95831104c504ea77f6683d8369cac7e438d7fe8a6160234ad9b8091),
    (1,0x358fcda80bf34141cd77bcea5cd4dd26e28424d5cc6daa98bdb7486f2156866e06510ad345b2f7b7984e54dd,0x4e9e8fe92f4d48905d9af99c39ef26c80464593d6faa459899f4e36453af23d961da6d144933c0b73d1cc64,0x971abd81f0ff6a62c3af1dec6401c8cf0d774afbca66902dea13c8a1d8116952ae67c70756d),
    (0,0x5c02e9b897212af838a616e210a69d6dbaa524a7e65c8fcbf43daadd06ffaa0389ab5de1b8c,0x7c8cb2dd2bab5fb9995b96f7b3bb8f0e4dfd8a6cdf7c084718938fa7bedd2817beab848a3f7,0xdd3a047c4a23a3b2c184fe9c58c82f17ea06bbe8ecb2bf4e9a667cac557fe5df954abb),
    (0,0x24a0e354afe0227f57844d75ad4ce142cd1baa85cda694201a6d267652828949e7bbed,0x18a062144e9ae93c714521393051631bb3183871404c6aba3583caa1c1c289106fb423,0x45cfe47d482d34a2a5ca39955fd5448f9de6e08ba927d77f23ef361f30da97d),
    (0,0xd604e237a25bc36def9ab613eb784955b2c949c43573421cde3ddd65be3b29,0x37888540abcb093ff604c714e3232d036f052ac88e851b5fe3229d9d6875ca2,0x2248e34a908fafe6a37ceac49d50ed2d4ac2d356fe1c7af3dcf3ef),
    (0,0x3b8f493039ae5cc965e31ac15b3ff4a1236da8349511b93cc1bbc,0x16d5dcf717816f24d94b68156ac4a0691961f0d741d30933358a01,0xb31ec2d3ee08d0764677badea3605603e6fd8b4bbc692074a571),
    (0xb31ec2d3ee08d0764677badea3605603e6fd8b4bbc69177bc571,0x8a7c4a557203dbd9a652569d74577c2ad67829a7b1e4314cf6d2,0x74eb4c3f898b56d57487b1b53256a7660c64f9818d3595af7894,0x3e7668a0c1f6db1bc765779407d4bdeb9d845540ba41),
    (0,0x10351f02b595d7c6ed5e445af32343726bd8801e18c2,0x1ee75c653fdff4f974c01c3415b702a572cd4a1210e4,0x54463f63d9afb4921290e5fbea329f6dec6f3),
    (0,0x322831f363085fe84d9e3c5bd1f33d252661c,0x3d6dd5988474f9629154c69791aff9b2662be,0x20795118443fea0525aee146f6f6d9),
    (0,0x18ff8ecb0318c0b4120bfd4ca26feb,0x1d4193c938539cf8787681e07d3a9d,0x2781427dc6f9bca792c254c66f3),
    (0,0xf695f2333261fc72b5661c74f8,0x18dc588102dc6644c2cbce4a04b,0x216cc7f2e1d3c4fee03a417),
    (0,0x18d7b019e639d2f67dbe568,0x6260d69e740589286417b1,0x18e6904370893f1f)] (by decide +kernel)
  · exact checked 3 0x78f140c42834183021a0940cb9ee481d03180d6181e0c181020c706427515a41a7d4448310a1c08281c8366124028102 [(0x176c0d90232787b2b25197977bd936e766fb32fb71ef6d1370d04e79a1001fd842b98c9f00dd34243948077989700d2b7152cba73e9793e8b253e33afe76bdce,0x152903a26a8a92894fb09c8b114d25a94954c4950dd7f5aff02da4cf9785808f340483d18f09c9034ad1567f1d829ae84783e7da71843f7f00095783c8b19722,0x1ece1e1731ce54e80b463156fd207a30c1073175b70e7fde0bf84d315d8a8bcbd19ab34007093ecf52832d104deecf96d3219992b0abd1db03568f8069c4800e,0x27066f42628424cb18d46e2dfbdfacceeafa12411b0c06048743ec94e0076f18b83aa34ebeb117ca1f5158ab01f1c8b3785aed6100165745068621d32f833),
    (0x27066f42628424cb18d46e2dfbdfacceeafa12411b0c06048743ec94e0076f18b83aa34ebeb117ca1f5158ab01f1c8b3785aed610016574506862143a1833,0xf4b63aa235223d7263a7975874ec57fd88277ffac4f3d504cb7ef0b973eb3e1accac0d6416b50da24ea24f2d1ab492d64e7db6ccc8d0fe404fdf28e0ae86,0x22933a4e285f9f558f8daad52a5de8e8a4ed8019314dfad5abd9f463530decc86e63415870d5a127a4c87bdc72079ccedce92ba16f294f126c41b1ddb9537,0x17369c72238cfc61e84117ad4f1c94e41188a159a8bc933b20cc9390fd6a365ba59f23c49d4171e6d79ed3f596596139e9b0a8836654aef8be4a622ad3),
    (0x17369c72238cfc61e84117ad4f1c94e41188a159a8bc933b20cc9390fd6a365ba59f23c49d4171e6d79ed3f596596139e9b0a8836654aef8be474dc730,0x138a90f63b4496d79df4379c38175c0a967a41daaab22c258c7077a67fbd2bb113bc9ac22af5c3bd080cd7506341cc11ca1f5884e6d242265658caf7ec,0xb79a19600096630e730b2c3de72b2c0b5ce963589ffddead9485ce575f7a460da3de1bb8b281ffc06ea64f643de269530cf0b37590d44dc6b494a7a2c,0x81b6dd48eb4cb61fbfc2b1aefb14745658785ad42ac9388f9b6779798794d7885f7f2929c3d42c1473c2340810e7ec06028038083ccbcb),
    (0x72f4bac586c630f2c86ba0339f1e51a871bcd3750c17216eeefb49b2431f9da93134ac912c2d4c8f4c8464458432d78b7b69051f0ec9ea,0x70a2da98b67cb64b09404adc803a3c399172a091ee617cff4c3cb56acec291961048d5d6f13227888d91c03daa2659be85f589c9537d4f,0x6b493e42640c34e0befccff8441cc0cd04fb3810c69f344b566d4278dadd75136dbab17221b2701ffd8309bdc07f2a6690f1cb5bd5ae1c,0x1fdf3f039b5980496d188e64742bd3538ac0cd651a1910a3a638420e85274b2c1093af556a6cbc289783108bdac6941fc4733675),
    (0x1b592aea4ee15a2320bfdcd061b5745c4074847854de3a647cf4f0d2e67323d4258dc9506d0f023b26d119ac449424e59fa11b81,0x361f730fb1ddee2209fcc6c6ec8029b001a1a8c01c3436e3a6d457fda1cd40eec5bc945f74d155c9cbb262cf21e6660fb8c24cf,0x50db165ee5cd3a50f46c58540386e865fc58b71f598fde09b4c2994f0661207bbf2f6e074a2f2c9acd403fcdcd48c53eaf13729,0xc6ecde86dd44bfe77451e3426167667405291b8c71ef276038217540e012511dd7e15cd0923f4b507fe24596f9b719c17),
    (0xc6ecde86dd44bfe77451e3426167667405291b8c71ef276038217540e012511dd7e15cd0923f4b507dd8d9713bc719c17,0xb2f6275ca64fa39cf0517ac151296bc7926b15bdc307276047008296119b43dde41f6531138b5c1dc62e3d80b194fd6c1,0x3889b92eb242ea51bfe9aee267af0292631b39ca0e7a88ac282bbd4374fa1d3b572ff4f5eec6d583ffac06b9706a173c9,0x244d9df6db2a2bc0d0497ae3341f506e00e6e0bc824d4f47d301aa706c064bf2ee7029f6d3cc3c71ecb3e53ae4ffd),
    (0,0x8d95f92bc210f4ae20eace1009656cbb35a146bfc7bd4bef9537c11d1e65b5fade9c6de58a8e1f576ff56a1f5e9,0x121b8c64238ab12e88b2820a7454842efce45e93fe502479166595c425ec84bf9a0895130fae61eb9bd517927a433,0xd18e20e435a2c84a48a48326d220371bb84af3557717a0ba5a41130c0a861f9207163326457cc6044818e3),
    (0xd18e20e435a2c84a48a48326d220371bb84af3557717a0ba5a41130c0a861f9207163326457cc53a2818e3,0x2b90f9c6981d8175ed96708d7e43021b1933582237d443b52d719d49c08296904cc8006a01625ecb94f86,0x3779842e6cf9c71a9d4c307d287b911d4c7f9eb7d55e8a4cafe29ec91dea4408ba68aef033c669905c170b,0x2f946f9d36b54317ba80a237de54540d0cda4e43f828f6f922646f1693621cf1cf94f8dc3fdcb),
    (0x2139b99c44b4656a352c74be1ece747882ed5625660e27c28b33014df0e838713f33ab50e3f58,0x191bf478822b210561ba90f0e8a6f2d165d4e89138c2fa31d564034199218737a2a4c72d3e3d4,0x2ee7cdb90b8149f5996622570ac8526cd565e0d8466a94bbb74d5af1d1335100ff5d2cd457b79,0x43bd8f8b7e16aa86e2ad4c3f0094b831166bec0a4d987af7a3c4b0ab0f60846996e639),
    (0x34f8a57ac0b9b4050c3789b0085835448c3addb8ce75e1e088289b37514842563af940,0x43697ef59ea13070563694ba12e55f994eda9f0f42538a8beaa2240b2dc0b04e0573b6,0x35b7933c73b05217c02e091effb5b043704e93e0c7df9fece7198468e5ffd5ce5f82b,0xb9b173a68f27d5a9bac59df4339a9634138c69adf6585e296a46bcc19c31),
    (0xb9b173a68f27d5a9bac59df4339a9634138c69adf6585e296a46b3c8bc31,0x7d8c02c6317147c83acf035aad124ec2919a410eaf0e42ee3ee0c5f1f4bb,0x65e654a360e5ce6d85f016d17fad6c6db5ffd48784571f5eef9ea2249c0b,0x4dacf277de2ec7ce870405d64116d4c8c058373cddc33cd33da9d125d1),
    (0,0x9f5de6fcce7ea0ee24c16ba7fb4984c3e2ae2d819aec919457689b18d,0x1d60ddc3b328f011d1deda0c83989f5448b7b778ef7b72a6412294f7c,0x1490446d09506bf614638c0098c6c5e49981ea8c6dfb417bdf9351),
    (0,0xd794bd300d96b05b5a78bb6aa1f96e80099f4dc8bd3ce994a5cc,0x6d37e416d949353566cf79676f69acda621cf05543c03eb94886f,0xddeabf641cbc9c7a61d49290d0e0dd3d46bbbbadac2c1df3),
    (0,0x5db8676fb76e6e6bba035cf0abde8bd9b6c4dc8519a40a44,0xa70995d234b00f9daaf07a894b84aadcc1a6a8d3505312dc,0x7289ad1ae58aa357f06db7014e881881337f99d291ba087),
    (0x33c7c6d2363b603ee64a71c9f86b3f8457adf74543d0c2c,0x1739b438ca925e90cfd5f54b876bb9621bd1a349b4d9a1b,0xadc91d5229c23e3df6d15e8ec674aafea5547e64d53abe,0x3698d1fd18dccbf83448131831f580ed18063),
    (0x3698d1fd18dccbf83448131831f5805d8a063,0x312d9e2ba610453e359b30fe3854f47f34012,0x24274116b426d6b5677cef4623eb9fbb43067,0x527c67f1b354da4bcd0479949a1),
    (1,0xf19612e8271ded9d21981caa22,0x34e6b6e68faf7bac2733c8bdafd,0xca461a1fbfc66d)] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a8 : ∀ x ∈ ([15314531,15415553,15515629,15614931,15715041,15815243,15915819,16015619,16115041,16215719,16315953,16415741,16515843,16615947,16716613,16816923,16916437,17016659,17116813] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 4 0x716c603c6201810203f06bd2c6541c21c1810509706135ba0e741c21c288507830604084641c6e08c1602c6bc1ac30330a1e0818102 [(0,0x547cda7f96d2cbdfeab6a2ce444b3cc472862990ef77a5cbee7db907190e6c8d9fe0b622ef88e88f4098a303b6e24383264e999caa2f8d9f461a096bb6ff8b0b,0x41e8e8082cde1083732101bafd745c30cb9c3a446fac5bb8a91b4b36138f2ee1bc1d3c221f2e33d132a78620e0c5aa901733201246dc2067e13953131fedfd549,0x8d6ea736da59eb4781b83bcc96918720e12bc8bd9341924f3d3e39eb3dc78fe7f0be8057816c7960fcca0c0bab96d8c2b852a7cb7d58310d398c274cb126d3f5),
    (0x5bc46e4d9c2d6ab34ee5ec3d0e2071fdd5427462916660a09c37f8fc205b0f780b52ffcd19e4dd4d9f8d1299f54e3e4e970da3a9b3e36d4674bfbe77c19f910c,0x81eaa2137f31ca104c8d793f1ee9f43dee11aa057df3ee0ae96addc3a5d1b23537802da1c86889b6bcdc76a468cd9eba73da9354a993dc8cd4cd6298e7610690,0x1946e85e826e3299b1cbdd17de12421b262e31119248bd54ed71309aba4dd66cd65315f41035ee0fa83da67726850e2042c0e776f34de60879b995b60bdb57de,0x57090470865eb82c010ee9b8fa322bc576dfddfe8200f79339615eb82604a7532cd5b96668b54c8bf417b6b65602619e775518bff3c253f1343639d64c87911),
    (0x11ad088e86becf6d7cbc935171f45b451ef6bbe5f8bb6492cb019b0007a3cb39a37e0154bb6f5c6ae70d1fd193e868623742715714b6c5ab5eeac81de09ae1a,0x1f464db4e9e47d1e441d4d9b5f1277b294605b2f864e75c503c48308f50f55b6f666e0020e189ed144135e1926398a3509b41510da12d5962938722d3aa98fb,0x202e7e38fb7f6d2f28aea2c17c3de8f20222ad85ecf7d0ad431e178ed0ccd70a4882ce3b5a8881187ff1dd0a4a7715eb0197e77dba7780ec6812f4e204a8599,0xc1eccd3001bf3a265d2141de171ed3c600a2e9f47730edd3e78401904752adf0beab7a10297f512559c022365f897f99dae2e2feb7081f8b758cd5b98b),
    (0xc1eccd3001bf3a265d2141de171ed3c600a2e9f47730edd3e78401904752adf0beab7a10297f512559c022365f897f99dae2e2feb7081f8951bb75b98b,0x6d944d17b55b1d66de5ce0aaa5bba3a5bada90af59dfaacb789f407ffc484628f49eae428f363f7f2b93871d27fe1f2d17a50ab29ee8b20942a39180d1,0x98885e90bf50c1f0543ac6c961684a553cd80656062b2c37958b24e27b5507ac80e3e0c499abc3c34da74050431cdf98eb6d71d617a2c6da67c62b037b,0x8c72dc43a983e1c1f1697809d89e0832d5787c1241d18ecee93c443642793183f4952e7839fb8e2b1bfd9da9fd3eceda14916886d6c2ae05),
    (0,0x826944699c8ece1c0b2c9f7080a65439ed4e73c9914ac68cb8ee7397c5f95492a9e6eff47b01061bc7d0425d63a20a918d44cc8870fa316a,0x6f029d69a8a37c0afba3e458af650561848ad55cb2b4dd158b60fd631718b55101e373880d854404c7d5714787a0080c17463d390d3c6186,0xf0d38d6bf7f9519a6f3dbdf07e71cf9a08834e53b046c8f1874011fe4a967bda8058225be844b119ec370a5c9f1ee2f15c078d521),
    (0x83cb3dfba4308222acff2b96514228ca2ea615997f20632ca1375156ece13db3e2512d99d28dedde7c399e2f49a3d40288d8a32b9,0xa2b8704c2544831cb5d85a0770a15707d35d2eb777af0e61d157066ea88439b72fd5d7a2230a725b99bee8f0640f876e23ec4c1a0,0x34b72c2274b69651b60c2180e3c67f6f76c39d2009452d45338a77c1f0748d3c712ee441e83e9b385ae624b11792f1203575470fb,0x829e215041121239ba2a2a45b10dffc8b22d2ed24592ddccc2d93fd6e38cdb6c57d63913eaf9631a2a47b59dcf41c105f0da415),
    (0x41fd7285db4b4b5be75306afba994ae14bf65e912775f420aab5592b87920d79cf45ecef99fe0096604b81a15e1dd08de5207c,0x326a95bfc6efee3619749bcaa53202fb14cea594e92a3ffa6d1388734e0bb51d2220d605cb212f16083ad8a26a898564ee42191,0x183b811d2e698cd09235ea33dddf1111c283dda5f1d6f455a206d4a54dfabedc964614c2f82892e2c070712dcd90e9999df2c2e,0x197c8360d48067756901fbc2abe9c184d1986d09cf22e69857f89566c06837302fbe93bdef3c96f659eebbdf5bb88fba8b5afd),
    (0xdc3bff74dd9cda00000,0x17afe5d7dfe1e055e49413b464339175af8ac42a3d58a17b0a7c62bb6740fcaa04b5a785596cb438d233d3a316a4b97f49a089,0x5c2d514891c6baadc98b995fb9fc3302cfd30807521255d459f858fc0f9a4894c22b71a2d59894fec6f8b531c49dc621a3570,0x1c16dacf5a11d90ff67ddc73060d11fd4cc94300a19095c1dd51ca4847a733742f60ec657a8d9056e178a00515d0740f),
    (0x2390a3a5775e7705174844261d7b0b0915eb557a2a21f5996138a459b3c65189d6cbcc9ce4f43526ca144678cad65fb,0x11a95e274b39011052c5f10daaf4177b50748116fd25a5b6af8657235ec4661b8ce66eb14539aedf1bebc29846d2f2cf,0xba3e066543267fcdc6673b6506815e16a6ebd4963f8505e861be8df346102cafb8ed02360a137ed0726e1a74f085270,0x83184f4644d879167a3709f399e4cf3fc2397c720ea990d2a6aa9b6906fa63e25e00d2d062425b1f81dbb),
    (0x83184f4644d879167a3709f399e4cf3fc2397c720ea990d2a6aa9b6906fa63e25e00d2d062425a8ff3dbb,0xa38a715665e4848ec7ca841ef5d674d9c65a42d8f5e6a631b0b08042c23b9500a1a558e8d315cd89d863,0x48b90c62e3db1b592cf475d2e102a9e4a76a36e61f1994568286fda43c8f04665fcb8be3db478d15c8fa9,0x15d9628bb624142e69b3d6fdeefb77dff5b43f6857b838478abf5535c4b98142139815280b975b762b289),
    (0xe64f7d63a04672c259ddef31fdcb0123bd81d0467a3ef3e70370f31c6d83075d7c3fba1416dc371394b9,0x6a2a3d9dc252c0fdf6283a79dd11ddd20a045233319811ba99a63338b3285e900e34dfbfbe3ba435ca0e,0x151dac08f76a1505c3e8303e98b6f8098cc0c1a9b1ba25b2c4b26c95a63c0a42c7614bd7dc7dff6e5333b,0x10e5cdad935c207dd5e20697d5c210ee8cbb2b4ab6251db2073b4b9b9397944256da96aa2121595),
    (0,0xb7a49769fb5307466c6c8b8943ca8ceb008c42793f6c1d881cecf4a3909e1b9672149bceac3162,0x10960a74c1559cedeff344793f6f270edf7a9313dd92b0617b530a8dd6f2adafd3613230a388315,0xc16d7095b5c9f2fe42e8ee3d1e57b86e3a0d349090f6b0ea8b51944d70ef1aa88e5a8f1bd),
    (0,0x2cae5b0560eaacbe29cd1c0521caa8a6da8b78707bf408be86870c49b885dbec865733104,0x7fb9a38e0f0148ac484f8bdb131434e6199d9f1142bd914b499645357d76dff943596f3d8,0x32c76dfa7a76a453f13d9b483a6121395d73c80e0a4c3d378fe2e13f46d853271),
    (0,0x1e3d3389b373134debe80465b74a2297ea3af1f51da3551e2144c02eb6147c89e,0x545e30fe151d89735f07754e3e0de2384ff6bd962e49e6f08d34b02227debf91,0x5a318cb497380c692c2342dbc975b3d6bb538116f414c622139413c1),
    (0,0x2a04a7ed6e8e8b6e94057e66bd6e22ad9fda93a31cce5f3a22a3fa2d,0x51d96e9642092b2b5f141ebdc323cc19dbf6f7bc1507504d040df3cd,0x39f729842dea7447325391aca766687adac93339855b38a84b),
    (0x187f0741a757467988b51f6a5060347eb3e3f0c2570873d79,0x3963ff1907cf8df299f869997139e95a9e3afd6a673c26e69d,0x5ea5d83eb14f42cbd473b018a54f96bb806a2baf214b7ac52,0xaef562fafd3bb81f47e0f235625b260e5a83291d),
    (0,0x14c0fcbbab8c11b3407c73c6a78e22b4bc29f64b,0x9b16742a54b183d696881593bfb92c89ab6964e3,0x1b518e3cfabd6d2e2f082af77b31232ba59),
    (0,0x18edf7daf365820182bbb7b0e2dfabed1b5,0x122e59d1ef82ead5427a73229219307405e,0x5a639e1ee587fe2075baaedd3d0b1),
    (0x17ef7d55ca90bfe655ae1e02b810c,0x23b51aab92c46362c35e0c9898919,0x6e74a0806aefb40538cdbd9936e9,0x2aa7549ac53a9556ef2b1db5),
    (0,0x28740d25aab316ccc03cf030,0x11350d3327ee4573a0b62916,0x42f0d6c6eca0fb43)] (by decide +kernel)
  · exact checked 3 0x76dc603a101a0c1c10702260b40d393292e0e08181030af07eae5ee641d080d06160818106 [(0x2a4390f835ef3a54cfd8f77ededa02076b2c694af049aa786179c8b44f0b2d0929ffe05bc07800f91adeb79a6922aaaaaaaaaaaaaaaaaaaaaaaaaaaaa9e08aaaa7,0x3bd07419e89cc231aa8d7368a456ab8f36eb972d637edfd6133da0eee40c147a329cf2ba318dc090a7cecf37708cf814a549259ba356127caaa8aadda2f684ea9,0x1099fd6212ed2a7e7817c82ae5cb2bd823b3cdf87ad1360601b00dd84e95c2643b7c862820441bc68d8419d13befa84bb78d9cdcf04448295c55df48f33acc05c7,0xab13b0d95289f8f8fa0d0ae012b08379d8cbdabc3cc123bc2ec120c1190f83fcd2e42591760549a274fbc88cc04d8f4d4ca9de219965cc1722e42d34a1),
    (1,0x88071be51197fb6e7600f250be92a6e5337974da6e4a6d55607986cdddc0a04b8f22ff1f4e71f5844452bf79b4b8f9fd184c772987f82e5885675e3e97,0x469891604f4191d32d8eba6626c16d54111f2123b8b6c545943c6da7fd11b47c88fcc08cbcded6f1b7c5ec3ec2ff50c5f0f19605100422096d56ffb384,0x22150e5059c1d65b702c0956ad0fd7411d71ba053a1fb43e318eab15231335a624b290aea7ca965acfb6114235c856376200837dea5464b883987e1),
    (0x14ee52dd19b0956d4996c7d25c48f9e9f8a904c426a86e80f7b17f6c159c0f340817d05ec8a7aa438c26e89af8eb4174da54b972c2c030d55e4a8a8,0x8c9f7bab7e90db7cc55f3d80865bf0aaf5f260df1e85b0684e4a08f19c53a0bb76e4f03b328dc642a3161905b53ad88f3e86875881fe6454796053,0x216bcb9eeb28fb298c2af1b29664bc2bdf644456d22faa1c9b4d451941edda6262897d2759514428d32fb82f36303f74e9e84d1603491b06d9fd18b,0x2b3908b532bddfebcb8f13ad64dc29d64da8d70e6518bfad3be1f418f52a4efdf8f6960243f35c892c989327c6e2c2e7e12fd75b183),
    (0x2b3908b532bddfebcb8f13ad64dc29d64da8d70e6518bfad3be1f418f52a4efdf8f6960243f35c892c989327c6e2c2e7e123355b183,0x1c180f1958de297404f879342d5581db3693d36a6d2b177a93e9a136cc42f7afcc418443251c77d278ed82fb488954189b98bc4fa19,0x2a6201236875ac2138de81f1ef4411a9a51389e4b1863b25d22c97f0d8429b4e3e6db37596314ee6b6913fcc2d1981cf8eddf62412f,0x26039dbd252cef4f4caa8d07a148f88e3dc658bbc613501d0a3f8786561bebffb7ea2679865ec5a17188084ffdf286e89a75ff),
    (0,0x24342388152d56555989d53f2bee51dd2ce375c93c44329a67ddb13a9530b3abe49506a4180cbf94c8c09a18e0cd9926cc19d1,0x1765eb69e3c4f6bb6deea67e9524f3e51f42e4ad9cad48355510c146e94567b6249ec92b38ec3db72f5b6c65640ad4077aaafb,0xfa34ee22456ecb1af5984a20ff3e13828c0d3404a02f560a4374283a826bed490ca6b5759e2b5f2bd6b22595),
    (0,0xa55e030305686614fab9c6b64cf3aed784407c60ebc374ac10b910ca33eefa994758261bdcbbde0c94a98f35,0x92f9f8ba0303407787fd04163cbc5562e7acbd69e593b58e2f01b7c1571a3237023b24458b7cb06a07626184,0x1f37efb35da5b2a99352c75561aa5c59db9ea220f4dec47be94cf1a2e1b08ce8b70b179),
    (0xb6102fee65fcc03bfb2c074d14cf8c9f985bc7e8e3c0f776b328508245b5a4b3a3b9d3,0xbe36ffe0cb8a65a54f65ac7c18275d6eb485011c266ed97f94b317f3dfd4c62edbd79c,0x5b788a95b9bb50fdb28e262963c5c430c3ba577b2703df77fb0f453e054564a5403fcf,0x3ce0744c3114af38b190a924bef8ad633a5dffe01925044664fdf77ed77e46de7),
    (0,0x13adc9c0f4efc3d9a7abb9e6c25f434b5684d6f69d1bc16e43ce2e1105f4ebcfc,0x1f65aa13539bba8c861c370863f54af558335c5f55477589fdef6a5f532eb866d,0x514d25e00974da51394368471c4202b062275d201270c993c0e93d1882db4b),
    (0,0x3b0db4df75fd3d50d864e6c6e674d0396603d346f203450112f3948784ede1,0x4439977f1949d7d1bcf24e678d3ec148cabab844e7d95fffd2de7e03037228,0x823c1b6eb05643fcc10c2a7e865eba355f0ce9ac4b055457fdda9c8f9cb),
    (0x823c1b6eb05643fcc10c2a7e865eba355f0ce9ac4b034aebd81cac8f9cb,0x4831f2653085ca28472873da7ca7880dd2f111cf770253d10c585a2aaa4,0x438f782617df32a166bbf80c7600bc724995cd542930e23ff9784d03a3f,0x54847a7575d930e942616630bbe13d8e62663a29f3207325e9),
    (0x54847a7575d930e942616630bbe13d8e62663a29f3177a45e9,0x535e4ffb8045115c0fdcedc7b1432492bbb250ae4e967d544d,0x44ff5e6c0d46058ebbc7fbe0066f74951454e1b81a847835a8,0x5032cb0537e69f95a3d622796846ab529b540b1651),
    (0x136be0353c742a19c6d9d1ea33c73479ae6fa4a58e,0x1991a5e3473f5c9050cb9ce5efe9aac64178dbaccb,0x3b516298854c0a88db29cd64d078775f12a359fdfb,0x58654ba0ae5724a52f90e58a970e357981),
    (0,0x4cbd66e7632b2503fe9f05b738263586f1,0x368fee11c2fb889702cf0f20aa208b2e17,0x103803f7de4d5ce9ccf6b734f031c79),
    (0,0x9deda9c059935a15427fdea6713c93,0x2e3e1712b094c8d2daa47d53261d1a,0x1964a1167efb433e0e4fada93),
    (0,0x119864540fadaedad8b1c0e0e,0x146e7c5974d5d437c62a5df84,0xca5c510417a8436f9),
    (0,0x366212ffd563dac27,0x51a4a6bf0de8fde9a,0x8f3c76cdf)] (by decide +kernel)
  · exact checked 2 0x6ee4603ac383286068307042c0868380353eabe21420d27160e0848105 [(0x2664c0e23fdef9b33fdd839d3e2453008d4a9a9350e26daadb447ec3ee42fd617405218ebf6892426581b91ea1ac4fc3c2189d5bacf7fbabec1ea6d45c852d2179,0x969bc5f7c30497c250ebdd37c54d24e8081e8e6d4843ef6a7257879cd6b1b58398bbbac4356c1113cc863c534de1b11e0765eaa55cc7983a72a68c4349e4b06679,0xac66134d23433a9503b2a9241b482cda9efd0485d9dcbf8dd5611a31a81d369477c5476934573e2e0362d16f39546a78fab23a95b1d159211067c5a1819fd58cac,0x372c66d6c2ce71175e9cd13084d5ef93d2ac648d4d9bec81c31961f2a2dd4c00d13195a31b7595038215278253d1d7cf803f4bfe29a10d132f9ee3bd1c3fd5),
    (0x2425b8288049193cb028d71287d789edc6470bec92dfb6bd2d20aad47c2a14a69304d61a7f4304bcf7e8b8792909344b9e9f421361b4ade692c758813bdbbe,0x27e0651ddadf9cf085d42dbfb241b7d50bd6f72ad7056c000125b6e8b8569cc62bf72718ed0bfffd542297592f64059f80c178c514436f03a80f95e4a4c5af,0x2f4580a06f7565bf224daf22d0b425af632353cc4a7a08ffcc1880fe3a63c5748cf9f121eb1fdaffc83cc1da7b3e940f66797dc876d69a8002065a564e58c0,0x25420e7ed0eb62a9bfcdef3efbeb7bfab69c547bf0b66bd7b75d4e19551ee74ed78e05f75e71cff87f43298dc7fbc23a52bd515669f01a5da2ae1),
    (0x18b25874fc34bfdacd8ad4c3c9098d9b0656ea933f4c840d2fd1a5a50de52e9fbfa14a7924d2b1f0d2790f48aa05493a00f7bd87179799c7c6844,0xe63ee9a8aa74b7603a42a78aa1891af02cf1dbc5906dd4bb8a20f799e393e3cca3bd2e6fe1722f501e1a22e5eb4854798668ada04f95dccf8f08,0x20b7f4164ee0ef85ab8aae64143913ccedf052c0dee89cd86ceefd32066cc18097e3124aba8a36b7b984cd3e88a0d5c7954f5c61162010de56af2,0x1b203023ba7b9a7bfc74b10034a010f1d9bb46724a78acde093ea880a27740d5770927667e9b5b420ac999b79209718fb9f87125d9c9),
    (1,0x7416064b50be83b6e13470368217b2898ad4795927a329c63e534d174d2cc9fd624974c1ac16bd5eb27fa741cb40543b292864cad4d,0x88e05890f8dcc105d5a630db2d7b4c3b96d245735d20279dab64eb7c8613614fbda139d9e1706559f200938dbd7a837de515c429c72,0xbc6dee42850de9661045dee2e91cf58ef17974ded09ac24fdeb4185363dc906c64b83d6d94b2e84a4ed6261c2ce4c6d9),
    (0x3fc072c628f98d36b0a024c569cc832da9886b50472101a52c4e251637f37be0f4872ea0629e7f5dd95a6dc0711b4dfd,0x1ea11d41ff265520b2c8254f6dba668f214c982df06b7a81457eb870e80f9da484f61374f890d3d08ecf0e5ea2722984,0x222acbb340e686d8497f48717f84d9fc01487a6ef508890b70118736229c46b080c9c5925a5995b7d380ce7a6b79fa79,0x72249adf12658f1c4961d01557392d164e0957ffed52b936ce0d75d3acae35d3dd64939fd47f4363425c69d),
    (0x42e8966286cfd648a427bbca052309383564d3b7de5e8d912d47a997b34aab547673e180b9d22db0860a72,0x3947c04e6f9e709649bd0f1b335f70a19a660e052e6bd72051460100b2290ba1e30e91dbc6914cc4f19f827,0x55b810593cd6eaf311569d7b4628fdc7d1f46276f4ebda1ff11d91668ecc1181ab09581b7d1fb5524efabd3,0xe44935be24cb1e3892c3a02aae725a2c9c12afffdaa31946222c87b1e5a7bd9760e368a6506bfc115d6853),
    (0x77366ddb198e6c906119ce7adef0f7963788d5af1db259108f8ec106e444a156bb946088a72f85ea8820c5,0xa29a2a92a2a0a36a3d94d57ff88e0da321feed240e802f400b44b06eef718bf43e042a5a504744ed1335fa,0x9a7e4478dfb782494da8eb5dbbe90ea03aaf6ebc360019a61e788b0d379ddf6b37bc0a18c8fcef95e9dfe,0x73384157283c92920290d274cd67ec335be22ca7383546b801ff0c4a2b47828038f8c1bbc5aa558d),
    (0x1c54c7f253ede0bdcc7b352297d573900c0b26882b55744e9ada2d693f25dfabc459831cb989e44e,0x1ff90adedcd321e4e614c4f1754b08d7a49aa3641d7567637be181864263531a1514e5349946b87,0x6bc5beb2529aad3ea994cb2394c0a33c3bcd14feb39df0fc180b72fcecef897e3a07f2920d6ec208,0x21bfa2a9a382cdc985bb1d6c9c3ce6de6bc15e817be3ae687f3c6e76866ac3eb0f0f9b2a2955b3),
    (0x21bfa2a9a382cdc985bb1d6c9c3ce6de6bc15e817be3ae687f3c6e76865d002b17c1c15c8955b3,0xc104ee2b5885a54242d697f9f35ced4c7b903e84f106774a7dd259b97589c09aa7852df833c5a,0x103d85e5ddb7f776e3a606d84c00d8e7ae5a141636db2ca5073e4985d204d982e091a3662b4ec,0x17b051513ccacb20934d3bee415a26fac3ddc9cce51a221a476bd3fd640f7382c13c049551),
    (0x149f0a102693c7e0a2520e5c7a7da5794f594fceb8fdcbba4f8d104540861ca22a7b7ad9ac,0x1df5d9c46f066fee073fd5090105f7bc9b0a41b071205939cf84eb592f28845634d03fad1,0xe82551d96038f4e4d5cb123fafd72894223b39c12515004569d5d4858aefbf608bbc30114,0x128ff3e21eb11090e6e5b5bfcfc71845c1c1f9cc7ad69740da28253a7d0d9183),
    (0x128ff3e21eb11090e6e5b5bfcfc71845c1c1f9cc7ad69740da28253a79f92de0,0x393e09619f692da21efeba8dd912cce212ce36419141d362ad8f30291863699,0xcc1e142a04e9e0f04b0252e0cc8a654341ccecb8fa4a9fd89edf1ace2ab764d,0x3ab84a76fb5471402e55cdcdb44a31dcfec14f7a3333cd83bff0dddf285),
    (0xca200000,0x3e46db88227757d1b0de2423c96a0e00ff40b08e57c77d1c964e098f2e,0x24e73df9b9879c5b8b377b648464b27f105cf65827f9012893ae40a9c04,0x348888a926e3b15495e247a2d931bff73d4574d279f1db07431),
    (0x27210948b7b3627f6e5b89cce662775b0798a37bd750782e380,0x3234b10f7758703fb7384db4747d467cb0acc7dc3e4266ba44c,0xf892815c20d677a8a39669e1997f7055a0ecc9e37a89175d35,0x9ec869cf194760140212ccb7c6b198ac8864f784725),
    (0,0x1709be311b47e75b8383a35149346480547246e7cc1,0x70b46cbf4cf508e2dd5f1bfd2d87349bc536b258c31,0x30fff436e22be5deddf1285b6a22b6bb9d4faef),
    (0x30fff436e22be5deddf04c1f6aadd91ec34faef,0x277fb170e89bd73003244f2348bf18cfe8a7199,0x148a813021be9ab29be154b4ace2879a93add44,0x3a2422aa220537e94c2eee3b4b1e10f07e9d),
    (0x9a259b1aa9f46c52d43c2c87a549b66dfb2,0x2ffaf17d740579c240a99992e249c44312f7,0x14f54a4f544d7ce2407ac139c33326756a5a,0x20a1b7452daee1b681113bb7ef8847655),
    (0,0x1fb8e348dc5901b748338f5821e7d0aab,0x1ec07d25002df90b6c9209a69ca9d8fe8,0x5d8f8325a9aca12419d4983b3),
    (0,0xe8162e449098d033047d4fc5,0x29c283b2bba760d29f7673458,0x5f0bb1ed5f2973d45923c49),
    (0,0x624f0e611fd87f19c11313,0x333d03a05d248528140c032,0x14861b6cd4151)] (by decide +kernel)
  · exact checked 3 0x19850783070434085021038f047830c38358606830604182dc1af68d82cf03b438310a160828106 [(0,0x4175c512ea7e4d021edcfb9e31b1b9316d0630a39ffde71d90844e3bdf013569a24c96b9d9a5f6a89a4615b038e406c5b818ec22fa1e16136900aa9220f3894c83a,0x125c0bc321028287214031ca3ed6b59351a2418b089f6ae6f02e16308a7c898c45c5644cdd5e800ca13feccf2c9b41a7435afc07945a63343cfbc5271aa2f54c7788,0xc22f2d6ca64ba9defe4e68223046a4823aa9cedbd727ed685394c06fde5ad2f4d58e9cd44aa37c4f29911b376d704a55eb72c920482babf7d25c71b),
    (0x56178616560f65fe55bf628b848a53923b6dda6501ec00ec54ba320f3462466fa0b4c406f1e7ae37142a8d0efca0f346fe3f8eccd04831b720b1222,0x330196a106ab241e4fe6c91fe3abfe5cad24118cd4e7e6d3a657f1f5e8d519b3ccaf3142067684a94b490026581ccf523b9dfcc5bbee6af57eb6051,0x6978d89ad6a717b74d9fc135e0a763cea3065401f65ec5c3605d92a74884471c2ea787ee90f5328f2b67d258e8e160209ff6f7ca5fe59a29bbca9be,0x22794c7bb7cd1803425d11a8653ad3dfec7194092ef1a2f0c6b2fc21791c9fe750db4ca869a36d78f4d0f5d2d8ab185e840f70d2c8d1246e69),
    (0x1930d3c36fed81af17cba4b80371434c6190a62f64b7b278b4f2a39db1e8b552e6375d34ea29e3f803c03b5def161af445a782e6cfb38d2ae6,0xa02de2c0f7b6bf9c032967b8040afde49eccf6942158467bf877f8ace92bbbb41ad1dee3998a08a823b2a4f1a54a6a9d00ea2cd7b8a348573,0x6d21f693256453b3d3145f57935db5818ffb333853c80066eff12b1287c5c6150ddc92a65415221206b2d0debff2dd7736ad1684bb43bdeb1,0xda34086641b22ab4bf32ba09eb990b067d256f246b0c955b4d1110349bde02a3c36c1d3b0d13e3458158a222d2f183843021a090b7db07),
    (0x3b5bc04fe1af1ccb1fe1040bf1712af0e6255fb1fff582d54e5a445c13b447416921acfd3aa56a879bd9781412c827d04f836e26098a65,0x37d2450240a1f303ee5e8d955ddb7a54a3dc51c29cc4a2f6ce94e624ff5e3fffd3589111aa6822dc1df5e1986f5ef15bfd98e08189a5e5,0x50ec5554823a59c38a2ca7deef956445c9af59ec0cedfdf34585ecacdfde12bdfa18445ffa06a393927c648df356df90ace0818148b489,0x2df001c4af83d318940aade72420383742c48330168962cfda546f312b2f92e2c1ae3949f9d96358f01835d3b9fb25b6104c309830fa7),
    (0x2418a74aae4e03e0c6bdb63ade0f269ec758641371d92151d555168092ad3b9d8dd98b75e415192b737f625f47f83ad7f8f7c8eb18a6d,0x2cef6d279fb5f3351d48b6a9a7e590e6d8b2c4d15ab46961954873b7108b94dc7c3eeda38e8f69cb6b450fc45acf4053d62029c3a8f3a,0x2172a7e2823e20bb6f6b99cf420e68101b97547562a3dca9456b231e8662159c13f8a22b73d4ecf74ded61243df5f077cee4920906586,0x304446f9b03e2f53215ea9b4fc2d1c408cb618f861dad3ccf77e1b0e89227d9c5188b3524e7e53985f1e369aa50baf560157),
    (0x304446f9b03e2f53215ea9b4fc2d1c408cb618f861dad3ccf77e1b0e89227d9c5188b3524e7e53985f1e369aa50ae5360157,0x47ede799b953e93b3d6dfb231d431515b62be07ba49272bfcc72891016669e11dd41b18056bfd359eb5f5498855b1a83314,0x186e0c9cf9d05e5ed7544bf1609339bc66ecae847639af0a8b3ee0a1eab75c145ae8230006a222f07a1d34f2ee91d18ae87a,0x23c6df77991d6ae59ddf1481ac08e0622fb18bc71596bed335f4acdebeb66b26a3b8a2dc001d52f787f),
    (0x23c6df77991d6ae59ddf1481ac08e0622fb18bc71596bed335f4acdebeb66b26a3b8a2dc0010b0f787f,0x80472835ab1f233b1ebebfc26cba575b64c3fe352c8f569d3e1631e0169ff7386f5160b133f18dccfa,0x8f9a849836f763624fcb0fc1ea20c44fe7c625faeea935cefd9b8d0760fa67957370bb23272dbb07c5,0x425b94c6fa3b3806d00b2de94dfcc9cce874f9545300abcc3d5eed8eb94f740436a5c1fd2375),
    (0x1d20bb254dbc9c1ab3577b6186eca5e5778041cb1bc97d906871662bf972eb79cffa9fdd6ab2,0xf4da4a935eb0720594cf4bb0b17306f03516900e6c98c009d6e97f335589b5a1439b576bfce,0x1403450a1293d0fd1dbe5b6f9860f3ae463035e67727e3288f7841127bde87435d01f5540c93,0x3e72fbfe5422b63a7adb618c3e2789daa8edf82de775f15d06423d85d95121f6283e4f),
    (0x3e72fbfe5422b63a7adb618c3e2789daa8edf82de775f15d06423d85d951212c083e4f,0x30ce46abd05594990b5af29752ca53a249c9e99baad8776156559ca974c9f44f89a438,0x293273cb370b18be9655e4fa487ee884f0799e6cd656bf9afe8674cc7cd6278979dc42,0xb93e87096e0db6f5ad93516a89c8357ffa048b56720d16e264121e01040f),
    (0x45ef8a42c4a0d1551ee7620cc7c4a657e9a16faeb87c4113e4b598f73e4,0x721a0a7057a4321cb227d8901c356673b4bec6f1fd0a50544f602df93af,0x1cbeee9d0afce7a7e57d8ea534d4bb595bf6cd59960802ff3cfb3c5e1a8d,0x5714f3c472f0ce7088eb9f1d41dfb4ddfe0d0af67a0077f9138dfcb5),
    (0,0x1b765abea26ae282e00188fd77de841dc8db2b73cc68087dcc76bbcd,0x502deab48e75b05292a987d0b4997a433f24b69b8abae21dff0cc9e9,0xd446bcd7a3347cde65e5be6b3695bdbe547bfd797df6517a8e5),
    (0x223d1600000,0x49d9fa2804cf4d8a4e5fb23defd2c49fb8e1754a5a1da234441,0x6143aa57da6be085a53379463ccee4bdb0eb1b95100af6923cb,0x1e533f8c85077f8d7c45645874caaecf1714a1f0e834c87b7b),
    (0x1e533f8c85077f8d7c45645874caaecf1714a1eec463687b7b,0xcdcf55f2f89a2cbdb6cb4b4400d9a74bed6a4e0aaa5315ea8,0x1cbde619f8433e4839eb733967b55bcf22ff1aa3cc99db742,0x1605c120892445a9d109362ecdb6be54db2c773fb15),
    (0,0x44d0680c3de687b47cc1975c4517c98dc9739170f,0x8e18a6f8d4801be90664c6858bb34c69559a360975,0xfe73caae076092c1e9293f801a45f0065af),
    (0,0x1eea3e76546861682226206b3a34fb486f0,0xf9375323dd686030e1200474c5220b4acde,0x3cc3c56a83ac13c3542ad1a490e38b9a67),
    (0x3cc3c56a83ac13c3542ad1a26d122b9a67,0x2fcb2e21fa7c4500aca08e74effb1180ac,0x2a8285261f08bcf7bc7d7c42e5c488dea1,0x867336b9226132e6d8a661),
    (0,0x2e8e1e08f12ee76818398,0x299cf69373d526f0ed03c8,0x2ca2f90a6a5d)] (by decide +kernel)
  · exact checked 1 0xf14e381fa3180c70e1e0818102 [(0xc23a4579f5058215efd6f2f264118eb7693165161617dbecb52efd6be86e16f463aafd4ed67b8ab45c815cc393cd462aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa4,0x4a8a91342bd1d3409d981f80a85ae87408589a944284290fe2f2f60c99cd87292d6de0fd94deeb0429839f760b0ceea1d11580a7f507b796fa367cb30d033476503b,0x7ba6004b060a220989f6a03a5f63e45610cae48b7f59fe90063f7d5dd97a96c832dbb261331308f9671e2f9a1718a0ed0b338cdcc3942b51a203944cddbd1e667d07,0xd5dc25b60c775097155bacf956f3eb4c8561f7ccbad13302b740bc41b36d9ccfe886d69119e6a70ef4db50e1eea982270b66aaf9879e404cf3fc733eb3d),
    (0xd5dc25b60c775097155bacf956f3eb4c8561f7ccbad13302b740bc41b36d9ccfe886d69119e6a70ef4db50e1eea982270b66aaf9879e404cf3fc733eb3c,0x8297c9536638a0aebb77e626d74e7fa7578a01520e269e8d83acbdfdb418009dfb9a2969ac1a21bae35c044ff4117a6d6421e556714bb9b759dea76332a,0x49301808f96204cc9fbbeea6ebdbad773cf191ea9da67e3fa52d1dee8084f35405c68a50f6a204b084c87c45ede54b7abee0929f4e51b879931d734b7ec,0x1abb84b6c18eea12e2ab759f2ade7d6990ac3ef9975a266056e81788366db441aa15d1b044e820055cb511ce0850087ede1e4449094f62df227150adca5),
    (0x31463a3,0xaa9ed98856ec48778e9568816103077d255e89c4438c005c5d5f23367a57c9caf6dbda85c67f90b783cba93bcda1e14382be2dcb11730dd77ff52c7e5e,0x17987843ca5d16ddace139f72aafeb94dc1caf202124abf85f1fef6ff55c954c7e39ecb9d9d17ed3cc7dd0782372296db41c22c82685b8c78fb02dc43f0,0xe295479b66566ad6e68de4b0c3f4ca266dcc50d6ca6f3168fc6d608da7b8abe3c606be2c1e9288c249d718ea2c6ad354e346275ae21e7cb00c32df7),
    (0xe295479b66566ad6e68de4b0c3f4ca266dcc50d6ca6f3168fc6d608da7b8abe3c606be2c1e9288c249d718ea2c6ad354e346275ae21e7ca36a32df7,0x8c951e304704fc3d2d28f69f571404f5d313df366338efe57ee77aad4d29ee7a1fec6ee0bf49709fbc883b514c0c725ce694dee410dfd6b844647e0,0xdf78ac9b5cb41480ee259261aa5c3bf0a04f23bf96f25c5e0d0ecf6a795f0c4482f07d0e423d8f2606a016365ef2443b621ffa9625f0b96cf8cc63c,0x244cfbf063468e41d011886756399b4b6a5211885bbfaaef455b6a2f81f46c9052e29ff4e299f72ced6266545753e9833f4102ef0bb20ff59),
    (0x244cfbf063468e41d011886756399b4b6a5211885bbfaaef455b6a2f81f46c9052e29ff4e299f72ced6266545753e9833f4102ef0b80c9bb6,0x1b6b3cce1f74900b120ece29ee775eb72557dfee4f1123fae90b09a3d5bc8bee83d2159e0c9cacc74507b2c6fba6b70807a6d51c0973f92a2,0x1e3bf49c98aa932503ec00c0ffcc218d10a518f4ff5ba6cb1465d7fd850bdd7d5d9006a7682a1338a7b56d1d8cbe43b278b2d738641e9bbfa,0x15ba6ca8984238eb7c96b3ec9de5eb8b66ff4ea89beaaeddb5f8b2e3de1587674521fd10ff3c7e55a371deff57880cfc6c717f50f),
    (0,0x24b39fd23e0f11b032a7d26b241a2870322c703670561daeeff2065f326dfaf1bdaf5ede42e8e85732f1b12804b5422036bb269e,0xc1fae8ee1a36d8cc63323034f55e5dfea546f3243ff77872cba16668a2e4f76d7cfc65286d8e75d1aaddc5c143d30e42966bd4ce,0xad23f1df98babd64982558510bf28e7ca7960cbe0ebf7a1286bece5d316634474dd90ed4431d9ac6bc62ddf8f3a3d2ce47),
    (0,0x1e0959da4d1514ea7c5cac7a8448feeec7cd2cd1438e6bc3c6dde02b1bb87ef478c7a051a99d3737acc7dac028809a18c1,0x331cfd54244ac341cbbbb0d48ebfc852bf2e3baeaab7092d2f8ba9efdc5fcceb9ffb9c9c860bf1a9845657114852dab9b9,0x42f12393fea0c735a8e96898f8520e6212f18b58b94f65fd4da1daf7d96b18ee8be202fb4b6d5841e3c4dcb43b),
    (0,0x16368c869260fb2069f43297a3f88c4a9dd5326685c83cfcabeefcda96d0b1849dd23b38b1fc209fca1d10adff,0x360f0961ca29c27bdc2e26939981bef11f4188a41520e91fbd8187ae7b40ee4c4ea19bb662bf1807f783b710e5,0x42935947b3f32107ca83e43dc4acc137cd2b38f6b4f2b58d08166bdeadb7c23c58aac5282ed05a2af31),
    (0x42935947b3f32107ca83e43dc4acc137cd2b38f6b4f2b58d08166bdeadb7c23c58aac5282ec3b82af31,0x18fdc4748a1883b9a6fbd5dd0a917003033e5186872711a555045ac76e6a5d8df70ab5d353609c67480,0x3170f638a3f30b83953132730841010ba65bc9bc2fd0165b05d80c000302d3176835bc415e2b2fe8144,0x572096f3a5995c3426b800771f45294eaf0bc11a5994ff58a995344a4191),
    (0x16ad44e209cc138e241acc8d2015486f237eb26a7f8dd621e7d9f36b3ab9,0x26639ee5990ad1e72203f6473388aeabb811f693311ccd9e217f0546d13e,0x53cd563218b84e5fc7d1d28c96c7d5f66069080a4e9e8bea130a393bb4a2,0x1e5caa34ba9a0cbf4a557bfce18e61bce63c4cf2467e9e6072c2415),
    (0x71b9f85c0ca10270b5e4b8fc8adfd212f313c71bce12fc40246d90,0x114cd47c6f6325b0925d7c8d007bd73ff5a513e186f95847431477d,0x16a2d6708599a891fe203c76f47141613e4f7717ddd8c7f7a33e003,0x8ce8b1afd6776b2ac58972d6f17c6251bb4f12f71),
    (0,0x5a702fcda86e233c16b866566ffda3487dfbefff,0x27149ddbfc7c1510e1d0227f937862a1e40164fe7,0x2d6e9c38e337982fc3ceeb081608494cd3),
    (0,0x15ef39a7751df0f47dee079d3c9c1f0e5,0x1b615a0a28db3519eea0778c5a534f55fe,0x19097b36f5c8bcda0ba9349b271),
    (0,0x88a4384b1b8b5f859ce4203e5,0x74cd7eb64f6a8af39bcdcde20d,0x88baec89b5489eab1d),
    (0,0x670bb8eb93e3f2069,0x41f58c3a59bfe629b2,0x33d316d703)] (by decide +kernel)
  · exact checked 3 0x307120c30e17060c08102583a598b2a0e7f160cc28310a0d060e08681070ea0729e26ad17441640e085810a [(0,0x68f178eed2bd9b10f480755f47eaf8f40e56d59b2b616a6a67888022e5ca128f1f299bdf7d304d1f5e8f5c0c153a9eda99ce847a65f810c12e50fe704d9052a84b4f,0x360cee21a8c39a9db0a87af2e8ecb2424c08ce099d2f9184e469aeabd6e81e6daf26ad815fd3b9ba1296fa935641359e82d033c6cb02724d6062f3ebc2febead3ade,0x6e7452f0f6113fd58021fab92ac87280aaa612a7f83d648df16ed1078b1883a9fcfd5b236f9ff50aa0cfd347cac11db710239a5150a8d2fe82b6553b93ebad),
    (0x3dddb08d7fb5345e96c8b07ba0dfd581d1f2678a4e269888506d5ea0ee62a44450922bd0527cd50c4691cbc60951636e93980a788d01f4c6fbfafffae1f1ee,0x2a6214c9eb65916cfeb6c870aacfa1178d2baf3952f82aef9808ca8854139651eaa3f8aac6c9166d38a6c3199ecc278adebc90d9764c2f9367358d845bb6d5,0x31b7ae89a1f6f90121f87da1ea7365248f50888839c757b915062c9f7345270ea02ae9b4d66305d3ebc62f0e2a3b4295db9051ada166e083231e89a8ed9943,0x21f92aadee1ea3f6156c9b352c9cba21ef8e67e721485b1e51d6a1403fe7862df08a5b3aabeb27df93dc1d03a7f305daac912f29ecdeaa32f40945f),
    (0x21f92aadee1ea3f6156c9b352c9cba21ef8e67e721485b1e51d6a1403fe7862df08a5b3aabeb27df93dc1d03a7f305daac912f29ecde87f5de0945f,0x1dab6e8ffe2ba2f2d9f121be4c5c8d0951e0c5bbf02d15222f70a373652d12137b3469f34fe965cfe6e8bae252787e93aa5b326603f3b57a2bbf042,0x8ff26092b3db7ab237e1bbf6e9f32a900dfe05f902e660ee673c10ea2f87f42ee58f1caca5ea3ab5c44b88b00316d28b209995aab5449a091207cb,0x6b4a26118b229711d4bb735539caa2a9effe1fab249e3cc5993f5fbb4f99bc9479e7d9323a2581eb3de5e890400cb4b412b872fe04bc32772d4d),
    (0x3cf881177d7a22a95446aeae6e6f07185779e3eed025e87f1de0b76c3224345678ed19e308cadf0f6d13e018e6accb03937401af9a9a7676b12b,0x3aec30798ce23761367f505156469a67cef887b420afd6c34a667315d81174a061224bf5047f854598e6af586386e9c57791323fcb6070a8119,0x47c231072592a77cb17f34eeacea284a38eaebde677d7c6b54056be33ca230284af7aee2c1e5d1791c95ec528a759e40db3a4fb2a2f307248c7d,0x28df4b7465c408c9d722d69a5f289f7db0c2553501c2604b46920c1697c50e96eb3ac86636d761daa1479964bea6167323f2caea97f57304b27),
    (0x1e030c3a5ee95f54c3a9174daaaf8aaf6427d61de21171be3945650d6df1685b7f020bfa2b1d56e5e881e38900d3a253072a85da664a0f4344,0x1c023aae3a02223fbf5f46083c41f6c270e8e8358dd1beb61fc5fbb52fa1aa43375b9b7d3c8bb8d8871de5a698c81fb2de5206d59c1bcaae22e,0x26887c7d4fc16fef4a3a9280990f3bef0c9997772e492bc55a991eae87e0e865e595d923124986c34b0c25e4d1d069c680dbdac6f8eea299025,0xc5ffc3911a0b8cb5c33b789d870737dd35450cc5a43b1c580ea5e65885b0514019cf338267d74360dad309380e63eafcbcf18763380f1),
    (0x828b6a5c7e2f04509d5dbf331e7af69ad2a197fab714c8862d70d8123a74d71fbb2203bc747588d870c8a6261f4d9cc7bf7006b5ead2a,0x33918e7343dc25b8fb666537283e8cb3b90dd4a14f75855bb883c1ac3be9125b29b5c2b2f5874511e4b699eae050558a9d71651dae2ca,0x1165f5dc00b11598b3305033b996676769a0450a9f9646f82c8d8414996cbe2b5f39708dc40afa78d29c32049ab5ec77ebe39e7ea28b2,0x57d452cef6e6de73181de96f34f461d074d12e58f586b08e6fd92269f17d31b3407db22001822f6a73a92d7c4e3624216c9c03a7),
    (0x57d452cef6e6de73181de96f34f461d074d12e58f586b08e6fd92269f17d31b3407db22001822f6a73a92d7c4e362420a27c03a7,0x53f7a1867fbabcde6cf09bcb584730be9dbd8165e8d576b337b8c303d3f058288aced931069d7e9834a974310ac11e3ebcab25f3,0x5167c147a195acf0469b0d21d545f754e0407162183619d16276257b821d97685643aa4f8c0161b6da58958ba96bb9a6e0bb5365,0x16f59fe3383c0cec2bbf62a38c4f2c0743e76c14d497cdd7a2c5ec1a1f1d2baa0abd29bbcc378150ecbec99ceaaa67cff1),
    (0x16f59fe3383c0cec2bbf62a38c4f2c0743e76c14d497cdd7a2c5ec1a1f1d2baa0abd29bbcc378150ecbec99ceaa16eeff1,0xdb2791ea5f56364a0c82f8318dc1849c8291570451dfc78dcd21f7d0f591296609a966f63cea6c2fc6ada0c6a2b3952b0,0x11c36b16cfd686058a862024989b950d00e3dd6c85f7fa89a4ef46111a46a862ec9188824bc34fcf54c145eeff2d7dada9,0xa34470fa73722301371812c3e5c139173834c7b09270626f0ca19c938fe838e8cf5b40c63bf858b010060773ba017719),
    (0x53595bec6618cb6a3bf9fba64c011801a968817e26cace16e7298370dd8d7ad9422e40b82fccf0cd189141790bb8b569,0x3087adc8f82247687a1936f2fe1dbb0624ec66ae95203bf1bc63ab8ee8898a8f0652f0b7c46cac7a37ffdb358cd8c1fb,0x54eccae3f1698da2fe6bd53dbf18d3b6bb780074048c12f18f61b97f9f202d4307fc6ed08805670edb133bd801036c80,0x1752eb917e34e06de34c94f769f70827e3754119397dc4eb3bc0a1a4100ce62823f9a4ce730f9effe6f5e2347cf7dda5),
    (0x14f48a272f7b9216794c3ae8782f8dc7e3de074072bdc1ce542b301b415a4b4a366df85af3f047c6c60495ffb0198c38,0x324d93fcc74a7504690b1217eaef783bf8e61f96fb72ef5bf6a89d1535c6aba26531687ed4795f96aa853b529a326e1,0xc7dbe85301754e1c157a230d730cd8266645c0c99570450e148349c278e2e8ecc1b27f7c1432b4aef3a7971a5a75c51,0x16b60e08cfebafc2df39b88a22be84ff86dcbc2518e4e08697773b81fb1ff2394af2a23b2b330264abac6e7),
    (0,0x1063cd7f3c9784db063911b39728072e107f463b8648a7d332238890e3c0013b7bfac20311de131b33993a0,0xff79a65c8cfe53f3e4db8e07ba02662c0a461c9b64d1a178fc04624298658cdc4a164fe2e00142516f13c5,0x5a7818892dedf23a1f25ca01e8f29242b493144ecfce2812ef27e66d3aa9037745e7bc3320ca928dbe1),
    (0,0x1e6ad0105d08b296e5985f907ebf3eb29914b3e47087d0fbdbda8625a88e01b0165c5261956f9a089d1,0x11ce9ba403b9f8fb128d2856d328e16b6590f27d42e9f7c82fbf0aecaa6d8fc4341c0b39524b76e568d,0x27912b3d1ea337d536be7022a3a619c842b01108452ec6c16ca2f722b211ae0d0985764d),
    (0,0x167b789b86f9a61b89970999ecdaecfb1ed526c0ddd5f8a1d67eb8904a266f1956a76e7c,0x11761b21bd10a150d91d3b5f0b0741993cd28a79ec505c6d13aec8801ae278c58a9a9d01,0x7e5c1668cf83ef8863594c1e8981b684c7a3182edc97be5d459dadb99c7333c2e7),
    (0,0x65b05c02c36d2a2a76f7c1c2e4e293c48600d01a8f75270944d397c48f0cc9e5ae,0x363694b92837ff45762e9b9cf9d11452acea33292f56974931708c86b60b900326,0x7802f1557b5c00c2a2ad8873ea8b9763d8782d9470d0e4b929156daf4eb),
    (0x7802f1557b5c00c2a2ad8873ea8b9763d8782d9470d0e4b92914de214eb,0x695df13511437eb8d544daa43e4baf6a058b615d5bfd3890915927c0979,0x55014a8f2b80ca063d9b3b2c2640b27cd08d895d0214b35180fe0996e2f,0x3c0de78bad98f10b38a97f51511b98ff0a145ae958d1fa98b6734a3),
    (0x3c0de78bad98f10b38a97f51511b98ff0a145ae958d1fa9826e54a3,0x22d74b11ba7d00c32330101c583293b8a0131f08f2c5ba0c410ca01,0xcc84a12a2fdfbc06bd6ff2b7a600b4da03bb1164fb89897e6949c0,0x3da974ac0222b1db8ca0f93497bdbce94af115d299e9310189),
    (0x39bc877edefb12157fd753084049c7c53911dcd1113443969c,0x21733dd308c73dc5a5239fb083a4b1c54b3c624cb33031afb,0x103e5fa4431dcf7846a707f0c81c3ed56b4085860da5c36cc0,0x1339ce544673eca34653a9a47817a1a8c8f212ec3b9f9),
    (0x11de4e28ce1b61521f062037cb6e51964e140e3b9be0e,0x7100a8d9278066253700e0eba6e64bc57b5480c57591,0x5830c96ab52b844079251e2009df0867cf93a8084f9f,0x79d71a3e9e917a623a045bfff99a33db725ea89),
    (0,0x43d71a517a925ae10fee4a6604951f785e99a67,0x565f4bc3330954dae302ceaa1a4e8c9218c65ac,0xc36e598cd5364e1e3fb665d27b0f),
    (0xc36e598cd5364e1e3fb662be176c,0x8bf11dff75c4fc9b0fa7cd7d5cb9,0xbf93cfb583cef8a2048e20cca5cd,0xc52a99990a59f2645bc5b3),
    (0,0x154dd768a4b1528c85ebda,0x3a3a80521a220dee1c3f5d,0x12fb4e80e8b9861)] (by decide +kernel)
  · exact checked 2 0x3994583c18341838212042c1601a7db44b0367c58391120d060e083810d [(0,0x3777ff30ea68202eb3502f867fa435b8099ff7660ab73144482707e7e70bcce8327196680e54f22ce227a1bdbae97f7f17a04d0aa669731533d54467fbf0f703af1fae,0x3b764547b5456be10b0e03aa8afc3938682c0c3d6f10022638b2456e7a5452b10ab2a2b051fc650366765d5fc04f42e2a346816e8723e0dfb7e76751ffe5bd6ebf40fd,0x1c0d92ed735751e9a4e9c961364ed1f09ca4674eb640ba4cc1d0f9f9b667b37f2dfd201986b9fd3ae9a1d7715bf5ff62580f832729c8b3e2e7f72237d49),
    (0,0x1405853e541aa2763690e2871fd1f48e3455bf567526ff9f5a25a53d83d0146b90a23ff3d2c2e5fa517e19d82f46c761b4dfbc67b0fde35c5c8c4ee2572,0x1e6c21cb76d95905d5ef17eabf7020d4f976fa7e6a73afa17b08cff546a963d228ff7acb8a8877f9bbd519bbdf26c901daf46eaea97daf48c1988c0933,0x155face5ad3656ca654468ab97177b61fd7111c210f45d2e4a86d6d6a35b34fbbd9ad646a061938fb0de1dc2627ad81bd286a02fe574a2b528815dafbf),
    (0x155face5ad3656ca654468ab97177b61fd7111c210f45d2e4a86d6d6a35b34fbbd9ad646a061938fb0de1dc2627ad81bd286a02fe574a2b5287e494c1c,0x10140fc25bdae335f2714d265829cb393f8e9aa2f4a1b386f76b7d7dd0b2870a22dbfb72b879f5d98ce50da78a7a01b24bee953ec03969206d7767312d,0x13f58e59635ddb6077ae7322102bac0eba5dad9e673af80790c18e76446edbeb5699e958c0e4d343bfd266f09c6cc32bd98b7838085370922d961751c7,0x664638edb474769fcca4a5e61d2631ae9b3c251f6b7230b7398c63b67e1dc86bc5238b7ee3ac7cd8184d674573db5572411c7700dc2f7e33c70337d),
    (0x2f5e64696610a077b9208b39b4cb1ecfcd247da80dac035e422c65fc311a3c476ce635e527439280603237196a2392db01799eb77a19c2e1386613c,0x38abaee97dbc1e8b3ddfdc56e7ad678f90425fa126ac322799ffc77c8710a34a2109298ae03cd50522d38e77b49bff3a2bb0eb945ec6cdb75d1884d,0x1949ac3bf87689c7f7c96665990e258393159fd17491f3caf1115269f08c60ea58f484819f3c0c973b162da1d36599469db2eb33ad47e2077a1cf79,0x226a948b8d67364dd5a5dd79441bfee22ba8383d0caf62c1106bd07499256980edcbb85f15b70e210ec4000a8f3284c3baaa49c3f04e934eeb59),
    (0xad987c26b6a7d81d674efc8e3dab5fdb8f86c5272144f75cfcdc39a87bb0469e470ae417943bc038f2f7afdf3defd39b1c592a426e75388d0d1,0x163ad887026492ee4b675265f15faf73edb29c42fca25b629b0098f0f5d62f5d585f3663a9bd14c79cfba76083299bec8b11be76bcf681534b60,0x1923f1963de0f4a1a29a524f68686211a1b5221e520ecc1f2d67f6a167c53df6d879884ec5ceecb2ff75f8a0f95aaa704ace43df8328389bc1d4,0x44d529171ace6c9bab4bbaf28837fdc45750707a195ec58220d7a0e93210c41e0eaf3c7a129c0000919fbf2efe8eb50a34d058928fcfb308c67),
    (0x1faaab40ddd4e8d8c7ba1647c8850f097822f6815487c0bbf4934bc07b7a756a79cf2f3bac58c01d96df14d3dd04270d94fcaff75a5928039b3,0x2cef9668823cf901d72788344f95c1ec1d64dfc7fc0c2305c62ec722968ca74f17d28385f819c931ce46f41d4adfb9b300031825b043615bc36,0x403d3e17290d37ae3379d6476bf0aab25412884bfc58b68949ffcd5dab95aa8037059900d45a4b03edd4b97cecca1cf6e8d70f759dc8e55c4c4,0x91a1220accd03c86b475e89db010e83bf616162a86128ed3d777cf2682c07f3801c51220fc9f0ed889ea852a491868c539164b651e868c3bb),
    (0x73c245b0e6aa1e80ac4a2f0ae54d842d131efad64988003b1b7f5d620a883c8eb7370d2e2ae9021bbbda2fa606cb1e40b32b5b973e6dcdc7f,0x74f3f59e5c0c7cd6c7eeff884e1bc9e4f30a51c16a6a834fb3e65da91d1c5a347d386bc52bf995107f111b053e3ba0293e1c6e74b6cfd2cee,0x492a22095328d23fb320e01f6891460c8c10622fe28fa125b6a180f195329752692f51b7e2e4bb29164a5ec88428d5aa23571a2db8bba77a0,0x8172c8ed27d58b226785408c2ab9b1fc68f73025cc824611a31529e9a07d2d2e9daa9a47ad1cdb2185b1b6f924b75f6deac6022102f8fa47),
    (0x1208debcc9fa544622cf75d72864f5d27a4c7c8fe930225eba8969d986f5fa4bd250158f6aa8ff840e575d30d610fbfe00aa9f25c382bc00,0x322f56dbd88fa9da32c2c620eef3e60a1b98a9d6dcbe76d85ee26cf3292e949b51e231677af76b13acb90998cddc2ed80aec1a352dc4ee7e,0x66f7434c7594ea0a46fdf3ebd9161f86345e0c7ec6921ef860e9cd2b9ddea3b0f9f090358e81fbca6d9c0eaa32748e3871863380184601e5,0xed8cafcd7c07e9173edaf82abf33b872be6ae01e155b686b04f8bd4bed20237a5db41b145db44372a527f66df65b6870ba6623),
    (0xed8cafcd7c07e9173edaf82abf33b872be6ae01e155b686b04f8bd4bed20237a5db41b1435e15636c20932d3842fa933ba6623,0x3096b70bc06161bc83a559d6ebc2c70bdb35b1d9572c3f4b6bbb58777865c0b03fccf68350650457f420598343482de7129009,0x2dfb3c1e8047dc22ded5b8f8f45dc78d8b41465791c96a14807f3035cb661e497d9e0e207c4cce19fabaf96992cc4a0402d509,0x1293a79ffe2737a511c8c9625ee31aa52d6e173cd820dc31ee7c60479b4dab82c5a615d72dcbfa890b8a7190c0f149d),
    (0xf70a1eb4907b8ecc1c4c148b0e3dde238dc6b047e731591fcd37d14031ce1cc5b8f0cbb8f805c08bd6cda1f3d324af,0xc84c4bf7ef768ad00db55615b963ef53f8227c69cce54a40bf08b01c81fea9832ad4c2f39d59f4b9144a2a6bca8fdc,0x11dea29a62df8ee20e717dd78dabe6b571dc7cc2ae1d8dbb55ba4c7a8248cf6c12760707ff6194bb9d3508dea8db827,0x3324f44ba93b69e52aa5d1bee940fe0aa138f0def50087310feb4f0fa90d1362f04cd2840da5c02b1ef8d1f),
    (0x4bfcb8ce1f9f019c7fa5b6294f7ecba806377bce5714a3cacd492cf8191abe216985f8ac468a6efa3dd928,0xd66ace2e9cc7b2bed0050b61febb63ce81c4742666a70f21bb63cf38ab01d37d17c1d361c714412b97e0e,0x24a1836245cc02fab660414828865400cc1f06930bd47a71f2b5fabcfc65510ed89bb13163bcf8dc6aa1178,0x3fde2e0d4c1a2a5ccb6d701362a002ceb754dd746099fba02d4eccd4b0e9276b70565e2a8c0224f5),
    (0x223d1600000,0x84c5f6544ed93b55a60e4797bc9bc1c22a5e3e5bc8eb041e26c2276cf0341e08b131411d829b752,0x2c704afadcbdcd216afbaa481fa288072ca59153bfd6d09b7072e0835b667c56af1d93b2d489560,0x50de8b14c9bb3f589191795bc68585cb31fad72633686002837c95e32ea8722b2cc2116e7f),
    (0,0x3d008fab975901e13171c5f1be194e154fe4b5b31672fcc30d9c70c33eb377947efe304938,0x2e134ca2fae6f8f9adecb4c9e678295854a16430e5cd335f41867d41fb6230a41e64772d7b,0xcda829be2f9c3a0e093e53abaaf5b04eccbf7ed2552dd2642e5bea061cb321daf1cf),
    (0,0x879a2baf318b6590c096f6b1b087ad421702141a1141ce29fb9728612edc868ee039,0x530a17d561af0d37f518983942d84eddf4c08717ca0804322132806d6a1855f5c2f1,0x14d591c0cdd068c17f77ace552a95a17958fe3cc09f425b3183126458374424167),
    (0x14d591c0cdd068c17f77ace552a95a17958fe3cc09f425b31831264583712dddc4,0x5d5732c76e2c61ab8f8a48f8e76703971edfacf25dadfdaaac31df55ef6bc399a,0x5f6609ab08b02d394bd13bda367375358613a07ee309def9f2a94fb66e36ae48f,0x3d53d20405b5392425112a779d2123afa6fd0bbfcd1fa6507c6a1fa78dc82d),
    (0x3d53d20405b5392425112a779d2123afa6fd0bbfcd1fa6507c6a1edd6dc82d,0xfc6efafb212f242448bfb5bcb51328e7bafab35239254a351b5c7ae6802f8,0x1cdb2a176ccddf490fc3b0ddb385db892ef3d7faacf298737ec7baf985e786,0x442adf4bf4d67f02bb3a9bfebcb00e2b249af5d9c8c8b2540a1a047bde9),
    (0,0x244def3b5752f22b8f3dd2824c21edf8fa7e2f4447511317bda4988c729,0x1b1a39856d91b0e351496986bad202d81c4d85df43ae1fcfa8b9678035c,0xdab85c1e58bab8ab56fe39e86257a3b738517deb6b33dea137),
    (0,0x5cdb5019b8281cccecc43aeadc4fb65e097c74792d25506145,0x79e6da6b872e080094e1c48975f25dbf38c8f0000ff84296dc,0xe48bef5c31bf47d004dfe11c6d78f5b1a27552847b62b),
    (0,0x8799be3cc1be99e798726706c2677d1e2745b4df0c3,0x6ae1d37dd9f534dd96e1075995ee195484d9bf1ed2c62,0x1022637a7118f0d7ba3ec127336c150e2b1179f23),
    (0,0x5ae639c64150680805c11e4744e4ff04479f1fe3,0x4e8062746ee7175299f2e20da14e760f69ee35f8,0xf7b56e42208b6564d888ab31416fabb60e1),
    (0,0x20f3bc43b687f5587aa4cc5a2e21b641116,0x9d0c11771ebbd4b724f2a394b2ea8fb5bd9,0x30f0e59e4ea2661e9c6fd),
    (0,0x75d613efd4bb38b63032,0xffc1ae20372b14c038d9,0xad32e004fd89)] (by decide +kernel)
  · exact checked 5 0x1df100f42838206041411c19793200e0818102095078d73240d218181110e906469dae64198e2c2b08140818ad0348e489864cab01b03180e0818102 [(0x208db42c37e8cd225992af0f9f342ded6057f54108ebdf7a54c2158573c7998c44da5e07403900e27a1842ca98f7bc74462057139083214cb5a48660bd056c91d19bc03,0xeafe22823c1c872ddb6623c577ec078bf8bbe6315b8b5478383e15aa37df1b155f4b7f32df3514fe6e528562bd3cf648762f63166bdedb3b33555d417ce198cdded5e3,0x163dbc069673de9d3e43706eacbc2ad10a2faa891ad83e008154ef4e0499a93ac997a5b9e11f36b246baea9ce846823caa06849b897574f68b398eedc202ba7a8a2b727,0x189420cab015cdc441874592f5133c5938987584969476337619acb23e2011e18d64ef0f0680b3dc0f7e2708b3661a91d2018d16736c7818d7704605f1),
    (0,0x15f230db743f184be7d59d8c16cff8bea323ccdc6b8f5e3ebe857d265509102e25067bb74c4f473d10b25a009efac099cb800c7ebd2139a178c5d6a4f4,0x10916d33b7d229921869ec7276997e1f7e7b26a066779a856e551317528c4ebbd51a17c3a62be36ae331a6a4fda695d242514c5bef7cc7e1121fff5971,0xd1d1ceefe58435e570c954c3d87e0f9482ddcdcccca0efacf88d8b9006effda03f16b8762eba40d6c5161cf2e78feff1e4695c4b834a023ef6d727),
    (0,0x11544f588f48dc1f5584c926054865113bdb472a128f2e62295ec3eec71247a73d6024703604222fe5e554284185adc5a5024ca97f553c95c1371c,0x9a9452a27b9c19744496c3a2577008200f685bf0d128d1343274b53466da7f08eb78b309c9b6161ba52c43b5c0669abfa2d51bb3569f62bdd5c96a,0x5452b607313cc4e1a24676761781d53b4849106598910def82d59e917e217c5233db824a2a72834b24460cbfd3996068f7c1dc1025869ae23c1b),
    (0x1ee2cc25ad2ee0d47c91b1536a583448fae89f1aeebad88d13819ff4616e51bce2c42bdb7b22aaaa31db3c893f6f53fc5a35f9b7b3c47de01b26,0x5eca470017716e653940909fd8d78a8ed8f264a8ea0d8ca3a0f2f62db7182db66918376d00e33cc9d7c8858e783c463c8115aa4d664ad360c93,0x29b05010643ea728e1705904aec3c1e7f09bd4a889ed5cd71da4b51e4a9c58bf5a37bda26271f381c8f002740149386ee0b1c8fe9372430d3062,0x7e3cf291811a9a0570b15904a0f246b591a4c6354a347aa9ef48c97580d57e40fd85b3a45acac6741ccf31e9d2291f914c82af575b05e2f625),
    (0,0x552202912d58af98d412e5f0885e8c79adc23534a25ce91910beed310fd98a77fef36fb0403444b1b4b40cd1ff5b2ee8d0b79a4877e96a68c9,0x7d685a0a8280d73edb316b68836da121a47e726360a0aea25898d47d0cd2681b8bf361f35af527ccad936b88758e9c9af9722c97a5771d046f,0x6d210732a8666b86e501b87167c9ec40467f4d5fc3f1b3cfbc46f4e24a539c8471175f487a9916fc8f66717f1308b977d1fef56e21),
    (0x109f1dde8106eb3702c3df9dec9ff7d472cd5fdf43d762017e40fd615d536510d1fab83c4d9a925e71a8d8ebacd9a17ecf8110f3ff,0x6b7f89a7cc3848d496bbbd63283e0deb41ba130a08303d9780c66db11fee9ca160c9747e43ca81e2c493c4c7100f9645baa4352f96,0x6cafd3ac922844da13895d4df22ac87729bd9235e9a661c35d0f9b747a4a52b5d1d7eec30dafa4624620b3bdd1bd0d2b180be96553,0x2f018da8282d5ac8732bede94e1bb58276d0ba902ed199dfc856bad1d15bbc98ab466ac66ad344f1bdff15400e9a00de7e0b51),
    (0xb4e86b8df688cca4214496c3dd307467471382584795a8165a13e12e70e6ea37ed2ead61f1e4b30bd48f6836cd4c5e5fa2917,0x1dc99ac0e45f4b308501a68dd7b873664096413e593863e162e1a0627450ed3967049b43a0eda68970e8be7db552b9747e577b,0xfdc5e771e63777974e6e3ab31671ee3c9f270ad282156bd6fbd43ff2e4a31f7a7453d9c14090ce75dfd8bb0094147f94e7bff,0x6c122ee8ff67f2113ecc7d279113e83bf1fcb63744cb79c57dc15e10feb704b2898e9c3bd8d9be12d60ab7afa8ff),
    (0,0x502d73ec0e0112fc3b07bb9f62469e312d52be571deccef55f1a808f8095cbeee0718c139cc2bc45d8809f1ef72a,0x2eaf0b06abbea59ee1c9044443c3097bf5b401b304fbf75bda66109254cd4211e803e6e7f620e2b33aa24cfd98f2,0x1af05778a55df60bc6ddf8cf48ce5f4786da0a064c798368d5145cacd9948149e18d90f91c949b0f3d565e7337),
    (0x185ddbdeee89295f8895fb57ca2f80562a21b48da1b4fb3f6fd629ebd7971353c304e0e3130a7e90bf17cc301b,0x1651fc7cef553684059bf36b84ed4258be1d51a547f7b09629fc2b2ad836438335370879cd172dc1d0a7e54d57,0xa2c80fec94789cb2b9659eb7466980c041e0b4e029658b3563618462e5c792bf989571c340fd3059049012cce,0x4f74f7a1d3880a1c298d15f1f9e53c2116c99201a373e0e04f4b203089a567eb4426688113eaa25),
    (0,0x494fd9b4b25ed3305fae969d060340c937766e7b7cb15e6960bb006c5436e2096ec23f76a43ac36,0x1a3790e1e76123e1b1435390892f0e8b673fca4ccb95271b0b1cb49ec3927e16b364931cab668f3,0x16687a4a8b5322a6031dd8ece2fe4dbb5aadbdddcf0765782dcc3406f50191a0e1d9d96dd0d9),
    (0,0xc363349c479ae9dfe110541cd7589ee13ec1988b8abd8f86afc4527b6288d4a3945ab166e2a,0x3cfdbe1769ae81a316450c759dac673cfd1de75d5f7f6f47a48d2ad46d81d4c0caaf077c3df,0x57f3c9088a6c79ca33faac7fae8fdabaf7ac9f8abbd06e926502d617009647),
    (0,0x4ec8190f3a1e0d5fdceafb61291cd1f42a6eda09e588e498216406fe589cc,0x3b395bd93d2e19ea6be16a3e2d2c6fe0435436e7ac3e9a7fbe596e6184b757,0x24153ec86d4d52c91be38ef94e2de38ec7b23af38fd03e9c959aa0d3d4fb3),
    (0,0x11f7c54b2cd4486bb10dbe2b58b99de6e190f5c268afafdaf2b4605030b67,0x6353b20362ae693cfe98b8d8c0ac7010e59e8521768d459fe51d49cbe4c,0x47bd4653c7535bda0dc7073f74a267d15e89dbcad93d),
    (0x47bd4653c7535bda0dc7073f74a267d15e89dbcad93c,0x29e960fd6ac226a8d121813f75da678bdd4b3bff76b3,0x1c18a46c8ef7b6e9f5a22ac2c76bf78935c28c64644f,0x9b64fe47545b293e11a5c3ec8511295),
    (0x6bbbeb33556e9e6387df1b44d8a4102,0x3bc0ebd58263d733ae5f39170c542d,0x243ef9f9ce0b5eb5e0d675e24af2c55,0x12f34aaadcca77a456fe5c3051),
    (0,0x5894a4d586b794fa4a00250f2,0xb4a09a50b093a0f93dacb3df1,0x4147569ce65970a47b),
    (0,0x24d2606d8f8a750625,0x2ae915159104ac3768,0x2a7105c3259951b)] (by decide +kernel)
  · exact checked 4 0x3d411a0d8f160dc283418502040ca0c90c377d5087020616a0c90c377d4a40f040c08188b83ed12768da7520d060e0828102 [(0x1da3043b69c7573f77bf7d21e4dba54f71db863a784b5945141926b652489530a1e669e10efa02d49dc34404ed96aa4e462aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa4,0x9fd3e10af9f917800ed96801b2b589c5e0bff82ce34c7ed6c728b6b59b2fc983db552b091d3bcc9e461d897b6c4924d929f3460b082251b5c790a0b8fbe440cb8e637d6,0xf49bff895e92fdfe73763822633700403129a073aef0c669066f496904e761b3482c602ad6e0935f4c89b0a30a58d0e984650019ed9d09efe79b678ec57defd8aa8e98e,0x2501afef08fb32ec68e357b6f044785be5d86980061c82e8aabf5aae83836c612a5525982b955517e054e4cfcba7393a13912d13f5a3d480b3a1614af9),
    (0x210ad1f0833ab416a708211b97feb597f6e57f91f0d1c85e57459e6a18965e210b2571777518b6d3fa95a33a05f73c90f526e5af2035ffd8da1dcafc8e,0x1b334bf598ff8c4ea4cb9ccb3a41554ba1589cf34c6b37be108c5a9103b77622f18731a37944d246c6ada17d5eaee9f050270da1d9b1504dd65fa75728,0x8f78c18e9cc5a4f56670d88a614f5ee3a3c0087a880fa46337c3c5fe812f4250a770b91b1792740d5527fee2136298b67bac9bb83bb4f68cda6f830bf,0xe3964ad99864de3800dba8fdd02d775e5aa218b023082bd96016712157183a5fddc7e61ce1626c5938d13b97c722af9e629be5f003504b8b483b),
    (0xb8d930592934d7ef1aa5e7ad53e4892439b6b2953b562828d2cea507954a2f211aacbe5ddd2d4ea2f7cce5b41e9c41511ad11721a84f942ea015,0x3118b36335eb4c30fc2cd4d79a87c26aba913cbe5db65cbce17f24bd19f2bc7f63252e1e6ed46ecefd5abdd834f5abe5debdfd70486bd92a9456,0x18f5edd2611df30de41de11d2e3d6e74d62e6acc2a68c09143be406a71ed0574a653f6b69439c5d6e849498790afc79fd3675424b17ec7c3d4b8,0x13bcc49ec03e5f3c1e819dab0d1e85d8b71388b9daacbf383d8aa415b910e5cdef0384c52dfd45d48212e07b9b8f7cfd130882ce9e518f),
    (0,0x13625d2cdad0fc35c0192c8ad98c7c6c8a44c9060ef3caee36baf5f17046db528eefd786b24e72cf522c36346a9b8beab4b52c865ec268,0x980bce9a0f21b319283d7a43356d37da5c34ae7f4f1711ea0984a0376d20641e96eb8797ec4a558ce485bcde5d0113be6af58dc58975f,0x2d54a1ad95bb0641af295dfe2650138b1c72c6f1fea272a6c55a866070e829d83073401ddc14dca84fe43543b5e68b048f3396f3),
    (0x13f5f329fc96918d3b9fa3672713b96ab53aaaf046d69b4c68a57d4ff5ae7c225472b114024a2552e50aa5858a1d0bae3bfae1e5,0x2d171e4847c9fef156a95e5b843003742545093f1d617451b7b633302183f5461f2d9852769a3eaa228e1da42ea924d2a934f071,0x10ca9085c6ebb31323761a999e0d99fc0eba2a0da6f1ffbe0bf46ca61159830656f655640c6893b32266b8480b83fe3661edb342,0x6ca94b1ab2f92d604da67c865293476826ec0e6a9261736d037f84bd8668c05fe7aeaeb748d1b4a0cd4ce03eeef88739d),
    (0x10a6f5d095abc0f8d126a03b562cce1cb770e9a2d06db84ac1ac8ca2a0ef258bbf613e0c0aad47cea280491ed66d69fd,0x3cc5a4b7dc71034920824f16d1c0b7c45c9dc58579716c9c079b121a1c126bb1018ab48644e5937ff9077b32401bba7bf,0x6a4d832ea101b40a5eed59e2de37c34aafb3bf35ab1c53ff15adceaa663e817570c723e95655aa406660144e58cdf0911,0xf9d90f81abe6a829da0f9c499c4f4232f75a73c1e50701e0e5a3bc3406e7a5b8b1855bd538169b5fce75d0942441),
    (0,0x232748ebe230c471fedfa479560108a46434476b2e40b95b7283182517138cc599fabfb2debef80097f0a901ed43,0xe0e317d1dc9235c0230197ca277994ebb5ad0bbc81d0c219f49270313a793ee261498624b99a462ce4e2480cf477,0xb1fa06f7772eb4bea829487b782cba4bdb5acd9f01fb319051e3b5392d9eb3bdae22bab1e7a28128af7e3e5b),
    (0xb1fa06f7772eb4bea829487b782cba4bdb5acd9f01fb319051e3b5392d9eb3bdae22bab1e7a28128a6855e5b,0x1420153dbfe22647016b48072babbf0668c4f43dcaab279ea857c2368ee9f713e34e21c264a80e6c211a6c94,0xe4c53684767911f3133fdf609d3c8259998c125ecf76bba915fe2c2ff7756e4d7e0f5708c61343a6d2242c6,0x1172fe642bcb2cf0833230426ba48c92828113da66d1c1088fa5b5eabb8aaf8e46c496d5957859a87d179),
    (1,0xa7d5968ae32e7d5b2d329901e270e7cf9858e9c932eacdcdffd66670e11ed6d4f78282e29247a1cddc7,0x50b40d85d08085da04c2cb2c95145844afdcafb205080cf7878e8a3f621b493127e336d41fba6a77b633,0x478ac833e55bac9f6f9c854e85afc7cf2cf1c30dfeaa70553278583ee4e39c994148d3affbd),
    (0x27d2ed3be31ec39a722bbf3d000000,0xf80c80f8261e3fbe51d07d10313fff0f2bcb3e764464051ceb9cfbdb448f9ef65c4f1a5dec,0x151cfd19033ff23998553763fa07108e404736d99c421d20abcdafcedd2ddd0d7eeb44f4317,0x6e114e9e06da59f64c11cc5b811dade19e373d1666f5db40f6fb426119cb69ccdf6b1b),
    (0x6e114e9e06da59f64c11cc5b811dade19e373d1666f5db40f6fb426119cb69c9cb0778,0x4ffc29eef41a42323363b203124b63952657c51529e85c10ecd28596ae932bedcb9c28,0x33081c02e9e378a5579cfada5c514ea2628138a64d7426623449cc1003a7146f8f9bc9,0x94afd10c03ba2ff7ca24c55461e22a087f14c97f5703f09c556f399bdb5462b7),
    (0x8e3afee2f8ca04e97f2af79cd1cba73afc53848fff90f1e63db205c35716a6ef,0x7a9292981b0ae164b9384dd14453f29d5dacb81f011d6a4f945b938bb24c4f21,0x3cb1bfda211914667db7016983cb241b16b1042a3023edc4a32defdc6523857d,0x1a61aa7773d17c8e9b115f026e75fde8b99d14495bbb32e3412a755d3),
    (0x127c543e64846fefd6df99cf9121952298697436a3a19e50ef8bf60f5,0xd11b26e44ea65e80db60d6b4c0dcd06ada631fc243da6dd5d35e797b,0x165bd68ac4e710e951bd35da109c154e67b23120cde59904abe1c3762,0x136a0222a817acf15de02691acdf25a2e3c918a6b3ddf52342f),
    (0,0x125604e4c46352ffa60228ef60e6b6f43515c5cfa8f285646f8,0x3e98ea37e7515d6fb6824a6d118d7c0b8947ccc5f17609c72,0x545d3fdb5f65d77a0e3340b9479a04458b0c7309),
    (0,0x396c838623493069e13ca4849725223ddfac0e2,0x3c11d2edd1f3b1b00e247b2a995bad7c8f70f069,0x950d9b840da1e5d3e2535561636d),
    (0,0x8e8e47d17428312d68d95bd72342,0x1d5de9c296c75dea8ebf515e44b9,0xecfd31406e09c44deb11),
    (0,0x5f75ec9d57bdb2196403,0x81ba943044db1829aa4d,0x739053c93325)] (by decide +kernel)
  · exact checked 5 0xe0d160ca182810203c077f85240c42834183820a042c2b81df015ed380d2c4832861a040c4881a6b22a3b42c1600c0810c0834d6454768583620ed0e0f060e0838111 [(0x223d1600000,0xbca8df3795cb102c556eaf9cf1c1710434114987fdb11d163b24632235888b19b96616a07eda2e6e1028e7a2908cc0f4e050515cc1161a4991012bf8e3a5b480655db8ee,0x2607b84dc62a162fe784572afd08112dda99da6b3dcfeb3eade01f37c63f937349a167d568e02788f3ef4fbbc1f20d89fbc0dc597432765ff98607c5ad0e218f170deffd,0x146ba3ac606117794c4214cf05b5d279f92b16d3ae6ef6caad5ec9f03ca87353f03e5f0dbc0197c3fd2f499371882685077f8989f7d063c315cf2a48eb9f8fbc0f7),
    (0x644c155e42cfd83d1e75e1f6a745401fb5d74821c121c7ea0e89bbe938aef3851bd45b48ee3b9b642b6c78eaa116f5ddc152f71b5a2c17efcbb1cb98295e1e1b15,0x8f9365ab08089c8ebc6e73bac8c1588c5a7f6aac76b3b8c5255448116fec31b8bc933549e677f845fd36c79a5ac21b92089cf9bb226a5dfa9fcd5b907b01262afd,0x136aa86535bc22de7e31fa6f9951b01264b2cffa80e91854531c839c2d2521655832169e60ef44c6743f25520c1636264ceb52379ac73b41fe69a0b4e159770971a,0x1226ca6055aba3167cac84463df6f3faa498144a6229beed0be27a9ca7b22d9ff16a34804189be775240c5e29f25cd4a7d2b26db34d52bcb1db6d5f86f6ae6e003),
    (0x14a9638e9d9c462b220871f8873582245f29ec45e75fe904a9dafa6fc856c4668844895571b4c6989ecea528917b98f702bb233d6c93867bb90fd268f9d8550c1,0xd8f2dd716fc98ee44b7db2622747e612eb3a4640a520a6a6b5af3894c19a4f02f6ff5198e1493cddb53a7f18edba6ca95d41443c07df5822f547ad38027c68407,0xa64150f32008c52b9e4d9df27d6914288cea689422d702095f9e7c50e1ddf9f34fb52631ea1e5757f0073725a9e7b8c2a1cc539a133f70c4dc245ceb8ec4d4f66,0x242f5b533a1822ccf8a99f606f8ef6cb59ad62d5c01c5aca8eeb2d520afb9ab9da692f96825df427d9af8a9fc0c56e9b1dd8e2efe4896cfc1581ab7),
    (0,0x930bbe08015e7fd547ee4aea21e940c97d6f2083a375baa04db1b5467f7d318d73a7682f47b31be1623ebf95e13bc48cd35d4a27c3f69d58b2d139,0x1fbd8862c38bbb70f5ee54c19dbc93b06ebc0d05397645ea94420024d123ef092bdb8ca7728dd6279a51fafc030532239d2a63136359c974f6474b,0x303f246ef8202e66a0e229d5ea13f3b9cce72e72557b23b8be8ee7180ea2720e40b1e9451e21c11bfd2c6526a9ce57091bf7d8e32c0ba9c614d521),
    (0,0x655bd5fa001cd87f9de06f7258b29f82d6af3965d6fd8c497dd8b1878248505704058bad818de076c1e26588e8b0b68049949bc61645ac89ccafb,0x2999ec3753bd311647774dada2a61596fa3683d1b3774d5956b1357127dc620f47b145f6007c9a3a41c60d7e8ad73615bc3fc4236849418e4ec835,0x483a9959c74c9f4a4c2d282cc8b990ce4c34ab55d54e0e8dd6eae5317d48127adc2941438cd962b311c97cbec1c978a775385b2dfae7b6d78b4b),
    (0x173b5ab9f9200fd16700a2ec0c327fce2a4efd7516bc3f5649cd46f92f72e8605f5528228dcc46f9f5c9ef29f6e0e25c45189dadce818bf0bce9,0x25dd23f52f2c23d8b00494ca9c3bb5964a17a0bd4abd8433e741991ee57dae42f7a096cf5e2ef5bf26dc07bde4078e5c506e1e705e1748e4bccb,0x31047e79a7bdcb7ee19e31ed613505bfa6e44a3738444b059a30c6e4618772c0a4534e6104213a22d91a7df566a00c2337b982dd1e4a584254e1,0x241d4cace3a64fa526169416645cc867261a55aaeaa70746eb757298bf2bca2252bfb4217a4196c7856c42da378cbc9f19c8f6ebd12382b6ccb7),
    (0x5a95043180cd63731db3d03afcab5a966d28e1ac884b8ff493b77141b9b75a889f629fbd8cab14eb388da6414380155907d441558e967ad3fcd,0x15626403ed41f1cd99e0ee2efb3b77e851d417f0455de222ed4c222ba3cd59cc6f8332ee22196cacd0c07441856dc2d5eb9e4c00c89e42b45b07,0x18e00928f0ff565453cb7a97ca08d8b37b1424b0f13e0aac20400da00e98805f3841a6f509198e0fb0f329bfcd2ff3180fe96b74f1599d658f21,0x907532b38e993e94985a50599173219c986956abaa9c1d1badd5ca62f9af54ed6caebcb75c194bb5fa92ec175ae5afd0b633d482003e68f6ccd),
    (0x3496322ae8133d74d0e4caf624c315efbcb60eb07f78eef14c8dad31e06eec03bce7b7799ed3a3bb844fd44e4f4b000d52a287f23f6bb43ffff,0x53f47aaa13c3d9b8e14436684cd0897fe235609125270de791cf860ed1cb4633e14e5afbde0c52429e5fe116618fd6092834f0e2bd8e08d8cfb,0x82cfb6da166872126cf2a8a5c273f1a1d706a0109ef3a8154a0867c8564ab70ea636efd0375ba45224c8fdd824012d43bdb4cea235d1fd69262,0x907532b38e993e94985a50599173219c986956abaa9c1d1badd5ca62f426b06a0896a271e938bef2e3c33fe747b5e844063ec86ebf87c3559d),
    (1,0x3cd0a83cc2e6e62ac8c4c85ac0e3ca02ae73ff2edf00fc5b9130bf20c9c0a7b688ff691313599ecb406c97c4667007e4127635ac2632bf37e,0x6655fb6c3e00fdb12a011b6f4cb68ca3b73bcf6552d417219354e0680cf36f002295171830e6116bb7f0a75b58395ab52149378262704ec4a5,0x17765f0e0d95931027c098d96f46789378b891553b0237231a1a9b0cc1db5ae1ff859d308a01a0e67c04321420c15a7000f2df35),
    (0x134b5fd2aeaa61fdd6d121075abf14915c3ce5bc85cd916433c4737e2eb3e1381249cd1b5e58a6b5d3bb8951a799d2e41fa535a9,0x12c55bb552206df4615bb7597e32a65e360b2b2902e9daa24693450a1ca6bdbca89e6381e67bbb1d075da6799383e6c1f29137ce,0x1004adb17629fb845c1a9c990181db1f4798b8c3b2f292538748c77dcdeedc2395ea7b6e4b5ae385a316dc93d06630a8030d89df,0x161fe95fe25d4dfeda59ea28baf1fa337ae877ced5471f4cfa95ffc9979ae717a67898dc287d830606f2b63e57c49),
    (0x968f1742fcdafb6159f1025028fcffaac7416d198188dce04fefe18e23d90cb63a82ac85764bf5ba85572ce371d7,0xca994ece384566f3426f6ea15d938b9ef666346f50f4976897938cceae3ac5e32e6b0d86b2e6659e361771a9adc3,0x78ec93030390f9cc3f7a0c483105dc18a88d14d2b063ac0b594a38a9bb98fa31e8b22f54f01384bc023283b9a209,0x6bbf83eecfaf8505ae8a130d7cf6fc03b2af00560e5b661430a5c7bafa5dd6ac0de8226a92fdadd6d),
    (1,0x5af27a62dc9e76bf3e8b41a14802c1806aaac7d8b3d5e05917f83e9b1396431a613b9eb64c84a6aaf,0x18bd5868c43dd2ee0016741173066765ff8dd265112a17628ffe6313a727dc9b5a5b7e29afc472da,0x20132ca469edbeba91fc77ade33633a934beab0c4ca6efd57dc69dcaa28bc50977b1bb070d9),
    (0,0xc04ff156260e0ffa462f01e6b93901e4c0d2f4667d5d6d1c2c68b77ca4405505793435bf70,0x127211cc4d90b8a5874c3ac94dec252dfb17b54dcba233d76958e6d8e6a53a02e53b9a7fa7e,0x1244a5588e634faed116eb2f0d41fceee682c82936560bf01882aa0a2d530290f),
    (0x7f83e65c1b384a09c1edec9033b6ea5bfbd2689b6deb0fb8d1124ec3e9504997,0x1198ea6ce31073c631eb596d5f015d610e45fcb1fd23c4eedc140c9b6fed91044,0x5e5390c0d858c734245448cd9de78134f28de1b11a811f743ea5cd01ee306b30,0xe96cb13420a203e2d3a74d2bbaa87f5a2b7946ca8e7d0416d695),
    (0,0x51600a3a99f4f778b0f42e270acc16b7acbdbf5441c2044d1d1c,0xb8f5363c29fa4a8d5029fc1f80a2fd171859e0bc874615a46fde,0x13393b628777f31f8bcf7eaa867c32db8e171488bd3),
    (0,0xeeb5e2ec80e3a83f52f551e26ea28aba441c70c2ba,0x90c1f5cbd5de9dccbd0dd6aec8ea1cfa241176f427,0x3990e62fa3d23e0871a5c1979ebf3b02dadd),
    (0,0x2e22c2b1fa532d250617367954fbdc95c6bc,0x1913c383d8efc1479723e23cf3b7fbc23820,0x7df4d6d5a3b62314aab0f82da199f2120d),
    (0x7d6cdc40d9b2d3f9c68b8802c0a365bf9c,0x5200c07b06de98e69084e1076258bfc287,0x2df77e1a817bf22b779d1b9e22dbced0e4,0x6673146fd475a60bc9d0ee847572d),
    (0x27db6cf3d69ac7ae7909febaa2f1c,0x21a83d9bf9a74170386fe3aa371a6,0x1671345e51bb7e19bdc5468681f5a,0xd382faf6b8842503ae3d5),
    (0xd36a029416f33e5c69998,0xa60c1e838ccccdcbddab0,0x440da26fe8e5631cfc770,0x5d27f0b9bdfe4299)] (by decide +kernel)
  · exact checked 4 0x7d9c6078206040c0e41cfeec90315121e086811709f06f75701682941a0c1810610307b52cc1c22d4030d121d060e0838107 [(0xb93ac83dded6a0fbdacacf6aaeb1bda54acca72b023e4218289b2e9757fc34416e03817705d3852fd04a5febe5d0786442aaaaaaaaaaaaaaaaaaaaaaaaaaaa886d94aaaa7,0x448609cbce14044f24db2ad08649b9cfded916ac5977af8659cd33ee5acf023cd4b67aff3a5011a636c9a947b2dc84bb3badfe0d5746436fdcc18bb54318d5631649e836b,0x5e9258f1d6f12eaed2069b71bbcaaa391ece30300c73869a1c5c094e69f2180374d38567d509d8685caa797194987a708ef2f66b434c90ac0420012d5b2aa2ae3a76cd547,0x7b2a69386eefcb7598cc02459b643b9bca01c39a4550a0fa1efd76162be038064529a11180aac68fbafdd8aad2f85090670a1645c21007339e3ed90d34403bf2881cf75),
    (0x7b2a69386eefcb7598cc02459b643b9bca01c39a4550a0fa1efd76162be038064529a11180aac68fbafdd8aad2f85090670a1645bf92d85fe00cecd38d1d7ffeb81cf75,0x7255145daba4707bd50c9ede030e0c6bfd82db20ffc63f065bd91b83b9f065d2cbf76572a2ad681b8a609e2170c5cc7acb915c325a751950cebe0231d78a0c5f3d1eb91,0x3d4e68dccd0b7759c3cbed47940be1138a53b0d4f2461e7528e378c122bc6b0d74a4be89ee18488b74dc259eb29d1578278c48fd1a364b55eb07840849c4d9e0650900c,0x7ae1edf513615d07b93dbeda08c90d051bfe40a225ac68489c2959b243ba45277adc0c2c1b2cc70b43f1b4f5127a5c5caf4711225fed3209bc04bf6e7e8cee580b),
    (0x7ae1edf513615d07b93dbeda08c90d051bfe40a225ac68489c2959b243ba45277adc0c2c1b2cc70b43f1b4f5127a5c5caf4711225fed3209bc04bf6e7e83f5780b,0x4875916292e6a680da811ac129162887a97d06ca802e75f78d0c390f0b4d2b5de9163c929bb18bae2380d607297e86540a6ae925243f2da09636f65eb3f54155c9,0x1a4f6e7ee99deb862af5d44354e2e06ed4e7e6f08e6e1362eb00b63a39db6ff337dc767b24a4250cde9e9f6349368a861ba3ad8c52229d5ae948846103e5367162,0x1ab6e80c8d45eda2d9b25eedf9dcbd5b7df24c40dd3d812e021cf099759d5aa9413d795c09bfbc29e329e2d485646972ab1ea6b88112632a4e2539a2a6e1),
    (0x92b5bfcd641a3f460930f99d43907f48cf0a124acb6c69d69e78ec86d1a84fc5e10226c3b3c61d6c028a14f2b8ee5342e1150ab86e52a6746bba1e1a37e,0xd915422dd1d381e0ae0b7cbf1724815a6e8b8458f8d2117c12cdbde97c64c86d05401a1cd7c716b156ab6363462d74b1287f4bee82f797819f844123de7,0x1112e9ba1df20d8afbfca4e24fff94daddd8e4d2f05cf4bc443d972a30e7eccb714619c2797dddfa0823e738d3fe9f25fd38465e051a39a3c7627d55a60a,0x3643b8372a7178234869d6a0f2970016622052f0ed157364ad5c89f4f402fc4e6261e1f1d10e6430ea7dffa8499b0eea723033ba57c78b9fe07dab),
    (0,0x17fe28aea56d021956cae6d6a365d05391084fa8d82f986cb9ecb0b0e8fad5402c4492826c47333b3a60ebaf2af09f9b904114c447c168797d2ff8,0x61e8c2fa5540d5cc67c7742691b15122246f2ac67bb332d7ebd183e2955cd085398e3721f7ceeb429b5df9a86dfc756c716960ea1ff3a723c885f,0x555b2f2279076c5bad487ed37b39ce96d2307c2bed419804360ca517ea10bc05627029db9964674f7f756b07ed653cf60844e8078bedce231f5),
    (0x1be430c57588ff0e73ab433c27f293f4f5d247e43b86b7e10a6f253395ac9bf46b7e2d65deeca0d8276d66ccb384e5c210a1a0c94d466a1d189,0x2031e8a8f7b99624e7513c1c31f082d2949c7e74931fcebee159d1e7207ab91356cc7877c54719e55a11c678919b52f8bce97d29946d2daf484,0x1a4fcc88f7864a7f4b193167edd2e72ef2cd765fa288bf189cb2e44e170c081d2872d9e7f18f34843c54ec950954e4e7bc453d4eae1a891cbaa,0x3d90a906ed2def13434645f21ea213cfadf37308e0489ca62ff0609c5d5cadeb2abb7548aded2c5880eee934a5a4283da0516c4bed26c9),
    (0x21ff698bb74ee482c8f9e47c8ff657dd93aa58edda5d4b904680632270484c2f442373f84f9be3f2a7124372d1c61bb4dfc572bbfe5d4,0x1f796f4aa787069eca7e4f5332a1d0d76a7ebfc2fd98bddee1f3f510ae18e43f3ba3ec346ac7acbd2938acf4a73822a0a7fc8a769da6b1,0x3bfcdd13504d59f11c09ca54c8edade45ae7032b6e2f1d7d192f50b63663a6fe601a52f31a52c78cff2d87a286b1a182ceb05943d5003a,0x3ea6aca509883b9bc6873e159e91ba7b309b23763cf7255bf80d1acb68ab069ac258f00adcf1b49481ec91040d0311f02df23c8099),
    (0x2fc4f60c730cf96be369d128e8d42b402bf911064f321c2f9572a765d4b74ca2bf6d25d51ed7fdb1e7de633480a28d97051dc7e60c,0x2d97dffe10247c1eab3ebd73401eadb6e56c888e52d852658146bfa5cb471aeb639e406d9687c981d8c3a09a652a90bbbda3112a78,0x139c95721bee91a55a143b9f57a25677944e1eb493d464f544d637a16d92a380cf8c55ca0d899c8e571b44a4a10b3855b5095a64ae,0x318088691da7b0ada657e533d8f1902ec46defc5b81249c3ed13d6f13d9220e263deaffb14f48cb71c595e087c939f1442fac67),
    (0x318088691da7b0ada657e533d8f1902ec46defc5b81249c3ed13d6f13d9220e263deaffb14f48cb71c595e087c939f07a0fac67,0x108f3c8ce870c2488fb01a838a5b788a39dc8a3d4923f63593524dc6b4888426f7b0ba4f3273a856ea4a0305157d435f3dd94d7,0x24a068002600c03899be20d776d07e564e0ba03fa855aa8deb94d5cee18a40e7fe88fdc0f685f07df9121abe7e1547cbdf22ffa,0xcd210e67781f40703ede46184dc13cfc055b59e6ce655597542ce5620551101db4b2f6189447a9c7fb3976d0b110ccc88b),
    (0xcd210e67781f40703ede46184dc13cfc055b59e6ce655597542ce5620551101db4b2f6189447a9c7fb3976d0b046acc88b,0x910b1dc6b5805e32b66c85aaba6e17b25e83af66fc0fe79d06e767b6a2f8972f01c6457c2f87aa291915869a5adc579909,0x7185d1366b34dc0f15d2a8dc622714f7b97eed6b597da58552ba2e0321bddbf2a3ce0090068091a36518cea949256783fe,0xad57151e35718eb4c9a08916551aa58a5a7fbb48db59c2e9843cd9015349408070bf117a35f79997e2b4c057863d5),
    (0xa3c5483eb3416a9800a3cbedadb3bf89eafd2304d78d69ea88887aa8893df4ac896f5fa04969641cf9aac20995f3e,0x5316f3b36a40896262ee1e3127a510a276366869fbbf887c3e92cc44daa6f913a24cfcd7e37317a55af7d3b39a87d,0x51ed3fc33fd81daf918bd5fa1b898f49aa154e2089845b962304747b901dd6a0b64ac3b0102701305763546c4005b,0x4840dba826ca75880ea6c8f9f6f977d7f22f2b28ab3f850f9160be66928e53a03aafaeaa0c458b),
    (0,0x101ba6c977cfeacdc4dc3c93c5706129d1dcc5c580dff6ed8516a5b5bbbb7f0a04bf406500c0c2,0x1a2084a78a0f54f5078265f6b7bb3e3870754b754fe2d8807306e14431feb39241ca726c432023,0x8b12f990a70e5b7d3912d59bd787a34ed03bfe40eeeb1c490efe229c606579bc2913711a684f),
    (0x8b12f990a70e5b7d3912d59bd787a34ed03bfe40eeeb1c213c10e6b941a1df49fd54341a684f,0x77a9a696834ccc09b3c86df2f0eaa354faf1e09c6f554cde90fb2991c673508c49eeeb5c6543,0x6875ef569bfcad279a0157beb8ded5144c7db9e769916cce17fa6edb9465571d5a0dcebf0c27,0x142f22b1976424ffd3a5460cb17e9a8679520a14d35f2991ad1a7b7d6c9a2104a963215),
    (0x12923c00b3ae0bfd21f0a3fea7020749b04d725a39b591bf1716dcfe3a344f45549650b,0xc2eb020c66e5cdee20114e3e5b53b86ab54eacc65d1e86413dafd7c618db2469ffbfb3,0x5cec3083e91ae3cf040d5b85601257d2358709aeb0ee64d936af63ce5b58984786a972,0x329096fdcec633b19220e447fcf9199de4e6b8e647663166ba01),
    (0xf9e062ca3002620202dd7e000a93ccc9cece0108a98c72f38c2,0x1328206fbc860fa2158b5e8f889a364fdc8bc3336542827e7d40,0x8ab3a4a3701edcb70ff888f1188d8593ddc311dffdbbdfdda95,0x2eaf1e3b570f88839ddff4ab81fc6a4acaad68d6f9705),
    (0x27d2ed3be31ec39a722bbf3d000000,0x1df8ca5859b020cd9b92f73808be7eb725dfb04fbbdfa,0x167227a3817c62b7ed9ad147d1bde3e803672a17ddfd,0x2cb35119310328a2740be9f04c662eda31ef027),
    (0x212e123bbc81fac251f221d7d245622a2e36f83,0x1b3645461f89cff7b8c342ddff781b364e9d71f,0x39da6f42697b6cf433fa07a5d7cfc34966ca32,0x2b00dcf110d3d771ebf17a799816fd8989),
    (0,0x15af1d6333a45cbf1f898f2e6cb98e8ec0,0x25b1d5ea504e48f386999a1cf703737740,0x2dbbc2bc0f1e1e8a480ab6f7e645b),
    (0,0x14d82c574cdd655eb5cfb702897f,0x645148998038c954ff8f6809afea,0xcbfe9613bad61a9a40a0b),
    (0,0x1c9a7e5da7a51982e45f9,0x766d74d2c62328d8bcc66,0xb69ff5642561fc9)] (by decide +kernel)
  · exact checked 2 0x638706e141e0c1c10b020a0ac0c2fa84ae47d1c0e840604080f41ed2cc903d0a0e0818102 [(0x67dcfb2b74d7fd0d245cef41f35b19437bca4420732b37b919879cd32a500e60450d9a0291b23b37bf8a7cd39bcb30239f68910d12de09063db4eba17f6854540c6347f30c,0x6b14cfb6299471a3e915c290243984010662759996fd4ae4ac33472a7a73acba5e8dfc74ef12a3ae39afc0fe17b1dcf7a99897ef1dedc7dbf038c102a0a8f6c9172710b215,0x3ff1183d596facd7124e7ce4a800247be4cddb7a14fd0ee9b4c271a005c942fcb4ab8c8283ee62787671a628a5062a494b0884c68d63287be4a231d130b286644984fa619,0x81008a7c7a9a48233a5539003ed54787e69ef98c9040f926cb4f67cbbbb9c044abda5600ca0a354fedd24da9e59ee1dbade6f0df823c3c542f7c1d56f730d1e9),
    (0xb3db0c8109dbf54b0c4a33586612dddc3180ccc5081410e66c75295cba3a824843d442f46b44bff0f9d769647bf1fbe09703e05f0c4d8c3d9d2499c0bed20d4,0x5063ebd9c619634847863a2136249d746a29c531077b7f4974c5f6aa98d8125e1b820d66ea22e3d3e2cfb713cf92038da742f608d6778cd77472c3c3b70005cd,0x4fd040d6ca40260e4eb050a6fc275559e356e07883fae1a8a9d3fd96588d7e8be7ce16028c07ffaec6b04c325ff875d9900424034f25e2f069bb78f2c57f988e,0xc9b37909017bf478dac3f2b6f7c7c43d72a57b241c0bb901763727be4a3da963ff4ffd4115e71286ce62322c1571602c1954f4921864b635387e435b),
    (0xc9b37909017bf478dac3f2b6f7c7c43d72a57b241c0bb901763727be4a3da963ff4ffd4115e71286ce62322c1571602c1954f4921864b6346e5e435b,0x666379e9b599d05375567bc183cea90712866411afbae577724a50daabffcebb2cf3b1a4bf6ca837162be89f815a76fcb38e699318cd3a488be5ccec,0x8f4fd0dfc5a95a60f8963432b510bbdd87b1173e5745325affcfda2c33534512ead52e43e7b579a17846b7f8287c986ab47710e9af6adbd48095ab8c,0xd15e8370e4b86eb4d5c5416dac52b6c3897f67f2772554c5873c5f8d2dab5a6d5aa0e960b2f8d128b16e0bc75a51288ddb8e65073e5663cbb69),
    (0xa23b25708c601e55074d0a558f40e414f2879283df78decc59af392bde109e38d716b6ef6e1d0fd6d31833c386c941297e741a990b49ff675b6,0x9ce437fc210c42efa2f783bfcfeb90e249d735374aac72b6e5965633ca626edd833a12e9c42f69d5486859a11988284c146cc446f24bbbd675c,0xcc2c0bcfef0a9073c6ec1a24df6a16315505552a7d61e263debd78c4b16e2f7342e3f03f958fcd724c1983fb365bc366202ef23f5cfb1a34fba,0xe1891d1dced2c96a0e8c79eea40769426f332f9696d929770a41fa83c23385873cd46f6d429930cee8b9e42eb0f4843b4b5987633bb29),
    (0x3de8af7f81cdbcc6ed0aeeb4d455969284b40809934aab785b5b1af9b5f5203e3c4c2c1a7c9155cb6cbc6b1ebded867fe2577807ed93e,0x5887e20b9a2d0bb856e1528cc16e35c87cc950e0371c48814104b9bb8d5733920b5140a348af5fe3b324965f2bd54c77dc05c1f7b8cf1,0x6b7a1c4fe7367a44b7c53bec0de8d271936fd8af6b9ed5ca6ae630da7a22aedf18f46d342bedde49bbec9d55e7ad23b2450fccc253430,0x7f246b409812d6fc0c8bdd937ed4ad5e8528dd6abc8fdaccd9dad54d3467f3c28e489c8a73f70cdc6ce7d2e8e12516c0de00b78b),
    (0,0x3ff0d0c36e1288947f61c352c01b5cde74672622e10f6640b20248f00f9f65fefff32dcf70f2917923fba9f3d29d66930f46b90,0x3c0f51ba8c32dfe4d2e1d09aa5a9e87fa323e44440d86bd6f0cd2d0a39d868b783e7e0df9fbdf2840aba2abfee69bd6dfa020584,0x205f6a275b81fafb73f975e100c77a18e858e4ebf911e61c806a704a318497e9237b85b576647d2c2048892cde85d7317),
    (0,0xde009fe749cbd680994d803eb33a36013e41b8ffea6a65e0b18d6111d4d8f514c2806208959f9b34bea3917b8cc6935b,0x1f3a4ad52d0dcf4ded1e7e5ebe59ec4caa457e64359d32b9b60a2b244573ecb48dca1a5271c0c2b6fe74b4b24a2077bc4,0xa891df1d859938050f4f614c25c6a0f254a01ca04831a094bc96a4fbe313a2ab2861b10a5286705c780e5ecb283),
    (0xa891df1d859938050f4f614c25c6a0f254a01ca04831a094bc96a4fbe313a2ab2861b10a5286705c780dcf3d283,0x57e8b7ab4dc39644d30b6384e54f51334949491e3bcd0b22e2e81a7b722acfc620b66ffb06ef16e36616b4de73a,0x1d364738b9956fa74fc012be1a6fda80bfac590797766cd7108cc9833c31bda4c3f7bfaf81eee4a4caf659a1b4f,0x526eb3ee763eac5ac3cb46edc0bc715cc24dc157c9d2dc8b5f62c715c3b8a47fa5db972cfbc4020433),
    (0x2c0fbf97617fa8fcb48138c26aa952c57f4a1b592d4be2e318b2d497c684f8662a46a64ddf7246cd00,0x4b2d487663dc994721bd051c17b00fba686c02e431e907700958cb6c1c3f370c16652f4db602cc95f0,0x1f56145278016f08d5d1cdd20ba1fbed949b0effdbb24c64a83edddc60cf7501185645224ed124c700,0xa2ae3114370047bee75b44214ef9695f4d02c91c1f5d2b2cdb7c4141565d10c1705645940ad65b),
    (0x2ed1c06bb43ab1360251b3a5fb9bc20e70e2e94d05b54220e5c81d70e2bc0f4c34fd459ba1cfcd,0x4fe5d70cd685292d6292faf587040d415a49ab72ad5906268afef1a0791b29daa9cc325d685ce4,0x83878aa392a9f2d78581de46dd7eca85edbada533bc3c696dbf8b7b7470e995d25f3866a051bf,0x123bfacb019b48bc283009a6a5b0179491b4e88ab5ab7132c2e7ea4d8f122fffa428436b),
    (0x384e77e6e6a5d0ca870f7d833ddb4e853c6fc4e0453d0633eddaa9c420b36e641cd97bf,0x74496d82b5bc322c42e1caa1c7b95123d62dffa211c26469d6490b5cb1b470e89c25ac1,0x25a042e3c66253360e237d1f46b7039145c9597cfd32fc82f36dda5c2c6b6080720700,0x29adaaf495f53889806dccea9f495a7828785e6b6fce5ca7d5754ecd0846e9bd5a08e17),
    (0x134d330a0e5b207580e759e6d02f625b5ae2248a36ef0122be2edc3e55468f0f0bb04a3,0x18ef61fcaec73459064ea2096bebb488f28a4b9adfe01847e31fc2f1ef951d69686f874,0x2189114df7223182cad572e5aaaa208b475374f9d062edd2b347fa168265b2fb047059f,0x12b3a6ea44036818b0cecdbc1c3b2e369575ff0ca295aabf953b3b115ce93e3013),
    (0x12b3a6ea44036818b0cecdbc1c3b2e369575ff0ca295aabf953b3b115ce0455013,0x4d77771d4bd4fd2a7d9b78f288db8dd21ce87beb251d13bd75de33ab9611ad748,0x687cf5143d266463d882cd686ba270c9aaa9fde7c73efb5c0697c489c6bdcb544,0x210d26576883ea941af64541fc550f3268b54b9eb8ead9ac89e731),
    (0xfee05ba98e93d26b06c63e8d5cc58bc99f4acae93562d3ca6ae20,0xad1ce873b4111b9e29216933fb5389903051ad069ae9bb6d0355,0x166d93f38f6323c343461756b100a627be0da977f4801c172bb8da,0x297aeee8fbb42281ee6e86dffdb626c9e4373589dcb3),
    (0,0x146c21e605eb07cdfe31f9fa4b6985e548fbbdb28c45,0x1b689f18f6e62b568df1deedf581428ea7141a1008f1,0x1f9a9da5520f573e6c84f93d33479d9b0e1d3006735),
    (0,0x1e3c1128621a22348160f93d186137f24bbf70b54b2,0x1d3ab94df3d25f0a9bdaf69e05b783ae994f40ed84c,0xa27cbe0190fad39d0dfd1080020bc7),
    (0,0x5abd9883fc34eacae5cee3aaca8a6f,0x894ec8df629867e4596cb9bd196e7,0x92d8dd1590f656ea66b19537f1),
    (1,0x74694aae7c673e6254ac0cc0d7,0x686475338bf66ea0c131a25402,0x1d8f2435b9b4d74aca9),
    (0,0x162c003a7e0567d2b18,0x17539f36113b0762457,0x2a2d43c407eb)] (by decide +kernel)
  · exact checked 1 0xc5e8c06c5140ff0e0de181d080e084810b [(0x2bfe98196b608b6653345c81376d2296e9a472a09acaf1b710f670e142c924130df513e30158f8960898f9f719c06eb7b146cfb0647c7d99ad36486024efc402e4417df642f,0x143cff78ae64e635ac621c8110f5b64dc47400b4d508bfeb77b4841984ec292f5c7cfd332c8bdb416e8a4ee5c1a464d4012c5686d91b264cb6f5f9c806c0900098b05deb0b3,0x27dc7bd2b89a1ff210d5da2c187ed69070a436f693ba6b74c6390cdb89d520d2d6730e3f00fb2fedd34272f1877323cd1a021d0a033517b4bf4763bb70629b0681830e8b103,0x368a1ef4b855a7b40ed72abcb3437cf7490fac80110e1ca5847e138042dee2ac6d09f024ec9dbd233536ec731cfaf91cd1c35d111ea652388c830a680c7174028f14c3f7),
    (0x368a1ef4b855a7b40ed72abcb3437cf7490fac80110e1ca5847e138042dee2ac6d09f024ec9dbd233536ec731cfaf91cd1c35d111ea652388c830a680c7174028c006054,0x6d7d25b12e6cfcc5cf3a2aff243d434efbcde450e1cb0975ebef4d0448ee3ecb0fb9b734b959532c59b34fc50f800ecbe2e21c3808475e47e5712b3a54e804c0fb2abea,0x2e7105e04f801c35bc02f2e201df25b1d18ac80f43440aba791cf9ed24220849087bae61a6dd4ab0a486db92b3d5cb19070d1c9f2737bc52f9947956815b435d332168e6,0x31be1810a641fea6912cea73f04ee5dc25c1e3b41a1175a7ecdde4d636a81ef79e7b8a27bd1bc112bad40255b0fd90ad4f070a2540cb494bef1a055446c5),
    (0x2446a1bc64c835b7368c926638912d491b2967291c11e9bc1ff2e773dc9bca4cdcab99fa2df50a5944baa1e42f0570c73acb5a784fafd60e95e1068387e7,0x1433c039f4859e7088f4454122098f6ba11cf8342087b1c43fa3e31752ebc51172d624c51e6b5d8d712e1f148bf32b933809a78753510365d95d8b7499a6,0x304cfc53b83ab3707fa9f26487adaf77a05cc04cc6a00a8796a072c765bd2689df576a04e8ec1ff3fcfff46acdf1ddd893aefd823593989415ff500f408c,0xd7cb1689604ecf04421215b488fbf5bf6f2c7eed8fda0b6ed11b082207d1ed205d82dbef30a6b4c2a93b013668e11440720c17309966f381),
    (0x5534f33b29245eef8a2280779147f540f063d59d7c3a419333c5eb9ef1d21105ac5e25bf481fe00afa73e4d83bde766680b055f7a65a7286,0x68c49d1dc698e0a9f778c9794a8e9d28caed2939981cc714a30cff611d544a40d5925eb1ea158852ed71511461f4378445c1d0a046795139,0x348da60e584ebce2f686406889cece47de3e75c490429d4e8cfb5c68a9c183f359523c25be97da74da85fedef0ba1244a972ea5ec02980df,0x35f2c5a25813b3c11084856d223efd6fdbcb1fbb63f682dbb446c2080fe750e66043d46d30b9ff790613031a955de18b435a84c1f7542231),
    (0x6b2c1a81726effc56ddcda2caa678df714549cc57495b8c678a3e42d8350d4493826ec1ede4fe21f98e94104eb06ea76d1edaac4bba8b3a,0xea0070e8df2859692df15a93158498828cf933805d381ff1db74acec7c5a43770fc24a99fdac4d229eded1c7ae61560c83766ca3b4fb4df,0x2efa16d986793ae9646cc7dc16c23bbd6eb5474f1b4cd252f5b32ca4c155d8b8bf2786d657683d218d41c7b7ec89e523bf9b111f0a26af00,0x8f02d0f905992f91340986d4422115f074331b9e92503c0ddf399b6344d9851ad815b30826b03a56985134e99fc8e56ccc0534a29),
    (0x3476c401601d4bde7a9ed92bf56cafab36d79f822bef864cc9469e3ae0adaffaeb843f06c3532265271727344006549b0626b85b1,0x70dc6bc7601fd52a661f4fa2c668d89d26a79093c379977c6d4da11b4f67c8fedd8bc761273eb8a0c307b556e74890c409acb3502,0xa1b5a40cfbebb5466258ca9cbbce6fae5cc6ad7a0c3e4b85312c8a884d1ac8714e7ce890870851d85ad531f010ae78d8a36afac6,0x151a86578183ab8bac97a85c21fb279c93fe5d192a87e18f202e4d930a6033b58a7c28e97662bebf84ffab1c1548263),
    (0x151a86578183ab8bac97a85c21fb279c93fe5d192a87e18f202e4d930a6033b58a7c28e97662bebf84ffab0f7348263,0x51723aca54826906aca05e11f4d02da94f1308a112dac3968bf0a49ebc23c93ac4738ad470d72e57aa4bd177afd96e,0xfd33fe94af5a42e817d59f6b853e88fe100b4a9c92a29d8fec3bf0f69d50a68e5fff02063ca42ff6f4a40edaedb2ff,0x1f5e3507dd52d87cb2630b3665dec65a967f85850d325daf56b9a343cb9e6eb1d3dd8ba008ce85d487ea54d63cd),
    (0x66edbdc81b9174a22b3aee92ab524015d8cb0b5bd7ecb415dee36accdd3a2f7560db0b7010d29d8c143c7b4eb6,0xb94af11c2406be03e885527c99fd1da8cc16a8512b21761f0372eb0dcf04ec1262b3c271ffae3fe22b7a3c61e3,0x1833a1ae42d20fe29def274ffdfc0e7bb231be8c7f1147ac98a7d09070a1733a94a78c21f2b62cdea591372f8aa,0xfaf1a83eea96c3e5931859b32ef632d4b3fc2c286992f3d33e88736524ee4bc33d12acf07b261de9bd11e01d31),
    (0x5acff88130a296fb5b24009832a9d3a2a63157f8826bc87cedd05c16161c877002fbe44dcbfcebcb9988fecf2,0xe3bbf48d54e96823740e41c9eea0c8b92b4f26be254c3a3c4e68b0500a0270edc98dd98bdb332b071565ebd726,0xdd284b40cd26a40e0ec6be3647b0d6ae9ec131da2ea354d520d85f97fe1d25f72679a54eeb3279e32eb4eb82ae,0x771f73f636d16a8fcd6e2c93609637c37bb70d6a2b2a8c47f0822a638f7f95050f42f64d809e510e661391),
    (0,0x47512d1f2c043085640cdb0a45cc4d2c6e5565c2d31ac40b40f13a945b56ee5a84b21e08afd73005807e5b,0x59c57e1746ad7f783a4286cc4c677ca8af5e208c18ed9c61c437280562fcf39c3bac1f3b41f5aa8750f433,0x56b24634315b7566a81197fb2e188a1ba4d1a43c876d836c384c717311c7b5b670b91ea361b71c2f307),
    (0,0xf02fb4a10ef6ec9d4e198d44ceff3695336d6e3cceab356caa6a55e0712a8f5136534d398f89bc7fbd,0x3dbb1ea58f1e98c05bca7d1aa9e15907c996872465b1bf1ae04c03f23244d2724ecf2b914862dcfbc78,0x7cbd09d86b407d3c33dad4225d4c411d0569dab7f86a2c4358dd02c9b3c76603548e4a720bc9df),
    (0,0x727fa763890df5e7b15a5911a6bbb2d86e2749b3f0915d4e3c7349458bbf4956cfd3db04e251e2,0x4a4d9ee253668dc91fe9d6e1578b59fe2e3d8b2f624aade75753dbc9d83152e799b407c3bdc89d,0x821b83e78169350e7f24401177541a599c67af2a2d0d8e231fd6ca49890e19387b276c9),
    (0,0x38b6f5b77f2dbb8ea5a59249158b3b5288daa951fc72a85181f0fff426cb5a625746e07,0x52ffd102b067220667ea3848cfad7a20bbe9d8d4b88d4fb74f3acf10d3bcd9c3220574a,0x2c5f51838e73ca8a07f3377ba0c9dd09ff3a7d9a827bdc111a149500ac25d),
    (0xec6d8fa3f54051fd7ece123340890d66db89944f11a7dc8f825531772806,0xa3c20e1de9459fe004ba123e2b826f83787de934b04d77179622065bacdd,0x860659c8669e13c8c1e6d2582160318246f43bfb33ff109e238472a720dc,0x9d1c29cdb34b7bbc7670ad49b771e896e67c23ebb1dcb821fea63),
    (0,0x345b9f38f7fff867530d4da198f0afa3fce7377cd7f822bac23b0,0x2d15b649b03bb2d5a42c2e0bc872797cbae4e5ec4b873e025468b,0x3994211f1937d4fc4c656ddd9910222b805538a43),
    (0,0x5821c0fef84a151ae25c09285ca7a0109325841e,0x239d07924a13924e3b4cd631cbc60aeb9147c62fd,0x2616939835b9c51df700312f035f48ab72e8ddf),
    (0,0x22e06c41e326146fdb49008de72b235f92c9eaf,0x200fa545b34aab8ff3a6cb0c66340c3ec37971f,0x28808f9869e2114c79c7718fe54b882d),
    (0,0xa6307b778bf40a3e76e5dbf970451ac,0x11cffe0e8a8f5b00d8db1b1a48fcc753,0x402eecf25324f71c93a4b8c99),
    (0,0x119203aa6890e8714b2221b08,0x1efda00f499d80f0e92eeca63,0x1564f9a61bb6ecf985108be77),
    (0x1564f9a61bb6ecf984df45ad4,0x93a5809371a58396c7e74812,0x2501a22e480c5bcd5492cddb,0x6c1c3e8669d9eafa3),
    (0,0x2dcfa8465d3b20634,0xe9c2173217f939dd,0x55f6e1b8671)] (by decide +kernel)
  · exact checked 2 0x1907180e08281020390762a8f0776c603508a0618707b0c0e0838107 [(0x2b13b33fec1b9ed03c8b8fe9ae700c7291a5373889d32fe44681e14ed4a9ae0786e1c50344657cb74d6646f4c445e7df5a10bed8ecf11a1435f1c1bcb1cd6f2e605239423cf2,0x7cf060220987101642e30318d236e79d121bd54755c882076283478a064c95464cb86b260b39702f60109edb3198eece9d4740081afd99241e98d3b2d11e3d6e12e8d071b4c,0x22a7cb139898e18e3c20a313962a3b4d9b5ce682e3e95423e4f268201a1b75bac245742a16dffc38dd92b0a369c75606d507e74e9e4127c32fab6a62d660ea7631ae183f3ee4,0x48d6d0e7bfd2bc0f26bedef402f10260ce79394e04dbce6ccedf0a97708fe618c3dbae8da424e0c7735ac107dc3e6cdb7b02d7aeeba74507974b33c27221608d013804ed5),
    (0x2ccaef268aa5291169529d35e24f42ad8f1369e6c55fdd5b7df8a8e1c6892c335c78896b135e818068001f7782f064a79d88175f5c1932a6711829ca46a0b4b8bb8c6d421,0x37cf70c1c230e9453e43fdc7dfb06d9545d78ea731d8797d5749cf9f748cf70b0794ddcdd1b94f2f0e877ab8f9fb6b50c9fc72da361a990fa4fbe3910177c72407d233f41,0x3a958adb771a4379dba2252a71151959eded9d2759543c0466595ede7c7abacd8a18588deee98a628d5b1129f432459b508927a52b7126f67bd4368e585f72ca0be156c7b,0x42daa0194861bb357c8aeb9ce121d3f7b5f3530f104076fdb756964699c1516b9c736f1fc26e6778352f1d77b2c1485042a8d3f74a077ff25c906ac1d49ca3fdfd45),
    (0x42daa0194861bb357c8aeb9ce121d3f7b5f3530f104076fdb756964699c1516b9c736f1fc26e6778352f1d77b2c1485042a8d3f74a077ff25c904a2b1240c4fdfd45,0xc03bf727313157892d362be162ee70895783edcefc646a696c15dffad26bc75a4038b6c27c3cd97057fd519c1dea130fca81ab166f010396f94cb72242cf093bd5c,0x284df7cbc152f9118f9ee5063978f6332030e379793d7008e621fa46dcb104b622c9cf84abae0828736b57ef6c640bac832cb018f7998d0c576374acb64ee6b5b88e,0x148eb3cd75dbb7be023f1564443659f3529f75211cf6e3d6fcb4ff118319f05c641e038c8a5f9fbc440392b32686acbc4f443adda5ba1c9eda3794951),
    (0x148eb3cd75dbb7be023f1564443659f3529f75211cf6e3d6fcb4ff118319f05c641e038c8a5f9fbc440392b32686acbc4f443adda5ba1c9eda064e5ae,0xcc3e71b880be1814b5dd5500ec8ce7f048767e74d6388cbf6851a812c6ff382a93e0f2c43f9d2fdb4b42548403fbf4404380a8d3e06fda3b075c4b74,0xc6822349065ebe00197cdc3cae724010bb3e7fce84ddfcfdc4b94979ba9887a96cc6f041860a5128e1b4cae2c57aebb4780c93e11898511e231d4c52,0x1de6d6fc4e56dcb74915f091d794dfed8f739318e44fd70a29c17302330e6dd14d0f1604ccf064731a27890dd722f63c4b6c86bbed1c8b15c8feefd),
    (0,0x11eac93a442250875d036cb6108c68613dd3d254bd2a9be9af6fba1eb91a393d620011d578e874581a7ffaa731de73e4e27f60ffad4f421bef261be,0x9d781bf866c8def3afc94a2a3f89541a08eb08d257561d56ed50466e701789b2261d009b8b98f0d79a1f971bd9e85098e2fe6266c283932351c62c,0x1afcf59f517503dc0842f7d72dfa2bbd7337038036c134c7a69b10fb1e90b1c3ae1bdea548dad438f20c387c686b0564c502994c145),
    (0,0x183c570abb417d44e6a0ae5607875658e368c8d0eeac77b3c2d174dc9258c09a409263b3dae09028bc7cf3db1d468a0a6b916cfa0af,0x18ff3633b16da700ad75c67f642aa8a223c1bd0f7a7bc489515a933382dd85e36bb7fcb4633284e420d98d9a14bcf9927e5ef7fe238,0x8fefc8a707c569ead6ba7f264a8b93f2667abd56795bc428cde5b0694dac7e49fb6d9fa4673ceb8c389c9c56760412ff9723c4646b),
    (0x5470c6570739ca7e17c7f3b8319b2d1a42331a4e90bd1eecdf2c7dcbe3b486c5b55c44daad0f4dd0ece02af9a8d2eada6fe3fb8698,0x8043bef3732f02b245c7910b161316f5166c928acbb8e7a48ce26a3903f0174effffd49ef224c714c238bd435f14efbc796578dfb2,0x2c838ba4c46e871ccdb9de4d133a378bf89c65722982f0411b59086e49ed2e94b6e9a99bf164d70ab8d36b9a46a1d7d8bf046af0bd,0x1e1f96b60f732de043a12d7d81156bac48da92b6a4efda8d876c2689abecee8a2f4b812a54b907d77030c76682349c5),
    (0x1e1f96b60f732de043a12d7d81156bac48da92b6a4efda8d876c2689abecee8a2f4b812a54b907d77030c76682349c4,0xc2d701012d7c5c7d5e2c6316fe49fe4c3c121be22139c39c23dfebcfd19c64280366e64b7e7a84e2779ceaa55f1f3,0x175d1d72365aeb8f3bb370662a723460e44a78a0fb7de1b7ca285faa77edf5e877c58807b94b7c7fbe13502adde3740,0x3c3f2d6c1ee65bc087425afb022ad75891b5256d49dfb52064cbe78b5b771f27864a934aa85c4dd548b37a380ee215),
    (0,0x1b7a515ed32a6942f3b6fa87340becbfc4d59b2beb79432bd14001a24cde466aab2df9e545a02959415235642f7584,0xf22dec15b4c4bcb6e609ecaa9406e7b2feb624fc299e7d5e214a9e5dcd1d1e76adeb7b21ca760d965325cf9e6ab34,0x14150f240a4cc9402d161e53ab639d1d85e70c79c34a91baa3a020e8964913068a1f12a55a588a45ee5e285ce45209),
    (0xb46413188d53897aaff2b8700cbb9bd893e0478a6f51b83d67a3eb64b50494e042b098f31212fd66a6dc195b0f716,0xb3c1ea933079d137adbe3a284108fdfcb158cf9089357f2032136be58b673782e17c21ad4b8df5ea6236268b707c3,0xac9c30886b4c329b43e587aacf67aac9de1808c13b9eff7d67374a929b3216081c70ca7da8a900a7a0a1dfe9a5e33,0xac38848612c92b9f2833ef3d48697e131759b9fa9dccbca0de86dc25320f846f5aac7bd123f52ad2ecf0f38a5d),
    (0xca200000,0x3b01233b7a8461838854665b913bc2a759e75e9f913fad220bc9b6c44580eb97c01ac1c8342b238b095460628c,0x58495dc68bd267ed8622e299fc1d9cb1aeb6494eb7a9ade9968a0b0a2cfc8e1f4a99ae1eed8d244e0973019b96,0x97be96657d6742bfa5a331fed0044e91752f54dff06354039acd8bd316be26a6a6c54e26f8ac81b),
    (0x97be96657d6742bfa5a331fed0044e91752f54dff06354039acd8bd316bd4a6aa750708a1eac81b,0x1adb72208db311bd2a52a70411d6030f4a652848d78ce8ac9eb6bf52843046dab6cd89627b1377c,0x7b0aceda336da5d88df85c06b6eab35e5928d3890dfd6c26b2eaecfa5bcf8c36c3bcc1262ede8b1,0x25efa5995f59d0afe968cc7fb40113a45d4bd536dea60ea514b1afd08d08e852f4f294fa770ea0d),
    (0,0x25d78490348edfdb685e81e7ebd71c8ae4017d01c7a6030b29a167dd2c0637a0266d07e9bbab2d1,0x664eef0641b9c1b5b0bf995ef8c42836a14fef97be6bc24e6564dcb6ad57aea546f2204c11eb08,0x1d6b1064e3ef8676aee97c4b1a2cbde05ff85210ea7b1c0d0dae162ac08ed0e76e0aab09),
    (0,0x95f6580c352afb27e5644b813cb9128fa120c9cbb5e473ca4c7191bf1c08623df9808db,0x598842e715fb565e78d7cc561955b7152ad0b50a35810739a94f54526bdf4a959c8ee6c,0xcced4a258c9ce91b6622baa469b50ed01bac1c4c07aef887dfdc5c9d91c659df44cb7),
    (0,0x2c5a8b29f83a8b540083ba6171eeca6f07955d8068c5f6b36485c09a165cdd6dbc6b0,0x1c1f49a7d50dc0284465ab4ab2a106fc1fd851cd53d55e97f61af97f27c2386cea98c,0x82454c12980053ee283ef3593358e4b724bd521d66ad613c9e179cfc5),
    (0,0x12a8cb3af26adddfc1e162228bfeea6a557420322e11167c96e5db0ff,0x693b8d74ed5aae6aaebaf24771e26214a1dde48cda6f60507ed961562,0x2255c51f95cd1238c2e0f14a1b211e3c3fdbc82773e9d87dd),
    (0,0x17ee99b97c624e59f2e55970623e7cf47630eec223c18f2ab,0xa0ff76a34fb5d8421a84a429d94de6ada95e3454f1fed21a,0x27087a597ae822ece65abd2f2f39c6e46b3c37c4ea9b7f),
    (0,0x178d515a6c3f5699c3ad7ae8fd4c4410e2d100b2537d7a,0x15311b9758f6f3963544f0cc4cd1ebcc54d4e7b0c1608e,0x2d75bc600acf5dcef57d5b055273adc0be16a3a5ed),
    (0,0x21c5a86893e9f6519c0d7dc739fc05052a8adee906,0x2208713a5b6c94649fb9feba3cb6f92c13182b8ea3,0x5bbf672908d02f4295f1b94889c8ea6c7037),
    (0,0x3b42fb7740d5a2f254e3d189f6bce5cdde79,0x24442b97da7dd4f8494434f0c492125518b8,0x1dbc52f46ab4c9f324786837524a5c1),
    (0,0x10d1401d160f80353dd2529ded0221a,0x154aeee40b308b6624b1d46631af2c0,0x7c45c8e8eed486b5f6c3),
    (0,0x6ce9b5b98cab5b2e29b9,0x7aa6e4592de090681500,0x16504de5e41ba9)] (by decide +kernel)
  · exact checked 3 0x19b8906c203418302040900c2d19006c205820e041429c1ceb82499074a2341c8e2c183100e083810b [(0x1be8bd757fcf02b906540a8d92c81a8f46f9129447239511c88162697fd3414979857ceba6824cfa5ab3e5f441390dfe64f6d816195062deb4545ad56cf1898be0b02d89351a8,0x143583e4d16d4fe0e014e292b6223a7cdb6993013585e5fe2a1f749e2e9cc4879fb005075ea413906ac7e788d9a32a81649626b554643dd948e3703f12532931f4e39d569d54d,0xf7b28f43d2d3e15431f79549b7b0a068a72bcc7e6d302758e84e8d51b1a43da604bf26dc41edd3569c4e82c33cb43a4e321191e566790558fd0759c4ddee6a04376bb476965e,0x3e11a748754dc4b2ffc6e7ad8706b9826a0ad89c667bb470a01274f5071440fcde487e9b0cbc719fb18f0ec8f55b5df4346db6477e9b56aeb2d517130894557985ebc9),
    (0x2e2992554cd689f58dff4c563fb07a06571750d27df7a9c413e63f32fad4fc700375d09a4e91bcf512d65a701bbe99176482697cddee63d9cb518974928242062285f7,0x273be68b040109f0039c08c63724e9f920ebf346d89609b264346056514ac11ae990b8d4909cb86a5313cf0c2806b67cf0f3ed4d577d6d6366b600f2dd651185dc164d,0x9006c7de0f1ddc3e5a08bf7fb50d4e2758fc24c90e5843361842ccc4e7ab2a627ca137d2bb658c9932b6236e86d4707d808548ae33e8c40054aa0cb081e517e7de307,0x50a0a627b1b7c03143b310fcdd1ce9235d8e1ceac0b8be08c442dd88c61cca17f94a08dfaa68419f4b5ccccc43729867e08f3fcecd947e23d2144c937c9),
    (0x50a0a627b1b7c03143b310fcdd1ce9235d8e1ceac0b8be08c442dd88c61cca17f94a08dfaa68419f4b5ccccc43729867e08f3fcecd947e23d213bd057c9,0x4cffc4cfd01e34d74b1e632bfae9b276449ff3f781df866482e45bffd3a72a9803d6d092f1c6799eb8c12c54acc53310610125b8079017c166d0876e92f,0x4bae84bca5d8884f3c82bb5c5047253f60e1bf8fc776a6fcf4a6e387d130bad5cfd282dc11f2eeec9ac69960f01f6b2d6eb1864c80e720c71155b4149d3,0x19ba2372dcdd731509fe3644797e8afe2ca2fa5bfa5eed1bc7f2aae8d0f5b6892c7a80c211b21facce85c294b1e7d23fea3219d95d8a901eba61eb),
    (0x40a064fadcec66a055b0279a1552a64eee44afb7460c4cb56bb7138e9493eca441111c7d6aee18f630109004eeb96969c683bd29bdbdaefa8bf31,0x1946b1a22989fb65a79b2f1ae41032c2068d626ad115da8fe073de9ee2212a1c6bf11a5067336658f6a44c14a12669c1a7f1d738ad7387f3d949a7,0x862d5508818870bae64fef919ea189d409171abe859ac99537a78834e120128986045d0827eabf3aa923b557481a9b2413009d31fec9bc7d79ed0,0xe12ac8d99a2b51ad32437f0f1804c07c0e52f3d40bff5aa8c01758eab2c23341c5d8a115fa3fdf4d67b8a7e32fe4be78e5461fa2115cbaa4409),
    (0,0x47ca9b74883ed75ef76ad4a03f2d8bba7325e8dd0ed94515ecf51a2aea62cd96a513a215c1076b6925d625519eae5633468fca94bce4cee697b,0x8d9f2172107b579db56f0436009a7116f14b338d30ee34d8f48429ccdd5bc1681e4f4ef12f4ca9de20be8df7b7de5188922d20ab753be39326d,0x1352f6a473612ce498b623a6dcecbca7eaf88834b5ed62653a0fbaa3d964b32040983316f2711c80dd199196d3fd777787a5721caa37),
    (0x1352f6a473612ce498b623a6dcecbca7eaf88834b5ed62653a0fbaa3d964b32040983316f2711c590a2c55b3b539dd055be6351caa37,0xe964cc429326c2212a36c5645806bd6e81846278eedf25e8dcc2ab6e205f428810806a528643d8cb3e2b9423b12ae6666efdbc5a86e,0x12f39348e744fdfe98f0e2857aadac5175b6d83b0664fc77aade086d7e99e180946c2f3ad9db5ef5df012e9f2c1114bb25fdc560eb28,0x5ec992deed8f0c66163a5c968b2dd5b7b14affd71bc1cb4ae5d29f96a10e59825cda33b80d82113f82b445eba4d81afea1bf5),
    (0x547b77e31132ad217f9ad2262a2af53236bb83a3cf365935cb9bdf2c8077ffc27e4bc483e3feb49c011f840a894ba2e4a6e32,0x4e5f5d9c7f138d611a74b540653d0a4451fd604d7c1954b15b39651f3d39ab6f6b0710054809b6b761e34705bc81e92872f32,0x2bc3c76735e2d83103bd814d95e20a7b62a00c33459ab1d69a8ee1288ce938b64ed08da7bd119b5bc934736606573744c6a2b,0x213d9230b84e383fdae847bef69823abba51020c4fdef6a254b70f49885f0804299e684feb4de44bd40747b3f7932d77ab9),
    (0,0x1b436e0ab418f3607a05e8b5943fe3be1dd830ffaa14fdbe38b496a7b1bb6d150ecf9e9c6dbe3d16d2e5c6487f04ee41bb,0x20f43799caf3c366a33c81a6f7ac626642e0da04c9bf4f3affb67c2a2c5fae4ce477a70f10f9794da42fd3f137b682d3b80,0x1a2eec752543207deaa8c972f960fef3f85f512b919f15c4677952b8c44baa66ba8968bb7cafa6c175d9ec8c812903d53),
    (0x15faa916e6d72ff01af61e9707e176fdf48c606917e063ca018d9499540a89fb3cd7c87d406cfdacd60c95627c5f417ab,0xbba308f389dd9c33213add48a2c19f5e722a9ecf0b03cb870e8399bd88dff06bfb463dc54b958a929de59272d17381b0,0xe6954dcb4fee9ba6f3d464c21127ac69a0663ba6d8ffd68aa310bc9c7aafa37bbba4fc5cb97a3f3f8715292cd0a8429d,0x50c3442d301bfa6c3ae6e32496f5fa1d6ce7bc8a64eea652b01f07f22a91f9651d1917ade75591ea631991637d),
    (0,0x25d48b993602f12362e2a7ad547560d6fbd2dcee5ff7cc3417504e5ac591f8a59f3fe5390ee1cd845884036130,0x3c7224cccc124acf47eb0784b58a4b32aec5a3e1d598903a9facc50e86028fff976e5172ddb5d0601076e679ec,0x2b900515411dd5263da3f4dfe5961d9e17378fd1f603d679a0f0713dd34a26a9d04c7),
    (0,0xbadbf77176c6bbc0688ceca3c9b26e4f42d34e8db990ef6a5f7796f0653fe60e419,0x1c3b96f4e032841d618b9aab9f787518047b9856c58104cc7f69606e8c6232d9be85e,0x19a8883df7e1dc40bc3599fcb410c23438b788fe2a996d7ae4ced5d0cb7),
    (0x19a8883df7e1dc40bc3599fcb410c23438b788fe2a996d7ae4cea48a914,0x15316e81381a449d8c5ebc39f56090368a037c16008facd3b8a63109474,0x11820e8cf246950a1a723787600ba9c8334b4dde4834b03338caf42eb89,0x12e55315e7ce426a876b077ca4067b7103c74231d120822e413b9),
    (0x12e55315e7ce426a876b077ca4067b7103c74231d12081fcfb016,0x202609b73115c34acedf80ac4a2238c735fb55c2b6d169832dd7,0x89ce2eb5e9f27624209c121294635e267cb0eb41d570c396a6e9,0x1c60bbff07f48dcd4df258e9e8513bfaa6a5a9a3f9ff7),
    (0xeabc9d5db6611aeb265339c0806bc528f85a20b8fa79,0x1539a7b9e6d2e5fd95bdaed050ef581e2ef3bb4548fc2,0x1aa854a15a15ae2165c183dd6683289a6c9099b1368b3,0x169d53d84d96fbd70673b86d85bca8af2052ea4d),
    (0,0xb976c7ac62a79226e4f21b62b3f9c74eda1b793,0x1008a44d4f3c7f368963e50a70f96691cb8b52e7,0x8a36c357f730acd2e9bb7973e00961c7f6a7),
    (0,0x38720bfcfae954a6bdb3981573329fa53d9f,0x657547f3d4d39abc3a5114354702a25072d2,0x1cfd4c966bb66440f02918f05193c53),
    (0x1cfd4c966bb66440f02918f0204d8b0,0x5808ce156921312e0dc5952ab8f0dc,0x9acc001e48b5d8774f8b871b115ab1,0x13d109a1452fc6c1c810c78be61d),
    (1,0xb76bea7277c8265420cc2026c47,0xc5ff59e9705975b33dcb772e0a6,0x4b3c381cb1ad555fe15e49),
    (0,0x2c519efd546794840401ad,0x1f2c84337011b560b694,0xccc8b84c15fcf39)] (by decide +kernel)
  · exact checked 3 0x316201e0c3c107021a08a0e69f2481e8ac70302161420dd4527e9d083a86066141b080e0828105 [(0x710e2bd4e4d8c770237c0eafc84d86e27be3f7d2cc6906da3f03eb352c5cc76c8a48ad40274f1ed7cd519b0bca425a15a1aaaaaaaaaaaaaaaaaaaaaaaaaaa8a13e84ecbaaaaa7,0x21884bbf625282372958963c27981816183e950b7cf8b8df8d3d66adf0f7ca0e0f370bc726a760be9a70da2f0059dac15901b241b61f5bc945bf2d8e7228b7156aa4e7d67880,0x2d4f33fbbcd42d88149d216593538a8aba302cc1a170afa16ce4fec689d1556877284f575e45316a752fcde3d39efb41d6e64cfbe51ca8a192667cc382cec9d63ba5e0553148,0x62f7ff6a36b01724d55d8dd06db0b0bae24dfdfc366a467338a4110885d0dcf8de29a050ac163a560a6c90fb3c77cdb96aee6e9b76619917b9fe6e7d0615db3d5e929baaf5),
    (0x25c943e18ff812528b13bb93cb0d5396f5189dc72d101e103e9ba706531f26c93906f22506852bc42daca8a26432e59e37bbcf88ac40205081fb27ceceadc696df7923f7df,0x4f158034e7a6e38f28071f51af1da99de71f53e4bbdc5aa099848d127f2dbc56b7b0ac1ef2057262123f9c707fa10132b3eef1fd73ae5b65d3666ad7d6cff2218cdd9bb743,0x341c5c0024cb141c3fd47b05285e1df3ae9c2dd8b33315b59a96df314d6122f8c92c5fe769d2c9dc92d64932307a49966f4dc08039b0ef7a80bf30b0babe5466de2b765ec3,0xb3c924ec662407033f359d3bb5c80da1df48c6a92d84d96ff5609e29c4cbb660a65457a65651a0071e67a28a17b1413297e86b02e552eeb5f64a35e05d9ce3d),
    (0xb3c924ec662407033f359d3bb5c80da1df48c6a92d84d96ff5609e29c4cbb660a65457a65651a0071e67a28a17b1413297e86b02e552eeb5f64a35e05d9ce3c,0x878d3aaf47d3f3d148047338aec30740c68b317adb57fe314faeb830d900ff5d4adc29250a1afd590f68c2aa984712a920ab42da4c1a174f5b77d533bc033a6,0x3d6fe367e8c78de0c667a6d22a4be5ee3d21bef4bb71f499fbcfa7be60c941e126be2e58f88cfac1a881a0a80dd5e94e3f352d917df39bd34083d1a3c144d9a,0x7c60970076d9c2adf3fe3e6638c32c68f1492f63ea886d861bc261ed09914cf5bf9f64917c5aa9a8c34f3650b92676f2ce2cb2c0412d16d05d45ce245),
    (1,0x1135c07a15d3d4707e9124b02a490f38b30a260553d0524bb2d9c6e6f2a76ed3636e36689c0226ed341f210ae76a0f4f2f2a42dede962a5481b7bb608,0x46bae499ce8d78b8e5e498ed295d31101bd1b20fa306390176bee6d361a1c6a78b26e9de9c7256980719deb511f01005f44962254bc49a6edb84f7d2e,0xc36a9f963e4b09361d4e5ff180fdd01cfba20780855a38c205e7b8a707d819a414559a027835820f2b04d4b4372a793c02942227e2640dd895),
    (0x1704d6d6963cae89b109331a8927e368e8bdae108673d6decf29896fec7c066ebc7a1b02024d78961ea21b5b6de39876b75a04d3c0dabb8f65,0xaeb7963893dc27289fef795d2e088ff6bda8376359f8e0dccc721a3c822b72373271e76b91255d34ff6fa598edce685d2bba723a6509fbab5a,0x90f1be02ade86938732a82cfe4150aa86249dd4f0a34914b15ac847204f4526c558a723f8775973c45b60655a891814fbfc6c807ce6be0b30e,0x3e8884fce0bbd9fcd62d8f57856ff0ad1d5291c2ba086415209c1220fba481f9dc6f240ceb8f5fa3b694d1799ac8d1d6bc70c166d10234865),
    (0x2bde3aab9a6ce0f679b7a2780c3222972492b6fc403ee1622b6c56f6dfc9ee509d0174429c05af246b5f833b793936a5a9dbf0dba70dde3dc,0x660add9457c85c0ba50cb132299d13ec74448f709e0d832344995f26b976f0683cfca06e8ddb98481e755dc8d1d12b7bf780e1fda6f87f0a,0x394c78803cb90f5c4706a104c24637ee37afd3cf26d023a52e1f6bbd307490c38f4c3a8f4c20c754fd3d17c45dc60c6cc3cb03f26c42395ec,0x682a2af797d01977ad0449ca4cea52c2df565b74727c4ca53866a18c1aa7c4ac09fd73c473bc897d9414429f6ac60cd31847ba34a83),
    (0x682a2af797d01977ad0449ca4cea52c2df565b74727c4ca53866a18c1aa7c4ac09fd73c473bc897d9414429f6ac60cd2f60aa434a83,0x291e8270f23a7f873d1d7be519812054bd53710d4ab8ab499796354189339c52c8e36c70f09f9a0f9b531bc3d50b63b16eaf2f571ef,0xbf9fd61a02f334287828ba2aac86fe7973dda35fe22f654c2373b8d70458564fa682b39ccbc8b5740d94bc8efeeedf1ddbd41f1301,0x527a5e1982a5dcd685229f488a1a495985704609f4688ea3c7e6c02e5e8d3cc422b4e45b4ef6740de3f4b3d80f6c05d9907f51b5),
    (0x223d1600000,0x47cc057ec470c54734eb47f509a18965e9d63442d848495b15adc0a031ec197f181f34b7cb155a6cf24314de577f65a02551fba1,0x30126cee4cc8699a2cb9b7ca72290ab8355cc45285ffa4fa46f3298c4d9b975437aa7d2b470e2d1d7f056bdb3b3b747b0bab5a69,0x1c6399ce7042ba545618d317d97c18e723848698a34acc28e2734dea7b948a889a174d0ec5f417bf75322c1be12e634bd23f9),
    (0xee06aa88c10fffbd20bdfff06e27012205417f1736deb02417f69083403d1897f64e9d8612f9d282394afe07ba33ab6ea8ba,0x17157281896b777106ee4a769a009fcde5cbf6cbd37c045c5570d293f32889ede3bbc6bfe819dca50bdaaa207aa880d1bd762,0x360e7c25bbca470e4e743b4df59f6a197490c088ada80f0f7f16cc1d3f2df33030f3fd85583b1142fb449f87496b1b44700e,0x16b614a5269bc8437813dc131463471f4f9d387a1c3bd6871ba558eb3c76c1b45785950278bd60cd56f8ae5fb8466b82712d),
    (0x2096c25bdf000000,0x97bc999ef4dde4e223878c31f3a637ebe06df12f73aea013c63020151f1c53001ddb1c0e00d765243d36c0d9fe6638aba05,0xca9a2af3c249951980373f6dc344b66cbf29f92c858a59734e96227062183c14d8cf432dc0462fb8650c68bc679ff29e0b,0x763703e7186bb804922a7f11feeb5c3ccd150bfc2d6d8757f31b85002c13480db11205e9cb70051f636c2365f377),
    (0x763703e7186bb804922a7f11feeb5c3ccd150bfc2d6d8757f31b85002c1347e5de24ca06acac6aad37ace665f377,0x5e0b6496389f98988a1cb37dff02d19bf1b4c6282a33c871450ba6c9ac72ca3bf215774afb0f7e59ca82facd33b3,0x31f7e081aacba0201561121874967e94f5f8fb7c178348becc01addb1278fc94c2867d4bd784309b784da930e039,0x314fe8bb677942b17636aee7337982eebe81d993a97dd279b886d27677a16403995f26b330edd0def),
    (0x10734710a09751dc624affda0d94528334d2c5cae2826ef7a814582277e178d4dd83cee5b4a05e715,0x2c426619774ffda72d8788b48ec7fe378a350fe8bfea253af1ebc0fea14b80b7da95224b1c117fe18,0x1368f8e87b5b942660069981b645c44e6f5addf6fe2edde9bc20293d22bc7ba35ecd65ed954d81936,0x13d952686a0d634c42e751abf484a22fcbe08b19b62adb03003aa1097e415cc4dc7d79948def283),
    (0x4bc212d14092ee826d01711741b7e440370e1e36374a73bb8575b4521538fa712e8906fab4f9a2,0xfe9c8582415b6618cf822a02b6e87ecb9c840f044e13cddb95a192fa6a76902958d2f473d690bb,0x10556f628b7f31354f522857812d5e48862fd4e56b8690409f16873e336420d0c7b0bb20c4a490,0x1524060a6fc6201d23b2764835b08c821370ac17d0041c395a3b0a0aa4d78f7e87869b99),
    (1,0x7a3d59db3cd3be4757727432f0eefdcbe7572ecb6c643c0ec7a0384246c21528ba29211,0x120f22f41ba4282a06df7129208be4d018b4687d059f1da61b48dba94add596171ba6ff4,0x43a679baff46cd2a0bd4adb3df01c1a03e36e7b380f41993d28b35264287e905d80ded),
    (1,0x2e8866217fa17bc7d427ae4616712d9316fe5f6497ba6f0047a768facb84c747c994ec,0x1d7bcf493f07cc273506ba3e484a72468c583f7749f18aeda76054eba34f20186f3108,0x21299b5cb238330c0e0607da2b75a16fe332fade8b3ad3d69ec0015f0b8a089),
    (0x21299b5cb238330c0e0607da2b75a16fe332fade8b3ad3d69ec0015e7bfc089,0x1324c3935945d58d96e3ebacfb38b7a1cc633f28c940ec94bc6d4499e74a305,0x179a36f93e989ba9f3311a2c10ae095a166ca3501d9496d09857af67b820914,0x272af0c73e8fbcbbdb6a09dd5bc80d8553dc4c89c929ea234c0ae24f5971),
    (0x1eeba7d82d7175d588690b0caea472b96ce86a0899c298bb7a17f1fded5f,0x203a612a511b7859599fe22cbcbe318447d77736ed2d52241d1a392bda29,0x84c2936dd294df99fe51dff44f9711b6795f311cc542c764d6eadaa3e1f,0x3b13ee138769294c46ce9b12cdd950bdd228d0a90189c149ad1),
    (0x31c8de376dff07a6f3935a360e743fd81e08d56abbc8118ed9b,0x11c0d106e3e49610c9e3e93c31165b2a32a30ddd37e51e7c3b4,0x305683ce8a2cf295b66ad033b01932455122f88a37542d99ec0,0x1a41bf251fbcf5e903067dcf7651a84d9fdbb8389563d44889),
    (0,0x17804021880464e5eb77b650b8a7941b4d4c21d628c10e8510,0xbae7f6a7f05aae56b0f80e03b1063adf7b48765fd86ec26d9,0x1674604ce7fac51f37d562988c582bba89c9176ac9351),
    (0,0x5a71822ee20e7e7ad870d5ef1f44bb3b5abb5c3026e4,0x30e59a3562c41775e6e65203db0d45865bc9b7e7c9d0,0x457cd6ea7be6cf683054aa1ea7a4e4e7a2cca8d),
    (0,0x665676db631ed7d478679b28694a9a3f97ae0f,0x179a3893e893c975f2fcc8bb79a9506ed848604,0x2e5ce2a0dec84954bc88fa3563117fd53341),
    (0,0x199c0d65a5a00e9ca4625fb6a5e586584242,0xb9b69050b4317933163a85d0e1a7fcce0b6,0x215d756f49b50bb0fbf6197f),
    (0,0x1ebf60ef6bf66d6350077c13,0x1124cc9a08f1654214831f1,0x4c435590a877d802c10dbc5),
    (0,0x35b04ff106956823f39267e,0x3b11e866d1a6373817f0701,0x2f4b44080fc25)] (by decide +kernel)
  · exact checked 3 0xd61818850b0414083022839b347836103810309406356792df589074203c183020a0900d744c883ac383e8606f0c1506160828102 [(0,0xb2a382d46c70adff57849cb1a5e250141d7968b9217ab5d74a92f876baebc475a311af23bb1e97894b4b7719b2e7b08b70f09b4b88b40e77da218a7293483c4ee9438665646dc,0xa92234afae898a38bf10a017cf9e88b6c0dc7978eb7e347042311e5cb4c4ac9b961b57fcd4dfaf4bf6049eebd2b99c59ab5d0afba21a0483ea0b17167e5671b2426b7cc3c47f39,0x478264cb072e5b07ea8fc8bfe27131d24740b083832302ad2eff869bbe4e6dd627af95e478730e5e67746a74677bc1ebb49b667be1c18914614f2f38694818f1b3ba3e8f27),
    (0x382ad43b90beb2c651dd0794853cfa2592ed72b71459ee145b0875b6593fa6950cab5ab20184a18839b32bd8e33da9fb9202e7bfe318de89c1afff1c9762d003c29a35fa57,0xa65b34f7affa766e7bb04294b0e21369a585aeecccebe2e002c65e40c1891e166351fe46fbd5eddacd0c0c304857ba2c78c99cb63e637e6d4ab3871af4d8d2f049bc0fa50,0xc15d861a271aed4f3527571a2ba41a1640d872ca7dc9d6f3989715295568fc01ee15acb21d69e16766e61be4adefbb565f1abd083f8c6bf5843cf69c49ae4b94bf275faab,0x17599913464361a48b491287cc8d738894a768a8549db7bb2978022867efd045ed9c9d2c69ea7cf263e5a095eead2e8d2417bd8cae5e8f1536162ba9f1a7bc4aaf02855df),
    (0x17599913464361a48b491287cc8d738894a768a8549db7bb2978022867efd045ed9c9d2c69ea7cf263e5a095eead2e8d2417bd8cae5e8f1536162ba9ef9e5024f112855df,0x70c610ef9e04e3d5da1cc5838bd306922a0b4afeba4f22454b8e5c01e93a579daa27aadbd1f2e37aa9a9965b941da747689d714b669ccda6fa5e07cc4ec1806f41370b3d,0xaccfec0bd4078046417817fbdc20fed57df9282e604d7affa3ad371677a76cf33b116b0492b3446017c62dbbbc1750b89b691c8aa11be380d39106e36e95092b569b3e44,0x91cb89d601a4b916210073b3d17fb22916d099f59374df19fcaee1c41894b088ead7a5ff0edd6dfb92f6c81acbdcf5aa21da9d4e0c36e55fa6df5cbe49c85cb61c1453d),
    (0x115026d732fa91b1cb9a2594acc7fabcee0eafd5991aeab91648ff2c73ac8747891bf77f5649089c7a39db29529072e6e265aad867ababe0c1ee591c614372cf85ebce5,0x7f4b815b9cb7994d0290d8e7be2f3136a833ae05642a95a88c7eff58e6f67fc055ea41991ba279b25aa45155e03b83202a78e3cfb12cefef802d97598e33627228b0dd,0x1d87943fb9d81c998118e1425e8702663f69c6695d3eb4b3cc0c574e680722d26c2549e1386e4ac4c5c1e99c63d62ae8da47f667f2f59702a62b4fdb05c11c62e450d45,0x15385fa9b9b66ab6016275029d98a37a1ad21e4aeb6de08c2d5a8f4485c186b9d6bd76e1972f855e002c4662f109f0a87b022636e236d796f57a7d757e5dd7),
    (0xf4573c90193abbf046877ef8e559bc407c0b118368a9c92dab840259b7f7e410449e727873dc3906c489bd01423136576d2d26ecd0b7a8d98a6a9abab64f6,0x11080a4cbfda379555620a3bc8a002d0fdeb33bd7378b6ed0ac57c7242338b83d989581b624c80e8a4ca7015f3a706da97a09ee491dd6924153378e7597f4b,0xce8efd44845f3c5a1b29143679421c4c53424891b9d06c3274a5409020450ede0a9f8b1a5c7f1ac40b0e5fd95a9178d530c37acac94c797fe7bdb7420a666,0x379f71d59c80c6bb443529a51c4cbd14743712428265b03c38a5ceee3b7b980cb9fffa508d8c3c789f5cc2ad3fe461a1243760b3a3d3f9557c4d61cf),
    (0x379f71d59c80c6bb443529a51c4cbd14743712428265b03c38a5ceee3b7b980cb9fffa508d8c3c789f5cc2ad3fe461a1243760b3a3d3f731aaed61cf,0x373159f937c72c68ce88a228cf5da74f6c33afa960b335347dcc56f0a8a24cb1cc42c1671ed187b23406d83fdae011c75d399d7e1ced0042a3fbeba0,0x1c929c8b48b0f75c6cf26884cab46b044690f92379085d5cab1525b12be42d138803c090c5fd50d882ab397b7a8155f5065de3159a888e6e29c1eed4,0x1dadd3c526902adf29b4cce9fd53b0214be60b42da57c1984100c5c03f4227168d9ba9d5637c66f828adf384270d0a5dcd84e591),
    (0x1dadd3c526902adf29b4cce9fd53b0214be60b42da57c1984100c5c03f4227168d9ba9d5637c66f828adf384270d0a5d0364e591,0x4e7442fcbb39c3fd0860e6616e5feb6f6a464f2b29b174e9fee5c693fcee40555bb70ddc2f41ec05b6279d39f51235ab525b414,0xce65a6996224d36869736e2bdd15fca510363fcbef3b48ca75ef0f4a6c4c0f4823deb8ac21f72aaf19a82265b4aa0138c99d995,0xd305b175581ab0533c3ddb391934579067a950acac79e1427e734f4b298781eab9ad7eb93bf9108d2d6fb3933c4dfbdf),
    (0x8711ac2efa307bd276c49abeaf663f8ec5644aa2e8ce86fb20c5d5e191654188df7c977532e7cc6b38a4a46983756905,0x259d26318fbb2f97391b16cea5fec771cbffcfd53c240cb292fb82c2c229bfae2e1ebfb375dbdae20755a481698a8238,0x1645b23a38aa4115b92aed747c1e4cee271a7991b07f791df7fe1ae97fae51145514b4310353764a39f94eb3a1b40039,0x3475ba2dfd0303e7018ff9ab291009bbce6872fca01111308b62b75f7907cfde2f61e4ff8438868697c86b41a23),
    (0x3475ba2dfd0303e7018ff9ab291009bbce6872fca01111308b62b75f7907cfde2f61e4ff8438868697c7dbb3a23,0x23e385cb4d98c65df64e22b2d2e16444548fc74182153a2678f144b18228c1c49ed376cf29d20cb69f555e7fd2d,0x24f3550cb9fc15e6e418c15d05c5398b0a657fdf66ab13c400fad3f3e2cfc8315a386f72eb8e8e6274c4eb71771,0x161e87fe73012e22925d7c7fe502621afda7bdf15a1d15705703228ef3234a8ec6bf6c4d92a40991),
    (0xcb39fef9aacb6fb7d6b81c8a2fbfa053711d0f9831894dd2fa8ecb9cd30d9d42a5b1001dc211215,0xe47b7de99e98585d7396c43e9746376ba0426a21969af13f5d87627095c42884e438d69d10b6353,0x1ed2f7d4bfdef0f420353b7a96556d211ef24dead73b23bcdeb3cc9fd577e504e8b8891e37ff752,0xe71fac584930e749e47805385e2359eb019f4357bb97bc92cfc597244a06e3d9d8e1d0ac0da8f),
    (0xe42e63e980e4bf66b38d11fd8605e192cae5150182144a12beb1b670f615806158a53af3f2901,0x57d596529228aa9d5102ac7b1cdcbaeca33c959ef8728749a00447fe71dbc5d3c4bc5aa1973fa,0x1e4277c8d812167e49417bbc6c0010715ead65c592f0244c993ebc9bddcca1bd93c3c0ba32b58,0x440242039d7b43780605e41c5b424f6c94c7dffa2ded3e954075b900783d6ddaed7caabfe01),
    (0,0x354561301426eb68e4b3f326788d42a99b5ac8dacc94bda1a05ff0d3143b55f3c9e850f61b9,0x3ca7c963afbe8370f9a3d6e45c263e42a795297e6007b77179ae26e8fca4b864ff216e9654b,0x789a4ef2f61908cbbd850fd7d1503ce83c9c8523a1bfe5e3ba93fc6bbadd26311ad5b),
    (0,0x352cac1d40cac3fa4ee897dea9121cee46ce5d4e37c841c6da309b3beb1e4e53cdfe3,0x5ae9676effcaf209fd80e3c5cad4b04fd638ee1059aca8ab0a5b1d29d7098a3b97729,0x9d85a096274fb7e589d25dd5f7443aa77dbcff4dbba8453ca56f6098af22044d38b),
    (0,0x33b70fd9e71d1a1d640e653d0e26bd9b71c44cedccfbbfb120127a7490d56c4e3c9,0x6c9e0bf7e223a4dbc33d75af458002dbf50c83114a19e319587a565b82a1bff4d2f,0x84d83d2c5cd522f9d74cd927ce34e4392e22b32174255c9cb91bfee6db3),
    (0,0x4507034e696a0f2f1f0eff4d3751c2c9a2a04b76837c255bdb2bb1030c8,0x1a44fe64aa69469b9b35aec27db2d86387d23b05ed48d5787b712a80517,0x2a438859488571673edfccdff78f8fc9bda222d211de80f),
    (0,0xc03601128c01be264e16d360ee95daf84610c397332047,0x16cfbbad574f425d3872d8f14c5978c2dbf8ebae2675e13,0x37d3ca81d2dba62107655285336179162f83),
    (0,0x196c983e4d2e9a80f0e860bfb81fbbf44e7d,0x3720516e1290280d2b3f1cddc8788f537235,0x9ede734e893329595035e2c5ba27),
    (0,0x2bf76fd897875bb9a06679f37757,0x2f4678a9b1049ce6d189642da710,0x318f5b94f8509582d)] (by decide +kernel)
  · exact checked 4 0x1ccc8d0738706830b040c08182f03cf75239a06614188506c203c1834183821604d442c1a4e3dd7729f85903a101e0c1c10302043380d7eb7f9609e0de3760d060e0828107 [(0x6e67cbf374aef0c32df88b6247f13c182215fc91d01dc8d8335002e4c036f8cb91c941ee47ee83ee30481cad74a2628a4e8686aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac,0x5e68aea50490ca20f85d8a3d741b1c12695e005ff777eb09fdc2e0c19fbd4a5b67279b5b2208e527c502bc3b45418323096d4c7fdbda34bfe8070a28c1f17405969be553ca2ef5c,0x12e2f3f66ff64f324c04eca7911cb56ad807952736f0539a530d443c43b1f8372fec34dc597201c57426542931f64baef9b5950ae539081e3aa971395f7a189a3d4e5f5d1bf1201,0x17cb49c074282d9e206fe441a32b9ee981f61228367d5c2fe81d80aa87bdb5c6818c248ee4f988fc8d4c95f6751ba7fe0680bdf70ea9fb3c395603d80a29f43f5d5ab05cd),
    (0xf77c01f794642b95acd495de37d5f54f3c949ac77c157251b7a50cf03455c6268f7ed8458c36d3f35e04b87d5b07a50ab60fd2804e8b582b153a15e74b782877b64d424c,0x11ee8dc8da921fb3d3eba46cc0cc99652349985507c432d76ccea52d74c4a2fae0ec84c0e1febc46fa753a32fc0555d3903fa6ac87a1b304eb2fdf71fc7ab3fe37183cf26,0x1dbf0ea7cbf4ec32051a732ae635dbbc94ccee87d76309ab18b3b6fe1db159cff12a56aecb4b9bee9f2581395c0787c2a435e511d85b171660476f0c0d66610dcdc79405,0x9bb0188c5fe6fe50fb7fb328f9c0fe9b7311a3c9c6ae1d0862e6a99299b47e1f1e91fda2a7e35f7cf53f14a781e323387d116af3a01b2834ee085e0d0d25287685a6bd),
    (0x8e2f967e09b01590009631f20b3b22cb17db2bfd26ccd1438ed53a5199782d10703afe549bb768d0865fba80b7a14989dadf1292656e0c57ca7d7189f98bc0c6074e08,0x35a0c3a80cf842dbd103f7e1364608292720e226b4a479483cdfe668911b884d19108969cc7ffe2aa2b0a771afd69ce18e59f0fef019fef44fab4417dc5e27b8a89edc,0x98b94ab15e8318cd80b061a9adc3392e655714023cd7b9fce728f602246039e694b53074895730acac082e1abacf9c357b5cbd9c59736e5b12b598f315e84ef27ccba4,0x163dba5d3245920b91a4874eff1b92163502851cd33d71dca06a183983ac1204721292d56b50eeb0e45ee482914e6d15c70e286aae66fca0be1f733e58e4a7f7d01f1),
    (0x3e9575b3a68a3346c38c6a447b1b15737a3aca3be96ccac1d9f3633c7cd1f1fca872e96a59e5ebe5548b11a94313a2bc50adf62a346a5ead164612b62b8ce6abe964,0x67cd45361d77f96d22fc5957e16d4bb2dc2cfa3a0bbd730c29faeac79708d1e83381ba86b127df9d5ab4b8f1266518aacde0bddecb5280ab833561eeb5417383ad7c,0xfbb043a462da5e6f6283d1febab09492641bb3f7570a7a2ee893fe4ca08efa791f9ef0492ff1d6bce9d3ef65d31fdd253b25335bb0519210173e60754bfd32ac9e09,0x58f6e974c916482e46921d3bfc6e4858d40a14734cf5c77281a860e60eb04811c8943f70535e48c97c7e05603442eac8c8bf1e08a344fc771c7dd7963dbf119295d9),
    (1,0x2d289aa070bc4cf38d3073a965ea775701e68a48cab7dcd83d7afd1b7eddd0ecc0b5e1cb2f6ae5b14bc39a99fd02eda96064b01a9db1fb5dfbe7c93ebd2cf4cb05b6,0xff18e7cc0b56c5f44cde33cc9c3b764b47e71690b9214345f827af93dc87e6261b22f3477c8500c2da1de6e7e375eebdb34fdd0466c5e9b756846f2b73b55f1d9fb,0x1671b6ef7acb8c63fabb6b2accbc739c9ada575328798fe766106e00e2988c7b2406487e227db0dff1ff565fb34efb9d2b9bd720cc39fb21cf87d179),
    (1,0xe33c1ead73fc977c193c1bd90893a9721bdb237be82c2d189d7e196ce7b4aef06ed3e6e3abbb6b8c08dafd8357183416e21bfb08e46f03f6ced1836,0xa0df810b9feb2aa3e2fedd6ee2f6b9e36dd1bf8cf776e023106cda5886a94be630f08e3f978a66e2e1b43c80b6c4dce79b01720af30ad40f16f6d54,0x86272f3db40665bf5d3b148e1bf1e26f09fe55c77aa1c5688ad239c71cbc8ee06531ad0f248c38bbd3d5b6bea7cb6ed7eb6cbb8a7f9aa751d),
    (0x86272f3db40665bf5d3b148e1bf1e26f09fe55c77aa1c5688ad239c71cbc8ee06531ad0f248c38bbd3d5b6bea7cb6ed7eb6cbb8a7f9aa751c,0x5fe4c17eaa4c329852ae0e5e16cf2ef7334cd8aee1dce4575a8fb8e30c8c744bafe36c3ee1be52d8268710840c9e10369ffbff6e57547c213,0x5d5272bc57e10b78d6f4db18ffb55c69467a94c4d1fd5379f88a1bc73c925ae7778ae3916e8ee0507c8da0c31b54d6bc838ddf17a4efccd90,0x24f94ccdb3e0b0e71cf7befaad58c39ce7ec0375b2f5a1623ef9e0cc5a8a1fb3382a929e5b757221930a22730e89c721a15148f2bd9),
    (0x4461158b8c0a264bf5fec71ded69674f27bf96f13cda191b2c557104832b8f8c1c2623b5415fb070f83e4af7869e1a3c8157de8846,0x1eed43c4946d7e8e2300cec2c6d36781b150eac6f45ef921560c9f666b3c2f5232da6af85bad8ae2471653d7f12a243f0af534749b1,0x1fab2ba922c45fa632f58a70042e2ceae119293e772d00aeaccff6d7895259227c01e68c816a7d81a928025f938e1ccd9b741433eba,0x1bb4d54400157fe93ac607d5c55f11e276fd21fafdd47430ed62cb0b8e522a0e6a9e1314a449a54a5a1edf6c24544f2a2189779),
    (0x1085269b9530e8c39fa3eab64c86fd7d9aa6184309d9fdde94624fcf1fe101a1e66b716374fb15e997ca90fb27cfa23bc1b5dbc,0x22fa4e633b9d7ce7b8a13442d0044ea3de000f761a75bd1f166ed6e8aee3e4ef0820e8b9d950d6416ceaa05d0991b83bb42e77,0x6d8266d9df6713f5b25c500180f9da9cddabde6f9d333b8d725ad17a68439dda73104b763a89c5969748b93302afbbc5d04a47,0x1e62f1654f025610ce754464b14833560ac5c052a28c88ad12389eccd7c5583e65611ec1f00503b6e899d6ec69),
    (1,0xe160a31c7abb7eaa5a3bd1a9178278382f3de923381e9d7df2b90ada88679cf5c1b91a66b5eed4de5cb69f578,0x7a92b5803a67bf3af15c32bd222b073fc072a89b6da16a21b3af68152a0a944b38218e954bfc0de785902880a,0x1e62f1654f025610ce754464b14833560ac5c052a28c93ab8be6511b000ba96ec4a2dcf6d0b4c6c32c21b95ed),
    (0xe0169106e10f0299b75dc3fe8c6f87ec328c693e5b07a30e9102ea4e20012d1fc1919324935c2fe7fc212f8e,0x1dd2f98dfbfe5454121c71ca3ae9f38b15fbf375a9f1d89389380235569c0fd45ca14a310650f644dfc1e0284,0x1d7848339492f478a21a8f2268e926ee5b25000debcba3c2f952dad8b9c8d69f849781857019ed9b5b145ab2e,0x1023272b4591092bc07b598d8a6f61c989bba46567fdcbd7da14edd8eab2fa060d438b7b2d771956d1291),
    (0x3503d2950ebf8333b224eab9c6998f2acc2fecd4a02ab6ac6c7fbeed2f6e08118ab88d5dbd12044a9141,0xc7a1ed9b68f5ef3a5d70291b615d25055777511254db2d241fa0034613b7d617ad8b15c7589f438396a8,0x61167988781f6b3f45d2dff2d0486b512a8017b8a7407d4ca7c118983060c53532a631d338818b81bf98,0x15843439b216b6e500a47767633f2d0cb7a4db31e01020ff80b838cc39051308d2e0be8c34018cb10333),
    (0x38bc0fe09331585b77c099be076dd8d3cc50612cbaec8d0be619ea3a31b3c374e43a475df77a3105467,0xeccc003df25cf0666e345b8b658b924d86262b57ee9646218fbfc2c8e6d5af14a6eaf7ea0ef3af0df90,0xd3c0deeb343111b8da7128af7ea883e50d9442adff0f5c43b57c586b1c13e0ef2229f9a6aaf0003106e,0xfbfbcd34faa27150ba1eb6f5b7dd769be3ad11d5e821e58b6a7be60edf9fbc61a33aaea390d85211),
    (0x81fedac41f848be0a39ebdaa0cced848ed521965d7ebe2699b2318ad5d96e5691ee9e9f1d741113b,0x13fd58b0f069b4ae1b5aa08042dbd301e7b71ca08596480c5ac11776e6aa84492e348ee05d74fb14,0x1cfceb6d87029be8751339f1e266e19b2ad8fcfce9cd3d6c19b8d85e571d7fadd953dbe11eef9b05,0x36560be88c6d4f026eb99bfbd8cd9b1f705c906b57171019eeeadedacefc639ed95b6aac13),
    (0x36560be88c6d4f026eb99bfbd8cd9b1f705c906b5716e84701aefbbc0b61f1731a1e6aac13,0x15d62cafc5c79bf69e7cb031873594e32c77fb35c22d9ec320da25a3d58347b9c872d2e734,0x1ff1f31608c8a8d9f2abcfd5dde22c1d5a17894db0ca627a6a428a8b97c955ad9b377fcc5a,0x17ec4cef97151c9e7b5b3070c07688d95d282c255f5f12f9cf97cc0a3e9371d0c261),
    (0,0x1081c8adfa5dc87cd8af650925fa64d6d0dbfcbccd144229e06439cd1cffaaff8e6c,0x89384f05f8da64fd92245c8fb3c39e056466fe5b762698f087ce008dfb3ce765faf,0x1abd1683b1c3e7820056225713a5ba218b9e7fd139416d855c4878eccf3ad23),
    (0x1abd1683b1c3e7820056225713a5ba218b9e7fd139416d855c4878ec9df4980,0x54cc58d9576e5fa9f8e4a39ce3f1942eb7cee93f99f772a5074c1419fdf65a,0x11fd41a6966bf96b53dea65e76b5e507ffd5f7a6a89f06ebf132e84f4782e81,0x3c8b8255c51b03a0f4a864c050c09bd60a4d9db8284975),
    (0x3c8b8255c51b03a0f4a864c050c09bd60a4d9db8284974,0x7d882998056e96e941425573a5245743a24a90445548d,0xce857978fb913d751ed1c33f43a995230eb22457cbfe9,0x6eafa2764bb80abf4e0ae39128ff31d581a8ca12e9),
    (0x42e2b27be9b4cd081a1f8caca4e2766787a9e787b9,0x52d98620abc0d8837dc0372e6d75b39a06f8428b,0x2664e3ca8550c13a90acedbe9afa4b624cfb3758c4,0xb11903f0792677987cde3e9261c5b5508558887c9),
    (1,0x39d106b9e17d15c5caa8075d95bc696a731a2f8b4,0x2e78be21e2125bef4dfa12380d885455575fad37a,0x10c80ca691567b465afaa89efaf55d),
    (0xc370ac8a451a30437b6eda775cf9d,0xb2ac527b9b82ae9f2cef8065558f1,0x731734b53cb29643d1ce0b9f6a5cd,0x1c86c2acd852156ed94e3a9),
    (1,0x18edaa8fc192ebb6f05c6b2,0x1b7001028cc3c3935ac2697,0x149b31e72a50b4135)] (by decide +kernel)
  · exact checked 3 0xd6181d080d0616081810305407121c8750c0fc283820a040811419a0a3c1fd450348606e141d080d0616082810616c07d8b74cfcbdfd8caf41c9d180f060e0818103 [(0x432b4401d4168645e4a28923555077764b8c36eb71d24f955f40f042abde4ed68777ad6775c476f15424bb918d57afc1d1a0ecda89fba587ef632099bc2441025dbd14a4f314b4b9,0x2bce14826c32452758c9aeec93ce394191cbc1270042d6477b441adaf613d12f134ea786df3a33f90ac7a964ab1cfe7046c6b5f998642aa1adc00905173443b17872aa1105d46128,0x3ab898b5f3fa22d53afa2e274d0f36063a22db9b417e19afea8be131da63cf53d9cf80750eb824f74bd4721273f22842423e46587795213eb48e6e81cb37e72a76d26eab0190113f,0x2510c13e2c91a3c1cacd03fffd3a7c8ada4e10dc8ce6aa7fe9cafb5ed61ab56f973e4ce13eca57d9b7b9e49d31cf825517b55b1b2142d5e019c13fad69f7629bbbb723e09),
    (0x1054cde3535496156eddf6b0e0d8f3fbe00cd20162351ea58d741b2979e12a011de8c093c24d1d189bb063907a27ee9b3b4315f9569c86e32b1bda77893323dbb2a72d09b,0x4a804ae6936281ad711597aadecfad9a10c514c417505d38b7bd884aa03c5ea120056feb4e2dcdeee55b033b2bcf6b8573922c3f521be2ec1111ead36c6bb65c007fdb3e,0x112a2766f3534f3d451d14f6958772a4a7e7b97de8d88e52eb7ebb09e44bbec206b1c845d80eae8e5e4d484df437be0749309aaf937c8a50a66e1b27ec09c7b5cf6b35f5f,0x3b4e01fd141c39361148066661f72daaf6e34e2dae3ddd99761192315691224c2530aea68f963f38e1486a0d02890c4b9c3db76c52fb555a0e95fde7e4449a167e91c59d),
    (0x3a50850b75c6325f08dd4ac7907298a08391324d67a120fcfef82b93c1adc3bc592781903685185448098a3d2cfea4b03496994572613c2278f7e5be5711d5b062b4c256,0x1ef6f71fb58bcfab869d460413329d842403edebf9917ec1812d4c6bd2b673a11c6aa76c9110a5182477de9dd70e2719557a573936d0b8e474d28a20cb0c08879b48434c,0x1d8ca15e04ede53fd03fe4a6105dbbab68e4e9a4e4e5b7baacbd74a1fa68f421b31f321e348af3c22c5e5646201bb9efa3d80c602fbe833ac50e8b33e119951ea094a955,0x65cea8a4efaa8cb3824e94c0111b8efcb859caa8f95563860c9052bb44ff2835776a4cb358bdaef10a66b6c22887700ae7bd6d951b8db36f52f34323352d6c64d25a9),
    (0x582150b7d67a0654b1b88e19012aee9a35017c5538d2bdea89eecccba38e42f1cf72074f31a52d7c85c2e64a94a5597d3c913fb507c4d8d69b1e86765ffbc7bee5fb8,0x29b1f8333e62787cf8b9d48f979c5198ac695c49c05168aced3f7c4a6282af024cb75242d9281ad2d19820ae2e1244af6897ba718b46b923a7575c3e79670ba898d8f,0x153725956afd6bf793cce5d0489d801ac063fd3940971fca0fedb970fe342fa4e7ae75cfb5fe51a1f2cf96e14016b60cb83716e08eb44cac3fd7cd38a9aec79edee7f,0x387564b2136954928073d83ddc2b23d7db4e231ddf44124345dbf18fb53d8dd2c119dc903d017ea4e0dfbf7c59233ed45c4410976bf380a2193499962dea1795),
    (0x387564b2136954928073d83ddc2b23d7db4e231ddf44124345dbf18fb53d8dd2c119dc903d017ea4e0dfbf7c59233ed45c4410976bf380a1f89dd73a4eea1795,0xdc2c99c6e80a0175df3e199a03020f62c4cb294f27a44f734c98fec743dbe13ae601f9efc4d5c3eacfccc6abe08198c22ca0c2c3f342a84af29957e1c72e6c7,0x217e9c6074527850acff1ca503e6df1182038e64b1aa6e9dd050bf4a293f743f6ab2d9d7a15b85c53d907b1aee8652a27b55e4cef72010fcf9f6ee6f850eff63,0x8f18ed3d35aa20b77163deac54e62af289c7389ecc689cc760853cef72d52d9786ee5d36b3b1298bcf78e0604b35bfb1c459d21f758f12d8c38ac075b37),
    (0x8f18ed3d35aa20b77163deac54e62af289c7389ecc689cc760853cef72d52d9786ee5d36b3b1298bcf78e0604b35bfb1c459d21e99531363e5ede675b37,0x650cd1981aa1795a9f022558c5f84b7fd343ca01027990ee79fd172c4506ddf7779237281dfea2105475d2be5fb94f8c62aad403c37a856afd84738a8bc,0x3e19e9eeba99eb9943a4c137d0de6c565d6de10a4b5e57f85009639672c8d2612f080889928bb0ee3a0fe3e6510390d1c060bbc3931aebc4449f3ffcbed,0x23c63b4f4d6a882ddc58f7ab15398abca271ce27b31a2731d8214f3bdcb54bb4c194a47cb37426b09ed944efe9a5eaf5fff9515e65bd762f2739ece8433),
    (0x147dea59fc27354d0e76a927915bec07fe7764eddd7e6a2f73c288c56816524a5e8e4d85f726af7d6e17ab2860d08ff2bcf1dc73c1ca1a3b196532ec993,0x205d7998946ab268227bfa1f6b06ccf1fd141c1a08a87a4f72552e090b124b7aa0465152b86bf745e7e9ee72e93e007703345f5308c1e442f37c242086d,0x2ac20ac60a1d42e6d453511eb5b6cc2881fbeedca6b02313b3dea51c759a21680eafff9bc61bd62c07097c6cce91d9061faab842ade0927f8420ea565b,0x2222ac723c71f2ffcffa40971fd574fd82cb59fc21eda5ce68d51bd6a8c91ff2b48f457c470fd4a4b3d757913f9067834ae3dda45450cbf),
    (0x2222ac723c71f2ffcffa40971fd574fd82cb59fc21eda5ce68d51bd6a8c91ff2b48f457c470fd4a4b3d757913f9067834ae3dd97b250cbf,0x103f20bbfdb5736e9888d843580aaeba406923f2ff4dab0456fced1fb4991ef9e4765254d1041ed1cc8fad0008e8107123eda363794c53,0x15259b1eb8c77b0439c9d1c3921b38cd252b249bb2d6bad4b9ec9847e064fb391b7a5d39d214d232b49a80410df660fc464629c24eea671,0x467b67ffb6964d1adfc9cdec0f87a352b5db3cb7e8e19fa7071b4ad95bfc742d89bb0acba7d93569009c600cfeca98678c76c1df753),
    (0x467b67ffb6964d1adfc9cdec0f87a352b5db3cb7e8e19fa7071b4ad95bfc742d89bb0acba7d93569009c600cfeca98678c763251753,0x10375658d1ac881ef705a61426153feff4cf913515bd2c9b7b44755aed8753fbcf8990c66b9524e134d54c8e7c57e5d35806c412e6b,0x40d88bd57f6c7bb337e5c301a7a6a320d3aee31e2bd7ac4e9cfb2003d9d7bfee65e1e7a7ff2e3a93c695687a524ea56985e045940fa,0x5a6e49cdf586e84507062baa29cf6b835da0cc00c93e6e1b8837fbde6ed558d41e0abf8e7a042eab0207d0c7232fedcff316b),
    (0x4a2fd6dc0e61653763df91cb96efcd99f7db9244e339af7780a4069b745b8384d868ccf769f85abc8aa5899ecf8856334976c,0x459d2b8cf5edd87fb8c3b924ad05d1aa48d7f9c1eaa2fcb99303d6ef88abc4c8250ee7f0317352d4746a7725e434a58411b9f,0x1051bdd8529bcb287ce3983776adea403a0fe0bb96bcbff027386322f698b2e8d2306fbdec82024846e3c6c51d10bd4023eb,0x169b92737d61ba1141c18aea8a73dae0d7683300324f9b86e20e7698d283cb550cc4d402fe92dcc2be70ac4aaa0624fd25705),
    (0x3d7100fcc4c33ee552e21bd03cde72355bb1a3e64b7f57c670ae8a8a8320cda8cdeee6e5ac83d89dd73f081a39bbf6e8857,0x873d50eb37c95876c198c357103747721b8d5178952c271e9f542c7ee7cdd6aa1250230d936cb383944c7dbe8ce026e28389,0xbf12a0e792be27d24f922e8e6a4fbc50468eecf603cf205e4d3fe597822a1f184e41a14ed7e0cac73ac83f1e5f9ff41fca08,0x5fd007e1dac2569a524a05467864f4d61545a44e2dee5fa2700ab730a9d6cedbc35b972b62b288c527ce89eff),
    (0,0x5d17b6a847a2ae7eaccda1e88cef2a5ef255c409d0c30f9fe3e3194db995e21cae859c9e3eb7dc8e1847c9715,0x669da330993d5e9ec184e9729a96f0845dfb60d07508829ee5ecbf8c7f66557902c1cc1c949d216ab594ce97,0x17a6f6809f7b8dc2f0d52d4f3b23c527852f146571706ddb3b9478be6e1fc4fdaac7d7da2b47c9ec5d),
    (0x17a6f6809f7b8dc2f0d52d4f3b23c527852f146571706ddb3b9478be6e1fc4fdaaa74117cf68c9ec5d,0x19debe26f60040283a8da15bd65ec1b397314cfd4577f671fff311b898994a3d41dabb199b6134708,0x1575b16fff9c6d85a49cb329c332d2e9471b55ae2ded08b0b51a62f201445311cfaaabae31d9843980,0x485bb2bd03a4a4743fe292f6a7d762baf87f5c465c5a828def704de8a387bc816586618ed1),
    (0,0x35a12c901bc651d567414c890260e176c3128ed1c760b17539f6d3561de81fa1af04bb5361,0x431af64b5e56c2784b91c5e95e71163891e6b8f585f716036bcdeb77a6e2fc79a492098adb,0xaab66d9577e5411832b1111167ae20988b4729fae2d264d11b5bdc997da92f),
    (0x91326df026db807671039e37a50063004731e0aa2fb45de07600fc3e3e781a,0x3261c1ea707bf854a20b6f79cfa694721b61238fc1709ebfdebf0cb76ef964,0x2d3b873ce126ebd9270fad5973a887f40f01a8ae7324ae8631b982ecf9aa3b,0x99f6e1870df1eb38d170a6f7be93f9d3c24734e45923385c3a96bd4695),
    (0x31463a3,0x7c6ce3fc4c32eafbc0a3aac2dcab30b813bb0e69f4740da128adafae1f,0x3f9358b7d6ba40f21011378d6c9e2428f7b09b03eb1d55b975edfcd42d,0x7c067fe0a0a9808661323ae79d7bef366d0aa38dffcc22910e45f1),
    (0x4d7f088c6fbd7753882a29ea11c5816278ff07b86fd67f7dbbc406,0x190d44082a9a973d5ee90407e0a9eab6070af4bc3f675e3cad9b73,0x793a7478dc40bcd2573bac7324630f3bfa9d9fb4305c524f05eb26,0x13d81475dc4414906178ad43c7479ce0c1fdeeff69f616baeac1),
    (0,0x236b103529a06c93bb2f5e3bca4b28146810e38d4f5e0f58979,0x2a0dff274d522f0818563711a7d10c5fc793d17f94518b72a54,0x302945c75339a01f5178de1c0fc6095e1041436cce50aaf),
    (0,0x31b71769707c2b633f5844cb7609abfdf84ae6c84a42a9,0x43cd5ad184217ceed380b7892d05e210f6457c962bcb58,0x2136b35b450ef80b8ff5b5e0fdabae5c1687fdceb),
    (0,0x73463697b6bf118c5eb9de4aed12b0b659e683d4,0xde53b74a992d8fe963fb631015cbbfec1bfa783e,0x107449528594e869e8776d98a3f51321745),
    (0,0xb00abca29fa6d5c53e385e03127ed96e1c,0x46a36adf4c510c163abcb3e310b57ab305,0x30681663f893d1a85a6a4d1423cb3),
    (0,0x3250a5b64267a7637b25267c411c,0x230eb16aa4f1aa9d6311c1e361fb2,0x3fade807f4e1074dd98b)] (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem a9 : ∀ x ∈ ([17217113,17317049,17417301,17517623,17617713,17717801,17817523,17917753] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000)) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked 2 0x3d08a0783068307045c09082b837d09002701e0890750c0fc28370a0f060e0818102 [(0x2acdc20753feb50e4c674d9d7c819e340ab0f1097ee53998ac40af52bb42467eefa1011c1c81fc28eb5bc808283d3c14559bda2aaaaaaaaaaaa82d7bd6ec78be710387eeb6daaaaa7,0x278ee6960d6c08b5a01d655ca9f05652870a9bca1ab742105f6bb44400686b31c8c77eed1126e849663043ab7b4998ed6d0582ca960bee09f078f31c5c1f69095e5b65e3abbbc982d,0x20a39004248b37c3e2468fbb65fbaaaee2d74f1dde609711a06ffc7273b1efd5ee623cd122450849e1ad442825e0c72d0f43e8fb3acaa0b2e0eb0469314ad9caf13393f4a0be3d7f2,0x18d83bd1ba8a4b7bea95fed6854a37664ce9f638e2660290475bc11c66a4515b9afada7bb700864cdd893ab7882839dfd36def0dc6fe1fc59967fdace2a14445e6fe41817da0f),
    (0x18d83bd1ba8a4b7bea95fed6854a37664ce9f638e2660290475bc11c66a4515b9afada7bb700864cdd893ab7882839dfd36def0dc6fe1fc59967fdace2a1423c7ad883917da0f,0x1171ccd00f45cd794233f27e6ce56cf3baac44fe16e327bf266d5f63b680c22ed7e7e4038419dabe39f93a61273488d477aa6f5eca682e934812718e7cb79d4d976b3b3809cac,0x14e95084f334322c8fb4a826b5c2cb279e21a3d753a408242f12ac622f911ad851abaab6986f6f213fb779ce63bbf2ca3288deca53ff82048ae7e7e4955b0d5f53dc3706a45d2,0x8c8ec228e55ac5ebb9c4922d60670efd74e7bd5e1bb6827b365bf5500ef23d6d8097ecb07524183159f52302d3102b6c131baf5918c8e3fcffe8caf6757712d7ef13bc27c9),
    (0x318fef46438361f737afc30b9cf4a99ac8ef80ef39cfaf7696c7a1e7a22553d75b279d9f3ca85d9c4f62c49a77a581d5acd0634200e45ee6575288f5465d79da945b444370,0x1e1664d2e80b7861421e7d80c146f5a125ae7b43be05adfc5ebda72c3089f1b4da5c0106a07ef96d7ef9798de3eb14d1667d744b91cd7ebbde23765386a38b3e64442765f3,0x67c686ce86c8d79e550fce6a7293c428b5749bdfe0b28e3075cee2de08b4d6f1d580d1de06bcf936a9b8d1dd79738982d44115bc4ba0d0f88fd4b9f3d586f755315547ebd3,0xd961b0b17ea4029da00bd15b2a014368fe4a671a0bdce3b82dd368514fea0c715930f12f4d173b2cf2f9a1cae883b806645340cbf7e5e77a40cec7b114a65da56d2f),
    (0x934ac104711f54a20367ae7b58c301c6d0777d5279573e1c9c456aeeb7ebaec5f47fff768a7e73a30cc626093a2b4c5c0a841c68812203e5177596b387d916cc0b53,0x191e0938457b2837a29e48f8cd2f13a4c8b79b42535ec6c1a8623890927d51d44b9178a3b481f15a4db06b0742d2dbb97d100be5988d1880dcb6310572cfea9af766,0xb27ef2fd9419cce5528f2add02e410ffd0e7e7291db7782479ab4c764bb5bc52757f45e217c368927dc58cacd3d25e6cdc89604380ebe4b8274e617efede638c139,0x27fa6d00465ee5ff903140fc2b090f56fcbe3c2819b8cea93a7362a21494f975f2fd0b02b92634dc450bd8dc12ed7cd33a61582706be7e58cf01c78833e21d764c3),
    (0,0x5ae82ee40a74bddf23cb7a81d639261d8447fa29a768765ffeb06f026672aa822b0461380536a531511337e2916f252640ef449237eff60c788bb82f1895df253c,0x464b95d028e3210c5ba7cd0baf59470ff29199001630d5b4e034fcb4d3b44a0d0c3ea2958aa845d9d09efae7d35bfb3b1ffae052079dcad32b15c31d4a303baa06,0x18b24e7ae4a96df903c135d048983e895820a389d7173d5754b8cc585994731d2f915228af2fe6dddc8442a9e7f791e122496babc31d0b931af777c38594b),
    (0,0xc9415fba4570b570abc69aa3f30e85829848c0be594ef7a53a5e7d9d65e1e47b79cea3c166d1d50e057368e5aaa8853098051a1d13230be4a86580054651,0x10dec89ab66c14f15b19c8befccf95670e2137266dca31e8da55545e2b6bd47440cb1be0a0e04b6bf3bfadaf7ad5ad5bd24fccda30c0c53a9ec358da84cd8,0x2b02467ef17aa722db005db759da1ccc5ac7a4a36c218176ff840099dc703d6add03d4f0d1cfebdf41eedfe1f4bc32a660237e34a48a594cdd8ec14f0a5),
    (0x50dacd85751ef53a1e63e52a25a8813410470a10455f54afa32f575300be1984366e299ce151ef3a625b3dcce216f1578bf4486a401db10504fdce754a,0x1a923cb23621547818359e6126f8c6a7c28833d1b9e51a90dff7f3a1ca5aa34558ff05ac6f66aeb445a4e0afc5b6ee8a164909968d3822d227828605fd8,0xa1eff9b334a9a237f4d1d2d72f0cc5207c132974d63611d7af905570ea20048f48ef0e02cbfccb201aacbf8a0da0ba639ae729dee4be4e5651c2b73de,0x482eff339d8a085be104d61ce7a304c78de5e8b76f61b68ed33b73356c7fe06a95b052720a372b31efcf08f40b5d01c77bbc3780f4deb7dc765),
    (0,0x2f1a4d2005f69ff2a4f02daa50baa6589f97db95657937a34ee2d54e0d15f28f733b62b4389eb478fe3d4ed6f47b1763b7724a1900e800bd008,0x386f682f39d9e6b31c253ab0fe9749b61861e149251189e383ed1020b285673d6ebf7e8e3454c55d99f81ce0601329ec10952041cd518a94986,0x4965728ab285847e8d7c43934f02434a95279dbd11678acc2762e2a7bbd5061be4c739942d66294834ef38eb4c8c2a743ed67e1e94f5),
    (0x32abdb2d75bc4dc19788e78d1f40dd6cbd11cccdf9c4657d10b67fb4187118be0197889573279f49090baf177af63236ee6a255cf5fe,0x14d2599d2313c2e26f00ef4ce4708d5fd3dec440d81d06c384ccb1257a70adda3846b27eb57a51add29120069d2b10f1fa52e47ee67d,0x3b1ee534aa2d3d24bfbb76046dfb68dc0c4c752ed88b988257ef4accdcadc602287e1b86cde6a9a99d55a42144ce8bfa517b2ec31af8,0xab9a3f12add1b14aba3a67f43e2ceb855baef8f4ba13415956fc963d3a65c757b2b14d09765093b736e53bd47e7f3d5e686dd),
    (0x31463a3,0x8fe61870c39673082fc3e9a5a2e32dbf5c0205a71911e64bc56a6736adf79508b304b22e73e8bce6d236e97f046e0a0d5bcf1,0x572df9f2768a97e27f767fa0e02ca19607357378ba53b25b9e12214cd08b82e41d96891e92a161fbd30f9e241e425041120a0,0x4b6af8bf1d1488421e27d3a7a0d305520e4be3571ab446ac2971350398411cc93c99939a63b3861f09e5bd61f47ef),
    (0,0x18a02f1b2662afe7632a16f907bf0326f7fcdbf2e8ec209e99e451ec52e8409209af69f6b29fc21fc42ba98cfa1b,0x4a1545bffd9cd7083979054cc4a2e94f08ca3cbfe7032c0afb2ccedc26bed5970c2f472324649bbe9b0532a8d9bfd,0x202fa64a6188075cd5c42143eb52ef002b797eb606e07e3be737551c0b909366f2029529971985181),
    (0x1ece93a2c75fc4b2f735a8e7bd1d59e3e3cc6a374d60a105ad0671917f259f19229569f1dfcd636dc,0x16c83cffd959feab0afe91c3db0f2fb3278922d944687f52ec4724f6d33192d3540d805c41dce0615,0x2626917d402d35d7d7cd16c8375d4285fa9925c3d0a44a247342959ca92e7d7e3e9e453aff7db7f3,0xdf75ff15c5760c16ba4a809d66214286ecdcba2a79389359033ee4ee5f839a8f67931c22d),
    (0,0xcd0ae91defcd2dc2b9d16724844a6490a229b1b7fddffe154ba516617da24f7f0f26e9cb4,0xb1ea746b203db6c000629539bdcdf87f2a7364fe0c6982361a6f6b4d552dc2464a06b7c17,0x5b01cbbb2106aa27f5ea2aca7a0c2f39eeaca668beff5dede281185340b845dcc809),
    (0,0x37cc13ddce9ad8cffaed9525681197e38706331e33937bccd5c96dd3f88cf1917286,0x2f30c1d7f2ac625cb95a159ca513afc14df7953a222bb18d7c24cd142ed7071d48fe,0x3f9b4fbbf6f1af437e8d661d2fdcd3a9660d7fb9df03abbf2a79),
    (0,0x1515a3aceaba8750ff4a246eaa84eda7411fbb2da96dd17987ae,0xb851e1e0b35efa21783287c374af74287112e09497465e3490e,0x6a3729a10253874b5d3756dc03e94440eb3c2d68ec313),
    (0,0x43fce294925203c228fc40091f14f3b4b41433d2aea7b,0x1601f726650021b6cde7fc2848cdc93d702539888cca,0x44698614aaaf9f71885657cca7a541d465),
    (0,0x12c9c42d209b1e10d976d0a36659795ef4,0x226f87bc5ab865354173f446db209211d8,0x9c71196f41a9ba9dd1d),
    (0,0x782e903fa3a74521c72,0x13988979e5818d44fac,0x1f9c60e75745b43)] (by decide +kernel)
  · exact checked 2 0xc4e468375120cc283a101a0c2810207407c87835ba841c745034860650c0e082810a [(0,0x1754b277711554015195068d63263c3469c63d5c5a2240cd60a290148c74169a519f9110f433373db5ef5bb4602ab18f56314be685a6706f88dadf3ee2f9067d10cd6c08076a424df9,0x1349c15831001bc502c628a6b8fd8499a25085f03281293b506d6fab33c5a4e85ab3bcf74fbe294c34b2d85121423dc9e7d4a52373c7434196b6ed0b7007feab1fc3f23ec0f96893a,0x5399d77c87cae8dcb7cf0c838e381613b3d6851b626a207bb69270dfec63afb75b347efcaae30ec35548d54985c01d2ce5f4e0201b09bf8ff39e676010b889aab8bed55eb7),
    (0xeddb2d97ee3dd53bdc549e403919a768cfc50a92a96be0c799fcbfd89a35a0717b26e719b568a5ea19cb17069ecf5229bf709d086156aba2e54ef923a14d1efb7a3ae8ce8,0x33e335a867d5ee4bd6db680c1c1306bc0d064eb48b46d6cd337cdad807c592361327238ba6b2f8a29b5fb023bea8e6edb2c056630a5449549cfc7a3ab3300b2946dedac051,0x3cd2dde1cd31572a46642bf691dfe4fc2d5a929cb2772d3692b936ca146b289eb6bb6fcb3081aabbcf1c1c6e617e6a913d2c8f12caa88e7debd5a6f7911528d163d52500b9,0x4607771c1a7cc80bc76a63448dff299f9f6dbd8742b220efa50465b5c1d285f6ef04169b21250de0e36371fba0293f2df9ec2a926bf816ff1944c1f76fa14c6d906175),
    (0x4607771c1a7cc80bc76a63448dff299f9f6dbd8742b220efa50465b5c1d285f6ef04169b21250de0e36371fba0293f2df9ec2a926bf816ff1944c1f76fa14c6d906174,0x4193ce4d95e625599f37d6cda90af1532aa1769f5297c1cd746425e15c8b4e447e0973bde01efd8907191b0eb04dd74aa0a74097b86d9dc9acb3ece73e7bfd8f7b17ff,0x30a37e3d5334707c9a9f24462751c442b7d2dbb13ab09eff495df141241b647201e7711a23dda744d58f1a47a6713ae9eb9d072cfea157d74292f27885617d3eb70b00,0xcf4101cdfe7ba7599c9b0b26a2c3cf8880875eca0504d1f026865ae32a6336a589c14df623e0d1cc011c87b4a1d7ebc747d8ff2417ed48a1bcbac56b86030446a71),
    (0,0x98ced7febc835c7fce63d9771e6ee92db490083f109ef9dc28067cea5fd897648312293bbd2d5a78672928c0b8003c210ca3d3fdfcd56e11a06003f87dce7974912,0x8d3149059aa1eff95adf7ca4d42a6b94ccb2b406ecff143a486dc31eaad497b2d842ee88e2d4955338e9c38d8a8157a7aef710ca29e5d65d1a3fb013925a272053e,0x13801bf5b78584abcc474f070adbe0839eb7b980c398ea180e60b4d4fb3c5be9b2c92699074187d200bfcc2e9e2e29c907d1002760934d054b9d67c9b76f),
    (0,0xaa8c8839635c01cb05d5a9202d6b5e62a85a3155cfc51d8c6ca54ec051fe2ef9af1e51f1686456f80251f4f3dc374c6986452fa9b7e923c2e85d484fb27,0x8e28e2142759fd1122a3a83272f8f1f581ed04245ab5ef063483b6f1d9b6e5f9995d40db1d2710de2cd7d618844d32f56a5b5fb3bbdf01d150f667586e7,0x55c82a2214d1e33b5099c88f788ffdadb899a55f58401b28e56558519730df747c5603d8fddde181d070e252c3073b7a57aef02b60c550c5d43e1),
    (0x53850ff48df357a72a90fffad272c85c23bc90bc1220705571e4847bbdde527bfbcceb617187f7def27a6029f650f278ba3230fbc5300e42be96f,0x152fb12ad7af0056d8eabd336b9b1ac878a61523ccc3b09a9a2b956db0bfe0b1f7f02af0b150caaeb266507496c8004295d6e05236c3a53059028,0x947a181120b01497a2bb9067eaa1ac7d2c7b5817af36325eab08576a285586df643b239bca3d7ef993b9a58cead6004b2a8870bb92beb3618ee5,0x62892b1dce8bad9965cfce8a50e37a4c9464949f8b691764dbb410d5cd4ea06a8b0623d76654654a7650e086df946cabfc6382504dfd9),
    (0x2a67d4118a7d5cc685ed16b2a96cd3f5d420adcc4fa4dde95074317117fd3f3df4e4c715a9a01ab0ebfcf054b0c8afce0f0c7fe79fd82,0x16c15c21749f198c582c33a33e813f2a3ab791f45c16e98222eb72f09c907e29abdff33722ac30cf461f66d515cca3087dab3ad9d4a91,0x272de27ac8e79cf959610683317057292ccc48a767883555460ccf7c1cdd0ea64fc1f8b3a2a809bff02e7fbbbfdac2d9e7c00b74de24a,0x950a9ac13de997193a1a743ffc734711294b995c7b511be39f5571c56e7f34f110fcb4cad2dbf981d840531134e0c38d7c53d),
    (1,0x82c2f32461dd9e5b645f758bdeb51cb3f1c23e95860cbe3dff3b5424e0c6733ad1c3ed3df0bfd1368f1a35c6ae49eaf1e6eaf,0x55af6fdbcf6eb0798ca63125233a9379e8881997a075d04d91c96f04ef1c6804005b771bdbb98a32688fb4aa4717f90f29e5,0x2542a6b04f7a65c64e869d0fff1cd1c44a52e6571ed446f8e7ebb8d0cd7859205319e64318ec470b04ee5d7786ad243f03665),
    (0x1cec294bea883ea3415991ddccb76ca63e776182b50abf72d53a7d12f254797b8b5c7ab15845407eb00aa421cf2c8b900f932,0x10a8c83fa459bbe412547aa28138871897151ebf49c968712597ef33b63a53d801476ad3ef9640e7bde9751db3e3e56f2f013,0x21c509f9641c04a13b4dd16d3513a6ee7e9be73fdb0857a1c0f0a4620aa10d357c3ade250601454c975a8e667420a503dbcf2,0x44eeef77abc84f228fe388c9a604c0e5f15612aae3b3bc6c0e11e81759b890a34c25919ecd5b1d64551d45c5e47506b261),
    (0,0x1a927e9991cb7104e90bad12a203f3b28859d84c086c82cf740efe733543c28ce2898db703c985d15996d81cf6150d28e3,0x2fcf6a8b5f9bb844922fa56a67a342b8d12114b0b737e0b359c61e8bd9d02161dc33d2b1193e7f6c8b0e66d79bbdd00257,0x876bbf62975998a4bf1129d833cb0a2908b34b5c77ff29b6c71ca95b9eafe6c5659cac95f025ce824d901c2d3e861),
    (0x1b35d47b560d00a61ea8594bb80cb518beeb7f0f776b4d75b50359be0c697ac8c38e82ef688a05d1e59d85dfae205,0x7d14bf9d384086c11505a124d5640cdf36502fcc14fc7f1465c0ce925f8d6d4bfd6bb740701aba659989daf75758c,0x80bf5b3bf9d39b414e78235c5935741c81faccd2e85cf012a796f38de88327fc230a8c606feac0e3b5f6cc12ef8ac,0x161838c648b9e533728c3aad66e51483f8537f2dd9def162e3fe220c7fd82c4b4f02c4eaa8538eedf69af21),
    (0x909eedd87435ef4fe8712dce22c238125b1d19bbe1c4062a5fec042beb9a17c7b0dc9e2d7de7a8e724121b,0x979a679ed8f48ffa92c597cdc1501c9a8280f6e1c44ba199957c07f6ed44c98ff3d74d994ae824cdbdb427,0x25be3c8996166506abcdcb8a551304a75c5769713ad9719fbefd1789163e2b6c0fc69472c3a931e66be8bf,0x90a8822218eb93ba03dadb54494cd8d9a6f2923f482e8424678f0b61df89468a31d385b930604e7aa3),
    (0x47a9b7625978e99e9b95e4fe8f5103732e4403d5aee64a4963d652af7fff10455583636d5c019a8c79,0x8b62a07b877d55d8ef49cb378c99a643c24c98e5dd6c460f28910cbd5e28b0140219a73c3056d5665c,0x717b3ed1c82abe2c567810ac6740845a45c87e7108a7651c9bc45c2d28c7c071dd3e94595032ff86b5,0x3250df59c5e2a2b001574128728a08a4bfa2492126d26ce84ebc7e70898b5d01359e88ca6ef7e108b),
    (0x7620715b891401958690809dee62db1e9af209045c2df910ec8de493bc9899bb8c04d6b34f09fab6,0xb814e50acf3ba9fddf7f2fa5fc1074473af4137aaf4ab936e68fa646bffe3b105044d17cd451e92a,0x165affe57b51fac3abebea2caafbaaaee179dc79bf793382b500591a5fa50fd03a037c86c57d1e58b,0xc433052dbe4e9a7b28c230faa5a0e54faa7a01000f5419a0c01d0112c1c3e115),
    (1,0x700bca0e1dd7235ef6b4a99a0d1c4bb65dfbe9a7e85b4e0efaa4966d1dd38c95,0xa2f177e4fdb7031bef79fe5f18ff79f84bef62e3a312cf63b0cd0356ce33102e,0x5d0ae8cbbc5c6f1b9e1b32166719e4647af7115357ec11eae5da39a45585),
    (0x5d0ae8cbbc5c6f1b9e1b32166719e4647af7115357ec11eae3b668445585,0x21a72012d4f7987b8802e708fd093b34e98ec2b193ac8ae9d8484e5c1c56,0x3e2ee0ceea92328815e1c5a88f0718e9f238b0980d84d19cc2ad32745aea,0x537abf9135f79087afc59d81b8f5ae3472f160fa4bfd9401fc617),
    (0,0xcfd3394fd4fd5affb7cb806cded39d40430c3ed835d96ffa5807,0x4f226468af8aba341f23b9e8aae562cb556dcf4b557181e087e1a,0x344b2e05f0f0b48bf9e5743a68321a26cacbf9a0aff8d2355),
    (0,0x24b27df89f83b939d1f04f1b5644dec1e144b8da35ad85a6,0x1a0ccdac69939c68c7045d9ac7fb0b4485b3e17a53cf6b08d,0x2f40c92ab2b45f196273bda8f4ac934d2e45b93ce2d),
    (0,0x2ef8a3670b4160c29995c916c688145493398d76bdc,0x1ceee4551253df69349edae9a7f17864cbc4d28300f,0x2047330470ee2e1733031ab91f37adbd16c5a3),
    (0,0x7c15a85dfa140ec919a1c899289cca7fe81f1,0x8160d55917f094bade265d985f81af8098a53,0x1534f0cc63c89493ab0f7659f0f),
    (0,0x12069198f44d6c38fb062ac71fa,0x1d3878a57edccee4c1e40f5766,0x1a2c1956d6637fd)] (by decide +kernel)
  · exact checked 2 0x66141d081506240818220381f123b21c5c105020c0680d47b48e48707d0c0e08281020470742f480378606e141a0c48103 [(0,0x132ae109fbc0ca2fbee8e41a53df5b8d7ab14a47b45720a5991fa4e24a2056d0a84ae51f11a3bba3c320ade23a8d474b17a9ed37b49ae502a6eca622031dc2c751b6819a270646a07f,0xfbeda4ef2aef9f8bc0bb7fd6e8b6828361c38d441e07a57e480ca286b046dab569be8c69b7e72b362a5811df31b258e59bc3e28ff85f707782cddf12fd4fe388e5f1c23072c9f640a9,0x27d66504fa23218427fc7cfb9b7da71478662c5bd8fbaa31cd61062f2390da55a7ec89a2b4608d6d1f8c11cb1320e06d96d01c79792013b932c2a81143e1795c722e41c17681),
    (0,0x1710667cc1f0926a8f08278ddea6879a7e9c016c758a0eed2de8420d66c00626ed5ee1d16810f17199bee9bc91cf56c84d8c38f4f48ea78f0adbde682d5fe2ce450db35bd863,0x99a73db5e827beb8d63e2c07412edefdbab1ea17e04bc0f80198b04ad4db93a49e9044209ab08c526a4a0a737c86492ca5c4ab73e15d4f8f241880d349c9f5c781c240313eb,0x11da771806db927c0439cbcca6f53dbaac0f73573fe1423af19567f90124db8c1370a5433c40f10e59221f90eae8c18c5067d058a9ec8127d0d3e20d7e73d),
    (0,0x9d9b15a8d491565c18a8a5bbcc14b20631e725097099fd7bf30939a3c7187c70ce5ff5c1adb161fc394fed827fa98419c4dd810c1a088b93278f050d5b5,0x3deeb5f39419dc435e28c3507bddf2093d20c5ff6e70b6b5d6e0767ea4236c213b9ce3fc267e8a6bad8f118f855603c26d80b182da938062579ae74771d0,0x1708428f6501c9501638fbf39e38e9ccc7b7b1198f1fdc2cc1f1344b27214719b8e850f307b2d43b05cd8aa0ab71a721926fa788cccf99b4dbe5b92aef),
    (0x55a9cefffe3295bb27dd11838292e8311bf533926d08b23dc730b5cd6696c7b43906e6fff4264c6c1655f4464ca7ae919dd1446549a18d92e4e7ed4e0,0x2c3558414fb4f03be5c3794ed6f91aa10fb8985fa9c80baa0b8154fccf35265b86fbde61330b9c2800ea35fb7f527f373916ed2be5e16344d444ec742,0x33a1171a34a18b58800d9c36f076684a6261e40c012343f29a528401aa3036575cfc4ed317b9c232a0e94a214ab0c5e0bc4279954487be98af1e6073,0xa0998dafa6ab2694f31ae9e5ba16591c3923b25b851a89660096085570e59178512695fde6307d1b7caedf37065d088b7cec2b1215bd138ef20f),
    (0x34fb2d05bf1b4ca3f50d24f629d9b8bf10a120f840635bd42a2b184f6ac9fa3297400aa9b02010e8e083601f0957ac01f0d10107fad66945f657,0x980188d23c3b251476bf6d9df761f3b05b85377f8d8790f5bea8fce1a18062bd519153b0012ef1c180d21856b7cc0e89c85d128ddf11a926fc3d,0x735c81446d998cf8f3799ea6f54d1cdf6b2d05fb9d3a9f4ea1a0e84abf29d08685da4874435b37189482b19d1cd73a9964ab700e05c726403578,0x28e01fd48c38f36d5b70794c9be0e3eab27c749bbdf58c5b870ae24a1b97f3e90f1b1615e9f49956fb02028393ad590577b50e1b70ebc3b9),
    (0x149ed7f901583dcc93469185624b3fcea467ef46622afe4c388e3089f9b3feabe931eedd16acad59b7279560a56cb01c3141ac39e99b7154,0xf2b9ac54bda43d59ca233ddae17adb75a73c5f34bfadef117b342495a8af831ba7ea7d9086de096000c46296ee4699187bf0fc7b6fecfb7,0x8db6d9f11ae33ef575e3a3a3d3aa772907b5cc3defccff813c36c0222c301cb3122a14749db1864ba3fae2abfff81c9250b0bbfb9915134,0x15600b827eedd7b36bb3614cabe643e7aaac81a012491155cb686b3121f353fcf27526a8382bbfefb1e7ed8cb5809de1b97389fba39),
    (0x10425d0021bb2735ded511eab350c736cabae9e90a8b8766f56bc4cd6c9365c732007eba6a0878f26a7020fe00ffb9c27ad723f74dd,0x3ab3d54a9c71956b4b4e493e3ec8a0a8ba40acf00cce60f72bb1c29591fa51a60b363116ef7167d842b159047b59b401a9559a997f,0x89cae25a360fe81c2435e2e526cd03646d7d66a60ddfc624c5e14b6ad938fa5f07125a63b37405113b5f05864790540f935607b2b,0x6ac73451f0a7edefa217afa982ab849c98fad16eb358516d9877667051cb0f508288e793039e6f6f894134fb2ed803125267),
    (0,0x5317dc22825cd93cbe496443a5a10c293b97efee0623ff1d0389c5c729eeaa01b5a42fdbda569b95c5cf70df98c425a34997,0x7cb4f5b93f542bb21a3d3f88dc90f24ae914b0bc5803f9c08a91c87a107893a270a536eeb5c53c9574b7a319ee261838771,0x47b386985a9fa8066bc34d03427ed0109cb3d2b7452d7417fddbdccf0a1de5445f3e450a169c69cf575536b),
    (0x47b386985a9fa8066bc34d03427ed0109cb3d2b7452d7417fddbdccf0a1de5445f3e450a169c69cec7c736b,0x3c85c0c10c0671ab2f5d0546758940f2a2e3f16d2e9075cfea77381be001532e04222534deff743c5937292,0x2f00afa56976286c1bed293239ff4f5acac639fbc77eb7aa4819b4312ffaa6b2cf73d787fa63db9170d0851,0x3c45364d669ccda57281e68ec0ea8f6ad81468b9d5c9c28a7496e5155455e7ba393da31cc013),
    (0x3c45364d669ccda57281e68ec0ea8f6ad81468b9d5c9c28a7496e5155455e7ba393d9a23e013,0x1ac8245fac89aa28ece562ba910a5e3630a2cd4439b39864c7710ce41288ea173da584973a96,0x218910f43ee0845302591dc580af329ad56c29f1bfd5a4d03f44aa6596f0bf07dcf38f4ab35a,0xf00c8c69288da21d71bdcc25f646cca77d4947cf797bfd22bef6b3cc3cd8ff3f5dc3),
    (0xf00c8c69288da21d71bdcc25f646cca77d4947cf797bfd22bef6b3cc3cd8f6467dc3,0x4c9e00d5bcfc56e0c83c0ab2ac88060fbb3f8bfaa5d37d241a0a2e44372f07f5f195,0xceb468630aaac36a7feefc2bc9e3bddcfb62079a553fb1d16f4085c5882a0260285f,0x1ba7a4114565cc98c4dc35b55ed51610071a692e2240e69edf8c35471e5901),
    (0x196327f20f334582dc6f5130596d62c2bb958dedd83bafdca268556bc549ee,0x1111e6577431d2670f4c13b68f0f2db11220e1d18b1f70ff7a37de933bc083,0x15c5f09f63c6772097742b0d7285a3314343dcea04d0b763062fc48f79fcb8,0x74ccefd8b832508a8c4c090a4b073e2e8e9d0ae979a9cd),
    (0,0x67b85875764d679856301341eb3e58a18896223ce219d1,0x251c6c921c8b1c6c7a590b5e5ba00cd3c7a335fe1af208,0x2da5b4da11851ae5f79060158da30f8ff846305c2f),
    (0x2da5b4da11851ae5f79060158da30f8ff8431bf88c,0x2b18dea4e21a74cc30634e11b3b9a891dc9613cb90,0xb3f7ce900f65f5053d541117ef2fefb1cd038ad69,0x105405c10c8da631a510108f72f9106807597),
    (0x105405c10c8da631a510108f72f91036c11f4,0xc9904ad8414e7b128b7984086afd257dcfbf,0x39657ca27385cdcbc0c5c727c6f1fd45a818,0x105405c10c8da631a4fd61bbe045c5bc65f1),
    (0xc90ed0bb047cbd9e64c2d16e2669605b0ec,0x1f2c0147a29e93649f0dbb97f44afcc5013,0x2eff7d896b1486b0be025c888d61fdc005f,0x2dc8ad01702633c13b92e04c5b0045),
    (0x28572aad6d8117ea1fdc96bd922b9,0x22a4bd5b8de3f5e93167ff4e8f646,0x17b2e8eae27b69dfa9b8a475fe3e69,0x41aa942859b0b3ef10b71b5),
    (1,0x307339b4cee720f6b9eff5d,0x40e132d48e9fe052d7a4d63,0x22426ca259922ee51)] (by decide +kernel)
  · exact checked 3 0xd8448370a0e084810f04806f9289306830f040c0818548391645bcdf604603820604140e41a20e3c1b080e0818102 [(0x78a7bc55d256f32ba3a57a6f6c7eb5ba36c62297f6849c692645e54871718bf201737eb45078d1aabc7c469647bd718ea33cd2e4ea8f323017f592886c412e9188d5a83fc3337dd6dd,0x5097cb071f7e6f79b921d1064193ea6259d30d3f5081e3f4046708a131eeb5b847e2bb0232a9e5cf02029fe4682ecb79c6c30e37f9eff85e337788ba8c7aa54917a4a86370ffe9f1c7,0x3877df5d1aa0236dbbafca556c315a0d3b2662beeff55fb92070a881ddf3a311777ec2903e3eecdd6842825e77691931def0d273875ec12d9201f3d177385238cb152f9f8897c3e179d,0x51c1f9c255945254b90445575c8972dab81000ceafaced92f119ee5b6ae3b1143e619ace2fc95ac369df2782a1d5965b62a65b5e2e227bd5e85a137210b3c58eeac4c070b6d9a680f),
    (0x647740ce75db15c57e04eedcda03de0c5eee1d10017556305ffb80ffaadd65e20bc116434217bac328c0ba585f796e97b3939ebc64c4455e1eefee6a9d3bba9b05d5285eda3920ea,0x100b80c8480f5e975506c2c4f2e263ed261059640ed8dc2ed9828d2a5555bbd7286bbc9b75f685ee9d52fed95d0b9f168197d1f154f03b6dade3248bd243cc43c5eb32f262f2992b2,0x20db906ff170edc2c7fb3ecd3bce86d421d6a041e7f27a5e71c3d04d7eb3db2ea0793ae99adb1e3b95fbd7a4cc35d726715168cebc7d7fb582e7fad89c90bdd1200cfca3c0bf51b1e,0x1171fdebe839ae3d80156544694f4feea80c6067d918939107f84dbee6f53644a727fa32718dd00ea2d4963e2ed557d12eb867e21e2fa0b7422d572cb02f5b935d857734c2fde1),
    (0x10793a06e2e59327a2574ae1760361ce836cb7cf5af097df0261573c0a2a0b29c2fe207b82a67808f52f5c22ebca361b0c4ca9f1efabd56615fac4b8a586ef5dc0b5d112187966,0xbdd958d14d9cc0684bec5a81b57cf2713b78b7849f07718e5bfc800add36406c80e41155dda45687620efe459b64738a6d77a08b05903657a4f54d5631b44e99879405d4c3500,0x79a64109456cd0b5e504a93f7f64229ab3d67f801eaa71445d08e92602e3540630a0312ff5e9328e7816964e22dd8a5c0b419afced21935e6f9aecd2ef0427a52030d9e640adf,0x703ddfd3f934c8cbe091b3348f56b49e6fcc89ec6c96481b247326a051c2ef4734534b4b2a5f5ec110d866f2883003a55b86ec51e7414b5365e3435f1676d90d2f8529a49),
    (0x65885dd8dd6a6ca86641899936bcd0d581b630865c62e1a7e28a51dabe9918b5b7c6b706b1ca066bfee17fedca9c67fcd656755436f3eaf37944aa4e3fd1cad8a6f48033c,0x7f3ff08c4a254e957f310e8fccad777b53168394bcff4c8258cc3bd3db180ba260988cb3aa93f0439676f3574fac4edb42df4c27ae8ca20e662b0398f24042d40e4957df,0x5c9975cfa38d615b1031f5fd0689384db8b3e4541a99949c0aa337011ae8d2cd7d43d8fb98db4bbd3da0ce048dff2d2fa41e26d37b9e5d35354901f8f90aa5cf1f73b71c5,0xffbb5c8f5628bbca090ebb39c5e3a1dc0acaa713287643ab06d3e11a1c4ae5665144084feff49793189e35b129ba675601c5f160df85f1df82d6b4bcd206865d1b747),
    (0,0x50baaa2b357ac59f382496769079d320189579f4806a3b34b832975e476ac9b3ef60d87a54f924b391ca0ad6cb1a4dd7efac3c82f1fdf745bbb28647bf8628768c985,0xbb6aaed8763b209ea6fcfa7dbe30d8ddd77e296d6f8ade708f860be628d89f7ae752f1b6cf95350fe1b2fc6a2846f7aba6432a1d0db5dd678dbf1952697cb12cbb502,0x65afe8f5c3f3801a86d20c25a35d92882dc20a472e5c8d1359f08d5f26bbf398f6c4dc0f180e9b0b5400937910aa69e509aef8215bc31bd76254c635a2127),
    (0x344493e2b9c20052c03111f67d132285c21cd608799414fdadc772a68649bc18ee11dfb5a8424907ea6c997210916a4bb2f851eff6f35e6bde153425144f1,0x22538379eef5ac7bd449e96a46dc9c4c0b716acb4fc9612c47c83c7d2a6bcd674ca79beb4b3ce4e4f1f65fd4447866c0ffba3739ce00addc783b7229b84d1,0x6100311797c3b0dabbc6fbfee87f5e270377ba5c9c613708b34a712e6b8fe94a1d11a31787bb2f5cf4f6e2261394550b0c7c504426563f6efb8f793da53ba,0x1efbbd079bf6de665fbc7825c9084667061e402aacdc3243e9c5da7fe5fd9dfd77588455596877f3a45b8b0cf2b6d84e5a051a21d93369c0d1c1ad),
    (0x199fbd9d1a061c9c1ea5a30ac05d151bd8ab68069efaee3e634637fb4bb40cca7b65ba2479cf05dc89e513a4591195f583c7201509b92ed24bcf9e,0x1a266ab1dbc78cdd0ec22dd91b2e97bb23f357080ccc566b6ec29b7e91f2794b8f21fab828516e772fc09ae4cd6de2ccdd709b24ec14edd565407a,0x9af6774dafbb317e2aff2ff1fc6b183b0470faf4363927b393049d75760495760db40da6185d04bcbc618e6c3b0f8571152a139ac98e5557c0172,0x403aa3d31b2d370eca52c9b679ffb9fece1e5236643512241c2ff0341baf548798d217cbe7cdac83a8fdf4dff3a482e025b254f245a4d919),
    (0x403aa3d31b2d370eca52c9b679ffb9fece1e5236643512241c2ff0341baf548798d217cbe7cdac83a8fdf4dff3a482e025b254f23cabf919,0xb8816d8f954f4954f7b2f3ce9b496490c945a269f74897734fdfeeaa34f22467133024fab16a93fc9ff879e6a42e525a5cfca500d5552d8,0x16555af2b7e366c5050f0275df50ff29b31c1530db3f7e66fac574c52169edaa348d00a1549ca4485dfb489bdcbf383baf19cfaa4b5f3f09,0x11adf1605e8ba2931d66897ecabd8f78cf36465e3b7fb6d8ae865f828b5451e54bc452d09b691226160c40cb57625880fcbfd287c3),
    (0,0xc9a2be758f834e54ae5c542ea47daff699a94de17344921245d64ea62d6352d1768dd02391c38224ce8d71fb0c63511c2f29a59c4,0x7bb10b36ec47ebae04678c62b8e6062fa7ece1c09e44c5ed40410f05049904c04c7d6ce0828e6adc8004d808b0a9ee27e40119ada,0x694125f64ab06e95855c7ff8ced3b56a073737c5d94bb1b0b5ba9f9cdd5c6c1135a24147598d016d9ef9c2be6ac79747093e9c4d),
    (0,0x24752ce70df77c8eeb6931474248752a64f1efb80e27a34e92c2cbff6d0cfa2d0554498bc71c2cdd03a3f7754707aa1d27d59d13,0x3f38c55175065a593d959231fe3ec2155e8f0cbee9698bbe9e9e19dc3157fab46bf94a9ced3bf2586541b2135ff2d03c427cabee,0xb606372c82d7ada00f6b4b42b8d3cb2875b26153773d9be344f2262149b33526c1e5840b5d480f21d7d99bc801fa9cb7a5),
    (0x72b9e833085c37735d20150dc9c930cde3ef487df564c2d2a74a90526978eeb09884c765b21eb7f7dcd5f9448d5b95ad4,0x37992113d1c895f4d472c8270e82c3e5b334eea79179a008f133371f5e79cebaec03ea26c8dea3e3f97dfecd724ecc4170,0x334a149d5bdb9c5b3047674f3578423ef6e593305b81149fa00a7a3135752071dbf70c7449ea85d6544c481c41a56927fb,0x5793650b8d8eaf36208e3ec11bbbbf6f0ed0ec20c98486a2f9a0d329b720e858319aa394665dd6611a5e37ae781e1),
    (0x1c465cab076f59dc082b9de2301710736a809bc0eab06125292514650eb63d9427cab6d5bd9013d387a8dd237e6a0,0x228dbfd1ee7072f04a8ae502ac22e8285302cebd300e3237f4da18efd74846cbc0631dd56b4e01ac3dec38c545eec,0x1607c4c81a397b5de4238b7922848e3703068b22a89ca6c77ef0a656831ac70dd8172151a8bce725ed792f2049589,0x5b2e9d0139f9af44b858c16751d86ed113b8992fcd856d7c7b566ff3da4f1f3d897522e85d1c3150af934cab7b),
    (0x296ac5fcf1c3579621158c93917e45ebf6ca5bea3be380592c8ae78d8e58077440e9cb005c91755d61f3a70728,0x424178befb8f1bdde2d1681e624a144a7f487d5027030286f76515237770d755a3091aabb1b4b9a8f5a4b495cb,0x15a6d318d6b55cf26bc3b6b59513c0784deda9a7b75afc53ca5afc91a84f37f1349312eacd233dfc9e726d2647,0x54b8ccef80921abcdb5e4f84ee831391d461295f52ae071ba54b3323a8fb54f5a9461e9dddf1624ef8bb),
    (0x54b8ccef80921abcdb5e4f84ee831391d461295f52ae071ba54b3323a8fb54f5a9461e9dddf1595618bb,0x3a2459218e3013e117a546a0c7ecfecfb160d10496719bca581b6013524f69149be51e11a441056126e1,0xcbcdabc0dcb3b14d21e42de2967dc2bb98b0a0d0f66dcbe98a95b0a67a68ded3aaa5faa171e7f1b3f4a,0xd82eef3afaaa6b298825912e6b097a72f73cf1f5189a5321bd283fa6e768f87dd76244d7889ba1),
    (0x7b56eb837a00397dce72ea55c4d90a64bbe05ee4c074b2ec44df07bc3e93e6b2428c7236703b8a,0x46212d8c66feea66ae7fc5c1a0b0a24669dcc22a08dc64b9f5032968b1cec83c1196e447c22cc3,0xc500a94d2610e523c854415d821a0e4d31178baa8d8df692a5177c5b57a331e287bf4eed417a96,0x337d7817058477624a9ed049219dd6387790ad2b1ff1248e704254cea413e5002933),
    (0,0xee5d75b8614678bc01fc174c19efe0b1a7eef960aee62e9bdda3a0cbd74f0817188,0x141170f0cb4b6c9f915640982a35f900a19b81296411d0a164370627fa21902dfce5,0x6ce9f81bd118b9a8b0bd13535d39960dc5b55b79d3b97dfc1a8f69),
    (0x15e21f130b9af6b7e4a24e7ac5d3a890607e123fe13ceddab43aca,0x33d554674c358524694a7660cc3ea8d81b4ab8212525703d421f73,0x1503deffa14a95e76f4ec294a16af740f24850bb3084ef5f0994b3,0x2bc0f0e47535bafe76270038e5aaed8352963f83379),
    (0x19c9a9ef80dd928d41126981aad22d9d16267c40c6d,0x3ce507d512335d8ea41f2a933787ba5478ace850bd,0x1357a7bda82ecc8430299634e26082dc10ba42ef27f,0x213af3a75e880a33762682224ad6e33658d247d),
    (0x213af3a75e880a33762682224ad6e33658d247c,0x24e7e9948edccedf96a1120d2fd9cbb6de2cb9,0x7b2c2d8930bd7ac4d5284face2721009d96212,0x7556570da999bd9ec2c1e7fe955bd215f8f1),
    (1,0x436ab87628beff995365901c26cf3b8fdc6c,0x40b7ef463d36c131585f7cb90b60965a47a6,0x1448500aa8a37a24c7204d6ed9549d4c1),
    (0,0x13c71c2bd0e6490105e3858ead85daaf2,0x7a5dfdbee3a48a46b7aeb8a0e058d15b,0x89fcc248761638846d38be3259fab),
    (0,0x3a496a44e0d06ce230e234c21fc40,0x2788c4b09ba77d7efb075d71fc727,0x5bd7cffe354880f69d),
    (0,0xea24934e2c2adfd60,0x2ed5fdd137f986641a,0x8304189c7453)] (by decide +kernel)
  · exact checked 4 0x1e850742038212041410c18d623c19d100ca181a0c181020b907ea8dfcb3c15062c08188b03879f76b4c2a0185d180f0616085810b [(0x11d56497ffeedd183e845fc5e252c63783d23ea58625675aafe15bb5324fbb9e3ebf157cd988ac1e3132d650342eb01b6c872cef507ff9169acd4adb6320afc19e95fefcef36955d8a18,0x105cdff2b78292305537be1c878d93f8fbae1a7b4a0c3260bf44258e2cf12fd43a731995d59028b750f6eaa91b8fd44ca379d697f8594b3170c9958818429761ef0f9e49711e3f3de0e6,0xf9235f9a5716f93497caa010be48973c15cda0e28f8c37e90c3b8c4ec2b75e2223d7eb77e72840204d61aea16079b7232e0ecdf2968ac6d28d6594e60989dd7cc1be9efe8a2922ce70b,0x540da3880d05b746b55fb295b4534bf2c973706f7894f426bdbe69bc6acdfbd76ff98198d8b04d2f45694451e1f2721791699cd5b5a58903e0ee3814283c55d58da0e3b9e3d),
    (0x13b327f6c52f6596ae647d6e60ccfb768e7d2c994a20a8e9a05747756dfdffefc8e4b6a03baa87df7dc5582a8e2b36b9a8d319b0fe27b1d66bec59bd8169af24fb0856c1dc,0x25c2b533c9dc6b813f72809f6a023c85f8028042347d4fe0201add3554a948ad6e825651a7b1923ff1b3ab56c4a9475d057e26539158830dfc006be2b9d778c61bb2719aba3,0x352ed2c952309586a6415e3435c1d70ea685afc51221318b512af7c02483ef2b45abb8fc127e2b5d2e288d73f898f9fd62321d149a9ac379effff9a770ceb29165f183f0425,0x423a5d0f881f01144c541512d1da75667303217955950ed044472d833439e9ba4f30a4003c8feb083805f1b6460b4a82d87eb55e1cba2c429ede4604765a2f),
    (0x213d536cd06fe08dabc0dab5256378572fe1e142dead678fc00c6a6a5713809eaedde608831f6b9793ed9f343cfd10bdc92d732ece5401c6e27f1d44156520,0x5d087e18ea0a70536b4453aaffb0a16512f13d31bde57bc5e69b86afcd83bba81902ebb6e857d7ee834b2de840bebc3d8f22bc7aae650741b8aa74b3f28d4,0xb704ec8c04816d17ae67b3cef21bced238a56b7e3018e69fe0b9fca283a1104fc36f69718eca6e116b5ce87d6b62cab0c0ae396dd5fb931cf7f502872fdb8,0x3fada90ad8ef6b0b1a84492515bbb18aa5def43251ce89cbdac4cc54cef0c5c03f0e6aea8e6b6ffd59f0664ebe0b7d0b502d7b10803a4c590574cfc09b9),
    (0x2898263602d47ad3965d772a5d74fcb0657cbbda2454e8e5fa138ae72eab2d0381916c25ed9d481de9e988c776af52ba0f6cea49dba7c3dcd15f709ae5c,0x33d0549f99d025684efef06817b533e98626cd65b4d72f211fa070f939f8c23ce1f488a12cf4748bb9ef5af748af56cd1dfbec8b1588eeb3dc933587879,0x31302b49eba49e23be58583023e56db776ee6f084731dedd33b5981f9101cb07c6227eb2085ade7d52f4d3f50d1a63edd03ae159e76f060cb8e9eae878f,0xa621ae94f65faa04d5f99226b3f8ad99fc66ee9395d5b4765388c48877daebddce2563cfa3342aeae0b9879a12b5a571cf50285818ac891cb4666019),
    (0,0x973d8fab0a623e4f89abf8ef94c317c9d4701b75bbfa62b813d4376171f1fd3855617805e770f8a2284f3aad34c842967a197f407e69201f41f7f322,0xa2ab53b4477f4987c8cf94926a5b01cf564a57fa16015558fa685542111d6abdb05f0844f6993d07504f2a788711978c9470d1b88eb96b880c82973c,0x7253bcf5a6cb77c1436c6f96815b4e2d68e0fc448824f54ead194d712eb1474812957d2233a074e0e411e2ae718f19d237f8de53ea61d589ee0601),
    (0xdc1729cd4f30934bb4fa0ccd03cfef393966e68d184e8ecbb06566001f0a0fa98d6792aff4d7c38f22091f01cd7855d2214053ba1a31f4fd1541e,0x5999d58c35a6a1ea4da1b6fe19987f9907e114a2ad276359edf595c23150b82af8108cd3370914c14ccd54b3d5eaa6e4a7bd94abb3285f822d454,0x3d7c6a84ebfee88d7b0ac33061f8c20ea2cfda53e627d2bcb335ffdff8bc940492d5909925e6dfccc7ff95ac52c8a29c5d107b298baa1be43f32c5,0x1bf72264229a7c29e2a27eeb65234abefd36811bebf37e84abb742702f8f1f10588f7ba1e3718d8927e59a78507fa9cb55c038e8a0c4ed379),
    (0x252b11b55f3199ef0eaf720846b0584d18c8ed77be44ba7d3ac74ad7b321d80f9e949d36c65dca15b5cb53396f1187898335a6c69a16e639,0xe0d99248c7ca60a93f0d8cbf70273f05041bf76baa2c556fb9012fe87a0d4c3b3f1ec03876513936e483cc02abe563cf8461afce301ddef3,0x6762ddb5554dd5a4c59cb008d1454817ba62452cd629b7c9b745273f87fb5b3c7eb548c7d151bd9b278396afd8155dc8a045372cef803589,0xf395ecd0972733a52d221fb0b195648ab9962754610541e4e8285e2edd86fc9860c87d8a6f4f6cc4ad6ac8b0b8a85a6d1610efa141399),
    (0xf395ecd0972733a52d221fb0b195648ab9962754610541e4e8285e2edd86fc9860c87d8a6f4f6cc2303bf4f286bc20c5f354fbd141399,0xa69eb9539ad2b51f9b6be0dbe853d5db55fac37a462196ad35a1665f5929ff720de1c5a8481f973c8776f3b078c5c51e441170d436c08,0xbcf8bf5e10148995f43cad2fed9db5797be462f7abdc650684725af38ff26577ea8dc32b09d5fef6eb028035d774e6cda5073c8ce79ab,0x1e7c0ccc7f100f93e315ed8d27ac16996c6ab76d4f317caa232b7f00b79c9d506acd2429ee1ec9d91fdb2ec11b1ae6fd547d25),
    (0x16799cf8d54b540e646f3843ffb98262bf5d9fe10667903040ef99dc2180f83ba972cb5e2645dbc19525b517da68dfc7fc4c1a,0xc337866fad86d6c513ed7a63c4b3d7977c280b21892d96bff8961a239462f512db09e9a1ffab12b4f0b3d9b62e0ae2d404152,0x11161c799fd3bb903e7f7a2969029567e63bdf59a1342776ea2dcafee63a391df2792bd34517c7891a351313884f778cb2b661,0x46261565d0f8a94fb4429116cae52a395a20b6c5753a12c9aa2293f4a3fd549cdde84286c18806d8a0db21b44b968e8561),
    (1,0x1842fd0d5afb5c94eab2545691bb5b6701707d060be9a285c2cf291a5e8b2403ba25caf23188148d23565f5768f742ab46,0x32dc2a4ddfc272c347f8cd20300403aee861cf3c41bf449cb8bc15c80a53826c114dbac4864d9b575f1b601cb07065d55d,0x82e705722061f1a210c5ad66cfdb3fbf746529d48015ebcaa477b73d19f86976957a1274cf81d4739c52e81dd),
    (0,0x685c3272208bee2caa7964ed990e180bc1d296243989debfbbc315b28a2c36a682d56462595f2b679cb2a5f14,0x1f1f3102ab1b9fd4ec17b2143a87b478e21a88a3c2f7bf7a46cfb94ac5ce252c7803f6b33e13e7d4dc8baeea7,0x65a62ddcac9272ca69e4d5531c645555dd6c2c726a2ed6c80d3e8a79e613ad03bacc5fed0a498b9),
    (1,0x2429cf9d5c0e1e7fc759355fdf0314c9cbdb5ed304417f606430c5ae9bf0e968ce7333858431bd8,0x19b5d7e7794e61c29940bbbe502d85f156c45ba5171c1b2aea984d21153c7c4ba47db8fab7d30e7,0x1c15ab504230fe2106ffb1e64d16f015ca22f6cfbe1b563b7c96d5fe25573bb4fe0b8ab95e5),
    (1,0x152662458c46bce244620b80a7513c1b8d5f19a9f60df968ae44929d9e5828e014b60dff30d,0x1883624c51d1c4eb38c5bd4b8caf731783e97514cf502f713ea2eb893cb8bcfcee75d81e420,0x7056ad4108c3f8841bfec799345bc057288bd2d689070343a559a2b85783807a712988b689),
    (0x567d1d400144ae37c855968b90ce2c8d30fea733bddd6b729cbeac4799ab3b021e81da94f1,0xc47c843070b082fe6190398bc370a13261a2b76d82a688b1b1012dc161bf4bed1efc7436e,0x5e0a7f1a090e10b6acf85cb3cd2cc3b41b7523ad00ebb44d94b8c5783c9f3716b851479561,0x2570aa63e96cee4cc622011db0373dcfcf85f06d343145ecc4948c8cc3681241b3a3455),
    (0xcbf643e0e960ff237b38687dd72646d55ca355a8adaa2d151a62d338ff8da658346b,0x24b93cd284e025a45cf1dae4ae00a44c63021c39aa07f9e50ed0cb692ff058065e892cf,0x80b19fcfe23766e2268a9c8dcc94a3d462dd4262a6b5a759f724c65a56ead2b1fc74,0x2608776cb9f54088e2bb9ddca9c31b9800ffc5744f2b089277f4c73d01db2625f),
    (0xa96138a1df22f1614532554d5f7da69ea5f89907b481c3253490348dab7ddd71,0xefbdd2b2b17b37bb06d2b465501f2852f65a73616b32fcabc8d3d47ca49d477b,0x13ed1a1400042d0d8f4e727da04464b2e3688e0cd2d9183088caec09b8ad59373,0x15fa7da51d7290c74d480363334b2fbaa6fc29c128bf597aeb752b26f4797f),
    (0,0x882c9e0785010be8549e90d1f13273c961443a84772e233c53e1987e79d1,0xd60857ebc9c783f3d3dda602763a005461639da65556807c59d6bf6ec051,0x57e9f69475ca431d35200d8ccd2cbec7b87fde87cd321be49fe4b349e41c3),
    (0,0x295b88f576ddf8f910a84c867709481ae4cbf7a529be7830654cfbd6a1f82,0x1b15de8c07f1a40be46c670f21953f67764231ea4bf76fd2d83ab74bdc6ff,0x32b069457458f1a6c0127b20c019cc6cf8356dd5546f34d4ff7303ae8b9),
    (0,0xd9ee42bc41b7810aebc44b94ee0622895eeab7c6f18b412ee18bb8ebf6,0x1d50c991a6e7d60ba3169b074bca0d9def733568876123f974ddfb87d3c,0x380cb74893750752635131406a6741d8532767da751c1699e5d),
    (0x31463a3,0x1fb7a5df69ff64dddd5251ab15c9cdf253e20fd60c14b72c2d5,0x1a217af6fe722aae60a6b7fe738e8397d7c9d3433fb2ec9f9bb,0x5d3b0a29ea7ad3a036f3bf5da486ef6e673b26d8ff67),
    (0,0x4e878ad2e616ad85836779f12da5ae036a887099d4a0,0xc07e42046e505cf40cc214c7d629267139884f670e1,0x79c546be95864de0eef539de3db1ce0755bd265bd3),
    (0,0x4ac0ab32d57c3da4f14272d3600175c017b4aa18b3,0x47d1598b530f2e72b200a9343d28be0d607ed9bfe1,0x9bde545b70069d4eb20e6a5f0842b5d2de0e3),
    (0,0x99fa3f27564628dd58670ca4af6999c529f48,0x3ffc96696a71a437c69616ca4d89f522e2c0,0x2155a4316b92065351e3919c9),
    (0,0x1e37b540498ab00a67a83479b,0x14d3252cf0262e806ab450219,0xfd5e80ea117152a4721d),
    (0,0xa61aa027335022efdd76,0x1ffaabdd4344e353a804,0x32604e84da8e4061)] (by decide +kernel)
  · exact checked 5 0x1b1c8d07041c08281d030aac920b040c081045032c0219607040c08186f03c20326601c10302062680d4609733794303d0a160828102045065b9480330a0e0828102 [(0x2096c25bdf000000,0x5a8fa8cbe28a24ea5d5cd0b9fba4fe0907a98bc1bd61102fb3876807e4ca3859ba5460d22fbceac5498059cda672c33d2d1563ece4ea20106a95609ad542f659cba4dcdefd19d05d8376,0x1dcc4790f821e427fb74c54fc4fcd3341cc0391be7b39958b6b52fc3e97333a80ae8cfd7026827458f2aecfbdbdf01a061773392f384302d71c0dc629d14557af5008bb7ab11da1f51d1,0x3e089988f7bd41d86089075838ce6bb38974ad370b3a0b9af66677ab92c0c05b7c5becfb449ac58b56f75e9a69c4aee7a8a0e1d985812656ecf04889a3cb99b03720e7043e26f),
    (0x6cbfad0abdc8fe1ce01e724efa6d1e0d8cae79f47e35a822435672d1a3cbe14a9cd0eb81541b9931c988f084e5efdb48db346cc40cdc39405a46274eed95265f62c85f6dc015,0x162a278ead0a3fafec301cf606c6cf6d1104601073bd8b939c39c11bb66bcf8bc2875ed732079364703a034954d18df140c92f9d7e56304521bb64ad94be762187787a8a29f0e,0x1ac943231d7062dfaba36349e5857c92b1d9c2e237ed077a5348d510448c2796136f11aadc299a98be4ee2c7ede9807d5155dfdbe4606a39e140a8cc5f608e83f3a38d07d7267,0x1f3d9fe9ceb5d05527cdcdd4d903ad1314fa7896d4ace3cd7a286f50cf41b5ca2f5db1449a796417c483d2b24b4811b6374a19cd7b7002431f3fea139a93b9e9eb58c75),
    (0,0x11e84fab4796da0357ab234e57ea74bb744a987cf9f20c1cc6ccb6c65a128f7189f01fcad81d87644aa97de19f048e1ede232a87e0cca969efa5de915ccafbe7b80691a,0x1090445dbe5d48434c92dc3ea5e9294b2084822c378a62dc8707c3c872940ba65fa8014542b5986f0d9c54240b47509169cd3f19b2c2368347123d6782e94a3b89af417,0x17cd6da5f2d3aaeb8c0a84716864531abaa67442282233a8be98b655f33e415d17e3ea955db6622e67ec675876ef2db49d30522c007eb6a49a09d2c735049a48f6e793),
    (0x14a9922f80e68d12d81045ad4588e073e2ecf2f1bfc73491177c1a0e56666a796e3f4cda68e033ba6c2d041a0bfd271e567afeb74cd27fbb8079d989fa79260fcf4185,0x96fcb16e860f9d77e023bd7500f67ca0b3c149a8603e406b8424e4d4dac0b42e99c713df3325cf1c832ed883b10d23562f87047025cf0f0dd3a4b888a7c84c1dd36c4,0x145ce8a189c8a3c29f9ffa4d6c998b047725f71b551e4b4879ea5d00da7ea03063a389bfb4b5a636f69c228746e305fa07a726a21b7dd5fde4fb970395f7bca8a18cd4,0x2a46c78d3c911bd183effd74e18b52d866f32a99c6989441dfbaa9db5ca378458bc413723cb004779b39ccb06bbf9123d9ea2c5fc73e15945aa0f72ff4a52a18cb),
    (0x267e6d7b3ba11af2779ff916c15b35cedb0c734c5e28efea5180a4a763f700cc29cb572940e4e8dad51d8046340b26cb8effaec14b2f6102c8fe9457c869e3fb53,0xf64d05ab2a3f4ed960bc2938bf8f9da05f2f1586763da9aed8b9d67041846cddb282f4c165d16a7976c76d56dd4e455b279d211e7be2ea7e8bb3d62593f41a0ab,0x2704471c7f3b4abe0f8ec17fffbb07fee2213d65f13431121d0170192c35c9a28b4060354894c3bf138b947edd4d2f9c286c5d2177a2c3c49baf4ca7af6438b46e,0x6c474f16e57a891e92de6618bf3e2d7720163248050c540ee25f6c5d4a44febc01f1e3775b1db305311778e91dce699b5a5dded2608bc5d2ddb8e001b570af),
    (0,0x622375205cff0ce4febe358d0c83be6b5ea7ceb3bfc9d5e4ae85ba823a0f1a10293c313a6e3678e863aec57c3023867f0c625556e4c3cc6be17b40c4b0a703,0x30d9e6f653d67280d1a41cd5d205ec9d6c8c58d433d8ce2d543b01f9af6943e2cc03496d88fbb62f3684699c72a109ab5b9cdb38957fd5fcc3d862729c572a,0x16376b9db6b351ce6f997c3263ee025870be9241c9835272161891f7002d3dd3b3a0b9588d52f591d35c6ba9b343b6ed6d3139bcfa72d5b24d69),
    (0x5fde6a732dd7be2444bad7286c3da0ef766431d52559087f164cecf99a0c19d30322ffa0360cfcaa78985d3836c05d1ad64fe8190cd62ea0728,0xb82fd24b70bc0c76c65c6639ce7d3650178184a0a7926939e23ec894af9f940f2aa1e6029729dca9103b70d4f06ea7a224da9b68fda78781d99,0x10e70abce76c2754b270b219ee8760358045b9a6e2ee738b5235bfacd25db7eb6c4d42b3ea3ba5d4b07abfb721387494e7ec25f4489ed1ae57aa,0x3dfb085ac7c0b5507dff28b28adab34541f16bf5cbc6a271c00d1aaeb19371f245ab8bd8dcfa5ad165a0db54831e545d7d591e08c11),
    (0x329f5f8100fe418c15e35c4230f6fc50bb2afc2df4882eadb502c7f6e1dbd30dbf806e867ed8ae15ce11549c9723099850de37d288d,0x155a444943cddd692a74465f46db390b7f16d2d5d77fb924bf896bfcf3222a5b1ffcbc8bf08d8870347779a89189a8042f5db8de2ec,0x38daa7552dbbe8e2fdb9f98ce0028bf3bb9c053ff91ab982badc28184558f7a891bd6eaa7d7627b4eeccb284930c48eca7f1308aa05,0x4fc61ed15ecdebce5f098f26fe372265586bfc899abe0a040b3a63dd081e0ddbf1a57b979a39240f2a6d8b20fd76f7),
    (0x4166a7d5d3cad414e8a53d32bb893cd7e6f106562a310fc71bbc9190f7e70185cb10fe5c4124748860a1a19a2be715,0x18f315b83e23c510fe27407a9afb8a04b7553baf547c3e3907e4461c54be162913f52242ed7cc4d8d72afa720bf4d2,0x69dd8482d40e085fa4f44644fc8af8180af6a552aef441d6ce3c73a4f9e4dab7041282c194a4af8bdb1093e739e39,0x45c1951dc40de8589f30a34fcfe7a0b4a314de68f6e1e01a16f7bcae17e782aa8a43c3d9d8315a149c0459),
    (1,0x3a0b073ac9857c6f1edeb90791faf2069843b2421b9008d8b01834f5feb8a300459134480c1d04c6595f35,0x1532abceacbd5a0c4cda7daacd0334153c322aa8cfc62c5ae4506d1a33a5de92d68aec56b68ec0418191ca,0xa763fc77f814127c680a11f97b69d3aa92f73b359de0bacf5104fa178a3d49def05f5630b5c641b5),
    (0x46331c9e0c3d171c12ffa66e4db4861b9d91bd972b79dd5efed8cc7c81367d87c6cbcbdd3966e74c,0x50e4e8283599250267312da4cc94d79449f0122ced9095e663ad8128356ad8c38c9d21e708ab7c38,0x60087aa68be8c40f199581ee9b6dc8e15a6d790c25c948ed3b18e158ba37329ecf8618de136733fc,0x280c486894662c0705adef5ca881b6c67450bfc8b062721acd5ea35557f14d3fe82b33f5c5),
    (0x280c486894662c0705adef5ca881b6c67450bfc8b062721acd5ea35557f14d3fe8281f9222,0x5b8b165ace5fd6cce7e37a1c2ac06e45387c9daca154a7ea7dd72857f67be4a5391ac7790,0x1e95e77846e0b56fd313a290287d2470828716022c0c9439ae024fd19a96601efaa26a4624,0xd47b8822e8ea5cfeca918fd90bf92d3b726b2f3aa57408426e8672a697d5a83d3eb1103),
    (0,0x980982d37241465070ab5856a467e1af0a00b8dafe7fa9e9d762680ac28ba9aa90e800b,0x21fe1c79897fb776a5eae99cf72ef4fd160ca7b1f52788b254487391512ae10f9fdee4b,0xa6b17c19092190e88182bc38bb4bd0bfe523d9771cbc3a214faef8d944853e0d07),
    (0,0x2d8001b2dc2c388a766ed28d46dc8cf2d6ec0454efd99450e42fde47ddb8610566,0x1080d7f7a90b6d75703da16740583d33496a39947d1e914eddd3ed37e0c7935f1d,0x136eafceb153a693691819ac269efcd2c36bc09da822947d377ea5f97f8116b1),
    (0,0x1b2ef2cb4e8d3edbf293a7ef3211a66eee01726f139b698f7d4691168d2d1f9,0xdf15c05a58f4e786089a8ca26c2895ff1447e68205ce886e92a6c98829a3e65,0x20f8bde5ed60d64a16671c0713b0d441a168896e02e02cdce0aa6b2d),
    (0,0x1f9d87f128e888a064bd5351d4598f3ab7ec72fa6e6f569b80d4dae7,0x174e68935e91921ab65c9f879386de8210a9cd779434dc955e843248,0x51db5297439e22674b063175cfb3c5e94245ab9fbd923),
    (0,0x3f33475f3e99859d55a6b971e22c399bbe9a7f28515ec,0x37567c0d50ac6fa7081a67e3d39963d2cbff1bb7619e8,0xa3a737ab87a212cc1b17cd04b552f6a180f6b),
    (0,0x5e83ab96906bfa83ffcd4d62e87247655cde2,0x493a3be368b1bd761a288eae2bd09651a7ad8,0x7b0e49e4b64a5c785a8fc26200af17739),
    (0,0x534949e8d04ba6b6fa23e8bce36480e9c,0x102438c5a7e70ff4dcb2bba7d3916a49e,0x1a8f122719d115fd75562aed),
    (0,0xe1b2ad9af3180fc75ff08a7,0x1857ce3ab7c5ba00f11d986c,0x2c4b80e9a7a9d)] (by decide +kernel)
  · exact checked 3 0x1b768d07387068306043413c1b87b1e5c185d8d07040c08185f03215adb65fa606456341b081e0828117 [(0x29207803aa472723b995d462355c20c315d9960deb8512ef7f9410227a8847f33b2179d82a28b5653774f74d6cc19b051e43b81ff0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9e08aaaa7,0x1761c078e3b8e7909148450f63bba154e9243282335e5e780118e7e019de4aad3885c2b7d70cffa321878918cbb473945e932ecc3ac25f29ca17c294594dc7bdda6e2e91de2481535cfc6c,0x1962a26207dcd36f43ce89e02118caedfe637eeb4ec386d81a247fba841b6f93f90bda940b49463aaf948a9008996800c08761cca4656304496ea01937be658ee18d6d4886829b01c28bf9,0xb8e46d0cf736b00c4f887eecf7f63f5fac78a06aae12071a1ab3548e432a252e6db1ec4fbb88e628a88ee6e892fc4c020274bebbb697a785f277ea0ca35ebac8f15c6edbd6a83),
    (0,0x27de0f98c4dfea3b9baf0af7f00b8671eae91790180e7cb40ecaca26d32fd58461d328621336af3bd573d77014824eb38f8fcb0fc030821eeffe12173c6a33b2865563df045bf,0x283ccf2bf5d7c0c1a2c0b8780275cc86bfe4bf2a04d485d8ad1348e962d6c8eb6c6eb3a6c3e88797a82872e2a3de4f4bba39ed429b27dbaf0d0e2dc4ef6b75e42fe0a82ae5460,0x1989e940fb1a303496dbf3d749a1ba8d79c1b28a13e2333f3d97d48be3f86221bc5a38cd7dd704d7405f9501145329f415fb94bce582b59f9867bbf71519b47bca2f5),
    (0,0xe79df0ad18231e6415b85f5614f58a04a63a7de7e113e89fb5f0dc32d77c4a22d85599441ead92a6c1e1ed665020537498b53c1c15c11b2130acc364fad9b36fda5e,0x45166c78df14bfda62009c26d280af30b01e97e20d8b79d8120f4b47444e008ad276184910e7461e4a7064eafcfc000aba1776a15a07d889b94fd95bf64f64b3face,0x89195b9ded16d1cb77b1e7a8f7a5f78f22980af2a925a564f0bafa8ba89b0dcae917f6fb1aaf4a16941438bee5689addfb01a09b0831b2faaee8964ed85e91e947),
    (0x151a7824c5b60adf97993531a0df4b2f41470a4d479531294a9a453c2bfce90bee8f76a73e585ef2fe475fbaffb0b6d9ac1703b3d086224870fa267e776794b3f1,0x523d936664bfbf54fa392a96ed66c1d1b2612ee0e3dcc8f7f621c4e15e1da9bc8db8cc4c3d75a328bb31d881fd350cc5ac60c0f9599670345a2a8c3fe5865aeb9d,0x69ab2ea0ab7bf2032f52096317145d1e4bd73c634503c01d91701bc6c9ad86c4ea0700ed538cd5607d1bd25dc37088a40ce235208a0e09f9d5e2c2544a34adf9bf,0x2afa3d4317d28145d8078b2d4cc6436324540b7004baec9e6a490c8307b9d7f23b08818a44266eeb7b467757e2681ce189d03013f958da8993b4b367d),
    (0x2afa3d4317d28145d8078b2d4cc6436324540b7004baec9e6a490c8307b9d7f23b08818a44266eeb7b467757e2681ce189d03013f958da8993836d2da,0x8f2dc0ebb7eff1cb1e67a5616b664196042d2e74dedc8346845fe95bd46866e9aa8c28fdf380d5c45adcbcf177a9480891fd30a20a07e39b4ea8a269,0x1c0cc92dfc59af958f1763b1cd701bd9d0ea4c447ca314645b9644eda2ed0e6c3ed470f32719d78dada1377a04047f98cbd8f7ff23ea9450d9f861d8b,0xabe8f50c5f4a0517601e2cb533190d8c91502dc012ebb279a924320c1ee6ad462a6b954393e914e5c510ef15ed7ef015bcada2465cd6d44eb6c4c0df),
    (0x4bf6a99b549281f06bbe0b8b4518f0ecb975245adbcbe4ec29f5b2865e806066ce8eecc1a3daf9d9e0c577282d8b9b6aea3aa61c432444f0118ca783,0x7e2d2d19c4934092d9d8822a2f83cc23a2bb1b508963b5e240ce1b7e3e93f6f7d322854cbecf5ae7e6b434f0b8e158d6edc7f1452c1864f2eb154a18,0x4362028ad8d62c80fd1844b6f7f05fb286e8d633dbcdf2bcb746f262e9e6965c29cf8e9f4ec65ac477f59e63484b50f2913b2a5a1e0a19eea2cf526,0x1c1122c88cf1f661db72a408af86b3d8418540f056ae51623af63c6a77fb9919c76f4dd33a601a855ac830fe532decc133f74a45306fedbf58e8a5d),
    (1,0x146c1fc1ebd244bcd577b9b33f3c750e2b091f63ae99ddf253edd033f5f854fc9ff2f5e7138e9bdf6aff9d0e3d13bc22a290e02948ae7b5a8cb5cfd,0x1107a00f17df0e158790ca9e59bc674c781433d956e48e446c1f32a7e8da8259a422c9e0a4952f9cd95802a0712fc15d2a56729ffb46bca0130e267,0x8e8295752aa449424b7d1206ee2239de1d4723e80587a6b6c68903dff0b6e7064b02ff7798d85f41cb0be3818cd82ca22c44a2749d),
    (0,0x13c52c80dc820cf329d573946648908f2f071d3efcb01f4439556fcf00c3bb225e4934870a685f19713d402f8dccb36fd505c3d876,0x877397f954a44520f90b7ba297a42ff37c5366b44c0ec9f8ae6f9a9140eec427c2ebe33a25641fabc9dc368af7c42d9dbc73105d6b,0xe85f86740ad470ee8b6535da620d69c57c606eb9ebaaa438b43c441994e6cfc08c4a637b7fbcc406f682c1964b8d086ce7ed319),
    (1,0x58ff67078d4bcf9ff191acd9ab3ad6603c5d3180795240d10ca50d84839c387d32449789eca691f8db0e0465f666679db0b5d38,0x205dd98ef8656124f00ee9ed73e2da596576bd963c3cc593154a80af6392df5e2034209b52b9cd1a0f3cf79f656e4e719087e95,0x28ba64b428688705d7a67c171946dfefa75044cfb2a01ed7b2958be16e8d54f1c174836a4fb0dd8d30ec9db5783806e9b9),
    (0x83e944500603e2a255e53f21a59da81bad13a574038a0d3678bb5345564c6e2605a265349f6596f4c28fb07885c1a2c4b,0x1154a7e80fb141cbe6f2b37e47eccb1e233cede38db6b37fa27a78f27e19f952e830161e128609be0b8716a99c82904314,0x157fd362782ddd8b2ffb58b513bbc9d9cf15ae9178b2f0c7136dda87c408a1f58b3d865930348f4dd0420b238d2fdc2aa4,0x6be7937bea18ce3b9ef379db5f77d47d615afae73e89a09238754a732df07e331e29c11f3ec2b82e6825395bd3ab),
    (0x6be7937bea18ce3b9ef379db5f77d47d615afae73e89a09238754a732df07e331e29c11f3ec2b82e68253062f3ab,0xca39bacd95fd91c078c91150f85bedd4c25c6e64ac5f0efc066ccfefa021abcccbc2cb54fc3358641a4b693c8c6,0x1168ce3c1ed24eaae04bc54f455d96868cb6d10f936dc4ec0990dabc638f98a40d112e53c0904475754e053355c8,0x6ec83e0bd711daf5d90ddc1c77d9c7145e092ae5057bc86224beed1b202a9cf535fc54e958eddf5b),
    (0x6ec83e0bd711daf5d90ddc1c77d9c7145e092ae5057bc86224beed1b202a9cf535fc52c5878ddf5b,0x38c7019e9593440d6d109547646a939492e91f055764da1eab4a72d30a7cf30b45ef914be64a5de3,0x3e798dacb1c6ad470ebce46f5d24e2806e647346e9598e2bcf4ecd8e0e2e46c17101d4587c9b0dca,0x4444165dcc3422a347f03336f076cb040a091d8e1d0393967b3446997c8073bd21f3c5ee19d6f),
    (0,0x2c38bed47a8faf65b6116caea955954639b9f79a75b53a969ba0cd4c5e0e852c6ac99385dd617,0x199e3c5f76a76854c45ae1256acf34cd97f3a77e6235cce1d5fee6b0e92ca557769b58433b3a9,0x131ced0a2b39c3064e6867366100c2cca20ea99d4156d3d9c2d112750984239aee04e3e7),
    (0xef2bfce85c35efb0d6f8df67cd81a557f4274b316c69f68373c61da458105f159c1dc39,0x72b72d300f976aba66f0e89c89d0d839b3c314f8f3d837d8c2ac49375aeac81a02cc1b4,0x960e6afd3ccd51f4c6f5cea6f86f2641b22774f94376ef11aef9296672fe76f4a9af88e,0x994df228b19548ce4b5c8ba30b20fec2cd03f20c3b32150cda5e0d942d4f),
    (0,0x42ee7dcb42bd04a51ac57ea377f4ea6c8d634c7b38d4ed2675ac08def725,0x9864b4d12374251459b5035550e52034bc51bf5e0a71c0a785b915ff8af7,0x4717fe3508fa29755fb9ad3f816fbf0ceebe69420dc0eabc7aa3b),
    (0,0x3bb61233d18e04506e7b09b35bb2b0b993f253e0839b609c58214,0x439e77494eee93658137ba502e64e6cfa15efdf5e16222a437cf2,0x5e1b3df004d61f31ed53dc042813e2809e936f29),
    (0x47fdcd6a675cccfe50c851990bc0fcd2cda46180,0x31ccbf2fd6ab9c0b844d13e1235ed806d2e3ff28,0x29e8a1c61326e41b256d92eb46a65386a4be6040,0x9d77b33160bf35fec4218b8803753c632b),
    (0,0x94338d4d4f200b11886a682c3c7594f326,0x54dc7fa4198b4441fe4d76ab2bbc7594ab,0xa9b0566aafc831069fb2f43646c7a25),
    (0,0x943fe07e4a97bcbee3b757aede02f36,0x54a8a6a67c41ef8535edabf85fd64e9,0x27de9550aa46473b00b4330b),
    (0,0x221a679c76249abd0126359,0x18d276380d566ea06c20b28c,0x113da85a3bcb9d38e43d425),
    (0,0x258fbb612594dbc9d64b1f,0x1039b7a7703540c42981852,0xbe977289b3a6975)] (by decide +kernel)
  · exact checked 2 0x6b0c0cc2836102a0c3c10502040cc0dc90314c830620194303d0a160838105 [(0x19b3b363d07f5441844f06a0b5c1d19e07e8e0f105b3df8bbe284976b5cd247e4450a177988391df906ca21168c58a36248d043cfe0aaaaaaaaaaaaaaaaaaaaaaaaaaaa8a13e84ecbaaaaa7,0x14e98266d9c86b6b15bc0352f1f3117f9c58c2214cdebc0373afd374e6c362a48fb7d2c9b9e336316c1c96eb4aa8f98061609c2874aa6162f169359d2da73db151f1861adaae54f81a8275c,0x16f3ff4925c7fbf9bb05a976acaa32bb0d09bac28152ca5e5d22bc44dd79e6f5bd0af49db1f4e294384f99cf43f745dcc942e95722ffcd4127af5410491b1aeb4eda66d1b8ab5b68f4c5609,0x5eebb012f479cbf9ef43742ac1beb30ebb89cbef31ab2782d5f48e0ee26efbfa1d1bc17bc1fd08d5627ad995daae7b2aa85c50e1e2ce0d6839ce8140c71952c87361a98a585bdd),
    (0,0x4ed5cb5b127610b62ed98566cc6cae9a105acfe0732d54e0109ff391922cc484da7ef5fa6cadc959f563335de4bfa8b5bb934e479954dbaaffdf9ed72c03d9dbd7c21971983502,0x1785528d6bbfec747b2510b23e2524447f53a791bda6344bf628dd63ce95d12107457163cf9b3f3742f0cf83e51a155f28d17c1250f4ef2f36e53291ce1db5a0dd0774e8191de3,0x19eb8a79139383857e19225e8deae978c4122a0087b351f116f6ef45841500b958da4e4536a96ea9db94cde0ba98e6f2a2f627a7a6427a43126b597d4221fe5ab7c99f3),
    (0x106c41df0d495e02843429bf1752e28a6791a6fc3246cb7d1e46b9b12d666f8278a455e530e225c215cac567d798838ff167b922bc28e713ed56a99df5beb73b5fa7d25,0x17884ffd2781488b5cc1f5a4d6b301f15e939565cf99b3312681754377032e2f78d171f700639c4c07c0504ca6f7c0471a2ba10a0a265299c260536b273472f6cefedbf,0x10444f0d81b556afaa73950778ccd9816ef6011b71327f1f2ac0ed9047c9167bc9d6319cef3a32eb1999142226f476e5b835ce6df9f482e5910412d89a6c58304401b4e,0x170a4232bc115876a8f9e5a961b45dc0ae4908e406d848d64d4d4676ae4b8edda45288cef204e8c6049b0ae5782e1b69b6dbcbf95f7af4b3a1b9be4e76b4a7d2b953b),
    (0x170a4232bc115876a8f9e5a961b45dc0ae4908e406d848d64d4d4676ae4b8edda45288cef204e8c6049b0ae5782e1b69b6dbcbf95f7af4b3a1b9be4e76b49b30b953b,0xd96c48b72c734d1f08d773db158c26de7eaf4179852bce842e30ba9c4e852dad04573a9e48dc4217c5bd85526551a6ce9dd192a53c11b7938ec0066ea63953e9728e,0x15952929a9b266dfe01c313ba9eada6faba0ccf5085f1d0232350ada965b860195e0407bf6fbb995784992a0ab9849b5f0e2146183e1c536d6d9549c18a36f5a4b107,0x1ba64f3942a9a4d60b618093ccb484a91909c4d25c18a30e0a62c8f730c037ba7ce83d54fe36e939764ef5cc3bf292ff49626c9f7f4f614efdb0e9062561),
    (0x74b148f2f2c5d553708ff84ff46ff9a5405f0c061e3c63674807a0a766b6186435c554cc155cda26b3a70a1d5d5f893dc8c66735ab36e51e28965db160,0x13833006d62c0259c5ac177dbcf0973c04df279bb523537a872967ade1de845999cdab83ff1f34dce0fd766b06e9061da2a921ddc1d2e63e20d7ded3b68b,0x1417cc35aa04bbdea8ae18108cbefa4ee507d112ae30d70c89a2316fbac7ac312487c9dd719943f1b66cd0a2af2c34abc1bd4dfd1d8ec9aaf8ce2031bb6d,0xa06e8b29843c98f97f22418d4af9c88f64889dd6788d1a98e217b163cb363de13106a873cd27661c175ed40ef7b2a7be62e77625eb6fa7ad2d869ef),
    (0,0x6fdcf49160d5bc3da59a705f389bced9e031b8ffbb78ccfef6a2aaea0eef47a82a8884a666af3d936be262ab2fb2292953757af65f196928b636bb3,0x727305a395a724f37b87c7379c2eedd12bce9333e6bc3ed6a49ce9428e0e0c84199a525d2f0c86d793036aca97b6c8788552278a3917aa37624b515,0x8e5dda66de960761b52956b12825a212915e6735c23b9353219f790499c6ac814ec5b345a77a634f42b5d1d035fda77e30c3bb44fc3abf0c8bd),
    (0x8e5dda66de960761b52956b12825a212915e6735c23b9353219f790499c6ac814ec5b345a77a634f42b5d1d035fda77e30c3bb44fc3abf0c8bc,0x78f648ff2abac49bc7a6095d055de8f53121ae4daa13d84023036f2f9b79ad4bd0e79a7b4079f9b2951e142e47ae8cbaa00e675daf1190c3e11,0x8c5ea41f165d92c0ba83e7b6be3b613904c8fa311cb6e7bbbecb566a33f915e4aa0fa27f948bf92fe32f19d157f178c3da455da8475a0b65881,0xb00a5431c370719d41da0252f6cab92eb964ed84be8efd594ef12aa4cf4f7befa3285c3ffdcd68a235a3b8cc3dc50137192a273c1c15c49),
    (0x31312ff587125559e6ebe77d0e38501f430933c5066ce42a59c8916252bd077f601de2426ecdd2d8417e82fc2b9f0460f3c50a4b447b84e,0x60972a842eba1ca2cf1a06fb67449aeca4f5d2a4c3feebd2a585af885c3d8416c364f22a1b22154e0aa25cfc1ca413067181db82375078d,0x32d8c0133af1342b7d281a0445c76eb246c916152f8dd4592b949c46eca5c0da8da10fe08fa88fc03ccc7fc5bc60284bc7b8f06c53c4276,0x4c2024688bdd98ea0ea376a06ab8876e26a82f5bff606d8e675388110cc93aec792e30d878f589317933ee72877bf15825123b4023fbb9),
    (0x4c2024688bdd98ea0ea376a06ab8876e26a82f5bff606d8e675388110cc93aec792e30d878f589317933ee72877bf15825123a7603fbb9,0xa3040b52a1f085c0fd537824e74f6bdc023e2ad78e46d94c7a04e9cf2782d54a25bdbeb1d18a36541d0ba251601304426a6308279b967,0x1bc8167999aabbfa3355f676012873d3de27ad9b92011d4e42627f2b856911578f2167445efd9bfb6bbb7120e4dbdf841f564999ba014f,0x35659315cf0526b82871489e090ec77c518545a582e57feda880db816fddd91d82c2f932483138e4dc5b551541f9a45229068295),
    (0x1a2558143c090bc55cc95f15a48bcf5573e6e690386218493a87ef167ce7c85986c75fdaae380d103067941144cfb35c9533490e,0x2340bf8a99eb8972c7059d5d3b69c14dcbdeedaab0e8bcadc878108f30f611a3223f6a043cc1d73ca78c550c66989bd863687ce4,0x52d4c76742d802f0790931d4be934a2d5fe2fcf0935b57128531a5f170322818f154a28b54671c53ccca9620110540dbc1128cb,0x2e028ce5a78e9a0dbcec09da6512e6390196badade2798865e54a14727f43c6d29da65512a1a05d9eaf1a9c87f7a57f11),
    (0x2e028ce5a78e9a0dbcec09da6512e6390196badade2798865e54a14727f43c6d29da65512a1a04fdaef234eae2a057f11,0x1601936558f2c696cf7c29f32d68928839fc6d0c824a5f0226d176ae4b0edf85fb9d9ebbe67c00a054d0ea3688e1879a8,0x166a7ecc47727221f587dcf8378a1f102b408505483c568c5792a15d1e36fda7cca4fbd20b0e045f4df151e85c58f1b37,0x579dff94600bf40d636e08e3fd47618e19d03fa7dc2c7622539b994921921f4b195bc57230848c70cdc3a07dd),
    (0x579dff94600bf40d636e08e3fd47618e19d03fa7dc2c7622539b994921921f4b195bc57230848c70cdc3a07dc,0x1f5e2a9c6e54d568cdc7f5bfafb684e3ffde10b3c8a92e781432ff8fc1a7803087ac2af4398b0ca61739c99b4,0x4f674fbcbaa226f8f7541aacdb18d2328f58fbce6aca4494d702972582ece722ab6695ecf0f0d64325529a6fd,0xa36dd4ac0c8c13e5cf3f949ab2d072b579b67ee785053db4a469136c48e221cbc26e7843b4c66b33d),
    (0x10c5a9f45db77002907f39ea45e590861484cdae31e8efbd183be20194977f28e81d100bc41bf4209,0x5011ac01dc1ee9873f0f9d8a431236495cb5a78f26ab9fabbf23c3cd65a03b13daf821707a098628b,0x1c9ce60e4167c2ddd49dab6b60d17b53e27b7a55f4628ce2a2b60aade10fdcaa4abb70f6c5ce1b847,0x3219f7bcb968b23c4bdfc24264c3a602ca34b07974f2c0ad84739b63b906f925a9f24a1a474047),
    (0x320518f1737c792a186f0c90df7ff172a6d34e35ada9fe298c3c62b2d371ce78ed59650c533e2,0xfafc1e4bcbf832ff50c5747be19a223eb0f1f181762b52e90048518fab1c43a44ea0a2123b0fe,0xdf43119d8536482af53bf196b194fa59bb1d9bc8d89d7bd384dc519287ab506bcc64c50b98fe5,0x39423fb31d09f044e8ffb9707328bdba0ba9ee3fd519b6be9f0b7136e9db04c65ea6b406058bb),
    (0x39423fb31d09f044e8ffb9707328bdba0ba9ee3fd519b6be9f0b7136e9db04c65e8476f0058bb,0x742074d59d65afcdec71c997adb7d406fa71431a2ae3237560b80b7d3b2a3f91569ae8454173,0x15497c70073451070b1c4eff699e5c8e8db4d3bf7c67f648b0d8da70019bbacb262f9e996322b,0x236ac9403c935d0df5628589a1cd591bb1d7f236507809e5d35d5b17a601cd7120ecd),
    (0x15bfa0218c820f229b72df98fc92b3611a445f25d880e3dc5f65f67d7f036e8791783,0x2082ff99c47df0559b568819a4731b03770c51415f7bf6ca8fd3c91f0c7dc125ef6ac,0x81fd703e0d42d3722fc5f3004bc9b02a6bb19461f137ac07962a1a0ea185d1aae29e,0x46cb9dde45e4e5eb95a40003432540fa404dcd759af3b8395ff08c2e380c07eb5),
    (0,0x213e48c57484115721f1057fb85d8d9bc4d8082cd43c0d60a411a76232ca7ac2f,0x16b46d593d8fe58e92b4e246a5598b5443cf94aab8f4839aa0738840d3c7b85ed,0x5721fd605606074955b627667a06775b12e088b08c428732dec9fca2c89a3e31),
    (0xf7d04d8af492b1b694ea2c85e671cc2b0d93ddccc89c1ccb335aeefc11d1a1d,0x3822b8977392049110b9eca212a2232eb403b9c6953576184c8cc181a419f58a,0x4b0d0495f29237e7d277bab0c76c2dc6287158b00bb8605f848642a9a80e8cbd,0x6080ea208d07991ecbdba88e310d8d4e8722e8eb86c87741679ed52c5),
    (0,0x3ee6ce487407ca968d48cb87862bda1c6ce2252604e53b94e0a6d1735,0x2d3d5cd2cc797bbf3938d75e8285ea4b26d7db2b9c83da7cd7895092e,0x1304b684260a9015d5cc4c930e33281a8e65d3baf71b83b3d70f1ab),
    (0,0xc6845fb1f945a343e05b6e91c891a73cd4020ad98a1ee2efb0b4d3,0x2ec4537cc6d111fbe0ab404ca66a209fae6d763436712636819c51,0x110270bbba38515a32b6f88fee82000e667ed70cf97ac73de39),
    (0xa98b2de2da021b4105bb5d7a5175fcf40a6a1e758ab94d17d0,0x1014c932497c4525e8f3e5f89431d6383ab65bd332b2244d730,0x75e67b34a18e90f0b5b3ad3368c116d77a1a84217d00dbba,0x29904a7ccb8140f7485797628c98ac9e241f9e3202bdbbd),
    (0,0x1f603fb403113da5a2c9deeabca4bd86f68565cf4df5416,0x11cc7c836e6b9221d28060e1858eef04f14765e8ae27ad3,0x12c414fd32cbbd9d3fd0dc0e7cec15fddeb52efa9fbf),
    (0,0x4b6ce60beae9f8e1abf1f01d9973018f23ffb96511d,0xc2b52dfca6a838611b8d5531905f312f3cff3ffb250,0x3107e8b24872f907a59e573e5e7cbde8e1044f5),
    (1,0x24237006449ed6eb4b971427e081fea3dc43bbc,0x2931f00b4d91c3556671db06320c0a653f9fa20,0x3b9d209723cf560c24d78cd95),
    (0x223d1600000,0x2dc18f409c0c172e7dfb148a5,0x29ae02b3c1deee6d55d6b1e1a,0x1b4083ed5232fb05978cc79),
    (0x2e80f34be5a3351e6a74ba,0x16870aad00e2d750e5e7c2d,0x55fdebd069440f2858f38c,0xdf591b5c24b9)] (by decide +kernel)

end Certificates

def H1 : Prop :=
  ∀ x ∈ ([18017243,18117707,18217919,18318343,18418423,18518117,18617307,18718331,18818647,18917343,19018417,19118847,19218731,19319437,19416017,19519331,19619247,19719631,19819837,19920017,20019701,20120141,20218931,20320443,20420123,20520107,20617717,20719411,20820007,20920911,21021049,21121053,21219611,21321153,21419217,21519907,21621641,21721353,21821837,21921411,22021647,22122013] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000))

def H2 : Prop :=
  ∀ x ∈ ([22221643,22321707,22422207,22522423,22622411,22722517,22822737,22921159,23022413,23123241,23223137,23322637,23419719,23523253,23623219,23722907,23822341,23923111,24024101,24123211,24223643,24323631,24424413,24522741,24624007,24724731,24824007,24924319,25024919,25125207,25225007] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000))

def H3 : Prop :=
  ∀ x ∈ ([25325143,25421307,25523759,25625611,25725543,25825343,25923311,26025507,26125707,26226223,26325831,26422737,26526313,26625331,26726843,26826407,26926053,27026547,27126911,27226819,27326601,27426007,27526459,27625831,27727017,27827147] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000))

def H4 : Prop :=
  ∀ x ∈ ([27927341,28027049,28127601,28225149,28328407,28428349,28528529,28627653,28728307,28828259,28926237,29028617,29128813,29229029,29329049,29428749,29529001,29629013,29729607,29826831,29929959,30029247] : List ℕ),
    Nat.Prime ((10^(x/100000+1)/9)*60 + x%10 - (6-x/10%10)*10^(x/100%1000))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a037065_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n b c k hn hn0 _ _ _ _ _ _ _
  have witness : lower n := by
    by_cases stop0 : n ≤ 19
    · exact decode n 1 19 ([100201,200301,300401,400517,500607,600719,700807,800907,901001,1001107,1101211,1201331,1301417,1401537,1501611,1601611,1701801,1801931,1902007] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a0 (by omega)
    by_cases stop1 : n ≤ 38
    · exact decode n 20 19 ([2002101,2102201,2202307,2302441,2402559,2502401,2602217,2702801,2802959,2903023,3003007,3103217,3203223,3303459,3402947,3503611,3603519,3703759,3803929] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a1 (by omega)
    by_cases stop2 : n ≤ 57
    · exact decode n 39 19 ([3903901,4004107,4104043,4204301,4304347,4404541,4504647,4604631,4704141,4804941,4904947,5005137,5105211,5205117,5305417,5405517,5505343,5605553,5705511] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a2 (by omega)
    by_cases stop3 : n ≤ 76
    · exact decode n 58 19 ([5805943,5906017,6006147,6105729,6206307,6305317,6405841,6506601,6606731,6706823,6806731,6906753,7006617,7107211,7207323,7307441,7407543,7507659,7607759] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a3 (by omega)
    by_cases stop4 : n ≤ 95
    · exact decode n 77 19 ([7707313,7807623,7907511,8007931,8108059,8208119,8308019,8407519,8507819,8608319,8708741,8808811,8909047,9008717,9109153,9208943,9308607,9408753,9508743] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a4 (by omega)
    by_cases stop5 : n ≤ 114
    · exact decode n 96 19 ([9609643,9709607,9809649,9910011,10009723,10110229,10210053,10310217,10410213,10510419,10610517,10710831,10810953,10911047,11011007,11111111,11210543,11309931,11410919] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a5 (by omega)
    by_cases stop6 : n ≤ 133
    · exact decode n 115 19 ([11511329,11611629,11711831,11811907,11910319,12012101,12112207,12212113,12312359,12412347,12512001,12612217,12712059,12812343,12912917,13012931,13113119,13213301,13312007] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a6 (by omega)
    by_cases stop7 : n ≤ 152
    · exact decode n 134 19 ([13413243,13513543,13613613,13713631,13813749,13913317,14014037,14113047,14213723,14314443,14413441,14513947,14614623,14714423,14814907,14914807,15014749,15115019,15215317] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a7 (by omega)
    by_cases stop8 : n ≤ 171
    · exact decode n 153 19 ([15314531,15415553,15515629,15614931,15715041,15815243,15915819,16015619,16115041,16215719,16315953,16415741,16515843,16615947,16716613,16816923,16916437,17016659,17116813] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a8 (by omega)
    by_cases stop9 : n ≤ 179
    · exact decode n 172 8 ([17217113,17317049,17417301,17517623,17617713,17717801,17817523,17917753] : List ℕ)
        (by decide +kernel) (by decide +kernel) Certificates.a9 (by omega)
    by_cases stop10 : n ≤ 221
    · exact decode n 180 42 ([18017243,18117707,18217919,18318343,18418423,18518117,18617307,18718331,18818647,18917343,19018417,19118847,19218731,19319437,19416017,19519331,19619247,19719631,19819837,19920017,20019701,20120141,20218931,20320443,20420123,20520107,20617717,20719411,20820007,20920911,21021049,21121053,21219611,21321153,21419217,21519907,21621641,21721353,21821837,21921411,22021647,22122013] : List ℕ)
        (by decide +kernel) (by decide +kernel) h1 (by omega)
    by_cases stop11 : n ≤ 252
    · exact decode n 222 31 ([22221643,22321707,22422207,22522423,22622411,22722517,22822737,22921159,23022413,23123241,23223137,23322637,23419719,23523253,23623219,23722907,23822341,23923111,24024101,24123211,24223643,24323631,24424413,24522741,24624007,24724731,24824007,24924319,25024919,25125207,25225007] : List ℕ)
        (by decide +kernel) (by decide +kernel) h2 (by omega)
    by_cases stop12 : n ≤ 278
    · exact decode n 253 26 ([25325143,25421307,25523759,25625611,25725543,25825343,25923311,26025507,26125707,26226223,26325831,26422737,26526313,26625331,26726843,26826407,26926053,27026547,27126911,27226819,27326601,27426007,27526459,27625831,27727017,27827147] : List ℕ)
        (by decide +kernel) (by decide +kernel) h3 (by omega)
    exact decode n 279 22 ([27927341,28027049,28127601,28225149,28328407,28428349,28528529,28627653,28728307,28828259,28926237,29028617,29128813,29229029,29329049,29428749,29529001,29629013,29729607,29826831,29929959,30029247] : List ℕ)
        (by decide +kernel) (by decide +kernel) h4 (by omega)
  obtain ⟨d,e,j,hd,he,hs,hj,hj2,hp⟩ := witness
  exact ⟨d,e,j,hd,he,hs,hj,hj2,fun p => no_small _ p hp⟩

end OMA.R_oeis_a037065_R1_H2_R1_H2_R1_H1_R1
