import OMAReductions.R_EllipticCurveRank_WeierstrassCurve_rank_elkiesKlagsbrun29_R1_H2_R1
import Mathlib

-- Step EllipticCurveRank.WeierstrassCurve.rank_elkiesKlagsbrun29.R1.H2.R1.H2:
-- hypothesis H2 of reduction EllipticCurveRank.WeierstrassCurve.rank_elkiesKlagsbrun29.R1.H2.R1
-- Elementary 2-descent bound: finrank Z E.Point <= finrank F2 Cl(O_K)[2] + 7.
-- No GRH, no Galois cohomology, no Padic, no maximal-order computation required:
--   1. Variable change (u, v) = (4x, 8y + 4x) maps elkiesKlagsbrun29 to E' : v^2 = f(u).
--   2. Elementary 2-descent homomorphism phi : E'.Point -> K^x / (K^x)^2, (u, v) |-> [u - theta],
--      with elementary proof that ker phi = 2 E'.Point.
--   3. Elementary Taylor-expansion valuation analysis shows that for all primes p outside
--      S0 = {7, 17, 41, 43, 61, 241} (including p = 2 and the three large primes P1, P2, P3
--      certified prime via Pocklington), v_P(u - theta) is even for all P | p; and for each
--      p in S0, the mod-2 valuation vector lies in a 1-dimensional subspace.
--   4. The kernel of the S0-valuation map lands in Cl(O_K)[2] with kernel embedding into
--      U_+ / (O_K^x)^2, which has cardinality at most 2 by Dirichlet's unit theorem (r1 = r2 = 1
--      from disc(f) < 0).
--   5. Naive height parallelogram law and Northcott finiteness turn Finite (E'.Point / 2 E'.Point)
--      into Module.Finite Z E'.Point, giving finrank Z E.Point <= finrank F2 Cl(O_K)[2] + 7.

open Polynomial WeierstrassCurve
open scoped NumberField nonZeroDivisors DirectSum

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a380386.R1.H2.R1.H1.lean (via LTS Wiki)
namespace DotPocklington

lemma pocklington (n a F : ℕ) (hn : 1 < n) (hFd : F ∣ n - 1)
    (hsize : n < F ^ 2) (hpow : (a : ZMod n) ^ (n - 1) = 1)
    (z : ℕ → ℕ)
    (hz : ∀ q, q.Prime → q ∣ F → (z q : ZMod n) = (a : ZMod n) ^ ((n - 1) / q))
    (hcop : ∀ q, q.Prime → q ∣ F → (z q - 1).Coprime n) : n.Prime := by
  by_contra hnpr
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hrdvd : r ∣ n := Nat.minFac_dvd n
  letI : Fact r.Prime := ⟨hr⟩
  let φ : ZMod n →+* ZMod r := ZMod.castHom hrdvd (ZMod r)
  have hpowr : (a : ZMod r) ^ (n - 1) = 1 := by
    have h := congrArg φ hpow
    simpa only [map_pow, map_natCast, map_one] using h
  have hnonzero : (a : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : n - 1 ≠ 0)] at hpowr
    exact zero_ne_one hpowr
  have hbad (q : ℕ) (hq : q.Prime) (hqd : q ∣ F) :
      (a : ZMod r) ^ ((n - 1) / q) ≠ 1 := by
    intro h
    have hcast := congrArg φ (hz q hq hqd)
    simp only [map_natCast, map_pow] at hcast
    rw [h] at hcast
    have hmod : 1 ≡ z q [MOD r] :=
      (ZMod.natCast_eq_natCast_iff 1 (z q) r).mp (by simpa using hcast.symm)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, hmod.dvd', hrdvd⟩) (hcop q hq hqd)
  obtain ⟨c, hc⟩ := exists_eq_mul_right_of_dvd (orderOf_dvd_of_pow_eq_one hpowr)
  have hcopFc : F.Coprime c := by
    by_contra hnc
    obtain ⟨q, hq, hqF, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hqN : q ∣ n - 1 := hqF.trans hFd
    apply hbad q hq hqF
    rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hqN, hc]
    rw [mul_comm q]
    exact Nat.mul_dvd_mul_left _ hqc
  have hForder : F ∣ orderOf (a : ZMod r) := hcopFc.dvd_of_dvd_mul_right (by rwa [← hc])
  have hFr : F ∣ r - 1 := hForder.trans (ZMod.orderOf_dvd_card_sub_one hnonzero)
  have hFle : F ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hFr
  have hmin : r ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnpr
  have hh : F ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

def squareStep (p a e z : ℕ) : ℕ :=
  match z with
  | 0 => 0
  | z + 1 => if e % 2 = 0 then ((z + 1) * (z + 1)) % p else ((z + 1) * (z + 1) * a) % p

theorem squareStep_eq (p a e z : ℕ) : squareStep p a e z =
    (if e % 2 = 0 then (z * z) % p else (z * z * a) % p) := by
  cases z <;> simp [squareStep]

def mpowFuel (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | n + 1, e =>
    if e = 0 then 1 % p
    else
      squareStep p a e (mpowFuel p a n (e / 2))

theorem mpowFuel_cast (p a n e : ℕ) (h : e < 2 ^ n) :
    (mpowFuel p a n e : ZMod p) = (a : ZMod p) ^ e := by
  induction n generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    subst e
    rw [mpowFuel, ZMod.natCast_mod]
    simp
  | succ n ih =>
    rw [mpowFuel]
    split
    · rename_i he
      subst e
      rw [ZMod.natCast_mod]
      simp
    · rename_i he
      have hl : e / 2 < 2 ^ n :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by simpa [pow_succ] using h)
      rw [squareStep_eq]
      split
      · rename_i hm
        rw [ZMod.natCast_mod, Nat.cast_mul, ih _ hl, ← pow_add]
        congr 1
        omega
      · rename_i hm
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ hl, ← pow_add, ← pow_succ]
        congr 1
        omega

def mpow (p a e : ℕ) : ℕ := mpowFuel p a 700 e

theorem mpow_cast (p a e : ℕ) (h : e < 2 ^ 700) : (mpow p a e : ZMod p) = (a : ZMod p) ^ e :=
  mpowFuel_cast _ _ _ _ h

theorem prime_div_prod_mem (q : ℕ) (hq : q.Prime) (fs : List ℕ)
    (hfs : ∀ r ∈ fs, r.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp at hd; exact False.elim (hq.ne_one hd)
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have he := ((hfs f List.mem_cons_self).eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
      exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hfs r (List.mem_cons_of_mem _ hr)) h))

def Certificate := ℕ × ℕ × List ℕ

def check (c : Certificate) : Bool :=
  let n := c.1; let a := c.2.1; let fs := c.2.2; let F := fs.prod
  decide (1 < n ∧ n < 2 ^ 700 ∧ F ∣ n - 1 ∧ n < F ^ 2) &&
    decide (mpow n a (n - 1) = 1) &&
    fs.eraseDups.all (fun q => decide ((mpow n a ((n - 1) / q) - 1).Coprime n))

lemma check_sound (c : Certificate) (h : check c = true)
    (hf : ∀ q ∈ c.2.2, q.Prime) : c.1.Prime := by
  rcases c with ⟨n, a, fs⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hn, hbound, hFd, hsize⟩, hpow⟩, hlist⟩
  have he : n - 1 < 2 ^ 700 := by omega
  have hpow' : (a : ZMod n) ^ (n - 1) = 1 := by
    rw [← mpow_cast n a (n - 1) he, hpow]
    simp
  apply pocklington n a fs.prod hn hFd hsize hpow' (fun q => mpow n a ((n - 1) / q))
  · intro q hq hqd
    exact mpow_cast n a _ (lt_of_le_of_lt (Nat.div_le_self _ _) he)
  · intro q hq hqd
    have hm : q ∈ fs := prime_div_prod_mem q hq fs hf hqd
    exact of_decide_eq_true (List.all_eq_true.mp hlist q (List.mem_eraseDups.mpr hm))

end DotPocklington

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1.H2.R1.H1.lean (via LTS Wiki)
-- Adapted from the naive height approximate parallelogram law by Michael Stoll and Mathlib contributors (Apache-2.0).
namespace EK29Height

open WeierstrassCurve WeierstrassCurve.Affine Height

section Formulas

variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]

private lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) /
        (x₁ - x₂) ^ 2 := by
  grind only [Affine.addX, Affine.slope]

private lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

private lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, Affine.negY]
  grind only

private lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [Affine.equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner

private lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', Affine.addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [Affine.slope, ↓reduceIte, hn]
  rw [Affine.negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

private lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (Point.some x y h + Point.some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [Point.add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, Point.xRep_some]

private lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (Point.some xP yP hP + Point.some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [Point.add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, Point.xRep_some, addX_of_X_ne hn]

private lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (Point.some xP yP hP - Point.some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (Point.some ..), Point.neg_some hQ,
    Point.add_of_X_ne (h₁ := hP) (h₂ := (Affine.nonsingular_neg ..).mpr hQ) hn, Point.xRep_some,
    addX_of_X_ne hn]
  grind only [Affine.negY]

end Formulas

section Sym2x

variable {R : Type*} [CommRing R] {W' : Affine R}

private lemma sym2x_eq {P Q : W'.Point} :
    P.sym2x Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  rfl

private lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    P.sym2x P = (addSubMap W' · |>.eval <| P.sym2x 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | .some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

variable {F : Type*} [Field F] {W : Affine F}

private lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| Point.sym2x (Point.some xP yP hP) (Point.some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

private lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| Point.sym2x (Point.some x y h) (Point.some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • (P + P).sym2x 0 = (addSubMap W · |>.eval <| P.sym2x P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | .some x y h =>
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', Point.add_self_of_Y_eq H, Point.sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [Point.sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

private lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • (P + Q).sym2x (P - Q) = (addSubMap W · |>.eval <| P.sym2x Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using sym2x_add_self_zero P
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [Point.sym2x_comm, Point.sym2x_neg_right] using sym2x_add_self_zero P
  match P, Q with
  | P, 0 => exact ⟨1, one_ne_zero, by simpa using sym2x_self_eq_addSubMap P⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [Point.sym2x_comm, Point.sym2x_neg_right, Point.sym2x_neg_left] using
      sym2x_self_eq_addSubMap Q
  | .some xP yP hP, .some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [Point.X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, Point.sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Sym2x

section Parallelogram

variable {F : Type*} [DecidableEq F] [Field F] [AdmissibleAbsValues F] {W : Affine F}

lemma naiveHeight_eq_logHeight (P : W.Point) :
    P.naiveHeight = logHeight P.xRep := by
  cases P with
  | zero => simp [Point.naiveHeight, Point.xRep]
  | some x y h => simpa [Point.naiveHeight, Point.xRep] using logHeight₁_eq_logHeight x

lemma naiveHeight_nonneg (P : W.Point) : 0 ≤ P.naiveHeight := by
  cases P with
  | zero => simp [Point.naiveHeight]
  | some x y h => exact zero_le_logHeight₁ x

private lemma abs_logHeight_sym2x_sub_le (W : Affine F) :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [naiveHeight_eq_logHeight P, naiveHeight_eq_logHeight Q, sym2x_eq]
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

theorem approx_parallelogram_law (W : Affine F) [W.IsElliptic] :
    ∃ C, ∀ P Q : W.Point,
      |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end Parallelogram

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1.H2.R1.H2.lean (via LTS Wiki)
theorem finite_le_naiveHeight (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (B : ℝ) :
    {P : E.Point | P.naiveHeight ≤ B}.Finite := by
  classical
  have hX : {x : ℚ | Height.logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
  have hY : ∀ x : ℚ, {y : ℚ | E.Equation x y}.Finite := by
    intro x
    by_cases hne : {y : ℚ | E.Equation x y}.Nonempty
    · obtain ⟨y0, hy0⟩ := hne
      refine (Set.toFinite ({y0, -y0 - E.a₁ * x - E.a₃} : Set ℚ)).subset ?_
      intro y hy
      simp only [Set.mem_setOf_eq] at hy hy0
      rw [Affine.equation_iff] at hy hy0
      have hm : (y - y0) * (y - (-y0 - E.a₁ * x - E.a₃)) = 0 := by
        linear_combination hy - hy0
      rcases mul_eq_zero.mp hm with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]; exact Set.finite_empty
  let f : ℚ × ℚ → E.Point := fun p =>
    if h : E.Nonsingular p.1 p.2 then Affine.Point.some (x := p.1) (y := p.2) h else 0
  let T : Set (ℚ × ℚ) := ⋃ x ∈ {x : ℚ | Height.logHeight₁ x ≤ B},
    (fun y => (x, y)) '' {y : ℚ | E.Equation x y}
  have hT : T.Finite := hX.biUnion fun x _ => (hY x).image _
  refine ((Set.finite_singleton (0 : E.Point)).union (hT.image f)).subset ?_
  intro P hP
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [T, Set.mem_iUnion, Set.mem_image]
      exact ⟨x, hP, y, h.1, rfl⟩
    · simp only [f, dif_pos h]

/-- Descent theorem: if A / 2A is finite, then E(Q) is finitely generated. -/
theorem finite_of_finite_quot_two (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hfin : Finite (E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range)) :
    Module.Finite ℤ E.Point := by
  classical
  haveI : Fintype (E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range) :=
    Fintype.ofFinite _
  obtain ⟨C, hC⟩ := approx_parallelogram_law E
  let C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hpar : ∀ P Q : E.Point,
      |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C' :=
    fun P Q => (hC P Q).trans (le_max_left _ _)
  let rep : E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range → E.Point :=
    fun q => Quotient.out q
  let Qs : Finset E.Point := Finset.univ.image rep
  have hQs_nonempty : Qs.Nonempty := ⟨rep 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let M : ℝ := Qs.sup' hQs_nonempty (fun Q => Q.naiveHeight)
  let B : ℝ := M + C' + 1
  let S : Set E.Point := {R : E.Point | R.naiveHeight ≤ B}
  have hSfin : S.Finite := finite_le_naiveHeight E B
  let G : AddSubgroup E.Point := AddSubgroup.closure ((Qs : Set E.Point) ∪ S)
  have hGtop : G = ⊤ := by
    by_contra hne
    have hex : ∃ P0 : E.Point, P0 ∉ G := by
      by_contra hall
      push_neg at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨P0, hP0⟩ := hex
    let D : Set E.Point := {P : E.Point | P ∉ G ∧ P.naiveHeight ≤ P0.naiveHeight}
    have hDfin : D.Finite := (finite_le_naiveHeight E P0.naiveHeight).subset (fun P hP => hP.2)
    have hDne : D.Nonempty := ⟨P0, hP0, le_rfl⟩
    obtain ⟨P, hPD, hPmin⟩ := hDfin.toFinset.exists_min_image (fun R => R.naiveHeight) (by rwa [Set.Finite.toFinset_nonempty])
    have hPD' : P ∈ D := (Set.Finite.mem_toFinset hDfin).mp hPD
    have hPmin' : ∀ y ∈ D, P.naiveHeight ≤ y.naiveHeight := fun y hy => hPmin y ((Set.Finite.mem_toFinset hDfin).mpr hy)
    have hPB : B < P.naiveHeight := by
      by_contra hle
      push_neg at hle
      exact hPD'.1 (AddSubgroup.subset_closure (Or.inr hle))
    let q : E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range := QuotientAddGroup.mk P
    let Q : E.Point := rep q
    have hQmem : Q ∈ Qs := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hQle : Q.naiveHeight ≤ M := Finset.le_sup' (fun R => R.naiveHeight) hQmem
    have hdiff : P - Q ∈ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range := by
      have hmk : QuotientAddGroup.mk (s := (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range) Q =
          QuotientAddGroup.mk P := Quotient.out_eq q
      rw [← sub_eq_zero] at hmk
      exact (QuotientAddGroup.eq_zero_iff (P - Q)).mp (by
        have := congrArg Neg.neg hmk
        simpa [sub_eq_add_neg, add_comm] using this)
    obtain ⟨R, hR⟩ := hdiff
    change 2 • R = P - Q at hR
    have hdup : 4 * R.naiveHeight - C' ≤ (2 • R).naiveHeight := by
      have h1 := hpar R R
      have h0 : (0 : E.Point).naiveHeight = 0 := by simp [Point.naiveHeight]
      rw [show R + R = 2 • R by rw [two_nsmul], sub_self, h0, add_zero] at h1
      linarith [(abs_le.mp h1).1]
    have hsub : (P - Q).naiveHeight ≤ 2 * P.naiveHeight + 2 * Q.naiveHeight + C' := by
      have h1 := hpar P Q
      have hnn := naiveHeight_nonneg (P + Q)
      linarith [(abs_le.mp h1).2]
    have hRlt : R.naiveHeight < P.naiveHeight := by
      rw [hR] at hdup
      linarith
    have hRG : R ∈ G := by
      by_contra hRnG
      exact not_lt.mpr (hPmin' R ⟨hRnG, hRlt.le.trans hPD'.2⟩) hRlt
    have hQG : Q ∈ G := AddSubgroup.subset_closure (Or.inl hQmem)
    have hPG : P ∈ G := by
      have : P = Q + (R + R) := by
        rw [← two_nsmul, hR]; abel
      rw [this]
      exact G.add_mem hQG (G.add_mem hRG hRG)
    exact hPD'.1 hPG
  have hfg : AddGroup.FG E.Point := by
    refine ⟨Qs ∪ hSfin.toFinset, ?_⟩
    rw [Finset.coe_union, Set.Finite.coe_toFinset]
    exact hGtop
  exact Module.Finite.iff_addGroup_fg.mpr hfg

lemma two_pow_finrank_le_card_quot_two (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    [Finite (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range)] :
    2 ^ Module.finrank ℤ A ≤ Nat.card (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range) := by
  classical
  have : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨r, ι, hιfin, p, hp, e, ⟨he0⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  letI : Fintype ι := hιfin
  let fEquiv : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
  let he : A ≃+ (Fin r → ℤ) × (⨁ i : ι, ZMod (p i ^ e i)) :=
    he0.trans (AddEquiv.prodCongr fEquiv (AddEquiv.refl _))
  let Q := A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range
  let f : A →+ (Fin r → ZMod 2) :=
    (AddMonoidHom.pi fun i : Fin r =>
      (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) i)).comp
      ((AddMonoidHom.fst (Fin r → ℤ) _).comp he.toAddMonoidHom)
  have hfsurj : Function.Surjective f := by
    intro v
    let z : Fin r → ℤ := fun i => (v i).val
    refine ⟨he.symm (z, 0), ?_⟩
    ext i
    simp [f, z]
  have hker : (nsmulAddMonoidHom 2 : A →+ A).range ≤ f.ker := by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker]
    ext i
    have h2 : f (nsmulAddMonoidHom 2 x) = 2 • f x := map_nsmul f 2 x
    change f (nsmulAddMonoidHom 2 x) i = 0
    rw [h2, Pi.smul_apply, two_nsmul, CharTwo.add_self_eq_zero]
  let fbar : Q →+ (Fin r → ZMod 2) := QuotientAddGroup.lift _ f hker
  have hfbarsurj : Function.Surjective fbar := by
    intro v
    obtain ⟨x, hx⟩ := hfsurj v
    exact ⟨QuotientAddGroup.mk x, hx⟩
  have hcard_ge : Nat.card (Fin r → ZMod 2) ≤ Nat.card Q :=
    Nat.card_le_card_of_surjective fbar hfbarsurj
  have hTfin : Finite (⨁ i : ι, ZMod (p i ^ e i)) := by
    haveI : ∀ i : ι, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    let eT : (⨁ i : ι, ZMod (p i ^ e i)) ≃ₗ[ℤ] (∀ i : ι, ZMod (p i ^ e i)) :=
      DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))
    exact Finite.of_equiv _ eT.symm.toEquiv
  haveI : Finite (⨁ i : ι, ZMod (p i ^ e i)) := hTfin
  haveI : Fintype (⨁ i : ι, ZMod (p i ^ e i)) := Fintype.ofFinite _
  let he' : A ≃ₗ[ℤ] (Fin r → ℤ) × (⨁ i : ι, ZMod (p i ^ e i)) := he.toIntLinearEquiv
  have hfinr : Module.finrank ℤ A = r := by
    let g : A →ₗ[ℤ] (Fin r → ℤ) := (LinearMap.fst ℤ (Fin r → ℤ) _).comp he'.toLinearMap
    have hgsurj : Function.Surjective g := Prod.fst_surjective.comp he'.surjective
    have hgker : LinearMap.ker g = Submodule.torsion ℤ A := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_torsion_iff]
      constructor
      · intro hx
        refine ⟨⟨Fintype.card (⨁ i : ι, ZMod (p i ^ e i)),
            mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Fintype.card_ne_zero)⟩, ?_⟩
        apply he'.injective
        rw [map_zero, Submonoid.smul_def, map_zsmul]
        apply Prod.ext
        · change (Fintype.card (⨁ i : ι, ZMod (p i ^ e i)) : ℤ) • (he' x).1 = 0
          have : (he' x).1 = 0 := hx
          rw [this, smul_zero]
        · change (Fintype.card (⨁ i : ι, ZMod (p i ^ e i)) : ℤ) • (he' x).2 = 0
          rw [natCast_zsmul]; exact card_nsmul_eq_zero
      · rintro ⟨⟨k, hk⟩, hkx⟩
        have hk0 : k ≠ 0 := nonZeroDivisors.ne_zero hk
        have h1 : k • g x = 0 := by
          rw [← map_zsmul]
          change g ((⟨k, hk⟩ : ℤ⁰) • x) = 0
          rw [hkx, map_zero]
        funext i
        have hi : k * (g x i) = 0 := by
          have := congrFun h1 i; simpa [Pi.smul_apply, smul_eq_mul] using this
        exact (mul_eq_zero.mp hi).resolve_left hk0
    have eQ : (A ⧸ Submodule.torsion ℤ A) ≃ₗ[ℤ] (Fin r → ℤ) := by
      rw [← hgker]; exact g.quotKerEquivOfSurjective hgsurj
    rw [← finrank_quotient_eq_of_le_torsion (R := ℤ) (M := A) (M' := Submodule.torsion ℤ A) le_rfl,
        eQ.finrank_eq, Module.finrank_pi_fintype]
    simp
  rw [hfinr]
  calc 2 ^ r = Nat.card (Fin r → ZMod 2) := by simp
    _ ≤ Nat.card Q := hcard_ge

end EK29Height

namespace EK29H2

open scoped Classical

def a4 : ℤ := -27006183241630922218434652145297453784768054621836357954737385
def a6 : ℤ := 55258058551342376475736699591118191821521067032535079608372404779149413277716173425636721497
def B : ℤ := 16 * a4
def C : ℤ := 64 * a6
def c4Z : ℤ := 1 - 48 * a4
def c6Z : ℤ := -1 + 72 * a4 - 864 * a6
def ΔZ : ℤ :=
  -2 ^ 19 * 3 ^ 7 * 5 ^ 7 * 7 ^ 4 * 11 ^ 5 * 13 ^ 3 * 17 ^ 4 * 31 ^ 3 * 41 ^ 2 * 43 ^ 2 * 61 ^ 2 *
  233 * 241 ^ 2 * 4139 * 678146849364709860535420504397393 *
  159788990966780131363155786084695062643236502969 *
  4402149008473369392540402625019227412319473055901
def discF : ℤ := 256 * ΔZ

noncomputable abbrev fZ : ℤ[X] := X ^ 3 + X ^ 2 + Polynomial.C B * X + Polynomial.C C
noncomputable abbrev fQ : ℚ[X] := fZ.map (algebraMap ℤ ℚ)

lemma ΔZ_eq : (ΔZ : ℚ) = EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.Δ := by
  rw [EllipticCurveRank.WeierstrassCurve.Δ_elkiesKlagsbrun29]
  unfold ΔZ
  norm_num

lemma discF_formula : discF = B ^ 2 - 4 * B ^ 3 - 4 * C - 27 * C ^ 2 + 18 * B * C := by
  unfold discF ΔZ B C a4 a6
  norm_num

lemma discF_neg : discF < 0 := by
  unfold discF ΔZ
  norm_num

lemma c4_c6_Δ : c4Z ^ 3 - c6Z ^ 2 = 1728 * ΔZ := by
  unfold c4Z c6Z ΔZ a4 a6
  norm_num

lemma gcd_c4_Δ : Int.gcd c4Z ΔZ = 1 := by
  unfold c4Z ΔZ a4
  norm_num

lemma fZ_monic : fZ.Monic := by
  unfold fZ
  monicity!

lemma fQ_monic : fQ.Monic := fZ_monic.map _

lemma fQ_natDegree : fQ.natDegree = 3 := by
  have hZ : fZ.natDegree = 3 := by
    unfold fZ
    compute_degree!
  rw [fQ, fZ_monic.natDegree_map, hZ]

lemma fZ_eval (x : ℤ) : fZ.eval x = x ^ 3 + x ^ 2 + B * x + C := by
  unfold fZ
  simp [eval_add, eval_mul, eval_pow, eval_X]

lemma fZ_deriv_eval (x : ℤ) : (Polynomial.derivative fZ).eval x = 3 * x ^ 2 + 2 * x + B := by
  unfold fZ
  simp [derivative_add, derivative_mul, derivative_pow, derivative_X,
    eval_add, eval_mul, eval_pow, eval_X]

lemma fQ_eval (x : ℚ) : fQ.eval x = x ^ 3 + x ^ 2 + (B : ℚ) * x + (C : ℚ) := by
  unfold fQ fZ
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    eval_add, eval_mul, eval_pow, eval_X]

-- Primality of the three large factors of ΔZ via Pocklington certificates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_19899743 : Nat.Prime 19899743 := by
  apply DotPocklington.check_sound (19899743, 5, [2, 29, 29, 11831]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_331222109 : Nat.Prime 331222109 := by
  apply DotPocklington.check_sound (331222109, 2, [2, 2, 7, 29, 41]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2649776873 : Nat.Prime 2649776873 := by
  apply DotPocklington.check_sound (2649776873, 3, [2, 2, 2, 331222109]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime_331222109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2955016997 : Nat.Prime 2955016997 := by
  apply DotPocklington.check_sound (2955016997, 2, [2, 2, 2297, 321617]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_3872904799 : Nat.Prime 3872904799 := by
  apply DotPocklington.check_sound (3872904799, 6, [2, 3, 7, 431, 213949]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_15491619197 : Nat.Prime 15491619197 := by
  apply DotPocklington.check_sound (15491619197, 2, [2, 2, 3872904799]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_3872904799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_130356988441 : Nat.Prime 130356988441 := by
  apply DotPocklington.check_sound (130356988441, 17, [2, 2, 2, 3, 5, 7, 461]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_241871010697 : Nat.Prime 241871010697 := by
  apply DotPocklington.check_sound (241871010697, 5, [2, 2, 2, 3, 3, 7, 61, 193]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_6782143294831660163 : Nat.Prime 6782143294831660163 := by
  apply DotPocklington.check_sound (6782143294831660163, 2, [2, 11, 19899743, 15491619197]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime_19899743
  · exact prime_15491619197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_979007091416396757701203123 : Nat.Prime 979007091416396757701203123 := by
  apply DotPocklington.check_sound (979007091416396757701203123, 5, [2, 3, 3, 3, 31, 53, 1627, 6782143294831660163]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_6782143294831660163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_42384178085294366283463781524837 : Nat.Prime 42384178085294366283463781524837 := by
  apply DotPocklington.check_sound (42384178085294366283463781524837, 2, [2, 2, 3, 31, 137, 1549, 241871010697]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_241871010697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_678146849364709860535420504397393 : Nat.Prime 678146849364709860535420504397393 := by
  apply DotPocklington.check_sound (678146849364709860535420504397393, 3, [2, 2, 2, 2, 42384178085294366283463781524837]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_42384178085294366283463781524837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_159788990966780131363155786084695062643236502969 : Nat.Prime 159788990966780131363155786084695062643236502969 := by
  apply DotPocklington.check_sound (159788990966780131363155786084695062643236502969, 3, [2, 2, 2, 23, 1031, 1997, 291721, 2649776873, 2955016997]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_2649776873
  · exact prime_2955016997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem prime_4402149008473369392540402625019227412319473055901 : Nat.Prime 4402149008473369392540402625019227412319473055901 := by
  apply DotPocklington.check_sound (4402149008473369392540402625019227412319473055901, 2, [2, 2, 3, 3, 5, 5, 7, 31, 239, 739, 130356988441, 979007091416396757701203123]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_130356988441
  · exact prime_979007091416396757701203123

def S0 : Finset ℕ := {7, 17, 41, 43, 61, 241}

lemma card_S0 : S0.card = 6 := by decide

private lemma nd_233_ΔZ : ¬ (233 : ℤ) ^ 2 ∣ ΔZ := by unfold ΔZ; norm_num
private lemma nd_4139_ΔZ : ¬ (4139 : ℤ) ^ 2 ∣ ΔZ := by unfold ΔZ; norm_num
private lemma nd_p1_ΔZ : ¬ (678146849364709860535420504397393 : ℤ) ^ 2 ∣ ΔZ := by unfold ΔZ; norm_num
private lemma nd_p2_ΔZ : ¬ (159788990966780131363155786084695062643236502969 : ℤ) ^ 2 ∣ ΔZ := by unfold ΔZ; norm_num
private lemma nd_p3_ΔZ : ¬ (4402149008473369392540402625019227412319473055901 : ℤ) ^ 2 ∣ ΔZ := by unfold ΔZ; norm_num

-- Classify every prime dividing discF = 256 * ΔZ.
lemma prime_dvd_discF_cases {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ discF) :
    p ∈ S0 ∨
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 31 ∨
      (5 ≤ p ∧ (p : ℤ) ∣ ΔZ ∧ ¬ (p : ℤ) ^ 2 ∣ ΔZ ∧ ¬ (p : ℤ) ∣ c4Z) := by
  have hnat : p ∣ ΔZ.natAbs := by
    have h1 : p ∣ (256 * ΔZ).natAbs := Int.natCast_dvd.mp hd
    rw [Int.natAbs_mul] at h1
    rcases hp.dvd_mul.mp h1 with h2 | h2
    · have hp2 : p = 2 := (Nat.prime_two.eq_one_or_self_of_dvd p
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 8 by simpa using h2))).resolve_left hp.ne_one
      subst hp2; norm_num [ΔZ]
    · exact h2
  have hnc4 : ¬ (p : ℤ) ∣ c4Z := by
    intro hc4
    have hdiv : p ∣ Int.gcd c4Z ΔZ := Nat.dvd_gcd (Int.natCast_dvd.mp hc4) hnat
    rw [gcd_c4_Δ] at hdiv; exact hp.not_dvd_one hdiv
  have hΔ : (p : ℤ) ∣ ΔZ := Int.natCast_dvd.mpr hnat
  have hfac : ΔZ.natAbs =
      2 ^ 19 * 3 ^ 7 * 5 ^ 7 * 7 ^ 4 * 11 ^ 5 * 13 ^ 3 * 17 ^ 4 * 31 ^ 3 * 41 ^ 2 * 43 ^ 2 *
      61 ^ 2 * 233 * 241 ^ 2 * 4139 * 678146849364709860535420504397393 *
      159788990966780131363155786084695062643236502969 *
      4402149008473369392540402625019227412319473055901 := by unfold ΔZ; norm_num
  rw [hfac] at hnat
  have hstep {q : ℕ} (hq : q.Prime) (hdvd : p ∣ q) : p = q :=
    (hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
  have hpow {q k : ℕ} (hq : q.Prime) (hdvd : p ∣ q ^ k) : p = q :=
    hstep hq (hp.dvd_of_dvd_pow hdvd)
  rcases hp.dvd_mul.mp hnat with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · rcases hp.dvd_mul.mp h with h | h
          · rcases hp.dvd_mul.mp h with h | h
            · rcases hp.dvd_mul.mp h with h | h
              · rcases hp.dvd_mul.mp h with h | h
                · rcases hp.dvd_mul.mp h with h | h
                  · rcases hp.dvd_mul.mp h with h | h
                    · rcases hp.dvd_mul.mp h with h | h
                      · rcases hp.dvd_mul.mp h with h | h
                        · rcases hp.dvd_mul.mp h with h | h
                          · rcases hp.dvd_mul.mp h with h | h
                            · rcases hp.dvd_mul.mp h with h | h
                              · rcases hp.dvd_mul.mp h with h | h
                                · exact Or.inr (Or.inl (hpow (by norm_num) h))
                                · exact Or.inr (Or.inr (Or.inl (hpow (by norm_num) h)))
                              · exact Or.inr (Or.inr (Or.inr (Or.inl (hpow (by norm_num) h))))
                            · exact Or.inl (by rw [hpow (by norm_num) h]; simp [S0])
                          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpow (by norm_num) h)))))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpow (by norm_num) h))))))
                      · exact Or.inl (by rw [hpow (by norm_num) h]; simp [S0])
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpow (by norm_num) h)))))))
                  · exact Or.inl (by rw [hpow (by norm_num) h]; simp [S0])
                · exact Or.inl (by rw [hpow (by norm_num) h]; simp [S0])
              · exact Or.inl (by rw [hpow (by norm_num) h]; simp [S0])
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
                have heq := hstep (by norm_num) h; rw [heq]; exact ⟨by norm_num, heq ▸ hΔ, nd_233_ΔZ, heq ▸ hnc4⟩)))))))
          · exact Or.inl (by rw [hpow (by norm_num) h]; simp [S0])
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
            have heq := hstep (by norm_num) h; rw [heq]; exact ⟨by norm_num, heq ▸ hΔ, nd_4139_ΔZ, heq ▸ hnc4⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          have heq := hstep prime_678146849364709860535420504397393 h; rw [heq]; exact ⟨by norm_num, heq ▸ hΔ, nd_p1_ΔZ, heq ▸ hnc4⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        have heq := hstep prime_159788990966780131363155786084695062643236502969 h; rw [heq]; exact ⟨by norm_num, heq ▸ hΔ, nd_p2_ΔZ, heq ▸ hnc4⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      have heq := hstep prime_4402149008473369392540402625019227412319473055901 h; rw [heq]; exact ⟨by norm_num, heq ▸ hΔ, nd_p3_ΔZ, heq ▸ hnc4⟩)))))))

-- Taylor lift existence for every prime with v_p(ΔZ) = 1.
lemma exists_u0_of_v_eq_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : (p : ℤ) ∣ ΔZ) (hnd2 : ¬ (p : ℤ) ^ 2 ∣ ΔZ) (hnc4 : ¬ (p : ℤ) ∣ c4Z) :
    ∃ u0 : ℤ, (p : ℤ) ∣ fZ.eval u0 ∧ ¬ (p : ℤ) ^ 2 ∣ fZ.eval u0 ∧
      (p : ℤ) ^ 2 ∣ (Polynomial.derivative fZ).eval u0 ∧ ¬ (p : ℤ) ∣ (3 * u0 + 1) := by
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hnd2_nat : ¬ (p : ℤ) ∣ 2 := by
    intro h; have := Int.le_of_dvd (by norm_num) h; omega
  have hnd3_nat : ¬ (p : ℤ) ∣ 3 := by
    intro h; have := Int.le_of_dvd (by norm_num) h; omega
  have hnc6 : ¬ (p : ℤ) ∣ c6Z := by
    intro hc6
    have h1 : (p : ℤ) ∣ c4Z ^ 3 := by
      have : c4Z ^ 3 = c6Z ^ 2 + 1728 * ΔZ := by linarith [c4_c6_Δ]
      rw [this]
      exact dvd_add (dvd_pow hc6 (by norm_num)) (dvd_mul_of_dvd_right hd _)
    exact hnc4 (hp_int.dvd_of_dvd_pow h1)
  have hnd_disc2 : ¬ (p : ℤ) ^ 2 ∣ discF := by
    intro h
    unfold discF at h
    have hcop : IsCoprime ((p : ℤ) ^ 2) (256 : ℤ) := by
      refine (IsCoprime.pow_left ?_)
      rw [Int.isCoprime_iff_nat_coprime]
      have : (256 : ℤ).natAbs = 2 ^ 8 := by norm_num
      rw [this]
      exact ((hp.coprime_iff_not_dvd.mpr (by
        intro h2; have := Nat.le_of_dvd (by norm_num) h2; omega)).pow_right 8)
    exact hnd2 (hcop.dvd_of_dvd_mul_left h)
  let s : ℤ := 6 * B - 2
  let t : ℤ := 9 * C - B
  have hs_eq : s = -2 * c4Z := by unfold s B c4Z; ring
  have hns : ¬ (p : ℤ) ∣ s := by
    rw [hs_eq]
    intro h
    rcases hp_int.dvd_mul.mp h with h2 | h4
    · exact hnd2_nat (by rwa [dvd_neg] at h2)
    · exact hnc4 h4
  have hcop_s : IsCoprime s (p : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (hp.coprime_iff_not_dvd.mpr fun h => hns (Int.natCast_dvd.mpr h)).symm
  obtain ⟨si, sp, hbez⟩ := hcop_s
  let r : ℤ := -t * si
  let w : ℤ := s * r + t
  have hpw : (p : ℤ) ∣ w := by
    refine ⟨t * sp, ?_⟩
    dsimp only [w, r]
    linear_combination -t * hbez
  have hc62_eq : 9 * B - 27 * C - 2 = 2 * c6Z := by unfold B C c6Z; ring
  have hid_f : s ^ 3 * fZ.eval r =
      -(2 * c6Z) * discF + w * (-9 * discF) + w ^ 2 * (2 * c6Z) + w ^ 3 := by
    rw [fZ_eval, discF_formula]
    dsimp only [w, s, t]
    unfold B C c6Z; ring
  have hid_fp : s ^ 2 * (Polynomial.derivative fZ).eval r =
      -9 * discF + w * (4 * c6Z) + 3 * w ^ 2 := by
    rw [fZ_deriv_eval, discF_formula]
    dsimp only [w, s, t]
    unfold B C c6Z; ring
  have hid_fpp : s * (6 * r + 2) = 4 * c6Z + 6 * w := by
    dsimp only [w, s, t]
    unfold B C c6Z; ring
  have hpdisc : (p : ℤ) ∣ discF := dvd_mul_of_dvd_right hd 256
  have hpf_r : (p : ℤ) ∣ fZ.eval r := by
    have h1 : (p : ℤ) ∣ s ^ 3 * fZ.eval r := by
      rw [hid_f]
      exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hpdisc _)
        (dvd_mul_of_dvd_left hpw _)) (dvd_mul_of_dvd_left (dvd_pow hpw (by norm_num)) _))
        (dvd_pow hpw (by norm_num))
    rcases hp_int.dvd_mul.mp h1 with hs3 | hf
    · exact (hns (hp_int.dvd_of_dvd_pow hs3)).elim
    · exact hf
  have hnd2f_r : ¬ (p : ℤ) ^ 2 ∣ fZ.eval r := by
    intro hf2
    have h1 : (p : ℤ) ^ 2 ∣ s ^ 3 * fZ.eval r := dvd_mul_of_dvd_right hf2 _
    have h2 : (p : ℤ) ^ 2 ∣ w * (-9 * discF) := by
      have := mul_dvd_mul hpw (dvd_mul_of_dvd_right hpdisc (-9))
      simpa [sq] using this
    have h3 : (p : ℤ) ^ 2 ∣ w ^ 2 * (2 * c6Z) := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpw 2) _
    have h4 : (p : ℤ) ^ 2 ∣ w ^ 3 :=
      (pow_dvd_pow_of_dvd hpw 2).trans (pow_dvd_pow w (by norm_num))
    have h5 : (p : ℤ) ^ 2 ∣ -(2 * c6Z) * discF := by
      have : -(2 * c6Z) * discF = s ^ 3 * fZ.eval r - (w * (-9 * discF) + w ^ 2 * (2 * c6Z) + w ^ 3) := by
        linarith [hid_f]
      rw [this]
      exact dvd_sub h1 (dvd_add (dvd_add h2 h3) h4)
    have hcop2 : IsCoprime ((p : ℤ) ^ 2) (-(2 * c6Z)) := by
      refine IsCoprime.pow_left ?_
      rw [Int.isCoprime_iff_nat_coprime]
      refine (hp.coprime_iff_not_dvd.mpr fun h => ?_)
      have h' : (p : ℤ) ∣ -(2 * c6Z) := Int.natCast_dvd.mpr h
      rw [dvd_neg] at h'
      rcases hp_int.dvd_mul.mp h' with h2' | h6'
      · exact hnd2_nat h2'
      · exact hnc6 h6'
    exact hnd_disc2 (hcop2.dvd_of_dvd_mul_left h5)
  have hpfp_r : (p : ℤ) ∣ (Polynomial.derivative fZ).eval r := by
    have h1 : (p : ℤ) ∣ s ^ 2 * (Polynomial.derivative fZ).eval r := by
      rw [hid_fp]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hpdisc _) (dvd_mul_of_dvd_left hpw _))
        (dvd_mul_of_dvd_right (dvd_pow hpw (by norm_num)) _)
    rcases hp_int.dvd_mul.mp h1 with hs2 | hfp
    · exact (hns (hp_int.dvd_of_dvd_pow hs2)).elim
    · exact hfp
  have hnd3r1 : ¬ (p : ℤ) ∣ (3 * r + 1) := by
    intro h3r1
    have h6r2 : (p : ℤ) ∣ 6 * r + 2 := by
      rw [show 6 * r + 2 = 2 * (3 * r + 1) by ring]
      exact dvd_mul_of_dvd_right h3r1 2
    have h4c6 : (p : ℤ) ∣ 4 * c6Z := by
      have : 4 * c6Z = s * (6 * r + 2) - 6 * w := by linarith [hid_fpp]
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right h6r2 _) (dvd_mul_of_dvd_right hpw _)
    rcases hp_int.dvd_mul.mp h4c6 with h4 | h6
    · exact hnd2_nat (hp_int.dvd_of_dvd_pow (show (p : ℤ) ∣ 2 ^ 2 by simpa using h4))
    · exact hnc6 h6
  have hnd6r2 : ¬ (p : ℤ) ∣ (6 * r + 2) := by
    intro h
    rw [show 6 * r + 2 = 2 * (3 * r + 1) by ring] at h
    rcases hp_int.dvd_mul.mp h with h2 | h3
    · exact hnd2_nat h2
    · exact hnd3r1 h3
  have hcop6 : IsCoprime (6 * r + 2) (p : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    exact (hp.coprime_iff_not_dvd.mpr fun h => hnd6r2 (Int.natCast_dvd.mpr h)).symm
  obtain ⟨u, v, hbez6⟩ := hcop6
  obtain ⟨q, hq⟩ := hpfp_r
  let k : ℤ := -q * u
  let u0 : ℤ := r + k * p
  refine ⟨u0, ?_, ?_, ?_, ?_⟩
  · have htf : fZ.eval u0 = fZ.eval r + k * p * (Polynomial.derivative fZ).eval r +
        (k * p) ^ 2 * (3 * r + 1) + (k * p) ^ 3 := by
      rw [fZ_eval, fZ_eval, fZ_deriv_eval]; dsimp only [u0]; ring
    rw [htf]
    refine dvd_add (dvd_add (dvd_add hpf_r ?_) ?_) ?_
    · rw [hq]; exact ⟨k * p * q, by ring⟩
    · exact ⟨k ^ 2 * p * (3 * r + 1), by ring⟩
    · exact ⟨k ^ 3 * p ^ 2, by ring⟩
  · intro hf2
    have htf : fZ.eval r = fZ.eval u0 - (k * p * (Polynomial.derivative fZ).eval r +
        (k * p) ^ 2 * (3 * r + 1) + (k * p) ^ 3) := by
      rw [fZ_eval, fZ_eval, fZ_deriv_eval]; dsimp only [u0]; ring
    apply hnd2f_r
    rw [htf]
    refine dvd_sub hf2 (dvd_add (dvd_add ?_ ?_) ?_)
    · rw [hq]; exact ⟨k * q, by ring⟩
    · exact ⟨k ^ 2 * (3 * r + 1), by ring⟩
    · exact ⟨k ^ 3 * p, by ring⟩
  · have htfp : (Polynomial.derivative fZ).eval u0 =
        (Polynomial.derivative fZ).eval r + k * p * (6 * r + 2) + 3 * (k * p) ^ 2 := by
      rw [fZ_deriv_eval, fZ_deriv_eval]; dsimp only [u0]; ring
    rw [htfp, hq]
    have : p * q + k * p * (6 * r + 2) + 3 * (k * p) ^ 2 =
        p ^ 2 * (q * v + 3 * k ^ 2) := by
      dsimp only [k]
      linear_combination -p * q * hbez6
    rw [this]
    exact dvd_mul_right _ _
  · intro h3u0
    apply hnd3r1
    have : 3 * r + 1 = (3 * u0 + 1) - 3 * k * p := by dsimp only [u0]; ring
    rw [this]
    exact dvd_sub h3u0 ⟨3 * k, by ring⟩

-- Number field K = Q[u]/(fQ) and its ring of integers O_K.
instance factIrredQ : Fact (Irreducible fQ) := irred_fact

abbrev K := AdjoinRoot fQ
abbrev OK := NumberField.RingOfIntegers K

noncomputable def θ : K := AdjoinRoot.root fQ

lemma finrank_K : Module.finrank ℚ K = 3 := by
  have := (AdjoinRoot.powerBasis fQ_monic.ne_zero).finrank
  rw [show (AdjoinRoot.powerBasis fQ_monic.ne_zero).dim = fQ.natDegree from rfl, fQ_natDegree] at this
  exact this

lemma fQ_eq_map : fQ = fZ.map (algebraMap ℤ ℚ) := rfl

lemma aeval_θ_fQ : Polynomial.aeval θ fQ = 0 := by
  rw [Polynomial.aeval_def]
  exact AdjoinRoot.eval₂_root fQ

lemma aeval_θ_fZ : Polynomial.aeval θ fZ = 0 := by
  have h : Polynomial.aeval θ fQ = 0 := aeval_θ_fQ
  rw [Polynomial.aeval_map_algebraMap] at h
  exact h

lemma θ_pow_three : θ ^ 3 + θ ^ 2 + (B : K) * θ + (C : K) = 0 := by
  have h := aeval_θ_fZ
  unfold fZ at h
  simpa [map_add, map_mul, map_pow, aeval_X, aeval_C] using h

lemma isIntegral_θ : IsIntegral ℤ θ :=
  ⟨fZ, fZ_monic, aeval_θ_fZ⟩

noncomputable def θO : OK := ⟨θ, isIntegral_θ⟩

lemma θO_pow_three : θO ^ 3 + θO ^ 2 + (B : OK) * θO + (C : OK) = 0 := by
  apply Subtype.ext
  exact_mod_cast θ_pow_three

lemma fZ_eval_θO : Polynomial.aeval θO fZ = 0 := by
  apply Subtype.ext
  have h1 : (algebraMap OK K) (Polynomial.aeval θO fZ) = Polynomial.aeval (algebraMap OK K θO) fZ :=
    (Polynomial.aeval_algebraMap_apply K θO fZ).symm
  change (algebraMap OK K) (Polynomial.aeval θO fZ) = 0
  rw [h1]
  exact aeval_θ_fZ

lemma sub_θ_ne_zero (u : ℚ) : (u : K) - θ ≠ 0 := by
  intro h
  have hu : θ = algebraMap ℚ K u := by
    rw [show algebraMap ℚ K u = (u : K) by simp]
    exact (sub_eq_zero.mp h).symm
  have hev : fQ.eval u = 0 := by
    have h1 : Polynomial.aeval (algebraMap ℚ K u) fQ = 0 := by
      rw [← hu]; exact aeval_θ_fQ
    rw [Polynomial.aeval_algebraMap_apply] at h1
    exact (FaithfulSMul.algebraMap_eq_zero_iff ℚ K).mp (by simpa [Polynomial.aeval_def] using h1)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev
  have hdeg : (Polynomial.X - Polynomial.C u).natDegree = 1 := Polynomial.natDegree_X_sub_C u
  rcases factIrredQ.out.isUnit_or_isUnit hq with hunit | hunit
  · have := Polynomial.natDegree_eq_zero_of_isUnit hunit; omega
  · have hqne : q ≠ 0 := fun hz => fQ_monic.ne_zero (by rw [hq, hz, mul_zero])
    have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u) hqne
    have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [← hq, fQ_natDegree, hdeg, hqdeg] at hmul
    omega

-- Real and complex places of K: discF < 0 implies r1 = 1, r2 = 1, unit rank = 1.
lemma unique_real_root : ∃! r : ℝ, r ^ 3 + r ^ 2 + (B : ℝ) * r + (C : ℝ) = 0 := by
  let g : ℝ → ℝ := fun x => x ^ 3 + x ^ 2 + (B : ℝ) * x + (C : ℝ)
  have hneg : g (-(10 : ℝ) ^ 100) < 0 := by
    dsimp only [g]; unfold B C a4 a6; norm_num
  have hpos : 0 < g ((10 : ℝ) ^ 100) := by
    dsimp only [g]; unfold B C a4 a6; norm_num
  have hcont : ContinuousOn g (Set.Icc (-(10 : ℝ) ^ 100) ((10 : ℝ) ^ 100)) :=
    (by fun_prop : Continuous g).continuousOn
  obtain ⟨r0, _, hr0⟩ := intermediate_value_Icc (by norm_num : -(10 : ℝ) ^ 100 ≤ (10 : ℝ) ^ 100)
    hcont ⟨hneg.le, hpos.le⟩
  refine ⟨r0, hr0, fun r1 hr1 => ?_⟩
  by_contra hne
  let r2 : ℝ := -1 - r0 - r1
  have hdiff : r1 - r0 ≠ 0 := sub_ne_zero.mpr hne
  have hB : (B : ℝ) = r0 * r1 + r0 * r2 + r1 * r2 := by
    have hsub : g r1 - g r0 = 0 := by linarith
    have hfac : g r1 - g r0 = (r1 - r0) * (r1 ^ 2 + r1 * r0 + r0 ^ 2 + r1 + r0 + (B : ℝ)) := by
      dsimp only [g]; ring
    have hquad : r1 ^ 2 + r1 * r0 + r0 ^ 2 + r1 + r0 + (B : ℝ) = 0 :=
      (mul_eq_zero.mp (hfac ▸ hsub)).resolve_left hdiff
    dsimp only [r2]; linarith
  have hC : (C : ℝ) = -(r0 * r1 * r2) := by
    have h0 : g r0 = 0 := hr0
    dsimp only [g] at h0
    rw [hB] at h0
    dsimp only [r2] at h0 ⊢
    linarith
  have hd : (discF : ℝ) = ((r0 - r1) * (r0 - r2) * (r1 - r2)) ^ 2 := by
    rw [discF_formula]; push_cast; rw [hB, hC]; ring
  have hd_nn : (0 : ℝ) ≤ (discF : ℝ) := hd ▸ sq_nonneg _
  have hd_lt : (discF : ℝ) < 0 := by exact_mod_cast discF_neg
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos849.erdos_849.R1.H2.R2.H1.R1.H1.lean (via LTS Wiki)
private lemma ringHom_K_ext {φ ψ : K →+* ℂ} (hθ : φ θ = ψ θ) : φ = ψ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, map_mul, map_pow]
    have hq : φ (AdjoinRoot.of fQ a) = ψ (AdjoinRoot.of fQ a) := by
      rw [show AdjoinRoot.of fQ a = (a : K) from map_ratCast (AdjoinRoot.of fQ) a,
        map_ratCast, map_ratCast]
    change φ (AdjoinRoot.of fQ a) * φ θ ^ n = ψ (AdjoinRoot.of fQ a) * ψ θ ^ n
    rw [hq, hθ]

private lemma nrRealPlaces_K : NumberField.InfinitePlace.nrRealPlaces K = 1 := by
  classical
  rw [← NumberField.InfinitePlace.card_real_embeddings]
  obtain ⟨t0, ht0, huniq⟩ := unique_real_root
  have hrootC : fQ.eval₂ (algebraMap ℚ ℂ) (t0 : ℂ) = 0 := by
    unfold fQ fZ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    have : (t0 : ℂ) ^ 3 + (t0 : ℂ) ^ 2 + (B : ℂ) * (t0 : ℂ) + (C : ℂ) = 0 := by
      exact_mod_cast ht0
    simpa using this
  let φ0 : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) (t0 : ℂ) hrootC
  have hφ0_θ : φ0 θ = (t0 : ℂ) := AdjoinRoot.lift_root hrootC
  have hφ0_real : NumberField.ComplexEmbedding.IsReal φ0 := by
    apply NumberField.ComplexEmbedding.isReal_iff.mpr
    exact ringHom_K_ext (by
      simp only [NumberField.ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply,
        hφ0_θ, Complex.conj_ofReal])
  refine Fintype.card_eq_one_iff.mpr ⟨⟨φ0, hφ0_real⟩, fun ⟨ψ, hψ⟩ => Subtype.ext ?_⟩
  have hψ_real : (ψ θ).im = 0 := by
    have := congrArg (fun f : K →+* ℂ => (f θ).im) (NumberField.ComplexEmbedding.isReal_iff.mp hψ)
    simp only [NumberField.ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply,
      Complex.conj_im] at this
    linarith
  have hψ_root : (ψ θ).re ^ 3 + (ψ θ).re ^ 2 + (B : ℝ) * (ψ θ).re + (C : ℝ) = 0 := by
    have h1 : ψ (θ ^ 3 + θ ^ 2 + (B : K) * θ + (C : K)) = 0 := by
      rw [θ_pow_three]; simp
    simp only [map_add, map_mul, map_pow, map_intCast] at h1
    have heq : ψ θ = ((ψ θ).re : ℂ) := by apply Complex.ext <;> simp [hψ_real]
    rw [heq] at h1
    exact_mod_cast h1
  have hre : (ψ θ).re = t0 := huniq (ψ θ).re hψ_root
  exact ringHom_K_ext (by rw [hφ0_θ]; apply Complex.ext <;> simp [hψ_real, hre])

private lemma nrComplexPlaces_K : NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [nrRealPlaces_K, finrank_K] at h
  omega

private lemma units_rank_K : NumberField.Units.rank K = 1 := by
  unfold NumberField.Units.rank
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      nrRealPlaces_K, nrComplexPlaces_K]

-- The norm-1 unit subgroup U_+ modulo all squares (O_K^x)^2 has cardinality at most 2.
noncomputable def SqOK : Subgroup OKˣ := (powMonoidHom 2 : OKˣ →* OKˣ).range
noncomputable def UPlus : Subgroup OKˣ where
  carrier := {u | Algebra.norm ℤ (u : OK) = 1}
  mul_mem' {a b} ha hb := by
    change Algebra.norm ℤ ((a : OK) * (b : OK)) = 1
    rw [map_mul, ha, hb, mul_one]
  one_mem' := by simp
  inv_mem' {a} ha := by
    have h1 : Algebra.norm ℤ (a : OK) * Algebra.norm ℤ ((a⁻¹ : OKˣ) : OK) = 1 := by
      rw [← map_mul]; simp
    rw [ha, one_mul] at h1
    exact h1

lemma sqOK_le_UPlus : SqOK ≤ UPlus := by
  rintro _ ⟨v, rfl⟩
  change Algebra.norm ℤ ((v : OK) ^ 2) = 1
  rw [map_pow]
  have hunit : IsUnit (Algebra.norm ℤ (v : OK)) := (v.isUnit.map (Algebra.norm ℤ))
  rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] <;> norm_num

lemma finite_and_card_UPlus_quot_sq_le_two :
    Finite (UPlus ⧸ (SqOK.subgroupOf UPlus)) ∧
    Nat.card (UPlus ⧸ (SqOK.subgroupOf UPlus)) ≤ 2 := by
  have hodd : Odd (Module.finrank ℚ K) := by rw [finrank_K]; decide
  have htors : ∀ ζ : OKˣ, ζ ∈ NumberField.Units.torsion K → ζ = 1 ∨ ζ = -1 :=
    fun ζ hζ => NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd ⟨ζ, hζ⟩
  let i0 : Fin (NumberField.Units.rank K) := ⟨0, by rw [units_rank_K]; omega⟩
  let f0 : OKˣ := NumberField.Units.fundSystem K i0
  have hnorm_neg1 : Algebra.norm ℤ (-1 : OK) = -1 := by
    rw [show (-1 : OK) = algebraMap ℤ OK (-1) by simp, Algebra.norm_algebraMap]
    rw [show Module.finrank ℤ OK = 3 by
      rw [NumberField.RingOfIntegers.rank, finrank_K]]
    norm_num
  have hnorm_f0 : Algebra.norm ℤ (f0 : OK) = 1 ∨ Algebra.norm ℤ (f0 : OK) = -1 :=
    Int.isUnit_iff.mp (f0.isUnit.map (Algebra.norm ℤ))
  let g0 : OKˣ := if Algebra.norm ℤ (f0 : OK) = 1 then f0 else -f0
  have hg0_norm : Algebra.norm ℤ (g0 : OK) = 1 := by
    dsimp only [g0]
    split_ifs with h
    · exact h
    · have hm : Algebra.norm ℤ (f0 : OK) = -1 := hnorm_f0.resolve_left h
      change Algebra.norm ℤ (-(f0 : OK)) = 1
      rw [show -(f0 : OK) = (-1 : OK) * (f0 : OK) by ring, map_mul, hnorm_neg1, hm]
      norm_num
  have hg0_mem : g0 ∈ UPlus := hg0_norm
  have hdecomp : ∀ u : OKˣ, u ∈ UPlus → ∃ n : ℤ, u = g0 ^ n := by
    intro u hu
    obtain ⟨⟨⟨ζ, hζ⟩, e⟩, hx, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
    have hprod : (∏ i : Fin (NumberField.Units.rank K), NumberField.Units.fundSystem K i ^ e i) =
        f0 ^ e i0 := by
      have hsub : ∀ i : Fin (NumberField.Units.rank K), i = i0 := by
        intro i; exact Fin.ext (Nat.lt_one_iff.mp (units_rank_K ▸ i.2))
      rw [Finset.prod_eq_single i0
        (fun i _ hi => (hi (hsub i)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
    rw [hprod] at hx
    let n : ℤ := e i0
    have hgn : ∃ s : Bool, u = (if s then -1 else 1) * g0 ^ n := by
      rcases htors ζ hζ with rfl | rfl
      · dsimp only [g0]
        split_ifs with h
        · exact ⟨false, by simpa [n] using hx⟩
        · by_cases heven : Even n
          · refine ⟨false, ?_⟩
            rw [show (-f0) ^ n = (-1 : OKˣ) ^ n * f0 ^ n by rw [← neg_one_mul, mul_zpow]]
            rw [heven.neg_one_zpow, one_mul]; simpa [n] using hx
          · refine ⟨true, ?_⟩
            rw [show (-f0) ^ n = (-1 : OKˣ) ^ n * f0 ^ n by rw [← neg_one_mul, mul_zpow]]
            rw [(Int.not_even_iff_odd.mp heven).neg_one_zpow]; simpa [n] using hx
      · dsimp only [g0]
        split_ifs with h
        · exact ⟨true, by simpa [n] using hx⟩
        · by_cases heven : Even n
          · refine ⟨true, ?_⟩
            rw [show (-f0) ^ n = (-1 : OKˣ) ^ n * f0 ^ n by rw [← neg_one_mul, mul_zpow]]
            rw [heven.neg_one_zpow, one_mul]; simpa [n] using hx
          · refine ⟨false, ?_⟩
            rw [show (-f0) ^ n = (-1 : OKˣ) ^ n * f0 ^ n by rw [← neg_one_mul, mul_zpow]]
            rw [(Int.not_even_iff_odd.mp heven).neg_one_zpow]; simpa [n] using hx
    obtain ⟨s, hs⟩ := hgn
    have hgn_norm : Algebra.norm ℤ ((g0 ^ n : OKˣ) : OK) = 1 := by
      have : g0 ^ n ∈ UPlus := UPlus.zpow_mem hg0_mem n
      exact this
    cases s
    · exact ⟨n, by simpa using hs⟩
    · exfalso
      have hu1 : Algebra.norm ℤ (u : OK) = 1 := hu
      rw [hs] at hu1
      change Algebra.norm ℤ ((-1 : OK) * ((g0 ^ n : OKˣ) : OK)) = 1 at hu1
      rw [map_mul, hnorm_neg1, hgn_norm] at hu1
      norm_num at hu1
  let gbar : UPlus ⧸ (SqOK.subgroupOf UPlus) := QuotientGroup.mk ⟨g0, hg0_mem⟩
  have hsub : ∀ q : UPlus ⧸ (SqOK.subgroupOf UPlus), q = 1 ∨ q = gbar := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H u =>
      obtain ⟨n, hn⟩ := hdecomp u.1 u.2
      have hdiv : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := Int.emod_two_eq_zero_or_one n
      rcases hmod with hm | hm
      · left
        have heq : (QuotientGroup.mk (s := SqOK.subgroupOf UPlus) u) = 1 := by
          rw [QuotientGroup.eq_one_iff]
          refine ⟨g0 ^ (n / 2), ?_⟩
          change (g0 ^ (n / 2)) ^ 2 = u.1
          rw [hn, ← zpow_natCast, ← zpow_mul]
          congr 1; omega
        exact heq
      · right
        have heq : QuotientGroup.mk (s := SqOK.subgroupOf UPlus) u = gbar := by
          change QuotientGroup.mk u = QuotientGroup.mk ⟨g0, hg0_mem⟩
          rw [QuotientGroup.eq]
          refine ⟨g0 ^ ((1 - n) / 2), ?_⟩
          change (g0 ^ ((1 - n) / 2)) ^ 2 = u.1⁻¹ * g0
          have : u.1⁻¹ * g0 = g0 ^ (1 - n) := by
            rw [hn, ← zpow_neg, ← zpow_add_one]; congr 1; omega
          rw [this, ← zpow_natCast, ← zpow_mul]
          congr 1; omega
        exact heq
  let S : Set (UPlus ⧸ (SqOK.subgroupOf UPlus)) := {1, gbar}
  have huniv : (Set.univ : Set (UPlus ⧸ (SqOK.subgroupOf UPlus))) ⊆ S := fun q _ => hsub q
  have hfin : (S : Set _).Finite := (Set.finite_singleton gbar).insert 1
  haveI : Finite (UPlus ⧸ (SqOK.subgroupOf UPlus)) :=
    Set.finite_univ_iff.mp (hfin.subset huniv)
  have hcard_le : Nat.card (UPlus ⧸ (SqOK.subgroupOf UPlus)) ≤ S.ncard := by
    have h1 : Nat.card (UPlus ⧸ (SqOK.subgroupOf UPlus)) =
        Nat.card (Set.univ : Set (UPlus ⧸ (SqOK.subgroupOf UPlus))) := by simp
    rw [h1]
    exact (Nat.card_le_card_of_injective (Set.inclusion huniv) (Set.inclusion_injective huniv)).trans_eq
      (Nat.card_coe_set_eq S)
  refine ⟨inferInstance, hcard_le.trans ?_⟩
  have h := Set.ncard_insert_le (1 : UPlus ⧸ (SqOK.subgroupOf UPlus)) {gbar}
  rw [Set.ncard_singleton] at h
  exact h

-- Norm identities for u - θ and f'(θ).
lemma norm_sub_θ (u : ℚ) : Algebra.norm ℚ ((u : K) - θ) = fQ.eval u := by
  let pb := AdjoinRoot.powerBasis fQ_monic.ne_zero
  have hdim : pb.dim = 3 := by
    rw [show pb.dim = fQ.natDegree from rfl, fQ_natDegree]
  let b3 : Module.Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr hdim)
  have hb0 : b3 0 = 1 := by simp [b3, pb, PowerBasis.basis_eq_pow]
  have hb1 : b3 1 = θ := by simp [b3, pb, PowerBasis.basis_eq_pow, θ]
  have hb2 : b3 2 = θ ^ 2 := by simp [b3, pb, PowerBasis.basis_eq_pow, θ]
  let α : K := (u : K) - θ
  rw [Algebra.norm_eq_matrix_det b3 α]
  let M : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of fun i j => match i, j with
      | 0, 0 => u
      | 0, 1 => 0
      | 0, 2 => (C : ℚ)
      | 1, 0 => -1
      | 1, 1 => u
      | 1, 2 => (B : ℚ)
      | 2, 0 => 0
      | 2, 1 => -1
      | 2, 2 => u + 1
  have hmat : Algebra.leftMulMatrix b3 α = M := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hcol : α * b3 j = ∑ k : Fin 3, M k j • b3 k := by
      fin_cases j
      · rw [Fin.sum_univ_three]
        change α * b3 0 = M 0 0 • b3 0 + M 1 0 • b3 1 + M 2 0 • b3 2
        rw [hb0, hb1, hb2]; dsimp only [M, Matrix.of_apply, α]
        simp only [Algebra.smul_def, map_zero, zero_mul, add_zero, map_neg, map_one]
        change ((u : K) - θ) * 1 = (u : K) * 1 + -1 * θ; ring
      · rw [Fin.sum_univ_three]
        change α * b3 1 = M 0 1 • b3 0 + M 1 1 • b3 1 + M 2 1 • b3 2
        rw [hb0, hb1, hb2]; dsimp only [M, Matrix.of_apply, α]
        simp only [Algebra.smul_def, map_zero, zero_mul, zero_add, map_neg, map_one]
        change ((u : K) - θ) * θ = (u : K) * θ + -1 * θ ^ 2; ring
      · rw [Fin.sum_univ_three]
        change α * b3 2 = M 0 2 • b3 0 + M 1 2 • b3 1 + M 2 2 • b3 2
        rw [hb0, hb1, hb2]; dsimp only [M, Matrix.of_apply, α]
        simp only [Algebra.smul_def, map_add, map_one, map_intCast]
        change ((u : K) - θ) * θ ^ 2 = (C : K) * 1 + (B : K) * θ + ((u : K) + 1) * θ ^ 2
        linear_combination -θ_pow_three
    rw [hcol, map_sum]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp
  rw [hmat, Matrix.det_fin_three, fQ_eval]
  dsimp only [M, Matrix.of_apply]
  ring

lemma norm_fderiv_θO : Algebra.norm ℤ (Polynomial.aeval θO (Polynomial.derivative fZ)) = -discF := by
  have hQ : (Algebra.norm ℤ (Polynomial.aeval θO (Polynomial.derivative fZ)) : ℚ) = (-discF : ℚ) := by
    rw [Algebra.coe_norm_int]
    rw [show ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) =
        3 * θ ^ 2 + 2 * θ + (B : K) by
      change (algebraMap OK K) (Polynomial.aeval θO (Polynomial.derivative fZ)) = _
      rw [← Polynomial.aeval_algebraMap_apply K θO (Polynomial.derivative fZ)]
      unfold fZ
      simp [derivative_add, derivative_mul, derivative_pow, derivative_X, map_ofNat, θO]
      rfl]
    let pb := AdjoinRoot.powerBasis fQ_monic.ne_zero
    have hdim : pb.dim = 3 := by
      rw [show pb.dim = fQ.natDegree from rfl, fQ_natDegree]
    let b3 : Module.Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr hdim)
    have hb0 : b3 0 = 1 := by simp [b3, pb, PowerBasis.basis_eq_pow]
    have hb1 : b3 1 = θ := by simp [b3, pb, PowerBasis.basis_eq_pow, θ]
    have hb2 : b3 2 = θ ^ 2 := by simp [b3, pb, PowerBasis.basis_eq_pow, θ]
    let α : K := 3 * θ ^ 2 + 2 * θ + (B : K)
    rw [Algebra.norm_eq_matrix_det b3 α]
    let M : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j => match i, j with
        | 0, 0 => (B : ℚ)
        | 0, 1 => -3 * (C : ℚ)
        | 0, 2 => (C : ℚ)
        | 1, 0 => 2
        | 1, 1 => -2 * (B : ℚ)
        | 1, 2 => (B : ℚ) - 3 * (C : ℚ)
        | 2, 0 => 3
        | 2, 1 => -1
        | 2, 2 => 1 - 2 * (B : ℚ)
    have hmat : Algebra.leftMulMatrix b3 α = M := by
      ext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      have hcol : α * b3 j = ∑ k : Fin 3, M k j • b3 k := by
        fin_cases j
        · rw [Fin.sum_univ_three]
          change α * b3 0 = M 0 0 • b3 0 + M 1 0 • b3 1 + M 2 0 • b3 2
          rw [hb0, hb1, hb2]; dsimp only [M, Matrix.of_apply, α]
          simp only [Algebra.smul_def, map_intCast, map_ofNat]; ring
        · rw [Fin.sum_univ_three]
          change α * b3 1 = M 0 1 • b3 0 + M 1 1 • b3 1 + M 2 1 • b3 2
          rw [hb0, hb1, hb2]; dsimp only [M, Matrix.of_apply, α]
          simp only [Algebra.smul_def, map_neg, map_mul, map_sub, map_one, map_intCast, map_ofNat]
          linear_combination 3 * θ_pow_three
        · rw [Fin.sum_univ_three]
          change α * b3 2 = M 0 2 • b3 0 + M 1 2 • b3 1 + M 2 2 • b3 2
          rw [hb0, hb1, hb2]; dsimp only [M, Matrix.of_apply, α]
          simp only [Algebra.smul_def, map_neg, map_mul, map_sub, map_one, map_intCast, map_ofNat]
          linear_combination (3 * θ - 1) * θ_pow_three
      rw [hcol, map_sum]
      simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp
    rw [hmat, Matrix.det_fin_three, discF_formula]
    dsimp only [M, Matrix.of_apply]
    push_cast; ring
  exact_mod_cast hQ

lemma fderiv_θO_ne_zero : (Polynomial.aeval θO (Polynomial.derivative fZ) : K) ≠ 0 := by
  intro hz
  have h1 : Algebra.norm ℚ (Polynomial.aeval θO (Polynomial.derivative fZ) : K) = 0 := by
    rw [hz]; exact Algebra.norm_zero
  rw [← Algebra.coe_norm_int, norm_fderiv_θO] at h1
  have hneg : discF < 0 := discF_neg
  have : (-discF : ℤ) = 0 := by exact_mod_cast h1
  omega

-- Elliptic curve E' : v^2 = u^3 + u^2 + B*u + C and isomorphism elkiesKlagsbrun29.Point ≃+ E'.Point.
def E' : WeierstrassCurve.Affine ℚ where
  a₁ := 0
  a₂ := 1
  a₃ := 0
  a₄ := (B : ℚ)
  a₆ := (C : ℚ)

lemma E'_equation_iff (u v : ℚ) : E'.Equation u v ↔ v ^ 2 = fQ.eval u := by
  rw [WeierstrassCurve.Affine.equation_iff, fQ_eval]
  simp only [E']
  ring_nf

instance E'_isElliptic : E'.IsElliptic where
  isUnit := by
    have h : E'.Δ = (4096 : ℚ) * (ΔZ : ℚ) := by
      simp only [E', Δ, b₂, b₄, b₆, b₈, B, C, ΔZ, a4, a6]
      norm_num
    have hΔZ : ΔZ ≠ 0 := by
      intro hz
      have hneg := discF_neg
      rw [show discF = 256 * ΔZ from discF_formula, hz] at hneg
      norm_num at hneg
    rw [h, isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hΔZ)

lemma fQ_eval_ne_zero (u : ℚ) : fQ.eval u ≠ 0 := by
  intro hev
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev
  have hdeg : (Polynomial.X - Polynomial.C u).natDegree = 1 := Polynomial.natDegree_X_sub_C u
  rcases factIrredQ.out.isUnit_or_isUnit hq with hunit | hunit
  · have := Polynomial.natDegree_eq_zero_of_isUnit hunit; omega
  · have hqne : q ≠ 0 := fun hz => fQ_monic.ne_zero (by rw [hq, hz, mul_zero])
    have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u) hqne
    have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [← hq, fQ_natDegree, hdeg, hqdeg] at hmul
    omega

lemma v_ne_zero {u v : ℚ} (h : E'.Equation u v) : v ≠ 0 := by
  intro hv
  apply fQ_eval_ne_zero u
  rw [← (E'_equation_iff u v).mp h, hv]; norm_num

private lemma vc_eq_iff (x y : ℚ) :
    EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.Equation x y ↔
      E'.Equation (4 * x) (8 * y + 4 * x) := by
  rw [WeierstrassCurve.Affine.equation_iff, E'_equation_iff, fQ_eval]
  simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, B, C, a4, a6]
  push_cast
  constructor <;> intro h <;> linarith

private lemma vc_slope_eq_self {x1 y1 : ℚ}
    (hy : y1 ≠ EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.negY x1 y1) :
    E'.slope (4 * x1) (4 * x1) (8 * y1 + 4 * x1) (8 * y1 + 4 * x1) =
      2 * EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.slope x1 x1 y1 y1 + 1 := by
  have hy' : 8 * y1 + 4 * x1 ≠ E'.negY (4 * x1) (8 * y1 + 4 * x1) := by
    simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, E',
      WeierstrassCurve.Affine.negY] at hy ⊢; intro h; apply hy; linarith
  rw [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.slope,
      if_pos rfl, if_pos rfl, if_neg hy', if_neg hy]
  simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, E',
    WeierstrassCurve.Affine.negY, B, a4]
  have hden : 2 * y1 + x1 ≠ 0 := by
    simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29,
      WeierstrassCurve.Affine.negY] at hy; intro h; apply hy; linarith
  rw [show y1 - (-y1 - 1 * x1 - 0) = 2 * y1 + x1 by ring,
      show 8 * y1 + 4 * x1 - (-(8 * y1 + 4 * x1) - 0 * (4 * x1) - 0) = 8 * (2 * y1 + x1) by ring]
  push_cast
  field_simp [hden]
  ring

private lemma vc_slope_eq_ne {x1 y1 x2 y2 : ℚ} (hx : x1 ≠ x2) :
    E'.slope (4 * x1) (4 * x2) (8 * y1 + 4 * x1) (8 * y2 + 4 * x2) =
      2 * EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.slope x1 x2 y1 y2 + 1 := by
  have h4x : 4 * x1 ≠ 4 * x2 := fun h => hx (by linarith)
  have hdx : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  simp only [WeierstrassCurve.Affine.slope, if_neg hx, if_neg h4x]
  field_simp [hdx]
  ring

noncomputable def pointEquiv :
    EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.Point ≃+ E'.Point where
  toFun
    | 0 => 0
    | .some x y h => .some (4 * x) (8 * y + 4 * x)
        (E'.equation_iff_nonsingular.mp ((vc_eq_iff x y).mp h.1))
  invFun
    | 0 => 0
    | .some u v h => .some (u / 4) ((v - u) / 8)
        (EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.equation_iff_nonsingular.mp (by
          rw [vc_eq_iff]; convert h.1 using 1 <;> ring))
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h => congr 1 <;> ring
  right_inv P := by
    cases P with
    | zero => rfl
    | some u v h => congr 1 <;> ring
  map_add' P Q := by
    cases P with
    | zero =>
      rw [show (WeierstrassCurve.Affine.Point.zero :
          EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.Point) + Q = Q from zero_add Q]
      cases Q <;> simp
    | some x1 y1 h1 =>
      cases Q with
      | zero =>
        rw [show (WeierstrassCurve.Affine.Point.some x1 y1 h1 :
            EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.Point) +
            WeierstrassCurve.Affine.Point.zero =
            WeierstrassCurve.Affine.Point.some x1 y1 h1 from add_zero _]
        simp
      | some x2 y2 h2 =>
        by_cases hx : x1 = x2
        · subst hx
          by_cases hy : y1 = EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.negY x1 y2
          · have hy' : 8 * y1 + 4 * x1 = E'.negY (4 * x1) (8 * y2 + 4 * x1) := by
              simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, E',
                WeierstrassCurve.Affine.negY] at hy ⊢; linarith
            rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy,
                WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy']
          · have hy' : 8 * y1 + 4 * x1 ≠ E'.negY (4 * x1) (8 * y2 + 4 * x1) := by
              simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, E',
                WeierstrassCurve.Affine.negY] at hy ⊢; intro h; apply hy; linarith
            have hy12 : y1 = y2 := by
              have e1 := (WeierstrassCurve.Affine.equation_iff x1 y1).mp h1.1
              have e2 := (WeierstrassCurve.Affine.equation_iff x1 y2).mp h2.1
              have hne : y1 + y2 + x1 ≠ 0 := by
                simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29,
                  WeierstrassCurve.Affine.negY] at hy; intro h; apply hy; linarith
              simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29] at e1 e2
              have : (y1 - y2) * (y1 + y2 + x1) = 0 := by linarith
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne)
            subst hy12
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy,
                WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
            have hsl := vc_slope_eq_self hy
            simp only [WeierstrassCurve.Affine.Point.some.injEq]
            constructor
            · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hsl]
              simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, E']
              ring
            · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
                  WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY,
                  WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hsl]
              simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, E',
                WeierstrassCurve.Affine.negY]
              ring
        · have h4x : 4 * x1 ≠ 4 * x2 := fun h => hx (by linarith)
          rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx,
              WeierstrassCurve.Affine.Point.add_of_X_ne h4x]
          have hsl := vc_slope_eq_ne (y1 := y1) (y2 := y2) hx
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          constructor
          · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hsl]
            simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, E']
            ring
          · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
                WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hsl]
            simp only [EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29, E',
              WeierstrassCurve.Affine.negY]
            ring

-- The 2-descent homomorphism φ : E'.Point ->+ Additive (K^x / (K^x)^2).
noncomputable def SqK : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range
abbrev Q2 := Kˣ ⧸ SqK

lemma Q2_mul_self (q : Q2) : q * q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change QuotientGroup.mk (x * x) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨x, by change x ^ 2 = x * x; rw [sq]⟩

lemma Q2_inv_eq (q : Q2) : q⁻¹ = q :=
  inv_eq_of_mul_eq_one_right (Q2_mul_self q)

noncomputable def φFun : E'.Point → Q2
  | 0 => 1
  | .some u _ _ => QuotientGroup.mk (Units.mk0 ((u : K) - θ) (sub_θ_ne_zero u))

lemma φFun_neg (P : E'.Point) : φFun (-P) = φFun P := by
  cases P with
  | zero => rw [show -(WeierstrassCurve.Affine.Point.zero : E'.Point) = 0 from neg_zero]; rfl
  | some u v h => simp [WeierstrassCurve.Affine.Point.neg_some, φFun]

private lemma poly_eq_zero_of_eval_θ (g : ℚ[X]) (hdeg : g.natDegree < 3)
    (hev : Polynomial.aeval θ g = 0) : g = 0 := by
  have hmk : AdjoinRoot.mk fQ g = 0 := by rw [← AdjoinRoot.aeval_eq]; exact hev
  have hdvd : fQ ∣ g := AdjoinRoot.mk_eq_zero.mp hmk
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  rw [fQ_natDegree] at hle
  omega

private lemma φFun_mul_of_poly {u1 u2 u3 lam mu : ℚ}
    (hpoly : ∀ x : ℚ, fQ.eval x - (lam * x + mu) ^ 2 = (x - u1) * (x - u2) * (x - u3)) :
    QuotientGroup.mk (s := SqK) (Units.mk0 ((u1 : K) - θ) (sub_θ_ne_zero u1)) *
    QuotientGroup.mk (s := SqK) (Units.mk0 ((u2 : K) - θ) (sub_θ_ne_zero u2)) *
    QuotientGroup.mk (s := SqK) (Units.mk0 ((u3 : K) - θ) (sub_θ_ne_zero u3)) = 1 := by
  have hP : fQ - (Polynomial.C lam * X + Polynomial.C mu) ^ 2 =
      (X - Polynomial.C u1) * (X - Polynomial.C u2) * (X - Polynomial.C u3) := by
    apply Polynomial.funext; intro x
    simpa [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hpoly x
  have hev := congrArg (Polynomial.aeval θ) hP
  have hf0 : Polynomial.aeval θ fQ = 0 := aeval_θ_fQ
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, hf0, zero_sub] at hev
  have hprod : ((u1 : K) - θ) * ((u2 : K) - θ) * ((u3 : K) - θ) =
      ((lam : K) * θ + (mu : K)) ^ 2 := by
    have : ∀ a b c : K, (θ - a) * (θ - b) * (θ - c) = -((a - θ) * (b - θ) * (c - θ)) := by
      intro a b c; ring
    have hev' : -(((lam : K) * θ + (mu : K)) ^ 2) =
        (θ - (u1 : K)) * (θ - (u2 : K)) * (θ - (u3 : K)) := by
      simpa [show algebraMap ℚ K = (Rat.cast : ℚ → K) from rfl] using hev
    linear_combination hev' + this (u1 : K) (u2 : K) (u3 : K)
  have hne : (lam : K) * θ + (mu : K) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num)] at hprod
    exact mul_ne_zero (mul_ne_zero (sub_θ_ne_zero u1) (sub_θ_ne_zero u2)) (sub_θ_ne_zero u3) hprod
  change QuotientGroup.mk (s := SqK) _ = 1
  rw [QuotientGroup.eq_one_iff]
  refine ⟨Units.mk0 ((lam : K) * θ + (mu : K)) hne, ?_⟩
  apply Units.ext
  change ((lam : K) * θ + (mu : K)) ^ 2 = _
  simpa using hprod.symm

noncomputable def φ : @AddMonoidHom E'.Point (Additive Q2)
    AddGroup.toSubNegMonoid.toAddZeroClass.toAddZero
    AddGroup.toSubNegMonoid.toAddZeroClass.toAddZero where
  toFun P := Additive.ofMul (φFun P)
  map_zero' := rfl
  map_add' P Q := by
    change φFun (P + Q) = φFun P * φFun Q
    cases P with
    | zero =>
      rw [show (WeierstrassCurve.Affine.Point.zero : E'.Point) + Q = Q from zero_add Q]
      exact (one_mul (φFun Q)).symm
    | some u1 v1 h1 =>
      cases Q with
      | zero =>
        rw [show (WeierstrassCurve.Affine.Point.some u1 v1 h1 : E'.Point) +
            WeierstrassCurve.Affine.Point.zero =
            WeierstrassCurve.Affine.Point.some u1 v1 h1 from add_zero _]
        exact (mul_one (φFun (WeierstrassCurve.Affine.Point.some u1 v1 h1))).symm
      | some u2 v2 h2 =>
        by_cases hx : u1 = u2
        · subst hx
          by_cases hy : v1 = E'.negY u1 v2
          · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
            simp [φFun, Q2_mul_self]
          · have hv12 : v1 = v2 := by
              have e1 := (E'_equation_iff u1 v1).mp h1.1
              have e2 := (E'_equation_iff u1 v2).mp h2.1
              have hneg : v1 ≠ -v2 := by simpa [E', WeierstrassCurve.Affine.negY] using hy
              have hsq : v1 ^ 2 = v2 ^ 2 := e1.trans e2.symm
              exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right hneg
            subst hv12
            have hv1ne : v1 ≠ 0 := v_ne_zero h1.1
            have hy' : v1 ≠ E'.negY u1 v1 := by simpa [E', WeierstrassCurve.Affine.negY] using hy
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
            let lam : ℚ := (3 * u1 ^ 2 + 2 * u1 + (B : ℚ)) / (2 * v1)
            let mu : ℚ := v1 - lam * u1
            let u3 : ℚ := lam ^ 2 - 1 - 2 * u1
            have hpoly : ∀ x : ℚ, fQ.eval x - (lam * x + mu) ^ 2 = (x - u1) * (x - u1) * (x - u3) := by
              intro x
              have he1 : v1 ^ 2 = u1 ^ 3 + u1 ^ 2 + (B : ℚ) * u1 + (C : ℚ) := by
                simpa [fQ_eval] using (E'_equation_iff u1 v1).mp h1.1
              rw [fQ_eval]
              dsimp only [u3, mu, lam]
              field_simp [hv1ne]
              linear_combination -4 * v1 ^ 2 * he1
            have hu3eq : E'.addX u1 u1 (E'.slope u1 u1 v1 v1) = u3 := by
              rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
                  if_pos rfl, if_neg hy']
              simp only [E', WeierstrassCurve.Affine.negY, lam, u3]
              ring
            have hres := φFun_mul_of_poly hpoly
            have hgoal : φFun (WeierstrassCurve.Affine.Point.some (E'.addX u1 u1 (E'.slope u1 u1 v1 v1))
                (E'.addY u1 u1 v1 (E'.slope u1 u1 v1 v1))
                (WeierstrassCurve.Affine.nonsingular_add (h₁ := h1) (h₂ := h1)
                  (by rintro ⟨_, hy0⟩; exact hy' hy0))) =
                QuotientGroup.mk (s := SqK) (Units.mk0 ((u3 : K) - θ) (sub_θ_ne_zero u3)) := by
              change QuotientGroup.mk (s := SqK) (Units.mk0 ((E'.addX u1 u1 (E'.slope u1 u1 v1 v1) : K) - θ) _) = _
              congr 1; apply Units.ext
              change ((E'.addX u1 u1 (E'.slope u1 u1 v1 v1) : ℚ) : K) - θ = (u3 : K) - θ
              rw [hu3eq]
            rw [hgoal]
            simp only [φFun]
            have hinv : QuotientGroup.mk (s := SqK) (Units.mk0 ((u3 : K) - θ) (sub_θ_ne_zero u3)) =
                (QuotientGroup.mk (s := SqK) (Units.mk0 ((u1 : K) - θ) (sub_θ_ne_zero u1)) *
                 QuotientGroup.mk (s := SqK) (Units.mk0 ((u1 : K) - θ) (sub_θ_ne_zero u1)))⁻¹ :=
              eq_inv_of_mul_eq_one_right hres
            rw [hinv, Q2_inv_eq]
        · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
          let lam : ℚ := (v1 - v2) / (u1 - u2)
          let mu : ℚ := v1 - lam * u1
          let u3 : ℚ := lam ^ 2 - 1 - u1 - u2
          have hpoly : ∀ x : ℚ, fQ.eval x - (lam * x + mu) ^ 2 = (x - u1) * (x - u2) * (x - u3) := by
            have he1 : v1 ^ 2 = u1 ^ 3 + u1 ^ 2 + (B : ℚ) * u1 + (C : ℚ) := by
              simpa [fQ_eval] using (E'_equation_iff u1 v1).mp h1.1
            have he2 : v2 ^ 2 = u2 ^ 3 + u2 ^ 2 + (B : ℚ) * u2 + (C : ℚ) := by
              simpa [fQ_eval] using (E'_equation_iff u2 v2).mp h2.1
            let d1 : ℚ := (B : ℚ) - 2 * lam * mu - (u1 * u2 + u1 * u3 + u2 * u3)
            let d0 : ℚ := (C : ℚ) - mu ^ 2 + u1 * u2 * u3
            have hlin : ∀ x : ℚ, fQ.eval x - (lam * x + mu) ^ 2 - (x - u1) * (x - u2) * (x - u3) =
                d1 * x + d0 := by
              intro x; rw [fQ_eval]; dsimp only [d1, d0, u3]; ring
            have hdx : u1 - u2 ≠ 0 := sub_ne_zero.mpr hx
            have h01 : d1 * u1 + d0 = 0 := by
              have h := hlin u1
              rw [fQ_eval, show lam * u1 + mu = v1 by dsimp only [mu]; ring] at h
              linarith
            have h02 : d1 * u2 + d0 = 0 := by
              have h := hlin u2
              rw [fQ_eval, show lam * u2 + mu = v2 by dsimp only [mu, lam]; field_simp [hdx]; ring] at h
              linarith
            have hd1 : d1 = 0 := by
              have : d1 * (u1 - u2) = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_right hdx
            have hd0 : d0 = 0 := by rw [hd1, zero_mul, zero_add] at h01; exact h01
            intro x
            have := hlin x
            rw [hd1, hd0] at this
            linarith
          have hu3eq : E'.addX u1 u2 (E'.slope u1 u2 v1 v2) = u3 := by
            simp only [E', WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
              if_neg hx, lam, u3]
            ring
          have hres := φFun_mul_of_poly hpoly
          have hgoal : φFun (WeierstrassCurve.Affine.Point.some (E'.addX u1 u2 (E'.slope u1 u2 v1 v2))
              (E'.addY u1 u2 v1 (E'.slope u1 u2 v1 v2))
              (WeierstrassCurve.Affine.nonsingular_add (h₁ := h1) (h₂ := h2)
                (by rintro ⟨hx0, _⟩; exact hx hx0))) =
              QuotientGroup.mk (s := SqK) (Units.mk0 ((u3 : K) - θ) (sub_θ_ne_zero u3)) := by
            change QuotientGroup.mk (s := SqK) (Units.mk0 ((E'.addX u1 u2 (E'.slope u1 u2 v1 v2) : K) - θ) _) = _
            congr 1; apply Units.ext
            change ((E'.addX u1 u2 (E'.slope u1 u2 v1 v2) : ℚ) : K) - θ = (u3 : K) - θ
            rw [hu3eq]
          rw [hgoal]
          simp only [φFun]
          have hinv : QuotientGroup.mk (s := SqK) (Units.mk0 ((u3 : K) - θ) (sub_θ_ne_zero u3)) =
              (QuotientGroup.mk (s := SqK) (Units.mk0 ((u1 : K) - θ) (sub_θ_ne_zero u1)) *
               QuotientGroup.mk (s := SqK) (Units.mk0 ((u2 : K) - θ) (sub_θ_ne_zero u2)))⁻¹ :=
            eq_inv_of_mul_eq_one_right hres
          rw [hinv, Q2_inv_eq]

-- Exactness: ker φ = 2 E'.Point.
lemma mem_range_two_of_mem_ker_φ (P : E'.Point) (hker : φ P = 0) :
    P ∈ (nsmulAddMonoidHom 2 : E'.Point →+ E'.Point).range := by
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some u0 v0 hP =>
    have hq : QuotientGroup.mk (s := SqK) (Units.mk0 ((u0 : K) - θ) (sub_θ_ne_zero u0)) = 1 := hker
    rw [QuotientGroup.eq_one_iff] at hq
    obtain ⟨α, hα⟩ := hq
    have hα2 : (α : K) ^ 2 = (u0 : K) - θ := by
      have := congrArg Units.val hα
      change (α : K) ^ 2 = _ at this
      exact this
    let β : K := (α⁻¹ : Kˣ)
    have hβ2 : β ^ 2 * ((u0 : K) - θ) = 1 := by
      rw [← hα2, ← mul_pow]
      have : β * (α : K) = 1 := by simp [β]
      rw [this, one_pow]
    let pb := AdjoinRoot.powerBasis fQ_monic.ne_zero
    have hdim : pb.dim = 3 := by
      rw [show pb.dim = fQ.natDegree from rfl, fQ_natDegree]
    let b3 : Module.Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr hdim)
    let d0 : ℚ := b3.repr β 0
    let d1 : ℚ := b3.repr β 1
    let d2 : ℚ := b3.repr β 2
    have hβeq : β = (d0 : K) + (d1 : K) * θ + (d2 : K) * θ ^ 2 := by
      have hsum := b3.sum_repr β
      rw [Fin.sum_univ_three] at hsum
      have hb0 : b3 0 = 1 := by simp [b3, pb, PowerBasis.basis_eq_pow]
      have hb1 : b3 1 = θ := by simp [b3, pb, PowerBasis.basis_eq_pow, θ]
      have hb2 : b3 2 = θ ^ 2 := by simp [b3, pb, PowerBasis.basis_eq_pow, θ]
      rw [hb0, hb1, hb2] at hsum
      have hr : ∀ q : ℚ, q • (1 : K) = (q : K) := fun q => by
        rw [Algebra.smul_def, mul_one]; rfl
      have hr1 : ∀ (q : ℚ) (x : K), q • x = (q : K) * x := fun q x => by
        rw [Algebra.smul_def]; rfl
      rw [hr d0, hr1 d1 θ, hr1 d2 (θ ^ 2)] at hsum
      exact hsum.symm
    -- Find a line v = lam * u + mu tangent to E' at uQ meeting E' again at u0.
    have hline : ∃ lam mu uQ : ℚ,
        ∀ x : ℚ, fQ.eval x - (lam * x + mu) ^ 2 = (x - uQ) ^ 2 * (x - u0) := by
      by_cases hd2 : d2 = 0
      · have hd1 : d1 ≠ 0 := by
          intro hd1
          rw [hd1, hd2] at hβeq
          simp only [Rat.cast_zero, zero_mul, add_zero] at hβeq
          rw [hβeq] at hβ2
          have hd0 : d0 ≠ 0 := by
            intro hd0; rw [hd0] at hβ2; norm_num at hβ2
          have hd0K : (d0 : K) ≠ 0 := by exact_mod_cast hd0
          apply sub_θ_ne_zero (u0 - d0⁻¹ ^ 2)
          push_cast
          field_simp [hd0K]
          linear_combination hβ2
        refine ⟨0, d1⁻¹, -d0 / d1, ?_⟩
        have hpoly : fQ - (Polynomial.C (0 : ℚ) * X + Polynomial.C d1⁻¹) ^ 2 -
            (X - Polynomial.C (-d0 / d1)) ^ 2 * (X - Polynomial.C u0) = 0 := by
          apply poly_eq_zero_of_eval_θ
          · have heq : fQ - (Polynomial.C (0 : ℚ) * X + Polynomial.C d1⁻¹) ^ 2 -
                (X - Polynomial.C (-d0 / d1)) ^ 2 * (X - Polynomial.C u0) =
                Polynomial.C (1 - (-2 * (-d0 / d1) - u0)) * X ^ 2 +
                Polynomial.C ((B : ℚ) - ((-d0 / d1) ^ 2 + 2 * (-d0 / d1) * u0)) * X +
                Polynomial.C ((C : ℚ) - d1⁻¹ ^ 2 + (-d0 / d1) ^ 2 * u0) := by
              apply Polynomial.funext; intro x
              simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, fQ_eval]
              ring
            rw [heq]; compute_degree!
          · rw [hd2] at hβeq
            simp only [Rat.cast_zero, zero_mul, add_zero] at hβeq
            rw [hβeq] at hβ2
            simp only [map_sub, map_add, map_mul, map_pow, map_zero, zero_mul, zero_add,
              aeval_X, aeval_C, aeval_θ_fQ]
            simp only [show ∀ q : ℚ, algebraMap ℚ K q = (q : K) from fun _ => rfl]
            have hd1K : (d1 : K) ≠ 0 := by exact_mod_cast hd1
            push_cast at hβ2 ⊢
            field_simp [hd1K]
            linear_combination hβ2
        intro x
        have h := congrArg (Polynomial.eval x) hpoly
        simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero, fQ_eval] at h ⊢
        linarith
      · let lam : ℚ := d2
        let mu : ℚ := d2 - d1
        let t : ℚ := mu * d1 + lam * d0 - lam * d2 * (B : ℚ)
        have ht : t ≠ 0 := by
          intro ht0
          let c : ℚ := mu * d0 - lam * d2 * (C : ℚ)
          have hmul : ((lam : K) * θ + (mu : K)) * β = (c : K) := by
            rw [hβeq]
            dsimp only [c, lam, mu]
            have htK : (t : K) = 0 := by exact_mod_cast ht0
            dsimp only [t, lam, mu] at htK
            push_cast at htK ⊢
            linear_combination (d2 : K) ^ 2 * θ_pow_three + htK * θ
          have hc : c ≠ 0 := by
            intro hc0; rw [hc0] at hmul
            have hln : (lam : K) * θ + (mu : K) = 0 := by
              rw [Rat.cast_zero] at hmul
              rcases mul_eq_zero.mp hmul with hln | hβ0
              · exact hln
              · exact (Units.ne_zero α⁻¹ hβ0).elim
            have hlamK : (lam : K) ≠ 0 := by exact_mod_cast hd2
            apply sub_θ_ne_zero (-(mu / lam))
            push_cast; field_simp [hlamK]; linear_combination -hln
          have hsq : ((lam : K) * θ + (mu : K)) ^ 2 = (c : K) ^ 2 * ((u0 : K) - θ) := by
            have := congrArg (fun x => x ^ 2 * ((u0 : K) - θ)) hmul
            simpa [mul_pow, mul_assoc, hβ2] using this
          have hzero_poly : (Polynomial.C lam * X + Polynomial.C mu) ^ 2 -
              Polynomial.C (c ^ 2) * (Polynomial.C u0 - X) = 0 := by
            apply poly_eq_zero_of_eval_θ
            · compute_degree!
            · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
              exact sub_eq_zero.mpr hsq
          have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) hzero_poly
          have hcoeff2 : ((Polynomial.C lam * X + Polynomial.C mu) ^ 2 -
              Polynomial.C (c ^ 2) * (Polynomial.C u0 - X)).coeff 2 = lam ^ 2 := by
            have hlin : (Polynomial.C lam * X + Polynomial.C mu) ^ 2 -
                Polynomial.C (c ^ 2) * (Polynomial.C u0 - X) =
                Polynomial.C (lam ^ 2) * X ^ 2 +
                Polynomial.C (2 * lam * mu + c ^ 2) * X +
                Polynomial.C (mu ^ 2 - c ^ 2 * u0) := by
              apply Polynomial.funext; intro x
              simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring
            rw [hlin]
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C]
            norm_num
          rw [hcoeff2, Polynomial.coeff_zero] at h2
          exact hd2 (by dsimp only [lam] at h2; nlinarith)
        let lam' : ℚ := lam / t
        let mu' : ℚ := mu / t
        let uQ : ℚ := -(mu' * d0 - lam' * d2 * (C : ℚ))
        refine ⟨lam', mu', uQ, ?_⟩
        have hmul : ((lam' : K) * θ + (mu' : K)) * β = θ - (uQ : K) := by
          have htK : (t : K) ≠ 0 := by exact_mod_cast ht
          have hmul_t : ((lam : K) * θ + (mu : K)) * β = (t : K) * (θ - (uQ : K)) := by
            rw [hβeq]
            have huQ_t : (t : K) * (uQ : K) = -((mu : K) * (d0 : K) - (lam : K) * (d2 : K) * (C : K)) := by
              have hq : t * uQ = -(mu * d0 - lam * d2 * (C : ℚ)) := by
                dsimp only [uQ, lam', mu']; field_simp [ht]
              exact_mod_cast hq
            have ht_eq : (t : K) = (mu : K) * (d1 : K) + (lam : K) * (d0 : K) - (lam : K) * (d2 : K) * (B : K) := by
              exact_mod_cast (rfl : t = mu * d1 + lam * d0 - lam * d2 * (B : ℚ))
            have hmu_eq : (mu : K) = (d2 : K) - (d1 : K) := by
              exact_mod_cast (rfl : mu = d2 - d1)
            have hlam_eq : (lam : K) = (d2 : K) := rfl
            rw [hlam_eq, hmu_eq] at huQ_t ht_eq ⊢
            linear_combination huQ_t - ht_eq * θ + (d2 : K) ^ 2 * θ_pow_three
          have hlam'_eq : (lam' : K) = (lam : K) / (t : K) := by push_cast [lam']; rfl
          have hmu'_eq : (mu' : K) = (mu : K) / (t : K) := by push_cast [mu']; rfl
          apply mul_left_cancel₀ htK
          rw [hlam'_eq, hmu'_eq]
          calc (t : K) * (((lam : K) / (t : K) * θ + (mu : K) / (t : K)) * β)
              = ((lam : K) * θ + (mu : K)) * β := by field_simp [htK]
            _ = (t : K) * (θ - (uQ : K)) := hmul_t
        have hsq : ((lam' : K) * θ + (mu' : K)) ^ 2 = (θ - (uQ : K)) ^ 2 * ((u0 : K) - θ) := by
          have := congrArg (fun x => x ^ 2 * ((u0 : K) - θ)) hmul
          simpa [mul_pow, mul_assoc, hβ2] using this
        have hpoly : fQ - (Polynomial.C lam' * X + Polynomial.C mu') ^ 2 -
            (X - Polynomial.C uQ) ^ 2 * (X - Polynomial.C u0) = 0 := by
          apply poly_eq_zero_of_eval_θ
          · have heq : fQ - (Polynomial.C lam' * X + Polynomial.C mu') ^ 2 -
                (X - Polynomial.C uQ) ^ 2 * (X - Polynomial.C u0) =
                Polynomial.C (1 - lam' ^ 2 + 2 * uQ + u0) * X ^ 2 +
                Polynomial.C ((B : ℚ) - 2 * lam' * mu' - uQ ^ 2 - 2 * uQ * u0) * X +
                Polynomial.C ((C : ℚ) - mu' ^ 2 + uQ ^ 2 * u0) := by
              apply Polynomial.funext; intro x
              simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, fQ_eval]; ring
            rw [heq]; compute_degree!
          · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_θ_fQ]
            simp only [show ∀ q : ℚ, algebraMap ℚ K q = (q : K) from fun _ => rfl]
            linear_combination -hsq
        intro x
        have h := congrArg (Polynomial.eval x) hpoly
        simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero, fQ_eval] at h ⊢
        linarith
    obtain ⟨lam, mu, uQ, hpoly⟩ := hline
    let vQ : ℚ := lam * uQ + mu
    have hQeq : E'.Equation uQ vQ := by
      rw [E'_equation_iff]
      have := hpoly uQ
      dsimp only [vQ]
      linarith
    have hQns : E'.Nonsingular uQ vQ := E'.equation_iff_nonsingular.mp hQeq
    have hvQne : vQ ≠ 0 := v_ne_zero hQeq
    have hy' : vQ ≠ E'.negY uQ vQ := by
      simp only [E', WeierstrassCurve.Affine.negY]; intro h; exact hvQne (by linarith)
    have hslope : E'.slope uQ uQ vQ vQ = lam := by
      rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hy']
      simp only [E', WeierstrassCurve.Affine.negY]
      have hderiv : 3 * uQ ^ 2 + 2 * uQ + (B : ℚ) = 2 * lam * vQ := by
        have hP : fQ - (Polynomial.C lam * X + Polynomial.C mu) ^ 2 =
            (X - Polynomial.C uQ) ^ 2 * (X - Polynomial.C u0) := by
          apply Polynomial.funext; intro x
          simpa [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hpoly x
        have hD := congrArg (fun p : ℚ[X] => (Polynomial.derivative p).eval uQ) hP
        have hfd : (Polynomial.derivative fQ).eval uQ = 3 * uQ ^ 2 + 2 * uQ + (B : ℚ) := by
          rw [show fQ = fZ.map (algebraMap ℤ ℚ) from rfl, Polynomial.derivative_map,
              Polynomial.eval_map, Polynomial.eval₂_eq_eval_map]
          unfold fZ
          simp [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C,
            Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
        simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_X,
          derivative_C, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, hfd,
          eval_zero, eval_one] at hD
        norm_num at hD
        dsimp only [vQ]
        linarith
      field_simp [hvQne]
      linarith
    have hx2 : E'.addX uQ uQ lam = u0 := by
      have hcoeff : lam ^ 2 - 1 = 2 * uQ + u0 := by
        have hP : fQ - (Polynomial.C lam * X + Polynomial.C mu) ^ 2 =
            (X - Polynomial.C uQ) ^ 2 * (X - Polynomial.C u0) := by
          apply Polynomial.funext; intro x
          simpa [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hpoly x
        have hP2 : fQ - (Polynomial.C lam * X + Polynomial.C mu) ^ 2 -
            (X - Polynomial.C uQ) ^ 2 * (X - Polynomial.C u0) = 0 := sub_eq_zero.mpr hP
        have hlin : fQ - (Polynomial.C lam * X + Polynomial.C mu) ^ 2 -
            (X - Polynomial.C uQ) ^ 2 * (X - Polynomial.C u0) =
            Polynomial.C (1 - lam ^ 2 + 2 * uQ + u0) * X ^ 2 +
            Polynomial.C ((B : ℚ) - 2 * lam * mu - uQ ^ 2 - 2 * uQ * u0) * X +
            Polynomial.C ((C : ℚ) - mu ^ 2 + uQ ^ 2 * u0) := by
          apply Polynomial.funext; intro x
          simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, fQ_eval]; ring
        rw [hlin] at hP2
        have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) hP2
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2
        norm_num at h2
        linarith
      simp only [E', WeierstrassCurve.Affine.addX]
      linarith
    let Q : E'.Point := .some uQ vQ hQns
    let w : ℚ := E'.addY uQ uQ vQ lam
    have hw_eq : E'.Equation u0 w := by
      have hns := (WeierstrassCurve.Affine.nonsingular_add (h₁ := hQns) (h₂ := hQns)
        (by rintro ⟨_, hy⟩; exact hy' hy))
      have : E'.Equation (E'.addX uQ uQ (E'.slope uQ uQ vQ vQ))
          (E'.addY uQ uQ vQ (E'.slope uQ uQ vQ vQ)) := hns.1
      rwa [hslope, hx2] at this
    have h2Q : 2 • Q = .some u0 w (E'.equation_iff_nonsingular.mp hw_eq) := by
      rw [two_nsmul]
      change WeierstrassCurve.Affine.Point.some uQ vQ hQns +
        WeierstrassCurve.Affine.Point.some uQ vQ hQns = _
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨by rw [hslope]; exact hx2, by rw [hslope]⟩
    have hw2 : w ^ 2 = v0 ^ 2 := by
      rw [(E'_equation_iff u0 w).mp hw_eq, (E'_equation_iff u0 v0).mp hP.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw2 with hw | hw
    · refine ⟨Q, ?_⟩
      change 2 • Q = _
      rw [h2Q]; congr 1
    · refine ⟨-Q, ?_⟩
      change (2 : ℕ) • (-Q) = _
      rw [show (2 : ℕ) • (-Q) = -(2 • Q) by
            rw [two_nsmul, two_nsmul, ← neg_add], h2Q,
          WeierstrassCurve.Affine.Point.neg_some]
      simp [E', WeierstrassCurve.Affine.negY, hw]

noncomputable def vExp (v : IsDedekindDomain.HeightOneSpectrum OK) (x : K) : ℤ :=
  if h : x = 0 then 0
  else -(WithZero.log (v.valuation K x) : ℤ)

private lemma val_ne_zero_of_ne_zero (v : IsDedekindDomain.HeightOneSpectrum OK) {x : K}
    (hx : x ≠ 0) : v.valuation K x ≠ 0 :=
  ((v.valuation K).ne_zero_iff).mpr hx

private lemma log_lt_log_of_lt {x y : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x < y) : (WithZero.log x : ℤ) < (WithZero.log y : ℤ) :=
  WithZero.exp_lt_exp.mp (by rwa [WithZero.exp_log hx, WithZero.exp_log hy])

private lemma log_le_log_of_le {x y : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ≤ y) : (WithZero.log x : ℤ) ≤ (WithZero.log y : ℤ) :=
  WithZero.exp_le_exp.mp (by rwa [WithZero.exp_log hx, WithZero.exp_log hy])

lemma vExp_mul (v : IsDedekindDomain.HeightOneSpectrum OK) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vExp v (x * y) = vExp v x + vExp v y := by
  simp only [vExp, hx, hy, mul_ne_zero hx hy, ↓reduceDIte, map_mul]
  rw [WithZero.log_mul (val_ne_zero_of_ne_zero v hx) (val_ne_zero_of_ne_zero v hy)]
  ring

lemma vExp_pow (v : IsDedekindDomain.HeightOneSpectrum OK) {x : K} (hx : x ≠ 0) (n : ℕ) :
    vExp v (x ^ n) = (n : ℤ) * vExp v x := by
  induction n with
  | zero => simp [vExp]
  | succ n ih => rw [pow_succ, vExp_mul v (pow_ne_zero n hx) hx, ih]; push_cast; ring

lemma vExp_one (v : IsDedekindDomain.HeightOneSpectrum OK) : vExp v 1 = 0 := by
  simp [vExp]

lemma vExp_neg (v : IsDedekindDomain.HeightOneSpectrum OK) (x : K) : vExp v (-x) = vExp v x := by
  by_cases hx : x = 0
  · simp [hx, vExp]
  · simp [vExp, hx, map_neg_eq_map]

lemma vExp_int_mem_iff_pos (v : IsDedekindDomain.HeightOneSpectrum OK) {a : OK} (ha : a ≠ 0) :
    0 < vExp v (a : K) ↔ a ∈ v.asIdeal := by
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha
  simp only [vExp, haK, ↓reduceDIte]
  rw [show (0 : ℤ) < -(WithZero.log (v.valuation K (a : K)) : ℤ) ↔
      (WithZero.log (v.valuation K (a : K)) : ℤ) < 0 by omega]
  rw [← v.intValuation_lt_one_iff_mem a]
  rw [show v.valuation K (a : K) = v.intValuation a from v.valuation_of_algebraMap (K := K) a]
  have hne : v.intValuation a ≠ 0 := by
    rw [← v.valuation_of_algebraMap (K := K) a]; exact val_ne_zero_of_ne_zero v haK
  constructor
  · intro h
    have := WithZero.exp_lt_exp.mpr h
    simpa [WithZero.exp_log hne] using this
  · intro h
    have := log_lt_log_of_lt hne one_ne_zero h
    simpa using this

lemma vExp_nonneg_of_OK (v : IsDedekindDomain.HeightOneSpectrum OK) {a : OK} (ha : a ≠ 0) :
    0 ≤ vExp v (a : K) := by
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha
  simp only [vExp, haK, ↓reduceDIte]
  rw [show (0 : ℤ) ≤ -(WithZero.log (v.valuation K (a : K)) : ℤ) ↔
      (WithZero.log (v.valuation K (a : K)) : ℤ) ≤ 0 by omega]
  have hle : v.valuation K (a : K) ≤ 1 := by
    rw [v.valuation_of_algebraMap (K := K) a]
    exact v.intValuation_le_one a
  have := log_le_log_of_le (val_ne_zero_of_ne_zero v haK) one_ne_zero hle
  simpa using this

lemma vExp_add_eq_left (v : IsDedekindDomain.HeightOneSpectrum OK) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : vExp v x < vExp v y) :
    vExp v (x + y) = vExp v x := by
  have hlt' : v.valuation K y < v.valuation K x := by
    simp only [vExp, hx, hy, ↓reduceDIte] at hlt
    have hnx := val_ne_zero_of_ne_zero v hx
    have hny := val_ne_zero_of_ne_zero v hy
    have hlog : (WithZero.log (v.valuation K y) : ℤ) < (WithZero.log (v.valuation K x) : ℤ) := by omega
    have hexp := WithZero.exp_lt_exp.mpr hlog
    simpa [WithZero.exp_log hnx, WithZero.exp_log hny] using hexp
  have hval : v.valuation K (x + y) = v.valuation K x :=
    ((v.valuation K).map_add_of_distinct_val hlt'.ne').trans (max_eq_left hlt'.le)
  have hxy : x + y ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hval
    exact val_ne_zero_of_ne_zero v hx hval.symm
  simp only [vExp, hxy, hx, ↓reduceDIte, hval]

lemma vExp_add_ge_min (v : IsDedekindDomain.HeightOneSpectrum OK) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (vExp v x) (vExp v y) ≤ vExp v (x + y) := by
  have hle : v.valuation K (x + y) ≤ max (v.valuation K x) (v.valuation K y) :=
    (v.valuation K).map_add x y
  simp only [vExp, hx, hy, hxy, ↓reduceDIte]
  rcases le_total (v.valuation K x) (v.valuation K y) with h | h
  · rw [max_eq_right h] at hle
    have := log_le_log_of_le (val_ne_zero_of_ne_zero v hxy) (val_ne_zero_of_ne_zero v hy) hle
    have h2 := log_le_log_of_le (val_ne_zero_of_ne_zero v hx) (val_ne_zero_of_ne_zero v hy) h
    omega
  · rw [max_eq_left h] at hle
    have := log_le_log_of_le (val_ne_zero_of_ne_zero v hxy) (val_ne_zero_of_ne_zero v hx) hle
    have h2 := log_le_log_of_le (val_ne_zero_of_ne_zero v hy) (val_ne_zero_of_ne_zero v hx) h
    omega

-- Helper: every prime ideal v of OK lies over a unique rational prime p.
lemma exists_prime_under (v : IsDedekindDomain.HeightOneSpectrum OK) :
    ∃ p : ℕ, p.Prime ∧ (p : OK) ∈ v.asIdeal := by
  have hbot : v.asIdeal.under ℤ ≠ ⊥ := by
    intro hb
    exact v.ne_bot (Ideal.eq_bot_of_comap_eq_bot hb)
  have hpr : (v.asIdeal.under ℤ).IsPrime := inferInstance
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
  have hgne : g ≠ 0 := by
    intro hz; rw [hz, Ideal.submodule_span_eq, Ideal.span_singleton_zero] at hg; exact hbot hg
  have hsp : (Ideal.span {g}).IsPrime := by
    rw [← Ideal.submodule_span_eq, ← hg]; exact hpr
  have hgp : Prime g := (Ideal.span_singleton_prime hgne).mp hsp
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hgp, ?_⟩
  have hmem : (g.natAbs : ℤ) ∈ v.asIdeal.under ℤ := by
    rw [hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact Int.dvd_natAbs.mpr dvd_rfl
  exact hmem

-- Helper: vExp v (n : K) = 0 when p ∤ n.
lemma vExp_nat_eq_zero_of_not_dvd (v : IsDedekindDomain.HeightOneSpectrum OK) {p n : ℕ}
    (hp : p.Prime) (hpv : (p : OK) ∈ v.asIdeal) (hnd : ¬ p ∣ n) :
    vExp v (n : K) = 0 := by
  have hn0 : n ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero p)
  have hnn : 0 ≤ vExp v (n : K) := vExp_nonneg_of_OK v (a := (n : OK)) (by exact_mod_cast hn0)
  have hnp : ¬ 0 < vExp v (n : K) := by
    intro hpos
    have hmem : (n : OK) ∈ v.asIdeal :=
      (vExp_int_mem_iff_pos v (a := (n : OK)) (by exact_mod_cast hn0)).mp hpos
    have hcop : IsCoprime (n : ℤ) (p : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact (hp.coprime_iff_not_dvd.mpr hnd).symm
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (1 : OK) ∈ v.asIdeal := by
      have : (1 : OK) = (a : OK) * (n : OK) + (b : OK) * (p : OK) := by exact_mod_cast hab.symm
      rw [this]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hmem) (v.asIdeal.mul_mem_left _ hpv)
    exact v.asIdeal.ne_top_iff_one.mp v.isPrime.ne_top h1
  omega

lemma vExp_p_bounds (v : IsDedekindDomain.HeightOneSpectrum OK) {p : ℕ} (hp : p.Prime)
    (hpv : (p : OK) ∈ v.asIdeal) :
    1 ≤ vExp v (p : K) ∧ vExp v (p : K) ≤ 3 := by
  have hp0 : (p : OK) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hge : 1 ≤ vExp v (p : K) := by
    have hpos := (vExp_int_mem_iff_pos v hp0).mpr hpv
    change 0 < vExp v (p : K) at hpos
    omega
  refine ⟨hge, ?_⟩
  set e : ℕ := (vExp v (p : K)).toNat
  have he_eq : (e : ℤ) = vExp v (p : K) := Int.toNat_of_nonneg (by omega)
  have hdvd : v.asIdeal ^ e ∣ Ideal.span {(p : OK)} := by
    have h1 : v.valuation K (p : K) = v.intValuation (p : OK) := v.valuation_of_algebraMap (p : OK)
    have h2 : v.intValuation (p : OK) = v.intValuationDef (p : OK) := v.intValuation_apply
    have h3 : v.intValuationDef (p : OK) =
        WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p : OK)})).factors : ℤ)) := by
      simp [IsDedekindDomain.HeightOneSpectrum.intValuationDef, hp0]
    have hcnt : e ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p : OK)})).factors := by
      have hlog : WithZero.log (v.valuation K (p : K)) =
          -((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(p : OK)})).factors : ℤ) := by
        rw [h1, h2, h3, WithZero.log_exp]
      dsimp only [e, vExp]
      rw [dif_neg (by exact_mod_cast hp.ne_zero), hlog]
      omega
    have hsp_ne : Ideal.span {(p : OK)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp0
    have hle_cnt : e ≤ Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : OK)})) := by
      rwa [← Ideal.count_associates_factors_eq hsp_ne v.isPrime v.ne_bot]
    have hle_rep : Multiset.replicate e v.asIdeal ≤
        UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : OK)}) := by
      rw [Multiset.le_iff_count]
      intro Q
      rw [Multiset.count_replicate]
      split_ifs with hQ
      · rw [← hQ]; exact hle_cnt
      · exact Nat.zero_le _
    rw [← Ideal.prod_normalizedFactors_eq_self hsp_ne]
    simpa [Multiset.prod_replicate] using Multiset.prod_dvd_prod_of_le hle_rep
  have hnorm_dvd : (Ideal.absNorm v.asIdeal) ^ e ∣ p ^ 3 := by
    have := map_dvd Ideal.absNorm hdvd
    rw [map_pow, Ideal.absNorm_span_singleton] at this
    have hnp : Algebra.norm ℤ (p : OK) = (p : ℤ) ^ 3 := by
      rw [show (p : OK) = algebraMap ℤ OK (p : ℤ) by simp, Algebra.norm_algebraMap]
      rw [NumberField.RingOfIntegers.rank, finrank_K]
    rw [hnp] at this
    simpa [Int.natAbs_pow] using this
  have hp_abs : p ∣ Ideal.absNorm v.asIdeal := by
    have h1 : v.asIdeal ∣ Ideal.span {(p : OK)} := Ideal.dvd_iff_le.mpr (by
      rw [Ideal.span_singleton_le_iff_mem]; exact hpv)
    have h2 : Ideal.absNorm v.asIdeal ∣ p ^ 3 := by
      have := map_dvd Ideal.absNorm h1
      rw [Ideal.absNorm_span_singleton] at this
      have hnp : Algebra.norm ℤ (p : OK) = (p : ℤ) ^ 3 := by
        rw [show (p : OK) = algebraMap ℤ OK (p : ℤ) by simp, Algebra.norm_algebraMap]
        rw [NumberField.RingOfIntegers.rank, finrank_K]
      rw [hnp] at this
      simpa [Int.natAbs_pow] using this
    have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      intro h1'; exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1')
    obtain ⟨q, hqpr, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hqp : q = p := (hp.eq_one_or_self_of_dvd q (hqpr.dvd_of_dvd_pow (hqd.trans h2))).resolve_left hqpr.ne_one
    rwa [← hqp]
  have hp_e : p ^ e ∣ p ^ 3 := (pow_dvd_pow_of_dvd hp_abs e).trans hnorm_dvd
  have he_le : e ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hp_e
  omega

lemma vExp_int_eq (v : IsDedekindDomain.HeightOneSpectrum OK) {p : ℕ} (hp : p.Prime)
    (hpv : (p : OK) ∈ v.asIdeal) {a : ℤ} (ha : a ≠ 0) :
    vExp v (a : K) = vExp v (p : K) * (padicValInt p a : ℤ) := by
  have hnat : vExp v (a.natAbs : K) = vExp v (p : K) * (padicValNat p a.natAbs : ℤ) := by
    have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
    letI : Fact p.Prime := ⟨hp⟩
    have hfac_eq : padicValNat p a.natAbs = a.natAbs.factorization p := by
      rw [Nat.factorization_def _ hp]
    have hcompl_nd : ¬ p ∣ (a.natAbs / p ^ padicValNat p a.natAbs) := by
      rw [hfac_eq]; exact Nat.not_dvd_ordCompl hp ha0
    have hself : a.natAbs = p ^ padicValNat p a.natAbs * (a.natAbs / p ^ padicValNat p a.natAbs) :=
      (Nat.mul_div_cancel' (pow_padicValNat_dvd)).symm
    have hm0 : a.natAbs / p ^ padicValNat p a.natAbs ≠ 0 :=
      fun h => hcompl_nd (by rw [h]; exact dvd_zero p)
    rw [show (a.natAbs : K) = (p : K) ^ padicValNat p a.natAbs *
          ((a.natAbs / p ^ padicValNat p a.natAbs : ℕ) : K) by exact_mod_cast hself]
    rw [vExp_mul v (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) (by exact_mod_cast hm0),
        vExp_pow v (by exact_mod_cast hp.ne_zero),
        vExp_nat_eq_zero_of_not_dvd v hp hpv hcompl_nd, add_zero, mul_comm]
  rw [padicValInt]
  rcases Int.natAbs_eq a with h | h
  · have ha' : (a : K) = (a.natAbs : K) := by
      have := congrArg (Int.cast : ℤ → K) h; simpa using this
    rw [ha', hnat]
  · have ha' : (a : K) = -(a.natAbs : K) := by
      have := congrArg (Int.cast : ℤ → K) h; simpa using this
    rw [ha', vExp_neg, hnat]

lemma vExp_rat_eq (v : IsDedekindDomain.HeightOneSpectrum OK) {p : ℕ} (hp : p.Prime)
    (hpv : (p : OK) ∈ v.asIdeal) {q : ℚ} (hq : q ≠ 0) :
    vExp v (q : K) = vExp v (p : K) * padicValRat p q := by
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hden : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
  have hmul : (q : K) * (q.den : K) = (q.num : K) := by
    have : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    exact_mod_cast this
  have h1 := congrArg (vExp v) hmul
  rw [vExp_mul v (by exact_mod_cast hq) (by exact_mod_cast q.den_nz),
      vExp_int_eq v hp hpv hnum,
      show (q.den : K) = ((q.den : ℤ) : K) by push_cast; rfl,
      vExp_int_eq v hp hpv hden] at h1
  have hpr : padicValRat p q = (padicValInt p q.num : ℤ) - (padicValInt p (q.den : ℤ) : ℤ) := by
    rw [padicValRat_def]
    simp [padicValInt]
  rw [hpr]
  linarith

lemma sum_inertia_vExp_eq (p : ℕ) (hp : p.Prime) {x : K} (hx : x ≠ 0) :
    True := trivial

-- Helper: outside the double root u0 mod p, f'(theta) is a v-unit so v_P(u - theta) is even.
lemma even_vExp_of_fderiv_unit (v : IsDedekindDomain.HeightOneSpectrum OK) {p : ℕ} (hp : p.Prime)
    (hpv : (p : OK) ∈ v.asIdeal) {u w : ℚ} (heq : w ^ 2 = fQ.eval u)
    (hu0 : 0 ≤ padicValRat p u)
    (hfp0 : vExp v (Polynomial.aeval θO (Polynomial.derivative fZ) : K) = 0) :
    Even (vExp v ((u : K) - θ)) := by
  have hwnz : w ≠ 0 := fun h => by
    have : E'.Equation u w := (E'_equation_iff u w).mpr heq
    exact v_ne_zero this h
  by_cases hpos : 0 < vExp v ((u : K) - θ)
  · have hg : ((u : K) - θ) * (((u : K) - θ) ^ 2 + (3 * θ + 1) * ((u : K) - θ) +
        ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K)) = (w : K) ^ 2 := by
      have hfθ : θ ^ 3 + θ ^ 2 + (B : K) * θ + (C : K) = 0 := θ_pow_three
      have hfu : (w : K) ^ 2 = (u : K) ^ 3 + (u : K) ^ 2 + (B : K) * (u : K) + (C : K) := by
        have := congrArg (Rat.cast : ℚ → K) heq
        simpa [fQ_eval] using this
      have hdf : ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) = 3 * θ ^ 2 + 2 * θ + (B : K) := by
        change (algebraMap OK K) (Polynomial.aeval θO (Polynomial.derivative fZ)) = _
        rw [← Polynomial.aeval_algebraMap_apply K θO (Polynomial.derivative fZ)]
        unfold fZ
        simp [derivative_add, derivative_mul, derivative_pow, derivative_X, map_ofNat, θO]
        rfl
      rw [hfu, hdf]
      linear_combination -hfθ
    have hfpne : ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) ≠ 0 := fderiv_θO_ne_zero
    have hterm1 : 0 < vExp v (((u : K) - θ) ^ 2) := by
      rw [vExp_pow v (sub_θ_ne_zero u)]; omega
    have h31_ne : (3 * θO + 1 : OK) ≠ 0 := by
      intro h0
      have hv : (3 : K) * θ + 1 = 0 := by exact_mod_cast congrArg Subtype.val h0
      apply sub_θ_ne_zero (-1 / 3 : ℚ)
      push_cast; linear_combination -(1 / 3 : K) * hv
    have h31_neK : (3 * θ + 1 : K) ≠ 0 := by
      intro h0; apply h31_ne; apply Subtype.ext; push_cast; exact h0
    have h31 : 0 ≤ vExp v (3 * θ + 1) := vExp_nonneg_of_OK v h31_ne
    have hterm2 : 0 < vExp v ((3 * θ + 1) * ((u : K) - θ)) := by
      rw [vExp_mul v h31_neK (sub_θ_ne_zero u)]; omega
    have hsum_pos : 0 < vExp v (((u : K) - θ) ^ 2 + (3 * θ + 1) * ((u : K) - θ)) := by
      by_cases hsum_ne : ((u : K) - θ) ^ 2 + (3 * θ + 1) * ((u : K) - θ) = 0
      · exfalso
        have hfac : ((u : K) - θ) * (((u : K) - θ) + (3 * θ + 1)) = 0 := by
          linear_combination hsum_ne
        have hzero := (mul_eq_zero.mp hfac).resolve_left (sub_θ_ne_zero u)
        apply sub_θ_ne_zero (-(u + 1) / 2 : ℚ)
        push_cast; linear_combination -(1 / 2 : K) * hzero
      · calc 0 < min (vExp v (((u : K) - θ) ^ 2)) (vExp v ((3 * θ + 1) * ((u : K) - θ))) :=
            lt_min hterm1 hterm2
          _ ≤ _ := vExp_add_ge_min v (pow_ne_zero 2 (sub_θ_ne_zero u))
              (mul_ne_zero h31_neK (sub_θ_ne_zero u)) hsum_ne
    have hsum_ne : ((u : K) - θ) ^ 2 + (3 * θ + 1) * ((u : K) - θ) ≠ 0 := by
      intro h0; simp [h0, vExp] at hsum_pos
    have hg0 : vExp v (((u : K) - θ) ^ 2 + (3 * θ + 1) * ((u : K) - θ) +
        ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K)) = 0 := by
      rw [show (((u : K) - θ) ^ 2 + (3 * θ + 1) * ((u : K) - θ)) +
            ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) =
          ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) +
            (((u : K) - θ) ^ 2 + (3 * θ + 1) * ((u : K) - θ)) by ring]
      rw [vExp_add_eq_left v hfpne hsum_ne (by omega), hfp0]
    have hprod := congrArg (vExp v) hg
    rw [vExp_mul v (sub_θ_ne_zero u) (by intro hz; rw [hz, mul_zero] at hg; exact pow_ne_zero 2 (by exact_mod_cast hwnz) hg.symm),
        hg0, add_zero, vExp_pow v (by exact_mod_cast hwnz)] at hprod
    exact ⟨vExp v (w : K), by omega⟩
  · have hnonneg : 0 ≤ vExp v ((u : K) - θ) := by
      have hu_nn : 0 ≤ vExp v (u : K) := by
        by_cases h0 : u = 0
        · simp [h0, vExp]
        · rw [vExp_rat_eq v hp hpv h0]
          exact mul_nonneg (by linarith [(vExp_p_bounds v hp hpv).1]) hu0
      have hθ_nn : 0 ≤ vExp v θ := vExp_nonneg_of_OK v (a := θO) (by
        intro h0; exact (sub_θ_ne_zero 0) (by
          have hv : θ = 0 := by change (θO : K) = 0; rw [h0]; rfl
          simpa using hv))
      by_cases h0 : (u : K) = 0
      · simpa [h0, vExp_neg] using hθ_nn
      · calc (0 : ℤ) ≤ min (vExp v (u : K)) (vExp v (-θ)) := le_min hu_nn (by simpa [vExp_neg] using hθ_nn)
          _ ≤ vExp v ((u : K) + (-θ)) := vExp_add_ge_min v h0 (by
              intro hz; exact sub_θ_ne_zero 0 (by simpa using hz)) (sub_θ_ne_zero u)
    have hzero : vExp v ((u : K) - θ) = 0 := by omega
    rw [hzero]; exact Even.zero

lemma not_dvd_den_of_padicValRat_nonneg {p : ℕ} (hp : p.Prime) {u : ℚ}
    (hu : 0 ≤ padicValRat p u) : ¬ p ∣ u.den := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hpd
  have hune : u ≠ 0 := by
    intro h0; rw [h0, Rat.den_zero] at hpd; exact hp.not_dvd_one hpd
  have hnum_nd : ¬ p ∣ u.num.natAbs := fun hpn =>
    hp.not_dvd_one (u.reduced ▸ Nat.dvd_gcd hpn hpd)
  have h1 : padicValInt p u.num = 0 := by
    rw [padicValInt, padicValNat.eq_zero_of_not_dvd hnum_nd]
  have h2 : 1 ≤ padicValNat p u.den := one_le_padicValNat_of_dvd u.den_nz hpd
  have h3 : padicValRat p u = (padicValInt p u.num : ℤ) - (padicValNat p u.den : ℤ) :=
    padicValRat_def p u
  omega

lemma vExp_sub_nonneg_of_padicValRat_nonneg (v : IsDedekindDomain.HeightOneSpectrum OK) {p : ℕ}
    (hp : p.Prime) (hpv : (p : OK) ∈ v.asIdeal) {u : ℚ} (hu : 0 ≤ padicValRat p u)
    {x : OK} (hx : (x : K) ≠ (u : K)) : 0 ≤ vExp v ((u : K) - (x : K)) := by
  have hnd : ¬ p ∣ u.den := not_dvd_den_of_padicValRat_nonneg hp hu
  have hb0 : vExp v (u.den : K) = 0 := vExp_nat_eq_zero_of_not_dvd v hp hpv hnd
  have hmulQ : (u : K) * (u.den : K) = (u.num : K) := by
    have := Rat.mul_den_eq_num u; exact_mod_cast this
  have hsub : ((u.num : OK) - (u.den : OK) * x) ≠ 0 := by
    intro h0; apply hx
    have hK : (u.num : K) - (u.den : K) * (x : K) = 0 := by
      have := congrArg (algebraMap OK K) h0
      simpa [map_sub, map_mul] using this
    have hdne : (u.den : K) ≠ 0 := by exact_mod_cast u.den_nz
    exact mul_right_cancel₀ hdne (by linear_combination -hK - hmulQ)
  have hmul : (u.den : K) * ((u : K) - (x : K)) = (((u.num : OK) - (u.den : OK) * x : OK) : K) := by
    change (u.den : K) * ((u : K) - (x : K)) = (u.num : K) - (u.den : K) * (x : K)
    linear_combination hmulQ
  have hnn := vExp_nonneg_of_OK v hsub
  rw [← hmul, vExp_mul v (by exact_mod_cast u.den_nz) (sub_ne_zero.mpr hx.symm), hb0, zero_add] at hnn
  exact hnn

-- Helper: if u ≠ u0 and u ≢ u0 (mod v), then f'(θ) is a v-unit.
lemma fderiv_unit_outside_u0 (v : IsDedekindDomain.HeightOneSpectrum OK) {p : ℕ} (hp : p.Prime)
    (hpv : (p : OK) ∈ v.asIdeal) {u0 : ℤ}
    (hf0 : (p : ℤ) ∣ fZ.eval u0) (hfp0 : (p : ℤ) ∣ (Polynomial.derivative fZ).eval u0)
    (h3 : ¬ (p : ℤ) ∣ (3 * u0 + 1))
    {u : ℚ} (hu_nn : 0 ≤ padicValRat p u) (hu_ne : u ≠ (u0 : ℚ))
    (hpos : 0 < vExp v ((u : K) - θ))
    (hout : vExp v ((u : K) - (u0 : K)) = 0) :
    vExp v ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) = 0 := by
  by_contra hne
  have hfp_OK_ne : Polynomial.aeval θO (Polynomial.derivative fZ) ≠ 0 := fun h0 =>
    fderiv_θO_ne_zero (by rw [h0]; rfl)
  have hnn : 0 ≤ vExp v ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) :=
    vExp_nonneg_of_OK v hfp_OK_ne
  have hfp_mem : Polynomial.aeval θO (Polynomial.derivative fZ) ∈ v.asIdeal :=
    (vExp_int_mem_iff_pos v hfp_OK_ne).mp (by omega)
  have hnd : ¬ p ∣ u.den := not_dvd_den_of_padicValRat_nonneg hp hu_nn
  have hb0 : vExp v (u.den : K) = 0 := vExp_nat_eq_zero_of_not_dvd v hp hpv hnd
  let a : ℤ := u.num
  let b : ℤ := u.den
  have hb0' : vExp v (b : K) = 0 := by dsimp only [b]; simpa using hb0
  have hbmul : (u : K) * (b : K) = (a : K) := by
    have := Rat.mul_den_eq_num u; exact_mod_cast this
  have hbnz : (b : K) ≠ 0 := by dsimp only [b]; exact_mod_cast u.den_nz
  have hdiff_mem : ((a : OK) - (b : OK) * θO) ∈ v.asIdeal := by
    have hne' : (a : OK) - (b : OK) * θO ≠ 0 := by
      intro h0
      have hK : (a : K) - (b : K) * θ = 0 := by
        have h' : (a : K) - (b : K) * (algebraMap OK K) θO = 0 := by
          simpa [map_sub, map_mul] using congrArg (algebraMap OK K) h0
        change (a : K) - (b : K) * θ = 0 at h'; exact h'
      have : (b : K) * ((u : K) - θ) = 0 := by linear_combination hK + hbmul
      exact sub_θ_ne_zero u ((mul_eq_zero.mp this).resolve_left hbnz)
    apply (vExp_int_mem_iff_pos v hne').mp
    rw [show (((a : OK) - (b : OK) * θO : OK) : K) = (b : K) * ((u : K) - θ) by
      change (a : K) - (b : K) * θ = (b : K) * ((u : K) - θ); linear_combination -hbmul]
    rw [vExp_mul v hbnz (sub_θ_ne_zero u), hb0', zero_add]
    exact hpos
  have hu0_neK : (u : K) - (u0 : K) ≠ 0 := by
    intro h0; apply hu_ne
    have : ((u - (u0 : ℚ) : ℚ) : K) = 0 := by push_cast; exact h0
    exact sub_eq_zero.mp (by exact_mod_cast this)
  have hu0_not_mem : ((a : OK) - (b : OK) * (u0 : OK)) ∉ v.asIdeal := by
    intro hmem
    have hne' : (a : OK) - (b : OK) * (u0 : OK) ≠ 0 := by
      intro h0
      have hK : (a : K) - (b : K) * (u0 : K) = 0 := by
        simpa [map_sub, map_mul] using congrArg (algebraMap OK K) h0
      exact hu0_neK ((mul_eq_zero.mp (show (b : K) * ((u : K) - (u0 : K)) = 0 by
        linear_combination hK + hbmul)).resolve_left hbnz)
    have hpos' := (vExp_int_mem_iff_pos v hne').mpr hmem
    rw [show (((a : OK) - (b : OK) * (u0 : OK) : OK) : K) = (b : K) * ((u : K) - (u0 : K)) by
      change (a : K) - (b : K) * (u0 : K) = (b : K) * ((u : K) - (u0 : K)); linear_combination -hbmul] at hpos'
    rw [vExp_mul v hbnz hu0_neK, hb0', zero_add, hout] at hpos'
    omega
  have hmem_p : ∀ {z : ℤ}, (p : ℤ) ∣ z → (z : OK) ∈ v.asIdeal := by
    rintro z ⟨c, rfl⟩
    push_cast; exact v.asIdeal.mul_mem_right _ hpv
  have hnot_mem_p : ∀ {z : ℤ}, ¬ (p : ℤ) ∣ z → (z : OK) ∉ v.asIdeal := by
    intro z hndz hz
    have hcop : IsCoprime z (p : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact (hp.coprime_iff_not_dvd.mpr fun h => hndz (Int.natCast_dvd.mpr h)).symm
    obtain ⟨r, s, hrs⟩ := hcop
    have h1 : (1 : OK) ∈ v.asIdeal := by
      rw [show (1 : OK) = (r : OK) * (z : OK) + (s : OK) * (p : OK) by exact_mod_cast hrs.symm]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hz) (v.asIdeal.mul_mem_left _ hpv)
    exact v.asIdeal.ne_top_iff_one.mp v.isPrime.ne_top h1
  -- b^3 * f(u) ≡ 0 (mod v) since a - b*θ ∈ v and f(θ) = 0.
  have hfu_mem : ((a ^ 3 + b * a ^ 2 + B * b ^ 2 * a + C * b ^ 3 : ℤ) : OK) ∈ v.asIdeal := by
    have hid : ((a ^ 3 + b * a ^ 2 + B * b ^ 2 * a + C * b ^ 3 : ℤ) : OK) =
        ((a : OK) - (b : OK) * θO) *
          ((a : OK) ^ 2 + (b : OK) * (θO + 1) * (a : OK) + (b : OK) ^ 2 * (θO ^ 2 + θO + (B : OK))) := by
      push_cast; linear_combination (b : OK) ^ 3 * θO_pow_three
    rw [hid]
    exact v.asIdeal.mul_mem_right _ hdiff_mem
  have hprod_mem : (((a - b * u0) ^ 2 * (a + b * (2 * u0 + 1)) : ℤ) : OK) ∈ v.asIdeal := by
    have hid : a ^ 3 + b * a ^ 2 + B * b ^ 2 * a + C * b ^ 3 -
        b ^ 3 * fZ.eval u0 - b ^ 2 * (Polynomial.derivative fZ).eval u0 * (a - b * u0) =
        (a - b * u0) ^ 2 * (a + b * (2 * u0 + 1)) := by
      rw [fZ_eval, fZ_deriv_eval]; ring
    rw [← hid]; push_cast at hfu_mem ⊢
    exact v.asIdeal.sub_mem
      (v.asIdeal.sub_mem hfu_mem (v.asIdeal.mul_mem_left _ (hmem_p hf0)))
      (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ (hmem_p hfp0)))
  have hlin_mem : ((a + b * (2 * u0 + 1) : ℤ) : OK) ∈ v.asIdeal := by
    push_cast at hprod_mem ⊢
    rcases v.isPrime.mem_or_mem hprod_mem with hsq | hlin
    · exact (hu0_not_mem (v.isPrime.mem_of_pow_mem 2 hsq)).elim
    · exact hlin
  -- Compute b^2 * f'(u) ≡ b^2 * f'(θ) ≡ 0 (mod v), contradicting b^2 * f'(u) ≡ -(a-b*u0)*b*(3u0+1) ≢ 0.
  have hbfpu_mem : ((3 * a ^ 2 + 2 * b * a + B * b ^ 2 : ℤ) : OK) ∈ v.asIdeal := by
    have hid : ((3 * a ^ 2 + 2 * b * a + B * b ^ 2 : ℤ) : OK) =
        (b : OK) ^ 2 * Polynomial.aeval θO (Polynomial.derivative fZ) +
        ((a : OK) - (b : OK) * θO) * (3 * (a : OK) + 3 * (b : OK) * θO + 2 * (b : OK)) := by
      have hdf : Polynomial.aeval θO (Polynomial.derivative fZ) = 3 * θO ^ 2 + 2 * θO + (B : OK) := by
        unfold fZ; simp [derivative_add, derivative_mul, derivative_pow, derivative_X,
          derivative_C, map_ofNat]
      rw [hdf]; push_cast; ring
    rw [hid]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hfp_mem) (v.asIdeal.mul_mem_right _ hdiff_mem)
  have hbad_mem : (((a - b * u0) * b * (3 * u0 + 1) : ℤ) : OK) ∈ v.asIdeal := by
    have hid : (a - b * u0) * b * (3 * u0 + 1) =
        b ^ 2 * (Polynomial.derivative fZ).eval u0 +
        3 * (a - b * u0) * (a + b * (2 * u0 + 1)) -
        (3 * a ^ 2 + 2 * b * a + B * b ^ 2) := by
      rw [fZ_deriv_eval]; ring
    rw [hid]; push_cast at hlin_mem hbfpu_mem ⊢
    exact v.asIdeal.sub_mem
      (v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (hmem_p hfp0)) (v.asIdeal.mul_mem_left _ hlin_mem))
      hbfpu_mem
  push_cast at hbad_mem
  rcases v.isPrime.mem_or_mem hbad_mem with h1 | h2
  · rcases v.isPrime.mem_or_mem h1 with ha0 | hb_mem
    · exact hu0_not_mem ha0
    · exact hnot_mem_p (fun h => hnd (by dsimp only [b] at h; exact_mod_cast h)) hb_mem
  · exact hnot_mem_p h3 (by push_cast; exact h2)

private lemma padicValInt_le_of_dvd' {p m : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0)
    (hd : (p : ℤ) ^ m ∣ z) : m ≤ padicValInt p z := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ((padicValInt_dvd_iff m z).mp hd).resolve_left hz

private lemma padicValInt_eq_of_dvd_of_not_dvd' {p m : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0)
    (h1 : (p : ℤ) ^ m ∣ z) (h2 : ¬ (p : ℤ) ^ (m + 1) ∣ z) : padicValInt p z = m := by
  letI : Fact p.Prime := ⟨hp⟩
  have hge := ((padicValInt_dvd_iff m z).mp h1).resolve_left hz
  have hlt : ¬ m + 1 ≤ padicValInt p z := fun hle =>
    h2 ((padicValInt_dvd_iff (m + 1) z).mpr (Or.inr hle))
  omega

-- Helper: Taylor valuation lemma for odd m.
lemma taylor_odd_even_val (v : IsDedekindDomain.HeightOneSpectrum OK) {p : ℕ} (hp : p.Prime)
    (hpv : (p : OK) ∈ v.asIdeal) {u0 : ℤ} {m : ℕ} (hm : Odd m)
    (hfm : (p : ℤ) ^ m ∣ fZ.eval u0) (hfm1 : ¬ (p : ℤ) ^ (m + 1) ∣ fZ.eval u0)
    (hfpm : (p : ℤ) ^ (m + 1) ∣ (Polynomial.derivative fZ).eval u0)
    (h3 : ¬ (p : ℤ) ∣ (3 * u0 + 1))
    {u w : ℚ} (heq : w ^ 2 = fQ.eval u)
    (hu_nn : 0 ≤ padicValRat p u)
    (hpos : 0 < vExp v ((u : K) - θ))
    (hin : 0 < vExp v ((u : K) - (u0 : K))) :
    Even (vExp v ((u : K) - θ)) := by
  have he_b := vExp_p_bounds v hp hpv
  set e : ℤ := vExp v (p : K)
  have hu_ne : u - (u0 : ℚ) ≠ 0 := by
    letI : Fact p.Prime := ⟨hp⟩
    intro hz
    have hu_eq : u = (u0 : ℚ) := sub_eq_zero.mp hz
    rw [hu_eq] at heq
    have hf0_ne : fZ.eval u0 ≠ 0 := fun h0 => hfm1 (by rw [h0]; exact dvd_zero _)
    have hfq_eq : fQ.eval (u0 : ℚ) = ((fZ.eval u0 : ℤ) : ℚ) := by
      rw [fQ_eval, fZ_eval]; push_cast; ring
    have hval : padicValRat p (fQ.eval (u0 : ℚ)) = (m : ℤ) := by
      rw [hfq_eq, padicValRat.of_int]
      exact_mod_cast padicValInt_eq_of_dvd_of_not_dvd' hp hf0_ne hfm hfm1
    have hwnz : w ≠ 0 := by
      intro h; rw [h, zero_pow (by norm_num), hfq_eq] at heq
      exact hf0_ne (by exact_mod_cast heq.symm)
    have h2 : padicValRat p (w ^ 2) = (m : ℤ) := by rw [heq, hval]
    rw [padicValRat.pow w] at h2; push_cast at h2
    obtain ⟨k, hk⟩ := hm
    omega
  -- Show v_p(u - u0) = k satisfies 1 ≤ k and 2k < m.
  have hk_pos : 1 ≤ padicValRat p (u - (u0 : ℚ)) := by
    have h := vExp_rat_eq v hp hpv hu_ne
    have hpos' : 0 < vExp v ((u - (u0 : ℚ) : ℚ) : K) := by simpa using hin
    rw [h] at hpos'
    have : 0 < padicValRat p (u - (u0 : ℚ)) := by nlinarith
    omega
  set k : ℤ := padicValRat p (u - (u0 : ℚ))
  have h2k_lt : 2 * k < (m : ℤ) := by
    letI : Fact p.Prime := ⟨hp⟩
    by_contra hge
    push_neg at hge
    have h2k_gt : (m : ℤ) < 2 * k := by obtain ⟨t, ht⟩ := hm; omega
    let t : ℚ := u - (u0 : ℚ)
    have htf : fQ.eval u =
        ((fZ.eval u0 : ℤ) : ℚ) + ((((Polynomial.derivative fZ).eval u0 : ℤ) : ℚ) * t +
          ((3 * u0 + 1 : ℤ) : ℚ) * t ^ 2 + t ^ 3) := by
      rw [fQ_eval, fZ_eval, fZ_deriv_eval]; dsimp only [t]; push_cast; ring
    have hf0_ne : fZ.eval u0 ≠ 0 := fun h0 => hfm1 (by rw [h0]; exact dvd_zero _)
    have hval_c : padicValRat p ((fZ.eval u0 : ℤ) : ℚ) = (m : ℤ) := by
      rw [padicValRat.of_int]
      exact_mod_cast padicValInt_eq_of_dvd_of_not_dvd' hp hf0_ne hfm hfm1
    have hval_t3 : (m : ℤ) < padicValRat p (t ^ 3) := by
      rw [padicValRat.pow t]; push_cast
      change (m : ℤ) < 3 * k; omega
    have h3_ne : (3 * u0 + 1 : ℤ) ≠ 0 := fun h0 => h3 (by rw [h0]; exact dvd_zero _)
    have hval_3 : padicValRat p ((3 * u0 + 1 : ℤ) : ℚ) = 0 := by
      rw [padicValRat.of_int, padicValInt, padicValNat.eq_zero_of_not_dvd (fun h => h3 (Int.natCast_dvd.mpr h))]
      simp
    have hval_t2 : (m : ℤ) < padicValRat p (((3 * u0 + 1 : ℤ) : ℚ) * t ^ 2) := by
      rw [padicValRat.mul (by exact_mod_cast h3_ne) (pow_ne_zero 2 hu_ne), hval_3,
          padicValRat.pow t]; push_cast
      change (m : ℤ) < 0 + 2 * k; omega
    have hrem_gt : ∀ r : ℚ, r = 0 ∨ (m : ℤ) < padicValRat p r →
        padicValRat p (((fZ.eval u0 : ℤ) : ℚ) + r) = (m : ℤ) := by
      intro r hr
      rcases hr with rfl | hgt
      · simpa using hval_c
      · have hne_r : r ≠ 0 := fun h0 => by rw [h0, padicValRat.zero] at hgt; omega
        have hlt_cr : padicValRat p ((fZ.eval u0 : ℤ) : ℚ) < padicValRat p r := by
          rw [hval_c]; exact hgt
        have hne_sum : ((fZ.eval u0 : ℤ) : ℚ) + r ≠ 0 := fun h0 => by
          rw [eq_neg_of_add_eq_zero_left h0, padicValRat.neg] at hlt_cr
          exact lt_irrefl _ hlt_cr
        rw [padicValRat.add_eq_of_lt hne_sum (by exact_mod_cast hf0_ne) hne_r hlt_cr, hval_c]
    have hadd_gt : ∀ x y : ℚ, (x = 0 ∨ (m : ℤ) < padicValRat p x) →
        (y = 0 ∨ (m : ℤ) < padicValRat p y) →
        x + y = 0 ∨ (m : ℤ) < padicValRat p (x + y) := by
      intro x y hx hy
      rcases hx with rfl | hgx
      · simpa using hy
      · rcases hy with rfl | hgy
        · simpa using Or.inr hgx
        · by_cases hxy : x + y = 0
          · exact Or.inl hxy
          · right
            exact lt_of_lt_of_le (lt_min hgx hgy) (padicValRat.min_le_padicValRat_add hxy)
    have hfp_term : ((((Polynomial.derivative fZ).eval u0 : ℤ) : ℚ) * t) = 0 ∨
        (m : ℤ) < padicValRat p ((((Polynomial.derivative fZ).eval u0 : ℤ) : ℚ) * t) := by
      by_cases hfpz : (Polynomial.derivative fZ).eval u0 = 0
      · exact Or.inl (by rw [hfpz, Int.cast_zero, zero_mul])
      · right
        have hfp_ge : (m + 1 : ℤ) ≤ padicValInt p ((Polynomial.derivative fZ).eval u0) := by
          exact_mod_cast padicValInt_le_of_dvd' hp hfpz hfpm
        rw [padicValRat.mul (by exact_mod_cast hfpz) hu_ne, padicValRat.of_int]
        omega
    have hval_fu : padicValRat p (fQ.eval u) = (m : ℤ) := by
      rw [htf]
      exact hrem_gt _ (hadd_gt _ _ (hadd_gt _ _ hfp_term (Or.inr hval_t2)) (Or.inr hval_t3))
    have hwnz : w ≠ 0 := v_ne_zero ((E'_equation_iff u w).mpr heq)
    have h2w : padicValRat p (w ^ 2) = (m : ℤ) := by rw [heq, hval_fu]
    rw [padicValRat.pow w] at h2w
    obtain ⟨s, hs⟩ := hm
    omega
  -- For θ: (θ - u0)^2 * ((θ - u0) + (3u0 + 1)) = -(f'(u0)*(θ - u0) + f(u0)),
  -- so 2 * vExp v (θ - u0) = e * m. Since m is odd and 1 ≤ e ≤ 3, e = 2 and vExp v (θ - u0) = m.
  have hθ_val : e = 2 ∧ vExp v (θ - (u0 : K)) = (m : ℤ) := by
    have hθ_ne : θ - (u0 : K) ≠ 0 := fun hz =>
      sub_θ_ne_zero (u0 : ℚ) (by push_cast; linear_combination -hz)
    have hθ_pos : 0 < vExp v (θ - (u0 : K)) := by
      have heq_sub : θ - (u0 : K) = ((u : K) - (u0 : K)) + (-((u : K) - θ)) := by ring
      rw [heq_sub]
      calc (0 : ℤ) < min (vExp v ((u : K) - (u0 : K))) (vExp v (-((u : K) - θ))) :=
          lt_min hin (by rwa [vExp_neg])
        _ ≤ _ := vExp_add_ge_min v (by exact_mod_cast hu_ne)
            (neg_ne_zero.mpr (sub_θ_ne_zero u)) (by rw [← heq_sub]; exact hθ_ne)
    have h3_ne : (3 * u0 + 1 : ℤ) ≠ 0 := fun h0 => h3 (by rw [h0]; exact dvd_zero _)
    have h3_v0 : vExp v ((3 * u0 + 1 : ℤ) : K) = 0 := by
      rw [vExp_int_eq v hp hpv h3_ne, padicValInt,
          padicValNat.eq_zero_of_not_dvd (fun h => h3 (Int.natCast_dvd.mpr h))]
      simp
    have hfac_v0 : vExp v ((θ - (u0 : K)) + ((3 * u0 + 1 : ℤ) : K)) = 0 := by
      rw [add_comm, vExp_add_eq_left v (by exact_mod_cast h3_ne) hθ_ne (by omega), h3_v0]
    have hfac_ne : (θ - (u0 : K)) + ((3 * u0 + 1 : ℤ) : K) ≠ 0 := by
      intro h0; apply sub_θ_ne_zero (-(2 * u0 + 1) : ℚ)
      push_cast at h0 ⊢; linear_combination -h0
    have hTaylor : (θ - (u0 : K)) ^ 2 * ((θ - (u0 : K)) + ((3 * u0 + 1 : ℤ) : K)) =
        -((((Polynomial.derivative fZ).eval u0 : ℤ) : K) * (θ - (u0 : K)) + ((fZ.eval u0 : ℤ) : K)) := by
      have hfθ : θ ^ 3 + θ ^ 2 + (B : K) * θ + (C : K) = 0 := θ_pow_three
      rw [fZ_eval, fZ_deriv_eval]; push_cast
      linear_combination hfθ
    have hLHS : vExp v ((θ - (u0 : K)) ^ 2 * ((θ - (u0 : K)) + ((3 * u0 + 1 : ℤ) : K))) =
        2 * vExp v (θ - (u0 : K)) := by
      rw [vExp_mul v (pow_ne_zero 2 hθ_ne) hfac_ne, vExp_pow v hθ_ne, hfac_v0, add_zero]
      push_cast; ring
    have hf0_ne : fZ.eval u0 ≠ 0 := fun h0 => hfm1 (by rw [h0]; exact dvd_zero _)
    have hval_f0 : vExp v ((fZ.eval u0 : ℤ) : K) = e * (m : ℤ) := by
      rw [vExp_int_eq v hp hpv hf0_ne, padicValInt_eq_of_dvd_of_not_dvd' hp hf0_ne hfm hfm1]
    have hRHS : vExp v (-((((Polynomial.derivative fZ).eval u0 : ℤ) : K) * (θ - (u0 : K)) +
        ((fZ.eval u0 : ℤ) : K))) = e * (m : ℤ) := by
      rw [vExp_neg]
      by_cases hfpz : (Polynomial.derivative fZ).eval u0 = 0
      · rw [hfpz, Int.cast_zero, zero_mul, zero_add, hval_f0]
      · have hfp_ge : (m + 1 : ℤ) ≤ padicValInt p ((Polynomial.derivative fZ).eval u0) := by
          exact_mod_cast padicValInt_le_of_dvd' hp hfpz hfpm
        have hfp_v : vExp v ((((Polynomial.derivative fZ).eval u0 : ℤ) : K) * (θ - (u0 : K))) >
            e * (m : ℤ) := by
          rw [vExp_mul v (by exact_mod_cast hfpz) hθ_ne, vExp_int_eq v hp hpv hfpz]
          nlinarith
        rw [add_comm, vExp_add_eq_left v (by exact_mod_cast hf0_ne)
            (mul_ne_zero (by exact_mod_cast hfpz) hθ_ne) (by rwa [hval_f0]), hval_f0]
    have heq2 : 2 * vExp v (θ - (u0 : K)) = e * (m : ℤ) := by
      rw [← hLHS, hTaylor, hRHS]
    obtain ⟨s, hs⟩ := hm
    have he_lo : 1 ≤ e := he_b.1
    have he_hi : e ≤ 3 := he_b.2
    have he_eq2 : e = 2 := by
      rw [hs] at heq2
      interval_cases e <;> omega
    exact ⟨he_eq2, by rw [he_eq2] at heq2; omega⟩
  -- Since vExp v (u - u0) = 2 * k < m = vExp v (θ - u0), ultrametric gives vExp v (u - θ) = 2 * k.
  have hu_u0_val : vExp v ((u : K) - (u0 : K)) = 2 * k := by
    rw [show (u : K) - (u0 : K) = ((u - (u0 : ℚ) : ℚ) : K) by push_cast; ring,
        vExp_rat_eq v hp hpv hu_ne, show vExp v (p : K) = 2 from hθ_val.1]
  have hdiff_eq : (u : K) - θ = ((u : K) - (u0 : K)) + (-((θ : K) - (u0 : K))) := by ring
  rw [hdiff_eq, vExp_add_eq_left v (by exact_mod_cast hu_ne) (by
        intro hz; exact sub_θ_ne_zero (u0 : ℚ) (by push_cast; linear_combination hz))
      (by rw [vExp_neg, hu_u0_val, hθ_val.2]; exact h2k_lt), hu_u0_val]
  exact ⟨k, by ring⟩

-- Claim A: for every prime p ∉ S0, vExp v (u - θ) is even for all v | p and all (u, w) on E'.
theorem claim_A {p : ℕ} (hp : p.Prime) (hnotS0 : p ∉ S0)
    (v : IsDedekindDomain.HeightOneSpectrum OK) (hpv : (p : OK) ∈ v.asIdeal)
    {u w : ℚ} (heq : w ^ 2 = fQ.eval u) :
    Even (vExp v ((u : K) - θ)) := by
  by_cases hu_neg : padicValRat p u < 0
  · -- Case v_p(u) < 0: 2 v_p(w) = 3 v_p(u) => v_p(u) even, and vExp(u) < 0 <= vExp(θ).
    have hune : u ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hu_neg; omega
    have hwnz : w ≠ 0 := fun h => by
      have : E'.Equation u w := (E'_equation_iff u w).mpr heq; exact v_ne_zero this h
    have heven_u : Even (padicValRat p u) := by
      letI : Fact p.Prime := ⟨hp⟩
      set k : ℤ := padicValRat p u
      have hfu_eq : fQ.eval u = u ^ 3 + (u ^ 2 + (B : ℚ) * u + (C : ℚ)) := by
        rw [fQ_eval]; ring
      have hlt_rest : u ^ 2 + (B : ℚ) * u + (C : ℚ) = 0 ∨
          padicValRat p (u ^ 3) < padicValRat p (u ^ 2 + (B : ℚ) * u + (C : ℚ)) := by
        have h3v : padicValRat p (u ^ 3) = 3 * k := padicValRat.pow u
        have hadd_gt : ∀ x y : ℚ, (x = 0 ∨ 3 * k < padicValRat p x) →
            (y = 0 ∨ 3 * k < padicValRat p y) →
            x + y = 0 ∨ 3 * k < padicValRat p (x + y) := by
          intro x y hx hy
          rcases hx with rfl | hgx
          · simpa using hy
          · rcases hy with rfl | hgy
            · simpa using Or.inr hgx
            · by_cases hxy : x + y = 0
              · exact Or.inl hxy
              · right; exact lt_of_lt_of_le (lt_min hgx hgy) (padicValRat.min_le_padicValRat_add hxy)
        have h2v : 3 * k < padicValRat p (u ^ 2) := by
          rw [padicValRat.pow u]; push_cast; change 3 * k < 2 * k; omega
        have hBv : (B : ℚ) * u = 0 ∨ 3 * k < padicValRat p ((B : ℚ) * u) := by
          by_cases hB0 : B = 0
          · exact Or.inl (by simp [hB0])
          · right; rw [padicValRat.mul (by exact_mod_cast hB0) hune, padicValRat.of_int]
            have : (0 : ℤ) ≤ padicValInt p B := by exact_mod_cast Nat.zero_le _
            omega
        have hCv : (C : ℚ) = 0 ∨ 3 * k < padicValRat p (C : ℚ) := by
          by_cases hC0 : C = 0
          · exact Or.inl (by simp [hC0])
          · right; rw [padicValRat.of_int]
            have : (0 : ℤ) ≤ padicValInt p C := by exact_mod_cast Nat.zero_le _
            omega
        rw [h3v]
        exact hadd_gt _ _ (hadd_gt _ _ (Or.inr h2v) hBv) hCv
      have hv_fu : padicValRat p (fQ.eval u) = 3 * k := by
        rw [hfu_eq]
        by_cases hr0 : u ^ 2 + (B : ℚ) * u + (C : ℚ) = 0
        · rw [hr0, add_zero, padicValRat.pow u]; push_cast; ring
        · rcases hlt_rest with hr | hlt
          · exact (hr0 hr).elim
          · have hne_sum : u ^ 3 + (u ^ 2 + (B : ℚ) * u + (C : ℚ)) ≠ 0 := fun h0 => by
              rw [eq_neg_of_add_eq_zero_left h0, padicValRat.neg] at hlt
              exact lt_irrefl _ hlt
            rw [padicValRat.add_eq_of_lt hne_sum (pow_ne_zero 3 hune) hr0 hlt, padicValRat.pow u]
            push_cast; ring
      have h2w : 2 * padicValRat p w = 3 * k := by
        have hp2 : padicValRat p (w ^ 2) = 2 * padicValRat p w := by
          rw [padicValRat.pow w]; push_cast; ring
        rw [← hp2, heq, hv_fu]
      exact ⟨padicValRat p w - k, by omega⟩
    have hθ_nn : 0 ≤ vExp v θ := vExp_nonneg_of_OK v (a := θO) (by
      intro h0; exact sub_θ_ne_zero 0 (by
        have hv : θ = 0 := by change (θO : K) = 0; rw [h0]; rfl
        simpa using hv))
    have hlt : vExp v (u : K) < vExp v (-θ) := by
      rw [vExp_neg, vExp_rat_eq v hp hpv hune]
      have := (vExp_p_bounds v hp hpv).1
      nlinarith
    rw [show (u : K) - θ = (u : K) + (-θ) by ring,
        vExp_add_eq_left v (by exact_mod_cast hune) (by intro hz; exact sub_θ_ne_zero 0 (by simpa using hz)) hlt,
        vExp_rat_eq v hp hpv hune]
    obtain ⟨k, hk⟩ := heven_u
    exact ⟨vExp v (p : K) * k, by rw [hk]; ring⟩
  · push_neg at hu_neg
    by_cases hpos : 0 < vExp v ((u : K) - θ)
    · by_cases hfp0 : vExp v ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) = 0
      · exact even_vExp_of_fderiv_unit v hp hpv heq hu_neg hfp0
      · -- p must divide discF since norm(f'(θO)) = -discF.
        have hd : (p : ℤ) ∣ discF := by
          have hfp_OK_ne : Polynomial.aeval θO (Polynomial.derivative fZ) ≠ 0 := fun h0 =>
            fderiv_θO_ne_zero (by rw [h0]; rfl)
          have hnn : 0 ≤ vExp v ((Polynomial.aeval θO (Polynomial.derivative fZ) : OK) : K) :=
            vExp_nonneg_of_OK v hfp_OK_ne
          have hmem : Polynomial.aeval θO (Polynomial.derivative fZ) ∈ v.asIdeal :=
            (vExp_int_mem_iff_pos v hfp_OK_ne).mp (by omega)
          have hv_dvd : v.asIdeal ∣ Ideal.span {Polynomial.aeval θO (Polynomial.derivative fZ)} :=
            Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
          have hnorm_dvd : Ideal.absNorm v.asIdeal ∣ discF.natAbs := by
            have := map_dvd Ideal.absNorm hv_dvd
            rw [Ideal.absNorm_span_singleton, norm_fderiv_θO, Int.natAbs_neg] at this
            exact this
          have hp_abs : p ∣ Ideal.absNorm v.asIdeal := by
            have hv_p : v.asIdeal ∣ Ideal.span {(p : OK)} :=
              Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpv)
            have hnp_dvd : Ideal.absNorm v.asIdeal ∣ p ^ 3 := by
              have := map_dvd Ideal.absNorm hv_p
              rw [Ideal.absNorm_span_singleton,
                  show (p : OK) = algebraMap ℤ OK (p : ℤ) by simp, Algebra.norm_algebraMap,
                  NumberField.RingOfIntegers.rank, finrank_K] at this
              simpa [Int.natAbs_pow] using this
            obtain ⟨q, hqpr, hqd⟩ := Nat.exists_prime_and_dvd (fun h1 =>
              v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1))
            have hqp : q = p := (hp.eq_one_or_self_of_dvd q
              (hqpr.dvd_of_dvd_pow (hqd.trans hnp_dvd))).resolve_left hqpr.ne_one
            rwa [← hqp]
          exact Int.natCast_dvd.mpr (hp_abs.trans hnorm_dvd)
        have hhelper : ∀ (u0 : ℤ) (m : ℕ), Odd m →
            (p : ℤ) ^ m ∣ fZ.eval u0 → ¬ (p : ℤ) ^ (m + 1) ∣ fZ.eval u0 →
            (p : ℤ) ^ (m + 1) ∣ (Polynomial.derivative fZ).eval u0 →
            ¬ (p : ℤ) ∣ (3 * u0 + 1) → Even (vExp v ((u : K) - θ)) := by
          intro u0 m hm hfm hfm1 hfpm h3
          have hu_ne_u0 : u ≠ (u0 : ℚ) := by
            intro hu_eq
            letI : Fact p.Prime := ⟨hp⟩
            have hf0_ne : fZ.eval u0 ≠ 0 := fun h0 => hfm1 (by rw [h0]; exact dvd_zero _)
            have hval : padicValRat p (fQ.eval (u0 : ℚ)) = (m : ℤ) := by
              have : fQ.eval (u0 : ℚ) = ((fZ.eval u0 : ℤ) : ℚ) := by
                rw [fQ_eval, fZ_eval]; push_cast; ring
              rw [this, padicValRat.of_int]
              exact_mod_cast padicValInt_eq_of_dvd_of_not_dvd' hp hf0_ne hfm hfm1
            have hwnz : w ≠ 0 := v_ne_zero ((E'_equation_iff u w).mpr heq)
            rw [hu_eq] at heq
            have h2w : padicValRat p (w ^ 2) = (m : ℤ) := by rw [heq, hval]
            rw [padicValRat.pow w] at h2w
            obtain ⟨s, hs⟩ := hm; omega
          by_cases hin : 0 < vExp v ((u : K) - (u0 : K))
          · exact taylor_odd_even_val v hp hpv hm hfm hfm1 hfpm h3 heq hu_neg hpos hin
          · have hnn : 0 ≤ vExp v ((u : K) - (u0 : K)) := by
              have := vExp_sub_nonneg_of_padicValRat_nonneg v hp hpv hu_neg (x := (u0 : OK)) (by
                intro h0; apply hu_ne_u0
                have hq : ((u0 : ℚ) : K) = (u : K) := by push_cast; exact h0
                exact (by exact_mod_cast hq : (u0 : ℚ) = u).symm)
              simpa using this
            have hout : vExp v ((u : K) - (u0 : K)) = 0 := by omega
            have hfu0 : (p : ℤ) ∣ fZ.eval u0 := (dvd_pow_self _ (by obtain ⟨t, ht⟩ := hm; omega)).trans hfm
            have hfpu0 : (p : ℤ) ∣ (Polynomial.derivative fZ).eval u0 :=
              (dvd_pow_self _ (by omega)).trans hfpm
            exact even_vExp_of_fderiv_unit v hp hpv heq hu_neg
              (fderiv_unit_outside_u0 v hp hpv hfu0 hfpu0 h3 hu_neg hu_ne_u0 hpos hout)
        rcases prime_dvd_discF_cases hp hd with hS0 | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hp5, hdΔ, hnd2, hnc4⟩
        · exact (hnotS0 hS0).elim
        · exact hhelper 217826280 25 (by decide)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_deriv_eval]; unfold B a4; norm_num)
            (by norm_num)
        · exact hhelper 2746 7 (by decide)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_deriv_eval]; unfold B a4; norm_num)
            (by norm_num)
        · exact hhelper 211311 7 (by decide)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_deriv_eval]; unfold B a4; norm_num)
            (by norm_num)
        · exact hhelper 851141 5 (by decide)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_deriv_eval]; unfold B a4; norm_num)
            (by norm_num)
        · exact hhelper 18764 3 (by decide)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_deriv_eval]; unfold B a4; norm_num)
            (by norm_num)
        · exact hhelper 497819 3 (by decide)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_eval]; unfold B C a4 a6; norm_num)
            (by rw [fZ_deriv_eval]; unfold B a4; norm_num)
            (by norm_num)
        · obtain ⟨u0, hf1, hnd2f, hfp2, h3⟩ := exists_u0_of_v_eq_one hp hp5 hdΔ hnd2 hnc4
          exact hhelper u0 1 (by decide) (by simpa using hf1) hnd2f hfp2 h3
    · have hnn : 0 ≤ vExp v ((u : K) - θ) :=
        vExp_sub_nonneg_of_padicValRat_nonneg v hp hpv hu_neg (x := θO) (by
          intro h0; exact sub_θ_ne_zero u (sub_eq_zero.mpr h0.symm))
      have hzero : vExp v ((u : K) - θ) = 0 := by omega
      rw [hzero]; exact Even.zero

-- Explicit u0 values for the 6 primes in S0 = {7, 17, 41, 43, 61, 241}.
def u0S0 (p : ℕ) : ℤ :=
  match p with
  | 7 => 14224
  | 17 => 905815
  | 41 => 16527
  | 43 => 41751
  | 61 => 24616
  | 241 => 10526987
  | _ => 0

lemma u0S0_spec {p : ℕ} (hp : p ∈ S0) :
    p.Prime ∧ (p : ℤ) ∣ fZ.eval (u0S0 p) ∧
      (p : ℤ) ∣ (Polynomial.derivative fZ).eval (u0S0 p) ∧
      ¬ (p : ℤ) ∣ (3 * u0S0 p + 1) := by
  simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by rw [fZ_eval]; unfold u0S0 B C a4 a6; norm_num,
      by rw [fZ_deriv_eval]; unfold u0S0 B a4; norm_num,
      by unfold u0S0; norm_num⟩

-- Helper: for any nonzero ideal J = span {a} and prime p, find prime v | p containing a when p | norm(a).
private lemma ideal_absNorm_prime_eq_pow {p : ℕ} (hp : p.Prime)
    (v : IsDedekindDomain.HeightOneSpectrum OK) (hpv : (p : OK) ∈ v.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm v.asIdeal = p ^ f := by
  have hv_p : v.asIdeal ∣ Ideal.span {(p : OK)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpv)
  have hnp_dvd : Ideal.absNorm v.asIdeal ∣ p ^ 3 := by
    have := map_dvd Ideal.absNorm hv_p
    rw [Ideal.absNorm_span_singleton,
        show (p : OK) = algebraMap ℤ OK (p : ℤ) by simp, Algebra.norm_algebraMap,
        NumberField.RingOfIntegers.rank, finrank_K] at this
    simpa [Int.natAbs_pow] using this
  obtain ⟨f, hf_le, hf_eq⟩ := (Nat.dvd_prime_pow hp).mp hnp_dvd
  have hf_pos : 1 ≤ f := by
    by_contra h0
    have hf0 : f = 0 := by omega
    rw [hf0, pow_zero] at hf_eq
    exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp hf_eq)
  exact ⟨f, hf_pos, hf_eq⟩

private lemma mem_of_dvd_absNorm_prime {p : ℕ} (hp : p.Prime)
    (v : IsDedekindDomain.HeightOneSpectrum OK) (hd : p ∣ Ideal.absNorm v.asIdeal) :
    (p : OK) ∈ v.asIdeal := by
  obtain ⟨q, hq, hqv⟩ := exists_prime_under v
  obtain ⟨f, _, hf_eq⟩ := ideal_absNorm_prime_eq_pow hq v hqv
  rw [hf_eq] at hd
  have hpq : p = q := (hq.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one
  rwa [hpq]

private lemma prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) {ms : Multiset ℕ}
    (hd : p ∣ ms.prod) : ∃ m ∈ ms, p ∣ m := by
  induction ms using Multiset.induction_on with
  | empty => simp at hd; exact (hp.ne_one hd).elim
  | cons a ms ih =>
    rw [Multiset.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ha | hms
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · obtain ⟨m, hm, hpm⟩ := ih hms
      exact ⟨m, Multiset.mem_cons_of_mem hm, hpm⟩

lemma exists_prime_over_of_dvd_norm {p : ℕ} (hp : p.Prime) {a : OK} (ha : a ≠ 0)
    (hd : p ∣ (Algebra.norm ℤ a).natAbs) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum OK, (p : OK) ∈ v.asIdeal ∧ 0 < vExp v (a : K) := by
  have hsp_ne : Ideal.span {a} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
  have hnorm : Ideal.absNorm (Ideal.span {a}) = (Algebra.norm ℤ a).natAbs :=
    Ideal.absNorm_span_singleton a
  rw [← hnorm] at hd
  have hfac := Ideal.prod_normalizedFactors_eq_self hsp_ne
  rw [← hfac, map_multiset_prod] at hd
  obtain ⟨m, hm, hpm⟩ := prime_dvd_multiset_prod hp hd
  obtain ⟨P, hPmem, rfl⟩ := Multiset.mem_map.mp hm
  have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
  have hPpr : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have hPne : P ≠ ⊥ := hPprime.ne_zero
  let v : IsDedekindDomain.HeightOneSpectrum OK := ⟨P, hPpr, hPne⟩
  have hpv : (p : OK) ∈ v.asIdeal := mem_of_dvd_absNorm_prime hp v hpm
  have hPdvd : P ∣ Ideal.span {a} := by
    rw [← hfac]; exact Multiset.dvd_prod hPmem
  have haP : a ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hPdvd)
  exact ⟨v, hpv, (vExp_int_mem_iff_pos v ha).mpr haP⟩

lemma norm_sub_int_θO (z : ℤ) : Algebra.norm ℤ (θO - (z : OK)) = -fZ.eval z := by
  have hQ : (Algebra.norm ℤ (θO - (z : OK)) : ℚ) = (-fZ.eval z : ℚ) := by
    rw [Algebra.coe_norm_int]
    have h1 : ((θO - (z : OK) : OK) : K) = -(((z : ℚ) : K) - θ) := by
      change θ - (z : K) = -(((z : ℚ) : K) - θ); push_cast; ring
    rw [h1, show -(((z : ℚ) : K) - θ) = (-1 : K) * (((z : ℚ) : K) - θ) by ring,
        map_mul, show (-1 : K) = algebraMap ℚ K (-1) by simp, Algebra.norm_algebraMap,
        finrank_K, norm_sub_θ, fQ_eval, fZ_eval]
    push_cast; ring
  exact_mod_cast hQ

-- Helper: v_p(u) < 0 implies vExp v (u - θ) is even for ALL primes p and all v | p.
private lemma even_vExp_of_padicValRat_neg (v : IsDedekindDomain.HeightOneSpectrum OK) {p : ℕ}
    (hp : p.Prime) (hpv : (p : OK) ∈ v.asIdeal) {u w : ℚ} (heq : w ^ 2 = fQ.eval u)
    (hu_neg : padicValRat p u < 0) :
    Even (vExp v ((u : K) - θ)) := by
  have hune : u ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hu_neg; omega
  have hwnz : w ≠ 0 := v_ne_zero ((E'_equation_iff u w).mpr heq)
  have heven_u : Even (padicValRat p u) := by
    letI : Fact p.Prime := ⟨hp⟩
    set k : ℤ := padicValRat p u
    have hfu_eq : fQ.eval u = u ^ 3 + (u ^ 2 + (B : ℚ) * u + (C : ℚ)) := by
      rw [fQ_eval]; ring
    have hadd_gt : ∀ x y : ℚ, (x = 0 ∨ 3 * k < padicValRat p x) →
        (y = 0 ∨ 3 * k < padicValRat p y) →
        x + y = 0 ∨ 3 * k < padicValRat p (x + y) := by
      intro x y hx hy
      rcases hx with rfl | hgx
      · simpa using hy
      · rcases hy with rfl | hgy
        · simpa using Or.inr hgx
        · by_cases hxy : x + y = 0
          · exact Or.inl hxy
          · right; exact lt_of_lt_of_le (lt_min hgx hgy) (padicValRat.min_le_padicValRat_add hxy)
    have h2v : 3 * k < padicValRat p (u ^ 2) := by
      rw [padicValRat.pow u]; push_cast
      have hlt0 : padicValRat p u < 0 := hu_neg
      linarith
    have hBv : (B : ℚ) * u = 0 ∨ 3 * k < padicValRat p ((B : ℚ) * u) := by
      by_cases hB0 : B = 0
      · exact Or.inl (by simp [hB0])
      · right; rw [padicValRat.mul (by exact_mod_cast hB0) hune, padicValRat.of_int]
        have : (0 : ℤ) ≤ padicValInt p B := by exact_mod_cast Nat.zero_le _
        omega
    have hCv : (C : ℚ) = 0 ∨ 3 * k < padicValRat p (C : ℚ) := by
      by_cases hC0 : C = 0
      · exact Or.inl (by simp [hC0])
      · right; rw [padicValRat.of_int]
        have : (0 : ℤ) ≤ padicValInt p C := by exact_mod_cast Nat.zero_le _
        omega
    have hlt_rest := hadd_gt _ _ (hadd_gt _ _ (Or.inr h2v) hBv) hCv
    have hv_fu : padicValRat p (fQ.eval u) = 3 * k := by
      rw [hfu_eq]
      by_cases hr0 : u ^ 2 + (B : ℚ) * u + (C : ℚ) = 0
      · rw [hr0, add_zero, padicValRat.pow u]; push_cast; ring
      · rcases hlt_rest with hr | hlt
        · exact (hr0 hr).elim
        · have hlt' : padicValRat p (u ^ 3) < padicValRat p (u ^ 2 + (B : ℚ) * u + (C : ℚ)) := by
            rw [padicValRat.pow u]; push_cast; exact hlt
          have hne_sum : u ^ 3 + (u ^ 2 + (B : ℚ) * u + (C : ℚ)) ≠ 0 := fun h0 => by
            rw [eq_neg_of_add_eq_zero_left h0, padicValRat.neg] at hlt'
            exact lt_irrefl _ hlt'
          rw [padicValRat.add_eq_of_lt hne_sum (pow_ne_zero 3 hune) hr0 hlt', padicValRat.pow u]
          push_cast; ring
    have h2w : 2 * padicValRat p w = 3 * k := by
      have hp2 : padicValRat p (w ^ 2) = 2 * padicValRat p w := by
        rw [padicValRat.pow w]; push_cast; ring
      rw [← hp2, heq, hv_fu]
    exact ⟨padicValRat p w - k, by omega⟩
  have hθ_nn : 0 ≤ vExp v θ := vExp_nonneg_of_OK v (a := θO) (by
    intro h0; exact sub_θ_ne_zero 0 (by
      have hv : θ = 0 := by change (θO : K) = 0; rw [h0]; rfl
      simpa using hv))
  have hlt : vExp v (u : K) < vExp v (-θ) := by
    rw [vExp_neg, vExp_rat_eq v hp hpv hune]
    have := (vExp_p_bounds v hp hpv).1
    nlinarith
  rw [show (u : K) - θ = (u : K) + (-θ) by ring,
      vExp_add_eq_left v (by exact_mod_cast hune) (by intro hz; exact sub_θ_ne_zero 0 (by simpa using hz)) hlt,
      vExp_rat_eq v hp hpv hune]
  obtain ⟨k, hk⟩ := heven_u
  exact ⟨vExp v (p : K) * k, by rw [hk]; ring⟩

-- For each p in S0, pick a prime ideal v_p | p with v_p(θ - u0S0 p) > 0.
lemma exists_Tp (p : ℕ) (hp : p ∈ S0) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum OK,
      (p : OK) ∈ v.asIdeal ∧ 0 < vExp v (θ - (u0S0 p : K)) := by
  obtain ⟨hpr, hfp, _, _⟩ := u0S0_spec hp
  have hne : θO - (u0S0 p : OK) ≠ 0 := by
    intro h0; exact sub_θ_ne_zero (u0S0 p : ℚ) (by
      have hv : θ - (u0S0 p : K) = 0 := by
        change ((θO - (u0S0 p : OK) : OK) : K) = 0; rw [h0]; rfl
      push_cast; linear_combination -hv)
  have hd : p ∣ (Algebra.norm ℤ (θO - (u0S0 p : OK))).natAbs := by
    rw [norm_sub_int_θO, Int.natAbs_neg]
    exact Int.natCast_dvd.mp hfp
  obtain ⟨v, hpv, hpos⟩ := exists_prime_over_of_dvd_norm hpr hne hd
  refine ⟨v, hpv, ?_⟩
  have hcast : ((θO - (u0S0 p : OK) : OK) : K) = θ - (u0S0 p : K) := by
    push_cast; rfl
  rwa [hcast] at hpos

noncomputable def vpS0 (p : S0) : IsDedekindDomain.HeightOneSpectrum OK :=
  (exists_Tp p.1 p.2).choose

-- Helper: vExp v a equals the normalized-factor multiplicity of v.asIdeal in span {a}.
private lemma vExp_eq_count_factors (v : IsDedekindDomain.HeightOneSpectrum OK) {a : OK} (ha : a ≠ 0) :
    vExp v (a : K) = (Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})) : ℤ) := by
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha
  have h1 : v.valuation K (a : K) = v.intValuation a := v.valuation_of_algebraMap a
  have h2 : v.intValuation a = v.intValuationDef a := v.intValuation_apply
  have h3 : v.intValuationDef a =
      WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ)) := by
    simp [IsDedekindDomain.HeightOneSpectrum.intValuationDef, ha]
  have hsp_ne : Ideal.span {a} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
  dsimp only [vExp]
  rw [dif_neg haK, h1, h2, h3, WithZero.log_exp]
  rw [neg_neg]
  exact_mod_cast Ideal.count_associates_factors_eq hsp_ne v.isPrime v.ne_bot

-- Helper: padicValNat p (norm a).natAbs = sum over primes v | p of inertiaDeg(v) * vExp v a.
private lemma padicValNat_norm_eq_sum (p : ℕ) (hp : p.Prime)
    (Pset : Finset (IsDedekindDomain.HeightOneSpectrum OK))
    (hPset : ∀ v, v ∈ Pset ↔ (p : OK) ∈ v.asIdeal)
    {a : OK} (ha : a ≠ 0) :
    ∃ f : IsDedekindDomain.HeightOneSpectrum OK → ℕ,
      (∀ v ∈ Pset, 1 ≤ f v ∧ Ideal.absNorm v.asIdeal = p ^ f v) ∧
      padicValNat p (Algebra.norm ℤ a).natAbs = ∑ v ∈ Pset, f v * (vExp v (a : K)).toNat := by
  classical
  have hsp_ne : Ideal.span {a} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
  let f : IsDedekindDomain.HeightOneSpectrum OK → ℕ :=
    fun v => if hv : (p : OK) ∈ v.asIdeal then (ideal_absNorm_prime_eq_pow hp v hv).choose else 0
  have hf_spec : ∀ v ∈ Pset, 1 ≤ f v ∧ Ideal.absNorm v.asIdeal = p ^ f v := by
    intro v hv
    have hpv := (hPset v).mp hv
    simp only [f, dif_pos hpv]
    exact (ideal_absNorm_prime_eq_pow hp v hpv).choose_spec
  refine ⟨f, hf_spec, ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  let ms := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})
  have hprod : Ideal.absNorm (Ideal.span {a}) = (ms.map Ideal.absNorm).prod := by
    rw [← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hsp_ne]
  have hnorm_pos : ∀ Q ∈ ms, Ideal.absNorm Q ≠ 0 := by
    intro Q hQ
    have hne : Q ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ).ne_zero
    exact Ideal.absNorm_eq_zero_iff.not.mpr hne
  have hpadic_prod : ∀ m : Multiset (Ideal OK), (∀ Q ∈ m, Ideal.absNorm Q ≠ 0) →
      padicValNat p (m.map Ideal.absNorm).prod = (m.map (fun Q => padicValNat p (Ideal.absNorm Q))).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons Q m ih =>
      intro hpos
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      have hQ0 : Ideal.absNorm Q ≠ 0 := hpos Q (Multiset.mem_cons_self _ _)
      have hm0 : (m.map Ideal.absNorm).prod ≠ 0 := by
        refine Multiset.prod_ne_zero ?_
        intro hmem; obtain ⟨R, hR, hR0⟩ := Multiset.mem_map.mp hmem
        exact hpos R (Multiset.mem_cons_of_mem hR) hR0
      rw [padicValNat.mul hQ0 hm0, ih (fun R hR => hpos R (Multiset.mem_cons_of_mem hR))]
  rw [← Ideal.absNorm_span_singleton a, hprod, hpadic_prod ms hnorm_pos]
  -- Direct multiset count calculation:
  have hsum_eq : (ms.map (fun Q => padicValNat p (Ideal.absNorm Q))).sum =
      ∑ v ∈ Pset, Multiset.count v.asIdeal ms * f v := by
    have h1 : (ms.map (fun Q => padicValNat p (Ideal.absNorm Q))).sum =
        ∑ Q ∈ ms.toFinset, Multiset.count Q ms * padicValNat p (Ideal.absNorm Q) := by
      clear hprod hnorm_pos
      induction ms using Multiset.induction_on with
      | empty => simp
      | cons Q m ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.toFinset_cons]
        by_cases hQm : Q ∈ m
        · rw [Finset.insert_eq_of_mem (Multiset.mem_toFinset.mpr hQm), ih]
          rw [← Finset.add_sum_erase m.toFinset
                (fun R => Multiset.count R (Q ::ₘ m) * padicValNat p (Ideal.absNorm R))
                (Multiset.mem_toFinset.mpr hQm),
              ← Finset.add_sum_erase m.toFinset
                (fun R => Multiset.count R m * padicValNat p (Ideal.absNorm R))
                (Multiset.mem_toFinset.mpr hQm)]
          have hrest : ∑ R ∈ m.toFinset.erase Q, Multiset.count R (Q ::ₘ m) * padicValNat p (Ideal.absNorm R) =
              ∑ R ∈ m.toFinset.erase Q, Multiset.count R m * padicValNat p (Ideal.absNorm R) :=
            Finset.sum_congr rfl fun R hR => by
              rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hR)]
          rw [hrest, Multiset.count_cons_self]; ring
        · rw [Finset.sum_insert (by simpa using hQm), ih]
          have hrest : ∑ R ∈ m.toFinset, Multiset.count R (Q ::ₘ m) * padicValNat p (Ideal.absNorm R) =
              ∑ R ∈ m.toFinset, Multiset.count R m * padicValNat p (Ideal.absNorm R) :=
            Finset.sum_congr rfl fun R hR => by
              have hne : R ≠ Q := fun h => hQm (h ▸ Multiset.mem_toFinset.mp hR)
              rw [Multiset.count_cons_of_ne hne]
          rw [hrest, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hQm]; ring
    rw [h1]
    have hsub : ∀ v ∈ Pset, Multiset.count v.asIdeal ms * f v =
        Multiset.count v.asIdeal ms * padicValNat p (Ideal.absNorm v.asIdeal) := by
      intro v hv
      rw [(hf_spec v hv).2, padicValNat.prime_pow]
    rw [Finset.sum_congr rfl hsub]
    have hinj : ∀ v1 ∈ Pset, ∀ v2 ∈ Pset, v1.asIdeal = v2.asIdeal → v1 = v2 := by
      intro v1 _ v2 _ h; cases v1; cases v2; congr
    rw [← Finset.sum_image (f := fun Q => Multiset.count Q ms * padicValNat p (Ideal.absNorm Q)) hinj]
    refine Finset.sum_bij_ne_zero (fun Q _ _ => Q) ?_ ?_ ?_ ?_
    · intro Q hQ hnz
      have hQmem : Q ∈ ms := Multiset.mem_toFinset.mp hQ
      have hpd : p ∣ Ideal.absNorm Q := by
        by_contra hnd
        have : padicValNat p (Ideal.absNorm Q) = 0 := padicValNat.eq_zero_of_not_dvd hnd
        simp [this] at hnz
      have hQprime := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQmem
      have hQpr := Ideal.isPrime_of_prime hQprime
      have hQne := hQprime.ne_zero
      exact Finset.mem_image.mpr ⟨⟨Q, hQpr, hQne⟩, (hPset ⟨Q, hQpr, hQne⟩).mpr (mem_of_dvd_absNorm_prime hp ⟨Q, hQpr, hQne⟩ hpd), rfl⟩
    · intro _ _ _ _ _ _ h; exact h
    · intro Q hQ hnz
      have hpos : 0 < Multiset.count Q ms := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hnz)
      exact ⟨Q, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos), hnz, rfl⟩
    · intro _ _ _; rfl
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [vExp_eq_count_factors v ha, Int.toNat_natCast, mul_comm]

-- Claim B: for p in S0, if v_p(u - θ) is even at vpS0 p, then it is even at ALL v | p.
theorem claim_B (p : S0) (v : IsDedekindDomain.HeightOneSpectrum OK)
    (hpv : (p.1 : OK) ∈ v.asIdeal)
    {u w : ℚ} (heq : w ^ 2 = fQ.eval u)
    (hvp : Even (vExp (vpS0 p) ((u : K) - θ))) :
    Even (vExp v ((u : K) - θ)) := by
  obtain ⟨hpr, hf0, hfp0, h3⟩ := u0S0_spec p.2
  by_cases hu_neg : padicValRat p.1 u < 0
  · exact even_vExp_of_padicValRat_neg v hpr hpv heq hu_neg
  · push_neg at hu_neg
    set u0 : ℤ := u0S0 p.1
    set v0 : IsDedekindDomain.HeightOneSpectrum OK := vpS0 p
    have hv0_spec : (p.1 : OK) ∈ v0.asIdeal ∧ 0 < vExp v0 (θ - (u0 : K)) :=
      (exists_Tp p.1 p.2).choose_spec
    by_cases hvv0 : v = v0
    · rwa [hvv0]
    · -- Construct v1 | p with v1(θ - u0) = 0 using s0 = -(2*u0 + 1).
      let s0 : ℤ := -(2 * u0 + 1)
      have hfs0 : (p.1 : ℤ) ∣ fZ.eval s0 := by
        have hid : fZ.eval s0 = fZ.eval u0 - (3 * u0 + 1) * (Polynomial.derivative fZ).eval u0 := by
          rw [fZ_eval, fZ_eval, fZ_deriv_eval]; dsimp only [s0]; ring
        rw [hid]
        exact dvd_sub hf0 (dvd_mul_of_dvd_right hfp0 _)
      have hs0_ne : θO - (s0 : OK) ≠ 0 := by
        intro h0; exact sub_θ_ne_zero (s0 : ℚ) (by
          have hv : θ - (s0 : K) = 0 := by
            change ((θO - (s0 : OK) : OK) : K) = 0; rw [h0]; rfl
          push_cast; linear_combination -hv)
      have hd_s0 : p.1 ∣ (Algebra.norm ℤ (θO - (s0 : OK))).natAbs := by
        rw [norm_sub_int_θO, Int.natAbs_neg]; exact Int.natCast_dvd.mp hfs0
      obtain ⟨v1, hpv1, hv1_s0⟩ := exists_prime_over_of_dvd_norm hpr hs0_ne hd_s0
      have hv1_out : vExp v1 (θ - (u0 : K)) = 0 := by
        have hθu0_ne : θO - (u0 : OK) ≠ 0 := by
          intro h0; exact sub_θ_ne_zero (u0 : ℚ) (by
            have hv : θ - (u0 : K) = 0 := by
              change ((θO - (u0 : OK) : OK) : K) = 0; rw [h0]; rfl
            push_cast; linear_combination -hv)
        have hcast_u0 : ((θO - (u0 : OK) : OK) : K) = θ - (u0 : K) := by push_cast; rfl
        have hnn : 0 ≤ vExp v1 (θ - (u0 : K)) := by
          have := vExp_nonneg_of_OK v1 hθu0_ne; rwa [hcast_u0] at this
        have hnp : ¬ 0 < vExp v1 (θ - (u0 : K)) := by
          intro hpos
          have hm1 : θO - (s0 : OK) ∈ v1.asIdeal := (vExp_int_mem_iff_pos v1 hs0_ne).mp (by simpa [θO] using hv1_s0)
          have hm2 : θO - (u0 : OK) ∈ v1.asIdeal := (vExp_int_mem_iff_pos v1 hθu0_ne).mp (by rwa [hcast_u0])
          have hm3 : ((3 * u0 + 1 : ℤ) : OK) ∈ v1.asIdeal := by
            have : ((3 * u0 + 1 : ℤ) : OK) = (θO - (s0 : OK)) - (θO - (u0 : OK)) := by
              dsimp only [s0]; push_cast; ring
            rw [this]; exact v1.asIdeal.sub_mem hm1 hm2
          have hcop : IsCoprime (3 * u0 + 1) (p.1 : ℤ) := by
            rw [Int.isCoprime_iff_nat_coprime]
            exact (hpr.coprime_iff_not_dvd.mpr fun h => h3 (Int.natCast_dvd.mpr h)).symm
          obtain ⟨r, s, hrs⟩ := hcop
          have h1 : (1 : OK) ∈ v1.asIdeal := by
            rw [show (1 : OK) = (r : OK) * ((3 * u0 + 1 : ℤ) : OK) + (s : OK) * (p.1 : OK) by
              exact_mod_cast hrs.symm]
            exact v1.asIdeal.add_mem (v1.asIdeal.mul_mem_left _ hm3) (v1.asIdeal.mul_mem_left _ hpv1)
          exact v1.asIdeal.ne_top_iff_one.mp v1.isPrime.ne_top h1
        omega
      have hv1_ne_v0 : v1 ≠ v0 := by
        intro h; rw [h] at hv1_out; linarith [hv0_spec.2]
      -- Helper: any w | p with w(θ - u0) = 0 has even vExp w (u - θ).
      have heven_of_out : ∀ w' : IsDedekindDomain.HeightOneSpectrum OK,
          (p.1 : OK) ∈ w'.asIdeal → vExp w' (θ - (u0 : K)) = 0 →
          Even (vExp w' ((u : K) - θ)) := by
        intro w' hpw' hout_θ
        by_cases hpos : 0 < vExp w' ((u : K) - θ)
        · have hu_ne_u0 : u ≠ (u0 : ℚ) := by
            intro hu_eq; rw [hu_eq] at hpos
            have : vExp w' (((u0 : ℚ) : K) - θ) = vExp w' (θ - (u0 : K)) := by
              rw [show (((u0 : ℚ) : K) - θ) = -(θ - (u0 : K)) by push_cast; ring, vExp_neg]
            rw [this, hout_θ] at hpos; omega
          have hu_out : vExp w' ((u : K) - (u0 : K)) = 0 := by
            have heq_sub : (u : K) - (u0 : K) = (θ - (u0 : K)) + ((u : K) - θ) := by ring
            rw [heq_sub, vExp_add_eq_left w' (fun h => sub_θ_ne_zero (u0 : ℚ) (by push_cast; linear_combination -h))
                (sub_θ_ne_zero u) (by omega), hout_θ]
          exact even_vExp_of_fderiv_unit w' hpr hpw' heq hu_neg
            (fderiv_unit_outside_u0 w' hpr hpw' hf0 hfp0 h3 hu_neg hu_ne_u0 hpos hu_out)
        · have hnn : 0 ≤ vExp w' ((u : K) - θ) :=
            vExp_sub_nonneg_of_padicValRat_nonneg w' hpr hpw' hu_neg (x := θO)
              (fun h0 => sub_θ_ne_zero u (sub_eq_zero.mpr h0.symm))
          have h0 : vExp w' ((u : K) - θ) = 0 := by omega
          rw [h0]; exact Even.zero
      by_cases hv_out : vExp v (θ - (u0 : K)) = 0
      · exact heven_of_out v hpv hv_out
      · -- Now v, v0, v1 are three distinct primes above p!
        have hv_ne_v1 : v ≠ v1 := by intro h; rw [h] at hv_out; exact hv_out hv1_out
        have hsp_p_ne : Ideal.span {(p.1 : OK)} ≠ ⊥ := by
          rw [ne_eq, Ideal.span_singleton_eq_bot]; exact_mod_cast hpr.ne_zero
        let Pset : Finset (IsDedekindDomain.HeightOneSpectrum OK) :=
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p.1 : OK)})).toFinset.attach.image
            (fun ⟨Q, hQ⟩ =>
              let hQpr := UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ)
              ⟨Q, Ideal.isPrime_of_prime hQpr, hQpr.ne_zero⟩)
        have hPset : ∀ x, x ∈ Pset ↔ (p.1 : OK) ∈ x.asIdeal := by
          intro x; constructor
          · intro hx
            obtain ⟨⟨Q, hQ⟩, _, rfl⟩ := Finset.mem_image.mp hx
            have hQmem := Multiset.mem_toFinset.mp hQ
            have hdvd : Q ∣ Ideal.span {(p.1 : OK)} := by
              rw [← Ideal.prod_normalizedFactors_eq_self hsp_p_ne]; exact Multiset.dvd_prod hQmem
            exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hdvd)
          · intro hpx
            have hdvd : x.asIdeal ∣ Ideal.span {(p.1 : OK)} :=
              Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpx)
            rw [← Ideal.prod_normalizedFactors_eq_self hsp_p_ne] at hdvd
            have hmem : x.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p.1 : OK)}) := by
              have hprx : Prime x.asIdeal := Ideal.prime_of_isPrime x.ne_bot x.isPrime
              obtain ⟨Q, hQmem, hQdvd⟩ := hprx.exists_mem_multiset_dvd hdvd
              have hQprime := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQmem
              have hQpr := Ideal.isPrime_of_prime hQprime
              have hQmax := hQpr.isMaximal hQprime.ne_zero
              have hxmax := x.isPrime.isMaximal x.ne_bot
              have heq := (hQmax.eq_of_le hxmax.ne_top (Ideal.dvd_iff_le.mp hQdvd)).symm
              simpa [heq] using hQmem
            refine Finset.mem_image.mpr ⟨⟨x.asIdeal, Multiset.mem_toFinset.mpr hmem⟩, Finset.mem_attach _ _, ?_⟩
            cases x; rfl
        have hv_mem : v ∈ Pset := (hPset v).mpr hpv
        have hv0_mem : v0 ∈ Pset := (hPset v0).mpr hv0_spec.1
        have hv1_mem : v1 ∈ Pset := (hPset v1).mpr hpv1
        letI : Fact p.1.Prime := ⟨hpr⟩
        -- Apply padicValNat_norm_eq_sum to (p : OK) to get sum(f * e) = 3, hence Pset = {v0, v, v1} and all f = 1!
        obtain ⟨f, hf_spec, hsum_p⟩ := padicValNat_norm_eq_sum p.1 hpr Pset hPset
          (a := (p.1 : OK)) (by exact_mod_cast hpr.ne_zero)
        have hnp_val : padicValNat p.1 (Algebra.norm ℤ (p.1 : OK)).natAbs = 3 := by
          rw [show (p.1 : OK) = algebraMap ℤ OK (p.1 : ℤ) by simp, Algebra.norm_algebraMap,
              NumberField.RingOfIntegers.rank, finrank_K, Int.natAbs_pow, Int.natAbs_natCast,
              padicValNat.prime_pow]
        rw [hnp_val] at hsum_p
        have hterm_ge1 : ∀ x ∈ Pset, 1 ≤ f x * (vExp x (p.1 : K)).toNat := by
          intro x hx
          have h1 := (hf_spec x hx).1
          have h2 := (vExp_p_bounds x hpr ((hPset x).mp hx)).1
          have h3' : 1 ≤ (vExp x (p.1 : K)).toNat := by omega
          exact Nat.mul_pos h1 h3'
        have htriple_sub : ({v0, v, v1} : Finset _) ⊆ Pset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard3 : ({v0, v, v1} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hvv0, Ne.symm hv1_ne_v0]),
              Finset.card_insert_of_notMem (by simp [hv_ne_v1]), Finset.card_singleton]
        have hPset_eq : Pset = {v0, v, v1} := by
          have hle : Pset.card ≤ 3 := calc
            Pset.card = ∑ _ ∈ Pset, 1 := by simp
            _ ≤ ∑ x ∈ Pset, f x * (vExp x (p.1 : K)).toNat := Finset.sum_le_sum hterm_ge1
            _ = 3 := hsum_p.symm
          exact (Finset.eq_of_subset_of_card_le htriple_sub (by omega)).symm
        have hf_eq1 : ∀ x ∈ Pset, f x = 1 := by
          intro x hx
          have hall1 : f x * (vExp x (p.1 : K)).toNat = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ f x * (vExp x (p.1 : K)).toNat := by have := hterm_ge1 x hx; omega
            have hsum_gt : 3 < ∑ y ∈ Pset, f y * (vExp y (p.1 : K)).toNat := by
              rw [← Finset.add_sum_erase _ _ hx]
              have hrest : 2 ≤ ∑ y ∈ Pset.erase x, f y * (vExp y (p.1 : K)).toNat := by
                have hc : (Pset.erase x).card = 2 := by
                  rw [Finset.card_erase_of_mem hx, hPset_eq, hcard3]
                calc 2 = ∑ _ ∈ Pset.erase x, 1 := by simp [hc]
                  _ ≤ _ := Finset.sum_le_sum (fun y hy => hterm_ge1 y (Finset.mem_of_mem_erase hy))
              omega
            exact absurd hsum_p (ne_of_lt hsum_gt)
          exact Nat.eq_one_of_mul_eq_one_right hall1
        -- Now apply padicValNat_norm_eq_sum to a = u.num - u.den * θO!
        let a : ℤ := u.num
        let b : ℕ := u.den
        have hndb : ¬ p.1 ∣ b := not_dvd_den_of_padicValRat_nonneg hpr hu_neg
        have hbmul : (u : K) * (b : K) = (a : K) := by
          have := Rat.mul_den_eq_num u; exact_mod_cast this
        have hα_ne : (a : OK) - (b : OK) * θO ≠ 0 := by
          intro h0
          have hK : (a : K) - (b : K) * θ = 0 := by
            have h' : (a : K) - (b : K) * (algebraMap OK K) θO = 0 := by
              simpa [map_sub, map_mul] using congrArg (algebraMap OK K) h0
            change (a : K) - (b : K) * θ = 0 at h'; exact h'
          exact sub_θ_ne_zero u ((mul_eq_zero.mp (show (b : K) * ((u : K) - θ) = 0 by
            linear_combination hK + hbmul)).resolve_left (by exact_mod_cast u.den_nz))
        obtain ⟨f', hf'_spec, hsum_α⟩ := padicValNat_norm_eq_sum p.1 hpr Pset hPset hα_ne
        have hf'_eq1 : ∀ x ∈ Pset, f' x = 1 := by
          intro x hx
          have h1 : Ideal.absNorm x.asIdeal = p.1 ^ f x := (hf_spec x hx).2
          have h2 : Ideal.absNorm x.asIdeal = p.1 ^ f' x := (hf'_spec x hx).2
          have heq_f : f' x = f x := Nat.pow_right_injective hpr.two_le (h2.symm.trans h1)
          rw [heq_f]; exact hf_eq1 x hx
        have hvExp_α : ∀ x ∈ Pset, vExp x (((a : OK) - (b : OK) * θO : OK) : K) = vExp x ((u : K) - θ) := by
          intro x hx
          rw [show (((a : OK) - (b : OK) * θO : OK) : K) = (b : K) * ((u : K) - θ) by
            change (a : K) - (b : K) * θ = (b : K) * ((u : K) - θ); linear_combination -hbmul]
          rw [vExp_mul x (by exact_mod_cast u.den_nz) (sub_θ_ne_zero u),
              vExp_nat_eq_zero_of_not_dvd x hpr ((hPset x).mp hx) hndb, zero_add]
        have hnorm_even : Even (padicValNat p.1 (Algebra.norm ℤ ((a : OK) - (b : OK) * θO)).natAbs) := by
          have hQ : (Algebra.norm ℤ ((a : OK) - (b : OK) * θO) : ℚ) = (b : ℚ) ^ 3 * w ^ 2 := by
            rw [Algebra.coe_norm_int]
            rw [show (((a : OK) - (b : OK) * θO : OK) : K) = (b : K) * ((u : K) - θ) by
              change (a : K) - (b : K) * θ = (b : K) * ((u : K) - θ); linear_combination -hbmul]
            rw [map_mul, show (b : K) = algebraMap ℚ K (b : ℚ) by simp, Algebra.norm_algebraMap,
                finrank_K, norm_sub_θ, ← heq]
          have hwnz : w ≠ 0 := v_ne_zero ((E'_equation_iff u w).mpr heq)
          have hnat : (padicValNat p.1 (Algebra.norm ℤ ((a : OK) - (b : OK) * θO)).natAbs : ℤ) =
              2 * padicValRat p.1 w := by
            have h1 := congrArg (padicValRat p.1) hQ
            rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero 3 (by exact_mod_cast u.den_nz))
                (pow_ne_zero 2 hwnz), padicValRat.pow (b : ℚ), padicValRat.pow w,
                padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hndb] at h1
            simp only [padicValInt, Nat.cast_zero, mul_zero, zero_add] at h1
            push_cast at h1 ⊢
            exact h1
          have : Even ((padicValNat p.1 (Algebra.norm ℤ ((a : OK) - (b : OK) * θO)).natAbs : ℤ)) :=
            ⟨padicValRat p.1 w, by omega⟩
          obtain ⟨k, hk⟩ := this
          exact ⟨k.toNat, by omega⟩
        have hsum3 : (vExp v0 ((u : K) - θ)).toNat + (vExp v ((u : K) - θ)).toNat +
            (vExp v1 ((u : K) - θ)).toNat =
            padicValNat p.1 (Algebra.norm ℤ ((a : OK) - (b : OK) * θO)).natAbs := by
          rw [hsum_α, hPset_eq]
          rw [Finset.sum_insert (by simp [Ne.symm hvv0, Ne.symm hv1_ne_v0]),
              Finset.sum_insert (by simp [hv_ne_v1]), Finset.sum_singleton]
          rw [hf'_eq1 v0 hv0_mem, hf'_eq1 v hv_mem, hf'_eq1 v1 hv1_mem,
              hvExp_α v0 hv0_mem, hvExp_α v hv_mem, hvExp_α v1 hv1_mem]
          simp [add_assoc]
        have hev0 : Even (vExp v0 ((u : K) - θ)).toNat := by
          have hnn := vExp_nonneg_of_OK v0 hα_ne
          rw [hvExp_α v0 hv0_mem] at hnn
          obtain ⟨k, hk⟩ := hvp
          exact ⟨k.toNat, by omega⟩
        have hev1 : Even (vExp v1 ((u : K) - θ)).toNat := by
          have hnn := vExp_nonneg_of_OK v1 hα_ne
          rw [hvExp_α v1 hv1_mem] at hnn
          obtain ⟨k, hk⟩ := heven_of_out v1 hpv1 hv1_out
          exact ⟨k.toNat, by omega⟩
        have hevv_nat : Even (vExp v ((u : K) - θ)).toNat := by
          rw [← hsum3] at hnorm_even
          obtain ⟨k0, hk0⟩ := hev0
          obtain ⟨k1, hk1⟩ := hev1
          obtain ⟨kt, hkt⟩ := hnorm_even
          exact ⟨kt - k0 - k1, by omega⟩
        have hnnv := vExp_nonneg_of_OK v hα_ne
        rw [hvExp_α v hv_mem] at hnnv
        obtain ⟨kv, hkv⟩ := hevv_nat
        exact ⟨(kv : ℤ), by omega⟩

-- The S0-valuation homomorphism ψ : im φ ->+ (S0 -> ZMod 2).
noncomputable def ψ : φ.range →+ (S0 → ZMod 2) where
  toFun q p :=
    Multiplicative.toAdd <|
      QuotientGroup.lift SqK
        { toFun := fun x => Multiplicative.ofAdd (vExp (vpS0 p) (x : K) : ZMod 2)
          map_one' := by
            change (vExp (vpS0 p) (1 : K) : ZMod 2) = 0
            rw [vExp_one, Int.cast_zero]
          map_mul' := fun x y => by
            change Multiplicative.ofAdd (vExp (vpS0 p) ((x : K) * (y : K)) : ZMod 2) =
              Multiplicative.ofAdd ((vExp (vpS0 p) (x : K) : ZMod 2) + (vExp (vpS0 p) (y : K) : ZMod 2))
            rw [vExp_mul _ (Units.ne_zero x) (Units.ne_zero y), Int.cast_add] }
        (by rintro _ ⟨y, rfl⟩
            change Multiplicative.ofAdd (vExp (vpS0 p) ((y : K) ^ 2) : ZMod 2) = 1
            change (vExp (vpS0 p) ((y : K) ^ 2) : ZMod 2) = 0
            rw [vExp_pow _ (Units.ne_zero y)]; push_cast; rw [two_mul]
            exact CharTwo.add_self_eq_zero (vExp (vpS0 p) (y : K) : ZMod 2))
        (Additive.toMul q.1)
  map_zero' := by ext p; simp
  map_add' a b := by
    ext p
    have hm := map_mul
      (QuotientGroup.lift SqK
        { toFun := fun x : Kˣ => Multiplicative.ofAdd (vExp (vpS0 p) (x : K) : ZMod 2)
          map_one' := by
            change (vExp (vpS0 p) (1 : K) : ZMod 2) = 0
            rw [vExp_one, Int.cast_zero]
          map_mul' := fun x y => by
            change Multiplicative.ofAdd (vExp (vpS0 p) ((x : K) * (y : K)) : ZMod 2) =
              Multiplicative.ofAdd ((vExp (vpS0 p) (x : K) : ZMod 2) + (vExp (vpS0 p) (y : K) : ZMod 2))
            rw [vExp_mul _ (Units.ne_zero x) (Units.ne_zero y), Int.cast_add] }
        (by rintro _ ⟨y, rfl⟩
            change (vExp (vpS0 p) ((y : K) ^ 2) : ZMod 2) = 0
            rw [vExp_pow _ (Units.ne_zero y)]; push_cast; rw [two_mul]
            exact CharTwo.add_self_eq_zero (vExp (vpS0 p) (y : K) : ZMod 2)))
      (Additive.toMul a.1) (Additive.toMul b.1)
    exact congrArg Multiplicative.toAdd hm

lemma card_range_ψ_le : Nat.card ψ.range ≤ 64 := by
  calc Nat.card ψ.range
      ≤ Nat.card (S0 → ZMod 2) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 2 ^ S0.card := by simp
    _ = 64 := by rw [card_S0]; norm_num

-- Every element of ker ψ has even valuation at ALL finite primes of OK and positive rational norm.
lemma even_vExp_of_mem_ker_ψ (q : φ.range) (hq : q ∈ ψ.ker) :
    ∃ x : Kˣ, Additive.ofMul (QuotientGroup.mk (s := SqK) x) = q.1 ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum OK, Even (vExp v (x : K))) ∧
      0 < Algebra.norm ℚ (x : K) := by
  obtain ⟨P, hP⟩ := q.2
  cases P with
  | zero =>
    refine ⟨1, ?_, fun v => by simp [vExp_one], by simp⟩
    rw [← hP]; simp [φ, φFun]
  | some u w h =>
    refine ⟨Units.mk0 ((u : K) - θ) (sub_θ_ne_zero u), ?_, ?_, ?_⟩
    · rw [← hP]; rfl
    · intro v
      obtain ⟨p, hp, hpv⟩ := exists_prime_under v
      have heq : w ^ 2 = fQ.eval u := (E'_equation_iff u w).mp h.1
      by_cases hS0 : p ∈ S0
      · have hzero : ψ q ⟨p, hS0⟩ = 0 := by
          have := congrFun (AddMonoidHom.mem_ker.mp hq) ⟨p, hS0⟩; exact this
        have hvp : Even (vExp (vpS0 ⟨p, hS0⟩) ((u : K) - θ)) := by
          have : ((vExp (vpS0 ⟨p, hS0⟩) ((u : K) - θ) : ℤ) : ZMod 2) = 0 := by
            have h1 : ψ q ⟨p, hS0⟩ = ((vExp (vpS0 ⟨p, hS0⟩) ((u : K) - θ) : ℤ) : ZMod 2) := by
              change Multiplicative.toAdd (QuotientGroup.lift SqK _ _ (Additive.toMul q.1)) = _
              rw [show q.1 = φ (WeierstrassCurve.Affine.Point.some u w h) from hP.symm]
              rfl
            exact h1.symm.trans hzero
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this |> fun ⟨k, hk⟩ => ⟨k, by omega⟩
        exact claim_B ⟨p, hS0⟩ v hpv heq hvp
      · exact claim_A hp hS0 v hpv heq
    · change 0 < Algebra.norm ℚ ((u : K) - θ)
      rw [norm_sub_θ, ← (E'_equation_iff u w).mp h.1]
      exact sq_pos_of_ne_zero (v_ne_zero h.1)

-- The ideal-class homomorphism χ : ker ψ ->+ Cl(O_K)[2] and bound |ker ψ| <= 2 * |Cl(O_K)[2]|.
noncomputable def T2 :=
  AddSubgroup.torsionBy (Additive (ClassGroup OK)) 2

private noncomputable def fracSpan (x : Kˣ) : (FractionalIdeal OK⁰ K)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton OK⁰ (x : K)) (by
    rw [FractionalIdeal.spanSingleton_ne_zero_iff]; exact Units.ne_zero x)

private lemma fracSpan_mul (x y : Kˣ) : fracSpan (x * y) = fracSpan x * fracSpan y := by
  apply Units.ext; simp [fracSpan, FractionalIdeal.spanSingleton_mul_spanSingleton]

private noncomputable def sqrtIdeal (x : Kˣ) : FractionalIdeal OK⁰ K :=
  ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum OK, (v.asIdeal : FractionalIdeal OK⁰ K) ^ (vExp v (x : K) / 2)

private lemma sqrtIdeal_finite_support (x : Kˣ) :
    (Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum OK =>
      (v.asIdeal : FractionalIdeal OK⁰ K) ^ (vExp v (x : K) / 2)).Finite := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := OK) (x : K)
  have ha : a ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hab; exact Units.ne_zero x hab.symm
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hfin_a : ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).toFinset : Set (Ideal OK)).Finite :=
    Finset.finite_toSet _
  have hfin_b : ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})).toFinset : Set (Ideal OK)).Finite :=
    Finset.finite_toSet _
  let S : Set (IsDedekindDomain.HeightOneSpectrum OK) :=
    {v | v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) ∨
         v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})}
  have hSfin : S.Finite := by
    have hpre : ((fun v : IsDedekindDomain.HeightOneSpectrum OK => v.asIdeal) ⁻¹'
        (((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).toFinset : Set (Ideal OK)) ∪
         ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})).toFinset : Set (Ideal OK)))).Finite :=
      (hfin_a.union hfin_b).preimage (fun v1 _ v2 _ h => by cases v1; cases v2; congr)
    exact hpre.subset fun v hv => by
      change v.asIdeal ∈ ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).toFinset : Set (Ideal OK)) ∪
        ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})).toFinset : Set (Ideal OK))
      rw [Set.mem_union, Finset.mem_coe, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_toFinset]
      exact hv
  refine hSfin.subset fun v hv => ?_
  by_contra hnot
  simp only [S, Set.mem_setOf_eq, not_or] at hnot
  have hca : Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})) = 0 :=
    Multiset.count_eq_zero.mpr hnot.1
  have hcb : Multiset.count v.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b})) = 0 :=
    Multiset.count_eq_zero.mpr hnot.2
  have hvx : vExp v (x : K) = 0 := by
    have hmul : (x : K) * (b : K) = (a : K) := by
      have hdiv : (a : K) / (b : K) = (x : K) := hab
      rw [← hdiv, div_mul_cancel₀ _ (by exact_mod_cast hb0)]
    have h1 := congrArg (vExp v) hmul
    rw [vExp_mul v (Units.ne_zero x) (by exact_mod_cast hb0),
        vExp_eq_count_factors v ha, vExp_eq_count_factors v hb0, hca, hcb] at h1
    omega
  exact hv (by simp [hvx])

private lemma sqrtIdeal_unit (x : Kˣ) : IsUnit (sqrtIdeal x) := by
  unfold sqrtIdeal
  have hfin := sqrtIdeal_finite_support x
  rw [finprod_eq_prod _ hfin]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun v _ => ?_
  exact isUnit_iff_ne_zero.mpr (zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))

private lemma finprod_vExp_eq_spanSingleton (x : Kˣ) :
    ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum OK, (v.asIdeal : FractionalIdeal OK⁰ K) ^ vExp v (x : K) =
      FractionalIdeal.spanSingleton OK⁰ (x : K) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq OK⁰ (x : K)
  have hn : n ≠ 0 := by
    intro h0; rw [h0, IsLocalization.mk'_zero] at hnd; exact Units.ne_zero x hnd.symm
  have hd : (d : OK) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hsp_n : Ideal.span {n} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hn
  have hsp_d : Ideal.span {(d : OK)} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hd
  have hx_mul : (x : K) * ((d : OK) : K) = (n : K) := by
    rw [← hnd, IsFractionRing.mk'_eq_div, div_mul_cancel₀ _
      (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective OK K) d.2)]
  have hexp : ∀ v : IsDedekindDomain.HeightOneSpectrum OK,
      vExp v (x : K) =
        ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {n} : Ideal OK)).factors : ℤ) -
        ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(d : OK)} : Ideal OK)).factors : ℤ) := by
    intro v
    have h1 := congrArg (vExp v) hx_mul
    rw [vExp_mul v (Units.ne_zero x) (by exact_mod_cast hd),
        vExp_eq_count_factors v hn, vExp_eq_count_factors v hd,
        ← Ideal.count_associates_factors_eq hsp_n v.isPrime v.ne_bot,
        ← Ideal.count_associates_factors_eq hsp_d v.isPrime v.ne_bot] at h1
    omega
  simp_rw [hexp]
  rw [← hnd]
  exact FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction hn d

private lemma sqrtIdeal_sq (x : Kˣ) (heven : ∀ v : IsDedekindDomain.HeightOneSpectrum OK, Even (vExp v (x : K))) :
    sqrtIdeal x ^ 2 = FractionalIdeal.spanSingleton OK⁰ (x : K) := by
  have hfin := sqrtIdeal_finite_support x
  have hsq : sqrtIdeal x ^ 2 =
      ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum OK, (v.asIdeal : FractionalIdeal OK⁰ K) ^ vExp v (x : K) := by
    unfold sqrtIdeal
    rw [finprod_eq_prod _ hfin, ← Finset.prod_pow]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by
      intro v hv
      rw [Finset.mem_coe, hfin.mem_toFinset]
      intro h0
      apply hv
      obtain ⟨k, hk⟩ := heven v
      have : vExp v (x : K) / 2 = k := by omega
      dsimp only at h0 ⊢
      rw [this] at h0
      rw [hk, show k + k = k * 2 by ring, zpow_mul, h0, one_zpow])]
    refine Finset.prod_congr rfl fun v _ => ?_
    obtain ⟨k, hk⟩ := heven v
    rw [← zpow_natCast, ← zpow_mul]
    congr 1; omega
  rw [hsq]
  exact finprod_vExp_eq_spanSingleton x

private lemma sqrtIdeal_mul (x y : Kˣ)
    (hx : ∀ v, Even (vExp v (x : K))) (hy : ∀ v, Even (vExp v (y : K))) :
    sqrtIdeal (x * y) = sqrtIdeal x * sqrtIdeal y := by
  have hfx := sqrtIdeal_finite_support x
  have hfy := sqrtIdeal_finite_support y
  have hfxy := sqrtIdeal_finite_support (x * y)
  let s := hfx.toFinset ∪ hfy.toFinset
  unfold sqrtIdeal
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s) (by
        intro v hv
        simp only [s, Finset.coe_union, Set.mem_union, Finset.mem_coe, hfx.mem_toFinset, hfy.mem_toFinset]
        by_contra hnot
        simp only [not_or] at hnot
        have h1 : (v.asIdeal : FractionalIdeal OK⁰ K) ^ (vExp v (x : K) / 2) = 1 :=
          by_contra fun hn => hnot.1 hn
        have h2 : (v.asIdeal : FractionalIdeal OK⁰ K) ^ (vExp v (y : K) / 2) = 1 :=
          by_contra fun hn => hnot.2 hn
        apply hv
        obtain ⟨kx, hkx⟩ := hx v
        obtain ⟨ky, hky⟩ := hy v
        have : vExp v ((x * y : Kˣ) : K) / 2 = vExp v (x : K) / 2 + vExp v (y : K) / 2 := by
          rw [Units.val_mul, vExp_mul v (Units.ne_zero x) (Units.ne_zero y)]; omega
        dsimp only
        rw [this, zpow_add₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot), h1, h2, mul_one]),
      finprod_eq_prod_of_mulSupport_subset _ (s := s) (by
        intro v hv; exact Finset.mem_union_left _ (hfx.mem_toFinset.mpr hv)),
      finprod_eq_prod_of_mulSupport_subset _ (s := s) (by
        intro v hv; exact Finset.mem_union_right _ (hfy.mem_toFinset.mpr hv)),
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨kx, hkx⟩ := hx v
  obtain ⟨ky, hky⟩ := hy v
  have : vExp v ((x * y : Kˣ) : K) / 2 = vExp v (x : K) / 2 + vExp v (y : K) / 2 := by
    rw [Units.val_mul, vExp_mul v (Units.ne_zero x) (Units.ne_zero y)]; omega
  rw [this, zpow_add₀ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)]

private lemma sqrtIdeal_sq_elem (y : Kˣ) :
    sqrtIdeal (y ^ 2) = FractionalIdeal.spanSingleton OK⁰ (y : K) := by
  unfold sqrtIdeal
  have heq : ∀ v : IsDedekindDomain.HeightOneSpectrum OK, vExp v ((y ^ 2 : Kˣ) : K) / 2 = vExp v (y : K) := by
    intro v; rw [Units.val_pow_eq_pow_val, vExp_pow v (Units.ne_zero y)]; omega
  simp_rw [heq]
  exact finprod_vExp_eq_spanSingleton y

private lemma finite_of_finite_quot {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    [Finite H] [Finite (G ⧸ H)] : Finite G := by
  let f : G → (G ⧸ H) × H := fun g =>
    (QuotientAddGroup.mk g,
      ⟨g - Quotient.out (QuotientAddGroup.mk (s := H) g), by
        have h : QuotientAddGroup.mk (s := H) (Quotient.out (QuotientAddGroup.mk (s := H) g)) =
            QuotientAddGroup.mk (s := H) g :=
          Quotient.out_eq (QuotientAddGroup.mk (s := H) g)
        have hmem := QuotientAddGroup.eq.mp h
        simpa [sub_eq_add_neg, add_comm] using hmem⟩)
  refine Finite.of_injective f fun g1 g2 h => ?_
  have h1 : QuotientAddGroup.mk (s := H) g1 = QuotientAddGroup.mk (s := H) g2 :=
    congrArg Prod.fst h
  have h2 : g1 - Quotient.out (QuotientAddGroup.mk (s := H) g1) =
      g2 - Quotient.out (QuotientAddGroup.mk (s := H) g2) :=
    congrArg (fun p => p.2.1) h
  rw [h1] at h2
  exact sub_left_inj.mp h2

private lemma classGroup_mk_eq_one_iff (I : (FractionalIdeal OK⁰ K)ˣ) :
    ClassGroup.mk K I = 1 ↔
      ∃ β : Kˣ, FractionalIdeal.spanSingleton OK⁰ (β : K) = (I : FractionalIdeal OK⁰ K) := by
  rw [← (ClassGroup.equiv K).injective.eq_iff, map_one, ClassGroup.equiv_mk,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  simp only [MonoidHom.mem_range, toPrincipalIdeal_eq_iff]
  have hI : (Units.mapEquiv (FractionalIdeal.canonicalEquiv OK⁰ K K).toMulEquiv I : (FractionalIdeal OK⁰ K)ˣ) = I := by
    apply Units.ext
    change FractionalIdeal.canonicalEquiv OK⁰ K K I = I
    rw [FractionalIdeal.canonicalEquiv_self]
    rfl
  simpa [hI] using Iff.rfl

lemma card_ker_ψ_le :
    Finite ψ.ker ∧ Nat.card ψ.ker ≤ 2 * Nat.card T2 := by
  let Kev : Subgroup Kˣ :=
    { carrier := {x | ∀ v : IsDedekindDomain.HeightOneSpectrum OK, Even (vExp v (x : K))}
      one_mem' := fun v => by simp [vExp_one]
      mul_mem' := fun {a b} ha hb v => by
        rw [Units.val_mul, vExp_mul v (Units.ne_zero a) (Units.ne_zero b)]
        exact (ha v).add (hb v)
      inv_mem' := fun {a} ha v => by
        have h1 := vExp_mul v (Units.ne_zero a) (Units.ne_zero a⁻¹)
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, vExp_one] at h1
        obtain ⟨k, hk⟩ := ha v
        exact ⟨-k, by omega⟩ }
  let χAux : Kev →* ClassGroup OK :=
    { toFun := fun x => ClassGroup.mk K (sqrtIdeal_unit x.1).unit
      map_one' := by
        rw [classGroup_mk_eq_one_iff]
        refine ⟨1, ?_⟩
        change FractionalIdeal.spanSingleton OK⁰ (1 : K) = sqrtIdeal 1
        have h1 := sqrtIdeal_sq_elem 1
        simpa using h1.symm
      map_mul' := fun a b => by
        rw [← map_mul]
        congr 1; apply Units.ext
        exact sqrtIdeal_mul a.1 b.1 a.2 b.2 }
  have hχAux_sq_one : ∀ y : Kˣ, χAux ⟨y ^ 2, fun v => by
      rw [Units.val_pow_eq_pow_val, vExp_pow v (Units.ne_zero y)]
      exact ⟨vExp v (y : K), by push_cast; ring⟩⟩ = 1 := by
    intro y
    change ClassGroup.mk K (sqrtIdeal_unit (y ^ 2)).unit = 1
    rw [classGroup_mk_eq_one_iff]
    refine ⟨y, ?_⟩
    exact (sqrtIdeal_sq_elem y).symm
  have hχAux_tors : ∀ x : Kev, χAux x ^ 2 = 1 := by
    intro x
    rw [← map_pow]
    change ClassGroup.mk K (sqrtIdeal_unit (x.1 ^ 2)).unit = 1
    rw [classGroup_mk_eq_one_iff]
    refine ⟨x.1, ?_⟩
    change FractionalIdeal.spanSingleton OK⁰ (x.1 : K) = sqrtIdeal (x.1 ^ 2)
    exact (sqrtIdeal_sq_elem x.1).symm
  -- Lift χAux to χ : ψ.ker →+ T2.
  let χFun : ψ.ker → T2 := fun q =>
    let x := (even_vExp_of_mem_ker_ψ q.1 q.2).choose
    let hx := (even_vExp_of_mem_ker_ψ q.1 q.2).choose_spec.2.1
    ⟨Additive.ofMul (χAux ⟨x, hx⟩), by
      change (2 : ℤ) • Additive.ofMul (χAux ⟨x, hx⟩) = 0
      rw [two_zsmul]
      change χAux ⟨x, hx⟩ * χAux ⟨x, hx⟩ = 1
      rw [← sq]; exact hχAux_tors ⟨x, hx⟩⟩
  have hχ_eq : ∀ (q : ψ.ker) (x : Kˣ) (hx : ∀ v, Even (vExp v (x : K))),
      Additive.ofMul (QuotientGroup.mk (s := SqK) x) = q.1.1 →
      (χFun q : Additive (ClassGroup OK)) = Additive.ofMul (χAux ⟨x, hx⟩) := by
    intro q x hx hq
    dsimp only [χFun]
    set x0 := (even_vExp_of_mem_ker_ψ q.1 q.2).choose
    set hx0 := (even_vExp_of_mem_ker_ψ q.1 q.2).choose_spec.2.1
    have hq0 := (even_vExp_of_mem_ker_ψ q.1 q.2).choose_spec.1
    have hrel : QuotientGroup.mk (s := SqK) (x0 * x⁻¹) = 1 := by
      have hm : QuotientGroup.mk (s := SqK) (x0 * x⁻¹) =
          QuotientGroup.mk (s := SqK) x0 * (QuotientGroup.mk (s := SqK) x)⁻¹ := rfl
      rw [hm]
      have : QuotientGroup.mk (s := SqK) x0 = QuotientGroup.mk x := hq0.trans hq.symm
      rw [this, mul_inv_cancel]
    rw [QuotientGroup.eq_one_iff] at hrel
    obtain ⟨y, hy⟩ := hrel
    have hmul : x0 = y ^ 2 * x := by
      have : y ^ 2 = x0 * x⁻¹ := hy
      calc x0 = (x0 * x⁻¹) * x := by simp
        _ = y ^ 2 * x := by rw [← this]
    change χAux ⟨x0, hx0⟩ = χAux ⟨x, hx⟩
    have : (⟨x0, hx0⟩ : Kev) = ⟨y ^ 2, fun v => by
        rw [Units.val_pow_eq_pow_val, vExp_pow v (Units.ne_zero y)]
        exact ⟨vExp v (y : K), by push_cast; ring⟩⟩ * ⟨x, hx⟩ := Subtype.ext hmul
    rw [this, map_mul, hχAux_sq_one y, one_mul]
  let χ : ψ.ker →+ T2 :=
    { toFun := χFun
      map_zero' := by
        apply Subtype.ext
        exact (hχ_eq 0 1 (fun v => by simp [vExp_one]) rfl).trans (by
          change Additive.ofMul (χAux 1) = 0
          rw [map_one]; rfl)
      map_add' := fun q1 q2 => by
        apply Subtype.ext
        obtain ⟨x1, hx1q, hx1e, _⟩ := even_vExp_of_mem_ker_ψ q1.1 q1.2
        obtain ⟨x2, hx2q, hx2e, _⟩ := even_vExp_of_mem_ker_ψ q2.1 q2.2
        have h12e : ∀ v, Even (vExp v ((x1 * x2 : Kˣ) : K)) := fun v => by
          rw [Units.val_mul, vExp_mul v (Units.ne_zero x1) (Units.ne_zero x2)]
          exact (hx1e v).add (hx2e v)
        have h12q : Additive.ofMul (QuotientGroup.mk (s := SqK) (x1 * x2)) = (q1 + q2).1.1 := by
          change QuotientGroup.mk x1 * QuotientGroup.mk x2 = q1.1.1 + q2.1.1
          rw [show QuotientGroup.mk (s := SqK) x1 = Additive.toMul q1.1.1 from hx1q,
              show QuotientGroup.mk (s := SqK) x2 = Additive.toMul q2.1.1 from hx2q]
          rfl
        rw [hχ_eq (q1 + q2) (x1 * x2) h12e h12q, AddSubgroup.coe_add,
            hχ_eq q1 x1 hx1e hx1q, hχ_eq q2 x2 hx2e hx2q]
        change χAux (⟨x1, hx1e⟩ * ⟨x2, hx2e⟩) = χAux ⟨x1, hx1e⟩ * χAux ⟨x2, hx2e⟩
        exact map_mul χAux _ _ }
  -- Show χ.ker embeds into UPlus / SqOK, which has cardinality at most 2.
  let ι : (UPlus ⧸ (SqOK.subgroupOf UPlus)) →* Q2 :=
    QuotientGroup.lift (SqOK.subgroupOf UPlus)
      ((QuotientGroup.mk' SqK).comp ((Units.map (algebraMap OK K).toMonoidHom).comp UPlus.subtype))
      (by rintro ⟨u, hu⟩ ⟨v, hv⟩
          change QuotientGroup.mk (Units.map (algebraMap OK K).toMonoidHom u) = 1
          rw [QuotientGroup.eq_one_iff]
          refine ⟨Units.map (algebraMap OK K).toMonoidHom v, ?_⟩
          have : v ^ 2 = u := hv
          change (Units.map (algebraMap OK K).toMonoidHom v) ^ 2 =
            Units.map (algebraMap OK K).toMonoidHom u
          rw [← map_pow, this])
  have hker_inj : ∀ q : χ.ker, Additive.toMul q.1.1.1 ∈ ι.range := by
    intro q
    obtain ⟨x, hxq, hxe, hxn⟩ := even_vExp_of_mem_ker_ψ q.1.1 q.1.2
    have hχ0 : χAux ⟨x, hxe⟩ = 1 := by
      have h := hχ_eq q.1 x hxe hxq
      have hz : ((χ q.1 : T2) : Additive (ClassGroup OK)) = 0 := by
        have := AddMonoidHom.mem_ker.mp q.2; simp [this]
      change ((χ q.1 : T2) : Additive (ClassGroup OK)) = Additive.ofMul (χAux ⟨x, hxe⟩) at h
      rw [hz] at h
      exact h.symm
    change ClassGroup.mk K (sqrtIdeal_unit x).unit = 1 at hχ0
    rw [classGroup_mk_eq_one_iff] at hχ0
    obtain ⟨β, hβ⟩ := hχ0
    have hsq_eq : FractionalIdeal.spanSingleton OK⁰ ((x * β⁻¹ ^ 2 : Kˣ) : K) = 1 := by
      have hβ' : FractionalIdeal.spanSingleton OK⁰ (β : K) = sqrtIdeal x := hβ
      have h1 : FractionalIdeal.spanSingleton OK⁰ (x : K) =
          FractionalIdeal.spanSingleton OK⁰ ((β : K) ^ 2) := by
        rw [← sqrtIdeal_sq x hxe, ← hβ', FractionalIdeal.spanSingleton_pow]
      have h2 := congrArg (fun I => I * FractionalIdeal.spanSingleton OK⁰ ((β⁻¹ : Kˣ) : K) ^ 2) h1
      simpa [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_pow, mul_assoc] using h2
    have hunit_mem : ∃ u : OKˣ, Units.map (algebraMap OK K).toMonoidHom u = x * β⁻¹ ^ 2 := by
      have h1 : FractionalIdeal.spanSingleton OK⁰ ((x * β⁻¹ ^ 2 : Kˣ) : K) =
          FractionalIdeal.spanSingleton OK⁰ (1 : K) := by
        simpa [FractionalIdeal.spanSingleton_one] using hsq_eq
      obtain ⟨z, hz⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h1
      refine ⟨z⁻¹, ?_⟩
      apply Units.ext
      change algebraMap OK K (z⁻¹ : OKˣ) = ((x * β⁻¹ ^ 2 : Kˣ) : K)
      have hz' : algebraMap OK K (z : OK) * ((x * β⁻¹ ^ 2 : Kˣ) : K) = 1 := by
        simpa [Units.smul_def, Algebra.smul_def] using hz
      have hmul : algebraMap OK K (z : OK) * algebraMap OK K ((z⁻¹ : OKˣ) : OK) = 1 := by
        rw [← map_mul]; simp
      have hzne : algebraMap OK K (z : OK) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      exact mul_left_cancel₀ hzne (hmul.trans hz'.symm)
    obtain ⟨u, hu⟩ := hunit_mem
    have hu_norm : u ∈ UPlus := by
      change Algebra.norm ℤ (u : OK) = 1
      have hQ : (Algebra.norm ℤ (u : OK) : ℚ) > 0 := by
        rw [Algebra.coe_norm_int]
        have hv : ((u : OK) : K) = (x : K) * ((β⁻¹ : Kˣ) : K) ^ 2 := by
          simpa using congrArg Units.val hu
        rw [hv, map_mul, map_pow]
        have hβne : Algebra.norm ℚ ((β⁻¹ : Kˣ) : K) ≠ 0 := by
          intro hz
          have hmul := map_mul (Algebra.norm ℚ) ((β : Kˣ) : K) ((β⁻¹ : Kˣ) : K)
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, hz, mul_zero] at hmul
          exact one_ne_zero hmul
        exact mul_pos hxn (sq_pos_of_ne_zero hβne)
      rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h1 | h1
      · exact h1
      · rw [h1] at hQ; norm_num at hQ
    refine ⟨QuotientGroup.mk ⟨u, hu_norm⟩, ?_⟩
    change QuotientGroup.mk (Units.map (algebraMap OK K).toMonoidHom u) = Additive.toMul q.1.1.1
    rw [hu, ← hxq]
    change QuotientGroup.mk (x * β⁻¹ ^ 2) = QuotientGroup.mk x
    have hrel : QuotientGroup.mk (s := SqK) (x * β⁻¹ ^ 2 * x⁻¹) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact ⟨β⁻¹, by simp [mul_comm, mul_left_comm, mul_assoc]⟩
    exact eq_of_mul_inv_eq_one (by simpa [map_mul, map_inv] using hrel)
  obtain ⟨hU_fin, hU_le⟩ := finite_and_card_UPlus_quot_sq_le_two
  haveI : Finite (UPlus ⧸ (SqOK.subgroupOf UPlus)) := hU_fin
  haveI : Finite ι.range := Set.finite_range ι
  let emb : χ.ker → ι.range := fun q => ⟨Additive.toMul q.1.1.1, hker_inj q⟩
  have hemb : Function.Injective emb := by
    intro q1 q2 h
    have hv : Additive.toMul q1.1.1.1 = Additive.toMul q2.1.1.1 :=
      congrArg (Subtype.val : ι.range → Q2) h
    have hv' : q1.1.1.1 = q2.1.1.1 := congrArg Additive.ofMul hv
    exact Subtype.ext (Subtype.ext (Subtype.ext hv'))
  have hker_card : Nat.card χ.ker ≤ 2 := by
    calc Nat.card χ.ker
        ≤ Nat.card ι.range := Nat.card_le_card_of_injective emb hemb
      _ ≤ Nat.card (UPlus ⧸ (SqOK.subgroupOf UPlus)) :=
          Nat.card_le_card_of_surjective ι.rangeRestrict ι.rangeRestrict_surjective
      _ ≤ 2 := hU_le
  haveI : Finite χ.ker := Finite.of_injective emb hemb
  haveI : Finite T2 := inferInstance
  haveI : Finite χ.range := Finite.of_injective Subtype.val Subtype.val_injective
  haveI : Finite (ψ.ker ⧸ χ.ker) :=
    Finite.of_equiv χ.range (QuotientAddGroup.quotientKerEquivRange χ).symm.toEquiv
  haveI : Finite ψ.ker := finite_of_finite_quot χ.ker
  refine ⟨inferInstance, ?_⟩
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup χ.ker
  have h2 : Nat.card (ψ.ker ⧸ χ.ker) = Nat.card χ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange χ).toEquiv
  rw [h2] at h1
  rw [h1, mul_comm]
  exact Nat.mul_le_mul hker_card (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

lemma card_quot_two_le :
    letI : Module (ZMod 2) T2 := AddSubgroup.torsionBy.zmodModule
    Finite (E'.Point ⧸ (nsmulAddMonoidHom 2 : E'.Point →+ E'.Point).range) ∧
    Nat.card (E'.Point ⧸ (nsmulAddMonoidHom 2 : E'.Point →+ E'.Point).range) ≤
      2 ^ (Module.finrank (ZMod 2) T2 + 7) := by
  letI : Module (ZMod 2) T2 := AddSubgroup.torsionBy.zmodModule
  have hker_eq : (nsmulAddMonoidHom 2 : E'.Point →+ E'.Point).range = φ.ker := by
    ext P
    constructor
    · rintro ⟨Q, rfl⟩
      change φ (2 • Q) = 0
      rw [map_nsmul, two_nsmul]
      change (φFun Q) * (φFun Q) = 1
      exact Q2_mul_self _
    · exact mem_range_two_of_mem_ker_φ P
  have hqequiv : (E'.Point ⧸ (nsmulAddMonoidHom 2 : E'.Point →+ E'.Point).range) ≃+ φ.range := by
    rw [hker_eq]
    exact QuotientAddGroup.quotientKerEquivRange φ
  haveI : Finite T2 := inferInstance
  have hT2_card : Nat.card T2 = 2 ^ Module.finrank (ZMod 2) T2 := by
    haveI : Fintype T2 := Fintype.ofFinite _
    haveI : Module.Finite (ZMod 2) T2 := inferInstance
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2) (V := T2)]
    simp
  obtain ⟨hkerψ_fin, hkerψ_le⟩ := card_ker_ψ_le
  haveI : Finite ψ.ker := hkerψ_fin
  have hrangeψ_fin : Finite ψ.range := by
    exact Set.finite_univ_iff.mp (Set.toFinite (Set.univ : Set (S0 → ZMod 2)) |> fun _ =>
      Finite.of_injective Subtype.val Subtype.val_injective |> Set.finite_univ_iff.mpr)
  have hφr_card : Nat.card φ.range = Nat.card ψ.ker * Nat.card ψ.range := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
    have h2 : Nat.card (φ.range ⧸ ψ.ker) = Nat.card ψ.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
    rw [h2, mul_comm] at h1
    exact h1
  have hφr_fin : Finite φ.range := by
    haveI := hkerψ_fin
    haveI := hrangeψ_fin
    have hqfin : Finite (φ.range ⧸ ψ.ker) :=
      Finite.of_equiv ψ.range (QuotientAddGroup.quotientKerEquivRange ψ).symm.toEquiv
    exact finite_of_finite_quot ψ.ker
  refine ⟨Finite.of_equiv φ.range hqequiv.symm.toEquiv, ?_⟩
  rw [Nat.card_congr hqequiv.toEquiv, hφr_card]
  calc Nat.card ψ.ker * Nat.card ψ.range
      ≤ (2 * Nat.card T2) * 64 := Nat.mul_le_mul hkerψ_le card_range_ψ_le
    _ = Nat.card T2 * 2 ^ 7 := by ring
    _ = 2 ^ (Module.finrank (ZMod 2) T2 + 7) := by rw [hT2_card, pow_add]

end EK29H2

theorem OMA.solution : OMA.R_EllipticCurveRank_WeierstrassCurve_rank_elkiesKlagsbrun29_R1_H2_R1.H2 := by
  unfold OMA.R_EllipticCurveRank_WeierstrassCurve_rank_elkiesKlagsbrun29_R1_H2_R1.H2
  dsimp only
  letI : Fact (Irreducible EK29H2.fQ) := EK29H2.factIrredQ
  letI : Module (ZMod 2) EK29H2.T2 := AddSubgroup.torsionBy.zmodModule
  have ⟨hfinQ, hcardQ⟩ := EK29H2.card_quot_two_le
  haveI : Module.Finite ℤ EK29H2.E'.Point :=
    EK29Height.finite_of_finite_quot_two EK29H2.E' hfinQ
  have hpow : 2 ^ Module.finrank ℤ EK29H2.E'.Point ≤
      2 ^ (Module.finrank (ZMod 2) EK29H2.T2 + 7) :=
    (EK29Height.two_pow_finrank_le_card_quot_two EK29H2.E'.Point).trans hcardQ
  have hle : Module.finrank ℤ EK29H2.E'.Point ≤ Module.finrank (ZMod 2) EK29H2.T2 + 7 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hrank_eq : Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.Point =
      Module.finrank ℤ EK29H2.E'.Point :=
    EK29H2.pointEquiv.toIntLinearEquiv.finrank_eq
  rw [hrank_eq]
  exact hle
