import OMAReductions.R_oeis_a394957_R1_H2_R2_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

-- Source: https://oeis.org/A394957 (Felix Huber)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/264524 (@neurofoo)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a394957.R1.H2.R2.H1.R1.H2.lean (@mikkolaaks0)
/-!
Proof of H4 of reduction oeis-a394957.R1.H2.R2.H1.R1: both sextic equations
(6, 1, 4) and (6, 2, 3) have no integer roots in 1000 < y, 3*y + 2 < x < 18*(y + 6).
For each sextic (quintic in x):
1. A degree-8 Runge certificate modulo u^9 (u = y + 19 or y + 23), verified via a
   certified bivariate polynomial engine, bounds y <= 3*10^54 (case 1) and y <= 9*10^58 (case 2).
2. A rational-line Horner-interval cover with univariate modular Horner pre-filtering
   (mod 10007, exact fallback) excludes all integer roots on 1001 <= y <= B.
-/

namespace OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H4

private structure Params where
  d1 : ℤ
  d0 : ℤ
  a2 : ℤ
  a1 : ℤ
  a0 : ℤ
  b3 : ℤ
  b2 : ℤ
  b1 : ℤ
  b0 : ℤ
  c4 : ℤ
  c3 : ℤ
  c2 : ℤ
  c1 : ℤ
  c0 : ℤ
  e5 : ℤ
  e4 : ℤ
  e3 : ℤ
  e2 : ℤ
  e1 : ℤ
  e0 : ℤ
  g6 : ℤ
  g5 : ℤ
  g4 : ℤ
  g3 : ℤ
  g2 : ℤ
  g1 : ℤ
  g0 : ℤ

private structure Row where
  U : ℤ
  V : ℤ
  p : ℤ
  q : ℤ
  L : ℤ
  R : ℤ
  inv : ℤ
  mul : ℤ
  H : ℕ

private def D (s : Params) (u : ℤ) := s.d1*u + s.d0
private def A (s : Params) (u : ℤ) := s.a2*u^2 + s.a1*u + s.a0
private def B (s : Params) (u : ℤ) := s.b3*u^3 + s.b2*u^2 + s.b1*u + s.b0
private def C (s : Params) (u : ℤ) := s.c4*u^4 + s.c3*u^3 + s.c2*u^2 + s.c1*u + s.c0
private def E (s : Params) (u : ℤ) := s.e5*u^5 + s.e4*u^4 + s.e3*u^3 + s.e2*u^2 + s.e1*u + s.e0
private def G (s : Params) (u : ℤ) := s.g6*u^6 + s.g5*u^5 + s.g4*u^4 + s.g3*u^3 + s.g2*u^2 + s.g1*u + s.g0

private def F (s : Params) (u x q : ℤ) :=
  -(D s u)*x^5 + A s u*x^4*q + B s u*x^3*q^2 + C s u*x^2*q^3 + E s u*x*q^4 + G s u*q^5

private def coeff (s : Params) (p q w : ℤ) : List ℤ :=
  let q2 := q*q; let q3 := q2*q; let q4 := q3*q; let q5 := q4*q
  let p2 := p*p; let p3 := p2*p; let p4 := p3*p; let p5 := p4*p
  let w2 := w*w; let w3 := w2*w; let w4 := w3*w; let w5 := w4*w
  [ -s.d1*p5 + s.a2*p4*q + s.b3*p3*q2 + s.c4*p2*q3 + s.e5*p*q4 + s.g6*q5,
    -5*s.d1*p4*w - s.d0*p5 + (4*s.a2*p3*w + s.a1*p4)*q + (3*s.b3*p2*w + s.b2*p3)*q2
      + (2*s.c4*p*w + s.c3*p2)*q3 + (s.e5*w + s.e4*p)*q4 + s.g5*q5,
    -10*s.d1*p3*w2 - 5*s.d0*p4*w + (6*s.a2*p2*w2 + 4*s.a1*p3*w + s.a0*p4)*q
      + (3*s.b3*p*w2 + 3*s.b2*p2*w + s.b1*p3)*q2 + (s.c4*w2 + 2*s.c3*p*w + s.c2*p2)*q3
      + (s.e4*w + s.e3*p)*q4 + s.g4*q5,
    -10*s.d1*p2*w3 - 10*s.d0*p3*w2 + (4*s.a2*p*w3 + 6*s.a1*p2*w2 + 4*s.a0*p3*w)*q
      + (s.b3*w3 + 3*s.b2*p*w2 + 3*s.b1*p2*w + s.b0*p3)*q2
      + (s.c3*w2 + 2*s.c2*p*w + s.c1*p2)*q3 + (s.e3*w + s.e2*p)*q4 + s.g3*q5,
    -5*s.d1*p*w4 - 10*s.d0*p2*w3 + (s.a2*w4 + 4*s.a1*p*w3 + 6*s.a0*p2*w2)*q
      + (s.b2*w3 + 3*s.b1*p*w2 + 3*s.b0*p2*w)*q2
      + (s.c2*w2 + 2*s.c1*p*w + s.c0*p2)*q3 + (s.e2*w + s.e1*p)*q4 + s.g2*q5,
    -s.d1*w5 - 5*s.d0*p*w4 + (s.a1*w4 + 4*s.a0*p*w3)*q
      + (s.b1*w3 + 3*s.b0*p*w2)*q2 + (s.c1*w2 + 2*s.c0*p*w)*q3
      + (s.e1*w + s.e0*p)*q4 + s.g1*q5,
    -s.d0*w5 + s.a0*w4*q + s.b0*w3*q2 + s.c0*w2*q3 + s.e0*w*q4 + s.g0*q5 ]

private def shift (U : ℤ) : List ℤ → List ℤ
  | [a, b, c, d, e, f, g] =>
    [a,
     6*a*U + b,
     (15*a*U + 5*b)*U + c,
     ((20*a*U + 10*b)*U + 4*c)*U + d,
     (((15*a*U + 10*b)*U + 6*c)*U + 3*d)*U + e,
     ((((6*a*U + 5*b)*U + 4*c)*U + 3*d)*U + 2*e)*U + f,
     (((((a*U + b)*U + c)*U + d)*U + e)*U + f)*U + g]
  | _ => []

private def lower (r : Row) (sg : ℤ) (cs : List ℤ) : ℤ :=
  (shift r.U cs).foldl (fun v c => sg*c + min 0 (v*(r.V-r.U))) 0

private def allNat : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allNat k f

private def horner7Mod (n6 n5 n4 n3 n2 n1 n0 u m : ℕ) : ℕ :=
  ((((((n6 * u + n5) * u + n4) * u + n3) * u + n2) * u + n1) * u + n0) % m

private def test (s : Params) (r : Row) : Bool :=
  let m : ℕ := 10007
  let mz : ℤ := 10007
  let q1 := (r.q % mz).toNat
  allNat (r.R - r.L - 1).toNat fun j =>
    let w := r.L + 1 + (j : ℤ)
    let start := r.U + (r.inv * w - r.U) % r.q
    let s1 := (start % mz).toNat
    match coeff s r.p r.q w with
    | [c6, c5, c4, c3, c2, c1, c0] =>
      let n6 := (c6 % mz).toNat
      let n5 := (c5 % mz).toNat
      let n4 := (c4 % mz).toNat
      let n3 := (c3 % mz).toNat
      let n2 := (c2 % mz).toNat
      let n1 := (c1 % mz).toNat
      let n0 := (c0 % mz).toNat
      allNat r.H fun k =>
        let um := (s1 + q1 * k) % m
        Nat.blt 0 (horner7Mod n6 n5 n4 n3 n2 n1 n0 um m) ||
        let u := start + r.q * (k : ℤ)
        decide (F s u (r.p * u + w) r.q ≠ 0)
    | _ => false

private def verify (s : Params) (r : Row) : Bool :=
  decide (2*r.q ≤ r.p ∧ 0 < r.q ∧ 2*r.q*r.U ≤ r.p*r.U+r.L ∧ 2*r.q*r.U ≤ r.p*r.U+r.R ∧
          r.p*r.inv+1 = r.q*r.mul ∧ r.V ≤ r.U + r.q*(r.H : ℤ) ∧
          0 < lower r 1 (coeff s r.p r.q r.L) ∧
          0 < lower r (-1) (coeff s r.p r.q r.R)) && test s r

private def cover (s : Params) (bound lo : ℤ) : List Row → Bool
  | [] => decide (bound < lo)
  | r :: rs => decide (lo = r.U) && verify s r && cover s bound r.V rs

private lemma allNat_spec (n : ℕ) (f : ℕ → Bool) (h : allNat n f = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allNat, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

private lemma horner (r : Row) (sg u : ℤ) (hu : 0 ≤ u) (hi : u < r.V-r.U)
    (cs : List ℤ) (v w : ℤ) (vw : v ≤ w) :
    cs.foldl (fun x c => sg*c + min 0 (x*(r.V-r.U))) v ≤
    cs.foldl (fun x c => sg*c + x*u) w := by
  induction cs generalizing v w with
  | nil => exact vw
  | cons c cs ih =>
    simp only [List.foldl_cons]
    apply ih
    apply add_le_add_right
    apply le_trans _ (mul_le_mul_of_nonneg_right vw hu)
    rcases le_total 0 v with hv|hv
    · exact le_trans (min_le_left _ _) (mul_nonneg hv hu)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hi.le hv)

private lemma shift_eq (U u sg a b c d e f g : ℤ) :
    (shift U [a,b,c,d,e,f,g]).foldl (fun v c => sg*c + v*(u-U)) 0 =
    [a,b,c,d,e,f,g].foldl (fun v c => sg*c + v*u) 0 := by
  simp only [shift, List.foldl_nil, List.foldl_cons]
  ring

private lemma coeff_eval (s : Params) (p q w sg u : ℤ) :
    (coeff s p q w).foldl (fun x c => sg*c + x*u) 0 = sg * F s u (p*u+w) q := by
  have hd : sg * (-(s.d1*u + s.d0) * (p*u + w)^5) =
      sg * ((-s.d1*p^5)*u^6 + (-5*s.d1*p^4*w - s.d0*p^5)*u^5
      + (-10*s.d1*p^3*w^2 - 5*s.d0*p^4*w)*u^4 + (-10*s.d1*p^2*w^3 - 10*s.d0*p^3*w^2)*u^3
      + (-5*s.d1*p*w^4 - 10*s.d0*p^2*w^3)*u^2 + (-s.d1*w^5 - 5*s.d0*p*w^4)*u + (-s.d0*w^5)) := by ring
  have ha : sg * ((s.a2*u^2 + s.a1*u + s.a0) * (p*u + w)^4 * q) =
      sg * ((s.a2*p^4*q)*u^6 + ((4*s.a2*p^3*w + s.a1*p^4)*q)*u^5
      + ((6*s.a2*p^2*w^2 + 4*s.a1*p^3*w + s.a0*p^4)*q)*u^4
      + ((4*s.a2*p*w^3 + 6*s.a1*p^2*w^2 + 4*s.a0*p^3*w)*q)*u^3
      + ((s.a2*w^4 + 4*s.a1*p*w^3 + 6*s.a0*p^2*w^2)*q)*u^2
      + ((s.a1*w^4 + 4*s.a0*p*w^3)*q)*u + (s.a0*w^4*q)) := by ring
  have hb : sg * ((s.b3*u^3 + s.b2*u^2 + s.b1*u + s.b0) * (p*u + w)^3 * q^2) =
      sg * ((s.b3*p^3*q^2)*u^6 + ((3*s.b3*p^2*w + s.b2*p^3)*q^2)*u^5
      + ((3*s.b3*p*w^2 + 3*s.b2*p^2*w + s.b1*p^3)*q^2)*u^4
      + ((s.b3*w^3 + 3*s.b2*p*w^2 + 3*s.b1*p^2*w + s.b0*p^3)*q^2)*u^3
      + ((s.b2*w^3 + 3*s.b1*p*w^2 + 3*s.b0*p^2*w)*q^2)*u^2
      + ((s.b1*w^3 + 3*s.b0*p*w^2)*q^2)*u + (s.b0*w^3*q^2)) := by ring
  have hc : sg * ((s.c4*u^4 + s.c3*u^3 + s.c2*u^2 + s.c1*u + s.c0) * (p*u + w)^2 * q^3) =
      sg * ((s.c4*p^2*q^3)*u^6 + ((2*s.c4*p*w + s.c3*p^2)*q^3)*u^5
      + ((s.c4*w^2 + 2*s.c3*p*w + s.c2*p^2)*q^3)*u^4
      + ((s.c3*w^2 + 2*s.c2*p*w + s.c1*p^2)*q^3)*u^3
      + ((s.c2*w^2 + 2*s.c1*p*w + s.c0*p^2)*q^3)*u^2
      + ((s.c1*w^2 + 2*s.c0*p*w)*q^3)*u + (s.c0*w^2*q^3)) := by ring
  have he' : sg * ((s.e5*u^5 + s.e4*u^4 + s.e3*u^3 + s.e2*u^2 + s.e1*u + s.e0) * (p*u + w) * q^4) =
      sg * ((s.e5*p*q^4)*u^6 + ((s.e5*w + s.e4*p)*q^4)*u^5 + ((s.e4*w + s.e3*p)*q^4)*u^4
      + ((s.e3*w + s.e2*p)*q^4)*u^3 + ((s.e2*w + s.e1*p)*q^4)*u^2
      + ((s.e1*w + s.e0*p)*q^4)*u + (s.e0*w*q^4)) := by ring
  have hg : sg * ((s.g6*u^6 + s.g5*u^5 + s.g4*u^4 + s.g3*u^3 + s.g2*u^2 + s.g1*u + s.g0) * q^5) =
      sg * ((s.g6*q^5)*u^6 + (s.g5*q^5)*u^5 + (s.g4*q^5)*u^4 + (s.g3*q^5)*u^3
      + (s.g2*q^5)*u^2 + (s.g1*q^5)*u + (s.g0*q^5)) := by ring
  simp only [F, D, A, B, C, E, G]
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, hd, ha, hb, hc, he', hg]
  simp only [coeff, List.foldl_cons, List.foldl_nil]
  ring

private lemma lineSign (s : Params) (r : Row) (sg u w : ℤ)
    (_hu : 0 ≤ u) (lo : r.U ≤ u) (hi : u < r.V)
    (bound : 0 < lower r sg (coeff s r.p r.q w)) :
    0 < sg * F s u (r.p*u+w) r.q := by
  have b := lt_of_lt_of_le bound (horner r sg (u-r.U) (by omega) (by omega)
    (shift r.U (coeff s r.p r.q w)) 0 0 le_rfl)
  have changeBase :
      (shift r.U (coeff s r.p r.q w)).foldl (fun v c => sg*c + v*(u-r.U)) 0 =
      (coeff s r.p r.q w).foldl (fun v c => sg*c + v*u) 0 := by
    unfold coeff
    exact shift_eq _ _ _ _ _ _ _ _ _ _
  rw [changeBase, coeff_eval] at b
  exact b

private lemma tail_nonneg (u x q z c e : ℤ)
    (hu : 0 ≤ u) (hx : u ≤ x) (hq : 0 < q) (hz : q*u ≤ z)
    (hc : 0 ≤ c) (he : 0 ≤ c*u + 3*e) :
    0 ≤ c*x*z*(q*x+z) + e*((q*x)^2+q*x*z+z^2) := by
  have x0 : 0 ≤ x := hu.trans hx
  have z0 : 0 ≤ z := le_trans (mul_nonneg hq.le hu) hz
  have a : u*(q*x)^2 ≤ x*z*(q*x) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ x*(q*x) by positivity)]
  have b : u*z^2 ≤ x*z*z := by
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg z)]
  have h : u*((q*x)^2+q*x*z+z^2) ≤ 3*(x*z*(q*x+z)) := by
    nlinarith only [a, b, mul_nonneg hu (sq_nonneg (q*x-z)),
      show 0 ≤ x*z*(q*x+z) by positivity]
  nlinarith only [mul_le_mul_of_nonneg_left h hc,
    mul_nonneg he (show 0 ≤ (q*x)^2+q*x*z+z^2 by positivity)]

private lemma locate (s : Params) (u x q z : ℤ) (hu : 0 < u) (hx : 2*u ≤ x)
    (hq : 0 < q) (hz : 2*q*u ≤ z) (hd : 0 ≤ D s u) (hdb : 0 ≤ 4*D s u*u^2 + B s u)
    (hc : 0 ≤ C s u) (he : 0 ≤ C s u*u + 3*E s u) (hg : 0 ≤ G s u)
    (root : F s u x 1 = 0) :
    (0 < F s u z q → z < q*x) ∧ (F s u z q < 0 → q*x < z) := by
  have x0 : 0 < x := by omega
  have z0 : 0 < z := by nlinarith
  have hxz : 4*q*u^2 ≤ x*z := by nlinarith
  have hlead : 0 ≤ D s u * x * z + B s u * q := by
    have h1 : D s u * (4*q*u^2) ≤ D s u * (x*z) := mul_le_mul_of_nonneg_left hxz hd
    have h2 : 0 ≤ q * (4*D s u*u^2 + B s u) := mul_nonneg hq.le hdb
    linarith
  have htail : 0 ≤ C s u * x * z * (q*x+z) + E s u * ((q*x)^2 + q*x*z + z^2) :=
    tail_nonneg u x q z (C s u) (E s u) hu.le (by omega) hq (by nlinarith) hc he
  let k := x^3 * z^3 * (D s u * x * z + B s u * q)
    + q * x * z * (C s u * x * z * (q*x+z) + E s u * ((q*x)^2 + q*x*z + z^2))
    + G s u * q * ((q*x)^3 + (q*x)^2*z + q*x*z^2 + z^3)
  have hk : 0 ≤ k := by
    have t1 : 0 ≤ x^3 * z^3 * (D s u * x * z + B s u * q) := by positivity
    have t2 : 0 ≤ q * x * z * (C s u * x * z * (q*x+z) + E s u * ((q*x)^2 + q*x*z + z^2)) := by positivity
    have t3 : 0 ≤ G s u * q * ((q*x)^3 + (q*x)^2*z + q*x*z^2 + z^3) := by positivity
    linarith
  have id : x^4 * F s u z q - q * z^4 * F s u x 1 = (q*x - z) * k := by
    unfold F k
    ring
  rw [root, mul_zero, sub_zero] at id
  constructor
  · intro h
    have pos := mul_pos (pow_pos x0 4) h
    rw [id] at pos
    by_contra! hle
    exact (not_le_of_gt pos) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hk)
  · intro h
    have neg := mul_neg_of_pos_of_neg (pow_pos x0 4) h
    rw [id] at neg
    by_contra! hle
    exact (not_le_of_gt neg) (mul_nonneg (sub_nonneg.mpr hle) hk)

private lemma dvd_sub_add {m a a' b b' : ℤ} (ha : m ∣ a - a') (hb : m ∣ b - b') :
    m ∣ (a + b) - (a' + b') := by
  have : (a + b) - (a' + b') = (a - a') + (b - b') := by ring
  rw [this]; exact dvd_add ha hb

private lemma dvd_sub_mul {m a a' b b' : ℤ} (ha : m ∣ a - a') (hb : m ∣ b - b') :
    m ∣ a * b - a' * b' := by
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')

private lemma dvd_sub_emod_toNat (m : ℕ) (hm : 0 < m) (a : ℤ) :
    (m : ℤ) ∣ a - ((a % (m : ℤ)).toNat : ℤ) := by
  have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a (by omega)
  rw [Int.toNat_of_nonneg hnn]
  refine ⟨a / (m : ℤ), ?_⟩
  have := Int.emod_add_mul_ediv a (m : ℤ)
  omega

private lemma horner7Mod_sound (s : Params) (p q w start : ℤ) (k : ℕ)
    (c6 c5 c4 c3 c2 c1 c0 : ℤ)
    (hcs : coeff s p q w = [c6, c5, c4, c3, c2, c1, c0])
    (hblt : Nat.blt 0 (horner7Mod (c6 % 10007).toNat (c5 % 10007).toNat (c4 % 10007).toNat
      (c3 % 10007).toNat (c2 % 10007).toNat (c1 % 10007).toNat (c0 % 10007).toNat
      (((start % 10007).toNat + (q % 10007).toNat * k) % 10007) 10007) = true) :
    F s (start + q * (k : ℤ)) (p * (start + q * (k : ℤ)) + w) q ≠ 0 := by
  intro h0
  set m : ℕ := 10007
  set mz : ℤ := 10007
  have hm : 0 < m := by decide
  set u : ℤ := start + q * (k : ℤ)
  set um : ℕ := ((start % mz).toNat + (q % mz).toNat * k) % m
  have hu1 : mz ∣ u - (((start % mz).toNat : ℤ) + ((q % mz).toNat : ℤ) * (k : ℤ)) :=
    dvd_sub_add (dvd_sub_emod_toNat m hm start)
      (dvd_sub_mul (dvd_sub_emod_toNat m hm q) (by simp))
  have hu2 : mz ∣ (((start % mz).toNat : ℤ) + ((q % mz).toNat : ℤ) * (k : ℤ)) - (um : ℤ) := by
    have hnat : (um : ℤ) = (((start % mz).toNat : ℤ) + ((q % mz).toNat : ℤ) * (k : ℤ)) % mz := by
      unfold um m mz
      push_cast
      rfl
    rw [hnat]
    refine ⟨(((start % mz).toNat : ℤ) + ((q % mz).toNat : ℤ) * (k : ℤ)) / mz, ?_⟩
    have := Int.emod_add_mul_ediv (((start % mz).toNat : ℤ) + ((q % mz).toNat : ℤ) * (k : ℤ)) mz
    omega
  have hu : mz ∣ u - (um : ℤ) := by
    have := dvd_add hu1 hu2
    simpa using this
  have h6 := dvd_sub_emod_toNat m hm c6
  have h5 := dvd_sub_emod_toNat m hm c5
  have h4 := dvd_sub_emod_toNat m hm c4
  have h3 := dvd_sub_emod_toNat m hm c3
  have h2 := dvd_sub_emod_toNat m hm c2
  have h1 := dvd_sub_emod_toNat m hm c1
  have h0' := dvd_sub_emod_toNat m hm c0
  have hd : mz ∣ ((((((c6 * u + c5) * u + c4) * u + c3) * u + c2) * u + c1) * u + c0) -
      ((((((((c6 % mz).toNat : ℤ) * (um : ℤ) + ((c5 % mz).toNat : ℤ)) * (um : ℤ) + ((c4 % mz).toNat : ℤ)) * (um : ℤ) + ((c3 % mz).toNat : ℤ)) * (um : ℤ) + ((c2 % mz).toNat : ℤ)) * (um : ℤ) + ((c1 % mz).toNat : ℤ)) * (um : ℤ) + ((c0 % mz).toNat : ℤ)) :=
    dvd_sub_add (dvd_sub_mul (dvd_sub_add (dvd_sub_mul (dvd_sub_add (dvd_sub_mul
      (dvd_sub_add (dvd_sub_mul (dvd_sub_add (dvd_sub_mul (dvd_sub_add (dvd_sub_mul h6 hu) h5) hu) h4) hu) h3) hu) h2) hu) h1) hu) h0'
  have heval : ((((((c6 * u + c5) * u + c4) * u + c3) * u + c2) * u + c1) * u + c0) = 0 := by
    have hc := coeff_eval s p q w 1 u
    rw [hcs, one_mul, h0] at hc
    simp only [List.foldl_cons, List.foldl_nil] at hc
    linarith
  rw [heval, zero_sub, dvd_neg] at hd
  set val : ℕ := ((((((c6 % mz).toNat * um + (c5 % mz).toNat) * um + (c4 % mz).toNat) * um + (c3 % mz).toNat) * um + (c2 % mz).toNat) * um + (c1 % mz).toNat) * um + (c0 % mz).toNat
  have hdv : mz ∣ (val : ℤ) := by
    have hcast : (val : ℤ) = (((((((c6 % mz).toNat : ℤ) * (um : ℤ) + ((c5 % mz).toNat : ℤ)) * (um : ℤ) + ((c4 % mz).toNat : ℤ)) * (um : ℤ) + ((c3 % mz).toNat : ℤ)) * (um : ℤ) + ((c2 % mz).toNat : ℤ)) * (um : ℤ) + ((c1 % mz).toNat : ℤ)) * (um : ℤ) + ((c0 % mz).toNat : ℤ) := by
      unfold val; push_cast; rfl
    rw [hcast]; exact hd
  have hmod0 : val % m = 0 := by
    have h1 := Int.emod_eq_zero_of_dvd hdv
    have h2 : ((val % m : ℕ) : ℤ) = (val : ℤ) % mz := by
      unfold m mz; push_cast; rfl
    omega
  have hpos : 0 < val % m := by
    have := Nat.blt_eq.mp hblt
    exact this
  omega

private lemma search (s : Params) (r : Row) (u x : ℤ)
    (lo : r.U ≤ u) (hi : u < r.V) (hq : 0 < r.q)
    (bez : r.p*r.inv+1 = r.q*r.mul) (hV : r.V ≤ r.U + r.q*(r.H : ℤ))
    (hL : r.p*u+r.L < r.q*x) (hR : r.q*x < r.p*u+r.R)
    (check : test s r = true) (root : F s u x 1 = 0) : False := by
  let w := r.q*x - r.p*u
  have wL : r.L < w := by unfold w; omega
  have wR : w < r.R := by unfold w; omega
  have hz : r.inv*w - r.U = u - r.U + r.q*(r.inv*x - r.mul*u) := by
    unfold w
    linear_combination -u * bez
  let k := (u - r.U) / r.q
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) hq.le
  have hk' : k < (r.H : ℤ) := by
    apply Int.ediv_lt_of_lt_mul hq
    rw [mul_comm]
    omega
  let j := (w - r.L - 1).toNat
  have hj : j < (r.R - r.L - 1).toNat := by unfold j; omega
  have jw : r.L + 1 + (j : ℤ) = w := by unfold j; omega
  have spec : r.U + (r.inv*w - r.U) % r.q + r.q*(k.toNat : ℤ) = u := by
    rw [Int.toNat_of_nonneg hk, hz, Int.add_mul_emod_self_left, add_assoc]
    exact (congrArg (r.U + ·) (Int.emod_add_mul_ediv (u - r.U) r.q)).trans (by omega)
  unfold test at check
  have out := allNat_spec _ _ check j hj
  dsimp only at out
  rw [jw] at out
  set start := r.U + (r.inv*w - r.U) % r.q
  rcases hcs : coeff s r.p r.q w with _ | ⟨c6, _ | ⟨c5, _ | ⟨c4, _ | ⟨c3, _ | ⟨c2, _ | ⟨c1, _ | ⟨c0, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hcs] at out
  all_goals first | exact Bool.false_ne_true out | skip
  have hinner := allNat_spec _ _ out k.toNat ((Int.toNat_lt hk).mpr hk')
  simp only [Bool.or_eq_true] at hinner
  have hne : F s (start + r.q*(k.toNat : ℤ)) (r.p*(start + r.q*(k.toNat : ℤ)) + w) r.q ≠ 0 := by
    rcases hinner with hmod | hexact
    · exact horner7Mod_sound s r.p r.q w start k.toNat c6 c5 c4 c3 c2 c1 c0 hcs hmod
    · exact of_decide_eq_true hexact
  have hspec : start + r.q*(k.toNat : ℤ) = u := spec
  rw [hspec, show r.p*u + w = r.q*x by unfold w; omega] at hne
  apply hne
  calc
    _ = r.q^5 * F s u x 1 := by unfold F; ring
    _ = 0 := by rw [root, mul_zero]

private lemma cert_row (s : Params) (r : Row) (u x : ℤ)
    (hu : 0 < u) (hx : 2*u ≤ x) (hd : 0 ≤ D s u) (hdb : 0 ≤ 4*D s u*u^2 + B s u)
    (hc : 0 ≤ C s u) (he : 0 ≤ C s u*u + 3*E s u) (hg : 0 ≤ G s u)
    (lo : r.U ≤ u) (hi : u < r.V) (check : verify s r = true)
    (root : F s u x 1 = 0) : False := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨hp, hq, hl, hr, bez, hV, pos, neg⟩, ht⟩ := check
  have pm : 2*r.q*u - 2*r.q*r.U ≤ r.p*u - r.p*r.U := by
    have : (r.p - 2*r.q)*(u - r.U) ≥ 0 := mul_nonneg (by omega) (by omega)
    linarith
  have left := lineSign s r 1 u r.L hu.le lo hi pos
  have right := lineSign s r (-1) u r.R hu.le lo hi neg
  rw [one_mul] at left
  rw [neg_one_mul, neg_pos] at right
  exact search s r u x lo hi hq bez hV
    ((locate s u x r.q _ hu hx hq (by omega) hd hdb hc he hg root).1 left)
    ((locate s u x r.q _ hu hx hq (by omega) hd hdb hc he hg root).2 right)
    ht root

private lemma sound (s : Params) (bound lo : ℤ) (rs : List Row)
    (cert : cover s bound lo rs = true) (u x : ℤ) (hl : lo ≤ u) (hu : u ≤ bound)
    (h0 : 0 < u) (hx : 2*u ≤ x) (hd : 0 ≤ D s u) (hdb : 0 ≤ 4*D s u*u^2 + B s u)
    (hc : 0 ≤ C s u) (he : 0 ≤ C s u*u + 3*E s u) (hg : 0 ≤ G s u) (root : F s u x 1 = 0) :
    False := by
  induction rs generalizing lo with
  | nil =>
    simp only [cover, decide_eq_true_eq] at cert
    omega
  | cons r rs ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at cert
    rcases cert with ⟨⟨rfl, hr⟩, tail⟩
    rcases lt_or_ge u r.V with hi|hi
    · exact cert_row s r u x h0 hx hd hdb hc he hg hl hi hr root
    · exact ih _ tail hi

-- Certified bivariate polynomial engine for Runge cutoff bounds
private def eval1 (cs : List ℤ) (x : ℤ) : ℤ :=
  cs.foldr (fun c acc => c + x * acc) 0

private def add1 : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: add1 as bs

private def scale1 (k : ℤ) (cs : List ℤ) : List ℤ :=
  cs.map (k * ·)

private def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => add1 (scale1 a bs) (0 :: mul1 as bs)

private def trim1 : List ℤ → List ℤ
  | [] => []
  | a :: as => match trim1 as with
    | [] => if a = 0 then [] else [a]
    | rest => a :: rest

private def eval2 (ps : List (List ℤ)) (x u : ℤ) : ℤ :=
  ps.foldr (fun p acc => eval1 p x + u * acc) 0

private def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => add1 a b :: add2 as bs

private def scale2 (k : ℤ) (ps : List (List ℤ)) : List (List ℤ) :=
  ps.map (scale1 k)

private def mulPoly12 (p : List ℤ) (qs : List (List ℤ)) : List (List ℤ) :=
  qs.map (mul1 p)

private def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: as, bs => add2 (mulPoly12 a bs) ([] :: mul2 as bs)

private def shiftU (m : ℕ) (ps : List (List ℤ)) : List (List ℤ) :=
  List.replicate m [] ++ ps

private def trim2 : List (List ℤ) → List (List ℤ)
  | [] => []
  | p :: ps => match trim1 p, trim2 ps with
    | [], [] => []
    | tp, tps => tp :: tps

private def substLin1 (S A : ℤ) : List ℤ → List (List ℤ)
  | [] => []
  | c :: cs => add2 [[c]] (mul2 [[0, S], [-A]] (substLin1 S A cs))

private def substLin2 (S A : ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | p :: ps => add2 (substLin1 S A p) ([] :: substLin2 S A ps)

private lemma eval1_add (a b : List ℤ) (x : ℤ) :
    eval1 (add1 a b) x = eval1 a x + eval1 b x := by
  induction a generalizing b with
  | nil => simp [add1, eval1]
  | cons c cs ih =>
    cases b with
    | nil => simp [add1, eval1]
    | cons d ds =>
      simp only [add1, eval1, List.foldr_cons]
      have h := ih ds
      simp only [eval1] at h
      rw [h]; ring

private lemma eval1_scale (k : ℤ) (a : List ℤ) (x : ℤ) :
    eval1 (scale1 k a) x = k * eval1 a x := by
  induction a with
  | nil => simp [scale1, eval1]
  | cons c cs ih =>
    simp only [scale1, List.map_cons, eval1, List.foldr_cons] at ih ⊢
    rw [ih]; ring

private lemma eval1_mul (a b : List ℤ) (x : ℤ) :
    eval1 (mul1 a b) x = eval1 a x * eval1 b x := by
  induction a with
  | nil => simp [mul1, eval1]
  | cons c cs ih =>
    simp only [mul1, eval1_add, eval1_scale]
    have h0 : eval1 (0 :: mul1 cs b) x = x * eval1 (mul1 cs b) x := by
      simp [eval1]
    rw [h0, ih]
    simp only [eval1, List.foldr_cons]
    ring

private lemma eval1_trim (a : List ℤ) (x : ℤ) : eval1 (trim1 a) x = eval1 a x := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    simp only [trim1]
    split
    · next heq =>
      rw [heq] at ih
      simp only [eval1, List.foldr_nil] at ih
      split_ifs with hc
      · simp [eval1, hc, ← ih]
      · simp [eval1, ← ih]
    · next rest _ =>
      simp only [eval1, List.foldr_cons] at ih ⊢
      rw [ih]

private lemma eval2_add (a b : List (List ℤ)) (x u : ℤ) :
    eval2 (add2 a b) x u = eval2 a x u + eval2 b x u := by
  induction a generalizing b with
  | nil => simp [add2, eval2]
  | cons p ps ih =>
    cases b with
    | nil => simp [add2, eval2]
    | cons q qs =>
      simp only [add2, eval2, List.foldr_cons, eval1_add]
      have h := ih qs
      simp only [eval2] at h
      rw [h]; ring

private lemma eval2_scale (k : ℤ) (a : List (List ℤ)) (x u : ℤ) :
    eval2 (scale2 k a) x u = k * eval2 a x u := by
  induction a with
  | nil => simp [scale2, eval2]
  | cons p ps ih =>
    simp only [scale2, List.map_cons, eval2, List.foldr_cons, eval1_scale] at ih ⊢
    rw [ih]; ring

private lemma eval2_mulPoly12 (p : List ℤ) (qs : List (List ℤ)) (x u : ℤ) :
    eval2 (mulPoly12 p qs) x u = eval1 p x * eval2 qs x u := by
  induction qs with
  | nil => simp [mulPoly12, eval2]
  | cons q qs ih =>
    simp only [mulPoly12, List.map_cons, eval2, List.foldr_cons, eval1_mul] at ih ⊢
    rw [ih]; ring

private lemma eval2_mul (a b : List (List ℤ)) (x u : ℤ) :
    eval2 (mul2 a b) x u = eval2 a x u * eval2 b x u := by
  induction a with
  | nil => simp [mul2, eval2]
  | cons p ps ih =>
    simp only [mul2, eval2_add, eval2_mulPoly12]
    have h0 : eval2 ([] :: mul2 ps b) x u = u * eval2 (mul2 ps b) x u := by
      simp [eval2, eval1]
    rw [h0, ih]
    simp only [eval2, List.foldr_cons]
    ring

private lemma eval2_shiftU (m : ℕ) (ps : List (List ℤ)) (x u : ℤ) :
    eval2 (shiftU m ps) x u = u^m * eval2 ps x u := by
  induction m with
  | zero => simp [shiftU]
  | succ k ih =>
    simp only [shiftU, List.replicate_succ, List.cons_append] at ih ⊢
    change eval1 [] x + u * eval2 (List.replicate k [] ++ ps) x u = u^(k+1) * eval2 ps x u
    rw [ih]
    simp only [eval1, List.foldr_nil, zero_add]
    ring

private lemma eval2_trim (a : List (List ℤ)) (x u : ℤ) : eval2 (trim2 a) x u = eval2 a x u := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    simp only [trim2]
    split
    · next h1 h2 =>
      have hp : eval1 p x = 0 := by rw [← eval1_trim, h1]; rfl
      have hps : eval2 ps x u = 0 := by rw [← ih, h2]; rfl
      change 0 = eval1 p x + u * eval2 ps x u
      rw [hp, hps]; ring
    · next tp tps _ =>
      simp only [eval2, List.foldr_cons] at ih ⊢
      rw [eval1_trim, ih]

private lemma eval2_substLin1 (S A : ℤ) (cs : List ℤ) (x u : ℤ) :
    eval2 (substLin1 S A cs) x u = eval1 cs (S*x - A*u) := by
  induction cs with
  | nil => simp [substLin1, eval2, eval1]
  | cons c cs ih =>
    simp only [substLin1, eval2_add, eval2_mul, ih]
    have h1 : eval2 [[c]] x u = c := by simp [eval2, eval1]
    have h2 : eval2 [[0, S], [-A]] x u = S*x - A*u := by simp [eval2, eval1]; ring
    rw [h1, h2]
    simp only [eval1, List.foldr_cons]

private lemma eval2_substLin2 (S A : ℤ) (ps : List (List ℤ)) (x u : ℤ) :
    eval2 (substLin2 S A ps) x u = eval2 ps (S*x - A*u) u := by
  induction ps with
  | nil => simp [substLin2, eval2]
  | cons p ps ih =>
    simp only [substLin2, eval2_add, eval2_substLin1]
    have h0 : eval2 ([] :: substLin2 S A ps) x u = u * eval2 (substLin2 S A ps) x u := by
      simp [eval2, eval1]
    rw [h0, ih]
    simp only [eval2, List.foldr_cons]

private def rowDegOK (d j i : ℕ) : List ℤ → Bool
  | [] => true
  | c :: cs => (c == 0 || decide (i + j ≤ d)) && rowDegOK d j (i + 1) cs

private def polyDegOK (d j : ℕ) : List (List ℤ) → Bool
  | [] => true
  | p :: ps => rowDegOK d j 0 p && polyDegOK d (j + 1) ps

private def rowBounds (d j i : ℕ) : List ℤ → ℤ × ℤ × ℤ
  | [] => (0, 0, 0)
  | c :: cs =>
    let (lo, hi, low) := rowBounds d j (i + 1) cs
    if i + j = d then
      if i = 0 then (c + lo, c + hi, low)
      else if 0 ≤ c then (lo, c + hi, low)
      else (c + lo, hi, low)
    else (lo, hi, |c| + low)

private def polyBounds (d j : ℕ) : List (List ℤ) → ℤ × ℤ × ℤ
  | [] => (0, 0, 0)
  | p :: ps =>
    let (lo1, hi1, low1) := rowBounds d j 0 p
    let (lo2, hi2, low2) := polyBounds d (j + 1) ps
    (lo1 + lo2, hi1 + hi2, low1 + low2)

private lemma monom_bound (z u : ℤ) (hz : 0 ≤ z) (hzu : z ≤ u) (hu1 : 1 ≤ u)
    (i j k : ℕ) (hijk : i + j ≤ k) :
    0 ≤ z^i * u^j ∧ z^i * u^j ≤ u^k := by
  have hu0 : 0 ≤ u := by omega
  refine ⟨by positivity, ?_⟩
  calc z^i * u^j ≤ u^i * u^j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz hzu i) (pow_nonneg hu0 j)
    _ = u^(i + j) := (pow_add u i j).symm
    _ ≤ u^k := pow_le_pow_right₀ hu1 hijk

private lemma rowBounds_spec (d : ℕ) (hd : 1 ≤ d) (z u : ℤ) (hz : 0 ≤ z) (hzu : z ≤ u) (hu1 : 1 ≤ u)
    (j i : ℕ) (p : List ℤ) (hok : rowDegOK d j i p = true) :
    let (lo, hi, low) := rowBounds d j i p
    lo * u^d - low * u^(d - 1) ≤ z^i * u^j * eval1 p z ∧
    z^i * u^j * eval1 p z ≤ hi * u^d + low * u^(d - 1) := by
  induction p generalizing i with
  | nil =>
    simp [rowBounds, eval1]
  | cons c cs ih =>
    simp only [rowDegOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    have ih' := ih (i + 1) hok.2
    simp only [rowBounds]
    rcases hrb : rowBounds d j (i + 1) cs with ⟨lo, hi, low⟩
    rw [hrb] at ih'
    dsimp only at ih' ⊢
    have hev : z^i * u^j * eval1 (c :: cs) z = c * (z^i * u^j) + z^(i+1) * u^j * eval1 cs z := by
      simp only [eval1, List.foldr_cons, pow_succ]
      ring
    rw [hev]
    by_cases hdeg : i + j = d
    · simp only [hdeg, ↓reduceIte]
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
        have hj : j = d := by omega
        subst hi0; subst hj
        simp only [pow_zero, one_mul]
        constructor <;> linarith
      · simp only [hi0, ↓reduceIte]
        have hmb := monom_bound z u hz hzu hu1 i j d (by omega)
        by_cases hc : 0 ≤ c
        · simp only [hc, ↓reduceIte]
          have h1 : 0 ≤ c * (z^i * u^j) := mul_nonneg hc hmb.1
          have h2 : c * (z^i * u^j) ≤ c * u^d := mul_le_mul_of_nonneg_left hmb.2 hc
          constructor <;> linarith
        · simp only [hc, ↓reduceIte]
          have hcn : c ≤ 0 := by omega
          have h1 : c * u^d ≤ c * (z^i * u^j) := mul_le_mul_of_nonpos_left hmb.2 hcn
          have h2 : c * (z^i * u^j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcn hmb.1
          constructor <;> linarith
    · simp only [hdeg, ↓reduceIte]
      rcases hok.1 with rfl | hle
      · simp only [zero_mul, zero_add, abs_zero]
        exact ih'
      · have hmb := monom_bound z u hz hzu hu1 i j (d - 1) (by omega)
        have hca : -|c| ≤ c ∧ c ≤ |c| := ⟨neg_abs_le c, le_abs_self c⟩
        have h1 : -|c| * u^(d - 1) ≤ c * (z^i * u^j) := by
          have : -|c| * (z^i * u^j) ≤ c * (z^i * u^j) := mul_le_mul_of_nonneg_right hca.1 hmb.1
          have : -|c| * u^(d - 1) ≤ -|c| * (z^i * u^j) :=
            mul_le_mul_of_nonpos_left hmb.2 (neg_nonpos.mpr (abs_nonneg c))
          linarith
        have h2 : c * (z^i * u^j) ≤ |c| * u^(d - 1) := by
          have : c * (z^i * u^j) ≤ |c| * (z^i * u^j) := mul_le_mul_of_nonneg_right hca.2 hmb.1
          have : |c| * (z^i * u^j) ≤ |c| * u^(d - 1) := mul_le_mul_of_nonneg_left hmb.2 (abs_nonneg c)
          linarith
        constructor <;> linarith

private lemma polyBounds_spec (d : ℕ) (hd : 1 ≤ d) (z u : ℤ) (hz : 0 ≤ z) (hzu : z ≤ u) (hu1 : 1 ≤ u)
    (j : ℕ) (ps : List (List ℤ)) (hok : polyDegOK d j ps = true) :
    let (lo, hi, low) := polyBounds d j ps
    lo * u^d - low * u^(d - 1) ≤ u^j * eval2 ps z u ∧
    u^j * eval2 ps z u ≤ hi * u^d + low * u^(d - 1) := by
  induction ps generalizing j with
  | nil =>
    simp [polyBounds, eval2]
  | cons p ps ih =>
    simp only [polyDegOK, Bool.and_eq_true] at hok
    have h1 := rowBounds_spec d hd z u hz hzu hu1 j 0 p hok.1
    have h2 := ih (j + 1) hok.2
    simp only [polyBounds]
    rcases hrb : rowBounds d j 0 p with ⟨lo1, hi1, low1⟩
    rcases hpb : polyBounds d (j + 1) ps with ⟨lo2, hi2, low2⟩
    rw [hrb] at h1
    rw [hpb] at h2
    dsimp only at h1 h2 ⊢
    simp only [pow_zero, one_mul] at h1
    have hev : u^j * eval2 (p :: ps) z u = u^j * eval1 p z + u^(j+1) * eval2 ps z u := by
      simp only [eval2, List.foldr_cons, pow_succ]
      ring
    rw [hev]
    constructor <;> linarith

private def checkRunge (F_p Q_p R_p G_p H_p : List (List ℤ)) (S A B : ℤ) : Bool :=
  decide (0 < S ∧ 1 ≤ B) &&
  (trim2 (add2 (mul2 Q_p F_p) (shiftU 9 R_p)) == trim2 G_p) &&
  (trim2 (substLin2 S A H_p) == trim2 (scale2 (S^8) G_p)) &&
  polyDegOK 8 0 H_p &&
  let (lo, hi, low) := polyBounds 8 0 H_p
  decide (0 < lo ∧ 0 ≤ low ∧ low < lo * B ∧ hi * B + low ≤ S^8 * B * B)

private lemma runge_cutoff (F_p Q_p R_p G_p H_p : List (List ℤ)) (S A B x u : ℤ)
    (cert : checkRunge F_p Q_p R_p G_p H_p S A B = true)
    (hu : B < u) (hz0 : 0 ≤ S*x - A*u) (hzu : S*x - A*u ≤ u)
    (hf : eval2 F_p x u = 0) : False := by
  simp only [checkRunge, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨hS, hB⟩, hdiv⟩, hsub⟩, hok⟩, hbd⟩ := cert
  rcases hpb : polyBounds 8 0 H_p with ⟨lo, hi, low⟩
  rw [hpb] at hbd
  dsimp only at hbd
  obtain ⟨hlo, hlow0, hpos, hhi⟩ := hbd
  have hu1 : 1 ≤ u := by omega
  have hu0 : 0 < u := by omega
  have hS8 : 0 < S^8 := pow_pos hS 8
  have hdvd : u^9 ∣ eval2 G_p x u := by
    refine ⟨eval2 R_p x u, ?_⟩
    have h1 := congrArg (fun p => eval2 p x u) hdiv
    simp only [eval2_trim, eval2_add, eval2_mul, eval2_shiftU, hf, mul_zero, zero_add] at h1
    exact h1.symm
  have hHeq : eval2 H_p (S*x - A*u) u = S^8 * eval2 G_p x u := by
    have h1 := congrArg (fun p => eval2 p x u) hsub
    simp only [eval2_trim, eval2_substLin2, eval2_scale] at h1
    exact h1
  have hspec := polyBounds_spec 8 (by decide) (S*x - A*u) u hz0 hzu hu1 0 H_p hok
  rw [hpb] at hspec
  dsimp only at hspec
  simp only [pow_zero, one_mul] at hspec
  change lo * u^8 - low * u^7 ≤ eval2 H_p (S*x - A*u) u ∧
    eval2 H_p (S*x - A*u) u ≤ hi * u^8 + low * u^7 at hspec
  rw [hHeq] at hspec
  have hlow_lt : low < lo * u := by
    have : lo * B < lo * u := mul_lt_mul_of_pos_left hu hlo
    omega
  have hGpos : 0 < eval2 G_p x u := by
    have h1 : 0 < (lo * u - low) * u^7 := mul_pos (by omega) (pow_pos hu0 7)
    have h2 : (lo * u - low) * u^7 = lo * u^8 - low * u^7 := by ring
    have h3 : 0 < S^8 * eval2 G_p x u := by linarith [hspec.1]
    nlinarith
  have hGlt : eval2 G_p x u < u^9 := by
    have hhi_le : hi ≤ S^8 * B := by
      have : hi * B ≤ S^8 * B * B := by omega
      nlinarith
    have hdiff : S^8 * B - hi < S^8 * u - hi := by
      have : S^8 * B < S^8 * u := mul_lt_mul_of_pos_left hu hS8
      omega
    have hmul : B * (S^8 * B - hi) < u * (S^8 * u - hi) := by
      have h1 : B * (S^8 * B - hi) ≤ u * (S^8 * B - hi) :=
        mul_le_mul_of_nonneg_right hu.le (by omega)
      have h2 : u * (S^8 * B - hi) < u * (S^8 * u - hi) :=
        mul_lt_mul_of_pos_left hdiff hu0
      omega
    have hquad : hi * u + low < S^8 * u^2 := by nlinarith
    have hmul7 : (hi * u + low) * u^7 < (S^8 * u^2) * u^7 :=
      mul_lt_mul_of_pos_right hquad (pow_pos hu0 7)
    have h3 : S^8 * eval2 G_p x u < S^8 * u^9 := by
      have eq1 : hi * u^8 + low * u^7 = (hi * u + low) * u^7 := by ring
      have eq2 : (S^8 * u^2) * u^7 = S^8 * u^9 := by ring
      linarith [hspec.2]
    nlinarith
  exact not_lt_of_ge (Int.le_of_dvd hGpos hdvd) hGlt

private def params1 : Params := ⟨1, 19, 13, 147, 260, -2, -14, 76, -20, 18, 390, 2804, 7548, 4720, 3, 129, 1844, 11060, 26880, 17664, 1, 39, 616, 4932, 20368, 38784, 23040⟩

private def rows1_0 : List Row := [
  ⟨1001, 1351, 272, 21, -1961, -1956, 1, 13, 17⟩,
  ⟨1351, 2026, 557, 43, -4075, -4070, 22, 285, 16⟩,
  ⟨2026, 2735, 842, 65, -6202, -6197, 22, 285, 11⟩,
  ⟨2735, 4649, 1412, 109, -10486, -10477, 22, 285, 18⟩,
  ⟨4649, 6276, 1697, 131, -12638, -12633, 22, 285, 13⟩,
  ⟨6276, 9414, 1982, 153, -14805, -14800, 22, 285, 21⟩,
  ⟨9414, 11673, 2267, 175, -16998, -16990, 22, 285, 13⟩,
  ⟨11673, 15758, 2267, 175, -17004, -16997, 22, 285, 24⟩,
  ⟨15758, 21273, 2267, 175, -17008, -17003, 22, 285, 32⟩,
  ⟨21273, 28718, 2267, 175, -17009, -17007, 22, 285, 43⟩,
  ⟨28718, 38769, 2267, 175, -17009, -17007, 22, 285, 58⟩,
  ⟨38769, 48073, 29756, 2297, -223478, -223455, 2122, 27489, 5⟩,
  ⟨48073, 59610, 29756, 2297, -223493, -223477, 2122, 27489, 6⟩,
  ⟨59610, 80473, 29756, 2297, -223507, -223492, 2122, 27489, 10⟩,
  ⟨80473, 120709, 29756, 2297, -223514, -223506, 2122, 27489, 18⟩,
  ⟨120709, 162957, 29756, 2297, -223513, -223508, 2122, 27489, 19⟩,
  ⟨162957, 244435, 57245, 4419, -430061, -430056, 2122, 27489, 19⟩,
  ⟨244435, 366652, 84734, 6541, -636628, -636623, 2122, 27489, 19⟩,
  ⟨366652, 549978, 112223, 8663, -843216, -843210, 2122, 27489, 22⟩,
  ⟨549978, 742470, 112223, 8663, -843216, -843210, 2122, 27489, 23⟩,
  ⟨742470, 1113705, 251935, 19448, -1893059, -1893051, 10785, 139712, 20⟩,
  ⟨1113705, 1503501, 251935, 19448, -1893058, -1893053, 10785, 139712, 21⟩,
  ⟨1503501, 1864341, 391647, 30233, -2942942, -2942934, 10785, 139712, 12⟩,
  ⟨1864341, 2311782, 391647, 30233, -2942947, -2942941, 10785, 139712, 15⟩,
  ⟨2311782, 3120905, 391647, 30233, -2942951, -2942946, 10785, 139712, 27⟩,
  ⟨3120905, 5305538, 391647, 30233, -2942953, -2942950, 10785, 139712, 73⟩,
  ⟨5305538, 6578867, 3664535, 282882, -27536595, -27536574, 252649, 3272888, 5⟩,
  ⟨6578867, 8157795, 3664535, 282882, -27536610, -27536594, 252649, 3272888, 6⟩,
  ⟨8157795, 11013023, 3664535, 282882, -27536623, -27536609, 252649, 3272888, 11⟩,
  ⟨11013023, 14867581, 3664535, 282882, -27536630, -27536622, 252649, 3272888, 14⟩,
  ⟨14867581, 20071234, 3664535, 282882, -27536631, -27536629, 252649, 3272888, 19⟩,
  ⟨20071234, 24888330, 3664535, 282882, -27536630, -27536625, 252649, 3272888, 18⟩,
  ⟨24888330, 30861529, 6937423, 535531, -52130372, -52130363, 252649, 3272888, 12⟩,
  ⟨30861529, 41663064, 6937423, 535531, -52130378, -52130371, 252649, 3272888, 21⟩,
  ⟨41663064, 56245136, 6937423, 535531, -52130381, -52130377, 252649, 3272888, 28⟩,
  ⟨56245136, 75930933, 6937423, 535531, -52130381, -52130379, 252649, 3272888, 37⟩,
  ⟨75930933, 94154356, 6937423, 535531, -52130380, -52130377, 252649, 3272888, 35⟩,
  ⟨94154356, 116751401, 44897426, 3465835, -337376153, -337376138, 2930304, 37960003, 7⟩,
  ⟨116751401, 144771737, 44897426, 3465835, -337376164, -337376152, 2930304, 37960003, 9⟩,
  ⟨144771737, 179516953, 44897426, 3465835, -337376172, -337376163, 2930304, 37960003, 11⟩,
  ⟨179516953, 242347886, 44897426, 3465835, -337376179, -337376171, 2930304, 37960003, 19⟩,
  ⟨242347886, 363521829, 44897426, 3465835, -337376183, -337376178, 2930304, 37960003, 35⟩,
  ⟨363521829, 490754469, 44897426, 3465835, -337376182, -337376179, 2930304, 37960003, 37⟩,
  ⟨490754469, 608535541, 217549707, 16793644, -1634750643, -1634750628, 13327809, 172652281, 8⟩,
  ⟨608535541, 754584070, 217549707, 16793644, -1634750654, -1634750642, 13327809, 172652281, 9⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_0 : cover params1 754584069 1001 rows1_0 = true := by decide +kernel

private def rows1_1 : List Row := [
  ⟨754584070, 935684246, 217549707, 16793644, -1634750663, -1634750653, 13327809, 172652281, 11⟩,
  ⟨935684246, 1160248465, 217549707, 16793644, -1634750671, -1634750662, 13327809, 172652281, 14⟩,
  ⟨1160248465, 1438708096, 217549707, 16793644, -1634750677, -1634750670, 13327809, 172652281, 17⟩,
  ⟨1438708096, 1783998039, 217549707, 16793644, -1634750681, -1634750676, 13327809, 172652281, 21⟩,
  ⟨1783998039, 2212157568, 217549707, 16793644, -1634750685, -1634750680, 13327809, 172652281, 26⟩,
  ⟨2212157568, 2743075384, 217549707, 16793644, -1634750687, -1634750684, 13327809, 172652281, 32⟩,
  ⟨2743075384, 3401413476, 217549707, 16793644, -1634750689, -1634750686, 13327809, 172652281, 40⟩,
  ⟨3401413476, 4591908192, 217549707, 16793644, -1634750691, -1634750688, 13327809, 172652281, 71⟩,
  ⟨4591908192, 6887862288, 217549707, 16793644, -1634750692, -1634750690, 13327809, 172652281, 137⟩,
  ⟨6887862288, 9298614088, 217549707, 16793644, -1634750692, -1634750690, 13327809, 172652281, 144⟩,
  ⟨9298614088, 11530281469, 14095833529, 1088121025, -105921419241, -105921419192, 1071327381, 13878283822, 3⟩,
  ⟨11530281469, 14297549021, 14095833529, 1088121025, -105921419280, -105921419240, 1071327381, 13878283822, 3⟩,
  ⟨14297549021, 17728960786, 14095833529, 1088121025, -105921419312, -105921419279, 1071327381, 13878283822, 4⟩,
  ⟨17728960786, 21983911374, 14095833529, 1088121025, -105921419337, -105921419311, 1071327381, 13878283822, 4⟩,
  ⟨21983911374, 27260050103, 14095833529, 1088121025, -105921419357, -105921419336, 1071327381, 13878283822, 5⟩,
  ⟨27260050103, 33802462127, 14095833529, 1088121025, -105921419372, -105921419356, 1071327381, 13878283822, 7⟩,
  ⟨33802462127, 41915053037, 14095833529, 1088121025, -105921419385, -105921419371, 1071327381, 13878283822, 8⟩,
  ⟨41915053037, 51974665765, 14095833529, 1088121025, -105921419394, -105921419384, 1071327381, 13878283822, 10⟩,
  ⟨51974665765, 64448585548, 14095833529, 1088121025, -105921419401, -105921419393, 1071327381, 13878283822, 12⟩,
  ⟨64448585548, 87005590489, 14095833529, 1088121025, -105921419407, -105921419400, 1071327381, 13878283822, 21⟩,
  ⟨87005590489, 117457547160, 14095833529, 1088121025, -105921419410, -105921419406, 1071327381, 13878283822, 28⟩,
  ⟨117457547160, 158567688666, 14095833529, 1088121025, -105921419411, -105921419409, 1071327381, 13878283822, 38⟩,
  ⟨158567688666, 196623933945, 14095833529, 1088121025, -105921419410, -105921419406, 1071327381, 13878283822, 35⟩,
  ⟨196623933945, 243813678091, 98453284996, 7600053531, -739815185339, -739815185325, 6511932506, 84357451467, 7⟩,
  ⟨243813678091, 302328960832, 98453284996, 7600053531, -739815185349, -739815185338, 6511932506, 84357451467, 8⟩,
  ⟨302328960832, 408144097123, 98453284996, 7600053531, -739815185357, -739815185348, 6511932506, 84357451467, 14⟩,
  ⟨408144097123, 693844965109, 98453284996, 7600053531, -739815185360, -739815185356, 6511932506, 84357451467, 38⟩,
  ⟨693844965109, 936690702897, 281264021459, 21712039568, -2113524136733, -2113524136723, 14111986037, 182810736463, 12⟩,
  ⟨936690702897, 1405036054345, 281264021459, 21712039568, -2113524136736, -2113524136732, 14111986037, 182810736463, 22⟩,
  ⟨1405036054345, 1896798673365, 464074757922, 35824025605, -3487233088149, -3487233088139, 14111986037, 182810736463, 14⟩,
  ⟨1896798673365, 2845198010047, 464074757922, 35824025605, -3487233088153, -3487233088148, 14111986037, 182810736463, 27⟩,
  ⟨2845198010047, 3528045532458, 464074757922, 35824025605, -3487233088153, -3487233088150, 14111986037, 182810736463, 20⟩,
  ⟨3528045532458, 4762861468818, 1575035010229, 121584062852, -11835408215931, -11835408215920, 85760037247, 1110960252307, 11⟩,
  ⟨4762861468818, 7144292203227, 1575035010229, 121584062852, -11835408215935, -11835408215930, 85760037247, 1110960252307, 20⟩,
  ⟨7144292203227, 10716438304840, 2685995262536, 207344100099, -20183583343745, -20183583343738, 85760037247, 1110960252307, 18⟩,
  ⟨10716438304840, 14467191711534, 2685995262536, 207344100099, -20183583343744, -20183583343737, 85760037247, 1110960252307, 19⟩,
  ⟨14467191711534, 21700787567301, 3796955514843, 293104137346, -28531758471584, -28531758471579, 85760037247, 1110960252307, 25⟩,
  ⟨21700787567301, 26908976583453, 3796955514843, 293104137346, -28531758471583, -28531758471579, 85760037247, 1110960252307, 18⟩,
  ⟨26908976583453, 33367130963481, 8704871281993, 671968311939, -65411692071054, -65411692071044, 378864174593, 4907915767150, 10⟩,
  ⟨33367130963481, 45045626800699, 8704871281993, 671968311939, -65411692071062, -65411692071053, 378864174593, 4907915767150, 18⟩,
  ⟨45045626800699, 60811596180943, 8704871281993, 671968311939, -65411692071066, -65411692071061, 378864174593, 4907915767150, 24⟩,
  ⟨60811596180943, 103379713507603, 8704871281993, 671968311939, -65411692071068, -65411692071065, 378864174593, 4907915767150, 64⟩,
  ⟨103379713507603, 128190844749427, 57137143459108, 4410674046227, -429350086025995, -429350086025980, 3738705734288, 48432272177115, 6⟩,
  ⟨128190844749427, 173057640411726, 57137143459108, 4410674046227, -429350086026008, -429350086025994, 3738705734288, 48432272177115, 11⟩,
  ⟨173057640411726, 259586460617589, 57137143459108, 4410674046227, -429350086026015, -429350086026007, 3738705734288, 48432272177115, 20⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_1 : cover params1 259586460617588 754584070 rows1_1 = true := by decide +kernel

private def rows1_2 : List Row := [
  ⟨259586460617589, 350441721833745, 57137143459108, 4410674046227, -429350086026014, -429350086026009, 3738705734288, 48432272177115, 21⟩,
  ⟨350441721833745, 473096324475555, 105569415636223, 8149379780515, -793288479981014, -793288479981005, 3738705734288, 48432272177115, 16⟩,
  ⟨473096324475555, 709644486713332, 105569415636223, 8149379780515, -793288479981017, -793288479981013, 3738705734288, 48432272177115, 30⟩,
  ⟨709644486713332, 879959163524531, 105569415636223, 8149379780515, -793288479981016, -793288479981013, 3738705734288, 48432272177115, 21⟩,
  ⟨879959163524531, 1187944870758116, 365140519085784, 28186845075833, -2743803833898115, -2743803833898104, 20037465295318, 259571103449561, 11⟩,
  ⟨1187944870758116, 2019506280288797, 365140519085784, 28186845075833, -2743803833898119, -2743803833898114, 20037465295318, 259571103449561, 30⟩,
  ⟨2019506280288797, 2726333478389875, 624711622535345, 48224310371151, -4694319187815262, -4694319187815253, 20037465295318, 259571103449561, 15⟩,
  ⟨2726333478389875, 4634766913262787, 624711622535345, 48224310371151, -4694319187815265, -4694319187815261, 20037465295318, 259571103449561, 40⟩,
  ⟨4634766913262787, 6256935332904762, 2133705971055596, 164710396408771, -16033472917362992, -16033472917362981, 116486086037620, 1508994348520251, 10⟩,
  ⟨6256935332904762, 9385402999357143, 2133705971055596, 164710396408771, -16033472917362995, -16033472917362990, 116486086037620, 1508994348520251, 19⟩,
  ⟨9385402999357143, 14078104499035714, 3642700319575847, 281196482446391, -27372626646910750, -27372626646910745, 116486086037620, 1508994348520251, 17⟩,
  ⟨14078104499035714, 21117156748553571, 5151694668096098, 397682568484011, -38711780376458521, -38711780376458516, 116486086037620, 1508994348520251, 18⟩,
  ⟨21117156748553571, 35899166472541070, 6660689016616349, 514168654521631, -50050934106006311, -50050934106006305, 116486086037620, 1508994348520251, 29⟩,
  ⟨35899166472541070, 53848749708811605, 14830372381752949, 1144823395080882, -111441021941560437, -111441021941560431, 630654740559251, 8169683365136600, 16⟩,
  ⟨53848749708811605, 72695812106895666, 23000055746889549, 1775478135640133, -172831109777114578, -172831109777114575, 630654740559251, 8169683365136600, 11⟩,
  ⟨72695812106895666, 98139346344309149, 31169739112026149, 2406132876199384, -234221197612668730, -234221197612668726, 630654740559251, 8169683365136600, 11⟩,
  ⟨98139346344309149, 132488117564817351, 39339422477162749, 3036787616758635, -295611285448222892, -295611285448222888, 630654740559251, 8169683365136600, 12⟩,
  ⟨132488117564817351, 198732176347226026, 47509105842299349, 3667442357317886, -357001373283777065, -357001373283777061, 630654740559251, 8169683365136600, 19⟩,
  ⟨198732176347226026, 298098264520839039, 55678789207435949, 4298097097877137, -418391461119331259, -418391461119331252, 630654740559251, 8169683365136600, 24⟩,
  ⟨298098264520839039, 402432657103132702, 55678789207435949, 4298097097877137, -418391461119331259, -418391461119331256, 630654740559251, 8169683365136600, 25⟩,
  ⟨402432657103132702, 603648985654699053, 175206050987444447, 13524946034190662, -1316564471193548018, -1316564471193548007, 9226848936313525, 119527261780008498, 15⟩,
  ⟨603648985654699053, 905473478482048579, 294733312767452945, 22751794970504187, -2214737481267764799, -2214737481267764788, 9226848936313525, 119527261780008498, 14⟩,
  ⟨905473478482048579, 1358210217723072868, 414260574547461443, 31978643906817712, -3112910491341981595, -3112910491341981586, 9226848936313525, 119527261780008498, 15⟩,
  ⟨1358210217723072868, 1833583793926148371, 414260574547461443, 31978643906817712, -3112910491341981594, -3112910491341981587, 9226848936313525, 119527261780008498, 15⟩,
  ⟨1833583793926148371, 2475338121800300300, 533787836327469941, 41205492843131237, -4011083501416198408, -4011083501416198405, 9226848936313525, 119527261780008498, 16⟩,
  ⟨2475338121800300300, 3069419271032372372, 533787836327469941, 41205492843131237, -4011083501416198406, -4011083501416198400, 9226848936313525, 119527261780008498, 15⟩,
  ⟨3069419271032372372, 3806079896080141741, 653315098107478439, 50432341779444762, -4909256511490415255, -4909256511490415247, 9226848936313525, 119527261780008498, 15⟩,
  ⟨3806079896080141741, 4719539071139375758, 653315098107478439, 50432341779444762, -4909256511490415259, -4909256511490415254, 9226848936313525, 119527261780008498, 19⟩,
  ⟨4719539071139375758, 5852228448212825939, 653315098107478439, 50432341779444762, -4909256511490415263, -4909256511490415258, 9226848936313525, 119527261780008498, 23⟩,
  ⟨5852228448212825939, 7900508405087315017, 653315098107478439, 50432341779444762, -4909256511490415266, -4909256511490415262, 9226848936313525, 119527261780008498, 41⟩,
  ⟨7900508405087315017, 9796630422308270621, 653315098107478439, 50432341779444762, -4909256511490415267, -4909256511490415265, 9226848936313525, 119527261780008498, 38⟩,
  ⟨9796630422308270621, 14694945633462405931, 653315098107478439, 50432341779444762, -4909256511490415268, -4909256511490415266, 9226848936313525, 119527261780008498, 98⟩,
  ⟨14694945633462405931, 18221732585493383354, 653315098107478439, 50432341779444762, -4909256511490415267, -4909256511490415265, 9226848936313525, 119527261780008498, 70⟩,
  ⟨18221732585493383354, 22594948406011795358, 16452404714466969473, 1270035393422432575, -123629585797334598812, -123629585797334598782, 1219603051642987813, 15799089616359491034, 4⟩,
  ⟨22594948406011795358, 28017736023454626243, 16452404714466969473, 1270035393422432575, -123629585797334598836, -123629585797334598811, 1219603051642987813, 15799089616359491034, 5⟩,
  ⟨28017736023454626243, 34741992669083736541, 16452404714466969473, 1270035393422432575, -123629585797334598854, -123629585797334598835, 1219603051642987813, 15799089616359491034, 6⟩,
  ⟨34741992669083736541, 43080070909663833310, 16452404714466969473, 1270035393422432575, -123629585797334598869, -123629585797334598853, 1219603051642987813, 15799089616359491034, 7⟩,
  ⟨43080070909663833310, 53419287927983153304, 16452404714466969473, 1270035393422432575, -123629585797334598881, -123629585797334598868, 1219603051642987813, 15799089616359491034, 9⟩,
  ⟨53419287927983153304, 66239917030699110096, 16452404714466969473, 1270035393422432575, -123629585797334598891, -123629585797334598880, 1219603051642987813, 15799089616359491034, 11⟩,
  ⟨66239917030699110096, 82137497118066896519, 16452404714466969473, 1270035393422432575, -123629585797334598898, -123629585797334598890, 1219603051642987813, 15799089616359491034, 13⟩,
  ⟨82137497118066896519, 101850496426402951683, 16452404714466969473, 1270035393422432575, -123629585797334598904, -123629585797334598897, 1219603051642987813, 15799089616359491034, 16⟩,
  ⟨101850496426402951683, 126294615568739660086, 16452404714466969473, 1270035393422432575, -123629585797334598908, -123629585797334598903, 1219603051642987813, 15799089616359491034, 20⟩,
  ⟨126294615568739660086, 170497731017798541116, 16452404714466969473, 1270035393422432575, -123629585797334598912, -123629585797334598907, 1219603051642987813, 15799089616359491034, 35⟩,
  ⟨170497731017798541116, 230171936874028030506, 16452404714466969473, 1270035393422432575, -123629585797334598914, -123629585797334598911, 1219603051642987813, 15799089616359491034, 47⟩,
  ⟨230171936874028030506, 345257905311042045759, 16452404714466969473, 1270035393422432575, -123629585797334598915, -123629585797334598913, 1219603051642987813, 15799089616359491034, 91⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_2 : cover params1 345257905311042045758 259586460617589 rows1_2 = true := by decide +kernel

private def rows1_3 : List Row := [
  ⟨345257905311042045759, 428119802585692136741, 361299588620165849967, 27890346313514071888, -2714941631029870761112, -2714941631029870761080, 26620310920091639313, 344847183905698880494, 3⟩,
  ⟨428119802585692136741, 530868555206258249558, 361299588620165849967, 27890346313514071888, -2714941631029870761135, -2714941631029870761111, 26620310920091639313, 344847183905698880494, 4⟩,
  ⟨530868555206258249558, 658277008455760229451, 361299588620165849967, 27890346313514071888, -2714941631029870761153, -2714941631029870761134, 26620310920091639313, 344847183905698880494, 5⟩,
  ⟨658277008455760229451, 888673961415276309758, 361299588620165849967, 27890346313514071888, -2714941631029870761168, -2714941631029870761152, 26620310920091639313, 344847183905698880494, 9⟩,
  ⟨888673961415276309758, 1333010942122914464637, 361299588620165849967, 27890346313514071888, -2714941631029870761176, -2714941631029870761167, 26620310920091639313, 344847183905698880494, 16⟩,
  ⟨1333010942122914464637, 1999516413184371696955, 706146772525864730461, 54510657233605711201, -5306253676262406923475, -5306253676262406923465, 26620310920091639313, 344847183905698880494, 13⟩,
  ⟨1999516413184371696955, 2699347157798901790889, 1050993956431563610955, 81130968153697350514, -7897565721494943085783, -7897565721494943085779, 26620310920091639313, 344847183905698880494, 9⟩,
  ⟨2699347157798901790889, 3644118663028517417700, 1740688324242961371943, 134371589993880629140, -13080189811960015410414, -13080189811960015410409, 26620310920091639313, 344847183905698880494, 8⟩,
  ⟨3644118663028517417700, 4518707142155361597948, 1740688324242961371943, 134371589993880629140, -13080189811960015410410, -13080189811960015410398, 26620310920091639313, 344847183905698880494, 7⟩,
  ⟨4518707142155361597948, 5603196856272648381455, 7258243266734143459847, 560296564715346858148, -54541182535680594007675, -54541182535680594007630, 26620310920091639313, 344847183905698880494, 2⟩,
  ⟨5603196856272648381455, 6947964101778083993004, 7258243266734143459847, 560296564715346858148, -54541182535680594007707, -54541182535680594007674, 26620310920091639313, 344847183905698880494, 3⟩,
  ⟨6947964101778083993004, 10421946152667125989506, 6568548898922745698859, 507055942875163579522, -49358558445215521683058, -49358558445215521683036, 26620310920091639313, 344847183905698880494, 7⟩,
  ⟨10421946152667125989506, 15632919229000688984259, 7258243266734143459847, 560296564715346858148, -54541182535680594007749, -54541182535680594007740, 26620310920091639313, 344847183905698880494, 10⟩,
  ⟨15632919229000688984259, 21104440959150930128749, 7947937634545541220835, 613537186555530136774, -59723806626145666332451, -59723806626145666332447, 26620310920091639313, 344847183905698880494, 9⟩,
  ⟨21104440959150930128749, 28490995294853755673811, 8292784818451240101329, 640157497475621776087, -62315118671378202494810, -62315118671378202494806, 26620310920091639313, 344847183905698880494, 12⟩,
  ⟨28490995294853755673811, 42736492942280633510716, 8637632002356938981823, 666777808395713415400, -64906430716610738657182, -64906430716610738657178, 26620310920091639313, 344847183905698880494, 22⟩,
  ⟨42736492942280633510716, 64104739413420950266074, 17620111188619576844140, 1360175927711518470113, -132404173478454013476759, -132404173478454013476751, 693398119315805054713, 8982479186262637862317, 16⟩,
  ⟨64104739413420950266074, 96157109120131425399111, 26602590374882214706457, 2053574047027323524826, -199901916240297288296355, -199901916240297288296347, 693398119315805054713, 8982479186262637862317, 16⟩,
  ⟨96157109120131425399111, 129812097312177424288799, 35585069561144852568774, 2746972166343128579539, -267399659002140563115970, -267399659002140563115961, 693398119315805054713, 8982479186262637862317, 13⟩,
  ⟨129812097312177424288799, 194718145968266136433198, 35585069561144852568774, 2746972166343128579539, -267399659002140563115972, -267399659002140563115968, 693398119315805054713, 8982479186262637862317, 24⟩,
  ⟨194718145968266136433198, 292077218952399204649797, 80152618308552342999865, 6187342452002062213791, -602297060766124401051590, -602297060766124401051583, 3440370285658933634252, 44567548747407490431091, 16⟩,
  ⟨292077218952399204649797, 438115828428598806974695, 124720167055959833430956, 9627712737660995848043, -937194462530108238987228, -937194462530108238987220, 3440370285658933634252, 44567548747407490431091, 16⟩,
  ⟨438115828428598806974695, 657173742642898210462042, 169287715803367323862047, 13068083023319929482295, -1272091864294092076922882, -1272091864294092076922875, 3440370285658933634252, 44567548747407490431091, 17⟩,
  ⟨657173742642898210462042, 887184552567912584123756, 169287715803367323862047, 13068083023319929482295, -1272091864294092076922881, -1272091864294092076922874, 3440370285658933634252, 44567548747407490431091, 18⟩,
  ⟨887184552567912584123756, 1197699145966681988567070, 213855264550774814293138, 16508453308978863116547, -1606989266058075914858564, -1606989266058075914858558, 3440370285658933634252, 44567548747407490431091, 19⟩,
  ⟨1197699145966681988567070, 1796548718950022982850605, 213855264550774814293138, 16508453308978863116547, -1606989266058075914858565, -1606989266058075914858562, 3440370285658933634252, 44567548747407490431091, 37⟩,
  ⟨1796548718950022982850605, 2425340770582531026848316, 899988606950506747603643, 69474183521574386100440, -6762854465996287497370003, -6762854465996287497369989, 52965730212595522983893, 686133342399731933310505, 10⟩,
  ⟨2425340770582531026848316, 4123079309990302745642137, 899988606950506747603643, 69474183521574386100440, -6762854465996287497370009, -6762854465996287497370002, 52965730212595522983893, 686133342399731933310505, 25⟩,
  ⟨4123079309990302745642137, 6184618964985454118463205, 1586121949350238680914148, 122439913734169909084333, -11918719665934499079881481, -11918719665934499079881476, 52965730212595522983893, 686133342399731933310505, 17⟩,
  ⟨6184618964985454118463205, 9276928447478181177694807, 2272255291749970614224653, 175405643946765432068226, -17074584865872710662392970, -17074584865872710662392965, 52965730212595522983893, 686133342399731933310505, 18⟩,
  ⟨9276928447478181177694807, 13915392671217271766542210, 2958388634149702547535158, 228371374159360955052119, -22230450065810922244904480, -22230450065810922244904473, 52965730212595522983893, 686133342399731933310505, 21⟩,
  ⟨13915392671217271766542210, 18785780106143316884831983, 2958388634149702547535158, 228371374159360955052119, -22230450065810922244904480, -22230450065810922244904475, 52965730212595522983893, 686133342399731933310505, 22⟩,
  ⟨18785780106143316884831983, 25360803143293477794523177, 6602910610699137028380821, 509708478531317433088131, -49616765331560056072320508, -49616765331560056072320500, 281337104371956478036012, 3644521976549434480845663, 13⟩,
  ⟨25360803143293477794523177, 34237084243446195022606288, 6602910610699137028380821, 509708478531317433088131, -49616765331560056072320509, -49616765331560056072320506, 281337104371956478036012, 3644521976549434480845663, 18⟩,
  ⟨34237084243446195022606288, 42453984461873281828031797, 6602910610699137028380821, 509708478531317433088131, -49616765331560056072320507, -49616765331560056072320501, 281337104371956478036012, 3644521976549434480845663, 17⟩,
  ⟨42453984461873281828031797, 52642940732722869466759428, 10247432587248571509226484, 791045582903273911124143, -77003080597309189899736581, -77003080597309189899736573, 281337104371956478036012, 3644521976549434480845663, 13⟩,
  ⟨52642940732722869466759428, 65277246508576358138781690, 10247432587248571509226484, 791045582903273911124143, -77003080597309189899736586, -77003080597309189899736580, 281337104371956478036012, 3644521976549434480845663, 16⟩,
  ⟨65277246508576358138781690, 88124282786578083487355281, 10247432587248571509226484, 791045582903273911124143, -77003080597309189899736590, -77003080597309189899736585, 281337104371956478036012, 3644521976549434480845663, 29⟩,
  ⟨88124282786578083487355281, 118967781761880412707929629, 10247432587248571509226484, 791045582903273911124143, -77003080597309189899736592, -77003080597309189899736589, 281337104371956478036012, 3644521976549434480845663, 39⟩,
  ⟨118967781761880412707929629, 178451672642820619061894443, 10247432587248571509226484, 791045582903273911124143, -77003080597309189899736592, -77003080597309189899736590, 281337104371956478036012, 3644521976549434480845663, 76⟩,
  ⟨178451672642820619061894443, 221280074077097567636749109, 126613713023532292591563471, 9773884099211243411525728, -951423282433459412624255351, -951423282433459412624255330, 8982838516307969500401585, 116366280436283721082336987, 5⟩,
  ⟨221280074077097567636749109, 274387291855600983869568895, 126613713023532292591563471, 9773884099211243411525728, -951423282433459412624255366, -951423282433459412624255350, 8982838516307969500401585, 116366280436283721082336987, 6⟩,
  ⟨274387291855600983869568895, 370422844005061328223918008, 126613713023532292591563471, 9773884099211243411525728, -951423282433459412624255380, -951423282433459412624255365, 8982838516307969500401585, 116366280436283721082336987, 10⟩,
  ⟨370422844005061328223918008, 555634266007591992335877012, 126613713023532292591563471, 9773884099211243411525728, -951423282433459412624255387, -951423282433459412624255379, 8982838516307969500401585, 116366280436283721082336987, 19⟩,
  ⟨555634266007591992335877012, 750106259110249189653433966, 126613713023532292591563471, 9773884099211243411525728, -951423282433459412624255387, -951423282433459412624255383, 8982838516307969500401585, 116366280436283721082336987, 20⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_3 : cover params1 750106259110249189653433965 345257905311042045759 rows1_3 = true := by decide +kernel

private def rows1_4 : List Row := [
  ⟨750106259110249189653433966, 1012643449798836406032135854, 242979993459816013673900458, 18756722615519212911927313, -1825843484269609635348774240, -1825843484269609635348774231, 8982838516307969500401585, 116366280436283721082336987, 14⟩,
  ⟨1012643449798836406032135854, 1518965174698254609048203781, 242979993459816013673900458, 18756722615519212911927313, -1825843484269609635348774244, -1825843484269609635348774239, 8982838516307969500401585, 116366280436283721082336987, 27⟩,
  ⟨1518965174698254609048203781, 1883516816625835715219772688, 242979993459816013673900458, 18756722615519212911927313, -1825843484269609635348774243, -1825843484269609635348774240, 8982838516307969500401585, 116366280436283721082336987, 20⟩,
  ⟨1883516816625835715219772688, 2825275224938753572829659032, 845306260815731762104038361, 65253006362865608236183524, -6351950654644979128770841642, -6351950654644979128770841633, 46496283747346395324256211, 602326267355915748430137903, 15⟩,
  ⟨2825275224938753572829659032, 4802967882395881073810420354, 1447632528171647510534176264, 111749290110212003560439735, -10878057825020348622192909060, -10878057825020348622192909052, 46496283747346395324256211, 602326267355915748430137903, 18⟩,
  ⟨4802967882395881073810420354, 6484006641234439449644067477, 2652285062883479007394452070, 204741857604904794208952157, -19930272165771087609037043917, -19930272165771087609037043913, 46496283747346395324256211, 602326267355915748430137903, 9⟩,
  ⟨6484006641234439449644067477, 9726009961851659174466101215, 3856937597595310504254727876, 297734425099597584857464579, -28982486506521826595881178794, -28982486506521826595881178787, 46496283747346395324256211, 602326267355915748430137903, 11⟩,
  ⟨9726009961851659174466101215, 16534216935147820596592372065, 5663916399663057749545141585, 437223276341636770830233212, -42560808017647935076147381143, -42560808017647935076147381133, 46496283747346395324256211, 602326267355915748430137903, 16⟩,
  ⟨16534216935147820596592372065, 24801325402721730894888558097, 6868568934374889246405417391, 530215843836329561478745634, -51613022358398674062991516067, -51613022358398674062991516062, 46496283747346395324256211, 602326267355915748430137903, 16⟩,
  ⟨24801325402721730894888558097, 37201988104082596342332837145, 7470895201730804994835555294, 576712127583675956803001845, -56139129528774043556413583549, -56139129528774043556413583543, 46496283747346395324256211, 602326267355915748430137903, 22⟩,
  ⟨37201988104082596342332837145, 50222683940511505062149330145, 7470895201730804994835555294, 576712127583675956803001845, -56139129528774043556413583548, -56139129528774043556413583542, 46496283747346395324256211, 602326267355915748430137903, 23⟩,
  ⟨50222683940511505062149330145, 75334025910767257593223995217, 15544116670817525738101248491, 1199920538914698308930259901, -116804366227923456606249234617, -116804366227923456606249234609, 623208411331022352127258056, 8073221469086720743265693197, 21⟩,
  ⟨75334025910767257593223995217, 101700934979535797750852393542, 15544116670817525738101248491, 1199920538914698308930259901, -116804366227923456606249234617, -116804366227923456606249234614, 623208411331022352127258056, 8073221469086720743265693197, 22⟩,
  ⟨101700934979535797750852393542, 137296262222373326963650731281, 39161454810721772219468190179, 3023049489160418969987777858, -294273969154996326262334120353, -294273969154996326262334120342, 1823128950245720661057517957, 23617338139904246481366941688, 12⟩,
  ⟨137296262222373326963650731281, 205944393333559990445476096921, 39161454810721772219468190179, 3023049489160418969987777858, -294273969154996326262334120359, -294273969154996326262334120352, 1823128950245720661057517957, 23617338139904246481366941688, 23⟩,
  ⟨205944393333559990445476096921, 278024931000305987101392730843, 39161454810721772219468190179, 3023049489160418969987777858, -294273969154996326262334120358, -294273969154996326262334120353, 1823128950245720661057517957, 23617338139904246481366941688, 24⟩,
  ⟨278024931000305987101392730843, 417037396500458980652089096264, 101940247761347790920303322046, 7869227928566558601033073673, -766017541237065522180753126508, -766017541237065522180753126499, 4846178439406139631045295815, 62778792950626018700835131867, 18⟩,
  ⟨417037396500458980652089096264, 563000485275619623880320279956, 101940247761347790920303322046, 7869227928566558601033073673, -766017541237065522180753126507, -766017541237065522180753126502, 4846178439406139631045295815, 62778792950626018700835131867, 19⟩,
  ⟨563000485275619623880320279956, 760050655122086492238432377940, 164719040711973809621138453913, 12715406367972698232078369488, -1237761113319134718099172132693, -1237761113319134718099172132686, 4846178439406139631045295815, 62778792950626018700835131867, 16⟩,
  ⟨760050655122086492238432377940, 1140075982683129738357648566910, 164719040711973809621138453913, 12715406367972698232078369488, -1237761113319134718099172132694, -1237761113319134718099172132690, 4846178439406139631045295815, 62778792950626018700835131867, 30⟩,
  ⟨1140075982683129738357648566910, 1413694218527080875563484222968, 392216874374573637943112039693, 30276991175351536095202034791, -2947265798720338632116763271622, -2947265798720338632116763271611, 17561584807378837863123665303, 227497833662599828321973585780, 10⟩,
  ⟨1413694218527080875563484222968, 1752980830973580285698720436480, 392216874374573637943112039693, 30276991175351536095202034791, -2947265798720338632116763271629, -2947265798720338632116763271621, 17561584807378837863123665303, 227497833662599828321973585780, 12⟩,
  ⟨1752980830973580285698720436480, 2366524121814333385693272589248, 392216874374573637943112039693, 30276991175351536095202034791, -2947265798720338632116763271635, -2947265798720338632116763271628, 17561584807378837863123665303, 227497833662599828321973585780, 21⟩,
  ⟨2366524121814333385693272589248, 3549786182721500078539908883872, 392216874374573637943112039693, 30276991175351536095202034791, -2947265798720338632116763271638, -2947265798720338632116763271634, 17561584807378837863123665303, 227497833662599828321973585780, 40⟩,
  ⟨3549786182721500078539908883872, 4792211346674025106028876993227, 392216874374573637943112039693, 30276991175351536095202034791, -2947265798720338632116763271638, -2947265798720338632116763271635, 17561584807378837863123665303, 227497833662599828321973585780, 42⟩,
  ⟨4792211346674025106028876993227, 5942342069875791131475807471601, 2580799079910041655980645823938, 199223531859488054434335874049, -19393099477723235706718170768882, -19393099477723235706718170768868, 168946540684136518339133839258, 2188582205535468018037533784245, 6⟩,
  ⟨5942342069875791131475807471601, 8022161794332318027492340086661, 2580799079910041655980645823938, 199223531859488054434335874049, -19393099477723235706718170768894, -19393099477723235706718170768881, 168946540684136518339133839258, 2188582205535468018037533784245, 11⟩,
  ⟨8022161794332318027492340086661, 12033242691498477041238510129991, 2580799079910041655980645823938, 199223531859488054434335874049, -19393099477723235706718170768900, -19393099477723235706718170768893, 168946540684136518339133839258, 2188582205535468018037533784245, 21⟩,
  ⟨12033242691498477041238510129991, 16244877633522944005671988675487, 2580799079910041655980645823938, 199223531859488054434335874049, -19393099477723235706718170768899, -19393099477723235706718170768894, 168946540684136518339133839258, 2188582205535468018037533784245, 22⟩,
  ⟨16244877633522944005671988675487, 21930584805255974407657184711907, 4769381285445509674018179608183, 368170072543624572773469713307, -35838933156726132781319578266215, -35838933156726132781319578266206, 168946540684136518339133839258, 2188582205535468018037533784245, 16⟩,
  ⟨21930584805255974407657184711907, 37281994168935156493017214010241, 4769381285445509674018179608183, 368170072543624572773469713307, -35838933156726132781319578266218, -35838933156726132781319578266214, 168946540684136518339133839258, 2188582205535468018037533784245, 42⟩,
  ⟨37281994168935156493017214010241, 50330692128062461265573238913825, 16496726061871997040092072608794, 1273456758315010236659542979179, -123962633149181295418560142296030, -123962633149181295418560142296017, 905286685771385663886073265872, 11727344776426487366073893000611, 11⟩,
  ⟨50330692128062461265573238913825, 75496038192093691898359858370737, 16496726061871997040092072608794, 1273456758315010236659542979179, -123962633149181295418560142296036, -123962633149181295418560142296029, 905286685771385663886073265872, 11727344776426487366073893000611, 20⟩,
  ⟨75496038192093691898359858370737, 101919651559326484062785808800494, 16496726061871997040092072608794, 1273456758315010236659542979179, -123962633149181295418560142296035, -123962633149181295418560142296030, 905286685771385663886073265872, 11727344776426487366073893000611, 21⟩,
  ⟨101919651559326484062785808800494, 137591529605090753484760841880666, 28224070838298484406165965609405, 2178743444086395900545616245051, -212086333141636458055800706325901, -212086333141636458055800706325892, 905286685771385663886073265872, 11727344776426487366073893000611, 17⟩,
  ⟨137591529605090753484760841880666, 206387294407636130227141262820999, 28224070838298484406165965609405, 2178743444086395900545616245051, -212086333141636458055800706325904, -212086333141636458055800706325900, 905286685771385663886073265872, 11727344776426487366073893000611, 32⟩,
  ⟨206387294407636130227141262820999, 278622847450308775806640704808348, 28224070838298484406165965609405, 2178743444086395900545616245051, -212086333141636458055800706325904, -212086333141636458055800706325900, 905286685771385663886073265872, 11727344776426487366073893000611, 34⟩,
  ⟨278622847450308775806640704808348, 376140844057916847338964951491269, 124623628129620424990737755438231, 9620260462116969266068538246076, -936469032559000994860443389333560, -936469032559000994860443389333548, 7441517018030573365522922001025, 96399557291321940584571789828826, 11⟩,
  ⟨376140844057916847338964951491269, 639439434898458640476240417535157, 124623628129620424990737755438231, 9620260462116969266068538246076, -936469032559000994860443389333565, -936469032559000994860443389333559, 7441517018030573365522922001025, 96399557291321940584571789828826, 28⟩,
  ⟨639439434898458640476240417535157, 959159152347687960714360626302735, 221023185420942365575309545267057, 17061777480147542631591460247101, -1660851731976365531665086072341260, -1660851731976365531665086072341254, 7441517018030573365522922001025, 96399557291321940584571789828826, 19⟩,
  ⟨959159152347687960714360626302735, 1294864855669378746964386845508692, 221023185420942365575309545267057, 17061777480147542631591460247101, -1660851731976365531665086072341259, -1660851731976365531665086072341253, 7441517018030573365522922001025, 96399557291321940584571789828826, 20⟩,
  ⟨1294864855669378746964386845508692, 1605632421030029646235839688430778, 317422742712264306159881335095883, 24503294498178115997114382248126, -2385234431393730068469728755348992, -2385234431393730068469728755348985, 7441517018030573365522922001025, 96399557291321940584571789828826, 13⟩,
  ⟨1605632421030029646235839688430778, 2167603768390540022418383579381550, 317422742712264306159881335095883, 24503294498178115997114382248126, -2385234431393730068469728755348997, -2385234431393730068469728755348991, 7441517018030573365522922001025, 96399557291321940584571789828826, 23⟩,
  ⟨2167603768390540022418383579381550, 3684926406263918038111252084948635, 317422742712264306159881335095883, 24503294498178115997114382248126, -2385234431393730068469728755348999, -2385234431393730068469728755348996, 7441517018030573365522922001025, 96399557291321940584571789828826, 62⟩,
  ⟨3684926406263918038111252084948635, 4569308743767258367257952585336307, 2000936013564907777543859800404124, 154461284007099269348209215489781, -15035789287779744947623015215101829, -15035789287779744947623015215101812, 129957989508921153351094833241655, 1683513270852643471383978465308241, 6⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_4 : cover params1 4569308743767258367257952585336306 750106259110249189653433966 rows1_4 = true := by decide +kernel

private def rows1_5 : List Row := [
  ⟨4569308743767258367257952585336307, 5665942842271400375399861205817020, 2000936013564907777543859800404124, 154461284007099269348209215489781, -15035789287779744947623015215101842, -15035789287779744947623015215101828, 129957989508921153351094833241655, 1683513270852643471383978465308241, 8⟩,
  ⟨5665942842271400375399861205817020, 7025769124416536465495827895213104, 2000936013564907777543859800404124, 154461284007099269348209215489781, -15035789287779744947623015215101852, -15035789287779744947623015215101841, 129957989508921153351094833241655, 1683513270852643471383978465308241, 9⟩,
  ⟨7025769124416536465495827895213104, 9484788317962324228419367658537690, 2000936013564907777543859800404124, 154461284007099269348209215489781, -15035789287779744947623015215101861, -15035789287779744947623015215101851, 129957989508921153351094833241655, 1683513270852643471383978465308241, 16⟩,
  ⟨9484788317962324228419367658537690, 12804464229249137708366146339025881, 2000936013564907777543859800404124, 154461284007099269348209215489781, -15035789287779744947623015215101866, -15035789287779744947623015215101860, 129957989508921153351094833241655, 1683513270852643471383978465308241, 22⟩,
  ⟨12804464229249137708366146339025881, 21767589189723534104222448776343997, 2000936013564907777543859800404124, 154461284007099269348209215489781, -15035789287779744947623015215101868, -15035789287779744947623015215101865, 129957989508921153351094833241655, 1683513270852643471383978465308241, 59⟩,
  ⟨21767589189723534104222448776343997, 26991810595257182289235836482666556, 11688193338677182359103277467328861, 902264409544417500092140910690560, -87829501295284739617268362535262319, -87829501295284739617268362535262304, 747803125537318230743931695200779, 9687257325112274581559417666924737, 6⟩,
  ⟨26991810595257182289235836482666556, 36438944303597196090468379251599850, 11688193338677182359103277467328861, 902264409544417500092140910690560, -87829501295284739617268362535262332, -87829501295284739617268362535262318, 747803125537318230743931695200779, 9687257325112274581559417666924737, 11⟩,
  ⟨36438944303597196090468379251599850, 54658416455395794135702568877399775, 11688193338677182359103277467328861, 902264409544417500092140910690560, -87829501295284739617268362535262339, -87829501295284739617268362535262331, 747803125537318230743931695200779, 9687257325112274581559417666924737, 21⟩,
  ⟨54658416455395794135702568877399775, 73788862214784322083198467984489696, 11688193338677182359103277467328861, 902264409544417500092140910690560, -87829501295284739617268362535262338, -87829501295284739617268362535262334, 747803125537318230743931695200779, 9687257325112274581559417666924737, 22⟩,
  ⟨73788862214784322083198467984489696, 91498189146332559383166100300767223, 21375450663789456940662695134253598, 1650067535081735730836072605891339, -160623213302789734286913709855422866, -160623213302789734286913709855422856, 747803125537318230743931695200779, 9687257325112274581559417666924737, 11⟩,
  ⟨91498189146332559383166100300767223, 113457754541452373635125964372951356, 21375450663789456940662695134253598, 1650067535081735730836072605891339, -160623213302789734286913709855422873, -160623213302789734286913709855422865, 747803125537318230743931695200779, 9687257325112274581559417666924737, 14⟩,
  ⟨113457754541452373635125964372951356, 140687615631400943307556195822459681, 21375450663789456940662695134253598, 1650067535081735730836072605891339, -160623213302789734286913709855422879, -160623213302789734286913709855422872, 747803125537318230743931695200779, 9687257325112274581559417666924737, 17⟩,
  ⟨140687615631400943307556195822459681, 189928281102391273465200864360320569, 21375450663789456940662695134253598, 1650067535081735730836072605891339, -160623213302789734286913709855422884, -160623213302789734286913709855422878, 747803125537318230743931695200779, 9687257325112274581559417666924737, 30⟩,
  ⟨189928281102391273465200864360320569, 256403179488228219178021166886432768, 21375450663789456940662695134253598, 1650067535081735730836072605891339, -160623213302789734286913709855422887, -160623213302789734286913709855422883, 747803125537318230743931695200779, 9687257325112274581559417666924737, 41⟩,
  ⟨256403179488228219178021166886432768, 317939942565402991780746246939176632, 21375450663789456940662695134253598, 1650067535081735730836072605891339, -160623213302789734286913709855422888, -160623213302789734286913709855422886, 747803125537318230743931695200779, 9687257325112274581559417666924737, 38⟩,
  ⟨317939942565402991780746246939176632, 476909913848104487671119370408764948, 21375450663789456940662695134253598, 1650067535081735730836072605891339, -160623213302789734286913709855422889, -160623213302789734286913709855422887, 747803125537318230743931695200779, 9687257325112274581559417666924737, 97⟩,
  ⟨476909913848104487671119370408764948, 591368293171649564712188019306868535, 21375450663789456940662695134253598, 1650067535081735730836072605891339, -160623213302789734286913709855422888, -160623213302789734286913709855422886, 747803125537318230743931695200779, 9687257325112274581559417666924737, 70⟩,
  ⟨591368293171649564712188019306868535, 733296683532845460243113143940516983, 522698073256059241157464100889011089, 40349423967498975770809674236592915, -3927750831274458617555574383850310145, -3927750831274458617555574383850310117, 38699356432417240039973601630701576, 501322622592269784216801405754757491, 4⟩,
  ⟨733296683532845460243113143940516983, 909287887580728370701460298486241058, 522698073256059241157464100889011089, 40349423967498975770809674236592915, -3927750831274458617555574383850310167, -3927750831274458617555574383850310144, 38699356432417240039973601630701576, 501322622592269784216801405754757491, 5⟩,
  ⟨909287887580728370701460298486241058, 1127516980600103179669810770122938911, 522698073256059241157464100889011089, 40349423967498975770809674236592915, -3927750831274458617555574383850310183, -3927750831274458617555574383850310166, 38699356432417240039973601630701576, 501322622592269784216801405754757491, 6⟩,
  ⟨1127516980600103179669810770122938911, 1398121055944127942790565354952444249, 522698073256059241157464100889011089, 40349423967498975770809674236592915, -3927750831274458617555574383850310196, -3927750831274458617555574383850310182, 38699356432417240039973601630701576, 501322622592269784216801405754757491, 7⟩,
  ⟨1398121055944127942790565354952444249, 1733670109370718649060301040141030868, 522698073256059241157464100889011089, 40349423967498975770809674236592915, -3927750831274458617555574383850310205, -3927750831274458617555574383850310195, 38699356432417240039973601630701576, 501322622592269784216801405754757491, 9⟩,
  ⟨1733670109370718649060301040141030868, 2340454647650470176231406404190391671, 522698073256059241157464100889011089, 40349423967498975770809674236592915, -3927750831274458617555574383850310213, -3927750831274458617555574383850310204, 38699356432417240039973601630701576, 501322622592269784216801405754757491, 16⟩,
  ⟨2340454647650470176231406404190391671, 3510681971475705264347109606285587506, 522698073256059241157464100889011089, 40349423967498975770809674236592915, -3927750831274458617555574383850310216, -3927750831274458617555574383850310212, 38699356432417240039973601630701576, 501322622592269784216801405754757491, 30⟩,
  ⟨3510681971475705264347109606285587506, 4353245644629874527790415911794128507, 522698073256059241157464100889011089, 40349423967498975770809674236592915, -3927750831274458617555574383850310215, -3927750831274458617555574383850310212, 38699356432417240039973601630701576, 501322622592269784216801405754757491, 21⟩,
  ⟨4353245644629874527790415911794128507, 5398024599341044414460115730624719348, 1546718769104388266531729607532779669, 119398204367415191581592950103887406, -11622629280520586118379809441695507851, -11622629280520586118379809441695507839, 79048780399916215810783275867294491, 1024020695848329025374265506643768580, 9⟩,
  ⟨5398024599341044414460115730624719348, 6693550503182895073930543505974651991, 1546718769104388266531729607532779669, 119398204367415191581592950103887406, -11622629280520586118379809441695507859, -11622629280520586118379809441695507850, 79048780399916215810783275867294491, 1024020695848329025374265506643768580, 11⟩,
  ⟨6693550503182895073930543505974651991, 9036293179296908349806233733065780187, 1546718769104388266531729607532779669, 119398204367415191581592950103887406, -11622629280520586118379809441695507866, -11622629280520586118379809441695507858, 79048780399916215810783275867294491, 1024020695848329025374265506643768580, 20⟩,
  ⟨9036293179296908349806233733065780187, 12198995792050826272238415539638803252, 1546718769104388266531729607532779669, 119398204367415191581592950103887406, -11622629280520586118379809441695507871, -11622629280520586118379809441695507865, 79048780399916215810783275867294491, 1024020695848329025374265506643768580, 27⟩,
  ⟨12198995792050826272238415539638803252, 18298493688076239408357623309458204878, 1546718769104388266531729607532779669, 119398204367415191581592950103887406, -11622629280520586118379809441695507872, -11622629280520586118379809441695507870, 79048780399916215810783275867294491, 1024020695848329025374265506643768580, 52⟩,
  ⟨18298493688076239408357623309458204878, 22690132173214536866363452903728174048, 1546718769104388266531729607532779669, 119398204367415191581592950103887406, -11622629280520586118379809441695507872, -11622629280520586118379809441695507869, 79048780399916215810783275867294491, 1024020695848329025374265506643768580, 37⟩,
  ⟨22690132173214536866363452903728174048, 28135763894786025714290681600622935819, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260778, -100675912693410816447862710591409260758, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 6⟩,
  ⟨28135763894786025714290681600622935819, 34888347229534671885720445184772440415, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260793, -100675912693410816447862710591409260777, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 7⟩,
  ⟨34888347229534671885720445184772440415, 43261550564622993138293352029117826114, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260805, -100675912693410816447862710591409260792, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 9⟩,
  ⟨43261550564622993138293352029117826114, 53644322700132511491483756516106104381, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260814, -100675912693410816447862710591409260804, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 11⟩,
  ⟨53644322700132511491483756516106104381, 66518960148164314249439858079971569432, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260822, -100675912693410816447862710591409260813, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 13⟩,
  ⟨66518960148164314249439858079971569432, 82483510583723749669305424019164746095, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260828, -100675912693410816447862710591409260821, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 16⟩,
  ⟨82483510583723749669305424019164746095, 111352739288027062053562322425872407228, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260833, -100675912693410816447862710591409260827, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 28⟩,
  ⟨111352739288027062053562322425872407228, 150326198038836533772309135274927749757, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260836, -100675912693410816447862710591409260832, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 38⟩,
  ⟨150326198038836533772309135274927749757, 202940367352429320592617332621152462171, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260837, -100675912693410816447862710591409260835, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 51⟩,
  ⟨202940367352429320592617332621152462171, 304410551028643980888925998931728693256, 13397770848683435157628102366906005932, 1034234415339237748463526876698393739, -100675912693410816447862710591409260837, -100675912693410816447862710591409260835, 914836210971822556881933926594506333, 11851052079579046891096372759373226263, 99⟩,
  ⟨304410551028643980888925998931728693256, 377469083275518536302268238675343579637, 253010927355880879728402215363681333039, 19531055687078102029225417707165593635, -1901219711894284926391011691795080448287, -1901219711894284926391011691795080448261, 18496821271738864280761890830467199896, 239613156507197444570774112996775327107, 4⟩,
  ⟨377469083275518536302268238675343579637, 468061663261642985014812615957426038749, 253010927355880879728402215363681333039, 19531055687078102029225417707165593635, -1901219711894284926391011691795080448306, -1901219711894284926391011691795080448286, 18496821271738864280761890830467199896, 239613156507197444570774112996775327107, 5⟩,
  ⟨468061663261642985014812615957426038749, 580396462444437301418367643787208288048, 253010927355880879728402215363681333039, 19531055687078102029225417707165593635, -1901219711894284926391011691795080448321, -1901219711894284926391011691795080448305, 18496821271738864280761890830467199896, 239613156507197444570774112996775327107, 6⟩,
  ⟨580396462444437301418367643787208288048, 719691613431102253758775878296138277179, 253010927355880879728402215363681333039, 19531055687078102029225417707165593635, -1901219711894284926391011691795080448332, -1901219711894284926391011691795080448320, 18496821271738864280761890830467199896, 239613156507197444570774112996775327107, 8⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_5 : cover params1 719691613431102253758775878296138277178 4569308743767258367257952585336307 rows1_5 = true := by decide +kernel

private def rows1_6 : List Row := [
  ⟨719691613431102253758775878296138277179, 971583678131988042574347435699786674191, 253010927355880879728402215363681333039, 19531055687078102029225417707165593635, -1901219711894284926391011691795080448341, -1901219711894284926391011691795080448331, 18496821271738864280761890830467199896, 239613156507197444570774112996775327107, 13⟩,
  ⟨971583678131988042574347435699786674191, 1651692252824379672376390640689637346124, 253010927355880879728402215363681333039, 19531055687078102029225417707165593635, -1901219711894284926391011691795080448345, -1901219711894284926391011691795080448340, 18496821271738864280761890830467199896, 239613156507197444570774112996775327107, 35⟩,
  ⟨1651692252824379672376390640689637346124, 2477538379236569508564585961034456019186, 745635011218959204027578543724137993185, 57558932645895068339212726244798387166, -5602983222989443962725172364793832084265, -5602983222989443962725172364793832084254, 38027876958816966309987308537632793531, 492624083863078324299176328360456660146, 15⟩,
  ⟨2477538379236569508564585961034456019186, 3716307568854854262846878941551684028779, 1238259095082037528326754872084594653331, 95586809604712034649200034782431180697, -9304746734084602999059333037792583720205, -9304746734084602999059333037792583720195, 38027876958816966309987308537632793531, 492624083863078324299176328360456660146, 13⟩,
  ⟨3716307568854854262846878941551684028779, 6317722867053252246839694200637862848924, 1730883178945115852625931200445051313477, 133614686563529000959187343320063974228, -13006510245179762035393493710791335356158, -13006510245179762035393493710791335356150, 38027876958816966309987308537632793531, 492624083863078324299176328360456660146, 20⟩,
  ⟨6317722867053252246839694200637862848924, 8528925870521890533233587170861114846047, 2223507262808194176925107528805507973623, 171642563522345967269174651857696767759, -16708273756274921071727654383790086992119, -16708273756274921071727654383790086992113, 38027876958816966309987308537632793531, 492624083863078324299176328360456660146, 13⟩,
  ⟨8528925870521890533233587170861114846047, 11514049925204552219865342680662505042163, 2716131346671272501224283857165964633769, 209670440481162933579161960395329561290, -20410037267370080108061815056788838628095, -20410037267370080108061815056788838628091, 38027876958816966309987308537632793531, 492624083863078324299176328360456660146, 15⟩,
  ⟨11514049925204552219865342680662505042163, 15543967399026145496818212618894381806920, 3208755430534350825523460185526421293915, 247698317439979899889149268932962354821, -24111800778465239144395975729787590264093, -24111800778465239144395975729787590264085, 38027876958816966309987308537632793531, 492624083863078324299176328360456660146, 17⟩,
  ⟨15543967399026145496818212618894381806920, 26424744578344447344590961452120449071764, 3208755430534350825523460185526421293915, 247698317439979899889149268932962354821, -24111800778465239144395975729787590264096, -24111800778465239144395975729787590264092, 38027876958816966309987308537632793531, 492624083863078324299176328360456660146, 44⟩,
  ⟨26424744578344447344590961452120449071764, 35673405180765003915197797960362606246881, 13327645806000481626393017070466141835806, 1028821146718736565866584384269482212815, -100148966624956115613918063592149112692437, -100148966624956115613918063592149112692425, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 9⟩,
  ⟨35673405180765003915197797960362606246881, 53510107771147505872796696940543909370321, 13327645806000481626393017070466141835806, 1028821146718736565866584384269482212815, -100148966624956115613918063592149112692439, -100148966624956115613918063592149112692434, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 18⟩,
  ⟨53510107771147505872796696940543909370321, 90967183210950759983754384798924645929545, 33565426556932743228132130840345582919588, 2591066805276249897821454614942521928803, -252223298317937868552962239316872157549175, -252223298317937868552962239316872157549165, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 15⟩,
  ⟨90967183210950759983754384798924645929545, 154644211458616291972382454158171898080226, 84159878434263397232479915265044185629043, 6496680951670033227708630191625121218773, -632409127550392250900572678628679769691078, -632409127550392250900572678628679769691063, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 10⟩,
  ⟨154644211458616291972382454158171898080226, 231966317187924437958573681237257847120339, 165111001437992443639436370344561949964171, 12745663585900086555528111114317280082725, -1240706454322319262656749381527571949118190, -1240706454322319262656749381527571949118178, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 7⟩,
  ⟨231966317187924437958573681237257847120339, 313154528203697991244074469670298093612457, 327013247445450536453349280503597478634427, 25243628854360193211167072959701597810629, -2457301107866173286169102787325356307972545, -2457301107866173286169102787325356307972508, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 4⟩,
  ⟨313154528203697991244074469670298093612457, 469731792305546986866111704505447140418685, 327013247445450536453349280503597478634427, 25243628854360193211167072959701597810629, -2457301107866173286169102787325356307972560, -2457301107866173286169102787325356307972544, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 7⟩,
  ⟨469731792305546986866111704505447140418685, 704597688458320480299167556758170710628027, 367488808947315059656827508043356360801991, 28368120171475219875076813421047677242605, -2761449771252136792047191138774802397686187, -2761449771252136792047191138774802397686179, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 9⟩,
  ⟨704597688458320480299167556758170710628027, 1056896532687480720448751335137256065942040, 397845480073713452059436178698175522427664, 30711488659311489873009118767057236816587, -2989561268791609421455757402361886964971428, -2989561268791609421455757402361886964971421, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 12⟩,
  ⟨1056896532687480720448751335137256065942040, 1796724105568717224762877269733335312101468, 418083260824645713661175292468054963511446, 32273734317869003204963988997730276532575, -3141635600484591174394801578086610009828280, -3141635600484591174394801578086610009828273, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 23⟩,
  ⟨1796724105568717224762877269733335312101468, 2425577542517768253429884314140002671336981, 428202151200111844462044849352994684053337, 33054857147147759870941424113066796390569, -3217672766331082050864323665948971532256731, -3217672766331082050864323665948971532256723, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 20⟩,
  ⟨2425577542517768253429884314140002671336981, 3638366313776652380144826471210004007005471, 428202151200111844462044849352994684053337, 33054857147147759870941424113066796390569, -3217672766331082050864323665948971532256735, -3217672766331082050864323665948971532256730, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 37⟩,
  ⟨3638366313776652380144826471210004007005471, 4911794523598480713195515736133505409457385, 428202151200111844462044849352994684053337, 33054857147147759870941424113066796390569, -3217672766331082050864323665948971532256735, -3217672766331082050864323665948971532256732, 781122829278756665977435115336519857994, 10118890375466130800869556884939720541891, 39⟩,
  ⟨4911794523598480713195515736133505409457385, 6090625209262116084362439512805546707727157, 2579331797576137197573138653002907824861913, 199110265712165315891625979793737298201408, -19382073763832983181655464083556190715968954, -19382073763832983181655464083556190715968938, 166055408565017556020684555680670501810839, 2151129646376025353111093803649913140808576, 6⟩,
  ⟨6090625209262116084362439512805546707727157, 7552375259485023944609424995878877917581674, 2579331797576137197573138653002907824861913, 199110265712165315891625979793737298201408, -19382073763832983181655464083556190715968965, -19382073763832983181655464083556190715968953, 166055408565017556020684555680670501810839, 2151129646376025353111093803649913140808576, 8⟩,
  ⟨7552375259485023944609424995878877917581674, 9364945321761429691315686994889808617801275, 2579331797576137197573138653002907824861913, 199110265712165315891625979793737298201408, -19382073763832983181655464083556190715968973, -19382073763832983181655464083556190715968964, 166055408565017556020684555680670501810839, 2151129646376025353111093803649913140808576, 10⟩,
  ⟨9364945321761429691315686994889808617801275, 12642676184377930083276177443101241634031721, 2579331797576137197573138653002907824861913, 199110265712165315891625979793737298201408, -19382073763832983181655464083556190715968980, -19382073763832983181655464083556190715968972, 166055408565017556020684555680670501810839, 2151129646376025353111093803649913140808576, 17⟩,
  ⟨12642676184377930083276177443101241634031721, 18964014276566895124914266164651862451047581, 2579331797576137197573138653002907824861913, 199110265712165315891625979793737298201408, -19382073763832983181655464083556190715968982, -19382073763832983181655464083556190715968979, 166055408565017556020684555680670501810839, 2151129646376025353111093803649913140808576, 32⟩,
  ⟨18964014276566895124914266164651862451047581, 25601419273365308418634259322280014308914234, 9889125039104436945830509762658636615394315, 763386205701513503695562495061882396415063, -74310622289000850675757532668275791331619269, -74310622289000850675757532668275791331619253, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 9⟩,
  ⟨25601419273365308418634259322280014308914234, 34561916019043166365156250085078019317034215, 9889125039104436945830509762658636615394315, 763386205701513503695562495061882396415063, -74310622289000850675757532668275791331619276, -74310622289000850675757532668275791331619268, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 12⟩,
  ⟨34561916019043166365156250085078019317034215, 46658586625708274592960937614855326077996190, 9889125039104436945830509762658636615394315, 763386205701513503695562495061882396415063, -74310622289000850675757532668275791331619277, -74310622289000850675757532668275791331619274, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 16⟩,
  ⟨46658586625708274592960937614855326077996190, 69987879938562411889441406422282989116994285, 17198918280632736694087880872314365405926717, 1327662145690861691499499010330027494628718, -129239170814168718169859601252995391947269608, -129239170814168718169859601252995391947269599, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 18⟩,
  ⟨69987879938562411889441406422282989116994285, 94483637917059256050745898670082035307942284, 17198918280632736694087880872314365405926717, 1327662145690861691499499010330027494628718, -129239170814168718169859601252995391947269607, -129239170814168718169859601252995391947269602, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 19⟩,
  ⟨94483637917059256050745898670082035307942284, 127552911188029995668506963204610747665722083, 24508711522161036442345251981970094196459119, 1891938085680209879303435525598172592842373, -184167719339336585663961669837714992562919973, -184167719339336585663961669837714992562919964, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 18⟩,
  ⟨127552911188029995668506963204610747665722083, 191329366782044993502760444806916121498583124, 24508711522161036442345251981970094196459119, 1891938085680209879303435525598172592842373, -184167719339336585663961669837714992562919977, -184167719339336585663961669837714992562919972, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 34⟩,
  ⟨191329366782044993502760444806916121498583124, 237248414809735791943422951560575990658243073, 24508711522161036442345251981970094196459119, 1891938085680209879303435525598172592842373, -184167719339336585663961669837714992562919977, -184167719339336585663961669837714992562919976, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 25⟩,
  ⟨237248414809735791943422951560575990658243073, 294188034364072382009844459935114228416221410, 24508711522161036442345251981970094196459119, 1891938085680209879303435525598172592842373, -184167719339336585663961669837714992562919977, -184167719339336585663961669837714992562919974, 564275939989348187803936515268145098213655, 7309793241528299748257371109655728790532402, 31⟩,
  ⟨294188034364072382009844459935114228416221410, 397153846391497715713290020912404208361898903, 154362062374494518402328883001476293969287116, 11915904454070607463624549668857180655267893, -1159934864561187381477872087611009555993170331, -1159934864561187381477872087611009555993170315, 10023966368390397584321114143259008062425520, 129853350852333481959983631019506199772827997, 9⟩,
  ⟨397153846391497715713290020912404208361898903, 595730769587246573569935031368606312542848354, 154362062374494518402328883001476293969287116, 11915904454070607463624549668857180655267893, -1159934864561187381477872087611009555993170338, -1159934864561187381477872087611009555993170330, 10023966368390397584321114143259008062425520, 129853350852333481959983631019506199772827997, 17⟩,
  ⟨595730769587246573569935031368606312542848354, 893596154380869860354902547052909468814272531, 284215413226828000362312514020982493742115113, 21939870822461005047945663812116188717693413, -2135702009783038177291782505384304119423420730, -2135702009783038177291782505384304119423420720, 10023966368390397584321114143259008062425520, 129853350852333481959983631019506199772827997, 14⟩,
  ⟨893596154380869860354902547052909468814272531, 1340394231571304790532353820579364203221408796, 414068764079161482322296145040488693514943110, 31963837190851402632266777955375196780118933, -3111469155004888973105692923157598682853671138, -3111469155004888973105692923157598682853671129, 10023966368390397584321114143259008062425520, 129853350852333481959983631019506199772827997, 14⟩,
  ⟨1340394231571304790532353820579364203221408796, 2010591347356957185798530730869046304832113194, 543922114931494964282279776059994893287771107, 41987803559241800216587892098634204842544453, -4087236300226739768919603340930893246283921559, -4087236300226739768919603340930893246283921552, 10023966368390397584321114143259008062425520, 129853350852333481959983631019506199772827997, 16⟩,
  ⟨2010591347356957185798530730869046304832113194, 2714298318931892200828016486673212511523352811, 673775465783828446242263407079501093060599104, 52011769927632197800909006241893212904969973, -5063003445448590564733513758704187809714171999, -5063003445448590564733513758704187809714171990, 10023966368390397584321114143259008062425520, 129853350852333481959983631019506199772827997, 14⟩,
  ⟨2714298318931892200828016486673212511523352811, 4071447478397838301242024730009818767285029216, 673775465783828446242263407079501093060599104, 52011769927632197800909006241893212904969973, -5063003445448590564733513758704187809714172002, -5063003445448590564733513758704187809714171998, 10023966368390397584321114143259008062425520, 129853350852333481959983631019506199772827997, 27⟩,
  ⟨4071447478397838301242024730009818767285029216, 5048594873213319493540110665212175271433436227, 673775465783828446242263407079501093060599104, 52011769927632197800909006241893212904969973, -5063003445448590564733513758704187809714172000, -5063003445448590564733513758704187809714171995, 10023966368390397584321114143259008062425520, 129853350852333481959983631019506199772827997, 19⟩,
  ⟨5048594873213319493540110665212175271433436227, 6815603078837981316279149398036436616435138906, 1477404282419990374444510445178508385894026205, 114047506223654793186139126627045433872365466, -11101774036119031925280937935181670182858594494, -11101774036119031925280937935181670182858594484, 62035736296022595385230120385152220967395493, 803628816636161928202247038099007292833427101, 16⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_6 : cover params1 6815603078837981316279149398036436616435138905 719691613431102253758775878296138277179 rows1_6 = true := by decide +kernel

private def rows1_7 : List Row := [
  ⟨6815603078837981316279149398036436616435138906, 9201064156431274776976851687349189432187437523, 1477404282419990374444510445178508385894026205, 114047506223654793186139126627045433872365466, -11101774036119031925280937935181670182858594499, -11101774036119031925280937935181670182858594493, 62035736296022595385230120385152220967395493, 803628816636161928202247038099007292833427101, 21⟩,
  ⟨9201064156431274776976851687349189432187437523, 13801596234646912165465277531023784148281156284, 1477404282419990374444510445178508385894026205, 114047506223654793186139126627045433872365466, -11101774036119031925280937935181670182858594501, -11101774036119031925280937935181670182858594498, 62035736296022595385230120385152220967395493, 803628816636161928202247038099007292833427101, 41⟩,
  ⟨13801596234646912165465277531023784148281156284, 17113979330962171085176944138469492343868633792, 1477404282419990374444510445178508385894026205, 114047506223654793186139126627045433872365466, -11101774036119031925280937935181670182858594500, -11101774036119031925280937935181670182858594496, 62035736296022595385230120385152220967395493, 803628816636161928202247038099007292833427101, 30⟩,
  ⟨17113979330962171085176944138469492343868633792, 23103872096798930964988874586933814664222655619, 8190650228736113800424799263991549222303558126, 632273267414296561315925753520379390329222823, -61547640771265600986952113852385833287437395096, -61547640771265600986952113852385833287437395083, 518225761190641768129786626893333956456857357, 6713245946316123425980288818813040836409531921, 10⟩,
  ⟨23103872096798930964988874586933814664222655619, 34655808145198396447483311880400721996333983428, 8190650228736113800424799263991549222303558126, 632273267414296561315925753520379390329222823, -61547640771265600986952113852385833287437395101, -61547640771265600986952113852385833287437395095, 518225761190641768129786626893333956456857357, 6713245946316123425980288818813040836409531921, 19⟩,
  ⟨34655808145198396447483311880400721996333983428, 51983712217797594671224967820601082994500975142, 14903896175052237226405088082804590058713090047, 1150499028604938329445712380413713346786080180, -111993507506412170048623289769589996392016195734, -111993507506412170048623289769589996392016195726, 518225761190641768129786626893333956456857357, 6713245946316123425980288818813040836409531921, 16⟩,
  ⟨51983712217797594671224967820601082994500975142, 77975568326696392006837451730901624491751462713, 21617142121368360652385376901617630895122621968, 1668724789795580097575499007307047303242937537, -162439374241558739110294465686794159496594996387, -162439374241558739110294465686794159496594996377, 518225761190641768129786626893333956456857357, 6713245946316123425980288818813040836409531921, 16⟩,
  ⟨77975568326696392006837451730901624491751462713, 105267017241040129209230559836717193063864474662, 21617142121368360652385376901617630895122621968, 1668724789795580097575499007307047303242937537, -162439374241558739110294465686794159496594996386, -162439374241558739110294465686794159496594996380, 518225761190641768129786626893333956456857357, 6713245946316123425980288818813040836409531921, 17⟩,
  ⟨105267017241040129209230559836717193063864474662, 157900525861560193813845839755075789595796711993, 28330388067684484078365665720430671731532153889, 2186950550986221865705285634200381259699794894, -212885240976705308171965641603998322601173797065, -212885240976705308171965641603998322601173797058, 518225761190641768129786626893333956456857357, 6713245946316123425980288818813040836409531921, 25⟩,
  ⟨157900525861560193813845839755075789595796711993, 213165709913106261648691883669352315954325561190, 28330388067684484078365665720430671731532153889, 2186950550986221865705285634200381259699794894, -212885240976705308171965641603998322601173797064, -212885240976705308171965641603998322601173797061, 518225761190641768129786626893333956456857357, 6713245946316123425980288818813040836409531921, 26⟩,
  ⟨213165709913106261648691883669352315954325561190, 319748564869659392473037825504028473931488341785, 91704410149369575661077285980105056031005993588, 7079077414149307365245643529494477735556242039, -689101589665262493577568100729199130908100191921, -689101589665262493577568100729199130908100191911, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 16⟩,
  ⟨319748564869659392473037825504028473931488341785, 431660562574040179838601064430438439807509261409, 91704410149369575661077285980105056031005993588, 7079077414149307365245643529494477735556242039, -689101589665262493577568100729199130908100191920, -689101589665262493577568100729199130908100191915, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 16⟩,
  ⟨431660562574040179838601064430438439807509261409, 582741759474954242782111436981091893740137502902, 155078432231054667243788906239779440330479833287, 11971204277312392864786001424788574211412689184, -1165317938353819678983170559854399939215026586801, -1165317938353819678983170559854399939215026586796, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 13⟩,
  ⟨582741759474954242782111436981091893740137502902, 874112639212431364173167155471637840610206254353, 218452454312739758826500526499453824629953672986, 16863331140475478364326359320082670687269136329, -1641534287042376864388773018979600747521952981695, -1641534287042376864388773018979600747521952981690, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 18⟩,
  ⟨874112639212431364173167155471637840610206254353, 1311168958818647046259750733207456760915309381529, 281826476394424850409212146759128208929427512685, 21755458003638563863866717215376767163125583474, -2117750635730934049794375478104801555828879376606, -2117750635730934049794375478104801555828879376603, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 21⟩,
  ⟨1311168958818647046259750733207456760915309381529, 1625849508935122337362090909177246383534983633095, 345200498476109941991923767018802593228901352384, 26647584866801649363407075110670863638982030619, -2593966984419491235199977937230002364135805771543, -2593966984419491235199977937230002364135805771535, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 12⟩,
  ⟨1625849508935122337362090909177246383534983633095, 2016053391079551698328992727379785515583379705037, 345200498476109941991923767018802593228901352384, 26647584866801649363407075110670863638982030619, -2593966984419491235199977937230002364135805771548, -2593966984419491235199977937230002364135805771542, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 15⟩,
  ⟨2016053391079551698328992727379785515583379705037, 2721672077957394792744140181962710446037562601799, 345200498476109941991923767018802593228901352384, 26647584866801649363407075110670863638982030619, -2593966984419491235199977937230002364135805771553, -2593966984419491235199977937230002364135805771547, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 27⟩,
  ⟨2721672077957394792744140181962710446037562601799, 4082508116936092189116210272944065669056343902698, 345200498476109941991923767018802593228901352384, 26647584866801649363407075110670863638982030619, -2593966984419491235199977937230002364135805771554, -2593966984419491235199977937230002364135805771552, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 52⟩,
  ⟨4082508116936092189116210272944065669056343902698, 5062310065000754314504100738450641429629866439345, 345200498476109941991923767018802593228901352384, 26647584866801649363407075110670863638982030619, -2593966984419491235199977937230002364135805771554, -2593966984419491235199977937230002364135805771551, 4892126863163085499540357895294096475856447145, 63374022081685091582711620259674384299473839699, 37⟩,
  ⟨5062310065000754314504100738450641429629866439345, 6277264480600935349985084915678795372741034384787, 3170178508366674569510025523428897723359586011155, 244720390664377929770204033891331869226694722716, -23821919208463978302205403894195222085529178339061, -23821919208463978302205403894195222085529178339042, 218072805797576280406796958780661005587712692097, 2824978009890564627518101756410095130130684658771, 5⟩,
  ⟨6277264480600935349985084915678795372741034384787, 7783807955945159833981505295441706262198882637135, 3170178508366674569510025523428897723359586011155, 244720390664377929770204033891331869226694722716, -23821919208463978302205403894195222085529178339074, -23821919208463978302205403894195222085529178339060, 218072805797576280406796958780661005587712692097, 2824978009890564627518101756410095130130684658771, 7⟩,
  ⟨7783807955945159833981505295441706262198882637135, 9651921865371998194137066566347715765126614470047, 3170178508366674569510025523428897723359586011155, 244720390664377929770204033891331869226694722716, -23821919208463978302205403894195222085529178339084, -23821919208463978302205403894195222085529178339073, 218072805797576280406796958780661005587712692097, 2824978009890564627518101756410095130130684658771, 8⟩,
  ⟨9651921865371998194137066566347715765126614470047, 13030094518252197562085039864569416282920929534563, 3170178508366674569510025523428897723359586011155, 244720390664377929770204033891331869226694722716, -23821919208463978302205403894195222085529178339092, -23821919208463978302205403894195222085529178339083, 218072805797576280406796958780661005587712692097, 2824978009890564627518101756410095130130684658771, 14⟩,
  ⟨13030094518252197562085039864569416282920929534563, 19545141777378296343127559796854124424381394301844, 3170178508366674569510025523428897723359586011155, 244720390664377929770204033891331869226694722716, -23821919208463978302205403894195222085529178339095, -23821919208463978302205403894195222085529178339091, 218072805797576280406796958780661005587712692097, 2824978009890564627518101756410095130130684658771, 27⟩,
  ⟨19545141777378296343127559796854124424381394301844, 26385941399460700063222205725753067972914882307489, 9165335026623913766538152803267890576849856681081, 707513587126332139947205026563324744041102137529, -68871790640972443671416233745355663892451729245790, -68871790640972443671416233745355663892451729245778, 462793196461954210177000992671992874814407414813, 5995156518257239197028127279838992853490270669926, 10⟩,
  ⟨26385941399460700063222205725753067972914882307489, 39578912099191050094833308588629601959372323461233, 9165335026623913766538152803267890576849856681081, 707513587126332139947205026563324744041102137529, -68871790640972443671416233745355663892451729245793, -68871790640972443671416233745355663892451729245788, 462793196461954210177000992671992874814407414813, 5995156518257239197028127279838992853490270669926, 19⟩,
  ⟨39578912099191050094833308588629601959372323461233, 59368368148786575142249962882944402939058485191849, 15160491544881152963566280083106883430340127351007, 1170306783588286350124206019235317618855509552342, -113921662073480909040627063596516105699374280152515, -113921662073480909040627063596516105699374280152510, 462793196461954210177000992671992874814407414813, 5995156518257239197028127279838992853490270669926, 17⟩,
  ⟨59368368148786575142249962882944402939058485191849, 89052552223179862713374944324416604408587727787773, 21155648063138392160594407362945876283830398020933, 1633099980050240560301207011907310493669916967155, -158971533505989374409837893447676547506296831059257, -158971533505989374409837893447676547506296831059250, 462793196461954210177000992671992874814407414813, 5995156518257239197028127279838992853490270669926, 19⟩,
  ⟨89052552223179862713374944324416604408587727787773, 110425164756743029764584930962276589466648782456838, 21155648063138392160594407362945876283830398020933, 1633099980050240560301207011907310493669916967155, -158971533505989374409837893447676547506296831059255, -158971533505989374409837893447676547506296831059251, 462793196461954210177000992671992874814407414813, 5995156518257239197028127279838992853490270669926, 14⟩,
  ⟨110425164756743029764584930962276589466648782456838, 136927204298361356908085314393222970938644490246479, 27150804581395631357622534642784869137320668690859, 2095893176512194770478208004579303368484324381968, -204021404938497839779048723298836989313219381966028, -204021404938497839779048723298836989313219381966021, 462793196461954210177000992671992874814407414813, 5995156518257239197028127279838992853490270669926, 13⟩,
  ⟨136927204298361356908085314393222970938644490246479, 184851725802787831825915174430851010767170061832746, 27150804581395631357622534642784869137320668690859, 2095893176512194770478208004579303368484324381968, -204021404938497839779048723298836989313219381966033, -204021404938497839779048723298836989313219381966027, 462793196461954210177000992671992874814407414813, 5995156518257239197028127279838992853490270669926, 23⟩,
  ⟨184851725802787831825915174430851010767170061832746, 314247933864739314104055796532446718304189105115668, 27150804581395631357622534642784869137320668690859, 2095893176512194770478208004579303368484324381968, -204021404938497839779048723298836989313219381966035, -204021404938497839779048723298836989313219381966032, 462793196461954210177000992671992874814407414813, 5995156518257239197028127279838992853490270669926, 62⟩,
  ⟨314247933864739314104055796532446718304189105115668, 389667437992276749489029187700233930697194490343428, 196050788588026658700385869779333076814734951505939, 15134045432047317603524457024727116454204678088589, -1473199706001993343822551892943019366999458224669112, -1473199706001993343822551892943019366999458224669096, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 5⟩,
  ⟨389667437992276749489029187700233930697194490343428, 526051041289573611810189403395315806441212561963627, 196050788588026658700385869779333076814734951505939, 15134045432047317603524457024727116454204678088589, -1473199706001993343822551892943019366999458224669123, -1473199706001993343822551892943019366999458224669111, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 10⟩,
  ⟨526051041289573611810189403395315806441212561963627, 789076561934360417715284105092973709661818842945440, 196050788588026658700385869779333076814734951505939, 15134045432047317603524457024727116454204678088589, -1473199706001993343822551892943019366999458224669127, -1473199706001993343822551892943019366999458224669122, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 18⟩,
  ⟨789076561934360417715284105092973709661818842945440, 1183614842901540626572926157639460564492728264418160, 364950772594657686043149204915881284492149234321019, 28172197687582440436570706044874929539925031795210, -2742378007065488847866055062587201744685697067372246, -2742378007065488847866055062587201744685697067372240, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 15⟩,
  ⟨1183614842901540626572926157639460564492728264418160, 1775422264352310939859389236459190846739092396627240, 871650724614550768071439210325525907524392082766259, 67286654454187808935709453105318368797086092915073, -6549912910255975359996564571519748877744413595481644, -6549912910255975359996564571519748877744413595481635, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 9⟩,
  ⟨1775422264352310939859389236459190846739092396627240, 2396820056875619768810175469219907643097774735446774, 1378350676634443850099729215735170530556634931211499, 106401111220793177434848200165761808054247154034936, -10357447813446461872127074080452296010803130123591064, -10357447813446461872127074080452296010803130123591056, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 6⟩,
  ⟨2396820056875619768810175469219907643097774735446774, 4074594096688553606977298297673842993266217050259515, 2729550548687492068841835896827556191975949193732139, 210706329265074160099218192326944312740009983687904, -20510874221954425904475099437605755032293040865216246, -20510874221954425904475099437605755032293040865216227, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 8⟩,
  ⟨4074594096688553606977298297673842993266217050259515, 5052496679893806472651849889115565311650109142321798, 5263050308786957478983285923875779307137163435958339, 406278613098101002594911927629161509025815289287219, -39548548737906858465127646982268490697586623505763581, -39548548737906858465127646982268490697586623505763551, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 3⟩,
  ⟨5052496679893806472651849889115565311650109142321798, 6820870517856638738079997350306013170727647342134427, 5263050308786957478983285923875779307137163435958339, 406278613098101002594911927629161509025815289287219, -39548548737906858465127646982268490697586623505763604, -39548548737906858465127646982268490697586623505763580, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 5⟩,
  ⟨6820870517856638738079997350306013170727647342134427, 10231305776784958107119996025459019756091471013201640, 5263050308786957478983285923875779307137163435958339, 406278613098101002594911927629161509025815289287219, -39548548737906858465127646982268490697586623505763610, -39548548737906858465127646982268490697586623505763601, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 9⟩,
  ⟨10231305776784958107119996025459019756091471013201640, 15346958665177437160679994038188529634137206519802460, 5769750260806850561011575929285423930169406284403579, 445393069864706371094050674689604948282976350407082, -43356083641097344977258156491201037830645340033873120, -43356083641097344977258156491201037830645340033873113, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 12⟩,
  ⟨15346958665177437160679994038188529634137206519802460, 26089829730801643173155989864920500378033251083664182, 6107550228820112615697102599558520345524234850033739, 471469374375776616760143172729900574454417057820324, -45894440243224335985345162830489402586017817719279484, -45894440243224335985345162830489402586017817719279477, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 23⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_7 : cover params1 26089829730801643173155989864920500378033251083664181 6815603078837981316279149398036436616435138906 rows1_7 = true := by decide +kernel

private def rows1_8 : List Row := [
  ⟨26089829730801643173155989864920500378033251083664182, 35221270136582218283760586317642675510344888962946645, 6276450212826743643039865934695068553201649132848819, 484507526631311739593189421750048387540137411526945, -47163618544287831489388666000133584963704056561982689, -47163618544287831489388666000133584963704056561982683, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 19⟩,
  ⟨35221270136582218283760586317642675510344888962946645, 52831905204873327425640879476464013265517333444419967, 6276450212826743643039865934695068553201649132848819, 484507526631311739593189421750048387540137411526945, -47163618544287831489388666000133584963704056561982691, -47163618544287831489388666000133584963704056561982688, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 37⟩,
  ⟨52831905204873327425640879476464013265517333444419967, 65511562454042926007794690550815376449241493471080759, 6276450212826743643039865934695068553201649132848819, 484507526631311739593189421750048387540137411526945, -47163618544287831489388666000133584963704056561982689, -47163618544287831489388666000133584963704056561982685, 13038152255535122833046249020147813085720353706621, 168899984006631027342763335136548207677414282815080, 27⟩,
  ⟨65511562454042926007794690550815376449241493471080759, 88440609312957950110522832243600758206476016185959024, 25274700835313605599502227073916822420484010814210356, 1951068258780782081205803936020341363246269999814401, -189923652478214821461598167170178522232502465090634040, -189923652478214821461598167170178522232502465090634027, 1466560732149470341612614514270292975706132588287456, 18998250622486861956462361139221753867282361681361537, 12⟩,
  ⟨88440609312957950110522832243600758206476016185959024, 119394822572493232649205823528861023578742621851044682, 25274700835313605599502227073916822420484010814210356, 1951068258780782081205803936020341363246269999814401, -189923652478214821461598167170178522232502465090634045, -189923652478214821461598167170178522232502465090634038, 1466560732149470341612614514270292975706132588287456, 18998250622486861956462361139221753867282361681361537, 16⟩,
  ⟨119394822572493232649205823528861023578742621851044682, 161183010472865864076427861763962381831302539498910320, 25274700835313605599502227073916822420484010814210356, 1951068258780782081205803936020341363246269999814401, -189923652478214821461598167170178522232502465090634046, -189923652478214821461598167170178522232502465090634044, 1466560732149470341612614514270292975706132588287456, 18998250622486861956462361139221753867282361681361537, 22⟩,
  ⟨161183010472865864076427861763962381831302539498910320, 217597064138368916503177613381349215472258428323528932, 69547652293114073155466815287055398708250383309782249, 5368697249711034504024222386310975702198672587916258, -522607338890356632895405835510401981733803338709919506, -522607338890356632895405835510401981733803338709919492, 3417628990930252422818418450290634338952402588101857, 44272951457800467555964588213138576287766372495571893, 11⟩,
  ⟨217597064138368916503177613381349215472258428323528932, 326395596207553374754766420072023823208387642485293398, 69547652293114073155466815287055398708250383309782249, 5368697249711034504024222386310975702198672587916258, -522607338890356632895405835510401981733803338709919513, -522607338890356632895405835510401981733803338709919505, 3417628990930252422818418450290634338952402588101857, 44272951457800467555964588213138576287766372495571893, 21⟩,
  ⟨326395596207553374754766420072023823208387642485293398, 440634054880197055918934667097232161331323317355146087, 69547652293114073155466815287055398708250383309782249, 5368697249711034504024222386310975702198672587916258, -522607338890356632895405835510401981733803338709919513, -522607338890356632895405835510401981733803338709919509, 3417628990930252422818418450290634338952402588101857, 44272951457800467555964588213138576287766372495571893, 22⟩,
  ⟨440634054880197055918934667097232161331323317355146087, 660951082320295583878402000645848241996984976032719130, 183368256044028613866898218787249373704267139115136391, 14155023490352321430866863222912585743349747763934373, -1377898364192855077224619339361027422968907551039124536, -1377898364192855077224619339361027422968907551039124529, 8786326240641286926842640836601610041151075176018115, 113820603750914540711431403500193974996016755805354142, 16⟩,
  ⟨660951082320295583878402000645848241996984976032719130, 1123616839944502492593283401097942011394874459255622521, 297188859794943154578329622287443348700283894920490533, 22941349730993608357709504059514195784500822939952488, -2233189389495353521553832843211652864204011763368329578, -2233189389495353521553832843211652864204011763368329571, 8786326240641286926842640836601610041151075176018115, 113820603750914540711431403500193974996016755805354142, 21⟩,
  ⟨1123616839944502492593283401097942011394874459255622521, 1516882733925078365000932591482221715383080519995090403, 411009463545857695289761025787637323696300650725844675, 31727675971634895284552144896115805825651898115970603, -3088480414797851965883046347062278305439115975697534630, -3088480414797851965883046347062278305439115975697534625, 8786326240641286926842640836601610041151075176018115, 113820603750914540711431403500193974996016755805354142, 13⟩,
  ⟨1516882733925078365000932591482221715383080519995090403, 2047791690798855792751258998500999315767158701993372044, 524830067296772236001192429287831298692317406531198817, 40514002212276182211394785732717415866802973291988718, -3943771440100350410212259850912903746674220188026739696, -3943771440100350410212259850912903746674220188026739691, 8786326240641286926842640836601610041151075176018115, 113820603750914540711431403500193974996016755805354142, 14⟩,
  ⟨2047791690798855792751258998500999315767158701993372044, 3000000000000000000000000000000000000000000000000000001, 638650671047686776712623832788025273688334162336552959, 49300328452917469138237426569319025907954048468006833, -4799062465402848854541473354763529187909324400355944777, -4799062465402848854541473354763529187909324400355944773, 8786326240641286926842640836601610041151075176018115, 113820603750914540711431403500193974996016755805354142, 20⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert1_8 : cover params1 3000000000000000000000000000000000000000000000000000000 26089829730801643173155989864920500378033251083664182 rows1_8 = true := by decide +kernel

private lemma signs1 (u : ℤ) (hu : 1001 ≤ u) :
    0 ≤ D params1 u ∧ 0 ≤ 4*D params1 u*u^2 + B params1 u ∧
    0 ≤ C params1 u ∧ 0 ≤ C params1 u*u + 3*E params1 u ∧ 0 ≤ G params1 u := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℤ, 0 ≤ y ∧ u = 1001 + y := ⟨u-1001, by omega, by omega⟩
  simp only [D, B, C, E, G, params1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> positivity

private lemma exclude1 (x u : ℤ) (hu : 1000 < u) (hx : 2*u ≤ x) (hi : u ≤ 3000000000000000000000000000000000000000000000000000000)
    (root : F params1 u x 1 = 0) : False := by
  obtain ⟨hd, hdb, hc, he, hg⟩ := signs1 u (by omega)
  by_cases cut0 : u < 754584070
  · exact sound _ _ _ _ cert1_0 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut1 : u < 259586460617589
  · exact sound _ _ _ _ cert1_1 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut2 : u < 345257905311042045759
  · exact sound _ _ _ _ cert1_2 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut3 : u < 750106259110249189653433966
  · exact sound _ _ _ _ cert1_3 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut4 : u < 4569308743767258367257952585336307
  · exact sound _ _ _ _ cert1_4 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut5 : u < 719691613431102253758775878296138277179
  · exact sound _ _ _ _ cert1_5 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut6 : u < 6815603078837981316279149398036436616435138906
  · exact sound _ _ _ _ cert1_6 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut7 : u < 26089829730801643173155989864920500378033251083664182
  · exact sound _ _ _ _ cert1_7 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  exact sound _ _ _ _ cert1_8 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root

private def params2 : Params := ⟨1, 23, 17, 183, 256, 2, 122, 1080, 1436, 14, 358, 3416, 13796, 16736, -1, -3, 360, 4804, 21600, 28224, 1, 35, 488, 3484, 13632, 28224, 23040⟩

private def rows2_0 : List Row := [
  ⟨1001, 1351, 429, 25, -4808, -4802, 6, 103, 14⟩,
  ⟨1351, 1823, 635, 37, -7224, -7215, 6, 103, 13⟩,
  ⟨1823, 2461, 738, 43, -8445, -8440, 6, 103, 15⟩,
  ⟨2461, 3322, 841, 49, -9681, -9676, 6, 103, 18⟩,
  ⟨3322, 4119, 944, 55, -10937, -10929, 6, 103, 15⟩,
  ⟨4119, 5107, 944, 55, -10938, -10936, 6, 103, 18⟩,
  ⟨5107, 6332, 944, 55, -10937, -10932, 6, 103, 23⟩,
  ⟨6332, 7851, 1991, 116, -23179, -23171, 61, 1047, 14⟩,
  ⟨7851, 10598, 1991, 116, -23180, -23175, 61, 1047, 24⟩,
  ⟨10598, 13141, 3038, 177, -35463, -35454, 61, 1047, 15⟩,
  ⟨13141, 17740, 3038, 177, -35467, -35462, 61, 1047, 26⟩,
  ⟨17740, 21997, 3038, 177, -35466, -35461, 61, 1047, 25⟩,
  ⟨21997, 27276, 7123, 415, -83276, -83267, 238, 4085, 13⟩,
  ⟨27276, 40914, 7123, 415, -83280, -83275, 238, 4085, 33⟩,
  ⟨40914, 47460, 11208, 653, -131139, -131131, 238, 4085, 11⟩,
  ⟨47460, 58850, 11208, 653, -131146, -131138, 238, 4085, 18⟩,
  ⟨58850, 79447, 11208, 653, -131149, -131145, 238, 4085, 32⟩,
  ⟨79447, 98514, 11208, 653, -131148, -131144, 238, 4085, 30⟩,
  ⟨98514, 122157, 37709, 2197, -441392, -441381, 1544, 26501, 11⟩,
  ⟨122157, 183235, 37709, 2197, -441397, -441391, 1544, 26501, 28⟩,
  ⟨183235, 274852, 64210, 3741, -751681, -751674, 1544, 26501, 25⟩,
  ⟨274852, 371050, 90711, 5285, -1061985, -1061981, 1544, 26501, 19⟩,
  ⟨371050, 500917, 117212, 6829, -1372313, -1372306, 1544, 26501, 20⟩,
  ⟨500917, 621137, 117212, 6829, -1372311, -1372304, 1544, 26501, 18⟩,
  ⟨621137, 770209, 143713, 8373, -1682674, -1682666, 1544, 26501, 18⟩,
  ⟨770209, 1155313, 143713, 8373, -1682677, -1682673, 1544, 26501, 46⟩,
  ⟨1155313, 1340163, 143713, 8373, -1682674, -1682670, 1544, 26501, 23⟩,
  ⟨1340163, 1661802, 457640, 26663, -5358471, -5358459, 18290, 313927, 13⟩,
  ⟨1661802, 2060634, 457640, 26663, -5358477, -5358470, 18290, 313927, 15⟩,
  ⟨2060634, 2781855, 457640, 26663, -5358478, -5358474, 18290, 313927, 28⟩,
  ⟨2781855, 3226951, 457640, 26663, -5358475, -5358469, 18290, 313927, 17⟩,
  ⟨3226951, 3743263, 771567, 44953, -9034343, -9034336, 18290, 313927, 12⟩,
  ⟨3743263, 4641646, 771567, 44953, -9034350, -9034342, 18290, 313927, 20⟩,
  ⟨4641646, 6266222, 771567, 44953, -9034354, -9034349, 18290, 313927, 37⟩,
  ⟨6266222, 7770115, 771567, 44953, -9034353, -9034350, 18290, 313927, 34⟩,
  ⟨7770115, 9013333, 771567, 44953, -9034351, -9034347, 18290, 313927, 28⟩,
  ⟨9013333, 10455466, 3400195, 198102, -39813402, -39813391, 153149, 2628628, 8⟩,
  ⟨10455466, 12964777, 3400195, 198102, -39813413, -39813401, 153149, 2628628, 13⟩,
  ⟨12964777, 17502448, 3400195, 198102, -39813419, -39813412, 153149, 2628628, 23⟩,
  ⟨17502448, 21703035, 3400195, 198102, -39813418, -39813415, 153149, 2628628, 22⟩,
  ⟨21703035, 25175520, 6028823, 351251, -70592550, -70592541, 153149, 2628628, 10⟩,
  ⟨25175520, 29203603, 6028823, 351251, -70592557, -70592549, 153149, 2628628, 12⟩,
  ⟨29203603, 36212467, 6028823, 351251, -70592564, -70592556, 153149, 2628628, 20⟩,
  ⟨36212467, 44903459, 6028823, 351251, -70592568, -70592563, 153149, 2628628, 25⟩,
  ⟨44903459, 60619669, 6028823, 351251, -70592569, -70592567, 153149, 2628628, 45⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_0 : cover params2 60619668 1001 rows2_0 = true := by decide +kernel

private def rows2_1 : List Row := [
  ⟨60619669, 70318816, 6028823, 351251, -70592568, -70592564, 153149, 2628628, 28⟩,
  ⟨70318816, 81569826, 26743920, 1558153, -313149547, -313149532, 1206902, 20715097, 8⟩,
  ⟨81569826, 94620998, 26743920, 1558153, -313149559, -313149546, 1206902, 20715097, 9⟩,
  ⟨94620998, 109760357, 26743920, 1558153, -313149568, -313149558, 1206902, 20715097, 10⟩,
  ⟨109760357, 127322014, 26743920, 1558153, -313149575, -313149567, 1206902, 20715097, 12⟩,
  ⟨127322014, 157879297, 26743920, 1558153, -313149582, -313149574, 1206902, 20715097, 20⟩,
  ⟨157879297, 195770328, 26743920, 1558153, -313149587, -313149581, 1206902, 20715097, 25⟩,
  ⟨195770328, 264289942, 26743920, 1558153, -313149588, -313149586, 1206902, 20715097, 44⟩,
  ⟨264289942, 306576332, 26743920, 1558153, -313149587, -313149584, 1206902, 20715097, 28⟩,
  ⟨306576332, 355628545, 127690777, 7439514, -1495155511, -1495155496, 5881361, 100946857, 7⟩,
  ⟨355628545, 412529112, 127690777, 7439514, -1495155522, -1495155510, 5881361, 100946857, 8⟩,
  ⟨412529112, 478533769, 127690777, 7439514, -1495155531, -1495155521, 5881361, 100946857, 9⟩,
  ⟨478533769, 593381873, 127690777, 7439514, -1495155539, -1495155530, 5881361, 100946857, 16⟩,
  ⟨593381873, 801065528, 127690777, 7439514, -1495155543, -1495155538, 5881361, 100946857, 28⟩,
  ⟨801065528, 993321254, 127690777, 7439514, -1495155543, -1495155539, 5881361, 100946857, 26⟩,
  ⟨993321254, 1231718354, 356328411, 20760389, -4172317130, -4172317117, 13320875, 228637634, 12⟩,
  ⟨1231718354, 1527330758, 356328411, 20760389, -4172317137, -4172317129, 13320875, 228637634, 15⟩,
  ⟨1527330758, 2061896523, 356328411, 20760389, -4172317139, -4172317135, 13320875, 228637634, 26⟩,
  ⟨2061896523, 2391799966, 356328411, 20760389, -4172317136, -4172317131, 13320875, 228637634, 16⟩,
  ⟨2391799966, 2774487960, 584966045, 34081264, -6849478793, -6849478785, 13320875, 228637634, 12⟩,
  ⟨2774487960, 3440365070, 584966045, 34081264, -6849478800, -6849478792, 13320875, 228637634, 20⟩,
  ⟨3440365070, 4644492844, 584966045, 34081264, -6849478804, -6849478799, 13320875, 228637634, 36⟩,
  ⟨4644492844, 5759171126, 584966045, 34081264, -6849478803, -6849478801, 13320875, 228637634, 33⟩,
  ⟨5759171126, 6680638506, 2568501814, 149645931, -30075076977, -30075076963, 115564667, 1983535769, 7⟩,
  ⟨6680638506, 8283991747, 2568501814, 149645931, -30075076990, -30075076976, 115564667, 1983535769, 11⟩,
  ⟨8283991747, 10272149766, 2568501814, 149645931, -30075076997, -30075076989, 115564667, 1983535769, 14⟩,
  ⟨10272149766, 13867402184, 2568501814, 149645931, -30075076999, -30075076995, 115564667, 1983535769, 25⟩,
  ⟨13867402184, 17195578708, 4552037583, 265210598, -53300675246, -53300675236, 115564667, 1983535769, 13⟩,
  ⟨17195578708, 25793368062, 4552037583, 265210598, -53300675249, -53300675244, 115564667, 1983535769, 33⟩,
  ⟨25793368062, 29920306951, 6535573352, 380775265, -76526273542, -76526273533, 115564667, 1983535769, 11⟩,
  ⟨29920306951, 34707556063, 6535573352, 380775265, -76526273548, -76526273541, 115564667, 1983535769, 13⟩,
  ⟨34707556063, 43037369518, 6535573352, 380775265, -76526273553, -76526273547, 115564667, 1983535769, 22⟩,
  ⟨43037369518, 58100448849, 6535573352, 380775265, -76526273555, -76526273552, 115564667, 1983535769, 40⟩,
  ⟨58100448849, 72044556572, 6535573352, 380775265, -76526273555, -76526273551, 115564667, 1983535769, 37⟩,
  ⟨72044556572, 83571685623, 28125829177, 1638665727, -329330692635, -329330692621, 1257890462, 21590255825, 8⟩,
  ⟨83571685623, 96943155322, 28125829177, 1638665727, -329330692646, -329330692634, 1257890462, 21590255825, 9⟩,
  ⟨96943155322, 112454060173, 28125829177, 1638665727, -329330692655, -329330692645, 1257890462, 21590255825, 10⟩,
  ⟨112454060173, 130446709800, 28125829177, 1638665727, -329330692661, -329330692654, 1257890462, 21590255825, 11⟩,
  ⟨130446709800, 161753920152, 28125829177, 1638665727, -329330692667, -329330692660, 1257890462, 21590255825, 20⟩,
  ⟨161753920152, 242630880228, 28125829177, 1638665727, -329330692670, -329330692666, 1257890462, 21590255825, 50⟩,
  ⟨242630880228, 281451821064, 28125829177, 1638665727, -329330692668, -329330692664, 1257890462, 21590255825, 24⟩,
  ⟨281451821064, 349000258119, 105967743356, 6173887643, -1240796497234, -1240796497223, 4535221916, 77841914179, 11⟩,
  ⟨349000258119, 471150348460, 105967743356, 6173887643, -1240796497240, -1240796497233, 4535221916, 77841914179, 20⟩,
  ⟨471150348460, 546534404213, 105967743356, 6173887643, -1240796497238, -1240796497235, 4535221916, 77841914179, 13⟩,
  ⟨546534404213, 737821445687, 183809657535, 10709109559, -2152262301853, -2152262301845, 4535221916, 77841914179, 18⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_1 : cover params2 737821445686 60619669 rows2_1 = true := by decide +kernel

private def rows2_2 : List Row := [
  ⟨737821445687, 914898592651, 183809657535, 10709109559, -2152262301851, -2152262301844, 4535221916, 77841914179, 17⟩,
  ⟨914898592651, 1235113100078, 261651571714, 15244331475, -3063728106494, -3063728106489, 4535221916, 77841914179, 22⟩,
  ⟨1235113100078, 1531540244096, 261651571714, 15244331475, -3063728106491, -3063728106484, 4535221916, 77841914179, 20⟩,
  ⟨1531540244096, 1899109902679, 339493485893, 19779553391, -3975193911175, -3975193911167, 4535221916, 77841914179, 19⟩,
  ⟨1899109902679, 2563798368616, 339493485893, 19779553391, -3975193911178, -3975193911173, 4535221916, 77841914179, 34⟩,
  ⟨2563798368616, 3179109977083, 339493485893, 19779553391, -3975193911177, -3975193911173, 4535221916, 77841914179, 32⟩,
  ⟨3179109977083, 3687767573416, 1096322371858, 63873882089, -12837047538300, -12837047538287, 44094328698, 756828885965, 8⟩,
  ⟨3687767573416, 4277810385162, 1096322371858, 63873882089, -12837047538309, -12837047538299, 44094328698, 756828885965, 10⟩,
  ⟨4277810385162, 4962260046787, 1096322371858, 63873882089, -12837047538316, -12837047538308, 44094328698, 756828885965, 11⟩,
  ⟨4962260046787, 5756221654272, 1096322371858, 63873882089, -12837047538322, -12837047538315, 44094328698, 756828885965, 13⟩,
  ⟨5756221654272, 7137714851297, 1096322371858, 63873882089, -12837047538326, -12837047538321, 44094328698, 756828885965, 22⟩,
  ⟨7137714851297, 9635915049250, 1096322371858, 63873882089, -12837047538328, -12837047538325, 44094328698, 756828885965, 40⟩,
  ⟨9635915049250, 11177661457130, 1096322371858, 63873882089, -12837047538326, -12837047538323, 44094328698, 756828885965, 25⟩,
  ⟨11177661457130, 12966087290270, 4045796001539, 235715974965, -47372996242246, -47372996242233, 171842092876, 2949473629681, 8⟩,
  ⟨12966087290270, 15040661256713, 4045796001539, 235715974965, -47372996242256, -47372996242245, 171842092876, 2949473629681, 9⟩,
  ⟨15040661256713, 17447167057787, 4045796001539, 235715974965, -47372996242263, -47372996242255, 171842092876, 2949473629681, 11⟩,
  ⟨17447167057787, 21634487151655, 4045796001539, 235715974965, -47372996242271, -47372996242262, 171842092876, 2949473629681, 18⟩,
  ⟨21634487151655, 29206557654734, 4045796001539, 235715974965, -47372996242275, -47372996242270, 171842092876, 2949473629681, 33⟩,
  ⟨29206557654734, 36216131491870, 4045796001539, 235715974965, -47372996242274, -47372996242271, 171842092876, 2949473629681, 30⟩,
  ⟨36216131491870, 44908003049918, 15086861634298, 878990017771, -176654937430871, -176654937430857, 643274042806, 11041065632759, 10⟩,
  ⟨44908003049918, 55685923781898, 15086861634298, 878990017771, -176654937430878, -176654937430870, 643274042806, 11041065632759, 13⟩,
  ⟨55685923781898, 69050545489553, 15086861634298, 878990017771, -176654937430879, -176654937430877, 643274042806, 11041065632759, 16⟩,
  ⟨69050545489553, 93218236410896, 26127927267057, 1522264060577, -305936878619525, -305936878619515, 643274042806, 11041065632759, 16⟩,
  ⟨93218236410896, 115590613149511, 26127927267057, 1522264060577, -305936878619524, -305936878619519, 643274042806, 11041065632759, 15⟩,
  ⟨115590613149511, 156047327751839, 37168992899816, 2165538103383, -435218819808194, -435218819808190, 643274042806, 11041065632759, 19⟩,
  ⟨156047327751839, 193498686412280, 48210058532575, 2808812146189, -564500760996888, -564500760996880, 643274042806, 11041065632759, 14⟩,
  ⟨193498686412280, 261223226656578, 48210058532575, 2808812146189, -564500760996889, -564500760996885, 643274042806, 11041065632759, 25⟩,
  ⟨261223226656578, 303018942921630, 48210058532575, 2808812146189, -564500760996886, -564500760996881, 643274042806, 11041065632759, 15⟩,
  ⟨303018942921630, 351501973789090, 59251124165334, 3452086188995, -693782702185631, -693782702185623, 643274042806, 11041065632759, 15⟩,
  ⟨351501973789090, 407742289595344, 59251124165334, 3452086188995, -693782702185638, -693782702185630, 643274042806, 11041065632759, 17⟩,
  ⟨407742289595344, 472981055930599, 59251124165334, 3452086188995, -693782702185643, -693782702185637, 643274042806, 11041065632759, 19⟩,
  ⟨472981055930599, 548658024879494, 59251124165334, 3452086188995, -693782702185648, -693782702185642, 643274042806, 11041065632759, 22⟩,
  ⟨548658024879494, 636443308860213, 59251124165334, 3452086188995, -693782702185652, -693782702185647, 643274042806, 11041065632759, 26⟩,
  ⟨636443308860213, 738274238277847, 59251124165334, 3452086188995, -693782702185655, -693782702185651, 643274042806, 11041065632759, 30⟩,
  ⟨738274238277847, 856398116402302, 59251124165334, 3452086188995, -693782702185657, -693782702185654, 643274042806, 11041065632759, 35⟩,
  ⟨856398116402302, 993421815026670, 59251124165334, 3452086188995, -693782702185659, -693782702185656, 643274042806, 11041065632759, 40⟩,
  ⟨993421815026670, 1231843050633070, 59251124165334, 3452086188995, -693782702185661, -693782702185658, 643274042806, 11041065632759, 70⟩,
  ⟨1231843050633070, 1527485382785006, 59251124165334, 3452086188995, -693782702185662, -693782702185660, 643274042806, 11041065632759, 86⟩,
  ⟨1527485382785006, 1894081874653407, 59251124165334, 3452086188995, -693782702185663, -693782702185661, 643274042806, 11041065632759, 107⟩,
  ⟨1894081874653407, 2348661524570224, 59251124165334, 3452086188995, -693782702185662, -693782702185661, 643274042806, 11041065632759, 132⟩,
  ⟨2348661524570224, 2724447368501459, 2973597273899459, 173247583492556, -34818417050472447, -34818417050472396, 169795497303561, 2914346149734125, 3⟩,
  ⟨2724447368501459, 3160358947461692, 59251124165334, 3452086188995, -693782702185660, -693782702185658, 643274042806, 11041065632759, 127⟩,
  ⟨3160358947461692, 3666016379055562, 2973597273899459, 173247583492556, -34818417050472527, -34818417050472489, 169795497303561, 2914346149734125, 3⟩,
  ⟨3666016379055562, 4252578999704451, 2973597273899459, 173247583492556, -34818417050472558, -34818417050472526, 169795497303561, 2914346149734125, 4⟩,
  ⟨4252578999704451, 4932991639657163, 2973597273899459, 173247583492556, -34818417050472585, -34818417050472557, 169795497303561, 2914346149734125, 4⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_2 : cover params2 4932991639657162 737821445687 rows2_2 = true := by decide +kernel

private def rows2_3 : List Row := [
  ⟨4932991639657163, 5722270302002309, 2973597273899459, 173247583492556, -34818417050472607, -34818417050472584, 169795497303561, 2914346149734125, 5⟩,
  ⟨5722270302002309, 6637833550322678, 2973597273899459, 173247583492556, -34818417050472625, -34818417050472606, 169795497303561, 2914346149734125, 6⟩,
  ⟨6637833550322678, 7699886918374306, 2973597273899459, 173247583492556, -34818417050472641, -34818417050472624, 169795497303561, 2914346149734125, 7⟩,
  ⟨7699886918374306, 8931868825314194, 2973597273899459, 173247583492556, -34818417050472653, -34818417050472640, 169795497303561, 2914346149734125, 8⟩,
  ⟨8931868825314194, 10360967837364465, 2973597273899459, 173247583492556, -34818417050472662, -34818417050472652, 169795497303561, 2914346149734125, 9⟩,
  ⟨10360967837364465, 12847600118331936, 2973597273899459, 173247583492556, -34818417050472672, -34818417050472661, 169795497303561, 2914346149734125, 15⟩,
  ⟨12847600118331936, 15931024146731600, 2973597273899459, 173247583492556, -34818417050472677, -34818417050472671, 169795497303561, 2914346149734125, 18⟩,
  ⟨15931024146731600, 21506882598087660, 2973597273899459, 173247583492556, -34818417050472678, -34818417050472674, 169795497303561, 2914346149734125, 33⟩,
  ⟨21506882598087660, 26668534421628698, 8861540697533043, 516290664288673, -103761468449232480, -103761468449232468, 343043080796117, 5887943423633584, 10⟩,
  ⟨26668534421628698, 36002521469198742, 8861540697533043, 516290664288673, -103761468449232485, -103761468449232479, 343043080796117, 5887943423633584, 19⟩,
  ⟨36002521469198742, 48603403983418301, 14749484121166627, 859333745084790, -172704519847992321, -172704519847992312, 343043080796117, 5887943423633584, 15⟩,
  ⟨48603403983418301, 65614595377614706, 20637427544800211, 1202376825880907, -241647571246752171, -241647571246752165, 343043080796117, 5887943423633584, 15⟩,
  ⟨65614595377614706, 88579703759779853, 26525370968433795, 1545419906677024, -310590622645512034, -310590622645512028, 343043080796117, 5887943423633584, 15⟩,
  ⟨88579703759779853, 109838832662127017, 32413314392067379, 1888462987473141, -379533674044271907, -379533674044271902, 343043080796117, 5887943423633584, 12⟩,
  ⟨109838832662127017, 148282424093871472, 38301257815700963, 2231506068269258, -448476725443031793, -448476725443031787, 343043080796117, 5887943423633584, 18⟩,
  ⟨148282424093871472, 200181272526726487, 44189201239334547, 2574549149065375, -517419776841791695, -517419776841791691, 343043080796117, 5887943423633584, 21⟩,
  ⟨200181272526726487, 232210276131002724, 44189201239334547, 2574549149065375, -517419776841791692, -517419776841791687, 343043080796117, 5887943423633584, 13⟩,
  ⟨232210276131002724, 287940742402443377, 50077144662968131, 2917592229861492, -586362828240551631, -586362828240551623, 343043080796117, 5887943423633584, 20⟩,
  ⟨287940742402443377, 388720002243298558, 50077144662968131, 2917592229861492, -586362828240551635, -586362828240551630, 343043080796117, 5887943423633584, 35⟩,
  ⟨388720002243298558, 482012802781690211, 50077144662968131, 2917592229861492, -586362828240551634, -586362828240551631, 343043080796117, 5887943423633584, 32⟩,
  ⟨482012802781690211, 559134851226760644, 50077144662968131, 2917592229861492, -586362828240551632, -586362828240551628, 343043080796117, 5887943423633584, 27⟩,
  ⟨559134851226760644, 693327215521183198, 206196522075506108, 12013412000242085, -2414394364360966575, -2414394364360966562, 9095819770380593, 156119377412537977, 12⟩,
  ⟨693327215521183198, 859725747246267165, 206196522075506108, 12013412000242085, -2414394364360966582, -2414394364360966574, 9095819770380593, 156119377412537977, 14⟩,
  ⟨859725747246267165, 1160629758782460672, 206196522075506108, 12013412000242085, -2414394364360966584, -2414394364360966580, 9095819770380593, 156119377412537977, 26⟩,
  ⟨1160629758782460672, 1439180900890251233, 362315899488044085, 21109231770622678, -4242425900481381589, -4242425900481381578, 9095819770380593, 156119377412537977, 14⟩,
  ⟨1439180900890251233, 1942894216201839164, 362315899488044085, 21109231770622678, -4242425900481381595, -4242425900481381588, 9095819770380593, 156119377412537977, 24⟩,
  ⟨1942894216201839164, 2409188828090280563, 362315899488044085, 21109231770622678, -4242425900481381595, -4242425900481381592, 9095819770380593, 156119377412537977, 23⟩,
  ⟨2409188828090280563, 2987394146831947898, 880751176388626147, 51314283311625949, -10312883337083178259, -10312883337083178247, 30205051541003271, 518435276900582062, 12⟩,
  ⟨2987394146831947898, 4032982098223129662, 880751176388626147, 51314283311625949, -10312883337083178264, -10312883337083178258, 30205051541003271, 518435276900582062, 21⟩,
  ⟨4032982098223129662, 5000897801796680780, 880751176388626147, 51314283311625949, -10312883337083178262, -10312883337083178256, 30205051541003271, 518435276900582062, 19⟩,
  ⟨5000897801796680780, 6201113274227884167, 1399186453289208209, 81519334852629220, -16383340773684974974, -16383340773684974967, 30205051541003271, 518435276900582062, 15⟩,
  ⟨6201113274227884167, 7689380460042576367, 1399186453289208209, 81519334852629220, -16383340773684974974, -16383340773684974971, 30205051541003271, 518435276900582062, 19⟩,
  ⟨7689380460042576367, 8919681333649388585, 1399186453289208209, 81519334852629220, -16383340773684974972, -16383340773684974968, 30205051541003271, 518435276900582062, 16⟩,
  ⟨8919681333649388585, 10346830347033290758, 1917621730189790271, 111724386393632491, -22453798210286771736, -22453798210286771727, 30205051541003271, 518435276900582062, 13⟩,
  ⟨10346830347033290758, 12002323202558617279, 1917621730189790271, 111724386393632491, -22453798210286771743, -22453798210286771735, 30205051541003271, 518435276900582062, 15⟩,
  ⟨12002323202558617279, 13922694914967996043, 1917621730189790271, 111724386393632491, -22453798210286771749, -22453798210286771742, 30205051541003271, 518435276900582062, 18⟩,
  ⟨13922694914967996043, 16150326101362875409, 1917621730189790271, 111724386393632491, -22453798210286771754, -22453798210286771748, 30205051541003271, 518435276900582062, 20⟩,
  ⟨16150326101362875409, 18734378277580935474, 1917621730189790271, 111724386393632491, -22453798210286771758, -22453798210286771753, 30205051541003271, 518435276900582062, 24⟩,
  ⟨18734378277580935474, 21731878801993885149, 1917621730189790271, 111724386393632491, -22453798210286771762, -22453798210286771757, 30205051541003271, 518435276900582062, 27⟩,
  ⟨21731878801993885149, 26947529714472417584, 1917621730189790271, 111724386393632491, -22453798210286771765, -22453798210286771761, 30205051541003271, 518435276900582062, 47⟩,
  ⟨26947529714472417584, 33414936845945797804, 1917621730189790271, 111724386393632491, -22453798210286771767, -22453798210286771764, 30205051541003271, 518435276900582062, 58⟩,
  ⟨33414936845945797804, 41434521688972789276, 1917621730189790271, 111724386393632491, -22453798210286771768, -22453798210286771766, 30205051541003271, 518435276900582062, 72⟩,
  ⟨41434521688972789276, 55936604280113265522, 1917621730189790271, 111724386393632491, -22453798210286771769, -22453798210286771767, 30205051541003271, 518435276900582062, 130⟩,
  ⟨55936604280113265522, 64886460964931388005, 1917621730189790271, 111724386393632491, -22453798210286771768, -22453798210286771766, 30205051541003271, 518435276900582062, 81⟩,
  ⟨64886460964931388005, 75268294719320410085, 61882330642973870734, 3605385416137242983, -724592000165778493831, -724592000165778493791, 3493661029743610492, 59964708912784080463, 3⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_3 : cover params2 75268294719320410084 4932991639657163 rows2_3 = true := by decide +kernel

private def rows2_4 : List Row := [
  ⟨75268294719320410085, 87311221874411675698, 61882330642973870734, 3605385416137242983, -724592000165778493864, -724592000165778493830, 3493661029743610492, 59964708912784080463, 4⟩,
  ⟨87311221874411675698, 101281017374317543809, 61882330642973870734, 3605385416137242983, -724592000165778493892, -724592000165778493863, 3493661029743610492, 59964708912784080463, 4⟩,
  ⟨101281017374317543809, 117485980154208350818, 61882330642973870734, 3605385416137242983, -724592000165778493917, -724592000165778493891, 3493661029743610492, 59964708912784080463, 5⟩,
  ⟨117485980154208350818, 136283736978881686948, 61882330642973870734, 3605385416137242983, -724592000165778493938, -724592000165778493916, 3493661029743610492, 59964708912784080463, 6⟩,
  ⟨136283736978881686948, 158089134895502756859, 61882330642973870734, 3605385416137242983, -724592000165778493955, -724592000165778493937, 3493661029743610492, 59964708912784080463, 7⟩,
  ⟨158089134895502756859, 183383396478783197956, 61882330642973870734, 3605385416137242983, -724592000165778493971, -724592000165778493954, 3493661029743610492, 59964708912784080463, 8⟩,
  ⟨183383396478783197956, 212724739915388509628, 61882330642973870734, 3605385416137242983, -724592000165778493984, -724592000165778493970, 3493661029743610492, 59964708912784080463, 9⟩,
  ⟨212724739915388509628, 246760698301850671168, 61882330642973870734, 3605385416137242983, -724592000165778493995, -724592000165778493983, 3493661029743610492, 59964708912784080463, 10⟩,
  ⟨246760698301850671168, 286242410030146778554, 61882330642973870734, 3605385416137242983, -724592000165778494004, -724592000165778493994, 3493661029743610492, 59964708912784080463, 11⟩,
  ⟨286242410030146778554, 332041195634970263122, 61882330642973870734, 3605385416137242983, -724592000165778494012, -724592000165778494003, 3493661029743610492, 59964708912784080463, 13⟩,
  ⟨332041195634970263122, 385167786936565505221, 61882330642973870734, 3605385416137242983, -724592000165778494018, -724592000165778494011, 3493661029743610492, 59964708912784080463, 15⟩,
  ⟨385167786936565505221, 446794632846415986056, 61882330642973870734, 3605385416137242983, -724592000165778494023, -724592000165778494017, 3493661029743610492, 59964708912784080463, 18⟩,
  ⟨446794632846415986056, 518281774101842543824, 61882330642973870734, 3605385416137242983, -724592000165778494027, -724592000165778494022, 3493661029743610492, 59964708912784080463, 20⟩,
  ⟨518281774101842543824, 642669399886284754341, 61882330642973870734, 3605385416137242983, -724592000165778494031, -724592000165778494026, 3493661029743610492, 59964708912784080463, 35⟩,
  ⟨642669399886284754341, 796910055858993095382, 61882330642973870734, 3605385416137242983, -724592000165778494033, -724592000165778494030, 3493661029743610492, 59964708912784080463, 43⟩,
  ⟨796910055858993095382, 1075828575409640678765, 61882330642973870734, 3605385416137242983, -724592000165778494034, -724592000165778494032, 3493661029743610492, 59964708912784080463, 78⟩,
  ⟨1075828575409640678765, 1247961147475183187367, 61882330642973870734, 3605385416137242983, -724592000165778494033, -724592000165778494030, 3493661029743610492, 59964708912784080463, 48⟩,
  ⟨1247961147475183187367, 1447634931071212497345, 61882330642973870734, 3605385416137242983, -724592000165778494031, -724592000165778494028, 3493661029743610492, 59964708912784080463, 56⟩,
  ⟨1447634931071212497345, 1679256520042606496920, 802552676628470529271, 46758286023390526288, -9397242203944833650999, -9397242203944833650978, 43152900607253283305, 740670345985496658537, 5⟩,
  ⟨1679256520042606496920, 1947937563249423536427, 802552676628470529271, 46758286023390526288, -9397242203944833651014, -9397242203944833650998, 43152900607253283305, 740670345985496658537, 6⟩,
  ⟨1947937563249423536427, 2259607573369331302255, 802552676628470529271, 46758286023390526288, -9397242203944833651027, -9397242203944833651013, 43152900607253283305, 740670345985496658537, 7⟩,
  ⟨2259607573369331302255, 2621144785108424310615, 802552676628470529271, 46758286023390526288, -9397242203944833651037, -9397242203944833651026, 43152900607253283305, 740670345985496658537, 8⟩,
  ⟨2621144785108424310615, 3250219533534446145162, 802552676628470529271, 46758286023390526288, -9397242203944833651046, -9397242203944833651036, 43152900607253283305, 740670345985496658537, 14⟩,
  ⟨3250219533534446145162, 4387796370271502295968, 802552676628470529271, 46758286023390526288, -9397242203944833651051, -9397242203944833651045, 43152900607253283305, 740670345985496658537, 25⟩,
  ⟨4387796370271502295968, 5440867499136662847000, 802552676628470529271, 46758286023390526288, -9397242203944833651050, -9397242203944833651045, 43152900607253283305, 740670345985496658537, 23⟩,
  ⟨5440867499136662847000, 6311406298998528902520, 1543223022613967187808, 89911186630643809593, -18069892407723888808152, -18069892407723888808143, 43152900607253283305, 740670345985496658537, 10⟩,
  ⟨6311406298998528902520, 7321231306838293526923, 1543223022613967187808, 89911186630643809593, -18069892407723888808158, -18069892407723888808151, 43152900607253283305, 740670345985496658537, 12⟩,
  ⟨7321231306838293526923, 9078326820479483973384, 1543223022613967187808, 89911186630643809593, -18069892407723888808164, -18069892407723888808157, 43152900607253283305, 740670345985496658537, 20⟩,
  ⟨9078326820479483973384, 12255741207647303364068, 1543223022613967187808, 89911186630643809593, -18069892407723888808166, -18069892407723888808163, 43152900607253283305, 740670345985496658537, 36⟩,
  ⟨12255741207647303364068, 15197119097482656171444, 1543223022613967187808, 89911186630643809593, -18069892407723888808165, -18069892407723888808160, 43152900607253283305, 740670345985496658537, 33⟩,
  ⟨15197119097482656171444, 18844427680878493652590, 5370339413827398221961, 312886460499184712084, -62882327426950721581708, -62882327426950721581695, 222975273868540902491, 3827116391213431034153, 12⟩,
  ⟨18844427680878493652590, 23367090324289332129211, 5370339413827398221961, 312886460499184712084, -62882327426950721581716, -62882327426950721581707, 222975273868540902491, 3827116391213431034153, 15⟩,
  ⟨23367090324289332129211, 31545571937790598374434, 5370339413827398221961, 312886460499184712084, -62882327426950721581718, -62882327426950721581715, 222975273868540902491, 3827116391213431034153, 27⟩,
  ⟨31545571937790598374434, 39116509202860341984298, 5370339413827398221961, 312886460499184712084, -62882327426950721581717, -62882327426950721581710, 222975273868540902491, 3827116391213431034153, 25⟩,
  ⟨39116509202860341984298, 45375150675317996701785, 9197455805040829256114, 535861734367725614575, -107694762446177554355341, -107694762446177554355332, 222975273868540902491, 3827116391213431034153, 12⟩,
  ⟨45375150675317996701785, 52635174783368876174070, 9197455805040829256114, 535861734367725614575, -107694762446177554355348, -107694762446177554355340, 222975273868540902491, 3827116391213431034153, 14⟩,
  ⟨52635174783368876174070, 61056802748707896361921, 9197455805040829256114, 535861734367725614575, -107694762446177554355353, -107694762446177554355347, 222975273868540902491, 3827116391213431034153, 16⟩,
  ⟨61056802748707896361921, 70825891188501159779828, 9197455805040829256114, 535861734367725614575, -107694762446177554355356, -107694762446177554355352, 222975273868540902491, 3827116391213431034153, 19⟩,
  ⟨70825891188501159779828, 87824105073741438126986, 9197455805040829256114, 535861734367725614575, -107694762446177554355360, -107694762446177554355355, 222975273868540902491, 3827116391213431034153, 32⟩,
  ⟨87824105073741438126986, 118562541849550941471431, 9197455805040829256114, 535861734367725614575, -107694762446177554355361, -107694762446177554355359, 222975273868540902491, 3827116391213431034153, 58⟩,
  ⟨118562541849550941471431, 137532548545479092106859, 9197455805040829256114, 535861734367725614575, -107694762446177554355360, -107694762446177554355357, 222975273868540902491, 3827116391213431034153, 36⟩,
  ⟨137532548545479092106859, 159537756312755746843956, 9197455805040829256114, 535861734367725614575, -107694762446177554355358, -107694762446177554355355, 222975273868540902491, 3827116391213431034153, 42⟩,
  ⟨159537756312755746843956, 185063797322796666338988, 77406762831540065083065, 4509869148810345819091, -906370534588647267616713, -906370534588647267616698, 3974007414442620204516, 68209307026499235826951, 6⟩,
  ⟨185063797322796666338988, 229479108680267866260345, 77406762831540065083065, 4509869148810345819091, -906370534588647267616727, -906370534588647267616712, 3974007414442620204516, 68209307026499235826951, 10⟩,
  ⟨229479108680267866260345, 284554094763532154162827, 77406762831540065083065, 4509869148810345819091, -906370534588647267616735, -906370534588647267616726, 3974007414442620204516, 68209307026499235826951, 13⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_4 : cover params2 284554094763532154162826 75268294719320410085 rows2_4 = true := by decide +kernel

private def rows2_5 : List Row := [
  ⟨284554094763532154162827, 384148027930768408119816, 77406762831540065083065, 4509869148810345819091, -906370534588647267616737, -906370534588647267616733, 3974007414442620204516, 68209307026499235826951, 23⟩,
  ⟨384148027930768408119816, 518599837706537350961751, 145616069858039300910016, 8483876563252966023607, -1705046306731116980878166, -1705046306731116980878158, 3974007414442620204516, 68209307026499235826951, 16⟩,
  ⟨518599837706537350961751, 700109780903825423798363, 213825376884538536736967, 12457883977695586228123, -2503722078873586694139614, -2503722078873586694139605, 3974007414442620204516, 68209307026499235826951, 15⟩,
  ⟨700109780903825423798363, 945148204220164322127790, 282034683911037772563918, 16431891392138206432639, -3302397851016056407401077, -3302397851016056407401070, 3974007414442620204516, 68209307026499235826951, 15⟩,
  ⟨945148204220164322127790, 1275950075697221834872516, 350243990937537008390869, 20405898806580826637155, -4101073623158526120662556, -4101073623158526120662549, 3974007414442620204516, 68209307026499235826951, 17⟩,
  ⟨1275950075697221834872516, 1582178093864555075241919, 350243990937537008390869, 20405898806580826637155, -4101073623158526120662554, -4101073623158526120662547, 3974007414442620204516, 68209307026499235826951, 16⟩,
  ⟨1582178093864555075241919, 2135940426717149351576590, 418453297964036244217820, 24379906221023446841671, -4899749395300995833924056, -4899749395300995833924053, 3974007414442620204516, 68209307026499235826951, 23⟩,
  ⟨2135940426717149351576590, 2477690894991893247828844, 418453297964036244217820, 24379906221023446841671, -4899749395300995833924054, -4899749395300995833924048, 3974007414442620204516, 68209307026499235826951, 15⟩,
  ⟨2477690894991893247828844, 2874121438190596167481459, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185598, -5698425167443465547185590, 3974007414442620204516, 68209307026499235826951, 14⟩,
  ⟨2874121438190596167481459, 3333980868301091554278492, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185604, -5698425167443465547185597, 3974007414442620204516, 68209307026499235826951, 17⟩,
  ⟨3333980868301091554278492, 3867417807229266202963050, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185609, -5698425167443465547185603, 3974007414442620204516, 68209307026499235826951, 19⟩,
  ⟨3867417807229266202963050, 4486204656385948795437138, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185613, -5698425167443465547185608, 3974007414442620204516, 68209307026499235826951, 22⟩,
  ⟨4486204656385948795437138, 5203997401407700602707080, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185616, -5698425167443465547185612, 3974007414442620204516, 68209307026499235826951, 26⟩,
  ⟨5203997401407700602707080, 6036636985632932699140212, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185619, -5698425167443465547185615, 3974007414442620204516, 68209307026499235826951, 30⟩,
  ⟨6036636985632932699140212, 7485429862184836546933862, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185621, -5698425167443465547185618, 3974007414442620204516, 68209307026499235826951, 52⟩,
  ⟨7485429862184836546933862, 11228144793277254820400793, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185622, -5698425167443465547185620, 3974007414442620204516, 68209307026499235826951, 132⟩,
  ⟨11228144793277254820400793, 13024647960201615591664919, 486662604990535480044771, 28353913635466067046187, -5698425167443465547185621, -5698425167443465547185619, 3974007414442620204516, 68209307026499235826951, 64⟩,
  ⟨13024647960201615591664919, 15108591633833874086331306, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345584, -126164029455898711751345551, 599406193759230028174443, 10288124011827744316767142, 4⟩,
  ⟨15108591633833874086331306, 17525966295247293940144314, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345612, -126164029455898711751345583, 599406193759230028174443, 10288124011827744316767142, 4⟩,
  ⟨17525966295247293940144314, 20330120902486860970567404, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345635, -126164029455898711751345611, 599406193759230028174443, 10288124011827744316767142, 5⟩,
  ⟨20330120902486860970567404, 23582940246884758725858188, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345655, -126164029455898711751345634, 599406193759230028174443, 10288124011827744316767142, 6⟩,
  ⟨23582940246884758725858188, 27356210686386320121995498, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345672, -126164029455898711751345654, 599406193759230028174443, 10288124011827744316767142, 7⟩,
  ⟨27356210686386320121995498, 31733204396208131341514777, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345686, -126164029455898711751345671, 599406193759230028174443, 10288124011827744316767142, 7⟩,
  ⟨31733204396208131341514777, 36810517099601432356157141, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345697, -126164029455898711751345685, 599406193759230028174443, 10288124011827744316767142, 9⟩,
  ⟨36810517099601432356157141, 42700199835537661533142283, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345706, -126164029455898711751345696, 599406193759230028174443, 10288124011827744316767142, 10⟩,
  ⟨42700199835537661533142283, 49532231809223687378445048, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345713, -126164029455898711751345705, 599406193759230028174443, 10288124011827744316767142, 11⟩,
  ⟨49532231809223687378445048, 61419967443437372349271859, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345720, -126164029455898711751345712, 599406193759230028174443, 10288124011827744316767142, 19⟩,
  ⟨61419967443437372349271859, 82916956048640452671517009, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345723, -126164029455898711751345719, 599406193759230028174443, 10288124011827744316767142, 35⟩,
  ⟨82916956048640452671517009, 102817025500314161312681091, 10774786616818279796811913, 627760107394696095220630, -126164029455898711751345723, -126164029455898711751345719, 599406193759230028174443, 10288124011827744316767142, 32⟩,
  ⟨102817025500314161312681091, 119267749580364427122710065, 42612483862282583707202881, 2482686515943318313836333, -498957692656151381458197406, -498957692656151381458197394, 1854926408548622218615703, 31837697245464303910390968, 7⟩,
  ⟨119267749580364427122710065, 147892009479651889632160480, 42612483862282583707202881, 2482686515943318313836333, -498957692656151381458197417, -498957692656151381458197405, 1854926408548622218615703, 31837697245464303910390968, 12⟩,
  ⟨147892009479651889632160480, 199654212797530051003416648, 42612483862282583707202881, 2482686515943318313836333, -498957692656151381458197423, -498957692656151381458197416, 1854926408548622218615703, 31837697245464303910390968, 21⟩,
  ⟨199654212797530051003416648, 247571223868937263244236643, 42612483862282583707202881, 2482686515943318313836333, -498957692656151381458197422, -498957692656151381458197418, 1854926408548622218615703, 31837697245464303910390968, 20⟩,
  ⟨247571223868937263244236643, 306988317597482206422853437, 74450181107746887617593849, 4337612924491940532452036, -871751355856404051165049176, -871751355856404051165049168, 1854926408548622218615703, 31837697245464303910390968, 14⟩,
  ⟨306988317597482206422853437, 414434228756600978670852139, 74450181107746887617593849, 4337612924491940532452036, -871751355856404051165049179, -871751355856404051165049175, 1854926408548622218615703, 31837697245464303910390968, 25⟩,
  ⟨414434228756600978670852139, 480743705357657135258188481, 74450181107746887617593849, 4337612924491940532452036, -871751355856404051165049176, -871751355856404051165049171, 1854926408548622218615703, 31837697245464303910390968, 16⟩,
  ⟨480743705357657135258188481, 557662698214882276899498637, 106287878353211191527984817, 6192539333040562751067739, -1244545019056656720871900986, -1244545019056656720871900977, 1854926408548622218615703, 31837697245464303910390968, 13⟩,
  ⟨557662698214882276899498637, 646888729929263441203418418, 106287878353211191527984817, 6192539333040562751067739, -1244545019056656720871900992, -1244545019056656720871900985, 1854926408548622218615703, 31837697245464303910390968, 15⟩,
  ⟨646888729929263441203418418, 750390926717945591795965364, 106287878353211191527984817, 6192539333040562751067739, -1244545019056656720871900997, -1244545019056656720871900991, 1854926408548622218615703, 31837697245464303910390968, 17⟩,
  ⟨750390926717945591795965364, 870453474992816886483319822, 106287878353211191527984817, 6192539333040562751067739, -1244545019056656720871901001, -1244545019056656720871900996, 1854926408548622218615703, 31837697245464303910390968, 20⟩,
  ⟨870453474992816886483319822, 1079362308991092939239316579, 106287878353211191527984817, 6192539333040562751067739, -1244545019056656720871901005, -1244545019056656720871901000, 1854926408548622218615703, 31837697245464303910390968, 34⟩,
  ⟨1079362308991092939239316579, 1338409263148955244656752557, 106287878353211191527984817, 6192539333040562751067739, -1244545019056656720871901007, -1244545019056656720871901004, 1854926408548622218615703, 31837697245464303910390968, 42⟩,
  ⟨1338409263148955244656752557, 1806852505251089580286615951, 106287878353211191527984817, 6192539333040562751067739, -1244545019056656720871901008, -1244545019056656720871901006, 1854926408548622218615703, 31837697245464303910390968, 76⟩,
  ⟨1806852505251089580286615951, 2095948906091263913132474503, 106287878353211191527984817, 6192539333040562751067739, -1244545019056656720871901007, -1244545019056656720871901004, 1854926408548622218615703, 31837697245464303910390968, 47⟩,
  ⟨2095948906091263913132474503, 2431300731065866139233670423, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763146, -14062788872823476599297763122, 63780319738954249729293093, 1094716480777576219190239138, 5⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_5 : cover params2 2431300731065866139233670422 284554094763532154162827 rows2_5 = true := by decide +kernel

private def rows2_6 : List Row := [
  ⟨2431300731065866139233670423, 2820308848036404721511057690, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763166, -14062788872823476599297763145, 63780319738954249729293093, 1094716480777576219190239138, 6⟩,
  ⟨2820308848036404721511057690, 3271558263722229476952826920, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763183, -14062788872823476599297763165, 63780319738954249729293093, 1094716480777576219190239138, 7⟩,
  ⟨3271558263722229476952826920, 3795007585917786193265279227, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763198, -14062788872823476599297763182, 63780319738954249729293093, 1094716480777576219190239138, 8⟩,
  ⟨3795007585917786193265279227, 4402208799664631984187723903, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763210, -14062788872823476599297763197, 63780319738954249729293093, 1094716480777576219190239138, 9⟩,
  ⟨4402208799664631984187723903, 5106562207610973101657759727, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763221, -14062788872823476599297763209, 63780319738954249729293093, 1094716480777576219190239138, 11⟩,
  ⟨5106562207610973101657759727, 5923612160828728797923001283, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763230, -14062788872823476599297763220, 63780319738954249729293093, 1094716480777576219190239138, 12⟩,
  ⟨5923612160828728797923001283, 6871390106561325405590681488, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763238, -14062788872823476599297763229, 63780319738954249729293093, 1094716480777576219190239138, 14⟩,
  ⟨6871390106561325405590681488, 7970812523611137470485190526, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763245, -14062788872823476599297763237, 63780319738954249729293093, 1094716480777576219190239138, 16⟩,
  ⟨7970812523611137470485190526, 9246142527388919465762821010, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763250, -14062788872823476599297763244, 63780319738954249729293093, 1094716480777576219190239138, 19⟩,
  ⟨9246142527388919465762821010, 10725525331771146580284872371, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763255, -14062788872823476599297763249, 63780319738954249729293093, 1094716480777576219190239138, 22⟩,
  ⟨10725525331771146580284872371, 12441609384854530033130451950, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763259, -14062788872823476599297763254, 63780319738954249729293093, 1094716480777576219190239138, 25⟩,
  ⟨12441609384854530033130451950, 14432266886431254838431324262, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763262, -14062788872823476599297763258, 63780319738954249729293093, 1094716480777576219190239138, 29⟩,
  ⟨14432266886431254838431324262, 16741429588260255612580336143, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763265, -14062788872823476599297763261, 63780319738954249729293093, 1094716480777576219190239138, 34⟩,
  ⟨16741429588260255612580336143, 19420058322381896510593189925, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763267, -14062788872823476599297763264, 63780319738954249729293093, 1094716480777576219190239138, 39⟩,
  ⟨19420058322381896510593189925, 22527267653962999952288100313, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763268, -14062788872823476599297763266, 63780319738954249729293093, 1094716480777576219190239138, 45⟩,
  ⟨22527267653962999952288100313, 26131630478597079944654196363, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763269, -14062788872823476599297763267, 63780319738954249729293093, 1094716480777576219190239138, 52⟩,
  ⟨26131630478597079944654196363, 35277701146106057925283165090, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763270, -14062788872823476599297763268, 63780319738954249729293093, 1094716480777576219190239138, 131⟩,
  ⟨35277701146106057925283165090, 43744349421171511827351124711, 1201004359130787410718223955, 69972859071994812480360832, -14062788872823476599297763270, -14062788872823476599297763268, 63780319738954249729293093, 1094716480777576219190239138, 121⟩,
  ⟨43744349421171511827351124711, 50743445328558953719727304664, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634156880, -589392587639529360449634156835, 2862694682618746748943726373, 49134890846009072647919197338, 3⟩,
  ⟨50743445328558953719727304664, 58862396581128386314883673410, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634156918, -589392587639529360449634156879, 2862694682618746748943726373, 49134890846009072647919197338, 3⟩,
  ⟨58862396581128386314883673410, 68280380034108928125265061155, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634156950, -589392587639529360449634156917, 2862694682618746748943726373, 49134890846009072647919197338, 4⟩,
  ⟨68280380034108928125265061155, 79205240839566356625307470939, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634156976, -589392587639529360449634156949, 2862694682618746748943726373, 49134890846009072647919197338, 4⟩,
  ⟨79205240839566356625307470939, 91878079373896973685356666289, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634156998, -589392587639529360449634156975, 2862694682618746748943726373, 49134890846009072647919197338, 5⟩,
  ⟨91878079373896973685356666289, 106578572073720489475013732895, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634157016, -589392587639529360449634156997, 2862694682618746748943726373, 49134890846009072647919197338, 6⟩,
  ⟨106578572073720489475013732895, 123631143605515767791015930158, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634157029, -589392587639529360449634157015, 2862694682618746748943726373, 49134890846009072647919197338, 6⟩,
  ⟨123631143605515767791015930158, 143412126582398290637578478983, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634157040, -589392587639529360449634157028, 2862694682618746748943726373, 49134890846009072647919197338, 7⟩,
  ⟨143412126582398290637578478983, 177831036962173880390597313938, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634157049, -589392587639529360449634157039, 2862694682618746748943726373, 49134890846009072647919197338, 12⟩,
  ⟨177831036962173880390597313938, 240071899898934738527306373816, 50335895205139860058637421293, 2932667541690741561424087205, -589392587639529360449634157053, -589392587639529360449634157048, 2862694682618746748943726373, 49134890846009072647919197338, 22⟩,
  ⟨240071899898934738527306373816, 297689155874679075773859903531, 99470786051148932706556618631, 5795362224309488310367813578, -1164722386406235244299970550905, -1164722386406235244299970550895, 2862694682618746748943726373, 49134890846009072647919197338, 10⟩,
  ⟨297689155874679075773859903531, 401880360430816752294710869766, 99470786051148932706556618631, 5795362224309488310367813578, -1164722386406235244299970550907, -1164722386406235244299970550901, 2862694682618746748943726373, 49134890846009072647919197338, 18⟩,
  ⟨401880360430816752294710869766, 498331646934212772845441478509, 148605676897158005354475815969, 8658056906928235059311539951, -1740052185172941128150306944780, -1740052185172941128150306944776, 2862694682618746748943726373, 49134890846009072647919197338, 12⟩,
  ⟨498331646934212772845441478509, 672747723361187243341345995987, 197740567743167078002395013307, 11520751589546981808255266324, -2315381983939647012000643338666, -2315381983939647012000643338660, 2862694682618746748943726373, 49134890846009072647919197338, 16⟩,
  ⟨672747723361187243341345995987, 834207176967872181743269035023, 246875458589176150650314210645, 14383446272165728557198992697, -2890711782706352895850979732563, -2890711782706352895850979732558, 2862694682618746748943726373, 49134890846009072647919197338, 12⟩,
  ⟨834207176967872181743269035023, 1034416899440161505361653603428, 296010349435185223298233407983, 17246140954784475306142719070, -3466041581473058779701316126473, -3466041581473058779701316126469, 2862694682618746748943726373, 49134890846009072647919197338, 12⟩,
  ⟨1034416899440161505361653603428, 1396462814244218032238232364627, 345145240281194295946152605321, 20108835637403222055086445443, -4041371380239764663551652520398, -4041371380239764663551652520392, 2862694682618746748943726373, 49134890846009072647919197338, 19⟩,
  ⟨1396462814244218032238232364627, 1731613889662830359975408132137, 394280131127203368594071802659, 22971530320021968804030171816, -4616701179006470547401988914344, -4616701179006470547401988914335, 2862694682618746748943726373, 49134890846009072647919197338, 15⟩,
  ⟨1731613889662830359975408132137, 2337678751044820985966800978384, 394280131127203368594071802659, 22971530320021968804030171816, -4616701179006470547401988914348, -4616701179006470547401988914343, 2862694682618746748943726373, 49134890846009072647919197338, 27⟩,
  ⟨2337678751044820985966800978384, 2898721651295578022598833213196, 394280131127203368594071802659, 22971530320021968804030171816, -4616701179006470547401988914347, -4616701179006470547401988914342, 2862694682618746748943726373, 49134890846009072647919197338, 25⟩,
  ⟨2898721651295578022598833213196, 3594414847606516748022553184363, 837695153100415809836062802656, 48805755322662684357004070005, -9808732156779646978654314222703, -9808732156779646978654314222692, 25834225002640715552973898189, 443415021973212441241990999997, 15⟩,
  ⟨3594414847606516748022553184363, 4457074411032080767547965948610, 837695153100415809836062802656, 48805755322662684357004070005, -9808732156779646978654314222710, -9808732156779646978654314222702, 25834225002640715552973898189, 443415021973212441241990999997, 18⟩,
  ⟨4457074411032080767547965948610, 6685611616548121151321948922915, 837695153100415809836062802656, 48805755322662684357004070005, -9808732156779646978654314222713, -9808732156779646978654314222709, 25834225002640715552973898189, 443415021973212441241990999997, 46⟩,
  ⟨6685611616548121151321948922915, 7755309475195820535533460750581, 837695153100415809836062802656, 48805755322662684357004070005, -9808732156779646978654314222710, -9808732156779646978654314222705, 25834225002640715552973898189, 443415021973212441241990999997, 22⟩,
  ⟨7755309475195820535533460750581, 8996158991227151821218814470673, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753879, -24809495291332470388560953753867, 74639980325303399909977968194, 1281110175073628251078053802653, 11⟩,
  ⟨8996158991227151821218814470673, 10435544429823496112613824785980, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753889, -24809495291332470388560953753878, 74639980325303399909977968194, 1281110175073628251078053802653, 12⟩,
  ⟨10435544429823496112613824785980, 12105231538595255490632036751736, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753896, -24809495291332470388560953753888, 74639980325303399909977968194, 1281110175073628251078053802653, 14⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_6 : cover params2 12105231538595255490632036751735 2431300731065866139233670423 rows2_6 = true := by decide +kernel

private def rows2_7 : List Row := [
  ⟨12105231538595255490632036751736, 14042068584770496369133162632013, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753903, -24809495291332470388560953753895, 74639980325303399909977968194, 1281110175073628251078053802653, 16⟩,
  ⟨14042068584770496369133162632013, 16288799558333775788194468653135, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753909, -24809495291332470388560953753902, 74639980325303399909977968194, 1281110175073628251078053802653, 19⟩,
  ⟨16288799558333775788194468653135, 18895007487667179914305583637636, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753914, -24809495291332470388560953753908, 74639980325303399909977968194, 1281110175073628251078053802653, 22⟩,
  ⟨18895007487667179914305583637636, 21918208685693928700594477019657, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753918, -24809495291332470388560953753913, 74639980325303399909977968194, 1281110175073628251078053802653, 25⟩,
  ⟨21918208685693928700594477019657, 25425122075404957292689593342802, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753921, -24809495291332470388560953753917, 74639980325303399909977968194, 1281110175073628251078053802653, 29⟩,
  ⟨25425122075404957292689593342802, 29493141607469750459519928277650, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753924, -24809495291332470388560953753920, 74639980325303399909977968194, 1281110175073628251078053802653, 33⟩,
  ⟨29493141607469750459519928277650, 34212044264664910533043116802074, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753926, -24809495291332470388560953753923, 74639980325303399909977968194, 1281110175073628251078053802653, 39⟩,
  ⟨34212044264664910533043116802074, 39685971347011296218330015490405, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753927, -24809495291332470388560953753925, 74639980325303399909977968194, 1281110175073628251078053802653, 45⟩,
  ⟨39685971347011296218330015490405, 46035726762533103613262817968869, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753928, -24809495291332470388560953753926, 74639980325303399909977968194, 1281110175073628251078053802653, 52⟩,
  ⟨46035726762533103613262817968869, 62148231129419689877904804257973, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753929, -24809495291332470388560953753927, 74639980325303399909977968194, 1281110175073628251078053802653, 131⟩,
  ⟨62148231129419689877904804257973, 72091948110126840258369572939248, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753929, -24809495291332470388560953753928, 74639980325303399909977968194, 1281110175073628251078053802653, 81⟩,
  ⟨72091948110126840258369572939248, 83626659807747134699708704609527, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753929, -24809495291332470388560953753927, 74639980325303399909977968194, 1281110175073628251078053802653, 94⟩,
  ⟨83626659807747134699708704609527, 97006925376986676251662097347051, 2118805328174044060914116605309, 123445735647966084266982038199, -24809495291332470388560953753928, -24809495291332470388560953753926, 74639980325303399909977968194, 1281110175073628251078053802653, 109⟩,
  ⟨97006925376986676251662097347051, 112528033437304544451928032922579, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212562, -1156237546535846461283710512212520, 5629698084483777191924169687149, 96627349942905610992213301041558, 3⟩,
  ⟨112528033437304544451928032922579, 130532518787273271564236518190191, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212596, -1156237546535846461283710512212561, 5629698084483777191924169687149, 96627349942905610992213301041558, 4⟩,
  ⟨130532518787273271564236518190191, 151417721793236995014514361100621, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212626, -1156237546535846461283710512212595, 5629698084483777191924169687149, 96627349942905610992213301041558, 4⟩,
  ⟨151417721793236995014514361100621, 175644557280154914216836658876720, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212651, -1156237546535846461283710512212625, 5629698084483777191924169687149, 96627349942905610992213301041558, 5⟩,
  ⟨175644557280154914216836658876720, 203747686444979700491530524296995, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212672, -1156237546535846461283710512212650, 5629698084483777191924169687149, 96627349942905610992213301041558, 5⟩,
  ⟨203747686444979700491530524296995, 236347316276176452570175408184514, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212690, -1156237546535846461283710512212671, 5629698084483777191924169687149, 96627349942905610992213301041558, 6⟩,
  ⟨236347316276176452570175408184514, 274162886880364684981403473494036, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212705, -1156237546535846461283710512212689, 5629698084483777191924169687149, 96627349942905610992213301041558, 7⟩,
  ⟨274162886880364684981403473494036, 318028948781223034578428029253081, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212717, -1156237546535846461283710512212704, 5629698084483777191924169687149, 96627349942905610992213301041558, 8⟩,
  ⟨318028948781223034578428029253081, 368913580586218720110976513933573, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212727, -1156237546535846461283710512212716, 5629698084483777191924169687149, 96627349942905610992213301041558, 9⟩,
  ⟨368913580586218720110976513933573, 427939753480013715328732756162944, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212735, -1156237546535846461283710512212726, 5629698084483777191924169687149, 96627349942905610992213301041558, 11⟩,
  ⟨427939753480013715328732756162944, 530645294315217007007628617642050, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212742, -1156237546535846461283710512212734, 5629698084483777191924169687149, 96627349942905610992213301041558, 18⟩,
  ⟨530645294315217007007628617642050, 658000164950869088689459485876142, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212746, -1156237546535846461283710512212741, 5629698084483777191924169687149, 96627349942905610992213301041558, 23⟩,
  ⟨658000164950869088689459485876142, 888300222683673269730770305932791, 98746155271079655053127417646867, 5753143820131743276191151725348, -1156237546535846461283710512212747, -1156237546535846461283710512212744, 5629698084483777191924169687149, 96627349942905610992213301041558, 41⟩,
  ⟨888300222683673269730770305932791, 1030428258313060992887693554882037, 392865815756144576151595553982159, 22889129544879007020497624863193, -4600140690852053374746281095097196, -4600140690852053374746281095097183, 17135985724747263744306473137845, 294119660485064921098468136335292, 7⟩,
  ⟨1030428258313060992887693554882037, 1277731040308195631180740008053725, 392865815756144576151595553982159, 22889129544879007020497624863193, -4600140690852053374746281095097207, -4600140690852053374746281095097195, 17135985724747263744306473137845, 294119660485064921098468136335292, 11⟩,
  ⟨1277731040308195631180740008053725, 1724936904416064102093999010872528, 392865815756144576151595553982159, 22889129544879007020497624863193, -4600140690852053374746281095097213, -4600140690852053374746281095097206, 17135985724747263744306473137845, 294119660485064921098468136335292, 20⟩,
  ⟨1724936904416064102093999010872528, 2138921761475919486596558773481934, 392865815756144576151595553982159, 22889129544879007020497624863193, -4600140690852053374746281095097212, -4600140690852053374746281095097206, 17135985724747263744306473137845, 294119660485064921098468136335292, 19⟩,
  ⟨2138921761475919486596558773481934, 3208382642213879229894838160222901, 686985476241209497250063690317451, 40025115269626270764804098001038, -8044043835168260288208851677981723, -8044043835168260288208851677981717, 17135985724747263744306473137845, 294119660485064921098468136335292, 27⟩,
  ⟨3208382642213879229894838160222901, 4812573963320818844842257240334351, 981105136726274418348531826652743, 57161100994373534509110571138883, -11487946979484467201671422260866261, -11487946979484467201671422260866255, 17135985724747263744306473137845, 294119660485064921098468136335292, 29⟩,
  ⟨4812573963320818844842257240334351, 5967591714517815367604398978014595, 1275224797211339339446999962988035, 74297086719120798253417044276728, -14931850123800674115133992843750832, -14931850123800674115133992843750822, 17135985724747263744306473137845, 294119660485064921098468136335292, 16⟩,
  ⟨5967591714517815367604398978014595, 8056248814599050746265938620319703, 1275224797211339339446999962988035, 74297086719120798253417044276728, -14931850123800674115133992843750837, -14931850123800674115133992843750831, 17135985724747263744306473137845, 294119660485064921098468136335292, 29⟩,
  ⟨8056248814599050746265938620319703, 9989748530102822925369763889196431, 1275224797211339339446999962988035, 74297086719120798253417044276728, -14931850123800674115133992843750836, -14931850123800674115133992843750833, 17135985724747263744306473137845, 294119660485064921098468136335292, 27⟩,
  ⟨9989748530102822925369763889196431, 12387288177327500427458507222603574, 4119794052119082939439468025299397, 240027245882109658504557605968029, -48239453515718229258864549114137151, -48239453515718229258864549114137138, 165730159162988860251140561691301, 2844569254907743599992468062311362, 10⟩,
  ⟨12387288177327500427458507222603574, 16722839039392125577068984750514824, 4119794052119082939439468025299397, 240027245882109658504557605968029, -48239453515718229258864549114137156, -48239453515718229258864549114137149, 165730159162988860251140561691301, 2844569254907743599992468062311362, 19⟩,
  ⟨16722839039392125577068984750514824, 22575832703179369529043129413195012, 6964363307026826539431936087610759, 405757405045098518755698167659330, -81547056907635784402595105384523507, -81547056907635784402595105384523497, 165730159162988860251140561691301, 2844569254907743599992468062311362, 15⟩,
  ⟨22575832703179369529043129413195012, 30477374149292148864208224707813266, 9808932561934570139424404149922121, 571487564208087379006838729350631, -114854660299553339546325661654909873, -114854660299553339546325661654909865, 165730159162988860251140561691301, 2844569254907743599992468062311362, 14⟩,
  ⟨30477374149292148864208224707813266, 45716061223938223296312337061719899, 12653501816842313739416872212233483, 737217723371076239257979291041932, -148162263691470894690056217925296253, -148162263691470894690056217925296245, 165730159162988860251140561691301, 2844569254907743599992468062311362, 21⟩,
  ⟨45716061223938223296312337061719899, 56687915917683396887427297956532674, 15498071071750057339409340274544845, 902947882534065099509119852733233, -181469867083388449833786774195682643, -181469867083388449833786774195682638, 165730159162988860251140561691301, 2844569254907743599992468062311362, 13⟩,
  ⟨56687915917683396887427297956532674, 76528686488872585798026852241319109, 18342640326657800939401808336856207, 1068678041697053959760260414424534, -214777470475306004977517330466069050, -214777470475306004977517330466069045, 165730159162988860251140561691301, 2844569254907743599992468062311362, 19⟩,
  ⟨76528686488872585798026852241319109, 94895571246202006389553296779235695, 21187209581565544539394276399167569, 1234408200860042820011400976115835, -248085073867223560121247886736455477, -248085073867223560121247886736455471, 165730159162988860251140561691301, 2844569254907743599992468062311362, 15⟩,
  ⟨94895571246202006389553296779235695, 117670508345290487923046088006252261, 21187209581565544539394276399167569, 1234408200860042820011400976115835, -248085073867223560121247886736455478, -248085073867223560121247886736455476, 165730159162988860251140561691301, 2844569254907743599992468062311362, 19⟩,
  ⟨117670508345290487923046088006252261, 145911430348160205024577149127752803, 45218988418038832678781020860646500, 2634546560883074500273942513922971, -529477751126364675386226329743297423, -529477751126364675386226329743297412, 1400138360023031680262541537807136, 24031778836473288139386744461478931, 11⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_7 : cover params2 145911430348160205024577149127752802 12105231538595255490632036751736 rows2_7 = true := by decide +kernel

private def rows2_8 : List Row := [
  ⟨145911430348160205024577149127752803, 196980430970016276783179151322466284, 45218988418038832678781020860646500, 2634546560883074500273942513922971, -529477751126364675386226329743297427, -529477751126364675386226329743297422, 1400138360023031680262541537807136, 24031778836473288139386744461478931, 20⟩,
  ⟨196980430970016276783179151322466284, 265923581809521973657291854285329483, 69250767254512120818167765322125431, 4034684920906106180536484051730107, -810870428385505790651204772750139406, -810870428385505790651204772750139397, 1400138360023031680262541537807136, 24031778836473288139386744461478931, 18⟩,
  ⟨265923581809521973657291854285329483, 329745241443807247335041899313808558, 69250767254512120818167765322125431, 4034684920906106180536484051730107, -810870428385505790651204772750139406, -810870428385505790651204772750139402, 1400138360023031680262541537807136, 24031778836473288139386744461478931, 16⟩,
  ⟨329745241443807247335041899313808558, 408884099390320986695451955149122611, 93282546090985408957554509783604362, 5434823280929137860799025589537243, -1092263105644646905916183215756981417, -1092263105644646905916183215756981409, 1400138360023031680262541537807136, 24031778836473288139386744461478931, 15⟩,
  ⟨408884099390320986695451955149122611, 551993534176933332038860139451315524, 93282546090985408957554509783604362, 5434823280929137860799025589537243, -1092263105644646905916183215756981418, -1092263105644646905916183215756981415, 1400138360023031680262541537807136, 24031778836473288139386744461478931, 27⟩,
  ⟨551993534176933332038860139451315524, 684471982379397331728186572919631249, 210596871018444106054495764028687655, 12269784921881307401860592716881622, -2465918888548434927097344874520804891, -2465918888548434927097344874520804881, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 11⟩,
  ⟨684471982379397331728186572919631249, 924037176212186397833051873441502186, 210596871018444106054495764028687655, 12269784921881307401860592716881622, -2465918888548434927097344874520804894, -2465918888548434927097344874520804890, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 20⟩,
  ⟨924037176212186397833051873441502186, 1247450187886451637074620029146027951, 327911195945902803151437018273770948, 19104746562833476942922159844226001, -3839574671452222948278506533284628400, -3839574671452222948278506533284628392, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 17⟩,
  ⟨1247450187886451637074620029146027951, 1546838232979200029972528836141074659, 327911195945902803151437018273770948, 19104746562833476942922159844226001, -3839574671452222948278506533284628398, -3839574671452222948278506533284628393, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 16⟩,
  ⟨1546838232979200029972528836141074659, 2320257349468800044958793254211611988, 445225520873361500248378272518854241, 25939708203785646483983726971570380, -5213230454356010969459668192048451932, -5213230454356010969459668192048451926, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 30⟩,
  ⟨2320257349468800044958793254211611988, 2691498525383808052152200174885469906, 562539845800820197345319526763937534, 32774669844737816025045294098914759, -6586886237259798990640829850812275498, -6586886237259798990640829850812275490, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 12⟩,
  ⟨2691498525383808052152200174885469906, 3337458171475921984668728216857982683, 562539845800820197345319526763937534, 32774669844737816025045294098914759, -6586886237259798990640829850812275505, -6586886237259798990640829850812275497, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 20⟩,
  ⟨3337458171475921984668728216857982683, 4505568531492494679302783092758276622, 562539845800820197345319526763937534, 32774669844737816025045294098914759, -6586886237259798990640829850812275508, -6586886237259798990640829850812275503, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 36⟩,
  ⟨4505568531492494679302783092758276622, 5586904979050693402335451035020263011, 562539845800820197345319526763937534, 32774669844737816025045294098914759, -6586886237259798990640829850812275508, -6586886237259798990640829850812275505, 6834961640952169541061567127344379, 117314324927458697096941254245083293, 33⟩,
  ⟨5586904979050693402335451035020263011, 6480809775698804346709123200623505092, 2367473708130739486478219361300833429, 137933641019903433641242743523003415, -27721200731942983983744481062012925701, -27721200731942983983744481062012925687, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 7⟩,
  ⟨6480809775698804346709123200623505092, 7517739339810613042182582912723265906, 2367473708130739486478219361300833429, 137933641019903433641242743523003415, -27721200731942983983744481062012925712, -27721200731942983983744481062012925700, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 8⟩,
  ⟨7517739339810613042182582912723265906, 9321996781365160172306402811776849723, 2367473708130739486478219361300833429, 137933641019903433641242743523003415, -27721200731942983983744481062012925722, -27721200731942983983744481062012925711, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 14⟩,
  ⟨9321996781365160172306402811776849723, 12584695654842966232613643795898747126, 2367473708130739486478219361300833429, 137933641019903433641242743523003415, -27721200731942983983744481062012925728, -27721200731942983983744481062012925721, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 24⟩,
  ⟨12584695654842966232613643795898747126, 15605022612005278128440918306914446436, 2367473708130739486478219361300833429, 137933641019903433641242743523003415, -27721200731942983983744481062012925727, -27721200731942983983744481062012925723, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 22⟩,
  ⟨15605022612005278128440918306914446436, 18101826229926122628991465236020757865, 2367473708130739486478219361300833429, 137933641019903433641242743523003415, -27721200731942983983744481062012925724, -27721200731942983983744481062012925719, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 19⟩,
  ⟨18101826229926122628991465236020757865, 20998118426714302249630099673784079123, 4172407570460658775611119195837729324, 243092612195069051257440192947092071, -48855515226626168976848132273213576025, -48855515226626168976848132273213576016, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 12⟩,
  ⟨20998118426714302249630099673784079123, 24357817374988590609570915621589531782, 4172407570460658775611119195837729324, 243092612195069051257440192947092071, -48855515226626168976848132273213576032, -48855515226626168976848132273213576024, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 14⟩,
  ⟨24357817374988590609570915621589531782, 28255068154986765107102262121043856867, 4172407570460658775611119195837729324, 243092612195069051257440192947092071, -48855515226626168976848132273213576037, -48855515226626168976848132273213576031, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 17⟩,
  ⟨28255068154986765107102262121043856867, 32775879059784647524238624060410873965, 4172407570460658775611119195837729324, 243092612195069051257440192947092071, -48855515226626168976848132273213576041, -48855515226626168976848132273213576036, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 19⟩,
  ⟨32775879059784647524238624060410873965, 40642090034132962930055893834909483716, 4172407570460658775611119195837729324, 243092612195069051257440192947092071, -48855515226626168976848132273213576045, -48855515226626168976848132273213576040, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 33⟩,
  ⟨40642090034132962930055893834909483716, 50396191642324874033269308355287759807, 4172407570460658775611119195837729324, 243092612195069051257440192947092071, -48855515226626168976848132273213576047, -48855515226626168976848132273213576044, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 41⟩,
  ⟨50396191642324874033269308355287759807, 62491277636482843801253942360556822160, 4172407570460658775611119195837729324, 243092612195069051257440192947092071, -48855515226626168976848132273213576048, -48855515226626168976848132273213576046, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 50⟩,
  ⟨62491277636482843801253942360556822160, 72489882058320098809454573138245913705, 4172407570460658775611119195837729324, 243092612195069051257440192947092071, -48855515226626168976848132273213576047, -48855515226626168976848132273213576045, 105158971175165617616197449424088656, 1804933862329919289132899834536895895, 42⟩,
  ⟨72489882058320098809454573138245913705, 84088263187651314618967304840365259897, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411008, -509689466760944874761584973943336410984, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 5⟩,
  ⟨84088263187651314618967304840365259897, 97542385297675524958002073614823701480, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411027, -509689466760944874761584973943336411007, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 6⟩,
  ⟨97542385297675524958002073614823701480, 113149166945303608951282405393195493716, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411043, -509689466760944874761584973943336411026, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 7⟩,
  ⟨113149166945303608951282405393195493716, 131253033656552186383487590256106772710, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411056, -509689466760944874761584973943336411042, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 8⟩,
  ⟨131253033656552186383487590256106772710, 152253519041600536204845604697083856343, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411066, -509689466760944874761584973943336411055, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 9⟩,
  ⟨152253519041600536204845604697083856343, 176614082088256621997620901448617273357, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411075, -509689466760944874761584973943336411065, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 10⟩,
  ⟨176614082088256621997620901448617273357, 219001461789438211277049917796285418962, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411083, -509689466760944874761584973943336411074, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 17⟩,
  ⟨219001461789438211277049917796285418962, 271561812618903381983541898067393919512, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411087, -509689466760944874761584973943336411082, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 21⟩,
  ⟨271561812618903381983541898067393919512, 366608447035519565677781562390981791341, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411088, -509689466760944874761584973943336411085, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 38⟩,
  ⟨366608447035519565677781562390981791341, 425265798561202696186226612373538877955, 43529009566936507045244091792914189135, 2536085093125856130190599378895009366, -509689466760944874761584973943336411086, -509689466760944874761584973943336411082, 2292992480930787078933159185947917295, 39356601996475848269632972597076459811, 24⟩,
  ⟨425265798561202696186226612373538877955, 493308326330995127576022870353305098427, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657345, -1480212885056208455307906789556795657332, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 10⟩,
  ⟨493308326330995127576022870353305098427, 572237658543954347988186529609833914175, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657355, -1480212885056208455307906789556795657344, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 11⟩,
  ⟨572237658543954347988186529609833914175, 663795683910987043666296374347407340443, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657364, -1480212885056208455307906789556795657354, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 13⟩,
  ⟨663795683910987043666296374347407340443, 770002993336744970652903794242992514913, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657371, -1480212885056208455307906789556795657363, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 15⟩,
  ⟨770002993336744970652903794242992514913, 893203472270624165957368401321871317299, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657378, -1480212885056208455307906789556795657370, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 17⟩,
  ⟨893203472270624165957368401321871317299, 1036116027833924032510547345533370728066, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657383, -1480212885056208455307906789556795657377, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 20⟩,
  ⟨1036116027833924032510547345533370728066, 1201894592287351877712234920818710044556, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657388, -1480212885056208455307906789556795657382, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 23⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_8 : cover params2 1201894592287351877712234920818710044555 145911430348160205024577149127752803 rows2_8 = true := by decide +kernel

private def rows2_9 : List Row := [
  ⟨1201894592287351877712234920818710044556, 1394197727053328178146192508149703651684, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657392, -1480212885056208455307906789556795657387, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 27⟩,
  ⟨1394197727053328178146192508149703651684, 1617269363381860686649583309453656235953, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657396, -1480212885056208455307906789556795657391, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 31⟩,
  ⟨1617269363381860686649583309453656235953, 1876032461522958396513516638966241233705, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657399, -1480212885056208455307906789556795657395, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 36⟩,
  ⟨1876032461522958396513516638966241233705, 2176197655366631739955679301200839831097, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657401, -1480212885056208455307906789556795657398, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 41⟩,
  ⟨2176197655366631739955679301200839831097, 2524389280225292818348587989392974204072, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657403, -1480212885056208455307906789556795657400, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 48⟩,
  ⟨2524389280225292818348587989392974204072, 2928291565061339669284362067695850076723, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657404, -1480212885056208455307906789556795657402, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 55⟩,
  ⟨2928291565061339669284362067695850076723, 3396818215471154016369859998527186088998, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657406, -1480212885056208455307906789556795657403, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 64⟩,
  ⟨3396818215471154016369859998527186088998, 3940309129946538658989037598291535863237, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657406, -1480212885056208455307906789556795657405, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 74⟩,
  ⟨3940309129946538658989037598291535863237, 4885983321133707937146406621881504470413, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657407, -1480212885056208455307906789556795657405, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 129⟩,
  ⟨4885983321133707937146406621881504470413, 5667740652515101207089831681382545185679, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657407, -1480212885056208455307906789556795657406, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 107⟩,
  ⟨5667740652515101207089831681382545185679, 6574579156917517400224204750403752415387, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657407, -1480212885056208455307906789556795657406, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 124⟩,
  ⟨6574579156917517400224204750403752415387, 7232037072609269140246625225444127656925, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657407, -1480212885056208455307906789556795657406, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 90⟩,
  ⟨7232037072609269140246625225444127656925, 7955240779870196054271287747988540422617, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219354, -165274153659534402119723975456417777219302, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 1⟩,
  ⟨7955240779870196054271287747988540422617, 8750764857857215659698416522787394464878, 126414621130348862360121156182904838081, 7365162667182499339314357943737936027, -1480212885056208455307906789556795657406, -1480212885056208455307906789556795657405, 4829077574056643209123758564842926661, 82885611563412355314877064389990648946, 109⟩,
  ⟨8750764857857215659698416522787394464878, 10150887235114370165250163166433377579258, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219466, -165274153659534402119723975456417777219400, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 2⟩,
  ⟨10150887235114370165250163166433377579258, 11775029192732669391690189273062717991939, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219522, -165274153659534402119723975456417777219465, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 2⟩,
  ⟨11775029192732669391690189273062717991939, 13659033863569896494360619556752752870649, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219569, -165274153659534402119723975456417777219521, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 3⟩,
  ⟨13659033863569896494360619556752752870649, 15844479281741079933458318685833193329952, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219610, -165274153659534402119723975456417777219568, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 3⟩,
  ⟨15844479281741079933458318685833193329952, 18379595966819652722811649675566504262744, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219645, -165274153659534402119723975456417777219609, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 4⟩,
  ⟨18379595966819652722811649675566504262744, 21320331321510797158461513623657144944783, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219675, -165274153659534402119723975456417777219644, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 4⟩,
  ⟨21320331321510797158461513623657144944783, 24731584332952524703815355803442288135948, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219700, -165274153659534402119723975456417777219674, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 5⟩,
  ⟨24731584332952524703815355803442288135948, 28688637826224928656425812731993054237699, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219722, -165274153659534402119723975456417777219699, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 5⟩,
  ⟨28688637826224928656425812731993054237699, 33278819878420917241453942769111942915730, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219740, -165274153659534402119723975456417777219721, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 6⟩,
  ⟨33278819878420917241453942769111942915730, 38603431058968264000086573612169853782246, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219755, -165274153659534402119723975456417777219739, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 7⟩,
  ⟨38603431058968264000086573612169853782246, 44779980028403186240100425390117030387405, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219767, -165274153659534402119723975456417777219754, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 8⟩,
  ⟨44779980028403186240100425390117030387405, 51944776832947696038516493452535755249389, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219777, -165274153659534402119723975456417777219766, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 9⟩,
  ⟨51944776832947696038516493452535755249389, 60255941126219327404679132404941476089291, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219784, -165274153659534402119723975456417777219776, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 11⟩,
  ⟨60255941126219327404679132404941476089291, 74717366996511965981802124182127430350720, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219791, -165274153659534402119723975456417777219783, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 18⟩,
  ⟨74717366996511965981802124182127430350720, 100868445445291154075432867645872030973472, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219795, -165274153659534402119723975456417777219790, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 32⟩,
  ⟨100868445445291154075432867645872030973472, 125076872352161031053536755880881318407105, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219794, -165274153659534402119723975456417777219791, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 30⟩,
  ⟨125076872352161031053536755880881318407105, 145089171928506796022102636821822329352241, 14114908557032136077288325400692427675937, 822362133631314069873017490319753825658, -165274153659534402119723975456417777219792, -165274153659534402119723975456417777219787, 814996970964131570533703132376015889631, 13988493935901787214928204244509522837856, 25⟩,
  ⟨145089171928506796022102636821822329352241, 168303439437067883385639058713313902048599, 42218311049966059369504855045894378189730, 2459721238226759710279738113015523540947, -494342248093546997903864019579696536002131, -494342248093546997903864019579696536002119, 1637359104595445640406720622695769715289, 28103402492933923292216529645201950513793, 10⟩,
  ⟨168303439437067883385639058713313902048599, 195231989746998744727341308107444126376374, 42218311049966059369504855045894378189730, 2459721238226759710279738113015523540947, -494342248093546997903864019579696536002139, -494342248093546997903864019579696536002130, 1637359104595445640406720622695769715289, 28103402492933923292216529645201950513793, 11⟩,
  ⟨195231989746998744727341308107444126376374, 226469108106518543883715917404635186596593, 42218311049966059369504855045894378189730, 2459721238226759710279738113015523540947, -494342248093546997903864019579696536002146, -494342248093546997903864019579696536002138, 1637359104595445640406720622695769715289, 28103402492933923292216529645201950513793, 13⟩,
  ⟨226469108106518543883715917404635186596593, 262704165403561510905110464189376816452047, 42218311049966059369504855045894378189730, 2459721238226759710279738113015523540947, -494342248093546997903864019579696536002152, -494342248093546997903864019579696536002145, 1637359104595445640406720622695769715289, 28103402492933923292216529645201950513793, 15⟩,
  ⟨262704165403561510905110464189376816452047, 325753165100416273522336975594827252400538, 42218311049966059369504855045894378189730, 2459721238226759710279738113015523540947, -494342248093546997903864019579696536002157, -494342248093546997903864019579696536002151, 1637359104595445640406720622695769715289, 28103402492933923292216529645201950513793, 26⟩,
  ⟨325753165100416273522336975594827252400538, 439766772885561969255154917053016790740726, 42218311049966059369504855045894378189730, 2459721238226759710279738113015523540947, -494342248093546997903864019579696536002160, -494342248093546997903864019579696536002156, 1637359104595445640406720622695769715289, 28103402492933923292216529645201950513793, 47⟩,
  ⟨439766772885561969255154917053016790740726, 545310798378096841876392097145740820518500, 42218311049966059369504855045894378189730, 2459721238226759710279738113015523540947, -494342248093546997903864019579696536002160, -494342248093546997903864019579696536002158, 1637359104595445640406720622695769715289, 28103402492933923292216529645201950513793, 43⟩,
  ⟨545310798378096841876392097145740820518500, 632560526118592336576614832689059351801460, 42218311049966059369504855045894378189730, 2459721238226759710279738113015523540947, -494342248093546997903864019579696536002159, -494342248093546997903864019579696536002156, 1637359104595445640406720622695769715289, 28103402492933923292216529645201950513793, 36⟩,
  ⟨632560526118592336576614832689059351801460, 733770210297567110428873205919308848089693, 323631579842696338878750514966462597841903, 18855407772182763612364887413804434501918, -3789463831088841581111188181181154510797669, -3789463831088841581111188181181154510797653, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 6⟩,
  ⟨733770210297567110428873205919308848089693, 851173443945177848097492918866398263784043, 323631579842696338878750514966462597841903, 18855407772182763612364887413804434501918, -3789463831088841581111188181181154510797682, -3789463831088841581111188181181154510797668, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 7⟩,
  ⟨851173443945177848097492918866398263784043, 1055455070492020531640891219394333847092213, 323631579842696338878750514966462597841903, 18855407772182763612364887413804434501918, -3789463831088841581111188181181154510797693, -3789463831088841581111188181181154510797681, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 11⟩,
  ⟨1055455070492020531640891219394333847092213, 1424864345164227717715203146182350693574487, 323631579842696338878750514966462597841903, 18855407772182763612364887413804434501918, -3789463831088841581111188181181154510797700, -3789463831088841581111188181181154510797692, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 20⟩,
  ⟨1424864345164227717715203146182350693574487, 1766831788003642369966851901266114860032363, 323631579842696338878750514966462597841903, 18855407772182763612364887413804434501918, -3789463831088841581111188181181154510797699, -3789463831088841581111188181181154510797694, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 19⟩,
  ⟨1766831788003642369966851901266114860032363, 2385222913804917199455250066709255061043690, 605044848635426618387996174887030817494076, 35251094306138767514450036714593345462889, -7084585414084136164318512342782612485593293, -7084585414084136164318512342782612485593287, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 18⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_9 : cover params2 2385222913804917199455250066709255061043689 1201894592287351877712234920818710044556 rows2_9 = true := by decide +kernel

private def rows2_10 : List Row := [
  ⟨2385222913804917199455250066709255061043690, 3220050933636638219264587590057494332408981, 886458117428156897897241834807599037146249, 51646780840094771416535186015382256423860, -10379706997079430747525836504384070460388910, -10379706997079430747525836504384070460388901, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 17⟩,
  ⟨3220050933636638219264587590057494332408981, 3992863157709431391888088611671292972187136, 886458117428156897897241834807599037146249, 51646780840094771416535186015382256423860, -10379706997079430747525836504384070460388908, -10379706997079430747525836504384070460388902, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 15⟩,
  ⟨3992863157709431391888088611671292972187136, 5390365262907732379048919625756245512452633, 1167871386220887177406487494728167256798422, 68042467374050775318620335316171167384831, -13674828580074725330733160665985528435184550, -13674828580074725330733160665985528435184546, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 21⟩,
  ⟨5390365262907732379048919625756245512452633, 6252823704972969559696746765877244794445054, 1167871386220887177406487494728167256798422, 68042467374050775318620335316171167384831, -13674828580074725330733160665985528435184547, -13674828580074725330733160665985528435184542, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 13⟩,
  ⟨6252823704972969559696746765877244794445054, 7753501394166482254023965989687783545111866, 1449284655013617456915733154648735476450595, 84438153908006779220705484616960078345802, -16969950163070019913940484827586986409980224, -16969950163070019913940484827586986409980217, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 18⟩,
  ⟨7753501394166482254023965989687783545111866, 10467226882124751042932354086078507785901019, 1449284655013617456915733154648735476450595, 84438153908006779220705484616960078345802, -16969950163070019913940484827586986409980227, -16969950163070019913940484827586986409980223, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 33⟩,
  ⟨10467226882124751042932354086078507785901019, 12979361333834691293236119066737349654517263, 1449284655013617456915733154648735476450595, 84438153908006779220705484616960078345802, -16969950163070019913940484827586986409980226, -16969950163070019913940484827586986409980222, 16395686533956003902085149300788910960971, 281413268792730279509245659920568219652173, 30⟩,
  ⟨12979361333834691293236119066737349654517263, 16094408053955017203612787642754313571601406, 4629267233833582650256445123866774649003958, 269710148257976341564201603151669145998377, -54204972072205354325028778644362417204736436, -54204972072205354325028778644362417204736423, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 12⟩,
  ⟨16094408053955017203612787642754313571601406, 19957065986904221332479856677015348828785743, 4629267233833582650256445123866774649003958, 269710148257976341564201603151669145998377, -54204972072205354325028778644362417204736443, -54204972072205354325028778644362417204736435, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 15⟩,
  ⟨19957065986904221332479856677015348828785743, 26942039082320698798847806513970720918860753, 4629267233833582650256445123866774649003958, 269710148257976341564201603151669145998377, -54204972072205354325028778644362417204736445, -54204972072205354325028778644362417204736441, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 26⟩,
  ⟨26942039082320698798847806513970720918860753, 31252765335492010606663455556206036265878473, 4629267233833582650256445123866774649003958, 269710148257976341564201603151669145998377, -54204972072205354325028778644362417204736442, -54204972072205354325028778644362417204736438, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 16⟩,
  ⟨31252765335492010606663455556206036265878473, 36253207789170732303729608445199002068419028, 7809249812653547843597157093084813821557321, 454982142607945903907697721686378213650952, -91439993981340688736117072461137847999492725, -91439993981340688736117072461137847999492716, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 11⟩,
  ⟨36253207789170732303729608445199002068419028, 44953977658571708056624714472046762564839594, 7809249812653547843597157093084813821557321, 454982142607945903907697721686378213650952, -91439993981340688736117072461137847999492732, -91439993981340688736117072461137847999492724, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 20⟩,
  ⟨44953977658571708056624714472046762564839594, 55742932296628917990214645945337985580401096, 7809249812653547843597157093084813821557321, 454982142607945903907697721686378213650952, -91439993981340688736117072461137847999492736, -91439993981340688736117072461137847999492731, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 24⟩,
  ⟨55742932296628917990214645945337985580401096, 75252958600449039286789772026206280533541479, 7809249812653547843597157093084813821557321, 454982142607945903907697721686378213650952, -91439993981340688736117072461137847999492737, -91439993981340688736117072461137847999492735, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 43⟩,
  ⟨75252958600449039286789772026206280533541479, 87293431976520885572676135550399285418908115, 7809249812653547843597157093084813821557321, 454982142607945903907697721686378213650952, -91439993981340688736117072461137847999492736, -91439993981340688736117072461137847999492732, 185271994349969562343496118534709067652575, 3179982578819965193340711969218039172553363, 27⟩,
  ⟨87293431976520885572676135550399285418908115, 101260381092764227264304317238463171085933413, 34416981829434156567729340341557294458782647, 2005200564781753177974287005280221922256383, -402994997834498089355556583661326822792727353, -402994997834498089355556583661326822792727340, 1550218422173807274066589283593843708605431, 26607732016780608724132183248472480637225326, 7⟩,
  ⟨101260381092764227264304317238463171085933413, 117462042067606503626593007996617278459682759, 34416981829434156567729340341557294458782647, 2005200564781753177974287005280221922256383, -402994997834498089355556583661326822792727363, -402994997834498089355556583661326822792727352, 1550218422173807274066589283593843708605431, 26607732016780608724132183248472480637225326, 9⟩,
  ⟨117462042067606503626593007996617278459682759, 145652932163832064496975329915805425290006621, 34416981829434156567729340341557294458782647, 2005200564781753177974287005280221922256383, -402994997834498089355556583661326822792727373, -402994997834498089355556583661326822792727362, 1550218422173807274066589283593843708605431, 26607732016780608724132183248472480637225326, 15⟩,
  ⟨145652932163832064496975329915805425290006621, 180609635883151759976249409095598727359608210, 34416981829434156567729340341557294458782647, 2005200564781753177974287005280221922256383, -402994997834498089355556583661326822792727378, -402994997834498089355556583661326822792727372, 1550218422173807274066589283593843708605431, 26607732016780608724132183248472480637225326, 18⟩,
  ⟨180609635883151759976249409095598727359608210, 243823008442254875967936702279058281935471083, 34416981829434156567729340341557294458782647, 2005200564781753177974287005280221922256383, -402994997834498089355556583661326822792727380, -402994997834498089355556583661326822792727377, 1550218422173807274066589283593843708605431, 26607732016780608724132183248472480637225326, 32⟩,
  ⟨243823008442254875967936702279058281935471083, 302340530468396046200241510826032269599984142, 95441695675648921859590863931587069554790620, 5560619551737313630015163294154287553118197, -1117544999522153579330552678522842620378689482, -1117544999522153579330552678522842620378689468, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 11⟩,
  ⟨302340530468396046200241510826032269599984142, 408159716132334662370326039615143563959978591, 95441695675648921859590863931587069554790620, 5560619551737313630015163294154287553118197, -1117544999522153579330552678522842620378689489, -1117544999522153579330552678522842620378689481, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 20⟩,
  ⟨408159716132334662370326039615143563959978591, 506118048004094981339204289122778019310373452, 95441695675648921859590863931587069554790620, 5560619551737313630015163294154287553118197, -1117544999522153579330552678522842620378689489, -1117544999522153579330552678522842620378689485, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 18⟩,
  ⟨506118048004094981339204289122778019310373452, 627586379525077776860613318512244743944863080, 156466409521863687151452387521616844650798593, 9116038538692874082056039583028353183980011, -1832095001209809069305548773384358417964651643, -1832095001209809069305548773384358417964651634, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 14⟩,
  ⟨627586379525077776860613318512244743944863080, 847241612358854998761827979991530404325565158, 156466409521863687151452387521616844650798593, 9116038538692874082056039583028353183980011, -1832095001209809069305548773384358417964651645, -1832095001209809069305548773384358417964651641, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 25⟩,
  ⟨847241612358854998761827979991530404325565158, 982800270336271798563720456790175269017655583, 156466409521863687151452387521616844650798593, 9116038538692874082056039583028353183980011, -1832095001209809069305548773384358417964651643, -1832095001209809069305548773384358417964651638, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 15⟩,
  ⟨982800270336271798563720456790175269017655583, 1140048313590075286333915729876603312060480476, 217491123368078452443313911111646619746806566, 12671457525648434534096915871902418814841825, -2546645002897464559280544868245874215550613849, -2546645002897464559280544868245874215550613840, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 13⟩,
  ⟨1140048313590075286333915729876603312060480476, 1322456043764487332147342246656859841990157352, 217491123368078452443313911111646619746806566, 12671457525648434534096915871902418814841825, -2546645002897464559280544868245874215550613855, -2546645002897464559280544868245874215550613848, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 15⟩,
  ⟨1322456043764487332147342246656859841990157352, 1534049010766805305290917006121957416708582528, 217491123368078452443313911111646619746806566, 12671457525648434534096915871902418814841825, -2546645002897464559280544868245874215550613860, -2546645002897464559280544868245874215550613854, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 17⟩,
  ⟨1534049010766805305290917006121957416708582528, 1902220773350838578560737087591227196718642334, 217491123368078452443313911111646619746806566, 12671457525648434534096915871902418814841825, -2546645002897464559280544868245874215550613865, -2546645002897464559280544868245874215550613859, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 30⟩,
  ⟨1902220773350838578560737087591227196718642334, 2358753758955039837415313988613121723931116494, 217491123368078452443313911111646619746806566, 12671457525648434534096915871902418814841825, -2546645002897464559280544868245874215550613867, -2546645002897464559280544868245874215550613864, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 37⟩,
  ⟨2358753758955039837415313988613121723931116494, 3184317574589303780510673884627714327307007266, 217491123368078452443313911111646619746806566, 12671457525648434534096915871902418814841825, -2546645002897464559280544868245874215550613868, -2546645002897464559280544868245874215550613866, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 66⟩,
  ⟨3184317574589303780510673884627714327307007266, 3693808386523592385392381706168148619676128428, 217491123368078452443313911111646619746806566, 12671457525648434534096915871902418814841825, -2546645002897464559280544868245874215550613867, -2546645002897464559280544868245874215550613865, 3555418986955560452040876288874065630861814, 61024713846214765291861523590029775096007973, 41⟩,
  ⟨3693808386523592385392381706168148619676128428, 4284817728367367167055162779155052398824308976, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487231, -23634355027764836523499899909074383737541487209, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 6⟩,
  ⟨4284817728367367167055162779155052398824308976, 4970388564906145913783988823819860782636198412, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487249, -23634355027764836523499899909074383737541487230, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 6⟩,
  ⟨4970388564906145913783988823819860782636198412, 5765650735291129259989427035631038507857990157, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487264, -23634355027764836523499899909074383737541487248, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 7⟩,
  ⟨5765650735291129259989427035631038507857990157, 6688154852937709941587735361332004669115268582, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487277, -23634355027764836523499899909074383737541487263, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 8⟩,
  ⟨6688154852937709941587735361332004669115268582, 7758259629407743532241773019145125416173711555, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487287, -23634355027764836523499899909074383737541487276, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 10⟩,
  ⟨7758259629407743532241773019145125416173711555, 8999581170112982497400456702208345482761505403, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487296, -23634355027764836523499899909074383737541487286, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 11⟩,
  ⟨8999581170112982497400456702208345482761505403, 10439514157331059696984529774561680760003346267, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487303, -23634355027764836523499899909074383737541487295, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 13⟩,
  ⟨10439514157331059696984529774561680760003346267, 12109836422504029248502054538491549681603881669, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487308, -23634355027764836523499899909074383737541487302, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 15⟩,
  ⟨12109836422504029248502054538491549681603881669, 15016197163904996268142547627729521605188813269, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487313, -23634355027764836523499899909074383737541487307, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 25⟩,
  ⟨15016197163904996268142547627729521605188813269, 20271866171271744961992439297434854167004897913, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487315, -23634355027764836523499899909074383737541487312, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 45⟩,
  ⟨20271866171271744961992439297434854167004897913, 25137114052376963752870624728819219167086073412, 2018444824158920837281686723594849352817267067, 117598536717791471258913119135995834964438239, -23634355027764836523499899909074383737541487315, -23634355027764836523499899909074383737541487312, 104927079192143036724816203264093416149596414, 1800953700790842384838372812483202733070460501, 42⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_10 : cover params2 25137114052376963752870624728819219167086073411 2385222913804917199455250066709255061043690 rows2_10 = true := by decide +kernel

private def rows2_11 : List Row := [
  ⟨25137114052376963752870624728819219167086073412, 29159052300757277953329924685430294233819845157, 11893177821585446571246806430457449497156795836, 692919762781100393019381798944072590971787609, -139259485163691554581718854586200428209698310195, -139259485163691554581718854586200428209698310178, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 6⟩,
  ⟨29159052300757277953329924685430294233819845157, 33824500668878442425862712635099141311231020382, 11893177821585446571246806430457449497156795836, 692919762781100393019381798944072590971787609, -139259485163691554581718854586200428209698310208, -139259485163691554581718854586200428209698310194, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 7⟩,
  ⟨33824500668878442425862712635099141311231020382, 39236420775898993214000746656715003921027983643, 11893177821585446571246806430457449497156795836, 692919762781100393019381798944072590971787609, -139259485163691554581718854586200428209698310218, -139259485163691554581718854586200428209698310207, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 8⟩,
  ⟨39236420775898993214000746656715003921027983643, 48653161762114751585360925854326604862074699717, 11893177821585446571246806430457449497156795836, 692919762781100393019381798944072590971787609, -139259485163691554581718854586200428209698310228, -139259485163691554581718854586200428209698310217, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 14⟩,
  ⟨48653161762114751585360925854326604862074699717, 65681768378854914640237249903340916563800844617, 11893177821585446571246806430457449497156795836, 692919762781100393019381798944072590971787609, -139259485163691554581718854586200428209698310233, -139259485163691554581718854586200428209698310227, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 25⟩,
  ⟨65681768378854914640237249903340916563800844617, 81445392789780094153894189880142736539113047325, 11893177821585446571246806430457449497156795836, 692919762781100393019381798944072590971787609, -139259485163691554581718854586200428209698310233, -139259485163691554581718854586200428209698310229, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 23⟩,
  ⟨81445392789780094153894189880142736539113047325, 94476655636144909218517260260965574385371134897, 11893177821585446571246806430457449497156795836, 692919762781100393019381798944072590971787609, -139259485163691554581718854586200428209698310230, -139259485163691554581718854586200428209698310225, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 19⟩,
  ⟨94476655636144909218517260260965574385371134897, 109592920537928094693480021902720066287030516480, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133240, -254884615299618272639937809263326472681855133230, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 12⟩,
  ⟨109592920537928094693480021902720066287030516480, 127127787823996589844436825407155276892955399116, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133248, -254884615299618272639937809263326472681855133239, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 14⟩,
  ⟨127127787823996589844436825407155276892955399116, 147468233875836044219546717472300121195828262974, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133254, -254884615299618272639937809263326472681855133247, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 17⟩,
  ⟨147468233875836044219546717472300121195828262974, 171063151295969811294674192267868140587160785049, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133260, -254884615299618272639937809263326472681855133253, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 19⟩,
  ⟨171063151295969811294674192267868140587160785049, 198433255503324981101822063030727043081106510656, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133264, -254884615299618272639937809263326472681855133259, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 22⟩,
  ⟨198433255503324981101822063030727043081106510656, 230182576383856978078113593115643369974083552360, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133268, -254884615299618272639937809263326472681855133263, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 26⟩,
  ⟨230182576383856978078113593115643369974083552360, 267011788605274094570611768014146309169936920737, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133271, -254884615299618272639937809263326472681855133267, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 30⟩,
  ⟨267011788605274094570611768014146309169936920737, 309733674782117949701909650896409718637126828054, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133274, -254884615299618272639937809263326472681855133270, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 34⟩,
  ⟨309733674782117949701909650896409718637126828054, 359291062747256821654215195039835273619067120542, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133275, -254884615299618272639937809263326472681855133273, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 40⟩,
  ⟨359291062747256821654215195039835273619067120542, 416777632786817913118889626246208917398117859828, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133276, -254884615299618272639937809263326472681855133274, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 46⟩,
  ⟨416777632786817913118889626246208917398117859828, 562649804262204182710500995432382038487459110767, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133277, -254884615299618272639937809263326472681855133275, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 116⟩,
  ⟨562649804262204182710500995432382038487459110767, 652673772944156851944181154701563164645452568489, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133277, -254884615299618272639937809263326472681855133276, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 71⟩,
  ⟨652673772944156851944181154701563164645452568489, 757101576615221948255250139453813270988724979447, 21767910819011972305211926137320049641496324605, 1268240988844409314779850478752149346979136979, -254884615299618272639937809263326472681855133277, -254884615299618272639937809263326472681855133275, 575321226063308921760468679808076756007349370, 9874732997426525733965119706862600144339528769, 83⟩,
  ⟨757101576615221948255250139453813270988724979447, 878237828873657459976090161766423394346920976158, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621498, -9291471280922184533095980088156879061018941621457, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 3⟩,
  ⟨878237828873657459976090161766423394346920976158, 1018755881493442653572264587649051137442428332343, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621532, -9291471280922184533095980088156879061018941621497, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 4⟩,
  ⟨1018755881493442653572264587649051137442428332343, 1181756822532393478143826921672899319433216865517, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621560, -9291471280922184533095980088156879061018941621531, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 4⟩,
  ⟨1181756822532393478143826921672899319433216865517, 1370837914137576434646839229140563210542531563999, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621583, -9291471280922184533095980088156879061018941621559, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 5⟩,
  ⟨1370837914137576434646839229140563210542531563999, 1590171980399588664190333505803053324229336614238, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621602, -9291471280922184533095980088156879061018941621582, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 5⟩,
  ⟨1590171980399588664190333505803053324229336614238, 1844599497263522850460786866731541856106030472516, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621617, -9291471280922184533095980088156879061018941621601, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 6⟩,
  ⟨1844599497263522850460786866731541856106030472516, 2287303376606768334571375714747111901571477785919, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621632, -9291471280922184533095980088156879061018941621616, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 10⟩,
  ⟨2287303376606768334571375714747111901571477785919, 2836256186992392734868505886286418757948632454539, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621640, -9291471280922184533095980088156879061018941621631, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 12⟩,
  ⟨2836256186992392734868505886286418757948632454539, 3828945852439730192072482946486665323230653813627, 793519522481857528721594460650384387238207214549, 46231996824462044253835085914885453247256280614, -9291471280922184533095980088156879061018941621643, -9291471280922184533095980088156879061018941621639, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 22⟩,
  ⟨3828945852439730192072482946486665323230653813627, 5169076900793635759297851977756998186361382648396, 1565271134144703085137976995163448724834918104493, 91195752660079679192890321351018757147533424249, -18328057946544750793552022367050431649356028110074, -18328057946544750793552022367050431649356028110066, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 15⟩,
  ⟨5169076900793635759297851977756998186361382648396, 6978253816071408275052100169971947551587866575334, 2337022745807548641554359529676513062431628994437, 136159508495697314131945556787152061047810567884, -27364644612167317054008064645943984237693114598521, -27364644612167317054008064645943984237693114598515, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 14⟩,
  ⟨6978253816071408275052100169971947551587866575334, 10467380724107112412578150254957921327381799863001, 3880525969133239754387124598702641737625050774325, 226087020166932584010056027659418668848364855154, -45437817943412449574920149203731089414367287575440, -45437817943412449574920149203731089414367287575430, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 16⟩,
  ⟨10467380724107112412578150254957921327381799863001, 14130963977544601756980502844193193791965429815051, 6195780804121776423636272202241834750415183444157, 360978287673785488827221733967818580549196286059, -72547577940280148356288276040411747179378547040855, -72547577940280148356288276040411747179378547040848, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 11⟩,
  ⟨14130963977544601756980502844193193791965429815051, 19076801369685212371923678839660811619153330250318, 8511035639110313092885419805781027763205316113989, 495869555180638393644387440276218492250027716964, -99657337937147847137656402877092404944389806506309, -99657337937147847137656402877092404944389806506298, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 10⟩,
  ⟨19076801369685212371923678839660811619153330250318, 25753681849075036702096966433542095685856995837929, 10054538862436004205718184874807156438398737893877, 585797066851873663522497911148485100050582004234, -117730511268392979658568487434879510121063979483301, -117730511268392979658568487434879510121063979483292, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 12⟩,
  ⟨25753681849075036702096966433542095685856995837929, 31934565492853045510600238377592198650462674839031, 10826290474098849762134567409320220775995448783821, 630760822687491298461553146584618403950859147869, -126767097934015545919024529713773062709401065971804, -126767097934015545919024529713773062709401065971800, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 10⟩,
  ⟨31934565492853045510600238377592198650462674839031, 39598861211137776433144295588214326326573716800398, 11598042085761695318550949943833285113592159673765, 675724578523108933400608382020751707851136291504, -135803684599638112179480571992666615297738152460318, -135803684599638112179480571992666615297738152460314, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 12⟩,
  ⟨39598861211137776433144295588214326326573716800398, 53458462635035998184744799044089340540874517680537, 12369793697424540874967332478346349451188870563709, 720688334358726568339663617456885011751413435139, -144840271265260678439936614271560167886075238948846, -144840271265260678439936614271560167886075238948840, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 20⟩,
  ⟨53458462635035998184744799044089340540874517680537, 66288493667444637749083550814670782270684401923865, 12369793697424540874967332478346349451188870563709, 720688334358726568339663617456885011751413435139, -144840271265260678439936614271560167886075238948845, -144840271265260678439936614271560167886075238948838, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 18⟩,
  ⟨66288493667444637749083550814670782270684401923865, 76894652654235779788936918945018107433993906231683, 13141545309087386431383715012859413788785581453653, 765652090194344203278718852893018315651690578774, -153876857930883244700392656550453720474412325437408, -153876857930883244700392656550453720474412325437401, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 14⟩,
  ⟨76894652654235779788936918945018107433993906231683, 95349369291252366938281779491822453218152443727286, 13141545309087386431383715012859413788785581453653, 765652090194344203278718852893018315651690578774, -153876857930883244700392656550453720474412325437414, -153876857930883244700392656550453720474412325437407, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 25⟩,
  ⟨95349369291252366938281779491822453218152443727286, 118233217921152935003469406569859841990509030221834, 13141545309087386431383715012859413788785581453653, 765652090194344203278718852893018315651690578774, -153876857930883244700392656550453720474412325437417, -153876857930883244700392656550453720474412325437413, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 30⟩,
  ⟨118233217921152935003469406569859841990509030221834, 159614844193556462254683698869310786687187190799475, 13141545309087386431383715012859413788785581453653, 765652090194344203278718852893018315651690578774, -153876857930883244700392656550453720474412325437418, -153876857930883244700392656550453720474412325437416, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 55⟩,
  ⟨159614844193556462254683698869310786687187190799475, 185153219264525496215433090688400512557137141327391, 13141545309087386431383715012859413788785581453653, 765652090194344203278718852893018315651690578774, -153876857930883244700392656550453720474412325437418, -153876857930883244700392656550453720474412325437415, 44963755835617634939055235436133303900277143635, 771751611662845556416382534513064337596710889944, 34⟩,
  ⟨185153219264525496215433090688400512557137141327391, 214777734346849575609902385198544594566279083939773, 92762568775274550576102387624528960859095781065515, 5404528387196027057890087205687261513462111195053, -1086174592181805279163204638132069595909223364550646, -1086174592181805279163204638132069595909223364550627, 4638876297001682854611368352794243197810420616279, 79621023466187164144718672611669547070310199611862, 6⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_11 : cover params2 214777734346849575609902385198544594566279083939772 25137114052376963752870624728819219167086073412 rows2_11 = true := by decide +kernel

private def rows2_12 : List Row := [
  ⟨214777734346849575609902385198544594566279083939773, 249142171842345507707486766830311729696883737370136, 92762568775274550576102387624528960859095781065515, 5404528387196027057890087205687261513462111195053, -1086174592181805279163204638132069595909223364550662, -1086174592181805279163204638132069595909223364550645, 4638876297001682854611368352794243197810420616279, 79621023466187164144718672611669547070310199611862, 7⟩,
  ⟨249142171842345507707486766830311729696883737370136, 289004919337120788940684649523161606448385135349357, 92762568775274550576102387624528960859095781065515, 5404528387196027057890087205687261513462111195053, -1086174592181805279163204638132069595909223364550674, -1086174592181805279163204638132069595909223364550661, 4638876297001682854611368352794243197810420616279, 79621023466187164144718672611669547070310199611862, 8⟩,
  ⟨289004919337120788940684649523161606448385135349357, 335245706431060115171194193446867463480126757005254, 92762568775274550576102387624528960859095781065515, 5404528387196027057890087205687261513462111195053, -1086174592181805279163204638132069595909223364550684, -1086174592181805279163204638132069595909223364550673, 4638876297001682854611368352794243197810420616279, 79621023466187164144718672611669547070310199611862, 9⟩,
  ⟨335245706431060115171194193446867463480126757005254, 388885019460029733598585264398366257636947038126094, 92762568775274550576102387624528960859095781065515, 5404528387196027057890087205687261513462111195053, -1086174592181805279163204638132069595909223364550692, -1086174592181805279163204638132069595909223364550683, 4638876297001682854611368352794243197810420616279, 79621023466187164144718672611669547070310199611862, 10⟩,
  ⟨388885019460029733598585264398366257636947038126094, 482217424130436869662245727853974159469814327276356, 92762568775274550576102387624528960859095781065515, 5404528387196027057890087205687261513462111195053, -1086174592181805279163204638132069595909223364550700, -1086174592181805279163204638132069595909223364550691, 4638876297001682854611368352794243197810420616279, 79621023466187164144718672611669547070310199611862, 18⟩,
  ⟨482217424130436869662245727853974159469814327276356, 650993522576089774044031732602865115284249341823080, 92762568775274550576102387624528960859095781065515, 5404528387196027057890087205687261513462111195053, -1086174592181805279163204638132069595909223364550704, -1086174592181805279163204638132069595909223364550699, 4638876297001682854611368352794243197810420616279, 79621023466187164144718672611669547070310199611862, 32⟩,
  ⟨650993522576089774044031732602865115284249341823080, 807231967994351319814599348427552742952469183860619, 92762568775274550576102387624528960859095781065515, 5404528387196027057890087205687261513462111195053, -1086174592181805279163204638132069595909223364550704, -1086174592181805279163204638132069595909223364550701, 4638876297001682854611368352794243197810420616279, 79621023466187164144718672611669547070310199611862, 29⟩,
  ⟨807231967994351319814599348427552742952469183860619, 1000967640312995636570103192050165401261061787987167, 357908729792010815873025835485256429647597542808407, 20852461458589764028281629969856027738196754201438, -4190821510796337871952425895977824663162481132765509, -4190821510796337871952425895977824663162481132765494, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 10⟩,
  ⟨1000967640312995636570103192050165401261061787987167, 1351306314422544109369639309267723291702433413782675, 357908729792010815873025835485256429647597542808407, 20852461458589764028281629969856027738196754201438, -4190821510796337871952425895977824663162481132765517, -4190821510796337871952425895977824663162481132765508, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 17⟩,
  ⟨1351306314422544109369639309267723291702433413782675, 1675619829883954695618352743491976881711017433090517, 357908729792010815873025835485256429647597542808407, 20852461458589764028281629969856027738196754201438, -4190821510796337871952425895977824663162481132765515, -4190821510796337871952425895977824663162481132765510, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 16⟩,
  ⟨1675619829883954695618352743491976881711017433090517, 2077768589056103822566757401930051333321661617032241, 623054890808747081169949283345983898436099304551299, 36300394529983500998673172734024793962931397207823, -7295468429410870464741647153823579730415738900980360, -7295468429410870464741647153823579730415738900980356, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 12⟩,
  ⟨2077768589056103822566757401930051333321661617032241, 2576433050429568739982779178393263653318860405119978, 888201051825483346466872731206711367224601066294191, 51748327601377237969064715498193560187666040214208, -10400115348025403057530868411669334797668996669195217, -10400115348025403057530868411669334797668996669195213, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 10⟩,
  ⟨2576433050429568739982779178393263653318860405119978, 3864649575644353109974168767589895479978290607679967, 1418493373858955877060719626928166304801604589779975, 82644193744164711909847801026531092637135326226978, -16609409185254468243109310927360844932175512205624957, -16609409185254468243109310927360844932175512205624947, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 16⟩,
  ⟨3864649575644353109974168767589895479978290607679967, 5796974363466529664961253151384843219967435911519950, 2213931856909164672951489970510348711167109875008651, 128987992958345922821022429319037391311339255246133, -25923349941098066021476974700898110133935285510269605, -25923349941098066021476974700898110133935285510269595, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 15⟩,
  ⟨5796974363466529664961253151384843219967435911519950, 7188248210698496784551953907717205592759620530284738, 2744224178942637203545336866231803648744113398494435, 159883859101133396761805514847374923760808541258903, -32132643778327131207055417216589620268441801046699394, -32132643778327131207055417216589620268441801046699389, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 9⟩,
  ⟨7188248210698496784551953907717205592759620530284738, 9704135084442970659145137775418227550225487715884396, 3274516500976109734139183761953258586321116921980219, 190779725243920870702588600375712456210277827271673, -38341937615556196392633859732281130402948316583129210, -38341937615556196392633859732281130402948316583129201, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 14⟩,
  ⟨9704135084442970659145137775418227550225487715884396, 14556202626664455988717706663127341325338231573826594, 3539662661992845999436107209813986055109618683723111, 206227658315314607672980143139881222435012470278058, -41446584534170728985423080990126885470201574351344133, -41446584534170728985423080990126885470201574351344126, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 24⟩,
  ⟨14556202626664455988717706663127341325338231573826594, 19650873545997015584768903995221910789206612624665901, 3804808823009582264733030657674713523898120445466003, 221675591386708344643371685904049988659747113284443, -44551231452785261578212302247972640537454832119559076, -44551231452785261578212302247972640537454832119559069, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 23⟩,
  ⟨19650873545997015584768903995221910789206612624665901, 24367083197036299325113440954075169378616199654585717, 3804808823009582264733030657674713523898120445466003, 221675591386708344643371685904049988659747113284443, -44551231452785261578212302247972640537454832119559074, -44551231452785261578212302247972640537454832119559070, 15447933071393736970391542764168766224734643006385, 265146161016736265296923447860727468788501761742892, 22⟩,
  ⟨24367083197036299325113440954075169378616199654585717, 30215183164325011163140666783053210029484087571686289, 7874763807035900794762984763210154516584742652674898, 458799115844810426257134914572268743544228869575271, -92207109824185055749213825753791036142162922007333136, -92207109824185055749213825753791036142162922007333128, 237123524458102081613763228668218754884481756290828, 4069954984026318530029954105535440992686622207208895, 13⟩,
  ⟨30215183164325011163140666783053210029484087571686289, 40790497271838765070239900157121833539803518221776490, 7874763807035900794762984763210154516584742652674898, 458799115844810426257134914572268743544228869575271, -92207109824185055749213825753791036142162922007333138, -92207109824185055749213825753791036142162922007333134, 237123524458102081613763228668218754884481756290828, 4069954984026318530029954105535440992686622207208895, 24⟩,
  ⟨40790497271838765070239900157121833539803518221776490, 50580216617080068687097476194831073589356362595002847, 11944718791062219324792938868745595509271364859883793, 695922640302912507870898143240487498428710625866099, -139862988195584849920215349259609431746871011895107241, -139862988195584849920215349259609431746871011895107231, 237123524458102081613763228668218754884481756290828, 4069954984026318530029954105535440992686622207208895, 15⟩,
  ⟨50580216617080068687097476194831073589356362595002847, 68283292433058092727581592863021949345631089503253843, 11944718791062219324792938868745595509271364859883793, 695922640302912507870898143240487498428710625866099, -139862988195584849920215349259609431746871011895107246, -139862988195584849920215349259609431746871011895107240, 237123524458102081613763228668218754884481756290828, 4069954984026318530029954105535440992686622207208895, 26⟩,
  ⟨68283292433058092727581592863021949345631089503253843, 84671282616992034982201175150147217188582550984034765, 11944718791062219324792938868745595509271364859883793, 695922640302912507870898143240487498428710625866099, -139862988195584849920215349259609431746871011895107245, -139862988195584849920215349259609431746871011895107241, 237123524458102081613763228668218754884481756290828, 4069954984026318530029954105535440992686622207208895, 24⟩,
  ⟨84671282616992034982201175150147217188582550984034765, 104992390445070123377929457186182549313842363220203108, 27959392566150757179615831843026632011229351926976481, 1628968805063927097355559515149193751741903008023026, -327381854762569494011432222025037259098450113677988658, -327381854762569494011432222025037259098450113677988646, 933046164761014589484661371908706253313192382156927, 16014673775088537854822892974281036501957987067092688, 13⟩,
  ⟨104992390445070123377929457186182549313842363220203108, 130190564151886952988632526910866361149164530393051853, 27959392566150757179615831843026632011229351926976481, 1628968805063927097355559515149193751741903008023026, -327381854762569494011432222025037259098450113677988664, -327381854762569494011432222025037259098450113677988657, 933046164761014589484661371908706253313192382156927, 16014673775088537854822892974281036501957987067092688, 16⟩,
  ⟨130190564151886952988632526910866361149164530393051853, 175757261605047386534653911329669587551372116030620001, 27959392566150757179615831843026632011229351926976481, 1628968805063927097355559515149193751741903008023026, -327381854762569494011432222025037259098450113677988666, -327381854762569494011432222025037259098450113677988663, 933046164761014589484661371908706253313192382156927, 16014673775088537854822892974281036501957987067092688, 28⟩,
  ⟨175757261605047386534653911329669587551372116030620001, 217939004390258759302970850048790288563701423877968801, 71933458907390052214054556660334300524416690921045650, 4190983774888868784195780402207093756796998398202979, -842282576092123632114081316815502345548479329138858806, -842282576092123632114081316815502345548479329138858796, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 11⟩,
  ⟨217939004390258759302970850048790288563701423877968801, 294217655926849325059010647565866889560996922235257881, 71933458907390052214054556660334300524416690921045650, 4190983774888868784195780402207093756796998398202979, -842282576092123632114081316815502345548479329138858808, -842282576092123632114081316815502345548479329138858803, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 19⟩,
  ⟨294217655926849325059010647565866889560996922235257881, 364829893349293163073173202981674943055636183571719772, 115907525248629347248493281477641969037604029915114819, 6752998744713810471036001289264993761852093788382932, -1357183297421677770216730411605967431998508544599728973, -1357183297421677770216730411605967431998508544599728970, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 11⟩,
  ⟨364829893349293163073173202981674943055636183571719772, 492520356021545770148783824025261173125108847821821692, 159881591589868642282932006294949637550791368909183988, 9315013714538752157876222176322893766907189178562885, -1872084018751231908319379506396432518448537760060599150, -1872084018751231908319379506396432518448537760060599143, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 14⟩,
  ⟨492520356021545770148783824025261173125108847821821692, 664902480629086789700858162434102583718896944559459284, 247829724272347232351809455929564974577166046897322326, 14439043654188635531556663950438693777017379958922791, -2901885461410340184524677695977362691348596190982339527, -2901885461410340184524677695977362691348596190982339519, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 12⟩,
  ⟨664902480629086789700858162434102583718896944559459284, 897618348849267166096158519286038488020510875155270033, 335777856954825822420686905564180311603540724885460664, 19563073593838518905237105724554493787127570739282697, -3931686904069448460729975885558292864248654621904079926, -3931686904069448460729975885558292864248654621904079918, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 12⟩,
  ⟨897618348849267166096158519286038488020510875155270033, 1113046752573091285959236563914687725145433485192534840, 423725989637304412489564355198795648629915402873599002, 24687103533488402278917547498670293797237761519642603, -4961488346728556736935274075139223037148713052825820347, -4961488346728556736935274075139223037148713052825820343, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 9⟩,
  ⟨1113046752573091285959236563914687725145433485192534840, 1380177973190633194589453339254212779180337521638743201, 467700055978543707524003080016103317143102741867668171, 27249118503313343965757768385728193802292856909822556, -5476389068058110875037923169929688123598742268286690567, -5476389068058110875037923169929688123598742268286690563, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 10⟩,
  ⟨1380177973190633194589453339254212779180337521638743201, 1711420686756385161290922140675223846183618526832041569, 511674122319783002558441804833410985656290080861737340, 29811133473138285652597989272786093807347952300002509, -5991289789387665013140572264720153210048771483747560796, -5991289789387665013140572264720153210048771483747560792, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 12⟩,
  ⟨1711420686756385161290922140675223846183618526832041569, 2310417927121119967742744889911552192347885011223256118, 555648188661022297592880529650718654169477419855806509, 32373148442963227339438210159843993812403047690182462, -6506190510717219151243221359510618296498800699208431038, -6506190510717219151243221359510618296498800699208431034, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 19⟩,
  ⟨2310417927121119967742744889911552192347885011223256118, 2864918229630188760001003663490324718511377413916837586, 599622255002261592627319254468026322682664758849875678, 34935163412788169026278431046901893817458143080362415, -7021091232046773289345870454301083382948829914669301303, -7021091232046773289345870454301083382948829914669301295, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 16⟩,
  ⟨2864918229630188760001003663490324718511377413916837586, 3867639610000754826001354945711938369990359508787730741, 599622255002261592627319254468026322682664758849875678, 34935163412788169026278431046901893817458143080362415, -7021091232046773289345870454301083382948829914669301307, -7021091232046773289345870454301083382948829914669301302, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 29⟩,
  ⟨3867639610000754826001354945711938369990359508787730741, 4795873116400935984241680132682803578788045790896786118, 599622255002261592627319254468026322682664758849875678, 34935163412788169026278431046901893817458143080362415, -7021091232046773289345870454301083382948829914669301306, -7021091232046773289345870454301083382948829914669301302, 2562014969824941686840220887057900005055095390179953, 43974066341239295034438724817307668513187338994069169, 27⟩,
  ⟨4795873116400935984241680132682803578788045790896786118, 5946882664337160620459683364526676437697176780712014786, 1842840831348024072916396488221386636561181615543696203, 107367505208189448765675514027763581457429524631267198, -21578174417469874006140260457693715235296518959468774250, -21578174417469874006140260457693715235296518959468774240, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 11⟩,
  ⟨5946882664337160620459683364526676437697176780712014786, 8028291596855166837620572542111013190891188653961219961, 1842840831348024072916396488221386636561181615543696203, 107367505208189448765675514027763581457429524631267198, -21578174417469874006140260457693715235296518959468774253, -21578174417469874006140260457693715235296518959468774249, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 20⟩,
  ⟨8028291596855166837620572542111013190891188653961219961, 10838193655754475230787772931849867807703104682847646947, 3086059407693786553205473721974746950439698472237516728, 179799847003590728505072597008625269097400906182171981, -36135257602892974722934650461086347087644208004268247231, -36135257602892974722934650461086347087644208004268247224, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 16⟩,
  ⟨10838193655754475230787772931849867807703104682847646947, 14631561435268541561563493457997321540399191321844323378, 4329277984039549033494550955728107264318215328931337253, 252232188798992008244469679989486956737372287733076764, -50692340788316075439729040464478978939991897049067720226, -50692340788316075439729040464478978939991897049067720219, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 16⟩,
  ⟨14631561435268541561563493457997321540399191321844323378, 19752607937612531108110716168296384079538908284489836560, 5572496560385311513783628189481467578196732185625157778, 324664530594393287983866762970348644377343669283981547, -65249423973739176156523430467871610792339586093867193236, -65249423973739176156523430467871610792339586093867193230, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 16⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_12 : cover params2 19752607937612531108110716168296384079538908284489836559 214777734346849575609902385198544594566279083939773 rows2_12 = true := by decide +kernel

private def rows2_13 : List Row := [
  ⟨19752607937612531108110716168296384079538908284489836560, 26666020715776916995949466827200118507377526184061279356, 6815715136731073994072705423234827892075249042318978303, 397096872389794567723263845951210332017315050834886330, -79806507159162276873317820471264242644687275138666666263, -79806507159162276873317820471264242644687275138666666256, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 18⟩,
  ⟨26666020715776916995949466827200118507377526184061279356, 33065865687563377074977338865728146949148132468235986401, 8058933713076836474361782656988188205953765899012798828, 469529214185195847462660928932072019657286432385791113, -94363590344585377590112210474656874497034964183466139311, -94363590344585377590112210474656874497034964183466139302, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 14⟩,
  ⟨33065865687563377074977338865728146949148132468235986401, 44638918678210559051219407468732998381349978832118581641, 8058933713076836474361782656988188205953765899012798828, 469529214185195847462660928932072019657286432385791113, -94363590344585377590112210474656874497034964183466139316, -94363590344585377590112210474656874497034964183466139310, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 25⟩,
  ⟨44638918678210559051219407468732998381349978832118581641, 55352259160981093223512065261228917992873973751827041234, 8058933713076836474361782656988188205953765899012798828, 469529214185195847462660928932072019657286432385791113, -94363590344585377590112210474656874497034964183466139314, -94363590344585377590112210474656874497034964183466139309, 72432341795401279739397082980861687639971381550904783, 1243218576345762480289077233753360313878516856693820525, 23⟩,
  ⟨55352259160981093223512065261228917992873973751827041234, 68636801359616555597154960923923858311163727452265531130, 17361086002499435429012642547729736725786048654719418181, 1011490770165792974664718940845005726954544246322487009, -203284263874593855897018810952706380846417617411731751732, -203284263874593855897018810952706380846417617411731751723, 541961555980597127202058011912933707297257813936695896, 9302152289422598954650859890741548519832282755706619353, 14⟩,
  ⟨68636801359616555597154960923923858311163727452265531130, 92659681835482350056159197247297208720071032060558467025, 17361086002499435429012642547729736725786048654719418181, 1011490770165792974664718940845005726954544246322487009, -203284263874593855897018810952706380846417617411731751735, -203284263874593855897018810952706380846417617411731751731, 541961555980597127202058011912933707297257813936695896, 9302152289422598954650859890741548519832282755706619353, 24⟩,
  ⟨92659681835482350056159197247297208720071032060558467025, 114898005475998114069637404586648538812888079755092499111, 17361086002499435429012642547729736725786048654719418181, 1011490770165792974664718940845005726954544246322487009, -203284263874593855897018810952706380846417617411731751733, -203284263874593855897018810952706380846417617411731751726, 541961555980597127202058011912933707297257813936695896, 9302152289422598954650859890741548519832282755706619353, 22⟩,
  ⟨114898005475998114069637404586648538812888079755092499111, 142473526790237661446350381687444188127981218896314698897, 26663238291922034383663502438471285245618331410426037534, 1553452326146390101866776952757939434251802060259182905, -312204937404602334203925411430755887195800270639997364209, -312204937404602334203925411430755887195800270639997364200, 541961555980597127202058011912933707297257813936695896, 9302152289422598954650859890741548519832282755706619353, 18⟩,
  ⟨142473526790237661446350381687444188127981218896314698897, 176667173219894700193474473292430793278696711431430226632, 26663238291922034383663502438471285245618331410426037534, 1553452326146390101866776952757939434251802060259182905, -312204937404602334203925411430755887195800270639997364214, -312204937404602334203925411430755887195800270639997364208, 541961555980597127202058011912933707297257813936695896, 9302152289422598954650859890741548519832282755706619353, 23⟩,
  ⟨176667173219894700193474473292430793278696711431430226632, 238500683846857845261190538944781570926240560432430805953, 26663238291922034383663502438471285245618331410426037534, 1553452326146390101866776952757939434251802060259182905, -312204937404602334203925411430755887195800270639997364215, -312204937404602334203925411430755887195800270639997364213, 541961555980597127202058011912933707297257813936695896, 9302152289422598954650859890741548519832282755706619353, 40⟩,
  ⟨238500683846857845261190538944781570926240560432430805953, 276660793262355100502981025175946622274439050101619734905, 26663238291922034383663502438471285245618331410426037534, 1553452326146390101866776952757939434251802060259182905, -312204937404602334203925411430755887195800270639997364214, -312204937404602334203925411430755887195800270639997364211, 541961555980597127202058011912933707297257813936695896, 9302152289422598954650859890741548519832282755706619353, 25⟩,
  ⟨276660793262355100502981025175946622274439050101619734905, 343059383645320324623696471218173811620304422126008471282, 115955105457110736489304869644626689502305608397410769489, 6755770860566157534669165822944691444304466054973427516, -1357740423148417815122608246201073055132583735788255069444, -1357740423148417815122608246201073055132583735788255069428, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 10⟩,
  ⟨343059383645320324623696471218173811620304422126008471282, 425393635720197202533383624310535526409177483436250504389, 115955105457110736489304869644626689502305608397410769489, 6755770860566157534669165822944691444304466054973427516, -1357740423148417815122608246201073055132583735788255069454, -1357740423148417815122608246201073055132583735788255069443, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 13⟩,
  ⟨425393635720197202533383624310535526409177483436250504389, 574281408222266223420067892819222960652389602638938180925, 115955105457110736489304869644626689502305608397410769489, 6755770860566157534669165822944691444304466054973427516, -1357740423148417815122608246201073055132583735788255069458, -1357740423148417815122608246201073055132583735788255069453, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 23⟩,
  ⟨574281408222266223420067892819222960652389602638938180925, 712108946195610117040884187095836471208963107272283344347, 115955105457110736489304869644626689502305608397410769489, 6755770860566157534669165822944691444304466054973427516, -1357740423148417815122608246201073055132583735788255069456, -1357740423148417815122608246201073055132583735788255069450, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 21⟩,
  ⟨712108946195610117040884187095836471208963107272283344347, 961347077364073658005193652579379236132100194817582514868, 205246972622299438594946236850782093758992885384395501444, 11958089394985924967471554693131443454357130049687672127, -2403275908892233296041291080971390223069367200936512774756, -2403275908892233296041291080971390223069367200936512774748, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 21⟩,
  ⟨961347077364073658005193652579379236132100194817582514868, 1192070375931451335926440129198430252803804241573802318436, 205246972622299438594946236850782093758992885384395501444, 11958089394985924967471554693131443454357130049687672127, -2403275908892233296041291080971390223069367200936512774755, -2403275908892233296041291080971390223069367200936512774750, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 20⟩,
  ⟨1192070375931451335926440129198430252803804241573802318436, 1382801636080483549674670549870179093252412920225610689385, 205246972622299438594946236850782093758992885384395501444, 11958089394985924967471554693131443454357130049687672127, -2403275908892233296041291080971390223069367200936512774751, -2403275908892233296041291080971390223069367200936512774745, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 16⟩,
  ⟨1382801636080483549674670549870179093252412920225610689385, 1604049897853360917622617837849407748172798987461708399686, 294538839787488140700587604056937498015680162371380233399, 17160407929405692400273943563318195464409794044401916738, -3448811394636048776959973915741707391006150666084770480105, -3448811394636048776959973915741707391006150666084770480098, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 13⟩,
  ⟨1604049897853360917622617837849407748172798987461708399686, 1989021873338167537852046118933265607734270744452518415610, 294538839787488140700587604056937498015680162371380233399, 17160407929405692400273943563318195464409794044401916738, -3448811394636048776959973915741707391006150666084770480110, -3448811394636048776959973915741707391006150666084770480104, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 23⟩,
  ⟨1989021873338167537852046118933265607734270744452518415610, 2466387122939327746936537187477249353590495723121122835356, 294538839787488140700587604056937498015680162371380233399, 17160407929405692400273943563318195464409794044401916738, -3448811394636048776959973915741707391006150666084770480113, -3448811394636048776959973915741707391006150666084770480109, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 28⟩,
  ⟨2466387122939327746936537187477249353590495723121122835356, 3058320032444766406201306112471789198452214696670192315841, 294538839787488140700587604056937498015680162371380233399, 17160407929405692400273943563318195464409794044401916738, -3448811394636048776959973915741707391006150666084770480114, -3448811394636048776959973915741707391006150666084770480112, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 35⟩,
  ⟨3058320032444766406201306112471789198452214696670192315841, 3547651237635929031193515090467275470204569048137423086375, 294538839787488140700587604056937498015680162371380233399, 17160407929405692400273943563318195464409794044401916738, -3448811394636048776959973915741707391006150666084770480113, -3448811394636048776959973915741707391006150666084770480110, 5202318534419767432802388870186752010052663994714244611, 89291867165188702105641367206155404256687276986984731955, 29⟩,
  ⟨3547651237635929031193515090467275470204569048137423086375, 4115275435657677676184477504942039545437300095839410780195, 1561986066102629405608579387490842894335088088843885898950, 91004358181448229434172106686777729332101634216723828301, -18289592458924059365718552413478854122967536795572110106049, -18289592458924059365718552413478854122967536795572110106033, 73843950252042537033898163123459533867691840172321911563, 1267447226315141264907991783433905396319407926472505665551, 7⟩,
  ⟨4115275435657677676184477504942039545437300095839410780195, 4773719505362906104373993905732765872707268111173716505026, 1561986066102629405608579387490842894335088088843885898950, 91004358181448229434172106686777729332101634216723828301, -18289592458924059365718552413478854122967536795572110106060, -18289592458924059365718552413478854122967536795572110106048, 73843950252042537033898163123459533867691840172321911563, 1267447226315141264907991783433905396319407926472505665551, 8⟩,
  ⟨4773719505362906104373993905732765872707268111173716505026, 5537514626220971081073832930650008412340431008961511145830, 1561986066102629405608579387490842894335088088843885898950, 91004358181448229434172106686777729332101634216723828301, -18289592458924059365718552413478854122967536795572110106069, -18289592458924059365718552413478854122967536795572110106059, 73843950252042537033898163123459533867691840172321911563, 1267447226315141264907991783433905396319407926472505665551, 9⟩,
  ⟨5537514626220971081073832930650008412340431008961511145830, 6866518136514004140531552834006010431302134451112273820829, 1561986066102629405608579387490842894335088088843885898950, 91004358181448229434172106686777729332101634216723828301, -18289592458924059365718552413478854122967536795572110106078, -18289592458924059365718552413478854122967536795572110106068, 73843950252042537033898163123459533867691840172321911563, 1267447226315141264907991783433905396319407926472505665551, 15⟩,
  ⟨6866518136514004140531552834006010431302134451112273820829, 9269799484293905589717596325908114082257881509001569658119, 1561986066102629405608579387490842894335088088843885898950, 91004358181448229434172106686777729332101634216723828301, -18289592458924059365718552413478854122967536795572110106082, -18289592458924059365718552413478854122967536795572110106077, 73843950252042537033898163123459533867691840172321911563, 1267447226315141264907991783433905396319407926472505665551, 27⟩,
  ⟨9269799484293905589717596325908114082257881509001569658119, 11494551360524442931249819444126061461999773071161946376067, 1561986066102629405608579387490842894335088088843885898950, 91004358181448229434172106686777729332101634216723828301, -18289592458924059365718552413478854122967536795572110106081, -18289592458924059365718552413478854122967536795572110106078, 73843950252042537033898163123459533867691840172321911563, 1267447226315141264907991783433905396319407926472505665551, 25⟩,
  ⟨11494551360524442931249819444126061461999773071161946376067, 14253243687050309234749776110716316212879718608240813506323, 4391419358520400076125150558415591184989584104160277463451, 255852666614938995902242376497014992531895108605769568165, -51419965982136129320195683324694854977896459720631559838212, -51419965982136129320195683324694854977896459720631559838202, 164848308433490766468070269810237263199793474389045739864, 2829433292417770670516571170924748290654496015316391564501, 11⟩,
  ⟨14253243687050309234749776110716316212879718608240813506323, 19241878977517917466912197749467026887387620121125098233536, 4391419358520400076125150558415591184989584104160277463451, 255852666614938995902242376497014992531895108605769568165, -51419965982136129320195683324694854977896459720631559838214, -51419965982136129320195683324694854977896459720631559838210, 164848308433490766468070269810237263199793474389045739864, 2829433292417770670516571170924748290654496015316391564501, 20⟩,
  ⟨19241878977517917466912197749467026887387620121125098233536, 25976536619649188580331466961780486297973287163518882615273, 7220852650938170746641721729340339475644080119476669027952, 420700975048429762370312646307252255731688582994815308029, -84550339505348199274672814235910855832825382645691009570376, -84550339505348199274672814235910855832825382645691009570370, 164848308433490766468070269810237263199793474389045739864, 2829433292417770670516571170924748290654496015316391564501, 17⟩,
  ⟨25976536619649188580331466961780486297973287163518882615273, 35068324436526404583447480398403656502263937670750491530618, 10050285943355941417158292900265087766298576134793060592453, 585549283481920528838382916117489518931482057383861047893, -117680713028560269229149945147126856687754305570750459302553, -117680713028560269229149945147126856687754305570750459302548, 164848308433490766468070269810237263199793474389045739864, 2829433292417770670516571170924748290654496015316391564501, 16⟩,
  ⟨35068324436526404583447480398403656502263937670750491530618, 43484722301292741683474875694020534062807282711730609497966, 12879719235773712087674864071189836056953072150109452156954, 750397591915411295306453185927726782131275531772906787757, -150811086551772339183627076058342857542683228495809909034743, -150811086551772339183627076058342857542683228495809909034740, 164848308433490766468070269810237263199793474389045739864, 2829433292417770670516571170924748290654496015316391564501, 12⟩,
  ⟨43484722301292741683474875694020534062807282711730609497966, 65227083451939112525212313541030801094210924067595914246949, 15709152528191482758191435242114584347607568165425843721455, 915245900348902061774523455737964045331069006161952527621, -183941460074984409138104206969558858397612151420869358766950, -183941460074984409138104206969558858397612151420869358766943, 164848308433490766468070269810237263199793474389045739864, 2829433292417770670516571170924748290654496015316391564501, 24⟩,
  ⟨65227083451939112525212313541030801094210924067595914246949, 90000000000000000000000000000000000000000000000000000000001, 18538585820609253428708006413039332638262064180742235285956, 1080094208782392828242593725548201308530862480550998267485, -217071833598196479092581337880774859252541074345928808499175, -217071833598196479092581337880774859252541074345928808499170, 164848308433490766468070269810237263199793474389045739864, 2829433292417770670516571170924748290654496015316391564501, 23⟩ ]
set_option maxHeartbeats 4000000 in
private lemma cert2_13 : cover params2 90000000000000000000000000000000000000000000000000000000000 19752607937612531108110716168296384079538908284489836560 rows2_13 = true := by decide +kernel

private lemma signs2 (u : ℤ) (hu : 1001 ≤ u) :
    0 ≤ D params2 u ∧ 0 ≤ 4*D params2 u*u^2 + B params2 u ∧
    0 ≤ C params2 u ∧ 0 ≤ C params2 u*u + 3*E params2 u ∧ 0 ≤ G params2 u := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℤ, 0 ≤ y ∧ u = 1001 + y := ⟨u-1001, by omega, by omega⟩
  simp only [D, B, C, E, G, params2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> positivity

private lemma exclude2 (x u : ℤ) (hu : 1000 < u) (hx : 2*u ≤ x) (hi : u ≤ 90000000000000000000000000000000000000000000000000000000000)
    (root : F params2 u x 1 = 0) : False := by
  obtain ⟨hd, hdb, hc, he, hg⟩ := signs2 u (by omega)
  by_cases cut0 : u < 60619669
  · exact sound _ _ _ _ cert2_0 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut1 : u < 737821445687
  · exact sound _ _ _ _ cert2_1 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut2 : u < 4932991639657163
  · exact sound _ _ _ _ cert2_2 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut3 : u < 75268294719320410085
  · exact sound _ _ _ _ cert2_3 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut4 : u < 284554094763532154162827
  · exact sound _ _ _ _ cert2_4 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut5 : u < 2431300731065866139233670423
  · exact sound _ _ _ _ cert2_5 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut6 : u < 12105231538595255490632036751736
  · exact sound _ _ _ _ cert2_6 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut7 : u < 145911430348160205024577149127752803
  · exact sound _ _ _ _ cert2_7 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut8 : u < 1201894592287351877712234920818710044556
  · exact sound _ _ _ _ cert2_8 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut9 : u < 2385222913804917199455250066709255061043690
  · exact sound _ _ _ _ cert2_9 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut10 : u < 25137114052376963752870624728819219167086073412
  · exact sound _ _ _ _ cert2_10 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut11 : u < 214777734346849575609902385198544594566279083939773
  · exact sound _ _ _ _ cert2_11 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  by_cases cut12 : u < 19752607937612531108110716168296384079538908284489836560
  · exact sound _ _ _ _ cert2_12 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root
  exact sound _ _ _ _ cert2_13 u x (by omega) (by omega) (by omega) hx hd hdb hc he hg root

private def Fp1 : List (List ℤ) :=
  [[3566160, 234720, 544320, 7200, 2160],
  [-1738419, 19223, -170482, -1558, -347, -1],
  [353305, -20404, 19562, 100, 13],
  [-38274, 2870, -978, -2],
  [2326, -156, 18],
  [-75, 3],
  [1]]

private def Qp1 : List (List ℤ) :=
  [[44633502609619829623008803977784558738812530336, -4090007211816339955002612152017941736906010095, -404226198966183242811901867365245440373595949, 56508141329914632940402374336734822400000000, 990000956882726900538676648869888000000000],
  [48719800035027721007036207265334781775381914417, 393173284963324551032024460218695197067134697, -651588555581176429775808040698705346560000000, 10736671908125165422022214792542945280000000, 183675217675283230443917090739978240000000, 458333776334595787286424374476800000000],
  [-56378246496728962940520685059849352640962153, 117118310311834155507025904356274208768000000, -42271103791550979268073569545184346112000000, 1071833638017454471900015925850537984000000, 28270021474306873946247526937788416000000, 157957990189323757411119568257024000000, 212191563117868420040011284480000000],
  [-14960970031533797335195533644239100313600000, 8487077825986754925196669534708757299200000, -2743987831533822769231926606437685657600000, 87177344844455046307139028486429081600000, 3896552200071559750298669974634496000000, 35477140417198289201381002651238400000, 106889424713347779829415175782400000, 98236834776790935203708928000000],
  [-1080744219829278463532951689784721285120000, 613375622494249099025200703523483156480000, -177717027097085043238798876371104440320000, 6252386675964106122435592247076864000000, 491613087239377261655381844476682240000, 6504032981058348404182587025489920000, 32161455529722035328732664504320000, 65115810307857221247418122240000, 45480016100366173705420800000],
  [-79158544651349188835217338308265750016000, 44370474688077043010383129831187065344000, -11437174032494135326504296475057325568000, 399544640274443920605730850228706816000, 57890390459481639118514243136794112000, 1050453003592455844087718569972224000, 7488868935237810656268576960000000, 24661947763583595299015170560000, 37382303630100183461812224000, 21055563009428784122880000],
  [-5860066634895730791248001500952500870400, 3223365947891933055597432424796418547200, -726938236785413303135284862245784947200, 21912297576942513836997573867408844800, 6470148175990701432368638709160921600, 155104670800706760981271205914752000, 1485585017697760694758747162828800, 7001400886263311440298993510400, 17093119205215792077122476800, 20656666103861362162982400, 9747945837698511168000],
  [-437146780068039100391421096961656223920, 235942319327549954048513295674828105520, -45176993025565312436101104558372577920, 878538022454758414740659056631858400, 695682273188364705796620077395725600, 21407611480726861485080522699292000, 263430828430405008295898561546880, 1654268367861418698677386572480, 5737360510921028930526036240, 11074059478799989237240560, 11114217665162230170240, 4512937887823384800],
  [-32765366983466764436882683867472443533, 17460987828345146109840283265756599820, -2695436814422637966123127766794398907, 770292599910201005812560496067138, 72734847234752060382804025944561504, 2803814422348950387680624235021472, 42954010743255433678815759003170, 343315967221847638765611968444, 1576487126831573513425188171, 4294544176949942817204580, 6836873331627879229049, 5863501845344537074, 2089323096214530]]

private def Rp1 : List (List ℤ) :=
  [[-8774055354715829305096451376214505469012327, 4098586580817496381061151705624841144012959, -1560907446131205934584336228286825052430079, 643326935184676913254942114957089544274989, -51267700051533615044614715974791421422363, 2046554689106136671099487211627380056633, 3808897092906403540319539002510883185957, 236437476946032248827430149946138634561, 22233434359051956877821031318129723939, 843529481463199667789554497810195843, 14840385976598276941866414430799747, 143031190637582068845938877721095, 822353784806839613929653551607, 2933202405052217768539302371, 6531494627444061213256215, 8816095444804631829067, 6588496959730978984, 2089323096214530],
  [3619180485515155802326088366567228406582885, -2012365240661012146026229139386434646131152, 601755346520553756007398516052206134716821, -164770691913664166840292410732626489745938, 10225216762023740706449675965052168836175, 265322607693646134915716898125368352700, -813408888340216597325077399893423990299, -42338400452061343648163203798650577678, -1789589659574671267840316393104630071, -45425109716240570166467277689370440, -614903988577656951441902604583097, -4682725604992457044153988703246, -21024581673218086614601048675, -56600778737477603488861028, -89497548958329385551297, -76434456299100434962, -27161200250788890],
  [-597604698452778615055185145073999742208122, 360303890246641571897144994078947298386550, -88318674548693358680359012335806503405192, 14863341486755181903603035474886988932116, -125857757011516498779413815704107572410, -71982747141370775752075634856156872402, 54576477957496883908917529236665341448, 2425416326447110399133206691581952780, 42174879246036023838915110107939378, 388353576951929412157405436364562, 2114740650696473916751306994552, 7136002058334373134410733788, 15059450289025577518902402, 19321022228735759088970, 13770361678786884488, 4178646192429060],
  [49286301733336492342080541904569187734158, -29941906596273194304426869517774894333908, 6214113539156665470483529817979662699836, -557068591363674975654997877062298920280, -77472818117067441445123215181741481250, 4174517926127992932877577752107413468, -1017694336655510934677028464924819660, -45239610624679148866051981949707760, -727831407733470209281795012141782, -5960146711701074545640451979516, -27755120318790849108216362252, -76281885633311192879835640, -122167412260613343490518, -105217098813192200652, -37607815731861540],
  [-2020255743691968232374780193098777041055, 1171927868748736297500156000859334211579, -209363731541167973352654327748477139565, 7265544365806420559064666280956373671, 4757120391618309219896244186958185786, -29326071508811763557445782906366112, -5453323289733098645426589341373546, -104767603055989146827703765948690, -917448727664095931720472828747, -4418444626702274818222461573, -12381981248642899739605305, -20075370294370620791397, -17433806303817521472, -6267969288643590],
  [32765366983466764436882683867472443533, -17460987828345146109840283265756599820, 2695436814422637966123127766794398907, -770292599910201005812560496067138, -72734847234752060382804025944561504, -2803814422348950387680624235021472, -42954010743255433678815759003170, -343315967221847638765611968444, -1576487126831573513425188171, -4294544176949942817204580, -6836873331627879229049, -5863501845344537074, -2089323096214530]]

private def Gp1 : List (List ℤ) :=
  [[159170211666321851608389076393416181992003693183029760, -4109244385960992484819488882374711477310659839919280, 21893366346005490312971847093542796048581154893507280, -1798274406882861554367422732989637378827735637640480, -136273998164217210410297962924312694430235954117920, 19246040303218833009162922888605717317721127362000, 72607348658835459198401535228418006233032750160, 129185592162171240835147600439210409984000000000, 2138402066866690105163541561558958080000000000],
  [96150873119801762953050898899090030557928227743149936, 20805766373949788028758687171936712871257178457000493, 17302661649196152510399911016775780070233116178807774, 971870812503052086090746388202905503599547397898115, -184269023792063649094927637252664803095924694762044, -5563458056892829526351709406722055532479753593309, -1342502096798054593326809612583643182229456195602, 4016632796609360851152953274314793472373595949],
  [-69127240265127896778853718154857884841375584840068723, -1698251646532836543370816956696885425298189214127931, -6505742423170319696430923449783427183136935210829756, -164213296189035850277366787606158321054943112278634, 62978277996551017408341351784448709792133079519425, 533211251249549801541645072690166149600544619589, 129275473725673958956812000433792015448956117966],
  [15549302074503822111721104368973697415776397496074228, -748459440308346461072843961584862552659924092667652, 744317156773356148075052619622217782157685858946280, 11863593710569948251951248730389817852972331857396, -6115522210338028291378741055898147158590246917476, -15333748185137914517958266252688579736387094888],
  [-1758648488094939523627745366051924818709379921100387, 137722186228845119768256255092675949132187931340238, -33100731032428932709732975004104193777615443212928, -436674877253388547083422742880641786081082591466, 181891540793474796196708882627325342543422895535],
  [108443271925475286914754680167060099695491097322664, -8533144672417173226028480570125568064735741334807, 323448859281323936637339559846636945209716738298, 7944779192012272590128023152400378242261081005],
  [-3432990688165155435868380779419437030521225178817, 196244794351828144572985020667343292848878566749, 8809666697778853737367217115350592242013049388],
  [40174562698797022485882867914285493202425826292, -749001060683071934264462052648163337050362962],
  [154304473226647445497852263993521379686769047]]

private def Hp1 : List (List ℤ) :=
  [[1591702116663218516083890763934161819920036931830297600000000000000000, -410924438596099248481948888237471147731065983991928000000000000000, 21893366346005490312971847093542796048581154893507280000000000000, -17982744068828615543674227329896373788277356376404800000000000, -13627399816421721041029796292431269443023595411792000000000, 19246040303218833009162922888605717317721127362000000000, 726073486588354591984015352284180062330327501600000, 12918559216217124083514760043921040998400000000000, 2138402066866690105163541561558958080000000000],
  [429361583216069102746385178723375169267551828161952600000000000000000, 58784395473549198713472952689469513052950909019883904500000000000000, -52560299058203018876774462159871632097224413343524874000000000000, -60871222924033994131626880912764920678866750254101410000000000, 106191208584135578824837161978455539322651830192745600000000, 78132933898685653364089880526023551826891094123000000, 103681718327027683883793203672307804828201438043980000, 22555508692399845574609585905182285056037359594900],
  [38718797039185075974047324679265833011785860047064922855500000000000000, -45828465609317175598792125425978816917483548749721437600000000000000, -105869502420234566524803391031987846194414389375250861050000000000, 225667420108876305537968323599698079633274313133055368000000000, -11460912286038439047963283037614782558150334389172175000000, 351180480491147680739331687890731450277548758221313600000, 105346136700622232462271144191159807312332225907428500],
  [-10101411642013151579354600038149815912845814350900353929550000000000000, -86410248457461453174928266860307601717586546950998524187750000000000, 226925749901495035072876027709501692109536272511572993140000000000, -29022234768180712050049794300774855854849426498751981250000000, 647084201129449289524546475628530572295041707255674567500000, 284242825376430024603710513836722075325565135738450822500],
  [-28244100175001094336464907317714583578544517606634728132488750000000000, 104244607439829218761645805524406806614325137527630012336950000000000, -26396490368185430603804315113883999006531376573600896436250000000, 694286066095623304929058532788778281521101748822269190300000000, 483954386082739628923768596705394933846672178985373216062500],
  [15972318276578015384545581475443117892716858415093001548093500000000000, -7147775607275850444963529223228267741617735493538591160745625000000, 427116802911559395347986491394951244839602960370611312656062500000, 531665703252361216284517593429326049498341155752903513263437500],
  [1075075400041757350277554134255208333457523916251783369408553125000000, 135306306031927452248213452959454633716576222295310440041953500000000, 367508225342808009325488789773215605082874954415890698649553437500],
  [15798835132171271647391715814408237299716527076655885301617396562500000, 145942055645798372669775996471850714167284760111610931658772879687500],
  [25460101814910607765378260848372278553115984757433314612311298054687500]]

set_option maxHeartbeats 4000000 in
private lemma rungeCert1 : checkRunge Fp1 Qp1 Rp1 Gp1 Hp1 100 1295 3000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private lemma strip1 (x y : ℤ) (hy : 1000000 < y) (hx : 2*y ≤ x) (root : F params1 y x 1 = 0) :
    1295*(y+19) < 100*x ∧ 100*x < 1296*(y+19) := by
  obtain ⟨hd, hdb, hc, he, hg⟩ := signs1 y (by omega)
  have hlo : 0 < F params1 y (1295*(y+19)) 100 := by
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℤ, 0 ≤ k ∧ y = 1000000 + k := ⟨y-1000000, by omega, by omega⟩
    simp only [F, D, A, B, C, E, G, params1]; ring_nf; positivity
  have hhi : F params1 y (1296*(y+19)) 100 < 0 := by
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℤ, 0 ≤ k ∧ y = 1000000 + k := ⟨y-1000000, by omega, by omega⟩
    have : 0 < -F params1 (1000000 + k) (1296*((1000000 + k)+19)) 100 := by
      simp only [F, D, A, B, C, E, G, params1]; ring_nf; positivity
    linarith
  exact ⟨(locate params1 y x 100 _ (by omega) hx (by decide) (by omega) hd hdb hc he hg root).1 hlo,
         (locate params1 y x 100 _ (by omega) hx (by decide) (by omega) hd hdb hc he hg root).2 hhi⟩

private lemma cutoff1 (x y : ℤ) (_hy : 1000 < y) (hx : 3*y+2 < x)
    (eq : -x^5*y - 19*x^5 + 13*x^4*y^2 + 147*x^4*y + 260*x^4 - 2*x^3*y^3 - 14*x^3*y^2 + 76*x^3*y - 20*x^3 + 18*x^2*y^4 + 390*x^2*y^3 + 2804*x^2*y^2 + 7548*x^2*y + 4720*x^2 + 3*x*y^5 + 129*x*y^4 + 1844*x*y^3 + 11060*x*y^2 + 26880*x*y + 17664*x + y^6 + 39*y^5 + 616*y^4 + 4932*y^3 + 20368*y^2 + 38784*y + 23040 = 0) : y ≤ 3000000000000000000000000000000000000000000000000000000 := by
  by_contra! hlarge
  have root : F params1 y x 1 = 0 := by
    simp only [F, D, A, B, C, E, G, params1]; linear_combination eq
  have hs := strip1 x y (by omega) (by omega) root
  have hf : eval2 Fp1 x (y+19) = 0 := by
    simp only [Fp1, eval2, eval1, List.foldr_cons, List.foldr_nil]
    linear_combination eq
  exact runge_cutoff Fp1 Qp1 Rp1 Gp1 Hp1 100 1295 3000000000000000000000000000000000000000000000000000000 x (y+19) rungeCert1 (by omega) (by omega) (by omega) hf

private lemma noRoot1 (x y : ℤ) (hy : 1000 < y) (hx : 3*y+2 < x)
    (eq : -x^5*y - 19*x^5 + 13*x^4*y^2 + 147*x^4*y + 260*x^4 - 2*x^3*y^3 - 14*x^3*y^2 + 76*x^3*y - 20*x^3 + 18*x^2*y^4 + 390*x^2*y^3 + 2804*x^2*y^2 + 7548*x^2*y + 4720*x^2 + 3*x*y^5 + 129*x*y^4 + 1844*x*y^3 + 11060*x*y^2 + 26880*x*y + 17664*x + y^6 + 39*y^5 + 616*y^4 + 4932*y^3 + 20368*y^2 + 38784*y + 23040 = 0) : False := by
  have high := cutoff1 x y hy hx eq
  refine exclude1 x y hy (by omega) high ?_
  simp only [F, D, A, B, C, E, G, params1]
  linear_combination eq

private def Fp2 : List (List ℤ) :=
  [[23521680, 3289440, 1068480, 16800, 5040],
  [-8465607, -881265, -256546, -1358, -599, -1],
  [1261313, 92112, 23150, -16, 17],
  [-99602, -4654, -930, 2],
  [4398, 112, 14],
  [-103, -1],
  [1]]

private def Qp2 : List (List ℤ) :=
  [[-44437177335928160981090125372374703724725296366810, 15513721108256042726643854501323765480937120539258, 110169247140113756125032844584803584758518550809, -110467297595389513980885724556081233920000000000, 1595494877010051684796881441129706291200000000],
  [6286521308044023735466469221060418029567600987686, -638231474302836250967962241643572247953734159031, -24817617741326562907748635416056561664000000000, -5000193360226363001196926169806033387520000000, 166649963785105411295593251430591365120000000, 316566443851200731110492349430497280000000],
  [-301409162317625658739545818903720148536916184768, -4628251416867850635546530772698533724160000000, -1234136028510307517440794309897776529408000000, -219717847569740949240361788501936046080000000, 13269533143245927302617049045546827776000000, 70479770272315604522568094095507456000000, 62810802351428716490177053458432000000],
  [-181647347498152310652411923578939244544000000, -243435566502134200975439480692375830528000000, -62953705602746530169453584134890029056000000, -9176384158467254236118858225617413734400000, 957063551630620372475078701329717657600000, 9884448465328399345840738240236748800000, 21407553876914677905797002434969600000, 12462460784013634224241478860800000],
  [-9547966027051541313786125503514270760960000, -13139242834437866585120382786874126786560000, -3317795336019628909506945736758922813440000, -347839051971456964380790436794076160000000, 66094589240251789017417477591081738240000, 1118052680143971855398346721889280000000, 4277374634229333812221096041062400000, 5720441736228597756356516536320000, 2472710473018578219095531520000],
  [-522202838825526836008484146049334558720000, -730531077929124431383499307188346173952000, -181783719247848691229692235653412708352000, -10442036680703845596880421417288773632000, 4482837393138175455536537271398141952000, 111586502084423268362696719314951168000, 654453203256348505923332849762304000, 1482324064279041059710862376960000, 1427252567722883104933416960000, 490617157344955995852288000],
  [-29930866597701967604507009673091568640000, -41948178001387623759835863318346382534400, -10393293432922368643033720027248302380800, -80078755883431832036560135813743590400, 302651851491934731387914439984688051200, 10269413537877503363246624440180416000, 84919349465798177948543058168000000, 285560142203737288536132097152000, 454373584401697639063481779200, 341170010803180269800812800, 97344674076380157907200],
  [-1803341424212329047939851424827177295360, -2489616229796607648410737036698669613200, -620135100880259222417161851190967254560, 24416483965324541089049470698615024240, 20489236130314706545401888410952604800, 893701534762810966921258849968307680, 9844873524228890628956006099238720, 45549857681758153320199466314080, 105498840632666127051422505600, 128804557453704338230488240, 79197418319049745475040, 19314419459599237680],
  [-113962347171937650938408080798522344480, -152534736929866673881652577383463717255, -38478884422837564124098095253832444901, 3061227979398969508794636382027758663, 1396041638014939555086129244291543997, 74712988503731131721754683245215738, 1051622648246524306159217234017966, 6364137305352974153999703681838, 19958707536371706963331822554, 34993387371364737642792509, 34585068381936548359047, 17996502812926790619, 3832226083253817]]

private def Rp2 : List (List ℤ) :=
  [[-176501705155460990149939103878818547409491680, -250948154887805224036457045317018011356756865, -97710551932422422374535331269720335766033082, -12106940778761627305480413643191425728651554, 315620960785030670614305506149451567150358, 659432503223445071085852251932745486721786, 116998151172498120222429090975059634010334, 9829980459408042631062694501745634486406, 700543832477440386070131515477340917774, 33205005730869744056650338560370318248, 549173604556025528928452716597890514, 4123606244809740660855419306434682, 16581966266138552140725957446402, 38782281266520707582478495910, 54389218644524947039985546, 45041832599087567582754, 20292006236795827002, 3832226083253817],
  [51522802388797327214705317003279631002175520, 71740522533394463534883585573274470235000935, 24882421159348203101479845065306139375520053, 1640676862996709236620490574008851455365323, -361273806210417682816824453574331545565527, -146482275966664168911803742625387125215109, -21263676411456631877871443826167588517759, -1177422512455590770658020879026735069665, -41124150793771875424745861665512956139, -1383380508013866672683179936233037115, -18239847663937218629291950274495953, -108779926404155920828868480267823, -339725669232922292489055147733, -594891628679758463232056935, -587785563320661017792805, -305879232202423379451, -65147843415314889],
  [-5980458540071286583183592947583593821103680, -8191901336081019771832127997877106137039710, -2547691205821938756785127594633288452537052, -27078986122189787293735362077745880647318, 60261010468038483542542269158856394353136, 11544331025769134611136483013356704622306, 1332774256754309834456694858000455188148, 58517202765838306875576392388982918586, 717126844137121319412475213778876224, 3262184297067656881566101254626902, 4508220371901373503022138014924, -9022934936797803332613822642, -38849450797500951332720368, -52685955840094107505626, -32429035368427531428, -7664452166507634],
  [345393102766013864493821052267793578240960, 467325920808935355562199837495464166148690, 131939258900650862691321537042362347377798, -5043317777589126941645194289780232896832, -4111788321866858266638892820585619973008, -425530497935661587830003556103992484830, -30714669893322665898775386918734897242, -1177502102801542703591288173403319088, -15467316984713315091934308941598192, -91368773896634936958422655144842, -283356405478674014960464855310, -493778912673731083973494672, -486204105373014028625472, -252380248702299496170, -53651165165553438],
  [-9934780334497248998716180897420624186080, -13335424021151597412337886514596615608545, -3495724731601876556246594537337238287498, 252411113489931754192699981396411673148, 126364280564623037137264060133104185554, 8197777919136435155505602768580457331, 173185247748894244627198052249827516, 1661578933016122490700987246933200, 8314385340966593844171458899300, 23434221878168570602308962741, 38476451996385152378299310, 36419393752208408555124, 18391222099501933770, 3832226083253817],
  [113962347171937650938408080798522344480, 152534736929866673881652577383463717255, 38478884422837564124098095253832444901, -3061227979398969508794636382027758663, -1396041638014939555086129244291543997, -74712988503731131721754683245215738, -1051622648246524306159217234017966, -6364137305352974153999703681838, -19958707536371706963331822554, -34993387371364737642792509, -34585068381936548359047, -17996502812926790619, -3832226083253817]]

private def Gp2 : List (List ℤ) :=
  [[-1045237065398954705585687980168878621107796509045267440800, 218735354901748465224807117541792942617388670565014627040, 6142585299519906676827246152773006471362067750840725840, 13593574854314877598816119462033273384072985236597136800, -171466049433615957748634010000122376680301551460787680, -32743815728925477039072946810275497508450472828548480, 404156772171329520163057246383513915348309496077360, -529950865946994282159076443551670353264640000000000, 8041294180130660491376282463293719707648000000000],
  [524057222036267743316690372730885312032680190799975336150, -86505278778100586263250187422599984033877156195151941196, 829677198096038114181806336798581090011099887571715467, -3857126002751137372593266919092220964302203755325366353, 43047588191825601566149029778606484607840252201777752, 9115399953381856896738936908764413414869247339836406, -370788900967983394068498367563721942190880132473849, 41830049739493587271381748761184738784521481449191],
  [-116358058113241449259333619504490933116615938315805507172, 14237054865714530632372112634343490480889148144589117141, -667300479635621577859665369398703008565172077172317368, 430830298015528239865361360523294384592797977415197206, -3478657255959275205175572305484313271995223890526084, -838946671775176467563116684089380365235827207373675, 24338188655031359675774393840321221244912549522784],
  [14902641651225576060653640996800101638363640171573475514, -1265853859848288363913863137932530331489781237522604927, 102970157742011502629505540018513898751603273015507306, -23636816403268730180135619280605533593226319040164328, 80738528214353634396229211857919515546421874837336, 25190089223452001474933995740748679091855000582859],
  [-1200442925142571663606682818108071843704963670159811736, 65843413028355784822464529704711569487345485731138966, -7102271167289946962773736597807573475117490416477368, 632788238789883108681510221837939873118515728470710, 712618839189845586249463210961266508102078652208],
  [62085537442687854945442904540658507840356139486006794, -2015621859169045687112947377686840910178769527903998, 234139295129164090291505142087001509145542217377787, -6494551353015794503711117825551425304668778906779],
  [-2007780162763800329809935258578166658299399003348132, 34051482430969238311643320028824654203944318709749, -3002871151989973455905057420653043587950218932912],
  [37036080609315943916165879365113785382910835653990, -250483060360864014363991340328636281646127823863],
  [-297845390178561147516187275501515555311848787648]]

private def Hp2 : List (List ℤ) :=
  [[-10452370653989547055856879801688786211077965090452674408000000000000000000, 21873535490174846522480711754179294261738867056501462704000000000000000, 6142585299519906676827246152773006471362067750840725840000000000000, 135935748543148775988161194620332733840729852365971368000000000000, -17146604943361595774863401000012237668030155146078768000000000, -32743815728925477039072946810275497508450472828548480000000, 4041567721713295201630572463835139153483094960773600000, -52995086594699428215907644355167035326464000000000000, 8041294180130660491376282463293719707648000000000],
  [42775559121502714065743805097480522073470697776956263361564000000000000000, 12430824870142261088546090054056959806326900901370176963280000000000000, 700626910698225936901235636242271494902088379867592317931000000000000, -156265556358745367124595053655006208996381022475938327082000000000, -276637180134998032838630980654303120161721031648768183200000000, 50727381216141944292727310996411006139131193055961391600000, -640284869185209365670167607669903647763394369324738490000, 114573891478783065952751780532214658025043892144919100],
  [2079914238288615219992342990476883552555661588673520208157440000000000000, 1205123210316659962189693542729118599450531622074320393025068000000000000, -502177265857860472527118023974818452586388648592312501203288000000000, -930336566975723419846025564980317619031687826288770308196000000000, 256377665491661179582292646282654118559462366908919943304000000, -3316113665859064776064232256930933764635176549710881168040000, 713497301981661256224176816120852002424846343475996069200],
  [691922593107425058840505992909890056079164017892813787026474080000000000000, -689723253292355043287867310035234025434157406839341743842841152000000000, -1556216415173788766039897134586696605772522990916129159829753600000000, 674236287470979811255674846621632221336770012494013490782272000000, -9543468073565096739036934065786111990564400637980309543041600000, 2536641078621554995995133447661785115346607024444219543561600],
  [-345774111246803356549776808092713002624580033424841814975307004928000000000, -1294180275213834417288964999342622645357968642137999678789405209600000000, 978900314172831163137374907990827775973622996924469755892354304000000, -16482575735291528538059797173072355338895911992129879536861580800000, 5631579775702150941206295243715904740817707147250124900981376000],
  [-427797778591943522119640487721270216304657265903145564350292834017280000000, 746871814965897585467195274091336228053225508374486457993685676441600000, -17083758288182122162485278231813161867564669714238856882620961689600000, 7995212448940352772712644166154093854936494239559431162787644416000],
  [234593785135299620037663384743379590089160996218245305371053729880473600000, -9839085672868727411486534007332406892040560600337542346712747051581440000, 7088923706328473910542804954294916762455097887944228421144888449433600],
  [-2429024234705945679637157707145314974739070934476672546120509362761891840000, 3589079687642637795408907041659610000868211011516315498365617316311859200],
  [794461518350122706785723356368363175423673505500125773524535884704225689600]]

set_option maxHeartbeats 4000000 in
private lemma rungeCert2 : checkRunge Fp2 Qp2 Rp2 Gp2 Hp2 100 1716 90000000000000000000000000000000000000000000000000000000000 = true := by decide +kernel

private lemma strip2 (x y : ℤ) (hy : 1000000 < y) (hx : 2*y ≤ x) (root : F params2 y x 1 = 0) :
    1716*(y+23) < 100*x ∧ 100*x < 1717*(y+23) := by
  obtain ⟨hd, hdb, hc, he, hg⟩ := signs2 y (by omega)
  have hlo : 0 < F params2 y (1716*(y+23)) 100 := by
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℤ, 0 ≤ k ∧ y = 1000000 + k := ⟨y-1000000, by omega, by omega⟩
    simp only [F, D, A, B, C, E, G, params2]; ring_nf; positivity
  have hhi : F params2 y (1717*(y+23)) 100 < 0 := by
    obtain ⟨k, hk, rfl⟩ : ∃ k : ℤ, 0 ≤ k ∧ y = 1000000 + k := ⟨y-1000000, by omega, by omega⟩
    have : 0 < -F params2 (1000000 + k) (1717*((1000000 + k)+23)) 100 := by
      simp only [F, D, A, B, C, E, G, params2]; ring_nf; positivity
    linarith
  exact ⟨(locate params2 y x 100 _ (by omega) hx (by decide) (by omega) hd hdb hc he hg root).1 hlo,
         (locate params2 y x 100 _ (by omega) hx (by decide) (by omega) hd hdb hc he hg root).2 hhi⟩

private lemma cutoff2 (x y : ℤ) (_hy : 1000 < y) (hx : 3*y+2 < x)
    (eq : -x^5*y - 23*x^5 + 17*x^4*y^2 + 183*x^4*y + 256*x^4 + 2*x^3*y^3 + 122*x^3*y^2 + 1080*x^3*y + 1436*x^3 + 14*x^2*y^4 + 358*x^2*y^3 + 3416*x^2*y^2 + 13796*x^2*y + 16736*x^2 - x*y^5 - 3*x*y^4 + 360*x*y^3 + 4804*x*y^2 + 21600*x*y + 28224*x + y^6 + 35*y^5 + 488*y^4 + 3484*y^3 + 13632*y^2 + 28224*y + 23040 = 0) : y ≤ 90000000000000000000000000000000000000000000000000000000000 := by
  by_contra! hlarge
  have root : F params2 y x 1 = 0 := by
    simp only [F, D, A, B, C, E, G, params2]; linear_combination eq
  have hs := strip2 x y (by omega) (by omega) root
  have hf : eval2 Fp2 x (y+23) = 0 := by
    simp only [Fp2, eval2, eval1, List.foldr_cons, List.foldr_nil]
    linear_combination eq
  exact runge_cutoff Fp2 Qp2 Rp2 Gp2 Hp2 100 1716 90000000000000000000000000000000000000000000000000000000000 x (y+23) rungeCert2 (by omega) (by omega) (by omega) hf

private lemma noRoot2 (x y : ℤ) (hy : 1000 < y) (hx : 3*y+2 < x)
    (eq : -x^5*y - 23*x^5 + 17*x^4*y^2 + 183*x^4*y + 256*x^4 + 2*x^3*y^3 + 122*x^3*y^2 + 1080*x^3*y + 1436*x^3 + 14*x^2*y^4 + 358*x^2*y^3 + 3416*x^2*y^2 + 13796*x^2*y + 16736*x^2 - x*y^5 - 3*x*y^4 + 360*x*y^3 + 4804*x*y^2 + 21600*x*y + 28224*x + y^6 + 35*y^5 + 488*y^4 + 3484*y^3 + 13632*y^2 + 28224*y + 23040 = 0) : False := by
  have high := cutoff2 x y hy hx eq
  refine exclude2 x y hy (by omega) high ?_
  simp only [F, D, A, B, C, E, G, params2]
  linear_combination eq


end OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H4

open OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H4 in
theorem OMA.solution : OMA.R_oeis_a394957_R1_H2_R2_H1_R1.H4 := by
  intro n t d a b ht hn _ _ hd hd' ha hab hs x y eq
  have hy : 1000 < y := by unfold y; omega
  have hx : 3*y+2 < x := by unfold y x; omega
  exfalso
  have choices : (d = 5 ∧ a = 1 ∧ b = 1) ∨
      (d = 5 ∧ a = 1 ∧ b = 2) ∨
      (d = 5 ∧ a = 1 ∧ b = 3) ∨
      (d = 5 ∧ a = 2 ∧ b = 2) ∨
      (d = 6 ∧ a = 1 ∧ b = 1) ∨
      (d = 6 ∧ a = 1 ∧ b = 2) ∨
      (d = 6 ∧ a = 1 ∧ b = 3) ∨
      (d = 6 ∧ a = 1 ∧ b = 4) ∨
      (d = 6 ∧ a = 2 ∧ b = 2) ∨
      (d = 6 ∧ a = 2 ∧ b = 3) := by omega
  rcases choices with ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact noRoot1 x y hy hx eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact noRoot2 x y hy hx eq
