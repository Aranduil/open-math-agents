import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Zify
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2`:
exact trace count for `j = 0` short Weierstrass curves `y^2 = x^3 + B` (`B != 0`) over finite
fields `K` of cardinality `q = p ^ (m + 1)` (`p >= 5`) at ordinary traces `p ∤ t`.

We treat `q % 3 = 2` via bijectivity of `x ↦ x^3` (forcing trace `0`). For `q % 3 = 1` (hence
`6 ∣ q - 1`), we work in the Eisenstein integer ring `EisInt` (`ℤ[ω]`, `ω^2 + ω + 1 = 0`), build a
sextic character `sChar : K → EisInt`, express the trace via the cubic-quadratic Jacobi sum
`J = ∑ cChar(v) * eta(1 - v)` with `J.norm = q`, handle `p % 3 = 2` by inertness of `p` in `ℤ[ω]`,
and handle `p % 3 = 1` by proving `p ∤ wTrace 0 1` via the `(q - 1)`-th coefficient of
`(X^3 + 1)^((q - 1) / 2)` in `K[X]` together with Euclidean division and prime-power uniqueness
in `EisInt`.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2

open Polynomial Classical

section EisRing

private structure EisInt where
  a : ℤ
  b : ℤ
deriving DecidableEq

private def EisInt.ext_iff (x y : EisInt) : x = y ↔ x.a = y.a ∧ x.b = y.b := by
  cases x; cases y; simp

private lemma EisInt.ext {x y : EisInt} (ha : x.a = y.a) (hb : x.b = y.b) : x = y :=
  (EisInt.ext_iff x y).mpr ⟨ha, hb⟩

private instance : Zero EisInt := ⟨⟨0, 0⟩⟩
private instance : One EisInt := ⟨⟨1, 0⟩⟩
private instance : Add EisInt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg EisInt := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Sub EisInt := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul EisInt :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩
private instance : NatCast EisInt := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
private instance : IntCast EisInt := ⟨fun n => ⟨n, 0⟩⟩

private lemma EisInt.zero_a : (0 : EisInt).a = 0 := rfl
private lemma EisInt.zero_b : (0 : EisInt).b = 0 := rfl
private lemma EisInt.one_a : (1 : EisInt).a = 1 := rfl
private lemma EisInt.one_b : (1 : EisInt).b = 0 := rfl
private lemma EisInt.add_a (x y : EisInt) : (x + y).a = x.a + y.a := rfl
private lemma EisInt.add_b (x y : EisInt) : (x + y).b = x.b + y.b := rfl
private lemma EisInt.neg_a (x : EisInt) : (-x).a = -x.a := rfl
private lemma EisInt.neg_b (x : EisInt) : (-x).b = -x.b := rfl
private lemma EisInt.sub_a (x y : EisInt) : (x - y).a = x.a - y.a := rfl
private lemma EisInt.sub_b (x y : EisInt) : (x - y).b = x.b - y.b := rfl
private lemma EisInt.mul_a (x y : EisInt) : (x * y).a = x.a * y.a - x.b * y.b := rfl
private lemma EisInt.mul_b (x y : EisInt) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl
private lemma EisInt.intCast_a (n : ℤ) : ((n : EisInt)).a = n := rfl
private lemma EisInt.intCast_b (n : ℤ) : ((n : EisInt)).b = 0 := rfl
private lemma EisInt.natCast_a (n : ℕ) : ((n : EisInt)).a = (n : ℤ) := rfl
private lemma EisInt.natCast_b (n : ℕ) : ((n : EisInt)).b = 0 := rfl

private instance : CommRing EisInt where
  add_assoc x y z := EisInt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := EisInt.ext (zero_add _) (zero_add _)
  add_zero x := EisInt.ext (add_zero _) (add_zero _)
  add_comm x y := EisInt.ext (add_comm _ _) (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := EisInt.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := EisInt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc x y z := EisInt.ext (by simp only [EisInt.mul_a, EisInt.mul_b]; ring) (by simp only [EisInt.mul_a, EisInt.mul_b]; ring)
  one_mul x := EisInt.ext (by simp only [EisInt.mul_a, EisInt.one_a, EisInt.one_b]; ring) (by simp only [EisInt.mul_b, EisInt.one_a, EisInt.one_b]; ring)
  mul_one x := EisInt.ext (by simp only [EisInt.mul_a, EisInt.one_a, EisInt.one_b]; ring) (by simp only [EisInt.mul_b, EisInt.one_a, EisInt.one_b]; ring)
  left_distrib x y z := EisInt.ext (by simp only [EisInt.mul_a, EisInt.add_a, EisInt.add_b]; ring) (by simp only [EisInt.mul_b, EisInt.add_a, EisInt.add_b]; ring)
  right_distrib x y z := EisInt.ext (by simp only [EisInt.mul_a, EisInt.add_a, EisInt.add_b]; ring) (by simp only [EisInt.mul_b, EisInt.add_a, EisInt.add_b]; ring)
  zero_mul x := EisInt.ext (by simp only [EisInt.mul_a, EisInt.zero_a, EisInt.zero_b]; ring) (by simp only [EisInt.mul_b, EisInt.zero_a, EisInt.zero_b]; ring)
  mul_zero x := EisInt.ext (by simp only [EisInt.mul_a, EisInt.zero_a, EisInt.zero_b]; ring) (by simp only [EisInt.mul_b, EisInt.zero_a, EisInt.zero_b]; ring)
  mul_comm x y := EisInt.ext (by simp only [EisInt.mul_a]; ring) (by simp only [EisInt.mul_b]; ring)
  natCast_zero := rfl
  natCast_succ n := EisInt.ext (by show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; omega) (by show (0 : ℤ) = 0 + 0; rfl)
  intCast_ofNat n := rfl
  intCast_negSucc n := EisInt.ext (by show Int.negSucc n = -((n + 1 : ℕ) : ℤ); omega) (by show (0 : ℤ) = -0; rfl)

private def EisInt.conj (x : EisInt) : EisInt := ⟨x.a - x.b, -x.b⟩
private def EisInt.norm (x : EisInt) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2
private def EisInt.trace (x : EisInt) : ℤ := 2 * x.a - x.b

private lemma EisInt.conj_conj (x : EisInt) : x.conj.conj = x :=
  EisInt.ext (by simp [EisInt.conj]) (by simp [EisInt.conj])

private lemma EisInt.conj_zero : (0 : EisInt).conj = 0 := EisInt.ext (by decide) (by decide)
private lemma EisInt.conj_one : (1 : EisInt).conj = 1 := EisInt.ext (by decide) (by decide)
private lemma EisInt.conj_add (x y : EisInt) : (x + y).conj = x.conj + y.conj :=
  EisInt.ext (by show (x.a + y.a) - (x.b + y.b) = (x.a - x.b) + (y.a - y.b); ring)
    (by show -(x.b + y.b) = -x.b + -y.b; ring)
private lemma EisInt.conj_neg (x : EisInt) : (-x).conj = -x.conj :=
  EisInt.ext (by show -x.a - -x.b = -(x.a - x.b); ring) (by show - -x.b = - -x.b; rfl)
private lemma EisInt.conj_mul (x y : EisInt) : (x * y).conj = x.conj * y.conj :=
  EisInt.ext
    (by show (x.a * y.a - x.b * y.b) - (x.a * y.b + x.b * y.a - x.b * y.b) =
      (x.a - x.b) * (y.a - y.b) - (-x.b) * (-y.b); ring)
    (by show -(x.a * y.b + x.b * y.a - x.b * y.b) =
      (x.a - x.b) * (-y.b) + (-x.b) * (y.a - y.b) - (-x.b) * (-y.b); ring)
private lemma EisInt.conj_intCast (n : ℤ) : ((n : EisInt)).conj = (n : EisInt) :=
  EisInt.ext (by simp [EisInt.conj, EisInt.intCast_a, EisInt.intCast_b]) (by simp [EisInt.conj, EisInt.intCast_b])
private lemma EisInt.conj_pow (x : EisInt) (n : ℕ) : (x ^ n).conj = x.conj ^ n := by
  induction n with
  | zero => simp [EisInt.conj_one]
  | succ k ih => rw [pow_succ, pow_succ, EisInt.conj_mul, ih]
private lemma EisInt.conj_sum {ι : Type*} (s : Finset ι) (f : ι → EisInt) :
    (∑ i ∈ s, f i).conj = ∑ i ∈ s, (f i).conj := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EisInt.conj_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EisInt.conj_add, ih]

private lemma EisInt.add_conj (x : EisInt) : x + x.conj = (x.trace : EisInt) :=
  EisInt.ext (by show x.a + (x.a - x.b) = 2 * x.a - x.b; ring)
    (by show x.b + (-x.b) = 0; ring)

private lemma EisInt.mul_conj (x : EisInt) : x * x.conj = (x.norm : EisInt) :=
  EisInt.ext
    (by show x.a * (x.a - x.b) - x.b * (-x.b) = x.a ^ 2 - x.a * x.b + x.b ^ 2; ring)
    (by show x.a * (-x.b) + x.b * (x.a - x.b) - x.b * (-x.b) = 0; ring)

private lemma EisInt.four_mul_norm (x : EisInt) : 4 * x.norm = x.trace ^ 2 + 3 * x.b ^ 2 := by
  dsimp [EisInt.norm, EisInt.trace]; ring

private lemma EisInt.norm_nonneg (x : EisInt) : 0 ≤ x.norm := by
  have := EisInt.four_mul_norm x; nlinarith [sq_nonneg x.trace, sq_nonneg x.b]

private lemma EisInt.norm_eq_zero_iff (x : EisInt) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := EisInt.four_mul_norm x
    have hb : x.b = 0 := by nlinarith [sq_nonneg x.trace, sq_nonneg x.b]
    have ht : x.trace = 0 := by nlinarith [sq_nonneg x.trace, sq_nonneg x.b]
    dsimp [EisInt.trace] at ht
    exact EisInt.ext (show x.a = 0 by omega) hb
  · rintro rfl; decide

private lemma EisInt.norm_mul (x y : EisInt) : (x * y).norm = x.norm * y.norm := by
  dsimp [EisInt.norm, EisInt.mul_a, EisInt.mul_b]
  show (x.a * y.a - x.b * y.b) ^ 2 - (x.a * y.a - x.b * y.b) * (x.a * y.b + x.b * y.a - x.b * y.b) +
      (x.a * y.b + x.b * y.a - x.b * y.b) ^ 2 =
      (x.a ^ 2 - x.a * x.b + x.b ^ 2) * (y.a ^ 2 - y.a * y.b + y.b ^ 2)
  ring

private lemma EisInt.norm_pow (x : EisInt) (n : ℕ) : (x ^ n).norm = x.norm ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; decide
  | succ k ih => rw [pow_succ, pow_succ, EisInt.norm_mul, ih]

private lemma EisInt.norm_conj (x : EisInt) : x.conj.norm = x.norm := by
  dsimp [EisInt.norm, EisInt.conj]; ring

private lemma EisInt.norm_intCast (n : ℤ) : ((n : EisInt)).norm = n ^ 2 := by
  dsimp [EisInt.norm, EisInt.intCast_a, EisInt.intCast_b]; ring

private lemma EisInt.norm_natCast (n : ℕ) : ((n : EisInt)).norm = (n : ℤ) ^ 2 := by
  dsimp [EisInt.norm, EisInt.natCast_a, EisInt.natCast_b]; ring

private lemma EisInt.trace_conj (x : EisInt) : x.conj.trace = x.trace := by
  dsimp [EisInt.trace, EisInt.conj]; ring

private lemma EisInt.mul_eq_zero_iff (x y : EisInt) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hn : x.norm * y.norm = 0 := by rw [← EisInt.norm_mul, h]; decide
    rcases mul_eq_zero.mp hn with hx | hy
    · left; exact (EisInt.norm_eq_zero_iff x).mp hx
    · right; exact (EisInt.norm_eq_zero_iff y).mp hy
  · rintro (rfl | rfl) <;> simp

private lemma EisInt.mul_left_cancel {x y z : EisInt} (hx : x ≠ 0) (h : x * y = x * z) : y = z := by
  have hsub : x * (y - z) = 0 := by linear_combination h
  have hyz : y - z = 0 := (EisInt.mul_eq_zero_iff x (y - z)).mp hsub |>.resolve_left hx
  linear_combination hyz

private def z6 : EisInt := ⟨1, 1⟩
private def wE : EisInt := ⟨0, 1⟩

private lemma z6_sq : z6 ^ 2 = wE := EisInt.ext (by decide) (by decide)
private lemma z6_cube : z6 ^ 3 = -1 := EisInt.ext (by decide) (by decide)
private lemma z6_pow_six : z6 ^ 6 = 1 := EisInt.ext (by decide) (by decide)
private lemma wE_cube : wE ^ 3 = 1 := EisInt.ext (by decide) (by decide)
private lemma z6_pow_mod_six (n : ℕ) : z6 ^ n = z6 ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6]
  rw [pow_add, pow_mul, z6_pow_six, one_pow, one_mul]

private def isMu6 (u : EisInt) : Prop :=
  u = 1 ∨ u = z6 ∨ u = z6 ^ 2 ∨ u = z6 ^ 3 ∨ u = z6 ^ 4 ∨ u = z6 ^ 5

private lemma EisInt.norm_eq_one_iff_isMu6 (u : EisInt) : u.norm = 1 ↔ isMu6 u := by
  have hz2 : z6 ^ 2 = ⟨0, 1⟩ := by decide
  have hz3 : z6 ^ 3 = ⟨-1, 0⟩ := by decide
  have hz4 : z6 ^ 4 = ⟨-1, -1⟩ := by decide
  have hz5 : z6 ^ 5 = ⟨0, -1⟩ := by decide
  constructor
  · intro hn
    have h4 := EisInt.four_mul_norm u
    have hb_bd : -1 ≤ u.b ∧ u.b ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg u.trace, sq_nonneg u.b]
    have hb : u.b = 0 ∨ u.b = 1 ∨ u.b = -1 := by omega
    rcases hb with hb0 | hb1 | hbm1
    · have ht_sq : u.trace ^ 2 = 4 := by rw [hb0] at h4; linarith
      have ht_bd : -2 ≤ u.trace ∧ u.trace ≤ 2 := by constructor <;> nlinarith
      have ht : u.trace = 2 ∨ u.trace = -2 := by
        have : u.trace = -2 ∨ u.trace = -1 ∨ u.trace = 0 ∨ u.trace = 1 ∨ u.trace = 2 := by omega
        rcases this with h | h | h | h | h <;> rw [h] at ht_sq <;> first | left; omega | right; omega | omega
      dsimp [EisInt.trace] at ht
      rcases ht with h | h
      · left; exact EisInt.ext (show u.a = 1 by omega) (show u.b = 0 by omega)
      · right; right; right; left; rw [hz3]; exact EisInt.ext (show u.a = -1 by omega) (show u.b = 0 by omega)
    · have ht_sq : u.trace ^ 2 = 1 := by rw [hb1] at h4; linarith
      have ht_bd : -1 ≤ u.trace ∧ u.trace ≤ 1 := by constructor <;> nlinarith
      have ht : u.trace = 1 ∨ u.trace = -1 := by
        have : u.trace = -1 ∨ u.trace = 0 ∨ u.trace = 1 := by omega
        rcases this with h | h | h <;> rw [h] at ht_sq <;> first | left; omega | right; omega | omega
      dsimp [EisInt.trace] at ht
      rcases ht with h | h
      · right; left; exact EisInt.ext (show u.a = 1 by omega) (show u.b = 1 by omega)
      · right; right; left; rw [hz2]; exact EisInt.ext (show u.a = 0 by omega) (show u.b = 1 by omega)
    · have ht_sq : u.trace ^ 2 = 1 := by rw [hbm1] at h4; linarith
      have ht_bd : -1 ≤ u.trace ∧ u.trace ≤ 1 := by constructor <;> nlinarith
      have ht : u.trace = 1 ∨ u.trace = -1 := by
        have : u.trace = -1 ∨ u.trace = 0 ∨ u.trace = 1 := by omega
        rcases this with h | h | h <;> rw [h] at ht_sq <;> first | left; omega | right; omega | omega
      dsimp [EisInt.trace] at ht
      rcases ht with h | h
      · right; right; right; right; right; rw [hz5]; exact EisInt.ext (show u.a = 0 by omega) (show u.b = -1 by omega)
      · right; right; right; right; left; rw [hz4]; exact EisInt.ext (show u.a = -1 by omega) (show u.b = -1 by omega)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private lemma isMu6_mul_conj {u : EisInt} (hu : isMu6 u) : u * u.conj = 1 := by
  rw [EisInt.mul_conj, (EisInt.norm_eq_one_iff_isMu6 u).mpr hu]; rfl

private lemma isMu6_conj {u : EisInt} (hu : isMu6 u) : isMu6 u.conj := by
  rw [← EisInt.norm_eq_one_iff_isMu6, EisInt.norm_conj]
  exact (EisInt.norm_eq_one_iff_isMu6 u).mpr hu

private lemma isMu6_mul {u v : EisInt} (hu : isMu6 u) (hv : isMu6 v) : isMu6 (u * v) := by
  rw [← EisInt.norm_eq_one_iff_isMu6, EisInt.norm_mul,
    (EisInt.norm_eq_one_iff_isMu6 u).mpr hu, (EisInt.norm_eq_one_iff_isMu6 v).mpr hv, one_mul]

private lemma int_nearest_mul (u N : ℤ) (hN : 0 < N) :
    ∃ q : ℤ, 2 * |u - q * N| ≤ N := by
  set r : ℤ := u % N
  have hr0 : 0 ≤ r := Int.emod_nonneg u hN.ne'
  have hrN : r < N := Int.emod_lt_of_pos u hN
  have hdiv : N * (u / N) + r = u := Int.mul_ediv_add_emod u N
  by_cases hle : 2 * r ≤ N
  · refine ⟨u / N, ?_⟩
    have : u - (u / N) * N = r := by linarith
    rw [this, abs_of_nonneg hr0]
    exact hle
  · refine ⟨u / N + 1, ?_⟩
    have : u - (u / N + 1) * N = -(N - r) := by linarith
    rw [this, abs_neg, abs_of_nonneg (by omega)]
    omega

private lemma EisInt.euclid_div (x y : EisInt) (hy : y ≠ 0) :
    ∃ q r : EisInt, x = y * q + r ∧ r.norm < y.norm := by
  have hNpos : 0 < y.norm := by
    have hnn := EisInt.norm_nonneg y
    have hne : y.norm ≠ 0 := mt (EisInt.norm_eq_zero_iff y).mp hy
    omega
  set z : EisInt := x * y.conj
  obtain ⟨q1, hq1⟩ := int_nearest_mul z.a y.norm hNpos
  obtain ⟨q2, hq2⟩ := int_nearest_mul z.b y.norm hNpos
  set q : EisInt := ⟨q1, q2⟩
  set r : EisInt := x - y * q
  refine ⟨q, r, by ring, ?_⟩
  have hry : r * y.conj = ⟨z.a - q1 * y.norm, z.b - q2 * y.norm⟩ := by
    have h1 : r * y.conj = z - (y.norm : EisInt) * q := by
      dsimp [r, z]
      rw [sub_mul, mul_assoc, mul_comm q y.conj, ← mul_assoc, EisInt.mul_conj]
    rw [h1]
    apply EisInt.ext <;> simp [EisInt.sub_a, EisInt.sub_b, EisInt.mul_a, EisInt.mul_b,
      EisInt.intCast_a, EisInt.intCast_b, q] <;> ring
  set r1 : ℤ := z.a - q1 * y.norm
  set r2 : ℤ := z.b - q2 * y.norm
  have hmul_norm : r.norm * y.norm = r1 ^ 2 - r1 * r2 + r2 ^ 2 := by
    rw [← EisInt.norm_conj y, ← EisInt.norm_mul, hry]
    rfl
  have h1sq : 4 * r1 ^ 2 ≤ y.norm ^ 2 := by
    have := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |r1|) hq1
    have habs : |r1| * |r1| = r1 ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  have h2sq : 4 * r2 ^ 2 ≤ y.norm ^ 2 := by
    have := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |r2|) hq2
    have habs : |r2| * |r2| = r2 ^ 2 := by rw [← sq, sq_abs]
    nlinarith
  have hcross : 4 * |r1 * r2| ≤ y.norm ^ 2 := by
    have hmul : (2 * |r1|) * (2 * |r2|) ≤ y.norm * y.norm :=
      mul_le_mul hq1 hq2 (by positivity) hNpos.le
    rw [abs_mul]; nlinarith
  have hbound : 4 * (r1 ^ 2 - r1 * r2 + r2 ^ 2) ≤ 3 * y.norm ^ 2 := by
    have hneg : -r1 * r2 ≤ |r1 * r2| := by simpa [neg_mul] using neg_le_abs (r1 * r2)
    nlinarith
  have hlt : r.norm * y.norm < y.norm * y.norm := by nlinarith
  nlinarith

private lemma EisInt.bezout_min (x y : EisInt) (hx : x ≠ 0) :
    ∃ d a b : EisInt, d ≠ 0 ∧ d = a * x + b * y ∧ d ∣ x ∧ d ∣ y := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ a b : EisInt, (a * x + b * y).norm = (n : ℤ) := by
    refine ⟨x.norm.natAbs, ?_, 1, 0, ?_⟩
    · have hnn := EisInt.norm_nonneg x
      have hne : x.norm ≠ 0 := mt (EisInt.norm_eq_zero_iff x).mp hx
      omega
    · simp only [one_mul, zero_mul, add_zero]
      exact (Int.natAbs_of_nonneg (EisInt.norm_nonneg x)).symm
  set n0 : ℕ := Nat.find hex
  obtain ⟨hn0_pos, a, b, hab⟩ := Nat.find_spec hex
  set d : EisInt := a * x + b * y
  have hd0 : d ≠ 0 := by
    intro h0
    have : d.norm = 0 := by rw [h0]; decide
    omega
  refine ⟨d, a, b, hd0, rfl, ?_, ?_⟩
  · obtain ⟨q, r, hqr, hrlt⟩ := EisInt.euclid_div x d hd0
    have hr0 : r = 0 := by
      by_contra hrne
      have hrpos : 0 < r.norm := by
        have hnn := EisInt.norm_nonneg r
        have hne : r.norm ≠ 0 := mt (EisInt.norm_eq_zero_iff r).mp hrne
        omega
      have hr_lin : r = (1 - q * a) * x + (-q * b) * y := by
        have : r = x - d * q := by linear_combination -hqr
        rw [this]; dsimp [d]; ring
      have hmin := Nat.find_min hex (m := r.norm.natAbs) (by omega)
      exact hmin ⟨by omega, 1 - q * a, -q * b, by rw [← hr_lin]; exact (Int.natAbs_of_nonneg hrpos.le).symm⟩
    exact ⟨q, by rw [hqr, hr0, add_zero]⟩
  · obtain ⟨q, r, hqr, hrlt⟩ := EisInt.euclid_div y d hd0
    have hr0 : r = 0 := by
      by_contra hrne
      have hrpos : 0 < r.norm := by
        have hnn := EisInt.norm_nonneg r
        have hne : r.norm ≠ 0 := mt (EisInt.norm_eq_zero_iff r).mp hrne
        omega
      have hr_lin : r = (-q * a) * x + (1 - q * b) * y := by
        have : r = y - d * q := by linear_combination -hqr
        rw [this]; dsimp [d]; ring
      have hmin := Nat.find_min hex (m := r.norm.natAbs) (by omega)
      exact hmin ⟨by omega, -q * a, 1 - q * b, by rw [← hr_lin]; exact (Int.natAbs_of_nonneg hrpos.le).symm⟩
    exact ⟨q, by rw [hqr, hr0, add_zero]⟩

private lemma EisInt.prime_dvd_mul {p : ℕ} (hp : Nat.Prime p) {π x y : EisInt}
    (hπ : π.norm = (p : ℤ)) (hdvd : π ∣ x * y) : π ∣ x ∨ π ∣ y := by
  by_cases hx : π ∣ x
  · exact Or.inl hx
  · right
    have hπ0 : π ≠ 0 := by intro h0; have : π.norm = 0 := (by rw [h0]; rfl); have := hp.pos; omega
    obtain ⟨d, a, b, hd0, hd_eq, hdπ, hdx⟩ := EisInt.bezout_min π x hπ0
    obtain ⟨c, hc⟩ := hdπ
    have hmul : d.norm * c.norm = (p : ℤ) := by rw [← EisInt.norm_mul, ← hc, hπ]
    have hd_nn := EisInt.norm_nonneg d
    have hc_nn := EisInt.norm_nonneg c
    have hnat : d.norm.natAbs * c.norm.natAbs = p := by
      zify; rw [abs_of_nonneg hd_nn, abs_of_nonneg hc_nn, hmul]
    rcases (Nat.dvd_prime hp).mp ⟨c.norm.natAbs, hnat.symm⟩ with hd1 | hdp
    · have hdn1 : d.norm = 1 := by omega
      have hdu : d * d.conj = 1 := by rw [EisInt.mul_conj, hdn1]; rfl
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨d.conj * (a * y + b * k), ?_⟩
      calc y = (d * d.conj) * y := by rw [hdu, one_mul]
        _ = d.conj * (a * π * y + b * (x * y)) := by rw [hd_eq]; ring
        _ = d.conj * (a * π * y + b * (π * k)) := by rw [hk]
        _ = π * (d.conj * (a * y + b * k)) := by ring
    · exfalso
      have hcn1 : c.norm = 1 := by
        have : c.norm.natAbs = 1 := by nlinarith [hp.pos]
        omega
      have hcu : c * c.conj = 1 := by rw [EisInt.mul_conj, hcn1]; rfl
      obtain ⟨e, he⟩ := hdx
      apply hx
      refine ⟨c.conj * e, ?_⟩
      calc x = d * e := he
        _ = d * (c * c.conj) * e := by rw [hcu, mul_one]
        _ = (d * c) * (c.conj * e) := by ring
        _ = π * (c.conj * e) := by rw [← hc]

private lemma EisInt.prime_pow_dvd_of_not_dvd_left {p : ℕ} (hp : Nat.Prime p) {π x y : EisInt}
    (hπ : π.norm = (p : ℤ)) (hnot : ¬ π ∣ x) :
    ∀ k : ℕ, π ^ k ∣ x * y → π ^ k ∣ y := by
  have hπ0 : π ≠ 0 := by intro h0; have : π.norm = 0 := (by rw [h0]; rfl); have := hp.pos; omega
  intro k
  induction k generalizing y with
  | zero => intro _; rw [pow_zero]; exact one_dvd y
  | succ k ih =>
    intro h
    have hd1 : π ∣ x * y := dvd_trans (dvd_pow_self π (Nat.succ_ne_zero k)) h
    have hdy : π ∣ y := (EisInt.prime_dvd_mul hp hπ hd1).resolve_left hnot
    obtain ⟨y', rfl⟩ := hdy
    have h' : π ^ k ∣ x * y' := by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      apply EisInt.mul_left_cancel hπ0
      calc π * (x * y') = x * (π * y') := by ring
        _ = π ^ (k + 1) * c := hc
        _ = π * (π ^ k * c) := by ring
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih h')

private lemma EisInt.not_dvd_conj_of_norm_prime {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {π : EisInt} (hπ : π.norm = (p : ℤ)) : ¬ π ∣ π.conj := by
  rintro ⟨u, hu⟩
  have hun : u.norm = 1 := by
    have hmul : π.norm * u.norm = π.conj.norm := by rw [← EisInt.norm_mul, ← hu]
    rw [EisInt.norm_conj, hπ] at hmul
    have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    nlinarith
  have hmu := (EisInt.norm_eq_one_iff_isMu6 u).mp hun
  have hnorm : π.a ^ 2 - π.a * π.b + π.b ^ 2 = (p : ℤ) := hπ
  rcases hmu with rfl | rfl | rfl | rfl | rfl | rfl
  · have hb : π.b = 0 := by
      have := congrArg EisInt.b hu; simp [EisInt.conj, EisInt.mul_b, EisInt.one_a, EisInt.one_b] at this; omega
    have hsq : π.a ^ 2 = (p : ℤ) := by rw [hb] at hnorm; linarith
    have hd : π.a.natAbs * π.a.natAbs = p := by zify; rw [abs_mul_abs_self]; linarith [sq π.a]
    rcases (Nat.dvd_prime hp).mp ⟨π.a.natAbs, hd.symm⟩ with h | h <;> nlinarith [hp.two_le]
  · have ha := congrArg EisInt.a hu
    have hb := congrArg EisInt.b hu
    simp [EisInt.conj, EisInt.mul_a, EisInt.mul_b, z6] at ha hb
    have hsq : 3 * π.b ^ 2 = (p : ℤ) := by rw [← hb] at hnorm; linarith
    have h3 : (3 : ℤ) ∣ (p : ℤ) := ⟨π.b ^ 2, hsq.symm⟩
    have : 3 ∣ p := by exact_mod_cast h3
    rcases (Nat.dvd_prime hp).mp this with h | h <;> omega
  · have ha := congrArg EisInt.a hu
    have hb := congrArg EisInt.b hu
    simp [EisInt.conj, EisInt.mul_a, EisInt.mul_b, z6_sq, wE] at ha hb
    have hsq : π.b ^ 2 = (p : ℤ) := by rw [ha] at hnorm; linarith
    have hd : π.b.natAbs * π.b.natAbs = p := by zify; rw [abs_mul_abs_self]; linarith [sq π.b]
    rcases (Nat.dvd_prime hp).mp ⟨π.b.natAbs, hd.symm⟩ with h | h <;> nlinarith [hp.two_le]
  · have ha := congrArg EisInt.a hu
    simp [EisInt.conj, z6_cube, EisInt.neg_a] at ha
    have hb' : π.b = 2 * π.a := by omega
    have hsq : 3 * π.a ^ 2 = (p : ℤ) := by rw [hb'] at hnorm; linarith
    have h3 : (3 : ℤ) ∣ (p : ℤ) := ⟨π.a ^ 2, hsq.symm⟩
    have : 3 ∣ p := by exact_mod_cast h3
    rcases (Nat.dvd_prime hp).mp this with h | h <;> omega
  · have ha := congrArg EisInt.a hu
    have hb := congrArg EisInt.b hu
    have hz4 : z6 ^ 4 = ⟨-1, -1⟩ := EisInt.ext (by decide) (by decide)
    rw [hz4] at ha hb
    simp [EisInt.conj, EisInt.mul_a, EisInt.mul_b] at ha hb
    have hsq : π.a ^ 2 = (p : ℤ) := by rw [hb] at hnorm; linarith
    have hd : π.a.natAbs * π.a.natAbs = p := by zify; rw [abs_mul_abs_self]; linarith [sq π.a]
    rcases (Nat.dvd_prime hp).mp ⟨π.a.natAbs, hd.symm⟩ with h | h <;> nlinarith [hp.two_le]
  · have ha := congrArg EisInt.a hu
    have hb := congrArg EisInt.b hu
    have hz5 : z6 ^ 5 = ⟨0, -1⟩ := EisInt.ext (by decide) (by decide)
    rw [hz5] at ha hb
    simp [EisInt.conj, EisInt.mul_a, EisInt.mul_b] at ha hb
    have ha' : π.a = 2 * π.b := by omega
    have hsq : 3 * π.b ^ 2 = (p : ℤ) := by rw [ha'] at hnorm; linarith
    have h3 : (3 : ℤ) ∣ (p : ℤ) := ⟨π.b ^ 2, hsq.symm⟩
    have : 3 ∣ p := by exact_mod_cast h3
    rcases (Nat.dvd_prime hp).mp this with h | h <;> omega

private lemma EisInt.prime_pow_unique {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m : ℕ)
    {α β : EisInt} (hα : α.norm = (p ^ (m + 1) : ℤ)) (hβ : β.norm = (p ^ (m + 1) : ℤ))
    (hα_ndvd : ¬ ((p : EisInt) ∣ α)) (hβ_ndvd : ¬ ((p : EisInt) ∣ β)) :
    (∃ u : EisInt, isMu6 u ∧ (α = u * β ∨ α = u * β.conj)) ∧
    (¬ ∃ u : EisInt, isMu6 u ∧ β = u * β.conj) := by
  have hp0 : (p : EisInt) ≠ 0 := by
    intro h0
    have := congrArg EisInt.a h0
    simp [EisInt.natCast_a, EisInt.zero_a] at this
    exact hp.ne_zero this
  obtain ⟨π, a, b, hπ0, hπ_eq, hπp, hπα⟩ := EisInt.bezout_min (p : EisInt) α hp0
  have hπ_norm : π.norm = (p : ℤ) := by
    obtain ⟨c, hc⟩ := hπp
    have hmul : π.norm * c.norm = (p : ℤ) ^ 2 := by
      rw [← EisInt.norm_mul, ← hc, EisInt.norm_natCast]
    have hπ_nn := EisInt.norm_nonneg π
    have hc_nn := EisInt.norm_nonneg c
    have hnat : π.norm.natAbs * c.norm.natAbs = p ^ 2 := by
      zify; rw [abs_of_nonneg hπ_nn, abs_of_nonneg hc_nn, hmul]
    rcases (Nat.dvd_prime_pow hp).mp ⟨c.norm.natAbs, hnat.symm⟩ with ⟨k, hk2, hk⟩
    interval_cases k
    · exfalso
      simp only [pow_zero] at hk
      have hπ1 : π.norm = 1 := by omega
      have hπu : π * π.conj = 1 := by rw [EisInt.mul_conj, hπ1]; rfl
      apply hα_ndvd
      have hαc : α * α.conj = (p : EisInt) * (p ^ m : EisInt) := by
        rw [EisInt.mul_conj, hα]; push_cast; ring
      have hconj_dvd : α.conj = (p : EisInt) * (π.conj * (a * α.conj + b * (p ^ m : EisInt))) := by
        calc α.conj = (π * π.conj) * α.conj := by rw [hπu, one_mul]
          _ = π.conj * (a * (p : EisInt) * α.conj + b * (α * α.conj)) := by rw [hπ_eq]; ring
          _ = π.conj * (a * (p : EisInt) * α.conj + b * ((p : EisInt) * (p ^ m : EisInt))) := by rw [hαc]
          _ = (p : EisInt) * (π.conj * (a * α.conj + b * (p ^ m : EisInt))) := by ring
      have hback := congrArg EisInt.conj hconj_dvd
      rw [EisInt.conj_conj, EisInt.conj_mul] at hback
      have hpc : ((p : EisInt)).conj = (p : EisInt) :=
        EisInt.ext (by simp [EisInt.conj, EisInt.natCast_a, EisInt.natCast_b]) (by simp [EisInt.conj, EisInt.natCast_b])
      rw [hpc] at hback
      exact ⟨(π.conj * (a * α.conj + b * (p ^ m : EisInt))).conj, hback⟩
    · simp only [pow_one] at hk; omega
    · exfalso
      simp only [sq] at hk
      rw [hk] at hnat
      have hc1 : c.norm = 1 := by
        have : c.norm.natAbs = 1 := by nlinarith [hp.pos]
        omega
      have hcu : c * c.conj = 1 := by rw [EisInt.mul_conj, hc1]; rfl
      obtain ⟨e, he⟩ := hπα
      apply hα_ndvd
      refine ⟨c.conj * e, ?_⟩
      calc α = π * e := he
        _ = π * (c * c.conj) * e := by rw [hcu, mul_one]
        _ = (π * c) * (c.conj * e) := by ring
        _ = (p : EisInt) * (c.conj * e) := by rw [← hc]
  have hp_split : (p : EisInt) = π * π.conj := by
    rw [EisInt.mul_conj, hπ_norm]; rfl
  have hπc_norm : π.conj.norm = (p : ℤ) := by rw [EisInt.norm_conj, hπ_norm]
  have hndvd_conj : ¬ π ∣ π.conj := EisInt.not_dvd_conj_of_norm_prime hp hp5 hπ_norm
  have hclassify : ∀ x : EisInt, x.norm = (p ^ (m + 1) : ℤ) → ¬ ((p : EisInt) ∣ x) →
      (∃ u : EisInt, isMu6 u ∧ x = u * π ^ (m + 1)) ∨
      (∃ u : EisInt, isMu6 u ∧ x = u * π.conj ^ (m + 1)) := by
    intro x hx hx_ndvd
    have hprod : x * x.conj = π ^ (m + 1) * π.conj ^ (m + 1) := by
      rw [EisInt.mul_conj, hx, ← mul_pow, ← hp_split]
      push_cast; rfl
    have hnot_both : ¬ (π ∣ x ∧ π.conj ∣ x) := by
      rintro ⟨h1, ⟨c, rfl⟩⟩
      have hπc : π ∣ c := (EisInt.prime_dvd_mul hp hπ_norm h1).resolve_left hndvd_conj
      obtain ⟨d, rfl⟩ := hπc
      exact hx_ndvd ⟨d, by rw [hp_split]; ring⟩
    by_cases h1 : π ∣ x
    · have h2 : ¬ (π.conj ∣ x) := fun h => hnot_both ⟨h1, h⟩
      have hdvd_s : π.conj ^ (m + 1) ∣ x.conj :=
        EisInt.prime_pow_dvd_of_not_dvd_left hp hπc_norm h2 (m + 1) ⟨π ^ (m + 1), by rw [hprod]; ring⟩
      obtain ⟨c, hc⟩ := hdvd_s
      have hx_eq : x = c.conj * π ^ (m + 1) := by
        have := congrArg EisInt.conj hc
        rw [EisInt.conj_conj, EisInt.conj_mul, EisInt.conj_pow, EisInt.conj_conj, mul_comm] at this
        exact this
      have hcn : c.conj.norm = 1 := by
        have := congrArg EisInt.norm hx_eq
        rw [hx, EisInt.norm_mul, EisInt.norm_pow, hπ_norm] at this
        have hpos : (0 : ℤ) < (p ^ (m + 1) : ℤ) := by positivity
        nlinarith
      left; exact ⟨c.conj, (EisInt.norm_eq_one_iff_isMu6 _).mp hcn, hx_eq⟩
    · have hdvd_s : π ^ (m + 1) ∣ x.conj :=
        EisInt.prime_pow_dvd_of_not_dvd_left hp hπ_norm h1 (m + 1) ⟨π.conj ^ (m + 1), by rw [hprod]⟩
      obtain ⟨c, hc⟩ := hdvd_s
      have hx_eq : x = c.conj * π.conj ^ (m + 1) := by
        have := congrArg EisInt.conj hc
        rw [EisInt.conj_conj, EisInt.conj_mul, EisInt.conj_pow, mul_comm] at this
        exact this
      have hcn : c.conj.norm = 1 := by
        have := congrArg EisInt.norm hx_eq
        rw [hx, EisInt.norm_mul, EisInt.norm_pow, hπc_norm] at this
        have hpos : (0 : ℤ) < (p ^ (m + 1) : ℤ) := by positivity
        nlinarith
      right; exact ⟨c.conj, (EisInt.norm_eq_one_iff_isMu6 _).mp hcn, hx_eq⟩
  constructor
  · rcases hclassify α hα hα_ndvd with ⟨ua, hua, rfl⟩ | ⟨ua, hua, rfl⟩ <;>
    rcases hclassify β hβ hβ_ndvd with ⟨ub, hub, rfl⟩ | ⟨ub, hub, rfl⟩
    · refine ⟨ua * ub.conj, isMu6_mul hua (isMu6_conj hub), Or.inl ?_⟩
      calc ua * π ^ (m + 1) = ua * (ub * ub.conj) * π ^ (m + 1) := by rw [isMu6_mul_conj hub, mul_one]
        _ = (ua * ub.conj) * (ub * π ^ (m + 1)) := by ring
    · refine ⟨ua * ub, isMu6_mul hua hub, Or.inr ?_⟩
      rw [EisInt.conj_mul, EisInt.conj_pow, EisInt.conj_conj]
      calc ua * π ^ (m + 1) = ua * (ub * ub.conj) * π ^ (m + 1) := by rw [isMu6_mul_conj hub, mul_one]
        _ = (ua * ub) * (ub.conj * π ^ (m + 1)) := by ring
    · refine ⟨ua * ub, isMu6_mul hua hub, Or.inr ?_⟩
      rw [EisInt.conj_mul, EisInt.conj_pow]
      calc ua * π.conj ^ (m + 1) = ua * (ub * ub.conj) * π.conj ^ (m + 1) := by
            rw [isMu6_mul_conj hub, mul_one]
        _ = (ua * ub) * (ub.conj * π.conj ^ (m + 1)) := by ring
    · refine ⟨ua * ub.conj, isMu6_mul hua (isMu6_conj hub), Or.inl ?_⟩
      calc ua * π.conj ^ (m + 1) = ua * (ub * ub.conj) * π.conj ^ (m + 1) := by
            rw [isMu6_mul_conj hub, mul_one]
        _ = (ua * ub.conj) * (ub * π.conj ^ (m + 1)) := by ring
  · rintro ⟨u, hu, hβ_eq⟩
    rcases hclassify β hβ hβ_ndvd with ⟨ub, hub, hβ1⟩ | ⟨ub, hub, hβ1⟩
    · have h1 : π ∣ β := ⟨ub * π ^ m, by rw [hβ1]; ring⟩
      have h2 : π.conj ∣ β := by
        rw [hβ_eq, hβ1, EisInt.conj_mul, EisInt.conj_pow]
        exact ⟨u * ub.conj * π.conj ^ m, by ring⟩
      obtain ⟨c, hc⟩ := h2
      have hπc : π ∣ c := (EisInt.prime_dvd_mul hp hπ_norm (hc ▸ h1)).resolve_left hndvd_conj
      obtain ⟨d, rfl⟩ := hπc
      exact hβ_ndvd ⟨d, by rw [hc, hp_split]; ring⟩
    · have h1 : π.conj ∣ β := ⟨ub * π.conj ^ m, by rw [hβ1]; ring⟩
      have h2 : π ∣ β := by
        rw [hβ_eq, hβ1, EisInt.conj_mul, EisInt.conj_pow, EisInt.conj_conj]
        exact ⟨u * ub.conj * π ^ m, by ring⟩
      obtain ⟨c, hc⟩ := h1
      have hπc : π ∣ c := (EisInt.prime_dvd_mul hp hπ_norm (hc ▸ h2)).resolve_left hndvd_conj
      obtain ⟨d, rfl⟩ := hπc
      exact hβ_ndvd ⟨d, by rw [hc, hp_split]; ring⟩

end EisRing

section Basic

private lemma charP_of_card {K : Type} [Field K] [Fintype K] {p m : ℕ} (hp : Nat.Prime p)
    (hcard : Fintype.card K = p ^ (m + 1)) : CharP K p := by
  obtain ⟨n, _, hn⟩ := FiniteField.card K (ringChar K)
  have hprime : Nat.Prime (ringChar K) := CharP.char_is_prime K (ringChar K)
  have hdvd : ringChar K ∣ p ^ (m + 1) := by
    rw [← hcard, hn]
    exact dvd_pow_self _ n.pos.ne'
  have hrc : ringChar K = p :=
    (Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hdvd)
  rw [← hrc]
  exact ringChar.charP K

private lemma two_ne_zero_of_charP {K : Type} [Field K] {p : ℕ} [CharP K p] (hp5 : 5 ≤ p) :
    (2 : K) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h2)
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private def eta {K : Type} [Field K] [Fintype K] [DecidableEq K] (x : K) : ℤ :=
  if x = 0 then 0 else if IsSquare x then 1 else -1

private lemma eta_zero {K : Type} [Field K] [Fintype K] [DecidableEq K] : eta (0 : K) = 0 := by
  simp [eta]

private lemma eta_one {K : Type} [Field K] [Fintype K] [DecidableEq K] : eta (1 : K) = 1 := by
  simp [eta, IsSquare.one]

private lemma isSquare_mul_iff_of_not_isSquare {K : Type} [Field K] [Fintype K]
    {v c : K} (hv : v ≠ 0) (hc : c ≠ 0) (hnv : ¬ IsSquare v) :
    IsSquare (v * c) ↔ ¬ IsSquare c := by
  constructor
  · intro hvc hsc
    obtain ⟨a, ha⟩ := hvc
    obtain ⟨b, hb⟩ := hsc
    have hb0 : b ≠ 0 := fun h0 => hc (by simp [hb, h0])
    apply hnv
    refine ⟨a / b, ?_⟩
    have hmul : v * (b * b) = a * a := by rw [← hb, ha]
    field_simp [hb0]
    linear_combination hmul
  · intro hnc
    by_contra hnvc
    have hsq_u : ∀ x : Kˣ, IsSquare (x : K) ↔ IsSquare x := by
      intro x
      constructor
      · rintro ⟨a, ha⟩
        have ha0 : a ≠ 0 := fun h0 => x.ne_zero (by simpa [h0] using ha)
        exact ⟨Units.mk0 a ha0, Units.ext ha⟩
      · rintro ⟨u, hu⟩
        refine ⟨(u : K), ?_⟩
        simpa using congrArg Units.val hu
    set uv : Kˣ := Units.mk0 v hv
    set uc : Kˣ := Units.mk0 c hc
    have hnv' : ¬ IsSquare uv := fun h => hnv ((hsq_u uv).mpr h)
    have hnc' : ¬ IsSquare uc := fun h => hnc ((hsq_u uc).mpr h)
    have hcyc : IsCyclic Kˣ := inferInstance
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    obtain ⟨kv, hkv⟩ := hg uv
    obtain ⟨kc, hkc⟩ := hg uc
    change g ^ kv = uv at hkv
    change g ^ kc = uc at hkc
    have hkv_odd : ¬ Even kv := by
      intro ⟨k, hk⟩
      exact hnv' ⟨g ^ k, by rw [← zpow_add, ← hk, hkv]⟩
    have hkc_odd : ¬ Even kc := by
      intro ⟨k, hk⟩
      exact hnc' ⟨g ^ k, by rw [← zpow_add, ← hk, hkc]⟩
    have hsum_even : Even (kv + kc) := by
      rw [Int.even_iff] at hkv_odd hkc_odd ⊢
      omega
    obtain ⟨k, hk⟩ := hsum_even
    apply hnvc
    refine ⟨(g ^ k : Kˣ), ?_⟩
    have hprod : uv * uc = g ^ k * g ^ k := by
      rw [← zpow_add, ← hk, zpow_add, hkv, hkc]
    simpa [uv, uc] using congrArg Units.val hprod

private lemma eta_mul {K : Type} [Field K] [Fintype K] [DecidableEq K] (x y : K) :
    eta (x * y) = eta x * eta y := by
  by_cases hx : x = 0
  · simp [hx, eta]
  · by_cases hy : y = 0
    · simp [hy, eta]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [eta, hx, hy, hxy, ↓reduceIte]
      by_cases hsx : IsSquare x
      · by_cases hsy : IsSquare y
        · simp [hsx, hsy, hsx.mul hsy]
        · have hnsxy : ¬ IsSquare (x * y) := by
            intro hxy'
            exact (isSquare_mul_iff_of_not_isSquare hy hx hsy).mp (by rwa [mul_comm]) hsx
          simp [hsx, hsy, hnsxy]
      · by_cases hsy : IsSquare y
        · have hnsxy : ¬ IsSquare (x * y) :=
            (isSquare_mul_iff_of_not_isSquare hx hy hsx).not.mpr (not_not.mpr hsy)
          simp [hsx, hsy, hnsxy]
        · have hsxy : IsSquare (x * y) := (isSquare_mul_iff_of_not_isSquare hx hy hsx).mpr hsy
          simp [hsx, hsy, hsxy]

private lemma eta_sq_of_ne_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {x : K} (hx : x ≠ 0) : eta (x ^ 2) = 1 := by
  simp [eta, pow_ne_zero 2 hx, IsSquare.sq x]

private lemma sq_sol_count_eq_one_add_eta {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (c : K) :
    (((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = c)).card : ℤ) = 1 + eta c := by
  by_cases hc : c = 0
  · subst hc
    have h : (Finset.univ : Finset K).filter (fun y : K => y ^ 2 = 0) = {0} := by ext y; simp
    rw [h, Finset.card_singleton, eta_zero]; norm_num
  · by_cases hsq : IsSquare c
    · obtain ⟨r, rfl⟩ := hsq
      have hr : r ≠ 0 := fun h0 => hc (by simp [h0])
      have hrne : r ≠ -r := fun heq => mul_ne_zero h2 hr (by linear_combination heq)
      have h : (Finset.univ : Finset K).filter (fun y : K => y ^ 2 = r * r) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          have hfac : (y - r) * (y + r) = 0 := by linear_combination hy
          rcases mul_eq_zero.mp hfac with h1 | h2'
          · left; linear_combination h1
          · right; linear_combination h2'
        · rintro (rfl | rfl) <;> ring
      rw [h, Finset.card_pair hrne]
      simp [eta, hc, IsSquare.mul_self r]
    · have h : (Finset.univ : Finset K).filter (fun y : K => y ^ 2 = c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [h, Finset.card_empty]
      simp [eta, hc, hsq]

private lemma trace_0B_eq_neg_sum_eta {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (B : K) :
    (Fintype.card K : ℤ) -
      (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) =
      - ∑ x : K, eta (x ^ 3 + B) := by
  have hpts : ((Finset.univ : Finset (K × K)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card =
      ∑ x : K, ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + B)).card := by
    have hbi : (Finset.univ : Finset (K × K)).filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B) =
        (Finset.univ : Finset K).biUnion (fun x =>
          ((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + B)).map
            ⟨fun y => (x, y), fun y1 y2 h => (Prod.mk.inj h).2⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨x', y', h, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ => Finset.card_map _
    · intro x1 _ x2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      obtain ⟨y1, _, rfl⟩ := hp1
      obtain ⟨y2, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  rw [hpts]
  push_cast
  have hsum : (∑ x : K,
      (((Finset.univ : Finset K).filter (fun y : K => y ^ 2 = x ^ 3 + B)).card : ℤ)) =
      (Fintype.card K : ℤ) + ∑ x : K, eta (x ^ 3 + B) := by
    calc
      _ = ∑ x : K, (1 + eta (x ^ 3 + B)) :=
          Finset.sum_congr rfl fun x _ => sq_sol_count_eq_one_add_eta h2 _
      _ = (∑ _x : K, (1 : ℤ)) + ∑ x : K, eta (x ^ 3 + B) := Finset.sum_add_distrib
      _ = (Fintype.card K : ℤ) + ∑ x : K, eta (x ^ 3 + B) := by simp
  linarith

private lemma exists_nonsquare {K : Type} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) :
    ∃ d : K, d ≠ 0 ∧ ¬ IsSquare d := by
  have hcyc : IsCyclic Kˣ := inferInstance
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine ⟨(g : K), g.ne_zero, ?_⟩
  rintro ⟨a, ha⟩
  have ha0 : a ≠ 0 := fun h0 => g.ne_zero (by simpa [h0] using ha)
  set ua : Kˣ := Units.mk0 a ha0
  obtain ⟨k, hk⟩ := hg ua
  change g ^ k = ua at hk
  have hord : orderOf g = Fintype.card Kˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hne1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have heven : 2 ∣ Fintype.card Kˣ := by
    set neg1 : Kˣ := Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero)
    have hord2 : orderOf neg1 = 2 := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨by ext; simp [neg1], fun m hm2 hm0 => ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1
      intro h1
      exact hne1 (by simpa [neg1] using congrArg Units.val h1)
    rw [← hord2]
    exact orderOf_dvd_card
  have hg_eq : g = g ^ (2 * k) := by
    rw [mul_comm, zpow_mul, zpow_two, hk]
    ext
    exact ha
  have hpow : g ^ (2 * k - 1) = 1 := by
    rw [zpow_sub, zpow_one, ← hg_eq, mul_inv_cancel]
  have hdvd : (orderOf g : ℤ) ∣ (2 * k - 1) := orderOf_dvd_iff_zpow_eq_one.mpr hpow
  have h2dvd : (2 : ℤ) ∣ (2 * k - 1) := dvd_trans (by exact_mod_cast (hord ▸ heven)) hdvd
  omega

private lemma sum_eta_eq_zero {K : Type} [Field K] [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    ∑ x : K, eta x = 0 := by
  obtain ⟨d, hd0, hdnsq⟩ := exists_nonsquare h2
  have hdet : eta d = -1 := by simp [eta, hd0, hdnsq]
  have hshift : (∑ x : K, eta x) = ∑ x : K, eta (d * x) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ d hd0) _ _ (fun _ => rfl)).symm
  have hmul : (∑ x : K, eta (d * x)) = -(∑ x : K, eta x) := by
    calc
      (∑ x : K, eta (d * x)) = ∑ x : K, eta d * eta x := Finset.sum_congr rfl fun x _ => eta_mul d x
      _ = eta d * ∑ x : K, eta x := (Finset.mul_sum _ _ _).symm
      _ = -(∑ x : K, eta x) := by rw [hdet]; ring
  omega

end Basic

section SexticChar

private lemma exists_nat_pow_eq_of_generator {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (x : G) :
    ∃ n : ℕ, g ^ n = x := by
  obtain ⟨k, hk⟩ := hg x
  change g ^ k = x at hk
  have hpos : 0 < orderOf g := orderOf_pos g
  have hmod : g ^ (k % (orderOf g : ℤ)) = g ^ k := by
    conv_rhs => rw [← Int.mul_ediv_add_emod k (orderOf g : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
  have hnn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by omega)
  refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn, hmod, hk]

private noncomputable def sChar {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (x : K) : EisInt :=
  if h : x = 0 then 0
  else z6 ^ (Classical.choose (exists_nat_pow_eq_of_generator g hg (Units.mk0 x h)))

private lemma sChar_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) : sChar g hg 0 = 0 := by
  simp [sChar]

private lemma sChar_pow_eq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (h6 : 6 ∣ Fintype.card K - 1) (n : ℕ) :
    sChar g hg ((g ^ n : Kˣ) : K) = z6 ^ n := by
  have hne : ((g ^ n : Kˣ) : K) ≠ 0 := (g ^ n).ne_zero
  simp only [sChar, hne, ↓reduceDIte]
  set k : ℕ := Classical.choose (exists_nat_pow_eq_of_generator g hg (Units.mk0 ((g ^ n : Kˣ) : K) hne))
  have hk : g ^ k = g ^ n := by
    have hspec := Classical.choose_spec (exists_nat_pow_eq_of_generator g hg (Units.mk0 ((g ^ n : Kˣ) : K) hne))
    ext; simpa using congrArg Units.val hspec
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hdiff : g ^ ((k : ℤ) - (n : ℤ)) = 1 := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, hk, mul_inv_cancel]
  have hdvd : (orderOf g : ℤ) ∣ ((k : ℤ) - (n : ℤ)) := orderOf_dvd_iff_zpow_eq_one.mpr hdiff
  have h6dvd : (6 : ℤ) ∣ ((k : ℤ) - (n : ℤ)) := dvd_trans (by exact_mod_cast (hord ▸ h6)) hdvd
  have hmod : k % 6 = n % 6 := by omega
  rw [z6_pow_mod_six k, z6_pow_mod_six n, hmod]

private lemma sChar_one {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h6 : 6 ∣ Fintype.card K - 1) :
    sChar g hg 1 = 1 := by
  simpa using sChar_pow_eq g hg h6 0

private lemma sChar_mul {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h6 : 6 ∣ Fintype.card K - 1)
    (x y : K) : sChar g hg (x * y) = sChar g hg x * sChar g hg y := by
  by_cases hx : x = 0
  · simp [hx, sChar_zero]
  · by_cases hy : y = 0
    · simp [hy, sChar_zero]
    · obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 x hx)
      obtain ⟨b, hb⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 y hy)
      have hx' : x = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
      have hy' : y = ((g ^ b : Kˣ) : K) := (congrArg Units.val hb).symm
      have hxy' : x * y = ((g ^ (a + b) : Kˣ) : K) := by rw [hx', hy', pow_add]; rfl
      rw [hxy', hx', hy', sChar_pow_eq g hg h6 (a + b), sChar_pow_eq g hg h6 a,
        sChar_pow_eq g hg h6 b, pow_add]

private lemma sChar_mem_mu6 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h6 : 6 ∣ Fintype.card K - 1)
    {x : K} (hx : x ≠ 0) : isMu6 (sChar g hg x) := by
  obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 x hx)
  have hx' : x = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
  rw [hx', sChar_pow_eq g hg h6 a, z6_pow_mod_six a]
  have hm : a % 6 < 6 := Nat.mod_lt a (by omega)
  interval_cases (a % 6)
  · left; rfl
  · right; left; simp
  · right; right; left; rfl
  · right; right; right; left; rfl
  · right; right; right; right; left; rfl
  · right; right; right; right; right; rfl

private lemma sChar_cube_eq_eta {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h6 : 6 ∣ Fintype.card K - 1)
    (x : K) : sChar g hg x ^ 3 = (eta x : EisInt) := by
  by_cases hx : x = 0
  · simp [hx, sChar_zero, eta_zero]
  · obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 x hx)
    have hx' : x = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
    rw [hx', sChar_pow_eq g hg h6 a]
    have hord : orderOf g = Fintype.card K - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hsq_iff : IsSquare ((g ^ a : Kˣ) : K) ↔ Even a := by
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => (g ^ a).ne_zero (by simpa [h0] using hr)
        obtain ⟨b, hb⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 r hr0)
        have heq : g ^ a = g ^ (2 * b) := by
          ext; rw [hr, mul_comm 2 b, pow_mul, pow_two]
          simpa using congrArg (fun u : Kˣ => (u : K) * (u : K)) hb.symm
        have hdiff : g ^ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) = 1 := by
          rw [zpow_sub, zpow_natCast, zpow_natCast, heq, mul_inv_cancel]
        have hdvd : (orderOf g : ℤ) ∣ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) :=
          orderOf_dvd_iff_zpow_eq_one.mpr hdiff
        have h2dvd : (2 : ℤ) ∣ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) :=
          dvd_trans (by exact_mod_cast (dvd_trans (by decide : 2 ∣ 6) (hord ▸ h6))) hdvd
        push_cast at h2dvd
        rw [Nat.even_iff]; omega
      · rintro ⟨b, hb⟩
        refine ⟨((g ^ b : Kˣ) : K), ?_⟩
        rw [hb, pow_add]; rfl
    have hgx_ne : ((g ^ a : Kˣ) : K) ≠ 0 := (g ^ a).ne_zero
    simp only [eta, hgx_ne, ↓reduceIte]
    by_cases hev : Even a
    · rw [if_pos (hsq_iff.mpr hev)]
      obtain ⟨b, rfl⟩ := hev
      have : (z6 ^ (b + b)) ^ 3 = (z6 ^ 6) ^ b := by ring
      rw [this, z6_pow_six, one_pow]; rfl
    · rw [if_neg (mt hsq_iff.mp hev)]
      have hodd : a % 2 = 1 := by rw [Nat.even_iff] at hev; omega
      have ha_eq : a = 2 * (a / 2) + 1 := by omega
      rw [ha_eq]
      have : (z6 ^ (2 * (a / 2) + 1)) ^ 3 = (z6 ^ 6) ^ (a / 2) * z6 ^ 3 := by ring
      rw [this, z6_pow_six, one_pow, one_mul, z6_cube]; rfl

private lemma sChar_conj_eq_pow_five {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h6 : 6 ∣ Fintype.card K - 1)
    (x : K) : (sChar g hg x).conj = sChar g hg x ^ 5 := by
  by_cases hx : x = 0
  · simp [hx, sChar_zero, EisInt.conj_zero]
  · rcases sChar_mem_mu6 g hg h6 hx with h | h | h | h | h | h <;> rw [h] <;> decide

private lemma sChar_sq_neg_one {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (h6 : 6 ∣ Fintype.card K - 1) : sChar g hg (-1) ^ 2 = 1 := by
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  set h : ℕ := (Fintype.card K - 1) / 2
  have hh2 : 2 * h = Fintype.card K - 1 := by omega
  have h3h : 3 ∣ h := by omega
  have hh_pos : 0 < h := by
    have hge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have h6pos : 6 ≤ Fintype.card K - 1 := by
      rcases h6 with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
      omega
    omega
  have hg_h : ((g ^ h : Kˣ) : K) = -1 := by
    have hsq : ((g ^ h : Kˣ) : K) ^ 2 = 1 := by
      have : (g ^ h) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hh2, ← hord, pow_orderOf_eq_one]
      simpa using congrArg Units.val this
    have hne1 : ((g ^ h : Kˣ) : K) ≠ 1 := by
      intro h1
      have hgu : g ^ h = 1 := Units.ext h1
      have hdvd := orderOf_dvd_of_pow_eq_one hgu
      have := Nat.le_of_dvd hh_pos hdvd
      omega
    have hfac : (((g ^ h : Kˣ) : K) - 1) * (((g ^ h : Kˣ) : K) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · exact absurd (by linear_combination h1) hne1
    · linear_combination h2'
  rw [← hg_h, sChar_pow_eq g hg h6 h]
  obtain ⟨r, hr⟩ := h3h
  rw [hr]
  have : (z6 ^ (3 * r)) ^ 2 = (z6 ^ 6) ^ r := by ring
  rw [this, z6_pow_six, one_pow]

private lemma sum_sChar_pow_eq_zero {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h6 : 6 ∣ Fintype.card K - 1)
    {k : ℕ} (hk : z6 ^ k ≠ 1) :
    ∑ x : K, sChar g hg x ^ k = 0 := by
  have hg1 : sChar g hg (g : K) = z6 := by simpa using sChar_pow_eq g hg h6 1
  have hshift : (∑ x : K, sChar g hg x ^ k) = ∑ x : K, sChar g hg ((g : K) * x) ^ k :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (g : K) g.ne_zero) _ _ (fun _ => rfl)).symm
  have hmul : (∑ x : K, sChar g hg ((g : K) * x) ^ k) = z6 ^ k * ∑ x : K, sChar g hg x ^ k := by
    calc
      _ = ∑ x : K, (sChar g hg (g : K) * sChar g hg x) ^ k :=
          Finset.sum_congr rfl fun x _ => by rw [sChar_mul g hg h6]
      _ = ∑ x : K, z6 ^ k * sChar g hg x ^ k :=
          Finset.sum_congr rfl fun x _ => by rw [hg1, mul_pow]
      _ = z6 ^ k * ∑ x : K, sChar g hg x ^ k := (Finset.mul_sum _ _ _).symm
  have hfac : (1 - z6 ^ k) * ∑ x : K, sChar g hg x ^ k = 0 := by
    have heq : ∑ x : K, sChar g hg x ^ k = z6 ^ k * ∑ x : K, sChar g hg x ^ k := hshift.trans hmul
    linear_combination heq
  exact (EisInt.mul_eq_zero_iff _ _).mp hfac |>.resolve_left (sub_ne_zero.mpr hk.symm)

private lemma cube_sol_count_eq {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h6 : 6 ∣ Fintype.card K - 1) (u : K) :
    (((Finset.univ : Finset K).filter (fun x : K => x ^ 3 = u)).card : EisInt) =
      1 + sChar g hg u ^ 2 + sChar g hg u ^ 4 := by
  have hord : orderOf g = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  set m3 : ℕ := (Fintype.card K - 1) / 3
  have hm3 : 3 * m3 = Fintype.card K - 1 := by omega
  have hm3_pos : 0 < m3 := by
    have hge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    rcases h6 with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
    omega
  by_cases hu : u = 0
  · subst hu
    have hf : (Finset.univ : Finset K).filter (fun x : K => x ^ 3 = 0) = {0} := by
      ext x; simp
    rw [hf, Finset.card_singleton, sChar_zero]
    simp
  · obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 u hu)
    have hu' : u = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
    rw [hu', sChar_pow_eq g hg h6 a]
    by_cases h3a : 3 ∣ a
    · obtain ⟨b, rfl⟩ := h3a
      have hpow2 : (z6 ^ (3 * b)) ^ 2 = 1 := by
        have : (z6 ^ (3 * b)) ^ 2 = (z6 ^ 6) ^ b := by ring
        rw [this, z6_pow_six, one_pow]
      have hpow4 : (z6 ^ (3 * b)) ^ 4 = 1 := by
        have : (z6 ^ (3 * b)) ^ 4 = ((z6 ^ (3 * b)) ^ 2) ^ 2 := by ring
        rw [this, hpow2, one_pow]
      rw [hpow2, hpow4]
      set r0 : K := ((g ^ b : Kˣ) : K)
      set r1 : K := ((g ^ (b + m3) : Kˣ) : K)
      set r2 : K := ((g ^ (b + 2 * m3) : Kˣ) : K)
      have hne01 : r0 ≠ r1 := by
        intro heq
        have hgu : g ^ b = g ^ (b + m3) := Units.ext heq
        have hgm : g ^ m3 = 1 := mul_left_cancel (a := g ^ b) (by rw [mul_one, ← pow_add, hgu])
        have hdvd := orderOf_dvd_of_pow_eq_one hgm
        have := Nat.le_of_dvd hm3_pos hdvd
        omega
      have hne02 : r0 ≠ r2 := by
        intro heq
        have hgu : g ^ b = g ^ (b + 2 * m3) := Units.ext heq
        have hgm : g ^ (2 * m3) = 1 := mul_left_cancel (a := g ^ b) (by rw [mul_one, ← pow_add, hgu])
        have hdvd := orderOf_dvd_of_pow_eq_one hgm
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hne12 : r1 ≠ r2 := by
        intro heq
        have hgu : g ^ (b + m3) = g ^ (b + 2 * m3) := Units.ext heq
        have hgm : g ^ m3 = 1 := mul_left_cancel (a := g ^ (b + m3)) (by
          have hsum : b + m3 + m3 = b + 2 * m3 := by omega
          rw [mul_one, ← pow_add, hsum, ← hgu])
        have hdvd := orderOf_dvd_of_pow_eq_one hgm
        have := Nat.le_of_dvd hm3_pos hdvd
        omega
      have hf : (Finset.univ : Finset K).filter (fun x : K => x ^ 3 = ((g ^ (3 * b) : Kˣ) : K)) =
          {r0, r1, r2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx3
          have hx0 : x ≠ 0 := fun h0 => (g ^ (3 * b)).ne_zero (by simpa [h0] using hx3.symm)
          obtain ⟨c, hc⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 x hx0)
          have hgc : g ^ (3 * c) = g ^ (3 * b) := by
            ext
            have hc' : x = (g : K) ^ c := by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hc.symm
            simp only [Units.val_pow_eq_pow_val]
            rw [mul_comm 3 c, pow_mul, ← hc']
            simpa [Units.val_pow_eq_pow_val] using hx3
          have hdiff : g ^ (((3 * c : ℕ) : ℤ) - ((3 * b : ℕ) : ℤ)) = 1 := by
            rw [zpow_sub, zpow_natCast, zpow_natCast, hgc, mul_inv_cancel]
          have hdvd : (orderOf g : ℤ) ∣ (((3 * c : ℕ) : ℤ) - ((3 * b : ℕ) : ℤ)) :=
            orderOf_dvd_iff_zpow_eq_one.mpr hdiff
          push_cast at hdvd
          have hm3dvd : (m3 : ℤ) ∣ ((c : ℤ) - (b : ℤ)) := by
            obtain ⟨q, hq⟩ := hdvd
            refine ⟨q, ?_⟩
            have h3m : (orderOf g : ℤ) = 3 * (m3 : ℤ) := by omega
            rw [h3m] at hq
            linarith
          obtain ⟨q, hq⟩ := hm3dvd
          have hqmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
          have hpow_shift : ∀ j : ℕ, (c : ℤ) - (b + j * m3 : ℕ) = (q - (j : ℤ)) * (m3 : ℤ) := by
            intro j; push_cast; linarith
          rcases hqmod with hq0 | hq1 | hq2
          · left
            have h3q : (orderOf g : ℤ) ∣ ((c : ℤ) - (b : ℤ)) := by
              refine ⟨q / 3, ?_⟩
              have h3m : (orderOf g : ℤ) = 3 * (m3 : ℤ) := by omega
              have hq_eq : q = 3 * (q / 3) := by omega
              rw [h3m]
              conv_lhs => rw [hq, hq_eq]
              ring
            have hcb : g ^ c = g ^ b := by
              have h1 : g ^ ((c : ℤ) - (b : ℤ)) = 1 := orderOf_dvd_iff_zpow_eq_one.mp h3q
              rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one] at h1
              exact h1
            have : x = ((g ^ c : Kˣ) : K) := (congrArg Units.val hc).symm
            rw [this, hcb]
          · right; left
            have h3q : (orderOf g : ℤ) ∣ ((c : ℤ) - ((b + m3 : ℕ) : ℤ)) := by
              refine ⟨(q - 1) / 3, ?_⟩
              have h3m : (orderOf g : ℤ) = 3 * (m3 : ℤ) := by omega
              have hq_eq : q - 1 = 3 * ((q - 1) / 3) := by omega
              have h1 := hpow_shift 1; simp only [one_mul, Nat.cast_one] at h1
              rw [h3m]
              conv_lhs => rw [h1, hq_eq]
              ring
            have hcb : g ^ c = g ^ (b + m3) := by
              have h1 : g ^ ((c : ℤ) - ((b + m3 : ℕ) : ℤ)) = 1 := orderOf_dvd_iff_zpow_eq_one.mp h3q
              rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one] at h1
              exact h1
            have : x = ((g ^ c : Kˣ) : K) := (congrArg Units.val hc).symm
            rw [this, hcb]
          · right; right
            have h3q : (orderOf g : ℤ) ∣ ((c : ℤ) - ((b + 2 * m3 : ℕ) : ℤ)) := by
              refine ⟨(q - 2) / 3, ?_⟩
              have h3m : (orderOf g : ℤ) = 3 * (m3 : ℤ) := by omega
              have hq_eq : q - 2 = 3 * ((q - 2) / 3) := by omega
              have h2 := hpow_shift 2; simp only [Nat.cast_ofNat] at h2
              rw [h3m]
              conv_lhs => rw [h2, hq_eq]
              ring
            have hcb : g ^ c = g ^ (b + 2 * m3) := by
              have h1 : g ^ ((c : ℤ) - ((b + 2 * m3 : ℕ) : ℤ)) = 1 := orderOf_dvd_iff_zpow_eq_one.mp h3q
              rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one] at h1
              exact h1
            have : x = ((g ^ c : Kˣ) : K) := (congrArg Units.val hc).symm
            rw [this, hcb]
        · rintro (rfl | rfl | rfl)
          · dsimp [r0]; rw [← pow_mul, mul_comm]
          · dsimp [r1]
            have : (b + m3) * 3 = 3 * b + orderOf g := by omega
            have hpow : (g ^ (b + m3)) ^ 3 = g ^ (3 * b) := by
              rw [← pow_mul, this, pow_add, pow_orderOf_eq_one, mul_one]
            simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow
          · dsimp [r2]
            have : (b + 2 * m3) * 3 = 3 * b + 2 * orderOf g := by omega
            have hg2 : g ^ (2 * orderOf g) = 1 := by
              rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
            have hpow : (g ^ (b + 2 * m3)) ^ 3 = g ^ (3 * b) := by
              rw [← pow_mul, this, pow_add, hg2, mul_one]
            simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hpow
      rw [hf, Finset.card_insert_of_notMem (by simp [hne01, hne02]),
        Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
      decide
    · have hf : (Finset.univ : Finset K).filter (fun x : K => x ^ 3 = ((g ^ a : Kˣ) : K)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx3
        have hx0 : x ≠ 0 := fun h0 => (g ^ a).ne_zero (by simpa [h0] using hx3.symm)
        obtain ⟨c, hc⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 x hx0)
        have hgc : g ^ (3 * c) = g ^ a := by
          ext
          have hc' : x = ((g ^ c : Kˣ) : K) := (congrArg Units.val hc).symm
          rw [mul_comm 3 c, pow_mul]
          simpa [← hc'] using hx3
        have hdiff : g ^ (((3 * c : ℕ) : ℤ) - (a : ℤ)) = 1 := by
          rw [zpow_sub, zpow_natCast, zpow_natCast, hgc, mul_inv_cancel]
        have hdvd : (orderOf g : ℤ) ∣ (((3 * c : ℕ) : ℤ) - (a : ℤ)) :=
          orderOf_dvd_iff_zpow_eq_one.mpr hdiff
        push_cast at hdvd
        have h3dvd : (3 : ℤ) ∣ ((3 * c : ℤ) - (a : ℤ)) :=
          dvd_trans (by exact_mod_cast (dvd_trans (by decide : 3 ∣ 6) (hord ▸ h6))) hdvd
        exact h3a (by omega)
      rw [hf, Finset.card_empty, Nat.cast_zero]
      rw [z6_pow_mod_six a]
      have hm : a % 6 < 6 := Nat.mod_lt a (by omega)
      have hne0 : a % 6 ≠ 0 := by omega
      have hne3 : a % 6 ≠ 3 := by omega
      interval_cases (a % 6) <;> first | contradiction | decide

private lemma card_sChar_fiber {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) (h6 : 6 ∣ Fintype.card K - 1)
    {ζ : EisInt} (hζ : isMu6 ζ) :
    6 * ((Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧ sChar g hg B = ζ)).card =
      Fintype.card K - 1 := by
  set fib : EisInt → Finset K := fun w =>
    (Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧ sChar g hg B = w)
  have hshift_card : ∀ w : EisInt, (fib w).card = (fib (z6 * w)).card := by
    intro w
    refine Finset.card_bij (fun B _ => (g : K) * B) ?_ ?_ ?_
    · intro B hB
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      refine ⟨mul_ne_zero g.ne_zero hB.1, ?_⟩
      rw [sChar_mul g hg h6, hB.2]
      have hg1 : sChar g hg (g : K) = z6 := by simpa using sChar_pow_eq g hg h6 1
      rw [hg1]
    · intro B1 _ B2 _ h
      exact mul_left_cancel₀ g.ne_zero h
    · intro B hB
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine ⟨(g : K)⁻¹ * B, ?_, mul_inv_cancel_left₀ g.ne_zero B⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mul_ne_zero (inv_ne_zero g.ne_zero) hB.1, ?_⟩
      have hmul := sChar_mul g hg h6 (g : K) ((g : K)⁻¹ * B)
      rw [mul_inv_cancel_left₀ g.ne_zero, hB.2] at hmul
      have hg1 : sChar g hg (g : K) = z6 := by simpa using sChar_pow_eq g hg h6 1
      rw [hg1] at hmul
      have hinv := congrArg (z6 ^ 5 * ·) hmul
      have hz : z6 ^ 5 * z6 = 1 := by decide
      simpa [← mul_assoc, hz] using hinv.symm
  have hc0 : (fib 1).card = (fib z6).card := by simpa using hshift_card 1
  have hc1 : (fib z6).card = (fib (z6 ^ 2)).card := by
    have : z6 * z6 = z6 ^ 2 := by ring
    simpa [this] using hshift_card z6
  have hc2 : (fib (z6 ^ 2)).card = (fib (z6 ^ 3)).card := by
    have h := hshift_card (z6 ^ 2)
    rwa [show z6 * z6 ^ 2 = z6 ^ 3 by ring] at h
  have hc3 : (fib (z6 ^ 3)).card = (fib (z6 ^ 4)).card := by
    have h := hshift_card (z6 ^ 3)
    rwa [show z6 * z6 ^ 3 = z6 ^ 4 by ring] at h
  have hc4 : (fib (z6 ^ 4)).card = (fib (z6 ^ 5)).card := by
    have h := hshift_card (z6 ^ 4)
    rwa [show z6 * z6 ^ 4 = z6 ^ 5 by ring] at h
  set S6 : Finset EisInt := {1, z6, z6 ^ 2, z6 ^ 3, z6 ^ 4, z6 ^ 5}
  have hmaps : ∀ B ∈ (Finset.univ : Finset K).erase 0, sChar g hg B ∈ S6 := by
    intro B hB
    have hB0 : B ≠ 0 := (Finset.mem_erase.mp hB).1
    rcases sChar_mem_mu6 g hg h6 hB0 with h | h | h | h | h | h <;>
    simp [S6, h]
  have htot := Finset.card_eq_sum_card_fiberwise hmaps
  have hcard_u : ((Finset.univ : Finset K).erase 0).card = Fintype.card K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  rw [hcard_u] at htot
  have hfib_eq : ∀ w ∈ S6, (((Finset.univ : Finset K).erase 0).filter (fun B => sChar g hg B = w)).card =
      (fib w).card := by
    intro w _
    congr 1; ext B; simp [fib]
  rw [Finset.sum_congr rfl hfib_eq] at htot
  have hS6_sum : (∑ w ∈ S6, (fib w).card) =
      (fib 1).card + (fib z6).card + (fib (z6 ^ 2)).card +
      (fib (z6 ^ 3)).card + (fib (z6 ^ 4)).card + (fib (z6 ^ 5)).card := by
    dsimp [S6]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hS6_sum] at htot
  rcases hζ with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [fib] at *; omega)

private noncomputable def jacobi6 {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) : EisInt :=
  ∑ v : K, sChar g hg v ^ 2 * (eta (1 - v) : EisInt)

private lemma wTrace_0B_via_jacobi {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (h6 : 6 ∣ Fintype.card K - 1) {B : K} (hB : B ≠ 0) :
    (Fintype.card K : ℤ) -
      (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) =
      -(sChar g hg B ^ 5 * jacobi6 g hg).trace := by
  rw [trace_0B_eq_neg_sum_eta h2 B]
  set S : EisInt := ∑ x : K, (eta (x ^ 3 + B) : EisInt)
  have hS_a : S.a = ∑ x : K, eta (x ^ 3 + B) := by
    have : S = ((∑ x : K, eta (x ^ 3 + B) : ℤ) : EisInt) := by
      dsimp [S]; push_cast; rfl
    rw [this, EisInt.intCast_a]
  have hS_eq : S = sChar g hg B ^ 5 * jacobi6 g hg + (sChar g hg B ^ 5 * jacobi6 g hg).conj := by
    have hstep1 : S = ∑ u : K, (1 + sChar g hg u ^ 2 + sChar g hg u ^ 4) * (eta (u + B) : EisInt) := by
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset K) (fun x : K => x ^ 3)
        (fun x : K => (eta (x ^ 3 + B) : EisInt))
      dsimp [S]
      rw [← hfib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hconst : (∑ x ∈ (Finset.univ : Finset K).filter (fun x : K => x ^ 3 = u),
          (eta (x ^ 3 + B) : EisInt)) =
          ∑ _x ∈ (Finset.univ : Finset K).filter (fun x : K => x ^ 3 = u), (eta (u + B) : EisInt) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, cube_sol_count_eq g hg h6 u]
    have hstep2 : (∑ u : K, (1 + sChar g hg u ^ 2 + sChar g hg u ^ 4) * (eta (u + B) : EisInt)) =
        (∑ u : K, (eta (u + B) : EisInt)) +
        (∑ u : K, sChar g hg u ^ 2 * (eta (u + B) : EisInt)) +
        (∑ u : K, sChar g hg u ^ 4 * (eta (u + B) : EisInt)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    have hfirst0 : (∑ u : K, (eta (u + B) : EisInt)) = 0 := by
      have hsh : (∑ u : K, eta (u + B)) = ∑ v : K, eta v :=
        Fintype.sum_equiv (Equiv.addRight B) _ _ (fun _ => rfl)
      have : (∑ u : K, (eta (u + B) : EisInt)) = ((∑ u : K, eta (u + B) : ℤ) : EisInt) := by
        push_cast; rfl
      rw [this, hsh, sum_eta_eq_zero h2]; rfl
    have hthird : (∑ u : K, sChar g hg u ^ 4 * (eta (u + B) : EisInt)) =
        (∑ u : K, sChar g hg u ^ 2 * (eta (u + B) : EisInt)).conj := by
      rw [EisInt.conj_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [EisInt.conj_mul, EisInt.conj_intCast, EisInt.conj_pow, sChar_conj_eq_pow_five g hg h6 u]
      have hpow10 : sChar g hg u ^ 10 = sChar g hg u ^ 4 := by
        by_cases hu : u = 0
        · simp [hu, sChar_zero]
        · rcases sChar_mem_mu6 g hg h6 hu with h | h | h | h | h | h <;> rw [h] <;> decide
      have : (sChar g hg u ^ 5) ^ 2 = sChar g hg u ^ 10 := by ring
      rw [this, hpow10]
    have hsec : (∑ u : K, sChar g hg u ^ 2 * (eta (u + B) : EisInt)) =
        sChar g hg B ^ 5 * jacobi6 g hg := by
      have hre : (∑ u : K, sChar g hg u ^ 2 * (eta (u + B) : EisInt)) =
          ∑ v : K, sChar g hg ((-B) * v) ^ 2 * (eta ((-B) * v + B) : EisInt) :=
        (Fintype.sum_equiv (Equiv.mulLeft₀ (-B) (neg_ne_zero.mpr hB)) _ _ (fun _ => rfl)).symm
      rw [hre, jacobi6, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h1 : (-B) * v + B = B * (1 - v) := by ring
      have h2' : (-B) * v = (-1) * B * v := by ring
      rw [h1, h2', eta_mul, sChar_mul g hg h6, sChar_mul g hg h6, mul_pow, mul_pow,
        sChar_sq_neg_one h2 g hg h6, one_mul]
      push_cast
      rw [← sChar_cube_eq_eta g hg h6 B]
      ring
    rw [hstep1, hstep2, hfirst0, zero_add, hthird, hsec]
  rw [EisInt.add_conj] at hS_eq
  have h1 := congrArg EisInt.a hS_eq
  rw [hS_a, EisInt.intCast_a] at h1
  omega

private lemma jacobi6_norm {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g)
    (h6 : 6 ∣ Fintype.card K - 1) :
    (jacobi6 g hg).norm = (Fintype.card K : ℤ) := by
  have hprod : jacobi6 g hg * (jacobi6 g hg).conj = (Fintype.card K : EisInt) := by
    unfold jacobi6
    rw [EisInt.conj_sum, Finset.sum_mul_sum]
    have hterm :
        (∑ u : K, ∑ v : K,
          (sChar g hg u ^ 2 * (eta (1 - u) : EisInt)) *
            (sChar g hg v ^ 2 * (eta (1 - v) : EisInt)).conj) =
        ∑ v ∈ (Finset.univ : Finset K).erase 0, ∑ u : K,
          sChar g hg u ^ 2 * (sChar g hg v ^ 2).conj * ((eta ((1 - u) * (1 - v)) : ℤ) : EisInt) := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
      have hzero : (∑ u : K, (sChar g hg u ^ 2 * (eta (1 - u) : EisInt)) *
          (sChar g hg 0 ^ 2 * (eta ((1 : K) - 0) : EisInt)).conj) = 0 := by
        simp [sChar_zero, EisInt.conj_zero]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      rw [EisInt.conj_mul, EisInt.conj_intCast, eta_mul]
      push_cast; ring
    rw [hterm]
    have hre :
        (∑ v ∈ (Finset.univ : Finset K).erase 0, ∑ u : K,
          sChar g hg u ^ 2 * (sChar g hg v ^ 2).conj * ((eta ((1 - u) * (1 - v)) : ℤ) : EisInt)) =
        ∑ v ∈ (Finset.univ : Finset K).erase 0, ∑ w : K,
          sChar g hg w ^ 2 * ((eta ((1 - w * v) * (1 - v)) : ℤ) : EisInt) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      rw [← Fintype.sum_equiv (Equiv.mulRight₀ v hv0) _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Equiv.mulRight₀_apply]
      rw [sChar_mul g hg h6 w v, mul_pow, mul_assoc (sChar g hg w ^ 2)]
      have hv1 : sChar g hg v ^ 2 * (sChar g hg v ^ 2).conj = 1 := by
        have hmu : isMu6 (sChar g hg v ^ 2) := by
          rw [sq]
          have := sChar_mem_mu6 g hg h6 hv0
          exact isMu6_mul this this
        exact isMu6_mul_conj hmu
      rw [hv1, mul_one]
    rw [hre, Finset.sum_comm]
    have hinner : ∀ w : K,
        (∑ v ∈ (Finset.univ : Finset K).erase 0,
          sChar g hg w ^ 2 * ((eta ((1 - w * v) * (1 - v)) : ℤ) : EisInt)) =
        if w = 0 then 0
        else if w = 1 then (Fintype.card K : EisInt) - 2
        else -sChar g hg w ^ 5 - sChar g hg w ^ 2 := by
      intro w
      rw [← Finset.mul_sum]
      by_cases hw0 : w = 0
      · simp [hw0, sChar_zero]
      · rw [if_neg hw0]
        by_cases hw1 : w = 1
        · rw [if_pos hw1, hw1, sChar_one g hg h6, one_pow, one_mul]
          have h1mem : (1 : K) ∈ (Finset.univ : Finset K).erase 0 :=
            Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
          rw [← Finset.add_sum_erase _ _ h1mem]
          have ht1 : (eta ((1 - (1 : K) * 1) * (1 - 1)) : EisInt) = 0 := by simp [eta_zero]
          rw [ht1, zero_add]
          have hall1 : (∑ v ∈ ((Finset.univ : Finset K).erase 0).erase 1,
              (eta ((1 - 1 * v) * (1 - v)) : EisInt)) =
              ∑ _v ∈ ((Finset.univ : Finset K).erase 0).erase 1, (1 : EisInt) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
            have h1v : (1 : K) - v ≠ 0 := sub_ne_zero.mpr hv1.symm
            have hsq : (1 - 1 * v) * (1 - v) = (1 - v) ^ 2 := by ring
            rw [hsq, eta_sq_of_ne_zero h1v]; rfl
          rw [hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard2 : (((Finset.univ : Finset K).erase 0).erase 1).card + 2 = Fintype.card K := by
            rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
              Finset.card_univ]
            have hge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
            omega
          have hcast : ((((Finset.univ : Finset K).erase 0).erase 1).card : EisInt) + 2 =
              (Fintype.card K : EisInt) := by
            rw [show (2 : EisInt) = ((2 : ℕ) : EisInt) from rfl, ← Nat.cast_add, hcard2]
          linear_combination hcast
        · rw [if_neg hw1]
          have hfull : (∑ v : K, eta ((1 - w * v) * (1 - v))) = -eta w := by
            have hsh : (∑ v : K, eta ((1 - w * v) * (1 - v))) =
                ∑ t : K, eta ((1 - w * (1 + t)) * (1 - (1 + t))) :=
              (Fintype.sum_equiv (Equiv.addLeft (1 : K)) _ _ (fun _ => rfl)).symm
            rw [hsh, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
            have ht0 : eta ((1 - w * (1 + 0)) * (1 - (1 + 0))) = 0 := by simp [eta_zero]
            rw [ht0, zero_add]
            have hrew : (∑ t ∈ (Finset.univ : Finset K).erase 0,
                eta ((1 - w * (1 + t)) * (1 - (1 + t)))) =
                ∑ t ∈ (Finset.univ : Finset K).erase 0, eta (w + (w - 1) * t⁻¹) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have ht0' : t ≠ 0 := (Finset.mem_erase.mp ht).1
              have hfac : (1 - w * (1 + t)) * (1 - (1 + t)) = t ^ 2 * (w + (w - 1) * t⁻¹) := by
                field_simp [ht0']; ring
              rw [hfac, eta_mul, eta_sq_of_ne_zero ht0', one_mul]
            rw [hrew]
            have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
            have hbij : (∑ t ∈ (Finset.univ : Finset K).erase 0, eta (w + (w - 1) * t⁻¹)) =
                ∑ s ∈ (Finset.univ : Finset K).erase w, eta s := by
              refine Finset.sum_bij (fun t _ => w + (w - 1) * t⁻¹) ?_ ?_ ?_ ?_
              · intro t ht
                have ht0' : t ≠ 0 := (Finset.mem_erase.mp ht).1
                rw [Finset.mem_erase]
                refine ⟨fun heq => mul_ne_zero hw1' (inv_ne_zero ht0') (by linear_combination heq),
                  Finset.mem_univ _⟩
              · intro t1 _ t2 _ heq
                exact inv_injective (mul_left_cancel₀ hw1' (by linear_combination heq))
              · intro s hs
                have hsw' : s - w ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1
                refine ⟨(w - 1) / (s - w),
                  Finset.mem_erase.mpr ⟨div_ne_zero hw1' hsw', Finset.mem_univ _⟩,
                  by field_simp [hw1', hsw']; ring⟩
              · intro _ _; rfl
            rw [hbij]
            have htot := sum_eta_eq_zero h2
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at htot
            omega
          have hsub0 : (∑ v ∈ (Finset.univ : Finset K).erase 0,
              eta ((1 - w * v) * (1 - v))) = -eta w - 1 := by
            have := Finset.add_sum_erase (Finset.univ : Finset K)
              (fun v => eta ((1 - w * v) * (1 - v))) (Finset.mem_univ 0)
            have h0 : eta ((1 - w * 0) * (1 - 0)) = 1 := by simp [eta_one]
            rw [h0, hfull] at this; omega
          have hcast : (∑ v ∈ (Finset.univ : Finset K).erase 0,
              (eta ((1 - w * v) * (1 - v)) : EisInt)) = -(eta w : EisInt) - 1 := by
            have : (∑ v ∈ (Finset.univ : Finset K).erase 0,
                (eta ((1 - w * v) * (1 - v)) : EisInt)) =
                ((∑ v ∈ (Finset.univ : Finset K).erase 0,
                  eta ((1 - w * v) * (1 - v)) : ℤ) : EisInt) := by push_cast; rfl
            rw [this, hsub0]; push_cast; rfl
          rw [hcast, ← sChar_cube_eq_eta g hg h6 w]
          ring
    rw [Finset.sum_congr rfl fun w _ => hinner w]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), if_pos rfl, zero_add]
    have h1mem : (1 : K) ∈ (Finset.univ : Finset K).erase 0 :=
      Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩
    rw [← Finset.add_sum_erase _ _ h1mem, if_neg one_ne_zero, if_pos rfl]
    have hrest : (∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1,
        if w = 0 then (0 : EisInt)
        else if w = 1 then (Fintype.card K : EisInt) - 2
        else -sChar g hg w ^ 5 - sChar g hg w ^ 2) =
        ∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1,
          (-sChar g hg w ^ 5 - sChar g hg w ^ 2) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw1 : w ≠ 1 := (Finset.mem_erase.mp hw).1
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [if_neg hw0, if_neg hw1]
    rw [hrest]
    have hsum2 : (∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1, sChar g hg w ^ 2) = -1 := by
      have htot := sum_sChar_pow_eq_zero g hg h6 (k := 2) (by decide)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), sChar_zero,
        zero_pow (by decide), zero_add, ← Finset.add_sum_erase _ _ h1mem,
        sChar_one g hg h6, one_pow] at htot
      linear_combination htot
    have hsum5 : (∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1, sChar g hg w ^ 5) = -1 := by
      have htot := sum_sChar_pow_eq_zero g hg h6 (k := 5) (by decide)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), sChar_zero,
        zero_pow (by decide), zero_add, ← Finset.add_sum_erase _ _ h1mem,
        sChar_one g hg h6, one_pow] at htot
      linear_combination htot
    have hsub : (∑ w ∈ ((Finset.univ : Finset K).erase 0).erase 1,
        (-sChar g hg w ^ 5 - sChar g hg w ^ 2)) = 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsum5, hsum2]; ring
    rw [hsub]; ring
  rw [EisInt.mul_conj] at hprod
  have := congrArg EisInt.a hprod
  simpa [EisInt.intCast_a, EisInt.natCast_a] using this

end SexticChar

section HasseModP

private lemma eta_cast_eq_pow {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (c : K) :
    (eta c : K) = c ^ ((Fintype.card K - 1) / 2) := by
  have heven : 2 ∣ Fintype.card K - 1 := by
    have hne1 : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
    set neg1 : Kˣ := Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero)
    have hord2 : orderOf neg1 = 2 := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨by ext; simp [neg1], fun m hm2 hm0 => ?_⟩
      have hm1 : m = 1 := by omega
      subst hm1
      intro h1; exact hne1 (by simpa [neg1] using congrArg Units.val h1)
    have hdvd : 2 ∣ Fintype.card Kˣ := hord2 ▸ orderOf_dvd_card
    rwa [Fintype.card_units] at hdvd
  set h : ℕ := (Fintype.card K - 1) / 2
  have hh2 : 2 * h = Fintype.card K - 1 := Nat.mul_div_cancel' heven
  have hh_pos : 0 < h := by
    have hge3 : 3 ≤ Fintype.card K := by
      have h01 : (0 : K) ≠ 1 := zero_ne_one
      have h0m1 : (0 : K) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
      have h1m1 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
      have hcard3 : ({0, 1, -1} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h0m1]),
          Finset.card_insert_of_notMem (by simp [h1m1]), Finset.card_singleton]
      have := Finset.card_le_card (Finset.subset_univ ({0, 1, -1} : Finset K))
      rw [hcard3, Finset.card_univ] at this; exact this
    omega
  by_cases hc : c = 0
  · subst hc; rw [eta_zero, Int.cast_zero, zero_pow hh_pos.ne']
  · have hcyc : IsCyclic Kˣ := inferInstance
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = Fintype.card K - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hg_h : ((g ^ h : Kˣ) : K) = -1 := by
      have hsq : ((g ^ h : Kˣ) : K) ^ 2 = 1 := by
        have : (g ^ h) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hh2, ← hord, pow_orderOf_eq_one]
        simpa using congrArg Units.val this
      have hne1 : ((g ^ h : Kˣ) : K) ≠ 1 := by
        intro h1
        have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext h1 : g ^ h = 1)
        have := Nat.le_of_dvd hh_pos hdvd; omega
      rcases mul_eq_zero.mp (by linear_combination hsq : (((g ^ h : Kˣ) : K) - 1) * (((g ^ h : Kˣ) : K) + 1) = 0) with h1 | h2'
      · exact absurd (by linear_combination h1) hne1
      · linear_combination h2'
    obtain ⟨a, ha⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 c hc)
    have hc' : c = ((g ^ a : Kˣ) : K) := (congrArg Units.val ha).symm
    have hpow : c ^ h = (-1 : K) ^ a := by
      rw [hc', ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm a h, pow_mul,
        Units.val_pow_eq_pow_val, hg_h]
    have hsq_iff : IsSquare c ↔ Even a := by
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => hc (by simpa [h0] using hr)
        obtain ⟨b, hb⟩ := exists_nat_pow_eq_of_generator g hg (Units.mk0 r hr0)
        have heq : g ^ a = g ^ (2 * b) := by
          ext; rw [← hc', hr, mul_comm 2 b, pow_mul, pow_two]
          simpa using congrArg (fun u : Kˣ => (u : K) * (u : K)) hb.symm
        have hdiff : g ^ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) = 1 := by
          rw [zpow_sub, zpow_natCast, zpow_natCast, heq, mul_inv_cancel]
        have hdvd : (orderOf g : ℤ) ∣ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) :=
          orderOf_dvd_iff_zpow_eq_one.mpr hdiff
        have h2dvd : (2 : ℤ) ∣ ((a : ℤ) - ((2 * b : ℕ) : ℤ)) :=
          dvd_trans (by exact_mod_cast (hord ▸ heven)) hdvd
        push_cast at h2dvd
        rw [Nat.even_iff]; omega
      · rintro ⟨b, hb⟩
        refine ⟨((g ^ b : Kˣ) : K), ?_⟩
        rw [hc', hb, pow_add]; rfl
    simp only [eta, hc, ↓reduceIte]
    rw [hpow]
    by_cases hev : Even a
    · rw [if_pos (hsq_iff.mpr hev), hev.neg_one_pow]; simp
    · rw [if_neg (mt hsq_iff.mp hev), (Nat.not_even_iff_odd.mp hev).neg_one_pow]; simp

private lemma sum_pow_finite_field {K : Type} [Field K] [Fintype K]
    {p m : ℕ} [CharP K p] (hp : Nat.Prime p) (hcard : Fintype.card K = p ^ (m + 1)) (k : ℕ) :
    (∑ x : K, x ^ k) = if 0 < k ∧ (Fintype.card K - 1) ∣ k then (-1 : K) else 0 := by
  have hcard_zero : (Fintype.card K : K) = 0 := by
    rw [hcard, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (Nat.succ_ne_zero m)]
  by_cases hk0 : k = 0
  · subst hk0; simp [hcard_zero]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hdvd : (Fintype.card K - 1) ∣ k
    · rw [if_pos ⟨hk_pos, hdvd⟩]
      have hsum : (∑ x : K, x ^ k) = ∑ x ∈ (Finset.univ : Finset K).erase 0, (1 : K) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), zero_pow hk0, zero_add]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        obtain ⟨r, hr⟩ := hdvd
        rw [hr, pow_mul]
        have hu : (Units.mk0 x hx0) ^ (Fintype.card K - 1) = 1 := by
          rw [← Fintype.card_units]; exact pow_card_eq_one
        have : x ^ (Fintype.card K - 1) = 1 := by simpa using congrArg Units.val hu
        rw [this, one_pow]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, hcard_zero, Nat.cast_one, zero_sub]
    · rw [if_neg (fun h => hdvd h.2)]
      have hcyc : IsCyclic Kˣ := inferInstance
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      have hord : orderOf g = Fintype.card K - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hgk_ne : ((g : K) ^ k) ≠ 1 := by
        intro h1
        exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1) : g ^ k = 1))
      have hshift : (∑ x : K, x ^ k) = ∑ x : K, ((g : K) * x) ^ k :=
        (Fintype.sum_equiv (Equiv.mulLeft₀ (g : K) g.ne_zero) _ _ (fun _ => rfl)).symm
      have hmul : (∑ x : K, ((g : K) * x) ^ k) = (g : K) ^ k * ∑ x : K, x ^ k := by
        calc _ = ∑ x : K, (g : K) ^ k * x ^ k := Finset.sum_congr rfl fun x _ => mul_pow _ _ _
          _ = (g : K) ^ k * ∑ x : K, x ^ k := (Finset.mul_sum _ _ _).symm
      exact (mul_eq_zero.mp (by linear_combination hmul.symm.trans hshift.symm :
        ((g : K) ^ k - 1) * ∑ x : K, x ^ k = 0)).resolve_left (sub_ne_zero.mpr hgk_ne)

private lemma sum_eval_eq_neg_coeff {K : Type} [Field K] [Fintype K]
    {p m : ℕ} [CharP K p] (hp : Nat.Prime p) (hcard : Fintype.card K = p ^ (m + 1))
    (P : K[X]) (hdeg : P.natDegree < 2 * (Fintype.card K - 1)) :
    (∑ x : K, P.eval x) = -P.coeff (Fintype.card K - 1) := by
  have h1 : (∑ x : K, P.eval x) =
      ∑ k ∈ Finset.range (2 * (Fintype.card K - 1)), P.coeff k * ∑ x : K, x ^ k := by
    calc _ = ∑ x : K, ∑ k ∈ Finset.range (2 * (Fintype.card K - 1)), P.coeff k * x ^ k :=
          Finset.sum_congr rfl fun x _ => Polynomial.eval_eq_sum_range' hdeg x
      _ = ∑ k ∈ Finset.range (2 * (Fintype.card K - 1)), ∑ x : K, P.coeff k * x ^ k :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have hq_pos : 0 < Fintype.card K - 1 := by
    have : 2 ≤ Fintype.card K := by
      rw [hcard]; exact le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero m) p)
    omega
  rw [Finset.sum_eq_single (Fintype.card K - 1)]
  · rw [sum_pow_finite_field hp hcard, if_pos ⟨hq_pos, dvd_refl _⟩]; ring
  · intro k hk hkne
    rw [sum_pow_finite_field hp hcard]
    have hnot : ¬ (0 < k ∧ (Fintype.card K - 1) ∣ k) := by
      rintro ⟨hk0, ⟨r, hr⟩⟩
      have hklt : k < 2 * (Fintype.card K - 1) := Finset.mem_range.mp hk
      have hr1 : r = 1 := by nlinarith
      exact hkne (by rw [hr, hr1, mul_one])
    rw [if_neg hnot, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma poly3_coeff_p_sub_one_base {K : Type} [Field K]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hp3 : p % 3 = 1) :
    (((X ^ 3 + 1 : K[X]) ^ ((p - 1) / 2)).coeff (p - 1)) ≠ 0 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  set n : ℕ := (p - 1) / 2
  set k : ℕ := (p - 1) / 3
  have hbin : ((X ^ 3 + 1 : K[X]) ^ n) =
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : K) • (X ^ (3 * j) : K[X])) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← pow_mul, Polynomial.smul_eq_C_mul, mul_comm, Polynomial.C_eq_natCast]
  rw [hbin, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [Polynomial.coeff_smul, smul_eq_mul]
    have h3k : 3 * k = p - 1 := by omega
    rw [h3k, Polynomial.coeff_X_pow_self, mul_one]
    intro h0
    have hdvd : p ∣ n.choose k := (CharP.cast_eq_zero_iff K p (n.choose k)).mp h0
    have hcop : p.Coprime (n.choose k) := hp.coprime_choose_of_lt (by omega) (by omega)
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl p) hdvd
      rwa [hcop] at this
    exact hp.not_dvd_one h1
  · intro j _ hjk
    rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma poly3_coeff_base_deg {K : Type} [Field K] (p d : ℕ)
    (hsupp : (((X ^ 3 + 1 : K[X]) ^ ((p - 1) / 2)).coeff d) ≠ 0) :
    d ≤ 3 * ((p - 1) / 2) := by
  by_contra hgt
  push Not at hgt
  have hdeg_le : ((X ^ 3 + 1 : K[X]) ^ ((p - 1) / 2)).natDegree ≤ 3 * ((p - 1) / 2) := by
    calc ((X ^ 3 + 1 : K[X]) ^ ((p - 1) / 2)).natDegree
        ≤ ((p - 1) / 2) * (X ^ 3 + 1 : K[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ ((p - 1) / 2) * 3 := by
          gcongr
          calc (X ^ 3 + 1 : K[X]).natDegree
              ≤ max (X ^ 3 : K[X]).natDegree (1 : K[X]).natDegree := Polynomial.natDegree_add_le _ _
            _ ≤ 3 := by simp [Polynomial.natDegree_X_pow_le]
      _ = 3 * ((p - 1) / 2) := by ring
  exact hsupp (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hgt))

private lemma poly3_coeff_q_sub_one_ne_zero {K : Type} [Field K]
    {p : ℕ} [CharP K p] (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hp3 : p % 3 = 1) :
    ∀ m : ℕ, (((X ^ 3 + 1 : K[X]) ^ ((p ^ (m + 1) - 1) / 2)).coeff (p ^ (m + 1) - 1)) ≠ 0 := by
  intro m
  induction m with
  | zero =>
    simpa using poly3_coeff_p_sub_one_base (K := K) hp hp5 hp3
  | succ k ih =>
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hpow_odd : ∀ r : ℕ, p ^ r % 2 = 1 := fun r =>
      Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow)
    have hpow_pos : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpow_pos2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    have hmul_eq : p ^ (k + 2) - 1 = (p - 1) + p * (p ^ (k + 1) - 1) := by
      zify [hpow_pos2, hp.pos, hpow_pos]
      ring
    have hexp : (p ^ (k + 2) - 1) / 2 = (p - 1) / 2 + p * ((p ^ (k + 1) - 1) / 2) := by
      have h1 : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' (by omega)
      have h2 : 2 * ((p ^ (k + 1) - 1) / 2) = p ^ (k + 1) - 1 :=
        Nat.mul_div_cancel' (by have := hpow_odd (k + 1); omega)
      have h3 : 2 * ((p ^ (k + 2) - 1) / 2) = p ^ (k + 2) - 1 :=
        Nat.mul_div_cancel' (by have := hpow_odd (k + 2); omega)
      have h2eq : 2 * ((p ^ (k + 2) - 1) / 2) = 2 * ((p - 1) / 2 + p * ((p ^ (k + 1) - 1) / 2)) := by
        calc 2 * ((p ^ (k + 2) - 1) / 2) = p ^ (k + 2) - 1 := h3
          _ = (p - 1) + p * (p ^ (k + 1) - 1) := hmul_eq
          _ = 2 * ((p - 1) / 2) + p * (2 * ((p ^ (k + 1) - 1) / 2)) := by rw [h1, h2]
          _ = 2 * ((p - 1) / 2 + p * ((p ^ (k + 1) - 1) / 2)) := by ring
      omega
    set F0 : K[X] := (X ^ 3 + 1 : K[X]) ^ ((p - 1) / 2)
    set Fk : K[X] := (X ^ 3 + 1 : K[X]) ^ ((p ^ (k + 1) - 1) / 2)
    have hsplit : (X ^ 3 + 1 : K[X]) ^ ((p ^ (k + 2) - 1) / 2) = F0 * Fk ^ p := by
      rw [hexp, pow_add, pow_mul']
    rw [hsplit, Polynomial.coeff_mul]
    have hFkp_coeff : ∀ r : ℕ, (Fk ^ p).coeff r =
        if p ∣ r then (Fk.coeff (r / p)) ^ p else 0 := by
      have : Fact p.Prime := ⟨hp⟩
      intro r
      rw [← Polynomial.map_frobenius_expand (R := K) (p := p) Fk, Polynomial.coeff_map,
        Polynomial.coeff_expand hp.pos]
      split_ifs
      · rfl
      · simp
    rw [Finset.sum_eq_single (p - 1, p * (p ^ (k + 1) - 1))]
    · rw [hFkp_coeff, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp.pos]
      exact mul_ne_zero (poly3_coeff_p_sub_one_base (K := K) hp hp5 hp3) (pow_ne_zero p ih)
    · intro ⟨d, r⟩ hdr hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hdr
      change d + r = p ^ (k + 2) - 1 at hdr
      rw [hFkp_coeff]
      by_cases hr : p ∣ r
      · rw [if_pos hr]
        by_cases hFd : F0.coeff d = 0
        · rw [hFd, zero_mul]
        · exfalso
          have hsupp := poly3_coeff_base_deg p d hFd
          obtain ⟨q, rfl⟩ := hr
          have hpdvd : p ∣ d + 1 := by
            have htot : d + p * q + 1 = p ^ (k + 2) := by omega
            have h1 : p ∣ p ^ (k + 2) := dvd_pow_self p (by omega)
            rw [← htot] at h1
            have : d + p * q + 1 = (d + 1) + p * q := by omega
            rw [this] at h1
            exact (Nat.dvd_add_left (dvd_mul_right p q)).mp h1
          have hd_eq : d = p - 1 := by
            obtain ⟨c, hc⟩ := hpdvd
            have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; omega
            have hcle : c ≤ 1 := by
              by_contra hgt
              have h2c : 2 ≤ c := by omega
              have : 2 * p ≤ p * c := by nlinarith
              omega
            have hc1 : c = 1 := by omega
            rw [hc1, mul_one] at hc
            omega
          apply hne
          refine Prod.ext hd_eq ?_
          omega
      · rw [if_neg hr, mul_zero]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr hmul_eq.symm) hnot

private lemma not_dvd_trace_zero_one_of_mod_three_eq_one {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p m : ℕ} [CharP K p] (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hp3 : p % 3 = 1)
    (hcard : Fintype.card K = p ^ (m + 1)) :
    ¬ ((p : ℤ) ∣
      ((Fintype.card K : ℤ) -
        (((Finset.univ : Finset (K × K)).filter
          (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (1 : K))).card : ℤ))) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp5
  intro hdvd
  have hcast0 : ((((Fintype.card K : ℤ) -
      (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + (1 : K))).card : ℤ)) : ℤ) : K) = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  rw [trace_0B_eq_neg_sum_eta h2 1] at hcast0
  have hsum0 : (∑ x : K, (eta (x ^ 3 + 1) : K)) = 0 := by
    have : ((- ∑ x : K, eta (x ^ 3 + 1) : ℤ) : K) = - ∑ x : K, (eta (x ^ 3 + 1) : K) := by
      push_cast; rfl
    rw [this] at hcast0
    exact neg_eq_zero.mp hcast0
  set P : K[X] := (X ^ 3 + 1 : K[X]) ^ ((Fintype.card K - 1) / 2)
  have heval : (∑ x : K, P.eval x) = 0 := by
    rw [← hsum0]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [eta_cast_eq_pow h2]
    simp [P]
  have hdeg : P.natDegree < 2 * (Fintype.card K - 1) := by
    have hq_ge5 : 5 ≤ Fintype.card K := by
      rw [hcard]; exact le_trans hp5 (Nat.le_self_pow (Nat.succ_ne_zero m) p)
    have hle : P.natDegree ≤ ((Fintype.card K - 1) / 2) * 3 := by
      calc P.natDegree ≤ ((Fintype.card K - 1) / 2) * (X ^ 3 + 1 : K[X]).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ ((Fintype.card K - 1) / 2) * 3 := by
            gcongr
            calc (X ^ 3 + 1 : K[X]).natDegree
                ≤ max (X ^ 3 : K[X]).natDegree (1 : K[X]).natDegree := Polynomial.natDegree_add_le _ _
              _ ≤ 3 := by simp [Polynomial.natDegree_X_pow_le]
    omega
  rw [sum_eval_eq_neg_coeff hp hcard P hdeg] at heval
  have hc0 : P.coeff (Fintype.card K - 1) = 0 := neg_eq_zero.mp heval
  dsimp [P] at hc0
  rw [hcard] at hc0
  exact poly3_coeff_q_sub_one_ne_zero (K := K) hp hp5 hp3 m hc0

private lemma prime_dvd_eis_of_mod_three_eq_two {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 2) {u v : ℤ} (hdvd : (p : ℤ) ∣ u ^ 2 + 3 * v ^ 2) :
    (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 : ((u : ZMod p) ^ 2 + 3 * (v : ZMod p) ^ 2) = 0 := by
    have : ((u ^ 2 + 3 * v ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    simpa using this
  by_cases hv : (v : ZMod p) = 0
  · have hpv : (p : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv
    rw [hv, zero_pow (by decide), mul_zero, add_zero] at h0
    have hu : (u : ZMod p) = 0 := sq_eq_zero_iff.mp h0
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu, hpv⟩
  · exfalso
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h2'
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2')
      have := Nat.le_of_dvd (by omega) hd; omega
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h3'
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3')
      have := Nat.le_of_dvd (by omega) hd; omega
    set r : ZMod p := (u : ZMod p) / (v : ZMod p)
    have hr2 : r ^ 2 = -3 := by
      dsimp [r]; field_simp [hv]; linear_combination h0
    set w : ZMod p := (-1 + r) / 2
    have hw_poly : w ^ 2 + w + 1 = 0 := by
      dsimp [w]; field_simp [h2]; linear_combination hr2
    have hw3 : w ^ 3 = 1 := by
      have : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
      rw [hw_poly, mul_zero] at this
      linear_combination this
    have hw0 : w ≠ 0 := fun h0' => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [h0'] using hw3.symm)
    have hw1 : w ≠ 1 := by
      intro h1
      rw [h1] at hw_poly
      have : (3 : ZMod p) = 0 := by linear_combination hw_poly
      exact h3 this
    set uw : (ZMod p)ˣ := Units.mk0 w hw0
    have huw3 : uw ^ 3 = 1 := Units.ext (by simpa [uw] using hw3)
    have hord : orderOf uw = 3 := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨huw3, fun k hk3 hk0 => ?_⟩
      interval_cases k
      · intro h1; exact hw1 (by simpa [uw] using congrArg Units.val h1)
      · intro h2'
        have h1 : uw = 1 := by
          calc uw = 1 * uw := (one_mul uw).symm
            _ = uw ^ 2 * uw := by rw [h2']
            _ = uw ^ 3 := by rw [← pow_succ]
            _ = 1 := huw3
        exact hw1 (by simpa [uw] using congrArg Units.val h1)
    have hdvd3 : 3 ∣ Fintype.card (ZMod p)ˣ := hord ▸ orderOf_dvd_card
    rw [Fintype.card_units, ZMod.card] at hdvd3
    omega

end HasseModP

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2

open OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2 Classical in
theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2
  intro p hp hp5 m K _ _ hcard t htsq htndvd
  letI := Classical.decEq K
  have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
  haveI : CharP K p := charP_of_card hp_nat hcard
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_charP hp5
  have ht0 : t ≠ 0 := fun h => htndvd (by rw [h]; exact dvd_zero _)
  have hq_odd : p ^ (m + 1) % 2 = 1 := Nat.odd_iff.mp ((hp_nat.odd_of_ne_two (by omega)).pow)
  have hp3_ne0 : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp_nat).mp hd with h | h <;> omega
  by_cases h3dvd : 3 ∣ p ^ (m + 1) - 1
  · have h6dvd : 6 ∣ p ^ (m + 1) - 1 := by omega
    have h6dvdK : 6 ∣ Fintype.card K - 1 := hcard ▸ h6dvd
    have hcyc : IsCyclic Kˣ := inferInstance
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    set J : EisInt := jacobi6 g hg
    have hJnorm : J.norm = (p ^ (m + 1) : ℤ) := by
      have := jacobi6_norm h2 g hg h6dvdK
      rw [hcard] at this
      exact_mod_cast this
    by_cases hp3 : p % 3 = 2
    · have hndvd_rhs : ¬ ∃ g0 : ℕ, 0 < g0 ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 3 * (g0 : ℤ) ^ 2 := by
        rintro ⟨g0, _, hdg⟩
        have hpd : (p : ℤ) ∣ t ^ 2 + 3 * (g0 : ℤ) ^ 2 := by
          have : t ^ 2 + 3 * (g0 : ℤ) ^ 2 = 4 * (p ^ (m + 1) : ℤ) := by linarith
          rw [this]; exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m)) 4
        exact htndvd (prime_dvd_eis_of_mod_three_eq_two hp_nat hp5 hp3 hpd).1
      rw [if_neg hndvd_rhs]
      have h4J := EisInt.four_mul_norm J
      have hpdJ : (p : ℤ) ∣ J.trace ^ 2 + 3 * J.b ^ 2 := by
        rw [← h4J, hJnorm]; exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m)) 4
      have ⟨hpJt, hpJb⟩ := prime_dvd_eis_of_mod_three_eq_two hp_nat hp5 hp3 hpdJ
      have hpJa : (p : ℤ) ∣ J.a := by
        have h2a : (p : ℤ) ∣ 2 * J.a := by
          have : 2 * J.a = J.trace + J.b := by dsimp [EisInt.trace]; ring
          rw [this]; exact dvd_add hpJt hpJb
        have hcop : IsCoprime (p : ℤ) 2 := by
          have : Nat.Coprime p 2 := hp_nat.coprime_iff_not_dvd.mpr (by
            intro h2p; rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h2p with h | h <;> omega)
          exact_mod_cast this.isCoprime
        exact hcop.dvd_of_dvd_mul_left h2a
      have hemp : (Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧
          (p ^ (m + 1) : ℤ) -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro B _ ⟨hB, htr⟩
        have htr' := wTrace_0B_via_jacobi h2 g hg h6dvdK hB
        rw [hcard] at htr'
        have htr'' : t = -(sChar g hg B ^ 5 * J).trace := by rw [← htr]; simpa using htr'
        apply htndvd
        rw [htr'']
        set w := sChar g hg B ^ 5
        have htr_w : (w * J).trace =
            2 * (w.a * J.a - w.b * J.b) - (w.a * J.b + w.b * J.a - w.b * J.b) := rfl
        rw [htr_w]
        exact dvd_neg.mpr (dvd_sub
          (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hpJa _) (dvd_mul_of_dvd_right hpJb _)) _)
          (dvd_sub (dvd_add (dvd_mul_of_dvd_right hpJb _) (dvd_mul_of_dvd_right hpJa _))
            (dvd_mul_of_dvd_right hpJb _)))
      rw [hemp, Finset.card_empty, mul_zero]
    · have hp1 : p % 3 = 1 := by omega
      have hndvd_tr1 := not_dvd_trace_zero_one_of_mod_three_eq_one (K := K) hp_nat hp5 hp1 hcard
      have hp_ndvd_J : ¬ ((p : EisInt) ∣ J) := by
        rintro ⟨c, hc⟩
        apply hndvd_tr1
        dsimp only [J] at hc
        rw [wTrace_0B_via_jacobi h2 g hg h6dvdK one_ne_zero, sChar_one g hg h6dvdK, one_pow,
          one_mul, hc]
        have htr : ((p : EisInt) * c).trace = (p : ℤ) * c.trace := by
          dsimp [EisInt.trace, EisInt.mul_a, EisInt.mul_b, EisInt.natCast_a, EisInt.natCast_b]; ring
        rw [htr]
        exact ⟨-c.trace, by ring⟩
      have hnot_self_conj : ¬ ∃ u : EisInt, isMu6 u ∧ J = u * J.conj :=
        (EisInt.prime_pow_unique hp_nat hp5 m hJnorm hJnorm hp_ndvd_J hp_ndvd_J).2
      have hdistinct : ∀ w1 w2 : EisInt, isMu6 w1 → isMu6 w2 →
          -(w1 * J).trace = -(w2 * J).trace → w1 = w2 := by
        intro w1 w2 hw1 hw2 hteq
        have htr : (w1 * J).trace = (w2 * J).trace := by omega
        set z1 := w1 * J
        set z2 := w2 * J
        have hsum : z1 + z1.conj = z2 + z2.conj := by
          rw [EisInt.add_conj, EisInt.add_conj, htr]
        have hprod : z1 * z1.conj = z2 * z2.conj := by
          rw [EisInt.mul_conj, EisInt.mul_conj, EisInt.norm_mul, EisInt.norm_mul,
            (EisInt.norm_eq_one_iff_isMu6 w1).mpr hw1, (EisInt.norm_eq_one_iff_isMu6 w2).mpr hw2]
        have hfac : (z1 - z2) * (z1 - z2.conj) = 0 := by
          calc (z1 - z2) * (z1 - z2.conj) = z1 * z1 - z1 * (z2 + z2.conj) + z2 * z2.conj := by ring
            _ = z1 * z1 - z1 * (z1 + z1.conj) + z1 * z1.conj := by rw [← hsum, ← hprod]
            _ = 0 := by ring
        have hJ0 : J ≠ 0 := by
          intro h0
          have hJn0 : J.norm = 0 := by rw [h0]; rfl
          have : (0 : ℤ) < (p ^ (m + 1) : ℤ) := by positivity
          omega
        rcases (EisInt.mul_eq_zero_iff _ _).mp hfac with h1 | h2'
        · have heq : w1 * J = w2 * J := by linear_combination h1
          exact EisInt.mul_left_cancel hJ0 (show J * w1 = J * w2 by rw [mul_comm J w1, mul_comm J w2]; exact heq)
        · exfalso
          have heq : w1 * J = w2.conj * J.conj := by
            have : z1 = z2.conj := by linear_combination h2'
            simpa [z1, z2, EisInt.conj_mul] using this
          apply hnot_self_conj
          refine ⟨w1.conj * w2.conj, isMu6_mul (isMu6_conj hw1) (isMu6_conj hw2), ?_⟩
          calc J = (w1 * w1.conj) * J := by rw [isMu6_mul_conj hw1, one_mul]
            _ = w1.conj * (w1 * J) := by ring
            _ = w1.conj * (w2.conj * J.conj) := by rw [heq]
            _ = (w1.conj * w2.conj) * J.conj := by ring
      by_cases hex : ∃ g0 : ℕ, 0 < g0 ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 3 * (g0 : ℤ) ^ 2
      · rw [if_pos hex]
        obtain ⟨g0, _, hdg⟩ := hex
        have hpar : (2 : ℤ) ∣ (-t + (g0 : ℤ)) := by
          have hsq_par : (-t + (g0 : ℤ)) * (-t - (g0 : ℤ)) = t ^ 2 - (g0 : ℤ) ^ 2 := by ring
          have h2dvd : (2 : ℤ) ∣ t ^ 2 + 3 * (g0 : ℤ) ^ 2 := by
            have : t ^ 2 + 3 * (g0 : ℤ) ^ 2 = 4 * (p ^ (m + 1) : ℤ) := by linarith
            rw [this]; exact ⟨2 * (p ^ (m + 1) : ℤ), by ring⟩
          have h2diff : (2 : ℤ) ∣ (-t + (g0 : ℤ)) ^ 2 := by
            have : (-t + (g0 : ℤ)) ^ 2 = (t ^ 2 + 3 * (g0 : ℤ) ^ 2) - 2 * (t * (g0 : ℤ) + (g0 : ℤ) ^ 2) := by ring
            rw [this]; exact dvd_sub h2dvd (dvd_mul_right 2 _)
          exact Int.prime_two.dvd_of_dvd_pow h2diff
        obtain ⟨a0, ha0⟩ := hpar
        set α : EisInt := ⟨a0, (g0 : ℤ)⟩
        have hα_tr : α.trace = -t := by dsimp [α, EisInt.trace]; linarith
        have hα_norm : α.norm = (p ^ (m + 1) : ℤ) := by
          have h4 := EisInt.four_mul_norm α
          rw [hα_tr] at h4
          dsimp [α] at h4
          linarith
        have hα_ndvd : ¬ ((p : EisInt) ∣ α) := by
          rintro ⟨c, hc⟩
          have htr := congrArg EisInt.trace hc
          have htrp : ((p : EisInt) * c).trace = (p : ℤ) * c.trace := by
            dsimp [EisInt.trace, EisInt.mul_a, EisInt.mul_b, EisInt.natCast_a, EisInt.natCast_b]; ring
          rw [hα_tr, htrp] at htr
          exact htndvd ⟨-c.trace, by linarith⟩
        obtain ⟨w0, hw0_mu, hw0_eq⟩ :=
          (EisInt.prime_pow_unique hp_nat hp5 m hα_norm hJnorm hα_ndvd hp_ndvd_J).1
        have hex_w : ∃ w : EisInt, isMu6 w ∧ -(w * J).trace = t := by
          rcases hw0_eq with h1 | h2'
          · refine ⟨w0, hw0_mu, ?_⟩
            rw [← h1, hα_tr, neg_neg]
          · refine ⟨w0.conj, isMu6_conj hw0_mu, ?_⟩
            have : (w0.conj * J).trace = (w0 * J.conj).trace := by
              rw [← EisInt.trace_conj (w0.conj * J), EisInt.conj_mul, EisInt.conj_conj]
            rw [this, ← h2', hα_tr, neg_neg]
        obtain ⟨w, hw_mu, hwt⟩ := hex_w
        have hfilt_eq :
            (Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧
              (p ^ (m + 1) : ℤ) -
                (((Finset.univ : Finset (K × K)).filter
                  (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) = t) =
            (Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧ sChar g hg B = w.conj) := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hB, htr⟩
            refine ⟨hB, ?_⟩
            have htr' := wTrace_0B_via_jacobi h2 g hg h6dvdK hB
            rw [hcard] at htr'
            have htr'' : -(sChar g hg B ^ 5 * J).trace = t := by rw [← htr]; simpa using htr'.symm
            have hmu5 : isMu6 (sChar g hg B ^ 5) := by
              rw [← sChar_conj_eq_pow_five g hg h6dvdK B]
              exact isMu6_conj (sChar_mem_mu6 g hg h6dvdK hB)
            have heq : sChar g hg B ^ 5 = w := hdistinct _ _ hmu5 hw_mu (htr''.trans hwt.symm)
            rw [← sChar_conj_eq_pow_five g hg h6dvdK B] at heq
            have := congrArg EisInt.conj heq
            rwa [EisInt.conj_conj] at this
          · rintro ⟨hB, hsB⟩
            refine ⟨hB, ?_⟩
            have htr' := wTrace_0B_via_jacobi h2 g hg h6dvdK hB
            rw [hcard] at htr'
            rw [← sChar_conj_eq_pow_five g hg h6dvdK B, hsB, EisInt.conj_conj, hwt] at htr'
            simpa using htr'
        rw [hfilt_eq]
        have := card_sChar_fiber g hg h6dvdK (isMu6_conj hw_mu)
        rwa [hcard] at this
      · rw [if_neg hex]
        have hemp : (Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧
            (p ^ (m + 1) : ℤ) -
              (((Finset.univ : Finset (K × K)).filter
                (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) = t) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro B _ ⟨hB, htr⟩
          have htr' := wTrace_0B_via_jacobi h2 g hg h6dvdK hB
          rw [hcard] at htr'
          set z : EisInt := sChar g hg B ^ 5 * J
          have htr'' : t = -z.trace := by rw [← htr]; simpa using htr'
          have hzn : z.norm = (p ^ (m + 1) : ℤ) := by
            dsimp [z]
            rw [EisInt.norm_mul, ← sChar_conj_eq_pow_five g hg h6dvdK B, EisInt.norm_conj,
              (EisInt.norm_eq_one_iff_isMu6 _).mpr (sChar_mem_mu6 g hg h6dvdK hB), one_mul, hJnorm]
          have h4z := EisInt.four_mul_norm z
          rw [hzn] at h4z
          have hzb_ne : z.b ≠ 0 := by
            intro hb0
            have hsq : t ^ 2 = 4 * (p ^ (m + 1) : ℤ) := by rw [htr'']; nlinarith
            have hpt : (p : ℤ) ∣ t :=
              (Nat.prime_iff_prime_int.mp hp_nat).dvd_of_dvd_pow
                (by rw [hsq]; exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m)) 4)
            exact htndvd hpt
          apply hex
          refine ⟨z.b.natAbs, Int.natAbs_pos.mpr hzb_ne, ?_⟩
          have hna : ((z.b.natAbs : ℤ)) ^ 2 = z.b ^ 2 := by rw [sq, sq, Int.natAbs_mul_self']
          rw [hna, htr'']; linarith
        rw [hemp, Finset.card_empty, mul_zero]
  · -- Case ¬ 3 ∣ p^(m+1) - 1 (so q % 3 = 2)
    have hq2 : p ^ (m + 1) % 3 = 2 := by
      have hne0 : p ^ (m + 1) % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p ^ (m + 1) := Nat.dvd_of_mod_eq_zero h0
        have : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) this
        rcases (Nat.dvd_prime hp_nat).mp this with h | h <;> omega
      omega
    have hndvd_rhs : ¬ ∃ g0 : ℕ, 0 < g0 ∧ 4 * (p ^ (m + 1) : ℤ) - t ^ 2 = 3 * (g0 : ℤ) ^ 2 := by
      rintro ⟨g0, _, hdg⟩
      have htmod : t ^ 2 % 3 = 0 ∨ t ^ 2 % 3 = 1 := by
        have hsq_mod : t ^ 2 % 3 = (t % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
        rw [hsq_mod]
        have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases this with h | h | h <;> rw [h] <;> omega
      have hq2' : (p ^ (m + 1) : ℤ) % 3 = 2 := by exact_mod_cast hq2
      omega
    rw [if_neg hndvd_rhs]
    have h3ndvdK : ¬ (3 ∣ Fintype.card K - 1) := hcard ▸ h3dvd
    have hcube_inj : Function.Injective (fun x : K => x ^ 3) := by
      intro x y hxy
      change x ^ 3 = y ^ 3 at hxy
      by_cases hy : y = 0
      · subst hy
        have hx3 : x ^ 3 = 0 := by simpa using hxy
        exact eq_zero_of_pow_eq_zero hx3
      · have hx : x ≠ 0 := fun h0 => hy (eq_zero_of_pow_eq_zero (show y ^ 3 = 0 by rw [← hxy, h0]; ring))
        set u : Kˣ := Units.mk0 (x / y) (div_ne_zero hx hy)
        have hu3 : u ^ 3 = 1 := by
          ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0, div_pow]
          rw [div_eq_one_iff_eq (pow_ne_zero 3 hy)]; exact hxy
        have hord3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
        have hordq : orderOf u ∣ Fintype.card K - 1 := by
          rw [← Fintype.card_units]; exact orderOf_dvd_card
        have hord1 : orderOf u = 1 := by
          rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hord3 with h1 | h3'
          · exact h1
          · exact absurd (h3' ▸ hordq) h3ndvdK
        have hu1 : u = 1 := orderOf_eq_one_iff.mp hord1
        have : x / y = 1 := by simpa [u] using congrArg Units.val hu1
        exact (div_eq_one_iff_eq hy).mp this
    have hcube_bij : Function.Bijective (fun x : K => x ^ 3) :=
      Finite.injective_iff_bijective.mp hcube_inj
    have hemp : (Finset.univ : Finset K).filter (fun B => B ≠ 0 ∧
        (p ^ (m + 1) : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B _ ⟨_, htr⟩
      have htr0 : (Fintype.card K : ℤ) -
          (((Finset.univ : Finset (K × K)).filter
            (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + B)).card : ℤ) = 0 := by
        rw [trace_0B_eq_neg_sum_eta h2 B]
        have h1 : (∑ x : K, eta (x ^ 3 + B)) = ∑ u : K, eta (u + B) :=
          Fintype.sum_equiv (Equiv.ofBijective _ hcube_bij) _ _ (fun _ => rfl)
        have h2' : (∑ u : K, eta (u + B)) = ∑ v : K, eta v :=
          Fintype.sum_equiv (Equiv.addRight B) _ _ (fun _ => rfl)
        rw [h1, h2', sum_eta_eq_zero h2, neg_zero]
      rw [hcard] at htr0
      have : t = 0 := by rw [← htr]; simpa using htr0
      exact ht0 this
    rw [hemp, Finset.card_empty, mul_zero]
